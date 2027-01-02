//! Hand-written IR helpers. A helper enters the module only when something calls it.

/// Adds every referenced helper, then declares the external functions in use.
pub(super) fn complete(mut text: String) -> String {
    let parts = PARTS.split("\n\n").filter_map(|part| {
        let at = part.find("@ft.")?;
        Some((&part[at..=at + part[at..].find('(')?], part))
    }).collect::<Vec<_>>();
    let mut added = vec![false; parts.len()];
    loop {
        let missing = parts.iter().enumerate()
            .find(|(i, (name, _))| !added[*i] && text.contains(&format!(" {name}")));
        let Some((i, (_, part))) = missing else { break };
        added[i] = true;
        text.push('\n');
        text.push_str(part.trim());
        text.push('\n');
    }
    for (name, start) in [("arena_top", "ptr null"), ("arena_last", "i64 0"), ("pool_next", "i64 1"),
        ("deal", "ptr null"), ("cell_stopped", "i32 0"), ("cell_deep", "i32 0")] {
        if text.contains(&format!("@ft.{name}")) {
            text.push_str(&format!("@ft.{name} = internal global {start}, align 8\n"));
        }
    }
    if text.contains("@ft.put_cause(") {
        text.push_str(
            "@ft.unknown_fault = private unnamed_addr constant [27 x i8] c\"a fault at an unknown place\", align 1\n",
        );
    }
    let mut names = std::collections::BTreeSet::new();
    for (at, _) in text.match_indices("@llvm.").chain(text.match_indices("@memcmp(")) {
        let rest = &text[at..];
        names.insert(rest[..rest.find('(').unwrap_or(rest.len())].to_string());
    }
    for name in names {
        text.push_str(&format!("{}\n", declaration(&name)));
    }
    text
}

fn declaration(name: &str) -> String {
    let int = name.rsplit('.').next().unwrap_or_default();
    match name {
        "@memcmp" => "declare i32 @memcmp(ptr, ptr, i64)".into(),
        "@llvm.sqrt.f64" => "declare double @llvm.sqrt.f64(double)".into(),
        "@llvm.ctlz.i128" => "declare i128 @llvm.ctlz.i128(i128, i1)".into(),
        "@llvm.memcpy.p0.p0.i64" => format!("declare void {name}(ptr, ptr, i64, i1 immarg)"),
        "@llvm.memmove.p0.p0.i64" => format!("declare void {name}(ptr, ptr, i64, i1 immarg)"),
        "@llvm.memset.p0.i64" => format!("declare void {name}(ptr, i8, i64, i1 immarg)"),
        _ if name.contains("with.overflow") => format!("declare {{ {int}, i1 }} {name}({int}, {int})"),
        _ => format!("declare {int} {name}({int})"),
    }
}

// Text blocks hold a 64-bit byte length followed by UTF-8. A literal handle
// carries tag bit 0. A sink is `{ text block, capacity }`; a null sink is stdout.
//
// A mailbox is `{ state, head, tail, busy }` and a letter is `{ next, code,
// address, arguments }`; an open deal keeps its letters in `{ outer, head, tail }`.
//
// The 128-bit division shifts one dividend bit into the remainder per step,
// because the MSVC runtime supplies no 128-bit division symbol.
const PARTS: &str = r#"
define internal ptr @ft.raw(ptr %p) alwaysinline {
  %a = ptrtoint ptr %p to i64
  %low = and i64 %a, 1
  %back = sub i64 0, %low
  %r = getelementptr i8, ptr %p, i64 %back
  ret ptr %r
}

define internal i64 @ft.text_len(ptr %p) alwaysinline {
  %r = call ptr @ft.raw(ptr %p)
  %n = load i64, ptr %r, align 8
  ret i64 %n
}

define internal ptr @ft.text_new(i64 %n) {
  %size = add i64 %n, 8
  %p = call ptr @fortis_alloc(i64 %size)
  store i64 %n, ptr %p, align 8
  ret ptr %p
}

define internal ptr @ft.text_copy(ptr %p) {
  %a = ptrtoint ptr %p to i64
  %low = and i64 %a, 1
  %literal = icmp ne i64 %low, 0
  %null = icmp eq ptr %p, null
  %same = or i1 %literal, %null
  br i1 %same, label %keep, label %copy
copy:
  %n = load i64, ptr %p, align 8
  %size = add i64 %n, 8
  %q = call ptr @fortis_alloc(i64 %size)
  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 %size, i1 false)
  ret ptr %q
keep:
  ret ptr %p
}

define internal ptr @ft.text_concat(ptr %a, ptr %b) {
  %x = call ptr @ft.raw(ptr %a)
  %y = call ptr @ft.raw(ptr %b)
  %n = load i64, ptr %x, align 8
  %m = load i64, ptr %y, align 8
  %len = add i64 %n, %m
  %out = call ptr @ft.text_new(i64 %len)
  %to = getelementptr i8, ptr %out, i64 8
  %from = getelementptr i8, ptr %x, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %to, ptr %from, i64 %n, i1 false)
  %to2 = getelementptr i8, ptr %to, i64 %n
  %from2 = getelementptr i8, ptr %y, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %to2, ptr %from2, i64 %m, i1 false)
  ret ptr %out
}

define internal i32 @ft.text_cmp(ptr %a, ptr %b) {
  %x = call ptr @ft.raw(ptr %a)
  %y = call ptr @ft.raw(ptr %b)
  %n = load i64, ptr %x, align 8
  %m = load i64, ptr %y, align 8
  %shorter = icmp ult i64 %n, %m
  %longer = icmp ugt i64 %n, %m
  %len = select i1 %shorter, i64 %n, i64 %m
  %p = getelementptr i8, ptr %x, i64 8
  %q = getelementptr i8, ptr %y, i64 8
  %bytes = call i32 @memcmp(ptr %p, ptr %q, i64 %len)
  %same = icmp eq i32 %bytes, 0
  %up = zext i1 %longer to i32
  %down = sext i1 %shorter to i32
  %tail = or i32 %up, %down
  %r = select i1 %same, i32 %tail, i32 %bytes
  ret i32 %r
}

define internal i1 @ft.text_eq(ptr %a, ptr %b) {
  %x = call ptr @ft.raw(ptr %a)
  %y = call ptr @ft.raw(ptr %b)
  %n = load i64, ptr %x, align 8
  %m = load i64, ptr %y, align 8
  %fits = icmp eq i64 %n, %m
  br i1 %fits, label %bytes, label %no
bytes:
  %p = getelementptr i8, ptr %x, i64 8
  %q = getelementptr i8, ptr %y, i64 8
  %d = call i32 @memcmp(ptr %p, ptr %q, i64 %n)
  %same = icmp eq i32 %d, 0
  ret i1 %same
no:
  ret i1 false
}

define internal i64 @ft.text_chars(ptr %text) {
entry:
  %raw = call ptr @ft.raw(ptr %text)
  %n = load i64, ptr %raw, align 8
  br label %ask
ask:
  %i = phi i64 [ 0, %entry ], [ %next, %step ]
  %count = phi i64 [ 0, %entry ], [ %total, %step ]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %step, label %done
step:
  %at = add i64 %i, 8
  %p = getelementptr i8, ptr %raw, i64 %at
  %b = load i8, ptr %p, align 1
  %top = and i8 %b, -64
  %lead = icmp ne i8 %top, -128
  %one = zext i1 %lead to i64
  %total = add i64 %count, %one
  %next = add i64 %i, 1
  br label %ask
done:
  ret i64 %count
}

define internal i32 @ft.text_nth(ptr %text, i64 %want) {
entry:
  %raw = call ptr @ft.raw(ptr %text)
  %n = load i64, ptr %raw, align 8
  %all = add i64 %n, 8
  br label %ask
ask:
  %i = phi i64 [ 8, %entry ], [ %next, %step ]
  %seen = phi i64 [ -1, %entry ], [ %total, %step ]
  %more = icmp ult i64 %i, %all
  br i1 %more, label %step, label %none
step:
  %p = getelementptr i8, ptr %raw, i64 %i
  %b = load i8, ptr %p, align 1
  %top = and i8 %b, -64
  %lead = icmp ne i8 %top, -128
  %one = zext i1 %lead to i64
  %total = add i64 %seen, %one
  %next = add i64 %i, 1
  %found = icmp eq i64 %total, %want
  br i1 %found, label %decode, label %ask
decode:
  %w = zext i8 %b to i32
  %ascii = icmp ult i32 %w, 128
  br i1 %ascii, label %plain, label %wide
plain:
  ret i32 %w
wide:
  %three = icmp uge i32 %w, 224
  %four = icmp uge i32 %w, 240
  %mask3 = select i1 %three, i32 15, i32 31
  %mask = select i1 %four, i32 7, i32 %mask3
  %tail3 = select i1 %three, i64 2, i64 1
  %tail = select i1 %four, i64 3, i64 %tail3
  %head = and i32 %w, %mask
  %end = add i64 %i, %tail
  br label %join
join:
  %j = phi i64 [ %i, %wide ], [ %k, %join ]
  %acc = phi i32 [ %head, %wide ], [ %new, %join ]
  %k = add i64 %j, 1
  %q = getelementptr i8, ptr %raw, i64 %k
  %c = load i8, ptr %q, align 1
  %cw = zext i8 %c to i32
  %low = and i32 %cw, 63
  %up = shl i32 %acc, 6
  %new = or i32 %up, %low
  %last = icmp uge i64 %k, %end
  br i1 %last, label %out, label %join
out:
  ret i32 %new
none:
  ret i32 -1
}

define internal void @ft.put(ptr %sink, ptr %text) {
entry:
  %raw = call ptr @ft.raw(ptr %text)
  %direct = icmp eq ptr %sink, null
  br i1 %direct, label %out, label %check
check:
  %markp = getelementptr i8, ptr %sink, i64 8
  %mark = load i64, ptr %markp, align 8
  %line = icmp slt i64 %mark, 0
  br i1 %line, label %lined, label %append
lined:
  call void @fortis_line_put(ptr %sink, ptr %raw)
  ret void
out:
  call void @fortis_write_text(ptr %raw)
  ret void
append:
  %n = load i64, ptr %raw, align 8
  %old = load ptr, ptr %sink, align 8
  %capp = getelementptr i8, ptr %sink, i64 8
  %cap = load i64, ptr %capp, align 8
  %fresh = icmp eq ptr %old, null
  br i1 %fresh, label %sized, label %some
some:
  %had = load i64, ptr %old, align 8
  br label %sized
sized:
  %len = phi i64 [ 0, %append ], [ %had, %some ]
  %need = add i64 %len, %n
  %short = icmp ugt i64 %need, %cap
  %grow = or i1 %short, %fresh
  br i1 %grow, label %bigger, label %write
bigger:
  %twice = shl i64 %cap, 1
  %enough = icmp uge i64 %twice, %need
  %room = select i1 %enough, i64 %twice, i64 %need
  %new = call ptr @ft.text_new(i64 %room)
  br i1 %fresh, label %swap, label %move
move:
  %used = add i64 %len, 8
  call void @llvm.memcpy.p0.p0.i64(ptr %new, ptr %old, i64 %used, i1 false)
  call void @fortis_free(ptr %old)
  br label %swap
swap:
  store ptr %new, ptr %sink, align 8
  store i64 %room, ptr %capp, align 8
  br label %write
write:
  %block = phi ptr [ %old, %sized ], [ %new, %swap ]
  %at = add i64 %len, 8
  %to = getelementptr i8, ptr %block, i64 %at
  %from = getelementptr i8, ptr %raw, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %to, ptr %from, i64 %n, i1 false)
  store i64 %need, ptr %block, align 8
  ret void
}

define internal ptr @ft.sink_text(ptr %sink) {
  %block = load ptr, ptr %sink, align 8
  %none = icmp eq ptr %block, null
  br i1 %none, label %empty, label %done
empty:
  %new = call ptr @ft.text_new(i64 0)
  ret ptr %new
done:
  ret ptr %block
}

define internal void @ft.put_bytes(ptr %sink, ptr %bytes, i64 %n) {
  %text = alloca [72 x i8], align 8
  store i64 %n, ptr %text, align 8
  %to = getelementptr i8, ptr %text, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %to, ptr %bytes, i64 %n, i1 false)
  call void @ft.put(ptr %sink, ptr %text)
  ret void
}

define internal void @ft.put_i64(ptr %sink, i64 %v) {
entry:
  %direct = icmp eq ptr %sink, null
  br i1 %direct, label %out, label %text
out:
  call void @fortis_write_int(i64 %v)
  ret void
text:
  %neg = icmp slt i64 %v, 0
  %minus = sub i64 0, %v
  %mag = select i1 %neg, i64 %minus, i64 %v
  call void @ft.put_u64(ptr %sink, i64 %mag, i1 %neg)
  ret void
}

define internal void @ft.put_u64(ptr %sink, i64 %mag, i1 %neg) {
entry:
  %buffer = alloca [32 x i8], align 8
  br label %digit
digit:
  %n = phi i64 [ %mag, %entry ], [ %q, %digit ]
  %end = phi i64 [ 32, %entry ], [ %index, %digit ]
  %q = udiv i64 %n, 10
  %r = urem i64 %n, 10
  %byte = trunc i64 %r to i8
  %ascii = add i8 %byte, 48
  %index = sub i64 %end, 1
  %slot = getelementptr i8, ptr %buffer, i64 %index
  store i8 %ascii, ptr %slot, align 1
  %done = icmp eq i64 %q, 0
  br i1 %done, label %sign, label %digit
sign:
  %before = sub i64 %index, 1
  %where = getelementptr i8, ptr %buffer, i64 %before
  store i8 45, ptr %where, align 1
  %start = select i1 %neg, i64 %before, i64 %index
  %src = getelementptr i8, ptr %buffer, i64 %start
  %len = sub i64 32, %start
  call void @ft.put_bytes(ptr %sink, ptr %src, i64 %len)
  ret void
}

define internal void @ft.put_wide(ptr %sink, i128 %v) {
entry:
  %buffer = alloca [48 x i8], align 8
  %neg = icmp slt i128 %v, 0
  %minus = sub i128 0, %v
  %mag = select i1 %neg, i128 %minus, i128 %v
  br label %digit
digit:
  %n = phi i128 [ %mag, %entry ], [ %q, %digit ]
  %end = phi i64 [ 48, %entry ], [ %index, %digit ]
  %pair = call { i128, i128 } @ft.udivrem(i128 %n, i128 10)
  %q = extractvalue { i128, i128 } %pair, 0
  %r = extractvalue { i128, i128 } %pair, 1
  %byte = trunc i128 %r to i8
  %ascii = add i8 %byte, 48
  %index = sub i64 %end, 1
  %slot = getelementptr i8, ptr %buffer, i64 %index
  store i8 %ascii, ptr %slot, align 1
  %done = icmp eq i128 %q, 0
  br i1 %done, label %sign, label %digit
sign:
  %before = sub i64 %index, 1
  %where = getelementptr i8, ptr %buffer, i64 %before
  store i8 45, ptr %where, align 1
  %start = select i1 %neg, i64 %before, i64 %index
  %src = getelementptr i8, ptr %buffer, i64 %start
  %len = sub i64 48, %start
  call void @ft.put_bytes(ptr %sink, ptr %src, i64 %len)
  ret void
}

define internal void @ft.put_float(ptr %sink, double %v) {
  %text = alloca [520 x i8], align 8
  call void @fortis_float_text(double %v, ptr %text)
  call void @ft.put(ptr %sink, ptr %text)
  ret void
}

define internal void @ft.char_text(ptr %text, i32 %c) {
entry:
  %chars = getelementptr i8, ptr %text, i64 8
  %one = icmp ult i32 %c, 128
  %two = icmp ult i32 %c, 2048
  %three = icmp ult i32 %c, 65536
  %len34 = select i1 %three, i32 3, i32 4
  %len234 = select i1 %two, i32 2, i32 %len34
  %len = select i1 %one, i32 1, i32 %len234
  %count = zext i32 %len to i64
  store i64 %count, ptr %text, align 8
  %lead34 = select i1 %three, i8 224, i8 240
  %lead234 = select i1 %two, i8 192, i8 %lead34
  %lead = select i1 %one, i8 0, i8 %lead234
  br label %fill
fill:
  %before = phi i32 [ %len, %entry ], [ %at, %tail ]
  %bits = phi i32 [ %c, %entry ], [ %next, %tail ]
  %at = sub i32 %before, 1
  %slot = getelementptr i8, ptr %chars, i32 %at
  %byte = trunc i32 %bits to i8
  %first = icmp eq i32 %at, 0
  br i1 %first, label %head, label %tail
tail:
  %low = and i8 %byte, 63
  %encoded = or i8 %low, 128
  store i8 %encoded, ptr %slot, align 1
  %next = lshr i32 %bits, 6
  br label %fill
head:
  %prefix = or i8 %lead, %byte
  store i8 %prefix, ptr %slot, align 1
  ret void
}

define internal void @ft.put_char(ptr %sink, i32 %c) {
  %text = alloca [16 x i8], align 8
  call void @ft.char_text(ptr %text, i32 %c)
  call void @ft.put(ptr %sink, ptr %text)
  ret void
}

define internal void @ft.put_quoted_char(ptr %sink, i32 %c) {
  %text = alloca [16 x i8], align 8
  call void @ft.char_text(ptr %text, i32 %c)
  call void @ft.put_quoted(ptr %sink, ptr %text, i8 39)
  ret void
}

define internal void @ft.put_quoted(ptr %sink, ptr %text, i8 %quote) {
entry:
  %out = alloca [264 x i8], align 8
  %raw = call ptr @ft.raw(ptr %text)
  %n = load i64, ptr %raw, align 8
  %open = getelementptr i8, ptr %out, i64 8
  store i8 %quote, ptr %open, align 1
  br label %ask
ask:
  %i = phi i64 [ 0, %entry ], [ %inext, %store ]
  %had = phi i64 [ 9, %entry ], [ %onext, %store ]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %room, label %close
room:
  %full = icmp ugt i64 %had, 260
  br i1 %full, label %flush, label %step
flush:
  %held = sub i64 %had, 8
  store i64 %held, ptr %out, align 8
  call void @ft.put(ptr %sink, ptr %out)
  br label %step
step:
  %o = phi i64 [ %had, %room ], [ 8, %flush ]
  %from = add i64 %i, 8
  %p = getelementptr i8, ptr %raw, i64 %from
  %b = load i8, ptr %p, align 1
  switch i8 %b, label %plain [
    i8 34, label %self
    i8 39, label %apostrophe
    i8 92, label %self
    i8 123, label %self
    i8 125, label %self
    i8 10, label %newline
    i8 9, label %tab
    i8 13, label %return
    i8 0, label %nul
  ]
apostrophe:
  %in_char = icmp eq i8 %quote, 39
  br i1 %in_char, label %self, label %plain
newline:
  br label %self
tab:
  br label %self
return:
  br label %self
nul:
  br label %self
self:
  %code = phi i8 [ %b, %step ], [ %b, %step ], [ %b, %step ], [ %b, %step ], [ %b, %apostrophe ], [ 110, %newline ], [ 116, %tab ], [ 114, %return ], [ 48, %nul ]
  %slash = getelementptr i8, ptr %out, i64 %o
  store i8 92, ptr %slash, align 1
  %after = add i64 %o, 1
  br label %store
plain:
  br label %store
store:
  %byte = phi i8 [ %code, %self ], [ %b, %plain ]
  %where = phi i64 [ %after, %self ], [ %o, %plain ]
  %q = getelementptr i8, ptr %out, i64 %where
  store i8 %byte, ptr %q, align 1
  %onext = add i64 %where, 1
  %inext = add i64 %i, 1
  br label %ask
close:
  %end = getelementptr i8, ptr %out, i64 %had
  store i8 %quote, ptr %end, align 1
  %len = sub i64 %had, 7
  store i64 %len, ptr %out, align 8
  call void @ft.put(ptr %sink, ptr %out)
  ret void
}

define internal void @ft.put_decimal(ptr %sink, ptr %d) {
entry:
  %buffer = alloca [64 x i8], align 8
  %v = load i128, ptr %d, align 1
  %sp = getelementptr i8, ptr %d, i64 16
  %s8 = load i8, ptr %sp, align 1
  %scale = zext i8 %s8 to i64
  %neg = icmp slt i128 %v, 0
  %minus = sub i128 0, %v
  %mag = select i1 %neg, i128 %minus, i128 %v
  %small = icmp ult i64 %scale, 2
  %places = select i1 %small, i64 2, i64 %scale
  %pad = sub i64 %places, %scale
  br label %digit
digit:
  %k = phi i64 [ 0, %entry ], [ %knext, %next ]
  %n = phi i128 [ %mag, %entry ], [ %rest, %next ]
  %end = phi i64 [ 64, %entry ], [ %index2, %next ]
  %padding = icmp ult i64 %k, %pad
  br i1 %padding, label %emit, label %divide
divide:
  %pair = call { i128, i128 } @ft.udivrem(i128 %n, i128 10)
  %q = extractvalue { i128, i128 } %pair, 0
  %r = extractvalue { i128, i128 } %pair, 1
  %rb = trunc i128 %r to i8
  br label %emit
emit:
  %byte = phi i8 [ 0, %digit ], [ %rb, %divide ]
  %rest = phi i128 [ %n, %digit ], [ %q, %divide ]
  %ascii = add i8 %byte, 48
  %index = sub i64 %end, 1
  %slot = getelementptr i8, ptr %buffer, i64 %index
  store i8 %ascii, ptr %slot, align 1
  %knext = add i64 %k, 1
  %point = icmp eq i64 %knext, %places
  br i1 %point, label %dot, label %ask
dot:
  %di = sub i64 %index, 1
  %dp = getelementptr i8, ptr %buffer, i64 %di
  store i8 46, ptr %dp, align 1
  br label %next
ask:
  %whole = icmp ugt i64 %knext, %places
  %zero = icmp eq i128 %rest, 0
  %done = and i1 %whole, %zero
  br i1 %done, label %sign, label %next
next:
  %index2 = phi i64 [ %di, %dot ], [ %index, %ask ]
  br label %digit
sign:
  %before = sub i64 %index, 1
  %where = getelementptr i8, ptr %buffer, i64 %before
  store i8 45, ptr %where, align 1
  %start = select i1 %neg, i64 %before, i64 %index
  %src = getelementptr i8, ptr %buffer, i64 %start
  %len = sub i64 64, %start
  call void @ft.put_bytes(ptr %sink, ptr %src, i64 %len)
  ret void
}

define internal { i128, i128 } @ft.udivrem(i128 %dividend, i128 %divisor) {
entry:
  %both = or i128 %dividend, %divisor
  %high = lshr i128 %both, 64
  %short = icmp eq i128 %high, 0
  br i1 %short, label %narrow, label %step
narrow:
  %n64 = trunc i128 %dividend to i64
  %d64 = trunc i128 %divisor to i64
  %q64 = udiv i64 %n64, %d64
  %r64 = urem i64 %n64, %d64
  %qw = zext i64 %q64 to i128
  %rw = zext i64 %r64 to i128
  %npair = insertvalue { i128, i128 } poison, i128 %qw, 0
  %nresult = insertvalue { i128, i128 } %npair, i128 %rw, 1
  ret { i128, i128 } %nresult
step:
  %left = phi i128 [ 128, %entry ], [ %shift, %step ]
  %q = phi i128 [ 0, %entry ], [ %quotient, %step ]
  %r = phi i128 [ 0, %entry ], [ %remaining, %step ]
  %shift = sub i128 %left, 1
  %part = lshr i128 %dividend, %shift
  %bit = and i128 %part, 1
  %carry = icmp slt i128 %r, 0
  %twice = shl i128 %r, 1
  %joined = or i128 %twice, %bit
  %enough = icmp uge i128 %joined, %divisor
  %take = or i1 %carry, %enough
  %less = sub i128 %joined, %divisor
  %remaining = select i1 %take, i128 %less, i128 %joined
  %digit = zext i1 %take to i128
  %place = shl i128 %digit, %shift
  %quotient = or i128 %q, %place
  %done = icmp eq i128 %shift, 0
  br i1 %done, label %exit, label %step
exit:
  %pair = insertvalue { i128, i128 } poison, i128 %quotient, 0
  %result = insertvalue { i128, i128 } %pair, i128 %remaining, 1
  ret { i128, i128 } %result
}

define internal { i128, i128 } @ft.sdivrem(i128 %a, i128 %b) {
  %an = icmp slt i128 %a, 0
  %bn = icmp slt i128 %b, 0
  %na = sub i128 0, %a
  %nb = sub i128 0, %b
  %ua = select i1 %an, i128 %na, i128 %a
  %ub = select i1 %bn, i128 %nb, i128 %b
  %pair = call { i128, i128 } @ft.udivrem(i128 %ua, i128 %ub)
  %q = extractvalue { i128, i128 } %pair, 0
  %r = extractvalue { i128, i128 } %pair, 1
  %flip = xor i1 %an, %bn
  %nq = sub i128 0, %q
  %nr = sub i128 0, %r
  %sq = select i1 %flip, i128 %nq, i128 %q
  %sr = select i1 %an, i128 %nr, i128 %r
  %first = insertvalue { i128, i128 } poison, i128 %sq, 0
  %out = insertvalue { i128, i128 } %first, i128 %sr, 1
  ret { i128, i128 } %out
}

define internal double @ft.wide_f64(i128 %v) {
entry:
  %neg = icmp slt i128 %v, 0
  %minus = sub i128 0, %v
  %m = select i1 %neg, i128 %minus, i128 %v
  %lz = call i128 @llvm.ctlz.i128(i128 %m, i1 false)
  %small = icmp uge i128 %lz, 64
  %raw = sub i128 64, %lz
  %k = select i1 %small, i128 0, i128 %raw
  %shifted = lshr i128 %m, %k
  %top = trunc i128 %shifted to i64
  %back = shl i128 %shifted, %k
  %lost = icmp ne i128 %back, %m
  %sticky = zext i1 %lost to i64
  %odd = or i64 %top, %sticky
  %mag = uitofp i64 %odd to double
  %exp = add i128 %k, 1023
  %exp64 = trunc i128 %exp to i64
  %bits = shl i64 %exp64, 52
  %scale = bitcast i64 %bits to double
  %scaled = fmul double %mag, %scale
  %out = fneg double %scaled
  %r = select i1 %neg, double %out, double %scaled
  ret double %r
}

define internal float @ft.wide_f32(i128 %v) {
entry:
  %neg = icmp slt i128 %v, 0
  %minus = sub i128 0, %v
  %m = select i1 %neg, i128 %minus, i128 %v
  %lz = call i128 @llvm.ctlz.i128(i128 %m, i1 false)
  %small = icmp uge i128 %lz, 64
  %raw = sub i128 64, %lz
  %k = select i1 %small, i128 0, i128 %raw
  %shifted = lshr i128 %m, %k
  %top = trunc i128 %shifted to i64
  %back = shl i128 %shifted, %k
  %lost = icmp ne i128 %back, %m
  %sticky = zext i1 %lost to i64
  %odd = or i64 %top, %sticky
  %mag = uitofp i64 %odd to float
  %exp = add i128 %k, 127
  %exp32 = trunc i128 %exp to i32
  %bits = shl i32 %exp32, 23
  %scale = bitcast i32 %bits to float
  %scaled = fmul float %mag, %scale
  %out = fneg float %scaled
  %r = select i1 %neg, float %out, float %scaled
  ret float %r
}

define internal i128 @ft.float_units(double %v) {
  %bits = bitcast double %v to i64
  %neg = icmp slt i64 %bits, 0
  %shifted = lshr i64 %bits, 52
  %exp = and i64 %shifted, 2047
  %frac = and i64 %bits, 4503599627370495
  %mant64 = or i64 %frac, 4503599627370496
  %mant = zext i64 %mant64 to i128
  %small = icmp ult i64 %exp, 1023
  %right = icmp ult i64 %exp, 1075
  %down64 = sub i64 1075, %exp
  %up64 = sub i64 %exp, 1075
  %down_safe = select i1 %right, i64 %down64, i64 0
  %down_cap = select i1 %small, i64 0, i64 %down_safe
  %up_safe = select i1 %right, i64 0, i64 %up64
  %down = zext i64 %down_cap to i128
  %up = zext i64 %up_safe to i128
  %low = lshr i128 %mant, %down
  %high = shl i128 %mant, %up
  %mag0 = select i1 %right, i128 %low, i128 %high
  %mag = select i1 %small, i128 0, i128 %mag0
  %minus = sub i128 0, %mag
  %out = select i1 %neg, i128 %minus, i128 %mag
  ret i128 %out
}

define internal { i128, i1 } @ft.pow10(i32 %n) {
entry:
  %large = icmp ugt i32 %n, 38
  br i1 %large, label %fail, label %ask
fail:
  ret { i128, i1 } { i128 1, i1 true }
ask:
  %i = phi i32 [ 0, %entry ], [ %next, %step ]
  %v = phi i128 [ 1, %entry ], [ %ten, %step ]
  %more = icmp ult i32 %i, %n
  br i1 %more, label %step, label %done
step:
  %ten = mul i128 %v, 10
  %next = add i32 %i, 1
  br label %ask
done:
  %out = insertvalue { i128, i1 } { i128 0, i1 false }, i128 %v, 0
  ret { i128, i1 } %out
}

define internal { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b) {
  %x = load i128, ptr %a, align 1
  %y = load i128, ptr %b, align 1
  %ap = getelementptr i8, ptr %a, i64 16
  %bp = getelementptr i8, ptr %b, i64 16
  %a8 = load i8, ptr %ap, align 1
  %b8 = load i8, ptr %bp, align 1
  %sa = zext i8 %a8 to i32
  %sb = zext i8 %b8 to i32
  %bigger = icmp ugt i32 %sa, %sb
  %scale = select i1 %bigger, i32 %sa, i32 %sb
  %da = sub i32 %scale, %sa
  %db = sub i32 %scale, %sb
  %pa = call { i128, i1 } @ft.pow10(i32 %da)
  %pb = call { i128, i1 } @ft.pow10(i32 %db)
  %fa = extractvalue { i128, i1 } %pa, 0
  %fb = extractvalue { i128, i1 } %pb, 0
  %ma = call { i128, i1 } @llvm.smul.with.overflow.i128(i128 %x, i128 %fa)
  %mb = call { i128, i1 } @llvm.smul.with.overflow.i128(i128 %y, i128 %fb)
  %ua = extractvalue { i128, i1 } %ma, 0
  %ub = extractvalue { i128, i1 } %mb, 0
  %oa = extractvalue { i128, i1 } %ma, 1
  %ob = extractvalue { i128, i1 } %mb, 1
  %bad = or i1 %oa, %ob
  %r0 = insertvalue { i128, i128, i32, i1 } poison, i128 %ua, 0
  %r1 = insertvalue { i128, i128, i32, i1 } %r0, i128 %ub, 1
  %r2 = insertvalue { i128, i128, i32, i1 } %r1, i32 %scale, 2
  %r3 = insertvalue { i128, i128, i32, i1 } %r2, i1 %bad, 3
  ret { i128, i128, i32, i1 } %r3
}

define internal void @ft.dec_canon(ptr %out, ptr %d) {
entry:
  %u0 = load i128, ptr %d, align 1
  %sp = getelementptr i8, ptr %d, i64 16
  %s8 = load i8, ptr %sp, align 1
  %s0 = zext i8 %s8 to i64
  %neg = icmp slt i128 %u0, 0
  %minus = sub i128 0, %u0
  %u1 = select i1 %neg, i128 %minus, i128 %u0
  br label %loop
loop:
  %s = phi i64 [ %s0, %entry ], [ %snext, %step ]
  %u = phi i128 [ %u1, %entry ], [ %q, %step ]
  %more = icmp ugt i64 %s, 0
  br i1 %more, label %ask, label %done
ask:
  %pair = call { i128, i128 } @ft.udivrem(i128 %u, i128 10)
  %q = extractvalue { i128, i128 } %pair, 0
  %r = extractvalue { i128, i128 } %pair, 1
  %zero = icmp eq i128 %r, 0
  br i1 %zero, label %step, label %done
step:
  %snext = sub i64 %s, 1
  br label %loop
done:
  %signed = sub i128 0, %u
  %units = select i1 %neg, i128 %signed, i128 %u
  store i128 %units, ptr %out, align 1
  %op = getelementptr i8, ptr %out, i64 16
  store i64 %s, ptr %op, align 1
  ret void
}

define internal i1 @ft.dec_key_eq(ptr %a, ptr %b) {
entry:
  %ta = alloca [24 x i8], align 16
  %tb = alloca [24 x i8], align 16
  call void @ft.dec_canon(ptr %ta, ptr %a)
  call void @ft.dec_canon(ptr %tb, ptr %b)
  %ua = load i128, ptr %ta, align 1
  %ub = load i128, ptr %tb, align 1
  %sa = getelementptr i8, ptr %ta, i64 16
  %sb = getelementptr i8, ptr %tb, i64 16
  %xa = load i64, ptr %sa, align 1
  %xb = load i64, ptr %sb, align 1
  %eu = icmp eq i128 %ua, %ub
  %es = icmp eq i64 %xa, %xb
  %same = and i1 %eu, %es
  ret i1 %same
}

define internal i1 @ft.dec_add(ptr %out, ptr %a, ptr %b) {
  %all = call { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b)
  %x = extractvalue { i128, i128, i32, i1 } %all, 0
  %y = extractvalue { i128, i128, i32, i1 } %all, 1
  %scale = extractvalue { i128, i128, i32, i1 } %all, 2
  %bad = extractvalue { i128, i128, i32, i1 } %all, 3
  %sum = call { i128, i1 } @llvm.sadd.with.overflow.i128(i128 %x, i128 %y)
  %v = extractvalue { i128, i1 } %sum, 0
  %over = extractvalue { i128, i1 } %sum, 1
  call void @ft.dec_put(ptr %out, i128 %v, i32 %scale)
  %fail = or i1 %bad, %over
  ret i1 %fail
}

define internal i1 @ft.dec_sub(ptr %out, ptr %a, ptr %b) {
  %all = call { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b)
  %x = extractvalue { i128, i128, i32, i1 } %all, 0
  %y = extractvalue { i128, i128, i32, i1 } %all, 1
  %scale = extractvalue { i128, i128, i32, i1 } %all, 2
  %bad = extractvalue { i128, i128, i32, i1 } %all, 3
  %sum = call { i128, i1 } @llvm.ssub.with.overflow.i128(i128 %x, i128 %y)
  %v = extractvalue { i128, i1 } %sum, 0
  %over = extractvalue { i128, i1 } %sum, 1
  call void @ft.dec_put(ptr %out, i128 %v, i32 %scale)
  %fail = or i1 %bad, %over
  ret i1 %fail
}

define internal void @ft.dec_put(ptr %out, i128 %v, i32 %scale) {
  call void @llvm.memset.p0.i64(ptr %out, i8 0, i64 20, i1 false)
  store i128 %v, ptr %out, align 1
  %at = getelementptr i8, ptr %out, i64 16
  %s = trunc i32 %scale to i8
  store i8 %s, ptr %at, align 1
  ret void
}

define internal i1 @ft.dec_mul(ptr %out, ptr %a, ptr %b) {
  %x = load i128, ptr %a, align 1
  %y = load i128, ptr %b, align 1
  %ap = getelementptr i8, ptr %a, i64 16
  %bp = getelementptr i8, ptr %b, i64 16
  %a8 = load i8, ptr %ap, align 1
  %b8 = load i8, ptr %bp, align 1
  %sa = zext i8 %a8 to i32
  %sb = zext i8 %b8 to i32
  %scale = add i32 %sa, %sb
  %deep = icmp ugt i32 %scale, 28
  %pair = call { i128, i1 } @llvm.smul.with.overflow.i128(i128 %x, i128 %y)
  %v = extractvalue { i128, i1 } %pair, 0
  %over = extractvalue { i128, i1 } %pair, 1
  call void @ft.dec_put(ptr %out, i128 %v, i32 %scale)
  %fail = or i1 %deep, %over
  ret i1 %fail
}

define internal i1 @ft.dec_rem(ptr %out, ptr %a, ptr %b) {
  %all = call { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b)
  %x = extractvalue { i128, i128, i32, i1 } %all, 0
  %y = extractvalue { i128, i128, i32, i1 } %all, 1
  %scale = extractvalue { i128, i128, i32, i1 } %all, 2
  %bad = extractvalue { i128, i128, i32, i1 } %all, 3
  br i1 %bad, label %fail, label %ask
ask:
  %min = icmp eq i128 %x, -170141183460469231731687303715884105728
  %one = icmp eq i128 %y, -1
  %over = and i1 %min, %one
  br i1 %over, label %fail, label %go
go:
  %pair = call { i128, i128 } @ft.sdivrem(i128 %x, i128 %y)
  %r = extractvalue { i128, i128 } %pair, 1
  call void @ft.dec_put(ptr %out, i128 %r, i32 %scale)
  ret i1 false
fail:
  ret i1 true
}

define internal { i128, i128 } @ft.dec_add_rem(i128 %a, i128 %b, i128 %bu) {
  %gap = sub i128 %bu, %a
  %ge = icmp uge i128 %b, %gap
  %c = zext i1 %ge to i128
  %subbed = sub i128 %b, %gap
  %added = add i128 %b, %a
  %next = select i1 %ge, i128 %subbed, i128 %added
  %p0 = insertvalue { i128, i128 } poison, i128 %c, 0
  %p1 = insertvalue { i128, i128 } %p0, i128 %next, 1
  ret { i128, i128 } %p1
}

define internal i1 @ft.dec_div(ptr %out, ptr %a, ptr %b) {
entry:
  %all = call { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b)
  %x = extractvalue { i128, i128, i32, i1 } %all, 0
  %y = extractvalue { i128, i128, i32, i1 } %all, 1
  %common = extractvalue { i128, i128, i32, i1 } %all, 2
  %bad = extractvalue { i128, i128, i32, i1 } %all, 3
  %guarded = add i32 %common, 8
  %deep = icmp ugt i32 %guarded, 28
  %scale = select i1 %deep, i32 28, i32 %guarded
  %ten = call { i128, i1 } @ft.pow10(i32 %scale)
  %factor = extractvalue { i128, i1 } %ten, 0
  %mul = call { i128, i1 } @llvm.smul.with.overflow.i128(i128 %x, i128 %factor)
  %num = extractvalue { i128, i1 } %mul, 0
  %over = extractvalue { i128, i1 } %mul, 1
  %lost = or i1 %bad, %over
  %huge = icmp eq i128 %y, -170141183460469231731687303715884105728
  %nmin = icmp eq i128 %num, -170141183460469231731687303715884105728
  %ym1 = icmp eq i128 %y, -1
  %sdiv_ov = and i1 %nmin, %ym1
  %stop0 = or i1 %lost, %huge
  %stop = or i1 %stop0, %sdiv_ov
  br i1 %stop, label %slow, label %go
go:
  %pair = call { i128, i128 } @ft.sdivrem(i128 %num, i128 %y)
  %q = extractvalue { i128, i128 } %pair, 0
  %r = extractvalue { i128, i128 } %pair, 1
  %rn = icmp slt i128 %r, 0
  %nr = sub i128 0, %r
  %left = select i1 %rn, i128 %nr, i128 %r
  %yn = icmp slt i128 %y, 0
  %ny = sub i128 0, %y
  %whole = select i1 %yn, i128 %ny, i128 %y
  %gap = sub i128 %whole, %left
  %up = icmp sge i128 %left, %gap
  %nn = icmp slt i128 %num, 0
  %negative = xor i1 %nn, %yn
  %signed = select i1 %negative, i128 -1, i128 1
  %bump = select i1 %up, i128 %signed, i128 0
  %radd = call { i128, i1 } @llvm.sadd.with.overflow.i128(i128 %q, i128 %bump)
  %rounded = extractvalue { i128, i1 } %radd, 0
  %add_ov = extractvalue { i128, i1 } %radd, 1
  br i1 %add_ov, label %fail, label %fast_ok
fast_ok:
  call void @ft.dec_put(ptr %out, i128 %rounded, i32 %scale)
  ret i1 false
slow:
  %ua = load i128, ptr %a, align 1
  %ub = load i128, ptr %b, align 1
  %sap = getelementptr i8, ptr %a, i64 16
  %sbp = getelementptr i8, ptr %b, i64 16
  %sa8 = load i8, ptr %sap, align 1
  %sb8 = load i8, ptr %sbp, align 1
  %sa = zext i8 %sa8 to i32
  %sb = zext i8 %sb8 to i32
  %uan = icmp slt i128 %ua, 0
  %ubn = icmp slt i128 %ub, 0
  %sneg = xor i1 %uan, %ubn
  %neg_ua = sub i128 0, %ua
  %neg_ub = sub i128 0, %ub
  %au = select i1 %uan, i128 %neg_ua, i128 %ua
  %bu = select i1 %ubn, i128 %neg_ub, i128 %ub
  %spair = call { i128, i128 } @ft.udivrem(i128 %au, i128 %bu)
  %q0 = extractvalue { i128, i128 } %spair, 0
  %r0 = extractvalue { i128, i128 } %spair, 1
  %e0 = add i32 %scale, %sb
  %steps = sub i32 %e0, %sa
  br label %slow_loop
slow_loop:
  %sq = phi i128 [ %q0, %slow ], [ %sq_next, %slow_step ]
  %sr = phi i128 [ %r0, %slow ], [ %sr_next, %slow_step ]
  %si = phi i32 [ %steps, %slow ], [ %si_next, %slow_step ]
  %more = icmp ugt i32 %si, 0
  br i1 %more, label %slow_body, label %slow_round
slow_body:
  %mq = call { i128, i1 } @llvm.umul.with.overflow.i128(i128 %sq, i128 10)
  %sq10 = extractvalue { i128, i1 } %mq, 0
  %mq_ov = extractvalue { i128, i1 } %mq, 1
  br i1 %mq_ov, label %fail, label %slow_step
slow_step:
  %p2 = call { i128, i128 } @ft.dec_add_rem(i128 %sr, i128 %sr, i128 %bu)
  %c2 = extractvalue { i128, i128 } %p2, 0
  %r2 = extractvalue { i128, i128 } %p2, 1
  %p4 = call { i128, i128 } @ft.dec_add_rem(i128 %r2, i128 %r2, i128 %bu)
  %c4 = extractvalue { i128, i128 } %p4, 0
  %r4 = extractvalue { i128, i128 } %p4, 1
  %p8 = call { i128, i128 } @ft.dec_add_rem(i128 %r4, i128 %r4, i128 %bu)
  %c8 = extractvalue { i128, i128 } %p8, 0
  %r8 = extractvalue { i128, i128 } %p8, 1
  %pa = call { i128, i128 } @ft.dec_add_rem(i128 %r8, i128 %r2, i128 %bu)
  %ca = extractvalue { i128, i128 } %pa, 0
  %sr_next = extractvalue { i128, i128 } %pa, 1
  %c2_5 = mul i128 %c2, 5
  %c4_2 = mul i128 %c4, 2
  %d0 = add i128 %c2_5, %c4_2
  %d1 = add i128 %d0, %c8
  %d = add i128 %d1, %ca
  %aq = call { i128, i1 } @llvm.uadd.with.overflow.i128(i128 %sq10, i128 %d)
  %sq_next = extractvalue { i128, i1 } %aq, 0
  %aq_ov = extractvalue { i128, i1 } %aq, 1
  %si_next = sub i32 %si, 1
  br i1 %aq_ov, label %fail, label %slow_loop
slow_round:
  %sgap = sub i128 %bu, %sr
  %sup = icmp uge i128 %sr, %sgap
  br i1 %sup, label %slow_bump, label %slow_fit
slow_bump:
  %bq = call { i128, i1 } @llvm.uadd.with.overflow.i128(i128 %sq, i128 1)
  %sq_b = extractvalue { i128, i1 } %bq, 0
  %bq_ov = extractvalue { i128, i1 } %bq, 1
  br i1 %bq_ov, label %fail, label %slow_fit
slow_fit:
  %fq = phi i128 [ %sq, %slow_round ], [ %sq_b, %slow_bump ]
  %lim = select i1 %sneg, i128 -170141183460469231731687303715884105728, i128 170141183460469231731687303715884105727
  %too_big = icmp ugt i128 %fq, %lim
  br i1 %too_big, label %fail, label %slow_ok
slow_ok:
  %neg_fq = sub i128 0, %fq
  %sunits = select i1 %sneg, i128 %neg_fq, i128 %fq
  call void @ft.dec_put(ptr %out, i128 %sunits, i32 %scale)
  ret i1 false
fail:
  ret i1 true
}

define internal i32 @ft.dec_key_cmp(ptr %a, ptr %b) {
  %all = call { i128, i128, i32, i1 } @ft.dec_align(ptr %a, ptr %b)
  %x = extractvalue { i128, i128, i32, i1 } %all, 0
  %y = extractvalue { i128, i128, i32, i1 } %all, 1
  %over = extractvalue { i128, i128, i32, i1 } %all, 3
  %gt = icmp sgt i128 %x, %y
  %lt = icmp slt i128 %x, %y
  %up = zext i1 %gt to i32
  %down = sext i1 %lt to i32
  %near = or i32 %up, %down
  %ap = getelementptr i8, ptr %a, i64 16
  %bp = getelementptr i8, ptr %b, i64 16
  %sa = load i8, ptr %ap, align 1
  %sb = load i8, ptr %bp, align 1
  %scaled = icmp ult i8 %sa, %sb
  %who = select i1 %scaled, ptr %a, ptr %b
  %units = load i128, ptr %who, align 1
  %neg = icmp slt i128 %units, 0
  %above = xor i1 %neg, %scaled
  %far = select i1 %above, i32 1, i32 -1
  %r = select i1 %over, i32 %far, i32 %near
  ret i32 %r
}

define internal ptr @ft.tree_new() {
entry:
  %head = call ptr @fortis_alloc(i64 16)
  store i64 0, ptr %head, align 8
  %rp = getelementptr i8, ptr %head, i64 8
  store ptr null, ptr %rp, align 8
  ret ptr %head
}

define internal ptr @ft.map_new(i64 %seed) {
entry:
  %head = call ptr @fortis_alloc(i64 48)
  store i64 0, ptr %head, align 8
  %cap = getelementptr i8, ptr %head, i64 8
  store i64 0, ptr %cap, align 8
  %items = call ptr @fortis_alloc(i64 0)
  %ip = getelementptr i8, ptr %head, i64 16
  store ptr %items, ptr %ip, align 8
  %sp = getelementptr i8, ptr %head, i64 24
  store ptr null, ptr %sp, align 8
  %mp = getelementptr i8, ptr %head, i64 32
  store i64 0, ptr %mp, align 8
  %sd = getelementptr i8, ptr %head, i64 40
  store i64 %seed, ptr %sd, align 8
  ret ptr %head
}

define internal ptr @ft.map_copy_head(ptr %old, i64 %count, i64 %stride) {
entry:
  %isempty = icmp eq i64 %count, 0
  br i1 %isempty, label %capzero, label %capstart
capstart:
  %p = phi i64 [ 4, %entry ], [ %pnext, %caploop ]
  %enough = icmp uge i64 %p, %count
  br i1 %enough, label %capdone, label %caploop
caploop:
  %pnext = shl i64 %p, 1
  br label %capstart
capzero:
  br label %capdone
capdone:
  %capv = phi i64 [ 0, %capzero ], [ %p, %capstart ]
  %head = call ptr @fortis_alloc(i64 48)
  store i64 %count, ptr %head, align 8
  %cap = getelementptr i8, ptr %head, i64 8
  store i64 %capv, ptr %cap, align 8
  %bytes = mul i64 %capv, %stride
  %items = call ptr @fortis_alloc(i64 %bytes)
  %ip = getelementptr i8, ptr %head, i64 16
  store ptr %items, ptr %ip, align 8
  %oldsp = getelementptr i8, ptr %old, i64 24
  %slots = load ptr, ptr %oldsp, align 8
  %none = icmp eq ptr %slots, null
  br i1 %none, label %empty, label %copy
empty:
  %newsp0 = getelementptr i8, ptr %head, i64 24
  store ptr null, ptr %newsp0, align 8
  %newmp0 = getelementptr i8, ptr %head, i64 32
  store i64 0, ptr %newmp0, align 8
  br label %seed
copy:
  %oldmp = getelementptr i8, ptr %old, i64 32
  %mask = load i64, ptr %oldmp, align 8
  %countslots = add i64 %mask, 1
  %slotbytes = mul i64 %countslots, 8
  %newslots = call ptr @fortis_alloc(i64 %slotbytes)
  call void @llvm.memcpy.p0.p0.i64(ptr %newslots, ptr %slots, i64 %slotbytes, i1 false)
  %newsp = getelementptr i8, ptr %head, i64 24
  store ptr %newslots, ptr %newsp, align 8
  %newmp = getelementptr i8, ptr %head, i64 32
  store i64 %mask, ptr %newmp, align 8
  br label %seed
seed:
  %oldsd = getelementptr i8, ptr %old, i64 40
  %seedval = load i64, ptr %oldsd, align 8
  %newsd = getelementptr i8, ptr %head, i64 40
  store i64 %seedval, ptr %newsd, align 8
  ret ptr %head
}

define internal i64 @ft.map_find(ptr %head, ptr %key, i64 %stride, ptr %hashfn, ptr %eqfn) {
entry:
  %sp = getelementptr i8, ptr %head, i64 24
  %slots = load ptr, ptr %sp, align 8
  %items0 = getelementptr i8, ptr %head, i64 16
  %items = load ptr, ptr %items0, align 8
  %sdp = getelementptr i8, ptr %head, i64 40
  %seed = load i64, ptr %sdp, align 8
  %hash64 = call i64 %hashfn(ptr %key, i64 %seed)
  %hash32 = lshr i64 %hash64, 32
  %mp = getelementptr i8, ptr %head, i64 32
  %mask = load i64, ptr %mp, align 8
  %idx0 = and i64 %hash32, %mask
  br label %probe
probe:
  %idx = phi i64 [ %idx0, %entry ], [ %masked, %probecont ]
  %slotoff = mul i64 %idx, 8
  %slotp = getelementptr i8, ptr %slots, i64 %slotoff
  %slot = load i64, ptr %slotp, align 8
  %empty = icmp eq i64 %slot, 0
  br i1 %empty, label %notfound, label %occupied
occupied:
  %sh = lshr i64 %slot, 32
  %hmatch = icmp eq i64 %sh, %hash32
  br i1 %hmatch, label %check, label %probecont
check:
  %posplus = and i64 %slot, 4294967295
  %pos = sub i64 %posplus, 1
  %off = mul i64 %pos, %stride
  %keyptr = getelementptr i8, ptr %items, i64 %off
  %same = call i1 %eqfn(ptr %keyptr, ptr %key)
  br i1 %same, label %foundpos, label %probecont
foundpos:
  ret i64 %pos
probecont:
  %probeinc = add i64 %idx, 1
  %masked = and i64 %probeinc, %mask
  br label %probe
notfound:
  ret i64 -1
}

; Inserts a slot `(hash32 << 32) | (pos + 1)` at its home bucket, probing
; linearly until an empty slot appears. The low 32 bits hold the pair position
; plus one, so 0 is the empty-slot sentinel; a map holds at most
; 2^32 - 1 = 0xFFFF_FFFF pairs. map_insert computes `%len` (the new pair
; count, equal to `pos + 1`) and places it in the low 32 bits when adding a
; pair. In `grow:` it guards `%len > 0xFFFF_FFFF` and forces the allocation
; request to -1 (`u64::MAX`), so `fortis_alloc` reports I1003 out of memory
; instead of wrapping the 32-bit position field; the compare and select stay
; only on the cold grow path.
define internal void @ft.map_place(ptr %slots, i64 %mask, i64 %slot) {
entry:
  %h = lshr i64 %slot, 32
  %idx0 = and i64 %h, %mask
  br label %probe
probe:
  %idx = phi i64 [ %idx0, %entry ], [ %next, %probecont ]
  %off = mul i64 %idx, 8
  %p = getelementptr i8, ptr %slots, i64 %off
  %held = load i64, ptr %p, align 8
  %occupied = icmp ne i64 %held, 0
  br i1 %occupied, label %probecont, label %place
place:
  store i64 %slot, ptr %p, align 8
  ret void
probecont:
  %inc = add i64 %idx, 1
  %next = and i64 %inc, %mask
  br label %probe
}

define internal void @ft.map_insert(ptr %head, i64 %stride, ptr %hashfn) {
entry:
  %sp = getelementptr i8, ptr %head, i64 24
  %slots = load ptr, ptr %sp, align 8
  %len = load i64, ptr %head, align 8
  %sdp = getelementptr i8, ptr %head, i64 40
  %seed = load i64, ptr %sdp, align 8
  %items0 = getelementptr i8, ptr %head, i64 16
  %items = load ptr, ptr %items0, align 8
  %pos = sub i64 %len, 1
  %newoff = mul i64 %pos, %stride
  %newentry = getelementptr i8, ptr %items, i64 %newoff
  %noslots = icmp eq ptr %slots, null
  br i1 %noslots, label %maybe_build, label %have_slots
maybe_build:
  %few = icmp ule i64 %len, 16
  br i1 %few, label %done, label %build
build:
  ; gated by len > 16, so the items capacity is at least 32
  %capp = getelementptr i8, ptr %head, i64 8
  %cap = load i64, ptr %capp, align 8
  %sc = shl i64 %cap, 1
  %nbytes = mul i64 %sc, 8
  %newslots = call ptr @fortis_alloc(i64 %nbytes)
  call void @llvm.memset.p0.i64(ptr %newslots, i8 0, i64 %nbytes, i1 false)
  %newmask = sub i64 %sc, 1
  br label %buildloop
buildloop:
  %bi = phi i64 [ 0, %build ], [ %bnext, %buildstep ]
  %bmore = icmp ult i64 %bi, %len
  br i1 %bmore, label %buildbody, label %builddone
buildbody:
  %boff = mul i64 %bi, %stride
  %bentry = getelementptr i8, ptr %items, i64 %boff
  %bh = call i64 %hashfn(ptr %bentry, i64 %seed)
  %bh32 = lshr i64 %bh, 32
  %bhsh = shl i64 %bh32, 32
  %bip1 = add i64 %bi, 1
  %bslot = or i64 %bhsh, %bip1
  call void @ft.map_place(ptr %newslots, i64 %newmask, i64 %bslot)
  br label %buildstep
buildstep:
  %bnext = add i64 %bi, 1
  br label %buildloop
builddone:
  store ptr %newslots, ptr %sp, align 8
  %bmp = getelementptr i8, ptr %head, i64 32
  store i64 %newmask, ptr %bmp, align 8
  br label %done
have_slots:
  %hash = call i64 %hashfn(ptr %newentry, i64 %seed)
  %hash32 = lshr i64 %hash, 32
  %mp = getelementptr i8, ptr %head, i64 32
  %mask = load i64, ptr %mp, align 8
  %scount = add i64 %mask, 1
  %twolen = shl i64 %len, 1
  %full = icmp uge i64 %twolen, %scount
  br i1 %full, label %grow, label %putnew
grow:
  %newcount = shl i64 %scount, 1
  %gbytes = mul i64 %newcount, 8
  %toomany = icmp ugt i64 %len, 4294967295
  %gwant = select i1 %toomany, i64 -1, i64 %gbytes
  %gs = call ptr @fortis_alloc(i64 %gwant)
  call void @llvm.memset.p0.i64(ptr %gs, i8 0, i64 %gbytes, i1 false)
  %gm = sub i64 %newcount, 1
  br label %gloop
gloop:
  %gi = phi i64 [ 0, %grow ], [ %gnext, %gstep ]
  %gmore = icmp ult i64 %gi, %scount
  br i1 %gmore, label %gbody, label %gdone
gbody:
  %goff = mul i64 %gi, 8
  %gsp = getelementptr i8, ptr %slots, i64 %goff
  %gslot = load i64, ptr %gsp, align 8
  %gempty = icmp eq i64 %gslot, 0
  br i1 %gempty, label %gstep, label %gmove
gmove:
  call void @ft.map_place(ptr %gs, i64 %gm, i64 %gslot)
  br label %gstep
gstep:
  %gnext = add i64 %gi, 1
  br label %gloop
gdone:
  call void @fortis_free(ptr %slots)
  store ptr %gs, ptr %sp, align 8
  store i64 %gm, ptr %mp, align 8
  br label %putnew
putnew:
  %uslots = phi ptr [ %slots, %have_slots ], [ %gs, %gdone ]
  %umask = phi i64 [ %mask, %have_slots ], [ %gm, %gdone ]
  %uhsh = shl i64 %hash32, 32
  %uslot = or i64 %uhsh, %len
  call void @ft.map_place(ptr %uslots, i64 %umask, i64 %uslot)
  br label %done
done:
  ret void
}

define internal void @ft.map_remove(ptr %head, i64 %pos) {
entry:
  %sp = getelementptr i8, ptr %head, i64 24
  %slots = load ptr, ptr %sp, align 8
  %none = icmp eq ptr %slots, null
  br i1 %none, label %done, label %scan
scan:
  %mp = getelementptr i8, ptr %head, i64 32
  %mask = load i64, ptr %mp, align 8
  %scount = add i64 %mask, 1
  %want = add i64 %pos, 1
  br label %sloop
sloop:
  %si = phi i64 [ 0, %scan ], [ %snext, %sstep ]
  %smore = icmp ult i64 %si, %scount
  br i1 %smore, label %sbody, label %done
sbody:
  %soff = mul i64 %si, 8
  %ssp = getelementptr i8, ptr %slots, i64 %soff
  %slot = load i64, ptr %ssp, align 8
  %low = and i64 %slot, 4294967295
  %hit = icmp eq i64 %low, %want
  br i1 %hit, label %bsstart, label %sstep
sstep:
  %snext = add i64 %si, 1
  br label %sloop
bsstart:
  %jstart0 = add i64 %si, 1
  %jstart = and i64 %jstart0, %mask
  br label %bsloop
bsloop:
  %hole = phi i64 [ %si, %bsstart ], [ %hole2, %bsnext ]
  %j = phi i64 [ %jstart, %bsstart ], [ %jnextm, %bsnext ]
  %joff = mul i64 %j, 8
  %jsp = getelementptr i8, ptr %slots, i64 %joff
  %jslot = load i64, ptr %jsp, align 8
  %jempty = icmp eq i64 %jslot, 0
  br i1 %jempty, label %bsdone, label %bscheck
bscheck:
  %jh32 = lshr i64 %jslot, 32
  %jhome = and i64 %jh32, %mask
  %dj = sub i64 %j, %jhome
  %djw = and i64 %dj, %mask
  %dh = sub i64 %hole, %jhome
  %dhw = and i64 %dh, %mask
  %moveit = icmp uge i64 %djw, %dhw
  br i1 %moveit, label %move, label %bsnext
move:
  %hoff = mul i64 %hole, 8
  %hsp = getelementptr i8, ptr %slots, i64 %hoff
  store i64 %jslot, ptr %hsp, align 8
  br label %bsnext
bsnext:
  %hole2 = phi i64 [ %j, %move ], [ %hole, %bscheck ]
  %jnext = add i64 %j, 1
  %jnextm = and i64 %jnext, %mask
  br label %bsloop
bsdone:
  %finaloff = mul i64 %hole, 8
  %finalp = getelementptr i8, ptr %slots, i64 %finaloff
  store i64 0, ptr %finalp, align 8
  br label %sfloop
sfloop:
  %fi = phi i64 [ 0, %bsdone ], [ %fnext, %fstep ]
  %fmore = icmp ult i64 %fi, %scount
  br i1 %fmore, label %fbody, label %done
fbody:
  %foff = mul i64 %fi, 8
  %fsp = getelementptr i8, ptr %slots, i64 %foff
  %fslot = load i64, ptr %fsp, align 8
  %fempty = icmp eq i64 %fslot, 0
  br i1 %fempty, label %fstep, label %fdec
fdec:
  %flow = and i64 %fslot, 4294967295
  %greater = icmp ugt i64 %flow, %want
  br i1 %greater, label %fsub, label %fstep
fsub:
  %fnew = sub i64 %fslot, 1
  store i64 %fnew, ptr %fsp, align 8
  br label %fstep
fstep:
  %fnext = add i64 %fi, 1
  br label %sfloop
done:
  ret void
}

define internal ptr @ft.list_new(i64 %n, i64 %size) {
  %head = call ptr @fortis_alloc(i64 24)
  %bytes = mul i64 %n, %size
  %items = call ptr @fortis_alloc(i64 %bytes)
  store i64 %n, ptr %head, align 8
  %cap = getelementptr i8, ptr %head, i64 8
  store i64 %n, ptr %cap, align 8
  %at = getelementptr i8, ptr %head, i64 16
  store ptr %items, ptr %at, align 8
  ret ptr %head
}

define internal ptr @ft.list_push(ptr %head, i64 %size) {
entry:
  %n = load i64, ptr %head, align 8
  %capp = getelementptr i8, ptr %head, i64 8
  %cap = load i64, ptr %capp, align 8
  %itemsp = getelementptr i8, ptr %head, i64 16
  %items = load ptr, ptr %itemsp, align 8
  %off = mul i64 %n, %size
  %full = icmp sge i64 %n, %cap
  br i1 %full, label %grow, label %done
grow:
  %twice = shl i64 %cap, 1
  %tiny = icmp slt i64 %twice, 4
  %room = select i1 %tiny, i64 4, i64 %twice
  %bytes = mul i64 %room, %size
  %new = call ptr @fortis_alloc(i64 %bytes)
  call void @llvm.memcpy.p0.p0.i64(ptr %new, ptr %items, i64 %off, i1 false)
  call void @fortis_free(ptr %items)
  store ptr %new, ptr %itemsp, align 8
  store i64 %room, ptr %capp, align 8
  br label %done
done:
  %now = phi ptr [ %items, %entry ], [ %new, %grow ]
  %count = add i64 %n, 1
  store i64 %count, ptr %head, align 8
  %at = getelementptr i8, ptr %now, i64 %off
  ret ptr %at
}

define internal ptr @ft.arena_open(ptr %rec, i64 %cap, ptr %label) {
  call void @ft.arena_close(ptr %rec)
  %last = load i64, ptr @ft.arena_last, align 8
  %id = add i64 %last, 1
  store i64 %id, ptr @ft.arena_last, align 8
  %prev = load ptr, ptr @ft.arena_top, align 8
  store i64 %id, ptr %rec, align 1
  %p1 = getelementptr i8, ptr %rec, i64 8
  store ptr %prev, ptr %p1, align 1
  %p2 = getelementptr i8, ptr %rec, i64 16
  store i64 %cap, ptr %p2, align 1
  %p3 = getelementptr i8, ptr %rec, i64 24
  store ptr null, ptr %p3, align 1
  %p4 = getelementptr i8, ptr %rec, i64 32
  store ptr %label, ptr %p4, align 1
  %p5 = getelementptr i8, ptr %rec, i64 40
  store i64 0, ptr %p5, align 1
  store ptr %rec, ptr @ft.arena_top, align 8
  %h = inttoptr i64 %id to ptr
  ret ptr %h
}

define internal ptr @ft.arena_find(ptr %h) {
entry:
  %want = ptrtoint ptr %h to i64
  %top = load ptr, ptr @ft.arena_top, align 8
  br label %look
look:
  %at = phi ptr [ %top, %entry ], [ %prev, %next ]
  %end = icmp eq ptr %at, null
  br i1 %end, label %done, label %ask
ask:
  %id = load i64, ptr %at, align 1
  %same = icmp eq i64 %id, %want
  br i1 %same, label %done, label %next
next:
  %pp = getelementptr i8, ptr %at, i64 8
  %prev = load ptr, ptr %pp, align 1
  br label %look
done:
  ret ptr %at
}

define internal ptr @ft.arena_block(ptr %rec, i64 %bytes, ptr %release) {
  %size = add i64 %bytes, 16
  %p = call ptr @fortis_alloc(i64 %size)
  %headp = getelementptr i8, ptr %rec, i64 24
  %head = load ptr, ptr %headp, align 1
  store ptr %head, ptr %p, align 8
  %r = getelementptr i8, ptr %p, i64 8
  store ptr %release, ptr %r, align 8
  store ptr %p, ptr %headp, align 1
  %items = getelementptr i8, ptr %p, i64 16
  ret ptr %items
}

define internal void @ft.arena_close(ptr %rec) {
entry:
  %id = load i64, ptr %rec, align 1
  %shut = icmp eq i64 %id, 0
  br i1 %shut, label %out, label %open
open:
  store i64 0, ptr %rec, align 1
  %pp = getelementptr i8, ptr %rec, i64 8
  %prev = load ptr, ptr %pp, align 1
  store ptr %prev, ptr @ft.arena_top, align 8
  %headp = getelementptr i8, ptr %rec, i64 24
  %head = load ptr, ptr %headp, align 1
  br label %walk
walk:
  %block = phi ptr [ %head, %open ], [ %next, %freed ]
  %end = icmp eq ptr %block, null
  br i1 %end, label %out, label %one
one:
  %next = load ptr, ptr %block, align 8
  %rp = getelementptr i8, ptr %block, i64 8
  %release = load ptr, ptr %rp, align 8
  %plain = icmp eq ptr %release, null
  br i1 %plain, label %freed, label %drop
drop:
  %items = getelementptr i8, ptr %block, i64 16
  call void %release(ptr %items)
  br label %freed
freed:
  call void @fortis_free(ptr %block)
  br label %walk
out:
  ret void
}

define internal i64 @ft.cell_open(ptr %state) {
  %box = call ptr @fortis_alloc(i64 32)
  call void @llvm.memset.p0.i64(ptr %box, i8 0, i64 32, i1 false)
  store ptr %state, ptr %box, align 8
  %addr = call i64 @fortis_cell_open(ptr %box)
  ret i64 %addr
}

define internal void @ft.cell_append(ptr %queue, ptr %letter) {
  %head = getelementptr i8, ptr %queue, i64 8
  %last = getelementptr i8, ptr %queue, i64 16
  %tail = load ptr, ptr %last, align 8
  %empty = icmp eq ptr %tail, null
  %link = select i1 %empty, ptr %head, ptr %tail
  store ptr %letter, ptr %link, align 8
  store ptr %letter, ptr %last, align 8
  ret void
}

define internal void @ft.cell_work(ptr %box) {
entry:
  %head = getelementptr i8, ptr %box, i64 8
  %last = getelementptr i8, ptr %box, i64 16
  %busy = getelementptr i8, ptr %box, i64 24
  br label %walk
walk:
  %letter = load ptr, ptr %head, align 8
  %none = icmp eq ptr %letter, null
  br i1 %none, label %out, label %run
run:
  %next = load ptr, ptr %letter, align 8
  store ptr %next, ptr %head, align 8
  %drained = icmp eq ptr %next, null
  %old = load ptr, ptr %last, align 8
  %tail = select i1 %drained, ptr null, ptr %old
  store ptr %tail, ptr %last, align 8
  %code_at = getelementptr i8, ptr %letter, i64 8
  %code = load ptr, ptr %code_at, align 8
  store i8 1, ptr %busy, align 8
  call void %code(ptr %box, ptr %letter)
  store i8 0, ptr %busy, align 8
  call void @fortis_free(ptr %letter)
  br label %walk
out:
  ret void
}

define internal void @ft.cell_post(ptr %box, ptr %letter) {
  call void @ft.cell_append(ptr %box, ptr %letter)
  %at = getelementptr i8, ptr %box, i64 24
  %held = load i8, ptr %at, align 8
  %busy = icmp ne i8 %held, 0
  br i1 %busy, label %out, label %work
work:
  call void @ft.cell_work(ptr %box)
  br label %out
out:
  ret void
}

; Delivers or discards the letters of a finished deal one level above its body.
define internal void @ft.cell_settle(ptr %head, i1 %commit) {
entry:
  %depth = load i32, ptr @fortis_depth, align 4
  %above = sub i32 %depth, 1
  store i32 %above, ptr @fortis_depth, align 4
  br label %walk
walk:
  %letter = phi ptr [ %head, %entry ], [ %next, %drop ], [ %next, %put ]
  %none = icmp eq ptr %letter, null
  br i1 %none, label %out, label %one
one:
  %next = load ptr, ptr %letter, align 8
  store ptr null, ptr %letter, align 8
  br i1 %commit, label %send, label %drop
send:
  %addr_at = getelementptr i8, ptr %letter, i64 16
  %addr = load i64, ptr %addr_at, align 8
  %box = call ptr @fortis_cell_get(i64 %addr)
  %gone = icmp eq ptr %box, null
  br i1 %gone, label %stop, label %put
stop:
  %site = load i32, ptr @ft.cell_stopped, align 8
  call void @fortis_trap(i32 %site, ptr @fortis_site_table, i64 0, i64 0)
  unreachable
put:
  call void @ft.cell_post(ptr %box, ptr %letter)
  br label %walk
drop:
  %code_at = getelementptr i8, ptr %letter, i64 8
  %code = load ptr, ptr %code_at, align 8
  call void %code(ptr null, ptr %letter)
  call void @fortis_free(ptr %letter)
  br label %walk
out:
  store i32 %depth, ptr @fortis_depth, align 4
  ret void
}

; Works through the letters, frees the mailbox, and hands the state over; null
; when the cell has already stopped.
define internal ptr @ft.cell_close(i64 %addr) {
  %box = call ptr @fortis_cell_get(i64 %addr)
  %gone = icmp eq ptr %box, null
  br i1 %gone, label %out, label %live
live:
  call void @ft.cell_work(ptr %box)
  %same = call ptr @fortis_cell_close(i64 %addr)
  %state = load ptr, ptr %box, align 8
  call void @fortis_free(ptr %box)
  ret ptr %state
out:
  ret ptr null
}

define internal void @ft.put_cause(ptr %sink, i64 %cause) {
entry:
  %code = lshr i64 %cause, 48
  %raw = lshr i64 %cause, 24
  %site = and i64 %raw, 16777215
  %from = and i64 %cause, 16777215
  %count = load i64, ptr @ft.cause_count, align 8
  %known = icmp ult i64 %site, %count
  br i1 %known, label %placed, label %unplaced
placed:
  %p = getelementptr ptr, ptr @ft.cause_lines, i64 %site
  %line = load ptr, ptr %p, align 8
  call void @ft.put(ptr %sink, ptr %line)
  br label %ask
unplaced:
  %named = icmp uge i64 %code, 32768
  br i1 %named, label %unknown, label %reason
reason:
  %q = getelementptr ptr, ptr @ft.cause_names, i64 %code
  %name = load ptr, ptr %q, align 8
  call void @ft.put(ptr %sink, ptr %name)
  br label %ask
unknown:
  call void @ft.put_bytes(ptr %sink, ptr @ft.unknown_fault, i64 27)
  br label %ask
ask:
  %received = icmp ne i64 %from, 0
  %index = sub i64 %from, 1
  %inside = icmp ult i64 %index, %count
  %both = and i1 %received, %inside
  br i1 %both, label %tail, label %done
tail:
  %r = getelementptr ptr, ptr @ft.received_lines, i64 %index
  %more = load ptr, ptr %r, align 8
  call void @ft.put(ptr %sink, ptr %more)
  br label %done
done:
  ret void
}
"#;

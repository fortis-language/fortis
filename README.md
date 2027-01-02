<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/fortis-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/fortis-logo-light.svg">
    <img alt="Fortis" src="assets/fortis-logo-light.svg" width="320">
  </picture>
</p>

<p align="center">
  <a href="https://discord.gg/gCNUeMjNHj">
    <img alt="Join Fortis on Discord" src="https://img.shields.io/badge/Discord-Join%20Community-5865F2?style=for-the-badge&amp;logo=discord&amp;logoColor=white">
  </a>
  <a href="https://www.reddit.com/r/fortis_language/">
    <img alt="Join r/fortis_language on Reddit" src="https://img.shields.io/badge/Reddit-r%2Ffortis__language-FF4500?style=for-the-badge&amp;logo=reddit&amp;logoColor=white">
  </a>
  <a href="COPYRIGHT">
    <img alt="License: MIT or Apache-2.0" src="https://img.shields.io/badge/License-MIT%20%2F%20Apache--2.0-241820?style=for-the-badge">
  </a>
</p>

A statically typed language that compiles to native code, with no garbage collector and no lifetime annotations.

```text
use std::io;

struct Shortage {
    missing as int;
}

withdraw(balance as int, amount as int) as int ~ Shortage {
    if amount > balance {
        return ~Shortage { missing = amount - balance };
    }
    return balance - amount;
}

main() {
    for amount in [30, 500] {
        match withdraw(100, amount) {
            left as int => io::print("left: {left}"),
            ~s as Shortage => io::print("short by {s::missing}"),
        };
    }
}
```

```text
left: 70
short by 400
```

- **Memory is managed at compile time.** Every value has one owner, and the compiler decides where it is freed. Using a value after it has moved is a compile error.
- **Costs are written in the code.** Assignment moves a value; a copy is an explicit `.copy()`. A function marked `no_alloc` is rejected if its body allocates.
- **Failures are part of the type.** `int ~ Shortage` is either an `int` or a `Shortage`, and the result cannot be used as an `int` until the failure is handled.
- **Overflow and division by zero do not pass silently.** The program stops with an error code and the line where it happened.

## Install

Windows x86-64, in PowerShell:

```powershell
irm https://github.com/fortis-language/fortis/releases/latest/download/install.ps1 | iex
```

Linux x86-64 with glibc 2.35 or newer:

```sh
curl --proto '=https' --tlsv1.2 -LsSf https://github.com/fortis-language/fortis/releases/latest/download/install.sh | sh
```

`fortis build` also needs a system linker: the Visual Studio C++ tools on Windows, `cc` on Linux.

`fortis update` installs the latest release.

## Use

Save the program above as `hello.ft`.

| Command | Result |
|---|---|
| `fortis run hello.ft` | runs the program |
| `fortis build hello.ft` | writes a native executable |
| `fortis check hello.ft` | reports errors without running |
| `fortis --explain E5001` | explains a diagnostic code |

## Help

Ask questions on [Discord](https://discord.gg/gCNUeMjNHj) or [Reddit](https://www.reddit.com/r/fortis_language/). Report defects in the [issues](https://github.com/fortis-language/fortis/issues).

Building the compiler from source and sending changes is described in [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.

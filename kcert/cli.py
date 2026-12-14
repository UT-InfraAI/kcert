"""The ``kcert`` console script. Subcommands: ``doctor`` (see :mod:`kcert.doctor`)."""
from __future__ import annotations

import sys

USAGE = (
    "usage: kcert [--version] <command>\n"
    "  kcert doctor [--json] [--strict] [--require-gpu] [--profile PROFILE] [--pins PINS]"
)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] in ("-h", "--help"):
        print(USAGE)
        return 0 if args else 2
    if args[0] in ("-V", "--version"):
        from kcert import __version__
        print(f"kcert {__version__}")
        return 0
    if args[0] == "doctor":
        from kcert.doctor import main as doctor
        return doctor(args[1:])
    print(f"kcert: unknown command {args[0]!r}\n{USAGE}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())

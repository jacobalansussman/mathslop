"""Extract one research bundle to a new directory. Python 3.10+."""
import argparse
import base64
import hashlib
import json
import lzma
import re
from pathlib import Path


def unpack(bundle: Path, output: Path) -> None:
    files = json.loads(bundle.read_text(encoding="utf-8"))["files"]
    contents = {}
    for name, item in files.items():
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.+-]*", name):
            raise ValueError(f"Unexpected file name {name!r}")
        if isinstance(item, str):
            data = item.encode("utf-8")
        else:
            if "utf8" in item:
                data = item["utf8"].encode("utf-8")
            else:
                data = lzma.decompress(base64.b64decode(item["xz_base64"], validate=True))
            if hashlib.sha256(data).hexdigest() != item["sha256"]:
                raise ValueError(f"Digest mismatch for {name}")
        contents[name] = data
    output.mkdir(exist_ok=False)
    for name, data in contents.items():
        with (output / name).open("xb") as stream:
            stream.write(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    unpack(args.bundle, args.output)

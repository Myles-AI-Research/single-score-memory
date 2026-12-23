"""Fetch the pinned, unmodified JMLR style for a local build."""
from pathlib import Path
from urllib.request import urlopen
from hashlib import sha256
from build import STYLE_SHA, STYLE_URL, verify_style

def main():
    folder = Path(__file__).resolve().parent
    dest = folder / "jmlr2e.sty"
    if not dest.exists():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read()
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Downloaded style failed SHA-256. No file was created.")
        with dest.open("xb") as stream:
            stream.write(data)
    verify_style(folder)
    print("Verified official JMLR style", STYLE_SHA)

if __name__ == "__main__":
    main()

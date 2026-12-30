# Rebuild the preprint

[The source](paper.tex) uses the official JMLR preprint style. The paper is an independent manuscript. The choice of style does not imply journal submission, acceptance or endorsement. The reference build used Python 3.12, Tectonic 0.17.0 and [these packages](requirements-build.txt).

## Build from the public package

Use a clean extracted copy with Python 3.11 or newer and [Tectonic](https://tectonic-typesetting.github.io/) on PATH. In a separate build environment, from the directory containing the source, run

```sh
python -m pip install -r requirements-build.txt
python -B get_style.py
python -B build.py
python -B check_pdf.py
```

[The style fetcher](get_style.py) downloads one [official file](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) only when it is absent. To supply it manually, save those exact bytes as `jmlr2e.sty` next to the source. Preserve LF line endings. The script checks the digest and leaves existing files in place. Tectonic may fetch TeX components on first use. With the style present and TeX cache populated, run `python -B build.py --cached` offline.

The build uses a fresh temporary directory and replaces paper.pdf only after compilation and diagnostic checks. To keep the published PDF unchanged, use `python -B build.py --output rebuilt.pdf` and `python -B check_pdf.py rebuilt.pdf`. If unset, SOURCE_DATE_EPOCH defaults to 1797984000. Different TeX bundles or engine versions can change the PDF bytes. Check the release manifest on an untouched copy. Inspect all 20 pages and the links as well. The automated tests cannot establish mathematical correctness.

## Sources and notices

The [style at commit f413f63](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) has SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The release omits the style file. It retains its upstream notices and terms. [STYLE-LICENSE](STYLE-LICENSE) preserves the MIT notice for the AI4Math 2.0 starter and helpers. The build script sets a fixed default timestamp. The paper, original project code and other material have the separate terms set out in [README](README.md).

For comparison, the [previous source](paper.typ) is unchanged. Its [original build environment and scripts](https://github.com/Myles-AI-Research/single-score-memory/tree/v1.1.0) apply to that edition only.

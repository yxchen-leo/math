# Manuscript editions

[Papers](Manuscripts.md) · [All results](../CONTENTS.md) · [Source manifest](manuscripts.json) · [Proof scope](Verification.md)

The [paper catalogue](Manuscripts.md) lists 79 reading copies. Open the linked record for the exact claim and its provenance. Fifteen manuscripts have independent repositories with fixed source revisions. Their PDFs, licenses and original notices are preserved in each result directory. A source snapshot can postdate the release. The snapshot for Pollock is retained for reference only.

The [ballistic deposition manuscript](../preprints/ballistic-deposition/paper.pdf) now links directly to the [programs and execution records](../preprints/ballistic-deposition/sources.md) in this collection. Its [edition history](../preprints/ballistic-deposition/credits.md) identifies the original revision and PDF digest.

## Rebuilding a paper

Use Python 3.11 or newer. The [rebuild tool](../tools/papers.py) checks each named input against the [manifest](manuscripts.json), copies its directory structure to temporary storage, runs the selected renderer and compares the result with `paper.pdf`. The checkout and its PDFs stay unchanged. Review the renderers before running them, as several editions use Python code from this repository.

Install the optional Python dependencies with `python -m pip install -r tools/paper-requirements.txt`. Make Tectonic and Poppler's `pdftoppm` available on PATH. The reference run used Tectonic 0.17.0 and Poppler 26.11.0. Tectonic needs a populated package cache or network access for its first run. For an offline run add `--only-cached`.

From the repository root, pass any name from the first level of the manifest, or use `--all`.

```sh
python tools/papers.py oeis-a279609-rh
python tools/papers.py ballistic-deposition dyadic-four-cycles
python tools/papers.py --all --only-cached
```

- **TeX**. The entry point is relative to its result directory. Keep `sections/`, `figures/` and the other listed subdirectories intact. The five entries with an `after` field run a second pass with `bookmarks.py`. Two other entries regenerate their figures with `grid.py` or `spectrum_figure.py`.
- **Python**. The A307804 volume runs `make.py`. The Erdős 137 volume runs `font.py` followed by `longbook137.py`. Their renderers read installed fonts from `MATH_FONT_DIR`, defaulting to the Windows Fonts folder. A307804 uses Microsoft YaHei, Cambria and Consolas. Erdős 137 uses Noto Serif SC and Noto Sans SC variable fonts, Cambria, Segoe UI and Consolas. The exact filenames appear in the renderers. Font files are not distributed.
- **Reading copies**. The two A000009 volumes have an original source file and a separate `reading.tex` for layout. The original mathematical statements and the available notes remain accessible.
- **Snapshot**. The Pollock file is checked against its recorded digest without recompiling the paper or running a proof. No Pollock code is imported by the central Lean project.

## What the comparison checks

Every rebuilt PDF must have the recorded page count. If it has the saved SHA-256, the tool reports `identical`. Otherwise it compares extracted text page by page after removing whitespace and requires a pixel match of each grayscale rendering. The long side is 600 pixels, or 992 for the two A000009 reading copies. PDF metadata, installed fonts and TeX packages can affect the output. A difference should be inspected before replacing any snapshot.

An edition check concerns the text and appearance of the listed pages. The proof status and any computational or mathematical assumptions are recorded separately for each result. Source headers and [notices](../notices/README.md) retain the original attribution.

## 中文说明

[论文目录](Manuscripts.md)中的标题进入成果页，可以查看原题、署名、论文和核验边界。每篇论文的文件清单都写在 [manuscripts.json](manuscripts.json)。`entry` 是编译入口，`after` 是书签或页眉处理步骤。两份 A000009 阅读版同时保留原 TeX 文件。

在根目录运行 `python tools/papers.py 成果目录名`，程序在临时目录排版，逐页比较文本和渲染。带 `--all` 的命令处理全部 79 份，其中 78 份可重建，共 1,027 页。Pollock 的 15 页只核对存档。复建结果与数学证明、Lean 核验、外部登记分别记录。

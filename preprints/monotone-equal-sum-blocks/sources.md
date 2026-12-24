# Equal-length equal-sum blocks with monotone multiplicities

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 计算材料

[浏览计算目录](computation/) · 4 个文件

已用 [`checks/verify.py`](computation/checks/verify.py) 重算 $3\le K\le12$，并与所附参考结果逐档比较。在 $K=12$ 时，267,225 个待验情形均获得整数见证。

在 `computation/` 下执行 `python checks/verify.py`，需要 C 编译器。若使用 Windows 版 Lean 的 Clang，请使用 `--cc clang --lean-sysroot <Lean安装目录>`。

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`checks/mxenum.c`](computation/checks/mxenum.c)
- [`checks/mxwitness.c`](computation/checks/mxwitness.c)
- [`checks/verify.py`](computation/checks/verify.py)

### 数据及其他文件

- [`checks/results.json`](computation/checks/results.json)

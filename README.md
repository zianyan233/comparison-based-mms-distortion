# Exact Distortion and Query Complexity Bounds for Comparison-Based Fair Division

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963154.svg)](https://doi.org/10.5281/zenodo.24963154)

Companion manuscript, exact rational verification suite, and end-to-end Lean 4 formalization for:

> **Exact Distortion and Query Complexity Bounds for Comparison-Based Fair Division**  
> Yuanhongde Wang (ORCID [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))

## Main results

1. **Threshold & Row-Mixing Transfer (`CompMMS`)**: Transfers absolute cardinal maximin share (MMS) bounds to full-ranking deterministic distortion for both chores and goods, yields exact distortion $1$ for $n=2$ across all item counts $m$ (`CompMMS.TwoAgents`), establishes the finite chore reduction $\sup_m D_{n,m} = D_{n,n^{2n}}$ (`CompMMS.FiniteSizeReduction`), and links comparison lower bounds to the underlying cardinal impossibility gap.
2. **Exact Three-Agent Distortion & Goods–Chores Separation (`CompMMS.LowerCerts`, `scripts/verify.py`)**: Determines $D_{3,m} = D_{3,m}^g = 1$ for $m \le 8$, $D_{3,9} = 44/43$ for chores, and $D_{3,9}^g = 40/39$ for goods under reciprocal loss, yielding a strict $40/39 - 44/43 = 4/1677$ goods–chores separation at $(n,m) = (3,9)$. Also establishes a $21/20$ lower bound for $(4,11)$ goods.
3. **Exact Optimal Distortion on the $(4,11)$ SODA 2027 Ranking Class (`CompMMS.V2Class`)**: Proves that the strict ranking class $R_{\mathrm{v2}}$ used in the $(4,11)$ chore lower bound has optimal deterministic full-ranking distortion *exactly* $31/30$, certified by an eight-inequality dual.
4. **Comparison-Query Complexity for Chore PROP1 & EF1 (`CompMMS.QueryComplexity`)**: Gives an explicit comparison tree using $\le \lceil \log_2 m \rceil + 2$ queries for $n=2$ chore EF1 (and PROP1), matching logarithmic lower bounds up to an additive constant, and proves a deterministic comparison-tree depth lower bound $\frac{n}{2}\log_2 t - \log_2(2n\sqrt{nt-1})$ for $m \ge 2(nt-1)$, $t \ge 1$ (giving $\Omega(n \log(m/n))$ and $n - 1 - \log_2(2n\sqrt{n-1})$ at $t=1$).

## Repository layout

- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf`: LaTeX manuscript and compiled 11-page PDF.
- `scripts/verify.py`, `scripts/results.txt`: Exact integer/rational Python verification script (polyhedral vertex-and-cut certificates for $(3,8)$ and $(3,9)$, $23^4 = 279{,}841$-profile $\pm 1$ grid, $K=10^8$ strict common-ranking simulation, and $3^{10}=59{,}049$ five-item ternary verification) and reference output.
- `lean/EndToEnd.lean`: Standalone Lean 4.36.0 + Mathlib formalization (5,267 lines, 96 public top-level theorems).
- `lean/end_to_end_verification.log`, `lean/END_TO_END_AUDIT.md`: Complete `#print axioms` verification log and honest scope audit.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `BUILD_STATUS.txt`: Citation metadata, MIT/CC-BY-4.0 licensing, and build record.

## Reproducing verification

### Exact Python verification
```bash
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

### Lean 4 formalization
From a Mathlib workspace matching Lean `4.36.0`:
```bash
lake env lean -DwarningAsError=true lean/EndToEnd.lean
```

### LaTeX manuscript
```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## License

- Source code and verification artifacts: [MIT](LICENSE)
- Manuscript text and documentation: CC-BY-4.0 (see [CITATION.cff](CITATION.cff))

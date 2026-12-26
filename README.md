# A uniform quadratic improvement for directed Ramsey numbers

Zenodo: [doi:10.5281/zenodo.24726087](https://doi.org/10.5281/zenodo.24726087) (all versions).

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Summary
We prove the uniform quadratic upper bound $k(a, 3) \le a^2 - a + 2$ for every integer $a \ge 6$ (answering Remark 14 of Orden, 2026), yielding $39 \le k(7, 3) \le 44$, $k(8, 3) \le 58$, and $k(9, 3) \le 74$:
- **Degree-constrained cut lemma (Lemma 2.3):** Under $\Delta_{\mathrm{tot}}(D[X]) \le 2 a - 4$, $e(A, X) \ge 2|X| - 4 a + 4$ for $|A| = a - 2$.
- **31-vertex degree obstruction (Lemma 3.3):** Every 31-vertex graph in $\mathcal{F}_6$ has minimum total degree at least $9$, resolving $k(7, 3) \le 44$ and launching the elementary induction for all $a \ge 8$.
- **Finite regularity reproduction:** Independent exhaustive enumeration and SAT/DRUP verification of Orden's 14-vertex regularity lemma.

## Contents
- `main.tex`, [`main.pdf`](main.pdf) — manuscript source and compiled PDF
- `figures/` — three vector PDF figures
- `verify_regularity.py`, `explore.py`, `audit.py`, `independent_audit.py` — standalone verification scripts
- `results/` — saved outputs of the verification scripts
- `certificate_data/` — the fixed-base SAT encoding (`regularity14_fixedbase.cnf`), its DRUP certificate (`regularity14_fixedbase.drup`) and the independent replay records written by `independent_audit.py`
- `LICENSE`, `SHA256SUMS`

## Reproducing checks
```bash
python verify_regularity.py --classify8
python verify_regularity.py --enumerate
python audit.py cuts
python audit.py arithmetic
python audit.py witnesses
python independent_audit.py
pdflatex main.tex && pdflatex main.tex
```

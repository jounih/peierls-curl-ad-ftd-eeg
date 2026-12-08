# Gauge-Invariant Pure-Phase Peierls Curl and Cross-Timescale Non-Abelian Commutators for Resting-State EEG in Alzheimer's Disease and Frontotemporal Dementia

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24972222.svg)](https://doi.org/10.5281/zenodo.24972222)

Standalone 18-page preprint, 4 vector figures, verification suite (`verify_paper.py`), and zero-Mathlib Lean 4.36.0 formalization (`SinglePortChiralityCensorship.lean`, 16 theorems, zero `sorry`, standard core axioms only) auditing directed EEG/ECoG operators across OpenNeuro `ds004504`, `ds005574`, and `ds004902`.

- **Preprint PDF:** [`main.pdf`](main.pdf)
- **Zenodo Archive (v2.0.0):** [10.5281/zenodo.24972222](https://zenodo.org/records/24972222) (Concept DOI: `10.5281/zenodo.24972221`)

## Reproducibility

Run the standalone verification checks:

```bash
python3 -B -W error verify_paper.py --check-lean
lean -DwarningAsError=true SinglePortChiralityCensorship.lean
```

To rebuild the PDF from LaTeX source:

```bash
pdflatex main && pdflatex main && pdflatex main
```

## License

Code and scripts are released under the [MIT License](LICENSE). The manuscript (`main.tex`, `main.pdf`) and figures are distributed under CC-BY-4.0 (matching the Zenodo record).

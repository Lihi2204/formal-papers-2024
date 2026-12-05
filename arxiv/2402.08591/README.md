# Nonlinear Maccone–Pati Uncertainty Principle (`arXiv:2402.08591v1`)

Lean 4 formalization of K. Mahesh Krishna, *Nonlinear Maccone-Pati Uncertainty Principle* (`arXiv:2402.08591v1`, `MACCONE-PATI.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies between the printed statements in K. Mahesh Krishna, *Nonlinear Maccone-Pati Uncertainty Principle* (`arXiv:2402.08591v1`, `MACCONE-PATI.tex`) and the corresponding machine-checked theorems in `Papers/arxiv_2402_08591/`. Both discrepancies are accompanied by compiling counterexamples in [`Papers/arxiv_2402_08591/Errata.lean`](Papers/arxiv_2402_08591/Errata.lean).

---

### 1. Sign Pairing in the Second Maccone–Pati Inequality (`MACCONE-PATI.tex`, Section 1, line 123)

- **Printed statement (`MACCONE-PATI.tex`, lines 120–125)**: For self-adjoint operators $A : \mathcal{D}(A) \to \mathcal{H}$ and $B : \mathcal{D}(B) \to \mathcal{H}$, unit vector $h \in \mathcal{D}(A) \cap \mathcal{D}(B)$, and unit vector $k \in \mathcal{H}$ with $\langle h, k \rangle = 0$, the preprint prints
  $$\Delta_h(A)^2 + \Delta_h(B)^2 \ge -i\langle [A, B]h, h \rangle + |\langle (A + iB)h, k \rangle|^2.$$
- **Note**: Expanding $\|u \pm i v\|^2 = \|u\|^2 + \|v\|^2 \mp 2\,\mathrm{Im}\langle u, v \rangle$ for the centered vectors $u = Ah - \langle Ah, h \rangle h$ and $v = Bh - \langle Bh, h \rangle h$, and using $\langle [A, B]h, h \rangle = -2i\,\mathrm{Im}\langle Ah, Bh \rangle$, gives
  $$\|u \pm i v\|^2 = \Delta_h(A)^2 + \Delta_h(B)^2 - \mathrm{Re}\bigl(\pm i\langle [A, B]h, h \rangle\bigr).$$
  Thus $+i\langle [A, B]h, h \rangle$ pairs with $|\langle (A + iB)h, k \rangle|^2$, whereas $-i\langle [A, B]h, h \rangle$ pairs with $|\langle (A - iB)h, k \rangle|^2$.
- **Counterexample (`Errata.lean`, `maccone_pati_second_sign_counterexample`)**: On $\mathbb{C}^2 = \mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ 2)$ with Pauli matrices $A = \sigma_x = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, $B = \sigma_y = \bigl(\begin{smallmatrix} 0 & -i \\ i & 0 \end{smallmatrix}\bigr)$, $h = e_1$, and $k = e_0$, we have $\Delta_h(A)^2 + \Delta_h(B)^2 = 2$, whereas $\mathrm{Re}(-i\langle [A, B]h, h \rangle) + |\langle (A + iB)h, k \rangle|^2 = 2 + 4 = 6 > 2$.
- **Formalized repair (`HilbertUncertainty.lean`)**: Both valid branches are proved in `maccone_pati_second_plus` and `maccone_pati_second_minus`.

---

### 2. Parameter Condition $a + b = 1$ in the Pointed-Lipschitz Corollaries (`MACCONE-PATI.tex`, Corollaries 2.3, 2.7, and 2.9, lines 215, 253, and 286)

- **Printed statement (`MACCONE-PATI.tex`, lines 214–228, 252–258, 285–291)**: For maps $A : \mathcal{M} \to X$, $B : \mathcal{N} \to X$, $x \in \mathcal{M} \cap \mathcal{N}$, scalars $a, b \in \mathbb{C}$ satisfying $a + b = 1$, and $\phi \in X^\#$ (`LipZeroMap X 0 ℂ`) with $\|\phi\|_{\mathrm{Lip}_0} \le 1$ and $\phi(x) = 0$, the preprint asserts lower bounds involving both $|\phi((A + B)x)|^p$ and $|\phi((A - B)x)|^p$ in terms of $\Delta_x(A, a)^p + \Delta_x(B, b)^p$.
- **Note**: In the linear-functional proof (`MACCONE-PATI.tex`, lines 203–206), linearity together with $\phi(x) = 0$ gives both $\phi((A + B)x - (a + b)x) = \phi((A + B)x)$ and $\phi((A - B)x - (a - b)x) = \phi((A - B)x)$. For a general nonlinear map $\phi \in X^\#$ with $\phi(0) = 0$ and $\phi(x) = 0$, the condition $a + b = 1$ yields $(a + b)x = x$, so $|\phi((A + B)x)| = |\phi((A + B)x) - \phi(x)| \le \|(A + B)x - (a + b)x\|$, which suffices for Corollary 2.11 (`nonlinear_maccone_pati_banach_lipZero`) where only $|\phi((A + B)x)|$ appears. However, $a + b = 1$ does not constrain $(a - b)x$, so $|\phi((A - B)x)|$ cannot in general be bounded by $\|(A - B)x - (a - b)x\|$.
- **Counterexamples (`Errata.lean`, `lipZero_sum_one_counterexample`, `lipZero_sum_one_counterexample_weighted`, `lipZero_sum_one_counterexample_euclideanSpace`)**: Taking $X = \mathbb{C}$ (or $\mathbb{C}^2$), $x = 1$, $a = 2$, $b = -1$ (so $a + b = 1$), constant maps $A \equiv 2$ and $B \equiv -1$, and $\phi(z) = \min(|z|, |z - 1|)$ gives $\|\phi\|_{\mathrm{Lip}_0} \le 1$, $\phi(0) = 0$, $\phi(x) = 0$, and $\Delta_x(A, a) = \Delta_x(B, b) = 0$, while $|\phi((A - B)x)| = |\phi(3)| = 2 > 0$, violating Corollaries 2.3, 2.7, and 2.9 for every $p > 0$ and $C > 0$.
- **Formalized repair (`NonlinearUncertainty.lean`)**: Corollaries 2.3, 2.7, and 2.9 are proved under `a + b = 1` together with `a = b` (i.e. $a = b = \frac{1}{2}$, so $(a - b)x = 0$) in `nonlinear_maccone_pati_lp_lipZero_ge_two`, `nonlinear_maccone_pati_lp_lipZero_le_two`, `nonlinear_maccone_pati_lwp_lipZero`, and `nonlinear_maccone_pati_type_lipZero` (alongside the zero-shift variants $a = b = 0$), while Corollary 2.11 (`nonlinear_maccone_pati_banach_lipZero`) is proved verbatim under `a + b = 1`.

## Source & Attribution

- **Title**: *Nonlinear Maccone-Pati Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2024 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08591 (`arXiv:2402.08591v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate inequalities, theorems, corollaries, and counterexamples in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Two statements in `arXiv:2402.08591v1` contain minor sign or parameter-condition discrepancies as printed in `MACCONE-PATI.tex` (documented in detail in `## Formalization Notes` and shown not to hold as stated via counterexample in `Papers/arxiv_2402_08591/Errata.lean`):

1. **Second Maccone–Pati inequality (`MACCONE-PATI.tex`, Section 1, line 123)**: The printed bound pairs `-i⟨[A, B]h, h⟩` with `|⟨(A + iB)h, k⟩|²`; we formalize both valid conjugate branches (`maccone_pati_second_plus` and `maccone_pati_second_minus`) in `HilbertUncertainty.lean` and provide a `2 × 2` Pauli-matrix counterexample (`maccone_pati_second_sign_counterexample`) in `Errata.lean`.
2. **Pointed-Lipschitz corollaries (`MACCONE-PATI.tex`, Corollaries 2.3, 2.7, and 2.9, lines 215, 253, and 286)**: Assuming only `a + b = 1` omits the condition `a = b` needed to eliminate `(a - b)x` in `φ((A - B)x - (a - b)x)` for nonlinear `φ ∈ X^#`. We prove each affected corollary under `a + b = 1` together with `a = b` (as well as the zero-shift case `a = 0, b = 0`), while Corollary 2.11 (`nonlinear_maccone_pati_banach_lipZero`) is proved verbatim under `a + b = 1`.

## Module Map

### Paper Formalization (`Papers/arxiv_2402_08591/`)

- [`Papers/arxiv_2402_08591.lean`](Papers/arxiv_2402_08591/): Root umbrella re-exporting all modules in `Papers.arxiv_2402_08591`.
- [`Papers/arxiv_2402_08591/HilbertUncertainty.lean`](Papers/arxiv_2402_08591/HilbertUncertainty.lean): Section 1 Hilbert-space uncertainty principles for possibly unbounded symmetric operators `A : D_A →ₗ[ℂ] H` and `B : D_B →ₗ[ℂ] H` (`operatorUncertainty`, `heisenberg_robertson`, `heisenberg_robertson_schrodinger`, `maccone_pati_first`, `maccone_pati_second_plus`, `maccone_pati_second_minus`).
- [`Papers/arxiv_2402_08591/NonlinearUncertainty.lean`](Papers/arxiv_2402_08591/NonlinearUncertainty.lean): Section 2 nonlinear uncertainty principles (`mapUncertainty`) for arbitrary subset-defined maps `A : M → X` and `B : N → X` on:
  - Lebesgue spaces `MeasureTheory.Lp ℂ (ENNReal.ofReal p) μ` across all five Clarkson regimes (`nonlinear_maccone_pati_lp_ge_two`, `nonlinear_maccone_pati_lp_le_two`, `nonlinear_maccone_pati_lp_conj_ge_two`, `nonlinear_maccone_pati_lp_conj_le_two`, `nonlinear_maccone_pati_lp_subcritical`) and pointed-Lipschitz spaces `LipZeroMap` (`nonlinear_maccone_pati_lp_lipZero_ge_two`, `nonlinear_maccone_pati_lp_lipZero_le_two`);
  - Lower `p`-weak parallelogram spaces (`nonlinear_maccone_pati_lwp`, `nonlinear_maccone_pati_lwp_lipZero`, and the `ℓᵖ(ι, ℂ)` Bynum–Drew specialization `nonlinear_maccone_pati_lp_seq_bynum_drew`);
  - Rademacher Type-`p` Banach spaces (`nonlinear_maccone_pati_type`, `nonlinear_maccone_pati_type_lipZero`);
  - Arbitrary complex normed/Banach spaces (`nonlinear_maccone_pati_banach`, `nonlinear_maccone_pati_banach_lipZero`), together with an intended-domain witness on `ℓ^(3/2)(ℕ, ℂ)` (`nonlinear_maccone_pati_seq_lwp_witness`).
- [`Papers/arxiv_2402_08591/Errata.lean`](Papers/arxiv_2402_08591/Errata.lean): Machine-checked counterexamples (`lipZero_sum_one_counterexample`, `lipZero_sum_one_counterexample_weighted`, `lipZero_sum_one_counterexample_euclideanSpace`, `maccone_pati_second_sign_counterexample`).

### Supporting Library Modules (`PaperLib/`)

- [`PaperLib/MeasureTheory/Function/Lp/Clarkson.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Function/Lp/Clarkson.lean): Reverse Minkowski inequality in `ℝ≥0∞` and the strong, weak, and subcritical `(r, s)` Clarkson inequalities on `MeasureTheory.Lp E (ENNReal.ofReal p) μ` for `1 < p < ∞`.
- [`PaperLib/Analysis/BanachLocalTheory/WeakParallelogram.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachLocalTheory/WeakParallelogram.lean): Lower `p`-weak parallelogram spaces (`BanachSpace.IsLowerWeakParallelogram`), the Bynum–Drew inequality on `lp` for `1 < p < 2` (`lp.norm_add_sq_add_mul_norm_sub_sq_le`), and Rademacher `p`-type (`BanachSpace.HasRademacherTypeP`, `BanachSpace.rademacherTypePConst`).

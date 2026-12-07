# 3-Heisenberg-Robertson-Schrodinger Uncertainty Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *3-Heisenberg-Robertson-Schrodinger Uncertainty Principle* (`arXiv:2412.10396v1`).

## Source & Attribution

- **Title**: *3-Heisenberg-Robertson-Schrodinger Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2024 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10396 (`arXiv:2412.10396v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate identities, examples, and theorems of `arXiv:2412.10396v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, inside `namespace Papers.arxiv_2412_10396`:

1. **Classical Hilbert-space uncertainty principles (Section 1)**: For possibly unbounded symmetric/self-adjoint linear operators $A, B : \mathcal{D} \subseteq \mathcal{H} \to \mathcal{H}$ (`H →ₗ.[ℂ] H`) on a complex Hilbert space and any unit vector $h \in \mathcal{D}(AB) \cap \mathcal{D}(BA)$, the formalization establishes the variance formula $\Delta_h(A) = \sqrt{\|Ah\|^2 - \langle Ah, h\rangle^2}$, the Heisenberg-Robertson-Schrodinger inequality (Theorem 1.2), and the Heisenberg-Robertson inequality (Theorem 1.1).
2. **3-Product spaces and 3-self-adjoint operators (Section 2)**: Defines `ThreeProductSpace` (Definition 2.1), `IsThreeSelfAdjoint` (Definition 2.3), and the 3-uncertainty $\Delta_x(3, A) = \|Ax - \langle Ax, x, x\rangle x\|$, and constructs all four concrete examples from the paper:
   - $L^3(\Omega, \mu)$ (`MeasureTheory.Lp ℝ 3 μ`) via generalized Hölder's inequality (Example 2.2) and $L^\infty(\Omega, \mu)$ multiplication operators (Example 2.6);
   - $\mathbb{R}^n$ (`PiLp 3 (fun _ : Fin n ↦ ℝ)`) and diagonal multiplication operators (Example 2.4);
   - $\ell^3(\mathbb{N})$ (`MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3`) and bounded diagonal multiplication operators (Example 2.5).
3. **3-Heisenberg-Robertson-Schrodinger Uncertainty Principle (Theorem 2.7)**: For 3-self-adjoint operators $A, B, C : \mathcal{D} \subseteq \mathcal{X} \to \mathcal{X}$ on a 3-product space and any $x \in \mathcal{D}(ABC) \cap \mathcal{D}(ACB) \cap \mathcal{D}(BAC) \cap \mathcal{D}(BCA) \cap \mathcal{D}(CAB) \cap \mathcal{D}(CBA)$ with $\langle x, x, x\rangle = 1$, proves
   $$\frac{1}{27}(\Delta_x(3, A) + \Delta_x(3, B) + \Delta_x(3, C))^3 \ge \Delta_x(3, A)\Delta_x(3, B)\Delta_x(3, C) \ge |\langle (ABC - aBC - bAC - cAB)x, x, x\rangle + 2abc|$$
   where $a = \langle Ax, x, x\rangle$, $b = \langle Bx, x, x\rangle$, and $c = \langle Cx, x, x\rangle$.

## Module Map

| Source section (`HEISENBERG.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 ($\Delta_h(A)$), Section 2 (Definitions 2.1 & 2.3, $\Delta_x(3, A)$) | [`Defs.lean`](Papers/arxiv_2412_10396/Defs.lean) | `ThreeProductSpace`, `threeInner`, $S_3$ symmetry and trilinear lemmas, `threeInnerMultilinear`, `threeInnerContinuousMultilinear`, `IsThreeSelfAdjoint`, `threeUncertainty`, `hilbertUncertainty` |
| Section 1 (variance identity, Theorems 1.1 & 1.2) | [`HilbertHRS.lean`](Papers/arxiv_2412_10396/HilbertHRS.lean) | `hilbertUncertainty_sq_eq`, `hilbertUncertainty_eq_sqrt`, `heisenberg_robertson_schrodinger`, `heisenberg_robertson_schrodinger_of_isSelfAdjoint`, `heisenberg_robertson` |
| Section 2 (Theorem 2.7 & Abstract Inequality (1)) | [`MainTheorem.lean`](Papers/arxiv_2412_10396/MainTheorem.lean) | `TripleOperatorDomain`, `tripleOperatorDomain_toPMap_top`, `threeInner_centered_expansion`, `three_heisenberg_robertson_schrodinger` |
| Section 2 (Examples 2.2, 2.4, 2.5, 2.6 & non-vacuity witness) | [`Examples.lean`](Papers/arxiv_2412_10396/Examples.lean) | `lpThreeProductSpace`, `lpThreeMulOperator`, `isThreeSelfAdjoint_lpThreeMulOperator`, `piLpThreeProductSpace`, `finThreeDiagOperator`, `isThreeSelfAdjoint_finThreeDiagOperator`, `seqLpThreeProductSpace`, `seqLpThreeDiagOperator`, `isThreeSelfAdjoint_seqLpThreeDiagOperator`, `three_hrs_nonvacuous_witness` |
| Umbrella export | [`Papers/arxiv-2412.10396.lean`](Papers/arxiv_2412_10396/) | Publicly re-exports all modules of the formalization |

## Formalization Notes

* **Definition 2.1(i) (`ThreeProductSpace`, `threeInner_perm`)**: `HEISENBERG.tex` phrases symmetry via bijections $\sigma : \{x, y, z\} \to \{x, y, z\}$; the formalization states full permutation invariance across the three argument positions (`threeInner_swap_left`, `threeInner_swap_right`, `threeInner_perm`).
* **Definition 2.1(iv) (`ThreeProductSpace.abs_threeInner_le`)**: `HEISENBERG.tex` omits the opening norm bars before $z$ in $|\langle x, y, z \rangle| \le \|x\|\|y\|z\|$; formalized as `|threeInner x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖`.
* **Definition 2.3 (`IsThreeSelfAdjoint`)**: `HEISENBERG.tex` writes $\mathcal{D}(\mathcal{X})$ for the operator domain $\mathcal{D}(A)$; formalized as `A.domain`.
* **Generalizations**:
  * `ThreeProductSpace` assumes `[NormedAddCommGroup X] [NormedSpace ℝ X]` without requiring `[CompleteSpace X]`, as completeness is not needed for the trilinear identities or Theorem 2.7.
  * `heisenberg_robertson` (Theorem 1.1) and `heisenberg_robertson_schrodinger` (Theorem 1.2) are proved for symmetric operators (`IsFormalAdjoint`) without requiring `[CompleteSpace H]`, with `heisenberg_robertson_schrodinger_of_isSelfAdjoint` specializing Theorem 1.2 to `IsSelfAdjoint` operators on complete Hilbert spaces.
  * `three_heisenberg_robertson_schrodinger` (Theorem 2.7) preserves the source hypothesis `IsThreeSelfAdjoint C` (`_hC`) for fidelity to the stated theorem, though the asymmetric $ABC$ expansion in the proof only uses 3-self-adjointness of $A$ and $B$.

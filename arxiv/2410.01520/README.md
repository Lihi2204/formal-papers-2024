# Formalization of *Lagrangian extensions and left symmetric structures on the four-dimensional real Lie superalgebras*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lagrangian extensions and left symmetric structures on the four-dimensional real Lie superalgebras*
- **Author(s)**: Sofiane Bouarroudj, Ana-Maria Radu
- **Copyright**: Copyright © 2024–2026 Sofiane Bouarroudj, Ana-Maria Radu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01520 (`arXiv:2410.01520v2`, v2 revision dated 2026-03-06, `main2.tex`); arXiv math.RT (2024; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the complete mathematical content of Bouarroudj–Radu (`arXiv:2410.01520`, `main2.tex`) entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems:

1. **General superalgebra foundations (`PaperLib/`)**:
   - Homogeneous, super-skew, orthosymplectic, and periplectic bilinear forms on `ZMod 2`-graded modules; superdimension obstructions (Proposition 2.1); closed `2`-forms, quasi-Frobenius and Frobenius Lie superalgebras, super-orthogonals, graded Lagrangian ideals, strong polarizations, and the super-wedge product (`PaperLib.Algebra.LieSuperalgebra.BilinearForm`).
   - Left-symmetric superalgebras (LSSAs), Novikov superalgebras, and Balinsky–Novikov superalgebras, Lie-admissibility, and bracket compatibility (`PaperLib.Algebra.Superalgebra.LeftSymmetric`).
   - Even connections on Lie superalgebras, torsion and curvature tensors, equivalence between torsion-free flat connections and compatible LSSAs, graded representations, dual and parity-shifted dual representations (`dualConnRep`, `piDualConnRep`), and the quasi-Frobenius torsion-free flat connection (`PaperLib.Algebra.LieSuperalgebra.Connection`).
   - Super `2`-cocycles, cyclic `2`-cocycles, `T*`- and `Π T*`-extensions, closedness characterization (`isClosedSuperForm_tStarForm_iff`, `isClosedSuperForm_piTStarForm_iff`), forward construction theorems (`tStar_isStronglyPolarizedOrthosymplectic`, `piTStar_isStronglyPolarizedPeriplectic`), quotient Lie superalgebras and quotient connections, and converse theorems (`tStar_converse`, `piTStar_converse`) (`PaperLib.Algebra.LieSuperalgebra.LagrangianExtension`).

2. **Paper-specific four-dimensional classification (`Papers/arxiv_2410_01520/`, `namespace Papers.arxiv_2410_01520`)**:
   - All 38 indecomposable real 4-dimensional Lie superalgebras in Backhouse's classification (Tables 1–6) realized as concrete `LieSuperalgebra ℝ (coordGrading p)` instances on `Fin 4 → ℝ`.
   - Complete quasi-Frobenius classification across Tables 1–6 (explicit `superWedge` closed nondegenerate forms in every positive case, universal non-existence proofs in every negative case, and superdimension non-homogeneity obstructions for `3|1` and `1|3`).
   - All `T*`-extensions and `Π T*`-extensions from Section 4 realized as explicit `LieSuperalgebra.IsGradedLieSuperIso` / `IsStronglyPolarizedQFIso` isomorphisms onto `tStarLieSuperalgebra` / `piTStarLieSuperalgebra`, together with the non-Lagrangian obstructions for `(D^7_{1/2,1/2})^1`, `(D^9_{1/2,p})`, `(C^1_{1/2}+A)`, and `D^9_{0,q}`.
   - All 38 left-symmetric / Novikov structures and both non-existence Claims on `(D^{10}_0)^1` and `(D^{10}_0)^2` from Section 5, plus all 38 Balinsky–Novikov structures from Section 5.
   - Complete classification of the decomposable 4-dimensional real Lie superalgebras from Section 7 (Appendix, Tables 7–8).
   - Compiling counterexamples for all mathematical discrepancies identified in `main2.tex` (see [Formalization Notes](#formalization-notes)).

## Module Map

### Shared Library Leaves (`PaperLib/`)
- `PaperLib/Algebra/LieSuperalgebra/BilinearForm.lean` — Superspace bilinear forms, superdimension obstructions, quasi-Frobenius and Frobenius structures, Lagrangian ideals, strong polarizations, super-wedge.
- `PaperLib/Algebra/Superalgebra/LeftSymmetric.lean` — Left-symmetric, Novikov, and Balinsky–Novikov superalgebras and compatibility with Lie superalgebras.
- `PaperLib/Algebra/LieSuperalgebra/Connection.lean` — Connections, torsion, curvature, graded representations, dual and parity-shifted dual representations, quasi-Frobenius connections.
- `PaperLib/Algebra/LieSuperalgebra/LagrangianExtension.lean` — Super and cyclic `2`-cocycles, `T*`- and `Π T*`-extensions, forward and converse characterization theorems.

### Paper Modules (`Papers/arxiv_2410_01520/`)
- `Papers/arxiv_2410_01520.lean` — Public umbrella re-exporting all 14 paper modules.
- `Papers/arxiv_2410_01520/BackhouseCore.lean` — Canonical 4D carrier `Fin 4 → ℝ`, standard basis `stdBasis4`, `vec4`, coordinate gradings `grading22`/`grading31`/`grading13`, and structure-constant builders.
- `Papers/arxiv_2410_01520/BackhouseTable12.lean` — All 23 Lie superalgebra families of superdimension `2|2` (Tables 1–2).
- `Papers/arxiv_2410_01520/BackhouseTable36.lean` — All 15 Lie superalgebra families of superdimensions `3|1` and `1|3` (Tables 3–6).
- `Papers/arxiv_2410_01520/QuasiFrobenius22.lean` — Quasi-Frobenius classification for all 23 families of superdimension `2|2` (Tables 1–2).
- `Papers/arxiv_2410_01520/QuasiFrobenius3113.lean` — Superdimension obstructions and quasi-Frobenius classification for all 15 families of superdimensions `3|1` and `1|3` (Tables 3–6).
- `Papers/arxiv_2410_01520/TStarExtensions.lean` — Explicit `T*`-extension realizations for all even Lagrangian-extension families in Section 4 (Table 4).
- `Papers/arxiv_2410_01520/PiTStarExtensions.lean` — Explicit `Π T*`-extension realizations for all odd Lagrangian-extension families in Section 4 (Table 5), including the worked-out `D^6` Lagrangian ideal verification.
- `Papers/arxiv_2410_01520/NonLagrangian.lean` — Non-existence of Lagrangian ideals for `(D^7_{1/2,1/2})^1`, `(D^9_{1/2,p})`, `(C^1_{1/2}+A)`, and `D^9_{0,q}`.
- `Papers/arxiv_2410_01520/NovikovTable12.lean` — Section 5 left-symmetric and Novikov structures for all 23 families of superdimension `2|2`, `D^5` associators, and non-existence Claims on `(D^{10}_0)^1` and `(D^{10}_0)^2`.
- `Papers/arxiv_2410_01520/NovikovTable36.lean` — Section 5 Novikov structures for all 15 families of superdimensions `3|1` and `1|3`.
- `Papers/arxiv_2410_01520/BalinskyTable12.lean` — Section 5 Balinsky–Novikov structures for all 23 families of superdimension `2|2` and `D^5` associators.
- `Papers/arxiv_2410_01520/BalinskyTable36.lean` — Section 5 Balinsky–Novikov structures for all 15 families of superdimensions `3|1` and `1|3`.
- `Papers/arxiv_2410_01520/Decomposable.lean` — Complete quasi-Frobenius classification of all decomposable 4D real Lie superalgebras from Section 7 (Appendix, Tables 7–8).
- `Papers/arxiv_2410_01520/Errata.lean` — Compiling Lean 4 counterexamples documenting every mathematical discrepancy identified in `main2.tex`.

## Formalization Notes

Source audited: Sofiane Bouarroudj and Ana-Maria Radu, *Lagrangian extensions and left symmetric structures on the four-dimensional real Lie superalgebras*, `arXiv:2410.01520` (v2 revision dated 2026-03-06, compiled LaTeX file `main2.tex`).

Every item below records a compiled statement or formula in `main2.tex` that is mathematically false under the paper's standing assumptions, accompanied by a compiling counterexample in `Papers/arxiv_2410_01520/Errata.lean` and the repaired statement proved in the formalization.

1. **Section 2.2, line 324 (sign in the quasi-Frobenius-to-LSSA formula)**
   - *Printed statement*: Defines the compatible LSSA product on a homogeneous quasi-Frobenius Lie superalgebra `(g, ω)` by `ω(x · y, z) = (-1)^{|x||y|} ω(y, [x, z])`.
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_qf_lssa_sign_fails` on `(D^5, omegaD5)` shows that the printed sign yields super-commutator `-[x, y] ≠ [x, y]` and therefore fails LSSA bracket compatibility.
   - *Sharp repair*: Include the leading minus sign `ω(x · y, z) = -(-1)^{|x||y|} ω(y, [x, z])`, proved in `LieSuperalgebra.isCompatibleLSSA_qfConnection` (`PaperLib/Algebra/LieSuperalgebra/Connection.lean`).

2. **Section 3.2, Lemma 3.2 and Theorem 3.3 (lines 449–469, missing torsion-free hypothesis)**
   - *Printed statement*: States that any flat connection `∇` on `h` together with a cyclic `2`-cocycle produces a closed symplectic form on the `T*`- or `Π T*`-extension.
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_tStar_requires_torsion_free` exhibits the 2-dimensional non-abelian real Lie algebra `Al` (`[e₁, e₂] = e₁`) with zero connection `∇ = 0` (which is flat, with nonzero torsion `T(e₁, e₂) = -e₁`) and zero cocycle `α = 0`, where the canonical `T*`-form fails closedness.
   - *Sharp repair*: Assume `∇` is torsion-free and flat (`IsTorsionFreeFlat`), proved in `LieSuperalgebra.isClosedSuperForm_tStarForm_iff`, `tStar_isStronglyPolarizedOrthosymplectic`, and `piTStar_isStronglyPolarizedPeriplectic` (`PaperLib/Algebra/LieSuperalgebra/LagrangianExtension.lean`).

3. **Section 3.2, Equation (9) (line 476, argument order in the quotient connection)**
   - *Printed statement*: Defines the induced connection on `h = g / a` by `ω_h(∇_u v, a) = -(-1)^{|u||v|} ω_g(u~, [v~, a])`.
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_quotient_connection_swap_fails` shows on strongly polarized `(D^5, omegaD5)` (with `A = Span{e₂, e₃}`, `N = Span{e₁, e₄}`) that swapping `u~` and `v~` yields `∇_{e₁} e₄ = -e₄` and `∇_{e₄} e₁ = 0`, which has nonzero torsion `-2 e₄ ≠ 0`.
   - *Sharp repair*: Use `ω_h(∇_u v, a) = -(-1)^{|u||v|} ω_g(v~, [u~, a])`, proved torsion-free and flat in `LieSuperalgebra.isTorsionFreeFlat_quotConnection` (`PaperLib/Algebra/LieSuperalgebra/LagrangianExtension.lean`).

4. **Section 4, Table 3 (line 830) vs. Section 4 item 2 & Table 5 (`D^6`)**
   - *Printed statement*: Table 3 lists `D^6` among quasi-Frobenius Lie superalgebras that are not Lagrangian extensions, contradicting Section 4 item 2 and Table 5 (note also that Table 5 lists `D^7_{1,-1}` twice, at lines 865 and 866).
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_D6_admits_lagrangian_ideal` proves `Span{e₃, e₄}` is a Lagrangian ideal of `(D^6, omegaD6)`, and `Papers.arxiv_2410_01520.piTStarIso_D6` realizes `D^6` explicitly as a `Π T*`-extension.

5. **Section 4 items 4 & 9 and Table 1 (lines 540, 566, 1558, 1649: `D^9_{0,q}` and `D^7_{p,-1}`)**
   - *Printed statement*: Table 1 and Section 4 item 9 state that `D^9_{p,q}` (`q > 0`) is not quasi-Frobenius for all `p`, and Table 1 omits the `q = -1, p > -1, p ≠ 1` periplectic branch of `D^7_{p,q}` (while Section 4 item 4 line 540 writes `D^7_{-1,q}` with `q ≤ 1` instead of `q ≤ -1`).
   - *Counterexamples*: `Papers.arxiv_2410_01520.erratum_D9_zero_is_orthosymplectic_qf` proves `D^9_{0,q}` is orthosymplectic quasi-Frobenius via `e₁* ∧ e₂* + e₃* ∧ e₃* + e₄* ∧ e₄*` for all `q` (and `no_lagrangian_ideal_D9Zero` shows it admits no Lagrangian ideal for `q ≠ 0`). `Papers.arxiv_2410_01520.erratum_D7_p_neg1_is_periplectic_qf` and `piTStarIso_D7Neg1Right` prove `D^7_{p,-1}` is a periplectic `Π T*`-extension for all `p`.
   - *Sharp repairs*: `not_isQuasiFrobenius_D9` requires `p ≠ 0` (`q > 0`), and `not_isQuasiFrobenius_D7` requires `p ≠ 0`, `p ≠ -1`, `q ≠ -1`, and `p + q ≠ 0` (`Papers/arxiv_2410_01520/QuasiFrobenius22.lean`).

6. **Table 2 (line 1750) and Section 4 item 18 (line 644: `(D^{10}_0)^2`, even case)**
   - *Printed statement*: Lists the even closed form `2 e₂* ∧ e₁* - e₃* ∧ e₄*` in Table 2 and identifies `e₂ = 2 e₁*` in the `T*`-extension basis.
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_D10Zero2_printed_even_not_closed` proves `2 e₂* ∧ e₁* - e₃* ∧ e₄*` fails closedness on `(e₁, e₃, e₄)` for `(D^{10}_0)^2` (and `e₂ = 2 e₁*` negates `[e₂, e₄]` and `[e₃, e₄]`).
   - *Sharp repair*: Use `2 e₁* ∧ e₂* - e₃* ∧ e₄*` (`isOrthosymplecticQF_D10Zero2`) and `e₂ = -2 e₁*` (`tStarIso_D10Zero2Even`).

7. **Table 3 (line 1838) and Section 4 items 29–30 (`D^2_q` / `D^2_{-1}`)**
   - *Printed statement*: Prints the bracket `[e₁, e₂] = e₁, [e₂, e₃] = e₁ + e₂, [e₃, e₄] = -e₄` for `D^2_{-1}` and claims `D^2_{-1}` admits a nonhomogeneous quasi-Frobenius form while `D^2_q` (`q ≠ -1, 0`) does not.
   - *Counterexamples*: `Papers.arxiv_2410_01520.erratum_D2_neg1_printed_bracket_fails_jacobi` proves the printed bracket fails the Jacobi identity on `(e₁, e₂, e₃)`. With the corrected family bracket `[e₁, e₃] = e₁`, `erratum_D2_neg1_corrected_not_qf` proves `D^2_{-1}` admits no quasi-Frobenius form, whereas `D^2_1` (`q = 1`) is nonhomogeneously quasi-Frobenius (`isQuasiFrobenius_D2_one`, and `not_isQuasiFrobenius_D2` holds for all `q ≠ 1`).

8. **Table 4 (line 1912) vs. Section 4 item 36 (line 702) and Table 2 (line 814: `D^{12}`)**
   - *Printed statement*: Section 4 item 36 and Table 2 classify `D^{12}` as admitting a nonhomogeneous quasi-Frobenius form, contradicting Table 4 (`None`).
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_D12_not_qf` (via `not_isQuasiFrobenius_D12`) proves `D^{12}` admits no quasi-Frobenius form at all, confirming Table 4.

9. **Table 4 (line 1937) and Section 4 item 39 (line 708: `D^{14}_{p,0}`)**
   - *Printed statement*: States that `D^{14}_{p,q}` admits no quasi-Frobenius form for `p ≠ 0, q ≥ 0`.
   - *Counterexample*: `Papers.arxiv_2410_01520.erratum_D14_zero_is_qf` proves that for `q = 0` and any `p`, `D^{14}_{p,0}` admits the nonhomogeneous quasi-Frobenius form `e₁* ∧ e₂* + e₃* ∧ e₃* + e₄* ∧ e₄*`.
   - *Sharp repair*: `not_isQuasiFrobenius_D14` holds for `p ≠ 0` and `q > 0` (`Papers/arxiv_2410_01520/QuasiFrobenius3113.lean`).

10. **Table 5 (line 1988: `(D^3_{-1/2,-1/2})`)**
    - *Printed statement*: Lists `(λ/2) e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₃* ∧ e₄* + (λ/2) e₄* ∧ e₄*` (`γ λ ≠ 0`).
    - *Counterexample*: `Papers.arxiv_2410_01520.erratum_D3NegHalf_printed_form_not_closed` proves this form fails closedness on `(e₁, e₄, e₄)` whenever `λ ≠ 0`.
    - *Sharp repair*: Replace `+(λ/2) e₄* ∧ e₄*` with `-(λ/4) e₄* ∧ e₄*`, proved nonhomogeneously quasi-Frobenius in `isQuasiFrobenius_D3NegHalf` (`Papers/arxiv_2410_01520/QuasiFrobenius3113.lean`).

11. **Section 7 Appendix, Table 8 (lines 2112, 2125, 2149, 2153: decomposable algebras)**
    - *Printed statements*:
      - `C^1_{1/2} ⊕ ℝ^{0|1}` (line 2112) prints `e₃* ∧ e₃* + X* ∧ X*`.
      - `C^2_{-1} ⊕ ℝ^{1|0}` (line 2125) prints the odd form `e₁* ∧ e₄* + X* ∧ e₄*`.
      - `C^5_p ⊕ ℝ^{1|0}` and `C^5_p ⊕ ℝ^{0|1}` for `p ≥ 0` (lines 2149, 2153) list `None`.
    - *Counterexamples*: `Papers.arxiv_2410_01520.erratum_table8_C1Half_R01_printed_degenerate` and `erratum_table8_C2Neg1_R10_printed_degenerate` prove the first two printed forms are degenerate (`e₁` and `e₃` lie in their respective radicals; moreover `not_isPeriplecticQF_C2Neg1_R10` in `Decomposable.lean` proves `C^2_{-1} ⊕ ℝ^{1|0}` admits no odd quasi-Frobenius form). `erratum_table8_C5Zero_R10_is_orthosymplectic_qf` and `erratum_table8_C5Zero_R01_is_qf` prove `C^5_0 ⊕ ℝ^{1|0}` is orthosymplectic quasi-Frobenius and `C^5_0 ⊕ ℝ^{0|1}` is nonhomogeneously quasi-Frobenius.
    - *Sharp repairs*: Proved in `isOrthosymplecticQF_C1Half_oplus_R01`, `isOrthosymplecticQF_C2Neg1_oplus_R10`, `isOrthosymplecticQF_C5Zero_oplus_R10`, `classification_C5Zero_oplus_R01`, and `not_isQuasiFrobenius_C5PlusR` (`p > 0`) in `Papers/arxiv_2410_01520/Decomposable.lean`.

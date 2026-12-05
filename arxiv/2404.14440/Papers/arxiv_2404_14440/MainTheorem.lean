module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14440.ConeDescription
public import Papers.arxiv_2404_14440.Reduction

import PaperLib.Optimization.SumOfSquares.BivariateConvex
import Mathlib.Tactic.FinCases

/-!
# Convex Ternary Quartics Are SOS-Convex (Main Theorem and Corollary)

This module formalizes the headline theorem and
final Corollary of Section 3 of Amir Ali Ahmadi, Grigoriy Blekherman, and Pablo A. Parrilo,
*Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`,
`ternary_quartics_sosconvex.tex`), strictly inside
`namespace Papers.arxiv_2404_14440` under standard Lean axioms:

1. **Main Theorem**:
   - Cone equality: `sosConvexFormCone (Fin 3) 4 = convexFormCone (Fin 3) 4`
     (`sosConvexFormCone_eq_convexFormCone_ternary_quartics`), proved by combining the Reduction
     Lemma (`reduction_lemma`) with the SOS-convexity of every face `faceTab a b`
     (`faceTab_le_sosConvexFormCone`).
   - Pointwise form equivalence: a ternary quartic form is SOS-convex iff it is convex
     (`isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three`).
   - Hessian biquadratic equivalence (Section 2): every nonnegative ternary Hessian biquadratic form
     is a sum of squares (`isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three`,
     `isSumSq_iff_nonneg_of_mem_hessianQuarticSubmodule_fin_three`).
   - Sum-of-squares consequence: every convex ternary quartic form is a sum of squares
     (`isSumSq_of_convexOn_of_isHomogeneous_four_fin_three`).
2. **Section 3.2 Corollary (lines 1264–1266)**:
   - Every convex quaternary quartic form (`n = 4, d = 4`) vanishing at a nonzero point is
     SOS-convex and a sum of squares (`convex_quaternary_quartic_zero_sosConvex_and_sos`).
   - Every convex ternary form (`n = 3`, arbitrary degree `d`) vanishing at a nonzero point is
     SOS-convex, and is a sum of squares whenever `d ≠ 1` (`convex_ternary_zero_sosConvex_and_sos`),
     with an explicit degree-`1` erratum counterexample
     (`erratum_corollary_degree_one_counterexample`).

## Main declarations

* `Papers.arxiv_2404_14440.sosConvexFormCone_eq_convexFormCone_ternary_quartics`
* `Papers.arxiv_2404_14440.isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three`
* `Papers.arxiv_2404_14440.isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three`
* `Papers.arxiv_2404_14440.isSumSq_iff_nonneg_of_mem_hessianQuarticSubmodule_fin_three`
* `Papers.arxiv_2404_14440.isSumSq_of_convexOn_of_isHomogeneous_four_fin_three`
* `Papers.arxiv_2404_14440.convex_quaternary_quartic_zero_sosConvex_and_sos`
* `Papers.arxiv_2404_14440.convex_ternary_zero_sosConvex_and_sos`
* `Papers.arxiv_2404_14440.erratum_corollary_degree_one_counterexample`

## Source correspondence

* Section 3 (`ternary_quartics_sosconvex.tex`, lines 862–864):
  - `\label{thm:convex=sos.covex.ternary.quartics}`:
    `sosConvexFormCone_eq_convexFormCone_ternary_quartics`,
    `isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three`,
    `isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three`,
    `isSumSq_iff_nonneg_of_mem_hessianQuarticSubmodule_fin_three`.
* Section 3.2 (`ternary_quartics_sosconvex.tex`, lines 1264–1274):
  - Corollary:
    `convex_quaternary_quartic_zero_sosConvex_and_sos`,
    `convex_ternary_zero_sosConvex_and_sos`.

## Formalization Notes

* The Section 3.2 Corollary (line 1265) asserts that any convex ternary form of any degree
  vanishing at a nonzero point is "sos-convex (and sos)", but at degree `d = 1` the linear form
  `X 0` is convex, SOS-convex, and vanishes at `![0, 1, 0] ≠ 0`, yet is not nonnegative and hence
  not a sum of squares (`erratum_corollary_degree_one_counterexample`). The SOS conclusion holds
  for all `d ≠ 1`. See `README.md#formalization-notes`.
-/

public section

open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2404_14440

/-! ### Part 1: Main Theorem -/

section MainTheorem

/-- **Main Theorem**: the cone of SOS-convex
ternary quartic forms equals the cone of convex ternary quartic forms: `ΣC_{3,4} = C_{3,4}`. -/
theorem sosConvexFormCone_eq_convexFormCone_ternary_quartics :
    sosConvexFormCone (Fin 3) 4 = convexFormCone (Fin 3) 4 := by
  by_contra hneq
  obtain ⟨a, b, ha, hb, p, hp_face, hp_not⟩ := reduction_lemma hneq
  exact hp_not (faceTab_le_sosConvexFormCone ha hb hp_face)

/-- Every convex ternary quartic form is SOS-convex, and conversely. -/
theorem isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 4) :
    IsSOSConvex p ↔ ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) := by
  let pSub : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := ⟨p, hp⟩
  have hmem : pSub ∈ sosConvexFormCone (Fin 3) 4 ↔ pSub ∈ convexFormCone (Fin 3) 4 := by
    rw [sosConvexFormCone_eq_convexFormCone_ternary_quartics]
  simpa [pSub, mem_sosConvexFormCone_iff, mem_convexFormCone_iff] using hmem

/-- Equivalent Hessian-biquadratic formulation (Section 2): for any ternary quartic form `p`,
its Hessian biquadratic form `yᵀ H_p(x) y` is a sum of squares iff it is globally nonnegative. -/
theorem isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 4) :
    IsSumSq (hessianForm p) ↔
      ∀ x y : Fin 3 → ℝ, 0 ≤ eval (Sum.elim x y) (hessianForm p) := by
  rw [← isSOSConvex_iff_isSumSq_hessianForm,
    isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three hp,
    convexOn_iff_forall_eval_hessianForm_nonneg]

/-- Equivalent phrasing on `hessianQuarticSubmodule (Fin 3) ℝ` (Section 2, lines 380–381):
every globally nonnegative ternary Hessian biquadratic form is a sum of squares. -/
theorem isSumSq_iff_nonneg_of_mem_hessianQuarticSubmodule_fin_three
    {b : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ} (hb : b ∈ hessianQuarticSubmodule (Fin 3) ℝ) :
    IsSumSq b ↔ ∀ z : Fin 3 ⊕ Fin 3 → ℝ, 0 ≤ eval z b := by
  rw [mem_hessianQuarticSubmodule_iff] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  rw [isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three hp]
  refine ⟨fun h z ↦ ?_, fun h x y ↦ h (Sum.elim x y)⟩
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext k; rcases k with i | i <;> rfl
  rw [hz]
  exact h (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- Every convex ternary quartic form is a sum of squares (via SOS-convexity and Euler's
identity `p(x) = (1 / 12) xᵀ H_p(x) x`). -/
theorem isSumSq_of_convexOn_of_isHomogeneous_four_fin_three
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 4)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p)) :
    IsSumSq p :=
  isSumSq_of_isHomogeneous_of_isSOSConvex (by decide) hp
    ((isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three hp).mpr hconv)

end MainTheorem

/-! ### Part 2: Section 3.2 Corollary (forms vanishing at a nonzero point) -/

section ZeroVanishingCorollary

/-- **Section 3.2 Corollary (first claim, lines 1264–1266)**: every convex quartic form in `4`
variables vanishing at a nonzero point is SOS-convex and a sum of squares. -/
theorem convex_quaternary_quartic_zero_sosConvex_and_sos
    {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 4)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 4 → ℝ ↦ eval x p))
    {z : Fin 4 → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) :
    IsSOSConvex p ∧ IsSumSq p := by
  obtain ⟨_, q, _, _, _, hq_deg, hq_conv, hpq_sos, hpq_sosconv⟩ :=
    exists_linearEquiv_rename_castSucc_of_eval_eq_zero hp hconv hz hz0
  have hq_sosconv : IsSOSConvex q :=
    (isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three hq_deg).mpr hq_conv
  have hq_sos : IsSumSq q :=
    isSumSq_of_isHomogeneous_of_isSOSConvex (by decide) hq_deg hq_sosconv
  exact ⟨hpq_sosconv.mpr hq_sosconv, hpq_sos.mpr hq_sos⟩

/-- **Section 3.2 Corollary (second claim, lines 1264–1266, sharp form)**: every convex form in `3`
variables of arbitrary degree `d` vanishing at a nonzero point is SOS-convex, and is a sum of
squares whenever `d ≠ 1`. -/
theorem convex_ternary_zero_sosConvex_and_sos
    {d : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p))
    {z : Fin 3 → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) :
    IsSOSConvex p ∧ (d ≠ 1 → IsSumSq p) :=
  isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero hp hconv hz hz0

/-- **Source erratum counterexample (Section 3.2 Corollary, line 1265)**: at degree `d = 1`, the
linear ternary form `X 0` is convex, SOS-convex, and vanishes at `![0, 1, 0] ≠ 0`, yet is not a sum
of squares (taking negative value `-1` at `![-1, 0, 0]`). -/
theorem erratum_corollary_degree_one_counterexample :
    let p : MvPolynomial (Fin 3) ℝ := X 0
    let z : Fin 3 → ℝ := ![0, 1, 0]
    p.IsHomogeneous 1 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) ∧
      eval z p = 0 ∧ z ≠ 0 ∧ IsSOSConvex p ∧ ¬ IsSumSq p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ternary_degree_one_convex_zero_sharpness_witness
  exact ⟨h1, h2, h4, h5, h3, h6⟩

end ZeroVanishingCorollary

/-! ### Part 3: Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Positive witness for the main theorem: the ternary quartic
`p = X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + (X 0 + X 1 + X 2) ^ 4` is nonzero, homogeneous of degree `4`,
convex, SOS-convex, and a sum of squares. -/
theorem ternary_quartic_main_theorem_witness :
    let p : MvPolynomial (Fin 3) ℝ :=
      X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + (X 0 + X 1 + X 2) ^ 4
    p ≠ 0 ∧ p.IsHomogeneous 4 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) ∧
      IsSOSConvex p ∧ IsSumSq p := by
  let p : MvPolynomial (Fin 3) ℝ :=
    X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + (X 0 + X 1 + X 2) ^ 4
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hv := congrArg (eval ![1, 0, 0]) h0
    norm_num [p] at hv
  have hp_deg : p.IsHomogeneous 4 := by
    have hlin : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      ((isHomogeneous_X ℝ (0 : Fin 3)).add (isHomogeneous_X ℝ 1)).add (isHomogeneous_X ℝ 2)
    have h4 : ∀ i : Fin 3, (X i ^ 4 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 := fun i ↦ by
      simpa using (isHomogeneous_X ℝ i).pow 4
    exact (((h4 0).add (h4 1)).add (h4 2)).add (by simpa using hlin.pow 4)
  have hp_conv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) := by
    have hlin_conv : ConvexOn ℝ Set.univ
        (fun x : Fin 3 → ℝ ↦ eval x ((X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℝ) ^ 4)) := by
      let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
      have hsub : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 =
          MvPolynomial.linearSubstRect A (X 0 ^ 4) := by
        rw [map_pow, MvPolynomial.linearSubstRect_X, Fin.sum_univ_three]
        simp [A]
      rw [hsub]
      exact (isSOSConvex_X_pow_even (0 : Fin 1) 2).convexOn.linearSubstRect A
    have hxi : ∀ i : Fin 3, ConvexOn ℝ Set.univ
        (fun x : Fin 3 → ℝ ↦ eval x (X i ^ 4 : MvPolynomial (Fin 3) ℝ)) := fun i ↦
      (isSOSConvex_X_pow_even i 2).convexOn
    have hfn : (fun x : Fin 3 → ℝ ↦ eval x p) =
        (((fun x ↦ eval x (X 0 ^ 4)) + (fun x ↦ eval x (X 1 ^ 4))) +
          (fun x ↦ eval x (X 2 ^ 4))) + (fun x ↦ eval x ((X 0 + X 1 + X 2) ^ 4)) := by
      funext x; simp [p]
    rw [hfn]
    exact (((hxi 0).add (hxi 1)).add (hxi 2)).add hlin_conv
  have hp_sosconv : IsSOSConvex p :=
    (isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three hp_deg).mpr hp_conv
  have hp_sos : IsSumSq p := isSumSq_of_convexOn_of_isHomogeneous_four_fin_three hp_deg hp_conv
  exact ⟨hp_ne, hp_deg, hp_conv, hp_sosconv, hp_sos⟩

/-- Positive witness for the 4-variable Section 3.2 Corollary:
`p = (X 0 - X 3) ^ 4 + (X 1 - X 3) ^ 4 + (X 2 - X 3) ^ 4` depends genuinely on all four variables,
is homogeneous of degree `4`, convex, and vanishes at `z = ![1, 1, 1, 1] ≠ 0`, hence is SOS-convex
and a sum of squares. -/
theorem quaternary_quartic_corollary_witness :
    let p : MvPolynomial (Fin 4) ℝ :=
      (X 0 - X 3) ^ 4 + (X 1 - X 3) ^ 4 + (X 2 - X 3) ^ 4
    let z : Fin 4 → ℝ := ![1, 1, 1, 1]
    p ≠ 0 ∧ p.IsHomogeneous 4 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 4 → ℝ ↦ eval x p) ∧
      eval z p = 0 ∧ z ≠ 0 ∧ IsSOSConvex p ∧ IsSumSq p := by
  let p : MvPolynomial (Fin 4) ℝ :=
    (X 0 - X 3) ^ 4 + (X 1 - X 3) ^ 4 + (X 2 - X 3) ^ 4
  let z : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hv := congrArg (eval ![1, 0, 0, 0]) h0
    norm_num [p] at hv
  have hp_deg : p.IsHomogeneous 4 := by
    have hdiff : ∀ i : Fin 4, (X i - X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := fun i ↦
      (isHomogeneous_X ℝ i).sub (isHomogeneous_X ℝ 3)
    have h4 : ∀ i : Fin 4, ((X i - X 3) ^ 4 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 := fun i ↦ by
      simpa using (hdiff i).pow 4
    exact ((h4 0).add (h4 1)).add (h4 2)
  have hterm_conv : ∀ i : Fin 3,
      ConvexOn ℝ Set.univ (fun x : Fin 4 → ℝ ↦ eval x ((X i.castSucc - X 3) ^ 4)) := fun i ↦ by
    let A : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of fun _ j ↦ if j = i.castSucc then 1 else if j = 3 then -1 else 0
    have hsub : (X i.castSucc - X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 4 =
        MvPolynomial.linearSubstRect A (X 0 ^ 4) := by
      rw [map_pow, MvPolynomial.linearSubstRect_X, Fin.sum_univ_four]
      fin_cases i <;> simp [A, sub_eq_add_neg]
    rw [hsub]
    exact (isSOSConvex_X_pow_even (0 : Fin 1) 2).convexOn.linearSubstRect A
  have hp_conv : ConvexOn ℝ Set.univ (fun x : Fin 4 → ℝ ↦ eval x p) := by
    have hfn : (fun x : Fin 4 → ℝ ↦ eval x p) =
        ((fun x ↦ eval x ((X 0 - X 3) ^ 4)) + (fun x ↦ eval x ((X 1 - X 3) ^ 4))) +
          (fun x ↦ eval x ((X 2 - X 3) ^ 4)) := by
      funext x; simp [p]
    rw [hfn]
    exact ((hterm_conv 0).add (hterm_conv 1)).add (hterm_conv 2)
  have hz : eval z p = 0 := by norm_num [p, z]
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 0
    norm_num [z] at hv
  obtain ⟨hp_sosconv, hp_sos⟩ :=
    convex_quaternary_quartic_zero_sosConvex_and_sos hp_deg hp_conv hz hz0
  exact ⟨hp_ne, hp_deg, hp_conv, hz, hz0, hp_sosconv, hp_sos⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_14440

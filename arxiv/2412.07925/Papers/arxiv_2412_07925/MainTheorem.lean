module

/- Source paper attribution (adapted work):
   Adapted from: Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms of
   exponential polynomials", arXiv:2412.07925 (v1, 2024-12-10), https://arxiv.org/abs/2412.07925.
   Copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_07925.Auxiliary
public import Papers.arxiv_2412_07925.StandardBases

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases

/-!
# Main Integral Remainder Theorem for Generalized Hermite Interpolation and Corollaries

This module formalizes the Introduction theorem (`\Thm{*}`) and all of Section 4 (`\Thm{Main}`,
`\Cor{MainCl}`, `\Cor{3}`, `\Cor{4}`, `\Cor{TF4}`, `\Cor{1H}`, `\Cor{1T}`, `\Cor{2HT}`,
`\Cor{5H}`, `\Cor{5T}`) from Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms
of exponential polynomials" (`arXiv:2412.07925v1`), together with a non-vacuity witness on a
non-degenerate multi-node, multi-order, non-polynomial instance.

## Main declarations

* Standard-base spanning helper: `HermiteInterp.standardHermiteBase_span_eq`.
* Main integral error theorem (`\Thm{Main}`): `HermiteInterp.thm_Main`.
* Classical Hermite integral error formulas (`\Cor{MainCl}`, `\Thm{*}` in Introduction):
  `HermiteInterp.cor_MainCl`, `HermiteInterp.thm_Intro`.
* Lagrange and generalized/classical Taylor integral remainder corollaries (`\Cor{3}`, `\Cor{4}`,
  `\Cor{TF4}`): `HermiteInterp.cor_3`, `HermiteInterp.cor_4`, `HermiteInterp.cor_TF4`.
* Two- and three-node hyperbolic and trigonometric corollaries (`\Cor{1H}`, repaired `\Cor{1T}`,
  `\Cor{2HT}`, `\Cor{5H}`, `\Cor{5T}`): `HermiteInterp.cor_1H`, `HermiteInterp.cor_1T`,
  `HermiteInterp.cor_2HT`, `HermiteInterp.cor_5H`, `HermiteInterp.cor_5T`.
* Intended-domain non-vacuity witness: `HermiteInterp.thm_Main_nonvacuity_witness`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2412.07925v1`):
  - Introduction `\Thm{*}` with `\eqref{ECl}` (lines 150–174).
  - Section 4: `\Thm{Main}` with `\eqref{EMain}` (lines 636–716), `\Cor{MainCl}` with
    `\eqref{EMainCl}` (lines 720–730), `\Cor{3}` (lines 734–743), `\Cor{4}` (lines 747–766),
    `\Cor{TF4}` (lines 770–776), `\Cor{1H}` (lines 779–787), `\Cor{1T}` (lines 789–797),
    `\Cor{2HT}` (lines 799–834), `\Cor{5H}` (lines 836–845), `\Cor{5T}` (lines 847–856).

## Formalization Notes

In `main.tex` (`arXiv:2412.07925v1`), `\Cor{1T}` (lines 789–797)
prints `(f'' - f)(t)` inside both integrands instead of `(D_c f)(t) = (f'' + f)(t)` for
`c = (1, 0, 1)`; `HermiteInterp.cor_1T` formalizes the repaired formula with `(f'' + f)(t)`.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2412_07925.HermiteInterp

/-! ### 1. Calculus, Integration by Parts, and Spanning Helpers -/

section Helpers

private lemma contDiffAt_iteratedDeriv_real {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ} {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (k + m : ℕ) f t) : ContDiffAt ℝ m (iteratedDeriv k f) t := by
  have h1 : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) t :=
    hf.iteratedFDeriv_right (by exact_mod_cast (by omega : m + k ≤ k + m))
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.contDiff.contDiffAt.comp t h1

private lemma continuousOn_iteratedDeriv_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {n k : ℕ}
    (hk : k ≤ n) {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) : ContinuousOn (iteratedDeriv k f) I :=
  (hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk) hI.uniqueDiffOn).congr
    (fun t ht ↦ (iteratedDerivWithin_of_isOpen hI ht).symm)

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {n k : ℕ}
    (hk : k + 1 ≤ n) {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have hcd : ContDiffAt ℝ (k + 1 : ℕ) f t :=
    (hf.contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast hk)
  have h1 : ContDiffAt ℝ 1 (iteratedDeriv k f) t := contDiffAt_iteratedDeriv_real (m := 1) hcd
  rw [iteratedDeriv_succ]
  exact (h1.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_sub_left {n β : ℕ} (c : Fin (n + 1) → ℂ) (a₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv β (ODE.characteristicSol n c) (a₀ - s))
      (-iteratedDeriv (β + 1) (ODE.characteristicSol n c) (a₀ - t)) t := by
  let ω := ODE.characteristicSol n c
  have hcd : ContDiffAt ℝ (β + 1 : ℕ) ω (a₀ - t) :=
    (ODE.contDiff_characteristicSol n c).contDiffAt.of_le le_top
  have h1 : ContDiffAt ℝ 1 (iteratedDeriv β ω) (a₀ - t) :=
    contDiffAt_iteratedDeriv_real (m := 1) hcd
  have hω : HasDerivAt (iteratedDeriv β ω) (iteratedDeriv (β + 1) ω (a₀ - t)) (a₀ - t) := by
    rw [iteratedDeriv_succ]
    exact (h1.differentiableAt one_ne_zero).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ a₀ - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub a₀
  have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv β (ODE.characteristicSol n c) (a₀ - s))
      (-iteratedDeriv (β + 1) (ODE.characteristicSol n c) (a₀ - t)) t := by
    refine (hω.scomp t hlin).congr_deriv ?_
    simp [ω]
  exact hcomp

private lemma continuous_iteratedDeriv_sub_left {n β : ℕ} (c : Fin (n + 1) → ℂ) (a₀ : ℝ) :
    Continuous (fun s : ℝ ↦ iteratedDeriv β (ODE.characteristicSol n c) (a₀ - s)) := by
  have hcd : ContDiff ℝ β (iteratedDeriv β (ODE.characteristicSol n c)) :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      contDiffAt_iteratedDeriv_real ((ODE.contDiff_characteristicSol n c).contDiffAt.of_le le_top)
  exact hcd.continuous.comp (continuous_const.sub continuous_id)

private lemma iteratedDeriv_iteratedDeriv_complex (a b : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    iteratedDeriv a (iteratedDeriv b f) t = iteratedDeriv (a + b) f t := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma constDiffOp_last_one_eq (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ODE.constCoeffDiffOp n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) f t =
      iteratedDeriv n f t := by
  rw [ODE.constCoeffDiffOp_apply, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · simp
  · intro k _ hk; simp [hk]

private lemma iteratedDeriv_characteristicSol_pureDeriv_complex {n j : ℕ} (hn : 1 ≤ n)
    (hj : j < n) (s : ℝ) :
    iteratedDeriv j
        (ODE.characteristicSol n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0)) s =
      ((((s ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) : ℝ) : ℂ))) := by
  let cℝ : Fin (n + 1) → ℝ := fun k ↦ if k = Fin.last n then 1 else 0
  let cℂ : Fin (n + 1) → ℂ := fun k ↦ if k = Fin.last n then 1 else 0
  have hc : cℂ = fun k ↦ (cℝ k : ℂ) := by
    ext k; simp only [cℂ, cℝ]; split_ifs <;> simp
  have hchar : ODE.characteristicSol n cℂ =
      fun t : ℝ ↦ ((t ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ) := by
    ext t; rw [hc, ← ODE.characteristicSol_ofReal, ODE.characteristicSol_pureDeriv hn t]
  have hreal_fun : (fun t : ℝ ↦ ((t ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun t : ℝ ↦ ((n - 1).factorial : ℝ)⁻¹ * t ^ (n - 1)) := by
    ext t; simp [div_eq_inv_mul]
  rw [show ODE.characteristicSol n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) =
      ODE.characteristicSol n cℂ from rfl, hchar, hreal_fun, iteratedDeriv_eq_iteratedFDeriv]
  have hcd : ContDiffAt ℝ j (fun t : ℝ ↦ ((n - 1).factorial : ℝ)⁻¹ * t ^ (n - 1)) s := by
    fun_prop
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hcd le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, ← iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedDeriv_const_mul_field]
  change ((((n - 1).factorial : ℝ)⁻¹ * iteratedDeriv j (· ^ (n - 1)) s : ℝ) : ℂ) = _
  rw [iteratedDeriv_pow]
  have hjn : j ≤ n - 1 := by omega
  have hfac1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hfac2 : ((n - 1 - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - j))
  have hdesc : (n - 1).descFactorial j = (n - 1).choose j * j.factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose (n - 1) j).trans (mul_comm _ _)
  have hmul : ((n - 1).descFactorial j * (n - 1 - j).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
    exact_mod_cast (by rw [hdesc]; exact Nat.choose_mul_factorial_mul_factorial hjn)
  congr 1
  calc ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).descFactorial j : ℝ) * s ^ (n - 1 - j))
      = (((n - 1).descFactorial j : ℝ) / ((n - 1).factorial : ℝ)) * s ^ (n - 1 - j) := by ring
    _ = ((n - 1 - j).factorial : ℝ)⁻¹ * s ^ (n - 1 - j) := by
        congr 1
        rw [div_eq_iff hfac1, ← hmul]
        field_simp [hfac2]
    _ = s ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) := by ring

private lemma ibp_iteratedDeriv_characteristicSol {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {n : ℕ} (c : Fin (n + 1) → ℂ) {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I)
    {a₀ x : ℝ} (ha₀ : a₀ ∈ I) (hx : x ∈ I) :
    ∀ k ≤ n, ∀ β : ℕ,
      ∫ t in a₀..x, iteratedDeriv k f t * iteratedDeriv β (ODE.characteristicSol n c) (a₀ - t) =
        (∑ i ∈ Finset.Icc 1 k,
          (iteratedDeriv (k - i) f x *
              iteratedDeriv (β + i - 1) (ODE.characteristicSol n c) (a₀ - x) -
            iteratedDeriv (k - i) f a₀ *
              iteratedDeriv (β + i - 1) (ODE.characteristicSol n c) 0)) +
        ∫ t in a₀..x, f t * iteratedDeriv (k + β) (ODE.characteristicSol n c) (a₀ - t) := by
  intro k
  induction k with
  | zero => intro _ β; simp
  | succ k ih =>
    intro hk β
    let ω := ODE.characteristicSol n c
    let U : ℝ → ℂ := fun t ↦ iteratedDeriv β ω (a₀ - t)
    let U' : ℝ → ℂ := fun t ↦ -iteratedDeriv (β + 1) ω (a₀ - t)
    let V : ℝ → ℂ := iteratedDeriv k f
    let V' : ℝ → ℂ := iteratedDeriv (k + 1) f
    have hsub : Set.uIcc a₀ x ⊆ I := hI_conv.ordConnected.uIcc_subset ha₀ hx
    have hU : ∀ t ∈ Set.uIcc a₀ x, HasDerivAt U (U' t) t := fun t _ ↦
      hasDerivAt_iteratedDeriv_sub_left c a₀ t
    have hV : ∀ t ∈ Set.uIcc a₀ x, HasDerivAt V (V' t) t := fun t ht ↦
      hasDerivAt_iteratedDeriv_of_contDiffOn hI_open hk hf (hsub ht)
    have hU'_int : IntervalIntegrable U' MeasureTheory.volume a₀ x :=
      (continuous_iteratedDeriv_sub_left c a₀).neg.continuousOn.intervalIntegrable
    have hV'_int : IntervalIntegrable V' MeasureTheory.volume a₀ x :=
      ((continuousOn_iteratedDeriv_of_contDiffOn hI_open hk hf).mono hsub).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
    have hcomm : (∫ t in a₀..x, iteratedDeriv (k + 1) f t * iteratedDeriv β ω (a₀ - t)) =
        ∫ t in a₀..x, U t * V' t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hneg_int : (∫ t in a₀..x, U' t * V t) =
        -∫ t in a₀..x, iteratedDeriv k f t * iteratedDeriv (β + 1) ω (a₀ - t) := by
      have hfun : (fun t ↦ U' t * V t) = fun t ↦ -(V t * iteratedDeriv (β + 1) ω (a₀ - t)) := by
        ext t; simp [U', V]; ring
      rw [hfun, intervalIntegral.integral_neg]
    rw [hcomm, hibp, hneg_int, sub_neg_eq_add, ih (Nat.le_of_succ_le hk) (β + 1)]
    have hsplit_sum :
        (∑ i ∈ Finset.Icc 1 (k + 1),
          (iteratedDeriv (k + 1 - i) f x * iteratedDeriv (β + i - 1) ω (a₀ - x) -
            iteratedDeriv (k + 1 - i) f a₀ * iteratedDeriv (β + i - 1) ω 0)) =
        (iteratedDeriv k f x * iteratedDeriv β ω (a₀ - x) -
            iteratedDeriv k f a₀ * iteratedDeriv β ω 0) +
          ∑ i ∈ Finset.Icc 1 k,
            (iteratedDeriv (k - i) f x * iteratedDeriv (β + 1 + i - 1) ω (a₀ - x) -
              iteratedDeriv (k - i) f a₀ * iteratedDeriv (β + 1 + i - 1) ω 0) := by
      rw [show Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2)]
      simp only [add_tsub_cancel_right]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hi; omega,
          by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          rw [show k + 1 - i = k - (i - 1) by omega,
            show β + i - 1 = β + 1 + (i - 1) - 1 by omega])
    rw [hsplit_sum, show U x * V x - U a₀ * V a₀ =
        iteratedDeriv k f x * iteratedDeriv β ω (a₀ - x) -
          iteratedDeriv k f a₀ * iteratedDeriv β ω 0 by simp [U, V, mul_comm]]
    rw [show k + (β + 1) = k + 1 + β by omega]
    ring

private lemma fin2_mk_zero (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl

private lemma fin2_mk_one (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl

private lemma vec2_zero (a₁ a₂ : ℝ) : (![a₁, a₂] : Fin 2 → ℝ) 0 = a₁ := rfl
private lemma vec2_one (a₁ a₂ : ℝ) : (![a₁, a₂] : Fin 2 → ℝ) 1 = a₂ := rfl
private lemma vec3_zero (a₁ a₂ a₃ : ℝ) : (![a₁, a₂, a₃] : Fin 3 → ℝ) 0 = a₁ := rfl
private lemma vec3_one (a₁ a₂ a₃ : ℝ) : (![a₁, a₂, a₃] : Fin 3 → ℝ) 1 = a₂ := rfl
private lemma vec3_two (a₁ a₂ a₃ : ℝ) : (![a₁, a₂, a₃] : Fin 3 → ℝ) 2 = a₃ := rfl

private lemma sum_fin_one_of_eq {k : ℕ} (hk : k = 1) (g : Fin k → ℂ) :
    ∑ β : Fin k, g β = g ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; exact Fin.sum_univ_one g

private lemma sum_fin_two_of_eq {k : ℕ} (hk : k = 2) (g : Fin k → ℂ) :
    ∑ β : Fin k, g β = g ⟨0, hk ▸ by decide⟩ + g ⟨1, hk ▸ by decide⟩ := by
  subst hk; exact Fin.sum_univ_two g

private lemma sum_vec2_one (g : (α : Fin 2) → Fin ((![1, 1] : Fin 2 → ℕ) α) → ℂ) :
    (∑ α : Fin 2, ∑ β : Fin ((![1, 1] : Fin 2 → ℕ) α), g α β) =
      g 0 ⟨0, by decide⟩ + g 1 ⟨0, by decide⟩ := by
  rw [Fin.sum_univ_two, sum_fin_one_of_eq (k := (![1, 1] : Fin 2 → ℕ) 0) rfl,
    sum_fin_one_of_eq (k := (![1, 1] : Fin 2 → ℕ) 1) rfl]

private lemma sum_vec2_two (g : (α : Fin 2) → Fin ((![2, 2] : Fin 2 → ℕ) α) → ℂ) :
    (∑ α : Fin 2, ∑ β : Fin ((![2, 2] : Fin 2 → ℕ) α), g α β) =
      (g 0 ⟨0, by decide⟩ + g 0 ⟨1, by decide⟩) +
        (g 1 ⟨0, by decide⟩ + g 1 ⟨1, by decide⟩) := by
  rw [Fin.sum_univ_two, sum_fin_two_of_eq (k := (![2, 2] : Fin 2 → ℕ) 0) rfl,
    sum_fin_two_of_eq (k := (![2, 2] : Fin 2 → ℕ) 1) rfl]

private lemma sum_vec3_one (g : (α : Fin 3) → Fin ((![1, 1, 1] : Fin 3 → ℕ) α) → ℂ) :
    (∑ α : Fin 3, ∑ β : Fin ((![1, 1, 1] : Fin 3 → ℕ) α), g α β) =
      g 0 ⟨0, by decide⟩ + g 1 ⟨0, by decide⟩ + g 2 ⟨0, by decide⟩ := by
  rw [Fin.sum_univ_three, sum_fin_one_of_eq (k := (![1, 1, 1] : Fin 3 → ℕ) 0) rfl,
    sum_fin_one_of_eq (k := (![1, 1, 1] : Fin 3 → ℕ) 1) rfl,
    sum_fin_one_of_eq (k := (![1, 1, 1] : Fin 3 → ℕ) 2) rfl]

end Helpers

/-! ### 2. Main Theorem (`\Thm{Main}`) and Classical Corollaries (`\Cor{MainCl}`, `\Thm{*}`) -/

section MainTheoremSection

/-- Any standard Hermite base of `ODE.constCoeffSolSpaceOn n c I` on a nonempty open convex
set `I` spans `ODE.constCoeffSolSpaceOn n c I`. -/
theorem standardHermiteBase_span_eq {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {ℓ n : ℕ} {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m)
    {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)}
    (hχ : IsStandardHermiteBase I a m (ODE.constCoeffSolSpaceOn n c I) χ) :
    Submodule.span ℂ (Set.range fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) =
      ODE.constCoeffSolSpaceOn n c I := by
  have hN : ∀ i : Fin ℓ, m i - 1 ≤ n := fun i ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)
    rw [hs.sum_eq] at hle
    omega
  have hIne : I.Nonempty := ⟨a ⟨0, hs.one_le_nodes⟩, hs.mem _⟩
  have hdim := ODE.finrank_constCoeffSolSpaceOn hs.one_le_dim hlast hI_open hI_conv hIne
  exact hχ.span_eq hI_open hs.mem hN (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n c I)
    hs.one_le_dim hs.sum_eq hdim

private lemma thm_Main_boundary_a_sum {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    (hlast : c (Fin.last n) = 1) (f : ℝ → ℂ) (a₀ : ℝ) {β : ℕ} (hβ_lt : β < n) :
    (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
      iteratedDeriv (k.1 - i) f a₀ * iteratedDeriv (β + i - 1) (ODE.characteristicSol n c) 0) =
      iteratedDeriv β f a₀ := by
  let ω := ODE.characteristicSol n c
  have hsig1 :
      (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
        iteratedDeriv (k.1 - i) f a₀ * iteratedDeriv (β + i - 1) ω 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))).sigma (fun k ↦ Finset.Icc 1 k.1),
        c p.1 * (iteratedDeriv (p.1.1 - p.2) f a₀ * iteratedDeriv (β + p.2 - 1) ω 0) := by
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_sigma (Finset.univ : Finset (Fin (n + 1)))
      (fun k : Fin (n + 1) ↦ Finset.Icc 1 k.1)
      (fun p ↦ c p.1 *
        (iteratedDeriv (p.1.1 - p.2) f a₀ * iteratedDeriv (β + p.2 - 1) ω 0))).symm
  have hsig2 :
      (∑ q ∈ (Finset.univ : Finset (Fin n)).sigma (fun j ↦ Finset.range (n - j.1)),
        (if h : q.2 + q.1.1 + 1 < n + 1 then c ⟨q.2 + q.1.1 + 1, h⟩ else 0) *
          (iteratedDeriv q.1.1 f a₀ * iteratedDeriv (β + q.2) ω 0)) =
      ∑ j : Fin n, iteratedDeriv j.1 f a₀ *
        ∑ r : Fin (n - j.1),
          c ⟨r.1 + j.1 + 1, by omega⟩ * iteratedDeriv (β + r.1) ω 0 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dite_eq_left (by omega : r.1 + j.1 + 1 < n + 1)]
    ring
  have hbij :
      (∑ p ∈ (Finset.univ : Finset (Fin (n + 1))).sigma (fun k ↦ Finset.Icc 1 k.1),
        c p.1 * (iteratedDeriv (p.1.1 - p.2) f a₀ * iteratedDeriv (β + p.2 - 1) ω 0)) =
      ∑ q ∈ (Finset.univ : Finset (Fin n)).sigma (fun j ↦ Finset.range (n - j.1)),
        (if h : q.2 + q.1.1 + 1 < n + 1 then c ⟨q.2 + q.1.1 + 1, h⟩ else 0) *
          (iteratedDeriv q.1.1 f a₀ * iteratedDeriv (β + q.2) ω 0) := by
    refine Finset.sum_bij
      (fun p hp ↦ ⟨⟨p.1.1 - p.2, by
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp; omega⟩, p.2 - 1⟩)
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp; omega)⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
        have h1 := congrArg (fun q : Σ j : Fin n, ℕ ↦ q.1.1) h
        have h2 := congrArg (fun q : Σ j : Fin n, ℕ ↦ q.2) h
        dsimp at h1 h2
        exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq (by omega)))
      (fun q hq ↦ by
        rw [Finset.mem_sigma, Finset.mem_range] at hq
        have hq1 := q.1.isLt
        have hlt : q.2 + q.1.1 + 1 < n + 1 := by omega
        refine ⟨⟨⟨q.2 + q.1.1 + 1, hlt⟩, q.2 + 1⟩, ?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · exact Nat.succ_le_succ (Nat.zero_le q.2)
          · exact show q.2 + 1 ≤ (⟨q.2 + q.1.1 + 1, hlt⟩ : Fin (n + 1)).1 by dsimp; omega
        · exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq rfl))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hlt : p.2 - 1 + (p.1.1 - p.2) + 1 < n + 1 := by omega
        rw [dite_eq_left hlt]
        have hk' : (⟨p.2 - 1 + (p.1.1 - p.2) + 1, hlt⟩ : Fin (n + 1)) = p.1 :=
          Fin.ext (by dsimp; omega)
        have hb' : β + (p.2 - 1) = β + p.2 - 1 := by omega
        rw [hk', hb'])
  rw [hsig1, hbij, hsig2]
  have hpp : ∀ j : Fin n,
      (∑ r : Fin (n - j.1), c ⟨r.1 + j.1 + 1, by omega⟩ * iteratedDeriv (β + r.1) ω 0) =
        if j.1 = β then 1 else 0 := fun j ↦ (lem_PP hn hlast j.isLt hβ_lt).symm
  simp_rw [hpp]
  rw [Finset.sum_eq_single_of_mem ⟨β, hβ_lt⟩ (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [show j.1 ≠ β from fun h ↦ hj (Fin.ext h)]

private lemma thm_Main_coeff_eval {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {a₀ x : ℝ} (ha₀ : a₀ ∈ I) (hx : x ∈ I)
    {β : ℕ} (hβ_lt : β < n) :
    iteratedDeriv β f a₀ +
      ∫ t in a₀..x, ODE.constCoeffDiffOp n c f t *
        iteratedDeriv β (ODE.characteristicSol n c) (a₀ - t) =
      ∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
        iteratedDeriv (k.1 - i) f x *
          iteratedDeriv (β + i - 1) (ODE.characteristicSol n c) (a₀ - x) := by
  let ω := ODE.characteristicSol n c
  have hω_sol := ODE.isConstCoeffSol_characteristicSol hn hlast
  have hsub : Set.uIcc a₀ x ⊆ I := hI_conv.ordConnected.uIcc_subset ha₀ hx
  have hint_k : ∀ k : Fin (n + 1), IntervalIntegrable
      (fun t ↦ c k * (iteratedDeriv k.1 f t * iteratedDeriv β ω (a₀ - t)))
      MeasureTheory.volume a₀ x := fun k ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (((continuousOn_iteratedDeriv_of_contDiffOn hI_open
      (Nat.le_of_lt_succ k.isLt) hf).mono hsub).mul
      (continuous_iteratedDeriv_sub_left c a₀).continuousOn)
  have hsum_int :
      (∫ t in a₀..x, ODE.constCoeffDiffOp n c f t * iteratedDeriv β ω (a₀ - t)) =
        ∑ k : Fin (n + 1), c k *
          ∫ t in a₀..x, iteratedDeriv k.1 f t * iteratedDeriv β ω (a₀ - t) := by
    have hfun : (fun t ↦ ODE.constCoeffDiffOp n c f t * iteratedDeriv β ω (a₀ - t)) =
        fun t ↦ ∑ k : Fin (n + 1),
          c k * (iteratedDeriv k.1 f t * iteratedDeriv β ω (a₀ - t)) := by
      ext t
      rw [ODE.constCoeffDiffOp_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  rw [hsum_int]
  have hibp_sum :
      (∑ k : Fin (n + 1), c k *
        ∫ t in a₀..x, iteratedDeriv k.1 f t * iteratedDeriv β ω (a₀ - t)) =
      (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
          iteratedDeriv (k.1 - i) f x * iteratedDeriv (β + i - 1) ω (a₀ - x)) -
        (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
          iteratedDeriv (k.1 - i) f a₀ * iteratedDeriv (β + i - 1) ω 0) +
        ∑ k : Fin (n + 1), c k *
          ∫ t in a₀..x, f t * iteratedDeriv (k.1 + β) ω (a₀ - t) := by
    have hibp_k :
        (∑ k : Fin (n + 1), c k *
          ∫ t in a₀..x, iteratedDeriv k.1 f t * iteratedDeriv β ω (a₀ - t)) =
        ∑ k : Fin (n + 1), c k *
          ((∑ i ∈ Finset.Icc 1 k.1,
            (iteratedDeriv (k.1 - i) f x * iteratedDeriv (β + i - 1) ω (a₀ - x) -
              iteratedDeriv (k.1 - i) f a₀ * iteratedDeriv (β + i - 1) ω 0)) +
            ∫ t in a₀..x, f t * iteratedDeriv (k.1 + β) ω (a₀ - t)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ibp_iteratedDeriv_characteristicSol hI_open hI_conv c hf ha₀ hx k.1
          (Nat.le_of_lt_succ k.isLt) β]
    rw [hibp_k]
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have hrem_zero :
      (∑ k : Fin (n + 1), c k *
        ∫ t in a₀..x, f t * iteratedDeriv (k.1 + β) ω (a₀ - t)) = 0 := by
    have hint_r : ∀ k : Fin (n + 1), IntervalIntegrable
        (fun t ↦ c k * (f t * iteratedDeriv (k.1 + β) ω (a₀ - t)))
        MeasureTheory.volume a₀ x := fun k ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((hf.continuousOn.mono hsub).mul
        (continuous_iteratedDeriv_sub_left c a₀).continuousOn)
    have h1 :
        (∑ k : Fin (n + 1), c k *
          ∫ t in a₀..x, f t * iteratedDeriv (k.1 + β) ω (a₀ - t)) =
        ∫ t in a₀..x, ∑ k : Fin (n + 1),
          c k * (f t * iteratedDeriv (k.1 + β) ω (a₀ - t)) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_finsetSum fun k _ ↦ hint_r k).symm
    rw [h1]
    have hsol_b : ODE.IsConstCoeffSol n c (iteratedDeriv β ω) :=
      hω_sol.iteratedDeriv ((ODE.contDiff_characteristicSol n c).of_le le_top)
    have hzero : (fun t ↦ ∑ k : Fin (n + 1),
        c k * (f t * iteratedDeriv (k.1 + β) ω (a₀ - t))) = fun _ ↦ 0 := by
      ext t
      have hstep : (∑ k : Fin (n + 1), c k * (f t * iteratedDeriv (k.1 + β) ω (a₀ - t))) =
          f t * ODE.constCoeffDiffOp n c (iteratedDeriv β ω) (a₀ - t) := by
        rw [ODE.constCoeffDiffOp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iteratedDeriv_iteratedDeriv_complex]
        ring
      rw [hstep, hsol_b.2 (a₀ - t), mul_zero]
    rw [hzero, intervalIntegral.integral_zero]
  rw [hibp_sum, hrem_zero, add_zero, thm_Main_boundary_a_sum hn hlast f a₀ hβ_lt]
  ring

/-- **Main Theorem** (`\Thm{Main}`, `\eqref{EMain}`): integral error representation for
generalized Hermite interpolation in the kernel of a monic constant-coefficient linear
differential operator `ODE.constCoeffDiffOp n c`. -/
theorem thm_Main {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {ℓ n : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m)
    {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)}
    (hχ : IsStandardHermiteBase I a m (ODE.constCoeffSolSpaceOn n c I) χ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    f x = ∑ α : Fin ℓ, ∑ β : Fin (m α),
      (iteratedDeriv β.1 f (a α) +
        ∫ t in (a α)..x, ODE.constCoeffDiffOp n c f t *
          iteratedDeriv β.1 (ODE.characteristicSol n c) (a α - t)) *
        χ α β ⟨x, hx⟩ := by
  let ω := ODE.characteristicSol n c
  have hω_sol := ODE.isConstCoeffSol_characteristicSol hs.one_le_dim hlast
  have hN : ∀ i : Fin ℓ, m i - 1 ≤ n := fun i ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)
    rw [hs.sum_eq] at hle
    omega
  have hspan := standardHermiteBase_span_eq hI_open hI_conv hs hlast hχ
  refine Eq.symm (calc
    ∑ α : Fin ℓ, ∑ β : Fin (m α),
        (iteratedDeriv β.1 f (a α) +
          ∫ t in (a α)..x, ODE.constCoeffDiffOp n c f t * iteratedDeriv β.1 ω (a α - t)) *
          χ α β ⟨x, hx⟩
      = ∑ α : Fin ℓ, ∑ β : Fin (m α),
          (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
            iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
            χ α β ⟨x, hx⟩ := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        have hβ_lt : β.1 < n := by
          have hmα : m α ≤ n := hs.sum_eq ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ α)
          omega
        rw [thm_Main_coeff_eval hI_open hI_conv hs.one_le_dim hlast hf (hs.mem α) hx hβ_lt]
    _ = ∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
          ∑ α : Fin ℓ, ∑ β : Fin (m α),
            (iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
              χ α β ⟨x, hx⟩ := by
        have hswap1 :
            (∑ α : Fin ℓ, ∑ β : Fin (m α),
              (∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
                iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
                χ α β ⟨x, hx⟩) =
            ∑ k : Fin (n + 1), ∑ α : Fin ℓ, ∑ β : Fin (m α),
              (c k * ∑ i ∈ Finset.Icc 1 k.1,
                iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
                χ α β ⟨x, hx⟩ := by
          trans (∑ α : Fin ℓ, ∑ k : Fin (n + 1), ∑ β : Fin (m α),
            (c k * ∑ i ∈ Finset.Icc 1 k.1,
              iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
              χ α β ⟨x, hx⟩)
          · refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        have hswap2 :
            (∑ α : Fin ℓ, ∑ β : Fin (m α),
              (c k * ∑ i ∈ Finset.Icc 1 k.1,
                iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
                χ α β ⟨x, hx⟩) =
            ∑ α : Fin ℓ, ∑ β : Fin (m α), ∑ i ∈ Finset.Icc 1 k.1,
              c k * ((iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
                χ α β ⟨x, hx⟩) := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hswap2]
        trans (∑ α : Fin ℓ, ∑ i ∈ Finset.Icc 1 k.1, ∑ β : Fin (m α),
          c k * ((iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x)) *
            χ α β ⟨x, hx⟩))
        · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← Finset.mul_sum]
    _ = ∑ k : Fin (n + 1), c k * ∑ i ∈ Finset.Icc 1 k.1,
          iteratedDeriv (k.1 - i) f x * iteratedDeriv (i - 1) ω 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) <|
          Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        let F : ℝ → ℂ := fun t ↦ iteratedDeriv (k.1 - i) f x * iteratedDeriv (i - 1) ω (t - x)
        have hF_sol : ODE.IsConstCoeffSol n c F := by
          have h1 : ODE.IsConstCoeffSol n c (iteratedDeriv (i - 1) ω) :=
            hω_sol.iteratedDeriv ((ODE.contDiff_characteristicSol n c).of_le le_top)
          have h2 : ODE.IsConstCoeffSol n c (fun t ↦ iteratedDeriv (i - 1) ω (t - x)) := by
            simpa only [sub_eq_add_neg] using h1.comp_add_const (-x)
          exact h2.smul (iteratedDeriv (k.1 - i) f x)
        have hF_mem : I.domRestrict F ∈ ODE.constCoeffSolSpaceOn n c I :=
          (ODE.mem_constCoeffSolSpaceOn_restrict_iff n c hI_open F).mpr (hF_sol.on I)
        have hF_sum := congrFun (hχ.eq_sum hI_open hs.mem hN
          (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n c I) hspan hF_mem) ⟨x, hx⟩
        simp only [Set.domRestrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hF_sum
        have hF_eval : F x = iteratedDeriv (k.1 - i) f x * iteratedDeriv (i - 1) ω 0 := by
          simp [F]
        rw [← hF_eval, hF_sum]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [ODE.iteratedDerivOn_restrict hI_open β.1 F (hs.mem α)]
        have hF_deriv : iteratedDeriv β.1 F (a α) =
            iteratedDeriv (k.1 - i) f x * iteratedDeriv (β.1 + i - 1) ω (a α - x) := by
          have hfun : F = fun t ↦ iteratedDeriv (k.1 - i) f x *
              iteratedDeriv (i - 1) ω (t + (-x)) := by
            ext t; simp [F, sub_eq_add_neg]
          rw [hfun, iteratedDeriv_const_mul_field,
            congrFun (iteratedDeriv_comp_add_const β.1 (iteratedDeriv (i - 1) ω) (-x)) (a α),
            iteratedDeriv_iteratedDeriv_complex, show a α + -x = a α - x by ring,
            show β.1 + (i - 1) = β.1 + i - 1 by omega]
        rw [hF_deriv]
    _ = f x := by
        rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
        · rw [hlast, one_mul, Fin.val_last]
          rw [Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hs.one_le_dim, le_rfl⟩)]
          · rw [Nat.sub_self, iteratedDeriv_zero,
              ODE.iteratedDeriv_characteristicSol_zero hs.one_le_dim hlast
                (Nat.sub_lt hs.one_le_dim Nat.one_pos)]
            simp
          · intro i hi hine
            rw [Finset.mem_Icc] at hi
            rw [ODE.iteratedDeriv_characteristicSol_zero hs.one_le_dim hlast (by omega : i - 1 < n)]
            simp [show i - 1 ≠ n - 1 by omega]
        · intro k _ hk
          have hk_lt : k.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
            (fun h ↦ hk (Fin.ext h))
          have hzero_k : ∑ i ∈ Finset.Icc 1 k.1,
              iteratedDeriv (k.1 - i) f x * iteratedDeriv (i - 1) ω 0 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [ODE.iteratedDeriv_characteristicSol_zero hs.one_le_dim hlast (by omega : i - 1 < n)]
            simp [show i - 1 ≠ n - 1 by omega]
          rw [hzero_k, mul_zero])

/-- **Corollary MainCl** (`\Cor{MainCl}`, `\eqref{EMainCl}`): classical Hermite interpolation
error representation in terms of the classical Hermite basic polynomials `H_{α,β}`. -/
theorem cor_MainCl {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {ℓ n : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    f x = ∑ α : Fin ℓ, ∑ β : Fin (m α),
      (iteratedDeriv β.1 f (a α) +
        ∫ t in (a α)..x, iteratedDeriv n f t *
          ((((a α - t) ^ (n - 1 - β.1) / ((n - 1 - β.1).factorial : ℝ) : ℝ) : ℂ))) *
        (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ) := by
  let c : Fin (n + 1) → ℂ := fun k ↦ if k = Fin.last n then 1 else 0
  have hlast : c (Fin.last n) = 1 := by simp [c]
  have hmain := thm_Main hI_open hI_conv hs hlast (classicalHermitePoly_isStandardHermiteBase
    hI_open hs) hf hx
  rw [hmain]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hβ_lt : β.1 < n := by
    have hmα : m α ≤ n := hs.sum_eq ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ α)
    omega
  simp only [Set.domRestrict_apply]
  congr 1
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [constDiffOp_last_one_eq,
    iteratedDeriv_characteristicSol_pureDeriv_complex hs.one_le_dim hβ_lt]

/-- **Introduction Theorem** (`\Thm{*}`, `\eqref{ECl}`): Peano / Green kernel integral remainder
representation over `I` for classical Hermite interpolation, together with `IntegrableOn` of the
Peano kernel integrand on `I`. -/
theorem thm_Intro {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {ℓ n : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    MeasureTheory.IntegrableOn
        (fun t ↦ iteratedDeriv n f t * (peanoHermiteKernel n a m x t : ℂ)) I ∧
      f x = ∑ α : Fin ℓ, ∑ β : Fin (m α),
        iteratedDeriv β.1 f (a α) * (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ) +
        ∫ t in I, iteratedDeriv n f t * (peanoHermiteKernel n a m x t : ℂ) := by
  let g : (α : Fin ℓ) → Fin (m α) → ℝ → ℂ := fun α β t ↦
    iteratedDeriv n f t *
      ((((a α - t) ^ (n - 1 - β.1) / ((n - 1 - β.1).factorial : ℝ) : ℝ) : ℂ) *
        (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ))
  have hg_cont : ∀ (α : Fin ℓ) (β : Fin (m α)), ContinuousOn (g α β) (Set.uIcc (a α) x) :=
    fun α β ↦ by
      have hsub : Set.uIcc (a α) x ⊆ I := hI_conv.ordConnected.uIcc_subset (hs.mem α) hx
      have hf_cont : ContinuousOn (iteratedDeriv n f) (Set.uIcc (a α) x) :=
        (continuousOn_iteratedDeriv_of_contDiffOn hI_open le_rfl hf).mono hsub
      have hpoly_cont : Continuous fun t : ℝ ↦
          ((((a α - t) ^ (n - 1 - β.1) / ((n - 1 - β.1).factorial : ℝ) : ℝ) : ℂ) *
            (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ)) := by
        fun_prop
      exact hf_cont.mul hpoly_cont.continuousOn
  have hg_int_left : ∀ (α : Fin ℓ) (β : Fin (m α)),
      MeasureTheory.IntegrableOn (Set.indicator (Set.Ioc (a α) x) (g α β)) I := fun α β ↦ by
    have hIcc : MeasureTheory.IntegrableOn (g α β) (Set.uIcc (a α) x) MeasureTheory.volume :=
      (hg_cont α β).integrableOn_uIcc
    have hIoc : MeasureTheory.IntegrableOn (g α β) (Set.Ioc (a α) x) MeasureTheory.volume :=
      hIcc.mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)
    exact (hIoc.integrable_indicator measurableSet_Ioc).integrableOn
  have hg_int_right : ∀ (α : Fin ℓ) (β : Fin (m α)),
      MeasureTheory.IntegrableOn (Set.indicator (Set.Ioc x (a α)) (g α β)) I := fun α β ↦ by
    have hIcc : MeasureTheory.IntegrableOn (g α β) (Set.uIcc (a α) x) MeasureTheory.volume :=
      (hg_cont α β).integrableOn_uIcc
    have hIoc : MeasureTheory.IntegrableOn (g α β) (Set.Ioc x (a α)) MeasureTheory.volume :=
      hIcc.mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc')
    exact (hIoc.integrable_indicator measurableSet_Ioc).integrableOn
  have hpeano_eq :
      (fun t ↦ iteratedDeriv n f t * (peanoHermiteKernel n a m x t : ℂ)) =
        fun t ↦ ∑ α : Fin ℓ, ∑ β : Fin (m α),
          (Set.indicator (Set.Ioc (a α) x) (g α β) t -
            Set.indicator (Set.Ioc x (a α)) (g α β) t) := by
    ext t
    rw [peanoHermiteKernel_eq_sum_indicator n hs.strictMono m x t]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hexp : n - β.1 - 1 = n - 1 - β.1 := by omega
    rw [hexp]
    by_cases h1 : t ∈ Set.Ioc (a α) x <;> by_cases h2 : t ∈ Set.Ioc x (a α)
    · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
    · simp only [g, h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one]
    · simp only [g, h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        Complex.ofReal_one, Complex.ofReal_zero, zero_sub, mul_neg, mul_one]
    · simp [h1, h2]
  have hint_peano : MeasureTheory.IntegrableOn
      (fun t ↦ iteratedDeriv n f t * (peanoHermiteKernel n a m x t : ℂ)) I := by
    rw [hpeano_eq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun α _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun β _ ↦
        (hg_int_left α β).sub (hg_int_right α β)
  refine ⟨hint_peano, ?_⟩
  have hint_eval :
      (∫ t in I, iteratedDeriv n f t * (peanoHermiteKernel n a m x t : ℂ)) =
        ∑ α : Fin ℓ, ∑ β : Fin (m α),
          (∫ t in (a α)..x, iteratedDeriv n f t *
            ((((a α - t) ^ (n - 1 - β.1) / ((n - 1 - β.1).factorial : ℝ) : ℝ) : ℂ))) *
            (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ) := by
    rw [hpeano_eq]
    have hsum1 :
        (∫ t in I, ∑ α : Fin ℓ, ∑ β : Fin (m α),
          (Set.indicator (Set.Ioc (a α) x) (g α β) t -
            Set.indicator (Set.Ioc x (a α)) (g α β) t)) =
        ∑ α : Fin ℓ, ∫ t in I, ∑ β : Fin (m α),
          (Set.indicator (Set.Ioc (a α) x) (g α β) t -
            Set.indicator (Set.Ioc x (a α)) (g α β) t) :=
      MeasureTheory.integral_finsetSum Finset.univ fun α _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun β _ ↦
          (hg_int_left α β).sub (hg_int_right α β)
    rw [hsum1]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsum2 :
        (∫ t in I, ∑ β : Fin (m α), (Set.indicator (Set.Ioc (a α) x) (g α β) t -
          Set.indicator (Set.Ioc x (a α)) (g α β) t)) =
        ∑ β : Fin (m α), ∫ t in I, (Set.indicator (Set.Ioc (a α) x) (g α β) t -
          Set.indicator (Set.Ioc x (a α)) (g α β) t) :=
      MeasureTheory.integral_finsetSum Finset.univ fun β _ ↦
        (hg_int_left α β).sub (hg_int_right α β)
    rw [hsum2]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsub : Set.uIcc (a α) x ⊆ I := hI_conv.ordConnected.uIcc_subset (hs.mem α) hx
    have hsub1 : Set.Ioc (a α) x ⊆ I := (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc).trans
      hsub
    have hsub2 : Set.Ioc x (a α) ⊆ I := (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc').trans
      hsub
    have hint_sub : (∫ t in Set.Ioc (a α) x, g α β t) - (∫ t in Set.Ioc x (a α), g α β t) =
        ∫ t in (a α)..x, g α β t := by
      rcases le_total (a α) x with hle | hle
      · rw [Set.Ioc_eq_empty (not_lt.mpr hle), MeasureTheory.setIntegral_empty, sub_zero,
          intervalIntegral.integral_of_le hle]
      · rw [Set.Ioc_eq_empty (not_lt.mpr hle), MeasureTheory.setIntegral_empty, zero_sub,
          intervalIntegral.integral_of_ge hle]
    rw [MeasureTheory.integral_sub (hg_int_left α β) (hg_int_right α β),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub1, Set.inter_eq_right.mpr hsub2, hint_sub,
      show (fun t ↦ g α β t) = fun t ↦ (iteratedDeriv n f t *
        ((((a α - t) ^ (n - 1 - β.1) / ((n - 1 - β.1).factorial : ℝ) : ℝ) : ℂ))) *
        (((classicalHermitePoly a m α β.1).eval x : ℝ) : ℂ) from by
      ext t; simp [g, mul_assoc], intervalIntegral.integral_mul_const]
  rw [cor_MainCl hI_open hI_conv hs hf hx, hint_eval]
  simp_rw [add_mul, Finset.sum_add_distrib]

end MainTheoremSection

/-! ### 3. Lagrange and Taylor Corollaries (`\Cor{3}`, `\Cor{4}`, `\Cor{TF4}`) -/

section LagrangeAndTaylor

/-- **Corollary 3** (`\Cor{3}`): integral error representation for Lagrange interpolation at `n ≥ 1`
pairwise distinct nodes `a : Fin n → ℝ` in an open convex set `I ⊆ ℝ`. -/
theorem cor_3 {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha_inj : Function.Injective a) (ha_mem : ∀ i, a i ∈ I)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    f x = ∑ α : Fin n,
      (f (a α) + ∫ t in (a α)..x, iteratedDeriv n f t *
        ((((a α - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ))) *
        ((∏ j ∈ Finset.univ.erase α, ((x - a j) / (a α - a j)) : ℝ) : ℂ) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort a
  let a' : Fin n → ℝ := a ∘ σ
  have ha'_strict : StrictMono a' :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha_inj.comp σ.injective)
  have hs : IsHermiteInterpSystem I n a' (fun _ ↦ 1) :=
    ⟨hn, hn, ha'_strict, fun i ↦ ha_mem (σ i), fun _ ↦ le_rfl, by simp⟩
  let c : Fin (n + 1) → ℂ := fun k ↦ if k = Fin.last n then 1 else 0
  have hlast : c (Fin.last n) = 1 := by simp [c]
  have hmain := thm_Main hI_open hI_conv hs hlast (exa_3 hI_open hs) hf hx
  rw [hmain]
  have hperm :
      (∑ α' : Fin n, ∑ β : Fin 1,
        (iteratedDeriv β.1 f (a' α') +
          ∫ t in (a' α')..x, ODE.constCoeffDiffOp n c f t *
            iteratedDeriv β.1 (ODE.characteristicSol n c) (a' α' - t)) *
          lagrangeHermiteBase I a' α' β ⟨x, hx⟩) =
      ∑ α' : Fin n,
        (f (a (σ α')) + ∫ t in (a (σ α'))..x, iteratedDeriv n f t *
          ((((a (σ α') - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ))) *
          ((∏ j ∈ Finset.univ.erase (σ α'), ((x - a j) / (a (σ α') - a j)) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_zero, lagrangeHermiteBase_apply]
    have hint_eq :
        (∫ t in (a' α')..x, ODE.constCoeffDiffOp n c f t *
          ODE.characteristicSol n c (a' α' - t)) =
        ∫ t in (a (σ α'))..x, iteratedDeriv n f t *
          ((((a (σ α') - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [constDiffOp_last_one_eq, ODE.characteristicSol_pureDeriv_complex hn]
      push_cast
      rfl
    have hprod_eq :
        (∏ j' ∈ Finset.univ.erase α', (((x - a' j' : ℝ) : ℂ) / ((a' α' - a' j' : ℝ) : ℂ))) =
        ((∏ j ∈ Finset.univ.erase (σ α'), ((x - a j) / (a (σ α') - a j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_bij (fun j' _ ↦ σ j')
        (fun j' hj' ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj').1 (σ.injective h), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 ((Equiv.symm_apply_eq σ).mp h),
           Finset.mem_univ _⟩, σ.apply_symm_apply j⟩)
        (fun j' _ ↦ by simp [a'])
    rw [hint_eq, hprod_eq]; rfl
  rw [hperm]
  exact Equiv.sum_comp σ fun α ↦
    (f (a α) + ∫ t in (a α)..x, iteratedDeriv n f t *
      ((((a α - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ))) *
      ((∏ j ∈ Finset.univ.erase α, ((x - a j) / (a α - a j)) : ℝ) : ℂ)

/-- **Corollary 4** (`\Cor{4}`): generalized Taylor theorem with integral remainder for any
monic constant-coefficient differential operator `ODE.constCoeffDiffOp n c`. -/
theorem cor_4 {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ∈ I) {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    f x = (∑ β : Fin n, iteratedDeriv β.1 f a *
        (∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a))) +
      ∫ t in a..x, ODE.constCoeffDiffOp n c f t * ODE.characteristicSol n c (x - t) := by
  have hs : IsHermiteInterpSystem (ℓ := 1) I n (fun _ ↦ a) (fun _ ↦ n) :=
    (isHermiteInterpSystem_singleton_iff I n a).mpr ⟨hn, ha⟩
  have hmain := thm_Main hI_open hI_conv hs hlast (exa_4_plus hI_open hn hlast ha) hf hx
  rw [hmain, Fin.sum_univ_one]
  simp only [generalizedTaylorHermiteBase_apply]
  have hsplit :
      (∑ β : Fin n, (iteratedDeriv β.1 f a +
        ∫ t in a..x, ODE.constCoeffDiffOp n c f t *
          iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a)) =
      (∑ β : Fin n, iteratedDeriv β.1 f a *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a)) +
      ∑ β : Fin n, (∫ t in a..x, ODE.constCoeffDiffOp n c f t *
          iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  have hsub : Set.uIcc a x ⊆ I := hI_conv.ordConnected.uIcc_subset ha hx
  have hint_β : ∀ β : Fin n, IntervalIntegrable
      (fun t ↦ (ODE.constCoeffDiffOp n c f t *
        iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a))
      MeasureTheory.volume a x := fun β ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((ODE.continuousOn_constCoeffDiffOp c hI_open hf).mono hsub).mul
      (continuous_iteratedDeriv_sub_left c a).continuousOn).mul continuousOn_const
  have hsum_int :
      (∑ β : Fin n, (∫ t in a..x, ODE.constCoeffDiffOp n c f t *
          iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a)) =
      ∫ t in a..x, ∑ β : Fin n, (ODE.constCoeffDiffOp n c f t *
        iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
        ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a) := by
    simp_rw [← intervalIntegral.integral_mul_const]
    exact (intervalIntegral.integral_finsetSum fun β _ ↦ hint_β β).symm
  rw [hsum_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hω_mem : ODE.characteristicSol n c ∈ ODE.constCoeffSolSpace n c :=
    (ODE.mem_constCoeffSolSpace_iff n c _).mpr (ODE.isConstCoeffSol_characteristicSol hn hlast)
  have hAF := thm_AF hn hlast hω_mem (x - a) (a - t)
  rw [show (x - a) + (a - t) = x - t by ring] at hAF
  calc
    (∑ β : Fin n, (ODE.constCoeffDiffOp n c f t *
        iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t)) *
      ∑ i : Fin (n - β.1), c ⟨i.1 + β.1 + 1, by omega⟩ *
        iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a))
      = ODE.constCoeffDiffOp n c f t *
          ∑ β : Fin n, ∑ i : Fin (n - β.1),
            c ⟨i.1 + β.1 + 1, by omega⟩ *
              iteratedDeriv i.1 (ODE.characteristicSol n c) (x - a) *
              iteratedDeriv β.1 (ODE.characteristicSol n c) (a - t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ODE.constCoeffDiffOp n c f t * ODE.characteristicSol n c (x - t) := by rw [← hAF]

/-- **Corollary TF4** (`\Cor{TF4}`): classical Taylor theorem with integral remainder term,
derived directly from `cor_4`. -/
theorem cor_TF4 {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ∈ I) {f : ℝ → ℂ} (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ I) :
    f x = (∑ β : Fin n, iteratedDeriv β.1 f a *
        ((((x - a) ^ β.1 / (β.1.factorial : ℝ) : ℝ) : ℂ))) +
      ∫ t in a..x, iteratedDeriv n f t *
        ((((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)) := by
  let c : Fin (n + 1) → ℂ := fun k ↦ if k = Fin.last n then 1 else 0
  have hlast : c (Fin.last n) = 1 := by simp [c]
  rw [cor_4 hI_open hI_conv hn ha hlast hf hx]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single_of_mem ⟨n - 1 - β.1, by omega⟩ (Finset.mem_univ _)]
    · have hidx : (⟨n - 1 - β.1 + β.1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hlast, one_mul,
        iteratedDeriv_characteristicSol_pureDeriv_complex hn (by omega : n - 1 - β.1 < n),
        show n - 1 - (n - 1 - β.1) = β.1 by omega]
    · intro i _ hine
      have hc0 : c ⟨i.1 + β.1 + 1, by omega⟩ = 0 := by
        simp only [c, Fin.ext_iff, Fin.val_last]
        split_ifs with h
        · exact absurd (Fin.ext (by dsimp; omega)) hine
        · rfl
      rw [hc0, zero_mul]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [constDiffOp_last_one_eq, ODE.characteristicSol_pureDeriv_complex hn]
    push_cast
    rfl

end LagrangeAndTaylor

/-! ### 4. Hyperbolic and Trigonometric Corollaries (`\Cor{1H}`, `\Cor{1T}`, `\Cor{2HT}`,
`\Cor{5H}`, `\Cor{5T}`) -/

section HyperbolicAndTrig

private lemma cor_1H_of_lt {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hlt : a₁ < a₂)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t - f t) * (Real.sinh (a₁ - t) : ℂ)) *
        ((Real.sinh (x - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t - f t) * (Real.sinh (a₂ - t) : ℂ)) *
        ((Real.sinh (x - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ) := by
  have hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1] := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> [exact ha₁; exact ha₂]
    · fin_cases i <;> decide
  have hmain := thm_Main hI_open hI_conv hs rfl (exa_1H hI_open hs) hf hx
  rw [hmain, sum_vec2_one]
  simp only [vec2_zero, vec2_one, iteratedDeriv_zero, hyperbolicTwoNodeBase_apply, ↓reduceIte,
    Fin.reduceEq]
  have hc_op : ∀ t, ODE.constCoeffDiffOp 2 ![-1, 0, (1 : ℂ)] f t = iteratedDeriv 2 f t - f t :=
    fun t ↦ by rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]; simp; ring
  have hchar : ∀ s, ODE.characteristicSol 2 ![-1, 0, (1 : ℂ)] s = (Real.sinh s : ℂ) := fun s ↦ by
    rw [ODE.characteristicSol_hyperbolic_complex, Complex.ofReal_sinh]
  simp_rw [hc_op, hchar]

/-- **Corollary 1H** (`\Cor{1H}`): two-node hyperbolic interpolation error formula for `y'' - y`
at distinct nodes `a₁ ≠ a₂` in an open convex set `I ⊆ ℝ`. -/
theorem cor_1H {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hne : a₁ ≠ a₂)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t - f t) * (Real.sinh (a₁ - t) : ℂ)) *
        ((Real.sinh (x - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t - f t) * (Real.sinh (a₂ - t) : ℂ)) *
        ((Real.sinh (x - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ) := by
  rcases hne.lt_or_gt with hlt | hlt
  · exact cor_1H_of_lt hI_open hI_conv ha₁ ha₂ hlt hf hx
  · rw [add_comm]
    exact cor_1H_of_lt hI_open hI_conv ha₂ ha₁ hlt hf hx

private lemma cor_1T_of_lt {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hlt : a₁ < a₂) (hsin : Real.sin (a₁ - a₂) ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₁ - t) : ℂ)) *
        ((Real.sin (x - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₂ - t) : ℂ)) *
        ((Real.sin (x - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) := by
  have hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1] := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> [exact ha₁; exact ha₂]
    · fin_cases i <;> decide
  have hmain := thm_Main hI_open hI_conv hs rfl (exa_1T hI_open hs hsin) hf hx
  rw [hmain, sum_vec2_one]
  simp only [vec2_zero, vec2_one, iteratedDeriv_zero, trigTwoNodeBase_apply, ↓reduceIte,
    Fin.reduceEq]
  have hc_op : ∀ t, ODE.constCoeffDiffOp 2 ![1, 0, (1 : ℂ)] f t = iteratedDeriv 2 f t + f t :=
    fun t ↦ by rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]; simp; ring
  have hchar : ∀ s, ODE.characteristicSol 2 ![1, 0, (1 : ℂ)] s = (Real.sin s : ℂ) := fun s ↦ by
    rw [ODE.characteristicSol_trig_complex, Complex.ofReal_sin]
  simp_rw [hc_op, hchar]

/-- **Corollary 1T** (`\Cor{1T}`, repaired integrand `(f'' + f)(t)`): two-node trigonometric
interpolation error formula for `y'' + y` at nodes `a₁, a₂ ∈ I` with `sin(a₁ - a₂) ≠ 0`. -/
theorem cor_1T {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hsin : Real.sin (a₁ - a₂) ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₁ - t) : ℂ)) *
        ((Real.sin (x - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₂ - t) : ℂ)) *
        ((Real.sin (x - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) := by
  have hne : a₁ ≠ a₂ := fun h ↦ hsin (by simp [h])
  rcases hne.lt_or_gt with hlt | hlt
  · exact cor_1T_of_lt hI_open hI_conv ha₁ ha₂ hlt hsin hf hx
  · have hsin' : Real.sin (a₂ - a₁) ≠ 0 := by
      rw [show a₂ - a₁ = -(a₁ - a₂) by ring, Real.sin_neg, neg_ne_zero]; exact hsin
    rw [add_comm]
    exact cor_1T_of_lt hI_open hI_conv ha₂ ha₁ hlt hsin' hf hx

private lemma cor_2HT_of_lt {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hlt : a₁ < a₂)
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 4 f I) {x : ℝ} (hx : x ∈ I) :
    let K : ℝ := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
    let A : ℝ := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
    let B : ℝ := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
    let B' : ℝ := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
    f x = (K : ℂ)⁻¹ *
      ((f a₁ + (2 : ℂ)⁻¹ * ∫ t in a₁..x, (iteratedDeriv 4 f t - f t) *
          ((Real.sinh (a₁ - t) - Real.sin (a₁ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.sinh (x - a₂) - Real.sin (x - a₂)) else (if k = 0 then B else
          Real.cosh (x - a₂) - Real.cos (x - a₂))).det : ℂ) +
      (deriv f a₁ + (2 : ℂ)⁻¹ * ∫ t in a₁..x, (iteratedDeriv 4 f t - f t) *
          ((Real.cosh (a₁ - t) - Real.cos (a₁ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.cosh (x - a₂) - Real.cos (x - a₂)) else (if k = 0 then B' else
          Real.sinh (x - a₂) - Real.sin (x - a₂))).det : ℂ) +
      (f a₂ + (2 : ℂ)⁻¹ * ∫ t in a₂..x, (iteratedDeriv 4 f t - f t) *
          ((Real.sinh (a₂ - t) - Real.sin (a₂ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.sinh (x - a₁) + Real.sin (x - a₁)) else (if k = 0 then B else
          Real.cosh (x - a₁) - Real.cos (x - a₁))).det : ℂ) +
      (deriv f a₂ + (2 : ℂ)⁻¹ * ∫ t in a₂..x, (iteratedDeriv 4 f t - f t) *
          ((Real.cosh (a₂ - t) - Real.cos (a₂ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.cosh (x - a₁) + Real.cos (x - a₁)) else (if k = 0 then B' else
          Real.sinh (x - a₁) - Real.sin (x - a₁))).det : ℂ)) := by
  intro K A B B'
  have hs : IsHermiteInterpSystem I 4 ![a₁, a₂] ![2, 2] := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> [exact ha₁; exact ha₂]
    · fin_cases i <;> decide
  have hmain := thm_Main hI_open hI_conv hs rfl (exa_2HT hI_open hs hcc) hf hx
  rw [hmain, sum_vec2_two]
  simp only [vec2_zero, vec2_one, iteratedDeriv_zero, hyperbolicTrigTwoNodeBase_apply,
    fin2_mk_zero, fin2_mk_one, Fin.reduceEq, ↓reduceIte]
  have hc_op : ∀ t, ODE.constCoeffDiffOp 4 ![-1, 0, 0, 0, (1 : ℂ)] f t =
      iteratedDeriv 4 f t - f t := fun t ↦ by
    rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_five]; simp; ring
  have hchar0 : ∀ s, ODE.characteristicSol 4 ![-1, 0, 0, 0, (1 : ℂ)] s =
      (2 : ℂ)⁻¹ * ((Real.sinh s - Real.sin s : ℝ) : ℂ) := fun s ↦ by
    rw [ODE.characteristicSol_four_hyperbolicTrig_complex, Complex.ofReal_sub, Complex.ofReal_sinh,
      Complex.ofReal_sin]
    ring
  have hchar1 : ∀ s, iteratedDeriv 1 (ODE.characteristicSol 4 ![-1, 0, 0, 0, (1 : ℂ)]) s =
      (2 : ℂ)⁻¹ * ((Real.cosh s - Real.cos s : ℝ) : ℂ) := fun s ↦ by
    have hfun : ODE.characteristicSol 4 ![-1, 0, 0, 0, (1 : ℂ)] =
        fun u : ℝ ↦ ((2⁻¹ * (Real.sinh u - Real.sin u) : ℝ) : ℂ) := by
      ext u; rw [hchar0 u]; push_cast; rfl
    rw [hfun, iteratedDeriv_one]
    have hreal : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * (Real.sinh u - Real.sin u))
        (2⁻¹ * (Real.cosh s - Real.cos s)) s :=
      ((Real.hasDerivAt_sinh s).sub (Real.hasDerivAt_sin s)).const_mul 2⁻¹
    rw [hreal.ofReal_comp.deriv]
    push_cast; rfl
  simp_rw [hc_op, hchar0, hchar1]
  have hint0 : ∀ a₀, (∫ t in a₀..x, (iteratedDeriv 4 f t - f t) *
      ((2 : ℂ)⁻¹ * ((Real.sinh (a₀ - t) - Real.sin (a₀ - t) : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * ∫ t in a₀..x, (iteratedDeriv 4 f t - f t) *
        ((Real.sinh (a₀ - t) - Real.sin (a₀ - t) : ℝ) : ℂ) := fun a₀ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hint1 : ∀ a₀, (∫ t in a₀..x, (iteratedDeriv 4 f t - f t) *
      ((2 : ℂ)⁻¹ * ((Real.cosh (a₀ - t) - Real.cos (a₀ - t) : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * ∫ t in a₀..x, (iteratedDeriv 4 f t - f t) *
        ((Real.cosh (a₀ - t) - Real.cos (a₀ - t) : ℝ) : ℂ) := fun a₀ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  simp_rw [hint0, hint1, iteratedDeriv_one, Complex.ofReal_div]
  change _ = (K : ℂ)⁻¹ * (_ + _ + _ + _)
  ring

/-- **Corollary 2HT** (`\Cor{2HT}`): two-node Hermite hyperbolic-trigonometric interpolation
error formula for `y^(4) - y` at nodes `a₁, a₂ ∈ I` with `cosh(a₁ - a₂) * cos(a₁ - a₂) ≠ 1`. -/
theorem cor_2HT {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I)
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 4 f I) {x : ℝ} (hx : x ∈ I) :
    let K : ℝ := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
    let A : ℝ := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
    let B : ℝ := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
    let B' : ℝ := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
    f x = (K : ℂ)⁻¹ *
      ((f a₁ + (2 : ℂ)⁻¹ * ∫ t in a₁..x, (iteratedDeriv 4 f t - f t) *
          ((Real.sinh (a₁ - t) - Real.sin (a₁ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.sinh (x - a₂) - Real.sin (x - a₂)) else (if k = 0 then B else
          Real.cosh (x - a₂) - Real.cos (x - a₂))).det : ℂ) +
      (deriv f a₁ + (2 : ℂ)⁻¹ * ∫ t in a₁..x, (iteratedDeriv 4 f t - f t) *
          ((Real.cosh (a₁ - t) - Real.cos (a₁ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.cosh (x - a₂) - Real.cos (x - a₂)) else (if k = 0 then B' else
          Real.sinh (x - a₂) - Real.sin (x - a₂))).det : ℂ) +
      (f a₂ + (2 : ℂ)⁻¹ * ∫ t in a₂..x, (iteratedDeriv 4 f t - f t) *
          ((Real.sinh (a₂ - t) - Real.sin (a₂ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.sinh (x - a₁) + Real.sin (x - a₁)) else (if k = 0 then B else
          Real.cosh (x - a₁) - Real.cos (x - a₁))).det : ℂ) +
      (deriv f a₂ + (2 : ℂ)⁻¹ * ∫ t in a₂..x, (iteratedDeriv 4 f t - f t) *
          ((Real.cosh (a₂ - t) - Real.cos (a₂ - t) : ℝ) : ℂ)) *
        ((Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.cosh (x - a₁) + Real.cos (x - a₁)) else (if k = 0 then B' else
          Real.sinh (x - a₁) - Real.sin (x - a₁))).det : ℂ)) := by
  have hne : a₁ ≠ a₂ := fun h ↦ hcc (by simp [h])
  rcases hne.lt_or_gt with hlt | hlt
  · exact cor_2HT_of_lt hI_open hI_conv ha₁ ha₂ hlt hcc hf hx
  · have hneg : a₂ - a₁ = -(a₁ - a₂) := by ring
    have hcc' : Real.cosh (a₂ - a₁) * Real.cos (a₂ - a₁) ≠ 1 := by
      rw [hneg, Real.cosh_neg, Real.cos_neg]; exact hcc
    have h := cor_2HT_of_lt hI_open hI_conv ha₂ ha₁ hlt hcc' hf hx
    dsimp only at h ⊢
    rw [h]
    simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    simp only [hneg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg]
    push_cast
    ring

private lemma of_swap12_swap23 {P : ℝ → ℝ → ℝ → Prop}
    (h12 : ∀ x y z, P x y z → P y x z) (h23 : ∀ x y z, P x y z → P x z y)
    (h_lt : ∀ x y z, x < y → y < z → P x y z)
    {a₁ a₂ a₃ : ℝ} (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) : P a₁ a₂ a₃ := by
  rcases ha₁₂.lt_or_gt with h1 | h1 <;> rcases ha₂₃.lt_or_gt with h2 | h2 <;>
    rcases ha₁₃.lt_or_gt with h3 | h3
  · exact h_lt a₁ a₂ a₃ h1 h2
  · exact absurd (h1.trans h2) h3.asymm
  · exact h23 _ _ _ (h_lt a₁ a₃ a₂ h3 h2)
  · exact h23 _ _ _ (h12 _ _ _ (h_lt a₃ a₁ a₂ h3 h1))
  · exact h12 _ _ _ (h_lt a₂ a₁ a₃ h1 h3)
  · exact h12 _ _ _ (h23 _ _ _ (h_lt a₂ a₃ a₁ h2 h3))
  · exact absurd (h2.trans h1) h3.asymm
  · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (h_lt a₃ a₂ a₁ h2 h1)))

private lemma threeNode_symm_formula {I : Set ℝ} {x : ℝ} (f_lhs : ℂ) (T : ℝ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ t, φ (-t) = φ t) (R : ℝ → ℝ → ℝ → Prop)
    (hR12 : ∀ b₁ b₂ b₃, R b₁ b₂ b₃ → R b₂ b₁ b₃)
    (hR23 : ∀ b₁ b₂ b₃, R b₁ b₂ b₃ → R b₁ b₃ b₂)
    (h_lt : ∀ b₁ b₂ b₃, b₁ ∈ I → b₂ ∈ I → b₃ ∈ I → b₁ < b₂ → b₂ < b₃ → R b₁ b₂ b₃ →
      f_lhs =
        T b₁ * (((φ (x - (b₂ + b₃) / 2) - φ ((b₂ - b₃) / 2)) /
          (φ (b₁ - (b₂ + b₃) / 2) - φ ((b₂ - b₃) / 2)) : ℝ) : ℂ) +
        T b₂ * (((φ (x - (b₁ + b₃) / 2) - φ ((b₁ - b₃) / 2)) /
          (φ (b₂ - (b₁ + b₃) / 2) - φ ((b₁ - b₃) / 2)) : ℝ) : ℂ) +
        T b₃ * (((φ (x - (b₁ + b₂) / 2) - φ ((b₁ - b₂) / 2)) /
          (φ (b₃ - (b₁ + b₂) / 2) - φ ((b₁ - b₂) / 2)) : ℝ) : ℂ))
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (ha₃ : a₃ ∈ I)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hR : R a₁ a₂ a₃) :
    f_lhs =
      T a₁ * (((φ (x - (a₂ + a₃) / 2) - φ ((a₂ - a₃) / 2)) /
        (φ (a₁ - (a₂ + a₃) / 2) - φ ((a₂ - a₃) / 2)) : ℝ) : ℂ) +
      T a₂ * (((φ (x - (a₁ + a₃) / 2) - φ ((a₁ - a₃) / 2)) /
        (φ (a₂ - (a₁ + a₃) / 2) - φ ((a₁ - a₃) / 2)) : ℝ) : ℂ) +
      T a₃ * (((φ (x - (a₁ + a₂) / 2) - φ ((a₁ - a₂) / 2)) /
        (φ (a₃ - (a₁ + a₂) / 2) - φ ((a₁ - a₂) / 2)) : ℝ) : ℂ) := by
  let P : ℝ → ℝ → ℝ → Prop := fun b₁ b₂ b₃ ↦
    b₁ ∈ I → b₂ ∈ I → b₃ ∈ I → R b₁ b₂ b₃ →
      f_lhs =
        T b₁ * (((φ (x - (b₂ + b₃) / 2) - φ ((b₂ - b₃) / 2)) /
          (φ (b₁ - (b₂ + b₃) / 2) - φ ((b₂ - b₃) / 2)) : ℝ) : ℂ) +
        T b₂ * (((φ (x - (b₁ + b₃) / 2) - φ ((b₁ - b₃) / 2)) /
          (φ (b₂ - (b₁ + b₃) / 2) - φ ((b₁ - b₃) / 2)) : ℝ) : ℂ) +
        T b₃ * (((φ (x - (b₁ + b₂) / 2) - φ ((b₁ - b₂) / 2)) /
          (φ (b₃ - (b₁ + b₂) / 2) - φ ((b₁ - b₂) / 2)) : ℝ) : ℂ)
  have hswap12 : ∀ b₁ b₂ b₃, P b₁ b₂ b₃ → P b₂ b₁ b₃ := fun b₁ b₂ b₃ h hb₁ hb₂ hb₃ hr ↦ by
    have h0 := h hb₂ hb₁ hb₃ (hR12 b₂ b₁ b₃ hr)
    rw [show b₂ + b₁ = b₁ + b₂ by ring, show (b₂ - b₁) / 2 = -((b₁ - b₂) / 2) by ring, hφ, h0]
    ring
  have hswap23 : ∀ b₁ b₂ b₃, P b₁ b₂ b₃ → P b₁ b₃ b₂ := fun b₁ b₂ b₃ h hb₁ hb₂ hb₃ hr ↦ by
    have h0 := h hb₁ hb₃ hb₂ (hR23 b₁ b₃ b₂ hr)
    rw [show b₃ + b₂ = b₂ + b₃ by ring, show (b₃ - b₂) / 2 = -((b₂ - b₃) / 2) by ring, hφ, h0]
    ring
  exact of_swap12_swap23 hswap12 hswap23
    (fun b₁ b₂ b₃ hlt1 hlt2 hb₁ hb₂ hb₃ hr ↦ h_lt b₁ b₂ b₃ hb₁ hb₂ hb₃ hlt1 hlt2 hr)
    h12 h13 h23 ha₁ ha₂ ha₃ hR

private lemma cor_5H_of_lt {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f I) {x : ℝ} (hx : x ∈ I)
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (ha₃ : a₃ ∈ I)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₁ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) /
          (Real.cosh (a₁ - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₂ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) /
          (Real.cosh (a₂ - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₃ + ∫ t in a₃..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₃ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) /
          (Real.cosh (a₃ - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) : ℝ) : ℂ) := by
  have hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1] := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all [h12.trans h23]
    · fin_cases i <;> [exact ha₁; exact ha₂; exact ha₃]
    · fin_cases i <;> decide
  have hmain := thm_Main hI_open hI_conv hs rfl (exa_5H hI_open hs) hf hx
  rw [hmain, sum_vec3_one]
  simp only [vec3_zero, vec3_one, vec3_two, iteratedDeriv_zero, hyperbolicThreeNodeBase_apply,
    ↓reduceIte, Fin.reduceEq]
  have hc_op : ∀ t, ODE.constCoeffDiffOp 3 ![0, -1, 0, (1 : ℂ)] f t =
      iteratedDeriv 3 f t - deriv f t := fun t ↦ by
    rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_four]; simp [iteratedDeriv_one]; ring
  have hchar : ∀ s, ODE.characteristicSol 3 ![0, -1, 0, (1 : ℂ)] s =
      ((Real.cosh s - 1 : ℝ) : ℂ) := fun s ↦ by
    rw [ODE.characteristicSol_three_hyperbolic_complex, Complex.ofReal_sub, Complex.ofReal_cosh,
      Complex.ofReal_one]
  simp_rw [hc_op, hchar]

/-- **Corollary 5H** (`\Cor{5H}`): three-node hyperbolic interpolation error formula for
`y''' - y'` at pairwise distinct nodes `a₁, a₂, a₃ ∈ I`. -/
theorem cor_5H {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (ha₃ : a₃ ∈ I)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₁ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) /
          (Real.cosh (a₁ - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₂ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) /
          (Real.cosh (a₂ - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₃ + ∫ t in a₃..x, (iteratedDeriv 3 f t - deriv f t) *
          ((Real.cosh (a₃ - t) - 1 : ℝ) : ℂ)) *
        (((Real.cosh (x - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) /
          (Real.cosh (a₃ - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) : ℝ) : ℂ) :=
  threeNode_symm_formula (f x)
    (fun b ↦ f b + ∫ t in b..x, (iteratedDeriv 3 f t - deriv f t) *
      ((Real.cosh (b - t) - 1 : ℝ) : ℂ))
    Real.cosh Real.cosh_neg (fun _ _ _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ hb₁ hb₂ hb₃ hlt1 hlt2 _ ↦
      cor_5H_of_lt hI_open hI_conv hf hx hb₁ hb₂ hb₃ hlt1 hlt2)
    ha₁ ha₂ ha₃ h12 h13 h23 trivial

private lemma cor_5T_of_lt {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f I) {x : ℝ} (hx : x ∈ I)
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (ha₃ : a₃ ∈ I)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₁ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) /
          (Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₂ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) /
          (Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₃ + ∫ t in a₃..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₃ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) /
          (Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) : ℝ) : ℂ) := by
  have hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1] := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all [h12.trans h23]
    · fin_cases i <;> [exact ha₁; exact ha₂; exact ha₃]
    · fin_cases i <;> decide
  have hmain := thm_Main hI_open hI_conv hs rfl (exa_5T hI_open hs hsin) hf hx
  rw [hmain, sum_vec3_one]
  simp only [vec3_zero, vec3_one, vec3_two, iteratedDeriv_zero, trigThreeNodeBase_apply,
    ↓reduceIte, Fin.reduceEq]
  have hc_op : ∀ t, ODE.constCoeffDiffOp 3 ![0, 1, 0, (1 : ℂ)] f t =
      iteratedDeriv 3 f t + deriv f t := fun t ↦ by
    rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_four]; simp [iteratedDeriv_one]; ring
  have hchar : ∀ s, ODE.characteristicSol 3 ![0, 1, 0, (1 : ℂ)] s =
      ((1 - Real.cos s : ℝ) : ℂ) := fun s ↦ by
    rw [ODE.characteristicSol_three_trig_complex, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cos]
  simp_rw [hc_op, hchar]

private lemma sin_triple_swap12 (b₁ b₂ b₃ : ℝ) :
    Real.sin ((b₂ - b₃) / 2) * Real.sin ((b₁ - b₂) / 2) * Real.sin ((b₃ - b₁) / 2) =
      -(Real.sin ((b₁ - b₃) / 2) * Real.sin ((b₂ - b₁) / 2) * Real.sin ((b₃ - b₂) / 2)) := by
  rw [show (b₃ - b₁) / 2 = -((b₁ - b₃) / 2) by ring,
    show (b₁ - b₂) / 2 = -((b₂ - b₁) / 2) by ring,
    show (b₂ - b₃) / 2 = -((b₃ - b₂) / 2) by ring,
    Real.sin_neg, Real.sin_neg, Real.sin_neg]
  ring

private lemma sin_triple_swap23 (b₁ b₂ b₃ : ℝ) :
    Real.sin ((b₁ - b₂) / 2) * Real.sin ((b₃ - b₁) / 2) * Real.sin ((b₂ - b₃) / 2) =
      -(Real.sin ((b₁ - b₃) / 2) * Real.sin ((b₂ - b₁) / 2) * Real.sin ((b₃ - b₂) / 2)) := by
  have h := sin_triple_swap12 b₂ b₁ b₃
  linarith

/-- **Corollary 5T** (`\Cor{5T}`): three-node trigonometric interpolation error formula for
`y''' + y'` at nodes `a₁, a₂, a₃ ∈ I` satisfying
`sin((a₁ - a₃)/2) * sin((a₂ - a₁)/2) * sin((a₃ - a₂)/2) ≠ 0`. -/
theorem cor_5T {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (ha₃ : a₃ ∈ I)
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f I) {x : ℝ} (hx : x ∈ I) :
    f x =
      (f a₁ + ∫ t in a₁..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₁ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) /
          (Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₂ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) /
          (Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) : ℝ) : ℂ) +
      (f a₃ + ∫ t in a₃..x, (iteratedDeriv 3 f t + deriv f t) *
          ((1 - Real.cos (a₃ - t) : ℝ) : ℂ)) *
        (((Real.cos (x - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) /
          (Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) : ℝ) : ℂ) := by
  have h12 : a₁ ≠ a₂ := fun h ↦ hsin (by simp [h])
  have h13 : a₁ ≠ a₃ := fun h ↦ hsin (by simp [h])
  have h23 : a₂ ≠ a₃ := fun h ↦ hsin (by simp [h])
  let R : ℝ → ℝ → ℝ → Prop := fun b₁ b₂ b₃ ↦
    Real.sin ((b₁ - b₃) / 2) * Real.sin ((b₂ - b₁) / 2) * Real.sin ((b₃ - b₂) / 2) ≠ 0
  refine threeNode_symm_formula (f x)
    (fun b ↦ f b + ∫ t in b..x, (iteratedDeriv 3 f t + deriv f t) *
      ((1 - Real.cos (b - t) : ℝ) : ℂ))
    Real.cos Real.cos_neg R
    (fun b₁ b₂ b₃ h h0 ↦ h (by rw [sin_triple_swap12, h0, neg_zero]))
    (fun b₁ b₂ b₃ h h0 ↦ h (by rw [sin_triple_swap23, h0, neg_zero]))
    (fun _ _ _ hb₁ hb₂ hb₃ hlt1 hlt2 hs' ↦
      cor_5T_of_lt hI_open hI_conv hf hx hb₁ hb₂ hb₃ hlt1 hlt2 hs')
    ha₁ ha₂ ha₃ h12 h13 h23 hsin

end HyperbolicAndTrig

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness** for `HermiteInterp.thm_Main`: on
`I = Set.Ioo (0 : ℝ) 3` with `ℓ = 2`, `n = 4`, `a = ![1, 2]`, `m = ![2, 2]`,
`c = ![-1, 0, 0, 0, (1 : ℂ)]`, `f t = Complex.exp (2 * t)`, and `x = 3 / 2`, all hypotheses of
`thm_Main` hold simultaneously, `D_c(f)(x) ≠ 0`, and the integral identity holds. -/
theorem thm_Main_nonvacuity_witness :
    let I : Set ℝ := Set.Ioo (0 : ℝ) 3
    let a : Fin 2 → ℝ := ![1, 2]
    let m : Fin 2 → ℕ := ![2, 2]
    let c : Fin 5 → ℂ := ![-1, 0, 0, 0, (1 : ℂ)]
    let χ : (α : Fin 2) → Fin (m α) → (I → ℂ) :=
      fun α β ↦ hyperbolicTrigTwoNodeBase I 1 2 α ⟨β.1, by fin_cases α <;> exact β.2⟩
    let f : ℝ → ℂ := fun t ↦ Complex.exp (2 * t)
    let x : ℝ := 3 / 2
    IsOpen I ∧ Convex ℝ I ∧ IsHermiteInterpSystem I 4 a m ∧ c (Fin.last 4) = 1 ∧
      IsStandardHermiteBase I a m (ODE.constCoeffSolSpaceOn 4 c I) χ ∧
      ContDiffOn ℝ 4 f I ∧ x ∈ I ∧ ODE.constCoeffDiffOp 4 c f x ≠ 0 ∧
      (f x = ∑ α : Fin 2, ∑ β : Fin (m α),
        (iteratedDeriv β.1 f (a α) +
          ∫ t in (a α)..x, ODE.constCoeffDiffOp 4 c f t *
            iteratedDeriv β.1 (ODE.characteristicSol 4 c) (a α - t)) *
          χ α β ⟨x, by norm_num [I, x]⟩) := by
  intro I a m c χ f x
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_conv : Convex ℝ I := convex_Ioo 0 3
  have hs : IsHermiteInterpSystem I 4 a m := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all [a]
    · fin_cases i <;> norm_num [I, a]
    · fin_cases i <;> decide
  have hlast : c (Fin.last 4) = 1 := rfl
  have hcc : Real.cosh ((1 : ℝ) - 2) * Real.cos ((1 : ℝ) - 2) ≠ 1 := by
    rw [show (1 : ℝ) - 2 = -1 by ring, Real.cosh_neg, Real.cos_neg]
    have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
    have hcosh_lt : Real.cosh 1 < 7 / 4 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_one_lt_three, Real.exp_neg_one_lt_half]
    have hsin_gt : (23 / 48 : ℝ) < Real.sin (1 / 2) := by
      have h1 := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
      linarith
    have hcos_lt : Real.cos 1 < 623 / 1152 := by
      have hpyth := Real.sin_sq_add_cos_sq (1 / 2)
      rw [show (1 : ℝ) = 2 * (1 / 2) by ring, Real.cos_two_mul']
      nlinarith
    have hprod : Real.cosh 1 * Real.cos 1 < 1 := by nlinarith
    exact hprod.ne
  have hχ : IsStandardHermiteBase I a m (ODE.constCoeffSolSpaceOn 4 c I) χ :=
    exa_2HT hI_open hs hcc
  have hf : ContDiffOn ℝ 4 f I := by
    have hf_cd : ContDiff ℝ ⊤ f :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact (hf_cd.contDiffOn).of_le le_top
  have hx : x ∈ I := by norm_num [I, x]
  have hop : ODE.constCoeffDiffOp 4 c f x ≠ 0 := by
    have hf_deriv : ∀ (k : ℕ) (t : ℝ), iteratedDeriv k f t = (2 : ℂ) ^ k * Complex.exp (2 * t) := by
      intro k
      induction k with
      | zero => intro t; simp [f]
      | succ k ih =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv k f = fun s : ℝ ↦ (2 : ℂ) ^ k *
            Complex.exp (2 * s) from funext ih]
        have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℂ) * (s : ℂ)) 2 t := by
          have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
          simpa using hof.const_mul (2 : ℂ)
        have hmul : HasDerivAt (fun s : ℝ ↦ (2 : ℂ) ^ k * Complex.exp (2 * s))
            ((2 : ℂ) ^ k * (Complex.exp (2 * t) * 2)) t :=
          (hlin.cexp).const_mul ((2 : ℂ) ^ k)
        rw [hmul.deriv, pow_succ]
        ring
    rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_five]
    simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
    rw [show ((4 : Fin 5) : ℕ) = 4 from rfl, hf_deriv 0 x, hf_deriv 4 x]
    have h15 : (-1 : ℂ) * ((2 : ℂ) ^ 0 * Complex.exp (2 * x)) +
        1 * ((2 : ℂ) ^ 4 * Complex.exp (2 * x)) = 15 * Complex.exp (2 * x) := by ring
    rw [h15]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  exact ⟨hI_open, hI_conv, hs, hlast, hχ, hf, hx, hop,
    thm_Main hI_open hI_conv hs hlast hχ hf hx⟩

end NonVacuity

end Papers.arxiv_2412_07925.HermiteInterp

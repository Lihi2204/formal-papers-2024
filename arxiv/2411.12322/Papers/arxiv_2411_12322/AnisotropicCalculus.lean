module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LogCutoff
public import PaperLib.Analysis.Sobolev.PiconeIdentity
public import Papers.arxiv_2411_12322.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Anisotropic Power Calculus, Excision Approximation, and Regularized Weight Dominance

This module collects the shared analytic infrastructure on `EuclideanSpace ℝ (Fin n)` used across
the proofs of Theorems A, 1.1, 1.2, 1.3, B, and 5.1 of Xia Huang and Dong Ye,
*On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`):

* `anisotropicOpen n k = {x | projSub n k x ≠ 0}`, smoothness, gradients, and exact Euclidean
  divergence formulas (`euclideanDiv_weight_projSub_smul`, `euclideanDiv_weight_id_smul`).
* Smooth excision cutoffs `excisionCutoff n k ε` supported inside `anisotropicOpen n k`, with
  dominated-convergence limits for weighted $L^p$ and gradient energies and the general extension
  theorem `anisotropic_hardy_extend_to_all` from `C_c^1(ℝⁿ \ {y = 0})` to `C_c^1(ℝⁿ)`.
* Globally smooth regularized norms `regNormProjSub` and `regNorm`, their exact divergence identity
  `euclideanDiv_regWeight_id_smul`, and a uniform integrable dominator on balls for all locally
  integrable exponent pairs (`exists_integrable_dominator_regWeight`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2411_12322

/-! ### 1. Smooth Calculus and Divergence Identities on `anisotropicOpen` -/

section AnisotropicOpenCalculus

/-- Open complement of the singular subspace
`{x : EuclideanSpace ℝ (Fin n) | projSub n k x = 0}`. -/
def anisotropicOpen (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | projSub n k x ≠ 0}

/-- Membership characterization for `anisotropicOpen`. -/
@[simp]
theorem mem_anisotropicOpen_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ anisotropicOpen n k ↔ projSub n k x ≠ 0 :=
  Iff.rfl

/-- `anisotropicOpen n k` is open. -/
theorem isOpen_anisotropicOpen (n k : ℕ) : IsOpen (anisotropicOpen n k) :=
  isOpen_ne.preimage (projSub n k).continuous

/-- Points of `anisotropicOpen n k` are nonzero. -/
theorem ne_zero_of_mem_anisotropicOpen {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ anisotropicOpen n k) : x ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_projSub_ne_zero hx)

/-- The Euclidean divergence of `projSub n k` equals `k` whenever `k ≤ n`. -/
theorem euclideanDiv_projSub {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y ↦ projSub n k y) x = (k : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [euclideanDiv_eq_sum_inner b]
  have hterm : ∀ i : Fin n,
      ⟪b i, fderiv ℝ (fun y ↦ projSub n k y) x (b i)⟫_ℝ = if i.val < k then (1 : ℝ) else 0 := by
    intro i
    rw [(projSub n k).fderiv]
    simp only [PiLp.inner_apply, projSub_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single i]
    · simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> simp
    · intro j _ hji
      simp [b, EuclideanSpace.basisFun_apply, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
    refine Finset.card_eq_of_equiv_fin ?_
    exact
      { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard]

/-- `x ↦ ‖projSub n k x‖ ^ a` is smooth of any order on `anisotropicOpen n k`. -/
theorem contDiffOn_norm_projSub_rpow (n k : ℕ) (a : ℝ) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (fun x ↦ ‖projSub n k x‖ ^ a) (anisotropicOpen n k) :=
  ((projSub n k).contDiff.contDiffOn.norm ℝ fun _ hx ↦ hx).rpow_const_of_ne
    fun _ hx ↦ norm_ne_zero_iff.mpr hx

/-- `x ↦ ‖x‖ ^ b` is smooth of any order on `anisotropicOpen n k`. -/
theorem contDiffOn_norm_rpow_anisotropic (n k : ℕ) (b : ℝ) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (fun x ↦ ‖x‖ ^ b) (anisotropicOpen n k) :=
  (contDiffOn_id.norm ℝ fun _ hx ↦ ne_zero_of_mem_anisotropicOpen hx).rpow_const_of_ne
    fun _ hx ↦ norm_ne_zero_iff.mpr (ne_zero_of_mem_anisotropicOpen hx)

/-- Gradient of `y ↦ ‖y‖ ^ 2` at `x` is `2 • x`. -/
private lemma hasGradientAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have heq : (fun t : E ↦ ⟪id t, id t⟫_ℝ) = (fun y : E ↦ ‖y‖ ^ 2) := by
    ext y; exact real_inner_self_eq_norm_sq y
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm v x,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, id_eq]
  ring

/-- Gradient of `y ↦ ‖y‖ ^ b` at any `x ≠ 0` is `(b * ‖x‖ ^ (b - 2)) • x`. -/
theorem hasGradientAt_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b : ℝ} {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ b) ((b * ‖x‖ ^ (b - 2)) • x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (b / 2)) ((b / 2) * (‖x‖ ^ 2) ^ (b / 2 - 1)) (‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')
  have hcomp := hd.comp_hasGradientAt (g := fun y : E ↦ ‖y‖ ^ 2) (hasGradientAt_norm_sq x)
  rw [Function.comp_def] at hcomp
  have hfun : (fun y : E ↦ (‖y‖ ^ 2) ^ (b / 2)) = fun y : E ↦ ‖y‖ ^ b := by
    ext y
    rw [show ‖y‖ ^ 2 = ‖y‖ ^ (2 : ℝ) from (Real.rpow_two ‖y‖).symm,
      ← Real.rpow_mul (norm_nonneg y)]
    congr 1; ring
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [smul_smul]
  congr 1
  rw [show ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ) from (Real.rpow_two ‖x‖).symm,
    ← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (b / 2 - 1) = b - 2 by ring]
  ring

/-- Gradient formula for `y ↦ ‖y‖ ^ b` at `x ≠ 0`. -/
theorem gradient_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b : ℝ} {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ ‖y‖ ^ b) x = (b * ‖x‖ ^ (b - 2)) • x :=
  (hasGradientAt_norm_rpow hx).gradient

/-- Gradient of `y ↦ ‖projSub n k y‖ ^ a` at `x ∈ anisotropicOpen n k`. -/
theorem hasGradientAt_norm_projSub_rpow {n k : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ anisotropicOpen n k) :
    HasGradientAt (fun y ↦ ‖projSub n k y‖ ^ a)
      ((a * ‖projSub n k x‖ ^ (a - 2)) • projSub n k x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := (hasGradientAt_norm_rpow (b := a) hx).hasFDerivAt.comp x (projSub n k).hasFDerivAt
  refine hf.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, inner_projSub_left, projSub_projSub]

/-- Gradient formula for `y ↦ ‖projSub n k y‖ ^ a` at `x ∈ anisotropicOpen n k`. -/
theorem gradient_norm_projSub_rpow {n k : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ anisotropicOpen n k) :
    gradient (fun y ↦ ‖projSub n k y‖ ^ a) x = (a * ‖projSub n k x‖ ^ (a - 2)) • projSub n k x :=
  (hasGradientAt_norm_projSub_rpow hx).gradient

/-- Gradient of the anisotropic product weight `y ↦ ‖projSub n k y‖ ^ A * ‖y‖ ^ B` on
`anisotropicOpen n k`. -/
theorem hasGradientAt_anisotropic_weight {n k : ℕ} {A B : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ anisotropicOpen n k) :
    HasGradientAt (fun y ↦ ‖projSub n k y‖ ^ A * ‖y‖ ^ B)
      ((A * ‖projSub n k x‖ ^ (A - 2) * ‖x‖ ^ B) • projSub n k x +
        (B * ‖projSub n k x‖ ^ A * ‖x‖ ^ (B - 2)) • x) x := by
  have hg1 := hasGradientAt_norm_projSub_rpow (a := A) hx
  have hg2 := hasGradientAt_norm_rpow (b := B) (ne_zero_of_mem_anisotropicOpen hx)
  rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
  refine (hg1.mul hg2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Exact Euclidean divergence of `y ↦ (‖projSub n k y‖ ^ A * ‖y‖ ^ B) • projSub n k y` on
`anisotropicOpen n k` for `k ≤ n`. -/
theorem euclideanDiv_weight_projSub_smul {n k : ℕ} (hk : k ≤ n) (A B : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    euclideanDiv (fun y ↦ (‖projSub n k y‖ ^ A * ‖y‖ ^ B) • projSub n k y) x =
      ((k : ℝ) + A) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B +
        B * ‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) := by
  have hg := hasGradientAt_anisotropic_weight (A := A) (B := B) hx
  rw [euclideanDiv_smul_fun hg.differentiableAt (projSub n k).differentiableAt, hg.gradient,
    euclideanDiv_projSub hk x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_self_projSub]
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hA1 : ‖projSub n k x‖ ^ (A - 2) * ‖projSub n k x‖ ^ 2 = ‖projSub n k x‖ ^ A := by
    rw [← Real.rpow_two, ← Real.rpow_add hs]; congr 1; ring
  have hA2 : ‖projSub n k x‖ ^ A * ‖projSub n k x‖ ^ 2 = ‖projSub n k x‖ ^ (A + 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hs]
  calc A * ‖projSub n k x‖ ^ (A - 2) * ‖x‖ ^ B * ‖projSub n k x‖ ^ 2 +
        B * ‖projSub n k x‖ ^ A * ‖x‖ ^ (B - 2) * ‖projSub n k x‖ ^ 2 +
        ‖projSub n k x‖ ^ A * ‖x‖ ^ B * (k : ℝ)
      = A * (‖projSub n k x‖ ^ (A - 2) * ‖projSub n k x‖ ^ 2) * ‖x‖ ^ B +
        B * (‖projSub n k x‖ ^ A * ‖projSub n k x‖ ^ 2) * ‖x‖ ^ (B - 2) +
        (k : ℝ) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B := by ring
    _ = ((k : ℝ) + A) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B +
        B * ‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) := by
        rw [hA1, hA2]; ring

/-- Exact Euclidean divergence of `y ↦ (‖projSub n k y‖ ^ A * ‖y‖ ^ B) • y` on
`anisotropicOpen n k`. -/
theorem euclideanDiv_weight_id_smul {n k : ℕ} (A B : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ anisotropicOpen n k) :
    euclideanDiv (fun y ↦ (‖projSub n k y‖ ^ A * ‖y‖ ^ B) • y) x =
      ((n : ℝ) + A + B) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B := by
  have hg := hasGradientAt_anisotropic_weight (A := A) (B := B) hx
  change euclideanDiv (fun y ↦ (‖projSub n k y‖ ^ A * ‖y‖ ^ B) • id y) x = _
  rw [euclideanDiv_smul_fun hg.differentiableAt differentiableAt_id, hg.gradient,
    show euclideanDiv (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = (n : ℝ) by
      rw [euclideanDiv_id_eq_finrank, finrank_euclideanSpace_fin],
    inner_add_left, real_inner_smul_left, real_inner_smul_left, id_eq, inner_projSub_self,
    real_inner_self_eq_norm_sq]
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
  have hA : ‖projSub n k x‖ ^ (A - 2) * ‖projSub n k x‖ ^ 2 = ‖projSub n k x‖ ^ A := by
    rw [← Real.rpow_two, ← Real.rpow_add hs]; congr 1; ring
  have hB : ‖x‖ ^ (B - 2) * ‖x‖ ^ 2 = ‖x‖ ^ B := by
    rw [← Real.rpow_two, ← Real.rpow_add hr]; congr 1; ring
  calc A * ‖projSub n k x‖ ^ (A - 2) * ‖x‖ ^ B * ‖projSub n k x‖ ^ 2 +
        B * ‖projSub n k x‖ ^ A * ‖x‖ ^ (B - 2) * ‖x‖ ^ 2 +
        ‖projSub n k x‖ ^ A * ‖x‖ ^ B * (n : ℝ)
      = A * (‖projSub n k x‖ ^ (A - 2) * ‖projSub n k x‖ ^ 2) * ‖x‖ ^ B +
        B * ‖projSub n k x‖ ^ A * (‖x‖ ^ (B - 2) * ‖x‖ ^ 2) +
        (n : ℝ) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B := by ring
    _ = ((n : ℝ) + A + B) * ‖projSub n k x‖ ^ A * ‖x‖ ^ B := by
        rw [hA, hB]; ring

end AnisotropicOpenCalculus

/-! ### 2. Smooth Excision Cutoff Around `{projSub n k x = 0}` and Extension to `C_c^1(ℝⁿ)` -/

section ExcisionCutoff

/-- Smooth excision cutoff vanishing on `{‖projSub n k x‖ ≤ ε}` and equal to `1` on
`{2 * ε ≤ ‖projSub n k x‖}`. -/
def excisionCutoff (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - Real.dyadicCutoff (‖projSub n k x‖ / ε)

/-- Definitional unfolding of `excisionCutoff`. -/
theorem excisionCutoff_def (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    excisionCutoff n k ε x = 1 - Real.dyadicCutoff (‖projSub n k x‖ / ε) :=
  rfl

/-- `0 ≤ excisionCutoff n k ε x`. -/
theorem excisionCutoff_nonneg (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ excisionCutoff n k ε x :=
  Real.one_sub_dyadicCutoff_nonneg _

/-- `excisionCutoff n k ε x ≤ 1`. -/
theorem excisionCutoff_le_one (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    excisionCutoff n k ε x ≤ 1 :=
  Real.one_sub_dyadicCutoff_le_one _

/-- `excisionCutoff n k ε x = 0` whenever `‖projSub n k x‖ ≤ ε` and `0 < ε`. -/
theorem excisionCutoff_eq_zero_of_le {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖projSub n k x‖ ≤ ε) :
    excisionCutoff n k ε x = 0 := by
  rw [excisionCutoff_def, Real.dyadicCutoff_eq_one_of_le ((div_le_one hε).mpr hx), sub_self]

/-- `excisionCutoff n k ε x = 1` whenever `2 * ε ≤ ‖projSub n k x‖` and `0 < ε`. -/
theorem excisionCutoff_eq_one_of_le {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 2 * ε ≤ ‖projSub n k x‖) :
    excisionCutoff n k ε x = 1 := by
  rw [excisionCutoff_def, Real.dyadicCutoff_eq_zero_of_le ((le_div_iff₀ hε).mpr hx), sub_zero]

/-- `excisionCutoff n k ε` is smooth (`C^m`) on all of `EuclideanSpace ℝ (Fin n)` for `0 < ε`. -/
theorem contDiff_excisionCutoff {n k : ℕ} {ε : ℝ} (hε : 0 < ε) {m : ℕ∞} :
    ContDiff ℝ m (excisionCutoff n k ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖projSub n k x‖ < ε
  · have hev : excisionCutoff n k ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖projSub n k y‖ < ε} :=
        isOpen_Iio.preimage (continuous_norm.comp (projSub n k).continuous)
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact excisionCutoff_eq_zero_of_le hε (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx_ne : projSub n k x ≠ 0 := by
      intro h0
      simp only [h0, norm_zero] at hlt
      exact hlt hε
    have hnorm : ContDiffAt ℝ m (fun y ↦ ‖projSub n k y‖) x :=
      ((projSub n k).contDiff.contDiffAt).norm ℝ hx_ne
    have hdiv : ContDiffAt ℝ m (fun y ↦ ‖projSub n k y‖ / ε) x := hnorm.div_const ε
    exact contDiffAt_const.sub ((Real.contDiff_dyadicCutoff (n := m)).contDiffAt.comp x hdiv)

/-- For `0 < ε`, the support of `u * excisionCutoff n k ε` stays inside `anisotropicOpen n k`. -/
theorem tsupport_mul_excisionCutoff_subset_anisotropicOpen {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (fun x ↦ u x * excisionCutoff n k ε x) ⊆ anisotropicOpen n k := by
  have hsub : Function.support (fun x ↦ u x * excisionCutoff n k ε x) ⊆
      {x : EuclideanSpace ℝ (Fin n) | ε ≤ ‖projSub n k x‖} := by
    intro x hx
    by_contra hlt
    have hlt' : ‖projSub n k x‖ < ε := not_le.mp hlt
    exact hx (by simp [excisionCutoff_eq_zero_of_le hε hlt'.le])
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | ε ≤ ‖projSub n k x‖} :=
    isClosed_Ici.preimage (continuous_norm.comp (projSub n k).continuous)
  refine (closure_minimal hsub hclosed).trans ?_
  intro x hx h0
  have hx' : ε ≤ ‖projSub n k x‖ := hx
  rw [h0, norm_zero] at hx'
  linarith

/-- Multiplying a compactly supported function by `excisionCutoff n k ε` preserves
compact support. -/
theorem hasCompactSupport_mul_excisionCutoff {n k : ℕ} {ε : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ u x * excisionCutoff n k ε x) :=
  hsupp.mul_right

/-- Exact gradient norm bound for `excisionCutoff n k ε`: its gradient vanishes outside the collar
`{ε ≤ ‖projSub n k x‖ ≤ 2 * ε}`, and satisfies `‖gradient (excisionCutoff n k ε) x‖ ≤
|deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)| / ε`. -/
theorem norm_gradient_excisionCutoff_le {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (excisionCutoff n k ε) x‖ ≤
      |deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)| / ε := by
  by_cases hlt : ‖projSub n k x‖ < ε
  · have hev : excisionCutoff n k ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖projSub n k y‖ < ε} :=
        isOpen_Iio.preimage (continuous_norm.comp (projSub n k).continuous)
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact excisionCutoff_eq_zero_of_le hε hy.le
    have hgrad0 : gradient (excisionCutoff n k ε) x = 0 := by
      rw [gradient, hev.fderiv_eq]
      simp
    rw [hgrad0, norm_zero]
    positivity
  · have hx_ne : projSub n k x ≠ 0 := by
      intro h0
      simp only [h0, norm_zero] at hlt
      exact hlt hε
    have hnorm1 : HasGradientAt (fun y ↦ ‖projSub n k y‖)
        ((‖projSub n k x‖⁻¹) • projSub n k x) x := by
      have h := hasGradientAt_norm_projSub_rpow (n := n) (k := k) (a := 1) hx_ne
      simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one] using h
    have hdiv : HasGradientAt (fun y ↦ ‖projSub n k y‖ / ε)
        ((ε⁻¹ * ‖projSub n k x‖⁻¹) • projSub n k x) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ ‖projSub n k x‖ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id ‖projSub n k x‖).mul_const ε⁻¹
      simpa only [Function.comp_def, smul_smul] using
        hd.comp_hasGradientAt (g := fun y ↦ ‖projSub n k y‖) hnorm1
    have houter : HasDerivAt (fun t : ℝ ↦ 1 - Real.dyadicCutoff t)
        (-deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)) (‖projSub n k x‖ / ε) :=
      ((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero _).hasDerivAt.const_sub 1
    have hcomp : HasGradientAt (excisionCutoff n k ε)
        ((-deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)) •
          ((ε⁻¹ * ‖projSub n k x‖⁻¹) • projSub n k x)) x :=
      houter.comp_hasGradientAt (g := fun y ↦ ‖projSub n k y‖ / ε) hdiv
    rw [hcomp.gradient, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_inv, abs_inv, abs_of_pos hε, abs_of_pos (norm_pos_iff.mpr hx_ne), mul_assoc, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), mul_one, ← div_eq_mul_inv]

/-- Pointwise collar bound: for `0 < ε`, `‖projSub n k x‖ * ‖gradient (excisionCutoff n k ε) x‖`
is bounded by `2 * |deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)|` everywhere and vanishes
outside `{ε ≤ ‖projSub n k x‖ ≤ 2 * ε}`. -/
theorem norm_projSub_mul_norm_gradient_excisionCutoff_le {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖projSub n k x‖ * ‖gradient (excisionCutoff n k ε) x‖ ≤
      2 * |deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)| := by
  by_cases hle : ‖projSub n k x‖ ≤ 2 * ε
  · calc ‖projSub n k x‖ * ‖gradient (excisionCutoff n k ε) x‖
        ≤ (2 * ε) * (|deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)| / ε) :=
          mul_le_mul hle (norm_gradient_excisionCutoff_le (k := k) hε x)
            (norm_nonneg _) (by positivity)
      _ = 2 * |deriv Real.dyadicCutoff (‖projSub n k x‖ / ε)| := by field_simp [hε.ne']
  · push Not at hle
    have hge2 : 2 ≤ ‖projSub n k x‖ / ε := (le_div_iff₀ hε).mpr hle.le
    have hderiv0 : deriv Real.dyadicCutoff (‖projSub n k x‖ / ε) = 0 :=
      Real.deriv_dyadicCutoff_eq_zero_of_two_le hge2
    have hbound := norm_gradient_excisionCutoff_le (k := k) hε x
    rw [hderiv0, abs_zero, zero_div] at hbound
    have hnorm0 : ‖gradient (excisionCutoff n k ε) x‖ = 0 := le_antisymm hbound (norm_nonneg _)
    rw [hnorm0, hderiv0]
    simp

/-- Any continuous compactly supported function multiplied by a locally integrable anisotropic
power weight is integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_anisotropic_weight_mul_of_hasCompactSupport {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) {a b : ℝ} (ha : -(k : ℝ) < a) (hab : -(n : ℝ) < a + b)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b * g x) := by
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max 1 (R₀ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
  set M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hw_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b)
      (Metric.ball 0 R) :=
    (integrableOn_anisotropic_weight_ball_iff hk1 hkn hR).mpr ⟨ha, hab⟩
  have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun x ↦ M * (‖projSub n k x‖ ^ a * ‖x‖ ^ b))) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hw_ball.const_mul M)
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b * g x) volume :=
    ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const a).mul
      (continuous_norm.measurable.pow_const b)).mul hg_cont.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm.trans_le ((hM₀ x).trans (le_max_right _ _)))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hg0 : g x = 0 := by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
        hR₀ (subset_tsupport g hne)
      rw [Metric.mem_closedBall] at hmem
      have hlt : dist x 0 < R := lt_of_le_of_lt hmem
        (lt_of_lt_of_le (lt_add_one R₀) (le_max_right _ _))
      exact hx (Metric.mem_ball.mpr hlt)
    rw [Set.indicator_of_notMem hx, hg0, mul_zero, norm_zero]

/-- Elementary `L^p` triangle bound `‖a + b‖ ^ p ≤ 2 ^ p * (‖a‖ ^ p + ‖b‖ ^ p)` for `0 ≤ p`. -/
private lemma norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p)
    (a b : E) : ‖a + b‖ ^ p ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have h1 : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ max ‖a‖ ‖b‖ + max ‖a‖ ‖b‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖a‖ ‖b‖ := by ring
  calc ‖a + b‖ ^ p ≤ (2 * max ‖a‖ ‖b‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp
    _ = (2 : ℝ) ^ p * (max ‖a‖ ‖b‖) ^ p :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg a) p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg b) p]

/-- The singular subspace `{x : EuclideanSpace ℝ (Fin n) | projSub n k x = 0}` has Lebesgue measure
zero whenever `1 ≤ k ≤ n`. -/
theorem volume_projSub_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    volume {x : EuclideanSpace ℝ (Fin n) | projSub n k x = 0} = 0 := by
  have h0k : 0 < k := hk1
  have hsub : {x : EuclideanSpace ℝ (Fin n) | projSub n k x = 0} ⊆
      {x : EuclideanSpace ℝ (Fin n) | x ⟨0, lt_of_lt_of_le hk1 hkn⟩ = 0} := fun x hx ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, lt_of_lt_of_le hk1 hkn⟩) hx
    simp only [projSub_apply, h0k, ↓reduceIte, PiLp.zero_apply] at h0
    exact h0
  refine measure_mono_null hsub ?_
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.proj (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin n)).toLinearMap
  have hK : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin n) (1 : ℝ) ∈ K := by
      rw [htop]; trivial
    simp [K, LinearMap.mem_ker] at hmem
  exact Measure.addHaar_submodule volume K hK

/-- Dominated-convergence limit of the weighted $L^p$ potential integral under smooth excision
around `{projSub n k x = 0}`. -/
theorem tendsto_integral_anisotropic_mul_excisionCutoff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x * excisionCutoff n k ε x| ^ p)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbound : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) :=
    integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (by linarith) (by linarith)
      (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ?_ ?_ hbound ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hcut_cont : Continuous (excisionCutoff n k ε) :=
      (contDiff_excisionCutoff (n := n) (k := k) hε (m := 1)).continuous
    exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
      (continuous_norm.measurable.pow_const _)).mul
      ((hu.continuous.mul hcut_cont).abs.measurable.pow_const _)).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε _ ↦ Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [abs_mul, abs_of_nonneg (excisionCutoff_nonneg n k ε x)]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (excisionCutoff_nonneg n k ε x))
      (mul_le_of_le_one_right (abs_nonneg _) (excisionCutoff_le_one n k ε x)) hp0.le
  · have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), projSub n k x ≠ 0 := by
      rw [ae_iff]
      simpa using volume_projSub_eq_zero hk1 hkn.le
    filter_upwards [hae] with x hx
    have hpos : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    have hcut_lim : Tendsto (fun ε : ℝ ↦ excisionCutoff n k ε x) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε
      exact (excisionCutoff_eq_one_of_le hε.1 (by linarith [hε.2])).symm
    have h1 := ((tendsto_const_nhds (x := u x)).mul hcut_lim).abs.rpow_const (p := p)
      (Or.inr hp0.le)
    simpa only [mul_one] using tendsto_const_nhds.mul h1

/-- Dominated-convergence limit of the weighted $L^p$ gradient integral under smooth excision
around `{projSub n k x = 0}`. -/
theorem tendsto_integral_anisotropic_grad_mul_excisionCutoff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
          ‖gradient (fun y ↦ u y * excisionCutoff n k ε y) x‖ ^ p)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 : ℝ) ^ p * (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) +
      (2 : ℝ) ^ p * (2 * M) ^ p *
        (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p)
  have hdom1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) :=
    integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by nlinarith) (by nlinarith)
      ((hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.mono_of_forall_gradient fun _ _ hg ↦ by simp [hg, Real.zero_rpow hp0.ne'])
  have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) :=
    integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (by linarith) (by linarith)
      (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']))
  have hdom_int : Integrable dom := (hdom1.const_mul _).add (hdom2.const_mul _)
  refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hprod_cd : ContDiff ℝ 1 (fun y ↦ u y * excisionCutoff n k ε y) :=
      hu.mul (contDiff_excisionCutoff (m := 1) hε)
    exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
      (continuous_norm.measurable.pow_const _)).mul
      ((hprod_cd.continuous_gradient one_ne_zero).norm.measurable.pow_const _)).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ Filter.Eventually.of_forall fun x ↦ ?_
    have hcd_cut : ContDiff ℝ 1 (excisionCutoff n k ε) := contDiff_excisionCutoff (m := 1) hε
    have hgrad_prod : gradient (fun y ↦ u y * excisionCutoff n k ε y) x =
        excisionCutoff n k ε x • gradient u x + u x • gradient (excisionCutoff n k ε) x := by
      have hg1 := (hu.differentiable one_ne_zero x).hasGradientAt
      have hg2 := (hcd_cut.differentiable one_ne_zero x).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hg1.mul hg2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _)), hgrad_prod]
    have htri := norm_add_rpow_le hp0.le
      (excisionCutoff n k ε x • gradient u x) (u x • gradient (excisionCutoff n k ε) x)
    have hterm1 : ‖excisionCutoff n k ε x • gradient u x‖ ^ p ≤ ‖gradient u x‖ ^ p := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (excisionCutoff_nonneg n k ε x)]
      exact Real.rpow_le_rpow (mul_nonneg (excisionCutoff_nonneg n k ε x) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (excisionCutoff_le_one n k ε x)) hp0.le
    have hterm2 : ‖projSub n k x‖ ^ (p * (α + 1)) * ‖u x • gradient (excisionCutoff n k ε) x‖ ^ p ≤
        (2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |u x| ^ p) := by
      by_cases h0 : projSub n k x = 0
      · have hgrad0 : gradient (excisionCutoff n k ε) x = 0 := by
          have hbound0 := norm_gradient_excisionCutoff_le (k := k) hε x
          have hzero0 : deriv Real.dyadicCutoff (‖projSub n k x‖ / ε) = 0 := by
            rw [h0, norm_zero, zero_div]
            exact Real.deriv_dyadicCutoff_eq_zero_of_le_one zero_le_one
          rw [hzero0, abs_zero, zero_div] at hbound0
          exact norm_eq_zero.mp (le_antisymm hbound0 (norm_nonneg _))
        rw [hgrad0, smul_zero, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
        positivity
      · have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr h0
        have hsplit : ‖projSub n k x‖ ^ (p * (α + 1)) =
            ‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ p := by
          rw [← Real.rpow_add hs]; congr 1; ring
        rw [hsplit, mul_assoc, norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        have hcol : ‖projSub n k x‖ * ‖gradient (excisionCutoff n k ε) x‖ ≤ 2 * M :=
          (norm_projSub_mul_norm_gradient_excisionCutoff_le hε x).trans
            (mul_le_mul_of_nonneg_left (hM _) (by norm_num))
        have hcol_p : ‖projSub n k x‖ ^ p * ‖gradient (excisionCutoff n k ε) x‖ ^ p ≤
            (2 * M) ^ p := by
          rw [← Real.mul_rpow hs.le (norm_nonneg _)]
          exact Real.rpow_le_rpow (mul_nonneg hs.le (norm_nonneg _)) hcol hp0.le
        calc ‖projSub n k x‖ ^ (p * α) *
              (‖projSub n k x‖ ^ p * (|u x| ^ p * ‖gradient (excisionCutoff n k ε) x‖ ^ p))
            = (‖projSub n k x‖ ^ p * ‖gradient (excisionCutoff n k ε) x‖ ^ p) *
                (‖projSub n k x‖ ^ (p * α) * |u x| ^ p) := by ring
          _ ≤ (2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |u x| ^ p) :=
              mul_le_mul_of_nonneg_right hcol_p
                (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hw_nn : 0 ≤ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hr_nn : 0 ≤ ‖x‖ ^ (p * β) := Real.rpow_nonneg (norm_nonneg _) _
    have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
    calc ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
          ‖excisionCutoff n k ε x • gradient u x + u x • gradient (excisionCutoff n k ε) x‖ ^ p
        ≤ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
            ((2 : ℝ) ^ p * (‖excisionCutoff n k ε x • gradient u x‖ ^ p +
              ‖u x • gradient (excisionCutoff n k ε) x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left htri hw_nn
      _ = (2 : ℝ) ^ p * (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
            ‖excisionCutoff n k ε x • gradient u x‖ ^ p) +
          (2 : ℝ) ^ p * ‖x‖ ^ (p * β) *
            (‖projSub n k x‖ ^ (p * (α + 1)) * ‖u x • gradient (excisionCutoff n k ε) x‖ ^ p) := by
          ring
      _ ≤ (2 : ℝ) ^ p *
            (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) +
          (2 : ℝ) ^ p * ‖x‖ ^ (p * β) *
            ((2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |u x| ^ p)) := by
          gcongr
      _ = dom x := by dsimp only [dom]; ring
  · have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), projSub n k x ≠ 0 := by
      rw [ae_iff]
      simpa using volume_projSub_eq_zero hk1 hkn.le
    filter_upwards [hae] with x hx
    have hpos : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 2 * ε < ‖projSub n k y‖} :=
      isOpen_Ioi.preimage (continuous_norm.comp (projSub n k).continuous)
    have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | 2 * ε < ‖projSub n k y‖} := by
      change 2 * ε < ‖projSub n k x‖
      linarith [hε.2]
    have hev : (fun y ↦ u y * excisionCutoff n k ε y) =ᶠ[𝓝 x] u := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      rw [excisionCutoff_eq_one_of_le hε.1 (le_of_lt hy), mul_one]
    have hgrad_eq : gradient (fun y ↦ u y * excisionCutoff n k ε y) x = gradient u x := by
      rw [gradient, gradient, hev.fderiv_eq]
    rw [hgrad_eq]

/-- General density extension of an anisotropic $L^p$ Hardy inequality from
`C_c^1(anisotropicOpen n k)` to all of `C_c^1(ℝⁿ)`. -/
theorem anisotropic_hardy_extend_to_all {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β))
    (hopen : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      tsupport u ⊆ anisotropicOpen n k →
      C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hlhs :=
    (tendsto_integral_anisotropic_mul_excisionCutoff hk1 hkn hp hα hαβ hu hsupp).const_mul C
  have hrhs := tendsto_integral_anisotropic_grad_mul_excisionCutoff hk1 hkn hp hα hαβ hu hsupp
  refine le_of_tendsto_of_tendsto hlhs hrhs (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  exact hopen (fun x ↦ u x * excisionCutoff n k ε x)
    (hu.mul (contDiff_excisionCutoff (m := 1) hε))
    (hasCompactSupport_mul_excisionCutoff hsupp)
    (tsupport_mul_excisionCutoff_subset_anisotropicOpen hε u)

end ExcisionCutoff

/-! ### 3. Globally Smooth Regularized Norms and Uniform Dominance on Balls -/

section RegularizedNorms

/-- Globally smooth regularization `√(‖projSub n k x‖² + ε²)` of `‖projSub n k x‖`. -/
def regNormProjSub (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖projSub n k x‖ ^ 2 + ε ^ 2)

/-- Definitional unfolding of `regNormProjSub`. -/
theorem regNormProjSub_def (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    regNormProjSub n k ε x = Real.sqrt (‖projSub n k x‖ ^ 2 + ε ^ 2) :=
  rfl

/-- Globally smooth regularization `√(‖x‖² + ε²)` of `‖x‖`. -/
def regNorm (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

/-- Definitional unfolding of `regNorm`. -/
theorem regNorm_def (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    regNorm n ε x = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) :=
  rfl

/-- Strict positivity of `regNormProjSub n k ε x` for `0 < ε`. -/
theorem regNormProjSub_pos {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 < regNormProjSub n k ε x :=
  Real.sqrt_pos.mpr (by positivity)

/-- Strict positivity of `regNorm n ε x` for `0 < ε`. -/
theorem regNorm_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 < regNorm n ε x :=
  Real.sqrt_pos.mpr (by positivity)

/-- `‖projSub n k x‖ ≤ regNormProjSub n k ε x`. -/
theorem norm_projSub_le_regNormProjSub (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projSub n k x‖ ≤ regNormProjSub n k ε x := by
  calc ‖projSub n k x‖ = Real.sqrt (‖projSub n k x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖projSub n k x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- `‖x‖ ≤ regNorm n ε x`. -/
theorem norm_le_regNorm (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ regNorm n ε x := by
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- `regNormProjSub n k ε x ≤ regNorm n ε x`. -/
theorem regNormProjSub_le_regNorm (n k : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    regNormProjSub n k ε x ≤ regNorm n ε x :=
  Real.sqrt_le_sqrt (by
    rw [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
    linarith [sq_nonneg ‖projOrth n k x‖])

/-- `regNormProjSub n k ε x ^ A` is globally `C^m` on `EuclideanSpace ℝ (Fin n)` for `0 < ε`. -/
theorem contDiff_regNormProjSub_rpow {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (A : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x ↦ regNormProjSub n k ε x ^ A) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ 2 + ε ^ 2) =
      fun x ↦ ⟪projSub n k x, projSub n k x⟫_ℝ + ε ^ 2 := by
    ext x; rw [real_inner_self_eq_norm_sq]
  have hsq : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ 2 + ε ^ 2) := by
    rw [heq]
    exact ((projSub n k).contDiff.inner ℝ (projSub n k).contDiff).add contDiff_const
  exact (hsq.sqrt fun x ↦ by positivity).rpow_const_of_ne fun x ↦ (regNormProjSub_pos hε x).ne'

/-- `regNorm n ε x ^ B` is globally `C^m` on `EuclideanSpace ℝ (Fin n)` for `0 < ε`. -/
theorem contDiff_regNorm_rpow {n : ℕ} {ε : ℝ} (hε : 0 < ε) (B : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x ↦ regNorm n ε x ^ B) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 + ε ^ 2) =
      fun x ↦ ⟪x, x⟫_ℝ + ε ^ 2 := by
    ext x; rw [real_inner_self_eq_norm_sq]
  have hsq : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 + ε ^ 2) := by
    rw [heq]
    exact (contDiff_id.inner ℝ contDiff_id).add contDiff_const
  exact (hsq.sqrt fun x ↦ by positivity).rpow_const_of_ne fun x ↦ (regNorm_pos hε x).ne'

/-- Gradient of `y ↦ regNormProjSub n k ε y ^ A` for `0 < ε`. -/
theorem hasGradientAt_regNormProjSub_rpow {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (A : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ regNormProjSub n k ε y ^ A)
      ((A * regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2)) • projSub n k x) x := by
  have hpos : 0 < ‖projSub n k x‖ ^ 2 + ε ^ 2 := by positivity
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • projSub n k x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasGradientAt_norm_sq (projSub n k x)).hasFDerivAt.comp x
      (projSub n k).hasFDerivAt).add_const (ε ^ 2)
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, inner_projSub_left, projSub_projSub]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (A / 2))
      ((A / 2) * (‖projSub n k x‖ ^ 2 + ε ^ 2) ^ (A / 2 - 1)) (‖projSub n k x‖ ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hd.comp_hasGradientAt (g := fun y ↦ ‖projSub n k y‖ ^ 2 + ε ^ 2) hsq
  rw [Function.comp_def] at hcomp
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖projSub n k y‖ ^ 2 + ε ^ 2) ^ (A / 2)) =
      fun y ↦ regNormProjSub n k ε y ^ A := by
    ext y
    rw [regNormProjSub, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [smul_smul]
  congr 1
  have hpow : (‖projSub n k x‖ ^ 2 + ε ^ 2) ^ (A / 2 - 1) =
      regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2) := by
    rw [regNormProjSub, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.rpow_sub hpos, Real.rpow_one]
    congr 2; ring
  rw [hpow]; ring

/-- Gradient of `y ↦ regNorm n ε y ^ B` for `0 < ε`. -/
theorem hasGradientAt_regNorm_rpow {n : ℕ} {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ regNorm n ε y ^ B)
      ((B * regNorm n ε x ^ B / (‖x‖ ^ 2 + ε ^ 2)) • x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasGradientAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (B / 2))
      ((B / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (B / 2 - 1)) (‖x‖ ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hd.comp_hasGradientAt (g := fun y ↦ ‖y‖ ^ 2 + ε ^ 2) hsq
  rw [Function.comp_def] at hcomp
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 + ε ^ 2) ^ (B / 2)) =
      fun y ↦ regNorm n ε y ^ B := by
    ext y
    rw [regNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [smul_smul]
  congr 1
  have hpow : (‖x‖ ^ 2 + ε ^ 2) ^ (B / 2 - 1) =
      regNorm n ε x ^ B / (‖x‖ ^ 2 + ε ^ 2) := by
    rw [regNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.rpow_sub hpos, Real.rpow_one]
    congr 2; ring
  rw [hpow]; ring

/-- Exact global Euclidean divergence of `(regNormProjSub n k ε ^ A * regNorm n ε ^ B) • id`
for `0 < ε`. -/
theorem euclideanDiv_regWeight_id_smul {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (A B : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y ↦ (regNormProjSub n k ε y ^ A * regNorm n ε y ^ B) • y) x =
      ((n : ℝ) + A * (‖projSub n k x‖ ^ 2 / (‖projSub n k x‖ ^ 2 + ε ^ 2)) +
        B * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2))) *
      regNormProjSub n k ε x ^ A * regNorm n ε x ^ B := by
  have hg1 := hasGradientAt_regNormProjSub_rpow (n := n) (k := k) hε A x
  have hg2 := hasGradientAt_regNorm_rpow (n := n) hε B x
  have hg : HasGradientAt (fun y ↦ regNormProjSub n k ε y ^ A * regNorm n ε y ^ B)
      ((A * regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2) * regNorm n ε x ^ B) •
          projSub n k x +
        (B * regNormProjSub n k ε x ^ A * regNorm n ε x ^ B / (‖x‖ ^ 2 + ε ^ 2)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
    refine (hg1.mul hg2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
    ring
  change euclideanDiv (fun y ↦ (regNormProjSub n k ε y ^ A * regNorm n ε y ^ B) • id y) x = _
  rw [euclideanDiv_smul_fun hg.differentiableAt differentiableAt_id, hg.gradient,
    show euclideanDiv (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = (n : ℝ) by
      rw [euclideanDiv_id_eq_finrank, finrank_euclideanSpace_fin],
    inner_add_left, real_inner_smul_left, real_inner_smul_left, id_eq, inner_projSub_self,
    real_inner_self_eq_norm_sq]
  ring

/-- Uniform integrable dominator on `Metric.ball 0 R` for the regularized anisotropic weight
`regNormProjSub n k ε x ^ a * regNorm n ε x ^ b` across all `ε ∈ (0, 1]` and `x ∈ Metric.ball 0 R`
with `projSub n k x ≠ 0`, whenever `-(k : ℝ) < a` and `-(n : ℝ) < a + b`. -/
theorem exists_integrable_dominator_regWeight {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {a b R : ℝ} (ha : -(k : ℝ) < a) (hab : -(n : ℝ) < a + b) (hR : 0 < R) :
    ∃ dom : EuclideanSpace ℝ (Fin n) → ℝ,
      IntegrableOn dom (Metric.ball 0 R) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        projSub n k x ≠ 0 →
        regNormProjSub n k ε x ^ a * regNorm n ε x ^ b ≤ dom x := by
  have hR1 : 0 < Real.sqrt (R ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hreg_le_R : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      regNorm n ε x ≤ Real.sqrt (R ^ 2 + 1) := fun ε hε x hx ↦ by
    have hnx : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    refine Real.sqrt_le_sqrt ?_
    nlinarith [norm_nonneg x, hε.1, hε.2]
  by_cases ha0 : a ≤ 0
  · by_cases hb0 : b ≤ 0
    · refine ⟨fun x ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b,
        (integrableOn_anisotropic_weight_ball_iff hk1 hkn hR).mpr ⟨ha, hab⟩,
        fun ε hε x _ hx0 ↦ ?_⟩
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0)
          (norm_projSub_le_regNormProjSub n k ε x) ha0)
        (Real.rpow_le_rpow_of_nonpos (norm_pos_of_projSub_ne_zero hx0)
          (norm_le_regNorm n ε x) hb0)
        (Real.rpow_nonneg (regNorm_pos hε.1 x).le _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at hb0
      refine ⟨fun x ↦ Real.sqrt (R ^ 2 + 1) ^ b * ‖projSub n k x‖ ^ a, ?_,
        fun ε hε x hx hx0 ↦ ?_⟩
      · have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
            Real.sqrt (R ^ 2 + 1) ^ b * (‖projSub n k x‖ ^ a * ‖x‖ ^ (0 : ℝ))) (Metric.ball 0 R) :=
          ((integrableOn_anisotropic_weight_ball_iff (a := a) (b := 0) hk1 hkn hR).mpr
            ⟨ha, by linarith⟩).const_mul (Real.sqrt (R ^ 2 + 1) ^ b)
        exact hint.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.rpow_zero])
      · dsimp only
        rw [mul_comm (Real.sqrt (R ^ 2 + 1) ^ b)]
        exact mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0)
            (norm_projSub_le_regNormProjSub n k ε x) ha0)
          (Real.rpow_le_rpow (regNorm_pos hε.1 x).le (hreg_le_R ε hε x hx) hb0.le)
          (Real.rpow_nonneg (regNorm_pos hε.1 x).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)
  · push Not at ha0
    by_cases hab0 : 0 ≤ a + b
    · refine ⟨fun _ ↦ Real.sqrt (R ^ 2 + 1) ^ (a + b),
        integrableOn_const (hs := measure_ball_lt_top.ne), fun ε hε x hx _ ↦ ?_⟩
      calc regNormProjSub n k ε x ^ a * regNorm n ε x ^ b
          ≤ regNorm n ε x ^ a * regNorm n ε x ^ b :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (regNormProjSub_pos hε.1 x).le
                (regNormProjSub_le_regNorm n k ε x) ha0.le)
              (Real.rpow_nonneg (regNorm_pos hε.1 x).le _)
        _ = regNorm n ε x ^ (a + b) := (Real.rpow_add (regNorm_pos hε.1 x) a b).symm
        _ ≤ Real.sqrt (R ^ 2 + 1) ^ (a + b) :=
            Real.rpow_le_rpow (regNorm_pos hε.1 x).le (hreg_le_R ε hε x hx) hab0
    · push Not at hab0
      refine ⟨fun x ↦ ‖x‖ ^ (a + b), ?_, fun ε hε x _ hx0 ↦ ?_⟩
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
            ‖projSub n k x‖ ^ (0 : ℝ) * ‖x‖ ^ (a + b)) (Metric.ball 0 R) :=
          (integrableOn_anisotropic_weight_ball_iff (a := 0) (b := a + b) hk1 hkn hR).mpr
            ⟨by linarith, by linarith⟩
        exact hint.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.rpow_zero])
      · calc regNormProjSub n k ε x ^ a * regNorm n ε x ^ b
            ≤ regNorm n ε x ^ a * regNorm n ε x ^ b :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (regNormProjSub_pos hε.1 x).le
                  (regNormProjSub_le_regNorm n k ε x) ha0.le)
                (Real.rpow_nonneg (regNorm_pos hε.1 x).le _)
          _ = regNorm n ε x ^ (a + b) := (Real.rpow_add (regNorm_pos hε.1 x) a b).symm
          _ ≤ ‖x‖ ^ (a + b) :=
              Real.rpow_le_rpow_of_nonpos (norm_pos_of_projSub_ne_zero hx0)
                (norm_le_regNorm n ε x) hab0.le

end RegularizedNorms

end Papers.arxiv_2411_12322

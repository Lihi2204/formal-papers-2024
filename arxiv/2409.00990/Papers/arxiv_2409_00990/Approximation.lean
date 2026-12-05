module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00990.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Regularized Boundary Value Problem and Arzelà–Ascoli Approximation

This module constructs the clamped regularized boundary value problem via Bielecki-weighted Banach
contraction and one-dimensional intermediate-value shooting, and passes to the uniform limit along
an Arzelà–Ascoli subsequence as the sonic-barrier truncation parameter `ε → 0⁺`, for Section 1 and
the proof of Lemma 1.1 in Siying Li, Ming Mei, Kaijun Zhang, and Guojing Zhang,
`arXiv:2409.00990v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».clampedInv`: globally bounded and globally Lipschitz two-sided
  clamping `min (potentialInv (max y (1 / 2 + ε))) B` of the enthalpy inverse `f = F⁻¹` away from
  the sonic singularity `y = 1 / 2`.
* `Papers.«arxiv-2409.00990».exists_unclamped_bvp_solution`: existence of an unclamped integral
  solution `(w, E)` on `[0, 1]` satisfying `1 / 2 + ε ≤ w(x) ≤ F(B)` for boundary values
  `wL, wR ∈ [1 / 2 + ε, F(B)]`.
* `Papers.«arxiv-2409.00990».exists_subsonic_arzela_limit`: Arzelà–Ascoli uniform limit
  `(wLim, ELim)` on `[0, 1]` as `ε → 0⁺` satisfying the sonic boundary values
  `wLim(0) = wLim(1) = 1 / 2` and the limit integral equations.

## Source correspondence

* Lemma 1.1 (`\label{le4}`, clamped ODE approximation, shooting, and compactness passage):
  `clampedInv`, `clampedInv_def`, `clampedInv_apply`, `clampedInv_eq_potentialInv`,
  `potentialInv_le_clampedInv`, `clampedInv_le`, `lipschitzWith_clampedInv`,
  `exists_unclamped_bvp_solution`, `exists_subsonic_arzela_limit`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Interval NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2409_00990

/-! ### 1. Regularized Clamped Inverse Density -/

/-- Two-sided clamping `min (potentialInv (max y (1 / 2 + ε))) B` of the enthalpy inverse
`f = F⁻¹`, bounded away from the sonic singularity at `y = 1 / 2` for `ε > 0`. -/
def clampedInv (ε B y : ℝ) : ℝ :=
  min (potentialInv (max y (1 / 2 + ε))) B

/-- Function-level unfolding identity for `clampedInv`. -/
theorem clampedInv_def (ε B : ℝ) :
    clampedInv ε B = fun y ↦ min (potentialInv (max y (1 / 2 + ε))) B := by rfl

/-- Pointwise evaluation of `clampedInv`. -/
@[simp, grind =]
theorem clampedInv_apply (ε B y : ℝ) :
    clampedInv ε B y = min (potentialInv (max y (1 / 2 + ε))) B := by rfl

/-- Lower bound `potentialInv (1 / 2 + ε) ≤ clampedInv ε B y` when `1 / 2 + ε ≤ potentialF B` and
`1 ≤ B`. -/
theorem potentialInv_le_clampedInv {ε B y : ℝ} (hB : 1 ≤ B) (hεB : 1 / 2 + ε ≤ potentialF B) :
    potentialInv (1 / 2 + ε) ≤ clampedInv ε B y := by
  rw [clampedInv_apply]
  exact le_min (monotone_potentialInv (le_max_right y (1 / 2 + ε)))
    ((potentialInv_le_iff hB).2 hεB)

/-- Upper bound `clampedInv ε B y ≤ B` for every `y ∈ ℝ`. -/
theorem clampedInv_le (ε B y : ℝ) : clampedInv ε B y ≤ B :=
  min_le_right _ _

/-- On `[1 / 2 + ε, potentialF B]` (with `1 ≤ B`), `clampedInv ε B` equals `potentialInv`. -/
theorem clampedInv_eq_potentialInv {ε B y : ℝ} (hB : 1 ≤ B) (hlo : 1 / 2 + ε ≤ y)
    (hhi : y ≤ potentialF B) :
    clampedInv ε B y = potentialInv y := by
  rw [clampedInv_apply, max_eq_left hlo, min_eq_left ((potentialInv_le_iff hB).2 hhi)]

/-- Global continuity of `clampedInv ε B`. -/
theorem continuous_clampedInv (ε B : ℝ) : Continuous (clampedInv ε B) :=
  (continuous_potentialInv.comp (continuous_id.max continuous_const)).min continuous_const

/-- For `ε > 0` and `1 ≤ B`, `clampedInv ε B` is globally Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampedInv {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedInv ε B) := by
  set L : ℝ := B ^ 3 / (2 * Real.sqrt ε)
  have hL_nonneg : 0 ≤ L := by
    have : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    positivity
  let K : ℝ≥0 := ⟨L, hL_nonneg⟩
  refine ⟨K, ?_⟩
  by_cases hεB : 1 / 2 + ε ≤ potentialF B
  · have hlip_on : LipschitzOnWith K potentialInv (Icc (1 / 2 + ε) (potentialF B)) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun y hy ↦ (hasDerivAt_potentialInv (by linarith [hy.1])).differentiableAt)
        (fun y hy ↦ ?_) (convex_Icc _ _)
      have hy_gt : 1 / 2 < y := by linarith [hy.1]
      have hd_pos : 0 ≤ deriv potentialInv y := by
        rw [deriv_potentialInv hy_gt]
        have hρ1 : 1 < potentialInv y := one_lt_potentialInv_iff.2 hy_gt
        have : 0 < potentialInv y - 1 := sub_pos.2 hρ1
        positivity
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hd_pos]
      change deriv potentialInv y ≤ L
      calc deriv potentialInv y
          ≤ B ^ 3 / (2 * Real.sqrt (y - 1 / 2)) := deriv_potentialInv_le hy_gt hB hy.2
        _ ≤ B ^ 3 / (2 * Real.sqrt ε) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hy.1])) (by norm_num)
    let proj : ℝ → ℝ := fun y ↦ min (max y (1 / 2 + ε)) (potentialF B)
    have hproj : LipschitzWith 1 proj :=
      (LipschitzWith.id.max_const (1 / 2 + ε)).min_const (potentialF B)
    have hmem : ∀ y, proj y ∈ Icc (1 / 2 + ε) (potentialF B) := fun y ↦
      ⟨le_min (le_max_right y (1 / 2 + ε)) hεB, min_le_right _ _⟩
    have heq : clampedInv ε B = fun y ↦ potentialInv (proj y) := by
      funext y
      dsimp [clampedInv, proj]
      rcases le_total (max y (1 / 2 + ε)) (potentialF B) with hle | hge
      · rw [min_eq_left hle, min_eq_left ((potentialInv_le_iff hB).2 hle)]
      · rw [min_eq_right hge, potentialInv_potentialF hB,
          min_eq_right ((le_potentialInv_iff (half_le_potentialF hB |>.trans hge) hB).2 hge)]
    rw [heq]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc dist (potentialInv (proj x)) (potentialInv (proj y))
        ≤ K * dist (proj x) (proj y) := hlip_on.dist_le_mul (proj x) (hmem x) (proj y) (hmem y)
      _ ≤ K * dist x y :=
        mul_le_mul_of_nonneg_left (by simpa using hproj.dist_le_mul x y) K.coe_nonneg
  · have hconst : ∀ y, clampedInv ε B y = B := fun y ↦ by
      rw [clampedInv_apply]
      have hgt : potentialF B ≤ max y (1 / 2 + ε) :=
        (le_of_not_ge hεB).trans (le_max_right y (1 / 2 + ε))
      exact min_eq_right ((le_potentialInv_iff (half_le_potentialF hB |>.trans hgt) hB).2 hgt)
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hconst x, hconst y, dist_self]
    exact mul_nonneg K.coe_nonneg dist_nonneg

/-! ### 2. Regularized Boundary Value Problem via Bielecki Contraction and Shooting -/

private theorem integrableOn_of_memLp_top_Ioo {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn b (Ioo (0 : ℝ) 1) volume :=
  hb.integrable le_top

private theorem uIcc_zero_one_eq : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

private theorem uIcc_zero_subset_uIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
  exact fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩

private theorem intervalIntegrable_of_memLp_top_Ioo {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable b volume x y :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (integrableOn_of_memLp_top_Ioo hb)).mono_set
    (uIcc_subset_uIcc (uIcc_zero_one_eq ▸ hx) (uIcc_zero_one_eq ▸ hy))

private theorem one_le_clampedInv_of_pos (ε B : ℝ) (hB : 1 ≤ B) (y : ℝ) :
    1 ≤ clampedInv ε B y :=
  le_min (one_le_potentialInv _) hB

private theorem lipschitzWith_inv_tau_clampedInv {τ ε B : ℝ} (hτ : 0 < τ) {K : ℝ≥0}
    (hB : 1 ≤ B) (hK : LipschitzWith K (clampedInv ε B)) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun y ↦ 1 / (τ * clampedInv ε B y)) := by
  have hτ_nn : 0 ≤ (1 / τ) * (K : ℝ) := by positivity
  refine ⟨⟨(1 / τ) * K, hτ_nn⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hx1 : 1 ≤ clampedInv ε B x := one_le_clampedInv_of_pos ε B hB x
  have hy1 : 1 ≤ clampedInv ε B y := one_le_clampedInv_of_pos ε B hB y
  have hxpos : 0 < τ * clampedInv ε B x := by positivity
  have hypos : 0 < τ * clampedInv ε B y := by positivity
  have hprod_pos : 0 < τ * clampedInv ε B x * (τ * clampedInv ε B y) := by positivity
  have heq : 1 / (τ * clampedInv ε B x) - 1 / (τ * clampedInv ε B y) =
      (τ * (clampedInv ε B y - clampedInv ε B x)) /
        (τ * clampedInv ε B x * (τ * clampedInv ε B y)) := by
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hprod_pos, abs_mul, abs_of_pos hτ]
  have hden : τ ^ 2 ≤ τ * clampedInv ε B x * (τ * clampedInv ε B y) := by
    have h1 : 1 ≤ clampedInv ε B x * clampedInv ε B y := one_le_mul_of_one_le_of_one_le hx1 hy1
    nlinarith [sq_nonneg τ]
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  calc τ * |clampedInv ε B y - clampedInv ε B x| / (τ * clampedInv ε B x * (τ * clampedInv ε B y))
      ≤ τ * |clampedInv ε B y - clampedInv ε B x| / τ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hτ.le (abs_nonneg _)) hτ2 hden
    _ = (1 / τ) * dist (clampedInv ε B x) (clampedInv ε B y) := by
        rw [Real.dist_eq, abs_sub_comm]
        field_simp
    _ ≤ (1 / τ) * ((K : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (by positivity)
    _ = ((1 / τ) * (K : ℝ)) * dist x y := by ring

private abbrev BieleckiPair := C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)

private theorem exp_weight_integral_le {lam x : ℝ} (hlam : 0 < lam) :
    Real.exp (-lam * x) * (∫ s in (0 : ℝ)..x, Real.exp (lam * s)) ≤ 1 / lam := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ Real.exp (lam * t) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ lam * t) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (Real.exp (lam * s) * lam) s :=
      h1.exp
    refine (h2.div_const lam).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun s ↦ Real.exp (lam * s)) volume 0 x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  have hprod : Real.exp (-lam * x) * (Real.exp (lam * x) / lam - 1 / lam) =
      (1 - Real.exp (-lam * x)) / lam := by
    have hexp : Real.exp (-lam * x) * Real.exp (lam * x) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-lam * x) * (Real.exp (lam * x) / lam - 1 / lam)
        = (Real.exp (-lam * x) * Real.exp (lam * x) - Real.exp (-lam * x)) / lam := by ring
      _ = (1 - Real.exp (-lam * x)) / lam := by rw [hexp]
  rw [hprod]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * x)]) hlam.le

/-- Weighted integral map for the regularized `(w, E)` ODE system on `[0, 1]`. -/
private def bieleckiMap {τ ε B : ℝ} (hτ : 0 < τ) (hB : 1 ≤ B) (wL lam E₀ : ℝ)
    {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) (p : BieleckiPair) :
    BieleckiPair :=
  let wRaw : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * p.1 (projIcc 0 1 zero_le_one s)
  let ERaw : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * p.2 (projIcc 0 1 zero_le_one s)
  let f1 : ℝ → ℝ := fun s ↦ ERaw s - 1 / (τ * clampedInv ε B (wRaw s))
  let f2 : ℝ → ℝ := fun s ↦ clampedInv ε B (wRaw s) - b s
  have hwCont : Continuous wRaw :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (p.1.continuous.comp continuous_projIcc)
  have hECont : Continuous ERaw :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (p.2.continuous.comp continuous_projIcc)
  have hf1Cont : Continuous f1 :=
    hECont.sub <| continuous_const.div
      (continuous_const.mul ((continuous_clampedInv ε B).comp hwCont))
      fun s ↦ by
        have : 1 ≤ clampedInv ε B (wRaw s) := one_le_clampedInv_of_pos ε B hB (wRaw s)
        positivity
  have hf2Int : IntegrableOn f2 (Ioo (0 : ℝ) 1) volume :=
    ((((continuous_clampedInv ε B).comp hwCont).continuousOn :
      ContinuousOn (fun s ↦ clampedInv ε B (wRaw s)) (Icc 0 1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).sub (integrableOn_of_memLp_top_Ioo hb)
  have hprim1Cont : ContinuousOn (fun x : ℝ ↦ wL + ∫ s in (0 : ℝ)..x, f1 s) (Icc 0 1) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hf1Cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (left_mem_Icc.2 zero_le_one))
  have hprim2Cont : ContinuousOn (fun x : ℝ ↦ E₀ + ∫ s in (0 : ℝ)..x, f2 s) (Icc 0 1) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf2Int
        (left_mem_Icc.2 zero_le_one))
  have hexpSub : Continuous (fun x : Icc (0 : ℝ) 1 ↦ Real.exp (-lam * x.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  (⟨fun x ↦ Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1 s),
      hexpSub.mul hprim1Cont.domRestrict⟩,
   ⟨fun x ↦ Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2 s),
      hexpSub.mul hprim2Cont.domRestrict⟩)

private theorem contractingWith_bieleckiMap {τ ε B : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hB : 1 ≤ B)
    (wL : ℝ) {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ lam > 0, ∀ E₀ : ℝ,
      ContractingWith (1 / 2) (bieleckiMap (ε := ε) hτ hB wL lam E₀ hb) := by
  obtain ⟨K, hK⟩ := lipschitzWith_clampedInv hε hB
  obtain ⟨K', hK'⟩ := lipschitzWith_inv_tau_clampedInv hτ hB hK
  set M : ℝ := max (1 + (K' : ℝ)) (K : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set lam : ℝ := 2 * M
  have hlam_pos : 0 < lam := by positivity
  refine ⟨lam, hlam_pos, fun E₀ ↦ ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩⟩
  rw [Prod.dist_eq, max_le_iff]
  have hhalf_nn : (0 : ℝ) ≤ (1 / 2 : ℝ≥0) * dist p q := by positivity
  have hexp_cont : Continuous (fun s : ℝ ↦ M * dist p q * Real.exp (lam * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdist1 : ∀ s,
      dist (Real.exp (lam * s) * p.1 (projIcc 0 1 zero_le_one s))
        (Real.exp (lam * s) * q.1 (projIcc 0 1 zero_le_one s)) ≤
        Real.exp (lam * s) * dist p q := fun s ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousMap.dist_apply_le_dist _).trans (le_max_left _ _)) (Real.exp_pos _).le
  have hdist2 : ∀ s,
      dist (Real.exp (lam * s) * p.2 (projIcc 0 1 zero_le_one s))
        (Real.exp (lam * s) * q.2 (projIcc 0 1 zero_le_one s)) ≤
        Real.exp (lam * s) * dist p q := fun s ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousMap.dist_apply_le_dist _).trans (le_max_right _ _)) (Real.exp_pos _).le
  constructor
  · refine (ContinuousMap.dist_le hhalf_nn).2 fun x ↦ ?_
    let wP : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * p.1 (projIcc 0 1 zero_le_one s)
    let EP : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * p.2 (projIcc 0 1 zero_le_one s)
    let wQ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * q.1 (projIcc 0 1 zero_le_one s)
    let EQ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * q.2 (projIcc 0 1 zero_le_one s)
    let f1P : ℝ → ℝ := fun s ↦ EP s - 1 / (τ * clampedInv ε B (wP s))
    let f1Q : ℝ → ℝ := fun s ↦ EQ s - 1 / (τ * clampedInv ε B (wQ s))
    have hf1P_cont : Continuous f1P := by
      have hw : Continuous wP :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (p.1.continuous.comp continuous_projIcc)
      have hE : Continuous EP :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (p.2.continuous.comp continuous_projIcc)
      exact hE.sub <| continuous_const.div
        (continuous_const.mul ((continuous_clampedInv ε B).comp hw))
        fun s ↦ by have := one_le_clampedInv_of_pos ε B hB (wP s); positivity
    have hf1Q_cont : Continuous f1Q := by
      have hw : Continuous wQ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (q.1.continuous.comp continuous_projIcc)
      have hE : Continuous EQ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (q.2.continuous.comp continuous_projIcc)
      exact hE.sub <| continuous_const.div
        (continuous_const.mul ((continuous_clampedInv ε B).comp hw))
        fun s ↦ by have := one_le_clampedInv_of_pos ε B hB (wQ s); positivity
    change dist (Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1P s))
      (Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1Q s)) ≤ (1 / 2 : ℝ≥0) * dist p q
    have hsub : Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1P s) -
        Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1Q s) =
        Real.exp (-lam * x.1) * (∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s)) := by
      have h1 : (∫ s in (0 : ℝ)..x.1, f1P s) - (∫ s in (0 : ℝ)..x.1, f1Q s) =
          ∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s) :=
        (intervalIntegral.integral_sub (hf1P_cont.intervalIntegrable 0 x.1)
          (hf1Q_cont.intervalIntegrable 0 x.1)).symm
      calc Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1P s) -
            Real.exp (-lam * x.1) * (wL + ∫ s in (0 : ℝ)..x.1, f1Q s)
          = Real.exp (-lam * x.1) *
              ((∫ s in (0 : ℝ)..x.1, f1P s) - (∫ s in (0 : ℝ)..x.1, f1Q s)) := by ring
        _ = Real.exp (-lam * x.1) * (∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s)) := by rw [h1]
    rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpt : ∀ s ∈ Icc (0 : ℝ) x.1,
        ‖f1P s - f1Q s‖ ≤ M * dist p q * Real.exp (lam * s) := fun s _ ↦ by
      have h1 : |EP s - EQ s| ≤ Real.exp (lam * s) * dist p q := by
        simpa [Real.dist_eq] using hdist2 s
      have h2 : |1 / (τ * clampedInv ε B (wP s)) - 1 / (τ * clampedInv ε B (wQ s))| ≤
          (K' : ℝ) * (Real.exp (lam * s) * dist p q) :=
        (hK'.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (hdist1 s) K'.coe_nonneg)
      have htri : |f1P s - f1Q s| ≤ |EP s - EQ s| +
          |1 / (τ * clampedInv ε B (wP s)) - 1 / (τ * clampedInv ε B (wQ s))| := by
        dsimp [f1P, f1Q]
        have : EP s - 1 / (τ * clampedInv ε B (wP s)) -
            (EQ s - 1 / (τ * clampedInv ε B (wQ s))) =
            (EP s - EQ s) -
              (1 / (τ * clampedInv ε B (wP s)) - 1 / (τ * clampedInv ε B (wQ s))) := by ring
        rw [this]
        exact abs_sub _ _
      rw [Real.norm_eq_abs]
      have hM1 : 1 + (K' : ℝ) ≤ M := le_max_left _ _
      calc |f1P s - f1Q s|
          ≤ (1 + (K' : ℝ)) * (Real.exp (lam * s) * dist p q) := by linarith
        _ ≤ M * (Real.exp (lam * s) * dist p q) :=
          mul_le_mul_of_nonneg_right hM1 (mul_nonneg (Real.exp_pos _).le dist_nonneg)
        _ = M * dist p q * Real.exp (lam * s) := by ring
    have hint_le : |∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s)| ≤
        M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s) := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s)‖
          ≤ ∫ s in (0 : ℝ)..x.1, ‖f1P s - f1Q s‖ :=
            intervalIntegral.norm_integral_le_integral_norm x.2.1
        _ ≤ ∫ s in (0 : ℝ)..x.1, M * dist p q * Real.exp (lam * s) :=
            intervalIntegral.integral_mono_on x.2.1
              ((hf1P_cont.sub hf1Q_cont).norm.intervalIntegrable 0 x.1)
              (hexp_cont.intervalIntegrable 0 x.1) hpt
        _ = M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s) :=
            intervalIntegral.integral_const_mul _ _
    calc Real.exp (-lam * x.1) * |∫ s in (0 : ℝ)..x.1, (f1P s - f1Q s)|
        ≤ Real.exp (-lam * x.1) * (M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = M * dist p q * (Real.exp (-lam * x.1) * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s)) := by
          ring
      _ ≤ M * dist p q * (1 / lam) :=
          mul_le_mul_of_nonneg_left (exp_weight_integral_le hlam_pos)
            (mul_nonneg hM_pos.le dist_nonneg)
      _ = (1 / 2 : ℝ≥0) * dist p q := by
          rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two]
          dsimp [lam]
          field_simp [hM_pos.ne']
  · refine (ContinuousMap.dist_le hhalf_nn).2 fun x ↦ ?_
    let wP : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * p.1 (projIcc 0 1 zero_le_one s)
    let wQ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * q.1 (projIcc 0 1 zero_le_one s)
    let f2P : ℝ → ℝ := fun s ↦ clampedInv ε B (wP s) - b s
    let f2Q : ℝ → ℝ := fun s ↦ clampedInv ε B (wQ s) - b s
    have hwP : Continuous wP :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (p.1.continuous.comp continuous_projIcc)
    have hwQ : Continuous wQ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (q.1.continuous.comp continuous_projIcc)
    have hb_int : IntervalIntegrable b volume 0 x.1 :=
      intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ x.2
    have hf2P_int : IntervalIntegrable f2P volume 0 x.1 :=
      (((continuous_clampedInv ε B).comp hwP).intervalIntegrable 0 x.1).sub hb_int
    have hf2Q_int : IntervalIntegrable f2Q volume 0 x.1 :=
      (((continuous_clampedInv ε B).comp hwQ).intervalIntegrable 0 x.1).sub hb_int
    change dist (Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2P s))
      (Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2Q s)) ≤ (1 / 2 : ℝ≥0) * dist p q
    have hsub : Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2P s) -
        Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2Q s) =
        Real.exp (-lam * x.1) *
          (∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s))) := by
      have h1 : (∫ s in (0 : ℝ)..x.1, f2P s) - (∫ s in (0 : ℝ)..x.1, f2Q s) =
          ∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s)) := by
        rw [← intervalIntegral.integral_sub hf2P_int hf2Q_int]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [f2P, f2Q]; ring
      calc Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2P s) -
            Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2Q s)
          = Real.exp (-lam * x.1) *
              ((∫ s in (0 : ℝ)..x.1, f2P s) - (∫ s in (0 : ℝ)..x.1, f2Q s)) := by ring
        _ = Real.exp (-lam * x.1) *
              (∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s))) := by rw [h1]
    rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpt : ∀ s ∈ Icc (0 : ℝ) x.1,
        ‖clampedInv ε B (wP s) - clampedInv ε B (wQ s)‖ ≤
          M * dist p q * Real.exp (lam * s) := fun s _ ↦ by
      have hM2 : (K : ℝ) ≤ M := le_max_right _ _
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (clampedInv ε B (wP s)) (clampedInv ε B (wQ s))
          ≤ (K : ℝ) * dist (wP s) (wQ s) := hK.dist_le_mul _ _
        _ ≤ (K : ℝ) * (Real.exp (lam * s) * dist p q) :=
            mul_le_mul_of_nonneg_left (hdist1 s) K.coe_nonneg
        _ ≤ M * (Real.exp (lam * s) * dist p q) :=
            mul_le_mul_of_nonneg_right hM2 (mul_nonneg (Real.exp_pos _).le dist_nonneg)
        _ = M * dist p q * Real.exp (lam * s) := by ring
    have hcl_cont : Continuous (fun s ↦ clampedInv ε B (wP s) - clampedInv ε B (wQ s)) :=
      ((continuous_clampedInv ε B).comp hwP).sub ((continuous_clampedInv ε B).comp hwQ)
    have hint_le : |∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s))| ≤
        M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s) := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s))‖
          ≤ ∫ s in (0 : ℝ)..x.1, ‖clampedInv ε B (wP s) - clampedInv ε B (wQ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm x.2.1
        _ ≤ ∫ s in (0 : ℝ)..x.1, M * dist p q * Real.exp (lam * s) :=
            intervalIntegral.integral_mono_on x.2.1
              (hcl_cont.norm.intervalIntegrable 0 x.1)
              (hexp_cont.intervalIntegrable 0 x.1) hpt
        _ = M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s) :=
            intervalIntegral.integral_const_mul _ _
    calc Real.exp (-lam * x.1) *
          |∫ s in (0 : ℝ)..x.1, (clampedInv ε B (wP s) - clampedInv ε B (wQ s))|
        ≤ Real.exp (-lam * x.1) * (M * dist p q * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = M * dist p q * (Real.exp (-lam * x.1) * ∫ s in (0 : ℝ)..x.1, Real.exp (lam * s)) := by
          ring
      _ ≤ M * dist p q * (1 / lam) :=
          mul_le_mul_of_nonneg_left (exp_weight_integral_le hlam_pos)
            (mul_nonneg hM_pos.le dist_nonneg)
      _ = (1 / 2 : ℝ≥0) * dist p q := by
          rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two]
          dsimp [lam]
          field_simp [hM_pos.ne']

/-- Solution of the regularized initial-value problem for each initial electric field `E₀`,
together with continuous dependence on `E₀`. -/
private theorem exists_regularized_ivp_family {τ ε B : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hB : 1 ≤ B) (wL : ℝ) {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ (wSol ESol : ℝ → ℝ → ℝ),
      Continuous (fun E₀ ↦ wSol E₀ 1) ∧
      ∀ E₀ : ℝ,
        Continuous (wSol E₀) ∧
        Continuous (ESol E₀) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          wSol E₀ x = wL +
            ∫ s in (0 : ℝ)..x, (ESol E₀ s - 1 / (τ * clampedInv ε B (wSol E₀ s)))) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          ESol E₀ x = E₀ + ∫ s in (0 : ℝ)..x, (clampedInv ε B (wSol E₀ s) - b s)) := by
  obtain ⟨lam, hlam_pos, hcontr⟩ := contractingWith_bieleckiMap hτ hε hB wL hb
  let fp : ℝ → BieleckiPair := fun E₀ ↦
    ContractingWith.fixedPoint (bieleckiMap (ε := ε) hτ hB wL lam E₀ hb) (hcontr E₀)
  have hfp_lip : LipschitzWith 2 fp := by
    refine LipschitzWith.of_dist_le_mul fun E₀ E₁ ↦ ?_
    have hmap_dist : ∀ z : BieleckiPair,
        dist (bieleckiMap (ε := ε) hτ hB wL lam E₀ hb z)
          (bieleckiMap (ε := ε) hτ hB wL lam E₁ hb z) ≤ |E₀ - E₁| := fun z ↦ by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · have hfst : (bieleckiMap (ε := ε) hτ hB wL lam E₀ hb z).1 =
            (bieleckiMap (ε := ε) hτ hB wL lam E₁ hb z).1 := rfl
        rw [hfst, dist_self]
        exact abs_nonneg _
      · refine (ContinuousMap.dist_le (abs_nonneg _)).2 fun x ↦ ?_
        let f2 : ℝ → ℝ := fun s ↦
          clampedInv ε B (Real.exp (lam * s) * z.1 (projIcc 0 1 zero_le_one s)) - b s
        change dist (Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2 s))
          (Real.exp (-lam * x.1) * (E₁ + ∫ s in (0 : ℝ)..x.1, f2 s)) ≤ |E₀ - E₁|
        have hsub : Real.exp (-lam * x.1) * (E₀ + ∫ s in (0 : ℝ)..x.1, f2 s) -
            Real.exp (-lam * x.1) * (E₁ + ∫ s in (0 : ℝ)..x.1, f2 s) =
            Real.exp (-lam * x.1) * (E₀ - E₁) := by ring
        rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-lam * x.1) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [x.2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
    have hbd := (hcontr E₀).fixedPoint_lipschitz_in_map (hcontr E₁) hmap_dist
    have hsimp : |E₀ - E₁| / (1 - ((1 / 2 : ℝ≥0) : ℝ)) = (2 : ℝ≥0) * dist E₀ E₁ := by
      rw [Real.dist_eq]
      norm_num
      ring
    rwa [hsimp] at hbd
  let wSol : ℝ → ℝ → ℝ := fun E₀ x ↦
    Real.exp (lam * (projIcc 0 1 zero_le_one x).1) * (fp E₀).1 (projIcc 0 1 zero_le_one x)
  let ESol : ℝ → ℝ → ℝ := fun E₀ x ↦
    Real.exp (lam * (projIcc 0 1 zero_le_one x).1) * (fp E₀).2 (projIcc 0 1 zero_le_one x)
  refine ⟨wSol, ESol, ?_, fun E₀ ↦ ?_⟩
  · have heval : Continuous (fun E₀ : ℝ ↦ (fp E₀).1 ⟨1, right_mem_Icc.2 zero_le_one⟩) :=
      ((ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).continuous.comp
        (continuous_fst.comp hfp_lip.continuous))
    have hfun : (fun E₀ ↦ wSol E₀ 1) =
        fun E₀ ↦ Real.exp (lam * 1) * (fp E₀).1 ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
      funext E₀
      simp [wSol]
    rw [hfun]
    exact continuous_const.mul heval
  · have hfix : bieleckiMap (ε := ε) hτ hB wL lam E₀ hb (fp E₀) = fp E₀ :=
      (hcontr E₀).fixedPoint_isFixedPt
    have hwCont : Continuous (wSol E₀) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_projIcc))).mul
        ((fp E₀).1.continuous.comp continuous_projIcc)
    have hECont : Continuous (ESol E₀) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_projIcc))).mul
        ((fp E₀).2.continuous.comp continuous_projIcc)
    refine ⟨hwCont, hECont, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : Real.exp (-lam * x) * (wL + ∫ s in (0 : ℝ)..x,
          (Real.exp (lam * s) * (fp E₀).2 (projIcc 0 1 zero_le_one s) -
            1 / (τ * clampedInv ε B
              (Real.exp (lam * s) * (fp E₀).1 (projIcc 0 1 zero_le_one s))))) =
          (fp E₀).1 ⟨x, hx⟩ :=
        congrArg (fun p : BieleckiPair ↦ p.1 ⟨x, hx⟩) hfix
      have hmul : Real.exp (lam * x) * ((fp E₀).1 ⟨x, hx⟩) =
          wL + ∫ s in (0 : ℝ)..x,
            (Real.exp (lam * s) * (fp E₀).2 (projIcc 0 1 zero_le_one s) -
              1 / (τ * clampedInv ε B
                (Real.exp (lam * s) * (fp E₀).1 (projIcc 0 1 zero_le_one s)))) := by
        rw [← h1, ← mul_assoc, ← Real.exp_add]
        simp
      have hw_x : wSol E₀ x = Real.exp (lam * x) * (fp E₀).1 ⟨x, hx⟩ := by
        simp [wSol, projIcc_of_mem zero_le_one hx]
      rw [hw_x, hmul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
      simp [wSol, ESol, projIcc_of_mem zero_le_one hsIcc]
    · have h2 : Real.exp (-lam * x) * (E₀ + ∫ s in (0 : ℝ)..x,
          (clampedInv ε B (Real.exp (lam * s) * (fp E₀).1 (projIcc 0 1 zero_le_one s)) - b s)) =
          (fp E₀).2 ⟨x, hx⟩ :=
        congrArg (fun p : BieleckiPair ↦ p.2 ⟨x, hx⟩) hfix
      have hmul : Real.exp (lam * x) * ((fp E₀).2 ⟨x, hx⟩) =
          E₀ + ∫ s in (0 : ℝ)..x,
            (clampedInv ε B (Real.exp (lam * s) * (fp E₀).1 (projIcc 0 1 zero_le_one s)) -
              b s) := by
        rw [← h2, ← mul_assoc, ← Real.exp_add]
        simp
      have hE_x : ESol E₀ x = Real.exp (lam * x) * (fp E₀).2 ⟨x, hx⟩ := by
        simp [ESol, projIcc_of_mem zero_le_one hx]
      rw [hE_x, hmul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
      simp [wSol, projIcc_of_mem zero_le_one hsIcc]

/-- Shooting and concavity-convexity bounds for the regularized boundary value problem: produces a
solution `(w, E)` on `[0, 1]` with `w(0) = wL`, `w(1) = wR`, `1 / 2 + ε ≤ w(x) ≤ potentialF B`,
so that the clamping is inactive everywhere on `[0, 1]`. -/
theorem exists_unclamped_bvp_solution {τ ε B wL wR : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbMin : 1 < dopingLower b) (hBub : dopingUpper b ≤ B)
    (hεMin : 1 / 2 + ε ≤ potentialF (dopingLower b))
    (hwL_lo : 1 / 2 + ε ≤ wL) (hwR_lo : 1 / 2 + ε ≤ wR)
    (hwL_hi : wL ≤ potentialF B) (hwR_hi : wR ≤ potentialF B) :
    ∃ (w E : ℝ → ℝ),
      Continuous w ∧
      Continuous E ∧
      w 0 = wL ∧
      w 1 = wR ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 + ε ≤ w x ∧ w x ≤ potentialF B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        w x = wL + ∫ s in (0 : ℝ)..x, (E s - 1 / (τ * potentialInv (w s)))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        E x = E 0 + ∫ s in (0 : ℝ)..x, (potentialInv (w s) - b s)) := by
  have hB1 : 1 ≤ B := (hbMin.trans_le (dopingLower_le_dopingUpper hb)).le.trans hBub
  obtain ⟨wSol, ESol, hw1_cont, hSol⟩ := exists_regularized_ivp_family hτ hε hB1 wL hb
  set Ib : ℝ := ∫ s in Ioo (0 : ℝ) 1, |b s|
  have hIb_nonneg : 0 ≤ Ib := integral_nonneg fun _ ↦ abs_nonneg _
  have hb_norm_int : IntegrableOn (fun s ↦ |b s|) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_of_memLp_top_Ioo hb).norm
  set C_drift : ℝ := B + Ib + 1 / τ
  have hC_pos : 0 < C_drift := by positivity
  have hE_diff_bound : ∀ (E₀ : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      |ESol E₀ s - E₀| ≤ B + Ib := fun E₀ s hs ↦ by
    have hEs := (hSol E₀).2.2.2 s hs
    have hsub_eq : ESol E₀ s - E₀ = ∫ r in (0 : ℝ)..s, (clampedInv ε B (wSol E₀ r) - b r) := by
      linarith
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hcl_int : IntervalIntegrable (fun r ↦ clampedInv ε B (wSol E₀ r)) volume 0 s :=
      ((continuous_clampedInv ε B).comp (hSol E₀).1).intervalIntegrable 0 s
    have hb_s : IntervalIntegrable b volume 0 s :=
      intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ hs
    have hb_abs_s : IntervalIntegrable (fun r ↦ |b r|) volume 0 s :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hb_norm_int).mono_set
        (uIcc_zero_subset_uIcc hs)
    calc ‖∫ r in (0 : ℝ)..s, (clampedInv ε B (wSol E₀ r) - b r)‖
        ≤ ∫ r in (0 : ℝ)..s, ‖clampedInv ε B (wSol E₀ r) - b r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ r in (0 : ℝ)..s, (B + |b r|) := by
          refine intervalIntegral.integral_mono_on hs.1 (hcl_int.sub hb_s).norm
            (intervalIntegrable_const.add hb_abs_s) fun r _ ↦ ?_
          rw [Real.norm_eq_abs]
          have h1 : 1 ≤ clampedInv ε B (wSol E₀ r) := one_le_clampedInv_of_pos ε B hB1 _
          have h2 : clampedInv ε B (wSol E₀ r) ≤ B := clampedInv_le _ _ _
          exact (abs_sub _ _).trans (add_le_add (abs_le.2 ⟨by linarith, h2⟩) le_rfl)
      _ = (∫ _ in (0 : ℝ)..s, B) + ∫ r in (0 : ℝ)..s, |b r| :=
          intervalIntegral.integral_add intervalIntegrable_const hb_abs_s
      _ ≤ B + Ib := by
          have hB_int : (∫ _ in (0 : ℝ)..s, B) ≤ B := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            nlinarith [hs.2, hB1]
          have hb_le : (∫ r in (0 : ℝ)..s, |b r|) ≤ Ib := by
            rw [intervalIntegral.integral_of_le hs.1]
            have hb_ioc : IntegrableOn (fun r ↦ |b r|) (Ioc (0 : ℝ) 1) volume := by
              rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
            exact (setIntegral_mono_set hb_ioc (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))).trans_eq
              integral_Ioc_eq_integral_Ioo
          linarith
  set E_neg : ℝ := wR - wL - C_drift - 1
  set E_pos : ℝ := wR - wL + C_drift + 1
  have h_w1_neg : wSol E_neg 1 ≤ wR := by
    have hw1 := (hSol E_neg).2.2.1 1 ⟨zero_le_one, le_rfl⟩
    have hf_cont : Continuous (fun s ↦ ESol E_neg s - 1 / (τ * clampedInv ε B (wSol E_neg s))) :=
      (hSol E_neg).2.1.sub <| continuous_const.div
        (continuous_const.mul ((continuous_clampedInv ε B).comp (hSol E_neg).1))
        fun s ↦ by have := one_le_clampedInv_of_pos ε B hB1 (wSol E_neg s); positivity
    have hint_ub : (∫ s in (0 : ℝ)..1,
        (ESol E_neg s - 1 / (τ * clampedInv ε B (wSol E_neg s)))) ≤ E_neg + C_drift := by
      calc (∫ s in (0 : ℝ)..1, (ESol E_neg s - 1 / (τ * clampedInv ε B (wSol E_neg s))))
          ≤ ∫ _ in (0 : ℝ)..1, (E_neg + C_drift) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const fun s hs ↦ ?_
            have hEd := (abs_le.mp (hE_diff_bound E_neg s hs)).2
            have hcl1 : 1 ≤ clampedInv ε B (wSol E_neg s) := one_le_clampedInv_of_pos ε B hB1 _
            have hpos : 0 ≤ 1 / (τ * clampedInv ε B (wSol E_neg s)) := by positivity
            have hτinv : 0 ≤ 1 / τ := by positivity
            dsimp [C_drift]
            linarith
        _ = E_neg + C_drift := by simp
    dsimp [E_neg] at hw1 hint_ub ⊢
    linarith
  have h_w1_pos : wR ≤ wSol E_pos 1 := by
    have hw1 := (hSol E_pos).2.2.1 1 ⟨zero_le_one, le_rfl⟩
    have hf_cont : Continuous (fun s ↦ ESol E_pos s - 1 / (τ * clampedInv ε B (wSol E_pos s))) :=
      (hSol E_pos).2.1.sub <| continuous_const.div
        (continuous_const.mul ((continuous_clampedInv ε B).comp (hSol E_pos).1))
        fun s ↦ by have := one_le_clampedInv_of_pos ε B hB1 (wSol E_pos s); positivity
    have hint_lb : E_pos - C_drift ≤ (∫ s in (0 : ℝ)..1,
        (ESol E_pos s - 1 / (τ * clampedInv ε B (wSol E_pos s)))) := by
      calc E_pos - C_drift
          = ∫ _ in (0 : ℝ)..1, (E_pos - C_drift) := by simp
        _ ≤ ∫ s in (0 : ℝ)..1, (ESol E_pos s - 1 / (τ * clampedInv ε B (wSol E_pos s))) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              intervalIntegrable_const (hf_cont.intervalIntegrable 0 1) fun s hs ↦ ?_
            have hEd := (abs_le.mp (hE_diff_bound E_pos s hs)).1
            have hcl1 : 1 ≤ clampedInv ε B (wSol E_pos s) := one_le_clampedInv_of_pos ε B hB1 _
            have hinv_le : 1 / (τ * clampedInv ε B (wSol E_pos s)) ≤ 1 / τ :=
              div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
            dsimp [C_drift]
            linarith
    dsimp [E_pos] at hw1 hint_lb ⊢
    linarith
  have hE_le : E_neg ≤ E_pos := by dsimp [E_neg, E_pos]; linarith
  obtain ⟨E₀, _, hE₀_hit⟩ := intermediate_value_Icc hE_le hw1_cont.continuousOn
    ⟨h_w1_neg, h_w1_pos⟩
  obtain ⟨hw_cont, hE_cont, hw_int, hE_int⟩ := hSol E₀
  set w := wSol E₀
  set E := ESol E₀
  have hw0 : w 0 = wL := by
    rw [hw_int 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, add_zero]
  have hw1 : w 1 = wR := hE₀_hit
  have hE0_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      E x = E 0 + ∫ s in (0 : ℝ)..x, (clampedInv ε B (w s) - b s) := by
    have h0 := hE_int 0 ⟨le_rfl, zero_le_one⟩
    rw [intervalIntegral.integral_same, add_zero] at h0
    intro x hx
    rw [h0, hE_int x hx]
  let g : ℝ → ℝ := fun s ↦ E s - 1 / (τ * clampedInv ε B (w s))
  have hg_cont : Continuous g :=
    hE_cont.sub <| continuous_const.div
      (continuous_const.mul ((continuous_clampedInv ε B).comp hw_cont))
      fun s ↦ by have := one_le_clampedInv_of_pos ε B hB1 (w s); positivity
  have hw_deriv_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (g x) x := fun x hx ↦ by
    have hprim : HasDerivAt (fun t ↦ wL + ∫ s in (0 : ℝ)..t, g s) (g x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hg_cont.continuousAt).const_add wL
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hw_int t (Ioo_subset_Icc_self ht)
  have hint_all_f2 : IntervalIntegrable (fun s ↦ clampedInv ε B (w s) - b s) volume 0 1 :=
    (((continuous_clampedInv ε B).comp hw_cont).intervalIntegrable 0 1).sub
      (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
  have hw_bounds : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 + ε ≤ w x ∧ w x ≤ potentialF B := by
    have hlo_all : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 + ε ≤ w x := by
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hw_cont.continuousOn
      by_contra! hlt_ex
      rcases hlt_ex with ⟨x_bad, hx_bad, hbad⟩
      have hx₀_lt : w x₀ < 1 / 2 + ε := (hx₀_min hx_bad).trans_lt hbad
      have hx₀_ne0 : x₀ ≠ 0 := by intro h; rw [h, hw0] at hx₀_lt; linarith
      have hx₀_ne1 : x₀ ≠ 1 := by intro h; rw [h, hw1] at hx₀_lt; linarith
      have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hx₀_ne0), lt_of_le_of_ne hx₀_mem.2 hx₀_ne1⟩
      have hgx₀ : g x₀ = 0 := by
        have hloc : IsLocalMin w x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
        rw [← (hw_deriv_Ioo x₀ hx₀_Ioo).deriv]
        exact hloc.deriv_eq_zero
      let S_hi : Set ℝ := {x ∈ Icc x₀ 1 | 1 / 2 + ε ≤ w x}
      have hS_ne : S_hi.Nonempty := ⟨1, ⟨hx₀_mem.2, le_rfl⟩, by rwa [hw1]⟩
      have hS_bdd : BddBelow S_hi := ⟨x₀, fun x hx ↦ hx.1.1⟩
      have hS_closed : IsClosed S_hi :=
        isClosed_Icc.inter (isClosed_le continuous_const hw_cont)
      set c := sInf S_hi
      have hc_mem : c ∈ S_hi := hS_closed.csInf_mem hS_ne hS_bdd
      have hx₀_le_c : x₀ ≤ c := hc_mem.1.1
      have hc_le_1 : c ≤ 1 := hc_mem.1.2
      have hx₀_lt_c : x₀ < c := lt_of_le_of_ne hx₀_le_c fun h ↦ by
        rw [← h] at hc_mem; linarith [hc_mem.2]
      have hw_lt_on : ∀ s ∈ Ico x₀ c, w s < 1 / 2 + ε := fun s hs ↦ by
        by_contra hge
        exact not_lt_of_ge
          (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hc_le_1⟩, not_lt.mp hge⟩) hs.2
      have hcl_const : ∀ s ∈ Icc x₀ c, clampedInv ε B (w s) = potentialInv (1 / 2 + ε) := by
        have hεB : 1 / 2 + ε ≤ potentialF B := hwL_lo.trans hwL_hi
        intro s hs
        rcases eq_or_lt_of_le hs.2 with heq | hlt
        · have hwc_le : w s ≤ 1 / 2 + ε := by
            by_contra hgt
            have hnhds := hw_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (not_le.mp hgt))
            rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
            set z' := max x₀ (s - δ / 2)
            have hz'_lt : z' < s := max_lt (heq ▸ hx₀_lt_c) (by linarith)
            have hz'_ball : z' ∈ Metric.ball s δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
              have : s - δ / 2 ≤ z' := le_max_right _ _
              linarith
            have : 1 / 2 + ε < w z' := hball hz'_ball
            linarith [hw_lt_on z' ⟨le_max_left _ _, heq ▸ hz'_lt⟩]
          rw [le_antisymm hwc_le (heq ▸ hc_mem.2), clampedInv_eq_potentialInv hB1 le_rfl hεB]
        · rw [clampedInv_apply, max_eq_right (hw_lt_on s ⟨hs.1, hlt⟩).le,
            min_eq_left ((potentialInv_le_iff hB1).2 hεB)]
      have hp_le_bMin : potentialInv (1 / 2 + ε) ≤ dopingLower b :=
        (potentialInv_le_iff hbMin.le).2 hεMin
      have hg_nonpos : ∀ x ∈ Icc x₀ c, g x ≤ 0 := fun x hx ↦ by
        have hxIcc01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx₀_mem.1.trans hx.1, hx.2.trans hc_le_1⟩
        have hgx_diff : g x - g x₀ = E x - E x₀ := by
          dsimp [g]
          rw [hcl_const x hx, hcl_const x₀ ⟨le_rfl, hx₀_lt_c.le⟩]
          ring
        have hE_sub : E x - E x₀ = ∫ s in x₀..x, (clampedInv ε B (w s) - b s) := by
          have hEx := hE_int x hxIcc01
          have hEx0 := hE_int x₀ hx₀_mem
          have hsplit := intervalIntegral.integral_interval_sub_left
            (hint_all_f2.mono_set (uIcc_zero_subset_uIcc hxIcc01))
            (hint_all_f2.mono_set (uIcc_zero_subset_uIcc hx₀_mem))
          linarith
        have hint_nonpos : ∫ s in x₀..x, (clampedInv ε B (w s) - b s) ≤ 0 := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
          · simp
          · rw [intervalIntegral.integral_of_le hx.1]
            have hioo : ∫ s in Ioc x₀ x, (clampedInv ε B (w s) - b s) =
                ∫ s in Ioo x₀ x, (clampedInv ε B (w s) - b s) := integral_Ioc_eq_integral_Ioo
            rw [hioo]
            refine integral_nonpos_of_ae ?_
            have hsub_ioo : Ioo x₀ x ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
              ⟨lt_of_le_of_lt hx₀_mem.1 hs.1, lt_of_lt_of_le hs.2 hxIcc01.2⟩
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioo (ae_dopingLower_le hb),
              ae_restrict_mem measurableSet_Ioo] with s hbs hsIoo
            rw [hcl_const s ⟨hsIoo.1.le, hsIoo.2.le.trans hx.2⟩]
            dsimp only [Pi.zero_apply]
            linarith
        linarith
      have hwc_le_wx0 : w c ≤ w x₀ := by
        have hw_c := hw_int c ⟨hx₀_mem.1.trans hx₀_lt_c.le, hc_le_1⟩
        have hw_x0 := hw_int x₀ hx₀_mem
        have hsplit := intervalIntegral.integral_interval_sub_left
          (hg_cont.intervalIntegrable (μ := volume) 0 c)
          (hg_cont.intervalIntegrable (μ := volume) 0 x₀)
        have hint_le : ∫ s in x₀..c, g s ≤ 0 := by
          calc ∫ s in x₀..c, g s
              ≤ ∫ _ in x₀..c, (0 : ℝ) := intervalIntegral.integral_mono_on hx₀_lt_c.le
                (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦ hg_nonpos s hs
            _ = 0 := intervalIntegral.integral_zero
        linarith
      linarith [hc_mem.2]
    have hhi_all : ∀ x ∈ Icc (0 : ℝ) 1, w x ≤ potentialF B := by
      obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hw_cont.continuousOn
      by_contra! hgt_ex
      rcases hgt_ex with ⟨x_bad, hx_bad, hbad⟩
      have hx₁_gt : potentialF B < w x₁ := hbad.trans_le (hx₁_max hx_bad)
      have hx₁_ne0 : x₁ ≠ 0 := by intro h; rw [h, hw0] at hx₁_gt; linarith
      have hx₁_ne1 : x₁ ≠ 1 := by intro h; rw [h, hw1] at hx₁_gt; linarith
      have hx₁_Ioo : x₁ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx₁_mem.1 (Ne.symm hx₁_ne0), lt_of_le_of_ne hx₁_mem.2 hx₁_ne1⟩
      have hgx₁ : g x₁ = 0 := by
        have hloc : IsLocalMax w x₁ := hx₁_max.isLocalMax (Icc_mem_nhds hx₁_Ioo.1 hx₁_Ioo.2)
        rw [← (hw_deriv_Ioo x₁ hx₁_Ioo).deriv]
        exact hloc.deriv_eq_zero
      let S_lo : Set ℝ := {x ∈ Icc 0 x₁ | w x ≤ potentialF B}
      have hS_ne : S_lo.Nonempty := ⟨0, ⟨le_rfl, hx₁_mem.1⟩, by rwa [hw0]⟩
      have hS_bdd : BddAbove S_lo := ⟨x₁, fun x hx ↦ hx.1.2⟩
      have hS_closed : IsClosed S_lo :=
        isClosed_Icc.inter (isClosed_le hw_cont continuous_const)
      set a := sSup S_lo
      have ha_mem : a ∈ S_lo := hS_closed.csSup_mem hS_ne hS_bdd
      have h0_le_a : 0 ≤ a := ha_mem.1.1
      have ha_le_x₁ : a ≤ x₁ := ha_mem.1.2
      have ha_lt_x₁ : a < x₁ := lt_of_le_of_ne ha_le_x₁ fun h ↦ by
        rw [h] at ha_mem; linarith [ha_mem.2]
      have hw_gt_on : ∀ s ∈ Ioc a x₁, potentialF B < w s := fun s hs ↦ by
        by_contra hle
        exact not_lt_of_ge
          (le_csSup hS_bdd ⟨⟨h0_le_a.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩) hs.1
      have hcl_const : ∀ s ∈ Icc a x₁, clampedInv ε B (w s) = B := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with heq | hgt
        · have hwa_ge : potentialF B ≤ w s := by
            by_contra hlt
            have hnhds := hw_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (not_le.mp hlt))
            rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
            set z' := min x₁ (s + δ / 2)
            have hs_lt : s < z' := lt_min (heq ▸ ha_lt_x₁) (by linarith)
            have hz'_ball : z' ∈ Metric.ball s δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
              have : z' ≤ s + δ / 2 := min_le_right _ _
              linarith
            have : w z' < potentialF B := hball hz'_ball
            linarith [hw_gt_on z' ⟨heq ▸ hs_lt, min_le_left _ _⟩]
          rw [le_antisymm (heq ▸ ha_mem.2) hwa_ge,
            clampedInv_eq_potentialInv hB1 (hwL_lo.trans hwL_hi) le_rfl,
            potentialInv_potentialF hB1]
        · rw [clampedInv_apply]
          have hge : potentialF B ≤ max (w s) (1 / 2 + ε) :=
            (hw_gt_on s ⟨hgt, hs.2⟩).le.trans (le_max_left _ _)
          exact min_eq_right ((le_potentialInv_iff (half_le_potentialF hB1 |>.trans hge) hB1).2 hge)
      have hg_nonpos : ∀ x ∈ Icc a x₁, g x ≤ 0 := fun x hx ↦ by
        have hxIcc01 : x ∈ Icc (0 : ℝ) 1 := ⟨h0_le_a.trans hx.1, hx.2.trans hx₁_mem.2⟩
        have hgx_diff : g x₁ - g x = E x₁ - E x := by
          dsimp [g]
          rw [hcl_const x₁ ⟨ha_lt_x₁.le, le_rfl⟩, hcl_const x hx]
          ring
        have hE_sub : E x₁ - E x = ∫ s in x..x₁, (clampedInv ε B (w s) - b s) := by
          have hEx1 := hE_int x₁ hx₁_mem
          have hEx := hE_int x hxIcc01
          have hsplit := intervalIntegral.integral_interval_sub_left
            (hint_all_f2.mono_set (uIcc_zero_subset_uIcc hx₁_mem))
            (hint_all_f2.mono_set (uIcc_zero_subset_uIcc hxIcc01))
          linarith
        have hint_nonneg : 0 ≤ ∫ s in x..x₁, (clampedInv ε B (w s) - b s) := by
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · simp
          · rw [intervalIntegral.integral_of_le hx.2]
            have hioo : ∫ s in Ioc x x₁, (clampedInv ε B (w s) - b s) =
                ∫ s in Ioo x x₁, (clampedInv ε B (w s) - b s) := integral_Ioc_eq_integral_Ioo
            rw [hioo]
            refine integral_nonneg_of_ae ?_
            have hsub_ioo : Ioo x x₁ ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
              ⟨lt_of_le_of_lt hxIcc01.1 hs.1, lt_of_lt_of_le hs.2 hx₁_mem.2⟩
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioo (ae_le_dopingUpper hb),
              ae_restrict_mem measurableSet_Ioo] with s hbs hsIoo
            rw [hcl_const s ⟨hx.1.trans hsIoo.1.le, hsIoo.2.le⟩]
            dsimp only [Pi.zero_apply]
            linarith
        linarith
      have hwx1_le_wa : w x₁ ≤ w a := by
        have hw_x1 := hw_int x₁ hx₁_mem
        have hw_a := hw_int a ⟨h0_le_a, ha_lt_x₁.le.trans hx₁_mem.2⟩
        have hsplit := intervalIntegral.integral_interval_sub_left
          (hg_cont.intervalIntegrable (μ := volume) 0 x₁)
          (hg_cont.intervalIntegrable (μ := volume) 0 a)
        have hint_le : ∫ s in a..x₁, g s ≤ 0 := by
          calc ∫ s in a..x₁, g s
              ≤ ∫ _ in a..x₁, (0 : ℝ) := intervalIntegral.integral_mono_on ha_lt_x₁.le
                (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦ hg_nonpos s hs
            _ = 0 := intervalIntegral.integral_zero
        linarith
      linarith [ha_mem.2]
    exact fun x hx ↦ ⟨hlo_all x hx, hhi_all x hx⟩
  refine ⟨w, E, hw_cont, hE_cont, hw0, hw1, hw_bounds, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hw_int x hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
    obtain ⟨hlo, hhi⟩ := hw_bounds s hsIcc
    rw [clampedInv_eq_potentialInv hB1 hlo hhi]
  · rw [hE0_eq x hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
    obtain ⟨hlo, hhi⟩ := hw_bounds s hsIcc
    rw [clampedInv_eq_potentialInv hB1 hlo hhi]

/-! ### 3. Arzelà–Ascoli Passage to the Limit and Interior Subsonic Existence -/

private theorem exists_w_bound_and_equicontinuous {τ ε B wL wR : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbMin : 1 < dopingLower b) (hBub : dopingUpper b ≤ B)
    (hεMin : 1 / 2 + ε ≤ potentialF (dopingLower b))
    (hwL_lo : 1 / 2 + ε ≤ wL) (hwR_lo : 1 / 2 + ε ≤ wR)
    (hwL_hi : wL ≤ potentialF B) (hwR_hi : wR ≤ potentialF B) :
    ∃ (w E : ℝ → ℝ),
      Continuous w ∧
      Continuous E ∧
      w 0 = wL ∧
      w 1 = wR ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 + ε ≤ w x ∧ w x ≤ potentialF B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        w x = wL + ∫ s in (0 : ℝ)..x, (E s - 1 / (τ * potentialInv (w s)))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        E x = E 0 + ∫ s in (0 : ℝ)..x, (potentialInv (w s) - b s)) ∧
      (|E 0| ≤ |wR - wL| + 2 * B + (∫ s in Ioo (0 : ℝ) 1, |b s|) + 1 / τ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        |E x| ≤ |wR - wL| + 3 * B + 2 * (∫ s in Ioo (0 : ℝ) 1, |b s|) + 1 / τ) := by
  obtain ⟨w, E, hw_cont, hE_cont, hw0, hw1, hw_bd, hw_int, hE_int⟩ :=
    exists_unclamped_bvp_solution hτ hε hb hbMin hBub hεMin hwL_lo hwR_lo hwL_hi hwR_hi
  have hB1 : 1 ≤ B := (hbMin.trans_le (dopingLower_le_dopingUpper hb)).le.trans hBub
  set Ib : ℝ := ∫ s in Ioo (0 : ℝ) 1, |b s|
  have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ ↦ abs_nonneg _
  have hb_norm_int : IntegrableOn (fun s ↦ |b s|) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_of_memLp_top_Ioo hb).norm
  have hE_diff : ∀ x ∈ Icc (0 : ℝ) 1, |E x - E 0| ≤ B + Ib := fun x hx ↦ by
    have hEx := hE_int x hx
    have hsub : E x - E 0 = ∫ s in (0 : ℝ)..x, (potentialInv (w s) - b s) := by linarith
    rw [hsub, ← Real.norm_eq_abs]
    have hp_cont : Continuous (fun s ↦ potentialInv (w s)) := continuous_potentialInv.comp hw_cont
    have hb_s : IntervalIntegrable b volume 0 x :=
      intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ hx
    have hb_abs_s : IntervalIntegrable (fun s ↦ |b s|) volume 0 x :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hb_norm_int).mono_set
        (uIcc_zero_subset_uIcc hx)
    calc ‖∫ s in (0 : ℝ)..x, (potentialInv (w s) - b s)‖
        ≤ ∫ s in (0 : ℝ)..x, ‖potentialInv (w s) - b s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ s in (0 : ℝ)..x, (B + |b s|) := by
          refine intervalIntegral.integral_mono_on hx.1
            ((hp_cont.intervalIntegrable 0 x).sub hb_s).norm
            (intervalIntegrable_const.add hb_abs_s) fun s hs ↦ ?_
          rw [Real.norm_eq_abs]
          have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
          have hp_lo : 1 ≤ potentialInv (w s) := one_le_potentialInv _
          have hp_hi : potentialInv (w s) ≤ B := (potentialInv_le_iff hB1).2 (hw_bd s hsIcc).2
          exact (abs_sub _ _).trans (add_le_add (abs_le.2 ⟨by linarith, hp_hi⟩) le_rfl)
      _ = (∫ _ in (0 : ℝ)..x, B) + ∫ s in (0 : ℝ)..x, |b s| :=
          intervalIntegral.integral_add intervalIntegrable_const hb_abs_s
      _ ≤ B + Ib := by
          have hB_int : (∫ _ in (0 : ℝ)..x, B) ≤ B := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            nlinarith [hx.2, hB1]
          have hb_le : (∫ s in (0 : ℝ)..x, |b s|) ≤ Ib := by
            rw [intervalIntegral.integral_of_le hx.1]
            have hb_ioc : IntegrableOn (fun s ↦ |b s|) (Ioc (0 : ℝ) 1) volume := by
              rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
            exact (setIntegral_mono_set hb_ioc (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))).trans_eq
              integral_Ioc_eq_integral_Ioo
          linarith
  have hE0_bd : |E 0| ≤ |wR - wL| + 2 * B + Ib + 1 / τ := by
    have hw1_eq := hw_int 1 ⟨zero_le_one, le_rfl⟩
    rw [hw1] at hw1_eq
    have hsplit : wR - wL - E 0 =
        ∫ s in (0 : ℝ)..1, ((E s - E 0) - 1 / (τ * potentialInv (w s))) := by
      have hg_cont : Continuous (fun s ↦ E s - 1 / (τ * potentialInv (w s))) :=
        hE_cont.sub <| continuous_const.div
          (continuous_const.mul (continuous_potentialInv.comp hw_cont))
          fun s ↦ by have := one_le_potentialInv (w s); positivity
      have h1 : (∫ s in (0 : ℝ)..1, ((E s - E 0) - 1 / (τ * potentialInv (w s)))) =
          (∫ s in (0 : ℝ)..1, (E s - 1 / (τ * potentialInv (w s)))) -
            ∫ _ in (0 : ℝ)..1, E 0 := by
        rw [← intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1)
          intervalIntegrable_const]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h1, hw1_eq]
      simp [intervalIntegral.integral_const]
    have hdiff_cont : Continuous (fun s ↦ (E s - E 0) - 1 / (τ * potentialInv (w s))) :=
      (hE_cont.sub continuous_const).sub <| continuous_const.div
        (continuous_const.mul (continuous_potentialInv.comp hw_cont))
        fun s ↦ by have := one_le_potentialInv (w s); positivity
    have hnorm_le : |wR - wL - E 0| ≤ B + Ib + 1 / τ := by
      rw [hsplit, ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..1, ((E s - E 0) - 1 / (τ * potentialInv (w s)))‖
          ≤ ∫ s in (0 : ℝ)..1, ‖(E s - E 0) - 1 / (τ * potentialInv (w s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (B + Ib + 1 / τ) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hdiff_cont.norm.intervalIntegrable 0 1) intervalIntegrable_const fun s hs ↦ ?_
            rw [Real.norm_eq_abs]
            have h1 : |E s - E 0| ≤ B + Ib := hE_diff s hs
            have hp1 : 1 ≤ potentialInv (w s) := one_le_potentialInv (w s)
            have hinv_pos : 0 ≤ 1 / (τ * potentialInv (w s)) := by positivity
            have hinv_le : 1 / (τ * potentialInv (w s)) ≤ 1 / τ :=
              div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
            have h2 : |1 / (τ * potentialInv (w s))| ≤ 1 / τ := abs_le.2 ⟨by linarith, hinv_le⟩
            exact (abs_sub _ _).trans (by linarith)
        _ = B + Ib + 1 / τ := by simp
    have hE0_tri : |E 0| ≤ |wR - wL| + |wR - wL - E 0| := by
      calc |E 0| = |(wR - wL) - (wR - wL - E 0)| := by ring_nf
        _ ≤ |wR - wL| + |wR - wL - E 0| := abs_sub _ _
    linarith [hB1]
  refine ⟨w, E, hw_cont, hE_cont, hw0, hw1, hw_bd, hw_int, hE_int, hE0_bd, fun x hx ↦ ?_⟩
  calc |E x| = |(E x - E 0) + E 0| := by ring_nf
    _ ≤ |E x - E 0| + |E 0| := abs_add_le _ _
    _ ≤ (B + Ib) + (|wR - wL| + 2 * B + Ib + 1 / τ) := add_le_add (hE_diff x hx) hE0_bd
    _ = |wR - wL| + 3 * B + 2 * Ib + 1 / τ := by ring

/-- Arzelà–Ascoli uniform limit `(wLim, ELim)` on `[0, 1]` as `ε → 0⁺` for sonic boundary
values `wLim 0 = wLim 1 = 1 / 2`. -/
theorem exists_subsonic_arzela_limit {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbMin : 1 < dopingLower b) :
    ∃ (wLim ELim : ℝ → ℝ) (B : ℝ),
      1 ≤ B ∧
      Continuous wLim ∧
      Continuous ELim ∧
      wLim 0 = 1 / 2 ∧
      wLim 1 = 1 / 2 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ wLim x ∧ wLim x ≤ potentialF B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        wLim x = 1 / 2 + ∫ s in (0 : ℝ)..x, (ELim s - 1 / (τ * potentialInv (wLim s)))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ELim x = ELim 0 + ∫ s in (0 : ℝ)..x, (potentialInv (wLim s) - b s)) := by
  set B : ℝ := dopingUpper b + 1
  have hbLu : dopingLower b ≤ dopingUpper b := dopingLower_le_dopingUpper hb
  have hBub : dopingUpper b ≤ B := by dsimp [B]; linarith
  have hB1 : 1 ≤ B := by linarith
  set ε₀ : ℝ := (potentialF (dopingLower b) - 1 / 2) / 2
  have hF_gt : 1 / 2 < potentialF (dopingLower b) :=
    (half_lt_potentialF_iff hbMin.le).2 hbMin
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε_seq_pos : ∀ n : ℕ, 0 < ε₀ / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hε_seq_min : ∀ n : ℕ, 1 / 2 + ε₀ / ((n : ℝ) + 1) ≤ potentialF (dopingLower b) := fun n ↦ by
    have h1 : ε₀ / ((n : ℝ) + 1) ≤ ε₀ :=
      div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [ε₀] at h1 ⊢
    linarith
  have hex : ∀ n : ℕ, ∃ (w E : ℝ → ℝ),
      Continuous w ∧
      Continuous E ∧
      w 0 = 1 / 2 + ε₀ / ((n : ℝ) + 1) ∧
      w 1 = 1 / 2 + ε₀ / ((n : ℝ) + 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 + ε₀ / ((n : ℝ) + 1) ≤ w x ∧ w x ≤ potentialF B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        w x = w 0 + ∫ s in (0 : ℝ)..x, (E s - 1 / (τ * potentialInv (w s)))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        E x = E 0 + ∫ s in (0 : ℝ)..x, (potentialInv (w s) - b s)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        |E x| ≤ 3 * B + 2 * (∫ s in Ioo (0 : ℝ) 1, |b s|) + 1 / τ) := by
    intro n
    have hεn : 0 < ε₀ / ((n : ℝ) + 1) := hε_seq_pos n
    have hFB := (hε_seq_min n).trans
      (strictMonoOn_potentialF.monotoneOn hbMin.le hB1 (by linarith))
    obtain ⟨w, E, hw_c, hE_c, hw0, hw1, hw_bd, hw_i, hE_i, _, hE_bd⟩ :=
      exists_w_bound_and_equicontinuous hτ hεn hb hbMin hBub (hε_seq_min n) le_rfl le_rfl
        hFB hFB
    refine ⟨w, E, hw_c, hE_c, hw0, hw1, hw_bd, fun x hx ↦ ?_, hE_i, fun x hx ↦ ?_⟩
    · rw [hw0]
      exact hw_i x hx
    · have h01 : |1 / 2 + ε₀ / ((n : ℝ) + 1) - (1 / 2 + ε₀ / ((n : ℝ) + 1))| = 0 := by simp
      have hbd' := hE_bd x hx
      rw [h01, zero_add] at hbd'
      exact hbd'
  choose wSeq ESeq hSeq using hex
  set Ib : ℝ := ∫ s in Ioo (0 : ℝ) 1, |b s|
  have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ ↦ abs_nonneg _
  set M_E : ℝ := 3 * B + 2 * Ib + 1 / τ
  set C_w : ℝ := M_E + 1 / τ
  have hME_nn : 0 ≤ M_E := by dsimp [M_E]; positivity
  have hCw_nn : 0 ≤ C_w := by dsimp [C_w]; positivity
  have hEbdd : ∃ C_b : ℝ, 0 ≤ C_b ∧
      ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |b s| ≤ C_b := by
    refine ⟨lpNorm b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)), lpNorm_nonneg, ?_⟩
    filter_upwards [ae_le_lpNorm_exponent_top hb] with s hs
    rwa [← Real.norm_eq_abs]
  obtain ⟨C_b, hCb_nn, hCb_ae⟩ := hEbdd
  set C_E_lip : ℝ := B + C_b
  have hCE_nn : 0 ≤ C_E_lip := by positivity
  let wMap : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ wSeq n x.1, (hSeq n).1.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  let EMap : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ ESeq n x.1,
      (hSeq n).2.1.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have hwMap_lip : ∀ n (x y : Icc (0 : ℝ) 1), dist (wMap n x) (wMap n y) ≤ C_w * dist x y := by
    intro n x y
    have hg_cont : Continuous (fun s ↦ ESeq n s - 1 / (τ * potentialInv (wSeq n s))) :=
      (hSeq n).2.1.sub <| continuous_const.div
        (continuous_const.mul (continuous_potentialInv.comp (hSeq n).1))
        fun s ↦ by have := one_le_potentialInv (wSeq n s); positivity
    have hsub : wSeq n x.1 - wSeq n y.1 =
        ∫ s in y.1..x.1, (ESeq n s - 1 / (τ * potentialInv (wSeq n s))) := by
      have hx := (hSeq n).2.2.2.2.2.1 x.1 x.2
      have hy := (hSeq n).2.2.2.2.2.1 y.1 y.2
      have hsplit := intervalIntegral.integral_interval_sub_left
        (hg_cont.intervalIntegrable (μ := volume) 0 x.1)
        (hg_cont.intervalIntegrable (μ := volume) 0 y.1)
      linarith
    have hbd_g : ∀ s ∈ Icc (0 : ℝ) 1, |ESeq n s - 1 / (τ * potentialInv (wSeq n s))| ≤ C_w :=
      fun s hs ↦ by
        have hEs := (hSeq n).2.2.2.2.2.2.2 s hs
        have hp1 : 1 ≤ potentialInv (wSeq n s) := one_le_potentialInv (wSeq n s)
        have hinv_pos : 0 ≤ 1 / (τ * potentialInv (wSeq n s)) := by positivity
        have hinv_le : 1 / (τ * potentialInv (wSeq n s)) ≤ 1 / τ :=
          div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
        have h2 : |1 / (τ * potentialInv (wSeq n s))| ≤ 1 / τ := abs_le.2 ⟨by linarith, hinv_le⟩
        calc |ESeq n s - 1 / (τ * potentialInv (wSeq n s))|
            ≤ |ESeq n s| + |1 / (τ * potentialInv (wSeq n s))| := abs_sub _ _
          _ ≤ M_E + 1 / τ := add_le_add hEs h2
          _ = C_w := rfl
    change dist (wSeq n x.1) (wSeq n y.1) ≤ C_w * dist x y
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hsub, ← Real.norm_eq_abs]
    rcases le_total y.1 x.1 with hyx | hxy
    · calc ‖∫ s in y.1..x.1, (ESeq n s - 1 / (τ * potentialInv (wSeq n s)))‖
          ≤ ∫ s in y.1..x.1, ‖ESeq n s - 1 / (τ * potentialInv (wSeq n s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hyx
        _ ≤ ∫ _ in y.1..x.1, C_w :=
            intervalIntegral.integral_mono_on hyx (hg_cont.norm.intervalIntegrable y.1 x.1)
              intervalIntegrable_const fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact hbd_g s ⟨y.2.1.trans hs.1, hs.2.trans x.2.2⟩
        _ = C_w * (x.1 - y.1) := by simp [mul_comm]
        _ = C_w * |x.1 - y.1| := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ s in x.1..y.1, (ESeq n s - 1 / (τ * potentialInv (wSeq n s)))‖
          ≤ ∫ s in x.1..y.1, ‖ESeq n s - 1 / (τ * potentialInv (wSeq n s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hxy
        _ ≤ ∫ _ in x.1..y.1, C_w :=
            intervalIntegral.integral_mono_on hxy (hg_cont.norm.intervalIntegrable x.1 y.1)
              intervalIntegrable_const fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact hbd_g s ⟨x.2.1.trans hs.1, hs.2.trans y.2.2⟩
        _ = C_w * (y.1 - x.1) := by simp [mul_comm]
        _ = C_w * |x.1 - y.1| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hEMap_lip : ∀ n (x y : Icc (0 : ℝ) 1), dist (EMap n x) (EMap n y) ≤ C_E_lip * dist x y := by
    intro n x y
    have hf2_int : IntervalIntegrable (fun s ↦ potentialInv (wSeq n s) - b s) volume 0 1 :=
      ((continuous_potentialInv.comp (hSeq n).1).intervalIntegrable 0 1).sub
        (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    have hsub : ESeq n x.1 - ESeq n y.1 =
        ∫ s in y.1..x.1, (potentialInv (wSeq n s) - b s) := by
      have hx := (hSeq n).2.2.2.2.2.2.1 x.1 x.2
      have hy := (hSeq n).2.2.2.2.2.2.1 y.1 y.2
      have hsplit := intervalIntegral.integral_interval_sub_left
        (hf2_int.mono_set (uIcc_zero_subset_uIcc x.2))
        (hf2_int.mono_set (uIcc_zero_subset_uIcc y.2))
      linarith
    have hae_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖potentialInv (wSeq n s) - b s‖ ≤ C_E_lip := by
      filter_upwards [hCb_ae, ae_restrict_mem measurableSet_Ioo] with s hsb hsIoo
      rw [Real.norm_eq_abs]
      have hp1 : 1 ≤ potentialInv (wSeq n s) := one_le_potentialInv (wSeq n s)
      have hpB : potentialInv (wSeq n s) ≤ B :=
        (potentialInv_le_iff hB1).2 ((hSeq n).2.2.2.2.1 s (Ioo_subset_Icc_self hsIoo)).2
      exact (abs_sub _ _).trans (add_le_add (abs_le.2 ⟨by linarith, hpB⟩) hsb)
    change dist (ESeq n x.1) (ESeq n y.1) ≤ C_E_lip * dist x y
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hsub, ← Real.norm_eq_abs]
    rcases le_total y.1 x.1 with hyx | hxy
    · have hsub_ioo : Ioo y.1 x.1 ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
        ⟨lt_of_le_of_lt y.2.1 hs.1, lt_of_lt_of_le hs.2 x.2.2⟩
      have hint_norm : ‖∫ s in y.1..x.1, (potentialInv (wSeq n s) - b s)‖ ≤
          ∫ s in y.1..x.1, ‖potentialInv (wSeq n s) - b s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hyx
      have hint_ioo : ∫ s in y.1..x.1, ‖potentialInv (wSeq n s) - b s‖ =
          ∫ s in Ioo y.1 x.1, ‖potentialInv (wSeq n s) - b s‖ := by
        rw [intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo]
      have hint_mono : ∫ s in Ioo y.1 x.1, ‖potentialInv (wSeq n s) - b s‖ ≤
          ∫ _ in Ioo y.1 x.1, C_E_lip := by
        have hy_u : y.1 ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ y.2
        have hx_u : x.1 ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ x.2
        refine integral_mono_ae
          ((hf2_int.mono_set (uIcc_subset_uIcc hy_u hx_u)).norm.1.mono_set Ioo_subset_Ioc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        exact ae_restrict_of_ae_restrict_of_subset hsub_ioo hae_bd
      have hconst_ioo : ∫ _ in Ioo y.1 x.1, C_E_lip = C_E_lip * (x.1 - y.1) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hyx, smul_eq_mul, mul_comm]
      calc ‖∫ s in y.1..x.1, (potentialInv (wSeq n s) - b s)‖
          ≤ C_E_lip * (x.1 - y.1) := by linarith
        _ = C_E_lip * |x.1 - y.1| := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hsub_ioo : Ioo x.1 y.1 ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
        ⟨lt_of_le_of_lt x.2.1 hs.1, lt_of_lt_of_le hs.2 y.2.2⟩
      have hint_norm : ‖∫ s in x.1..y.1, (potentialInv (wSeq n s) - b s)‖ ≤
          ∫ s in x.1..y.1, ‖potentialInv (wSeq n s) - b s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hxy
      have hint_ioo : ∫ s in x.1..y.1, ‖potentialInv (wSeq n s) - b s‖ =
          ∫ s in Ioo x.1 y.1, ‖potentialInv (wSeq n s) - b s‖ := by
        rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
      have hint_mono : ∫ s in Ioo x.1 y.1, ‖potentialInv (wSeq n s) - b s‖ ≤
          ∫ _ in Ioo x.1 y.1, C_E_lip := by
        have hx_u : x.1 ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ x.2
        have hy_u : y.1 ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ y.2
        refine integral_mono_ae
          ((hf2_int.mono_set (uIcc_subset_uIcc hx_u hy_u)).norm.1.mono_set Ioo_subset_Ioc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        exact ae_restrict_of_ae_restrict_of_subset hsub_ioo hae_bd
      have hconst_ioo : ∫ _ in Ioo x.1 y.1, C_E_lip = C_E_lip * (y.1 - x.1) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hxy, smul_eq_mul, mul_comm]
      calc ‖∫ s in x.1..y.1, (potentialInv (wSeq n s) - b s)‖
          ≤ C_E_lip * (y.1 - x.1) := by linarith
        _ = C_E_lip * |x.1 - y.1| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  let pairMap : ℕ → C(Icc (0 : ℝ) 1, ℝ × ℝ) := fun n ↦
    ⟨fun x ↦ (wMap n x, EMap n x), (wMap n).continuous.prodMk (EMap n).continuous⟩
  let A : Set (Icc (0 : ℝ) 1 →ᵇ (ℝ × ℝ)) := range (BoundedContinuousFunction.mkOfCompact ∘ pairMap)
  let K_range : Set (ℝ × ℝ) := Icc (1 / 2) (potentialF B) ×ˢ Icc (-M_E) M_E
  have hK_compact : IsCompact K_range := isCompact_Icc.prod isCompact_Icc
  have hA_in : ∀ (f : Icc (0 : ℝ) 1 →ᵇ (ℝ × ℝ)) (x : Icc (0 : ℝ) 1), f ∈ A → f x ∈ K_range := by
    rintro _ x ⟨n, rfl⟩
    refine ⟨⟨?_, ?_⟩, abs_le.mp ?_⟩
    · have h1 := ((hSeq n).2.2.2.2.1 x.1 x.2).1
      have hpos : 0 < ε₀ / ((n : ℝ) + 1) := hε_seq_pos n
      change 1 / 2 ≤ wSeq n x.1
      linarith
    · exact ((hSeq n).2.2.2.2.1 x.1 x.2).2
    · exact (hSeq n).2.2.2.2.2.2.2 x.1 x.2
  have hA_equi : Equicontinuous ((↑) : A → Icc (0 : ℝ) 1 → ℝ × ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun d ↦ max C_w C_E_lip * d) ?_ _ ?_
    · have h1 : Tendsto (fun d : ℝ ↦ max C_w C_E_lip * d) (𝓝 0) (𝓝 (max C_w C_E_lip * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa only [mul_zero] using h1
    · rintro x y ⟨f, n, rfl⟩
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · exact (hwMap_lip n x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · exact (hEMap_lip n x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hA_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K_range hK_compact A hA_in hA_equi
  have hmem_range : ∀ n, BoundedContinuousFunction.mkOfCompact (pairMap n) ∈ closure A := fun n ↦
    subset_closure ⟨n, rfl⟩
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_lim⟩ := hA_compact.tendsto_subseq hmem_range
  let wLim : ℝ → ℝ := fun x ↦ (f_lim (projIcc 0 1 zero_le_one x)).1
  let ELim : ℝ → ℝ := fun x ↦ (f_lim (projIcc 0 1 zero_le_one x)).2
  have hwLim_cont : Continuous wLim :=
    continuous_fst.comp (f_lim.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)))
  have hELim_cont : Continuous ELim :=
    continuous_snd.comp (f_lim.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)))
  have h_unif_w : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |wSeq (φ n) x - wLim x| < ε' := fun ε' hε' ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim ε' hε'
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hd := hN n hn
    have hpt := (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : Icc (0 : ℝ) 1)).trans_lt hd
    have hfst : dist (wSeq (φ n) x) (wLim x) ≤
        dist (BoundedContinuousFunction.mkOfCompact (pairMap (φ n)) ⟨x, hx⟩)
          (f_lim ⟨x, hx⟩) := by
      simp [pairMap, wMap, wLim, projIcc_of_mem zero_le_one hx, Prod.dist_eq]
    rw [Real.dist_eq] at hfst
    exact hfst.trans_lt hpt
  have h_unif_E : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |ESeq (φ n) x - ELim x| < ε' := fun ε' hε' ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim ε' hε'
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hd := hN n hn
    have hpt := (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : Icc (0 : ℝ) 1)).trans_lt hd
    have hsnd : dist (ESeq (φ n) x) (ELim x) ≤
        dist (BoundedContinuousFunction.mkOfCompact (pairMap (φ n)) ⟨x, hx⟩)
          (f_lim ⟨x, hx⟩) := by
      simp [pairMap, EMap, ELim, projIcc_of_mem zero_le_one hx, Prod.dist_eq]
    rw [Real.dist_eq] at hsnd
    exact hsnd.trans_lt hpt
  have hw_pt : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ wSeq (φ n) x) atTop (𝓝 (wLim x)) :=
    fun x hx ↦ Metric.tendsto_atTop.2 fun ε' hε' ↦ by
      obtain ⟨N, hN⟩ := h_unif_w ε' hε'
      exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact hN n hn x hx⟩
  have hE_pt : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ ESeq (φ n) x) atTop (𝓝 (ELim x)) :=
    fun x hx ↦ Metric.tendsto_atTop.2 fun ε' hε' ↦ by
      obtain ⟨N, hN⟩ := h_unif_E ε' hε'
      exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact hN n hn x hx⟩
  have hε_tendsto : Tendsto (fun n ↦ 1 / 2 + ε₀ / ((φ n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ε₀ / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hwLim0 : wLim 0 = 1 / 2 := by
    have h0 := hw_pt 0 ⟨le_rfl, zero_le_one⟩
    have h0' : (fun n ↦ wSeq (φ n) 0) = fun n ↦ 1 / 2 + ε₀ / ((φ n : ℝ) + 1) := by
      funext n; exact (hSeq (φ n)).2.2.1
    rw [h0'] at h0
    exact tendsto_nhds_unique h0 hε_tendsto
  have hwLim1 : wLim 1 = 1 / 2 := by
    have h1 := hw_pt 1 ⟨zero_le_one, le_rfl⟩
    have h1' : (fun n ↦ wSeq (φ n) 1) = fun n ↦ 1 / 2 + ε₀ / ((φ n : ℝ) + 1) := by
      funext n; exact (hSeq (φ n)).2.2.2.1
    rw [h1'] at h1
    exact tendsto_nhds_unique h1 hε_tendsto
  have hwLim_bd : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ wLim x ∧ wLim x ≤ potentialF B := fun x hx ↦ by
    have hpt := hw_pt x hx
    refine ⟨ge_of_tendsto hpt (Eventually.of_forall fun n ↦ ?_),
      le_of_tendsto hpt (Eventually.of_forall fun n ↦ ?_)⟩
    · have := ((hSeq (φ n)).2.2.2.2.1 x hx).1
      have hpos : 0 < ε₀ / ((φ n : ℝ) + 1) := hε_seq_pos (φ n)
      linarith
    · exact ((hSeq (φ n)).2.2.2.2.1 x hx).2
  have hELim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      ELim x = ELim 0 + ∫ s in (0 : ℝ)..x, (potentialInv (wLim s) - b s) := by
    intro x hx
    have hlim_lhs : Tendsto (fun n ↦ ESeq (φ n) x - ESeq (φ n) 0) atTop (𝓝 (ELim x - ELim 0)) :=
      (hE_pt x hx).sub (hE_pt 0 ⟨le_rfl, zero_le_one⟩)
    have hlim_rhs : Tendsto
        (fun n ↦ ∫ s in (0 : ℝ)..x, (potentialInv (wSeq (φ n) s) - b s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..x, (potentialInv (wLim s) - b s))) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      refine tendsto_integral_of_dominated_convergence (fun s ↦ B + |b s|) (fun n ↦ ?_) ?_ ?_ ?_
      · have h1 : Continuous (fun s ↦ potentialInv (wSeq (φ n) s)) :=
          continuous_potentialInv.comp (hSeq (φ n)).1
        have hb_i : IntegrableOn b (Ioc 0 x) volume :=
          (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ hx).1
        exact ((h1.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).sub
          hb_i).aestronglyMeasurable
      · have hb_abs_i : IntegrableOn (fun s ↦ |b s|) (Ioc 0 x) volume :=
          (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ hx).norm.1
        exact (integrableOn_const measure_Ioc_lt_top.ne).add hb_abs_i
      · refine fun n ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
        have hp1 : 1 ≤ potentialInv (wSeq (φ n) s) := one_le_potentialInv _
        have hpB : potentialInv (wSeq (φ n) s) ≤ B :=
          (potentialInv_le_iff hB1).2 ((hSeq (φ n)).2.2.2.2.1 s hsIcc).2
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (abs_le.2 ⟨by linarith, hpB⟩) le_rfl)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
        exact ((continuous_potentialInv.continuousAt.tendsto.comp (hw_pt s hsIcc)).sub
          tendsto_const_nhds)
    have heq_n : ∀ n, ESeq (φ n) x - ESeq (φ n) 0 =
        ∫ s in (0 : ℝ)..x, (potentialInv (wSeq (φ n) s) - b s) := fun n ↦ by
      have h := (hSeq (φ n)).2.2.2.2.2.2.1 x hx
      linarith
    have huniq := tendsto_nhds_unique (hlim_lhs.congr fun n ↦ heq_n n) hlim_rhs
    linarith
  have hwLim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      wLim x = 1 / 2 + ∫ s in (0 : ℝ)..x, (ELim s - 1 / (τ * potentialInv (wLim s))) := by
    intro x hx
    have hlim_lhs : Tendsto (fun n ↦ wSeq (φ n) x - wSeq (φ n) 0) atTop (𝓝 (wLim x - wLim 0)) :=
      (hw_pt x hx).sub (hw_pt 0 ⟨le_rfl, zero_le_one⟩)
    have hlim_rhs : Tendsto
        (fun n ↦ ∫ s in (0 : ℝ)..x, (ESeq (φ n) s - 1 / (τ * potentialInv (wSeq (φ n) s)))) atTop
        (𝓝 (∫ s in (0 : ℝ)..x, (ELim s - 1 / (τ * potentialInv (wLim s))))) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_w) (fun n ↦ ?_)
        (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
      · have hcont : Continuous (fun s ↦ ESeq (φ n) s - 1 / (τ * potentialInv (wSeq (φ n) s))) :=
          (hSeq (φ n)).2.1.sub <| continuous_const.div
            (continuous_const.mul (continuous_potentialInv.comp (hSeq (φ n)).1))
            fun s ↦ by have := one_le_potentialInv (wSeq (φ n) s); positivity
        exact (hcont.continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
      · refine fun n ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
        have hEs := (hSeq (φ n)).2.2.2.2.2.2.2 s hsIcc
        have hp1 : 1 ≤ potentialInv (wSeq (φ n) s) := one_le_potentialInv (wSeq (φ n) s)
        have hinv_pos : 0 ≤ 1 / (τ * potentialInv (wSeq (φ n) s)) := by positivity
        have hinv_le : 1 / (τ * potentialInv (wSeq (φ n) s)) ≤ 1 / τ :=
          div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
        have h2 : |1 / (τ * potentialInv (wSeq (φ n) s))| ≤ 1 / τ := abs_le.2 ⟨by linarith, hinv_le⟩
        rw [Real.norm_eq_abs]
        calc |ESeq (φ n) s - 1 / (τ * potentialInv (wSeq (φ n) s))|
            ≤ |ESeq (φ n) s| + |1 / (τ * potentialInv (wSeq (φ n) s))| := abs_sub _ _
          _ ≤ M_E + 1 / τ := add_le_add hEs h2
          _ = C_w := rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
        have hinv_lim : Tendsto (fun n ↦ 1 / (τ * potentialInv (wSeq (φ n) s))) atTop
            (𝓝 (1 / (τ * potentialInv (wLim s)))) := by
          refine tendsto_const_nhds.div
            (tendsto_const_nhds.mul (continuous_potentialInv.continuousAt.tendsto.comp
              (hw_pt s hsIcc))) ?_
          have := one_le_potentialInv (wLim s)
          positivity
        exact (hE_pt s hsIcc).sub hinv_lim
    have heq_n : ∀ n, wSeq (φ n) x - wSeq (φ n) 0 =
        ∫ s in (0 : ℝ)..x, (ESeq (φ n) s - 1 / (τ * potentialInv (wSeq (φ n) s))) := fun n ↦ by
      have h := (hSeq (φ n)).2.2.2.2.2.1 x hx
      linarith
    have huniq := tendsto_nhds_unique (hlim_lhs.congr fun n ↦ heq_n n) hlim_rhs
    rw [hwLim0] at huniq
    linarith
  exact ⟨wLim, ELim, B, hB1, hwLim_cont, hELim_cont, hwLim0, hwLim1, hwLim_bd, hwLim_int, hELim_int⟩

end Papers.arxiv_2409_00990

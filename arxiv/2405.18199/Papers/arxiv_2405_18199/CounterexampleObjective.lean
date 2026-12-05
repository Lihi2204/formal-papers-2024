module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.Coordinate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Objective and Parameters for `arXiv:2405.18199v1`

This module constructs the smooth 1D counterexample objective `ceF`, its derivative `ceF1Deriv`, the
concrete parameter tuple `(ceB, ceW, ceG, ceSigma, ceC, ceN, ceBeta, ceD, ceT)`, the `Assump` and
`AssumpCoordinate` instances (`ceAssump`, `ceAssumpCoordinate`), the exact suboptimality gap
identities, and the lower bound `|ceF1Deriv (x 0)| ≤ regStationNorm 1 ceF x` via second-order
Taylor remainder bounds, all under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Dimension-1 Norm and Algorithm Identities -/

section FinOneIdentities

private abbrev ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma finOne_inner_ceE0 (v : EuclideanSpace ℝ (Fin 1)) : ⟪ceE0, v⟫ = v 0 := by
  simp [ceE0, PiLp.inner_apply]

/-- In dimension `d = 1`, `l1Norm` coincides with the Euclidean norm, so `regStationNormL1`
coincides identically with `regStationNorm`. -/
theorem regStationNormL1_eq_regStationNorm_finOne (lam : ℝ)
    (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    regStationNormL1 lam F x = regStationNorm lam F x := by
  have hl1 : ∀ v : EuclideanSpace ℝ (Fin 1), l1Norm v = ‖v‖ := fun v ↦
    le_antisymm (by simpa using l1Norm_le_sqrt_mul_norm v) (norm_le_l1Norm v)
  simp only [regStationNormL1_def, regStationNorm_def, hl1]

/-- In dimension `d = 1`, `scaleFreeFTRLAlg D k vs` and `clippedAdamAlg D k vs` coincide. -/
theorem scaleFreeFTRLAlg_eq_clippedAdamAlg_finOne (D : ℝ) (k : ℕ)
    (vs : Fin k → EuclideanSpace ℝ (Fin 1)) :
    scaleFreeFTRLAlg D k vs = clippedAdamAlg D k vs := by
  ext i
  fin_cases i
  let v : ℕ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if h : s < k then vs ⟨s, h⟩ else 0
  let v0 : ℕ → ℝ := fun s ↦ if h : s < k then vs ⟨s, h⟩ 0 else 0
  have hv0 : ∀ s, v s 0 = v0 s := fun s ↦ by by_cases hs : s < k <;> simp [v, v0, hs]
  have hsum_sq : ∑ s ∈ Finset.range k, ‖v s‖ ^ 2 = ∑ s ∈ Finset.range k, ‖v0 s‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hv0 s, Real.norm_eq_abs]
  let S : EuclideanSpace ℝ (Fin 1) := ∑ s ∈ Finset.range k, v s
  have hS0 : S 0 = ∑ s ∈ Finset.range k, v0 s := by
    dsimp [S]; simp only [← finOne_inner_ceE0, inner_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [finOne_inner_ceE0, hv0 s]
  let c : ℝ := D / Real.sqrt (∑ s ∈ Finset.range k, ‖v0 s‖ ^ 2)
  have hnorm : ‖c • S‖ = ‖c * S 0‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  simp only [scaleFreeFTRLAlg_def, clippedAdamAlg_apply, Optimization.scaleFreeFTRL_def]
  change (-Optimization.clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range k, ‖v s‖ ^ 2)) • S)) 0 =
    -Optimization.clipBall D (c * ∑ s ∈ Finset.range k, v0 s)
  rw [hsum_sq]; change (-Optimization.clipBall D (c • S)) 0 = _
  rw [PiLp.neg_apply, Optimization.clipBall_def, Optimization.clipBall_def, PiLp.smul_apply,
    smul_eq_mul, PiLp.smul_apply, smul_eq_mul, hnorm, smul_eq_mul, hS0]

end FinOneIdentities

/-! ### Counterexample Parameters and Elementary Bounds -/

section Parameters

/-- Oscillation amplitude `b = 51 / 50`. -/
def ceB : ℝ := (51 : ℝ) / 50
/-- Oscillation frequency `w = 7 / 5`. -/
def ceW : ℝ := (7 : ℝ) / 5
/-- Global gradient norm bound `G = 1 + b = 101 / 50`. -/
def ceG : ℝ := 1 + ceB
/-- Noise scale `σ = 1 / 100`. -/
def ceSigma : ℝ := (1 : ℝ) / 100
/-- Tuning parameter `C = 10 ^ 11`. -/
def ceC : ℝ := ((10 ^ 11 : ℕ) : ℝ)
/-- Exact suboptimality gap `N = 4 * 10 ^ 11`. -/
def ceN : ℕ := 4 * 10 ^ 11
/-- Discount gap `θ = (1 / (10 * C)) ^ 2`. -/
def ceTheta : ℝ := ((1 : ℝ) / (10 * ceC)) ^ 2
/-- Discount factor `β = 1 - (1 / (10 * C)) ^ 2`. -/
def ceBeta : ℝ := 1 - ceTheta
/-- Step scale `D = (1 - β) * √1 / (4 * √1) = θ / 4`. -/
def ceD : ℝ := (1 - ceBeta) * Real.sqrt 1 / (4 * Real.sqrt 1)
/-- Exact integer horizon `T = 400 * (10 ^ 11) ^ 2 * N` matching `\label{thm:global}`. -/
def ceT : ℕ := 400 * (10 ^ 11) ^ 2 * ceN
/-- Spatial oscillation period `P = 2 * π / w`. -/
def ceP : ℝ := 2 * Real.pi / ceW
/-- Number of full oscillation periods `m = ⌊(N - 11) / P⌋`. -/
def ceMNat : ℕ := Nat.floor (((ceN : ℝ) - 11) / ceP)
/-- Right endpoint `M = m * P` of `[0, M]`. -/
def ceM : ℝ := (ceMNat : ℝ) * ceP
/-- Smooth cosine-ramp length `L = 2 * (N - M) / (1 + b)`. -/
def ceL : ℝ := 2 * ((ceN : ℝ) - ceM) / (1 + ceB)

/-- Exact rational value `ceB = 51 / 50`. -/
theorem ceB_eq : ceB = 51 / 50 := rfl
/-- Exact rational value `ceW = 7 / 5`. -/
theorem ceW_eq : ceW = 7 / 5 := rfl
/-- Exact rational value `ceSigma = 1 / 100`. -/
theorem ceSigma_eq : ceSigma = 1 / 100 := rfl
/-- Discount factor identity `ceBeta = 1 - ceTheta`. -/
theorem ceBeta_eq : ceBeta = 1 - ceTheta := rfl
/-- Spatial oscillation period formula `ceP = 2 * π / ceW`. -/
theorem ceP_eq : ceP = 2 * Real.pi / ceW := rfl
/-- Exact rational value `ceG = 101 / 50`. -/
theorem ceG_eq : ceG = 101 / 50 := by unfold ceG ceB; norm_num
/-- Exact rational value `ceC = 10 ^ 11`. -/
theorem ceC_eq : ceC = (10 : ℝ) ^ 11 := by unfold ceC; norm_num
/-- Real cast `(ceN : ℝ) = 4 * 10 ^ 11`. -/
theorem ceN_cast : (ceN : ℝ) = 4 * (10 : ℝ) ^ 11 := by unfold ceN; norm_num
/-- Exact value `ceTheta = 10 ^ (-24)`. -/
theorem ceTheta_eq : ceTheta = 1 / ((10 : ℝ) ^ 24) := by unfold ceTheta; rw [ceC_eq]; norm_num
/-- Discount identity `1 - ceBeta = ceTheta`. -/
theorem ceOneSubBeta : 1 - ceBeta = ceTheta := by unfold ceBeta; ring
/-- Identity `ceD = ceTheta / 4`. -/
theorem ceD_eq : ceD = ceTheta / 4 := by unfold ceD; rw [ceOneSubBeta, Real.sqrt_one]; ring
/-- Exact value `ceD = 1 / (4 * 10 ^ 24)`. -/
theorem ceD_val : ceD = 1 / (4 * (10 : ℝ) ^ 24) := by rw [ceD_eq, ceTheta_eq]; norm_num
/-- Real cast `(ceT : ℝ) = 16 * 10 ^ 35`. -/
theorem ceT_cast : (ceT : ℝ) = 16 * (10 : ℝ) ^ 35 := by unfold ceT ceN; norm_num
/-- Positivity `0 < ceT`. -/
theorem ceT_pos : 0 < ceT := by unfold ceT ceN; positivity
/-- Lower bound `1 ≤ ceT`. -/
theorem ceOne_le_ceT : 1 ≤ ceT := ceT_pos
/-- Exact horizon-step product `ceD * ceT = ceN`. -/
theorem ceD_mul_ceT : ceD * (ceT : ℝ) = (ceN : ℝ) := by
  rw [ceD_val, ceT_cast, ceN_cast]; norm_num
/-- Positivity `0 < ceTheta`. -/
theorem ceTheta_pos : 0 < ceTheta := by rw [ceTheta_eq]; positivity
/-- Positivity `0 < ceD`. -/
theorem ceD_pos : 0 < ceD := by rw [ceD_val]; positivity
/-- Positivity `0 < ceBeta`. -/
theorem ceBeta_pos : 0 < ceBeta := by unfold ceBeta; rw [ceTheta_eq]; norm_num
/-- Strict bound `ceBeta < 1`. -/
theorem ceBeta_lt_one : ceBeta < 1 := by unfold ceBeta; linarith [ceTheta_pos]
/-- Period bounds `4.4 < ceP < 4.5`. -/
theorem ceP_bounds : (44 / 10 : ℝ) < ceP ∧ ceP < 45 / 10 := by
  unfold ceP ceW; constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]
/-- Gap bounds `11 ≤ ceN - ceM < 16`. -/
theorem ceM_bounds : (11 : ℝ) ≤ (ceN : ℝ) - ceM ∧ (ceN : ℝ) - ceM < 16 := by
  have hP : 0 < ceP := by linarith [ceP_bounds.1]
  have hm1 : ceM ≤ (ceN : ℝ) - 11 :=
    (le_div_iff₀ hP).1 (Nat.floor_le (div_nonneg (by rw [ceN_cast]; norm_num) hP.le))
  have hm2 : (ceN : ℝ) - 11 < ceM + ceP := by
    unfold ceM ceMNat; linarith [(div_lt_iff₀ hP).1 (Nat.lt_floor_add_one (((ceN : ℝ) - 11) / ceP))]
  exact ⟨by linarith, by linarith [ceP_bounds.2]⟩
/-- Ramp-length bounds `10 < ceL < 16`. -/
theorem ceL_bounds : (10 : ℝ) < ceL ∧ ceL < 16 := by
  have hL : ceL = 100 * ((ceN : ℝ) - ceM) / 101 := by unfold ceL ceB; ring
  rw [hL]; constructor <;> linarith [ceM_bounds.1, ceM_bounds.2]
private lemma ceM_add_ramp : ceM + (1 + ceB) * ceL / 2 = (ceN : ℝ) := by unfold ceL ceB; ring
/-- Half-angle cosine identity `1 - cos x = 2 sin(x/2)^2`. -/
theorem one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
  linear_combination -h - 2 * Real.sin_sq_add_cos_sq (x / 2)
/-- Quadratic lower bound `1 - x^2 / 2 ≤ cos x`. -/
theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)),
      abs_nonneg (x / 2)]
  linarith [one_sub_cos_eq x]

end Parameters

/-! ### Smooth 1D Counterexample Objective and Standing Assumptions -/

section CounterexampleObjective

private lemma hasDerivAt_ite_glue {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hval : f a = g a) (hder : f' a = g' a) (x : ℝ) :
    HasDerivAt (fun u ↦ if u ≤ a then f u else g u) (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · simp only [h.le, ↓reduceIte]
    exact (hf x).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds h] with u hu; simp [hu.le])
  · simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun u ↦ if u ≤ x then f u else g u) (f' x) (Set.Iic x) x :=
      (hf x).hasDerivWithinAt.congr (fun u hu ↦ by simp [Set.mem_Iic.1 hu]) (by simp)
    have hR : HasDerivWithinAt (fun u ↦ if u ≤ x then f u else g u) (f' x) (Set.Ici x) x := by
      rw [hder]; refine (hg x).hasDerivWithinAt.congr (fun u hu ↦ ?_) (by simp [hval])
      by_cases hux : u ≤ x
      · simp [le_antisymm hux hu, hval]
      · simp [hux]
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · simp only [not_le.2 h, ↓reduceIte]
    exact (hg x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds h] with u hu; simp [not_le.2 hu])

private lemma lipschitz_ite_glue {a K : ℝ} {f g : ℝ → ℝ} (hval : f a = g a)
    (hf : ∀ x y, |f y - f x| ≤ K * |y - x|) (hg : ∀ x y, |g y - g x| ≤ K * |y - x|) (x y : ℝ) :
    |(if y ≤ a then f y else g y) - (if x ≤ a then f x else g x)| ≤ K * |y - x| := by
  have h2 : ∀ u, a ≤ u → (if u ≤ a then f u else g u) = g u := fun u hu ↦ by
    by_cases hua : u ≤ a
    · simp [le_antisymm hua hu, hval]
    · simp [hua]
  rcases le_total x a with hxa | hax <;> rcases le_total y a with hya | hay
  · simp only [hxa, hya, ↓reduceIte]; exact hf x y
  · simp only [hxa, ↓reduceIte]; rw [h2 y hay]
    calc |g y - f x| = |(g y - g a) + (f a - f x)| := by rw [hval]; ring_nf
      _ ≤ K * |y - a| + K * |a - x| := (abs_add_le _ _).trans (add_le_add (hg a y) (hf x a))
      _ = K * |y - x| := by
          rw [abs_of_nonneg (sub_nonneg.2 hay), abs_of_nonneg (sub_nonneg.2 hxa),
            abs_of_nonneg (sub_nonneg.2 (hxa.trans hay))]; ring
  · rw [h2 x hax]; simp only [hya, ↓reduceIte]
    calc |f y - g x| = |(f y - f a) + (g a - g x)| := by rw [hval]; ring_nf
      _ ≤ K * |y - a| + K * |a - x| := (abs_add_le _ _).trans (add_le_add (hf a y) (hg x a))
      _ = K * |y - x| := by
          rw [abs_of_nonpos (sub_nonpos.2 hya), abs_of_nonpos (sub_nonpos.2 hax),
            abs_of_nonpos (sub_nonpos.2 (hya.trans hax))]; ring
  · rw [h2 x hax, h2 y hay]; exact hg x y

/-- Smooth 1D counterexample objective `f : ℝ → ℝ` with `C²` joins at `0, ceM, ceM + ceL`. -/
def ceF1 (x : ℝ) : ℝ :=
  if x ≤ 0 then -(1 + ceB) * x
  else if x ≤ ceM then -x - (ceB / ceW) * Real.sin (ceW * x)
  else if x ≤ ceM + ceL then
    -ceM - ((1 + ceB) / 2) * ((x - ceM) + (ceL / Real.pi) * Real.sin (Real.pi * (x - ceM) / ceL))
  else -(ceN : ℝ)

/-- Exact first derivative `ceF1Deriv` of `ceF1`. -/
def ceF1Deriv (x : ℝ) : ℝ :=
  if x ≤ 0 then -(1 + ceB) else if x ≤ ceM then -1 - ceB * Real.cos (ceW * x)
  else if x ≤ ceM + ceL then -((1 + ceB) / 2) * (1 + Real.cos (Real.pi * (x - ceM) / ceL)) else 0

private def ceF1Deriv2 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ ceM then ceB * ceW * Real.sin (ceW * x)
  else if x ≤ ceM + ceL then
    ((1 + ceB) / 2) * (Real.pi / ceL) * Real.sin (Real.pi * (x - ceM) / ceL)
  else 0

/-- Exact integer-multiple identity `ceW * ceM = (2 * ceMNat) * π`. -/
theorem ceW_mul_ceM : ceW * ceM = ((2 * ceMNat : ℕ) : ℝ) * Real.pi := by
  unfold ceM ceP ceW; push_cast; field_simp

private lemma sin_ceW_mul_ceM : Real.sin (ceW * ceM) = 0 := by
  rw [ceW_mul_ceM]; exact Real.sin_nat_mul_pi _
private lemma cos_ceW_mul_ceM : Real.cos (ceW * ceM) = 1 := by
  rw [ceW_mul_ceM, Real.cos_nat_mul_pi]; simp [pow_mul]
private lemma cePiL_pos : Real.pi * ceL / ceL = Real.pi := by
  field_simp [(by linarith [ceL_bounds.1] : 0 < ceL).ne']
private lemma ceF1_ceM_add_ceL : ceF1 (ceM + ceL) = -(ceN : ℝ) := by
  have hL : 0 < ceL := by linarith [ceL_bounds.1]
  have hM : 0 < ceM := by linarith [ceM_bounds.2, ceN_cast]
  simp only [ceF1, not_le.2 (by linarith : (0 : ℝ) < ceM + ceL),
    not_le.2 (by linarith : ceM < ceM + ceL), le_rfl, ↓reduceIte, add_sub_cancel_left,
    cePiL_pos, Real.sin_pi]
  linarith [ceM_add_ramp]

private lemma hasDerivAt_ceF1 (x : ℝ) : HasDerivAt ceF1 (ceF1Deriv x) x := by
  have hL : 0 < ceL := by linarith [ceL_bounds.1]
  have hM : 0 < ceM := by linarith [ceM_bounds.2, ceN_cast]
  have hramp : ∀ u, HasDerivAt (fun v ↦ -ceM - ((1 + ceB) / 2) *
        ((v - ceM) + (ceL / Real.pi) * Real.sin (Real.pi * (v - ceM) / ceL)))
      (-((1 + ceB) / 2) * (1 + Real.cos (Real.pi * (u - ceM) / ceL))) u := fun u ↦ by
    have hlin : HasDerivAt (fun v ↦ Real.pi * (v - ceM) / ceL) (Real.pi / ceL) u := by
      convert (((hasDerivAt_id' u).sub_const ceM).const_mul Real.pi).div_const ceL using 1; ring
    convert (hasDerivAt_const u (-ceM)).fun_sub ((((hasDerivAt_id' u).sub_const ceM).fun_add
      (hlin.sin.const_mul (ceL / Real.pi))).const_mul ((1 + ceB) / 2)) using 1
    field_simp [Real.pi_pos.ne', hL.ne']; ring
  have hosc : ∀ u, HasDerivAt (fun v ↦ -v - (ceB / ceW) * Real.sin (ceW * v))
      (-1 - ceB * Real.cos (ceW * u)) u := fun u ↦ by
    convert (hasDerivAt_id' u).fun_neg.fun_sub
      (((hasDerivAt_id' u).const_mul ceW).sin.const_mul (ceB / ceW)) using 1
    unfold ceW; ring
  have hd3 := hasDerivAt_ite_glue (a := ceM + ceL) hramp (fun u ↦ hasDerivAt_const u (-(ceN : ℝ)))
    (by rw [add_sub_cancel_left, cePiL_pos, Real.sin_pi]; linarith [ceM_add_ramp])
    (by rw [add_sub_cancel_left, cePiL_pos, Real.cos_pi]; ring)
  have hd2 := hasDerivAt_ite_glue (a := ceM) hosc hd3
    (by simp [hL.le, sin_ceW_mul_ceM]) (by simp [hL.le, cos_ceW_mul_ceM]; ring)
  have hlin0 : ∀ u, HasDerivAt (fun v ↦ -(1 + ceB) * v) (-(1 + ceB)) u := fun u ↦ by
    convert (hasDerivAt_id' u).const_mul (-(1 + ceB)) using 1; ring
  exact hasDerivAt_ite_glue (a := 0) hlin0 hd2 (by simp [hM.le]) (by simp [hM.le]; ring) x

private lemma hasDerivAt_ceF1Deriv (x : ℝ) : HasDerivAt ceF1Deriv (ceF1Deriv2 x) x := by
  have hL : 0 < ceL := by linarith [ceL_bounds.1]
  have hM : 0 < ceM := by linarith [ceM_bounds.2, ceN_cast]
  have hramp' : ∀ u, HasDerivAt
      (fun v ↦ -((1 + ceB) / 2) * (1 + Real.cos (Real.pi * (v - ceM) / ceL)))
      (((1 + ceB) / 2) * (Real.pi / ceL) * Real.sin (Real.pi * (u - ceM) / ceL)) u := fun u ↦ by
    convert (((((hasDerivAt_id' u).sub_const ceM).const_mul Real.pi).div_const ceL).cos.const_add
      1).const_mul (-((1 + ceB) / 2)) using 1; ring
  have hosc' : ∀ u, HasDerivAt (fun v ↦ -1 - ceB * Real.cos (ceW * v))
      (ceB * ceW * Real.sin (ceW * u)) u := fun u ↦ by
    convert (hasDerivAt_const u (-1 : ℝ)).fun_sub
      (((hasDerivAt_id' u).const_mul ceW).cos.const_mul ceB) using 1; ring
  have hd3 := hasDerivAt_ite_glue (a := ceM + ceL) hramp' (fun u ↦ hasDerivAt_const u 0)
    (by rw [add_sub_cancel_left, cePiL_pos, Real.cos_pi]; ring)
    (by rw [add_sub_cancel_left, cePiL_pos, Real.sin_pi]; ring)
  have hd2 := hasDerivAt_ite_glue (a := ceM) hosc' hd3
    (by simp [hL.le, cos_ceW_mul_ceM]; ring) (by simp [hL.le, sin_ceW_mul_ceM])
  exact hasDerivAt_ite_glue (a := 0) (fun u ↦ hasDerivAt_const u (-(1 + ceB))) hd2
    (by simp [hM.le]; ring) (by simp [hM.le]) x

private lemma lipschitz_ceF1Deriv2 (x y : ℝ) : |ceF1Deriv2 y - ceF1Deriv2 x| ≤ 2 * |y - x| := by
  have hL : 0 < ceL := by linarith [ceL_bounds.1]
  have hM : 0 < ceM := by linarith [ceM_bounds.2, ceN_cast]
  have hsin_lip : ∀ {c ω x₀ : ℝ}, 0 ≤ c → 0 ≤ ω → c * ω ≤ 2 → ∀ a b,
      |c * Real.sin (ω * (b - x₀)) - c * Real.sin (ω * (a - x₀))| ≤ 2 * |b - a| :=
    fun {c ω x₀} hc hω hle a b ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hc).trans ?_
      rw [show ω * (b - x₀) - ω * (a - x₀) = ω * (b - a) by ring, abs_mul, abs_of_nonneg hω,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hcoeff : ((1 + ceB) / 2) * (Real.pi / ceL) * (Real.pi / ceL) ≤ 2 := by
    have hdiv : Real.pi / ceL ≤ 315 / 1000 :=
      (div_le_iff₀ hL).2 (by linarith [Real.pi_lt_d2, ceL_bounds.1])
    unfold ceB; nlinarith [show 0 ≤ Real.pi / ceL by positivity]
  have hramp : ∀ a b, |((1 + ceB) / 2) * (Real.pi / ceL) * Real.sin (Real.pi * (b - ceM) / ceL) -
      ((1 + ceB) / 2) * (Real.pi / ceL) * Real.sin (Real.pi * (a - ceM) / ceL)| ≤ 2 * |b - a| :=
    fun a b ↦ by
      rw [show Real.pi * (b - ceM) / ceL = (Real.pi / ceL) * (b - ceM) by ring,
        show Real.pi * (a - ceM) / ceL = (Real.pi / ceL) * (a - ceM) by ring]
      exact hsin_lip (by unfold ceB; positivity) (by positivity) hcoeff a b
  have hosc : ∀ a b, |ceB * ceW * Real.sin (ceW * b) - ceB * ceW * Real.sin (ceW * a)| ≤
      2 * |b - a| := fun a b ↦ by
    simpa [sub_zero] using hsin_lip (c := ceB * ceW) (ω := ceW) (x₀ := 0)
      (by unfold ceB ceW; positivity) (by unfold ceW; positivity) (by unfold ceB ceW; norm_num) a b
  have hz : ∀ a b : ℝ, |(0 : ℝ) - 0| ≤ 2 * |b - a| := fun _ _ ↦ by simp
  exact lipschitz_ite_glue (a := 0) (by simp [hM.le]) hz
    (lipschitz_ite_glue (a := ceM) (by simp [hL.le, sin_ceW_mul_ceM]) hosc
      (lipschitz_ite_glue (a := ceM + ceL)
        (by rw [add_sub_cancel_left, cePiL_pos, Real.sin_pi]; ring) hramp hz)) x y

private lemma abs_ceF1Deriv_taylor_le (x y : ℝ) :
    |ceF1Deriv y - ceF1Deriv x - ceF1Deriv2 x * (y - x)| ≤ (y - x) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ceF1Deriv t - ceF1Deriv x - ceF1Deriv2 x * (t - x)
  let f' : ℝ → ℝ := fun t ↦ ceF1Deriv2 t - ceF1Deriv2 x
  let g : ℝ → ℝ := fun t ↦ (t - x) ^ 2; let g' : ℝ → ℝ := fun t ↦ 2 * (t - x)
  have hf' : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
    convert ((hasDerivAt_ceF1Deriv t).sub_const _).fun_sub
      (((hasDerivAt_id' t).sub_const x).const_mul (ceF1Deriv2 x)) using 1; ring
  have hg' : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).sub_const x).pow 2 using 1; ring
  have hfc : Continuous f :=
    (show Differentiable ℝ f from fun t ↦ (hf' t).differentiableAt).continuous
  have hgc : Continuous g := by fun_prop
  have hfx : f x = 0 := by simp [f]
  have hgx : g x = 0 := by simp [g]
  have hstep : ∀ {a b : ℝ}, a < b → (a = x ∧ b = y ∨ a = y ∧ b = x) → |f y| ≤ (y - x) ^ 2 := by
    intro a b hab hc
    rcases exists_ratio_hasDerivAt_eq_ratio_slope f f' hab hfc.continuousOn (fun t _ ↦ hf' t)
      g g' hgc.continuousOn (fun t _ ↦ hg' t) with ⟨c, hcc, heq⟩
    have hne : c ≠ x := hc.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hcc.1.ne') (fun ⟨_, h2⟩ ↦ h2 ▸ hcc.2.ne)
    have habs : (y - x) ^ 2 * |ceF1Deriv2 c - ceF1Deriv2 x| = |f y| * (2 * |c - x|) := by
      have h := congrArg abs heq; rw [abs_mul, abs_mul] at h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hfx, hgx, sub_zero, sub_zero] at h
        simpa [f', g, g', abs_mul, abs_of_nonneg (sq_nonneg (y - x))] using h
      · rw [hfx, hgx, zero_sub, zero_sub, abs_neg, abs_neg] at h
        simpa [f', g, g', abs_mul, abs_of_nonneg (sq_nonneg (y - x))] using h
    have hcx : 0 < |c - x| := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith [lipschitz_ceF1Deriv2 x c, sq_nonneg (y - x)]
  rcases lt_trichotomy x y with h | rfl | h
  · exact hstep h (Or.inl ⟨rfl, rfl⟩)
  · simp
  · exact hstep h (Or.inr ⟨rfl, rfl⟩)

/-- Formula for `ceF1Deriv x` on `0 ≤ x ≤ ceM`. -/
theorem ceF1Deriv_on_Icc {x : ℝ} (h0 : 0 ≤ x) (hM : x ≤ ceM) :
    ceF1Deriv x = -1 - ceB * Real.cos (ceW * x) := by
  unfold ceF1Deriv; split_ifs with h1
  · simp [le_antisymm h1 h0]; ring
  · rfl

private lemma abs_ceF1Deriv_le_ceG (x : ℝ) : |ceF1Deriv x| ≤ ceG := by
  have hB : 0 < 1 + ceB := by unfold ceB; norm_num
  change |ceF1Deriv x| ≤ 1 + ceB; unfold ceF1Deriv; split_ifs
  · rw [abs_neg, abs_of_pos hB]
  · rw [show -1 - ceB * Real.cos (ceW * x) = -(1 + ceB * Real.cos (ceW * x)) by ring, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (by unfold ceB; positivity)]
    nlinarith [Real.abs_cos_le_one (ceW * x), show (0 : ℝ) ≤ ceB by unfold ceB; positivity]
  · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * (x - ceM) / ceL)])]
    nlinarith [Real.cos_le_one (Real.pi * (x - ceM) / ceL)]
  · simp [hB.le]

private lemma neg_ceN_le_ceF1 (x : ℝ) : -(ceN : ℝ) ≤ ceF1 x := by
  have hL : 0 < ceL := by linarith [ceL_bounds.1]
  have hM : 0 < ceM := by linarith [ceM_bounds.2, ceN_cast]
  have hNpos : (0 : ℝ) < (ceN : ℝ) := by rw [ceN_cast]; positivity
  rcases le_total x 0 with h1 | h1
  · simp only [ceF1, h1, ↓reduceIte]; nlinarith [show (0 : ℝ) < 1 + ceB by unfold ceB; norm_num]
  · rcases le_total x ceM with h2 | h2
    · have hfx : ceF1 x = -x - (ceB / ceW) * Real.sin (ceW * x) := by
        unfold ceF1; split_ifs with ha
        · simp [le_antisymm ha h1]
        · rfl
      have : 0 ≤ ceB / ceW ∧ ceB / ceW < 1 := by unfold ceB ceW; norm_num
      rw [hfx]; nlinarith [Real.sin_le_one (ceW * x), ceM_bounds.1]
    · rcases le_total x (ceM + ceL) with h3 | h3
      · have hdiff : Differentiable ℝ ceF1 := fun t ↦ (hasDerivAt_ceF1 t).differentiableAt
        have hML : ceF1 (ceM + ceL) ≤ ceF1 x :=
          antitoneOn_of_deriv_nonpos (convex_Icc x (ceM + ceL)) hdiff.continuous.continuousOn
            hdiff.differentiableOn (fun t ht ↦ by
              rw [interior_Icc] at ht; rw [(hasDerivAt_ceF1 t).deriv]
              simp only [ceF1Deriv, not_le.2 (by linarith [ht.1] : (0 : ℝ) < t),
                not_le.2 (h2.trans_lt ht.1), ht.2.le, ↓reduceIte]
              exact mul_nonpos_of_nonpos_of_nonneg (by unfold ceB; norm_num)
                (by linarith [Real.neg_one_le_cos (Real.pi * (t - ceM) / ceL)]))
            ⟨le_rfl, h3⟩ ⟨h3, le_rfl⟩ h3
        linarith [ceF1_ceM_add_ceL]
      · rcases h3.eq_or_lt with rfl | h3'
        · exact ceF1_ceM_add_ceL.ge
        · simp [ceF1, not_le.2 (by linarith : (0 : ℝ) < x), not_le.2 (by linarith : ceM < x),
            not_le.2 h3']

/-- The 1D counterexample objective `F : EuclideanSpace ℝ (Fin 1) → ℝ`, `F x = ceF1 (x 0)`. -/
def ceF (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ceF1 (x 0)

/-- Noiseless stochastic gradient oracle `stoGrad x _ = gradient ceF x`. -/
def ceStoGrad (x : EuclideanSpace ℝ (Fin 1)) (_ : Unit) : EuclideanSpace ℝ (Fin 1) := gradient ceF x

/-- Evaluational formula for `ceStoGrad`. -/
theorem ceStoGrad_apply (x : EuclideanSpace ℝ (Fin 1)) (u : Unit) :
    ceStoGrad x u = gradient ceF x := rfl

private lemma hasFDerivAt_ceF (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt ceF (ceF1Deriv (x 0) • innerSL ℝ ceE0) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ ceE0) x := by
    convert (innerSL ℝ ceE0).hasFDerivAt using 1; funext y; exact (finOne_inner_ceE0 y).symm
  exact (hasDerivAt_ceF1 (x 0)).comp_hasFDerivAt x hproj

/-- Gradient formula `gradient ceF x = ceF1Deriv (x 0) • EuclideanSpace.single 0 1`. -/
theorem gradient_ceF_eq (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ceF x = ceF1Deriv (x 0) • EuclideanSpace.single 0 (1 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_ceF x).congr_fderiv (by ext v; simp [ceE0]))).gradient

private lemma differentiable_ceF : Differentiable ℝ ceF :=
  fun x ↦ (hasFDerivAt_ceF x).differentiableAt

private lemma continuous_gradient_ceF : Continuous (gradient ceF) := by
  rw [show gradient ceF = fun x ↦ ceF1Deriv (x 0) • ceE0 from funext gradient_ceF_eq]
  have hcont1 : Continuous ceF1Deriv :=
    (show Differentiable ℝ ceF1Deriv from
      fun t ↦ (hasDerivAt_ceF1Deriv t).differentiableAt).continuous
  exact (hcont1.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).smul continuous_const

/-- Lower bound `|ceF1Deriv (x 0)| ≤ regStationNorm 1 ceF x` via second-order Taylor remainder. -/
theorem abs_ceF1Deriv_le_regStationNorm (x : EuclideanSpace ℝ (Fin 1)) :
    |ceF1Deriv (x 0)| ≤ regStationNorm 1 ceF x := by
  rw [regStationNorm_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures ceF x)⟩ ?_
  rintro r ⟨p, hp, rfl⟩; have _ := hp.1
  have hproj_int : ∀ {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)},
      Integrable φ p → Integrable (fun y ↦ φ y 0) p := fun hφ ↦ by
    simpa [finOne_inner_ceE0] using (innerSL ℝ ceE0).integrable_comp hφ
  have hproj_val : ∀ {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)},
      Integrable φ p → ∫ y, φ y 0 ∂p = (∫ y, φ y ∂p) 0 := fun hφ ↦ by
    simpa [finOne_inner_ceE0] using (innerSL ℝ ceE0).integral_comp_comm hφ
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y) p :=
    integrable_id_of_mem_admissibleMeasures hp
  have hcoord : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p := hproj_int hid
  have hsub : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - x 0) p :=
    hcoord.sub (integrable_const (x 0))
  have hsub_mean : ∫ y, (y 0 - x 0) ∂p = 0 := by
    rw [integral_sub hcoord (integrable_const _), hproj_val hid, hp.2.2.2, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hgrad0 : ∀ y, (gradient ceF y) 0 = ceF1Deriv (y 0) := fun y ↦ by rw [gradient_ceF_eq]; simp
  have hgrad_int : Integrable (fun y ↦ ceF1Deriv (y 0)) p := by
    simpa [hgrad0] using hproj_int hp.2.2.1
  have hnorm_grad : |∫ y, ceF1Deriv (y 0) ∂p| = ‖∫ y, gradient ceF y ∂p‖ := by
    have heq : (∫ y, gradient ceF y ∂p) 0 = ∫ y, ceF1Deriv (y 0) ∂p := by
      simpa [hgrad0] using (hproj_val hp.2.2.1).symm
    rw [← heq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)]
  let rem : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ ceF1Deriv (x 0) + ceF1Deriv2 (x 0) * (y 0 - x 0) - ceF1Deriv (y 0)
  have hrem_int : Integrable rem p := ((integrable_const _).add (hsub.const_mul _)).sub hgrad_int
  have hconst_id : ceF1Deriv (x 0) = ∫ y, ceF1Deriv (y 0) ∂p + ∫ y, rem y ∂p := by
    rw [← integral_add hgrad_int hrem_int,
      show (fun y ↦ ceF1Deriv (y 0) + rem y) = fun y ↦ ceF1Deriv (x 0) + ceF1Deriv2 (x 0) *
        (y 0 - x 0) by funext y; dsimp [rem]; ring,
      integral_add (integrable_const _) (hsub.const_mul _), integral_const_mul, hsub_mean,
      mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hrem_le : ∫ y, |rem y| ∂p ≤ ∫ y, ‖y - x‖ ^ 2 ∂p :=
    integral_mono hrem_int.norm hp.2.1 fun y ↦ by
      rw [show ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs],
        show rem y = -(ceF1Deriv (y 0) - ceF1Deriv (x 0) - ceF1Deriv2 (x 0) * (y 0 - x 0)) by
          dsimp [rem]; ring, abs_neg]
      exact abs_ceF1Deriv_taylor_le (x 0) (y 0)
  have htri : |∫ y, rem y ∂p| ≤ ∫ y, |rem y| ∂p := norm_integral_le_integral_norm rem
  calc |ceF1Deriv (x 0)| = |∫ y, ceF1Deriv (y 0) ∂p + ∫ y, rem y ∂p| := by rw [← hconst_id]
    _ ≤ |∫ y, ceF1Deriv (y 0) ∂p| + |∫ y, rem y ∂p| := abs_add_le _ _
    _ ≤ ‖∫ y, gradient ceF y ∂p‖ + 1 * ∫ y, ‖y - x‖ ^ 2 ∂p := by rw [hnorm_grad, one_mul]; linarith

/-- `ceF` and `ceStoGrad` satisfy `Assump` with `x₀ = 0`, `ν = Measure.dirac ()`, `G = ceG`,
and `σ = ceSigma`. -/
theorem ceAssump : Assump ceF 0 ceStoGrad (Measure.dirac ()) ceG ceSigma where
  isProb := inferInstance
  differentiable := differentiable_ceF
  bddBelow := ⟨-(ceN : ℝ), forall_mem_range.2 fun x ↦ neg_ceN_le_ceF1 (x 0)⟩
  wellBehaved := wellBehaved_of_continuous_grad differentiable_ceF continuous_gradient_ceF
  gradNorm_nonneg := by rw [ceG_eq]; norm_num
  gradNorm_le x := by
    rw [gradient_ceF_eq, norm_smul, Real.norm_eq_abs]; simpa using abs_ceF1Deriv_le_ceG (x 0)
  measurable_stoGrad := continuous_gradient_ceF.measurable.comp measurable_fst
  sigma_nonneg := by unfold ceSigma; norm_num
  memLp_stoGrad_sub x := by simp [ceStoGrad]
  integral_stoGrad x := by simp [ceStoGrad]
  integral_norm_sq_sub_le x := by simp [ceStoGrad, sq_nonneg]

/-- `ceF` and `ceStoGrad` satisfy `AssumpCoordinate` with `Gvec = single 0 ceG`,
`σvec = single 0 ceSigma`. -/
theorem ceAssumpCoordinate : AssumpCoordinate ceF 0 ceStoGrad (Measure.dirac ())
    (EuclideanSpace.single 0 ceG) (EuclideanSpace.single 0 ceSigma) where
  isProb := inferInstance
  differentiable := differentiable_ceF
  bddBelow := ceAssump.bddBelow
  wellBehaved := ceAssump.wellBehaved
  gradCoord_nonneg i := by fin_cases i; simp [EuclideanSpace.single, ceG_eq]; norm_num
  gradCoord_le x i := by
    fin_cases i
    simp [EuclideanSpace.single, gradient_ceF_eq, abs_ceF1Deriv_le_ceG]
  measurable_stoGrad := ceAssump.measurable_stoGrad
  sigmaCoord_nonneg i := by
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, EuclideanSpace.single, PiLp.single_eq_same]
    unfold ceSigma; norm_num
  memLp_stoGrad_sub := ceAssump.memLp_stoGrad_sub
  integral_stoGrad_coord x i := by fin_cases i; simp [ceStoGrad]
  integral_sq_sub_coord_le x i := by
    fin_cases i; simp [ceStoGrad, EuclideanSpace.single, sq_nonneg]

/-- Exact suboptimality gap `ceAssump.delta = (ceN : ℝ)`. -/
theorem ceAssump_delta : ceAssump.delta = (ceN : ℝ) := by
  rw [Assump.delta_def]
  have hinf : sInf (Set.range ceF) = -(ceN : ℝ) :=
    le_antisymm (csInf_le ceAssump.bddBelow ⟨EuclideanSpace.single 0 (ceM + ceL), by
        simpa [ceF] using ceF1_ceM_add_ceL⟩)
      (le_csInf ⟨ceF 0, Set.mem_range_self 0⟩ (forall_mem_range.2 fun x ↦ neg_ceN_le_ceF1 (x 0)))
  rw [show ceF 0 = 0 by simp [ceF, ceF1], hinf]; ring

/-- Exact suboptimality gap `ceAssumpCoordinate.delta = (ceN : ℝ)`. -/
theorem ceAssumpCoordinate_delta : ceAssumpCoordinate.delta = (ceN : ℝ) :=
  ceAssump_delta

/-- The integer horizon `ceT` equals the exact formula in `\label{thm:global}` and
`\label{thm:coordinate}` at `d = 1`. -/
theorem ceT_eq_paper_formula :
    (ceT : ℝ) = (1 - ceBeta)⁻¹ *
      max (4 * ceAssump.delta * Real.sqrt 1 / (1 * Real.sqrt 1)) (12 * ceC / 1) := by
  rw [ceAssump_delta, ceOneSubBeta, Real.sqrt_one, ceTheta_eq, ceT_cast, ceN_cast, ceC_eq,
    max_eq_left (by norm_num)]; norm_num

end CounterexampleObjective

end Papers.arxiv_2405_18199

end

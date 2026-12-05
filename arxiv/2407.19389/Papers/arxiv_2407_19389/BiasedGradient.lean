module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v1),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.SubmodelMasks
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

/-!
# Straight-Through Estimation and Threshold-Controlled Biased Gradient Descent

Formalization of the Straight-Through Estimation (STE) surrogate derivation (`Appendix B`,
`\label{apdx:derivation}`, Eqs. (6)–(11)) and the Threshold-Controlled Biased Gradient Descent
(`TCB-GD`) operator (`Section 4.1`, Eq. (3)) together with client local update trajectories
(`Algorithm 1`).

## Main declarations

- **STE soft mask surrogate & calculus**: `Papers.«arxiv-2407.19389».steProb`,
  `Papers.«arxiv-2407.19389».steProb_nonneg`, `Papers.«arxiv-2407.19389».steProb_le_one`,
  `Papers.«arxiv-2407.19389».steMaskDeriv`,
  `Papers.«arxiv-2407.19389».hasDerivAt_steProb_of_lt`,
  `Papers.«arxiv-2407.19389».hasDerivAt_steProb_of_gt`,
  `Papers.«arxiv-2407.19389».hasDerivWithinAt_steProb_of_ge`,
  `Papers.«arxiv-2407.19389».ste_product_rule_identity`.
- **TCB-GD biased multiplier & gradient operator**: `Papers.«arxiv-2407.19389».steBiasFactor`,
  `Papers.«arxiv-2407.19389».one_le_steBiasFactor`,
  `Papers.«arxiv-2407.19389».steBiasFactor_le_three_halves`,
  `Papers.«arxiv-2407.19389».tcbGrad`, `Papers.«arxiv-2407.19389».tcbGrad_def`,
  `Papers.«arxiv-2407.19389».tcbGrad_apply`,
  `Papers.«arxiv-2407.19389».tcbGrad_eq_zero_of_mask_zero`,
  `Papers.«arxiv-2407.19389».tcbGrad_eq_of_mask_one`.
- **Client local update trajectories**: `Papers.«arxiv-2407.19389».localUpdateStep`,
  `Papers.«arxiv-2407.19389».localUpdateSeq`,
  `Papers.«arxiv-2407.19389».localUpdateSeq_zero`,
  `Papers.«arxiv-2407.19389».localUpdateSeq_succ`,
  `Papers.«arxiv-2407.19389».localUpdateSeq_sub_init_eq_sum`,
  `Papers.«arxiv-2407.19389».localUpdateSeq_inactive_eq_zero`,
  `Papers.«arxiv-2407.19389».tcbGrad_localUpdateSeq_hadamard_thresholdMask_eq`,
  `Papers.«arxiv-2407.19389».localUpdateSeq_hadamard_thresholdMask_sub_eq`.

## Source correspondence

Formalizes the STE gradient derivation and local update rules from
`arXiv:2407.19389v1`:
- `main/algo.tex` Section 4.1 (`\label{eq:bp}`, Eq. (3)): `steProb`, `steBiasFactor`, `tcbGrad`.
- `main/algo.tex` Section 4.2 (`\label{algo}`, Algorithm 1, lines 5–10): `localUpdateStep`,
  `localUpdateSeq`, `tcbGrad_localUpdateSeq_hadamard_thresholdMask_eq`,
  `localUpdateSeq_hadamard_thresholdMask_sub_eq`.
- `appendix/proof.tex` Appendix B (`\label{apdx:derivation}`, Eqs. (6)–(11)): `steMaskDeriv`,
  `hasDerivAt_steProb_of_lt`, `hasDerivAt_steProb_of_gt`, `hasDerivWithinAt_steProb_of_ge`,
  `ste_product_rule_identity`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2407_19389

/-! ### Straight-Through Estimation (STE) surrogate and calculus derivation -/

section STEDerivation

/-- Soft STE inclusion probability `clip((|u| - θ) / (|u| + θ), 0, 1)`. -/
def steProb (θ u : ℝ) : ℝ :=
  max 0 (min 1 ((|u| - θ) / (|u| + θ)))

/-- Definitional unfolding of `steProb`. -/
theorem steProb_def (θ u : ℝ) :
    steProb θ u = max 0 (min 1 ((|u| - θ) / (|u| + θ))) := rfl

/-- `steProb θ u` is always nonnegative. -/
@[simp]
theorem steProb_nonneg (θ u : ℝ) : 0 ≤ steProb θ u :=
  le_max_left 0 _

/-- `steProb θ u` is always bounded above by `1`. -/
@[simp]
theorem steProb_le_one (θ u : ℝ) : steProb θ u ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

/-- When `0 < θ` and `|u| ≤ θ`, `steProb θ u = 0`. -/
theorem steProb_eq_zero_of_abs_le {θ u : ℝ} (hθ : 0 < θ) (hu : |u| ≤ θ) :
    steProb θ u = 0 := by
  rw [steProb_def]
  have hden : 0 < |u| + θ := by positivity
  have hdiv : (|u| - θ) / (|u| + θ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hden.le
  rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

/-- When `0 < θ` and `θ ≤ |u|`, `steProb θ u = (|u| - θ) / (|u| + θ)`. -/
theorem steProb_eq_div_of_le_abs {θ u : ℝ} (hθ : 0 < θ) (hu : θ ≤ |u|) :
    steProb θ u = (|u| - θ) / (|u| + θ) := by
  rw [steProb_def]
  have hden : 0 < |u| + θ := by positivity
  have h0 : 0 ≤ (|u| - θ) / (|u| + θ) :=
    div_nonneg (sub_nonneg.mpr hu) hden.le
  have h1 : (|u| - θ) / (|u| + θ) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  rw [min_eq_right h1, max_eq_right h0]

/-- Biased gradient amplification factor `1 + 2 |u| θ / (|u| + θ)^2`. -/
def steBiasFactor (θ u : ℝ) : ℝ :=
  1 + 2 * |u| * θ / (|u| + θ) ^ 2

/-- Definitional unfolding of `steBiasFactor`. -/
theorem steBiasFactor_def (θ u : ℝ) :
    steBiasFactor θ u = 1 + 2 * |u| * θ / (|u| + θ) ^ 2 := rfl

/-- When `θ = 0`, `steBiasFactor 0 u = 1`. -/
@[simp]
theorem steBiasFactor_zero (u : ℝ) : steBiasFactor 0 u = 1 := by
  simp [steBiasFactor_def]

/-- For `0 ≤ θ`, the biased multiplier satisfies `1 ≤ steBiasFactor θ u`. -/
theorem one_le_steBiasFactor {θ : ℝ} (hθ : 0 ≤ θ) (u : ℝ) :
    1 ≤ steBiasFactor θ u := by
  rw [steBiasFactor_def]
  have hnum : 0 ≤ 2 * |u| * θ := by positivity
  have hden : 0 ≤ (|u| + θ) ^ 2 := sq_nonneg _
  linarith [div_nonneg hnum hden]

/-- The biased multiplier satisfies `steBiasFactor θ u ≤ 3 / 2` for all `θ, u : ℝ`. -/
theorem steBiasFactor_le_three_halves (θ u : ℝ) :
    steBiasFactor θ u ≤ 3 / 2 := by
  rw [steBiasFactor_def]
  by_cases hzero : |u| + θ = 0
  · simp [hzero]
    norm_num
  · have hpos : 0 < (|u| + θ) ^ 2 := sq_pos_iff.mpr hzero
    have hdiv : 2 * |u| * θ / (|u| + θ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos zero_lt_two]
      nlinarith [sq_nonneg (|u| - θ)]
    linarith

/-- Straight-through mask derivative `∂ℳ / ∂u` on the active region `{u : ℝ | θ ≤ |u|}`
when `0 < θ`. -/
def steMaskDeriv (θ u : ℝ) : ℝ :=
  if θ ≤ |u| ∧ 0 < θ then Real.sign u * (2 * θ / (|u| + θ) ^ 2) else 0

/-- Definitional unfolding of `steMaskDeriv`. -/
theorem steMaskDeriv_def (θ u : ℝ) :
    steMaskDeriv θ u =
      if θ ≤ |u| ∧ 0 < θ then Real.sign u * (2 * θ / (|u| + θ) ^ 2) else 0 := rfl

/-- When `|u| < θ` (with `0 < θ`), `steProb θ` is locally constant `0` with derivative `0`. -/
theorem hasDerivAt_steProb_of_lt {θ u : ℝ} (hθ : 0 < θ) (hu : |u| < θ) :
    HasDerivAt (steProb θ) 0 u := by
  have hev : steProb θ =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
    have hmem : {v : ℝ | |v| < θ} ∈ nhds u :=
      IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hu
    filter_upwards [hmem] with v hv
    exact steProb_eq_zero_of_abs_le hθ hv.le
  exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_abs_sub_div_add {θ u : ℝ} (hθ : 0 < θ) (hu : u ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ (|v| - θ) / (|v| + θ))
      (Real.sign u * (2 * θ / (|u| + θ) ^ 2)) u := by
  have habs : HasDerivAt abs (Real.sign u) u := by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg]
      exact hasDerivAt_abs_neg hneg
    · exact False.elim (hu rfl)
    · rw [Real.sign_of_pos hpos]
      exact hasDerivAt_abs_pos hpos
  have hden : |u| + θ ≠ 0 := by positivity
  have hnum : HasDerivAt (fun v : ℝ ↦ |v| - θ) (Real.sign u) u := habs.sub_const θ
  have hdenom : HasDerivAt (fun v : ℝ ↦ |v| + θ) (Real.sign u) u := habs.add_const θ
  have hdiv := hnum.div hdenom hden
  refine hdiv.congr_deriv ?_
  ring

/-- When `0 < θ` and `θ < |u|`, `steProb θ` is differentiable at `u` with derivative
`Real.sign u * (2 * θ / (|u| + θ) ^ 2)`. -/
theorem hasDerivAt_steProb_of_gt {θ u : ℝ} (hθ : 0 < θ) (hu : θ < |u|) :
    HasDerivAt (steProb θ) (Real.sign u * (2 * θ / (|u| + θ) ^ 2)) u := by
  have hu_ne : u ≠ 0 := abs_pos.mp (hθ.trans hu)
  have hev : steProb θ =ᶠ[nhds u] fun v : ℝ ↦ (|v| - θ) / (|v| + θ) := by
    have hmem : {v : ℝ | θ < |v|} ∈ nhds u :=
      IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hu
    filter_upwards [hmem] with v hv
    exact steProb_eq_div_of_le_abs hθ hv.le
  exact (hasDerivAt_abs_sub_div_add hθ hu_ne).congr_of_eventuallyEq hev

/-- On the active region `{v : ℝ | θ ≤ |v|}` (`0 < θ`), `steProb θ` has within-derivative
`Real.sign u * (2 * θ / (|u| + θ) ^ 2)` even at the boundary `|u| = θ`. -/
theorem hasDerivWithinAt_steProb_of_ge {θ u : ℝ} (hθ : 0 < θ) (hu : θ ≤ |u|) :
    HasDerivWithinAt (steProb θ) (Real.sign u * (2 * θ / (|u| + θ) ^ 2))
      {v : ℝ | θ ≤ |v|} u := by
  have hu_ne : u ≠ 0 := abs_pos.mp (hθ.trans_le hu)
  have hev : steProb θ =ᶠ[nhdsWithin u {v : ℝ | θ ≤ |v|}]
      fun v : ℝ ↦ (|v| - θ) / (|v| + θ) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact steProb_eq_div_of_le_abs hθ hv
  exact (hasDerivAt_abs_sub_div_add hθ hu_ne).hasDerivWithinAt.congr_of_eventuallyEq hev
    (steProb_eq_div_of_le_abs hθ hu)

/-- STE product-rule identity for `0 ≤ θ`:
`1_{|u| ≥ θ} + u * steMaskDeriv θ u = 1_{|u| ≥ θ} * (1 + 2 |u| θ / (|u| + θ)^2)`. -/
theorem ste_product_rule_identity {θ : ℝ} (hθ : 0 ≤ θ) (u : ℝ) :
    (if θ ≤ |u| then (1 : ℝ) else 0) + u * steMaskDeriv θ u =
      (if θ ≤ |u| then (1 : ℝ) else 0) * steBiasFactor θ u := by
  rw [steMaskDeriv_def, steBiasFactor_def]
  by_cases hu : θ ≤ |u|
  · rcases hθ.eq_or_lt with rfl | hθ_pos
    · simp
    · have hu_ne : u ≠ 0 := abs_pos.mp (hθ_pos.trans_le hu)
      have hsign : u * Real.sign u = |u| := by
        rcases lt_trichotomy u 0 with hneg | rfl | hpos
        · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
          ring
        · exact False.elim (hu_ne rfl)
        · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
          ring
      simp only [hu, hθ_pos, and_self, ↓reduceIte, one_mul]
      calc 1 + u * (Real.sign u * (2 * θ / (|u| + θ) ^ 2))
          = 1 + (u * Real.sign u) * (2 * θ / (|u| + θ) ^ 2) := by ring
        _ = 1 + 2 * |u| * θ / (|u| + θ) ^ 2 := by rw [hsign]; ring
  · simp [hu]

end STEDerivation

/-! ### TCB-GD gradient operator and client local update sequence -/

section TCBGD

variable {ι : Type*}

/-- Threshold-Controlled Biased Gradient Descent (`TCB-GD`) gradient operator:
`∇_x F_i(x ⊙ ℳ(x)) = ∇F_i(x ⊙ ℳ(x)) ⊙ ℳ(x) ⊙ (1 + 2 |x| θ / (|x| + θ)^2)`. -/
def tcbGrad (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ g (hadamard x (M x)) j * M x j * steBiasFactor θ (x j)

/-- Definitional unfolding of `tcbGrad`. -/
theorem tcbGrad_def (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    tcbGrad g M θ x =
      WithLp.toLp 2 fun j ↦ g (hadamard x (M x)) j * M x j * steBiasFactor θ (x j) := rfl

/-- Coordinate evaluation of `tcbGrad`. -/
@[simp, grind =]
theorem tcbGrad_apply (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    tcbGrad g M θ x j = g (hadamard x (M x)) j * M x j * steBiasFactor θ (x j) := rfl

/-- Threshold-controlled vanishing: whenever `M x j = 0`, `tcbGrad g M θ x j = 0`. -/
theorem tcbGrad_eq_zero_of_mask_zero (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ℝ)
    {x : EuclideanSpace ℝ ι} {j : ι} (hj : M x j = 0) :
    tcbGrad g M θ x j = 0 := by
  simp [tcbGrad_apply, hj]

/-- When `θ = 0` and the mask is identically `1`, `tcbGrad g M 0 x` reduces to `g x`. -/
theorem tcbGrad_eq_of_mask_one (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι}
    (hones : ∀ j, M x j = 1) :
    tcbGrad g M 0 x = g x := by
  ext j
  have hhad : hadamard x (M x) = x := by
    ext k
    simp [hones k]
  simp [tcbGrad_apply, hhad, hones j]

/-- Single local gradient-descent step `x - η_l • tcbGrad g M θ x`. -/
def localUpdateStep (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - ηl • tcbGrad g M θ x

/-- Definitional unfolding of `localUpdateStep`. -/
theorem localUpdateStep_def (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (x : EuclideanSpace ℝ ι) :
    localUpdateStep g M θ ηl x = x - ηl • tcbGrad g M θ x := rfl

/-- Client local update sequence generated by iterating `localUpdateStep` from `xInit`. -/
def localUpdateSeq (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (xInit : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => xInit
  | k + 1 => localUpdateStep g M θ ηl (localUpdateSeq g M θ ηl xInit k)

/-- Initial iterate `k = 0` of `localUpdateSeq`. -/
@[simp]
theorem localUpdateSeq_zero (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (xInit : EuclideanSpace ℝ ι) :
    localUpdateSeq g M θ ηl xInit 0 = xInit := rfl

/-- Recursive step `k + 1` of `localUpdateSeq`. -/
@[simp]
theorem localUpdateSeq_succ (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (xInit : EuclideanSpace ℝ ι) (k : ℕ) :
    localUpdateSeq g M θ ηl xInit (k + 1) =
      localUpdateSeq g M θ ηl xInit k -
        ηl • tcbGrad g M θ (localUpdateSeq g M θ ηl xInit k) := rfl

/-- Telescoping sum representation of the `k`-step local parameter drift `x_{i,k}^t - x_{i,0}^t`. -/
theorem localUpdateSeq_sub_init_eq_sum (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (xInit : EuclideanSpace ℝ ι) (k : ℕ) :
    localUpdateSeq g M θ ηl xInit k - xInit =
      -ηl • ∑ s ∈ Finset.range k, tcbGrad g M θ (localUpdateSeq g M θ ηl xInit s) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [localUpdateSeq_succ, Finset.sum_range_succ, neg_smul, smul_add, neg_add]
      rw [show localUpdateSeq g M θ ηl xInit k -
          ηl • tcbGrad g M θ (localUpdateSeq g M θ ηl xInit k) - xInit =
        (localUpdateSeq g M θ ηl xInit k - xInit) -
          ηl • tcbGrad g M θ (localUpdateSeq g M θ ηl xInit k) by abel, ih, neg_smul]
      abel

/-- Threshold-controlled invariance: if a coordinate `j` starts at `0` in `xInit` and `M z j = 0`
whenever `z j = 0`, then `localUpdateSeq g M θ ηl xInit k j = 0` for all `k`. -/
theorem localUpdateSeq_inactive_eq_zero (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ ηl : ℝ)
    (xInit : EuclideanSpace ℝ ι) {j : ι} (hinit : xInit j = 0)
    (hmask : ∀ z : EuclideanSpace ℝ ι, z j = 0 → M z j = 0) (k : ℕ) :
    localUpdateSeq g M θ ηl xInit k j = 0 := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
      rw [localUpdateSeq_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        tcbGrad_eq_zero_of_mask_zero g M θ (hmask _ ih), mul_zero, sub_zero, ih]

private lemma tcbGrad_thresholdMask_eq_of_coords
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {θ : ℝ} (hθ : 0 < θ)
    (x y z : EuclideanSpace ℝ ι)
    (hcoord : ∀ j : ι, (θ ≤ |x j| → y j = z j) ∧ (|x j| < θ → y j = 0 ∧ z j = x j)) :
    tcbGrad g (thresholdMask θ) θ y = tcbGrad g (thresholdMask θ) θ z := by
  have hhad : hadamard y (thresholdMask θ y) = hadamard z (thresholdMask θ z) := by
    ext j
    rw [hadamard_apply, hadamard_apply, thresholdMask_apply, thresholdMask_apply]
    rcases le_or_gt θ |x j| with hge | hlt
    · rw [(hcoord j).1 hge]
    · obtain ⟨hy0, hzx⟩ := (hcoord j).2 hlt
      have hz_not : ¬ θ ≤ |x j| := not_le.mpr hlt
      simp [hy0, hzx, hz_not]
  ext j
  rw [tcbGrad_apply, tcbGrad_apply, hhad, thresholdMask_apply, thresholdMask_apply]
  rcases le_or_gt θ |x j| with hge | hlt
  · rw [(hcoord j).1 hge]
  · obtain ⟨hy0, hzx⟩ := (hcoord j).2 hlt
    have hy_not : ¬ θ ≤ (0 : ℝ) := not_le.mpr hθ
    have hz_not : ¬ θ ≤ |x j| := not_le.mpr hlt
    simp [hy0, hzx, hy_not, hz_not]

private lemma localUpdateSeq_hadamard_thresholdMask_coords
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {θ : ℝ} (hθ : 0 < θ) (ηl : ℝ)
    (x : EuclideanSpace ℝ ι) (k : ℕ) :
    ∀ j : ι,
      (θ ≤ |x j| →
        localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k j =
          localUpdateSeq g (thresholdMask θ) θ ηl x k j) ∧
      (|x j| < θ →
        localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k j = 0 ∧
          localUpdateSeq g (thresholdMask θ) θ ηl x k j = x j) := by
  induction k with
  | zero =>
      intro j
      refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
      · simp [localUpdateSeq_zero, hadamard_apply, thresholdMask_apply, hge]
      · have hnot : ¬ θ ≤ |x j| := not_le.mpr hlt
        simp [localUpdateSeq_zero, hadamard_apply, thresholdMask_apply, hnot]
  | succ k ih =>
      have hgrad :=
        tcbGrad_thresholdMask_eq_of_coords g hθ x
          (localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k)
          (localUpdateSeq g (thresholdMask θ) θ ηl x k) ih
      intro j
      refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
      · rw [localUpdateSeq_succ, localUpdateSeq_succ, PiLp.sub_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.smul_apply, (ih j).1 hge, hgrad]
      · obtain ⟨hy0, hzx⟩ := (ih j).2 hlt
        have hy_not : ¬ θ ≤ (0 : ℝ) := not_le.mpr hθ
        have hz_not : ¬ θ ≤ |x j| := not_le.mpr hlt
        have hgy :
            tcbGrad g (thresholdMask θ) θ
              (localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k) j =
              0 :=
          tcbGrad_eq_zero_of_mask_zero g (thresholdMask θ) θ
            (by simp [thresholdMask_apply, hy0, hy_not])
        have hgz :
            tcbGrad g (thresholdMask θ) θ
              (localUpdateSeq g (thresholdMask θ) θ ηl x k) j = 0 :=
          tcbGrad_eq_zero_of_mask_zero g (thresholdMask θ) θ
            (by simp [thresholdMask_apply, hzx, hz_not])
        constructor
        · rw [localUpdateSeq_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hy0, hgy,
            mul_zero, sub_zero]
        · rw [localUpdateSeq_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hzx, hgz,
            mul_zero, sub_zero]

/-- For `0 ≤ θ`, evaluating `tcbGrad` with `thresholdMask θ` along the local update sequence
initialized at `x ⊙ thresholdMask θ x` coincides at every step `k` with evaluating it along the
sequence initialized at `x`. -/
theorem tcbGrad_localUpdateSeq_hadamard_thresholdMask_eq
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {θ : ℝ} (hθ : 0 ≤ θ) (ηl : ℝ)
    (x : EuclideanSpace ℝ ι) (k : ℕ) :
    tcbGrad g (thresholdMask θ) θ
        (localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k) =
      tcbGrad g (thresholdMask θ) θ (localUpdateSeq g (thresholdMask θ) θ ηl x k) := by
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · have hinit : hadamard x (thresholdMask 0 x) = x := by
      ext j
      simp [hadamard_apply, thresholdMask_apply, abs_nonneg (x j)]
    rw [hinit]
  · exact tcbGrad_thresholdMask_eq_of_coords g hθ_pos x _ _
      (localUpdateSeq_hadamard_thresholdMask_coords g hθ_pos ηl x k)

/-- For `0 ≤ θ`, the `k`-step parameter drift `x_k - x_0` under `thresholdMask θ` is invariant
between initializing at `x ⊙ thresholdMask θ x` and initializing at `x`. -/
theorem localUpdateSeq_hadamard_thresholdMask_sub_eq
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {θ : ℝ} (hθ : 0 ≤ θ) (ηl : ℝ)
    (x : EuclideanSpace ℝ ι) (k : ℕ) :
    localUpdateSeq g (thresholdMask θ) θ ηl (hadamard x (thresholdMask θ x)) k -
        hadamard x (thresholdMask θ x) =
      localUpdateSeq g (thresholdMask θ) θ ηl x k - x := by
  rw [localUpdateSeq_sub_init_eq_sum, localUpdateSeq_sub_init_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact tcbGrad_localUpdateSeq_hadamard_thresholdMask_eq g hθ ηl x s

end TCBGD

end Papers.arxiv_2407_19389

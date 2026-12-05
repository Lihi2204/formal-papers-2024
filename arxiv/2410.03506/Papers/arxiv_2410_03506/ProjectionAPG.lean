module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2410_03506.OptDefs
public import Papers.arxiv_2410_03506.ProblemFormulation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Projections, Canonical Projection Bridges, and APG Update Dynamics

This module formalizes Subsection III-A.2 (closed-form projections onto $\widehat{\mathcal{C}}$)
and the Nesterov momentum, non-monotone relaxation average, and fallback selection dynamics
(Equations (40)–(50)) of `arXiv:2410.03506v1`, together with bridges to
`BoxProjection.extendedEuclideanBoxProj`, `GameTheory.hilbertProjection`, and
`TauCeti.nesterovWeight`.

## Main declarations

- Vector & box bridges: `posPartVec_*`, `capOneVec_*`, `capOneVec_eq_extendedEuclideanBoxProj`,
  `capOneVec_posPartVec_eq_extendedEuclideanBoxProj`, `vecNormSq_*`, `vecNorm_*`.
- AP projections (Eqs. (39)–(42)): `projThetaAP_*`, `projZAP_{bounds,capacity,idempotent}`,
  `projZAP_radial_eq_extendedEuclideanBoxProj`,
  `projZAP_is_euclidean_projection_of_{radial_,}le_one`, `projZAP_suboptimal_counterexample`.
- `GameTheory.hilbertProjection` bridges:
  `projAPGPoint_{mem_feasibleSetC,eq_self_of_mem,idempotent}`,
  `projAPGPoint_eq_hilbertProjection_of_{radial_,}le_one`,
  `projAPGPoint_ne_hilbertProjection_counterexample`.
- Nesterov & relaxation dynamics (Eqs. (44)–(50)): `nesterovMomentumNext_sq_sub`,
  `nesterovMomentumSeq_succ_eq_nesterovWeight`, `isNesterovWeightSeq_nesterovMomentumSeq_succ`,
  `half_add_two_le_nesterovMomentumSeq_succ`, `nesterovMomentumSeq_{pos,lower_bound}`,
  `apgRelaxWeightSeq_*`, `apgRelaxAvgClosed_*`, `apgRelaxAvgPaperNext_ne_apgRelaxAvgClosed_witness`,
  `apgFallbackSelect_*`, `apgNextIterate_{mem_feasible,objective_bound}`.

## Source correspondence

- `Globecom.tex`, lines 702–809 (`arXiv:2410.03506v1`): Equations (39)–(50) and Algorithm 1.

## Formalization notes

- Equation (42): radial scaling + clipping is exact when the radially scaled point lies in
  $[0, 1]^{U+M}$ (in particular for $K_{\max} \le 1$), but can be suboptimal for $K_{\max} > 1$
  (`projZAP_suboptimal_counterexample`).
- Equation (47): Equation (46) satisfies `apgRelaxAvgExactNext` with
  $g(\boldsymbol{\vartheta}^{(\kappa+1)})$ (`apgRelaxAvgClosed_succ`), whereas Equation (47) writes
  $g(\boldsymbol{\vartheta}^{(o)})$ (`apgRelaxAvgPaperNext_ne_apgRelaxAvgClosed_witness`).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators InnerProductSpace

/-! ### Vector Clipping, Box Projection, and Euclidean Norm Primitives -/

section VectorPrimitives

lemma posPartVec_nonneg {ι : Type*} (r : ι → ℝ) (i : ι) : 0 ≤ posPartVec r i := by
  rw [posPartVec_apply]; exact le_max_left 0 (r i)

lemma posPartVec_eq_self_of_nonneg {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    posPartVec r = r := by ext i; rw [posPartVec_apply, max_eq_right (hr i)]

lemma capOneVec_le_one {ι : Type*} (r : ι → ℝ) (i : ι) : capOneVec r i ≤ 1 := by
  rw [capOneVec_apply]; exact min_le_left 1 (r i)

lemma capOneVec_nonneg_of_nonneg {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) :
    0 ≤ capOneVec r i := by rw [capOneVec_apply]; exact le_min zero_le_one (hr i)

lemma capOneVec_eq_self_of_le_one {ι : Type*} {r : ι → ℝ} (hr : ∀ i, r i ≤ 1) :
    capOneVec r = r := by ext i; rw [capOneVec_apply, min_eq_right (hr i)]

/-- On any non-negative vector, `capOneVec` agrees with the unit-box projection
`BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))` on
`EuclideanSpace ℝ ι`. -/
theorem capOneVec_eq_extendedEuclideanBoxProj {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    WithLp.toLp 2 (capOneVec r) =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
        (WithLp.toLp 2 r) := by
  ext i
  rw [PiLp.toLp_apply, capOneVec_apply, BoxProjection.extendedEuclideanBoxProj_apply,
    PiLp.toLp_apply, ← EReal.coe_zero, ← EReal.coe_one,
    BoxProjection.extendedScalarBoxProj_coe_coe, min_comm, max_eq_left (le_min (hr i) zero_le_one)]

/-- `capOneVec (posPartVec r)` agrees with
`BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))` on
`EuclideanSpace ℝ ι`. -/
theorem capOneVec_posPartVec_eq_extendedEuclideanBoxProj {ι : Type*} (r : ι → ℝ) :
    WithLp.toLp 2 (capOneVec (posPartVec r)) =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
        (WithLp.toLp 2 r) := by
  ext i
  rw [PiLp.toLp_apply, capOneVec_apply, posPartVec_apply,
    BoxProjection.extendedEuclideanBoxProj_apply, PiLp.toLp_apply, ← EReal.coe_zero,
    ← EReal.coe_one, BoxProjection.extendedScalarBoxProj_coe_coe]
  rcases le_total (r i) 0 with h0 | h0
  · rw [max_eq_left h0, min_eq_right zero_le_one, min_eq_left (h0.trans zero_le_one),
      max_eq_right h0]
  · rw [max_eq_right h0, min_comm, max_eq_left (le_min h0 zero_le_one)]

private lemma sq_le_sq_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by nlinarith

variable {ι : Type*} [Fintype ι]

lemma vecNormSq_nonneg (r : ι → ℝ) : 0 ≤ vecNormSq r := by
  rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vecNorm_nonneg (r : ι → ℝ) : 0 ≤ vecNorm r := by
  rw [vecNorm_def]; exact Real.sqrt_nonneg _

lemma vecNorm_sq (r : ι → ℝ) : (vecNorm r) ^ 2 = vecNormSq r := by
  rw [vecNorm_def, vecNormSq_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma vecNormSq_smul (c : ℝ) (r : ι → ℝ) :
    vecNormSq (fun i ↦ c * r i) = c ^ 2 * vecNormSq r := by
  simp only [vecNormSq_def]
  rw [show (∑ i : ι, (c * r i) ^ 2) = ∑ i : ι, c ^ 2 * r i ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum]

lemma vecNormSq_eq_norm_sq (r : ι → ℝ) :
    vecNormSq r = ‖(WithLp.toLp 2 r : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [vecNormSq_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

lemma vecNorm_eq_norm (r : ι → ℝ) :
    vecNorm r = ‖(WithLp.toLp 2 r : EuclideanSpace ℝ ι)‖ := by
  rw [vecNorm_def, ← vecNormSq_def, vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end VectorPrimitives

/-! ### Subsection III-A.2: Closed-Form Projections onto $\widehat{\mathcal{C}}$ -/

section Projections

variable {ι : Type*} [Fintype ι]

private lemma radial_posPart_normSq_le {R : ℝ} (hR : 0 < R) (r : ι → ℝ) :
    vecNormSq (fun i ↦ (R / max R (vecNorm (posPartVec r))) * posPartVec r i) ≤ R ^ 2 := by
  set r_pos := posPartVec r
  set M_val := max R (vecNorm r_pos)
  have hM : 0 < M_val := lt_of_lt_of_le hR (le_max_left _ _)
  rw [vecNormSq_smul, ← vecNorm_sq r_pos,
    show (R / M_val) ^ 2 * (vecNorm r_pos) ^ 2 = (R * (vecNorm r_pos / M_val)) ^ 2 by ring]
  have h_ratio_le : vecNorm r_pos / M_val ≤ 1 := (div_le_one hM).mpr (le_max_right R _)
  exact sq_le_sq_of_nonneg_le (mul_nonneg hR.le (div_nonneg (vecNorm_nonneg r_pos) hM.le))
    (by nlinarith)

/-- Every component of `projThetaAP L r` is non-negative (Equation (41)). -/
theorem projThetaAP_nonneg {L : ℝ} (hL : 0 < L) (r : ι → ℝ) (i : ι) :
    0 ≤ projThetaAP L r i := by
  rw [projThetaAP_apply]
  have hR : 0 < 1 / Real.sqrt L := one_div_pos.mpr (Real.sqrt_pos.mpr hL)
  have hmax : 0 < max (1 / Real.sqrt L) (vecNorm (posPartVec r)) :=
    lt_of_lt_of_le hR (le_max_left _ _)
  exact mul_nonneg (div_nonneg hR.le hmax.le) (posPartVec_nonneg r i)

/-- `projThetaAP L r` satisfies the per-AP transmit power constraint
$L \|\boldsymbol{\theta}_n\|^2 \le 1$ (Equations (16d) and (41)). -/
theorem projThetaAP_power_le_one {L : ℝ} (hL : 0 < L) (r : ι → ℝ) :
    L * vecNormSq (projThetaAP L r) ≤ 1 := by
  have hR : 0 < 1 / Real.sqrt L := one_div_pos.mpr (Real.sqrt_pos.mpr hL)
  have h_eq : projThetaAP L r =
      fun i ↦ ((1 / Real.sqrt L) / max (1 / Real.sqrt L) (vecNorm (posPartVec r))) *
        posPartVec r i := by ext i; exact projThetaAP_apply L r i
  have h_sq_le : vecNormSq (projThetaAP L r) ≤ (1 / Real.sqrt L) ^ 2 := by
    rw [h_eq]; exact radial_posPart_normSq_le hR r
  have hR_sq : L * (1 / Real.sqrt L) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hL.le, mul_one_div_cancel hL.ne']
  nlinarith

/-- Idempotence of `projThetaAP L`: any vector already in the feasible region
$\{\boldsymbol{\theta} \ge 0 \mid L \|\boldsymbol{\theta}\|^2 \le 1\}$ is fixed by
`projThetaAP L`. -/
theorem projThetaAP_idempotent {L : ℝ} (hL : 0 < L) {r : ι → ℝ}
    (hr_nonneg : ∀ i, 0 ≤ r i) (hr_power : L * vecNormSq r ≤ 1) :
    projThetaAP L r = r := by
  ext i
  rw [projThetaAP_apply, posPartVec_eq_self_of_nonneg hr_nonneg]
  have hR : 0 < 1 / Real.sqrt L := one_div_pos.mpr (Real.sqrt_pos.mpr hL)
  have h_norm_le : vecNorm r ≤ 1 / Real.sqrt L := by
    calc vecNorm r = Real.sqrt (vecNormSq r) := by rw [vecNorm_def, vecNormSq_def]
      _ ≤ Real.sqrt (1 / L) := Real.sqrt_le_sqrt ((le_div_iff₀' hL).mpr hr_power)
      _ = 1 / Real.sqrt L := by simp
  rw [max_eq_left h_norm_le, div_self hR.ne', one_mul]

private lemma sq_sub_ge_sq_sub_posPartVec (r θ : ι → ℝ) (s : ℝ) (hθ : ∀ i, 0 ≤ θ i) :
    vecNormSq (fun i ↦ θ i - posPartVec r i) -
        vecNormSq (fun i ↦ s * posPartVec r i - posPartVec r i) ≤
      vecNormSq (fun i ↦ θ i - r i) - vecNormSq (fun i ↦ s * posPartVec r i - r i) := by
  simp only [vecNormSq_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhi := hθ i
  by_cases hri : 0 ≤ r i
  · simp [posPartVec_apply, max_eq_right hri]
  · push Not at hri
    rw [show posPartVec r i = 0 by rw [posPartVec_apply]; exact max_eq_left hri.le]
    nlinarith

private lemma radial_posPart_is_euclidean_projection {R : ℝ} (hR : 0 < R)
    (r θ : ι → ℝ) (hθ_nonneg : ∀ i, 0 ≤ θ i) (hθ_norm : vecNormSq θ ≤ R ^ 2) :
    let r_pos := posPartVec r
    let s := R / max R (vecNorm r_pos)
    vecNormSq (fun i ↦ s * r_pos i - r i) ≤ vecNormSq (fun i ↦ θ i - r i) := by
  dsimp only; set r_pos := posPartVec r; set s := R / max R (vecNorm r_pos)
  suffices h_pos :
      vecNormSq (fun i ↦ s * r_pos i - r_pos i) ≤ vecNormSq (fun i ↦ θ i - r_pos i) by
    linarith [sq_sub_ge_sq_sub_posPartVec r θ s hθ_nonneg]
  by_cases h_in : vecNorm r_pos ≤ R
  · have hs1 : s = 1 := by dsimp [s]; rw [max_eq_left h_in, div_self hR.ne']
    rw [show vecNormSq (fun i ↦ s * r_pos i - r_pos i) = 0 by rw [hs1, vecNormSq_def]; simp]
    exact vecNormSq_nonneg _
  · push Not at h_in
    have h_norm_pos : 0 < vecNorm r_pos := lt_trans hR h_in
    have hs_def : s = R / vecNorm r_pos := by dsimp [s]; rw [max_eq_right h_in.le]
    have hs_pos : 0 < s := by rw [hs_def]; exact div_pos hR h_norm_pos
    have hs_lt_one : s < 1 := by rw [hs_def]; exact (div_lt_one h_norm_pos).mpr h_in
    have hp_norm : vecNormSq (fun i ↦ s * r_pos i) = R ^ 2 := by
      rw [vecNormSq_smul, hs_def, ← vecNorm_sq r_pos]; field_simp [h_norm_pos.ne']
    have h_id :
        vecNormSq (fun i ↦ θ i - r_pos i) - vecNormSq (fun i ↦ s * r_pos i - r_pos i) =
          (1 - 1 / s) * (vecNormSq θ - vecNormSq (fun i ↦ s * r_pos i)) +
          (1 / s) * vecNormSq (fun i ↦ θ i - s * r_pos i) := by
      simp only [vecNormSq_def]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hs_pos.ne']; ring
    have h_t1 := mul_nonneg_of_nonpos_of_nonpos
      (by linarith [one_le_one_div hs_pos hs_lt_one.le] : 1 - 1 / s ≤ 0)
      (by rw [hp_norm]; linarith : vecNormSq θ - vecNormSq (fun i ↦ s * r_pos i) ≤ 0)
    have h_t2 : 0 ≤ (1 / s) * vecNormSq (fun i ↦ θ i - s * r_pos i) :=
      mul_nonneg (one_div_nonneg.mpr hs_pos.le) (vecNormSq_nonneg _)
    linarith

/-- Equations (40)–(41) (`Globecom.tex`, lines 702–715): `projThetaAP L r` is the exact Euclidean
projection of `r` onto $\{\boldsymbol{\theta} \ge 0 \mid L \|\boldsymbol{\theta}\|^2 \le 1\}$. -/
theorem projThetaAP_is_euclidean_projection {L : ℝ} (hL : 0 < L) (r θ : ι → ℝ)
    (hθ_nonneg : ∀ i, 0 ≤ θ i) (hθ_power : L * vecNormSq θ ≤ 1) :
    vecNormSq (fun i ↦ projThetaAP L r i - r i) ≤ vecNormSq (fun i ↦ θ i - r i) := by
  have hR : 0 < 1 / Real.sqrt L := one_div_pos.mpr (Real.sqrt_pos.mpr hL)
  have hθ_norm : vecNormSq θ ≤ (1 / Real.sqrt L) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hL.le]; exact (le_div_iff₀' hL).mpr hθ_power
  simp_rw [projThetaAP_apply]
  exact radial_posPart_is_euclidean_projection hR r θ hθ_nonneg hθ_norm

/-- Every component of `projZAP K_max r` satisfies the box constraint $0 \le z_{n,i} \le 1$
(Equations (20) and (42)). -/
theorem projZAP_bounds {K_max : ℝ} (hK : 0 < K_max) (r : ι → ℝ) (i : ι) :
    0 ≤ projZAP K_max r i ∧ projZAP K_max r i ≤ 1 := by
  rw [projZAP_apply]
  have hR : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
  have hM : 0 < max (Real.sqrt K_max) (vecNorm (posPartVec r)) :=
    lt_of_lt_of_le hR (le_max_left _ _)
  exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg hR.le hM.le) (posPartVec_nonneg r i)),
    min_le_left 1 _⟩

/-- `projZAP K_max r` satisfies the capacity constraint $\|\mathbf{z}_n\|^2 \le K_{\max}$
(Equations (21) and (42)). -/
theorem projZAP_capacity {K_max : ℝ} (hK : 0 < K_max) (r : ι → ℝ) :
    vecNormSq (projZAP K_max r) ≤ K_max := by
  set r_pos := posPartVec r; set R := Real.sqrt K_max; set scale := R / max R (vecNorm r_pos)
  have hR : 0 < R := Real.sqrt_pos.mpr hK
  have hM : 0 < max R (vecNorm r_pos) := lt_of_lt_of_le hR (le_max_left _ _)
  have h_cap_le : vecNormSq (projZAP K_max r) ≤ vecNormSq (fun i ↦ scale * r_pos i) := by
    simp only [vecNormSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [projZAP_apply]
    have h_nn : 0 ≤ min 1 (scale * r_pos i) :=
      le_min zero_le_one (mul_nonneg (div_nonneg hR.le hM.le) (posPartVec_nonneg r i))
    exact sq_le_sq_of_nonneg_le h_nn (min_le_right 1 _)
  have h_rad := radial_posPart_normSq_le hR r
  rw [Real.sq_sqrt hK.le] at h_rad
  exact le_trans h_cap_le h_rad

/-- Idempotence of `projZAP K_max`: any vector already in
$\{\mathbf{z} \in [0, 1]^\iota \mid \|\mathbf{z}\|^2 \le K_{\max}\}$ is fixed by
`projZAP K_max`. -/
theorem projZAP_idempotent {K_max : ℝ} (hK : 0 < K_max) {r : ι → ℝ}
    (hr_bounds : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hr_cap : vecNormSq r ≤ K_max) :
    projZAP K_max r = r := by
  ext i
  rw [projZAP_apply, posPartVec_eq_self_of_nonneg (fun j ↦ (hr_bounds j).1)]
  have hR : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
  have h_norm_le : vecNorm r ≤ Real.sqrt K_max := by
    rw [vecNorm_def, ← vecNormSq_def]; exact Real.sqrt_le_sqrt hr_cap
  rw [max_eq_left h_norm_le, div_self hR.ne', one_mul]
  exact min_eq_right (hr_bounds i).2

/-- Box-projection identity: `projZAP K_max r` equals
`BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))` applied to
the radially scaled positive part of `r`. -/
theorem projZAP_radial_eq_extendedEuclideanBoxProj (K_max : ℝ) (r : ι → ℝ) :
    WithLp.toLp 2 (projZAP K_max r) =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
        (WithLp.toLp 2 fun i ↦
          (Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) *
            posPartVec r i) := by
  ext i
  rw [PiLp.toLp_apply, projZAP_apply, BoxProjection.extendedEuclideanBoxProj_apply,
    PiLp.toLp_apply, ← EReal.coe_zero, ← EReal.coe_one,
    BoxProjection.extendedScalarBoxProj_coe_coe]
  have h_nn :
      0 ≤ (Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) * posPartVec r i :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left (Real.sqrt_nonneg _)))
      (posPartVec_nonneg r i)
  rw [min_comm, max_eq_left (le_min h_nn zero_le_one)]

/-- Whenever the radially scaled vector lies in $[0, 1]^\iota$, `projZAP K_max r` is the exact
Euclidean projection of `r` onto
$\{\mathbf{z} \in [0, 1]^\iota \mid \|\mathbf{z}\|^2 \le K_{\max}\}$ (Equation (42)). -/
theorem projZAP_is_euclidean_projection_of_radial_le_one {K_max : ℝ} (hK : 0 < K_max)
    (r z : ι → ℝ)
    (h_radial : ∀ i,
      (Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) * posPartVec r i ≤ 1)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hz_cap : vecNormSq z ≤ K_max) :
    vecNormSq (fun i ↦ projZAP K_max r i - r i) ≤ vecNormSq (fun i ↦ z i - r i) := by
  have hR : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
  have hz_norm : vecNormSq z ≤ (Real.sqrt K_max) ^ 2 := by rwa [Real.sq_sqrt hK.le]
  have h_eq : projZAP K_max r =
      fun i ↦ (Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) *
        posPartVec r i := by ext i; rw [projZAP_apply, min_eq_right (h_radial i)]
  rw [h_eq]
  exact radial_posPart_is_euclidean_projection hR r z (fun i ↦ (hz_bounds i).1) hz_norm

private lemma radial_posPart_le_one_of_le_one {K_max : ℝ} (hK : 0 < K_max)
    (hK_le : K_max ≤ 1) (r : ι → ℝ) (i : ι) :
    (Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) * posPartVec r i ≤ 1 := by
  set r_pos := posPartVec r; set R := Real.sqrt K_max; set scale := R / max R (vecNorm r_pos)
  have hR : 0 < R := Real.sqrt_pos.mpr hK
  have h_nn : 0 ≤ scale * r_pos i :=
    mul_nonneg (div_nonneg hR.le (lt_of_lt_of_le hR (le_max_left _ _)).le) (posPartVec_nonneg r i)
  have h_single_sq : (scale * r_pos i) ^ 2 ≤ vecNormSq (fun j ↦ scale * r_pos j) := by
    rw [vecNormSq_def]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (scale * r_pos j)) (Finset.mem_univ i)
  have h_rad := radial_posPart_normSq_le hR r
  rw [Real.sq_sqrt hK.le] at h_rad
  nlinarith [le_trans h_single_sq (le_trans h_rad hK_le)]

/-- When $0 < K_{\max} \le 1$ (in particular when $K_{\max} = 1$), the radial projection onto the
ball of radius $\sqrt{K_{\max}} \le 1$ automatically lies in $[0, 1]^\iota$, so `projZAP K_max r`
is unconditionally the exact Euclidean projection of `r` onto
$\{\mathbf{z} \in [0, 1]^\iota \mid \|\mathbf{z}\|^2 \le K_{\max}\}$. -/
theorem projZAP_is_euclidean_projection_of_le_one {K_max : ℝ} (hK : 0 < K_max)
    (hK_le : K_max ≤ 1) (r z : ι → ℝ)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hz_cap : vecNormSq z ≤ K_max) :
    vecNormSq (fun i ↦ projZAP K_max r i - r i) ≤ vecNormSq (fun i ↦ z i - r i) :=
  projZAP_is_euclidean_projection_of_radial_le_one hK r z
    (radial_posPart_le_one_of_le_one hK hK_le r) hz_bounds hz_cap

/-- Counterexample for Equation (42) when $K_{\max} > 1$: for $\iota = \mathrm{Fin}\ 2$,
$K_{\max} = 2$, and $\mathbf{r} = [4, 1]^T$, the point $\mathbf{z}_{\mathrm{opt}} = [1, 1]^T$ is
feasible and has strictly smaller squared Euclidean distance to $\mathbf{r}$ than
`projZAP 2 r`. -/
theorem projZAP_suboptimal_counterexample :
    let r : Fin 2 → ℝ := ![4, 1]
    let z_opt : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 2, 0 ≤ z_opt i ∧ z_opt i ≤ 1) ∧
    vecNormSq z_opt ≤ 2 ∧
    vecNormSq (fun i ↦ z_opt i - r i) < vecNormSq (fun i ↦ projZAP 2 r i - r i) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> simp,
    by rw [vecNormSq_def]; simp [Fin.sum_univ_two]; norm_num, ?_⟩
  simp only [vecNormSq_def, projZAP_apply, posPartVec_apply, vecNorm_def,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show max (0 : ℝ) 4 = 4 by norm_num, show max (0 : ℝ) 1 = 1 by norm_num,
    show (4 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 17 by norm_num]
  have h_sqrt_lt : Real.sqrt 2 < Real.sqrt 17 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_sqrt17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  rw [max_eq_right h_sqrt_lt.le]
  have h_coord0 : 1 ≤ Real.sqrt 2 / Real.sqrt 17 * 4 := by
    have h32 : Real.sqrt 17 ≤ Real.sqrt 2 * 4 := by
      simpa [Real.sqrt_mul, Real.sqrt_sq] using
        Real.sqrt_le_sqrt (by norm_num : (17 : ℝ) ≤ 2 * 4 ^ 2)
    rw [div_mul_eq_mul_div, one_le_div h_sqrt17_pos]; linarith
  have h_coord1 : Real.sqrt 2 / Real.sqrt 17 * 1 < 1 := by
    rw [mul_one, div_lt_one h_sqrt17_pos]; exact h_sqrt_lt
  rw [min_eq_left h_coord0, min_eq_right h_coord1.le]
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h_coord1.ne)]

end Projections

/-! ### Canonical `GameTheory.hilbertProjection` Bridges for `projAPGPoint` -/

section HilbertProjBridge

variable {N U M : Type*} [Fintype U] [Fintype M]

private lemma projZAP_bounds_of_nonneg {ι : Type*} [Fintype ι] {K_max : ℝ} (hK : 0 ≤ K_max)
    (r : ι → ℝ) (i : ι) : 0 ≤ projZAP K_max r i ∧ projZAP K_max r i ≤ 1 := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simp
  · exact projZAP_bounds hK_pos r i

private lemma projZAP_capacity_of_nonneg {ι : Type*} [Fintype ι] {K_max : ℝ} (hK : 0 ≤ K_max)
    (r : ι → ℝ) : vecNormSq (projZAP K_max r) ≤ K_max := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · rw [vecNormSq_def]; simp
  · exact projZAP_capacity hK_pos r

private lemma projZAP_idempotent_of_nonneg {ι : Type*} [Fintype ι] {K_max : ℝ} (hK : 0 ≤ K_max)
    {r : ι → ℝ} (hr_bounds : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hr_cap : vecNormSq r ≤ K_max) :
    projZAP K_max r = r := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · rw [vecNormSq_def] at hr_cap
    have hr0 : ∀ i, r i = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (r j))).mp
        (le_antisymm hr_cap (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i (Finset.mem_univ i))
    ext i; simp [hr0 i]
  · exact projZAP_idempotent hK_pos hr_bounds hr_cap

/-- For $L > 0$ and $K_{\max} \ge 0$, `projAPGPoint L K_max r` always belongs to the convex
feasible set `feasibleSetC L K_max`. -/
theorem projAPGPoint_mem_feasibleSetC {L K_max : ℝ} (hL : 0 < L) (hK : 0 ≤ K_max)
    (r : APGPoint N U M) : projAPGPoint L K_max r ∈ feasibleSetC L K_max := by
  rw [mem_feasibleSetC_iff, projAPGPoint_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n u; rw [thetaPart_toAPGPoint]; exact projThetaAP_nonneg hL _ (Sum.inl u)
  · intro n m; rw [thetaMcPart_toAPGPoint]; exact projThetaAP_nonneg hL _ (Sum.inr m)
  · intro n; simp only [thetaPart_toAPGPoint, thetaMcPart_toAPGPoint]
    have hpow := projThetaAP_power_le_one hL (Sum.elim (thetaPart r n) (thetaMcPart r n))
    rwa [vecNormSq_def, Fintype.sum_sum_type, mul_add] at hpow
  · intro n u; rw [zPart_toAPGPoint]; exact projZAP_bounds_of_nonneg hK _ (Sum.inl u)
  · intro n m; rw [zMcPart_toAPGPoint]; exact projZAP_bounds_of_nonneg hK _ (Sum.inr m)
  · intro n; simp only [zPart_toAPGPoint, zMcPart_toAPGPoint]
    have hcap := projZAP_capacity_of_nonneg hK (Sum.elim (zPart r n) (zMcPart r n))
    rwa [vecNormSq_def, Fintype.sum_sum_type] at hcap

/-- Any feasible point `x ∈ feasibleSetC L K_max` is fixed by `projAPGPoint L K_max` whenever
$L > 0$ and $K_{\max} \ge 0$. -/
theorem projAPGPoint_eq_self_of_mem {L K_max : ℝ} (hL : 0 < L) (hK : 0 ≤ K_max)
    {x : APGPoint N U M} (hx : x ∈ feasibleSetC L K_max) :
    projAPGPoint L K_max x = x := by
  rw [mem_feasibleSetC_iff] at hx
  have hθ : ∀ n : N,
      projThetaAP L (Sum.elim (thetaPart x n) (thetaMcPart x n)) =
        Sum.elim (thetaPart x n) (thetaMcPart x n) := fun n ↦
    projThetaAP_idempotent hL
      (fun i ↦ by rcases i with u | m; exacts [hx.theta_nonneg n u, hx.theta_mc_nonneg n m])
      (by rw [vecNormSq_def, Fintype.sum_sum_type, mul_add]; exact hx.theta_power n)
  have hz : ∀ n : N,
      projZAP K_max (Sum.elim (zPart x n) (zMcPart x n)) =
        Sum.elim (zPart x n) (zMcPart x n) := fun n ↦
    projZAP_idempotent_of_nonneg hK
      (fun i ↦ by rcases i with u | m; exacts [hx.z_bounds n u, hx.z_mc_bounds n m])
      (by rw [vecNormSq_def, Fintype.sum_sum_type]; exact hx.z_capacity n)
  rw [projAPGPoint_def]
  conv_rhs => rw [← toAPGPoint_parts x]
  congr 1
  · ext n u; rw [hθ n, Sum.elim_inl]
  · ext n m; rw [hθ n, Sum.elim_inr]
  · ext n u; rw [hz n, Sum.elim_inl]
  · ext n m; rw [hz n, Sum.elim_inr]

/-- Idempotence of `projAPGPoint L K_max` for $L > 0$ and $K_{\max} \ge 0$. -/
theorem projAPGPoint_idempotent {L K_max : ℝ} (hL : 0 < L) (hK : 0 ≤ K_max)
    (r : APGPoint N U M) :
    projAPGPoint L K_max (projAPGPoint L K_max r) = projAPGPoint L K_max r :=
  projAPGPoint_eq_self_of_mem hL hK (projAPGPoint_mem_feasibleSetC hL hK r)

private lemma radial_posPart_inner_le_zero {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    (r y : ι → ℝ) (hy_nonneg : ∀ i, 0 ≤ y i) (hy_norm : vecNormSq y ≤ R ^ 2) :
    let r_pos := posPartVec r
    let s := R / max R (vecNorm r_pos)
    ∑ i : ι, (r i - s * r_pos i) * (y i - s * r_pos i) ≤ 0 := by
  dsimp only; set r_pos := posPartVec r; set M_val := max R (vecNorm r_pos); set s := R / M_val
  have hM : 0 < M_val := lt_of_lt_of_le hR (le_max_left _ _)
  have hs_pos : 0 < s := div_pos hR hM
  have hs_le : s ≤ 1 := (div_le_one hM).mpr (le_max_left _ _)
  have h_split :
      (∑ i : ι, (r i - s * r_pos i) * (y i - s * r_pos i)) =
        (∑ i : ι, (r i - r_pos i) * (y i - s * r_pos i)) +
          (1 - s) * (∑ i : ι, r_pos i * (y i - s * r_pos i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_first : ∑ i : ι, (r i - r_pos i) * (y i - s * r_pos i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hri : 0 ≤ r i
    · simp [r_pos, posPartVec_apply, max_eq_right hri]
    · push Not at hri
      simp only [r_pos, posPartVec_apply, max_eq_left hri.le, sub_zero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hri.le (hy_nonneg i)
  have h_second : (1 - s) * (∑ i : ι, r_pos i * (y i - s * r_pos i)) ≤ 0 := by
    by_cases h_in : vecNorm r_pos ≤ R
    · have hs1 : s = 1 := by dsimp [s, M_val]; rw [max_eq_left h_in, div_self hR.ne']
      rw [hs1, sub_self, zero_mul]
    · push Not at h_in
      have h_norm_pos : 0 < vecNorm r_pos := lt_trans hR h_in
      have hs_def : s = R / vecNorm r_pos := by dsimp [s, M_val]; rw [max_eq_right h_in.le]
      have hp_norm : vecNormSq (fun i ↦ s * r_pos i) = R ^ 2 := by
        rw [vecNormSq_smul, hs_def, ← vecNorm_sq r_pos]; field_simp [h_norm_pos.ne']
      have h_two_inner :
          2 * ∑ i : ι, (s * r_pos i) * y i ≤ vecNormSq (fun i ↦ s * r_pos i) + vecNormSq y := by
        rw [Finset.mul_sum, vecNormSq_def, vecNormSq_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by linarith [sq_nonneg (s * r_pos i - y i)]
      have h_inner_le : ∑ i : ι, (s * r_pos i) * y i ≤ ∑ i : ι, (s * r_pos i) ^ 2 := by
        have h_sum_sq : ∑ i : ι, (s * r_pos i) ^ 2 = R ^ 2 := by
          simpa [vecNormSq_def] using hp_norm
        linarith [hp_norm, hy_norm]
      have h_scaled_nonpos : ∑ i : ι, (s * r_pos i) * (y i - s * r_pos i) ≤ 0 := by
        have h_id : ∑ i : ι, (s * r_pos i) * (y i - s * r_pos i) =
            (∑ i : ι, (s * r_pos i) * y i) - ∑ i : ι, (s * r_pos i) ^ 2 := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have h_factor : ∑ i : ι, (s * r_pos i) * (y i - s * r_pos i) =
          s * ∑ i : ι, r_pos i * (y i - s * r_pos i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h_factor] at h_scaled_nonpos
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs_le)
        (nonpos_of_mul_nonpos_right h_scaled_nonpos hs_pos)
  linarith

private lemma sum_elim_radial_inner_le_zero {R : ℝ} (hR : 0 < R)
    (r₁ y₁ p₁ : U → ℝ) (r₂ y₂ p₂ : M → ℝ) (hy_nn : ∀ i : U ⊕ M, 0 ≤ Sum.elim y₁ y₂ i)
    (hy_norm : vecNormSq (Sum.elim y₁ y₂) ≤ R ^ 2)
    (hp₁ : ∀ u, p₁ u = (R / max R (vecNorm (posPartVec (Sum.elim r₁ r₂)))) *
      posPartVec (Sum.elim r₁ r₂) (Sum.inl u))
    (hp₂ : ∀ m, p₂ m = (R / max R (vecNorm (posPartVec (Sum.elim r₁ r₂)))) *
      posPartVec (Sum.elim r₁ r₂) (Sum.inr m)) :
    (∑ u : U, (r₁ u - p₁ u) * (y₁ u - p₁ u)) +
      (∑ m : M, (r₂ m - p₂ m) * (y₂ m - p₂ m)) ≤ 0 := by
  have h := radial_posPart_inner_le_zero hR (Sum.elim r₁ r₂) (Sum.elim y₁ y₂) hy_nn hy_norm
  dsimp only at h; rw [Fintype.sum_sum_type] at h
  simpa only [Sum.elim_inl, Sum.elim_inr, ← hp₁, ← hp₂] using h

/-- Whenever each AP's radially scaled `z`-projection lies in $[0, 1]^{U+M}$, `projAPGPoint L
K_max r` equals the canonical Hilbert metric projection
`GameTheory.hilbertProjection (feasibleSetC L K_max) ... r`. -/
theorem projAPGPoint_eq_hilbertProjection_of_radial_le_one [Fintype N]
    {L K_max : ℝ} (hL : 0 < L) (hK : 0 < K_max) (r : APGPoint N U M)
    (h_radial : ∀ n : N, ∀ i : U ⊕ M,
      (Real.sqrt K_max /
        max (Real.sqrt K_max) (vecNorm (posPartVec (Sum.elim (zPart r n) (zMcPart r n))))) *
        posPartVec (Sum.elim (zPart r n) (zMcPart r n)) i ≤ 1) :
    projAPGPoint L K_max r =
      GameTheory.hilbertProjection (feasibleSetC L K_max)
        ⟨0, zero_mem_feasibleSetC L K_max hK.le⟩
        (isClosed_feasibleSetC L K_max).isComplete
        (convex_feasibleSetC L K_max hL.le) r := by
  refine (GameTheory.eq_hilbertProjection_iff
    ⟨0, zero_mem_feasibleSetC L K_max hK.le⟩
    (isClosed_feasibleSetC L K_max).isComplete
    (convex_feasibleSetC L K_max hL.le)).mpr
    ⟨projAPGPoint_mem_feasibleSetC hL hK.le r, fun y hy ↦ ?_⟩
  rw [mem_feasibleSetC_iff] at hy; set p := projAPGPoint L K_max r
  have h_inner_sum :
      ⟪r - p, y - p⟫_ℝ =
        (∑ n : N,
          ((∑ u : U, (thetaPart r n u - thetaPart p n u) * (thetaPart y n u - thetaPart p n u)) +
           (∑ m : M, (thetaMcPart r n m - thetaMcPart p n m) *
             (thetaMcPart y n m - thetaMcPart p n m)))) +
        (∑ n : N,
          ((∑ u : U, (zPart r n u - zPart p n u) * (zPart y n u - zPart p n u)) +
           (∑ m : M, (zMcPart r n m - zMcPart p n m) * (zMcPart y n m - zMcPart p n m)))) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have h_swap : (∑ i : APGIndex N U M, (y i - p i) * (r i - p i)) =
        ∑ i : APGIndex N U M, (r i - p i) * (y i - p i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h_swap, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [thetaPart_def, thetaMcPart_def, zPart_def, zMcPart_def,
      Finset.sum_add_distrib, add_assoc]
  have hθ_ap : ∀ n : N,
      (∑ u : U, (thetaPart r n u - thetaPart p n u) * (thetaPart y n u - thetaPart p n u)) +
      (∑ m : M, (thetaMcPart r n m - thetaMcPart p n m) *
        (thetaMcPart y n m - thetaMcPart p n m)) ≤ 0 := fun n ↦
    sum_elim_radial_inner_le_zero (one_div_pos.mpr (Real.sqrt_pos.mpr hL)) _ _ _ _ _ _
      (fun i ↦ by rcases i with u | m; exacts [hy.theta_nonneg n u, hy.theta_mc_nonneg n m])
      (by rw [vecNormSq_def, Fintype.sum_sum_type, div_pow, one_pow, Real.sq_sqrt hL.le]
          exact (le_div_iff₀' hL).mpr (by rw [mul_add]; exact hy.theta_power n))
      (fun u ↦ by dsimp [p]; rw [projAPGPoint_def, thetaPart_toAPGPoint, projThetaAP_apply])
      (fun m ↦ by dsimp [p]; rw [projAPGPoint_def, thetaMcPart_toAPGPoint, projThetaAP_apply])
  have hz_ap : ∀ n : N,
      (∑ u : U, (zPart r n u - zPart p n u) * (zPart y n u - zPart p n u)) +
      (∑ m : M, (zMcPart r n m - zMcPart p n m) * (zMcPart y n m - zMcPart p n m)) ≤ 0 := fun n ↦
    sum_elim_radial_inner_le_zero (Real.sqrt_pos.mpr hK) _ _ _ _ _ _
      (fun i ↦ by rcases i with u | m; exacts [(hy.z_bounds n u).1, (hy.z_mc_bounds n m).1])
      (by rw [vecNormSq_def, Fintype.sum_sum_type, Real.sq_sqrt hK.le]; exact hy.z_capacity n)
      (fun u ↦ by
        dsimp [p]
        rw [projAPGPoint_def, zPart_toAPGPoint, projZAP_apply, min_eq_right (h_radial n _)])
      (fun m ↦ by
        dsimp [p]
        rw [projAPGPoint_def, zMcPart_toAPGPoint, projZAP_apply, min_eq_right (h_radial n _)])
  rw [h_inner_sum]
  exact add_nonpos (Finset.sum_nonpos fun n _ ↦ hθ_ap n) (Finset.sum_nonpos fun n _ ↦ hz_ap n)

/-- Unconditional Hilbert projection equivalence when $L > 0$ and $0 < K_{\max} \le 1$:
`projAPGPoint L K_max r = GameTheory.hilbertProjection (feasibleSetC L K_max) ... r`. -/
theorem projAPGPoint_eq_hilbertProjection_of_le_one [Fintype N]
    {L K_max : ℝ} (hL : 0 < L) (hK : 0 < K_max) (hK_le : K_max ≤ 1) (r : APGPoint N U M) :
    projAPGPoint L K_max r =
      GameTheory.hilbertProjection (feasibleSetC L K_max)
        ⟨0, zero_mem_feasibleSetC L K_max hK.le⟩
        (isClosed_feasibleSetC L K_max).isComplete
        (convex_feasibleSetC L K_max hL.le) r :=
  projAPGPoint_eq_hilbertProjection_of_radial_le_one hL hK r
    (fun _ i ↦ radial_posPart_le_one_of_le_one hK hK_le _ i)

private lemma ne_hilbertProjection_of_norm_sq_lt [Fintype N]
    {L K_max : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K_max)
    {p r z_opt : APGPoint N U M} (hz_opt : z_opt ∈ feasibleSetC L K_max)
    (h_lt : ‖z_opt - r‖ ^ 2 < ‖p - r‖ ^ 2) :
    p ≠ GameTheory.hilbertProjection (feasibleSetC L K_max)
      ⟨0, zero_mem_feasibleSetC L K_max hK⟩
      (isClosed_feasibleSetC L K_max).isComplete
      (convex_feasibleSetC L K_max hL) r := by
  have h_inf := GameTheory.norm_sub_hilbertProjection_eq_iInf (feasibleSetC L K_max)
    ⟨0, zero_mem_feasibleSetC L K_max hK⟩
    (isClosed_feasibleSetC L K_max).isComplete (convex_feasibleSetC L K_max hL) r
  have h_le : (⨅ w : ↥(feasibleSetC L K_max), ‖r - w.1‖) ≤ ‖r - z_opt‖ :=
    ciInf_le (f := fun w : ↥(feasibleSetC L K_max) ↦ ‖r - w.1‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨z_opt, hz_opt⟩
  rw [← h_inf] at h_le
  intro h_eq
  rw [← h_eq, norm_sub_rev r p, norm_sub_rev r z_opt] at h_le
  have h_sq : ‖p - r‖ ^ 2 ≤ ‖z_opt - r‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_le 2
  linarith

/-- Counterexample lifting `projZAP_suboptimal_counterexample` to `APGPoint Unit Unit (Fin 2)`
with $L = 1$ and $K_{\max} = 2$. -/
theorem projAPGPoint_ne_hilbertProjection_counterexample :
    let r : APGPoint Unit Unit (Fin 2) :=
      toAPGPoint (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 4) (fun _ m ↦ if m = 0 then 1 else 0)
    projAPGPoint 1 2 r ≠
      GameTheory.hilbertProjection
        (feasibleSetC (N := Unit) (U := Unit) (M := Fin 2) 1 2)
        ⟨0, zero_mem_feasibleSetC 1 2 (by norm_num)⟩
        (isClosed_feasibleSetC 1 2).isComplete
        (convex_feasibleSetC 1 2 (by norm_num)) r := by
  intro r
  let z_opt : APGPoint Unit Unit (Fin 2) :=
    toAPGPoint (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ m ↦ if m = 0 then 1 else 0)
  have hz_opt : z_opt ∈ feasibleSetC (N := Unit) (U := Unit) (M := Fin 2) 1 2 :=
    (mem_feasibleSetC_iff 1 2 z_opt).mpr ⟨fun _ _ ↦ by simp [z_opt],
      fun _ _ ↦ by simp [z_opt], fun _ ↦ by simp [z_opt], fun _ _ ↦ by simp [z_opt],
      fun _ m ↦ by fin_cases m <;> simp [z_opt], fun _ ↦ by simp [z_opt]; norm_num⟩
  obtain ⟨_, _, h_lt⟩ := projZAP_suboptimal_counterexample
  have h_vn : vecNorm (posPartVec (Sum.elim (zPart r ()) (zMcPart r ()))) =
      vecNorm (posPartVec (![4, 1] : Fin 2 → ℝ)) := by simp [vecNorm_def, posPartVec_apply, r]
  have h_dist_lt : ‖z_opt - r‖ ^ 2 < ‖projAPGPoint 1 2 r - r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, Fintype.sum_sum_type, Fintype.sum_prod_type, ← thetaPart_def, ← thetaMcPart_def]
    simpa [← zPart_def, ← zMcPart_def, z_opt, r, projAPGPoint_def, projThetaAP_apply,
      projZAP_apply, posPartVec_apply, h_vn, vecNormSq_def] using h_lt
  exact ne_hilbertProjection_of_norm_sq_lt (by norm_num) (by norm_num) hz_opt h_dist_lt

end HilbertProjBridge

/-! ### Nesterov Momentum, `TauCeti.nesterovWeight` Bridge, and Relaxation Updates -/

section APGDynamics

/-- Equation (44): the Nesterov momentum update
$q^{(o+1)} = \frac{1 + \sqrt{4(q^{(o)})^2 + 1}}{2}$ satisfies
$(q^{(o+1)})^2 - q^{(o+1)} = (q^{(o)})^2$. -/
theorem nesterovMomentumNext_sq_sub (q : ℝ) :
    (nesterovMomentumNext q) ^ 2 - nesterovMomentumNext q = q ^ 2 := by
  rw [nesterovMomentumNext_def]
  have hs : (Real.sqrt (4 * q ^ 2 + 1)) ^ 2 = 4 * q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + Real.sqrt (4 * q ^ 2 + 1)) / 2) ^ 2 - (1 + Real.sqrt (4 * q ^ 2 + 1)) / 2 =
    ((Real.sqrt (4 * q ^ 2 + 1)) ^ 2 - 1) / 4 by ring]

/-- For every $q \in \mathbb{R}$, `nesterovMomentumNext q ≥ 1`. -/
lemma one_le_nesterovMomentumNext (q : ℝ) : 1 ≤ nesterovMomentumNext q := by
  rw [nesterovMomentumNext_def]
  have h_sqrt : 1 ≤ Real.sqrt (4 * q ^ 2 + 1) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg q] : (1 : ℝ) ≤ 4 * q ^ 2 + 1)
  linarith

/-- Bridge to `TauCeti.nesterovWeight`: for every $o \in \mathbb{N}$, the shifted momentum
sequence $q^{(o+1)}$ equals `TauCeti.nesterovWeight o`. -/
theorem nesterovMomentumSeq_succ_eq_nesterovWeight (o : ℕ) :
    nesterovMomentumSeq (o + 1) = TauCeti.nesterovWeight o := by
  induction o with
  | zero => rw [nesterovMomentumSeq_one, TauCeti.nesterovWeight_zero]
  | succ k ih =>
    rw [nesterovMomentumSeq_succ_succ, nesterovMomentumNext_def, ih, TauCeti.nesterovWeight_succ,
      add_comm 1 (4 * TauCeti.nesterovWeight k ^ 2)]

/-- The shifted Nesterov momentum sequence `fun o ↦ nesterovMomentumSeq (o + 1)` is an admissible
Nesterov weight sequence (`TauCeti.IsNesterovWeightSeq`). -/
theorem isNesterovWeightSeq_nesterovMomentumSeq_succ :
    TauCeti.IsNesterovWeightSeq (fun o ↦ nesterovMomentumSeq (o + 1)) := by
  simpa only [nesterovMomentumSeq_succ_eq_nesterovWeight] using
    TauCeti.isNesterovWeightSeq_nesterovWeight

/-- Sharp linear growth lower bound $q^{(o+1)} \ge \frac{o + 2}{2}$ inherited from
`TauCeti.half_add_two_le_nesterovWeight`. -/
theorem half_add_two_le_nesterovMomentumSeq_succ (o : ℕ) :
    ((o : ℝ) + 2) / 2 ≤ nesterovMomentumSeq (o + 1) := by
  rw [nesterovMomentumSeq_succ_eq_nesterovWeight]; exact TauCeti.half_add_two_le_nesterovWeight o

/-- For all $o \ge 1$, the Nesterov momentum sequence satisfies $q^{(o)} \ge 1$. -/
theorem nesterovMomentumSeq_pos {o : ℕ} (ho : 1 ≤ o) : 1 ≤ nesterovMomentumSeq o := by
  rcases Nat.exists_eq_add_of_le' ho with ⟨k, rfl⟩
  rw [nesterovMomentumSeq_succ_eq_nesterovWeight]; exact TauCeti.one_le_nesterovWeight k

/-- Linear growth lower bound $q^{(o+1)} \ge \frac{o + 1}{2}$ for the Nesterov momentum sequence
(Equation (44)), consistent with `TauCeti.half_add_two_le_nesterovWeight`. -/
theorem nesterovMomentumSeq_lower_bound (o : ℕ) :
    ((o : ℝ) + 1) / 2 ≤ nesterovMomentumSeq (o + 1) := by
  linarith [half_add_two_le_nesterovMomentumSeq_succ o]

/-- Closed-form geometric series identity for the relaxation weight sequence
$b^{(\kappa)} = \sum_{o=0}^{\kappa-1} \zeta^{\kappa - 1 - o}$ for $\kappa \ge 1$
(Equations (46) and (48)). -/
theorem apgRelaxWeightSeq_eq_geom_sum (ζ : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    apgRelaxWeightSeq ζ κ = ∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o) := by
  rcases Nat.exists_eq_add_of_le' hκ with ⟨m, rfl⟩
  induction m with
  | zero => rw [apgRelaxWeightSeq_one]; simp
  | succ m ih =>
    rw [apgRelaxWeightSeq_succ_succ, apgRelaxWeightNext_def, ih (Nat.le_add_left 1 m),
      Finset.sum_range_succ (n := m + 1)]
    simp_rw [Nat.add_sub_cancel]; rw [Nat.sub_self, pow_zero, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [Finset.mem_range] at ho; rw [show m + 1 - o = (m - o) + 1 by omega, pow_succ']

/-- Positivity of the relaxation weight sequence $b^{(\kappa)} > 0$ for $\zeta \ge 0$ and
$\kappa \ge 1$. -/
theorem apgRelaxWeightSeq_pos {ζ : ℝ} (hζ : 0 ≤ ζ) {κ : ℕ} (hκ : 1 ≤ κ) :
    0 < apgRelaxWeightSeq ζ κ := by
  rcases Nat.exists_eq_add_of_le' hκ with ⟨m, rfl⟩
  induction m with
  | zero => rw [apgRelaxWeightSeq_one]; norm_num
  | succ m ih =>
    have h_prev := ih (Nat.le_add_left 1 m)
    rw [apgRelaxWeightSeq_succ_succ, apgRelaxWeightNext_def]; positivity

/-- Exact iterative update of the closed-form non-monotone relaxation average $c^{(\kappa)}$
(Equations (46)–(48)): $c^{(\kappa+1)}$ satisfies `apgRelaxAvgExactNext` with the new objective
value $g(\boldsymbol{\vartheta}^{(\kappa+1)})$. -/
theorem apgRelaxAvgClosed_succ {ζ : ℝ} (hζ : 0 ≤ ζ) (g_seq : ℕ → ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    apgRelaxAvgClosed ζ g_seq (κ + 1) =
      apgRelaxAvgExactNext ζ (apgRelaxWeightSeq ζ κ) (apgRelaxWeightSeq ζ (κ + 1))
        (apgRelaxAvgClosed ζ g_seq κ) (g_seq (κ + 1)) := by
  rw [apgRelaxAvgClosed_def, apgRelaxAvgExactNext_def, apgRelaxAvgClosed_def,
    ← apgRelaxWeightSeq_eq_geom_sum ζ hκ, ← apgRelaxWeightSeq_eq_geom_sum ζ (by omega : 1 ≤ κ + 1)]
  have h_num :
      (∑ o ∈ Finset.range (κ + 1), ζ ^ (κ + 1 - 1 - o) * g_seq (o + 1)) =
        ζ * (∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o) * g_seq (o + 1)) + g_seq (κ + 1) := by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [Finset.mem_range] at ho; rw [show κ - o = (κ - 1 - o) + 1 by omega, pow_succ', mul_assoc]
  rw [h_num, mul_assoc, mul_div_cancel₀ _ (ne_of_gt (apgRelaxWeightSeq_pos hζ hκ))]

/-- Concrete 2-step discrepancy witness between Equation (47) (`apgRelaxAvgPaperNext`, using
$g(\boldsymbol{\vartheta}^{(o)})$) and Equation (46) (`apgRelaxAvgClosed`, averaging up to
$g(\boldsymbol{\vartheta}^{(o+1)})$). -/
theorem apgRelaxAvgPaperNext_ne_apgRelaxAvgClosed_witness :
    let ζ : ℝ := 1 / 2
    let g_seq : ℕ → ℝ := fun n ↦ (n : ℝ)
    g_seq 2 ≠ g_seq 1 ∧
    apgRelaxAvgPaperNext ζ (apgRelaxWeightSeq ζ 1) (apgRelaxWeightSeq ζ 2)
      (apgRelaxAvgClosed ζ g_seq 1) (g_seq 1) ≠ apgRelaxAvgClosed ζ g_seq 2 := by
  dsimp only; refine ⟨by norm_num, ?_⟩
  rw [apgRelaxAvgPaperNext_def, apgRelaxAvgClosed_def, apgRelaxAvgClosed_def,
    apgRelaxWeightSeq_one, show (2 : ℕ) = 0 + 2 from rfl, apgRelaxWeightSeq_succ_succ,
    apgRelaxWeightSeq_one, apgRelaxWeightNext_def]
  simp [Finset.sum_range_succ]; norm_num

/-- Convex-combination bounds for $c^{(\kappa)}$ (Equation (46)): if
$m \le g(\boldsymbol{\vartheta}^{(o+1)}) \le M_{\mathrm{bound}}$ for $0 \le o < \kappa$, then
$m \le c^{(\kappa)} \le M_{\mathrm{bound}}$. -/
theorem apgRelaxAvgClosed_bounds {ζ m M_bound : ℝ} (hζ : 0 ≤ ζ) (g_seq : ℕ → ℝ)
    {κ : ℕ} (hκ : 1 ≤ κ)
    (h_bounds : ∀ o ∈ Finset.range κ, m ≤ g_seq (o + 1) ∧ g_seq (o + 1) ≤ M_bound) :
    m ≤ apgRelaxAvgClosed ζ g_seq κ ∧ apgRelaxAvgClosed ζ g_seq κ ≤ M_bound := by
  rw [apgRelaxAvgClosed_def]
  have h_denom_pos : 0 < ∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o) := by
    rw [← apgRelaxWeightSeq_eq_geom_sum ζ hκ]; exact apgRelaxWeightSeq_pos hζ hκ
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h_denom_pos, mul_comm m, Finset.sum_mul]
    exact Finset.sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (h_bounds o ho).1 (pow_nonneg hζ _)
  · rw [div_le_iff₀ h_denom_pos, mul_comm M_bound, Finset.sum_mul]
    exact Finset.sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (h_bounds o ho).2 (pow_nonneg hζ _)

/-- Equation (50): the fallback selection rule achieves the minimum of
$g(\tilde{\boldsymbol{\vartheta}}^{(o+1)})$ and $g(\hat{\boldsymbol{\vartheta}}^{(o+1)})$. -/
theorem apgFallbackSelect_objective_eq_min {ι : Type*}
    (g : (ι → ℝ) → ℝ) (ϑ_tilde ϑ_hat : ι → ℝ) :
    g (apgFallbackSelect g ϑ_tilde ϑ_hat) = min (g ϑ_tilde) (g ϑ_hat) := by
  rw [apgFallbackSelect_def]; split_ifs with h
  · exact (min_eq_left h).symm
  · push Not at h; exact (min_eq_right h.le).symm

/-- Equation (50): the fallback selection objective is at most $g(\tilde{\boldsymbol{\vartheta}})$.
-/
theorem apgFallbackSelect_le_left {ι : Type*} (g : (ι → ℝ) → ℝ) (ϑ_tilde ϑ_hat : ι → ℝ) :
    g (apgFallbackSelect g ϑ_tilde ϑ_hat) ≤ g ϑ_tilde := by
  rw [apgFallbackSelect_objective_eq_min g ϑ_tilde ϑ_hat]; exact min_le_left _ _

/-- Equation (50): the fallback selection objective is at most $g(\hat{\boldsymbol{\vartheta}})$. -/
theorem apgFallbackSelect_le_right {ι : Type*} (g : (ι → ℝ) → ℝ) (ϑ_tilde ϑ_hat : ι → ℝ) :
    g (apgFallbackSelect g ϑ_tilde ϑ_hat) ≤ g ϑ_hat := by
  rw [apgFallbackSelect_objective_eq_min g ϑ_tilde ϑ_hat]; exact min_le_right _ _

/-- Algorithm 1, lines 798–802: since both candidate iterates
$\tilde{\boldsymbol{\vartheta}}^{(o+1)}$ (Equation (45)) and
$\hat{\boldsymbol{\vartheta}}^{(o+1)}$ (Equation (49)) lie in $C$, the selected next iterate
$\boldsymbol{\vartheta}^{(o+1)}$ also belongs to $C$. -/
theorem apgNextIterate_mem_feasible {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ) (c_curr ζ : ℝ) (ϑ_bar ϑ_tilde ϑ_hat : ι → ℝ)
    {C : Set (ι → ℝ)} (h_tilde : ϑ_tilde ∈ C) (h_hat : ϑ_hat ∈ C) :
    apgNextIterate g c_curr ζ ϑ_bar ϑ_tilde ϑ_hat ∈ C := by
  rw [apgNextIterate_def]; split_ifs
  · exact h_tilde
  · rw [apgFallbackSelect_def]; split_ifs <;> assumption

/-- Algorithm 1, lines 798–802: objective bound satisfied by the accepted APG iterate
$\boldsymbol{\vartheta}^{(o+1)}$. -/
theorem apgNextIterate_objective_bound {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ) (c_curr ζ : ℝ) (ϑ_bar ϑ_tilde ϑ_hat : ι → ℝ) :
    g (apgNextIterate g c_curr ζ ϑ_bar ϑ_tilde ϑ_hat) ≤
      max (c_curr - ζ * vecNormSq (fun i ↦ ϑ_tilde i - ϑ_bar i))
        (min (g ϑ_tilde) (g ϑ_hat)) := by
  rw [apgNextIterate_def]; split_ifs with h
  · exact le_trans h (le_max_left _ _)
  · rw [apgFallbackSelect_objective_eq_min g ϑ_tilde ϑ_hat]; exact le_max_right _ _

end APGDynamics

end Papers.arxiv_2410_03506

end

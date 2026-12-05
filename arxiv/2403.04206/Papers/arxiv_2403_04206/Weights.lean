module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Dimlioglu, Anna Choromanska, "GRAWA:
   Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models",
   arXiv:2403.04206 (v1), https://arxiv.org/abs/2403.04206. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# GRAWA, MGRAWA, LGRAWA, and Local-GRAWA Weighted Averaging Schemes

Definitions and core algebraic, geometric, and norm-inequality properties of Gradient-based
Weighted Averaging (`GRAWA`), Model-level GRAWA (`MGRAWA`), Layer-level GRAWA (`LGRAWA`), and
Local-GRAWA moving-average gradient-norm estimators from `arXiv:2403.04206v1` (Sections 3–4 and
Appendices E.1, F, G).

## Main declarations

* **Distributed consensus objective**: `Papers.«arxiv-2403.04206».distributedConsensusObj`,
  `Papers.«arxiv-2403.04206».distributedConsensusObj_const`,
  `Papers.«arxiv-2403.04206».sum_le_distributedConsensusObj`,
  `Papers.«arxiv-2403.04206».sum_norm_sub_centroid_sq_le`.
* **Inverse-norm simplex weights and GRAWA center**:
  `Papers.«arxiv-2403.04206».invNormTheta`, `Papers.«arxiv-2403.04206».invNormWeight`,
  `Papers.«arxiv-2403.04206».invNormTheta_eq_inv_sum_inv`,
  `Papers.«arxiv-2403.04206».invNormWeight_eq_inv_div_sum_inv`,
  `Papers.«arxiv-2403.04206».invNormWeight_pos`, `Papers.«arxiv-2403.04206».invNormWeight_le_one`,
  `Papers.«arxiv-2403.04206».sum_invNormWeight_eq_one`,
  `Papers.«arxiv-2403.04206».invNormWeight_antitone`,
  `Papers.«arxiv-2403.04206».card_mul_invNormTheta_le_avg`,
  `Papers.«arxiv-2403.04206».grawaTheta`, `Papers.«arxiv-2403.04206».grawaWeight`,
  `Papers.«arxiv-2403.04206».grawaCenter`, `Papers.«arxiv-2403.04206».grawaPullStep`,
  `Papers.«arxiv-2403.04206».grawaIterStep`,
  `Papers.«arxiv-2403.04206».grawaCenter_mem_convexHull`.
* **Layered matrix networks, MGRAWA, and LGRAWA**:
  `Papers.«arxiv-2403.04206».LayeredModel`,
  `Papers.«arxiv-2403.04206».mgrawaLayerAccum`, `Papers.«arxiv-2403.04206».mgrawaAccumScore`,
  `Papers.«arxiv-2403.04206».mgrawaWeight`, `Papers.«arxiv-2403.04206».mgrawaCenter`,
  `Papers.«arxiv-2403.04206».norm_sum_mgrawaLayerAccum_le`,
  `Papers.«arxiv-2403.04206».norm_toLp_mgrawaLayerAccum_le`,
  `Papers.«arxiv-2403.04206».lgrawaAccumScore`, `Papers.«arxiv-2403.04206».lgrawaWeight`,
  `Papers.«arxiv-2403.04206».lgrawaCenter`,
  `Papers.«arxiv-2403.04206».sum_lgrawaWeight_eq_one`,
  `Papers.«arxiv-2403.04206».sum_sum_lgrawaWeight_eq_card`,
  `Papers.«arxiv-2403.04206».mgrawa_vs_lgrawa_two_worker_witness`.
* **Local-GRAWA exponential moving average**:
  `Papers.«arxiv-2403.04206».localGrawaEma`, `Papers.«arxiv-2403.04206».localGrawaEst`,
  `Papers.«arxiv-2403.04206».localGrawaEma_eq_sum`,
  `Papers.«arxiv-2403.04206».localGrawaEst_const`.

## Source correspondence

* Section 3 (`\label{eq:dist_opt}`): `distributedConsensusObj` and consensus lemmas.
* Section 3.3.1 (`\label{eq:grawa}`) & Appendix E.1 (`\label{prelim:grad_weights}`):
  `invNormTheta`, `invNormWeight`, `grawaTheta`, `grawaWeight`, `grawaCenter`, `grawaPullStep`,
  `grawaIterStep`.
* Section 4.1 (`\label{eq:model_level_acc}`, `\label{eq:weights_model}`, Algorithm 1):
  `LayeredModel`, `mgrawaLayerAccum`, `mgrawaAccumScore`, `mgrawaWeight`, `mgrawaCenter`,
  `norm_sum_mgrawaLayerAccum_le`, `norm_toLp_mgrawaLayerAccum_le`.
* Section 4.2 (`\label{eq:layer_level_acc}`, `\label{eq:layer_level_gradlist}`,
  `\label{eq:layer_level_coeff}`, Algorithm 2, Figure 3):
  `lgrawaAccumScore`, `lgrawaWeight`, `lgrawaCenter`, `sum_lgrawaWeight_eq_one`,
  `sum_sum_lgrawaWeight_eq_card`, `mgrawa_vs_lgrawa_two_worker_witness`.
* Appendix G (Algorithm 7): `localGrawaEma`, `localGrawaEst`, `localGrawaEma_eq_sum`,
  `localGrawaEst_const`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_04206

/-! ### Distributed Global Consensus Objective -/

section ConsensusObjective

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Global variable consensus optimization objective across `M = Fintype.card ι` workers:
`∑ m, f m (x m) + (lam / 2) * ∑ m, ‖x m - xc‖ ^ 2`. -/
def distributedConsensusObj (f : ι → E → ℝ) (lam : ℝ) (xc : E) (x : ι → E) : ℝ :=
  ∑ m, f m (x m) + (lam / 2) * ∑ m, ‖x m - xc‖ ^ 2

/-- Definitional expansion of `distributedConsensusObj`. -/
theorem distributedConsensusObj_def (f : ι → E → ℝ) (lam : ℝ) (xc : E) (x : ι → E) :
    distributedConsensusObj f lam xc x =
      ∑ m, f m (x m) + (lam / 2) * ∑ m, ‖x m - xc‖ ^ 2 := rfl

/-- When all workers agree with the center variable `xc`, the quadratic consensus penalty
vanishes and `distributedConsensusObj` reduces to `∑ m, f m xc`. -/
@[simp, grind =]
theorem distributedConsensusObj_const (f : ι → E → ℝ) (lam : ℝ) (xc : E) :
    distributedConsensusObj f lam xc (fun _ ↦ xc) = ∑ m, f m xc := by
  simp [distributedConsensusObj_def]

/-- For nonnegative pulling strength `0 ≤ lam`, the consensus-penalized objective dominates
the unpenalized sum of local losses. -/
theorem sum_le_distributedConsensusObj (f : ι → E → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (xc : E)
    (x : ι → E) : ∑ m, f m (x m) ≤ distributedConsensusObj f lam xc x := by
  rw [distributedConsensusObj_def]
  have hpen : 0 ≤ (lam / 2) * ∑ m, ‖x m - xc‖ ^ 2 :=
    mul_nonneg (div_nonneg hlam zero_le_two) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- The empirical centroid `(Fintype.card ι : ℝ)⁻¹ • ∑ m, x m` minimizes the quadratic
consensus penalty `xc ↦ ∑ m, ‖x m - xc‖ ^ 2` over any real inner product space. -/
theorem sum_norm_sub_centroid_sq_le [InnerProductSpace ℝ E] [Nonempty ι] (x : ι → E) (xc : E) :
    let xBar : E := ((Fintype.card ι : ℝ)⁻¹) • ∑ m, x m
    ∑ m, ‖x m - xBar‖ ^ 2 ≤ ∑ m, ‖x m - xc‖ ^ 2 := by
  intro xBar
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sub : ∑ m, (x m - xBar) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, xBar]
    rw [← Nat.cast_smul_eq_nsmul ℝ (Fintype.card ι), smul_smul,
      mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
  have hcross : ∑ m, inner ℝ (x m - xBar) (xBar - xc) = 0 := by
    rw [← sum_inner, hsum_sub, inner_zero_left]
  have hsplit : ∀ m, ‖x m - xc‖ ^ 2 =
      ‖x m - xBar‖ ^ 2 + 2 * inner ℝ (x m - xBar) (xBar - xc) + ‖xBar - xc‖ ^ 2 := fun m ↦ by
    have hadd : x m - xc = (x m - xBar) + (xBar - xc) := by abel
    rw [hadd, norm_add_sq_real]
  simp_rw [hsplit, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∑ _m : ι, ‖xBar - xc‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end ConsensusObjective

/-! ### Inverse-Norm Simplex Weights and GRAWA Center Variable -/

section InverseNormWeights

variable {ι : Type*} [Fintype ι]

/-- Normalization factor `Θ(a) = (∏ i, a i) / ∑ i, (∏ j, a j) / a i` for inverse-norm
weighted averaging. -/
def invNormTheta (a : ι → ℝ) : ℝ :=
  (∏ i, a i) / ∑ i, (∏ j, a j) / a i

/-- GRAWA worker weight `β_m(a) = Θ(a) / a m` inversely proportional to score `a m`. -/
def invNormWeight (a : ι → ℝ) (m : ι) : ℝ :=
  invNormTheta a / a m

/-- Definitional formula for `invNormTheta`. -/
theorem invNormTheta_def (a : ι → ℝ) :
    invNormTheta a = (∏ i, a i) / ∑ i, (∏ j, a j) / a i := rfl

/-- Definitional formula for `invNormWeight`. -/
theorem invNormWeight_def (a : ι → ℝ) (m : ι) :
    invNormWeight a m = invNormTheta a / a m := rfl

/-- Harmonic-sum characterization: when all scores `a i` are nonzero,
`invNormTheta a = (∑ i, (a i)⁻¹)⁻¹`. -/
theorem invNormTheta_eq_inv_sum_inv {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) :
    invNormTheta a = (∑ i, (a i)⁻¹)⁻¹ := by
  have hprod_ne : (∏ j, a j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ ha j
  rw [invNormTheta_def]
  have hsum : ∑ i, (∏ j, a j) / a i = (∏ j, a j) * ∑ i, (a i)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [hsum, div_mul_eq_div_div, div_self hprod_ne, one_div]

/-- Explicit inverse-sum ratio for `invNormWeight`: when all scores `a i` are nonzero,
`invNormWeight a m = (a m)⁻¹ / ∑ i, (a i)⁻¹`. -/
theorem invNormWeight_eq_inv_div_sum_inv {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) (m : ι) :
    invNormWeight a m = (a m)⁻¹ / ∑ i, (a i)⁻¹ := by
  rw [invNormWeight_def, invNormTheta_eq_inv_sum_inv ha, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]

/-- Positivity of `invNormTheta a` when `[Nonempty ι]` and `∀ i, 0 < a i`. -/
theorem invNormTheta_pos [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    0 < invNormTheta a := by
  rw [invNormTheta_eq_inv_sum_inv (fun i ↦ (ha i).ne')]
  exact inv_pos.mpr (sum_pos (fun i _ ↦ inv_pos.mpr (ha i)) univ_nonempty)

/-- Positivity of `invNormWeight a m` when `∀ i, 0 < a i`. -/
theorem invNormWeight_pos {a : ι → ℝ} (ha : ∀ i, 0 < a i) (m : ι) :
    0 < invNormWeight a m := by
  have : Nonempty ι := ⟨m⟩
  rw [invNormWeight_def]
  exact div_pos (invNormTheta_pos ha) (ha m)

/-- Nonnegativity of `invNormWeight a m` when `∀ i, 0 < a i`. -/
theorem invNormWeight_nonneg {a : ι → ℝ} (ha : ∀ i, 0 < a i) (m : ι) :
    0 ≤ invNormWeight a m :=
  (invNormWeight_pos ha m).le

/-- Upper bound `invNormWeight a m ≤ 1` when `∀ i, 0 < a i`. -/
theorem invNormWeight_le_one {a : ι → ℝ} (ha : ∀ i, 0 < a i) (m : ι) :
    invNormWeight a m ≤ 1 := by
  rw [invNormWeight_eq_inv_div_sum_inv (fun i ↦ (ha i).ne') m]
  have hle : (a m)⁻¹ ≤ ∑ i, (a i)⁻¹ :=
    single_le_sum (fun i _ ↦ inv_nonneg.mpr (ha i).le) (mem_univ m)
  have hsum_pos : 0 < ∑ i, (a i)⁻¹ :=
    sum_pos (fun i _ ↦ inv_pos.mpr (ha i)) ⟨m, mem_univ m⟩
  exact (div_le_one hsum_pos).mpr hle

/-- Simplex normalization `∑ m, invNormWeight a m = 1` when `[Nonempty ι]` and `∀ i, 0 < a i`. -/
@[simp, grind =]
theorem sum_invNormWeight_eq_one [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∑ m, invNormWeight a m = 1 := by
  simp_rw [invNormWeight_eq_inv_div_sum_inv (fun i ↦ (ha i).ne')]
  rw [← sum_div]
  have hsum_pos : 0 < ∑ i, (a i)⁻¹ :=
    sum_pos (fun i _ ↦ inv_pos.mpr (ha i)) univ_nonempty
  exact div_self hsum_pos.ne'

/-- Upper bound `invNormTheta a ≤ a m` for every index `m` when `∀ i, 0 < a i`. -/
theorem invNormTheta_le {a : ι → ℝ} (ha : ∀ i, 0 < a i) (m : ι) :
    invNormTheta a ≤ a m := by
  have hle := invNormWeight_le_one ha m
  rw [invNormWeight_def, div_le_one (ha m)] at hle
  exact hle

/-- Order reversal (flatness prioritization): smaller score `a m₁ ≤ a m₂` yields larger or
equal weight `invNormWeight a m₂ ≤ invNormWeight a m₁`. -/
theorem invNormWeight_antitone {a : ι → ℝ} (ha : ∀ i, 0 < a i) {m₁ m₂ : ι}
    (h : a m₁ ≤ a m₂) : invNormWeight a m₂ ≤ invNormWeight a m₁ := by
  have : Nonempty ι := ⟨m₁⟩
  rw [invNormWeight_def, invNormWeight_def]
  exact div_le_div_of_nonneg_left (invNormTheta_pos ha).le (ha m₁) h

/-- Product identity `invNormWeight a m * a m = invNormTheta a` when `a m ≠ 0`. -/
theorem invNormWeight_mul_self {a : ι → ℝ} {m : ι} (hm : a m ≠ 0) :
    invNormWeight a m * a m = invNormTheta a := by
  rw [invNormWeight_def, div_mul_cancel₀ _ hm]

/-- Arithmetic-harmonic mean inequality: for `M = Fintype.card ι` positive scores,
`M * invNormTheta a ≤ (∑ i, a i) / M`, i.e., `M ^ 2 * invNormTheta a ≤ ∑ i, a i`. -/
theorem card_mul_invNormTheta_le_avg [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (Fintype.card ι : ℝ) * invNormTheta a ≤ (∑ i, a i) / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard_pos, invNormTheta_eq_inv_sum_inv (fun i ↦ (ha i).ne')]
  have hsum_inv_pos : 0 < ∑ i, (a i)⁻¹ :=
    sum_pos (fun i _ ↦ inv_pos.mpr (ha i)) univ_nonempty
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i ↦ √(a i)) (fun i ↦ √((a i)⁻¹))
  have hmid : (∑ i, (√(a i)) ^ 2) = ∑ i, a i :=
    sum_congr rfl fun i _ ↦ Real.sq_sqrt (ha i).le
  have hright : (∑ i, (√((a i)⁻¹)) ^ 2) = ∑ i, (a i)⁻¹ :=
    sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (ha i).le)
  have hprod_one : (∑ i, √(a i) * √((a i)⁻¹)) = Fintype.card ι := by
    calc ∑ i : ι, √(a i) * √((a i)⁻¹)
        = ∑ i : ι, √(a i * (a i)⁻¹) :=
            sum_congr rfl fun i _ ↦ (Real.sqrt_mul (ha i).le _).symm
      _ = ∑ _i : ι, (1 : ℝ) :=
            sum_congr rfl fun i _ ↦ by rw [mul_inv_cancel₀ (ha i).ne', Real.sqrt_one]
      _ = Fintype.card ι := by simp
  rw [hprod_one, hmid, hright] at h1
  calc (Fintype.card ι : ℝ) * (∑ i, (a i)⁻¹)⁻¹ * (Fintype.card ι : ℝ)
      = (Fintype.card ι : ℝ) ^ 2 * (∑ i, (a i)⁻¹)⁻¹ := by ring
    _ ≤ ∑ i, a i := (mul_inv_le_iff₀ hsum_inv_pos).mpr h1

end InverseNormWeights

section GrawaWeightsOnly

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- GRAWA normalization factor `Θ` evaluated at worker gradient norms `‖g (x i)‖`. -/
def grawaTheta (g : E → E) (x : ι → E) : ℝ :=
  invNormTheta (fun i ↦ ‖g (x i)‖)

/-- GRAWA worker weight `β_m` evaluated at worker gradient norms `‖g (x m)‖`. -/
def grawaWeight (g : E → E) (x : ι → E) (m : ι) : ℝ :=
  invNormWeight (fun i ↦ ‖g (x i)‖) m

/-- Definitional expansion of `grawaTheta`. -/
theorem grawaTheta_def (g : E → E) (x : ι → E) :
    grawaTheta g x = invNormTheta (fun i ↦ ‖g (x i)‖) := rfl

/-- Definitional expansion of `grawaWeight`. -/
theorem grawaWeight_def (g : E → E) (x : ι → E) (m : ι) :
    grawaWeight g x m = invNormWeight (fun i ↦ ‖g (x i)‖) m := rfl

/-- Positivity of `grawaWeight` when all workers have nonzero gradients. -/
theorem grawaWeight_pos {g : E → E} {x : ι → E} (hg : ∀ i, g (x i) ≠ 0) (m : ι) :
    0 < grawaWeight g x m :=
  invNormWeight_pos (fun i ↦ norm_pos_iff.mpr (hg i)) m

/-- Simplex sum `∑ m, grawaWeight g x m = 1` when `[Nonempty ι]` and all worker gradients are
nonzero. -/
@[simp, grind =]
theorem sum_grawaWeight_eq_one [Nonempty ι] {g : E → E} {x : ι → E} (hg : ∀ i, g (x i) ≠ 0) :
    ∑ m, grawaWeight g x m = 1 :=
  sum_invNormWeight_eq_one (fun i ↦ norm_pos_iff.mpr (hg i))

/-- Flatness prioritization: a worker with smaller gradient norm receives larger or equal weight. -/
theorem grawaWeight_antitone {g : E → E} {x : ι → E} (hg : ∀ i, g (x i) ≠ 0) {m₁ m₂ : ι}
    (h : ‖g (x m₁)‖ ≤ ‖g (x m₂)‖) : grawaWeight g x m₂ ≤ grawaWeight g x m₁ :=
  invNormWeight_antitone (fun i ↦ norm_pos_iff.mpr (hg i)) h

end GrawaWeightsOnly

section GrawaCenterAndUpdates

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- GRAWA consensus center variable `x_C = ∑ m, β_m • x m`. -/
def grawaCenter (g : E → E) (x : ι → E) : E :=
  ∑ m, grawaWeight g x m • x m

/-- GRAWA distributed pulling update `x_m ← (1 - lam) • x_m + lam • x_C`. -/
def grawaPullStep (lam : ℝ) (xc xm : E) : E :=
  (1 - lam) • xm + lam • xc

/-- Per-iteration GRAWA stochastic gradient step
`x^{t+1} = x^t - eta • (gTilde + lam • (x^t - x_C))`. -/
def grawaIterStep (eta lam : ℝ) (gTilde x xc : E) : E :=
  x - eta • (gTilde + lam • (x - xc))

/-- Definitional expansion of `grawaCenter`. -/
theorem grawaCenter_def (g : E → E) (x : ι → E) :
    grawaCenter g x = ∑ m, grawaWeight g x m • x m := rfl

/-- Definitional expansion of `grawaPullStep`. -/
theorem grawaPullStep_def (lam : ℝ) (xc xm : E) :
    grawaPullStep lam xc xm = (1 - lam) • xm + lam • xc := rfl

/-- Definitional expansion of `grawaIterStep`. -/
theorem grawaIterStep_def (eta lam : ℝ) (gTilde x xc : E) :
    grawaIterStep eta lam gTilde x xc = x - eta • (gTilde + lam • (x - xc)) := rfl

/-- The GRAWA consensus variable `x_C` lies in the convex hull of the worker iterates
whenever all worker gradients are nonzero. -/
theorem grawaCenter_mem_convexHull [Nonempty ι] {g : E → E} {x : ι → E}
    (hg : ∀ i, g (x i) ≠ 0) : grawaCenter g x ∈ convexHull ℝ (Set.range x) := by
  have hsum : ∑ m ∈ (univ : Finset ι), grawaWeight g x m = 1 := sum_grawaWeight_eq_one hg
  have hpos : 0 < ∑ m ∈ (univ : Finset ι), grawaWeight g x m := by rw [hsum]; exact zero_lt_one
  have hmem := (convex_convexHull ℝ (Set.range x)).centerMass_mem
    (fun m _ ↦ (grawaWeight_pos hg m).le) hpos
    (fun m _ ↦ subset_convexHull ℝ (Set.range x) ⟨m, rfl⟩)
  rw [univ.centerMass_eq_of_sum_1 _ hsum] at hmem
  exact hmem

/-- Pulling a worker toward `xc` with strength `lam` scales the distance to `xc` by
`|1 - lam|`. -/
theorem norm_grawaPullStep_sub_eq (lam : ℝ) (xc xm : E) :
    ‖grawaPullStep lam xc xm - xc‖ = |1 - lam| * ‖xm - xc‖ := by
  have hdiff : grawaPullStep lam xc xm - xc = (1 - lam) • (xm - xc) := by
    rw [grawaPullStep_def]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs]

end GrawaCenterAndUpdates

/-! ### Layered Matrix Networks, MGRAWA, and LGRAWA -/

section LayeredModels

/-- Euclidean-Frobenius parameter space of a `K`-layer neural network (`κ` indexing layers, with
layer `k` represented by a real matrix of size `Row k × Col k` equipped with the Frobenius norm). -/
abbrev LayeredModel (κ : Type*) (Row Col : κ → Type*) : Type _ :=
  PiLp 2 (fun k : κ ↦ Matrix (Row k) (Col k) ℝ)

section LayeredNetworkOperations

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {Row Col : κ → Type*} [∀ k, Fintype (Row k)] [∀ k, Fintype (Col k)]

/-- Accumulated stochastic gradient matrix `G_{m,k} = ∑ n, g_{m,k}^n` at worker `m` and layer
`k` over a subset of `N` samples. -/
def mgrawaLayerAccum {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (m : ι) (k : κ) : Matrix (Row k) (Col k) ℝ :=
  ∑ n, g m k n

/-- MGRAWA worker score `A_m = ∑ k, ‖G_{m,k}‖_F` summing layer Frobenius norms. -/
def mgrawaAccumScore {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (m : ι) : ℝ :=
  ∑ k, ‖mgrawaLayerAccum g m k‖

/-- MGRAWA worker weight `β_m` inversely proportional to `A_m`. -/
def mgrawaWeight {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (m : ι) : ℝ :=
  invNormWeight (mgrawaAccumScore g) m

/-- MGRAWA center model `x_C = ∑ m, β_m • x_m` applying the same scalar weight `β_m` across all
layers. -/
def mgrawaCenter {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (x : ι → LayeredModel κ Row Col) : LayeredModel κ Row Col :=
  ∑ m, mgrawaWeight g m • x m

omit [Fintype ι] in
/-- Euclidean-Frobenius norm bound for MGRAWA: the full-model Frobenius norm
`√(∑ k, ‖G_{m,k}‖_F ^ 2)` is bounded above by the sum of layer Frobenius norms
`A_m = ∑ k, ‖G_{m,k}‖_F`. -/
theorem norm_toLp_mgrawaLayerAccum_le {N : ℕ}
    (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ) (m : ι) :
    ‖(WithLp.toLp 2 (mgrawaLayerAccum g m) : LayeredModel κ Row Col)‖ ≤
      mgrawaAccumScore g m := by
  rw [PiLp.norm_eq_of_L2, mgrawaAccumScore, Real.sqrt_le_iff]
  refine ⟨sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  exact sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg (mgrawaLayerAccum g m k)

omit [Fintype ι] in
/-- Triangle inequality bound for MGRAWA: when layers have uniform shape `R × C`, summing layer
Frobenius norms dominates the Frobenius norm of the summed layer matrices,
`‖∑ k, G_{m,k}‖_F ≤ A_m`. -/
theorem norm_sum_mgrawaLayerAccum_le {R C : Type*} [Fintype R] [Fintype C] {N : ℕ}
    (g : ι → κ → Fin N → Matrix R C ℝ) (m : ι) :
    ‖∑ k, mgrawaLayerAccum g m k‖ ≤ mgrawaAccumScore g m :=
  norm_sum_le univ (fun k ↦ mgrawaLayerAccum g m k)

/-- LGRAWA layer-level score `A_m^k = ‖G_{m,k}‖_F`. -/
def lgrawaAccumScore {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (m : ι) (k : κ) : ℝ :=
  ‖mgrawaLayerAccum g m k‖

/-- LGRAWA layer-wise weight `β_m^k` for worker `m` at layer `k`. -/
def lgrawaWeight {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (m : ι) (k : κ) : ℝ :=
  invNormWeight (fun i ↦ lgrawaAccumScore g i k) m

/-- LGRAWA consensus model `x_C = construct(x_C^1, ..., x_C^K)` where each layer `k` is
averaged independently using `β_m^k`. -/
def lgrawaCenter {N : ℕ} (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (x : ι → LayeredModel κ Row Col) : LayeredModel κ Row Col :=
  WithLp.toLp 2 fun k ↦ ∑ m, lgrawaWeight g m k • x m k

omit [Fintype κ] in
/-- Layer-wise simplex normalization `∑ m, β_m^k = 1` for every layer `k`. -/
theorem sum_lgrawaWeight_eq_one [Nonempty ι] {N : ℕ}
    (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (k : κ) (hg : ∀ m, mgrawaLayerAccum g m k ≠ 0) :
    ∑ m, lgrawaWeight g m k = 1 :=
  sum_invNormWeight_eq_one (fun m ↦ norm_pos_iff.mpr (hg m))

/-- Total weight conservation `∑ k, ∑ m, β_m^k = Fintype.card κ` across all `K` layers. -/
theorem sum_sum_lgrawaWeight_eq_card [Nonempty ι] {N : ℕ}
    (g : ι → (k : κ) → Fin N → Matrix (Row k) (Col k) ℝ)
    (hg : ∀ m k, mgrawaLayerAccum g m k ≠ 0) :
    ∑ k, ∑ m, lgrawaWeight g m k = (Fintype.card κ : ℝ) := by
  simp_rw [sum_lgrawaWeight_eq_one g _ (fun m ↦ hg m _), sum_const, card_univ, nsmul_eq_mul,
    mul_one]

/-- Concrete 2-worker, 6-layer witness illustrating the structural divergence between MGRAWA and
LGRAWA: MGRAWA assigns identical relative worker weights across all 6 layers (here favoring worker 1
uniformly with `A_0 = 33 > 18 = A_1`), whereas LGRAWA assigns strictly larger weight to worker 0 on
mature layers `0, 1, 2` and strictly larger weight to worker 1 on mature layers `3, 4, 5`. -/
theorem mgrawa_vs_lgrawa_two_worker_witness :
    let g : Fin 2 → (k : Fin 6) → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun m k _ ↦ Matrix.of fun _ _ ↦
        if m = 0 then (if k.val < 3 then 1 else 10)
        else (if k.val < 3 then 5 else 1)
    (mgrawaWeight g 0 < mgrawaWeight g 1) ∧
      (∀ k : Fin 6, k.val < 3 → lgrawaWeight g 1 k < lgrawaWeight g 0 k) ∧
      (∀ k : Fin 6, 3 ≤ k.val → lgrawaWeight g 0 k < lgrawaWeight g 1 k) := by
  intro g
  have hnorm_val : ∀ m k, ‖mgrawaLayerAccum g m k‖ =
      if m = (0 : Fin 2) then (if k.val < 3 then (1 : ℝ) else 10)
      else (if k.val < 3 then 5 else 1) := by
    intro m k
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    fin_cases m <;> by_cases hk : k.val < 3 <;>
      simp [g, mgrawaLayerAccum, hk]
  have hA0 : mgrawaAccumScore g 0 = 33 := by
    simp only [mgrawaAccumScore, hnorm_val, Fin.sum_univ_six, Fin.isValue]
    norm_num
  have hA1 : mgrawaAccumScore g 1 = 18 := by
    simp only [mgrawaAccumScore, hnorm_val, Fin.sum_univ_six, Fin.isValue]
    norm_num
  refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hpos : ∀ i : Fin 2, 0 < mgrawaAccumScore g i := by
      intro i
      rcases i with ⟨i, hi⟩
      interval_cases i
      · change 0 < mgrawaAccumScore g 0; rw [hA0]; norm_num
      · change 0 < mgrawaAccumScore g 1; rw [hA1]; norm_num
    rw [mgrawaWeight, mgrawaWeight, invNormWeight_def, invNormWeight_def]
    refine div_lt_div_of_pos_left (invNormTheta_pos hpos) ?_ ?_
    · rw [hA1]; norm_num
    · rw [hA0, hA1]; norm_num
  · have hpos : ∀ i : Fin 2, 0 < lgrawaAccumScore g i k := by
      intro i
      rw [lgrawaAccumScore, hnorm_val]
      rcases i with ⟨i, hi⟩
      interval_cases i <;> simp [hk]
    rw [lgrawaWeight, lgrawaWeight, invNormWeight_def, invNormWeight_def]
    refine div_lt_div_of_pos_left (invNormTheta_pos hpos) ?_ ?_
    · rw [lgrawaAccumScore, hnorm_val]; simp [hk]
    · rw [lgrawaAccumScore, lgrawaAccumScore, hnorm_val, hnorm_val]; simp [hk]
  · have hk' : ¬ k.val < 3 := by omega
    have hpos : ∀ i : Fin 2, 0 < lgrawaAccumScore g i k := by
      intro i
      rw [lgrawaAccumScore, hnorm_val]
      rcases i with ⟨i, hi⟩
      interval_cases i <;> simp [hk']
    rw [lgrawaWeight, lgrawaWeight, invNormWeight_def, invNormWeight_def]
    refine div_lt_div_of_pos_left (invNormTheta_pos hpos) ?_ ?_
    · rw [lgrawaAccumScore, hnorm_val]; simp [hk']
    · rw [lgrawaAccumScore, lgrawaAccumScore, hnorm_val, hnorm_val]; simp [hk']

end LayeredNetworkOperations

end LayeredModels

/-! ### Local-GRAWA Exponential Moving Average Estimator -/

section LocalGrawaEma

/-- Exponential moving average of gradient norms in Local-MGRAWA / Local-LGRAWA:
`g_mvg(0) = 0` and `g_mvg(t + 1) = gamma * g_mvg(t) + (1 - gamma) * gCur t`. -/
def localGrawaEma (gamma : ℝ) (gCur : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => gamma * localGrawaEma gamma gCur t + (1 - gamma) * gCur t

/-- Base case `localGrawaEma gamma gCur 0 = 0`. -/
@[simp, grind =]
theorem localGrawaEma_zero (gamma : ℝ) (gCur : ℕ → ℝ) :
    localGrawaEma gamma gCur 0 = 0 := rfl

/-- Recurrence relation `localGrawaEma gamma gCur (t + 1) = gamma * localGrawaEma gamma gCur t +
(1 - gamma) * gCur t`. -/
@[simp, grind =]
theorem localGrawaEma_succ (gamma : ℝ) (gCur : ℕ → ℝ) (t : ℕ) :
    localGrawaEma gamma gCur (t + 1) =
      gamma * localGrawaEma gamma gCur t + (1 - gamma) * gCur t := rfl

/-- Bias-scaled gradient-norm estimate `g_est(t) = gamma * g_mvg(t) / (1 - gamma ^ t)` in
Local-GRAWA. -/
def localGrawaEst (gamma : ℝ) (gCur : ℕ → ℝ) (t : ℕ) : ℝ :=
  gamma * localGrawaEma gamma gCur t / (1 - gamma ^ t)

/-- Nonnegativity of `localGrawaEma` for `gamma ∈ [0, 1]` and nonnegative observations `gCur`. -/
theorem localGrawaEma_nonneg {gamma : ℝ} (h0 : 0 ≤ gamma) (h1 : gamma ≤ 1)
    {gCur : ℕ → ℝ} (hg : ∀ t, 0 ≤ gCur t) (t : ℕ) :
    0 ≤ localGrawaEma gamma gCur t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [localGrawaEma_succ]
    exact add_nonneg (mul_nonneg h0 ih) (mul_nonneg (sub_nonneg.mpr h1) (hg k))

/-- Closed-form geometric-series representation of `localGrawaEma`:
`localGrawaEma gamma gCur t = (1 - gamma) * ∑ s ∈ range t, gamma ^ (t - 1 - s) * gCur s`. -/
theorem localGrawaEma_eq_sum (gamma : ℝ) (gCur : ℕ → ℝ) (t : ℕ) :
    localGrawaEma gamma gCur t =
      (1 - gamma) * ∑ s ∈ range t, gamma ^ (t - 1 - s) * gCur s := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [localGrawaEma_succ, ih, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, mul_add]
    have hshift :
        gamma * ((1 - gamma) * ∑ s ∈ range k, gamma ^ (k - 1 - s) * gCur s) =
          (1 - gamma) * ∑ s ∈ range k, gamma ^ (k - s) * gCur s := by
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := mem_range.mp hs
      have hexp : k - s = k - 1 - s + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hshift]

/-- Evaluation of `localGrawaEst` on a constant gradient-norm stream `gCur ≡ c` (`t ≥ 1`,
`0 ≤ gamma < 1`): `localGrawaEst gamma (fun _ ↦ c) t = gamma * c`. -/
theorem localGrawaEst_const {gamma : ℝ} (h0 : 0 ≤ gamma) (h1 : gamma < 1) (c : ℝ)
    {t : ℕ} (ht : 0 < t) :
    localGrawaEst gamma (fun _ ↦ c) t = gamma * c := by
  have hema : localGrawaEma gamma (fun _ ↦ c) t = c * (1 - gamma ^ t) := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [localGrawaEma_succ, localGrawaEma_zero, mul_zero, zero_add, pow_one]
      ring
    | succ k _ ih =>
      rw [localGrawaEma_succ, ih]
      ring
  have hpow_lt : gamma ^ t < 1 := pow_lt_one₀ h0 h1 ht.ne'
  have hden : 1 - gamma ^ t ≠ 0 := sub_ne_zero.mpr hpow_lt.ne'
  rw [localGrawaEst, hema]
  field_simp [hden]

end LocalGrawaEma

end Papers.arxiv_2403_04206

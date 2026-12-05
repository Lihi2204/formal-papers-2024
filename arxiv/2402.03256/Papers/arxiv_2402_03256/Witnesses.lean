module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v1),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03256.ExcessRegret
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Logistic.Moments

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Extreme
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Concrete Logistic Helpers, 1D Polyhedron Geometry, and Joint Witness

Concrete logistic-distribution Lipschitz log-density lemmas, one-dimensional ball extreme-point and
polyhedral loss formulas, and a complete joint intended-domain non-vacuity witness for Michael Huang
and Vishal Gupta, *Decision-Focused Learning with Directional Gradients* (`arXiv:2402.03256v1`).

## Main declarations

* `Papers.«arxiv-2402.03256».eucl1Equiv`,
  `Papers.«arxiv-2402.03256».isLipschitzLogDensity_logisticPDFReal`,
  `Papers.«arxiv-2402.03256».isLipschitzLogDensity_finsetSum`, and
  `Papers.«arxiv-2402.03256».map_logisticMeasure_eucl1Equiv`: `1 / s`-Lipschitz log-density of
  one-dimensional logistic distributions, closure under positive finite convex mixtures, and
  pushforward identity to `EuclideanSpace ℝ (Fin 1)`.
* `Papers.«arxiv-2402.03256».vPoly`,
  `Papers.«arxiv-2402.03256».vPoly_injective`,
  `Papers.«arxiv-2402.03256».closedBall_zero_extremePoints`,
  `Papers.«arxiv-2402.03256».closedBall_zero_isConvexPolyhedron`,
  `Papers.«arxiv-2402.03256».trueDecisionLoss_vPoly`,
  `Papers.«arxiv-2402.03256».pgbLoss_closedBall_le`,
  `Papers.«arxiv-2402.03256».pgbLoss_closedBall_ge`,
  `Papers.«arxiv-2402.03256».pgbLoss_closedBall_of_nonpos`, and
  `Papers.«arxiv-2402.03256».pgbLoss_closedBall_of_ge`: extreme points, vertex tie-breaking
  policies, and piecewise PGB/true decision loss formulas on `[-B, B]`.
* `Papers.«arxiv-2402.03256».condDistrib_const_withDensity`: conditional-density helper for
  constant-response models.
* `Papers.«arxiv-2402.03256».intended_domain_joint_witness`: concrete non-degenerate intended-domain
  model (`Ω = ℝ`, `d = 1`, `μ = logisticMeasure 0 1`, `Z = closedBall 0 1`, `B = 1`, `L = 1`,
  `ν = 3`, three-predictor affine class, and Borel-measurable ERM minimizers for every `n > 0`)
  jointly satisfying every hypothesis of the paper's generalization and excess-regret theorems,
  with strict separation of risks and positive multivariate Rademacher complexity `1`.

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v1`):

* `\label{assn:Boundedness}`, `\label{assm:smooth-density}`, `\label{assn:BoundedVCDimension}`
  (`1_Main.tex:335-336, 522-524, 607-614`): `intended_domain_joint_witness`.

## Formalization notes

None for the results in this module; see `ErrataCounterexamples` and `ErrataFixedBandwidth` for
compiling genuine-carrier counterexamples to scaling factors and fixed-bandwidth claims in
`arXiv:2402.03256v1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### 1D logistic log-density Lipschitzness and pushforward identities -/

section LogisticHelpers

/-- Measurable equivalence identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
def eucl1Equiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun t := t 0
  left_inv _ := rfl
  right_inv t := by ext i; fin_cases i; rfl
  measurable_toFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).measurable
  measurable_invFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

@[simp]
theorem eucl1Equiv_apply (x : ℝ) :
    eucl1Equiv x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := rfl

@[simp]
theorem eucl1Equiv_symm_apply (t : EuclideanSpace ℝ (Fin 1)) :
    eucl1Equiv.symm t = t 0 := rfl

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma inner_fin1_eq_mul (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma abs_sub_two_mul_log_one_add_exp_le (a b : ℝ) :
    |(a - b) - 2 * (Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b))| ≤ |a - b| := by
  have hle_case : ∀ x y : ℝ, x ≤ y →
      |(x - y) - 2 * (Real.log (1 + Real.exp x) - Real.log (1 + Real.exp y))| ≤ |x - y| := by
    intro x y hxy
    have h0 : 0 ≤ Real.log (1 + Real.exp y) - Real.log (1 + Real.exp x) := by
      rw [sub_nonneg]
      exact Real.log_le_log (by positivity) (by gcongr)
    have h1 : Real.log (1 + Real.exp y) - Real.log (1 + Real.exp x) ≤ y - x := by
      have hexp : Real.exp (x - y) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy)
      have hmul : 1 + Real.exp y ≤ Real.exp (y - x) * (1 + Real.exp x) := by
        calc 1 + Real.exp y
            = Real.exp (y - x) * Real.exp (x - y) + Real.exp (y - x) * Real.exp x := by
              rw [← Real.exp_add, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero,
                sub_add_cancel, add_comm]
          _ = Real.exp (y - x) * (Real.exp (x - y) + Real.exp x) := by ring
          _ ≤ Real.exp (y - x) * (1 + Real.exp x) := by gcongr
      have hlog := Real.log_le_log (by positivity) hmul
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    rw [show (x - y) - 2 * (Real.log (1 + Real.exp x) - Real.log (1 + Real.exp y)) =
        2 * (Real.log (1 + Real.exp y) - Real.log (1 + Real.exp x)) - (y - x) by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total a b with hab | hba
  · exact hle_case a b hab
  · simpa only [abs_sub_comm a b, show (b - a) - 2 * (Real.log (1 + Real.exp b) -
      Real.log (1 + Real.exp a)) =
      -((a - b) - 2 * (Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b))) by ring,
      abs_neg] using hle_case b a hba

/-- One-dimensional logistic density on `EuclideanSpace ℝ (Fin 1)` has `(1 / s)`-Lipschitz
logarithm for any `0 < s`. -/
theorem isLipschitzLogDensity_logisticPDFReal {m s : ℝ} (hs : 0 < s) :
    IsLipschitzLogDensity (1 / s)
      (fun t : EuclideanSpace ℝ (Fin 1) ↦ TauCeti.Probability.logisticPDFReal m s (t 0)) := by
  refine ⟨one_div_pos.mpr hs, fun t ↦ TauCeti.Probability.logisticPDFReal_pos hs m (t 0),
    fun t t' ↦ ?_⟩
  have hlog : ∀ x : ℝ,
      Real.log (TauCeti.Probability.logisticPDFReal m s x) =
        -((x - m) / s) - Real.log s - 2 * Real.log (1 + Real.exp (-((x - m) / s))) := fun x ↦ by
    rw [TauCeti.Probability.logisticPDFReal_of_pos hs m x,
      Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_mul hs.ne' (by positivity), Real.log_exp,
      Real.log_pow]; norm_num; ring
  rw [hlog (t 0), hlog (t' 0)]
  set a : ℝ := -((t 0 - m) / s)
  set b : ℝ := -((t' 0 - m) / s)
  have hsub : (a - Real.log s - 2 * Real.log (1 + Real.exp a)) -
      (b - Real.log s - 2 * Real.log (1 + Real.exp b)) =
      (a - b) - 2 * (Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b)) := by ring
  rw [hsub]
  have hab : |a - b| = (1 / s) * ‖t - t'‖ := by
    have hnorm : ‖t - t'‖ = |t 0 - t' 0| := norm_fin1_eq_abs (t - t')
    rw [hnorm]
    have heq : a - b = (t' 0 - t 0) / s := by dsimp [a, b]; ring
    rw [heq, abs_div, abs_of_pos hs, abs_sub_comm, one_div, div_eq_inv_mul]
  exact (abs_sub_two_mul_log_one_add_exp_le a b).trans_eq hab

/-- Finite positive-weight mixtures preserve `IsLipschitzLogDensity L`. -/
theorem isLipschitzLogDensity_finsetSum {d : ℕ} {L : ℝ} (hL : 0 < L)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i ∈ s, IsLipschitzLogDensity L (g i)) :
    IsLipschitzLogDensity L (fun t ↦ ∑ i ∈ s, w i * g i t) := by
  refine ⟨hL, fun t ↦ Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) ((hg i hi).2.1 t)) hs, ?_⟩
  have hpt : ∀ t t', ∑ i ∈ s, w i * g i t ≤ Real.exp (L * ‖t - t'‖) * ∑ i ∈ s, w i * g i t' := by
    intro t t'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hratio : Real.log (g i t) - Real.log (g i t') ≤ L * ‖t - t'‖ :=
      (abs_le.mp ((hg i hi).2.2 t t')).2
    have hexp : g i t ≤ Real.exp (L * ‖t - t'‖) * g i t' := by
      have h1 := Real.exp_le_exp.mpr hratio
      rw [Real.exp_sub, Real.exp_log ((hg i hi).2.1 t), Real.exp_log ((hg i hi).2.1 t')] at h1
      exact (div_le_iff₀ ((hg i hi).2.1 t')).mp h1
    have hmul := mul_le_mul_of_nonneg_left hexp (hw i hi).le
    linarith
  intro t t'
  have hpos_t : 0 < ∑ i ∈ s, w i * g i t :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) ((hg i hi).2.1 t)) hs
  have hpos_t' : 0 < ∑ i ∈ s, w i * g i t' :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) ((hg i hi).2.1 t')) hs
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h2 := Real.log_le_log hpos_t' (hpt t' t)
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_t.ne', Real.log_exp, norm_sub_rev] at h2
    linarith
  · have h1 := Real.log_le_log hpos_t (hpt t t')
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_t'.ne', Real.log_exp] at h1
    linarith

/-- Pushforward of `logisticMeasure m s` to `EuclideanSpace ℝ (Fin 1)` equals Lebesgue measure
weighted by `ENNReal.ofReal (logisticPDFReal m s (t 0))`. -/
theorem map_logisticMeasure_eucl1Equiv (m s : ℝ) :
    (TauCeti.Probability.logisticMeasure m s).map eucl1Equiv =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        (fun t ↦ ENNReal.ofReal (TauCeti.Probability.logisticPDFReal m s (t 0))) := by
  let v : EuclideanSpace ℝ (Fin 1) := eucl1Equiv 1
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_fin1_eq_abs]; simp [v]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have : ‖v‖ = 0 := by simp [h]
    linarith
  have hvol :
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) = (volume : Measure ℝ).map eucl1Equiv := by
    have h := MeasureTheory.volume_eq_of_finrank_eq_one
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hv_ne
    have hen : ‖v‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]
      congr 1
      exact NNReal.coe_injective (by simpa using hv_norm)
    have hfun : (fun x : ℝ ↦ x • v) = (eucl1Equiv : ℝ → EuclideanSpace ℝ (Fin 1)) := by
      ext x i; fin_cases i; simp [v]
    simpa only [hen, one_smul, hfun] using h
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
    MeasurableEquiv.map_withDensity eucl1Equiv volume (TauCeti.Probability.logisticPDF m s), ← hvol]
  congr 1; funext t
  exact TauCeti.Probability.logisticPDF_eq_ofReal m s (t 0)

end LogisticHelpers

/-! ### 1D ball `[-B, B]` geometry and PGB/plug-in formulas -/

section OneDimPolyhedron

/-- Explicit value objective `V(t) = -B * |t 0|` on the 1D ball `closedBall 0 B`. -/
theorem valueObj_closedBall_zero {B : ℝ} (hB : 0 < B) (t : EuclideanSpace ℝ (Fin 1)) :
    valueObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) t = -B * |t 0| := by
  let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
  have hZne : Z.Nonempty := ⟨0, Metric.mem_closedBall_self hB.le⟩
  have hZc : IsCompact Z := isCompact_closedBall 0 B
  rw [← norm_fin1_eq_abs t]
  refine le_antisymm ?_ (le_valueObj_of_forall hZne t fun z hz ↦ ?_)
  · by_cases ht : t = 0
    · simpa [ht] using valueObj_le hZc t (Metric.mem_closedBall_self hB.le)
    · have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.2 ht
      let z₀ : EuclideanSpace ℝ (Fin 1) := (-B * ‖t‖⁻¹) • t
      have hz₀ : z₀ ∈ Z := by
        dsimp only [Z, z₀]
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_neg, abs_of_pos hB, abs_of_nonneg (inv_nonneg.2 hnorm_pos.le), mul_assoc,
          inv_mul_cancel₀ hnorm_pos.ne', mul_one]
      have hinner : ⟪t, z₀⟫ = -B * ‖t‖ := by
        dsimp only [z₀]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hnorm_pos.ne']
      exact (valueObj_le hZc t hz₀).trans_eq hinner
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hcs := abs_real_inner_le_norm t z
    have hmul : ‖t‖ * ‖z‖ ≤ B * ‖t‖ := by
      calc ‖t‖ * ‖z‖ ≤ ‖t‖ * B := mul_le_mul_of_nonneg_left hz (norm_nonneg t)
        _ = B * ‖t‖ := mul_comm _ _
    linarith [(abs_le.1 hcs).1]

/-- Canonical two-vertex enumeration `![-B, B]` of the extreme points of `closedBall 0 B ⊆ ℝ^1`. -/
def vPoly (B : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![eucl1Equiv (-B), eucl1Equiv B]

/-- Injectivity of `vPoly B` for `0 < B`. -/
theorem vPoly_injective {B : ℝ} (hB : 0 < B) : Function.Injective (vPoly B) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hij
    change -B = B at h
    linarith
  · exfalso
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hij
    change B = -B at h
    linarith
  · rfl

/-- The extreme points of `closedBall 0 B ⊆ ℝ^1` equal `Set.range (vPoly B)`. -/
theorem closedBall_zero_extremePoints {B : ℝ} (hB : 0 < B) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B).extremePoints ℝ = Set.range (vPoly B) := by
  set Z := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B
  have hmem_z : ∀ w : EuclideanSpace ℝ (Fin 1), w ∈ Z ↔ |w 0| ≤ B := fun w ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
  ext w
  constructor
  · intro hw
    rw [mem_extremePoints_iff_left] at hw
    by_contra hnot
    have hne_neg : w ≠ eucl1Equiv (-B) := fun h ↦ hnot ⟨0, by simp [vPoly, h]⟩
    have hne_pos : w ≠ eucl1Equiv B := fun h ↦ hnot ⟨1, by simp [vPoly, h]⟩
    have hw_bd : |w 0| ≤ B := (hmem_z w).mp hw.1
    have hlt_pos : w 0 < B := lt_of_le_of_ne (le_trans (le_abs_self _) hw_bd) fun h ↦
      hne_pos (eucl1Equiv.symm.injective (by simp [h]))
    have hgt_neg : -B < w 0 := lt_of_le_of_ne (by linarith [(abs_le.mp hw_bd).1]) fun h ↦
      hne_neg (eucl1Equiv.symm.injective (by simp [h]))
    set eps : ℝ := min (B - w 0) (w 0 + B)
    have heps : 0 < eps := lt_min (sub_pos.mpr hlt_pos) (by linarith)
    have hx1 : w - eucl1Equiv eps ∈ Z := (hmem_z _).mpr (abs_le.mpr ⟨by
      have := min_le_right (B - w 0) (w 0 + B)
      simp only [PiLp.sub_apply, eucl1Equiv_apply]; linarith, by
      have := le_abs_self (w 0)
      simp only [PiLp.sub_apply, eucl1Equiv_apply]; linarith⟩)
    have hx2 : w + eucl1Equiv eps ∈ Z := (hmem_z _).mpr (abs_le.mpr ⟨by
      have := neg_abs_le (w 0)
      simp only [PiLp.add_apply, eucl1Equiv_apply]; linarith, by
      have := min_le_left (B - w 0) (w 0 + B)
      simp only [PiLp.add_apply, eucl1Equiv_apply]; linarith⟩)
    have hseg : w ∈ openSegment ℝ (w - eucl1Equiv eps) (w + eucl1Equiv eps) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, eucl1Equiv_apply]; ring
    have heq := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hw.2 _ hx1 _ hx2 hseg)
    simp only [PiLp.sub_apply, eucl1Equiv_apply] at heq
    linarith
  · rintro ⟨i, rfl⟩
    rw [mem_extremePoints_iff_left]
    fin_cases i
    · refine ⟨(hmem_z _).mpr ?_, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
      · change |(-B : ℝ)| ≤ B; rw [abs_neg, abs_of_pos hB]
      · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hcomb
        change a * x₁ 0 + b * x₂ 0 = -B at h0
        have hx1_bd : -B ≤ x₁ 0 := (abs_le.mp ((hmem_z x₁).mp hx₁)).1
        have hx2_bd : -B ≤ x₂ 0 := (abs_le.mp ((hmem_z x₂).mp hx₂)).1
        have hx1_eq : x₁ 0 = -B := by nlinarith
        ext j; fin_cases j; exact hx1_eq
    · refine ⟨(hmem_z _).mpr ?_, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
      · change |B| ≤ B; rw [abs_of_pos hB]
      · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hcomb
        change a * x₁ 0 + b * x₂ 0 = B at h0
        have hx1_bd : x₁ 0 ≤ B := (abs_le.mp ((hmem_z x₁).mp hx₁)).2
        have hx2_bd : x₂ 0 ≤ B := (abs_le.mp ((hmem_z x₂).mp hx₂)).2
        have hx1_eq : x₁ 0 = B := by nlinarith
        ext j; fin_cases j; exact hx1_eq

/-- Every 1D closed ball `closedBall 0 B` is a convex polyhedron. -/
theorem closedBall_zero_isConvexPolyhedron (B : ℝ) :
    TauCeti.IsConvexPolyhedron (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) := by
  rw [TauCeti.isConvexPolyhedron_iff]
  let coord := (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toContinuousAffineMap
  have hcoord : ∀ x, coord x = x 0 := fun x ↦ by
    simp [coord, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  let g0 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := coord - ContinuousAffineMap.const ℝ _ B
  let g1 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := -coord - ContinuousAffineMap.const ℝ _ B
  refine ⟨2, ![g0, g1], Set.ext fun x ↦ ?_⟩
  change x ∈ Metric.closedBall 0 B ↔ ∀ i : Fin 2, (![g0, g1] i) x ≤ 0
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs, abs_le]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    g0, g1, ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, hcoord]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Explicit formula for `polyhedralBestIdx (vPoly B) t`. -/
theorem polyhedralBestIdx_vPoly {B : ℝ} (hB : 0 < B) (t : EuclideanSpace ℝ (Fin 1)) :
    polyhedralBestIdx (vPoly B) t = if 0 ≤ t 0 then 0 else 1 := by
  have hi0 : ⟪t, vPoly B 0⟫ = -(B * t 0) := by
    rw [inner_fin1_eq_mul]; change t 0 * (-B) = -(B * t 0); ring
  have hi1 : ⟪t, vPoly B 1⟫ = B * t 0 := by
    rw [inner_fin1_eq_mul]; change t 0 * B = B * t 0; ring
  split_ifs with ht
  · exact Fin.le_zero_iff.mp (polyhedralBestIdx_le (vPoly B) t fun m ↦ by
      fin_cases m <;> dsimp
      · exact le_rfl
      · rw [hi0, hi1]; nlinarith)
  · have hlt : t 0 < 0 := lt_of_not_ge ht
    exact (polyhedralBestIdx_eq_iff (vPoly B) t 1).mpr
      ⟨fun m ↦ by
        fin_cases m <;> dsimp
        · rw [hi0, hi1]; nlinarith
        · exact le_rfl,
       fun j hj ↦ by
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        rw [hi0, hi1]; nlinarith⟩

/-- Explicit formula for `polyhedralPolicy (vPoly B) t`. -/
theorem polyhedralPolicy_vPoly {B : ℝ} (hB : 0 < B) (t : EuclideanSpace ℝ (Fin 1)) :
    polyhedralPolicy (vPoly B) t = if 0 ≤ t 0 then eucl1Equiv (-B) else eucl1Equiv B := by
  rw [polyhedralPolicy_def, polyhedralBestIdx_vPoly hB t]
  split_ifs <;> simp [vPoly]

/-- Explicit true decision loss for `polyhedralPolicy (vPoly B)` on 1D Euclidean inputs. -/
theorem trueDecisionLoss_vPoly {B : ℝ} (hB : 0 < B) (u s : ℝ) :
    trueDecisionLoss (polyhedralPolicy (vPoly B)) (eucl1Equiv u) (eucl1Equiv s) =
      if 0 ≤ u then -(B * s) else B * s := by
  rw [trueDecisionLoss_apply, polyhedralPolicy_vPoly hB, inner_fin1_eq_mul]
  have hu : (eucl1Equiv u) 0 = u := rfl
  rw [hu]
  split_ifs
  · change s * (-B) = -(B * s); ring
  · change s * B = B * s; ring

/-- Boundedness witness for `closedBall 0 B ⊆ EuclideanSpace ℝ (Fin 1)`. -/
theorem hasBoundedFeasibleSet_closedBall {B : ℝ} (hB : 0 < B) :
    HasBoundedFeasibleSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) B :=
  (hasBoundedFeasibleSet_iff _ _).mpr
    ⟨⟨0, Metric.mem_closedBall_self hB.le⟩, isCompact_closedBall 0 B, hB, fun _ hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩

/-- Uniform upper bound `pgbLoss (closedBall 0 B) h (eucl1Equiv u) (eucl1Equiv s) ≤ B` for
`s = ±1`. -/
theorem pgbLoss_closedBall_le {B h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (u : ℝ) :
    pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) h (eucl1Equiv u) (eucl1Equiv s) ≤
      B := by
  have hyn : ‖eucl1Equiv s‖ ≤ 1 := by
    rw [norm_fin1_eq_abs]
    rcases hs with rfl | rfl <;> simp
  exact (abs_le.mp (abs_pgbLoss_le_of_norm_le_one
    (hasBoundedFeasibleSet_closedBall hB) hh (eucl1Equiv u) hyn)).2

/-- Uniform lower bound `-B ≤ pgbLoss (closedBall 0 B) h (eucl1Equiv u) (eucl1Equiv s)` for
`s = ±1`. -/
theorem pgbLoss_closedBall_ge {B h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (u : ℝ) :
    -B ≤ pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) h
      (eucl1Equiv u) (eucl1Equiv s) := by
  have hyn : ‖eucl1Equiv s‖ ≤ 1 := by
    rw [norm_fin1_eq_abs]
    rcases hs with rfl | rfl <;> simp
  exact (abs_le.mp (abs_pgbLoss_le_of_norm_le_one
    (hasBoundedFeasibleSet_closedBall hB) hh (eucl1Equiv u) hyn)).1

/-- Exact ceiling `pgbLoss = B` when `u * s ≤ 0` and `s = ±1`. -/
theorem pgbLoss_closedBall_of_nonpos {B h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u * s ≤ 0) :
    pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) h (eucl1Equiv u) (eucl1Equiv s) =
      B := by
  rw [pgbLoss_apply, valueObj_closedBall_zero hB, valueObj_closedBall_zero hB]
  have hu0 : (eucl1Equiv u) 0 = u := rfl
  have hsub : (eucl1Equiv u - h • eucl1Equiv s) 0 = u - h * s := rfl
  rw [hu0, hsub]
  rcases hs with rfl | rfl
  · rw [mul_one] at hu
    rw [abs_of_nonpos hu, abs_of_nonpos (by linarith)]
    field_simp [hh.ne']; ring
  · rw [mul_neg_one, neg_nonpos] at hu
    rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    field_simp [hh.ne']; ring

/-- Exact floor `pgbLoss = -B` when `h ≤ u * s` and `s = ±1`. -/
theorem pgbLoss_closedBall_of_ge {B h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : h ≤ u * s) :
    pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B) h (eucl1Equiv u) (eucl1Equiv s) =
      -B := by
  rw [pgbLoss_apply, valueObj_closedBall_zero hB, valueObj_closedBall_zero hB]
  have hu0 : (eucl1Equiv u) 0 = u := rfl
  have hsub : (eucl1Equiv u - h • eucl1Equiv s) 0 = u - h * s := rfl
  rw [hu0, hsub]
  rcases hs with rfl | rfl
  · rw [mul_one] at hu
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [hh.ne']; ring
  · rw [mul_neg_one, le_neg] at hu
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    field_simp [hh.ne']; ring

end OneDimPolyhedron

/-! ### Joint intended-domain non-vacuity witness -/

section JointWitness

/-- When `Y` is a.s. constant (`Y = fun _ ↦ y₀`) and `μ.map T` equals
`volume.withDensity (ENNReal.ofReal ∘ g)`, the conditional distribution `condDistrib T Y μ y` equals
that weighted Lebesgue measure `(μ.map Y)`-a.e. -/
theorem condDistrib_const_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (y₀ : EuclideanSpace ℝ (Fin d)) (hY : Y = fun _ ↦ y₀)
    {T : Ω → EuclideanSpace ℝ (Fin d)} (hT_meas : Measurable T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmap : μ.map T = (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun t ↦ ENNReal.ofReal (g t))) :
    ∀ᵐ y ∂(μ.map Y), ProbabilityTheory.condDistrib T Y μ y =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun t ↦ ENNReal.ofReal (g t)) := by
  subst hY
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity (fun t ↦ ENNReal.ofReal (g t))
  have : IsProbabilityMeasure ν := by
    dsimp only [ν]; rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).2 inferInstance
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := Kernel.const _ ν
  have hcond_eq : ProbabilityTheory.condDistrib T (fun _ : Ω ↦ y₀) μ =ᵐ[μ.map (fun _ ↦ y₀)] κ := by
    refine (ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd
      measurable_const.aemeasurable hT_meas.aemeasurable κ).mpr ?_
    rw [Measure.compProd_const, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
    dsimp only [ν]
    rw [← hmap, Measure.map_map measurable_prodMk_left hT_meas]
    rfl
  filter_upwards [hcond_eq] with y hy
  rw [hy]
  rfl

private lemma expectedDecisionLoss_logistic_sub (c : ℝ) :
    expectedDecisionLoss (TauCeti.Probability.logisticMeasure 0 1) id
      (fun _ ↦ eucl1Equiv 1) (polyhedralPolicy (vPoly 1)) (fun x ↦ eucl1Equiv (c - x)) =
      1 - 2 * Real.sigmoid c := by
  let μ : Measure ℝ := TauCeti.Probability.logisticMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  rw [expectedDecisionLoss_apply]
  have hpt : (fun ω ↦ trueDecisionLoss (polyhedralPolicy (vPoly 1))
      (eucl1Equiv (c - ω)) (eucl1Equiv 1)) =
      fun ω ↦ (1 : ℝ) - 2 * (Iic c).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [trueDecisionLoss_vPoly zero_lt_one (c - ω) 1, mul_one]
    by_cases hω : ω ≤ c
    · have hc0 : 0 ≤ c - ω := sub_nonneg.mpr hω
      simp [hc0, Set.indicator_of_mem (Set.mem_Iic.mpr hω)]; norm_num
    · have hc0 : ¬ 0 ≤ c - ω := not_le.mpr (sub_neg.mpr (lt_of_not_ge hω))
      simp [hc0, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hω)]
  have hind_int : Integrable (fun ω ↦ 2 * (Iic c).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul 2
  have hmeas_real : μ.real (Iic c) = Real.sigmoid c := by
    rw [measureReal_def]
    dsimp only [μ]
    rw [TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 c, sub_zero, div_one,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg c)]
  rw [show (fun ω ↦ trueDecisionLoss (polyhedralPolicy (vPoly 1))
      (eucl1Equiv (c - id ω)) (eucl1Equiv 1)) =
      fun ω ↦ 1 - 2 * (Iic c).indicator (fun _ ↦ (1 : ℝ)) ω from hpt,
    integral_sub (integrable_const 1) hind_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    show (fun ω ↦ (Iic c).indicator (fun _ ↦ (1 : ℝ)) ω) = (Iic c).indicator 1 from rfl,
    integral_indicator_one measurableSet_Iic, hmeas_real]

private lemma multivariateEmpiricalRademacher_three_affine (x : Fin 1 → ℝ) :
    multivariateEmpiricalRademacherComplexity
      ({fun t ↦ eucl1Equiv (-1 - t), fun t ↦ eucl1Equiv (-t), fun t ↦ eucl1Equiv (1 - t)} :
        Set (ℝ → EuclideanSpace ℝ (Fin 1))) x = 1 := by
  let _ := Classical.decEq (Fin 1)
  rw [multivariateEmpiricalRademacherComplexity_def]
  let fNeg : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ eucl1Equiv (-1 - t)
  let fZero : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ eucl1Equiv (-t)
  let fPos : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ eucl1Equiv (1 - t)
  have hpt : ∀ σ : Fin 1 → Fin 1 → ℤˣ,
      sSup ((fun f : ℝ → EuclideanSpace ℝ (Fin 1) ↦
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * f (x i) j) ''
        {fNeg, fZero, fPos}) = 1 - ((σ 0 0 : ℤ) : ℝ) * x 0 := fun σ ↦ by
    have hcoeff : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1),
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * f (x i) j =
          ((σ 0 0 : ℤ) : ℝ) * f (x 0) 0 := fun f ↦ by simp
    simp_rw [hcoeff]
    have himg : (fun f : ℝ → EuclideanSpace ℝ (Fin 1) ↦ ((σ 0 0 : ℤ) : ℝ) * f (x 0) 0) ''
        {fNeg, fZero, fPos} =
        {((σ 0 0 : ℤ) : ℝ) * (-1 - x 0), ((σ 0 0 : ℤ) : ℝ) * (-x 0),
          ((σ 0 0 : ℤ) : ℝ) * (1 - x 0)} := by
      simp [Set.image_insert_eq, Set.image_singleton, fNeg, fZero, fPos]
    rw [himg]
    rcases Int.units_eq_one_or (σ 0 0) with h | h <;> rw [h]
    · simp only [Units.val_one, Int.cast_one, one_mul]
      refine IsGreatest.csSup_eq ⟨by simp, ?_⟩
      rintro r (rfl | rfl | rfl) <;> linarith
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      refine IsGreatest.csSup_eq ⟨by left; ring, ?_⟩
      rintro r (rfl | rfl | rfl) <;> linarith
  rw [Finset.expect_congr rfl fun σ _ ↦ hpt σ]
  let e : ℤˣ ≃ (Fin 1 → Fin 1 → ℤˣ) :=
    { toFun := fun s _ _ ↦ s
      invFun := fun σ ↦ σ 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ by ext i j; fin_cases i; fin_cases j; rfl }
  rw [← Fintype.expect_equiv e (fun s : ℤˣ ↦ 1 - ((s : ℤ) : ℝ) * x 0)
      (fun σ : Fin 1 → Fin 1 → ℤˣ ↦ 1 - ((σ 0 0 : ℤ) : ℝ) * x 0) (fun _ ↦ rfl)]
  rw [Fintype.expect_eq_sum_div_card, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), show Fintype.card ℤˣ = 2 by decide]
  norm_num

private lemma exists_measurable_pgb_erm_three
    {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin 1))} (hZne : Z.Nonempty) (hZc : IsCompact Z)
    {μ : Measure ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 1)} (hY : Measurable Y)
    {π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (f0 f1 f2 : ℝ → EuclideanSpace ℝ (Fin 1))
    (hf0 : Measurable f0) (hf1 : Measurable f1) (hf2 : Measurable f2) (h : ℝ) :
    let ℱ : Set (ℝ → EuclideanSpace ℝ (Fin 1)) := {f0, f1, f2}
    ∃ fhat : (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ ωs, fhat ωs ∈ ℱ) ∧
      (∀ ωs, ∀ f ∈ ℱ,
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (id (ωs i))) (Y (ωs i)) ≤
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (Y (ωs i))) ∧
      AEStronglyMeasurable (fun ωs ↦ expectedDecisionLoss μ id Y π (fhat ωs))
        (Measure.pi fun _ : Fin n ↦ μ) := by
  intro ℱ
  let g : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 0 then f0 else if k = 1 then f1 else f2
  have hg_mem : ∀ k : Fin 3, g k ∈ ℱ := fun k ↦ by
    fin_cases k <;> simp [g, ℱ]
  have hg_meas : ∀ k : Fin 3, Measurable (g k) := fun k ↦ by
    fin_cases k <;> simp [g, hf0, hf1, hf2]
  let emp (ωs : Fin n → ℝ) (k : Fin 3) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, pgbLoss Z h (g k (ωs i)) (Y (ωs i))
  let minSet (ωs : Fin n → ℝ) : Finset (Fin 3) :=
    Finset.univ.filter fun k : Fin 3 ↦ ∀ j : Fin 3, emp ωs k ≤ emp ωs j
  have hminSet_ne : ∀ ωs, (minSet ωs).Nonempty := fun ωs ↦ by
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (emp ωs) Finset.univ_nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩
  let kBest (ωs : Fin n → ℝ) : Fin 3 := (minSet ωs).min' (hminSet_ne ωs)
  let fhat (ωs : Fin n → ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) := g (kBest ωs)
  have hfhat_mem : ∀ ωs, fhat ωs ∈ ℱ := fun ωs ↦ hg_mem (kBest ωs)
  have hfhat_min : ∀ ωs, ∀ f ∈ ℱ,
      (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (id (ωs i))) (Y (ωs i)) ≤
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (Y (ωs i)) := by
    intro ωs f hf
    have hmem : kBest ωs ∈ minSet ωs := Finset.min'_mem (minSet ωs) (hminSet_ne ωs)
    have hk_le := (Finset.mem_filter.mp hmem).2
    rcases hf with rfl | rfl | rfl
    · simpa [emp, g] using hk_le 0
    · simpa [emp, g] using hk_le 1
    · simpa [emp, g] using hk_le 2
  have hemp_meas : ∀ k : Fin 3, Measurable (fun ωs ↦ emp ωs k) := fun k ↦ by
    have hVcont := continuous_valueObj hZne hZc
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hg_i : Measurable (fun ωs : Fin n → ℝ ↦ g k (ωs i)) :=
      (hg_meas k).comp (measurable_pi_apply i)
    have hY_i : Measurable (fun ωs : Fin n → ℝ ↦ Y (ωs i)) := hY.comp (measurable_pi_apply i)
    have hpgb : (fun ωs : Fin n → ℝ ↦ pgbLoss Z h (g k (ωs i)) (Y (ωs i))) =
        fun ωs ↦ (valueObj Z (g k (ωs i)) -
          valueObj Z (g k (ωs i) - h • Y (ωs i))) / h := by
      ext ωs; exact pgbLoss_apply Z h _ _
    rw [hpgb]
    exact ((hVcont.measurable.comp hg_i).sub
      (hVcont.measurable.comp (hg_i.sub (hY_i.const_smul h)))).div_const h
  have hkBest_meas : Measurable kBest := by
    intro s _
    have hpre : kBest ⁻¹' s = ⋃ k ∈ s, {ωs : Fin n → ℝ | kBest ωs = k} := by ext ωs; simp
    rw [hpre]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun k _ ↦ ?_
    let A (m : Fin 3) : Set (Fin n → ℝ) := ⋂ j : Fin 3, {ωs | emp ωs m ≤ emp ωs j}
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
      MeasurableSet.iInter fun j ↦ measurableSet_le (hemp_meas m) (hemp_meas j)
    have hmem_A : ∀ m ωs, ωs ∈ A m ↔ m ∈ minSet ωs := fun m ωs ↦ by
      simp [A, minSet, Set.mem_iInter]
    have heq_set : {ωs : Fin n → ℝ | kBest ωs = k} =
        A k ∩ ⋂ (k' : Fin 3), {ωs | k' < k → ωs ∉ A k'} := by
      ext ωs
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hmem_A]
      constructor
      · intro hk
        refine ⟨hk ▸ Finset.min'_mem _ (hminSet_ne ωs), fun k' hk' hk'mem ↦ ?_⟩
        have hle := Finset.min'_le (minSet ωs) k' hk'mem
        change kBest ωs ≤ k' at hle
        rw [hk] at hle
        exact not_lt_of_ge hle hk'
      · rintro ⟨hk_mem, hno_lt⟩
        have h1 : kBest ωs ≤ k := Finset.min'_le (minSet ωs) k hk_mem
        have h2 : ¬ kBest ωs < k := fun hlt ↦
          hno_lt (kBest ωs) hlt (Finset.min'_mem (minSet ωs) (hminSet_ne ωs))
        exact le_antisymm h1 (not_lt.mp h2)
    rw [heq_set]
    refine (hA_meas k).inter (MeasurableSet.iInter fun k' ↦ ?_)
    by_cases hk' : k' < k
    · have heq' : {ωs : Fin n → ℝ | k' < k → ωs ∉ A k'} = (A k')ᶜ := by ext ωs; simp [hk']
      rw [heq']; exact (hA_meas k').compl
    · have heq' : {ωs : Fin n → ℝ | k' < k → ωs ∉ A k'} = Set.univ := by ext ωs; simp [hk']
      rw [heq']; exact MeasurableSet.univ
  have hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss μ id Y π (fhat ωs)) (Measure.pi fun _ : Fin n ↦ μ) := by
    have hcomp : (fun ωs ↦ expectedDecisionLoss μ id Y π (fhat ωs)) =
        (fun k : Fin 3 ↦ expectedDecisionLoss μ id Y π (g k)) ∘ kBest := rfl
    rw [hcomp]
    exact ((measurable_from_top : Measurable fun k : Fin 3 ↦
      expectedDecisionLoss μ id Y π (g k)).comp hkBest_meas).aestronglyMeasurable
  exact ⟨fhat, hfhat_mem, hfhat_min, hfhat_meas⟩

/-- Concrete non-degenerate intended-domain witness jointly satisfying every hypothesis of
`uniform_pgbLoss_sub_trueDecisionLoss_general`, `uniform_pgbLoss_sub_trueDecisionLoss_polyhedral`,
`uniform_pgbLoss_sub_trueDecisionLoss_polyhedral_mul`, `expected_excessRegret_general`, and
`expected_excessRegret_polyhedral` (including Borel-measurable ERM minimizers for every `0 < n`,
pointwise boundedness, and `Measure.pi`-integrability of empirical multivariate Rademacher
complexity) on `ℝ` (`d = 1`, `μ = logisticMeasure 0 1`, `Z = closedBall 0 1`, `L = 1`, `ν = 3`),
together with strict risk separation across the predictor class and `ℜ^1(ℱ) = 1`. -/
theorem intended_domain_joint_witness :
    let μ : Measure ℝ := TauCeti.Probability.logisticMeasure 0 1
    let X : ℝ → ℝ := id
    let Y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ eucl1Equiv 1
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let fNeg : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ eucl1Equiv (-1 - x)
    let fZero : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ eucl1Equiv (-x)
    let fPos : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ eucl1Equiv (1 - x)
    let ℱ : Set (ℝ → EuclideanSpace ℝ (Fin 1)) := {fNeg, fZero, fPos}
    let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly 1)
    let E : ℝ → ℝ := fun x ↦ |x| + 1
    IsProbabilityMeasure μ ∧
      HasBoundedFeasibleSet Z 1 ∧
      TauCeti.IsConvexPolyhedron Z ∧
      Measurable X ∧
      Measurable Y ∧
      HasUnitBoundedResponse μ Y ∧
      @HasLipschitzLogCondDensity ℝ ℝ _ 1 μ
        (by
          have : IsProbabilityMeasure μ :=
            TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
          exact inferInstance)
        X Y ℱ 1 ∧
      HasBoundedVCLinearSubgraphDim ℱ 3 ∧
      IsPlugInPolicy Z π ∧
      IsVertexTieBreakPolicy Z π ∧
      Measurable π ∧
      HasCountablePointwiseDenseVec ℱ ∧
      (∀ f ∈ ℱ, Measurable f) ∧
      Integrable (fun ω ↦ E (X ω)) μ ∧
      (∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a) ∧
      (∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C) ∧
      expectedDecisionLoss μ X Y π fPos < expectedDecisionLoss μ X Y π fZero ∧
      expectedDecisionLoss μ X Y π fZero < expectedDecisionLoss μ X Y π fNeg ∧
      multivariatePopulationRademacherComplexity (Fin 1) (μ.map X) ℱ = 1 ∧
      (∀ n : ℕ, 0 < n →
        Integrable (multivariateEmpiricalRademacherComplexity ℱ)
          (Measure.pi fun _ : Fin n ↦ μ.map X) ∧
        ∃ fhat_gen fhat_poly : (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin 1),
          (∀ ωs, fhat_gen ωs ∈ ℱ) ∧
          (let h := tunedBandwidthGeneral 1
              (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n
            ∀ ωs, ∀ f ∈ ℱ,
              (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat_gen ωs (X (ωs i))) (Y (ωs i)) ≤
                (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) ∧
          AEStronglyMeasurable (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat_gen ωs))
            (Measure.pi fun _ : Fin n ↦ μ) ∧
          (∀ ωs, fhat_poly ωs ∈ ℱ) ∧
          (let h := 1 / (2 * (1 : ℝ) * √(n : ℝ))
            ∀ ωs, ∀ f ∈ ℱ,
              (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat_poly ωs (X (ωs i))) (Y (ωs i)) ≤
                (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) ∧
          AEStronglyMeasurable (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat_poly ωs))
            (Measure.pi fun _ : Fin n ↦ μ)) := by
  intro μ X Y Z fNeg fZero fPos ℱ π E
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hZ : HasBoundedFeasibleSet Z 1 := hasBoundedFeasibleSet_closedBall zero_lt_one
  have hZpoly : TauCeti.IsConvexPolyhedron Z := closedBall_zero_isConvexPolyhedron 1
  have hY_bnd : HasUnitBoundedResponse μ Y := Eventually.of_forall fun _ ↦ by
    rw [norm_fin1_eq_abs]; simp [Y]
  have hf_meas : ∀ f ∈ ℱ, Measurable f := by
    have hcont_c : ∀ c : ℝ, Measurable (fun x : ℝ ↦ eucl1Equiv (c - x)) := fun c ↦
      eucl1Equiv.measurable.comp (continuous_const.sub continuous_id).measurable
    rintro f (rfl | rfl | rfl)
    · simpa only [fNeg, sub_eq_add_neg, neg_add'] using hcont_c (-1)
    · simpa only [fZero, zero_sub] using hcont_c 0
    · exact hcont_c 1
  have hcond : HasLipschitzLogCondDensity μ X Y ℱ 1 := by
    refine ⟨zero_lt_one, fun f hf ↦ ?_⟩
    have hfor_c : ∀ c : ℝ,
        ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ,
          ∀ᵐ y ∂(μ.map Y), IsLipschitzLogDensity 1 (g y) ∧
            ProbabilityTheory.condDistrib (fun ω ↦ eucl1Equiv (c - X ω)) Y μ y =
              (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
                (fun t ↦ ENNReal.ofReal (g y t)) := fun c ↦ by
      let gc : EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun t ↦ TauCeti.Probability.logisticPDFReal c 1 (t 0)
      refine ⟨fun _ ↦ gc, ?_⟩
      have hm : Measurable (fun ω : ℝ ↦ c - ω) :=
        (continuous_const.sub continuous_id).measurable
      have hmap_aff : μ.map (fun ω ↦ c - ω) = TauCeti.Probability.logisticMeasure c 1 := by
        have h :=
          TauCeti.Probability.map_affine_logisticMeasure 0 1 (a := c) (b := -1) (by norm_num)
        simpa [sub_eq_add_neg, mul_zero, add_zero, abs_neg, abs_one, one_mul, μ] using h
      have hmap_eucl : μ.map (fun ω ↦ eucl1Equiv (c - X ω)) =
          (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
            (fun t ↦ ENNReal.ofReal (gc t)) := by
        have hcomp : (fun ω ↦ eucl1Equiv (c - X ω)) = eucl1Equiv ∘ (fun ω ↦ c - ω) := rfl
        rw [hcomp, ← Measure.map_map eucl1Equiv.measurable hm, hmap_aff,
          map_logisticMeasure_eucl1Equiv]
      have hcd := condDistrib_const_withDensity (μ := μ) (eucl1Equiv 1) rfl
        (eucl1Equiv.measurable.comp hm) hmap_eucl
      have hgl : IsLipschitzLogDensity 1 gc := by
        simpa only [one_div_one] using isLipschitzLogDensity_logisticPDFReal zero_lt_one (m := c)
      filter_upwards [hcd] with y hy
      exact ⟨hgl, hy⟩
    rcases hf with rfl | rfl | rfl
    · simpa only [fNeg, show (fun ω ↦ (-1 : ℝ) - X ω) = fun ω ↦ -1 - ω from rfl] using hfor_c (-1)
    · simpa only [fZero, zero_sub] using hfor_c 0
    · simpa only [fPos] using hfor_c 1
  have hℱ_fin : ℱ.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  have hvc : HasBoundedVCLinearSubgraphDim ℱ 3 := by
    classical
    refine hasBoundedVCLinearSubgraphDim_of_card_le_three hℱ_fin.toFinset ?_ (by simp)
    have h1 : ({fNeg, fZero, fPos} : Finset (ℝ → EuclideanSpace ℝ (Fin 1))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    simpa [ℱ] using h1
  have hvt : IsVertexTieBreakPolicy Z π :=
    (isVertexTieBreakPolicy_def Z π).mpr ⟨2, inferInstance, vPoly 1, vPoly_injective zero_lt_one,
      (closedBall_zero_extremePoints zero_lt_one).symm, rfl⟩
  have hπ_plug : IsPlugInPolicy Z π := hvt.isPlugInPolicy hZ.1 hZ.2.1
  have hπ_meas : Measurable π := hvt.measurable
  have hsep : HasCountablePointwiseDenseVec ℱ :=
    HasCountablePointwiseDenseVec.of_countable hℱ_fin.countable
  have hE_int : Integrable (fun ω ↦ E (X ω)) μ :=
    (TauCeti.Probability.integrable_id_logisticMeasure 0 1).abs.add (integrable_const 1)
  have hℱ_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a := by
    have hnorm : ∀ c : ℝ, |c| ≤ 1 → ∀ a, ‖eucl1Equiv (c - a)‖ ≤ |a| + 1 := fun c hc a ↦ by
      rw [norm_fin1_eq_abs]
      change |c - a| ≤ |a| + 1
      calc |c - a| ≤ |c| + |a| := abs_sub c a
        _ ≤ |a| + 1 := by linarith
    rintro f (rfl | rfl | rfl) a
    · exact (hnorm (-1) (by norm_num) a).trans_eq' (by simp [fNeg, sub_eq_add_neg, add_comm])
    · exact (hnorm 0 (by norm_num) a).trans_eq' (by simp [fZero])
    · exact hnorm 1 (by norm_num) a
  have hsep_loss1 : expectedDecisionLoss μ X Y π fPos < expectedDecisionLoss μ X Y π fZero := by
    dsimp only [μ, X, Y, π, fPos, fZero]
    have hfPos := expectedDecisionLoss_logistic_sub 1
    have hfZero : expectedDecisionLoss (TauCeti.Probability.logisticMeasure 0 1) id
        (fun _ ↦ eucl1Equiv 1) (polyhedralPolicy (vPoly 1)) (fun x ↦ eucl1Equiv (-x)) =
        1 - 2 * Real.sigmoid 0 := by
      simpa only [zero_sub] using expectedDecisionLoss_logistic_sub 0
    rw [hfPos, hfZero]
    linarith [Real.sigmoid_strictMono (zero_lt_one : (0 : ℝ) < 1)]
  have hsep_loss2 : expectedDecisionLoss μ X Y π fZero < expectedDecisionLoss μ X Y π fNeg := by
    dsimp only [μ, X, Y, π, fZero, fNeg]
    have hfZero : expectedDecisionLoss (TauCeti.Probability.logisticMeasure 0 1) id
        (fun _ ↦ eucl1Equiv 1) (polyhedralPolicy (vPoly 1)) (fun x ↦ eucl1Equiv (-x)) =
        1 - 2 * Real.sigmoid 0 := by
      simpa only [zero_sub] using expectedDecisionLoss_logistic_sub 0
    have hfNeg := expectedDecisionLoss_logistic_sub (-1)
    rw [hfZero, hfNeg]
    linarith [Real.sigmoid_strictMono (by norm_num : (-1 : ℝ) < 0)]
  have hrad : multivariatePopulationRademacherComplexity (Fin 1) (μ.map X) ℱ = 1 := by
    rw [multivariatePopulationRademacherComplexity_def]
    have hfun : (fun x : Fin 1 → ℝ ↦ multivariateEmpiricalRademacherComplexity ℱ x) =
        fun _ ↦ (1 : ℝ) := funext multivariateEmpiricalRademacher_three_affine
    have hmap_prob : IsProbabilityMeasure (μ.map X) := by
      rw [show X = id from rfl, Measure.map_id]; infer_instance
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨inferInstance, hZ, hZpoly, measurable_id, measurable_const, hY_bnd, hcond, hvc,
    hπ_plug, hvt, hπ_meas, hsep, hf_meas, hE_int, hℱ_env,
    (fun a ↦ ⟨E a, fun f hf ↦ hℱ_env f hf a⟩), hsep_loss1, hsep_loss2, hrad, fun n _ ↦ ?_⟩
  have hrad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X) :=
    integrable_multivariateEmpiricalRademacherComplexity_of_envelope measurable_id hsep hf_meas
      hE_int hℱ_env
  obtain ⟨fhat_gen, hgen_mem, hgen_min, hgen_meas⟩ :=
    exists_measurable_pgb_erm_three (n := n) hZ.1 hZ.2.1 (μ := μ) measurable_const (π := π)
      fNeg fZero fPos (hf_meas _ (Or.inl rfl)) (hf_meas _ (Or.inr (Or.inl rfl)))
      (hf_meas _ (Or.inr (Or.inr rfl)))
      (tunedBandwidthGeneral 1 (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n)
  obtain ⟨fhat_poly, hpoly_mem, hpoly_min, hpoly_meas⟩ :=
    exists_measurable_pgb_erm_three (n := n) hZ.1 hZ.2.1 (μ := μ) measurable_const (π := π)
      fNeg fZero fPos (hf_meas _ (Or.inl rfl)) (hf_meas _ (Or.inr (Or.inl rfl)))
      (hf_meas _ (Or.inr (Or.inr rfl))) (1 / (2 * (1 : ℝ) * √(n : ℝ)))
  exact ⟨hrad_int, fhat_gen, fhat_poly, hgen_mem, hgen_min, hgen_meas,
    hpoly_mem, hpoly_min, hpoly_meas⟩

end JointWitness

end Papers.arxiv_2402_03256

end

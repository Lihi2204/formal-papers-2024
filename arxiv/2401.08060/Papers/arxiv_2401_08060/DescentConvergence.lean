module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Papers.arxiv_2401_08060.Defs

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Fundamental Convergence Hierarchy and Auxiliary KL / Rate Lemmas

Smooth-optimization convergence hierarchy, three-sequences lemma, simultaneous accumulation-point
subsequence extraction, abstract Kurdyka–Łojasiewicz (`KL`) descent convergence, power-profile `KL`
rates, and objective/gradient rate deduction under `L`-descent for `arXiv:2401.08060`.

## Main declarations

- **Hierarchy**: `HasLiminfZeroGrad`, `HasStationaryClusterPts`, `HasTendstoZeroGrad`,
  `HasStationaryValueLimit`, `HasStationaryIterateLimit`, and their implication lemmas.
- **KL & rate lemmas**: `three_sequences_lemma`, `stationary_point_lemma`,
  `stationary_point_lemma_infinite`, `tendsto_and_summable_of_kl_descent`, `tendsto_of_kl_descent`,
  `kl_power_convergence_rate_of_step`, `kl_power_convergence_rate`,
  `isStationaryPoint_of_sq_grad_le_sub`, `eventually_sub_bounds_of_descentCondition`,
  `convergence_rate_deduce_linear`, `convergence_rate_deduce_sublinear`,
  `convergence_rate_deduce_sublinear_of_tendsto_zero`.

## Source correspondence

- `neurips_2024.tex`: Section 1.1 Table 1, line 277 diagram; Appendix B Lemma B.1, Lemma B.2,
  Proposition B.3, Proposition B.4, Proposition B.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma continuous_gradient_of_contDiff {n : ℕ} {f : Rn n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Rn n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private noncomputable def invSucc (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private lemma tendsto_invSucc : Tendsto invSucc atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def buildSubseq {P : ℝ → ℕ → Prop}
    (hP : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, P ε k) : ℕ → ℕ
  | 0 => (hP (invSucc 0) (by dsimp [invSucc]; positivity) 0).choose
  | m + 1 =>
    (hP (invSucc (m + 1)) (by dsimp [invSucc]; positivity) (buildSubseq hP m + 1)).choose

private lemma exists_strictMono_subseq {P : ℝ → ℕ → Prop} (hP : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, P ε k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P (invSucc m) (φ m) := by
  refine ⟨buildSubseq hP, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hP (invSucc (m + 1))
    (by dsimp [invSucc]; positivity) (buildSubseq hP m + 1)).choose_spec.1, fun m ↦ ?_⟩
  cases m with
  | zero => exact (hP (invSucc 0) (by dsimp [invSucc]; positivity) 0).choose_spec.2
  | succ m => exact (hP (invSucc (m + 1)) (by dsimp [invSucc]; positivity)
      (buildSubseq hP m + 1)).choose_spec.2

private lemma antitone_of_succ_le_ge (u : ℕ → ℝ) {N : ℕ} (hstep : ∀ k ≥ N, u (k + 1) ≤ u k)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) : u k ≤ u j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk
  induction m with
  | zero => simp
  | succ m ih =>
    exact (Nat.add_assoc j m 1 ▸ hstep (j + m) (hj.trans (Nat.le_add_right j m))).trans ih

private lemma sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (u : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (u (j + 1) - u j) = u b - u a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]; abel

private lemma exists_nat_forall_sum_Ico_lt_of_summable {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu : Summable u) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k' k : ℕ, K ≤ k' → k' ≤ k → ∑ i ∈ Finset.Ico k' k, u i < η := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hu.hasSum.tendsto_sum_nat (Ioi_mem_nhds (sub_lt_self (∑' i, u i) hη)))
  refine ⟨K, fun k' k hKk' _ ↦ ?_⟩
  have hdisj : Disjoint (Finset.range K) (Finset.Ico k' k) := Finset.disjoint_left.2 fun i h1 h2 ↦
    by have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega
  have hunion : (∑ i ∈ Finset.range K, u i) + (∑ i ∈ Finset.Ico k' k, u i) ≤ ∑' i, u i := by
    classical rw [← Finset.sum_union hdisj]; exact hu.sum_le_tsum _ fun i _ ↦ hu_nn i
  linarith [mem_Ioi.1 (hK K le_rfl)]

private lemma tendsto_and_le_of_antitone_mapClusterPt {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : ℕ → X} {xBar : X} (hxBar : MapClusterPt xBar atTop x) {N₀ : ℕ}
    (hanti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k)) :
    (∀ k ≥ N₀, f xBar ≤ f (x k)) ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by
  have hf_freq : ∀ U ∈ 𝓝 (f xBar), ∃ᶠ k in atTop, f (x k) ∈ U := fun U hU ↦
    hxBar.frequently (hf.continuousAt.preimage_mem_nhds hU)
  have hge : ∀ k ≥ N₀, f xBar ≤ f (x k) := fun k hk ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨m, hmk, hmgt⟩ := Filter.frequently_atTop.1
      (hf_freq (Ioi (f (x k))) (Ioi_mem_nhds hlt)) k
    linarith [antitone_of_succ_le_ge (fun j ↦ f (x j)) hanti hk hmk, mem_Ioi.1 hmgt]
  refine ⟨hge, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hKN₀, hKlt⟩ := Filter.frequently_atTop.1
    (hf_freq (Iio (f xBar + ε)) (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hε))) N₀
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hge k (hKN₀.trans hk)))]
  linarith [antitone_of_succ_le_ge (fun j ↦ f (x j)) hanti hKN₀ hk, mem_Iio.1 hKlt]

/-! ### Fundamental convergence properties and hierarchy -/

section Hierarchy

variable {n : ℕ}

/-- Property `liminf_{k → ∞} ‖∇ f (x k)‖ = 0` in `EReal` without coboundedness hypotheses. -/
def HasLiminfZeroGrad (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Prop := Filter.liminf (fun k ↦ ((‖gradient f (x k)‖ : ℝ) : EReal)) atTop = 0
theorem hasLiminfZeroGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : HasLiminfZeroGrad f x =
      (Filter.liminf (fun k ↦ ((‖gradient f (x k)‖ : ℝ) : EReal)) atTop = 0) := by rfl
@[simp, grind =] theorem hasLiminfZeroGrad_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasLiminfZeroGrad f x ↔
      Filter.liminf (fun k ↦ ((‖gradient f (x k)‖ : ℝ) : EReal)) atTop = 0 := by rfl

/-- `HasLiminfZeroGrad f x` holds iff `‖∇ f (x k)‖ < ε` infinitely often for every `ε > 0`. -/
theorem hasLiminfZeroGrad_iff_forall_pos_frequently {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    HasLiminfZeroGrad f x ↔ ∀ ε > 0, ∃ᶠ k in atTop, ‖gradient f (x k)‖ < ε := by
  let u : ℕ → EReal := fun k ↦ ((‖gradient f (x k)‖ : ℝ) : EReal)
  have hu_nn : (0 : EReal) ≤ Filter.liminf u atTop := by
    rw [le_liminf_iff]
    exact fun _ hb ↦ Filter.Eventually.of_forall fun _ ↦
      hb.trans_le (EReal.coe_nonneg.2 (norm_nonneg _))
  rw [hasLiminfZeroGrad_iff]; change Filter.liminf u atTop = 0 ↔ _
  refine ⟨fun hlim ε hε ↦ ?_, fun hfreq ↦ le_antisymm ?_ hu_nn⟩
  · have hle : Filter.liminf u atTop ≤ 0 := hlim.le; rw [liminf_le_iff] at hle
    exact (hle (ε : EReal) (EReal.coe_pos.2 hε)).mono fun _ hk ↦ EReal.coe_lt_coe_iff.1 hk
  · rw [liminf_le_iff]; intro b hb; cases b with
    | bot => exact absurd hb (not_lt.2 bot_le)
    | top => exact (hfreq 1 zero_lt_one).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.2 hk).trans_le le_top
    | coe r => exact (hfreq r (EReal.coe_pos.1 hb)).mono fun _ hk ↦ EReal.coe_lt_coe_iff.2 hk

/-- `HasLiminfZeroGrad f x` holds iff `∇ f (x (φ k)) → 0` along some strictly increasing `φ`. -/
theorem hasLiminfZeroGrad_iff_exists_subseq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasLiminfZeroGrad f x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ gradient f (x (φ k))) atTop (𝓝 0) := by
  rw [hasLiminfZeroGrad_iff_forall_pos_frequently]
  refine ⟨fun hfreq ↦ ?_, fun ⟨φ, hφ, hlim⟩ ε hε ↦ Filter.frequently_atTop.2 fun N ↦ ?_⟩
  · obtain ⟨φ, hφ, hbound⟩ := exists_strictMono_subseq (P := fun ε k ↦ ‖gradient f (x k)‖ < ε)
      (fun ε hε N ↦ Filter.frequently_atTop.1 (hfreq ε hε) N)
    exact ⟨φ, hφ, tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hbound m).le) tendsto_invSucc)⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hlim) (Iio_mem_nhds hε))
    exact ⟨φ (max N M), (le_max_left N M).trans (hφ.id_le _), hM _ (le_max_right N M)⟩

/-- Under boundedness of `‖∇ f (x k)‖`, `HasLiminfZeroGrad f x` agrees with real `Filter.liminf`. -/
theorem hasLiminfZeroGrad_iff_real_liminf {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hbdd : BddAbove (Set.range fun k ↦ ‖gradient f (x k)‖)) :
    HasLiminfZeroGrad f x ↔ Filter.liminf (fun k ↦ ‖gradient f (x k)‖) atTop = 0 := by
  obtain ⟨B, hB⟩ := hbdd; let v : ℕ → ℝ := fun k ↦ ‖gradient f (x k)‖
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop v := ⟨B, fun a ha ↦
    let ⟨_, hak, hkB⟩ := ((eventually_map.1 ha).and
      (Filter.Eventually.of_forall fun k ↦ hB (mem_range_self k))).exists; hak.trans hkB⟩
  have hbdd_under : IsBoundedUnder (· ≥ ·) atTop v :=
    ⟨0, eventually_map.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
  rw [hasLiminfZeroGrad_iff_forall_pos_frequently]
  refine ⟨fun hfreq ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_liminf_of_le hcobdd (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)), fun hlim ε hε ↦
    have hlt : Filter.liminf v atTop < ε := by dsimp [v]; rwa [hlim]
    frequently_lt_of_liminf_lt hcobdd hlt⟩
  rw [zero_add]; exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ hk ↦ hk.le) hbdd_under

/-- Every sequential accumulation point `xBar` of `x` is a stationary point of `f`. -/
def HasStationaryClusterPts (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xBar, MapClusterPt xBar atTop x → IsStationaryPoint f xBar
theorem hasStationaryClusterPts_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : HasStationaryClusterPts f x =
      (∀ xBar, MapClusterPt xBar atTop x → IsStationaryPoint f xBar) := by rfl
@[simp, grind =] theorem hasStationaryClusterPts_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasStationaryClusterPts f x ↔
      ∀ xBar, MapClusterPt xBar atTop x → IsStationaryPoint f xBar := by rfl

/-- Equivalence of `HasStationaryClusterPts` with stationarity on `Optimization.clusterSet x`. -/
theorem hasStationaryClusterPts_iff_clusterSet {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasStationaryClusterPts f x ↔
      ∀ xBar ∈ Optimization.clusterSet x, IsStationaryPoint f xBar := by simp

/-- The gradient norms `‖∇ f (x k)‖` converge to `0` as `k → ∞`. -/
def HasTendstoZeroGrad (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop := Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0)
theorem hasTendstoZeroGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    HasTendstoZeroGrad f x = Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by rfl
@[simp, grind =] theorem hasTendstoZeroGrad_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    HasTendstoZeroGrad f x ↔ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by rfl

/-- `HasTendstoZeroGrad f x` holds iff `∇ f (x k) → 0` in `ℝⁿ`. -/
theorem hasTendstoZeroGrad_iff_tendsto_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    HasTendstoZeroGrad f x ↔ Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.symm

/-- The objective values `f (x k)` converge to `f xBar` for some stationary point `xBar` of `f`. -/
def HasStationaryValueLimit (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ xBar, IsStationaryPoint f xBar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))
theorem hasStationaryValueLimit_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : HasStationaryValueLimit f x =
      (∃ xBar, IsStationaryPoint f xBar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) := by rfl
@[simp, grind =] theorem hasStationaryValueLimit_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasStationaryValueLimit f x ↔
      ∃ xBar, IsStationaryPoint f xBar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by rfl

/-- The iterate sequence `x` converges to some stationary point `xBar` of `f`. -/
def HasStationaryIterateLimit (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ xBar, IsStationaryPoint f xBar ∧ Tendsto x atTop (𝓝 xBar)
theorem hasStationaryIterateLimit_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : HasStationaryIterateLimit f x =
      (∃ xBar, IsStationaryPoint f xBar ∧ Tendsto x atTop (𝓝 xBar)) := by rfl
@[simp, grind =] theorem hasStationaryIterateLimit_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} : HasStationaryIterateLimit f x ↔
      ∃ xBar, IsStationaryPoint f xBar ∧ Tendsto x atTop (𝓝 xBar) := by rfl

/-- Iterate convergence to a stationary point of `C¹` `f` implies objective-value convergence. -/
theorem HasStationaryIterateLimit.hasStationaryValueLimit {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : HasStationaryIterateLimit f x) :
    HasStationaryValueLimit f x :=
  let ⟨xBar, hstat, hx⟩ := h; ⟨xBar, hstat, (hf.continuous.tendsto xBar).comp hx⟩

/-- Iterate convergence to a stationary point of a `C¹` objective implies `‖∇ f (x k)‖ → 0`. -/
theorem HasStationaryIterateLimit.hasTendstoZeroGrad {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : HasStationaryIterateLimit f x) :
    HasTendstoZeroGrad f x :=
  let ⟨xBar, hstat, hx⟩ := h; hasTendstoZeroGrad_iff_tendsto_gradient.2
    (isStationaryPoint_iff.1 hstat ▸ ((continuous_gradient_of_contDiff hf).tendsto xBar).comp hx)

/-- Gradient convergence `‖∇ f (x k)‖ → 0` for `C¹` `f` implies stationary accumulation points. -/
theorem HasTendstoZeroGrad.hasStationaryClusterPts {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : HasTendstoZeroGrad f x) :
    HasStationaryClusterPts f x := fun xBar hxBar ↦ by
  rw [isStationaryPoint_iff, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  have h1 := (hasTendstoZeroGrad_iff.1 h).eventually (Iio_mem_nhds (half_pos hε))
  have hnhds : (fun y : Rn n ↦ ‖gradient f y‖) ⁻¹' Metric.ball ‖gradient f xBar‖ (ε / 2) ∈
      𝓝 xBar := (continuous_gradient_of_contDiff hf).norm.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨_, hball, hlt⟩ := ((hxBar.frequently hnhds).and_eventually h1).exists
  rw [Metric.mem_ball, Real.dist_eq] at hball; linarith [(abs_lt.1 hball).1, mem_Iio.1 hlt]

/-- Full gradient convergence `‖∇ f (x k)‖ → 0` implies `liminf_{k → ∞} ‖∇ f (x k)‖ = 0`. -/
theorem HasTendstoZeroGrad.hasLiminfZeroGrad {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : HasTendstoZeroGrad f x) : HasLiminfZeroGrad f x :=
  hasLiminfZeroGrad_iff_forall_pos_frequently.2 fun _ hε ↦
    ((hasTendstoZeroGrad_iff.1 h).eventually (Iio_mem_nhds hε)).frequently

/-- Stationary accumulation points for `C¹` `f` with `‖x k‖ ↛ +∞` imply `HasLiminfZeroGrad f x`. -/
theorem HasStationaryClusterPts.hasLiminfZeroGrad_of_not_tendsto_norm_atTop
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : HasStationaryClusterPts f x) (hbdd : ¬ Tendsto (fun k ↦ ‖x k‖) atTop atTop) :
    HasLiminfZeroGrad f x := by
  rw [Filter.tendsto_atTop_atTop] at hbdd; push Not at hbdd; obtain ⟨R, hR⟩ := hbdd
  have hfreq_ball : ∃ᶠ k in atTop, x k ∈ Metric.closedBall (0 : Rn n) R :=
    Filter.frequently_atTop.2 fun N ↦ let ⟨k, hkN, hkR⟩ := hR N
      ⟨k, hkN, by simpa [Metric.mem_closedBall, dist_zero_right] using hkR.le⟩
  obtain ⟨xBar, _, hxBar⟩ :=
    (isCompact_closedBall (0 : Rn n) R).exists_mapClusterPt_of_frequently hfreq_ball
  have hstat : gradient f xBar = 0 := isStationaryPoint_iff.1 (h xBar hxBar)
  exact hasLiminfZeroGrad_iff_forall_pos_frequently.2 fun ε hε ↦ hxBar.frequently
    ((continuous_gradient_of_contDiff hf).norm.continuousAt.preimage_mem_nhds
      (by simpa [hstat] using Iio_mem_nhds hε))

end Hierarchy

/-! ### Three-sequences lemma and simultaneous subsequence extraction -/

/-- **Three-sequences lemma**: if `0 ≤ α k, β k, γ k`, `α (k + 1) - α k ≤ β k * α k + γ k`
eventually, `BddAbove (range β)`, `¬ Summable β`, `Summable γ`, and `Summable (β * α ^ 2)`, then
`α k → 0`. -/
theorem three_sequences_lemma {α β γ : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hγ : ∀ k, 0 ≤ γ k) (hstep : ∀ᶠ k in atTop, α (k + 1) - α k ≤ β k * α k + γ k)
    (hβ_bdd : BddAbove (Set.range β)) (hβ_div : ¬ Summable β) (hγ_sum : Summable γ)
    (hβα_sum : Summable (fun k ↦ β k * α k ^ 2)) : Tendsto α atTop (𝓝 0) := by
  have hliminf : ∀ δ > 0, ∃ᶠ k in atTop, α k ≤ δ := fun δ hδ ↦ by
    by_contra hnot; rw [Filter.not_frequently] at hnot; push Not at hnot
    obtain ⟨N, hN⟩ := eventually_atTop.1 hnot
    have htail_δβ : Summable (fun m ↦ δ ^ 2 * β (m + N)) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg δ) (hβ (m + N))) (fun m ↦ by
        have := pow_le_pow_left₀ hδ.le (hN (m + N) (Nat.le_add_left N m)).le 2
        nlinarith [hβ (m + N)]) ((summable_nat_add_iff N).2 hβα_sum)
    exact hβ_div ((summable_nat_add_iff N).1 ((htail_δβ.mul_left (δ ^ 2)⁻¹).congr fun m ↦
      inv_mul_cancel_left₀ (pow_ne_zero 2 hδ.ne') (β (m + N))))
  obtain ⟨B₀, hB₀⟩ := hβ_bdd; let B : ℝ := max 1 B₀
  have hβ_le_B : ∀ k, β k ≤ B := fun k ↦ (hB₀ (mem_range_self k)).trans (le_max_right 1 B₀)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hstep
  have hβα_zero : Tendsto (fun k ↦ B * (β k * α k ^ 2)) atTop (𝓝 0) := by
    simpa using hβα_sum.tendsto_atTop_zero.const_mul B
  refine Metric.tendsto_atTop.2 fun ε₀ hε₀ ↦ ?_
  let ε : ℝ := ε₀ / 3; have hε : 0 < ε := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_forall_sum_Ico_lt_of_summable hγ hγ_sum (by positivity : 0 < ε / 3)
  obtain ⟨K₂, hK₂⟩ := exists_nat_forall_sum_Ico_lt_of_summable
    (fun k ↦ mul_nonneg (hβ k) (sq_nonneg (α k))) hβα_sum (by positivity : 0 < ε ^ 2 / 3)
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 (hβα_zero (Iio_mem_nhds (by positivity : 0 < (ε / 3) ^ 2)))
  obtain ⟨Kε, hKε_ge, hα_Kε⟩ := Filter.frequently_atTop.1 (hliminf ε hε)
    (max (max K₀ K₁) (max K₂ K₃))
  refine ⟨Kε, fun k hk ↦ ?_⟩
  have hαk_le : α k ≤ 2 * ε := by
    rcases le_or_gt (α k) ε with hle | hgt; · linarith
    have hk_gt : Kε < k := lt_of_le_of_ne hk fun hEq ↦ by linarith [hEq ▸ hgt]
    classical let S : Finset ℕ := (Finset.Ico Kε k).filter fun j ↦ α j ≤ ε
    have hS_ne : S.Nonempty := ⟨Kε, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hk_gt⟩, hα_Kε⟩⟩
    let k' : ℕ := S.max' hS_ne; have hk'_mem := Finset.mem_filter.1 (Finset.max'_mem S hS_ne)
    have hk'_Ico := Finset.mem_Ico.1 hk'_mem.1; have hK_le := hKε_ge.trans hk'_Ico.1
    have hgt_tail : ∀ i ∈ Finset.Ico (k' + 1) k, ε ≤ α i := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; by_contra hlt_i; push Not at hlt_i
      have := Finset.le_max' S i (Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨hk'_Ico.1.trans (by omega), hi.2⟩, hlt_i.le⟩); omega
    have htele : α k - α k' ≤ β k' * α k' +
        (∑ i ∈ Finset.Ico (k' + 1) k, β i * α i) + ∑ i ∈ Finset.Ico k' k, γ i :=
      calc α k - α k' = ∑ i ∈ Finset.Ico k' k, (α (i + 1) - α i) :=
            (sum_Ico_sub_succ α hk'_Ico.2.le).symm
        _ ≤ ∑ i ∈ Finset.Ico k' k, (β i * α i + γ i) := Finset.sum_le_sum fun i hi ↦ hK₀ i
            ((((le_max_left K₀ K₁).trans (le_max_left _ _)).trans hK_le).trans
              (Finset.mem_Ico.1 hi).1)
        _ = β k' * α k' + (∑ i ∈ Finset.Ico (k' + 1) k, β i * α i) + ∑ i ∈ Finset.Ico k' k, γ i :=
            by rw [Finset.sum_add_distrib, Finset.sum_eq_sum_Ico_succ_bot hk'_Ico.2]
    have hterm1 : β k' * α k' ≤ ε / 3 := by
      have hlt_sq :=
        mem_Iio.1 (hK₃ k' (((le_max_right K₂ K₃).trans (le_max_right _ _)).trans hK_le))
      have : (β k' * α k') ^ 2 ≤ B * (β k' * α k' ^ 2) := by
        nlinarith [hβ_le_B k', mul_nonneg (hβ k') (sq_nonneg (α k'))]
      nlinarith [mul_nonneg (hβ k') (hα k')]
    have hterm2 : ∑ i ∈ Finset.Ico (k' + 1) k, β i * α i ≤ ε / 3 := by
      have hle_sum : ∑ i ∈ Finset.Ico (k' + 1) k, β i * α i ≤
          (1 / ε) * ∑ i ∈ Finset.Ico (k' + 1) k, β i * α i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [one_div_mul_eq_div, le_div_iff₀ hε]; nlinarith [hgt_tail i hi, mul_nonneg (hβ i) (hα i)]
      have hsum_lt := hK₂ (k' + 1) k
        ((((le_max_left K₂ K₃).trans (le_max_right _ _)).trans hK_le).trans k'.le_succ) hk'_Ico.2
      exact hle_sum.trans ((mul_lt_mul_of_pos_left hsum_lt (one_div_pos.2 hε)).le.trans_eq
        (by field_simp [hε.ne']))
    linarith [hk'_mem.2, hK₁ k' k (((le_max_right K₀ K₁).trans (le_max_left _ _)).trans hK_le)
      hk'_Ico.2.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα k)]; dsimp [ε] at hαk_le; linarith

section Auxiliary

variable {n : ℕ}

/-- **Simultaneous accumulation-point subsequence extraction**: if
`∑' k, ‖x (k + 1) - x k‖ * ‖d k‖ < ∞`, `xBar` is an accumulation point of `x`, and `0` is an
accumulation point of `d`, then some strictly increasing `φ` has `x (φ k) → xBar` and `d (φ k) → 0`.
-/
theorem stationary_point_lemma {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hx : MapClusterPt xBar atTop x) (hd : MapClusterPt 0 atTop d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar) ∧ Tendsto (fun k ↦ d (φ k)) atTop (𝓝 0) := by
  have hjoint : ∀ ε > 0, ∀ N₀ : ℕ, ∃ k ≥ N₀, ‖x k - xBar‖ < ε ∧ ‖d k‖ < ε := fun ε hε N₀ ↦ by
    by_contra hcontra; push Not at hcontra
    obtain ⟨N₁, hN₁⟩ := exists_nat_forall_sum_Ico_lt_of_summable
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsum (by positivity : 0 < ε ^ 2 / 2)
    obtain ⟨p, hpN, hxp⟩ := Filter.frequently_atTop.1
      (hx.frequently (Metric.ball_mem_nhds xBar (half_pos hε))) (max N₀ N₁)
    obtain ⟨r, hrp, hdr⟩ := Filter.frequently_atTop.1
      (hd.frequently (Metric.ball_mem_nhds 0 hε)) (p + 1)
    rw [dist_eq_norm] at hxp; rw [dist_zero_right] at hdr
    have hxr_ge : ε ≤ ‖x r - xBar‖ := by
      by_contra hlt; push Not at hlt
      linarith [hcontra r (((le_max_left N₀ N₁).trans hpN).trans (by omega)) hlt]
    classical let S : Finset ℕ := (Finset.Icc (p + 1) r).filter fun q ↦ ε ≤ ‖x q - xBar‖
    have hS_ne : S.Nonempty := ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hrp, le_rfl⟩, hxr_ge⟩⟩
    let q : ℕ := S.min' hS_ne; have hq_mem := Finset.mem_filter.1 (Finset.min'_mem S hS_ne)
    have hq_Icc := Finset.mem_Icc.1 hq_mem.1
    have hd_Ico : ∀ i ∈ Finset.Ico p q, ε ≤ ‖d i‖ := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; refine hcontra i (((le_max_left N₀ N₁).trans hpN).trans hi.1) ?_
      rcases eq_or_lt_of_le hi.1 with rfl | hpi; · linarith
      by_contra hge_i; push Not at hge_i
      have := Finset.min'_le S i
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpi, hi.2.le.trans hq_Icc.2⟩, hge_i⟩); omega
    have hgap : ε / 2 < ‖x q - x p‖ := by
      have htri := norm_sub_norm_le (x q - xBar) (x p - xBar)
      rw [sub_sub_sub_cancel_right] at htri; linarith [hq_mem.2]
    have htele : ‖x q - x p‖ ≤ ∑ i ∈ Finset.Ico p q, ‖x (i + 1) - x i‖ := by
      rw [← sum_Ico_sub_succ x (by omega : p ≤ q)]; exact norm_sum_le _ _
    have hprod_le : ε * (∑ i ∈ Finset.Ico p q, ‖x (i + 1) - x i‖) ≤
        ∑ i ∈ Finset.Ico p q, ‖x (i + 1) - x i‖ * ‖d i‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hd_Ico i hi) (norm_nonneg _)
    nlinarith [hN₁ p q ((le_max_right N₀ N₁).trans hpN) (by omega),
      mul_lt_mul_of_pos_left hgap hε, mul_le_mul_of_nonneg_left htele hε.le]
  obtain ⟨φ, hφ, hbound⟩ := exists_strictMono_subseq hjoint
  exact ⟨φ, hφ, tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hbound m).1.le) tendsto_invSucc),
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hbound m).2.le) tendsto_invSucc)⟩

/-- Infinite-index-set formulation of `stationary_point_lemma` via `atTop ⊓ 𝓟 J`. -/
theorem stationary_point_lemma_infinite {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hx : MapClusterPt xBar atTop x) (hd : MapClusterPt 0 atTop d) :
    ∃ J : Set ℕ, J.Infinite ∧
      Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) ∧ Tendsto d (atTop ⊓ 𝓟 J) (𝓝 0) := by
  obtain ⟨φ, hφ, hxφ, hdφ⟩ := stationary_point_lemma hsum hx hd
  have hfilter : ∀ {y : ℕ → Rn n} {yBar : Rn n}, Tendsto (fun m ↦ y (φ m)) atTop (𝓝 yBar) →
      Tendsto y (atTop ⊓ 𝓟 (Set.range φ)) (𝓝 yBar) := fun hy ↦ Filter.tendsto_def.2 fun U hU ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hy.eventually hU); rw [Filter.mem_inf_principal]
    exact eventually_atTop.2 ⟨φ M, fun _ hk ⟨m, hm⟩ ↦ hm ▸ hM m (hφ.le_iff_le.1 (hm ▸ hk))⟩
  exact ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective, hfilter hxφ, hfilter hdφ⟩

/-! ### Abstract Kurdyka–Łojasiewicz descent convergence and power rates -/

/-- **Finite-length convergence under KL descent**: under `ContDiff ℝ 1 f`, eventual primary and
complementary descent, accumulation point `xBar`, and `HasKLPropertyAt f xBar`, step lengths are
summable and `x k → xBar`. -/
theorem tendsto_and_summable_of_kl_descent {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hH1 : ∀ᶠ k in atTop, σ * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∀ᶠ k in atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hxBar : MapClusterPt xBar atTop x) (hKL : HasKLPropertyAt f xBar) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hH1.and hH2)
  have hanti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have : 0 ≤ σ * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖ := by positivity
    linarith [(hN₀ k hk).1]
  obtain ⟨hf_ge, hf_lim⟩ := tendsto_and_le_of_antitone_mapClusterPt hf.continuous hxBar hanti
  have hxBar_mem : xBar ∈ Optimization.clusterSet x := Optimization.mem_clusterSet_iff.2 hxBar
  by_cases hhit : ∃ k₁ ≥ N₀, f (x k₁) = f xBar
  · obtain ⟨k₁, hk₁N₀, hfk₁⟩ := hhit
    have hfeq : ∀ k ≥ k₁, f (x k) = f xBar := fun k hk ↦ le_antisymm
      ((antitone_of_succ_le_ge (fun j ↦ f (x j)) hanti hk₁N₀ hk).trans_eq hfk₁)
      (hf_ge k (hk₁N₀.trans hk))
    have hstep_eq : ∀ k ≥ k₁, x (k + 1) = x k := fun k hk ↦
      (hN₀ k (hk₁N₀.trans hk)).2 ((hfeq (k + 1) (hk.trans k.le_succ)).trans (hfeq k hk).symm)
    have hx_const : ∀ m : ℕ, x (k₁ + m) = x k₁ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, hstep_eq (k₁ + m) (Nat.le_add_right k₁ m), ih]
    have hlim_k₁ : Tendsto x atTop (𝓝 (x k₁)) := tendsto_const_nhds.congr'
      ((eventually_ge_atTop k₁).mono fun k hk ↦
        let ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk; hm ▸ (hx_const m).symm)
    have hxk₁_eq : xBar = x k₁ :=
      mem_singleton_iff.1 (Optimization.clusterSet_eq_singleton_of_tendsto hlim_k₁ ▸ hxBar_mem)
    refine ⟨summable_of_ne_finset_zero (s := Finset.range k₁) fun k hk ↦ ?_, hxk₁_eq.symm ▸ hlim_k₁⟩
    rw [Finset.mem_range, not_lt] at hk; rw [hstep_eq k hk, sub_self, norm_zero]
  · push Not at hhit; let E : ℕ → ℝ := fun k ↦ f (x k) - f xBar
    have hE_pos : ∀ k ≥ N₀, 0 < E k := fun k hk ↦
      lt_of_le_of_ne (sub_nonneg.2 (hf_ge k hk)) (sub_ne_zero.2 (hhit k hk)).symm
    have hE_lim : Tendsto E atTop (𝓝 0) := by simpa [E] using hf_lim.sub_const (f xBar)
    rcases hasKLPropertyAt_iff.1 hKL with ⟨η, φ, hKLφ⟩
    rcases satisfiesKLAtWith_iff.1 hKLφ with ⟨hdes, U, hU, hkl⟩
    obtain ⟨r, hr_pos, hball_U⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ, hδ_pos, hφ_small⟩ := Metric.continuousWithinAt_iff.1
      (hdes.continuousOn 0 ⟨le_rfl, hdes.eta_pos⟩) (σ * (r / 2)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (hE_lim.eventually (Iio_mem_nhds (lt_min hdes.eta_pos hδ_pos)))
    obtain ⟨N, hN_ge, hxN_ball⟩ := Filter.frequently_atTop.1
      (hxBar.frequently (Metric.ball_mem_nhds xBar (half_pos hr_pos))) (max N₀ N₁)
    rw [dist_eq_norm] at hxN_ball
    have hNN₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans hN_ge
    have hNN₁ : N₁ ≤ N := (le_max_right N₀ N₁).trans hN_ge
    have hEN_lt : E N < min η δ := mem_Iio.1 (hN₁ N hNN₁)
    have hφEN : (1 / σ) * φ (E N) < r / 2 := by
      have hEN_pos : 0 < E N := hE_pos N hNN₀
      have hd_lt := hφ_small ⟨hEN_pos.le, hEN_lt.trans_le (min_le_left η δ)⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hEN_pos]; exact hEN_lt.trans_le (min_le_right η δ))
      rw [hdes.map_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (hdes.nonneg ⟨hEN_pos.le, hEN_lt.trans_le (min_le_left η δ)⟩)] at hd_lt
      rw [one_div_mul_eq_div, div_lt_iff₀ hσ]; linarith
    have hkl_step : ∀ k ≥ N, x k ∈ Metric.ball xBar r →
        σ * ‖x (k + 1) - x k‖ ≤ φ (E k) - φ (E (k + 1)) := fun k hk hx_ball ↦ by
      have hkN₀ : N₀ ≤ k := hNN₀.trans hk; have hEk_pos : 0 < E k := hE_pos k hkN₀
      have hEk_lt : E k < η := (mem_Iio.1 (hN₁ k (hNN₁.trans hk))).trans_le (min_le_left η δ)
      have h1 : E k - E (k + 1) = f (x k) - f (x (k + 1)) := by dsimp [E]; ring
      calc σ * ‖x (k + 1) - x k‖
          ≤ (deriv φ (E k) * ‖gradient f (x k)‖) * (σ * ‖x (k + 1) - x k‖) :=
            le_mul_of_one_le_left (by positivity) (hkl (x k) (hball_U hx_ball) hEk_pos hEk_lt)
        _ = deriv φ (E k) * (σ * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖) := by ring
        _ ≤ deriv φ (E k) * (E k - E (k + 1)) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left (hN₀ k hkN₀).1 (hdes.deriv_pos ⟨hEk_pos, hEk_lt⟩).le
        _ ≤ φ (E k) - φ (E (k + 1)) := hdes.mul_sub_le_sub
            (hE_pos (k + 1) (hkN₀.trans k.le_succ)).le
            (by dsimp [E]; linarith [hanti k hkN₀]) hEk_lt hEk_pos
    have hφ_nn_at : ∀ m : ℕ, 0 ≤ φ (E (N + m)) := fun m ↦ hdes.nonneg
      ⟨(hE_pos (N + m) (hNN₀.trans (Nat.le_add_right N m))).le,
        (mem_Iio.1 (hN₁ (N + m) (hNN₁.trans (Nat.le_add_right N m)))).trans_le (min_le_left η δ)⟩
    have hind : ∀ m : ℕ, ‖x (N + m) - xBar‖ ≤
          ‖x N - xBar‖ + ∑ j ∈ Finset.range m, ‖x (N + j + 1) - x (N + j)‖ ∧
          σ * ∑ j ∈ Finset.range m, ‖x (N + j + 1) - x (N + j)‖ ≤
            φ (E N) - φ (E (N + m)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hsum_le_m : ∑ j ∈ Finset.range m, ‖x (N + j + 1) - x (N + j)‖ ≤ (1 / σ) * φ (E N) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hσ, mul_comm]; linarith [ih.2, hφ_nn_at m]
        have hx_ball_m : x (N + m) ∈ Metric.ball xBar r := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith [ih.1]
        have hstep_m := hkl_step (N + m) (Nat.le_add_right N m) hx_ball_m
        refine ⟨?_, by rw [Finset.sum_range_succ, mul_add, ← Nat.add_assoc]; linarith [ih.2]⟩
        calc ‖x (N + (m + 1)) - xBar‖
            = ‖(x (N + m) - xBar) + (x (N + m + 1) - x (N + m))‖ := by rw [← Nat.add_assoc]; abel_nf
          _ ≤ ‖x (N + m) - xBar‖ + ‖x (N + m + 1) - x (N + m)‖ := norm_add_le _ _
          _ ≤ ‖x N - xBar‖ + ∑ j ∈ Finset.range (m + 1), ‖x (N + j + 1) - x (N + j)‖ := by
              rw [Finset.sum_range_succ]; linarith [ih.1]
    have htail_sum : Summable (fun j ↦ ‖x (j + N + 1) - x (j + N)‖) := by
      refine summable_of_sum_range_le (c := (1 / σ) * φ (E N)) (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have heq : (∑ i ∈ Finset.range m, ‖x (i + N + 1) - x (i + N)‖) =
          ∑ j ∈ Finset.range m, ‖x (N + j + 1) - x (N + j)‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm j N]
      rw [heq, one_div_mul_eq_div, le_div_iff₀ hσ, mul_comm]; linarith [(hind m).2, hφ_nn_at m]
    have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) := (summable_nat_add_iff N).1 htail_sum
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (hsum.congr fun k ↦ by rw [dist_comm (x k) (x (k + 1)), dist_eq_norm]))
    exact ⟨hsum, (mem_singleton_iff.1
      (Optimization.clusterSet_eq_singleton_of_tendsto hy ▸ hxBar_mem)).symm ▸ hy⟩

/-- Convergence corollary of `tendsto_and_summable_of_kl_descent`. -/
theorem tendsto_of_kl_descent {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hH1 : ∀ᶠ k in atTop, σ * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∀ᶠ k in atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hxBar : MapClusterPt xBar atTop x) (hKL : HasKLPropertyAt f xBar) :
    Tendsto x atTop (𝓝 xBar) := (tendsto_and_summable_of_kl_descent hf hσ hH1 hH2 hxBar hKL).2

private lemma kl_power_rate_core {f : Rn n → ℝ} (hf : ContDiff ℝ 1 f) {x d : ℕ → Rn n}
    {τ : ℕ → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hiter : ∀ k, x (k + 1) = x k + τ k • d k)
    (hH2 : ∀ᶠ k in atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    {α β τBar : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτBar : 0 < τBar)
    (hdec : ∀ᶠ k in atTop, β * τ k * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ α * ‖d k‖) (hτ_ge : ∀ᶠ k in atTop, τBar ≤ τ k)
    {xBar : Rn n} (hxBar : MapClusterPt xBar atTop x) {η M q : ℝ} (hM : 0 < M)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hKL : SatisfiesKLAtWith f xBar η (klPowerProfile M q)) :
    (q ∈ Ioc (0 : ℝ) (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
      (q ∈ Ioo (1 / 2 : ℝ) 1 →
        ∃ μ > (0 : ℝ), ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hstep_norm : ∀ k, ‖x (k + 1) - x k‖ = τ k * ‖d k‖ := fun k ↦ by
    rw [hiter k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hτ_nn k)]
  have hH1 : ∀ᶠ k in atTop,
      (β / α) * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := by
    filter_upwards [hdec, hgrad] with k hk_dec hk_grad; rw [hstep_norm k]
    have h1 : (β / α) * ‖gradient f (x k)‖ ≤ β * ‖d k‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα]; nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (hτ_nn k) (norm_nonneg _))).trans
      (by simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hk_dec)
  have hx_lim : Tendsto x atTop (𝓝 xBar) := tendsto_of_kl_descent hf (div_pos hβ hα) hH1 hH2 hxBar
    (hasKLPropertyAt_iff.2 ⟨η, klPowerProfile M q, hKL⟩)
  rcases satisfiesKLAtWith_iff.1 hKL with ⟨hdes, U, hU, hkl_ineq⟩
  have h1q : 0 < 1 - q := sub_pos.2 hq.2; let E : ℕ → ℝ := fun k ↦ f (x k) - f xBar
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((hf.continuous.tendsto xBar).comp hx_lim).sub_const (f xBar)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hH1.and (hH2.and (hgrad.and (hτ_ge.and
    ((hx_lim.eventually hU).and (hE_lim.eventually (Iio_mem_nhds hdes.eta_pos)))))))
  have hanti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have : 0 ≤ (β / α) * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖ := by positivity
    linarith [(hN₀ k hk).1]
  obtain ⟨hf_ge, _⟩ := tendsto_and_le_of_antitone_mapClusterPt hf.continuous hxBar hanti
  have hE_nn : ∀ k ≥ N₀, 0 ≤ E k := fun k hk ↦ sub_nonneg.2 (hf_ge k hk)
  have hE_anti : ∀ k ≥ N₀, E (k + 1) ≤ E k := fun k hk ↦ by dsimp [E]; linarith [hanti k hk]
  have hzero : ∀ k ≥ N₀, E k = 0 → x (k + 1) = x k := fun k hk hEk0 ↦ (hN₀ k hk).2.1 (by
    have hEk1_0 := le_antisymm ((hE_anti k hk).trans_eq hEk0) (hE_nn (k + 1) (hk.trans k.le_succ))
    dsimp [E] at hEk0 hEk1_0; linarith)
  have hdesc_kl : ∀ k ≥ N₀,
      ‖x (k + 1) - x k‖ ≤ (α / β) * (M * E k ^ (1 - q) - M * E (k + 1) ^ (1 - q)) := fun k hk ↦ by
    rcases eq_or_lt_of_le (hE_nn k hk) with h0 | hEk_pos
    · have hEk1_0 :=
        le_antisymm ((hE_anti k hk).trans_eq h0.symm) (hE_nn (k + 1) (hk.trans k.le_succ))
      rw [hzero k hk h0.symm, sub_self, norm_zero, ← h0, hEk1_0, sub_self, mul_zero]
    · have hEk_lt : E k < η := mem_Iio.1 (hN₀ k hk).2.2.2.2.2
      have hconc := hdes.mul_sub_le_sub (hE_nn (k + 1) (hk.trans k.le_succ))
        (hE_anti k hk) hEk_lt hEk_pos
      rw [klPowerProfile_of_nonneg hEk_pos.le,
        klPowerProfile_of_nonneg (hE_nn (k + 1) (hk.trans k.le_succ))] at hconc
      have hstep1 : (β / α) * ‖x (k + 1) - x k‖ ≤ M * E k ^ (1 - q) - M * E (k + 1) ^ (1 - q) :=
        calc (β / α) * ‖x (k + 1) - x k‖
            ≤ (deriv (klPowerProfile M q) (E k) * ‖gradient f (x k)‖) *
                ((β / α) * ‖x (k + 1) - x k‖) := le_mul_of_one_le_left (by positivity)
                  (hkl_ineq (x k) (hN₀ k hk).2.2.2.2.1 hEk_pos hEk_lt)
          _ = deriv (klPowerProfile M q) (E k) *
                ((β / α) * ‖gradient f (x k)‖ * ‖x (k + 1) - x k‖) := by ring
          _ ≤ deriv (klPowerProfile M q) (E k) * (E k - E (k + 1)) := by
              rw [show E k - E (k + 1) = f (x k) - f (x (k + 1)) by dsimp [E]; ring]
              exact mul_le_mul_of_nonneg_left (hN₀ k hk).1 (hdes.deriv_pos ⟨hEk_pos, hEk_lt⟩).le
          _ ≤ M * E k ^ (1 - q) - M * E (k + 1) ^ (1 - q) := hconc
      have hmul := mul_le_mul_of_nonneg_left hstep1 (div_pos hα hβ).le
      rwa [← mul_assoc, show α / β * (β / α) = 1 by field_simp [hα.ne', hβ.ne'], one_mul] at hmul
  have hkl_step : ∀ k ≥ N₀, 0 < E k →
      1 ≤ M * (1 - q) * E k ^ (-q) * ((α / τBar) * ‖x (k + 1) - x k‖) := fun k hk hEk_pos ↦ by
    have hkl_k := hkl_ineq (x k) (hN₀ k hk).2.2.2.2.1 hEk_pos (mem_Iio.1 (hN₀ k hk).2.2.2.2.2)
    rw [deriv_klPowerProfile hEk_pos] at hkl_k
    have hgrad_le : ‖gradient f (x k)‖ ≤ (α / τBar) * ‖x (k + 1) - x k‖ := by
      rw [hstep_norm k, div_mul_eq_mul_div, le_div_iff₀ hτBar]
      have := mul_le_mul_of_nonneg_right (hN₀ k hk).2.2.1 hτBar.le
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hN₀ k hk).2.2.2.1 (norm_nonneg (d k))) hα.le
      linarith
    exact hkl_k.trans (mul_le_mul_of_nonneg_left hgrad_le
      (mul_nonneg (mul_nonneg hM.le h1q.le) (Real.rpow_nonneg hEk_pos.le (-q))))
  have htri := Optimization.discrete_lojasiewicz_rate_trichotomy
    hM ⟨hq.1.le, hq.2⟩ (div_pos hα hβ) (div_pos hα hτBar)
    hx_lim hE_nn hE_anti hE_lim hzero hdesc_kl hkl_step
  exact ⟨htri.2.1, fun hq_ioo ↦ let ⟨μ, hμ, k₀, hk₀⟩ := htri.2.2 hq_ioo
    ⟨μ, hμ, eventually_atTop.2 ⟨k₀, hk₀⟩⟩⟩

/-- **Power-KL convergence rate for step-direction methods** (without requiring `x (k + 1) ≠ x k`):
R-linear for `q ∈ (0, 1 / 2]` and `O(k ^ (-(1 - q) / (2 * q - 1)))` for `q ∈ (1 / 2, 1)`. -/
theorem kl_power_convergence_rate_of_step {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k)
    (hiter : ∀ k, x (k + 1) = x k + τ k • d k) {α β τBar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτBar : 0 < τBar) (hdec : ∀ᶠ k in atTop, β * τ k * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ α * ‖d k‖) (hτ_ge : ∀ᶠ k in atTop, τBar ≤ τ k)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x) {η M q : ℝ}
    (hM : 0 < M) (hq : q ∈ Ioo (0 : ℝ) 1) (hKL : SatisfiesKLAtWith f xBar η (klPowerProfile M q)) :
    (q ∈ Ioc (0 : ℝ) (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
      (q ∈ Ioo (1 / 2 : ℝ) 1 →
        ∃ μ > (0 : ℝ), ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  refine kl_power_rate_core hf hτ_nn hiter ?_ hα hβ hτBar hdec hgrad hτ_ge hxBar hM hq hKL
  filter_upwards [hdec, hτ_ge] with k hk_dec hk_τ hfeq
  have hsq_zero : ‖d k‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith) (mul_pos hβ (hτBar.trans_le hk_τ))) (sq_nonneg _)
  rw [hiter k, norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero), smul_zero, add_zero]

/-- **Power-KL convergence rate for linesearch / step-direction methods** with eventual
`x (k + 1) ≠ x k`: R-linear for `q ∈ (0, 1 / 2]` and `O(k ^ (-(1 - q) / (2 * q - 1)))` for
`q ∈ (1 / 2, 1)`. -/
theorem kl_power_convergence_rate {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k)
    (hiter : ∀ k, x (k + 1) = x k + τ k • d k) (hne : ∀ᶠ k in atTop, x (k + 1) ≠ x k)
    {α β τBar : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτBar : 0 < τBar)
    (hdec : ∀ᶠ k in atTop, β * τ k * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ α * ‖d k‖) (hτ_ge : ∀ᶠ k in atTop, τBar ≤ τ k)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x) {η M q : ℝ}
    (hM : 0 < M) (hq : q ∈ Ioo (0 : ℝ) 1) (hKL : SatisfiesKLAtWith f xBar η (klPowerProfile M q)) :
    (q ∈ Ioc (0 : ℝ) (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
      (q ∈ Ioo (1 / 2 : ℝ) 1 →
        ∃ μ > (0 : ℝ), ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  refine kl_power_rate_core hf hτ_nn hiter ?_ hα hβ hτBar hdec hgrad hτ_ge hxBar hM hq hKL
  filter_upwards [hne, hdec] with k hkne hk_dec hfeq; exfalso
  have hsmul_ne : τ k • d k ≠ 0 := fun h0 ↦ hkne (by rw [hiter k, h0, add_zero])
  have hτ_pos : 0 < τ k := lt_of_le_of_ne (hτ_nn k) (fun h0 ↦ hsmul_ne (by rw [← h0, zero_smul]))
  have hd_pos : 0 < ‖d k‖ := norm_pos_iff.2 (fun h0 ↦ hsmul_ne (by rw [h0, smul_zero]))
  have : 0 < β * τ k * ‖d k‖ ^ 2 := by positivity
  linarith

/-! ### Deduction of objective and gradient convergence rates under `L`-descent -/

/-- If `f` is `C¹`-smooth, `x k → xBar`, and `α * ‖∇ f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))`
eventually (`α > 0`), then `xBar` is stationary for `f`. -/
theorem isStationaryPoint_of_sq_grad_le_sub {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (𝓝 xBar)) {α : ℝ} (hα : 0 < α)
    (hdec : ∀ᶠ k in atTop, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) :
    IsStationaryPoint f xBar := by
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := (hf.continuous.tendsto xBar).comp hx
  have hsq_zero : Tendsto (fun k ↦ α * ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hf_lim.sub (hf_lim.comp (tendsto_add_atTop_nat 1)))
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hα.le (sq_nonneg _)) hdec
  have hgrad_lim : Tendsto (fun k ↦ α * ‖gradient f (x k)‖ ^ 2) atTop
      (𝓝 (α * ‖gradient f xBar‖ ^ 2)) :=
    ((((continuous_gradient_of_contDiff hf).norm.tendsto xBar).comp hx).pow 2).const_mul α
  exact isStationaryPoint_iff.2 (norm_eq_zero.1 (sq_eq_zero_iff.1
    ((mul_eq_zero.1 (tendsto_nhds_unique hgrad_lim hsq_zero)).resolve_left hα.ne')))

/-- Under `SatisfiesDescentCondition L f`, `x k → xBar`, and eventual `α * ‖∇ f (x k)‖ ^ 2`
sufficient decrease (`α > 0`), `xBar` is stationary with eventual objective/gradient bounds. -/
theorem eventually_sub_bounds_of_descentCondition {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : SatisfiesDescentCondition L f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 xBar)) {α : ℝ} (hα : 0 < α)
    (hdec : ∀ᶠ k in atTop, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) :
    IsStationaryPoint f xBar ∧ ∀ᶠ k in atTop, 0 ≤ f (x k) - f xBar ∧
      f (x k) - f xBar ≤ (L / 2) * ‖x k - xBar‖ ^ 2 ∧
      α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f xBar := by
  have hstat := isStationaryPoint_of_sq_grad_le_sub hf.contDiff hx hα hdec
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdec
  have hanti : ∀ k ≥ N, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    linarith [hN k hk, mul_nonneg hα.le (sq_nonneg ‖gradient f (x k)‖)]
  obtain ⟨hf_ge, _⟩ := tendsto_and_le_of_antitone_mapClusterPt hf.continuous hx.mapClusterPt hanti
  refine ⟨hstat, (eventually_ge_atTop N).mono fun k hk ↦ ?_⟩
  have hdesc := hf.apply_le xBar (x k)
  rw [isStationaryPoint_iff.1 hstat, inner_zero_left, add_zero] at hdesc
  exact ⟨sub_nonneg.2 (hf_ge k hk), by linarith,
    by linarith [hN k hk, hf_ge (k + 1) (hk.trans k.le_succ)]⟩

/-- **Sublinear `O(m k)` objective and gradient rate deduction** under `L`-descent and sufficient
decrease: `‖x k - xBar‖ = O(m k)` implies `|f (x k) - f xBar| = O(m k ^ 2)` and
`‖∇ f (x k)‖ = O(m k)`. -/
theorem convergence_rate_deduce_sublinear {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : SatisfiesDescentCondition L f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 xBar)) {α : ℝ} (hα : 0 < α)
    (hdec : ∀ᶠ k in atTop, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) {m : ℕ → ℝ}
    (hbound : ∃ C > 0, ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ C * m k) :
    (∃ C₁ > 0, ∀ᶠ k in atTop, |f (x k) - f xBar| ≤ C₁ * m k ^ 2) ∧
      (∃ C₂ > 0, ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ C₂ * m k) := by
  obtain ⟨_, hbounds⟩ := eventually_sub_bounds_of_descentCondition hf hx hα hdec
  rcases hbound with ⟨C, hC, hCm⟩; have hL : 0 < L := hf.pos
  refine ⟨⟨(L / 2) * C ^ 2, by positivity, ?_⟩,
    ⟨Real.sqrt (L / (2 * α)) * C, mul_pos (Real.sqrt_pos.2 (by positivity)) hC, ?_⟩⟩
  · filter_upwards [hbounds, hCm] with k hk_b hk_m; rw [abs_of_nonneg hk_b.1]
    calc f (x k) - f xBar ≤ (L / 2) * ‖x k - xBar‖ ^ 2 := hk_b.2.1
      _ ≤ (L / 2) * (C * m k) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_m 2) (by positivity)
      _ = ((L / 2) * C ^ 2) * m k ^ 2 := by ring
  · filter_upwards [hbounds, hCm] with k hk_b hk_m
    have hmk_nn : 0 ≤ m k := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hk_m) hC
    have h2 : α * ‖gradient f (x k)‖ ^ 2 ≤ (L / 2) * (C * m k) ^ 2 := hk_b.2.2.trans
      (hk_b.2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_m 2)
        (by positivity)))
    have hdiv : ‖gradient f (x k)‖ ^ 2 ≤ ((L / 2) * (C * m k) ^ 2) / α := by
      rw [le_div_iff₀ hα]; linarith
    have h3 : ‖gradient f (x k)‖ ^ 2 ≤ (Real.sqrt (L / (2 * α)) * C * m k) ^ 2 :=
      hdiv.trans_eq (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)
    have hrhs_nn : 0 ≤ Real.sqrt (L / (2 * α)) * C * m k := by positivity
    nlinarith [norm_nonneg (gradient f (x k))]

/-- **Linear objective and gradient rate deduction** under `L`-descent and sufficient decrease:
R-linear convergence of `x` to `xBar` implies R-linear convergence of `f (x k)` to `f xBar` and
`∇ f (x k)` to `0`. -/
theorem convergence_rate_deduce_linear {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : SatisfiesDescentCondition L f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    (hdec : ∀ᶠ k in atTop, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hlin : Optimization.ConvergesRLinearlyTo x xBar) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (x k)) 0 := by
  rcases Optimization.convergesRLinearlyTo_iff_exists_norm_le.1 hlin with ⟨μ, hμ, C, hC, k₀, hk₀⟩
  obtain ⟨⟨C₁, _, hC₁⟩, ⟨C₂, _, hC₂⟩⟩ := convergence_rate_deduce_sublinear hf hlin.tendsto hα hdec
    (m := fun k ↦ μ ^ k) ⟨C, hC, eventually_atTop.2 ⟨k₀, hk₀⟩⟩
  exact ⟨Optimization.convergesRLinearlyTo_of_eventually_le (sq_pos_of_pos hμ.1)
      (pow_lt_one₀ hμ.1.le hμ.2 two_ne_zero) (C := C₁)
      (hC₁.mono fun k hk ↦ by rw [Real.dist_eq]; exact hk.trans_eq (by ring)),
    Optimization.convergesRLinearlyTo_of_eventually_le hμ.1 hμ.2 (C := C₂)
      (hC₂.mono fun k hk ↦ by rwa [dist_zero_right])⟩

/-- Variant of `convergence_rate_deduce_sublinear` deducing `x k → xBar` from `m k → 0`. -/
theorem convergence_rate_deduce_sublinear_of_tendsto_zero {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : SatisfiesDescentCondition L f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    (hdec : ∀ᶠ k in atTop, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) {m : ℕ → ℝ}
    (hm_lim : Tendsto m atTop (𝓝 0)) (hbound : ∃ C > 0, ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ C * m k) :
    (∃ C₁ > 0, ∀ᶠ k in atTop, |f (x k) - f xBar| ≤ C₁ * m k ^ 2) ∧
      (∃ C₂ > 0, ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ C₂ * m k) := by
  rcases hbound with ⟨C, hC, hCm⟩
  refine convergence_rate_deduce_sublinear hf (tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hm_lim.const_mul C)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hCm)) hα hdec ⟨C, hC, hCm⟩

end Auxiliary

end Papers.arxiv_2401_08060

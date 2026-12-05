module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Popławski, "All iterated function
   systems are Lipschitz up to an equivalent metric", arXiv:2405.16977,
   https://arxiv.org/abs/2405.16977. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2405_16977.Defs
public import Papers.arxiv_2405_16977.Equicontinuity
public import Papers.arxiv_2405_16977.Remetrization

/-!
# Single-Map Remetrization, IFS Consequences, and Completeness

This module formalizes Section 4 (Theorems `\label{oft}`, Theorem 4.2, Corollary 4.3, Remark 4.4)
together with the cited Theorem 23 of Leśniak–Snigireva–Strobin–Vince and Remark 1.3 from
Michał Popławski's preprint
*All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`).

## Main declarations

* `Papers.arxiv_2405_16977.oneFunctionDist`,
  `Papers.arxiv_2405_16977.oneFunctionMetric_of_isBounded`: the single-map series metric
  $d_{f,\varepsilon}(x, y) = d(x, y) + \sum_{n=1}^{\infty} d(f^n(x), f^n(y)) / (1 + \varepsilon)^n$
  for bounded metric spaces (Theorem `\label{oft}`).
* `Papers.arxiv_2405_16977.oneFunctionBoundedDist`,
  `Papers.arxiv_2405_16977.oneFunctionBoundedMetric`: the single-map series metric constructed
  via the bounded substitution $\tilde{d} = d / (d + 1)$, valid for arbitrary metric spaces.
* `Papers.arxiv_2405_16977.oft_unbounded_counterexample`: divergence of the unrescaled single-map
  series on $\mathbb{R}$ for $f(x) = 3x$ and $\varepsilon = 1$.
* `Papers.arxiv_2405_16977.lesniak_strobin_vince_theorem_23`: Theorem 23 of
  Leśniak–Snigireva–Strobin–Vince on Lipschitz remetrization of homeomorphisms of $[0, 1]$.
* `Papers.arxiv_2405_16977.not_exists_complete_contraction_of_no_fixedPoint`,
  `Papers.arxiv_2405_16977.not_exists_contraction_addCircle_half`: Remark 1.3 showing that
  continuous self-maps without fixed points on compact/complete spaces cannot be made contractions.
* `Papers.arxiv_2405_16977.exists_topEquivMetric_of_isIFS`: Theorem 4.2 answering Question 2 of
  Leśniak–Snigireva–Strobin–Vince for every IFS.
* `Papers.arxiv_2405_16977.exists_topEquivMetric_of_compact_equicontinuous`: Corollary 4.3 for
  pointwise equicontinuous families on compact metric spaces.
* `Papers.arxiv_2405_16977.completeSpace_remetrizeMetric`: Remark 4.4 proving preservation of
  completeness under `remetrizeMetric`.

## Source correspondence

* Section 1, Theorem 23 of [LS] (`main.tex`, lines 112–114):
  `lesniak_strobin_vince_theorem_23`.
* Section 1, Remark 1.3 (`main.tex`, lines 135–137):
  `not_exists_complete_contraction_of_no_fixedPoint`, `not_exists_contraction_addCircle_half`.
* Section 4, Theorem `\label{oft}` (`main.tex`, lines 241–245):
  `oneFunctionDist`, `oneFunctionMetric_of_isBounded`, `oneFunctionBoundedDist`,
  `oneFunctionBoundedMetric`, `oft_unbounded_counterexample`.
* Section 4, Theorem 4.2 (`main.tex`, lines 248–250):
  `exists_topEquivMetric_of_isIFS`.
* Section 4, Corollary 4.3 (`main.tex`, lines 254–256):
  `exists_topEquivMetric_of_compact_equicontinuous`.
* Section 4, Remark 4.4 (`main.tex`, lines 260–262):
  `completeSpace_remetrizeMetric`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_16977

section SingleMapRemetrization

variable {X : Type*} [MetricSpace X]

/-- The unrescaled single-map remetrization distance
$d_{f,\varepsilon}(x, y) = d(x, y) +
  \sum_{n=1}^{\infty} d(f^n(x), f^n(y)) / (1 + \varepsilon)^n$. -/
noncomputable def oneFunctionDist (f : X → X) (ε : ℝ) (x y : X) : ℝ :=
  dist x y + ∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)

/-- Unfolding lemma for `oneFunctionDist`. -/
theorem oneFunctionDist_def (f : X → X) (ε : ℝ) (x y : X) :
    oneFunctionDist f ε x y =
      dist x y + ∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1) := by
  unfold oneFunctionDist
  rfl

/-- The bounded single-map remetrization distance
$\tilde{d}_{f,\varepsilon}(x, y) = \tilde{d}(x, y) +
  \sum_{n=1}^{\infty} \tilde{d}(f^n(x), f^n(y)) / (1 + \varepsilon)^n$. -/
noncomputable def oneFunctionBoundedDist (f : X → X) (ε : ℝ) (x y : X) : ℝ :=
  boundedDist x y + ∑' n : ℕ, boundedDist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)

/-- Unfolding lemma for `oneFunctionBoundedDist`. -/
theorem oneFunctionBoundedDist_def (f : X → X) (ε : ℝ) (x y : X) :
    oneFunctionBoundedDist f ε x y =
      boundedDist x y +
        ∑' n : ℕ, boundedDist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1) := by
  unfold oneFunctionBoundedDist
  rfl

omit [MetricSpace X] in
private theorem familyPow_singleton (f : X → X) (n : ℕ) :
    familyPow ({f} : Set (X → X)) n = {f^[n]} := by
  induction n with
  | zero =>
    rw [familyPow_zero, Function.iterate_zero]
  | succ n ih =>
    rw [familyPow_succ, ih, Function.iterate_succ']
    ext h
    simp [mem_familyComp]

private theorem iterSupDist_singleton (f : X → X) (n : ℕ) (x y : X) :
    iterSupDist ({f} : Set (X → X)) n x y = boundedDist (f^[n] x) (f^[n] y) := by
  rw [iterSupDist_def]
  have hrange :
      Set.range (fun g : familyPow ({f} : Set (X → X)) n ↦ boundedDist (g.1 x) (g.1 y)) =
        {boundedDist (f^[n] x) (f^[n] y)} := by
    ext r
    simp only [mem_range, mem_singleton_iff, Subtype.exists, familyPow_singleton]
    constructor
    · rintro ⟨g, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨f^[n], rfl, rfl⟩
  rw [hrange, csSup_singleton]

/-- On any metric space, `oneFunctionBoundedDist f ε` coincides with `remetrizeDist {f} ε`. -/
theorem oneFunctionBoundedDist_eq_remetrizeDist (f : X → X) (ε : ℝ) (x y : X) :
    oneFunctionBoundedDist f ε x y = remetrizeDist {f} ε x y := by
  rw [oneFunctionBoundedDist_def, remetrizeDist_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [remetrizeTerm_def, iterSupDist_singleton]

private theorem exists_pos_dist_le_of_isBounded
    (hb : Bornology.IsBounded (Set.univ : Set X)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X, dist x y ≤ C := by
  rcases Metric.isBounded_iff.mp hb with ⟨C, hC⟩
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left 1 C), fun x y ↦ ?_⟩
  exact (hC trivial trivial).trans (le_max_right 1 C)

private theorem summable_oneFunctionTerm_of_isBounded (f : X → X) {ε : ℝ} (hε : 0 < ε)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (x y : X) :
    Summable (fun n : ℕ ↦ dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)) := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_dist_le_of_isBounded hb
  have hgeom : Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ (n + 1)) := by
    have hlt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hnonneg : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one hnonneg hlt).mul_left ((1 + ε)⁻¹)
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg dist_nonneg (pow_nonneg (by linarith) _))
    (fun n ↦ ?_)
    (hgeom.mul_left C)
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (hbound _ _)
    (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

private theorem dist_le_oneFunctionDist (f : X → X) {ε : ℝ} (hε : 0 < ε) (x y : X) :
    dist x y ≤ oneFunctionDist f ε x y := by
  rw [oneFunctionDist_def]
  have hnonneg :
      0 ≤ ∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1) :=
    tsum_nonneg fun n ↦ div_nonneg dist_nonneg (pow_nonneg (by linarith) _)
  linarith

private theorem oneFunctionDist_self (f : X → X) (ε : ℝ) (x : X) :
    oneFunctionDist f ε x x = 0 := by
  simp [oneFunctionDist_def]

private theorem oneFunctionDist_comm (f : X → X) (ε : ℝ) (x y : X) :
    oneFunctionDist f ε x y = oneFunctionDist f ε y x := by
  simp only [oneFunctionDist_def, dist_comm]

private theorem oneFunctionDist_triangle (f : X → X) {ε : ℝ} (hε : 0 < ε)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (x y z : X) :
    oneFunctionDist f ε x z ≤ oneFunctionDist f ε x y + oneFunctionDist f ε y z := by
  rw [oneFunctionDist_def, oneFunctionDist_def, oneFunctionDist_def]
  have hsum1 := summable_oneFunctionTerm_of_isBounded f hε hb x y
  have hsum2 := summable_oneFunctionTerm_of_isBounded f hε hb y z
  have hsum3 := summable_oneFunctionTerm_of_isBounded f hε hb x z
  have hterm : ∀ n : ℕ,
      dist (f^[n + 1] x) (f^[n + 1] z) / (1 + ε) ^ (n + 1) ≤
        dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1) +
        dist (f^[n + 1] y) (f^[n + 1] z) / (1 + ε) ^ (n + 1) := by
    intro n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (pow_nonneg (by linarith) _)
  have htsum :
      (∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] z) / (1 + ε) ^ (n + 1)) ≤
        (∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)) +
        (∑' n : ℕ, dist (f^[n + 1] y) (f^[n + 1] z) / (1 + ε) ^ (n + 1)) := by
    rw [← hsum1.tsum_add hsum2]
    exact hsum3.tsum_le_tsum hterm (hsum1.add hsum2)
  linarith [dist_triangle x y z]

private theorem eq_of_oneFunctionDist_eq_zero (f : X → X) {ε : ℝ} (hε : 0 < ε) {x y : X}
    (h : oneFunctionDist f ε x y = 0) : x = y := by
  have hle : dist x y ≤ 0 := h ▸ dist_le_oneFunctionDist f hε x y
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

private theorem exists_delta_oneFunctionDist_lt (f : X → X) {ε : ℝ} (hε : 0 < ε)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (hf : Continuous f) (x : X)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : X, dist x y < δ → oneFunctionDist f ε x y < η := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_dist_le_of_isBounded hb
  have hlt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hnonneg : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hnonneg hlt
  have hgeom1 : Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ (n + 1)) := by
    simpa only [pow_succ'] using hgeom.mul_left ((1 + ε)⁻¹)
  have htsum_eq : (∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1)) = ε⁻¹ := by
    have hmul : (∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1)) =
        (1 + ε)⁻¹ * ∑' n : ℕ, ((1 + ε)⁻¹) ^ n := by
      simp only [pow_succ']
      exact hgeom.tsum_mul_left ((1 + ε)⁻¹)
    rw [hmul, tsum_geometric_of_lt_one hnonneg hlt]
    have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
      field_simp
      ring
    rw [h1]
    field_simp
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1)) =
        (fun N : ℕ ↦ ((1 + ε)⁻¹) ^ N * (C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1))) := by
      ext N
      have hpow : (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ (n + N + 1)) =
          (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ N * ((1 + ε)⁻¹) ^ (n + 1)) := by
        ext n
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, hgeom1.tsum_mul_left (((1 + ε)⁻¹) ^ N)]
      ring
    rw [heq]
    have hlim : Tendsto (fun N : ℕ ↦ ((1 + ε)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt
    simpa using hlim.mul_const (C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1))
  obtain ⟨N, hN⟩ := (tendsto_order.mp htail_tendsto).2 (η / 3) (by linarith) |>.exists
  have hcont_at : ∀ n ∈ Finset.range N,
      ∃ δₙ > 0, ∀ y : X, dist x y < δₙ → dist (f^[n + 1] x) (f^[n + 1] y) < η * ε / 3 := by
    intro n _
    have hcn : ContinuousAt (f^[n + 1]) x := (hf.iterate (n + 1)).continuousAt
    rw [Metric.continuousAt_iff] at hcn
    obtain ⟨δₙ, hδₙ, hboundₙ⟩ := hcn (η * ε / 3) (by positivity)
    refine ⟨δₙ, hδₙ, fun y hy ↦ ?_⟩
    rw [dist_comm] at hy ⊢
    exact hboundₙ hy
  choose δₙ hδₙ_pos hδₙ_bound using hcont_at
  let S : Finset ℝ := (Finset.range N).attach.image (fun i ↦ δₙ i.1 i.2)
  have hS_pos : ∀ r ∈ S, 0 < r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact hδₙ_pos i.1 i.2
  let δ₀ : ℝ := if hS : S.Nonempty then S.min' hS else 1
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with hS
    · simp only [Finset.lt_min'_iff]
      exact hS_pos
    · exact zero_lt_one
  refine ⟨min (η / 3) δ₀, lt_min (by linarith) hδ₀, fun y hy ↦ ?_⟩
  have hy1 : dist x y < η / 3 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : dist x y < δ₀ := lt_of_lt_of_le hy (min_le_right _ _)
  have hsum := summable_oneFunctionTerm_of_isBounded f hε hb x y
  rw [oneFunctionDist_def, ← hsum.sum_add_tsum_nat_add N]
  have hhead :
      (∑ n ∈ Finset.range N, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)) ≤
        (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hnonneg _)
    have hne : S.Nonempty := ⟨δₙ n hn, Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hδ_le : δ₀ ≤ δₙ n hn := by
      dsimp [δ₀]
      split_ifs
      exact Finset.min'_le S _
        (Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩)
    exact (hδₙ_bound n hn y (lt_of_lt_of_le hy2 hδ_le)).le
  have hhead_le : (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) ≤ η / 3 := by
    have hpartial : ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) ≤
        ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1) :=
      hgeom1.sum_le_tsum (Finset.range N) (fun n _ ↦ pow_nonneg hnonneg _)
    rw [htsum_eq] at hpartial
    calc (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1)
      _ ≤ (η * ε / 3) * ε⁻¹ := mul_le_mul_of_nonneg_left hpartial (by positivity)
      _ = η / 3 := by field_simp
  have htail :
      (∑' n : ℕ, dist (f^[n + N + 1] x) (f^[n + N + 1] y) / (1 + ε) ^ (n + N + 1)) < η / 3 := by
    have hshiftC :
        (∑' n : ℕ, C * ((1 + ε)⁻¹) ^ (n + N + 1)) =
          C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1) :=
      (hgeom1.comp_injective (add_left_injective N)).tsum_mul_left C
    have hle :
        (∑' n : ℕ, dist (f^[n + N + 1] x) (f^[n + N + 1] y) / (1 + ε) ^ (n + N + 1)) ≤
          C * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1) := by
      rw [← hshiftC]
      refine (hsum.comp_injective (add_left_injective N)).tsum_le_tsum (fun n ↦ ?_)
        ((hgeom1.comp_injective (add_left_injective N)).mul_left C)
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right (hbound _ _) (pow_nonneg hnonneg _)
    exact lt_of_le_of_lt hle hN
  linarith

private theorem oneFunctionDist_comp_le (f : X → X) {ε : ℝ} (hε : 0 < ε)
    (hb : Bornology.IsBounded (Set.univ : Set X)) (x y : X) :
    oneFunctionDist f ε (f x) (f y) ≤ (1 + ε) * oneFunctionDist f ε x y := by
  rw [oneFunctionDist_def, oneFunctionDist_def]
  have hsum_f := summable_oneFunctionTerm_of_isBounded f hε hb (f x) (f y)
  have hsum_x := summable_oneFunctionTerm_of_isBounded f hε hb x y
  have h0 : dist (f x) (f y) =
      (1 + ε) * (dist (f^[1] x) (f^[1] y) / (1 + ε) ^ 1) := by
    rw [Function.iterate_one, pow_one, mul_div_cancel₀ _ (by linarith : (1 + ε) ≠ 0)]
  have hterm : ∀ n : ℕ,
      dist (f^[n + 1] (f x)) (f^[n + 1] (f y)) / (1 + ε) ^ (n + 1) =
        (1 + ε) * (dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1)) := by
    intro n
    rw [← Function.iterate_succ_apply f (n + 1) x, ← Function.iterate_succ_apply f (n + 1) y,
      pow_succ' (1 + ε) (n + 1), ← mul_div_assoc,
      mul_div_mul_left _ _ (by linarith : (1 + ε) ≠ 0)]
  have htail :
      (∑' n : ℕ, dist (f^[n + 1] (f x)) (f^[n + 1] (f y)) / (1 + ε) ^ (n + 1)) =
        (1 + ε) *
          ∑' n : ℕ, dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1) := by
    have heq : (fun n : ℕ ↦ dist (f^[n + 1] (f x)) (f^[n + 1] (f y)) / (1 + ε) ^ (n + 1)) =
        (fun n : ℕ ↦ (1 + ε) *
          (dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1))) :=
      funext hterm
    have hshift :
        (∑' n : ℕ, (1 + ε) *
          (dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1))) =
          (1 + ε) *
            ∑' n : ℕ, dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1) :=
      (hsum_x.comp_injective (add_left_injective 1)).tsum_mul_left (1 + ε)
    rw [heq, hshift]
  have hsplit :
      (∑' n : ℕ, dist (f^[n + 1] x) (f^[n + 1] y) / (1 + ε) ^ (n + 1)) =
        dist (f^[1] x) (f^[1] y) / (1 + ε) ^ 1 +
          ∑' n : ℕ, dist (f^[n + 1 + 1] x) (f^[n + 1 + 1] y) / (1 + ε) ^ (n + 1 + 1) := by
    rw [← hsum_x.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hd : 0 ≤ dist x y := dist_nonneg
  nlinarith

end SingleMapRemetrization

section SingleMapMetrics

/-- **Theorem `\label{oft}` (bounded case)**: for a bounded metric space $(X, d)$, a continuous
self-map $f : X \to X$, and $\varepsilon > 0$, the series metric
$d_{f,\varepsilon}(x, y) = d(x, y) + \sum_{n=1}^\infty d(f^n(x), f^n(y)) / (1 + \varepsilon)^n$
defines a metric space structure on $X$. -/
@[instance_reducible]
noncomputable def oneFunctionMetric_of_isBounded (X : Type*) [MetricSpace X]
    (f : X → X) (ε : ℝ) (hb : Bornology.IsBounded (Set.univ : Set X))
    (hf : Continuous f) (hε : 0 < ε) : MetricSpace X :=
  MetricSpace.ofDistTopology (oneFunctionDist f ε)
    (oneFunctionDist_self f ε)
    (oneFunctionDist_comm f ε)
    (oneFunctionDist_triangle f hε hb)
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        refine ⟨η, hη, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        rw [dist_comm]
        exact lt_of_le_of_lt (dist_le_oneFunctionDist f hε x y) hy
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        obtain ⟨δ, hδ, hδ_bound⟩ := exists_delta_oneFunctionDist_lt f hε hb hf x hη
        refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        exact hδ_bound y hy)
    (fun {x y} h ↦ eq_of_oneFunctionDist_eq_zero f hε h)

/-- The distance of `oneFunctionMetric_of_isBounded` equals `oneFunctionDist`. -/
@[simp]
theorem dist_oneFunctionMetric_of_isBounded {X : Type*} [MetricSpace X]
    (f : X → X) (ε : ℝ) (hb : Bornology.IsBounded (Set.univ : Set X))
    (hf : Continuous f) (hε : 0 < ε) (x y : X) :
    @dist X (oneFunctionMetric_of_isBounded X f ε hb hf hε).toDist x y =
      oneFunctionDist f ε x y := by
  unfold oneFunctionMetric_of_isBounded
  rfl

/-- `oneFunctionMetric_of_isBounded` is topologically equivalent to the ambient metric. -/
theorem areTopEquivMetrics_oneFunctionMetric_of_isBounded {X : Type*} [m : MetricSpace X]
    (f : X → X) (ε : ℝ) (hb : Bornology.IsBounded (Set.univ : Set X))
    (hf : Continuous f) (hε : 0 < ε) :
    AreTopEquivMetrics (oneFunctionMetric_of_isBounded X f ε hb hf hε) m := by
  rw [areTopEquivMetrics_def]
  unfold oneFunctionMetric_of_isBounded
  rfl

/-- With respect to `oneFunctionMetric_of_isBounded`, `f` has Lipschitz constant `≤ 1 + ε`. -/
theorem lipConst_oneFunctionMetric_of_isBounded_le {X : Type*} [MetricSpace X]
    (f : X → X) (ε : ℝ) (hb : Bornology.IsBounded (Set.univ : Set X))
    (hf : Continuous f) (hε : 0 < ε) :
    @lipConst X (oneFunctionMetric_of_isBounded X f ε hb hf hε) f ≤ ENNReal.ofReal (1 + ε) := by
  rw [@lipConst_le_ofReal_iff X (oneFunctionMetric_of_isBounded X f ε hb hf hε) f (1 + ε)
    (by linarith)]
  intro x y
  simpa only [dist_oneFunctionMetric_of_isBounded] using
    oneFunctionDist_comp_le f hε hb x y

private theorem equicontinuous_familyPow_singleton {X : Type*} [MetricSpace X]
    (f : X → X) (hf : Continuous f) (n : ℕ) :
    (familyPow ({f} : Set (X → X)) (n + 1)).Equicontinuous := by
  have hifs : IsIFS ({f} : Set (X → X)) := by
    rw [isIFS_iff]
    exact ⟨finite_singleton f, forall_eq.mpr hf⟩
  exact equicontinuous_familyPow_of_isIFS hifs (n + 1)

/-- **Theorem `\label{oft}` (general metric spaces via bounded substitution)**: for any metric
space $(X, d)$, any continuous self-map $f : X \to X$, and $\varepsilon > 0$, the bounded series
metric $\tilde{d}_{f,\varepsilon}(x, y) = \tilde{d}(x, y) +
\sum_{n=1}^\infty \tilde{d}(f^n(x), f^n(y)) / (1 + \varepsilon)^n$ defines a metric space
structure on $X$. -/
@[instance_reducible]
noncomputable def oneFunctionBoundedMetric (X : Type*) [MetricSpace X]
    (f : X → X) (ε : ℝ) (hf : Continuous f) (hε : 0 < ε) : MetricSpace X :=
  MetricSpace.ofDistTopology (oneFunctionBoundedDist f ε)
    (fun x ↦ by simp [oneFunctionBoundedDist_eq_remetrizeDist])
    (fun x y ↦ by simp only [oneFunctionBoundedDist_eq_remetrizeDist, remetrizeDist_comm])
    (fun x y z ↦ by
      simp only [oneFunctionBoundedDist_eq_remetrizeDist]
      exact remetrizeDist_triangle {f} hε x y z)
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        let r : ℝ := min (1 / 2) (η / (η + 1))
        have hr : 0 < r := lt_min (by norm_num) (div_pos hη (by linarith))
        refine ⟨r, hr, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        rw [oneFunctionBoundedDist_eq_remetrizeDist] at hy
        have hy_bnd : boundedDist x y < r :=
          lt_of_le_of_lt (boundedDist_le_remetrizeDist {f} hε x y) hy
        have hy1 : boundedDist x y < 1 / 2 := lt_of_lt_of_le hy_bnd (min_le_left _ _)
        have hy2 : boundedDist x y < η / (η + 1) := lt_of_lt_of_le hy_bnd (min_le_right _ _)
        rw [boundedDist_def, div_lt_div_iff₀ (by linarith [dist_nonneg (x := x) (y := y)])
          (by linarith)] at hy2
        rw [dist_comm]
        nlinarith
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        obtain ⟨δ, hδ, hδ_bound⟩ :=
          exists_delta_remetrizeDist_lt {f} hε (equicontinuous_familyPow_singleton f hf) x hη
        refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        rw [oneFunctionBoundedDist_eq_remetrizeDist]
        exact hδ_bound y hy)
    (fun {x y} h ↦ by
      rw [oneFunctionBoundedDist_eq_remetrizeDist] at h
      exact eq_of_remetrizeDist_eq_zero {f} hε h)

/-- The distance of `oneFunctionBoundedMetric` equals `oneFunctionBoundedDist`. -/
@[simp]
theorem dist_oneFunctionBoundedMetric {X : Type*} [MetricSpace X]
    (f : X → X) (ε : ℝ) (hf : Continuous f) (hε : 0 < ε) (x y : X) :
    @dist X (oneFunctionBoundedMetric X f ε hf hε).toDist x y =
      oneFunctionBoundedDist f ε x y := by
  unfold oneFunctionBoundedMetric
  rfl

/-- `oneFunctionBoundedMetric` is topologically equivalent to the ambient metric. -/
theorem areTopEquivMetrics_oneFunctionBoundedMetric {X : Type*} [m : MetricSpace X]
    (f : X → X) (ε : ℝ) (hf : Continuous f) (hε : 0 < ε) :
    AreTopEquivMetrics (oneFunctionBoundedMetric X f ε hf hε) m := by
  rw [areTopEquivMetrics_def]
  unfold oneFunctionBoundedMetric
  rfl

/-- With respect to `oneFunctionBoundedMetric`, `f` has Lipschitz constant `≤ 1 + ε`. -/
theorem lipConst_oneFunctionBoundedMetric_le {X : Type*} [MetricSpace X]
    (f : X → X) (ε : ℝ) (hf : Continuous f) (hε : 0 < ε) :
    @lipConst X (oneFunctionBoundedMetric X f ε hf hε) f ≤ ENNReal.ofReal (1 + ε) := by
  rw [@lipConst_le_ofReal_iff X (oneFunctionBoundedMetric X f ε hf hε) f (1 + ε) (by linarith)]
  intro x y
  simp only [dist_oneFunctionBoundedMetric, oneFunctionBoundedDist_eq_remetrizeDist]
  exact remetrizeDist_comp_le hε (mem_singleton f) x y

private theorem iterate_three_mul_zero (n : ℕ) : (fun x : ℝ ↦ 3 * x)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, mul_zero]

private theorem iterate_three_mul_one (n : ℕ) : (fun x : ℝ ↦ 3 * x)^[n] 1 = (3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']

/-- On the unbounded metric space $\mathbb{R}$, the literal series in Theorem `\label{oft}`
diverges for $f(x) = 3x$ and $\varepsilon = 1$ at $(x, y) = (1, 0)$, illustrating why the bounded
metric substitution $d \mapsto d / (d + 1)$ is needed when $X$ is unbounded. -/
theorem oft_unbounded_counterexample :
    ¬ Summable (fun n : ℕ ↦
      dist ((fun x : ℝ ↦ 3 * x)^[n + 1] 1) ((fun x : ℝ ↦ 3 * x)^[n + 1] 0) /
        (1 + 1) ^ (n + 1)) := by
  have heq : (fun n : ℕ ↦
      dist ((fun x : ℝ ↦ 3 * x)^[n + 1] 1) ((fun x : ℝ ↦ 3 * x)^[n + 1] 0) /
        (1 + 1) ^ (n + 1)) =
      fun n : ℕ ↦ ((3 / 2 : ℝ)) ^ (n + 1) := by
    ext n
    rw [iterate_three_mul_one, iterate_three_mul_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg (by norm_num) _)]
    norm_num [div_pow]
  rw [heq]
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 1 zero_lt_one |>.exists
  have hge : (1 : ℝ) ≤ ((3 / 2 : ℝ)) ^ (N + 1) :=
    one_le_pow₀ (by norm_num)
  linarith

end SingleMapMetrics

section ApplicationsAndRemarks

/-- **Cited Theorem 23 of Leśniak–Snigireva–Strobin–Vince** (`arXiv:2405.16977`, Section 1):
for a strictly increasing homeomorphism $f : [0, 1] \to [0, 1]$ with $f(0) = 0$, $f(x) > x$ on
$(0, a]$, and $f \in C^1([f^{-1}(a), 1])$, there exists a topologically equivalent metric on
$[0, 1]$ under which $f$ is Lipschitz (`lipConst f < ⊤`). -/
theorem lesniak_strobin_vince_theorem_23
    (f : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (_hmono : StrictMono f)
    (_hf0 : f ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (_hgt : ∀ x : Set.Icc (0 : ℝ) 1, 0 < (x : ℝ) ∧ (x : ℝ) ≤ a → (x : ℝ) < (f x : ℝ))
    (_hc1 : ContDiffOn ℝ 1
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then (f ⟨x, hx⟩ : ℝ) else 0)
      (Set.Icc ((f.symm ⟨a, le_of_lt ha.1, le_of_lt ha.2⟩ : ℝ)) 1)) :
    ∃ ρ : MetricSpace (Set.Icc (0 : ℝ) 1),
      AreTopEquivMetrics ρ Subtype.metricSpace ∧ @lipConst _ ρ f < ⊤ := by
  refine ⟨oneFunctionBoundedMetric (Set.Icc (0 : ℝ) 1) f 1 f.continuous zero_lt_one,
    areTopEquivMetrics_oneFunctionBoundedMetric f 1 f.continuous zero_lt_one, ?_⟩
  exact lt_of_le_of_lt
    (lipConst_oneFunctionBoundedMetric_le f 1 f.continuous zero_lt_one)
    ENNReal.ofReal_lt_top

/-- **Remark 1.3 (general Banach fixed-point obstruction)**: on a nonempty space $X$, if
$f : X \to X$ has no fixed points, then there is no metric $\rho$ on $X$ making $(X, \rho)$
complete and $f$ a contraction ($L_\rho(f) < 1$). -/
theorem not_exists_complete_contraction_of_no_fixedPoint {X : Type*} [Nonempty X]
    (f : X → X) (hnofix : ∀ x : X, f x ≠ x) :
    ¬ ∃ ρ : MetricSpace X,
      @CompleteSpace X ρ.toUniformSpace ∧ @lipConst X ρ f < 1 := by
  rintro ⟨ρ, hcomp, hlip⟩
  have hne_top : @lipConst X ρ f ≠ ⊤ := ne_top_of_lt hlip
  let r : ℝ≥0 := (@lipConst X ρ f).toNNReal
  have hr_coe : (r : ℝ≥0∞) = @lipConst X ρ f := ENNReal.coe_toNNReal hne_top
  have hr_lt : r < 1 := by
    rw [← ENNReal.coe_lt_coe, hr_coe]
    exact hlip
  have hlipWith :
      @LipschitzWith X X ρ.toPseudoEMetricSpace ρ.toPseudoEMetricSpace r f :=
    (@lipConst_le_coe_iff X ρ f r).mp (le_of_eq hr_coe.symm)
  have hcw : @ContractingWith X ρ.toEMetricSpace r f := ⟨hr_lt, hlipWith⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨x, hfix, _⟩ :=
    @ContractingWith.exists_fixedPoint X ρ.toEMetricSpace r f hcomp hcw x₀
      (@edist_ne_top X ρ.toPseudoMetricSpace x₀ (f x₀))
  exact hnofix x hfix

/-- **Remark 1.3 (explicit compact example)**: the half-turn translation $x \mapsto x + 1/2$ on
the circle $\mathbb{R}/\mathbb{Z}$ admits no topologically equivalent metric under which it is a
contraction. -/
theorem not_exists_contraction_addCircle_half :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ¬ ∃ ρ : MetricSpace (AddCircle (1 : ℝ)),
      AreTopEquivMetrics ρ (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace ∧
      @lipConst _ ρ (fun x : AddCircle (1 : ℝ) ↦ x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) < 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro _ ⟨ρ, hequiv, hlip⟩
  have hnofix : ∀ x : AddCircle (1 : ℝ),
      x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ x := by
    intro x hfix
    have hzero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa using congrArg (fun z ↦ z - x) hfix
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)] at hzero
    rcases hzero with ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    rcases le_or_gt n 0 with hle | hgt
    · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      linarith
  generalize hm₀ : (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace = m₀ at hequiv
  have htop_eq : ρ.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace :=
    (areTopEquivMetrics_def ρ m₀).mp hequiv
  have hcompact : @CompactSpace (AddCircle (1 : ℝ)) ρ.toUniformSpace.toTopologicalSpace := by
    rw [htop_eq, ← hm₀]
    have hcont_mk : @Continuous ℝ (AddCircle (1 : ℝ)) inferInstance
        (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace.toUniformSpace.toTopologicalSpace
        (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) := by
      rw [@Metric.continuous_iff ℝ (AddCircle (1 : ℝ)) inferInstance
        (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace.toPseudoMetricSpace]
      intro x ε hε
      refine ⟨min (1 / 4) ε, lt_min (by norm_num) hε, fun y hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy
      have hround : round ((1 : ℝ)⁻¹ * (y - x)) = 0 := by
        rw [inv_one, one_mul, round_eq_zero_iff]
        constructor <;> linarith [min_le_left (1 / 4) ε]
      calc dist (y : AddCircle (1 : ℝ)) (x : AddCircle (1 : ℝ))
        _ = ‖(y : AddCircle (1 : ℝ)) - (x : AddCircle (1 : ℝ))‖ :=
            @dist_eq_norm (AddCircle (1 : ℝ))
              (AddCircle.instNormedAddCommGroupReal 1).toSeminormedAddCommGroup _ _
        _ = ‖((y - x : ℝ) : AddCircle (1 : ℝ))‖ := by rw [QuotientAddGroup.mk_sub]
        _ = |(y - x) - round ((1 : ℝ)⁻¹ * (y - x)) * 1| := AddCircle.norm_eq (1 : ℝ)
        _ = |y - x| := by rw [hround, Int.cast_zero, zero_mul, sub_zero]
        _ < ε := abs_lt.mpr ⟨by linarith [min_le_right (1 / 4) ε],
            by linarith [min_le_right (1 / 4) ε]⟩
    refine @CompactSpace.mk (AddCircle (1 : ℝ))
      (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace.toUniformSpace.toTopologicalSpace ?_
    rw [← AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
    exact @IsCompact.image ℝ (AddCircle (1 : ℝ)) inferInstance
      (AddCircle.instNormedAddCommGroupReal 1).toMetricSpace.toUniformSpace.toTopologicalSpace
      (Set.Icc (0 : ℝ) (0 + 1)) (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) isCompact_Icc hcont_mk
  have hcomp : @CompleteSpace (AddCircle (1 : ℝ)) ρ.toUniformSpace := by
    let _ : UniformSpace (AddCircle (1 : ℝ)) := ρ.toUniformSpace
    exact completeSpace_iff_isComplete_univ.mpr
      (@isCompact_univ (AddCircle (1 : ℝ)) ρ.toUniformSpace.toTopologicalSpace hcompact).isComplete
  exact not_exists_complete_contraction_of_no_fixedPoint
    (fun x : AddCircle (1 : ℝ) ↦ x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) hnofix ⟨ρ, hcomp, hlip⟩

/-- **Theorem 4.2 (answering Question 2 of Leśniak–Snigireva–Strobin–Vince)**: for any metric
space $(X, d)$, any iterated function system $\mathcal{F}$ on $X$, and any $\varepsilon > 0$,
there exists a topologically equivalent metric $\rho$ on $X$ such that every $f \in \mathcal{F}$
has $L_\rho(f) \le 1 + \varepsilon$. -/
theorem exists_topEquivMetric_of_isIFS {X : Type*} [m : MetricSpace X]
    (ℱ : Set (X → X)) (hℱ : IsIFS ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : MetricSpace X,
      AreTopEquivMetrics ρ m ∧
      ∀ f ∈ ℱ, @lipConst X ρ f ≤ ENNReal.ofReal (1 + ε) :=
  exists_topEquivMetric_lipConst_le m ℱ (fun n ↦ equicontinuous_familyPow_of_isIFS hℱ n) hε

/-- **Corollary 4.3**: for any compact metric space $(X, d)$, any pointwise equicontinuous
family $\mathcal{F} \subset C(X, X)$, and any $\varepsilon > 0$, there exists a topologically
equivalent metric $\rho$ on $X$ such that every $f \in \mathcal{F}$ has
$L_\rho(f) \le 1 + \varepsilon$. -/
theorem exists_topEquivMetric_of_compact_equicontinuous {X : Type*} [m : MetricSpace X]
    [CompactSpace X] (ℱ : Set (X → X)) (hℱ : ℱ.Equicontinuous)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : MetricSpace X,
      AreTopEquivMetrics ρ m ∧
      ∀ f ∈ ℱ, @lipConst X ρ f ≤ ENNReal.ofReal (1 + ε) :=
  exists_topEquivMetric_lipConst_le m ℱ
    (fun n ↦ (uniformEquicontinuous_familyPow_of_compactSpace hℱ n).equicontinuous) hε

/-- **Remark 4.4**: if $(X, d)$ is complete, then the remetrization metric
$\rho_{\mathcal{F},\varepsilon}$ constructed in Theorem `\label{pct}` is also complete. -/
theorem completeSpace_remetrizeMetric {X : Type*} [m : MetricSpace X] (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous)
    (hcomp : CompleteSpace X) :
    @CompleteSpace X (remetrizeMetric X ℱ ε hε hℱ).toUniformSpace := by
  let m' : MetricSpace X := remetrizeMetric X ℱ ε hε hℱ
  refine @Metric.complete_of_cauchySeq_tendsto X m'.toPseudoMetricSpace fun u hu ↦ ?_
  have hu_m : @CauchySeq X ℕ m.toUniformSpace inferInstance u := by
    rw [@Metric.cauchySeq_iff X ℕ m.toPseudoMetricSpace inferInstance inferInstance]
    intro δ hδ
    let r : ℝ := min (1 / 2) (δ / (δ + 1))
    have hr : 0 < r := lt_min (by norm_num) (div_pos hδ (by linarith))
    obtain ⟨N, hN⟩ :=
      (@Metric.cauchySeq_iff X ℕ m'.toPseudoMetricSpace inferInstance inferInstance u).mp hu r hr
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hdist' : @dist X m'.toDist (u i) (u j) < r := hN i hi j hj
    rw [@dist_remetrizeMetric X m ℱ ε hε hℱ] at hdist'
    have hbnd : @boundedDist X m (u i) (u j) < r :=
      lt_of_le_of_lt (@boundedDist_le_remetrizeDist X m ℱ ε hε (u i) (u j)) hdist'
    have hbnd1 : @boundedDist X m (u i) (u j) < 1 / 2 := lt_of_lt_of_le hbnd (min_le_left _ _)
    have hbnd2 : @boundedDist X m (u i) (u j) < δ / (δ + 1) :=
      lt_of_lt_of_le hbnd (min_le_right _ _)
    have hd_nonneg : 0 ≤ @dist X m.toDist (u i) (u j) :=
      @dist_nonneg X m.toPseudoMetricSpace (u i) (u j)
    rw [@boundedDist_def X m, div_lt_div_iff₀ (by linarith) (by linarith)] at hbnd2
    ring_nf at hbnd2
    linarith
  obtain ⟨x, hx⟩ := @cauchySeq_tendsto_of_complete X ℕ m.toUniformSpace inferInstance hcomp u hu_m
  refine ⟨x, ?_⟩
  have htop_eq : m'.toUniformSpace.toTopologicalSpace = m.toUniformSpace.toTopologicalSpace :=
    (areTopEquivMetrics_def m' m).mp (areTopEquivMetrics_remetrizeMetric m ℱ ε hε hℱ)
  rw [htop_eq]
  exact hx

end ApplicationsAndRemarks

end Papers.arxiv_2405_16977

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Popławski, "All iterated function
   systems are Lipschitz up to an equivalent metric", arXiv:2405.16977v1,
   https://arxiv.org/abs/2405.16977. Original paper copyright (c) 2024 Michał Popławski, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2405_16977.Equicontinuity

/-!
# Main Remetrization Construction and Theorem

This module formalizes Section 3 of Michał Popławski's preprint
*All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`).
Given a metric space $(X, d)$, a family $\mathcal{F}$ of continuous self-maps whose iterates
$\mathcal{F}^n$ are pointwise equicontinuous, and $\varepsilon > 0$, we construct the metric
$$
  \rho_{\mathcal{F},\varepsilon}(x, y)
    = \tilde{d}(x, y)
      + \sum_{n=1}^{\infty} \frac{\sup \{ \tilde{d}(f(x), f(y)) \mid f \in \mathcal{F}^n \}}
                                   {(1 + \varepsilon)^n},
$$
where $\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$, prove that $\rho_{\mathcal{F},\varepsilon}$ is
a metric topologically equivalent to $d$, and prove that every $g \in \mathcal{F}$ is
$(1 + \varepsilon)$-Lipschitz with respect to $\rho_{\mathcal{F},\varepsilon}$.

## Main declarations

* `Papers.arxiv_2405_16977.iterSupDist`: the supremum bounded distance
  $\sup \{ \tilde{d}(f(x), f(y)) \mid f \in \mathcal{F}^n \}$.
* `Papers.arxiv_2405_16977.remetrizeTerm`, `Papers.arxiv_2405_16977.remetrizeDist`: the
  $n$-th series term and the remetrization distance $\rho_{\mathcal{F},\varepsilon}(x, y)$.
* `Papers.arxiv_2405_16977.remetrizeMetric`: the `MetricSpace X` structure induced by
  $\rho_{\mathcal{F},\varepsilon}$ when each $\mathcal{F}^{n+1}$ is pointwise equicontinuous.
* `Papers.arxiv_2405_16977.areTopEquivMetrics_remetrizeMetric`: topological equivalence of
  `remetrizeMetric` with the ambient metric.
* `Papers.arxiv_2405_16977.lipConst_remetrizeMetric_le`: each $g \in \mathcal{F}$ satisfies
  $L_{\rho_{\mathcal{F},\varepsilon}}(g) \le 1 + \varepsilon$.
* `Papers.arxiv_2405_16977.exists_topEquivMetric_lipConst_le`: Theorem 3.1 of
  Popławski (`arXiv:2405.16977`).

## Source correspondence

* Section 3, Theorem 3.1 (`main.tex`, lines 200–236):
  `remetrizeDist`, `remetrizeMetric`, `areTopEquivMetrics_remetrizeMetric`,
  `lipConst_remetrizeMetric_le`, and `exists_topEquivMetric_lipConst_le`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_16977

section RemetrizationConstruction

variable {X : Type*} [MetricSpace X]

/-- The supremum bounded distance $\sup \{ \tilde{d}(f(x), f(y)) \mid f \in \mathcal{F}^n \}$. -/
noncomputable def iterSupDist (ℱ : Set (X → X)) (n : ℕ) (x y : X) : ℝ :=
  sSup (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y)))

/-- Unfolding lemma for `iterSupDist`. -/
theorem iterSupDist_def (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    iterSupDist ℱ n x y =
      sSup (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y))) := by
  unfold iterSupDist
  rfl

private theorem bddAbove_iterSupRange (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    BddAbove (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y))) :=
  ⟨1, fun _ ⟨f, hf⟩ ↦ hf ▸ boundedDist_le_one (f.1 x) (f.1 y)⟩

private theorem iterSupDist_eq_zero_of_not_nonempty (ℱ : Set (X → X)) (n : ℕ) (x y : X)
    (hne : ¬(familyPow ℱ n).Nonempty) :
    iterSupDist ℱ n x y = 0 := by
  rw [iterSupDist_def]
  have hemp : Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y)) = ∅ := by
    ext r
    simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
    rintro f -
    exact hne ⟨f.1, f.2⟩
  rw [hemp, Real.sSup_empty]

/-- Upper bound `boundedDist (f x) (f y) ≤ iterSupDist ℱ n x y` for any `f ∈ familyPow ℱ n`. -/
theorem boundedDist_le_iterSupDist {ℱ : Set (X → X)} {n : ℕ} {f : X → X}
    (hf : f ∈ familyPow ℱ n) (x y : X) :
    boundedDist (f x) (f y) ≤ iterSupDist ℱ n x y := by
  rw [iterSupDist_def]
  exact le_csSup (bddAbove_iterSupRange ℱ n x y) ⟨⟨f, hf⟩, rfl⟩

/-- Nonnegativity of `iterSupDist`. -/
theorem iterSupDist_nonneg (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    0 ≤ iterSupDist ℱ n x y := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rcases hne with ⟨f, hf⟩
    exact (boundedDist_nonneg (f x) (f y)).trans (boundedDist_le_iterSupDist hf x y)
  · rw [iterSupDist_eq_zero_of_not_nonempty ℱ n x y hne]

/-- Upper bound `iterSupDist ℱ n x y ≤ 1`. -/
theorem iterSupDist_le_one (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    iterSupDist ℱ n x y ≤ 1 := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rw [iterSupDist_def]
    have hne' : (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y))).Nonempty := by
      rcases hne with ⟨f, hf⟩
      exact ⟨boundedDist (f x) (f y), ⟨f, hf⟩, rfl⟩
    refine csSup_le hne' ?_
    rintro _ ⟨f, rfl⟩
    exact boundedDist_le_one (f.1 x) (f.1 y)
  · rw [iterSupDist_eq_zero_of_not_nonempty ℱ n x y hne]
    exact zero_le_one

/-- `iterSupDist ℱ n x x = 0`. -/
@[simp]
theorem iterSupDist_self (ℱ : Set (X → X)) (n : ℕ) (x : X) :
    iterSupDist ℱ n x x = 0 := by
  apply le_antisymm
  · by_cases hne : (familyPow ℱ n).Nonempty
    · rw [iterSupDist_def]
      have hne' : (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 x))).Nonempty := by
        rcases hne with ⟨f, hf⟩
        exact ⟨boundedDist (f x) (f x), ⟨f, hf⟩, rfl⟩
      refine csSup_le hne' ?_
      rintro _ ⟨f, rfl⟩
      simp
    · rw [iterSupDist_eq_zero_of_not_nonempty ℱ n x x hne]
  · exact iterSupDist_nonneg ℱ n x x

/-- Symmetry of `iterSupDist`. -/
theorem iterSupDist_comm (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    iterSupDist ℱ n x y = iterSupDist ℱ n y x := by
  have hrange :
      Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 y)) =
      Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 y) (f.1 x)) := by
    ext r
    simp [boundedDist_comm]
  rw [iterSupDist_def, iterSupDist_def, hrange]

/-- Triangle inequality for `iterSupDist`. -/
theorem iterSupDist_triangle (ℱ : Set (X → X)) (n : ℕ) (x y z : X) :
    iterSupDist ℱ n x z ≤ iterSupDist ℱ n x y + iterSupDist ℱ n y z := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rw [iterSupDist_def]
    have hne' : (Set.range (fun f : familyPow ℱ n ↦ boundedDist (f.1 x) (f.1 z))).Nonempty := by
      rcases hne with ⟨f, hf⟩
      exact ⟨boundedDist (f x) (f z), ⟨f, hf⟩, rfl⟩
    refine csSup_le hne' ?_
    rintro _ ⟨f, rfl⟩
    calc boundedDist (f.1 x) (f.1 z)
      _ ≤ boundedDist (f.1 x) (f.1 y) + boundedDist (f.1 y) (f.1 z) :=
          boundedDist_triangle _ _ _
      _ ≤ iterSupDist ℱ n x y + iterSupDist ℱ n y z :=
          add_le_add (boundedDist_le_iterSupDist f.2 x y) (boundedDist_le_iterSupDist f.2 y z)
  · rw [iterSupDist_eq_zero_of_not_nonempty ℱ n x z hne]
    exact add_nonneg (iterSupDist_nonneg ℱ n x y) (iterSupDist_nonneg ℱ n y z)

/-- The $n$-th series term
$\sup \{ \tilde{d}(f(x), f(y)) \mid f \in \mathcal{F}^{n+1} \} / (1 + \varepsilon)^{n+1}$. -/
noncomputable def remetrizeTerm (ℱ : Set (X → X)) (ε : ℝ) (n : ℕ) (x y : X) : ℝ :=
  iterSupDist ℱ (n + 1) x y / (1 + ε) ^ (n + 1)

/-- Unfolding lemma for `remetrizeTerm`. -/
theorem remetrizeTerm_def (ℱ : Set (X → X)) (ε : ℝ) (n : ℕ) (x y : X) :
    remetrizeTerm ℱ ε n x y = iterSupDist ℱ (n + 1) x y / (1 + ε) ^ (n + 1) := by
  unfold remetrizeTerm
  rfl

/-- Nonnegativity of `remetrizeTerm` for `0 < ε`. -/
theorem remetrizeTerm_nonneg (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x y : X) :
    0 ≤ remetrizeTerm ℱ ε n x y := by
  rw [remetrizeTerm_def]
  exact div_nonneg (iterSupDist_nonneg ℱ (n + 1) x y) (pow_nonneg (by linarith) _)

/-- Geometric domination `remetrizeTerm ℱ ε n x y ≤ ((1 + ε)⁻¹) ^ (n + 1)` for `0 < ε`. -/
theorem remetrizeTerm_le_inv_pow (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x y : X) :
    remetrizeTerm ℱ ε n x y ≤ ((1 + ε)⁻¹) ^ (n + 1) := by
  rw [remetrizeTerm_def, div_eq_mul_inv, ← inv_pow]
  exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    (iterSupDist_le_one ℱ (n + 1) x y)

/-- Summability of the geometric tail `n ↦ ((1 + ε)⁻¹) ^ (n + 1)` for `0 < ε`. -/
theorem summable_inv_one_add_pow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ (n + 1)) := by
  have hlt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hnonneg : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hnonneg hlt
  simpa only [pow_succ'] using hgeom.mul_left ((1 + ε)⁻¹)

/-- Exact value `∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1) = ε⁻¹` for `0 < ε`. -/
theorem tsum_inv_one_add_pow {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1)) = ε⁻¹ := by
  have hlt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hnonneg : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hnonneg hlt
  have htsum : (∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1)) =
      (1 + ε)⁻¹ * ∑' n : ℕ, ((1 + ε)⁻¹) ^ n := by
    simp only [pow_succ']
    exact hgeom.tsum_mul_left ((1 + ε)⁻¹)
  rw [htsum, tsum_geometric_of_lt_one hnonneg hlt]
  have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- Summability of `n ↦ remetrizeTerm ℱ ε n x y` for `0 < ε`. -/
theorem summable_remetrizeTerm (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) (x y : X) :
    Summable (fun n : ℕ ↦ remetrizeTerm ℱ ε n x y) :=
  Summable.of_nonneg_of_le
    (fun n ↦ remetrizeTerm_nonneg ℱ hε n x y)
    (fun n ↦ remetrizeTerm_le_inv_pow ℱ hε n x y)
    (summable_inv_one_add_pow hε)

/-- The remetrization distance
$\rho_{\mathcal{F},\varepsilon}(x, y) = \tilde{d}(x, y) +
  \sum_{n=1}^{\infty} \sup_{f \in \mathcal{F}^n} \tilde{d}(f(x), f(y)) / (1 + \varepsilon)^n$. -/
noncomputable def remetrizeDist (ℱ : Set (X → X)) (ε : ℝ) (x y : X) : ℝ :=
  boundedDist x y + ∑' n : ℕ, remetrizeTerm ℱ ε n x y

/-- Unfolding lemma for `remetrizeDist`. -/
theorem remetrizeDist_def (ℱ : Set (X → X)) (ε : ℝ) (x y : X) :
    remetrizeDist ℱ ε x y = boundedDist x y + ∑' n : ℕ, remetrizeTerm ℱ ε n x y := by
  unfold remetrizeDist
  rfl

/-- Lower bound `boundedDist x y ≤ remetrizeDist ℱ ε x y` for `0 < ε`. -/
theorem boundedDist_le_remetrizeDist (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) (x y : X) :
    boundedDist x y ≤ remetrizeDist ℱ ε x y := by
  rw [remetrizeDist_def]
  have hnonneg : 0 ≤ ∑' n : ℕ, remetrizeTerm ℱ ε n x y :=
    tsum_nonneg (fun n ↦ remetrizeTerm_nonneg ℱ hε n x y)
  linarith

/-- `remetrizeDist ℱ ε x x = 0`. -/
@[simp]
theorem remetrizeDist_self (ℱ : Set (X → X)) (ε : ℝ) (x : X) :
    remetrizeDist ℱ ε x x = 0 := by
  simp [remetrizeDist_def, remetrizeTerm_def]

/-- Symmetry of `remetrizeDist`. -/
theorem remetrizeDist_comm (ℱ : Set (X → X)) (ε : ℝ) (x y : X) :
    remetrizeDist ℱ ε x y = remetrizeDist ℱ ε y x := by
  simp only [remetrizeDist_def, remetrizeTerm_def, boundedDist_comm, iterSupDist_comm]

/-- Triangle inequality for `remetrizeDist` when `0 < ε`. -/
theorem remetrizeDist_triangle (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) (x y z : X) :
    remetrizeDist ℱ ε x z ≤ remetrizeDist ℱ ε x y + remetrizeDist ℱ ε y z := by
  rw [remetrizeDist_def, remetrizeDist_def, remetrizeDist_def]
  have hsum1 := summable_remetrizeTerm ℱ hε x y
  have hsum2 := summable_remetrizeTerm ℱ hε y z
  have hsum3 := summable_remetrizeTerm ℱ hε x z
  have hterm : ∀ n : ℕ, remetrizeTerm ℱ ε n x z ≤
      remetrizeTerm ℱ ε n x y + remetrizeTerm ℱ ε n y z := by
    intro n
    simp only [remetrizeTerm_def]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (iterSupDist_triangle ℱ (n + 1) x y z)
      (pow_nonneg (by linarith) _)
  have htsum : (∑' n : ℕ, remetrizeTerm ℱ ε n x z) ≤
      (∑' n : ℕ, remetrizeTerm ℱ ε n x y) + (∑' n : ℕ, remetrizeTerm ℱ ε n y z) := by
    rw [← hsum1.tsum_add hsum2]
    exact hsum3.tsum_le_tsum hterm (hsum1.add hsum2)
  linarith [boundedDist_triangle x y z]

/-- `remetrizeDist ℱ ε x y = 0` implies `x = y` when `0 < ε`. -/
theorem eq_of_remetrizeDist_eq_zero (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε) {x y : X}
    (h : remetrizeDist ℱ ε x y = 0) : x = y := by
  have hle : boundedDist x y ≤ 0 := h ▸ boundedDist_le_remetrizeDist ℱ hε x y
  exact eq_of_boundedDist_eq_zero (le_antisymm hle (boundedDist_nonneg x y))

/-- Key continuity estimate for `remetrizeDist`: given `x : X`, `ε > 0`, and `η > 0`, there
exists `δ > 0` such that `dist x y < δ` implies `remetrizeDist ℱ ε x y < η`. -/
theorem exists_delta_remetrizeDist_lt (ℱ : Set (X → X)) {ε : ℝ} (hε : 0 < ε)
    (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous) (x : X) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : X, dist x y < δ → remetrizeDist ℱ ε x y < η := by
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1)) =
        (fun N : ℕ ↦ ((1 + ε)⁻¹) ^ N * ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1)) := by
      ext N
      have hpow : (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ (n + N + 1)) =
          (fun n : ℕ ↦ ((1 + ε)⁻¹) ^ N * ((1 + ε)⁻¹) ^ (n + 1)) := by
        ext n
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      exact (summable_inv_one_add_pow hε).tsum_mul_left (((1 + ε)⁻¹) ^ N)
    rw [heq]
    have hlim : Tendsto (fun N : ℕ ↦ ((1 + ε)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ (by linarith))
    simpa using hlim.mul_const (∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1))
  obtain ⟨N, hN⟩ := (tendsto_order.mp htail_tendsto).2 (η / 3) (by linarith) |>.exists
  have hunion : (⋃ n ∈ Finset.Icc 1 N, familyPow ℱ n).Equicontinuous := by
    refine equicontinuous_biUnion_Icc (fun n ↦ ?_) N
    cases n with
    | zero =>
      rw [familyPow_zero]
      exact equicontinuous_of_finite (finite_singleton id) (by simp [continuous_id])
    | succ m => exact hℱ m
  have hunion_at := hunion x
  rw [Metric.equicontinuousAt_iff] at hunion_at
  obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ := hunion_at (η * ε / 3) (by positivity)
  refine ⟨min (η / 3) δ₀, lt_min (by linarith) hδ₀, fun y hy ↦ ?_⟩
  have hy1 : dist x y < η / 3 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : dist x y < δ₀ := lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_comm] at hy2
  have hsum := summable_remetrizeTerm ℱ hε x y
  rw [remetrizeDist_def, ← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ n ∈ Finset.range N, remetrizeTerm ℱ ε n x y ≤
      (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [remetrizeTerm_def, div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    by_cases hne : (familyPow ℱ (n + 1)).Nonempty
    · rw [iterSupDist_def]
      have hne' :
          (Set.range (fun f : familyPow ℱ (n + 1) ↦ boundedDist (f.1 x) (f.1 y))).Nonempty := by
        rcases hne with ⟨f, hf⟩
        exact ⟨boundedDist (f x) (f y), ⟨f, hf⟩, rfl⟩
      refine csSup_le hne' ?_
      rintro _ ⟨f, rfl⟩
      have hmem : f.1 ∈ ⋃ m ∈ Finset.Icc 1 N, familyPow ℱ m :=
        mem_iUnion₂.mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, f.2⟩
      have hdist_lt : dist (f.1 x) (f.1 y) < η * ε / 3 := hδ₀_bound y hy2 ⟨f.1, hmem⟩
      exact (boundedDist_le_dist _ _).trans hdist_lt.le
    · rw [iterSupDist_eq_zero_of_not_nonempty ℱ (n + 1) x y hne]
      positivity
  have hhead_lt : (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) ≤ η / 3 := by
    have hpartial : ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1) ≤
        ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + 1) :=
      (summable_inv_one_add_pow hε).sum_le_tsum (Finset.range N)
        (fun n _ ↦ pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    rw [tsum_inv_one_add_pow hε] at hpartial
    calc (η * ε / 3) * ∑ n ∈ Finset.range N, ((1 + ε)⁻¹) ^ (n + 1)
      _ ≤ (η * ε / 3) * ε⁻¹ := mul_le_mul_of_nonneg_left hpartial (by positivity)
      _ = η / 3 := by field_simp
  have htail : ∑' n : ℕ, remetrizeTerm ℱ ε (n + N) x y < η / 3 := by
    have hle : ∑' n : ℕ, remetrizeTerm ℱ ε (n + N) x y ≤
        ∑' n : ℕ, ((1 + ε)⁻¹) ^ (n + N + 1) := by
      refine (hsum.comp_injective (add_left_injective N)).tsum_le_tsum
        (fun n ↦ remetrizeTerm_le_inv_pow ℱ hε (n + N) x y) ?_
      exact (summable_inv_one_add_pow hε).comp_injective (add_left_injective N)
    exact lt_of_le_of_lt hle hN
  have hbnd : boundedDist x y < η / 3 := lt_of_le_of_lt (boundedDist_le_dist x y) hy1
  linarith

/-- One-step inequality for `remetrizeTerm` under pre-composition with `g ∈ ℱ`:
`remetrizeTerm ℱ ε n (g x) (g y) ≤ (1 + ε) * remetrizeTerm ℱ ε (n + 1) x y`. -/
theorem remetrizeTerm_comp_le {ℱ : Set (X → X)} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {g : X → X} (hg : g ∈ ℱ) (x y : X) :
    remetrizeTerm ℱ ε n (g x) (g y) ≤ (1 + ε) * remetrizeTerm ℱ ε (n + 1) x y := by
  simp only [remetrizeTerm_def]
  have hsup : iterSupDist ℱ (n + 1) (g x) (g y) ≤ iterSupDist ℱ (n + 2) x y := by
    by_cases hne : (familyPow ℱ (n + 1)).Nonempty
    · rw [iterSupDist_def]
      have hne' :
          (Set.range (fun f : familyPow ℱ (n + 1) ↦
            boundedDist (f.1 (g x)) (f.1 (g y)))).Nonempty := by
        rcases hne with ⟨f, hf⟩
        exact ⟨boundedDist (f (g x)) (f (g y)), ⟨f, hf⟩, rfl⟩
      refine csSup_le hne' ?_
      rintro _ ⟨f, rfl⟩
      have hcomp : f.1 ∘ g ∈ familyPow ℱ (n + 2) := comp_mem_familyPow_succ f.2 hg
      exact boundedDist_le_iterSupDist hcomp x y
    · rw [iterSupDist_eq_zero_of_not_nonempty ℱ (n + 1) (g x) (g y) hne]
      exact iterSupDist_nonneg ℱ (n + 2) x y
  have hpow : (1 + ε) ^ (n + 2) = (1 + ε) * (1 + ε) ^ (n + 1) := by
    rw [pow_succ']
  have hcancel : (1 + ε) * (iterSupDist ℱ (n + 2) x y / (1 + ε) ^ (n + 2)) =
      iterSupDist ℱ (n + 2) x y / (1 + ε) ^ (n + 1) := by
    rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _ (by linarith : (1 + ε) ≠ 0)]
  rw [hcancel]
  exact div_le_div_of_nonneg_right hsup (pow_nonneg (by linarith) _)

/-- Fundamental Lipschitz bound for `remetrizeDist`: for every `g ∈ ℱ`,
`remetrizeDist ℱ ε (g x) (g y) ≤ (1 + ε) * remetrizeDist ℱ ε x y`. -/
theorem remetrizeDist_comp_le {ℱ : Set (X → X)} {ε : ℝ} (hε : 0 < ε)
    {g : X → X} (hg : g ∈ ℱ) (x y : X) :
    remetrizeDist ℱ ε (g x) (g y) ≤ (1 + ε) * remetrizeDist ℱ ε x y := by
  rw [remetrizeDist_def, remetrizeDist_def]
  have hsum_g := summable_remetrizeTerm ℱ hε (g x) (g y)
  have hsum_x := summable_remetrizeTerm ℱ hε x y
  have h0 : boundedDist (g x) (g y) ≤ (1 + ε) * remetrizeTerm ℱ ε 0 x y := by
    rw [remetrizeTerm_def, pow_one, mul_div_cancel₀ _ (by linarith : (1 + ε) ≠ 0)]
    have hg1 : g ∈ familyPow ℱ 1 := by
      rw [familyPow_one]
      exact hg
    exact boundedDist_le_iterSupDist hg1 x y
  have hshift : (1 + ε) * ∑' n : ℕ, remetrizeTerm ℱ ε (n + 1) x y =
      ∑' n : ℕ, (1 + ε) * remetrizeTerm ℱ ε (n + 1) x y :=
    ((hsum_x.comp_injective (add_left_injective 1)).tsum_mul_left (1 + ε)).symm
  have htail : (∑' n : ℕ, remetrizeTerm ℱ ε n (g x) (g y)) ≤
      (1 + ε) * ∑' n : ℕ, remetrizeTerm ℱ ε (n + 1) x y := by
    rw [hshift]
    exact hsum_g.tsum_le_tsum (fun n ↦ remetrizeTerm_comp_le hε n hg x y)
      ((hsum_x.comp_injective (add_left_injective 1)).mul_left (1 + ε))
  have hsplit : (∑' n : ℕ, remetrizeTerm ℱ ε n x y) =
      remetrizeTerm ℱ ε 0 x y + ∑' n : ℕ, remetrizeTerm ℱ ε (n + 1) x y := by
    rw [← hsum_x.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hbnd : 0 ≤ boundedDist x y := boundedDist_nonneg x y
  nlinarith

end RemetrizationConstruction

section MainRemetrizationTheorem

/-- The metric space structure $\rho_{\mathcal{F},\varepsilon}$ on `X` constructed in
Theorem 3.1 of Popławski (`arXiv:2405.16977`). -/
@[instance_reducible]
noncomputable def remetrizeMetric (X : Type*) [MetricSpace X] (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous) :
    MetricSpace X :=
  MetricSpace.ofDistTopology (remetrizeDist ℱ ε)
    (remetrizeDist_self ℱ ε)
    (remetrizeDist_comm ℱ ε)
    (remetrizeDist_triangle ℱ hε)
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        let r : ℝ := min (1 / 2) (η / (η + 1))
        have hr : 0 < r := lt_min (by norm_num) (div_pos hη (by linarith))
        refine ⟨r, hr, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        have hy_bnd : boundedDist x y < r :=
          lt_of_le_of_lt (boundedDist_le_remetrizeDist ℱ hε x y) hy
        have hy1 : boundedDist x y < 1 / 2 := lt_of_lt_of_le hy_bnd (min_le_left _ _)
        have hy2 : boundedDist x y < η / (η + 1) := lt_of_lt_of_le hy_bnd (min_le_right _ _)
        rw [boundedDist_def, div_lt_div_iff₀ (by linarith [dist_nonneg (x := x) (y := y)])
          (by linarith)] at hy2
        rw [dist_comm]
        nlinarith
      · intro hs x hx
        rcases hs x hx with ⟨η, hη, hball⟩
        obtain ⟨δ, hδ, hδ_bound⟩ := exists_delta_remetrizeDist_lt ℱ hε hℱ x hη
        refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        exact hδ_bound y hy)
    (fun {x y} h ↦ eq_of_remetrizeDist_eq_zero ℱ hε h)

/-- The distance of `remetrizeMetric` equals `remetrizeDist`. -/
@[simp]
theorem dist_remetrizeMetric {X : Type*} [MetricSpace X] (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous) (x y : X) :
    @dist X (remetrizeMetric X ℱ ε hε hℱ).toDist x y = remetrizeDist ℱ ε x y := by
  unfold remetrizeMetric
  rfl

/-- `remetrizeMetric` is topologically equivalent to the original metric on `X`. -/
theorem areTopEquivMetrics_remetrizeMetric {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (@familyPow X ℱ (n + 1)).Equicontinuous) :
    @AreTopEquivMetrics X (@remetrizeMetric X m ℱ ε hε hℱ) m := by
  rw [areTopEquivMetrics_def]
  unfold remetrizeMetric
  rfl

/-- With respect to `remetrizeMetric`, every `g ∈ ℱ` has Lipschitz constant `≤ 1 + ε`. -/
theorem lipConst_remetrizeMetric_le {X : Type*} [MetricSpace X] (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous)
    {g : X → X} (hg : g ∈ ℱ) :
    @lipConst X (remetrizeMetric X ℱ ε hε hℱ) g ≤ ENNReal.ofReal (1 + ε) := by
  rw [@lipConst_le_ofReal_iff X (remetrizeMetric X ℱ ε hε hℱ) g (1 + ε) (by linarith)]
  intro x y
  simpa only [dist_remetrizeMetric] using remetrizeDist_comp_le hε hg x y

/-- With respect to `remetrizeMetric`, every `g ∈ ℱ` is `(1 + ε)`-Lipschitz in the sense of
Mathlib's `LipschitzWith`. -/
theorem lipschitzWith_remetrizeMetric {X : Type*} [MetricSpace X] (ℱ : Set (X → X))
    (ε : ℝ) (hε : 0 < ε) (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous)
    {g : X → X} (hg : g ∈ ℱ) :
    @LipschitzWith X X (remetrizeMetric X ℱ ε hε hℱ).toPseudoEMetricSpace
      (remetrizeMetric X ℱ ε hε hℱ).toPseudoEMetricSpace (Real.toNNReal (1 + ε)) g := by
  rw [← @lipConst_le_coe_iff X (remetrizeMetric X ℱ ε hε hℱ), ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal (1 + ε) (by linarith)]
  exact lipConst_remetrizeMetric_le ℱ ε hε hℱ hg

/-- **Main Result (Theorem 3.1 of Popławski, `arXiv:2405.16977`)**:
Suppose $(X, d)$ is a metric space and $\mathcal{F} \subset C(X, X)$ is a family such that
$\mathcal{F}^n$ is pointwise equicontinuous for each $n \in \mathbb{N}$. Then for every
$\varepsilon > 0$ there exists a topologically equivalent metric $\rho$ on $X$ such that
$L_\rho(f) \le 1 + \varepsilon$ (and `LipschitzWith (Real.toNNReal (1 + ε)) f`) for every
$f \in \mathcal{F}$. -/
theorem exists_topEquivMetric_lipConst_le {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    (hℱ : ∀ n : ℕ, (@familyPow X ℱ n).Equicontinuous) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : MetricSpace X,
      AreTopEquivMetrics ρ m ∧
      ∀ f ∈ ℱ, @lipConst X ρ f ≤ ENNReal.ofReal (1 + ε) := by
  let _ : MetricSpace X := m
  refine ⟨remetrizeMetric X ℱ ε hε (fun n ↦ hℱ (n + 1)),
    areTopEquivMetrics_remetrizeMetric m ℱ ε hε (fun n ↦ hℱ (n + 1)), ?_⟩
  intro f hf
  exact lipConst_remetrizeMetric_le ℱ ε hε (fun n ↦ hℱ (n + 1)) hf

end MainRemetrizationTheorem

end Papers.arxiv_2405_16977

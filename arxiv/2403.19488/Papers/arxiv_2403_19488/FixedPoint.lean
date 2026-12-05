module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu and Cristina Maria Păcurar,
   "Mappings contracting triangles", arXiv:2403.19488 (v1), https://arxiv.org/abs/2403.19488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_19488.Contraction

/-!
# Fixed-Point Theorem for Mappings Contracting Triangles and Corollaries

This module formalizes Definition 2.2 (periodic points and prime period), Theorem 2.1,
Remark 2.2 (uniqueness under nontrivial orbit convergence), Remark 2.3 (recovery of Petrov's
Theorem 1.1 via $\varphi(a, b, c) = a + b + c$), Corollary 2.1 (maximum-side contraction), and
Corollary 2.2 ($\ell^2$-side contraction) of Popescu and Păcurar (`arXiv:2403.19488v1`).

## Main declarations

- `Papers.arxiv_2403_19488.IsPrimePeriodTwo`,
  `Papers.arxiv_2403_19488.isPrimePeriodTwo_def`,
  `Papers.arxiv_2403_19488.isPrimePeriodTwo_iff`:
  characterization of periodic points of prime period $2$ ($T^2 x = x$ and $Tx \ne x$).
- `Papers.arxiv_2403_19488.IsTriangleContractionWith.exists_isFixedPt_tendsto_iterate`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.encard_fixedPoints_le_two`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.minimalPeriod_ne_two_of_isFixedPt`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.theorem_2_1`,
  `Papers.arxiv_2403_19488.IsTriangleContraction.theorem_2_1`:
  main fixed-point theorem (Theorem 2.1): on a complete metric space with $|X| \ge 3$, a mapping
  contracting triangles has a fixed point if and only if it has no periodic points of prime
  period $2$, and the number of fixed points is at most $2$.
- `IsTriangleContractionWith.eq_of_isFixedPt_of_tendsto_iterate_subseq_ne`,
  `IsTriangleContraction.unique_isFixedPt_of_tendsto_iterate_subseq_ne`:
  Remark 2.2 uniqueness of the fixed point when a Picard orbit converges to a fixed point along
  a subsequence distinct from the limit.
- `Papers.arxiv_2403_19488.isTriangleContractionWith_perimeterGauge_iff`,
  `Papers.arxiv_2403_19488.petrov_from_theorem_2_1`:
  Remark 2.3 recovering Petrov's fixed-point theorem (Theorem 1.1) from Theorem 2.1.
- `Papers.arxiv_2403_19488.corollary_2_7`:
  Corollary 2.1 for mappings contracting $\max\{d(x, y), d(y, z), d(x, z)\}$.
- `Papers.arxiv_2403_19488.corollary_2_8`:
  Corollary 2.2 for mappings contracting $d^2(x, y) + d^2(y, z) + d^2(x, z)$.

## Source correspondence

- Source file: `Mappings_contracting_triangles.tex`
  (`arXiv:2403.19488v1`)
- Section 2, Definition 2.2 (lines 183–185): `IsPrimePeriodTwo`, `isPrimePeriodTwo_def`,
  `isPrimePeriodTwo_iff`
- Section 2, Theorem 2.1 (lines 187–300):
  `IsTriangleContractionWith.exists_isFixedPt_tendsto_iterate`,
  `IsTriangleContractionWith.exists_isFixedPt`,
  `IsTriangleContractionWith.eq_or_eq_or_eq_of_isFixedPt`,
  `IsTriangleContractionWith.encard_fixedPoints_le_two`,
  `IsTriangleContractionWith.finite_fixedPoints`,
  `IsTriangleContractionWith.ncard_fixedPoints_le_two`,
  `IsTriangleContractionWith.minimalPeriod_ne_two_of_isFixedPt`,
  `IsTriangleContractionWith.theorem_2_1`, `IsTriangleContraction.theorem_2_1`
- Section 2, Remark 2.2 (lines 302–326):
  `IsTriangleContractionWith.eq_of_isFixedPt_of_tendsto_iterate_subseq_ne`,
  `IsTriangleContraction.unique_isFixedPt_of_tendsto_iterate_subseq_ne`
- Section 2, Remark 2.3 (lines 329–331) and Section 1, Theorem 1.1 (lines 108–111):
  `isTriangleContractionWith_perimeterGauge_iff`,
  `isTriangleContraction_of_isTrianglePerimeterContraction`, `petrov_from_theorem_2_1`
- Section 2, Corollary 2.1 (lines 333–343):
  `isTriangleContractionWith_maxSideGauge_iff`, `corollary_2_7`
- Section 2, Corollary 2.2 (lines 345–354):
  `isTriangleContractionWith_lpSideGauge_two_of_sq_le`, `corollary_2_8`
-/

public section

open Filter Function Set
open scoped Topology NNReal

namespace Papers.arxiv_2403_19488

/-- **Definition 2.2 (prime period $2$)**: a point $x \in X$ has prime period $2$ under
$T : X \to X$ (`Function.minimalPeriod T x = 2`), equivalently $T(Tx) = x$ and $Tx \ne x$. -/
@[expose] def IsPrimePeriodTwo {X : Type*} (T : X → X) (x : X) : Prop :=
  minimalPeriod T x = 2

/-- Definitional unfolding of `IsPrimePeriodTwo`. -/
lemma isPrimePeriodTwo_def {X : Type*} (T : X → X) (x : X) :
    IsPrimePeriodTwo T x = (minimalPeriod T x = 2) :=
  rfl

/-- Logical characterization of `IsPrimePeriodTwo`: $x$ has prime period $2$ under $T$ if and
only if $x$ is periodic of period $2$ (`IsPeriodicPt T 2 x`) and not a fixed point of $T$. -/
@[grind =]
lemma isPrimePeriodTwo_iff {X : Type*} {T : X → X} {x : X} :
    IsPrimePeriodTwo T x ↔ IsPeriodicPt T 2 x ∧ ¬ IsFixedPt T x := by
  rw [isPrimePeriodTwo_def, Function.minimalPeriod_eq_two_iff]
  rfl

/-- Helper deducing `Nonempty X` from the paper's cardinality hypothesis $3 \le |X|$. -/
private lemma nonempty_of_three_le_card {X : Type*} (hcard : 3 ≤ ENat.card X) : Nonempty X := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · have h0 : ENat.card X = 0 := (ENat.card_eq_zero_iff_empty X).mpr hemp
    rw [h0] at hcard
    exact absurd hcard (by decide)
  · exact hne

namespace IsTriangleContractionWith

section Metric

variable {X : Type*} [MetricSpace X]
  {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} {α : ℝ} {T : X → X}

/-- **Theorem 2.1 (orbit convergence)**: on a complete metric space, if a mapping contracting
triangles $T$ has no periodic points of prime period $2$, then every Picard orbit $(T^{[n]} x)$
converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsTriangleContractionWith φ α T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) (x : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    have hmn : m = (m - n) + n := (Nat.sub_add_cancel hm).symm
    rw [hmn, iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (hT.cauchySeq_iterate_of_not_isFixedPt hfix hper)
    exact ⟨p, hT.isFixedPt_of_tendsto_iterate_of_not_isFixedPt hfix hper hp, hp⟩

/-- **Theorem 2.1 (existence)**: every mapping contracting triangles on a nonempty complete
metric space without periodic points of prime period $2$ has a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsTriangleContractionWith φ α T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) :
    ∃ p : X, IsFixedPt T p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x
  exact ⟨p, hp⟩

/-- **Theorem 2.1 (at most two fixed points, pairwise form)**: among any three fixed points of
a mapping contracting triangles on a metric space, at least two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsTriangleContractionWith φ α T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hle := hT.bound_symm hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq] at hle
  have h0 := hT.isTriangleGauge.eq_zero_of_coe_le_mul hT.alpha_lt_one hle
  exact hxy (nndist_eq_zero.mp h0.1)

/-- **Theorem 2.1 (cardinality bound in $\mathbb{N}_\infty$)**: a mapping contracting triangles
on any metric space has at most two fixed points (`(fixedPoints T).encard ≤ 2`). -/
theorem encard_fixedPoints_le_two (hT : IsTriangleContractionWith φ α T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of a mapping contracting triangles on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsTriangleContractionWith φ α T) :
    (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- **Theorem 2.1 (cardinality bound in $\mathbb{N}$)**: a mapping contracting triangles on any
metric space has `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsTriangleContractionWith φ α T) :
    (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

/-- **Theorem 2.1 (necessity)**: if a mapping contracting triangles on a metric space possesses a
fixed point $x^*$, then $T$ has no periodic points of prime period $2$. -/
theorem minimalPeriod_ne_two_of_isFixedPt (hT : IsTriangleContractionWith φ α T) {xstar : X}
    (hxstar : IsFixedPt T xstar) (x : X) :
    minimalPeriod T x ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  intro h2
  by_contra hne
  have hxxstar : x ≠ xstar := fun heq ↦ hne (by rw [heq, hxstar.eq])
  have htxxstar : T x ≠ xstar := fun heq ↦
    hxxstar (by rw [← h2, heq, hxstar.eq])
  have hbound := hT.bound (Ne.symm hne) htxxstar hxxstar
  rw [h2, hxstar.eq] at hbound
  have hsymm :
      φ (nndist (T x) x, nndist x xstar, nndist xstar (T x)) =
        φ (nndist x (T x), nndist (T x) xstar, nndist x xstar) := by
    rw [nndist_comm (T x) x, nndist_comm xstar (T x), hT.isTriangleGauge.comm_right]
  rw [hsymm] at hbound
  have h0 := hT.isTriangleGauge.eq_zero_of_coe_le_mul hT.alpha_lt_one hbound
  exact hne (nndist_eq_zero.mp h0.1).symm

/-- **Theorem 2.1 (fixed-gauge form)**: let $(X, d)$ with $|X| \ge 3$ be a complete metric space
and let $T : X \to X$ contract triangles with gauge $\varphi$ and factor $\alpha$. Then $T$ has a
fixed point if and only if $T$ does not possess periodic points of prime period $2$, and the
number of fixed points is at most two. -/
theorem theorem_2_1 [CompleteSpace X] (hcard : 3 ≤ ENat.card X)
    (hT : IsTriangleContractionWith φ α T) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_card hcard
  refine ⟨⟨fun ⟨p, hp⟩ x ↦ hT.minimalPeriod_ne_two_of_isFixedPt hp x,
    fun hper ↦ @exists_isFixedPt X _ φ α T _ hne hT hper⟩, hT.encard_fixedPoints_le_two⟩

/-- **Remark 2.2 (uniqueness under nontrivial orbit convergence)**: if a Picard orbit
$(T^{[n]} x_0)$ converges to a fixed point $x^*$ of $T$ and possesses a subsequence
$T^{[n(k)]} x_0 \ne x^*$ ($n(k) \to \infty$), then $x^*$ is the unique fixed point of $T$. -/
theorem eq_of_isFixedPt_of_tendsto_iterate_subseq_ne
    (hT : IsTriangleContractionWith φ α T) {x₀ xstar : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xstar))
    (hxstar : IsFixedPt T xstar) {nk : ℕ → ℕ} (hnk_mono : StrictMono nk)
    (hnk_ne : ∀ k : ℕ, T^[nk k] x₀ ≠ xstar) {y : X} (hy : IsFixedPt T y) :
    y = xstar := by
  by_contra hy_ne
  have hnk_ne_y : ∀ k : ℕ, T^[nk k] x₀ ≠ y := by
    intro k hEq
    have hev : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 y) := by
      refine tendsto_atTop_of_eventually_const (i₀ := nk k) fun m hm ↦ ?_
      have hmn : m = (m - nk k) + nk k := (Nat.sub_add_cancel hm).symm
      rw [hmn, iterate_add_apply, hEq, hy.iterate]
    exact hy_ne (tendsto_nhds_unique hev hlim)
  have hsub0 : Tendsto (fun k ↦ T^[nk k] x₀) atTop (𝓝 xstar) :=
    hlim.comp hnk_mono.tendsto_atTop
  have hsub1 : Tendsto (fun k ↦ T^[nk k + 1] x₀) atTop (𝓝 xstar) :=
    hlim.comp ((tendsto_add_atTop_nat 1).comp hnk_mono.tendsto_atTop)
  have hlhs_tendsto :
      Tendsto (fun k ↦
        (φ (nndist (T^[nk k + 1] x₀) xstar,
            nndist xstar y,
            nndist (T^[nk k + 1] x₀) y) : ℝ))
        atTop
        (𝓝 (φ (0, nndist xstar y, nndist xstar y) : ℝ)) := by
    have htriple :
        Tendsto (fun k ↦
          (nndist (T^[nk k + 1] x₀) xstar,
           nndist xstar y,
           nndist (T^[nk k + 1] x₀) y))
          atTop
          (𝓝 (0, nndist xstar y, nndist xstar y)) := by
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
      · simpa only [nndist_self] using hsub1.nndist (tendsto_const_nhds (x := xstar))
      · exact hsub1.nndist (tendsto_const_nhds (x := y))
    exact (hT.isTriangleGauge.continuous_coe.tendsto _).comp htriple
  have hrhs_tendsto :
      Tendsto (fun k ↦
        α * (φ (nndist (T^[nk k] x₀) xstar,
                nndist xstar y,
                nndist (T^[nk k] x₀) y) : ℝ))
        atTop
        (𝓝 (α * (φ (0, nndist xstar y, nndist xstar y) : ℝ))) := by
    have htriple :
        Tendsto (fun k ↦
          (nndist (T^[nk k] x₀) xstar,
           nndist xstar y,
           nndist (T^[nk k] x₀) y))
          atTop
          (𝓝 (0, nndist xstar y, nndist xstar y)) := by
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
      · simpa only [nndist_self] using hsub0.nndist (tendsto_const_nhds (x := xstar))
      · exact hsub0.nndist (tendsto_const_nhds (x := y))
    exact ((hT.isTriangleGauge.continuous_coe.tendsto _).comp htriple).const_mul α
  have hle_ev : ∀ k : ℕ,
      (φ (nndist (T^[nk k + 1] x₀) xstar,
          nndist xstar y,
          nndist (T^[nk k + 1] x₀) y) : ℝ) ≤
        α * (φ (nndist (T^[nk k] x₀) xstar,
                nndist xstar y,
                nndist (T^[nk k] x₀) y) : ℝ) := fun k ↦ by
    have hbound := hT.bound_symm (hnk_ne k) (Ne.symm hy_ne) (hnk_ne_y k)
    simpa only [iterate_succ_apply', hxstar.eq, hy.eq] using hbound
  have hlim_le :
      (φ (0, nndist xstar y, nndist xstar y) : ℝ) ≤
        α * (φ (0, nndist xstar y, nndist xstar y) : ℝ) :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hle_ev)
  have h0 := hT.isTriangleGauge.eq_zero_of_coe_le_mul hT.alpha_lt_one hlim_le
  exact hy_ne (nndist_eq_zero.mp h0.2.1).symm

end Metric

end IsTriangleContractionWith

section MainAndCorollaries

variable {X : Type*} [MetricSpace X]

/-- **Theorem 2.1**: let $(X, d)$, $|X| \ge 3$ be a complete metric space and let $T : X \to X$
be a mapping contracting triangles on $X$. Then $T$ has a fixed point if and only if $T$ does not
possess periodic points of prime period $2$, and the number of fixed points is at most two. -/
theorem IsTriangleContraction.theorem_2_1 [CompleteSpace X] (hcard : 3 ≤ ENat.card X)
    {T : X → X} (hT : IsTriangleContraction T) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 := by
  obtain ⟨_, _, hφ⟩ := hT
  exact hφ.theorem_2_1 hcard

/-- **Remark 2.2 (existential form)**: if a mapping contracting triangles $T$ admits an orbit
$(T^{[n]} x_0)$ converging to a fixed point $x^*$ along a subsequence $T^{[n(k)]} x_0 \ne x^*$,
then $T$ has a unique fixed point (`∃! p, IsFixedPt T p`). -/
theorem IsTriangleContraction.unique_isFixedPt_of_tendsto_iterate_subseq_ne {T : X → X}
    (hT : IsTriangleContraction T) {x₀ xstar : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xstar))
    (hxstar : IsFixedPt T xstar) {nk : ℕ → ℕ} (hnk_mono : StrictMono nk)
    (hnk_ne : ∀ k : ℕ, T^[nk k] x₀ ≠ xstar) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨_, _, hφ⟩ := hT
  exact ⟨xstar, hxstar, fun _ hy ↦
    hφ.eq_of_isFixedPt_of_tendsto_iterate_subseq_ne hlim hxstar hnk_mono hnk_ne hy⟩

/-- **Remark 2.3 (bridge to Petrov's triangle-perimeter contractions)**: contracting triangles
with the perimeter gauge $\varphi(a, b, c) = a + b + c$ (`perimeterGauge`) and factor $\alpha$
is equivalent to `IsTrianglePerimeterContractionWith α T`. -/
theorem isTriangleContractionWith_perimeterGauge_iff {α : ℝ} {T : X → X} :
    IsTriangleContractionWith perimeterGauge α T ↔ IsTrianglePerimeterContractionWith α T := by
  rw [isTriangleContractionWith_iff, isTrianglePerimeterContractionWith_iff]
  refine ⟨fun ⟨_, hα₀, hα₁, hbound⟩ ↦ ⟨hα₀, hα₁, fun x y z hxy hyz hxz ↦ ?_⟩,
    fun ⟨hα₀, hα₁, hbound⟩ ↦ ⟨isTriangleGauge_perimeterGauge, hα₀, hα₁,
      fun x y z hxy hyz hxz ↦ ?_⟩⟩
  · simpa only [coe_perimeterGauge_apply, coe_nndist, trianglePerimeter_def, dist_comm x z,
      dist_comm (T x) (T z)] using hbound hxy hyz hxz
  · simpa only [coe_perimeterGauge_apply, coe_nndist, trianglePerimeter_def, dist_comm x z,
      dist_comm (T x) (T z)] using hbound hxy hyz hxz

/-- Every Petrov triangle-perimeter contraction (`IsTrianglePerimeterContraction T`) is a
mapping contracting triangles (`IsTriangleContraction T`). -/
theorem isTriangleContraction_of_isTrianglePerimeterContraction {T : X → X}
    (hT : IsTrianglePerimeterContraction T) :
    IsTriangleContraction T := by
  obtain ⟨α, hα⟩ := hT
  exact ⟨perimeterGauge, α, isTriangleContractionWith_perimeterGauge_iff.mpr hα⟩

/-- **Remark 2.3 (Petrov's Theorem 1.1 from Theorem 2.1)**: taking
$\varphi(a, b, c) = a + b + c$ in Theorem 2.1 yields Petrov's fixed-point theorem for mappings
contracting perimeters of triangles on complete metric spaces with $|X| \ge 3$. -/
theorem petrov_from_theorem_2_1 [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hT : IsTrianglePerimeterContraction T) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 :=
  (isTriangleContraction_of_isTrianglePerimeterContraction hT).theorem_2_1 hcard

/-- Bridge characterizing `IsTriangleContractionWith maxSideGauge α T` directly via the
three-side maximum $\max\{\max(d(x, y), d(y, z)), d(x, z)\}$. -/
theorem isTriangleContractionWith_maxSideGauge_iff {α : ℝ} {T : X → X} :
    IsTriangleContractionWith maxSideGauge α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          max (max (dist (T x) (T y)) (dist (T y) (T z))) (dist (T z) (T x)) ≤
            α * max (max (dist x y) (dist y z)) (dist x z) := by
  rw [isTriangleContractionWith_iff]
  refine ⟨fun ⟨_, hα₀, hα₁, hbound⟩ ↦ ⟨hα₀, hα₁, fun x y z hxy hyz hxz ↦ ?_⟩,
    fun ⟨hα₀, hα₁, hbound⟩ ↦ ⟨isTriangleGauge_maxSideGauge, hα₀, hα₁,
      fun x y z hxy hyz hxz ↦ ?_⟩⟩
  · simpa only [coe_maxSideGauge_apply, coe_nndist] using hbound hxy hyz hxz
  · simpa only [coe_maxSideGauge_apply, coe_nndist] using hbound hxy hyz hxz

/-- **Corollary 2.1**: let $(X, d)$, $|X| \ge 3$ be a complete metric space and let $T : X \to X$
satisfy $\max\{d(Tx, Ty), d(Ty, Tz), d(Tz, Tx)\} \le \alpha \max\{d(x, y), d(y, z), d(x, z)\}$
for all pairwise distinct $x, y, z \in X$ and some $\alpha \in [0, 1)$. Then $T$ has a fixed
point if and only if $T$ has no periodic points of prime period $2$, and the number of fixed
points is at most two. -/
theorem corollary_2_7 [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {α : ℝ} {T : X → X}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hbound : ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      max (max (dist (T x) (T y)) (dist (T y) (T z))) (dist (T z) (T x)) ≤
        α * max (max (dist x y) (dist y z)) (dist x z)) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 :=
  (isTriangleContractionWith_maxSideGauge_iff.mpr ⟨hα₀, hα₁, hbound⟩).theorem_2_1 hcard

/-- Bridge constructing `IsTriangleContractionWith (lpSideGauge 2) (Real.sqrt β) T` from the
squared-side contraction inequality
$d^2(Tx, Ty) + d^2(Ty, Tz) + d^2(Tz, Tx) \le \beta (d^2(x, y) + d^2(y, z) + d^2(x, z))$
with $\beta \in [0, 1)$. -/
theorem isTriangleContractionWith_lpSideGauge_two_of_sq_le {β : ℝ} {T : X → X}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      dist (T x) (T y) ^ 2 + dist (T y) (T z) ^ 2 + dist (T z) (T x) ^ 2 ≤
        β * (dist x y ^ 2 + dist y z ^ 2 + dist x z ^ 2)) :
    IsTriangleContractionWith (lpSideGauge 2) (Real.sqrt β) T := by
  refine ⟨isTriangleGauge_lpSideGauge le_rfl, Real.sqrt_nonneg β,
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₁), fun x y z hxy hyz hxz ↦ ?_⟩
  rw [coe_lpSideGauge_two_apply, coe_lpSideGauge_two_apply]
  simp only [coe_nndist]
  have hrhs_nonneg : 0 ≤ dist x y ^ 2 + dist y z ^ 2 + dist x z ^ 2 := by positivity
  calc Real.sqrt (dist (T x) (T y) ^ 2 + dist (T y) (T z) ^ 2 + dist (T z) (T x) ^ 2)
      ≤ Real.sqrt (β * (dist x y ^ 2 + dist y z ^ 2 + dist x z ^ 2)) :=
        Real.sqrt_le_sqrt (hbound hxy hyz hxz)
    _ = Real.sqrt β * Real.sqrt (dist x y ^ 2 + dist y z ^ 2 + dist x z ^ 2) :=
        Real.sqrt_mul hβ₀ _

/-- **Corollary 2.2**: let $(X, d)$, $|X| \ge 3$ be a complete metric space and let $T : X \to X$
satisfy $d^2(Tx, Ty) + d^2(Ty, Tz) + d^2(Tz, Tx) \le \beta (d^2(x, y) + d^2(y, z) + d^2(x, z))$
for all pairwise distinct $x, y, z \in X$ and some $\beta \in [0, 1)$. Then $T$ has a fixed
point if and only if $T$ has no periodic points of prime period $2$, and the number of fixed
points is at most two. -/
theorem corollary_2_8 [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {β : ℝ} {T : X → X}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      dist (T x) (T y) ^ 2 + dist (T y) (T z) ^ 2 + dist (T z) (T x) ^ 2 ≤
        β * (dist x y ^ 2 + dist y z ^ 2 + dist x z ^ 2)) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 :=
  (isTriangleContractionWith_lpSideGauge_two_of_sq_le hβ₀ hβ₁ hbound).theorem_2_1 hcard

end MainAndCorollaries

end Papers.arxiv_2403_19488

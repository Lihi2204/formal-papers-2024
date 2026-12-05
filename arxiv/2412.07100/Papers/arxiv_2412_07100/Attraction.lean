module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hadadi, "Lyapunov stability of compact
   sets in locally compact metric spaces", arXiv:2412.07100, https://arxiv.org/abs/2412.07100v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07100/README.md.
-/

public import Papers.arxiv_2412_07100.Basic

import Mathlib.Topology.Sequences

/-!
# Regions of Attraction, Attractors, and Lyapunov Stability of Compact Sets

Formalization of lines 260–358 of Reza Hadadi, *Lyapunov stability of compact sets in locally
compact metric spaces* (`arXiv:2412.07100`), covering regions of weak attraction and attraction,
attractors, Lyapunov stability characterizations, positive invariance of stable sets, and uniform
attraction on compact subsets of the region of attraction.

## Main declarations

* `Papers.arxiv_2412_07100.weakRegionOfAttraction`,
  `Papers.arxiv_2412_07100.weakRegionOfAttraction_def`,
  `Papers.arxiv_2412_07100.mem_weakRegionOfAttraction_iff`,
  `Papers.arxiv_2412_07100.regionOfAttraction`,
  `Papers.arxiv_2412_07100.regionOfAttraction_def`,
  `Papers.arxiv_2412_07100.mem_regionOfAttraction_iff`:
  regions of weak attraction $A_\omega(M)$ and attraction $A(M)$ (`\thlabel{D6}`).
* `Papers.arxiv_2412_07100.isInvariant_regionOfAttraction`,
  `Papers.arxiv_2412_07100.isInvariant_weakRegionOfAttraction`:
  flow invariance of $A(M)$ and $A_\omega(M)$ (`\thlabel{P10}`).
* `Papers.arxiv_2412_07100.IsWeakAttractor`, `Papers.arxiv_2412_07100.isWeakAttractor_def`,
  `Papers.arxiv_2412_07100.isWeakAttractor_iff`,
  `Papers.arxiv_2412_07100.IsAttractor`, `Papers.arxiv_2412_07100.isAttractor_def`,
  `Papers.arxiv_2412_07100.isAttractor_iff`:
  weakly attracting and attracting sets (`\thlabel{D5}`).
* `Papers.arxiv_2412_07100.mem_weakRegionOfAttraction_iff_exists_seq_tendsto_infDist`:
  sequential distance-convergence criterion for weak attraction (`\thlabel{P11}`).
* `Papers.arxiv_2412_07100.mem_regionOfAttraction_iff_tendsto_infDist`:
  continuous-time distance-convergence criterion for attraction (`\thlabel{P12}`).
* `Papers.arxiv_2412_07100.isOpen_regionOfAttraction`:
  openness of the region of attraction $A(M)$ of an attractor (`\thlabel{P13}`).
* `Papers.arxiv_2412_07100.IsLyapunovStable`, `Papers.arxiv_2412_07100.isLyapunovStable_def`,
  `Papers.arxiv_2412_07100.isLyapunovStable_iff`:
  neighborhood formulation of Lyapunov stability of a compact set (`Definition 8`).
* `Papers.arxiv_2412_07100.isLyapunovStable_iff_forall_nhdsSet_exists_isForwardInvariant`:
  positively invariant neighborhood basis characterization of Lyapunov stability (`\thlabel{P14}`).
* `Papers.arxiv_2412_07100.isLyapunovStable_iff_forall_eps_exists_delta_thickening`,
  `Papers.arxiv_2412_07100.isLyapunovStable_iff_forall_eps_exists_delta`:
  $\varepsilon$–$\delta$ metric characterizations of Lyapunov stability (`\thlabel{P15}`).
* `Papers.arxiv_2412_07100.IsLyapunovStable.isForwardInvariant`:
  positive invariance of Lyapunov stable compact sets (`\thlabel{P16}`).
* `Papers.arxiv_2412_07100.IsAsymptoticallyStable`,
  `Papers.arxiv_2412_07100.isAsymptoticallyStable_def`,
  `Papers.arxiv_2412_07100.isAsymptoticallyStable_iff`:
  asymptotic stability of compact sets (`Definition 9`).
* `Papers.arxiv_2412_07100.IsAsymptoticallyStable.uniform_attraction_on_isCompact`:
  uniform attraction on compact subsets of $A(M)$ (`\thlabel{P17}`).

## Source correspondence

* Definition 6 (`\thlabel{D6}`, line 260): `weakRegionOfAttraction`, `regionOfAttraction`.
* Proposition 13 (`\thlabel{P10}`, line 269): `isInvariant_regionOfAttraction`.
* Definition 7 (`\thlabel{D5}`, line 277): `IsWeakAttractor`, `IsAttractor`.
* Proposition 14 (`\thlabel{P11}`, line 281):
  `mem_weakRegionOfAttraction_iff_exists_seq_tendsto_infDist`.
* Proposition 15 (`\thlabel{P12}`, line 290): `mem_regionOfAttraction_iff_tendsto_infDist`.
* Proposition 16 (`\thlabel{P13}`, line 300): `isOpen_regionOfAttraction`.
* Definition 8 (line 312): `IsLyapunovStable`.
* Proposition 17 (`\thlabel{P14}`, line 318):
  `isLyapunovStable_iff_forall_nhdsSet_exists_isForwardInvariant`.
* Proposition 18 (`\thlabel{P15}`, line 327):
  `isLyapunovStable_iff_forall_eps_exists_delta_thickening`,
  `isLyapunovStable_iff_forall_eps_exists_delta`.
* Proposition 19 (`\thlabel{P16}`, line 338): `IsLyapunovStable.isForwardInvariant`.
* Definition 9 (line 346): `IsAsymptoticallyStable`.
* Proposition 20 (`\thlabel{P17}`, line 350):
  `IsAsymptoticallyStable.uniform_attraction_on_isCompact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07100

open Filter Function Set Topology _root_.Flow

/-! ### Regions of attraction and attractors -/

section TopologicalAttraction

variable {X : Type*} [TopologicalSpace X]

/-- The region of weak attraction $A_\omega(M) = \{x \in X : \Omega(x) \cap M \neq \emptyset\}$
of a subset $M \subseteq X$ under a real flow $\varphi$. -/
@[expose] def weakRegionOfAttraction (φ : Flow ℝ X) (M : Set X) : Set X :=
  {x : X | (omegaLimit Filter.atTop φ {x} ∩ M).Nonempty}

/-- Definitional expansion of `weakRegionOfAttraction`. -/
theorem weakRegionOfAttraction_def (φ : Flow ℝ X) (M : Set X) :
    weakRegionOfAttraction φ M = {x : X | (omegaLimit Filter.atTop φ {x} ∩ M).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_weakRegionOfAttraction_iff {φ : Flow ℝ X} {M : Set X} {x : X} :
    x ∈ weakRegionOfAttraction φ M ↔ (omegaLimit Filter.atTop φ {x} ∩ M).Nonempty :=
  Iff.rfl

/-- The region of attraction
$A(M) = \{x \in X : \Omega(x) \neq \emptyset \wedge \Omega(x) \subseteq M\}$
of a subset $M \subseteq X$ under a real flow $\varphi$. -/
@[expose] def regionOfAttraction (φ : Flow ℝ X) (M : Set X) : Set X :=
  {x : X | (omegaLimit Filter.atTop φ {x}).Nonempty ∧ omegaLimit Filter.atTop φ {x} ⊆ M}

/-- Definitional expansion of `regionOfAttraction`. -/
theorem regionOfAttraction_def (φ : Flow ℝ X) (M : Set X) :
    regionOfAttraction φ M =
      {x : X | (omegaLimit Filter.atTop φ {x}).Nonempty ∧ omegaLimit Filter.atTop φ {x} ⊆ M} :=
  rfl

@[simp, grind =]
theorem mem_regionOfAttraction_iff {φ : Flow ℝ X} {M : Set X} {x : X} :
    x ∈ regionOfAttraction φ M ↔
      (omegaLimit Filter.atTop φ {x}).Nonempty ∧ omegaLimit Filter.atTop φ {x} ⊆ M :=
  Iff.rfl

/-- For any subset $M \subseteq X$, the region of attraction $A(M)$ is $\varphi$-invariant. -/
theorem isInvariant_regionOfAttraction (φ : Flow ℝ X) (M : Set X) :
    IsInvariant φ (regionOfAttraction φ M) := by
  intro t x hx
  rw [mem_regionOfAttraction_iff, omegaLimit_singleton_apply]
  exact hx

/-- For any subset $M \subseteq X$, the region of weak attraction $A_\omega(M)$ is
$\varphi$-invariant. -/
theorem isInvariant_weakRegionOfAttraction (φ : Flow ℝ X) (M : Set X) :
    IsInvariant φ (weakRegionOfAttraction φ M) := by
  intro t x hx
  rw [mem_weakRegionOfAttraction_iff, omegaLimit_singleton_apply]
  exact hx

/-- A subset $M \subseteq X$ is weakly attracting (a weak attractor) under $\varphi$ if
$A_\omega(M)$ is a neighborhood of $M$. -/
@[expose] def IsWeakAttractor (φ : Flow ℝ X) (M : Set X) : Prop :=
  weakRegionOfAttraction φ M ∈ 𝓝ˢ M

/-- Definitional expansion of `IsWeakAttractor`. -/
theorem isWeakAttractor_def (φ : Flow ℝ X) (M : Set X) :
    IsWeakAttractor φ M ↔ weakRegionOfAttraction φ M ∈ 𝓝ˢ M :=
  Iff.rfl

@[simp, grind =]
theorem isWeakAttractor_iff {φ : Flow ℝ X} {M : Set X} :
    IsWeakAttractor φ M ↔ weakRegionOfAttraction φ M ∈ 𝓝ˢ M :=
  Iff.rfl

/-- A subset $M \subseteq X$ is attracting (an attractor) under $\varphi$ if $A(M)$ is a
neighborhood of $M$. -/
@[expose] def IsAttractor (φ : Flow ℝ X) (M : Set X) : Prop :=
  regionOfAttraction φ M ∈ 𝓝ˢ M

/-- Definitional expansion of `IsAttractor`. -/
theorem isAttractor_def (φ : Flow ℝ X) (M : Set X) :
    IsAttractor φ M ↔ regionOfAttraction φ M ∈ 𝓝ˢ M :=
  Iff.rfl

@[simp, grind =]
theorem isAttractor_iff {φ : Flow ℝ X} {M : Set X} :
    IsAttractor φ M ↔ regionOfAttraction φ M ∈ 𝓝ˢ M :=
  Iff.rfl

/-- If $M \subseteq X$ is an attractor, then its region of attraction $A(M)$ is open. -/
theorem isOpen_regionOfAttraction {φ : Flow ℝ X} {M : Set X} (hM : IsAttractor φ M) :
    IsOpen (regionOfAttraction φ M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU_open, hMU, hUA⟩ := mem_nhdsSet_iff_exists.mp hM
  obtain ⟨y, hyΩ⟩ := hx.1
  have hyU : U ∈ 𝓝 y := hU_open.mem_nhds (hMU (hx.2 hyΩ))
  have hfreq : ∃ᶠ t in Filter.atTop, φ t x ∈ U :=
    mapClusterPt_iff_frequently.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt Filter.atTop φ x y).mp hyΩ) U hyU
  obtain ⟨t, htxU⟩ := hfreq.exists
  refine Filter.mem_of_superset ((hU_open.preimage (φ.continuous_toFun t)).mem_nhds htxU) ?_
  intro z hz
  have hzA : φ t z ∈ regionOfAttraction φ M := hUA hz
  simpa only [map_neg_apply_map] using isInvariant_regionOfAttraction φ M (-t) hzA

end TopologicalAttraction

/-! ### Metric characterizations of weak attraction and attraction -/

section MetricAttraction

private lemma infDist_le_of_subset_of_nonempty {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hAB : A ⊆ B) (hA : A.Nonempty) (x : X) :
    Metric.infDist x B ≤ Metric.infDist x A := by
  rw [Metric.le_infDist hA]
  intro a ha
  exact Metric.infDist_le_dist_of_mem (hAB ha)

/-- A point $x \in X$ belongs to $A_\omega(M)$ for a nonempty compact subset $M \subseteq X$ if and
only if there exists a sequence $t_n \ge 0$ with $t_n \to +\infty$ and
$d(\varphi(x, t_n), M) \to 0$. -/
theorem mem_weakRegionOfAttraction_iff_exists_seq_tendsto_infDist {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) {x : X} :
    x ∈ weakRegionOfAttraction φ M ↔
      ∃ t : ℕ → ℝ,
        (∀ n, 0 ≤ t n) ∧
          Filter.Tendsto t Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n ↦ Metric.infDist (φ (t n) x) M) Filter.atTop (𝓝 0) := by
  constructor
  · rintro ⟨y, hyΩ, hyM⟩
    rw [mem_omegaLimit_singleton_atTop_iff_seq] at hyΩ
    obtain ⟨t, ht_top, ht_lim⟩ := hyΩ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop (0 : ℝ)))
    refine ⟨fun n ↦ t (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n), ?_, ?_⟩
    · exact ht_top.comp (tendsto_add_atTop_nat N)
    · have hcont : Continuous fun z : X ↦ Metric.infDist z M := Metric.continuous_infDist_pt M
      have hzero : Metric.infDist y M = 0 := Metric.infDist_zero_of_mem hyM
      rw [← hzero]
      exact (hcont.tendsto y).comp (ht_lim.comp (tendsto_add_atTop_nat N))
  · rintro ⟨t, _, ht_top, ht_dist⟩
    have hex : ∀ n : ℕ, ∃ y ∈ M, Metric.infDist (φ (t n) x) M = dist (φ (t n) x) y :=
      fun n ↦ hM.exists_infDist_eq_dist hne (φ (t n) x)
    choose y hyM hydist using hex
    obtain ⟨y₀, hy₀M, ψ, hψ_mono, hy_lim⟩ := hM.tendsto_subseq hyM
    have hdist_sub :
        Filter.Tendsto (fun k ↦ dist (φ (t (ψ k)) x) (y (ψ k))) Filter.atTop (𝓝 0) := by
      have h1 := ht_dist.comp hψ_mono.tendsto_atTop
      simpa only [Function.comp_def, hydist] using h1
    have hφ_lim : Filter.Tendsto (fun k ↦ φ (t (ψ k)) x) Filter.atTop (𝓝 y₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_triangle (φ (t (ψ k)) x) (y (ψ k)) y₀) ?_
      have hhy : Filter.Tendsto (fun k ↦ dist (y (ψ k)) y₀) Filter.atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hy_lim
      simpa only [add_zero] using hdist_sub.add hhy
    refine ⟨y₀, ?_, hy₀M⟩
    rw [mem_omegaLimit_singleton_atTop_iff_seq]
    exact ⟨t ∘ ψ, ht_top.comp hψ_mono.tendsto_atTop, hφ_lim⟩

/-- In a locally compact metric space $X$, for a nonempty compact subset $M \subseteq X$, a point
$x \in X$ belongs to $A(M)$ if and only if $\lim_{t \to \infty} d(\varphi(x, t), M) = 0$. -/
theorem mem_regionOfAttraction_iff_tendsto_infDist {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} :
    x ∈ regionOfAttraction φ M ↔
      Filter.Tendsto (fun t : ℝ ↦ Metric.infDist (φ t x) M) Filter.atTop (𝓝 0) := by
  constructor
  · rintro ⟨hΩ_ne, hΩ_sub⟩
    have hΩ_comp : IsCompact (omegaLimit Filter.atTop φ {x}) :=
      hM.of_isClosed_subset (isClosed_omegaLimit_singleton φ x) hΩ_sub
    have hcl_comp : IsCompact (closure (φ.forwardOrbit x)) :=
      (nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit φ x).mp
        ⟨hΩ_ne, hΩ_comp⟩
    have htend_Ω := tendsto_infDist_omegaLimit_of_isCompact_closure_forwardOrbit hcl_comp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_Ω
      (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
    exact infDist_le_of_subset_of_nonempty hΩ_sub hΩ_ne (φ t x)
  · intro htend
    obtain ⟨ε, hε, hS_comp⟩ := exists_isCompact_cthickening hM hne
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend ε hε
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
    have hdecomp : φ.forwardOrbit x =
        (fun t : ℝ ↦ φ t x) '' Set.Icc 0 T ∪ (fun t : ℝ ↦ φ t x) '' Set.Ici T := by
      rw [forwardOrbit_eq_image_Ici]
      ext z
      simp only [mem_image, mem_Ici, mem_union, mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases le_total t T with hle | hge
        · exact Or.inl ⟨t, ⟨ht, hle⟩, rfl⟩
        · exact Or.inr ⟨t, hge, rfl⟩
      · rintro (⟨t, ⟨ht, _⟩, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨t, ht, rfl⟩
        · exact ⟨t, hT_nonneg.trans ht, rfl⟩
    have hcl_comp : IsCompact (closure (φ.forwardOrbit x)) := by
      rw [hdecomp, closure_union]
      have hc₁ : IsCompact (closure ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 T)) := by
        have hc : IsCompact ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 T) :=
          isCompact_Icc.image (φ.continuous continuous_id continuous_const)
        rwa [hc.isClosed.closure_eq]
      have hc₂ : IsCompact (closure ((fun t : ℝ ↦ φ t x) '' Set.Ici T)) := by
        refine hS_comp.of_isClosed_subset isClosed_closure
          (closure_minimal ?_ Metric.isClosed_cthickening)
        rintro z ⟨t, ht, rfl⟩
        rw [← setOf_infDist_le_eq_cthickening hne hε.le]
        have hlt := hT₀ t ((le_max_left T₀ 0).trans ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
        exact hlt.le
      exact hc₁.union hc₂
    refine ⟨((nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit φ x).mpr
      hcl_comp).1, fun y hyΩ ↦ ?_⟩
    rw [mem_omegaLimit_singleton_atTop_iff_seq] at hyΩ
    obtain ⟨t, ht_top, ht_lim⟩ := hyΩ
    have hdist_lim : Filter.Tendsto (fun n ↦ Metric.infDist (φ (t n) x) M) Filter.atTop (𝓝 0) :=
      htend.comp ht_top
    have hdist_lim' :
        Filter.Tendsto (fun n ↦ Metric.infDist (φ (t n) x) M) Filter.atTop
          (𝓝 (Metric.infDist y M)) :=
      ((Metric.continuous_infDist_pt M).tendsto y).comp ht_lim
    have hy_zero : Metric.infDist y M = 0 := tendsto_nhds_unique hdist_lim' hdist_lim
    exact (hM.isClosed.mem_iff_infDist_zero hne).mpr hy_zero

end MetricAttraction

/-! ### Lyapunov stability and asymptotic stability -/

section LyapunovStability

/-- A subset $M \subseteq X$ is Lyapunov stable under $\varphi$ if for every neighborhood $N$ of
$M$, there exists a neighborhood $N'$ of $M$ such that $\gamma^+(N') \subseteq N$. -/
@[expose] def IsLyapunovStable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (M : Set X) : Prop :=
  ∀ N ∈ 𝓝ˢ M, ∃ N' ∈ 𝓝ˢ M, ⋃ x ∈ N', φ.forwardOrbit x ⊆ N

/-- Definitional expansion of `IsLyapunovStable`. -/
theorem isLyapunovStable_def {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (M : Set X) :
    IsLyapunovStable φ M ↔ ∀ N ∈ 𝓝ˢ M, ∃ N' ∈ 𝓝ˢ M, ⋃ x ∈ N', φ.forwardOrbit x ⊆ N :=
  Iff.rfl

@[simp, grind =]
theorem isLyapunovStable_iff {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {M : Set X} :
    IsLyapunovStable φ M ↔ ∀ N ∈ 𝓝ˢ M, ∃ N' ∈ 𝓝ˢ M, ⋃ x ∈ N', φ.forwardOrbit x ⊆ N :=
  Iff.rfl

/-- A subset $M \subseteq X$ is Lyapunov stable under $\varphi$ if and only if every neighborhood
$U$ of $M$ contains a positively invariant neighborhood $V$ of $M$. -/
theorem isLyapunovStable_iff_forall_nhdsSet_exists_isForwardInvariant {X : Type*}
    [TopologicalSpace X] {φ : Flow ℝ X} {M : Set X} :
    IsLyapunovStable φ M ↔
      ∀ U ∈ 𝓝ˢ M, ∃ V ∈ 𝓝ˢ M, IsForwardInvariant φ V ∧ V ⊆ U := by
  constructor
  · intro hstab U hU
    obtain ⟨U', hU', hsub⟩ := hstab U hU
    let V : Set X := ⋃ x ∈ U', φ.forwardOrbit x
    have hU'V : U' ⊆ V := by
      intro x hx
      refine mem_biUnion hx ?_
      rw [forwardOrbit_eq_image_Ici]
      exact ⟨0, le_rfl, φ.map_zero_apply x⟩
    refine ⟨V, Filter.mem_of_superset hU' hU'V, ?_, hsub⟩
    intro t ht y hy
    rcases mem_iUnion₂.mp hy with ⟨x, hxU', hy_orb⟩
    rw [forwardOrbit_eq_image_Ici] at hy_orb
    rcases hy_orb with ⟨s, hs, rfl⟩
    refine mem_iUnion₂.mpr ⟨x, hxU', ?_⟩
    rw [forwardOrbit_eq_image_Ici]
    exact ⟨t + s, add_nonneg ht hs, φ.map_add t s x⟩
  · intro h N hN
    obtain ⟨V, hV, hV_inv, hVN⟩ := h N hN
    refine ⟨V, hV, ?_⟩
    rwa [(isForwardInvariant_iff_biUnion_forwardOrbit_eq).mp hV_inv]

/-- A compact subset $M \subseteq X$ is Lyapunov stable if and only if for every $\varepsilon > 0$
there exists $\delta > 0$ such that $\gamma^+(B(M, \delta)) \subseteq B(M, \varepsilon)$. -/
theorem isLyapunovStable_iff_forall_eps_exists_delta_thickening {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) :
    IsLyapunovStable φ M ↔
      ∀ ε > 0, ∃ δ > 0, ⋃ x ∈ Metric.thickening δ M, φ.forwardOrbit x ⊆ Metric.thickening ε M := by
  constructor
  · intro hstab ε hε
    obtain ⟨N', hN', hsub⟩ := hstab (Metric.thickening ε M) (Metric.thickening_mem_nhdsSet M hε)
    obtain ⟨δ, hδ, hδN'⟩ := (mem_nhdsSet_iff_exists_thickening_subset hM).mp hN'
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases mem_iUnion₂.mp hy with ⟨x, hx, hy_orb⟩
    exact hsub (mem_iUnion₂.mpr ⟨x, hδN' hx, hy_orb⟩)
  · intro h N hN
    obtain ⟨ε, hε, hεN⟩ := (mem_nhdsSet_iff_exists_thickening_subset hM).mp hN
    obtain ⟨δ, hδ, hsub⟩ := h ε hε
    exact ⟨Metric.thickening δ M, Metric.thickening_mem_nhdsSet M hδ, hsub.trans hεN⟩

/-- A nonempty compact subset $M \subseteq X$ is Lyapunov stable if and only if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, M) < \delta$ implies
$d(\varphi(x, t), M) < \varepsilon$ for all $t \ge 0$. -/
theorem isLyapunovStable_iff_forall_eps_exists_delta {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) :
    IsLyapunovStable φ M ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, Metric.infDist x M < δ →
        ∀ t ≥ (0 : ℝ), Metric.infDist (φ t x) M < ε := by
  rw [isLyapunovStable_iff_forall_eps_exists_delta_thickening hM]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx t ht
    rw [← Metric.mem_thickening_iff_infDist_lt hne]
    refine h (mem_iUnion₂.mpr ⟨x, ?_, ?_⟩)
    · rwa [Metric.mem_thickening_iff_infDist_lt hne]
    · rw [forwardOrbit_eq_image_Ici]
      exact ⟨t, ht, rfl⟩
  · intro h y hy
    rcases mem_iUnion₂.mp hy with ⟨x, hx, hy_orb⟩
    rw [Metric.mem_thickening_iff_infDist_lt hne] at hx
    rw [forwardOrbit_eq_image_Ici] at hy_orb
    rcases hy_orb with ⟨t, ht, rfl⟩
    rw [Metric.mem_thickening_iff_infDist_lt hne]
    exact h x hx t ht

/-- If a nonempty compact subset $M \subseteq X$ is Lyapunov stable under $\varphi$, then $M$ is
positively invariant under $\varphi$. -/
theorem IsLyapunovStable.isForwardInvariant {X : Type*} [MetricSpace X] {φ : Flow ℝ X}
    {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) (hstab : IsLyapunovStable φ M) :
    IsForwardInvariant φ M := by
  intro t ht x hx
  by_contra hnot
  have hr : 0 < Metric.infDist (φ t x) M :=
    (hM.isClosed.notMem_iff_infDist_pos hne).mp hnot
  obtain ⟨δ, hδ, hstep⟩ :=
    (isLyapunovStable_iff_forall_eps_exists_delta hM hne).mp hstab
      (Metric.infDist (φ t x) M / 2) (half_pos hr)
  have hx0 : Metric.infDist x M < δ := by
    rwa [Metric.infDist_zero_of_mem hx]
  have hlt := hstep x hx0 t ht
  linarith

/-- A subset $M \subseteq X$ is (Lyapunov) asymptotically stable under $\varphi$ if it is both
Lyapunov stable and attracting. -/
@[expose] def IsAsymptoticallyStable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)
    (M : Set X) : Prop :=
  IsLyapunovStable φ M ∧ IsAttractor φ M

/-- Definitional expansion of `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (M : Set X) :
    IsAsymptoticallyStable φ M ↔ IsLyapunovStable φ M ∧ IsAttractor φ M :=
  Iff.rfl

@[simp, grind =]
theorem isAsymptoticallyStable_iff {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {M : Set X} :
    IsAsymptoticallyStable φ M ↔ IsLyapunovStable φ M ∧ IsAttractor φ M :=
  Iff.rfl

/-- If a nonempty compact subset $M \subseteq X$ is asymptotically stable under $\varphi$, then for
every compact subset $K \subseteq A(M)$ and every neighborhood $N$ of $M$, there exists $T > 0$
such that $\varphi(K, [T, +\infty)) \subseteq N$. -/
theorem IsAsymptoticallyStable.uniform_attraction_on_isCompact {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {φ : Flow ℝ X} {M K N : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) (hK : IsCompact K) (hKA : K ⊆ regionOfAttraction φ M)
    (hN : N ∈ 𝓝ˢ M) :
    ∃ T > (0 : ℝ), ∀ x ∈ K, ∀ t ≥ T, φ t x ∈ N := by
  obtain ⟨ε, hε, hεN⟩ := (mem_nhdsSet_iff_exists_thickening_subset hM).mp hN
  obtain ⟨δ, hδ, hδ_stab⟩ :=
    (isLyapunovStable_iff_forall_eps_exists_delta_thickening hM).mp hasymp.1 ε hε
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · have hcover : ∀ x : K, ∃ t_x > (0 : ℝ), φ t_x x.1 ∈ Metric.thickening δ M := by
      rintro ⟨x, hxK⟩
      have htend := (mem_regionOfAttraction_iff_tendsto_infDist hM hne).mp (hKA hxK)
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend δ hδ
      refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), ?_⟩
      rw [Metric.mem_thickening_iff_infDist_lt hne]
      have hlt := hT₀ (max T₀ 1) (le_max_left T₀ 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
      exact hlt
    choose t_x ht_x_pos ht_x_mem using hcover
    let U : K → Set X := fun x ↦ (φ (t_x x)) ⁻¹' Metric.thickening δ M
    have hU_open : ∀ x : K, IsOpen (U x) :=
      fun x ↦ Metric.isOpen_thickening.preimage (φ.continuous_toFun (t_x x))
    have hKU : K ⊆ ⋃ x : K, U x :=
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, ht_x_mem ⟨y, hy⟩⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hKU
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hK_ne
      obtain ⟨x₀, hx₀s, _⟩ := mem_iUnion₂.mp (hs hy₀)
      exact ⟨x₀, hx₀s⟩
    let T : ℝ := 1 + Finset.sup' s hs_ne t_x
    have hT_pos : 0 < T := by
      rcases id hs_ne with ⟨x₀, hx₀s⟩
      have hle : t_x x₀ ≤ Finset.sup' s hs_ne t_x := Finset.le_sup' t_x hx₀s
      linarith [ht_x_pos x₀]
    refine ⟨T, hT_pos, fun y hyK t ht ↦ ?_⟩
    obtain ⟨x₀, hx₀s, hyU⟩ := mem_iUnion₂.mp (hs hyK)
    have htx_le : t_x x₀ ≤ T := by
      have hle : t_x x₀ ≤ Finset.sup' s hs_ne t_x := Finset.le_sup' t_x hx₀s
      linarith
    have hsub : 0 ≤ t - t_x x₀ := sub_nonneg.mpr (htx_le.trans ht)
    have hmem_orb : φ (t - t_x x₀) (φ (t_x x₀) y) ∈
        ⋃ z ∈ Metric.thickening δ M, φ.forwardOrbit z := by
      refine mem_iUnion₂.mpr ⟨φ (t_x x₀) y, hyU, ?_⟩
      rw [forwardOrbit_eq_image_Ici]
      exact ⟨t - t_x x₀, hsub, rfl⟩
    have hflow_eq : φ t y = φ (t - t_x x₀) (φ (t_x x₀) y) := by
      rw [← φ.map_add, sub_add_cancel]
    rw [hflow_eq]
    exact hεN (hδ_stab hmem_orb)

end LyapunovStability

end Papers.arxiv_2412_07100

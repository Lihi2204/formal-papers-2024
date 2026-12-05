module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.TerminatingChar
public import Mathlib.Topology.DerivedSet
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Basic

/-!
# Separation Lemma, Limit Points, and Fair/Unfair Consensus Characterizations

Munkres' separation lemma (`lem:separation`), limit-point characterizations of terminating
consensus (`cor:consensusseparation`), and fair/unfair execution characterizations
(`def:fairunfair`, `cor:consensusimpfair`) (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set
open scoped Topology

private lemma isClopen_of_pairwise_disjoint_open {X V : Type*} [TopologicalSpace X]
    {part : V → Set X} (hopen : ∀ v, IsOpen (part v))
    (hdisj : Pairwise (Disjoint on part)) (hcov : (⋃ v, part v) = Set.univ) (v : V) :
    IsClopen (part v) := by
  refine ⟨?_, hopen v⟩
  rw [← isOpen_compl_iff, compl_eq_univ_sdiff, ← hcov, iUnion_sdiff]
  refine isOpen_iUnion fun w ↦ ?_
  rcases eq_or_ne v w with rfl | hne
  · simp
  · simpa only [(hdisj hne.symm).sdiff_eq_left] using hopen w

section SeparationAndLimits

/-- A separation of a subspace `Y : Set X` is a pair of disjoint nonempty sets `A` and `B`
covering `Y`, neither of which contains a limit point of the other (`lem:separation`). -/
def IsSeparation {X : Type*} [TopologicalSpace X] (Y A B : Set X) : Prop :=
  Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Y ∧
    Disjoint A (derivedSet B) ∧ Disjoint B (derivedSet A)

/-- Definitional unfolding of `IsSeparation`. -/
theorem isSeparation_def {X : Type*} [TopologicalSpace X] (Y A B : Set X) :
    IsSeparation Y A B =
      (Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Y ∧
        Disjoint A (derivedSet B) ∧ Disjoint B (derivedSet A)) := by rfl

/-- Characterization of `IsSeparation`. -/
@[simp, grind =]
theorem isSeparation_iff {X : Type*} [TopologicalSpace X] {Y A B : Set X} :
    IsSeparation Y A B ↔
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Y ∧
        Disjoint A (derivedSet B) ∧ Disjoint B (derivedSet A) := by rfl

/-- Symmetry of a separation. -/
theorem IsSeparation.symm {X : Type*} [TopologicalSpace X] {Y A B : Set X}
    (h : IsSeparation Y A B) : IsSeparation Y B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- The first part of a separation of `Y` is a subset of `Y`. -/
theorem IsSeparation.subset_left {X : Type*} [TopologicalSpace X] {Y A B : Set X}
    (h : IsSeparation Y A B) : A ⊆ Y := h.2.2.2.1 ▸ Set.subset_union_left

/-- The second part of a separation of `Y` is a subset of `Y`. -/
theorem IsSeparation.subset_right {X : Type*} [TopologicalSpace X] {Y A B : Set X}
    (h : IsSeparation Y A B) : B ⊆ Y := h.2.2.2.1 ▸ Set.subset_union_right

private lemma isClosed_subtypeVal_of_disjoint_derivedSet {X : Type*} [TopologicalSpace X]
    {Y A B : Set X} (hAB : A ∪ B = Y) (hBA : Disjoint B (derivedSet A)) :
    IsClosed ((↑) ⁻¹' A : Set Y) := by
  refine isClosed_induced_iff.mpr ⟨closure A, isClosed_closure, ?_⟩
  ext ⟨y, hyY⟩; simp only [Set.mem_preimage]
  refine ⟨fun hycl ↦ ?_, fun hyA ↦ subset_closure hyA⟩
  rcases (closure_eq_self_union_derivedSet A).subset hycl with hyA | hyder
  · exact hyA
  · exact (hAB ▸ hyY).resolve_right fun hyB ↦ Set.disjoint_left.mp hBA hyB hyder

/-- Each piece of a separation of `Y` is clopen in the subspace topology of `Y`
(`lem:separation`). -/
theorem IsSeparation.isClopen_subtypeVal {X : Type*} [TopologicalSpace X] {Y A B : Set X}
    (h : IsSeparation Y A B) :
    IsClopen ((↑) ⁻¹' A : Set Y) ∧ IsClopen ((↑) ⁻¹' B : Set Y) := by
  have hcA := isClosed_subtypeVal_of_disjoint_derivedSet h.2.2.2.1 h.2.2.2.2.2
  have hcB := isClosed_subtypeVal_of_disjoint_derivedSet (Set.union_comm A B ▸ h.2.2.2.1)
    h.2.2.2.2.1
  have hcomplA : ((↑) ⁻¹' A : Set Y)ᶜ = ((↑) ⁻¹' B : Set Y) := by
    ext ⟨y, hyY⟩; simp only [Set.mem_compl_iff, Set.mem_preimage]
    exact ⟨fun hyA ↦ (h.2.2.2.1 ▸ hyY).resolve_left hyA,
      fun hyB hyA ↦ Set.disjoint_left.mp h.1 hyA hyB⟩
  have hcomplB : ((↑) ⁻¹' B : Set Y)ᶜ = ((↑) ⁻¹' A : Set Y) := by rw [← hcomplA, compl_compl]
  exact ⟨⟨hcA, isClosed_compl_iff.mp (hcomplA ▸ hcB)⟩,
    ⟨hcB, isClosed_compl_iff.mp (hcomplB ▸ hcA)⟩⟩

/-- Separation Lemma (`lem:separation`): a nonempty subspace `Y` of `X` is connected iff there
exists no separation of `Y`. -/
theorem isConnected_iff_not_exists_isSeparation {X : Type*} [TopologicalSpace X] {Y : Set X}
    (hYne : Y.Nonempty) :
    IsConnected Y ↔ ¬ ∃ A B : Set X, IsSeparation Y A B := by
  constructor
  · rintro hY ⟨A, B, hsep⟩
    have _pre : PreconnectedSpace Y := Subtype.preconnectedSpace hY.isPreconnected
    obtain ⟨a, ha⟩ := hsep.2.1
    have huniv : ((↑) ⁻¹' A : Set Y) = Set.univ :=
      hsep.isClopen_subtypeVal.1.eq_univ ⟨⟨a, hsep.subset_left ha⟩, ha⟩
    obtain ⟨b, hb⟩ := hsep.2.2.1
    have hbA : b ∈ A := by
      have : (⟨b, hsep.subset_right hb⟩ : Y) ∈ ((↑) ⁻¹' A : Set Y) := huniv ▸ Set.mem_univ _
      exact this
    exact Set.disjoint_left.mp hsep.1 hbA hb
  · intro hnosep
    by_contra hnot
    have hnotpre : ¬ IsPreconnected Y := fun hpre ↦ hnot ⟨hYne, hpre⟩
    rw [isPreconnected_iff_subset_of_disjoint] at hnotpre
    push Not at hnotpre
    obtain ⟨U, V, hUo, hVo, hYUV, hUVdisj, hnU, hnV⟩ := hnotpre
    let A := Y ∩ U
    let B := Y ∩ V
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦
      ((Set.ext_iff.mp hUVdisj x).mp ⟨hxA.1, hxA.2, hxB.2⟩).elim
    obtain ⟨xa, hxaY, hxaV⟩ := Set.not_subset.mp hnV
    obtain ⟨xb, hxbY, hxbU⟩ := Set.not_subset.mp hnU
    have hAB : A ∪ B = Y := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, A, B]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hxY ↦ (hYUV hxY).imp (⟨hxY, ·⟩) (⟨hxY, ·⟩)⟩
    have hABder : Disjoint A (derivedSet B) := Set.disjoint_left.mpr fun x hxA hxder ↦ by
      obtain ⟨y, hyU, hyB⟩ := (mem_closure_iff.mp (derivedSet_subset_closure B hxder)) U hUo hxA.2
      exact Set.disjoint_left.mp hdisj ⟨hyB.1, hyU⟩ hyB
    have hBAder : Disjoint B (derivedSet A) := Set.disjoint_left.mpr fun x hxB hxder ↦ by
      obtain ⟨y, hyV, hyA⟩ := (mem_closure_iff.mp (derivedSet_subset_closure A hxder)) V hVo hxB.2
      exact Set.disjoint_left.mp hdisj hyA ⟨hyA.1, hyV⟩
    exact hnosep ⟨A, B, hdisj, ⟨xa, hxaY, (hYUV hxaY).resolve_right hxaV⟩,
      ⟨xb, hxbY, (hYUV hxbY).resolve_left hxbU⟩, hAB, hABder, hBAder⟩

/-- For a finite partition of `X`, every member is clopen iff no member contains a limit point
of any other member. -/
theorem no_limit_point_iff_isClopen_partition {X V : Type*} [TopologicalSpace X] [Finite V]
    {part : V → Set X} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ) :
    (∀ v w, v ≠ w → Disjoint (part v) (derivedSet (part w))) ↔ ∀ v, IsClopen (part v) := by
  constructor
  · intro hnolim
    have hclosed : ∀ w, IsClosed (part w) := fun w ↦ by
      rw [isClosed_iff_derivedSet_subset]
      intro x hx
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
      by_cases hvw : v = w
      · exact hvw ▸ hv
      · exact False.elim (Set.disjoint_left.mp (hnolim v w hvw) hv hx)
    intro v
    refine ⟨hclosed v, ?_⟩
    rw [← isClosed_compl_iff, compl_eq_univ_sdiff, ← hcov, iUnion_sdiff]
    refine isClosed_iUnion_of_finite fun w ↦ ?_
    rcases eq_or_ne v w with rfl | hne
    · simp
    · simpa only [(hdisj hne.symm).sdiff_eq_left] using hclosed w
  · intro hcl v w hvw
    exact Set.disjoint_left.mpr fun x hxv hxder ↦ Set.disjoint_left.mp (hdisj hvw) hxv
      ((hcl w).isClosed.closure_subset (derivedSet_subset_closure _ hxder))

/-- A point `ρ` is a *fair* limit point with respect to topology `τ` and partition `part` if
sequences from two distinct cells both converge to `ρ` (`def:fairunfair`). -/
def IsFairLimit {X : Type*} (τ : TopologicalSpace X) {V : Type*} (part : V → Set X)
    (ρ : X) : Prop :=
  ∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
    Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
    Filter.Tendsto β Filter.atTop (@nhds X τ ρ)

/-- Definitional unfolding of `IsFairLimit`. -/
theorem isFairLimit_def {X : Type*} (τ : TopologicalSpace X) {V : Type*} (part : V → Set X)
    (ρ : X) :
    IsFairLimit τ part ρ =
      (∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
        Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
        Filter.Tendsto β Filter.atTop (@nhds X τ ρ)) := by rfl

/-- Characterization of `IsFairLimit`. -/
@[simp, grind =]
theorem isFairLimit_iff {X : Type*} (τ : TopologicalSpace X) {V : Type*} (part : V → Set X)
    (ρ : X) :
    IsFairLimit τ part ρ ↔
      ∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
        Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
        Filter.Tendsto β Filter.atTop (@nhds X τ ρ) := by rfl

/-- Two points `ρ, ρ'` form a pair of *unfair* limit executions with respect to `τ`, `d`, and
partition `part` if sequences from two distinct cells converge to `ρ` and `ρ'` respectively while
`d ρ ρ' = 0` (`def:fairunfair`). -/
def AreUnfairLimitPair {X : Type*} (τ : TopologicalSpace X) (d : X → X → ℝ) {V : Type*}
    (part : V → Set X) (ρ ρ' : X) : Prop :=
  ∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
    Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
    Filter.Tendsto β Filter.atTop (@nhds X τ ρ') ∧ d ρ ρ' = 0

/-- Definitional unfolding of `AreUnfairLimitPair`. -/
theorem areUnfairLimitPair_def {X : Type*} (τ : TopologicalSpace X) (d : X → X → ℝ)
    {V : Type*} (part : V → Set X) (ρ ρ' : X) :
    AreUnfairLimitPair τ d part ρ ρ' =
      (∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
        Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
        Filter.Tendsto β Filter.atTop (@nhds X τ ρ') ∧ d ρ ρ' = 0) := by rfl

/-- Characterization of `AreUnfairLimitPair`. -/
@[simp, grind =]
theorem areUnfairLimitPair_iff {X : Type*} (τ : TopologicalSpace X) (d : X → X → ℝ)
    {V : Type*} (part : V → Set X) (ρ ρ' : X) :
    AreUnfairLimitPair τ d part ρ ρ' ↔
      ∃ v w, v ≠ w ∧ ∃ α β : ℕ → X, (∀ k, α k ∈ part v) ∧ (∀ k, β k ∈ part w) ∧
        Filter.Tendsto α Filter.atTop (@nhds X τ ρ) ∧
        Filter.Tendsto β Filter.atTop (@nhds X τ ρ') ∧ d ρ ρ' = 0 := by rfl

/-- In `Metric.weakMetricTopology d`, a finite partition is clopen iff there is neither any
fair limit point nor any unfair limit pair (`cor:consensusimpfair`). -/
theorem isClopen_partition_iff_no_fair_no_unfair {X V : Type*} [Finite V] (d : X → X → ℝ)
    {part : V → Set X} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ) :
    (∀ v, @IsClopen X (Metric.weakMetricTopology d) (part v)) ↔
      (¬ ∃ ρ : X, IsFairLimit (Metric.weakMetricTopology d) part ρ) ∧
        ¬ ∃ ρ ρ' : X, AreUnfairLimitPair (Metric.weakMetricTopology d) d part ρ ρ' := by
  let _inst : TopologicalSpace X := Metric.weakMetricTopology d
  constructor
  · intro hcl
    refine ⟨?_, ?_⟩
    · rintro ⟨ρ, v, w, hvw, α, β, hα, hβ, htα, htβ⟩
      exact Set.disjoint_left.mp (hdisj hvw)
        ((hcl v).isClosed.mem_of_tendsto htα (Eventually.of_forall hα))
        ((hcl w).isClosed.mem_of_tendsto htβ (Eventually.of_forall hβ))
    · rintro ⟨ρ, ρ', v, w, hvw, α, β, hα, hβ, htα, htβ, hd0⟩
      have hρv := (hcl v).isClosed.mem_of_tendsto htα (Eventually.of_forall hα)
      have hρ'w := (hcl w).isClosed.mem_of_tendsto htβ (Eventually.of_forall hβ)
      obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp (hcl v).isOpen) ρ hρv
      exact Set.disjoint_left.mp (hdisj hvw)
        (hball (by rw [QuasiUniformity.mem_forwardOpenBall, hd0]; exact hr)) hρ'w
  · rintro ⟨hnofair, _⟩
    by_contra hnotcl
    have hnotopen : ¬ ∀ v, @IsOpen X (Metric.weakMetricTopology d) (part v) :=
      fun hopen ↦ hnotcl (isClopen_of_pairwise_disjoint_open hopen hdisj hcov)
    push Not at hnotopen
    obtain ⟨v, hv⟩ := hnotopen
    rw [Metric.isOpen_weakMetricTopology_iff] at hv
    push Not at hv
    obtain ⟨ρ, hρv, hball⟩ := hv
    choose γ hγball hγnot using fun k : ℕ ↦
      Set.not_subset.mp (hball ((2 : ℝ) ^ (-(k : ℤ))) (zpow_pos (by norm_num) _))
    choose w hw using fun k : ℕ ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (γ k))
    obtain ⟨w₀, hw₀inf⟩ := Finite.exists_infinite_fiber w
    have hne : v ≠ w₀ := by
      obtain ⟨k, hk⟩ := hw₀inf.nonempty
      exact fun heq ↦ hγnot k (heq ▸ (hk : w k = w₀) ▸ hw k)
    have hw₀set : (w ⁻¹' {w₀}).Infinite := Set.infinite_coe_iff.mp hw₀inf
    let φ : ℕ → ℕ := Nat.nth (· ∈ w ⁻¹' {w₀})
    have hφ_mem : ∀ k, w (φ k) = w₀ := fun k ↦ Nat.nth_mem_of_infinite hw₀set k
    have hφ_le : ∀ k, k ≤ φ k := (Nat.nth_strictMono hw₀set).id_le
    refine hnofair ⟨ρ, v, w₀, hne, fun _ ↦ ρ, fun k ↦ γ (φ k), fun _ ↦ hρv,
      fun k ↦ (hφ_mem k) ▸ hw (φ k), tendsto_const_nhds,
      tendsto_weakMetricTopology_of_lt_inv_two_pow fun k ↦ ?_⟩
    have hlt := QuasiUniformity.mem_forwardOpenBall.mp (hγball (φ k))
    have hpow : (2 : ℝ) ^ (-(φ k : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.ofNat_le.mpr (hφ_le k)))
    exact hlt.trans_le hpow

/-- Equivalence between absence of limit points between distinct cells and absence of fair and
unfair limit executions in `Metric.weakMetricTopology d`. -/
theorem no_limit_point_iff_no_fair_no_unfair {X V : Type*} [Finite V] (d : X → X → ℝ)
    {part : V → Set X} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ) :
    (∀ v w, v ≠ w → Disjoint (part v) (@derivedSet X (Metric.weakMetricTopology d) (part w))) ↔
      (¬ ∃ ρ : X, IsFairLimit (Metric.weakMetricTopology d) part ρ) ∧
        ¬ ∃ ρ ρ' : X, AreUnfairLimitPair (Metric.weakMetricTopology d) d part ρ ρ' :=
  (@no_limit_point_iff_isClopen_partition X V (Metric.weakMetricTopology d) _ part hdisj hcov).trans
    (isClopen_partition_iff_no_fair_no_unfair d hdisj hcov)

end SeparationAndLimits

namespace SystemModel

section ConsensusLimits

variable {P C V : Type*} (M : SystemModel P C V)

/-- Separation-based characterization of non-uniform terminating consensus
(`cor:consensusseparation`). -/
theorem solvesNonUnifTerminating_iff_no_limit_point [Finite P] [Finite V] :
    (∃ Δ : P → C → Option V, M.SolvesNonUnifTerminating Δ) ↔
      ∃ part : V → Set M.admissible,
        (∀ v w, v ≠ w → Disjoint (part v) (@derivedSet M.admissible M.nonunifTopology (part w))) ∧
        Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
        (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) := by
  rw [M.solvesNonUnifTerminating_iff_partition_clopen]
  exact ⟨fun ⟨part, hcl, hdisj, hcov, hval⟩ ↦
      ⟨part, (@no_limit_point_iff_isClopen_partition M.admissible V M.nonunifTopology _ part
        hdisj hcov).mpr hcl, hdisj, hcov, hval⟩,
    fun ⟨part, hlim, hdisj, hcov, hval⟩ ↦
      ⟨part, (@no_limit_point_iff_isClopen_partition M.admissible V M.nonunifTopology _ part
        hdisj hcov).mp hlim, hdisj, hcov, hval⟩⟩

private lemma exists_pair_dist_lt_of_not_clopen [Finite V] {d : M.admissible → M.admissible → ℝ}
    {part : V → Set M.admissible} (hnotcl : ¬ ∀ v, @IsClopen M.admissible
      (Metric.weakMetricTopology d) (part v))
    (hdisj : Pairwise (Disjoint on part)) (hcov : (⋃ v, part v) = Set.univ) :
    ∃ v w, v ≠ w ∧ ∀ ε : ℝ, 0 < ε → ∃ γ ∈ part v, ∃ δ ∈ part w, d γ δ < ε := by
  have hnotopen : ¬ ∀ v, @IsOpen M.admissible (Metric.weakMetricTopology d) (part v) :=
    fun hopen ↦ hnotcl (@isClopen_of_pairwise_disjoint_open _ _ (Metric.weakMetricTopology d)
      part hopen hdisj hcov)
  push Not at hnotopen
  obtain ⟨v, hv⟩ := hnotopen
  rw [Metric.isOpen_weakMetricTopology_iff] at hv
  push Not at hv
  obtain ⟨ρ, hρv, hball⟩ := hv
  choose δ hδball hδnot using fun k : ℕ ↦
    Set.not_subset.mp (hball ((2 : ℝ) ^ (-(k : ℤ))) (zpow_pos (by norm_num) _))
  choose w hw using fun k : ℕ ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (δ k))
  obtain ⟨w₀, hw₀inf⟩ := Finite.exists_infinite_fiber w
  have hne : v ≠ w₀ := by
    obtain ⟨k, hk⟩ := hw₀inf.nonempty
    exact fun heq ↦ hδnot k (heq ▸ (hk : w k = w₀) ▸ hw k)
  refine ⟨v, w₀, hne, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_inv_two_pow_lt hε
  obtain ⟨k, hkmem, hKlt⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hw₀inf) K
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(K : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.ofNat_le.mpr hKlt.le))
  exact ⟨ρ, hρv, δ k, (hkmem : w k = w₀) ▸ hw k,
    (QuasiUniformity.mem_forwardOpenBall.mp (hδball k)).trans (hpow.trans_lt hK)⟩

private lemma exists_sInf_eq_zero_of_not_clopen [Finite V] {d : M.admissible → M.admissible → ℝ}
    (hd_nn : ∀ γ δ, 0 ≤ d γ δ) {part : V → Set M.admissible}
    (hnotcl : ¬ ∀ v, @IsClopen M.admissible (Metric.weakMetricTopology d) (part v))
    (hdisj : Pairwise (Disjoint on part)) (hcov : (⋃ v, part v) = Set.univ) :
    ∃ v w, v ≠ w ∧ (part v).Nonempty ∧ (part w).Nonempty ∧
      {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, d γ δ = r}.Nonempty ∧
      sInf {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, d γ δ = r} = 0 := by
  obtain ⟨v, w, hne, hlt⟩ := exists_pair_dist_lt_of_not_clopen M hnotcl hdisj hcov
  obtain ⟨γ₀, hγ₀, δ₀, hδ₀, _⟩ := hlt 1 zero_lt_one
  refine ⟨v, w, hne, ⟨γ₀, hγ₀⟩, ⟨δ₀, hδ₀⟩, ⟨d γ₀ δ₀, γ₀, hγ₀, δ₀, hδ₀, rfl⟩,
    le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨γ, _, δ, _, h⟩ ↦ h ▸ hd_nn γ δ)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ, δ, hδ, _⟩ := hlt ε hε
  have hbdd : BddBelow {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, d γ δ = r} :=
    ⟨0, fun _ ⟨γ', _, δ', _, h⟩ ↦ h ▸ hd_nn γ' δ'⟩
  exact (csInf_le hbdd ⟨γ, hγ, δ, hδ, rfl⟩).trans (by linarith)

/-- If non-uniform terminating consensus is unsolvable, any valid partition has two distinct
decision sets at arbitrarily small `nonunifDist` distance. -/
theorem exists_nonunifDist_lt_of_not_solvesNonUnifTerminating [Finite P] [Finite V]
    (hunsolv : ¬ ∃ Δ : P → C → Option V, M.SolvesNonUnifTerminating Δ)
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ)
    (hval : ∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :
    ∃ v w, v ≠ w ∧ ∀ ε : ℝ, 0 < ε → ∃ γ ∈ part v, ∃ δ ∈ part w, M.nonunifDist γ.1 δ.1 < ε := by
  have hnotcl : ¬ ∀ v, @IsClopen M.admissible M.nonunifTopology (part v) := fun hcl ↦
    hunsolv (M.solvesNonUnifTerminating_iff_partition_clopen.mpr ⟨part, hcl, hdisj, hcov, hval⟩)
  rw [nonunifTopology_def] at hnotcl
  exact exists_pair_dist_lt_of_not_clopen M hnotcl hdisj hcov

/-- Infimum-distance consequence of unsolvability of non-uniform terminating consensus. -/
theorem exists_nonunifDist_sInf_eq_zero_of_not_solvesNonUnifTerminating [Finite P] [Finite V]
    (hunsolv : ¬ ∃ Δ : P → C → Option V, M.SolvesNonUnifTerminating Δ)
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ)
    (hval : ∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :
    ∃ v w, v ≠ w ∧ (part v).Nonempty ∧ (part w).Nonempty ∧
      {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, M.nonunifDist γ.1 δ.1 = r}.Nonempty ∧
      sInf {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, M.nonunifDist γ.1 δ.1 = r} = 0 := by
  have hnotcl : ¬ ∀ v, @IsClopen M.admissible M.nonunifTopology (part v) := fun hcl ↦
    hunsolv (M.solvesNonUnifTerminating_iff_partition_clopen.mpr ⟨part, hcl, hdisj, hcov, hval⟩)
  rw [nonunifTopology_def] at hnotcl
  exact exists_sInf_eq_zero_of_not_clopen M (fun γ δ ↦ M.nonunifDist_nonneg γ.1 δ.1)
    hnotcl hdisj hcov

/-- Fair/unfair equivalence for non-uniform limit-point separation (`cor:consensusimpfair`). -/
theorem nonunif_no_limit_point_iff_no_fair_no_unfair [Finite V]
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ) :
    (∀ v w, v ≠ w → Disjoint (part v) (@derivedSet M.admissible M.nonunifTopology (part w))) ↔
      (¬ ∃ ρ : M.admissible, IsFairLimit M.nonunifTopology part ρ) ∧
        ¬ ∃ ρ ρ' : M.admissible,
          AreUnfairLimitPair M.nonunifTopology (fun γ δ ↦ M.nonunifDist γ.1 δ.1) part ρ ρ' := by
  rw [SystemModel.nonunifTopology_def]
  exact no_limit_point_iff_no_fair_no_unfair (fun γ δ : M.admissible ↦ M.nonunifDist γ.1 δ.1)
    hdisj hcov

/-- Separation-based characterization of uniform terminating consensus under locally observable
obedience. -/
theorem solvesUnifTerminating_iff_no_limit_point [Finite P] [Nonempty P] [Finite V]
    (hob : ∀ ⦃γ δ : ℕ → C⦄, γ ∈ M.admissible → δ ∈ M.admissible → ∀ p t s,
      M.indist p (γ t) (δ s) → p ∈ M.ob (δ s) → p ∈ M.ob (γ t)) :
    (∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ) ↔
      ∃ part : V → Set M.admissible,
        (∀ v w, v ≠ w → Disjoint (part v) (@derivedSet M.admissible M.unifTopology (part w))) ∧
        Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
        (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) := by
  rw [M.solvesUnifTerminating_iff_partition_clopen hob]
  exact ⟨fun ⟨part, hcl, hdisj, hcov, hval⟩ ↦
      ⟨part, (@no_limit_point_iff_isClopen_partition M.admissible V M.unifTopology _ part
        hdisj hcov).mpr hcl, hdisj, hcov, hval⟩,
    fun ⟨part, hlim, hdisj, hcov, hval⟩ ↦
      ⟨part, (@no_limit_point_iff_isClopen_partition M.admissible V M.unifTopology _ part
        hdisj hcov).mp hlim, hdisj, hcov, hval⟩⟩

/-- If uniform terminating consensus is unsolvable (under locally observable obedience), any valid
partition has two distinct decision sets at arbitrarily small `unifDist` distance. -/
theorem exists_unifDist_lt_of_not_solvesUnifTerminating [Finite P] [Nonempty P] [Finite V]
    (hob : ∀ ⦃γ δ : ℕ → C⦄, γ ∈ M.admissible → δ ∈ M.admissible → ∀ p t s,
      M.indist p (γ t) (δ s) → p ∈ M.ob (δ s) → p ∈ M.ob (γ t))
    (hunsolv : ¬ ∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ)
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ)
    (hval : ∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :
    ∃ v w, v ≠ w ∧ ∀ ε : ℝ, 0 < ε → ∃ γ ∈ part v, ∃ δ ∈ part w, M.unifDist γ.1 δ.1 < ε := by
  have hnotcl : ¬ ∀ v, @IsClopen M.admissible M.unifTopology (part v) := fun hcl ↦
    hunsolv ((M.solvesUnifTerminating_iff_partition_clopen hob).mpr ⟨part, hcl, hdisj, hcov, hval⟩)
  rw [unifTopology_def] at hnotcl
  exact exists_pair_dist_lt_of_not_clopen M hnotcl hdisj hcov

/-- Infimum-distance consequence of unsolvability of uniform terminating consensus under locally
observable obedience. -/
theorem exists_unifDist_sInf_eq_zero_of_not_solvesUnifTerminating [Finite P] [Nonempty P] [Finite V]
    (hob : ∀ ⦃γ δ : ℕ → C⦄, γ ∈ M.admissible → δ ∈ M.admissible → ∀ p t s,
      M.indist p (γ t) (δ s) → p ∈ M.ob (δ s) → p ∈ M.ob (γ t))
    (hunsolv : ¬ ∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ)
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ)
    (hval : ∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :
    ∃ v w, v ≠ w ∧ (part v).Nonempty ∧ (part w).Nonempty ∧
      {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, M.unifDist γ.1 δ.1 = r}.Nonempty ∧
      sInf {r : ℝ | ∃ γ ∈ part v, ∃ δ ∈ part w, M.unifDist γ.1 δ.1 = r} = 0 := by
  have hnotcl : ¬ ∀ v, @IsClopen M.admissible M.unifTopology (part v) := fun hcl ↦
    hunsolv ((M.solvesUnifTerminating_iff_partition_clopen hob).mpr ⟨part, hcl, hdisj, hcov, hval⟩)
  rw [unifTopology_def] at hnotcl
  exact exists_sInf_eq_zero_of_not_clopen M (fun γ δ ↦ M.unifDist_nonneg γ.1 δ.1)
    hnotcl hdisj hcov

/-- Fair/unfair equivalence for uniform limit-point separation. -/
theorem unif_no_limit_point_iff_no_fair_no_unfair [Finite V]
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part))
    (hcov : (⋃ v, part v) = Set.univ) :
    (∀ v w, v ≠ w → Disjoint (part v) (@derivedSet M.admissible M.unifTopology (part w))) ↔
      (¬ ∃ ρ : M.admissible, IsFairLimit M.unifTopology part ρ) ∧
        ¬ ∃ ρ ρ' : M.admissible,
          AreUnfairLimitPair M.unifTopology (fun γ δ ↦ M.unifDist γ.1 δ.1) part ρ ρ' := by
  rw [SystemModel.unifTopology_def]
  exact no_limit_point_iff_no_fair_no_unfair (fun γ δ : M.admissible ↦ M.unifDist γ.1 δ.1)
    hdisj hcov

end ConsensusLimits

end SystemModel

end Papers.arxiv_2411_07106

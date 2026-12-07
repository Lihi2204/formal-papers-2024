module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v2,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.WeakMeanMetric
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Almost Weak Mean Equicontinuity and Semi-Open Factors

This module establishes the topological and Baire-category characterization of weak mean
equicontinuity and weak equicontinuity in the mean, the `IsPointTransitive` vs.
`IsTopologicallyTransitive` dichotomy and counterexamples, the minimal equivalence between the two
equicontinuity notions, and preservation along open-at-a-point and semi-open semiconjugacies.

## Main declarations

* `Papers.arxiv_2401_09741.IsTopologicallyTransitive.residual_isTransitivePoint`,
  `IsTopologicallyTransitive.isPointTransitive`,
  `IsTopologicallyTransitive.exists_pos_iterate_mem`,
  `isTopologicallyTransitive_or_isolated_transitivePoint`,
  `IsPointTransitive.isTopologicallyTransitive_or_exists_isOpen_singleton`,
  `IsSemiOpenMap.residual_isOpenMapAt`, `main_tex_245_bool_counterexample`: Baire-category
  transitivity, point-transitivity dichotomy, and semi-open factor helpers.
* `Papers.arxiv_2401_09741.optionPiBoolDist`, `optionPiBoolMetricSpace`,
  `optionPiBool_compact`, `boolShift`, `exists_ball_upperWeakMeanDist_ge_boolShift`,
  `optionPiBoolPtShift`: shared `Option (ℕ → Bool)` and full-shift counterexample machinery.
* `Papers.arxiv_2401_09741.isOpen_weakMeanEquicontinuousSetEps`,
  `preimage_weakMeanEquicontinuousSetEps_subset`, `weakMeanEquicontinuousSet_eq_iInter`,
  `isGδ_weakMeanEquicontinuousSet`: Proposition 4.1.
* `Papers.arxiv_2401_09741.weakMeanEquicontinuousSet_eq_empty_or_residual`,
  `prop4_2_part1_counterexample`,
  `IsAlmostWeaklyMeanEquicontinuous.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint`,
  `IsMinimalMap.isWeaklyMeanEquicontinuous_of_isAlmostWeaklyMeanEquicontinuous`: Proposition 4.2
  (repaired under `IsTopologicallyTransitive` and refuted under `IsPointTransitive`).
* `isWeaklyMeanEquicontinuousPt_and_upperWeakMeanDist_eq_zero_of_mem_closure_orbit`:
  Proposition 4.3.
* `Papers.arxiv_2401_09741.isOpen_weakEquicontinuousInMeanSetEps`,
  `preimage_weakEquicontinuousInMeanSetEps_subset`, `weakEquicontinuousInMeanSet_eq_iInter`,
  `isGδ_weakEquicontinuousInMeanSet`, `prop4_4_part2_counterexample`,
  `prop4_4_part2_pointTransitive_counterexample`,
  `weakEquicontinuousInMeanSet_eq_empty_or_residual`,
  `IsAlmostWeaklyEquicontinuousInMean.isWeaklyEquicontinuousInMeanPt_of_isTransitivePoint`,
  `IsMinimalMap.isWeaklyEquicontinuousInMean_of_isAlmostWeaklyEquicontinuousInMean`: Proposition 4.4
  and counterexamples + repaired transitive formulation of part (2).
* `IsMinimalMap.isWeaklyMeanEquicontinuous_iff_isWeaklyEquicontinuousInMean`: Theorem 4.5.
* `Papers.arxiv_2401_09741.IsTopologicalSemiconj.isWeaklyMeanEquicontinuousPt_of_isOpenMapAt`,
  `IsTopologicalSemiconj.isAlmostWeaklyMeanEquicontinuous_of_isSemiOpenMap`: Theorems 4.7 and 4.8.

## Source correspondence

* Section 4 (`main.tex`, lines 469–620): Propositions 4.1–4.4,
  Theorem 4.5, and Theorems 4.7–4.8 (Remark 4.6 is treated in the tuples module).

## Formalization Notes

* `main.tex:245` defines transitivity as point-transitivity yet claims $\mathrm{Trans}(X, T)$ is
  dense $G_\delta$; `main_tex_245_bool_counterexample` refutes this on `Bool`, and
  `isTopologicallyTransitive_or_isolated_transitivePoint` characterizes the exact obstruction.
* Proposition 4.2(1) (`main.tex:523`) and Proposition 4.4(2) (`main.tex:545`) state the
  empty-or-residual dichotomy under point-transitivity (or omitting transitivity in Proposition
  4.4(2)); `prop4_2_part1_counterexample`, `prop4_4_part2_counterexample`, and
  `prop4_4_part2_pointTransitive_counterexample` refute the literal claims on
  `Option (ℕ → Bool)`, while `weakMeanEquicontinuousSet_eq_empty_or_residual` and
  `weakEquicontinuousInMeanSet_eq_empty_or_residual` prove the repaired claims under
  `Dynamics.IsTopologicallyTransitive T`.
* Theorem 4.5 (`main.tex:571`) writes an unscaled splitting into `S_k` and `S_n` without a
  boundary-shift error term; the formal proof uses the exact shift bound `2 * k * diam(X) / n`.
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology

/-! ### Shared Transitive and Semi-Open Baire Helpers -/

section TransitiveAndSemiOpenHelpers

private lemma transitivePoints_eq_biInter {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (T : X → X) :
    {x : X | Dynamics.IsTransitivePoint T x} =
      ⋂ U ∈ {U ∈ TopologicalSpace.countableBasis X | U.Nonempty},
        ⋃ n : ℕ, T^[n] ⁻¹' U := by
  ext x
  simp only [Set.mem_ofPred_eq, Dynamics.isTransitivePoint_iff, Set.mem_iInter,
    Set.mem_iUnion, Set.mem_preimage]
  rw [(TopologicalSpace.isBasis_countableBasis X).dense_iff]
  exact ⟨fun h U hU ↦ by obtain ⟨_, hnU, n, rfl⟩ := h U hU.1 hU.2; exact ⟨n, hnU⟩,
    fun h U hU hUne ↦ by obtain ⟨n, hnU⟩ := h U ⟨hU, hUne⟩; exact ⟨T^[n] x, hnU, n, rfl⟩⟩

/-- For a continuous map on a second-countable space, the set of points with dense forward orbit is
a $G_\delta$ set. -/
theorem isGδ_isTransitivePoint {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {T : X → X} (hT : Continuous T) :
    IsGδ {x : X | Dynamics.IsTransitivePoint T x} := by
  rw [transitivePoints_eq_biInter T]
  exact IsGδ.biInter_of_isOpen
    ((TopologicalSpace.countable_countableBasis X).mono (Set.sep_subset _ _)) fun U hU ↦
    isOpen_iUnion fun n ↦
      (TopologicalSpace.isOpen_of_mem_countableBasis (Set.mem_sep_iff.mp hU).1).preimage
        (hT.iterate n)

/-- On a compact metric space, the set of transitive points of a continuous topologically
transitive map is residual. -/
theorem IsTopologicallyTransitive.residual_isTransitivePoint {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsTopologicallyTransitive T) :
    {x : X | Dynamics.IsTransitivePoint T x} ∈ residual X := by
  have hB : {U ∈ TopologicalSpace.countableBasis X | U.Nonempty}.Countable :=
    (TopologicalSpace.countable_countableBasis X).mono (Set.sep_subset _ _)
  rw [transitivePoints_eq_biInter T, countable_bInter_mem hB]
  intro U hU
  have hUmem := Set.mem_sep_iff.mp hU
  have hUopen : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hUmem.1
  refine residual_of_dense_open (isOpen_iUnion fun n ↦ hUopen.preimage (hT.iterate n)) ?_
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨n, y, hyV, hyU⟩ :=
    (Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans) V U hV hVne hUopen hUmem.2
  exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyU⟩⟩

/-- On a compact metric space, the set of transitive points of a continuous topologically
transitive map is dense. -/
theorem IsTopologicallyTransitive.dense_isTransitivePoint {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsTopologicallyTransitive T) :
    Dense {x : X | Dynamics.IsTransitivePoint T x} :=
  dense_of_mem_residual (IsTopologicallyTransitive.residual_isTransitivePoint hT htrans)

/-- On a nonempty compact metric space, every continuous topologically transitive map is
point-transitive. -/
theorem IsTopologicallyTransitive.isPointTransitive {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsTopologicallyTransitive T) :
    Dynamics.IsPointTransitive T :=
  (IsTopologicallyTransitive.dense_isTransitivePoint hT htrans).nonempty

/-- Every transitive point of a continuous topologically transitive map on a metric space visits
every nonempty open set at some positive iterate `k ≥ 1`. -/
theorem IsTopologicallyTransitive.exists_pos_iterate_mem {X : Type*} [MetricSpace X] {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) {x : X}
    (hx : Dynamics.IsTransitivePoint T x) {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ k : ℕ, 1 ≤ k ∧ T^[k] x ∈ U := by
  obtain ⟨_, hmemU, ⟨n₀, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty
    U hU hUne
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · simp only [Function.iterate_zero_apply] at hmemU
    rcases subsingleton_or_nontrivial X with hsub | hnt
    · refine ⟨1, le_rfl, ?_⟩
      rwa [Subsingleton.elim (T^[1] x) x]
    · obtain ⟨y, hyx⟩ := exists_ne x
      obtain ⟨A, B, hA, hB, hxA, hyB, hdisj⟩ := t2_separation hyx.symm
      obtain ⟨p, z, hzB, hzpU⟩ :=
        (Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans) B (U ∩ A)
          hB ⟨y, hyB⟩ (hU.inter hA) ⟨x, hmemU, hxA⟩
      have hp : 1 ≤ p := by
        by_contra hp0; obtain rfl : p = 0 := by omega
        have hzp0 : z ∈ U ∩ A := by simpa using hzpU
        exact Set.disjoint_left.mp hdisj hzp0.2 hzB
      obtain ⟨_, hw, ⟨m, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty
        _ (hB.inter ((hU.inter hA).preimage (hT.iterate p))) ⟨z, hzB, hzpU⟩
      refine ⟨p + m, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact hw.2.1
  · exact ⟨n₀, hn₀, hmemU⟩

/-- For a continuous map on a Hausdorff space with a transitive point `x₀`, either the system is
topologically transitive or `{x₀}` is open and `x₀` never returns to itself under positive
iterates. -/
theorem isTopologicallyTransitive_or_isolated_transitivePoint {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : X → X} (hT : Continuous T) {x₀ : X}
    (hx₀ : Dynamics.IsTransitivePoint T x₀) :
    Dynamics.IsTopologicallyTransitive T ∨
      (IsOpen ({x₀} : Set X) ∧ ∀ n : ℕ, T^[n + 1] x₀ ≠ x₀) := by
  classical
  rw [or_iff_not_imp_right]
  intro hnot
  rw [Dynamics.isTransitivePoint_iff] at hx₀
  rw [Dynamics.isTopologicallyTransitive_iff]
  by_cases hret : ∃ n : ℕ, T^[n + 1] x₀ = x₀
  · obtain ⟨n, hn⟩ := hret
    have hper : ∀ q : ℕ, T^[q * (n + 1)] x₀ = x₀ := fun q ↦ Nat.rec (by simp)
      (fun q ih ↦ by rw [Nat.succ_mul, Function.iterate_add_apply, hn, ih]) q
    intro U V hU hUne hV hVne
    obtain ⟨_, haU, ⟨a, rfl⟩⟩ := hx₀.inter_open_nonempty U hU hUne
    obtain ⟨_, hbV, ⟨b, rfl⟩⟩ := hx₀.inter_open_nonempty V hV hVne
    have hle : a ≤ a * (n + 1) + b := by nlinarith [Nat.succ_pos n]
    refine ⟨a * (n + 1) + b - a, T^[b] x₀, ⟨T^[a] x₀, haU, ?_⟩, hbV⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, add_comm (a * (n + 1)) b,
      Function.iterate_add_apply, hper a]
  · push Not at hret
    have hnotopen : ¬ IsOpen ({x₀} : Set X) := fun ho ↦ hnot ⟨ho, hret⟩
    intro U V hU hUne hV hVne
    obtain ⟨_, hkU, ⟨k, rfl⟩⟩ := hx₀.inter_open_nonempty U hU hUne
    let S : Finset X := (Finset.range k).image fun i ↦ T^[i] x₀
    by_cases hrem : (V \ (S : Set X)).Nonempty
    · obtain ⟨_, ⟨hmV, hmS⟩, ⟨m, rfl⟩⟩ :=
        hx₀.inter_open_nonempty (V \ (S : Set X)) (hV.sdiff (Finset.finite_toSet S).isClosed) hrem
      have hkm : k ≤ m := by
        by_contra hlt; push Not at hlt
        exact hmS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hlt, rfl⟩))
      exact ⟨m - k, T^[m] x₀,
        ⟨T^[k] x₀, hkU, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]⟩, hmV⟩
    · exfalso
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hrem
      obtain ⟨v, hvV⟩ := hVne
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hrem hvV))
      have hv_open : IsOpen ({v} : Set X) := by
        have heq : ({v} : Set X) = V \ ((S.erase v : Finset X) : Set X) := by
          ext y; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase]
          exact ⟨by rintro rfl; exact ⟨hvV, fun h ↦ h.1 rfl⟩,
            fun ⟨hyV, hne⟩ ↦ by by_contra hne'; exact hne ⟨hne', Finset.mem_coe.mp (hrem hyV)⟩⟩
        rw [heq]; exact hV.sdiff (Finset.finite_toSet (S.erase v)).isClosed
      have hpre_ne : ((T^[j] ⁻¹' {v}) \ {x₀}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have heq : ({x₀} : Set X) = T^[j] ⁻¹' {v} :=
          Set.Subset.antisymm (Set.singleton_subset_iff.mpr (by simp [hj])) hemp
        exact hnotopen (heq ▸ hv_open.preimage (hT.iterate j))
      obtain ⟨_, ⟨hjm, hmx₀⟩, ⟨m, rfl⟩⟩ :=
        hx₀.inter_open_nonempty _ ((hv_open.preimage (hT.iterate j)).sdiff isClosed_singleton)
          hpre_ne
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hmx₀ (by simp [h0])
      have hper_j : T^[j + m] x₀ = T^[j] x₀ := by
        rw [Function.iterate_add_apply]
        exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hjm)).trans hj.symm
      have hdiv : ∀ q : ℕ, T^[j + m * q] x₀ = T^[j] x₀ := fun q ↦ Nat.rec rfl (fun q ih ↦ by
        rw [show j + m * (q + 1) = m * q + (j + m) from by ring, Function.iterate_add_apply,
          hper_j, ← Function.iterate_add_apply, add_comm, ih]) q
      have hmod : ∀ t : ℕ,
          T^[t] x₀ ∈ ((Finset.range (j + m)).image fun i ↦ T^[i] x₀ : Finset X) := fun t ↦ by
        rcases lt_or_ge t (j + m) with ht | ht
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
        · have hdm := Nat.div_add_mod (t - j) m
          have hdecomp : t = (t - j) % m + (j + m * ((t - j) / m)) := by omega
          rw [show T^[t] x₀ = T^[j + (t - j) % m] x₀ from by
            conv_lhs => rw [hdecomp, Function.iterate_add_apply, hdiv ((t - j) / m),
              ← Function.iterate_add_apply, add_comm]]
          exact Finset.mem_image.mpr ⟨j + (t - j) % m,
            Finset.mem_range.mpr (Nat.add_lt_add_left (Nat.mod_lt _ hm_pos) j), rfl⟩
      have huniv : (Set.univ : Set X) ⊆
          ((Finset.range (j + m)).image fun i ↦ T^[i] x₀ : Finset X) := by
        rw [← hx₀.closure_eq]
        exact closure_minimal (Set.range_subset_iff.mpr fun t ↦ Finset.mem_coe.mpr (hmod t))
          (Finset.finite_toSet _).isClosed
      have hfin : Set.Finite ({x₀}ᶜ : Set X) :=
        ((Finset.range (j + m)).image fun i ↦ T^[i] x₀).finite_toSet.subset
          fun y _ ↦ huniv (Set.mem_univ y)
      exact hnotopen (by rw [← compl_compl ({x₀} : Set X)]; exact hfin.isClosed.isOpen_compl)

/-- Every continuous point-transitive map on a Hausdorff space is either topologically transitive
or admits an isolated transitive point that never returns to itself under positive iterates. -/
theorem IsPointTransitive.isTopologicallyTransitive_or_exists_isOpen_singleton {X : Type*}
    [TopologicalSpace X] [T2Space X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    Dynamics.IsTopologicallyTransitive T ∨
      ∃ x₀ : X, Dynamics.IsTransitivePoint T x₀ ∧ IsOpen ({x₀} : Set X) ∧
        ∀ n : ℕ, T^[n + 1] x₀ ≠ x₀ := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isPointTransitive_iff.mp htrans
  rcases isTopologicallyTransitive_or_isolated_transitivePoint hT hx₀ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨x₀, hx₀, h.1, h.2⟩

/-- Erratum counterexample showing point-transitivity does not make the set of transitive points
dense: on `Bool` with the discrete metric, `fun _ ↦ true` is continuous and point-transitive,
yet its set of transitive points `{false}` is not dense and the map is not topologically
transitive. -/
theorem main_tex_245_bool_counterexample :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let T : Bool → Bool := fun _ ↦ true
    CompactSpace Bool ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
      {x : Bool | Dynamics.IsTransitivePoint T x} = {false} ∧
      ¬ Dense {x : Bool | Dynamics.IsTransitivePoint T x} ∧
      ¬ Dynamics.IsTopologicallyTransitive T := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let T : Bool → Bool := fun _ ↦ true
  have hT_true : ∀ n : ℕ, T^[n] true = true := fun n ↦ Nat.rec rfl
    (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih]) n
  have hfalse : Dynamics.IsTransitivePoint T false := by
    rw [Dynamics.isTransitivePoint_iff,
      show (Set.range fun n : ℕ ↦ T^[n] false) = Set.univ from
        Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]]
    exact dense_univ
  have htrue : ¬ Dynamics.IsTransitivePoint T true := fun h ↦ by
    have hcl : closure (Set.range fun n : ℕ ↦ T^[n] true) ⊆ {true} :=
      closure_minimal (Set.range_subset_iff.mpr fun n ↦ hT_true n) isClosed_singleton
    have hmem : false ∈ ({true} : Set Bool) :=
      hcl ((Dynamics.isTransitivePoint_iff.mp h).closure_eq.symm ▸ Set.mem_univ false)
    simp at hmem
  have hset : {x : Bool | Dynamics.IsTransitivePoint T x} = {false} := Set.ext fun x ↦ by
    cases x
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]; exact hfalse
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
      exact htrue
  have hnotdense : ¬ Dense {x : Bool | Dynamics.IsTransitivePoint T x} := fun hd ↦ by
    rw [hset, dense_iff_closure_eq, isClosed_singleton.closure_eq] at hd
    have hmem : true ∈ ({false} : Set Bool) := hd ▸ Set.mem_univ true
    simp at hmem
  have hnottrans : ¬ Dynamics.IsTopologicallyTransitive T := fun htrans ↦ by
    have hopen : ∀ b : Bool, IsOpen ({b} : Set Bool) := fun b ↦ by
      rw [show ({b} : Set Bool) = ({!b} : Set Bool)ᶜ from by ext c; cases b <;> cases c <;> simp]
      exact isClosed_singleton.isOpen_compl
    obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ := (Dynamics.isTopologicallyTransitive_iff.mp htrans)
      {true} {false} (hopen true) ⟨true, rfl⟩ (hopen false) ⟨false, rfl⟩
    rw [Set.mem_singleton_iff.mp hx, hT_true n] at hy
    simp at hy
  exact ⟨inferInstance, continuous_const, Dynamics.isPointTransitive_iff.mpr ⟨false, hfalse⟩,
    hset, hnotdense, hnottrans⟩

/-- For a continuous semi-open map on a second-countable space, the locus of points where the map
is open is residual. -/
theorem IsSemiOpenMap.residual_isOpenMapAt {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] {π : X → Y}
    (hπ : Continuous π) (hsemi : IsSemiOpenMap π) :
    {x : X | _root_.IsOpenMapAt π x} ∈ residual X := by
  rw [isSemiOpenMap_iff] at hsemi
  let B := TopologicalSpace.countableBasis X
  have hsub : (⋂ U ∈ B, (closure U)ᶜ ∪ π ⁻¹' interior (π '' U)) ⊆
      {x : X | _root_.IsOpenMapAt π x} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, isOpenMapAt_iff_forall_mem_nhds]; intro N hN
    obtain ⟨U, hUB, hxU, hUN⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hN
    rcases Set.mem_iInter₂.mp hx U hUB with hcompl | hint
    · exact False.elim (hcompl (subset_closure hxU))
    · exact mem_of_superset (mem_interior_iff_mem_nhds.mp hint) (Set.image_mono hUN)
  refine mem_of_superset ((countable_bInter_mem (TopologicalSpace.countable_countableBasis X)).mpr
    fun U hUB ↦ residual_of_dense_open
      (isClosed_closure.isOpen_compl.union (isOpen_interior.preimage hπ)) ?_) hsub
  rw [dense_iff_inter_open]; intro V hV ⟨v₀, hv₀⟩
  by_cases hcompl : (V ∩ (closure U)ᶜ).Nonempty
  · obtain ⟨x, hxV, hxc⟩ := hcompl; exact ⟨x, hxV, Or.inl hxc⟩
  · have hVsub : V ⊆ closure U := fun v hv ↦ by by_contra hvc; exact hcompl ⟨v, hv, hvc⟩
    obtain ⟨y, hy⟩ := hsemi (V ∩ U)
      (hV.inter (TopologicalSpace.isOpen_of_mem_countableBasis hUB))
      (mem_closure_iff.mp (hVsub hv₀) V hV hv₀)
    obtain ⟨x, hxVU, rfl⟩ := interior_subset hy
    exact ⟨x, hxVU.1, Or.inr (interior_mono (Set.image_mono Set.inter_subset_right) hy)⟩

private lemma dense_of_isOpen_of_preimage_subset {X : Type*} [TopologicalSpace X] {T : X → X}
    (htrans : Dynamics.IsTopologicallyTransitive T) {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hinv : T ⁻¹' U ⊆ U) : Dense U := by
  have hinv_iter : ∀ n : ℕ, T^[n] ⁻¹' U ⊆ U := fun n ↦ by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      intro x hx; rw [Set.mem_preimage, Function.iterate_succ_apply'] at hx; exact ih (hinv hx)
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨n, x, hxV, hxU⟩ :=
    (Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans) V U hV hVne hU hUne
  exact ⟨x, hxV, hinv_iter n hxU⟩

private lemma mem_of_preimage_subset_of_isTransitivePoint {X : Type*} [TopologicalSpace X]
    {T : X → X} {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hinv : T ⁻¹' U ⊆ U)
    {x : X} (hx : Dynamics.IsTransitivePoint T x) : x ∈ U := by
  obtain ⟨_, hyU, ⟨n, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp hx).inter_open_nonempty U hU hUne
  induction n with
  | zero => simpa using hyU
  | succ n ih => dsimp only at hyU; rw [Function.iterate_succ_apply'] at hyU; exact ih (hinv hyU)

end TransitiveAndSemiOpenHelpers

/-! ### Proposition 4.1: Openness, Inverse Invariance, and Gδ Structure of $\mathscr{E}$ -/

section Prop4_1

/-- For every $\varepsilon \in \mathbb{R}$, the $\varepsilon$-equicontinuity locus
$\mathscr{E}_\varepsilon$ is open. -/
theorem isOpen_weakMeanEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (ε : ℝ) : IsOpen (weakMeanEquicontinuousSetEps T ε) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := mem_weakMeanEquicontinuousSetEps_iff.mp hx
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ mem_weakMeanEquicontinuousSetEps_iff.mpr
    ⟨δ / 2, half_pos hδ, fun u hu v hv ↦ hball u
      (Metric.mem_ball.mpr ((dist_triangle u y x).trans_lt
        (add_lt_add (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hy) |>.trans_eq (add_halves δ))))
      v (Metric.mem_ball.mpr ((dist_triangle v y x).trans_lt
        (add_lt_add (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hy) |>.trans_eq (add_halves δ))))⟩⟩

/-- On a compact pseudometric space, $\mathscr{E}_\varepsilon$ is inversely invariant under a
continuous map $T$, i.e. $T^{-1}(\mathscr{E}_\varepsilon) \subseteq \mathscr{E}_\varepsilon$. -/
theorem preimage_weakMeanEquicontinuousSetEps_subset {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (ε : ℝ) :
    T ⁻¹' weakMeanEquicontinuousSetEps T ε ⊆ weakMeanEquicontinuousSetEps T ε := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := mem_weakMeanEquicontinuousSetEps_iff.mp (Set.mem_preimage.mp hx)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hT.continuousAt δ hδ
  refine mem_weakMeanEquicontinuousSetEps_iff.mpr ⟨η, hη, fun y hy z hz ↦ ?_⟩
  rw [show upperWeakMeanDist T y z = upperWeakMeanDist T (T y) (T z) from by
    simpa only [Function.iterate_one] using (upperWeakMeanDist_iterate T y z 1 1).symm]
  exact hball (T y) (Metric.mem_ball.mpr (hcont (Metric.mem_ball.mp hy)))
    (T z) (Metric.mem_ball.mpr (hcont (Metric.mem_ball.mp hz)))

/-- On a compact pseudometric space, the set of weakly mean equicontinuous points equals the
countable intersection $\bigcap_{m \in \mathbb{N}} \mathscr{E}_{1/(m+1)}$. -/
theorem weakMeanEquicontinuousSet_eq_iInter {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) :
    weakMeanEquicontinuousSet T =
      ⋂ m : ℕ, weakMeanEquicontinuousSetEps T (1 / (m + 1 : ℝ)) := by
  ext x
  simp only [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff, Set.mem_iInter,
    mem_weakMeanEquicontinuousSetEps_iff]
  refine ⟨fun hx m ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hx (1 / (2 * (m + 1 : ℝ))) (by positivity)
    refine ⟨δ, hδ, fun y hy z hz ↦ ?_⟩
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc upperWeakMeanDist T y z
        ≤ upperWeakMeanDist T x y + upperWeakMeanDist T x z := by
          rw [upperWeakMeanDist_comm T x y]; exact upperWeakMeanDist_triangle T y x z
      _ < 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) := add_lt_add (hball y hy) (hball z hz)
      _ = 1 / (m + 1 : ℝ) := by field_simp [hm0]; ring
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨δ, hδ, hball⟩ := hx m
    exact ⟨δ, hδ, fun y hy ↦ (hball x (Metric.mem_ball_self hδ) y hy).trans hm⟩

/-- On a compact pseudometric space, the set of weakly mean equicontinuous points is a $G_\delta$
subset. -/
theorem isGδ_weakMeanEquicontinuousSet {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) : IsGδ (weakMeanEquicontinuousSet T) := by
  rw [weakMeanEquicontinuousSet_eq_iInter]
  exact IsGδ.iInter_of_isOpen fun m ↦ isOpen_weakMeanEquicontinuousSetEps T _

end Prop4_1

/-! ### Shared `Option (ℕ → Bool)` and Full-Shift Counterexample Machinery -/

section OptionPiBoolHelpers

private lemma bddAbove_weakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) :
    BddAbove (Set.range fun n : ℕ ↦ weakMeanStep T (n + 1) x y) :=
  ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨n, rfl⟩; exact weakMeanStep_le_diam T (n + 1) x y⟩

private lemma weakMeanStep_le_supWeakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) {n : ℕ} (hn : 1 ≤ n) (x y : X) :
    weakMeanStep T n x y ≤ supWeakMeanStep T x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [supWeakMeanStep_def]; exact le_ciSup (bddAbove_weakMeanStep T x y) k

private lemma supWeakMeanStep_self {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    supWeakMeanStep T x x = 0 := by simp [supWeakMeanStep_def, weakMeanStep_self]

private lemma supWeakMeanStep_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    supWeakMeanStep T x y = supWeakMeanStep T y x := by
  simp only [supWeakMeanStep_def, weakMeanStep_comm]

private lemma supWeakMeanStep_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y z : X) :
    supWeakMeanStep T x z ≤ supWeakMeanStep T x y + supWeakMeanStep T y z := by
  rw [supWeakMeanStep_def]
  exact ciSup_le fun n ↦ (weakMeanStep_triangle T (n + 1) x y z).trans
    (add_le_add (weakMeanStep_le_supWeakMeanStep T (Nat.succ_pos n) x y)
      (weakMeanStep_le_supWeakMeanStep T (Nat.succ_pos n) y z))

private lemma upperWeakMeanDist_le_supWeakMeanStep {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (x y : X) :
    upperWeakMeanDist T x y ≤ supWeakMeanStep T x y := by
  have hle : ∀ n : ℕ, weakMeanStep T n x y ≤ supWeakMeanStep T x y := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [weakMeanStep_zero]
      exact (weakMeanStep_nonneg T 1 x y).trans (weakMeanStep_le_supWeakMeanStep T le_rfl x y)
    · exact weakMeanStep_le_supWeakMeanStep T hn x y
  rw [upperWeakMeanDist_def]
  exact limsup_le_of_le (isCoboundedUnder_le_weakMeanStep T x y) (Eventually.of_forall hle)

private lemma dist_piBool_le_two (s₁ s₂ : ℕ → Bool) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    dist s₁ s₂ ≤ 2 := by
  intro _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2), ← edist_dist]
  exact (@PiCountable.edist_le_two ℕ _ (fun _ ↦ Bool) _ s₁ s₂).trans_eq (by norm_num)

private lemma dist_piBool_le_pow_of_agree {s₁ s₂ : ℕ → Bool} {N : ℕ}
    (hagree : ∀ k ≤ N, s₁ k = s₂ k) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    dist s₁ s₂ ≤ (2⁻¹ : ℝ) ^ N := by
  intro _ instPi
  rw [PiCountable.dist_eq_tsum]
  let g : ℕ → ℝ := fun k ↦ if k ≤ N then 0 else (2⁻¹ : ℝ) ^ k
  have hg_sum : Summable g :=
    @Summable.of_nonneg_of_le ℕ (fun k ↦ (2⁻¹ : ℝ) ^ k) g
      (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun k ↦ by dsimp [g]; split_ifs <;> [exact pow_nonneg (by norm_num) k; exact le_rfl])
      (by simpa only [one_div] using summable_geometric_two)
  have hle : ∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode k) (dist (s₁ k) (s₂ k)) ≤
      ∑' k : ℕ, g k :=
    (PiCountable.dist_summable s₁ s₂).tsum_le_tsum (fun k ↦ by
      dsimp [g]; split_ifs with hk
      · simp [hagree k hk]
      · exact min_le_left _ _) hg_sum
  have hzero : ∑ k ∈ Finset.range (N + 1), g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  have htail : ∑' k : ℕ, g (k + (N + 1)) = (2⁻¹ : ℝ) ^ (N + 1) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      have hgt : ¬(k + (N + 1) ≤ N) := by omega
      simp [g, hgt, pow_add, mul_comm]
  refine hle.trans_eq ?_
  rw [← hg_sum.sum_add_tsum_nat_add (N + 1), hzero, zero_add, htail,
    show (∑' k : ℕ, (2⁻¹ : ℝ) ^ k) = 2 from by simpa only [one_div] using tsum_geometric_two]
  ring

/-- Distance on `Option (ℕ → Bool)` isolating `none` at distance `1` from `Set.range some` and
using the Cantor product metric on `ℕ → Bool`. -/
noncomputable def optionPiBoolDist (x y : Option (ℕ → Bool)) : ℝ :=
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  match x, y with
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some s₁, some s₂ => dist s₁ s₂

/-- Distance from `none` to `some s` under `optionPiBoolDist`. -/
@[simp] lemma optionPiBoolDist_none_some (s : ℕ → Bool) :
    optionPiBoolDist none (some s) = 1 := by rfl

/-- Distance from `some s` to `none` under `optionPiBoolDist`. -/
@[simp] lemma optionPiBoolDist_some_none (s : ℕ → Bool) :
    optionPiBoolDist (some s) none = 1 := by rfl

/-- Distance between `some s₁` and `some s₂` under `optionPiBoolDist`. -/
@[simp] lemma optionPiBoolDist_some_some (s₁ s₂ : ℕ → Bool) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    optionPiBoolDist (some s₁) (some s₂) = dist s₁ s₂ := by rfl

/-- Metric space on `Option (ℕ → Bool)` with `none` isolated at distance `1` and the Cantor metric
on `some`. -/
@[instance_reducible] noncomputable def optionPiBoolMetricSpace :
    MetricSpace (Option (ℕ → Bool)) :=
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let instTop : TopologicalSpace (Option (ℕ → Bool)) :=
    TopologicalSpace.coinduced some instPi.toUniformSpace.toTopologicalSpace
  @MetricSpace.ofDistTopology (Option (ℕ → Bool)) instTop optionPiBoolDist
    (fun x ↦ by cases x <;> simp [optionPiBoolDist])
    (fun x y ↦ by cases x <;> cases y <;> simp [optionPiBoolDist, dist_comm])
    (fun x y z ↦ by
      cases x <;> cases y <;> cases z <;> simp only [optionPiBoolDist]
      exacts [by norm_num, by norm_num, by norm_num,
        le_add_of_nonneg_right (@dist_nonneg _ instPi.toPseudoMetricSpace _ _),
        by norm_num, (dist_piBool_le_two _ _).trans (by norm_num),
        le_add_of_nonneg_left (@dist_nonneg _ instPi.toPseudoMetricSpace _ _),
        @dist_triangle _ instPi.toPseudoMetricSpace _ _ _])
    (fun s ↦ by
      change @IsOpen (ℕ → Bool) instPi.toUniformSpace.toTopologicalSpace (some ⁻¹' s) ↔ _
      rw [@Metric.isOpen_iff (ℕ → Bool) instPi.toPseudoMetricSpace]
      refine ⟨fun hs x hx ↦ ?_, fun h u hu ↦ ?_⟩
      · cases x with
        | none =>
          exact ⟨1, zero_lt_one, fun y hy ↦ by
            cases y <;> [exact hx; norm_num [optionPiBoolDist] at hy]⟩
        | some u =>
          obtain ⟨ε, hε, hball⟩ := hs u hx
          refine ⟨min ε 1, lt_min hε zero_lt_one, fun y hy ↦ ?_⟩
          cases y with
          | none => linarith [show (1 : ℝ) < min ε 1 from hy, min_le_right ε (1 : ℝ)]
          | some v => exact hball (Metric.mem_ball.mpr
              (by rw [dist_comm]; exact hy.trans_le (min_le_left _ _)))
      · obtain ⟨ε, hε, hball⟩ := h (some u) hu
        exact ⟨ε, hε, fun v hv ↦ hball (some v)
          (by dsimp [optionPiBoolDist]; rw [dist_comm]; exact hv)⟩)
    (fun x y h ↦ by
      cases x <;> cases y <;> simp only [optionPiBoolDist, dist_eq_zero] at h
      exacts [rfl, absurd h one_ne_zero, absurd h one_ne_zero, congrArg some h])

/-- The distance induced by `optionPiBoolMetricSpace` coincides with `optionPiBoolDist`. -/
lemma optionPiBoolMetricSpace_dist (x y : Option (ℕ → Bool)) :
    @dist _ optionPiBoolMetricSpace.toDist x y = optionPiBoolDist x y := by rfl

/-- `Option (ℕ → Bool)` equipped with `optionPiBoolMetricSpace` is compact. -/
theorem optionPiBool_compact :
    @CompactSpace (Option (ℕ → Bool))
      optionPiBoolMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let _ : TopologicalSpace (Option (ℕ → Bool)) :=
    TopologicalSpace.coinduced some instPi.toUniformSpace.toTopologicalSpace
  change CompactSpace (Option (ℕ → Bool))
  rw [← isCompact_univ_iff, show (Set.univ : Set (Option (ℕ → Bool))) = {none} ∪ Set.range some
    from by ext x; cases x <;> simp, ← Set.image_univ]
  exact isCompact_singleton.union
    ((@isCompact_univ _ instPi.toUniformSpace.toTopologicalSpace Pi.compactSpace).image
      continuous_coinduced_rng)

private lemma not_mem_residual_singleton_none :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    ({none} : Set (Option (ℕ → Bool))) ∉ residual (Option (ℕ → Bool)) := by
  intro _ hres
  have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  have heq : ({none} : Set (Option (ℕ → Bool))) = Set.univ := by
    rw [← isClosed_singleton.closure_eq, (dense_of_mem_residual hres).closure_eq]
  have hmem : (some (fun _ ↦ false) : Option (ℕ → Bool)) ∈ ({none} : Set (Option (ℕ → Bool))) :=
    heq ▸ Set.mem_univ _
  simp at hmem

private lemma optionPiBool_eq_none_of_mem_ball {y : Option (ℕ → Bool)} :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    y ∈ Metric.ball none 1 → y = none := by
  intro _ hy
  cases y with
  | none => rfl
  | some s => exfalso; change optionPiBoolDist (some s) none < 1 at hy; simp at hy

/-- One-sided full shift on `ℕ → Bool`. -/
def boolShift (s : ℕ → Bool) (n : ℕ) : Bool := s (n + 1)

/-- Pointwise evaluation of `boolShift`. -/
@[simp] lemma boolShift_apply (s : ℕ → Bool) (n : ℕ) : boolShift s n = s (n + 1) := by rfl

/-- Continuity of the one-sided full shift `boolShift` on `ℕ → Bool`. -/
theorem boolShift_continuous : Continuous boolShift :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- Iterates of `boolShift` shift coordinates by `k`. -/
@[simp] theorem boolShift_iterate (k : ℕ) (s : ℕ → Bool) (n : ℕ) :
    boolShift^[k] s n = s (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', boolShift_apply, ih]; ring_nf

/-- The one-sided full shift `boolShift` is topologically transitive on `ℕ → Bool`. -/
theorem boolShift_isTopologicallyTransitive :
    Dynamics.IsTopologicallyTransitive boolShift := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  rw [Dynamics.isTopologicallyTransitive_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ₁ (by norm_num : (2⁻¹ : ℝ) < 1)
  let w : ℕ → Bool := fun k ↦ if k ≤ N then u k else v (k - (N + 1))
  have hwU : w ∈ U := hballU (Metric.mem_ball.mpr
    ((dist_piBool_le_pow_of_agree (s₁ := w) (s₂ := u) (N := N)
      fun k hk ↦ by simp [w, hk]).trans_lt hN))
  have hwV : boolShift^[N + 1] w = v := by
    ext n; rw [boolShift_iterate]; simp [w, show ¬(n + (N + 1) ≤ N) by omega]
  exact ⟨N + 1, v, ⟨w, hwU, hwV⟩, hv⟩

/-- The one-sided full shift on `ℕ → Bool` admits a uniform lower gap on arbitrarily small
balls around any sequence. -/
theorem exists_ball_upperWeakMeanDist_ge_boolShift :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    ∃ c > 0, ∀ (s : ℕ → Bool) {ε : ℝ}, 0 < ε →
      ∃ s' ∈ Metric.ball s ε, c ≤ upperWeakMeanDist boolShift s s' := by
  classical
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let c₀ : ℝ := min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)) 1
  have hc₀ : 0 < c₀ := lt_min (by positivity) zero_lt_one
  refine ⟨c₀ / 4, by positivity, fun s {ε} hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  let N₁ := max N 1
  let cntTrue : ℕ → ℕ := fun n ↦ (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = true).card
  let b : Bool := if ∃ᶠ n in atTop, n ≤ 2 * cntTrue n then false else true
  let s' : ℕ → Bool := fun k ↦ if k ≤ N₁ then s k else b
  have hs'_ball : s' ∈ Metric.ball s ε := Metric.mem_ball.mpr
    ((dist_piBool_le_pow_of_agree (s₁ := s') (s₂ := s) (N := N₁)
      fun k hk ↦ by simp [s', hk]).trans_lt
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left N 1)).trans_lt hN))
  have hfreq_target : ∃ᶠ n in atTop,
      4 * N₁ ≤ n ∧ n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = !b).card := by
    have hfreq : ∃ᶠ n in atTop,
        n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = !b).card := by
      by_cases hf : ∃ᶠ n in atTop, n ≤ 2 * cntTrue n
      · have hb : b = false := by dsimp [b]; split_ifs; rfl
        simp only [hb, Bool.not_false]; exact hf
      · refine ((Filter.not_frequently.mp hf).mono fun n hn ↦ ?_).frequently
        have hlt : 2 * cntTrue n < n := Nat.lt_of_not_le hn
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i ↦ s (i.1 + 1) = false)
        simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fin] at hcompl
        have hb : b = true := by dsimp [b]; split_ifs; rfl
        have hcnt : cntTrue n = (Finset.univ.filter fun i : Fin n ↦ s (i.1 + 1) = true).card := rfl
        simp only [hb, Bool.not_true]; omega
    exact (hfreq.and_eventually (eventually_ge_atTop (4 * N₁))).mono fun n ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hfreq_step : ∃ᶠ n in atTop, c₀ / 4 ≤ weakMeanStep boolShift n s s' :=
    hfreq_target.mono fun n ⟨hn4, htarget⟩ ↦ by
      rw [weakMeanStep_def, permDistSum_def, le_div_iff₀ (Nat.cast_pos.mpr (by omega)),
        Finset.le_inf'_iff]
      intro σ _
      let P := Finset.univ.filter (fun i : Fin n ↦ s (i.1 + 1) = !b)
      let Q := Finset.univ.filter (fun i : Fin n ↦ s' ((σ i).1 + 1) = !b)
      have hs'_notb : (Finset.univ.filter fun j : Fin n ↦ s' (j.1 + 1) = !b).card ≤ N₁ :=
        (Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ Finset.mem_range.mpr (by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra hjge; simp [s', show ¬(j.1 + 1 ≤ N₁) by omega] at hj))
          (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range N₁)
      have hQ_card : Q.card ≤ N₁ := (Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)).trans_le hs'_notb
      have hR_nat : n ≤ 4 * (P \ Q).card := by
        have := Finset.card_sdiff_add_card_inter P Q
        have : (P ∩ Q).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
        change n ≤ 2 * P.card at htarget; omega
      have hterm_ge : ∀ i ∈ P \ Q,
          c₀ ≤ dist (boolShift^[i.1 + 1] s) (boolShift^[(σ i).1 + 1] s') := fun i hi ↦ by
        obtain ⟨hiP, hiQ⟩ := Finset.mem_sdiff.mp hi
        have hne0 : s (0 + (i.1 + 1)) ≠ s' (0 + ((σ i).1 + 1)) := by
          rw [zero_add, zero_add, (Finset.mem_filter.mp hiP).2]
          exact fun heq ↦ hiQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
        calc c₀ = min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ))
              (@dist Bool Dynamics.boolDiscreteMetricSpace.toDist
                (s (0 + (i.1 + 1))) (s' (0 + ((σ i).1 + 1)))) := by
              rw [show @dist Bool Dynamics.boolDiscreteMetricSpace.toDist
                (s (0 + (i.1 + 1))) (s' (0 + ((σ i).1 + 1))) = 1 from
                ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
          _ ≤ @dist (ℕ → Bool) instPi.toDist (boolShift^[i.1 + 1] s)
              (boolShift^[(σ i).1 + 1] s') := by
            simpa only [boolShift_iterate] using
              @PiCountable.min_dist_le_dist_pi ℕ _ (fun _ ↦ Bool)
                (fun _ ↦ Dynamics.boolDiscreteMetricSpace.toPseudoMetricSpace)
                (boolShift^[i.1 + 1] s) (boolShift^[(σ i).1 + 1] s') 0
      calc (c₀ / 4) * (n : ℝ) ≤ (c₀ / 4) * (4 * ((P \ Q).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hR_nat) (by positivity)
        _ = ∑ _ ∈ P \ Q, c₀ := by simp [mul_comm]; ring
        _ ≤ ∑ i ∈ P \ Q, dist (boolShift^[i.1 + 1] s) (boolShift^[(σ i).1 + 1] s') :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ i : Fin n, dist (boolShift^[i.1 + 1] s) (boolShift^[(σ i).1 + 1] s') :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
  exact ⟨s', hs'_ball, upperWeakMeanDist_def boolShift s s' ▸
    le_limsup_of_frequently_le hfreq_step
      (@isBoundedUnder_weakMeanStep (ℕ → Bool) _ Pi.compactSpace boolShift s s')⟩

private noncomputable def boolShiftTransitivePt : ℕ → Bool :=
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  Classical.choose (Dynamics.isPointTransitive_iff.mp
    (@IsTopologicallyTransitive.isPointTransitive (ℕ → Bool) _ Pi.compactSpace ⟨fun _ ↦ false⟩
      boolShift boolShift_continuous boolShift_isTopologicallyTransitive))

private lemma boolShiftTransitivePt_spec :
    Dynamics.IsTransitivePoint boolShift boolShiftTransitivePt := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  exact Classical.choose_spec (Dynamics.isPointTransitive_iff.mp
    (@IsTopologicallyTransitive.isPointTransitive (ℕ → Bool) _ Pi.compactSpace ⟨fun _ ↦ false⟩
      boolShift boolShift_continuous boolShift_isTopologicallyTransitive))

/-- Point-transitive shift on `Option (ℕ → Bool)` mapping `none` to a transitive point of
`boolShift` and `some s` to `some (boolShift s)`. -/
noncomputable def optionPiBoolPtShift : Option (ℕ → Bool) → Option (ℕ → Bool)
  | none => some boolShiftTransitivePt
  | some s => some (boolShift s)

/-- Action of `optionPiBoolPtShift` on `some s`. -/
@[simp] lemma optionPiBoolPtShift_some (s : ℕ → Bool) :
    optionPiBoolPtShift (some s) = some (boolShift s) := by rfl

/-- Iterates of `optionPiBoolPtShift` preserve `Set.range some` via `boolShift`. -/
@[simp] theorem optionPiBoolPtShift_iterate_some (k : ℕ) (s : ℕ → Bool) :
    optionPiBoolPtShift^[k] (some s) = some (boolShift^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, optionPiBoolPtShift_some, ih]; rfl

/-- `optionPiBoolPtShift` is continuous on `Option (ℕ → Bool)` under `optionPiBoolMetricSpace`. -/
theorem optionPiBoolPtShift_continuous :
    @Continuous (Option (ℕ → Bool)) (Option (ℕ → Bool))
      optionPiBoolMetricSpace.toUniformSpace.toTopologicalSpace
      optionPiBoolMetricSpace.toUniformSpace.toTopologicalSpace optionPiBoolPtShift := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let _ : TopologicalSpace (Option (ℕ → Bool)) :=
    TopologicalSpace.coinduced some instPi.toUniformSpace.toTopologicalSpace
  change Continuous optionPiBoolPtShift
  rw [continuous_coinduced_dom]
  exact continuous_coinduced_rng.comp boolShift_continuous

/-- `optionPiBoolPtShift` is point-transitive (with `none` as its unique transitive point). -/
theorem optionPiBoolPtShift_isPointTransitive :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    Dynamics.IsPointTransitive optionPiBoolPtShift := by
  intro _
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  refine Dynamics.isPointTransitive_iff.mpr ⟨none, ?_⟩
  rw [Dynamics.isTransitivePoint_iff, dense_iff_closure_eq]
  ext x; simp only [Set.mem_univ, iff_true]
  cases x with
  | none => exact subset_closure ⟨0, rfl⟩
  | some s =>
    refine closure_mono ?_ (image_closure_subset_closure_image
      (@continuous_coinduced_rng (ℕ → Bool) (Option (ℕ → Bool)) some
        instPi.toUniformSpace.toTopologicalSpace)
      ⟨s, by rw [(Dynamics.isTransitivePoint_iff.mp boolShiftTransitivePt_spec).closure_eq]
             trivial, rfl⟩)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, by
      dsimp only; rw [Function.iterate_succ_apply,
        show optionPiBoolPtShift none = some boolShiftTransitivePt from rfl,
        optionPiBoolPtShift_iterate_some]⟩

private lemma optionPiBool_not_mem_wme_some {T : Option (ℕ → Bool) → Option (ℕ → Bool)}
    (hstep : ∀ (k : ℕ) (u : ℕ → Bool), T^[k] (some u) = some (boolShift^[k] u))
    (s : ℕ → Bool) :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    some s ∉ weakMeanEquicontinuousSet T := by
  intro _ hx
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  obtain ⟨c, hc, hgap⟩ := exists_ball_upperWeakMeanDist_ge_boolShift
  obtain ⟨δ, hδ, hball⟩ := isWeaklyMeanEquicontinuousPt_iff.mp
    (mem_weakMeanEquicontinuousSet_iff.mp hx) c hc
  obtain ⟨s', hs', hge⟩ := hgap s hδ
  have heq : upperWeakMeanDist T (some s) (some s') = upperWeakMeanDist boolShift s s' := by
    simp only [upperWeakMeanDist_def, weakMeanStep_def, permDistSum_def, hstep]; rfl
  have hs'_ball : some s' ∈ Metric.ball (some s) δ := by
    rw [Metric.mem_ball, optionPiBoolMetricSpace_dist, optionPiBoolDist_some_some]; exact hs'
  linarith [hball (some s') hs'_ball]

/-- The weakly mean equicontinuous set of `optionPiBoolPtShift` is `{none}`. -/
theorem optionPiBoolPtShift_weakMeanEquicontinuousSet :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    weakMeanEquicontinuousSet optionPiBoolPtShift = {none} := by
  intro _; ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · cases x with
    | none => rfl
    | some s =>
      exact False.elim (optionPiBool_not_mem_wme_some optionPiBoolPtShift_iterate_some s hx)
  · subst hx; rw [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      rw [optionPiBool_eq_none_of_mem_ball hy, upperWeakMeanDist_self]; exact hε⟩

/-- The weakly equicontinuous in the mean set of `optionPiBoolPtShift` is `{none}`. -/
theorem optionPiBoolPtShift_weakEquicontinuousInMeanSet :
    let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
    weakEquicontinuousInMeanSet optionPiBoolPtShift = {none} := by
  intro _; have : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : x ∈ weakMeanEquicontinuousSet optionPiBoolPtShift := by
      rw [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := isWeaklyEquicontinuousInMeanPt_iff.mp
        (mem_weakEquicontinuousInMeanSet_iff.mp hx) ε hε
      exact ⟨δ, hδ, fun y hy ↦
        (upperWeakMeanDist_le_supWeakMeanStep optionPiBoolPtShift x y).trans_lt (hball y hy)⟩
    rwa [optionPiBoolPtShift_weakMeanEquicontinuousSet, Set.mem_singleton_iff] at hmem
  · subst hx; rw [mem_weakEquicontinuousInMeanSet_iff, isWeaklyEquicontinuousInMeanPt_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      rw [optionPiBool_eq_none_of_mem_ball hy, supWeakMeanStep_self]; exact hε⟩

end OptionPiBoolHelpers

/-! ### Propositions 4.2 and 4.3: Dichotomy, Minimal Collapse, and Orbit Closure -/

section Prop4_2And4_3

/-- For a continuous topologically transitive map on a compact metric space, the set of weakly
mean equicontinuous points is either empty or residual. -/
theorem weakMeanEquicontinuousSet_eq_empty_or_residual {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    weakMeanEquicontinuousSet T = ∅ ∨ weakMeanEquicontinuousSet T ∈ residual X := by
  by_cases hne : ∀ m : ℕ, (weakMeanEquicontinuousSetEps T (1 / (m + 1 : ℝ))).Nonempty
  · right; rw [weakMeanEquicontinuousSet_eq_iInter, countable_iInter_mem]
    exact fun m ↦ residual_of_dense_open (isOpen_weakMeanEquicontinuousSetEps T _)
      (dense_of_isOpen_of_preimage_subset htrans (isOpen_weakMeanEquicontinuousSetEps T _)
        (hne m) (preimage_weakMeanEquicontinuousSetEps_subset hT _))
  · left; push Not at hne; obtain ⟨m, hm⟩ := hne; rw [weakMeanEquicontinuousSet_eq_iInter]
    exact Set.eq_empty_of_subset_empty fun x hx ↦ hm ▸ Set.mem_iInter.mp hx m

/-- Erratum counterexample showing the empty-or-residual dichotomy for `weakMeanEquicontinuousSet`
fails under mere point-transitivity: `optionPiBoolPtShift` is continuous and point-transitive on
the compact metric space `Option (ℕ → Bool)`, yet $\mathscr{E} = \{\mathrm{none}\}$ is neither
empty nor residual. -/
theorem prop4_2_part1_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))) (T : Option (ℕ → Bool) → Option (ℕ → Bool)),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
        weakMeanEquicontinuousSet T = {none} ∧ weakMeanEquicontinuousSet T ≠ ∅ ∧
        weakMeanEquicontinuousSet T ∉ residual (Option (ℕ → Bool)) :=
  ⟨optionPiBoolMetricSpace, optionPiBoolPtShift, optionPiBool_compact,
    optionPiBoolPtShift_continuous, optionPiBoolPtShift_isPointTransitive,
    optionPiBoolPtShift_weakMeanEquicontinuousSet,
    by rw [optionPiBoolPtShift_weakMeanEquicontinuousSet]; exact Set.singleton_ne_empty none,
    by rw [optionPiBoolPtShift_weakMeanEquicontinuousSet]; exact not_mem_residual_singleton_none⟩

/-- In an almost weakly mean equicontinuous system on a compact metric space, every transitive
point is weakly mean equicontinuous. -/
theorem IsAlmostWeaklyMeanEquicontinuous.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (halmost : IsAlmostWeaklyMeanEquicontinuous T) {x : X}
    (hx : Dynamics.IsTransitivePoint T x) : IsWeaklyMeanEquicontinuousPt T x := by
  obtain ⟨_, y, hy⟩ := isAlmostWeaklyMeanEquicontinuous_iff.mp halmost
  rw [← mem_weakMeanEquicontinuousSet_iff, weakMeanEquicontinuousSet_eq_iInter, Set.mem_iInter]
  rw [weakMeanEquicontinuousSet_eq_iInter, Set.mem_iInter] at hy
  exact fun m ↦ mem_of_preimage_subset_of_isTransitivePoint
    (isOpen_weakMeanEquicontinuousSetEps T _) ⟨y, hy m⟩
    (preimage_weakMeanEquicontinuousSetEps_subset hT _) hx

/-- Every minimal almost weakly mean equicontinuous system on a compact metric space is weakly
mean equicontinuous. -/
theorem IsMinimalMap.isWeaklyMeanEquicontinuous_of_isAlmostWeaklyMeanEquicontinuous
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (halmost : IsAlmostWeaklyMeanEquicontinuous T) :
    IsWeaklyMeanEquicontinuous T :=
  isWeaklyMeanEquicontinuous_iff.mpr fun x ↦
    halmost.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint hT
      (Dynamics.isMinimalMap_iff.mp hmin x)

/-- If $y$ is a weakly mean equicontinuous point in the orbit closure of $x$, then $x$ is also a
weakly mean equicontinuous point and $\overline{F}(x, y) = 0$. -/
theorem isWeaklyMeanEquicontinuousPt_and_upperWeakMeanDist_eq_zero_of_mem_closure_orbit
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T) {x y : X}
    (hy : y ∈ weakMeanEquicontinuousSet T)
    (hy_mem : y ∈ closure (Set.range fun n : ℕ ↦ T^[n] x)) :
    x ∈ weakMeanEquicontinuousSet T ∧ upperWeakMeanDist T x y = 0 := by
  have hx_eps : ∀ ε > 0, x ∈ weakMeanEquicontinuousSetEps T ε ∧ upperWeakMeanDist T x y < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := isWeaklyMeanEquicontinuousPt_iff.mp
      (mem_weakMeanEquicontinuousSet_iff.mp hy) (ε / 2) (half_pos hε)
    have hsub : Metric.ball y δ ⊆ weakMeanEquicontinuousSetEps T ε := fun w hw ↦ by
      obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
      refine mem_weakMeanEquicontinuousSetEps_iff.mpr ⟨δ', hδ', fun u hu v hv ↦ ?_⟩
      calc upperWeakMeanDist T u v
          ≤ upperWeakMeanDist T y u + upperWeakMeanDist T y v := by
            rw [upperWeakMeanDist_comm T y u]; exact upperWeakMeanDist_triangle T u y v
        _ < ε / 2 + ε / 2 := add_lt_add (hball u (hsub' hu)) (hball v (hsub' hv))
        _ = ε := add_halves ε
    obtain ⟨_, ⟨n, rfl⟩, hn_dist⟩ := Metric.mem_closure_iff.mp hy_mem δ hδ
    have hn_ball : T^[n] x ∈ Metric.ball y δ := by simpa [Metric.mem_ball, dist_comm] using hn_dist
    have hn_eps : T^[n] x ∈ weakMeanEquicontinuousSetEps T ε := hsub hn_ball
    have hx_eps' : x ∈ weakMeanEquicontinuousSetEps T ε := by
      clear hsub hn_ball hn_dist
      induction n with
      | zero => simpa using hn_eps
      | succ n ih =>
        rw [Function.iterate_succ_apply'] at hn_eps
        exact ih (preimage_weakMeanEquicontinuousSetEps_subset hT ε hn_eps)
    refine ⟨hx_eps', ?_⟩
    rw [← upperWeakMeanDist_iterate T x y n 0, Function.iterate_zero_apply, upperWeakMeanDist_comm]
    exact (hball (T^[n] x) hn_ball).trans (half_lt_self hε)
  refine ⟨?_, le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by
    simpa only [zero_add] using (hx_eps ε hε).2) (upperWeakMeanDist_nonneg T x y)⟩
  rw [weakMeanEquicontinuousSet_eq_iInter, Set.mem_iInter]
  exact fun m ↦ (hx_eps (1 / (m + 1 : ℝ)) (by positivity)).1

end Prop4_2And4_3

/-! ### Proposition 4.4 and Erratum Counterexample on `Option (ℕ → Bool)` -/

section Prop4_4

private def extendPermZero {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (τ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (τ.symm j).succ)
  left_inv i := Fin.cases (by simp) (fun j ↦ by simp) i
  right_inv i := Fin.cases (by simp) (fun j ↦ by simp) i

private lemma weakMeanStep_one_eq_dist {X : Type*} [PseudoMetricSpace X] (T : X → X) (u v : X) :
    weakMeanStep T 1 u v = dist (T u) (T v) := by
  rw [weakMeanStep_def, permDistSum_def]
  have hconst : ∀ σ : Equiv.Perm (Fin 1),
      ∑ i : Fin 1, dist (T^[i.1 + 1] u) (T^[(σ i).1 + 1] v) = dist (T u) (T v) := fun _ ↦ by simp
  rw [le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (hconst _))
    (Finset.le_inf' _ _ fun σ _ ↦ (hconst σ).ge)]; simp

private lemma weakMeanStep_succ_le_max {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (m : ℕ) (hm : 1 ≤ m) (u v : X) :
    weakMeanStep T (m + 1) u v ≤ max (dist (T u) (T v)) (supWeakMeanStep T (T u) (T v)) := by
  rw [weakMeanStep_def, permDistSum_def]
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin m) ↦ ∑ j : Fin m, dist (T^[j.1 + 1] (T u)) (T^[(τ j).1 + 1] (T v)))
  have hsum : (∑ j : Fin m, dist (T^[j.1 + 1 + 1] u) (T^[(τ j).1 + 1 + 1] v)) =
      (m : ℝ) * weakMeanStep T m (T u) (T v) := by
    rw [weakMeanStep_def, permDistSum_def, hτ, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Function.iterate_succ_apply T (j.1 + 1), ← Function.iterate_succ_apply T ((τ j).1 + 1)]
  have hinf : (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).inf' Finset.univ_nonempty
      (fun σ ↦ ∑ i : Fin (m + 1), dist (T^[i.1 + 1] u) (T^[(σ i).1 + 1] v)) ≤
      dist (T u) (T v) + (m : ℝ) * weakMeanStep T m (T u) (T v) := by
    refine (Finset.inf'_le _ (Finset.mem_univ (extendPermZero τ))).trans_eq ?_
    rw [Fin.sum_univ_succ]; simp only [extendPermZero, Equiv.coe_fn_mk, Fin.val_zero, zero_add,
      Function.iterate_one, Fin.cases_zero, Fin.cases_succ, Fin.val_succ, hsum]
  set M := max (dist (T u) (T v)) (supWeakMeanStep T (T u) (T v))
  have hnum : dist (T u) (T v) + (m : ℝ) * weakMeanStep T m (T u) (T v) ≤ (1 + (m : ℝ)) * M := by
    nlinarith [le_max_left (dist (T u) (T v)) (supWeakMeanStep T (T u) (T v)),
      (weakMeanStep_le_supWeakMeanStep T hm (T u) (T v)).trans
        (le_max_right (dist (T u) (T v)) (supWeakMeanStep T (T u) (T v))),
      Nat.cast_nonneg (α := ℝ) m]
  refine (div_le_div_of_nonneg_right (hinf.trans hnum) (by positivity)).trans_eq ?_
  push_cast; have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- For every $\varepsilon \in \mathbb{R}$, the $\varepsilon$-locus $\mathscr{E}^*_\varepsilon$
of weak equicontinuity in the mean is open. -/
theorem isOpen_weakEquicontinuousInMeanSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (ε : ℝ) : IsOpen (weakEquicontinuousInMeanSetEps T ε) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := mem_weakEquicontinuousInMeanSetEps_iff.mp hx
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ mem_weakEquicontinuousInMeanSetEps_iff.mpr
    ⟨δ / 2, half_pos hδ, fun u hu v hv ↦ hball u
      (Metric.mem_ball.mpr ((dist_triangle u y x).trans_lt
        (add_lt_add (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hy) |>.trans_eq (add_halves δ))))
      v (Metric.mem_ball.mpr ((dist_triangle v y x).trans_lt
        (add_lt_add (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hy) |>.trans_eq (add_halves δ))))⟩⟩

/-- On a compact pseudometric space, $\mathscr{E}^*_\varepsilon$ is inversely invariant under a
continuous map $T$, i.e. $T^{-1}(\mathscr{E}^*_\varepsilon) \subseteq
\mathscr{E}^*_\varepsilon$. -/
theorem preimage_weakEquicontinuousInMeanSetEps_subset {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (ε : ℝ) :
    T ⁻¹' weakEquicontinuousInMeanSetEps T ε ⊆ weakEquicontinuousInMeanSetEps T ε := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := mem_weakEquicontinuousInMeanSetEps_iff.mp (Set.mem_preimage.mp hx)
  have hε : 0 < ε := by
    simpa [supWeakMeanStep_self] using
      hball (T x) (Metric.mem_ball_self hδ) (T x) (Metric.mem_ball_self hδ)
  obtain ⟨η, hη, hcont⟩ :=
    Metric.continuousAt_iff.mp hT.continuousAt (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  refine mem_weakEquicontinuousInMeanSetEps_iff.mpr ⟨η, hη, fun u hu v hv ↦ ?_⟩
  have hTu_lt := hcont (Metric.mem_ball.mp hu); have hTv_lt := hcont (Metric.mem_ball.mp hv)
  have hdist : dist (T u) (T v) < ε := by
    calc dist (T u) (T v) ≤ dist (T u) (T x) + dist (T v) (T x) := by
          rw [dist_comm (T v) (T x)]; exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
          add_lt_add (hTu_lt.trans_le (min_le_right _ _)) (hTv_lt.trans_le (min_le_right _ _))
      _ = ε := add_halves ε
  have hsup : supWeakMeanStep T (T u) (T v) < ε :=
    hball (T u) (Metric.mem_ball.mpr (hTu_lt.trans_le (min_le_left _ _)))
      (T v) (Metric.mem_ball.mpr (hTv_lt.trans_le (min_le_left _ _)))
  rw [supWeakMeanStep_def]
  refine (ciSup_le fun n ↦ ?_).trans_lt (max_lt hdist hsup)
  rcases n with _ | m
  · rw [zero_add, weakMeanStep_one_eq_dist]; exact le_max_left _ _
  · exact weakMeanStep_succ_le_max T (m + 1) (Nat.succ_pos m) u v

/-- On a compact pseudometric space, the set of weakly equicontinuous in the mean points equals the
countable intersection $\bigcap_{m \in \mathbb{N}} \mathscr{E}^*_{1/(m+1)}$. -/
theorem weakEquicontinuousInMeanSet_eq_iInter {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) :
    weakEquicontinuousInMeanSet T =
      ⋂ m : ℕ, weakEquicontinuousInMeanSetEps T (1 / (m + 1 : ℝ)) := by
  ext x
  simp only [mem_weakEquicontinuousInMeanSet_iff, isWeaklyEquicontinuousInMeanPt_iff,
    Set.mem_iInter, mem_weakEquicontinuousInMeanSetEps_iff]
  refine ⟨fun hx m ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hx (1 / (2 * (m + 1 : ℝ))) (by positivity)
    refine ⟨δ, hδ, fun y hy z hz ↦ ?_⟩
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc supWeakMeanStep T y z
        ≤ supWeakMeanStep T x y + supWeakMeanStep T x z := by
          rw [supWeakMeanStep_comm T x y]; exact supWeakMeanStep_triangle T y x z
      _ < 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) := add_lt_add (hball y hy) (hball z hz)
      _ = 1 / (m + 1 : ℝ) := by field_simp [hm0]; ring
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hball⟩ := hx m
    exact ⟨δ, hδ, fun y hy ↦ (hball x (Metric.mem_ball_self hδ) y hy).trans hm⟩

/-- On a compact pseudometric space, the set of weakly equicontinuous in the mean points is a
$G_\delta$ subset. -/
theorem isGδ_weakEquicontinuousInMeanSet {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) : IsGδ (weakEquicontinuousInMeanSet T) := by
  rw [weakEquicontinuousInMeanSet_eq_iInter]
  exact IsGδ.iInter_of_isOpen fun m ↦ isOpen_weakEquicontinuousInMeanSetEps T _

/-- Erratum counterexample showing the empty-or-residual dichotomy for
`weakEquicontinuousInMeanSet` fails without transitivity: on `Option (ℕ → Bool)` with `{none}`
isolated at distance `1` and the Cantor metric on `some`, the shift fixing `none` is continuous on a
nonempty compact metric space, yet $\mathscr{E}^* = \{\mathrm{none}\}$ is neither empty nor
residual. -/
theorem prop4_4_part2_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      let T : Option (ℕ → Bool) → Option (ℕ → Bool) := Option.map fun s n ↦ s (n + 1)
      CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧
        weakEquicontinuousInMeanSet T = {none} ∧ weakEquicontinuousInMeanSet T ≠ ∅ ∧
        weakEquicontinuousInMeanSet T ∉ residual (Option (ℕ → Bool)) := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let instPi : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let _ : MetricSpace (Option (ℕ → Bool)) := optionPiBoolMetricSpace
  let T : Option (ℕ → Bool) → Option (ℕ → Bool) := Option.map fun s n ↦ s (n + 1)
  have hcompact : CompactSpace (Option (ℕ → Bool)) := optionPiBool_compact
  have hcontT : Continuous T := by
    let _ : TopologicalSpace (Option (ℕ → Bool)) :=
      TopologicalSpace.coinduced some instPi.toUniformSpace.toTopologicalSpace
    change Continuous (Option.map boolShift)
    rw [continuous_coinduced_dom]; exact continuous_coinduced_rng.comp boolShift_continuous
  have hstep : ∀ (k : ℕ) (u : ℕ → Bool), T^[k] (some u) = some (boolShift^[k] u) := fun k u ↦ by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (boolShift u)
  have hset : weakEquicontinuousInMeanSet T = {none} := by
    ext x; rw [mem_weakEquicontinuousInMeanSet_iff, isWeaklyEquicontinuousInMeanPt_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · cases x with
      | none => rfl
      | some s =>
        refine False.elim (optionPiBool_not_mem_wme_some hstep s ?_)
        rw [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff]
        exact fun ε hε ↦ let ⟨δ, hδ, hball⟩ := hx ε hε; ⟨δ, hδ, fun y hy ↦
          (upperWeakMeanDist_le_supWeakMeanStep T (some s) y).trans_lt (hball y hy)⟩
    · subst hx; exact fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        rw [optionPiBool_eq_none_of_mem_ball hy, supWeakMeanStep_self]; exact hε⟩
  exact ⟨optionPiBoolMetricSpace, hcompact, hcontT, hset,
    by rw [hset]; exact Set.singleton_ne_empty none,
    by rw [hset]; exact not_mem_residual_singleton_none⟩

/-- Erratum counterexample showing the empty-or-residual dichotomy for
`weakEquicontinuousInMeanSet` fails even under point-transitivity: `optionPiBoolPtShift` is
continuous and point-transitive on `Option (ℕ → Bool)`, yet $\mathscr{E}^* = \{\mathrm{none}\}$
is neither empty nor residual. -/
theorem prop4_4_part2_pointTransitive_counterexample :
    ∃ (m : MetricSpace (Option (ℕ → Bool))) (T : Option (ℕ → Bool) → Option (ℕ → Bool)),
      let _ : MetricSpace (Option (ℕ → Bool)) := m
      CompactSpace (Option (ℕ → Bool)) ∧ Continuous T ∧ Dynamics.IsPointTransitive T ∧
        weakEquicontinuousInMeanSet T = {none} ∧ weakEquicontinuousInMeanSet T ≠ ∅ ∧
        weakEquicontinuousInMeanSet T ∉ residual (Option (ℕ → Bool)) :=
  ⟨optionPiBoolMetricSpace, optionPiBoolPtShift, optionPiBool_compact,
    optionPiBoolPtShift_continuous, optionPiBoolPtShift_isPointTransitive,
    optionPiBoolPtShift_weakEquicontinuousInMeanSet,
    by rw [optionPiBoolPtShift_weakEquicontinuousInMeanSet]; exact Set.singleton_ne_empty none,
    by rw [optionPiBoolPtShift_weakEquicontinuousInMeanSet]
       exact not_mem_residual_singleton_none⟩

/-- For a continuous topologically transitive map on a compact metric space, the set of weakly
equicontinuous in the mean points is either empty or residual. -/
theorem weakEquicontinuousInMeanSet_eq_empty_or_residual {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsTopologicallyTransitive T) :
    weakEquicontinuousInMeanSet T = ∅ ∨ weakEquicontinuousInMeanSet T ∈ residual X := by
  by_cases hne : ∀ m : ℕ, (weakEquicontinuousInMeanSetEps T (1 / (m + 1 : ℝ))).Nonempty
  · right; rw [weakEquicontinuousInMeanSet_eq_iInter, countable_iInter_mem]
    exact fun m ↦ residual_of_dense_open (isOpen_weakEquicontinuousInMeanSetEps T _)
      (dense_of_isOpen_of_preimage_subset htrans (isOpen_weakEquicontinuousInMeanSetEps T _)
        (hne m) (preimage_weakEquicontinuousInMeanSetEps_subset hT _))
  · left; push Not at hne; obtain ⟨m, hm⟩ := hne; rw [weakEquicontinuousInMeanSet_eq_iInter]
    exact Set.eq_empty_of_subset_empty fun x hx ↦ hm ▸ Set.mem_iInter.mp hx m

/-- In an almost weakly equicontinuous in the mean system on a compact metric space, every
transitive point is weakly equicontinuous in the mean. -/
theorem IsAlmostWeaklyEquicontinuousInMean.isWeaklyEquicontinuousInMeanPt_of_isTransitivePoint
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (halmost : IsAlmostWeaklyEquicontinuousInMean T) {x : X}
    (hx : Dynamics.IsTransitivePoint T x) : IsWeaklyEquicontinuousInMeanPt T x := by
  obtain ⟨_, y, hy⟩ := isAlmostWeaklyEquicontinuousInMean_iff.mp halmost
  rw [← mem_weakEquicontinuousInMeanSet_iff, weakEquicontinuousInMeanSet_eq_iInter, Set.mem_iInter]
  rw [weakEquicontinuousInMeanSet_eq_iInter, Set.mem_iInter] at hy
  exact fun m ↦ mem_of_preimage_subset_of_isTransitivePoint
    (isOpen_weakEquicontinuousInMeanSetEps T _) ⟨y, hy m⟩
    (preimage_weakEquicontinuousInMeanSetEps_subset hT _) hx

/-- Every minimal almost weakly equicontinuous in the mean system on a compact metric space is
weakly equicontinuous in the mean. -/
theorem IsMinimalMap.isWeaklyEquicontinuousInMean_of_isAlmostWeaklyEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) (halmost : IsAlmostWeaklyEquicontinuousInMean T) :
    IsWeaklyEquicontinuousInMean T :=
  isWeaklyEquicontinuousInMean_iff.mpr fun x ↦
    halmost.isWeaklyEquicontinuousInMeanPt_of_isTransitivePoint hT
      (Dynamics.isMinimalMap_iff.mp hmin x)

end Prop4_4

/-! ### Theorem 4.5: Equivalence of Weak Mean Equicontinuity and Weak Equicontinuity in the Mean -/

section Thm4_5

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma card_filter_add_ge_le' {n r : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card ≤ r :=
  ((Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_coe,
      Finset.mem_Ico] at hi ⊢; exact ⟨by omega, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Nat.card_Ico (n - r) n)).trans (by omega)

private lemma weakMeanStep_shift_sub_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (n k : ℕ) (x y : X) :
    weakMeanStep T n x y ≤
      weakMeanStep T n (T^[k] x) (T^[k] y) +
        2 * (k : ℝ) * Metric.diam (Set.univ : Set X) / (n : ℝ) := by
  let M := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  have hbd : ∀ a b : X, dist a b ≤ M := fun a b ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weakMeanStep_zero]
  · rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    let _ : NeZero n := ⟨hn.ne'⟩
    let ck : Equiv.Perm (Fin n) := Equiv.addRight ⟨k % n, Nat.mod_lt k hn⟩
    have hperm_inv : permDistSum dist (fun i : Fin n ↦ T^[i.1 + 1] x)
          (fun i : Fin n ↦ T^[i.1 + 1] y) =
        permDistSum dist (fun i : Fin n ↦ T^[(ck i).1 + 1] x)
          (fun i : Fin n ↦ T^[(ck i).1 + 1] y) := by
      rw [permDistSum_def, permDistSum_def]
      refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦
          (Finset.inf'_le _ (Finset.mem_univ (ck⁻¹.trans (σ.trans ck)))).trans_eq
            (Fintype.sum_equiv ck _ _ fun i ↦ by simp [Equiv.trans_apply]).symm)
        (Finset.le_inf' _ _ fun σ _ ↦
          (Finset.inf'_le _ (Finset.mem_univ (ck.trans (σ.trans ck⁻¹)))).trans_eq
            (Fintype.sum_equiv ck⁻¹ _ _ fun i ↦ by simp [Equiv.trans_apply]).symm)
    rw [hperm_inv, permDistSum_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y)))
    rw [hσ]
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hterm : ∀ i : Fin n,
        dist (T^[(ck i).1 + 1] x) (T^[(ck (σ i)).1 + 1] y) ≤
          dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y)) +
            (if i.1 + k < n then (0 : ℝ) else M) +
            (if (σ i).1 + k < n then (0 : ℝ) else M) := fun i ↦ by
      by_cases hi : i.1 + k < n <;> by_cases hj : (σ i).1 + k < n
      · have hci : (ck i).1 = i.1 + k := by
          simp [ck, Fin.val_add, Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt hi]
        have hcj : (ck (σ i)).1 = (σ i).1 + k := by
          simp [ck, Fin.val_add, Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt hj]
        have hx : T^[i.1 + 1] (T^[k] x) = T^[(ck i).1 + 1] x := by
          rw [← Function.iterate_add_apply, hci, add_right_comm]
        have hy : T^[(σ i).1 + 1] (T^[k] y) = T^[(ck (σ i)).1 + 1] y := by
          rw [← Function.iterate_add_apply, hcj, add_right_comm]
        simp only [hi, ↓reduceIte, hj, add_zero, hx, hy, le_refl]
      all_goals
        simp only [hi, ↓reduceIte, hj, add_zero]
        linarith [hbd (T^[(ck i).1 + 1] x) (T^[(ck (σ i)).1 + 1] y),
          dist_nonneg (x := T^[i.1 + 1] (T^[k] x)) (y := T^[(σ i).1 + 1] (T^[k] y))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hr_bad : (∑ i : Fin n, if i.1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le') hM
    have hs_bad : (∑ i : Fin n, if (σ i).1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
      rw [Fintype.sum_equiv σ _ (fun i ↦ if i.1 + k < n then (0 : ℝ) else M) fun _ ↦ rfl]
      exact hr_bad
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum; linarith

/-- On a nonempty compact metric space, a minimal continuous map is weakly mean equicontinuous
if and only if it is weakly equicontinuous in the mean. -/
theorem IsMinimalMap.isWeaklyMeanEquicontinuous_iff_isWeaklyEquicontinuousInMean {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) :
    IsWeaklyMeanEquicontinuous T ↔ IsWeaklyEquicontinuousInMean T := by
  constructor
  · intro hwme
    rw [isWeaklyMeanEquicontinuous_iff] at hwme
    rw [isWeaklyEquicontinuousInMean_iff]; intro x₀; rw [isWeaklyEquicontinuousInMeanPt_iff]
    intro ε hε
    obtain ⟨z⟩ := ‹Nonempty X›
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      (isWeaklyMeanEquicontinuousPt_iff.mp (hwme z)) (ε / 8) (by positivity)
    let U₀ := Metric.ball z (δ₁ / 2)
    have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
    have : BaireSpace U₀ := hU₀_open.baireSpace
    let A : ℕ → Set X := fun m ↦
      {x ∈ Metric.closedBall z (δ₁ / 2) | ∀ n : ℕ, m ≤ n → weakMeanStep T n x z ≤ ε / 4}
    have hA_closed : ∀ m : ℕ, IsClosed (A m) := fun m ↦ by
      rw [show A m = Metric.closedBall z (δ₁ / 2) ∩
          ⋂ (n : ℕ) (_ : m ≤ n), {x : X | weakMeanStep T n x z ≤ ε / 4} from by ext x; simp [A]]
      refine Metric.isClosed_closedBall.inter (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show {x : X | weakMeanStep T 0 x z ≤ ε / 4} = Set.univ from
          Set.eq_univ_of_forall fun _ ↦ by rw [Set.mem_ofPred_eq, weakMeanStep_zero]; positivity]
        exact isClosed_univ
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have heqn : {x : X | weakMeanStep T n x z ≤ ε / 4} = ⋃ σ : Equiv.Perm (Fin n),
            {x : X | (∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] z)) / (n : ℝ) ≤
              ε / 4} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, weakMeanStep_def, permDistSum_def]
          rw [div_le_iff₀ hn_pos]
          refine ⟨fun hx ↦ ?_, fun ⟨σ, hσ⟩ ↦
            (Finset.inf'_le _ (Finset.mem_univ σ)).trans ((div_le_iff₀ hn_pos).mp hσ)⟩
          obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] z))
          exact ⟨σ, (div_le_iff₀ hn_pos).mpr (hσ ▸ hx)⟩
        rw [heqn]
        exact isClosed_iUnion_of_finite fun σ ↦ isClosed_le ((continuous_finset_sum_real Finset.univ
          fun i _ ↦ (hT.iterate (i.1 + 1)).dist continuous_const).div_const _) continuous_const
    have hA_cover : U₀ ⊆ ⋃ m : ℕ, A m := fun x hx ↦ by
      have hlim : upperWeakMeanDist T x z < ε / 4 := by
        rw [upperWeakMeanDist_comm]
        exact (hball₁ x (Metric.ball_subset_ball (by linarith) hx)).trans (by linarith)
      obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
        (upperWeakMeanDist_def T x z ▸ hlim) (isBoundedUnder_weakMeanStep T x z))
      exact Set.mem_iUnion.mpr ⟨m, Metric.ball_subset_closedBall hx, fun n hn ↦ (hm n hn).le⟩
    let B : ℕ → Set U₀ := fun m ↦ ((↑) : U₀ → X) ⁻¹' A m
    have hB_closed : ∀ m : ℕ, IsClosed (B m) := fun m ↦
      (hA_closed m).preimage continuous_subtype_val
    have hB_cover : (⋃ m : ℕ, B m) = Set.univ := by ext ⟨x, hx⟩; simpa [B] using hA_cover hx
    have hex_int : ∃ m₁ : ℕ, (interior (B m₁)).Nonempty := by
      by_contra hnone; push Not at hnone
      have hempty := interior_iUnion_of_isClosed hB_closed
        (fun m ↦ (hB_closed m).isNowhereDense_iff.mpr (hnone m))
      rw [hB_cover, interior_univ] at hempty
      exact (hempty ▸ Set.mem_univ (⟨z, Metric.mem_ball_self (half_pos hδ₁)⟩ : U₀)).elim
    obtain ⟨m₁, hU_int_ne⟩ := hex_int
    let U : Set X := ((↑) : U₀ → X) '' interior (B m₁)
    have hU_open : IsOpen U :=
      (IsOpen.isOpenEmbedding_subtypeVal hU₀_open).isOpenMap _ isOpen_interior
    have hU_sub : U ⊆ A m₁ := by rintro _ ⟨w, hw, rfl⟩; exact @interior_subset U₀ _ (B m₁) w hw
    have hcover_all : (Set.univ : Set X) ⊆ ⋃ i : ℕ, T^[i] ⁻¹' U := fun x _ ↦ by
      obtain ⟨_, hyU, ⟨i, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp
        (Dynamics.isMinimalMap_iff.mp hmin x)).inter_open_nonempty U hU_open (hU_int_ne.image _)
      exact Set.mem_iUnion.mpr ⟨i, hyU⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ T^[i] ⁻¹' U)
      (fun i ↦ hU_open.preimage (hT.iterate i)) hcover_all
    let m₂ := t.sup id + 1
    obtain ⟨δ₂, hδ₂, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun i : Fin m₂ ↦ hU_open.preimage (hT.iterate i.1)) fun x hx ↦ by
        obtain ⟨i, hit, hix⟩ := Set.mem_iUnion₂.mp (ht hx)
        exact Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hit)⟩, hix⟩
    let m := max m₁ (Nat.ceil (8 * (m₂ : ℝ) * Metric.diam (Set.univ : Set X) / ε) + 1)
    choose η_fn hη_pos hη_dist using fun i : ℕ ↦ Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hT.iterate i)) (ε / 4) (by positivity)
    have hne_m : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    let δ₃ := (Finset.range (m + 1)).inf' hne_m η_fn
    have hδ₃ : 0 < δ₃ := (Finset.lt_inf'_iff hne_m).mpr fun i _ ↦ hη_pos i
    refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun y hy ↦ ?_⟩
    rw [supWeakMeanStep_def]
    refine (ciSup_le fun n₀ ↦ ?_).trans_lt (by linarith : 3 * ε / 4 < ε)
    set n := n₀ + 1
    by_cases hnm : n ≤ m
    · rw [weakMeanStep_def, permDistSum_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n₀))]
      refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
      have hterm : ∀ i : Fin n, dist (T^[i.1 + 1] x₀) (T^[i.1 + 1] y) ≤ ε / 4 := fun i ↦ by
        have hyx : dist x₀ y < η_fn (i.1 + 1) := by
          rw [dist_comm]; exact ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _)).trans_le
            (Finset.inf'_le _ (Finset.mem_range.mpr (by omega)))
        exact (hη_dist (i.1 + 1) hyx).le
      calc ∑ i : Fin n, dist (T^[i.1 + 1] x₀) (T^[i.1 + 1] y)
          ≤ ∑ _ : Fin n, (ε / 4) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ ≤ (3 * ε / 4) * (n : ℝ) := by simp [mul_comm]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · push Not at hnm
      obtain ⟨k, hk⟩ := hleb x₀ (Set.mem_univ x₀)
      have hx₀U : T^[k.1] x₀ ∈ U := hk (Metric.mem_ball_self hδ₂)
      have hyU : T^[k.1] y ∈ U := hk (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le
        (min_le_left _ _)))
      have hm₁_le : m₁ ≤ n := (le_max_left _ _).trans hnm.le
      have hshift_step : weakMeanStep T n (T^[k.1] x₀) (T^[k.1] y) ≤ ε / 2 :=
        calc weakMeanStep T n (T^[k.1] x₀) (T^[k.1] y)
            ≤ weakMeanStep T n (T^[k.1] x₀) z + weakMeanStep T n (T^[k.1] y) z := by
              rw [weakMeanStep_comm T n (T^[k.1] y) z]; exact weakMeanStep_triangle T n _ _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add ((hU_sub hx₀U).2 n hm₁_le) ((hU_sub hyU).2 n hm₁_le)
          _ = ε / 2 := by ring
      have herr_step : 2 * (k.1 : ℝ) * Metric.diam (Set.univ : Set X) / (n : ℝ) ≤ ε / 4 := by
        let M := 8 * (m₂ : ℝ) * Metric.diam (Set.univ : Set X) / ε
        have hceil : M < (m : ℝ) := lt_of_lt_of_le (by push_cast; linarith [Nat.le_ceil M])
          (Nat.cast_le.mpr (le_max_right _ _))
        have hmul : 8 * (m₂ : ℝ) * Metric.diam (Set.univ : Set X) < (n : ℝ) * ε :=
          (div_lt_iff₀ hε).mp (hceil.trans (Nat.cast_lt.mpr hnm))
        have h8k : 8 * (k.1 : ℝ) * Metric.diam (Set.univ : Set X) ≤
            8 * (m₂ : ℝ) * Metric.diam (Set.univ : Set X) := by
          nlinarith [Nat.cast_le (α := ℝ).mpr k.2.le, Metric.diam_nonneg (s := (Set.univ : Set X))]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n₀)) (by norm_num : (0 : ℝ) < 4)]
        linarith
      exact (weakMeanStep_shift_sub_le T n k.1 x₀ y).trans
        ((add_le_add hshift_step herr_step).trans_eq (by ring))
  · intro hwim; rw [isWeaklyEquicontinuousInMean_iff] at hwim
    rw [isWeaklyMeanEquicontinuous_iff]; intro x; rw [isWeaklyMeanEquicontinuousPt_iff]
    exact fun ε hε ↦ let ⟨δ, hδ, hball⟩ := (isWeaklyEquicontinuousInMeanPt_iff.mp (hwim x)) ε hε;
      ⟨δ, hδ, fun y hy ↦ (upperWeakMeanDist_le_supWeakMeanStep T x y).trans_lt (hball y hy)⟩

end Thm4_5

/-! ### Theorems 4.7 and 4.8: Open-at-a-Point and Semi-Open Factor Preservation -/

section Thm4_7And4_8

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy that is open at a weakly mean
equicontinuous point $x \in X$, then $\pi(x)$ is a weakly mean equicontinuous point of
$(Y, S)$. -/
theorem IsTopologicalSemiconj.isWeaklyMeanEquicontinuousPt_of_isOpenMapAt {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hπ : Dynamics.IsTopologicalSemiconj π T S)
    {x : X} (hx : x ∈ weakMeanEquicontinuousSet T) (hopen : _root_.IsOpenMapAt π x) :
    π x ∈ weakMeanEquicontinuousSet S := by
  rw [mem_weakMeanEquicontinuousSet_iff, isWeaklyMeanEquicontinuousPt_iff] at hx ⊢
  intro ε hε
  let D := Metric.diam (Set.univ : Set Y); have hD : 0 ≤ D := Metric.diam_nonneg
  let η := ε / (2 * (D + 1)); have hη : 0 < η := by positivity
  obtain ⟨θ', hθ', huc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hπ.continuous)
      η hη
  let θ := min (θ' / 2) η; have hθ : 0 < θ := lt_min (half_pos hθ') hη
  obtain ⟨δX, hδX, hballX⟩ := hx (θ * θ) (mul_pos hθ hθ)
  obtain ⟨δ, hδ, hballY⟩ := Metric.mem_nhds_iff.mp
    ((isOpenMapAt_iff_forall_mem_nhds.mp hopen) _ (Metric.ball_mem_nhds x hδX))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hballY hy
  have hev_S : ∀ᶠ n in atTop, weakMeanStep S n (π x) (π w) ≤ D * θ + η := by
    refine (eventually_lt_of_limsup_lt (upperWeakMeanDist_def T x w ▸ hballX w hw)
      (isBoundedUnder_weakMeanStep T x w)).mono fun n hn ↦ ?_
    have hcntT : (permExceedCount T n θ x w : ℝ) / (n : ℝ) < θ := (mul_lt_mul_iff_right₀ hθ).mp
      ((permExceedCount_mul_le_weakMeanStep T n hθ.le x w).trans_lt hn)
    have hcnt_le : permExceedCount S n η (π x) (π w) ≤ permExceedCount T n θ x w := by
      rw [permExceedCount_def, permExceedCount_def, Finset.le_inf'_iff]; intro σ _
      refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hπ.semiconj.iterate_right (i.1 + 1) x,
        ← hπ.semiconj.iterate_right ((σ i).1 + 1) w] at hi
      by_contra hle; push Not at hle
      exact (hi.trans (huc (hle.trans_lt (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hθ'))))).false
    have hcntS : (permExceedCount S n η (π x) (π w) : ℝ) / (n : ℝ) ≤ θ := by
      rcases Nat.eq_zero_or_pos n with rfl | _
      · simpa using hθ.le
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (Nat.cast_nonneg n)).trans
          hcntT.le
    exact (weakMeanStep_le_diam_mul_permExceedCount S n hη.le (π x) (π w)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hcntS hD) le_rfl)
  have hle_half : D * θ + η ≤ ε / 2 := (add_le_add (mul_le_mul_of_nonneg_left
    (min_le_right _ _) hD) le_rfl).trans_eq (by dsimp only [η]; field_simp [(by positivity :
      (0 : ℝ) < D + 1).ne'])
  rw [upperWeakMeanDist_def]
  exact (limsup_le_of_le (isCoboundedUnder_le_weakMeanStep S (π x) (π w)) hev_S).trans_lt
    (hle_half.trans_lt (half_lt_self hε))

/-- Almost weak mean equicontinuity is preserved by semi-open topological semiconjugacies between
compact metric systems. -/
theorem IsTopologicalSemiconj.isAlmostWeaklyMeanEquicontinuous_of_isSemiOpenMap {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hT : Continuous T)
    (hπ : Dynamics.IsTopologicalSemiconj π T S) (hsemi : IsSemiOpenMap π)
    (halmost : IsAlmostWeaklyMeanEquicontinuous T) :
    IsAlmostWeaklyMeanEquicontinuous S := by
  have hptX : Dynamics.IsPointTransitive T := (isAlmostWeaklyMeanEquicontinuous_iff.mp halmost).1
  obtain ⟨x₀, hx₀⟩ := Dynamics.isPointTransitive_iff.mp hptX
  rw [isAlmostWeaklyMeanEquicontinuous_iff]
  refine ⟨hπ.isPointTransitive hptX, ?_⟩
  rcases isTopologicallyTransitive_or_isolated_transitivePoint hT hx₀ with htransX | ⟨hopen₀, _⟩
  · obtain ⟨x, hx_trans, hx_open⟩ := (dense_of_mem_residual (Filter.inter_mem
      (IsTopologicallyTransitive.residual_isTransitivePoint hT htransX)
      (hsemi.residual_isOpenMapAt hπ.continuous))).nonempty
    exact ⟨π x, IsTopologicalSemiconj.isWeaklyMeanEquicontinuousPt_of_isOpenMapAt hπ
      (mem_weakMeanEquicontinuousSet_iff.mpr
        (halmost.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint hT hx_trans)) hx_open⟩
  · obtain ⟨y, hy⟩ := (isSemiOpenMap_iff.mp hsemi) {x₀} hopen₀ (Set.singleton_nonempty x₀)
    rw [Set.image_singleton] at hy
    have hy_eq : y = π x₀ := Set.mem_singleton_iff.mp (interior_subset hy)
    have hopen_at : _root_.IsOpenMapAt π x₀ :=
      isOpenMapAt_iff_forall_mem_nhds.mpr fun U hU ↦
        mem_of_superset (mem_interior_iff_mem_nhds.mp (hy_eq ▸ hy))
          (Set.singleton_subset_iff.mpr ⟨x₀, mem_of_mem_nhds hU, rfl⟩)
    exact ⟨π x₀, IsTopologicalSemiconj.isWeaklyMeanEquicontinuousPt_of_isOpenMapAt hπ
      (mem_weakMeanEquicontinuousSet_iff.mpr
        (halmost.isWeaklyMeanEquicontinuousPt_of_isTransitivePoint hT hx₀)) hopen_at⟩

end Thm4_7And4_8

end Papers.arxiv_2401_09741

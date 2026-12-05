module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.Paths
public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.Process.DiscreteWeakConvergence

import TauCeti.Probability.Process.PathLaw.FiniteMarginals
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Path Space Topology, Cylinders, and Consistent Infinite-Path Measures

Formalizes the topology, compactness, and clopen cylinder structure of `PathSpace W x` and
`InfPathFrom W x`, the weak convergence characterization on `PathSpace W x`, cylinder
extensionality on `InfPathFrom W x`, and the Ionescu-Tulcea construction of infinite-path
probability measures from consistent cylinder weights.

## Source correspondence

Corresponds to `2024-FCT-arxiv.tex` (`arXiv:2410.01863`),
Section `\label{sec:preliminaries}`: topological and measure-theoretic preliminaries for
`\label{lem:1}`.
-/

public section

open Filter MeasureTheory Preorder ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_01863
/-! ### Part 1: Topology, compactness, and cylinders on `PathSpace` and `InfPathFrom` -/

section TopologyAndCylinders
variable {V : Type*}

private abbrev validInfSet (W : WeightedDigraph V) (x : V) : Set (ℕ → V) :=
  {ω : ℕ → V | ω 0 = x ∧ ∀ n : ℕ, W.Edge (ω n) (ω (n + 1))}

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S E : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ E) = μ E := by
  classical
  exact le_antisymm (measure_mono Set.inter_subset_right) <|
    (measure_mono (t := (S ∩ E) ∪ Sᶜ) fun x hx ↦
      if h : x ∈ S then Or.inl ⟨h, hx⟩ else Or.inr h).trans
    ((measure_union_le _ _).trans (by rw [hS, add_zero]))
private lemma finset_sum_smul_dirac_apply [Fintype V] [MeasurableSpace V] (f : V → ℝ≥0∞)
    {s : Set V} (hs : MeasurableSet s) :
    (∑ y : V, f y • Measure.dirac y) s = ∑ y : V, f y * s.indicator 1 y := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
private lemma finset_sum_smul_dirac_singleton [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (f : V → ℝ≥0∞) (y : V) :
    (∑ z : V, f z • Measure.dirac z) {y} = f y := by
  classical
  rw [finset_sum_smul_dirac_apply f (measurableSet_singleton y), Finset.sum_eq_single y
    (fun z _ hzy ↦ by simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hzy)])
    fun hy ↦ absurd (Finset.mem_univ y) hy]; simp

private def extendFinPath {W : WeightedDigraph V} {x y : V} (u : FinPathFrom W x)
    (h : W.Edge u.1.final y) : FinPathFrom W x :=
  ⟨u.1.append (FinPath.ofEdge h) (FinPath.ofEdge_initial h).symm, by simp [u.2]⟩
private lemma extendFinPath_length {W : WeightedDigraph V} {x y : V} (u : FinPathFrom W x)
    (h : W.Edge u.1.final y) : (extendFinPath u h).1.length = u.1.length + 1 := by
  simp [extendFinPath]
private lemma extendFinPath_vertex_le {W : WeightedDigraph V} {x y : V} (u : FinPathFrom W x)
    (h : W.Edge u.1.final y) (i : Fin (u.1.length + 1)) :
    (extendFinPath u h).1.vertex ⟨i.1, by rw [extendFinPath_length]; omega⟩ = u.1.vertex i :=
  ((FinPath.isPrefix_def _ _).mp
    (FinPath.isPrefix_append u.1 (FinPath.ofEdge h) (FinPath.ofEdge_initial h).symm)).2 i
private lemma extendFinPath_vertex_last {W : WeightedDigraph V} {x y : V} (u : FinPathFrom W x)
    (h : W.Edge u.1.final y) :
    (extendFinPath u h).1.vertex (Fin.last (extendFinPath u h).1.length) = y := by
  rw [← FinPath.final_def]; simp [extendFinPath]

private lemma pathSpace_inr_of_ge {W : WeightedDigraph V} {x : V} (ξ : PathSpace W x) {k n : ℕ}
    (hk : ξ.1 k = Sum.inr ()) (hkn : k ≤ n) : ξ.1 n = Sum.inr () := by
  induction hkn with | refl => exact hk | @step m _ ih => exact ξ.2.2.1 m ih
private lemma singleton_ofFinPath_eq_inter {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    ({ofFinPath u} : Set (PathSpace W x)) =
      UpCylinder u ∩ ((fun ξ : PathSpace W x ↦ ξ.1 (u.1.length + 1)) ⁻¹' {Sum.inr ()}) := by
  ext ξ; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, mem_upCylinder_iff, Set.mem_preimage]
  refine ⟨fun h ↦ h ▸ ⟨fun i ↦ by simp [ofFinPath_apply, Nat.le_of_lt_succ i.2],
      by simp [ofFinPath_apply]⟩, fun ⟨hu, hterm⟩ ↦ ?_⟩
  ext n; rw [ofFinPath_apply]; by_cases hn : n ≤ u.1.length
  · simp only [hn, ↓reduceDIte]; exact hu ⟨n, Nat.lt_succ_of_le hn⟩
  · simp only [hn, ↓reduceDIte]; exact pathSpace_inr_of_ge ξ hterm (by omega)

/-- Decomposition of `UpCylinder u` into `{ofFinPath u}` and one-step extension cylinders. -/
theorem upCylinder_eq_singleton_union_biUnion_succ {W : WeightedDigraph V} {x : V}
    (u : FinPathFrom W x) :
    UpCylinder u = {ofFinPath u} ∪ ⋃ (y : V) (h : W.Edge u.1.final y), UpCylinder
      ⟨u.1.append (FinPath.ofEdge h) (FinPath.ofEdge_initial h).symm, by simp [u.2]⟩ := by
  ext ξ; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, mem_upCylinder_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · cases hnext : ξ.1 (u.1.length + 1) with
    | inr _ => exact Or.inl <| Set.mem_singleton_iff.mp ((singleton_ofFinPath_eq_inter u).symm ▸
        ⟨(mem_upCylinder_iff u ξ).mpr hu, hnext⟩)
    | inl y =>
      have hedge : W.Edge u.1.final y := ξ.2.2.2 u.1.length u.1.final y
        ((FinPath.final_def u.1).symm ▸ hu (Fin.last u.1.length)) hnext
      refine Or.inr ⟨y, hedge, fun i ↦ ?_⟩
      change ξ.1 i.1 = Sum.inl ((extendFinPath u hedge).1.vertex i)
      have hlen := extendFinPath_length u hedge
      have hi2 : i.1 < (extendFinPath u hedge).1.length + 1 := i.2
      by_cases hi : i.1 ≤ u.1.length
      · have hext := extendFinPath_vertex_le u hedge ⟨i.1, Nat.lt_succ_of_le hi⟩
        rw [show (i : Fin (((u.1.append (FinPath.ofEdge hedge)
            (FinPath.ofEdge_initial hedge).symm).length + 1))) = ⟨i.1, by simp; omega⟩ from rfl]
        change ξ.1 i.1 = Sum.inl ((extendFinPath u hedge).1.vertex ⟨i.1, by rw [hlen]; omega⟩)
        rw [hext]; exact hu ⟨i.1, Nat.lt_succ_of_le hi⟩
      · rw [show i = Fin.last (extendFinPath u hedge).1.length from
            Fin.ext (by rw [Fin.val_last]; omega),
          extendFinPath_vertex_last u hedge, Fin.val_last, hlen]; exact hnext
  · rintro (rfl | ⟨y, hedge, hxi⟩) i
    · simp [ofFinPath_apply, Nat.le_of_lt_succ i.2]
    · rw [← extendFinPath_vertex_le u hedge i]; exact hxi ⟨i.1, by simp⟩

/-- Disjointness of `{ofFinPath u}` from every one-step extension cylinder of `u`. -/
theorem disjoint_singleton_ofFinPath_upCylinder_succ {W : WeightedDigraph V} {x y : V}
    (u : FinPathFrom W x) (h : W.Edge u.1.final y) :
    Disjoint ({ofFinPath u} : Set (PathSpace W x)) (UpCylinder
      ⟨u.1.append (FinPath.ofEdge h) (FinPath.ofEdge_initial h).symm, by simp [u.2]⟩) := by
  rw [Set.disjoint_singleton_left, mem_upCylinder_iff]; intro hmem; have h1 := hmem (Fin.last _)
  simp only [Fin.val_last, FinPath.append_length, FinPath.ofEdge_length, ofFinPath_apply,
    show ¬ (u.1.length + 1 ≤ u.1.length) by omega, ↓reduceDIte] at h1
  exact absurd h1 (by simp)

/-- Pairwise disjointness of one-step extension cylinders for distinct successor vertices. -/
theorem disjoint_upCylinder_succ_of_ne {W : WeightedDigraph V} {x y₁ y₂ : V}
    (u : FinPathFrom W x) (h₁ : W.Edge u.1.final y₁) (h₂ : W.Edge u.1.final y₂) (hne : y₁ ≠ y₂) :
    Disjoint (UpCylinder (x := x) ⟨u.1.append (FinPath.ofEdge h₁)
        (FinPath.ofEdge_initial h₁).symm, by simp [u.2]⟩)
      (UpCylinder (x := x) ⟨u.1.append (FinPath.ofEdge h₂)
        (FinPath.ofEdge_initial h₂).symm, by simp [u.2]⟩) := by
  rw [Set.disjoint_left]; intro ξ hξ₁ hξ₂
  have hval (z : V) (hz : W.Edge u.1.final z) (hξ : ξ ∈ UpCylinder (extendFinPath u hz)) :
      ξ.1 (u.1.length + 1) = Sum.inl z := by
    have h := (mem_upCylinder_iff _ _).mp hξ (Fin.last _)
    rwa [extendFinPath_vertex_last u hz, Fin.val_last, extendFinPath_length u hz] at h
  exact hne (Sum.inl.inj ((hval y₁ h₁ hξ₁).symm.trans (hval y₂ h₂ hξ₂)))

/-- The embedding `ofInfPath : InfPathFrom W x → PathSpace W x` is a topological embedding. -/
theorem isEmbedding_ofInfPath [TopologicalSpace V] {W : WeightedDigraph V} {x : V} :
    Topology.IsEmbedding (ofInfPath (W := W) (x := x)) := by
  have hinl : Topology.IsEmbedding (@Sum.inl V Unit) := Topology.IsEmbedding.inl
  have hpi : Topology.IsEmbedding (fun f : ℕ → V ↦ fun n ↦ (Sum.inl (f n) : V ⊕ Unit)) := by
    refine ⟨?_, fun f g h ↦ funext fun n ↦ Sum.inl.inj (congrFun h n)⟩
    rw [Topology.isInducing_iff, Pi.topologicalSpace, Pi.topologicalSpace, induced_iInf]
    refine iInf_congr fun n ↦ ?_
    rw [induced_compose]; (conv_lhs => rw [hinl.isInducing.eq_induced, induced_compose]); rfl
  exact Topology.IsEmbedding.subtypeVal.of_comp_iff.mp <| by
    rw [show (Subtype.val : PathSpace W x → (ℕ → V ⊕ Unit)) ∘ ofInfPath (W := W) (x := x) =
        (fun f : ℕ → V ↦ fun n ↦ (Sum.inl (f n) : V ⊕ Unit)) ∘ Subtype.val by
      ext ω n; exact ofInfPath_apply ω n]
    exact hpi.comp Topology.IsEmbedding.subtypeVal

/-- `ofInfPath : InfPathFrom W x → PathSpace W x` is continuous. -/
theorem continuous_ofInfPath [TopologicalSpace V] {W : WeightedDigraph V} {x : V} :
    Continuous (ofInfPath (W := W) (x := x)) := isEmbedding_ofInfPath.continuous

private noncomputable def retractStep (W : WeightedDigraph V) (x : V) (f : ℕ → V ⊕ Unit) :
    ℕ → V ⊕ Unit
  | 0 => Sum.inl x
  | n + 1 => by
    classical exact match retractStep W x f n, f (n + 1) with
    | Sum.inl a, Sum.inl b => if f 0 = Sum.inl x ∧ W.Edge a b then Sum.inl b else Sum.inr ()
    | _, _ => Sum.inr ()
private noncomputable def pathSpaceRetract (W : WeightedDigraph V) (x : V) (f : ℕ → V ⊕ Unit) :
    PathSpace W x := by
  classical
  refine ⟨retractStep W x f, rfl, fun n hn ↦ by simp [retractStep, hn], ?_⟩
  intro n a b ha hb; simp only [retractStep, ha] at hb
  cases hfn : f (n + 1) with
  | inr _ => simp [hfn] at hb
  | inl c =>
    rw [hfn] at hb; dsimp only at hb; by_cases hc : f 0 = Sum.inl x ∧ W.Edge a c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hb; exact Sum.inl.inj hb ▸ hc.2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hb; cases hb
private lemma pathSpaceRetract_leftInverse (W : WeightedDigraph V) (x : V) (ξ : PathSpace W x) :
    pathSpaceRetract W x ξ.1 = ξ := by
  classical
  ext n; change retractStep W x ξ.1 n = ξ.1 n; induction n with
  | zero => exact ξ.2.1.symm
  | succ m ih =>
    simp only [retractStep, ih]; cases hm : ξ.1 m with
    | inr u => cases u; exact (ξ.2.2.1 m hm).symm
    | inl a => cases hm1 : ξ.1 (m + 1) with
      | inr u => cases u; rfl
      | inl b => exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ξ.2.1, ξ.2.2.2 m a b hm hm1⟩ hnot

private noncomputable def bcfOfClopen {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) : BoundedContinuousFunction X ℝ := by
  classical
  refine BoundedContinuousFunction.mkOfBound ⟨S.indicator (fun _ ↦ (1 : ℝ)), ?_⟩ 1 fun x y ↦ ?_
  · rw [continuous_def]; intro U _
    rw [show (S.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U =
        (if (1 : ℝ) ∈ U then S else ∅) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) by
      ext z; by_cases hz : z ∈ S <;> simp [hz]]
    exact IsOpen.union (by split_ifs <;> [exact hS.isOpen; exact isOpen_empty])
      (by split_ifs <;> [exact hS.isClosed.isOpen_compl; exact isOpen_empty])
  · rw [Real.dist_eq]; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
private lemma integral_bcfOfClopen {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) {S : Set X} (hS : IsClopen S) :
    ∫ y, bcfOfClopen hS y ∂ρ = ρ.real S := by
  classical
  change ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y ∂ρ = ρ.real S
  simpa only [Pi.one_def] using integral_indicator_one hS.isClosed.measurableSet

private def mkFinPathOfInl {W : WeightedDigraph V} {x : V} {N k : ℕ} {w : Fin N → V ⊕ Unit}
    (ξ₀ : PathSpace W x) (hξ₀ : ∀ j : Fin N, ξ₀.1 j.1 = w j) (hk_pos : 0 < k) (hkN : k ≤ N)
    (v : Fin k → V) (hv : ∀ i : Fin k, w ⟨i.1, lt_of_lt_of_le i.2 hkN⟩ = Sum.inl (v i)) :
    FinPathFrom W x :=
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  ⟨{ length := k - 1, vertex i := v (i.cast hk1),
     isEdge i := ξ₀.2.2.2 i.1 _ _
       ((hξ₀ ⟨i.1, lt_of_lt_of_le (by omega) hkN⟩).trans (hv (i.castSucc.cast hk1)))
       ((hξ₀ ⟨i.1 + 1, lt_of_lt_of_le (by omega) hkN⟩).trans (hv (i.succ.cast hk1))) },
   (FinPath.initial_def _).trans <| Sum.inl.inj <|
     ((hξ₀ ⟨0, lt_of_lt_of_le hk_pos hkN⟩).trans (hv ⟨0, hk_pos⟩)).symm.trans ξ₀.2.1⟩

private lemma preimage_val_prefix_cases (W : WeightedDigraph V) (x : V) (N : ℕ)
    (w : Fin N → V ⊕ Unit) :
    let S : Set (PathSpace W x) := {ξ | ∀ j : Fin N, ξ.1 j.1 = w j}
    S = ∅ ∨ (∃ u : FinPathFrom W x, S = UpCylinder u) ∨
      (∃ u : FinPathFrom W x, S = {ofFinPath u}) := by
  classical
  intro S; rcases S.eq_empty_or_nonempty with h | ⟨ξ₀, hξ₀⟩; · exact Or.inl h
  by_cases hN : N = 0
  · subst hN; refine Or.inr (Or.inl ⟨⟨FinPath.single W x, FinPath.single_initial W x⟩, ?_⟩)
    ext ξ; simp only [S, mem_upCylinder_iff, Set.mem_ofPred_eq]
    refine ⟨fun _ i ↦ (by
      have hi0 : i.1 = 0 := by simpa [FinPath.single_length] using i.2
      rw [hi0, ξ.2.1, show i = 0 from Fin.ext hi0, ← FinPath.initial_def, FinPath.single_initial]),
      fun _ j ↦ Fin.elim0 j⟩
  by_cases hall : ∀ j : Fin N, ∃ v : V, w j = Sum.inl v
  · choose v hv using hall; have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)
    refine Or.inr (Or.inl ⟨mkFinPathOfInl ξ₀ hξ₀ (Nat.pos_of_ne_zero hN) le_rfl v hv, ?_⟩)
    ext ξ; simp only [S, mem_upCylinder_iff, Set.mem_ofPred_eq, mkFinPathOfInl]
    exact ⟨fun hξ i ↦ (hξ (i.cast hN1)).trans (hv _),
      fun hξ j ↦ (hξ (j.cast hN1.symm)).trans (by simpa using (hv j).symm)⟩
  push Not at hall
  have hex : ∃ m : ℕ, ∃ hm : m < N, w ⟨m, hm⟩ = Sum.inr () := by
    rcases hall with ⟨j, hj⟩
    cases hwj : w j with
    | inl v => exact absurd hwj (hj v) | inr u => cases u; exact ⟨j.1, j.2, hwj⟩
  let k := Nat.find hex; obtain ⟨hkN, hwk⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0; have h0 := hξ₀ ⟨k, hkN⟩
    rw [hwk] at h0; simp [show k = 0 by omega, ξ₀.2.1] at h0
  have hlt_inl : ∀ i : Fin k, ∃ v : V, w ⟨i.1, lt_trans i.2 hkN⟩ = Sum.inl v := fun i ↦ by
    cases hwi : w ⟨i.1, lt_trans i.2 hkN⟩ with
    | inl v => exact ⟨v, rfl⟩
    | inr u => cases u; exact absurd ⟨lt_trans i.2 hkN, hwi⟩ (Nat.find_min hex i.2)
  choose v hv using hlt_inl; have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  refine Or.inr (Or.inr ⟨mkFinPathOfInl ξ₀ hξ₀ hk_pos hkN.le v hv, ?_⟩)
  ext ξ; rw [singleton_ofFinPath_eq_inter]
  simp only [S, Set.mem_inter_iff, mem_upCylinder_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, mkFinPathOfInl]
  refine ⟨fun hξ ↦ ⟨fun i ↦ (hξ ⟨i.1, lt_trans (by omega) hkN⟩).trans (hv (i.cast hk1)),
      by rw [hk1, hξ ⟨k, hkN⟩, hwk]⟩, fun ⟨hup, hterm⟩ j ↦ ?_⟩
  by_cases hjk : j.1 < k
  · exact (hup ⟨j.1, by omega⟩).trans (hv ⟨j.1, hjk⟩).symm
  · have hge : k ≤ j.1 := by omega
    rw [pathSpace_inr_of_ge ξ (by simpa [hk1] using hterm) hge,
      ← pathSpace_inr_of_ge ξ₀ (by rw [hξ₀ ⟨k, hkN⟩, hwk]) hge, hξ₀ j]

section DiscreteTopologyResults
variable [TopologicalSpace V] [DiscreteTopology V]

/-- The closed subset of `ℕ → V ⊕ Unit` defining `PathSpace W x`. -/
theorem isClosed_pathSpace_set (W : WeightedDigraph V) (x : V) :
    IsClosed {f : ℕ → V ⊕ Unit |
      f 0 = Sum.inl x ∧ (∀ n : ℕ, f n = Sum.inr () → f (n + 1) = Sum.inr ()) ∧
      (∀ (n : ℕ) (a b : V), f n = Sum.inl a → f (n + 1) = Sum.inl b → W.Edge a b)} := by
  have h0 := (isClosed_discrete ({Sum.inl x} : Set (V ⊕ Unit))).preimage
    (continuous_apply (0 : ℕ) : Continuous fun f : ℕ → V ⊕ Unit ↦ f 0)
  have h1 := isClosed_iInter fun n : ℕ ↦ (isClosed_discrete {p : (V ⊕ Unit) × (V ⊕ Unit) |
    p.1 = Sum.inr () → p.2 = Sum.inr ()}).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  have h2 := isClosed_iInter fun n : ℕ ↦ (isClosed_discrete {p : (V ⊕ Unit) × (V ⊕ Unit) |
    ∀ a b : V, p.1 = Sum.inl a → p.2 = Sum.inl b → W.Edge a b}).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  convert h0.inter (h1.inter h2) using 1; ext f; simp

/-- `PathSpace W x` is compact when `V` is finite with the discrete topology. -/
theorem compactSpace_pathSpace [Finite V] (W : WeightedDigraph V) (x : V) :
    CompactSpace (PathSpace W x) :=
  isCompact_iff_compactSpace.mp (isClosed_pathSpace_set W x).isCompact

/-- The coercion `PathSpace W x → (ℕ → V ⊕ Unit)` is a closed topological embedding. -/
theorem isClosedEmbedding_pathSpace_val (W : WeightedDigraph V) (x : V) :
    Topology.IsClosedEmbedding (Subtype.val : PathSpace W x → (ℕ → V ⊕ Unit)) :=
  (isClosed_pathSpace_set W x).isClosedEmbedding_subtypeVal

private lemma isClosed_infPathFrom_set (W : WeightedDigraph V) (x : V) :
    IsClosed (validInfSet W x) := by
  convert ((isClosed_discrete {x}).preimage (continuous_apply 0)).inter
    (isClosed_iInter fun n : ℕ ↦ (isClosed_discrete {p : V × V | W.Edge p.1 p.2}).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))) using 1
  ext ω; simp [validInfSet]

/-- Every upper cylinder `UpCylinder u` is clopen in `PathSpace W x`. -/
theorem isClopen_upCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    IsClopen (UpCylinder u) := by
  rw [show UpCylinder u = ⋂ i : Fin (u.1.length + 1),
      (fun ξ : PathSpace W x ↦ ξ.1 i.1) ⁻¹' {Sum.inl (u.1.vertex i)} by
    ext ξ; simp [mem_upCylinder_iff]]
  exact isClopen_iInter_of_finite fun i ↦
    (isClopen_discrete _).preimage ((continuous_apply i.1).comp continuous_subtype_val)

/-- Every infinite-path cylinder `upInfCylinder u` is clopen in `InfPathFrom W x`. -/
theorem isClopen_upInfCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    IsClopen (upInfCylinder u) :=
  preimage_ofInfPath_upCylinder u ▸ (isClopen_upCylinder u).preimage continuous_ofInfPath

/-- Every finite-path singleton `{ofFinPath u}` is clopen in `PathSpace W x`. -/
theorem isClopen_singleton_ofFinPath {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    IsClopen ({ofFinPath u} : Set (PathSpace W x)) :=
  (singleton_ofFinPath_eq_inter u).symm ▸ (isClopen_upCylinder u).inter
    ((isClopen_discrete {Sum.inr ()}).preimage
      ((continuous_apply (u.1.length + 1)).comp continuous_subtype_val))

private lemma continuous_pathSpaceRetract (W : WeightedDigraph V) (x : V) :
    Continuous (pathSpaceRetract W x) := by
  classical
  refine continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_)
  change Continuous fun f : ℕ → V ⊕ Unit ↦ retractStep W x f n; induction n with
  | zero => exact continuous_const
  | succ m ih =>
    exact (continuous_of_discreteTopology (f := fun p : ((V ⊕ Unit) × (V ⊕ Unit)) × (V ⊕ Unit) ↦
      match p.1.1, p.1.2 with
      | Sum.inl a, Sum.inl b => if p.2 = Sum.inl x ∧ W.Edge a b then Sum.inl b else Sum.inr ()
      | _, _ => Sum.inr ())).comp
        ((ih.prodMk (continuous_apply (m + 1))).prodMk (continuous_apply 0))

section BorelResults
variable [MeasurableSpace V] [BorelSpace V]

private lemma measureReal_upCylinder_eq_singleton_add_tsum [Finite V] {W : WeightedDigraph V}
    {x : V} (μ : Measure (PathSpace W x)) [IsFiniteMeasure μ] (u : FinPathFrom W x) :
    μ.real (UpCylinder u) =
      μ.real {ofFinPath u} +
        ∑' y : {y : V // W.Edge u.1.final y}, μ.real (UpCylinder (extendFinPath u y.2)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hm (v : FinPathFrom W x) : MeasurableSet (UpCylinder v) :=
    (isClopen_upCylinder v).isClosed.measurableSet
  let S : Finset {y : V // W.Edge u.1.final y} := Finset.univ
  have hunion : UpCylinder u = {ofFinPath u} ∪ ⋃ y ∈ S, UpCylinder (extendFinPath u y.2) := by
    rw [upCylinder_eq_singleton_union_biUnion_succ u]; congr 1; ext ξ
    simp only [S, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Subtype.exists]; rfl
  have hdisj : Disjoint ({ofFinPath u} : Set (PathSpace W x))
      (⋃ y ∈ S, UpCylinder (extendFinPath u y.2)) :=
    Set.disjoint_iUnion₂_right.mpr fun y _ ↦ disjoint_singleton_ofFinPath_upCylinder_succ u y.2
  have hpair : Set.Pairwise (↑S) (Function.onFun Disjoint fun y : {y : V // W.Edge u.1.final y} ↦
      UpCylinder (extendFinPath u y.2)) :=
    fun y₁ _ y₂ _ hne ↦ disjoint_upCylinder_succ_of_ne u y₁.2 y₂.2 (fun h ↦ hne (Subtype.ext h))
  rw [hunion, measureReal_union hdisj (Finset.measurableSet_biUnion _ fun y _ ↦ hm _)
      (measure_ne_top μ _) (measure_ne_top μ _),
    measureReal_biUnion_finset hpair (fun y _ ↦ hm _), tsum_fintype]

variable [Countable V]

/-- The coercion `PathSpace W x → (ℕ → V ⊕ Unit)` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_pathSpace_val (W : WeightedDigraph V) (x : V) :
    MeasurableEmbedding (Subtype.val : PathSpace W x → (ℕ → V ⊕ Unit)) :=
  MeasurableEmbedding.subtype_coe (isClosed_pathSpace_set W x).measurableSet
/-- The coercion `InfPathFrom W x → (ℕ → V)` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_infPathFrom_val (W : WeightedDigraph V) (x : V) :
    MeasurableEmbedding (Subtype.val : InfPathFrom W x → (ℕ → V)) :=
  MeasurableEmbedding.subtype_coe (isClosed_infPathFrom_set W x).measurableSet
/-- `ofInfPath : InfPathFrom W x → PathSpace W x` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_ofInfPath {W : WeightedDigraph V} {x : V} :
    MeasurableEmbedding (ofInfPath (W := W) (x := x)) :=
  isEmbedding_ofInfPath.measurableEmbedding <| by
    rw [show Set.range (ofInfPath (W := W) (x := x)) =
        ⋂ n : ℕ, (fun ξ : PathSpace W x ↦ ξ.1 n) ⁻¹' {y : V ⊕ Unit | y ≠ Sum.inr ()} by
      ext ξ; simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun ⟨ω, hω⟩ n ↦ by rw [← hω, ofInfPath_apply]; simp, fun h ↦ ?_⟩
      have hex : ∀ n : ℕ, ∃ v : V, ξ.1 n = Sum.inl v := fun n ↦ by
        cases hv : ξ.1 n with | inl v => exact ⟨v, rfl⟩ | inr _ => exact absurd hv (h n)
      choose ω hω using hex
      exact ⟨⟨ω, Sum.inl.inj ((hω 0).symm.trans ξ.2.1), fun n ↦ ξ.2.2.2 n _ _ (hω n) (hω (n + 1))⟩,
        by ext n; rw [ofInfPath_apply]; exact (hω n).symm⟩]
    exact MeasurableSet.iInter fun n ↦ ((isClosed_discrete _).preimage
      ((continuous_apply n).comp continuous_subtype_val)).measurableSet
/-- `ofInfPath : InfPathFrom W x → PathSpace W x` is measurable. -/
theorem measurable_ofInfPath {W : WeightedDigraph V} {x : V} :
    Measurable (ofInfPath (W := W) (x := x)) := measurableEmbedding_ofInfPath.measurable
/-- Every upper cylinder `UpCylinder u` is measurable in `PathSpace W x`. -/
theorem measurableSet_upCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    MeasurableSet (UpCylinder u) := (isClopen_upCylinder u).isClosed.measurableSet
/-- Every infinite-path cylinder `upInfCylinder u` is measurable in `InfPathFrom W x`. -/
theorem measurableSet_upInfCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    MeasurableSet (upInfCylinder u) := (isClopen_upInfCylinder u).isClosed.measurableSet

/-- Weak convergence of probability measures on `PathSpace W x` along an arbitrary filter `l`
is equivalent to convergence of all upper-cylinder probabilities `UpCylinder u` and all
finite-path singleton probabilities `{ofFinPath u}`. -/
theorem tendsto_probabilityMeasure_pathSpace_iff {ι : Type*} {W : WeightedDigraph V} {x : V}
    {μ : ι → ProbabilityMeasure (PathSpace W x)} {ν : ProbabilityMeasure (PathSpace W x)}
    {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      (∀ u : FinPathFrom W x,
        Tendsto (fun i ↦ (μ i : Measure (PathSpace W x)).real (UpCylinder u)) l
          (𝓝 ((ν : Measure (PathSpace W x)).real (UpCylinder u)))) ∧
      (∀ u : FinPathFrom W x,
        Tendsto (fun i ↦ (μ i : Measure (PathSpace W x)).real {ofFinPath u}) l
          (𝓝 ((ν : Measure (PathSpace W x)).real {ofFinPath u}))) := by
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun u ↦ ?_⟩, fun ⟨hup, hsing⟩ ↦ ?_⟩
  · simpa only [integral_bcfOfClopen _ (isClopen_upCylinder u)] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
        (bcfOfClopen (isClopen_upCylinder u))
  · simpa only [integral_bcfOfClopen _ (isClopen_singleton_ofFinPath u)] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
        (bcfOfClopen (isClopen_singleton_ofFinPath u))
  · let val : PathSpace W x → (ℕ → V ⊕ Unit) := Subtype.val
    have hpi : Tendsto (fun i ↦ (μ i).map val) l (𝓝 (ν.map val)) := by
      rw [MeasureTheory.tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton]; intro N w
      have hmeas : MeasurableSet {f : ℕ → V ⊕ Unit | ∀ j : Fin N, f j.1 = w j} := by
        rw [show {f : ℕ → V ⊕ Unit | ∀ j : Fin N, f j.1 = w j} =
            ⋂ j : Fin N, (fun f : ℕ → V ⊕ Unit ↦ f j.1) ⁻¹' {w j} by ext; simp]
        exact MeasurableSet.iInter fun j : Fin N ↦
          (measurable_pi_apply j.1) (measurableSet_singleton (w j))
      have hmap (ρ : ProbabilityMeasure (PathSpace W x)) :
          ((ρ.map val : ProbabilityMeasure (ℕ → V ⊕ Unit)) : Measure (ℕ → V ⊕ Unit)).real
              {f | ∀ j : Fin N, f j.1 = w j} =
            (ρ : Measure (PathSpace W x)).real {ξ | ∀ j : Fin N, ξ.1 j.1 = w j} := by
        rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply measurable_subtype_coe hmeas]
        rfl
      simp_rw [hmap]; rcases preimage_val_prefix_cases W x N w with he | ⟨u, hu⟩ | ⟨u, hu⟩
      · simp only [he, measureReal_empty]; exact tendsto_const_nhds
      · simp only [hu]; exact hup u
      · simp only [hu]; exact hsing u
    have hcomp (ρ : ProbabilityMeasure (PathSpace W x)) :
        (ρ.map val).map (pathSpaceRetract W x) = ρ := ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (continuous_pathSpaceRetract W x).measurable measurable_subtype_coe,
        show pathSpaceRetract W x ∘ val = id from funext (pathSpaceRetract_leftInverse W x),
        Measure.map_id]
    simpa only [hcomp] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpi
      (continuous_pathSpaceRetract W x)

/-- Two probability measures on `InfPathFrom W x` coincide iff they assign the same probabilities
to all infinite-path cylinders `upInfCylinder u`. -/
theorem ext_probabilityMeasure_infPathFrom {W : WeightedDigraph V} {x : V}
    {μ₁ μ₂ : ProbabilityMeasure (InfPathFrom W x)}
    (h : ∀ u : FinPathFrom W x,
      (μ₁ : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        (μ₂ : Measure (InfPathFrom W x)).real (upInfCylinder u)) :
    μ₁ = μ₂ := by
  classical
  have hval := measurableEmbedding_infPathFrom_val W x
  have hmap_eq : (μ₁ : Measure (InfPathFrom W x)).map Subtype.val =
      (μ₂ : Measure (InfPathFrom W x)).map Subtype.val := by
    apply TauCeti.Probability.measure_eq_of_prefixProj_map_eq; intro N
    refine Measure.ext_of_singleton fun w ↦ ?_
    simp_rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj N) hval.measurable,
      Measure.map_apply ((TauCeti.Probability.measurable_prefixProj (α := V) N).comp
        hval.measurable) (measurableSet_singleton w)]
    let S : Set (InfPathFrom W x) := (TauCeti.Probability.prefixProj V N ∘ Subtype.val) ⁻¹' {w}
    change (μ₁ : Measure (InfPathFrom W x)) S = (μ₂ : Measure (InfPathFrom W x)) S
    by_cases hN : N = 0
    · subst hN; rw [show S = Set.univ by ext ω; simp [S, Subsingleton.elim _ w],
        measure_univ, measure_univ]
    · by_cases hvalid : w ⟨0, Nat.pos_of_ne_zero hN⟩ = x ∧
          ∀ i : Fin (N - 1), W.Edge (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)
      · have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)
        let u : FinPathFrom W x := ⟨⟨N - 1, fun i ↦ w (i.cast hN1), fun i ↦ hvalid.2 i⟩,
          (FinPath.initial_def _).trans hvalid.1⟩
        rw [show S = upInfCylinder u by
            ext ω; simp only [S, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
              mem_upInfCylinder_iff, u]
            exact ⟨fun hω i ↦ congrFun hω (i.cast hN1),
              fun hω ↦ funext fun j ↦ hω (j.cast hN1.symm)⟩,
          ← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _), h u]
      · rw [show S = ∅ by
            ext ω; simp only [S, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]
            intro hω; apply hvalid
            refine ⟨(congrFun hω ⟨0, Nat.pos_of_ne_zero hN⟩).symm.trans ω.2.1, fun i ↦ ?_⟩
            rw [← congrFun hω ⟨i.1, by omega⟩, ← congrFun hω ⟨i.1 + 1, by omega⟩]; exact ω.2.2 i.1,
          measure_empty, measure_empty]
  apply ProbabilityMeasure.toMeasure_injective; ext s hs
  simpa [hval.map_apply, hval.measurableSet_image.mpr hs,
    Set.preimage_image_eq s Subtype.val_injective] using
    congrArg (fun m : Measure (ℕ → V) ↦ m (Subtype.val '' s)) hmap_eq

private noncomputable def comapInfPathFrom {W : WeightedDigraph V} {x : V} (P : Measure (ℕ → V))
    [IsProbabilityMeasure P] (hP : P (validInfSet W x)ᶜ = 0) :
    ProbabilityMeasure (InfPathFrom W x) :=
  ⟨P.comap Subtype.val, ⟨by
    rw [(measurableEmbedding_infPathFrom_val W x).comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    have hadd := measure_add_measure_compl (isClosed_infPathFrom_set W x).measurableSet (μ := P)
    rw [hP, add_zero, measure_univ] at hadd; exact hadd⟩⟩
private lemma comapInfPathFrom_apply_upInfCylinder {W : WeightedDigraph V} {x : V}
    (P : Measure (ℕ → V)) [IsProbabilityMeasure P] (hP : P (validInfSet W x)ᶜ = 0)
    (u : FinPathFrom W x) :
    (comapInfPathFrom P hP : Measure (InfPathFrom W x)) (upInfCylinder u) =
      P.map (fun ω : ℕ → V ↦ (fun i : Fin (u.1.length + 1) ↦ ω i.1)) {u.1.vertex} := by
  have himg : Subtype.val '' upInfCylinder u = validInfSet W x ∩
      ((fun ω : ℕ → V ↦ (fun i : Fin (u.1.length + 1) ↦ ω i.1)) ⁻¹' {u.1.vertex}) := by
    ext ω; simp only [Set.mem_image, mem_upInfCylinder_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, validInfSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hω'⟩, hu, hEq⟩ ↦ hEq ▸ ⟨hω', funext hu⟩,
      fun ⟨hω, hpre⟩ ↦ ⟨⟨ω, hω⟩, fun i ↦ congrFun hpre i, rfl⟩⟩
  change P.comap Subtype.val (upInfCylinder u) = _
  rw [(measurableEmbedding_infPathFrom_val W x).comap_apply, himg,
    measure_inter_eq_of_compl_null hP, ← Measure.map_apply
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton _)]

end BorelResults
end DiscreteTopologyResults
end TopologyAndCylinders

/-! ### Part 2: Infinite-path measure construction from consistent cylinder weights -/

section WeakConvergenceCriterion
variable {V : Type*}

private def iicPath {W : WeightedDigraph V} {x : V} {n : ℕ} (w : (i : Finset.Iic n) → V)
    (h0 : w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ = x)
    (he : ∀ i : Fin n, W.Edge (w ⟨i.1, Finset.mem_Iic.mpr (by omega)⟩)
      (w ⟨i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩)) : FinPathFrom W x :=
  ⟨⟨n, fun i ↦ w ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩, he⟩,
    (FinPath.initial_def _).trans h0⟩
private def finPathToIic {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    (i : Finset.Iic u.1.length) → V :=
  fun i ↦ u.1.vertex ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
private lemma iicPath_succ_eq_extend {W : WeightedDigraph V} {x : V} {m : ℕ}
    (w : (i : Finset.Iic (m + 1)) → V) (h0 : w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (m + 1))⟩ = x)
    (he : ∀ i : Fin (m + 1), W.Edge (w ⟨i.1, Finset.mem_Iic.mpr (by omega)⟩)
      (w ⟨i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩))
    (u' : FinPathFrom W x)
    (hu' : u' = iicPath (fun i : Finset.Iic m ↦ w ⟨i.1, Finset.mem_Iic.mpr (by
      have := Finset.mem_Iic.mp i.2; omega)⟩) h0 (fun i ↦ he ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
    (hedge : W.Edge u'.1.final (w ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩)) :
    iicPath w h0 he = extendFinPath u' hedge := by
  subst hu'
  have hlen₂ : (extendFinPath _ hedge).1.length = m + 1 := by simp [extendFinPath, iicPath]
  have hlen : (iicPath w h0 he).1.length = (extendFinPath _ hedge).1.length := hlen₂.symm
  apply Subtype.ext; apply FinPath.ext hlen
  refine Function.hfunext (by rw [hlen]) fun i j hij ↦ ?_
  have hij' := (Fin.heq_ext_iff (by rw [hlen])).mp hij; have hi2 : i.1 < m + 2 := i.2
  by_cases hi : i.1 ≤ m
  · rw [show j = ⟨i.1, by rw [hlen₂]; omega⟩ by ext; exact hij'.symm,
      extendFinPath_vertex_le _ hedge ⟨i.1, Nat.lt_succ_of_le hi⟩]; exact heq_of_eq rfl
  · have him : i.1 = m + 1 := by omega
    rw [show j = Fin.last (extendFinPath _ hedge).1.length from
        Fin.ext (by rw [Fin.val_last]; exact hij'.symm.trans (him.trans hlen₂.symm)),
      extendFinPath_vertex_last _ hedge]
    exact heq_of_eq (congrArg w (Subtype.ext him))


section WeakConvTheorems
variable [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] [Finite V]

/-- Construction and uniqueness of a probability measure on `InfPathFrom W x` from a nonnegative,
normalized, finitely additive family of cylinder weights `t : FinPathFrom W x → ℝ`. -/
theorem existsUnique_probabilityMeasure_infPathFrom_of_consistent {W : WeightedDigraph V} {x : V}
    (t : FinPathFrom W x → ℝ) (ht_nonneg : ∀ u : FinPathFrom W x, 0 ≤ t u)
    (ht_single : t ⟨FinPath.single W x, FinPath.single_initial W x⟩ = 1)
    (ht_add : ∀ u : FinPathFrom W x,
      (∑' y : {y : V // W.Edge u.1.final y},
        t ⟨u.1.append (FinPath.ofEdge y.2) (FinPath.ofEdge_initial y.2).symm, by simp [u.2]⟩) =
      t u) :
    ∃! μ : ProbabilityMeasure (InfPathFrom W x),
      ∀ u : FinPathFrom W x, (μ : Measure (InfPathFrom W x)).real (upInfCylinder u) = t u := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have ht_add_sum (u : FinPathFrom W x) :
      (∑ y : V, if h : W.Edge u.1.final y then t (extendFinPath u h) else 0) = t u := by
    rw [← ht_add u, tsum_fintype, ← Finset.sum_subset (Finset.filter_subset _ Finset.univ)
      (fun y _ hy ↦ dite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩) hy)]
    exact Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      fun y hy ↦ by simp only [(Finset.mem_filter.mp hy).2, ↓reduceDIte, extendFinPath]
  let IsValid (n : ℕ) (w : (i : Finset.Iic n) → V) : Prop :=
    w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ = x ∧ ∀ i : Fin n,
      W.Edge (w ⟨i.1, Finset.mem_Iic.mpr (by omega)⟩) (w ⟨i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩)
  let κfun (n : ℕ) (w : (i : Finset.Iic n) → V) : Measure V :=
    if hw : IsValid n w then let u := iicPath w hw.1 hw.2; if 0 < t u then ∑ y : V, ENNReal.ofReal
      (if h : W.Edge u.1.final y then t (extendFinPath u h) / t u else 0) • Measure.dirac y
      else Measure.dirac x
    else Measure.dirac x
  let κ (n : ℕ) : Kernel ((i : Finset.Iic n) → V) V := Kernel.ofFunOfCountable (κfun n)
  have _ : ∀ n : ℕ, IsMarkovKernel (κ n) := fun n ↦ ⟨fun w ↦ ⟨by
    change κfun n w Set.univ = 1; dsimp only [κfun]; split_ifs with hw htu <;> [skip; simp; simp]
    set u := iicPath w hw.1 hw.2
    rw [finset_sum_smul_dirac_apply _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
        split_ifs with h <;> [exact div_nonneg (ht_nonneg _) htu.le; exact le_rfl]),
      show (∑ y : V, if h : W.Edge u.1.final y then t (extendFinPath u h) / t u else 0) =
          (∑ y : V, if h : W.Edge u.1.final y then t (extendFinPath u h) else 0) / t u by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp,
      ht_add_sum u, div_self htu.ne', ENNReal.ofReal_one]⟩⟩
  let P : Measure (ℕ → V) := Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac x) κ
  have hP_prefix : ∀ (n : ℕ) (w : (i : Finset.Iic n) → V), P.map (frestrictLe n) {w} =
      if hw : IsValid n w then ENNReal.ofReal (t (iicPath w hw.1 hw.2)) else 0 := by
    intro n; induction n with
    | zero =>
      intro w; rw [show P.map (frestrictLe 0) =
            (Measure.dirac x).map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ V).symm by
          rw [show P = Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac x) κ from rfl,
            Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp],
        Measure.map_apply (MeasurableEquiv.measurable _) (measurableSet_singleton w),
        Measure.dirac_apply' _ ((MeasurableEquiv.measurable _) (measurableSet_singleton w))]
      by_cases hw : IsValid 0 w
      · have hmem : x ∈ (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ V).symm ⁻¹' {w} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]; ext ⟨k, hk⟩
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); subst hk0
          simpa using hw.1.symm
        have hu : iicPath w hw.1 hw.2 = ⟨FinPath.single W x, FinPath.single_initial W x⟩ :=
          Subtype.ext <| FinPath.ext (by simp [iicPath]) <| Function.hfunext (by simp [iicPath])
            fun i j _ ↦ heq_of_eq <| by
              have hi0 : i.1 = 0 := by have := i.2; change i.1 < 1 at this; omega
              have hj0 : j.1 = 0 := by simpa [FinPath.single_length] using j.2
              exact ((congrArg w (Subtype.ext hi0)).trans hw.1).trans
                (by rw [show j = 0 from Fin.ext hj0, ← FinPath.initial_def, FinPath.single_initial])
        simp only [hw, ↓reduceDIte, Set.indicator_of_mem hmem, Pi.one_apply, hu, ht_single,
          ENNReal.ofReal_one]
      · have hnot : x ∉ (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ V).symm ⁻¹' {w} :=
          fun hEq ↦ hw ⟨by simpa using (congrFun hEq ⟨0, Finset.mem_Iic.mpr le_rfl⟩).symm,
            fun i ↦ Fin.elim0 i⟩
        simp only [hw, ↓reduceDIte, Set.indicator_of_notMem hnot]
    | succ m ih =>
      intro w; let w' : (i : Finset.Iic m) → V :=
        fun i ↦ w ⟨i.1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; omega)⟩
      let y : V := w ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩
      have hset : (frestrictLe (π := fun _ : ℕ ↦ V) (m + 1)) ⁻¹' {w} =
          (fun ω : ℕ → V ↦ (frestrictLe m ω, ω (m + 1))) ⁻¹' ({w'} ×ˢ {y}) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
        refine ⟨fun hω ↦ ⟨funext fun ⟨k, hk⟩ ↦ congrFun hω ⟨k, Finset.mem_Iic.mpr
            (by have := Finset.mem_Iic.mp hk; omega)⟩, congrFun hω
            ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩⟩, fun ⟨hω', hωy⟩ ↦ funext fun ⟨k, hk⟩ ↦ ?_⟩
        by_cases hkm : k ≤ m
        · exact congrFun hω' ⟨k, Finset.mem_Iic.mpr hkm⟩
        · have hkeq : k = m + 1 := by have := Finset.mem_Iic.mp hk; omega
          subst hkeq; exact hωy
      rw [Measure.map_apply (measurable_frestrictLe (m + 1)) (measurableSet_singleton w), hset,
        ← Measure.map_apply ((measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))
          ((measurableSet_singleton w').prod (measurableSet_singleton y)),
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply_prod (measurableSet_singleton w') (measurableSet_singleton y),
        lintegral_singleton, mul_comm, ih w']
      by_cases hw : IsValid (m + 1) w
      · have hw' : IsValid m w' := ⟨hw.1, fun i ↦ hw.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
        set u' := iicPath w' hw'.1 hw'.2
        have hedge : W.Edge u'.1.final y := by
          rw [FinPath.final_def]; exact hw.2 ⟨m, Nat.lt_succ_self m⟩
        simp only [hw, hw', ↓reduceDIte, iicPath_succ_eq_extend w hw.1 hw.2 u' rfl hedge]
        by_cases htu' : 0 < t u'
        · rw [show (κ m w') {y} = ENNReal.ofReal (t (extendFinPath u' hedge) / t u') by
              change κfun m w' {y} = _; simp only [κfun, hw', u', htu', ↓reduceDIte, ↓reduceIte,
                finset_sum_smul_dirac_singleton, hedge],
            ← ENNReal.ofReal_mul (ht_nonneg _), mul_div_cancel₀ _ htu'.ne']
        · have htu'0 : t u' = 0 := le_antisymm (not_lt.mp htu') (ht_nonneg _)
          have hle : t (extendFinPath u' hedge) ≤ t u' := by
            rw [← ht_add_sum u']; simpa only [hedge, ↓reduceDIte] using Finset.single_le_sum
              (f := fun z : V ↦ if h : W.Edge u'.1.final z then t (extendFinPath u' h) else 0)
              (fun z _ ↦ by split_ifs with h <;> [exact ht_nonneg _; exact le_rfl])
              (Finset.mem_univ y)
          rw [htu'0, le_antisymm (hle.trans htu'0.le) (ht_nonneg _), ENNReal.ofReal_zero, zero_mul]
      · simp only [hw, ↓reduceDIte]; by_cases hw' : IsValid m w'
        · set u' := iicPath w' hw'.1 hw'.2
          have hne : ¬ W.Edge u'.1.final y := fun hedge ↦ hw ⟨hw'.1, fun i ↦ by
            by_cases him : i.1 < m; · exact hw'.2 ⟨i.1, him⟩
            · have hfe : W.Edge (w ⟨m, Finset.mem_Iic.mpr (by omega)⟩) y := by
                rw [FinPath.final_def] at hedge; exact hedge
              simpa [show i.1 = m by omega, y] using hfe⟩
          simp only [hw', ↓reduceDIte]; by_cases htu' : 0 < t u'
          · rw [show (κ m w') {y} = 0 by
                change κfun m w' {y} = _; simp only [κfun, hw', u', htu', ↓reduceDIte, ↓reduceIte,
                  finset_sum_smul_dirac_singleton, hne, ENNReal.ofReal_zero], mul_zero]
          · rw [le_antisymm (not_lt.mp htu') (ht_nonneg _), ENNReal.ofReal_zero, zero_mul]
        · simp only [hw', ↓reduceDIte, zero_mul]
  have hP_compl : P (validInfSet W x)ᶜ = 0 := by
    refine measure_mono_null (t := ⋃ n : ℕ, frestrictLe n ⁻¹' {w | ¬ IsValid n w}) (fun ω hω ↦ ?_)
      (measure_iUnion_null fun n ↦ ?_)
    · simp only [validInfSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
        Set.mem_iUnion, Set.mem_preimage] at hω ⊢
      rcases hω with h0 | ⟨n, hn⟩
      · exact ⟨0, fun hv ↦ h0 hv.1⟩
      · exact ⟨n + 1, fun hv ↦ hn (hv.2 ⟨n, Nat.lt_succ_self n⟩)⟩
    · rw [← Measure.map_apply (measurable_frestrictLe n) MeasurableSet.of_discrete,
        ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
      intro w; by_cases hw : ¬ IsValid n w
      · rw [Set.indicator_of_mem hw, hP_prefix n w, dite_eq_right_iff.mpr fun h ↦ absurd h hw]
      · rw [Set.indicator_of_notMem hw]
  let μ : ProbabilityMeasure (InfPathFrom W x) := comapInfPathFrom P hP_compl
  have hμ_cyl : ∀ u : FinPathFrom W x,
      (μ : Measure (InfPathFrom W x)).real (upInfCylinder u) = t u := fun u ↦ by
    have hpre : (fun ω : ℕ → V ↦ (fun i : Fin (u.1.length + 1) ↦ ω i.1)) ⁻¹' {u.1.vertex} =
        (frestrictLe (π := fun _ : ℕ ↦ V) u.1.length) ⁻¹' {finPathToIic u} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ funext fun ⟨k, hk⟩ ↦ congrFun h ⟨k, Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)⟩,
        fun h ↦ funext fun i ↦ congrFun h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩⟩
    have hvalid : IsValid u.1.length (finPathToIic u) :=
      ⟨by simpa [finPathToIic, FinPath.initial_def] using u.2, fun i ↦ u.1.isEdge i⟩
    have hu_eq : iicPath (finPathToIic u) hvalid.1 hvalid.2 = u :=
      Subtype.ext (FinPath.ext rfl (heq_of_eq (funext fun _ ↦ rfl)))
    rw [Measure.real, comapInfPathFrom_apply_upInfCylinder, Measure.map_apply
        (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton _), hpre,
      ← Measure.map_apply (measurable_frestrictLe u.1.length) (measurableSet_singleton _),
      hP_prefix u.1.length (finPathToIic u)]
    simp only [hvalid, ↓reduceDIte, hu_eq, ENNReal.toReal_ofReal (ht_nonneg u)]
  exact ⟨μ, hμ_cyl,
    fun ν hν ↦ ext_probabilityMeasure_infPathFrom fun u ↦ (hν u).trans (hμ_cyl u).symm⟩

end WeakConvTheorems
end WeakConvergenceCriterion
end Papers.arxiv_2410_01863

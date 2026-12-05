module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.Defs
public import Papers.arxiv_2407_11667.Regimes
public import Papers.arxiv_2407_11667.DiscreteKernels
public import Papers.arxiv_2407_11667.GraphRiemannSums
public import Papers.arxiv_2407_11667.MixedCumulants

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Walk Diagrams, Edge-Connectivity Vanishing, and Partition Bounds

This module formalizes the walk-diagram framework of Section 3 (and tree-diagram predicates from
Section 4.1) of `arXiv:2407.11667` under standard Lean axioms:

1. **Canonical first-appearance sequences (`IsCanonicalSeq`)**: existence and uniqueness of the
   first-appearance decomposition `canonicalDecomposition` factoring any `g : Fin m → α` through a
   canonical surjection `Fin m → Fin V` and an embedding `Fin V ↪ α`.
2. **Walk realizations and normalized diagrams (`WalkDiagram`)**: loopless walk realizations
   `WalkRealization`, `IsLooplessWalkTuple`, `walkTerm`, reduction of `cumulant (openWalkCount ...)`
   to loopless realizations (`cumulant_openWalkCount_eq_sum_loopless`), the normalized diagram
   structure `WalkDiagram k q` with `Fintype` and `DecidableEq`, underlying graph
   `WalkDiagram.graph`, edge multiplicities `WalkDiagram.mult`, walk-connectivity graph
   `WalkDiagram.stepGraph`, and e-connectivity / tree-diagram predicates.
3. **Diagram bijection and Section 3 lemmas (`(3.9)–(3.19)`)**: the equivalence
   `looplessWalksEquiv`, diagram and partition weights (`walkDiagramWeight`, `walkPartWeight`),
   cumulant diagram expansion (`cumulant_openWalkCount_eq_sum_diagrams`), vanishing of
   non-e-connected diagrams (`sum_walkPartWeight_eq_zero_of_not_isEConnected`, Lemma 3.1),
   the `O((c/N)^E N R^{V-1})` bound (`exists_walkDiagramWeight_le`, Lemma 3.2), and subleading
   partition domination (`abs_walkPartWeight_le`, `abs_cumulant_openWalkCount_sub_sum_connected_le`,
   Lemma 3.3).

## Main declarations

- `Papers.«arxiv-2407.11667».IsCanonicalSeq`, `Papers.«arxiv-2407.11667».canonicalDecomposition`,
  `Papers.«arxiv-2407.11667».canonicalDecomposition_unique`.
- `Papers.«arxiv-2407.11667».WalkRealization`, `Papers.«arxiv-2407.11667».IsLooplessWalkTuple`,
  `Papers.«arxiv-2407.11667».walkTerm`,
  `Papers.«arxiv-2407.11667».cumulant_openWalkCount_eq_sum_loopless`,
  `Papers.«arxiv-2407.11667».WalkDiagram`, `Papers.«arxiv-2407.11667».WalkDiagram.graph`,
  `Papers.«arxiv-2407.11667».WalkDiagram.mult`, `Papers.«arxiv-2407.11667».WalkDiagram.walkEdges`,
  `Papers.«arxiv-2407.11667».WalkDiagram.stepGraph`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsEConnected`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsTreeDiagram`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsMaxTreeDiagram`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsMinTreeDiagram`.
- `Papers.«arxiv-2407.11667».looplessWalksEquiv`,
  `Papers.«arxiv-2407.11667».walkDiagramWeight`, `Papers.«arxiv-2407.11667».walkPartWeight`,
  `Papers.«arxiv-2407.11667».cumulant_openWalkCount_eq_sum_diagrams`,
  `Papers.«arxiv-2407.11667».sum_walkPartWeight_eq_zero_of_not_isEConnected`,
  `Papers.«arxiv-2407.11667».exists_walkDiagramWeight_le`,
  `Papers.«arxiv-2407.11667».abs_walkPartWeight_le`,
  `Papers.«arxiv-2407.11667».abs_cumulant_openWalkCount_sub_sum_connected_le`.
- `Papers.«arxiv-2407.11667».WalkDiagram.two_le_V`,
  `Papers.«arxiv-2407.11667».WalkDiagram.graph_connected_of_isEConnected`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 3.1–3.3, `(3.3)–(3.19)`, Lemmas 3.1–3.3, and Section 4.1 tree-diagram definitions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_11667

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators

/-! ### 1. Canonical First-Appearance Sequences -/

section CanonicalSeq

/-- A sequence `f : Fin m → Fin V` is in canonical first-appearance order when every value
`v = f i` is preceded by all strictly smaller values `u < v`. -/
def IsCanonicalSeq {m V : ℕ} (f : Fin m → Fin V) : Prop :=
  ∀ (i : Fin m) (v : Fin V), f i = v → ∀ u : Fin V, u < v → ∃ j < i, f j = u

/-- Definitional unfolding of `IsCanonicalSeq`. -/
theorem isCanonicalSeq_def {m V : ℕ} (f : Fin m → Fin V) :
    IsCanonicalSeq f =
      ∀ (i : Fin m) (v : Fin V), f i = v → ∀ u : Fin V, u < v → ∃ j < i, f j = u := by
  rfl

/-- Characterization of `IsCanonicalSeq` without an auxiliary equality binder. -/
@[simp, grind =]
theorem isCanonicalSeq_iff {m V : ℕ} {f : Fin m → Fin V} :
    IsCanonicalSeq f ↔ ∀ (i : Fin m) (u : Fin V), u < f i → ∃ j < i, f j = u :=
  ⟨fun h i u hu ↦ h i (f i) rfl u hu, fun h i _ hv u hu ↦ h i u (hv ▸ hu)⟩

private def appendUnique {α : Type*} [DecidableEq α] (acc : List α) (x : α) : List α :=
  if x ∈ acc then acc else acc ++ [x]

private def prefList {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) : ℕ → List α
  | 0 => []
  | k + 1 => if hk : k < m then appendUnique (prefList g k) (g ⟨k, hk⟩) else prefList g k

private lemma prefList_nodup {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) (k : ℕ) :
    (prefList g k).Nodup := by
  induction k with
  | zero => simp [prefList]
  | succ k ih =>
    dsimp [prefList]
    split_ifs with hk
    · dsimp [appendUnique]
      split_ifs with hmem
      · exact ih
      · exact ih.append (List.nodup_singleton _) (fun _ h1 h2 ↦ by simp_all)
    · exact ih

private lemma mem_prefList_iff {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) (k : ℕ)
    (x : α) : x ∈ prefList g k ↔ ∃ j : Fin m, j.1 < k ∧ g j = x := by
  induction k with
  | zero => simp [prefList]
  | succ k ih =>
    dsimp [prefList]
    split_ifs with hk
    · dsimp [appendUnique]
      split_ifs with hmem
      · rw [ih]
        refine ⟨fun ⟨j, hj, hjx⟩ ↦ ⟨j, by omega, hjx⟩, fun ⟨j, hj, hjx⟩ ↦ ?_⟩
        by_cases hjk : j.1 = k
        · have heq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst heq; subst hjx; exact ih.mp hmem
        · exact ⟨j, by omega, hjx⟩
      · simp only [List.mem_append, List.mem_singleton, ih]
        refine ⟨?_, ?_⟩
        · rintro (⟨j, hj, hjx⟩ | rfl)
          · exact ⟨j, by omega, hjx⟩
          · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        · rintro ⟨j, hj, hjx⟩
          by_cases hjk : j.1 = k
          · right; exact hjx.symm.trans (congrArg g (Fin.ext hjk))
          · left; exact ⟨j, by omega, hjx⟩
    · rw [ih]
      refine ⟨fun ⟨j, hj, hjx⟩ ↦ ⟨j, by omega, hjx⟩, fun ⟨j, hj, hjx⟩ ↦ ⟨j, ?_, hjx⟩⟩
      omega

private lemma prefList_prefix_succ {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) (k : ℕ) :
    prefList g k <+: prefList g (k + 1) := by
  dsimp [prefList]
  split_ifs with hk
  · dsimp [appendUnique]
    split_ifs
    · exact List.prefix_rfl
    · exact List.prefix_append _ _
  · exact List.prefix_rfl

private lemma prefList_prefix_of_le {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : prefList g k₁ <+: prefList g k₂ := by
  induction hle with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (prefList_prefix_succ g _)

private lemma list_idxOf_eq_of_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {k : ℕ} (hk : k < L.length) {x : α} (hx : L[k] = x) : L.idxOf x = k := by
  have hmem : x ∈ L := hx ▸ List.getElem_mem hk
  have hi : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hmem
  exact hnd.getElem_inj_iff.mp ((List.getElem_idxOf hi).trans hx.symm)

/-- Canonical first-appearance decomposition of a finite sequence `g : Fin m → α`, producing a
vertex count `V`, a canonical surjection `Fin m → Fin V`, and an embedding `Fin V ↪ α` whose
composition recovers `g`. -/
def canonicalDecomposition {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) :
    Σ V : ℕ, (Fin m → Fin V) × (Fin V ↪ α) :=
  let L := prefList g m
  let hnd : L.Nodup := prefList_nodup g m
  let f : Fin m → Fin L.length := fun i ↦
    ⟨L.idxOf (g i), List.idxOf_lt_length_of_mem ((mem_prefList_iff g m (g i)).mpr ⟨i, i.2, rfl⟩)⟩
  let s : Fin L.length ↪ α :=
    ⟨fun v ↦ L[v.1], fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)⟩
  ⟨L.length, f, s⟩

/-- The canonical index map in `canonicalDecomposition g` is surjective. -/
theorem canonicalDecomposition_surjective {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) :
    Function.Surjective (canonicalDecomposition g).2.1 := by
  intro v
  obtain ⟨j, _, hj⟩ := (mem_prefList_iff g m ((prefList g m)[v.1])).mp (List.getElem_mem v.2)
  refine ⟨j, Fin.ext ?_⟩
  exact list_idxOf_eq_of_getElem (prefList_nodup g m) v.2 hj.symm

/-- The canonical index map in `canonicalDecomposition g` satisfies `IsCanonicalSeq`. -/
theorem canonicalDecomposition_isCanonicalSeq {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) :
    IsCanonicalSeq (canonicalDecomposition g).2.1 := by
  rw [isCanonicalSeq_iff]
  intro i u hu
  let L := prefList g m
  have hnd : L.Nodup := prefList_nodup g m
  have hpref_k : prefList g i.1 <+: L := prefList_prefix_of_le g i.2.le
  have hpref_k1 : prefList g (i.1 + 1) <+: L := prefList_prefix_of_le g i.2
  have hu_lt : u.1 < (prefList g i.1).length := by
    by_cases hmem : g i ∈ prefList g i.1
    · obtain ⟨k₀, hk₀, hgk⟩ := List.mem_iff_getElem.mp hmem
      have hidx : L.idxOf (g i) = k₀ :=
        list_idxOf_eq_of_getElem hnd (hk₀.trans_le hpref_k.length_le)
          ((hpref_k.getElem hk₀).symm.trans hgk)
      have hu' : u.1 < L.idxOf (g i) := hu
      omega
    · have hstep : prefList g (i.1 + 1) = prefList g i.1 ++ [g i] := by
        simp [prefList, i.2, appendUnique, hmem]
      have hk₀ : (prefList g i.1).length < (prefList g (i.1 + 1)).length := by
        rw [hstep, List.length_append, List.length_singleton]; omega
      have hgk : (prefList g (i.1 + 1))[(prefList g i.1).length] = g i := by
        simp [hstep]
      have hidx : L.idxOf (g i) = (prefList g i.1).length :=
        list_idxOf_eq_of_getElem hnd (hk₀.trans_le hpref_k1.length_le)
          ((hpref_k1.getElem hk₀).symm.trans hgk)
      have hu' : u.1 < L.idxOf (g i) := hu
      omega
  have hmem_u : L[u.1] ∈ prefList g i.1 := by
    rw [← hpref_k.getElem hu_lt]; exact List.getElem_mem hu_lt
  obtain ⟨j, hj, hjg⟩ := (mem_prefList_iff g i.1 (L[u.1])).mp hmem_u
  refine ⟨j, hj, Fin.ext ?_⟩
  exact list_idxOf_eq_of_getElem hnd u.2 hjg.symm

/-- Composing the canonical embedding and index map in `canonicalDecomposition g` recovers `g`. -/
theorem canonicalDecomposition_comp {m : ℕ} {α : Type*} [DecidableEq α] (g : Fin m → α) :
    (canonicalDecomposition g).2.2 ∘ (canonicalDecomposition g).2.1 = g := by
  ext i
  exact List.getElem_idxOf _

/-- Uniqueness of the canonical first-appearance decomposition `(V, f, s)`. -/
theorem canonicalDecomposition_unique {m : ℕ} {α : Type*} {g : Fin m → α}
    {V₁ V₂ : ℕ} {f₁ : Fin m → Fin V₁} {f₂ : Fin m → Fin V₂}
    {s₁ : Fin V₁ ↪ α} {s₂ : Fin V₂ ↪ α}
    (hf₁ : Function.Surjective f₁) (hc₁ : IsCanonicalSeq f₁) (h₁ : s₁ ∘ f₁ = g)
    (hf₂ : Function.Surjective f₂) (hc₂ : IsCanonicalSeq f₂) (h₂ : s₂ ∘ f₂ = g) :
    (⟨V₁, f₁, s₁⟩ : Σ V : ℕ, (Fin m → Fin V) × (Fin V ↪ α)) = ⟨V₂, f₂, s₂⟩ := by
  classical
  have hval : ∀ i : Fin m, (f₁ i).1 = (f₂ i).1 := by
    suffices hind : ∀ (k : ℕ) (hk : k < m), (f₁ ⟨k, hk⟩).1 = (f₂ ⟨k, hk⟩).1 from
      fun i ↦ hind i.1 i.2
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hprev : ∃ j : Fin m, j.1 < k ∧ g j = g ⟨k, hk⟩
      · obtain ⟨j, hj, hjg⟩ := hprev
        have h1 : f₁ ⟨k, hk⟩ = f₁ j := s₁.injective (by
          simpa only [Function.comp_apply] using (congrFun h₁ ⟨k, hk⟩).trans
            (hjg.symm.trans (congrFun h₁ j).symm))
        have h2 : f₂ ⟨k, hk⟩ = f₂ j := s₂.injective (by
          simpa only [Function.comp_apply] using (congrFun h₂ ⟨k, hk⟩).trans
            (hjg.symm.trans (congrFun h₂ j).symm))
        rw [h1, h2]
        exact ih j.1 hj j.2
      · push Not at hprev
        rcases lt_trichotomy (f₁ ⟨k, hk⟩).1 (f₂ ⟨k, hk⟩).1 with hlt | heq | hgt
        · let u : Fin V₂ := ⟨(f₁ ⟨k, hk⟩).1, hlt.trans (f₂ ⟨k, hk⟩).2⟩
          obtain ⟨j, hj, hju⟩ := isCanonicalSeq_iff.mp hc₂ ⟨k, hk⟩ u hlt
          have hij : (f₁ j).1 = (f₂ j).1 := ih j.1 hj j.2
          have hfeq : f₁ j = f₁ ⟨k, hk⟩ := Fin.ext (hij.trans (congrArg Fin.val hju))
          have hgeq : g j = g ⟨k, hk⟩ := by
            rw [← congrFun h₁ j, ← congrFun h₁ ⟨k, hk⟩, Function.comp_apply,
              Function.comp_apply, hfeq]
          exact absurd hgeq (hprev j hj)
        · exact heq
        · let u : Fin V₁ := ⟨(f₂ ⟨k, hk⟩).1, hgt.trans (f₁ ⟨k, hk⟩).2⟩
          obtain ⟨j, hj, hju⟩ := isCanonicalSeq_iff.mp hc₁ ⟨k, hk⟩ u hgt
          have hij : (f₁ j).1 = (f₂ j).1 := ih j.1 hj j.2
          have hfeq : f₂ j = f₂ ⟨k, hk⟩ := Fin.ext (hij.symm.trans (congrArg Fin.val hju))
          have hgeq : g j = g ⟨k, hk⟩ := by
            rw [← congrFun h₂ j, ← congrFun h₂ ⟨k, hk⟩, Function.comp_apply,
              Function.comp_apply, hfeq]
          exact absurd hgeq (hprev j hj)
  have hV : V₁ = V₂ := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := hf₁ ⟨V₂, hlt⟩
      have hv := hval i
      rw [hi] at hv
      exact Nat.lt_irrefl _ (hv ▸ (f₂ i).2)
    · by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := hf₂ ⟨V₁, hlt⟩
      have hv := hval i
      rw [hi] at hv
      exact Nat.lt_irrefl _ (hv.symm ▸ (f₁ i).2)
  subst hV
  have hf : f₁ = f₂ := funext fun i ↦ Fin.ext (hval i)
  subst hf
  have hs : s₁ = s₂ := by
    ext v
    obtain ⟨i, rfl⟩ := hf₁ v
    exact (congrFun h₁ i).trans (congrFun h₂ i).symm
  subst hs
  rfl

end CanonicalSeq

/-! ### 2. Walk Realizations, Normalized Diagrams, and Diagram Graphs -/

section WalkDiagramsDef

/-- A tuple of `k` walks of length `q` on `Vertex n`. -/
abbrev WalkRealization (k q n : ℕ) : Type := Fin k → Fin (q + 1) → Vertex n

/-- A walk realization `W` is loopless if consecutive vertices in every walk are distinct. -/
def IsLooplessWalkTuple {k q n : ℕ} (W : WalkRealization k q n) : Prop :=
  ∀ (j : Fin k) (t : Fin q), W j t.castSucc ≠ W j t.succ

/-- Definitional unfolding of `IsLooplessWalkTuple`. -/
theorem isLooplessWalkTuple_def {k q n : ℕ} (W : WalkRealization k q n) :
    IsLooplessWalkTuple W = ∀ (j : Fin k) (t : Fin q), W j t.castSucc ≠ W j t.succ := by
  rfl

/-- Equivalence characterization of `IsLooplessWalkTuple`. -/
@[simp, grind =]
theorem isLooplessWalkTuple_iff {k q n : ℕ} {W : WalkRealization k q n} :
    IsLooplessWalkTuple W ↔ ∀ (j : Fin k) (t : Fin q), W j t.castSucc ≠ W j t.succ := by
  rfl

/-- Decidability of `IsLooplessWalkTuple`. -/
instance instDecidablePredIsLooplessWalkTuple (k q n : ℕ) :
    DecidablePred (IsLooplessWalkTuple (k := k) (q := q) (n := n)) :=
  fun W ↦ decidable_of_iff
    (∀ (j : Fin k) (t : Fin q), W j t.castSucc ≠ W j t.succ)
    isLooplessWalkTuple_iff.symm

/-- Product of `weightedAdjMatrix` entries along a single `q`-step walk `w`. -/
noncomputable def walkTerm (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) (w : Fin (q + 1) → Vertex n) : ℝ :=
  ∏ t : Fin q, weightedAdjMatrix n α R ψ G (w t.castSucc) (w t.succ)

/-- Definitional unfolding of `walkTerm`. -/
theorem walkTerm_def (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) (w : Fin (q + 1) → Vertex n) :
    walkTerm n q α R ψ G w =
      ∏ t : Fin q, weightedAdjMatrix n α R ψ G (w t.castSucc) (w t.succ) := by
  rfl

/-- If a walk repeats two consecutive vertices, its `walkTerm` vanishes identically. -/
theorem walkTerm_eq_zero_of_eq {n q : ℕ} (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) {w : Fin (q + 1) → Vertex n}
    {t : Fin q} (ht : w t.castSucc = w t.succ) :
    walkTerm n q α R ψ G w = 0 := by
  rw [walkTerm_def]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [ht, weightedAdjMatrix_apply_self]

/-- Reduction of `cumulant (openWalkCount n q α R ψ) k` to the sum of mixed cumulants over
loopless walk realizations. -/
theorem cumulant_openWalkCount_eq_sum_loopless (k q n : ℕ) (α c R : ℝ) (ψ : ℝ → ℝ) :
    cumulant (openWalkCount n q α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) =
      ∑ W : {W : WalkRealization k q n // IsLooplessWalkTuple W},
        mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
          (fun j G ↦ walkTerm n q α R ψ G (W.1 j)) := by
  have hopen : openWalkCount n q α R ψ =
      fun G ↦ ∑ w : Fin (q + 1) → Vertex n, walkTerm n q α R ψ G w := by
    ext G
    exact openWalkCount_eq_sum_walks n q α R ψ G
  rw [hopen, cumulant_fintype_sum_eq_sum_mixedCumulant_of_finite
    (erdosRenyiRadiusMeasure n c R ψ) (fun w G ↦ walkTerm n q α R ψ G w) k]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun W : WalkRealization k q n ↦ IsLooplessWalkTuple W)]
  have hzero :
      (∑ W ∈ Finset.univ.filter (fun W : WalkRealization k q n ↦ ¬IsLooplessWalkTuple W),
        mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
          (fun j G ↦ walkTerm n q α R ψ G (W j))) = 0 := by
    refine Finset.sum_eq_zero fun W hW ↦ ?_
    have hnot : ¬IsLooplessWalkTuple W := (Finset.mem_filter.mp hW).2
    rw [isLooplessWalkTuple_iff] at hnot
    push Not at hnot
    obtain ⟨j₀, t₀, hj₀⟩ := hnot
    refine mixedCumulant_eq_zero_of_coord_eq_zero _ _ j₀ ?_
    ext G
    exact walkTerm_eq_zero_of_eq α R ψ G hj₀
  rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter
    (fun W : WalkRealization k q n ↦ IsLooplessWalkTuple W))]
  let eSub : {W : WalkRealization k q n //
      W ∈ Finset.univ.filter (fun W : WalkRealization k q n ↦ IsLooplessWalkTuple W)} ≃
      {W : WalkRealization k q n // IsLooplessWalkTuple W} :=
    { toFun := fun W ↦ ⟨W.1, (Finset.mem_filter.mp W.2).2⟩
      invFun := fun W ↦ ⟨W.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv eSub _ _ fun _ ↦ rfl

/-- Normalized type-II walk diagram on `k` walks of length `q`, with `V` canonically ordered
vertices labeled `0, ..., V - 1` by first appearance and no self-loops. -/
structure WalkDiagram (k q : ℕ) where
  /-- Number of distinct vertices in the diagram. -/
  V : ℕ
  /-- Vertex assignment along each of the `k` walks of `q` steps (`q + 1` vertices). -/
  vmap : Fin k → Fin (q + 1) → Fin V
  /-- Surjectivity onto `Fin V`. -/
  surj : Function.Surjective (Function.uncurry vmap)
  /-- Canonical first-appearance ordering of vertices across flattened `(j, t)` indices. -/
  canonical : IsCanonicalSeq (fun i ↦ Function.uncurry vmap (finProdFinEquiv.symm i))
  /-- Loopless condition: consecutive vertices along every walk are distinct. -/
  loopless : ∀ (j : Fin k) (t : Fin q), vmap j t.castSucc ≠ vmap j t.succ

/-- Extensionality for `WalkDiagram k q` via equality of `V` and heterogeneous equality of
`vmap`. -/
theorem WalkDiagram.ext {k q : ℕ} {D₁ D₂ : WalkDiagram k q}
    (hV : D₁.V = D₂.V) (hv : HEq D₁.vmap D₂.vmap) : D₁ = D₂ := by
  cases D₁
  cases D₂
  dsimp only at hV hv
  subst hV
  cases hv
  rfl

/-- Vertex count upper bound `D.V ≤ k * (q + 1)` from surjectivity. -/
theorem WalkDiagram.V_le {k q : ℕ} (D : WalkDiagram k q) : D.V ≤ k * (q + 1) := by
  simpa only [Fintype.card_fin, Fintype.card_prod] using
    Fintype.card_le_of_surjective (Function.uncurry D.vmap) D.surj

/-- Equivalence between `WalkDiagram k q` and its bounded Sigma representation. -/
def walkDiagramEquivSigma {k q : ℕ} :
    WalkDiagram k q ≃
      { p : Σ V : Fin (k * (q + 1) + 1), (Fin k → Fin (q + 1) → Fin V.1) //
        Function.Surjective (Function.uncurry p.2) ∧
          IsCanonicalSeq (fun i ↦ Function.uncurry p.2 (finProdFinEquiv.symm i)) ∧
          ∀ (j : Fin k) (t : Fin q), p.2 j t.castSucc ≠ p.2 j t.succ } where
  toFun D := ⟨⟨⟨D.V, Nat.lt_succ_of_le D.V_le⟩, D.vmap⟩, D.surj, D.canonical, D.loopless⟩
  invFun p := ⟨p.1.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidability of `IsCanonicalSeq`. -/
instance instDecidablePredIsCanonicalSeq (m V : ℕ) :
    DecidablePred (IsCanonicalSeq (m := m) (V := V)) :=
  fun f ↦ decidable_of_iff (∀ (i : Fin m) (u : Fin V), u < f i → ∃ j < i, f j = u)
    isCanonicalSeq_iff.symm

/-- Decidable equality for `WalkDiagram k q`. -/
instance instDecidableEqWalkDiagram (k q : ℕ) : DecidableEq (WalkDiagram k q) :=
  Equiv.decidableEq walkDiagramEquivSigma

/-- Finite enumeration instance for `WalkDiagram k q`. -/
instance instFintypeWalkDiagram (k q : ℕ) : Fintype (WalkDiagram k q) :=
  Fintype.ofEquiv _ walkDiagramEquivSigma.symm

/-- Underlying simple graph `G(D)` on `Fin D.V` whose edges are pairs joined by at least one
walk step in `D`. -/
def WalkDiagram.graph {k q : ℕ} (D : WalkDiagram k q) : SimpleGraph (Fin D.V) where
  Adj u v := ∃ (j : Fin k) (t : Fin q), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v)
  symm := ⟨fun _ _ ⟨j, t, h⟩ ↦ ⟨j, t, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨j, t, h⟩ ↦ D.loopless j t (by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm)⟩

/-- Adjacency characterization for `WalkDiagram.graph`. -/
@[simp, grind =]
theorem WalkDiagram.graph_adj_iff {k q : ℕ} (D : WalkDiagram k q) (u v : Fin D.V) :
    D.graph.Adj u v ↔
      ∃ (j : Fin k) (t : Fin q), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v) := by
  rfl

/-- Decidability of adjacency in `D.graph`. -/
instance instDecidableRelWalkDiagramGraphAdj {k q : ℕ} (D : WalkDiagram k q) :
    DecidableRel D.graph.Adj :=
  fun u v ↦ decidable_of_iff
    (∃ (j : Fin k) (t : Fin q), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v))
    (D.graph_adj_iff u v).symm

/-- Multiplicity `m(e)` of unordered vertex pair `e : Sym2 (Fin D.V)` across all `k * q`
walk steps of `D`. -/
def WalkDiagram.mult {k q : ℕ} (D : WalkDiagram k q) (e : Sym2 (Fin D.V)) : ℕ :=
  ((Finset.univ : Finset (Fin k × Fin q)).filter
    (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e)).card

/-- Definitional unfolding of `WalkDiagram.mult`. -/
theorem WalkDiagram.mult_def {k q : ℕ} (D : WalkDiagram k q) (e : Sym2 (Fin D.V)) :
    D.mult e = ((Finset.univ : Finset (Fin k × Fin q)).filter
      (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e)).card := by
  rfl

/-- An unordered pair `e` has positive multiplicity `1 ≤ D.mult e` iff it belongs to
`D.graph.edgeFinset`. -/
theorem WalkDiagram.one_le_mult_iff_mem_edgeFinset {k q : ℕ} (D : WalkDiagram k q)
    (e : Sym2 (Fin D.V)) : 1 ≤ D.mult e ↔ e ∈ D.graph.edgeFinset := by
  rw [WalkDiagram.mult_def, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  push Not
  rcases e with ⟨u, v⟩
  simp only [Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    WalkDiagram.graph_adj_iff, Prod.exists]

/-- Sum of edge multiplicities over `D.graph.edgeFinset` equals `k * q`. -/
theorem WalkDiagram.sum_mult_edgeFinset {k q : ℕ} (D : WalkDiagram k q) :
    ∑ e ∈ D.graph.edgeFinset, D.mult e = k * q := by
  have hmem : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin q)),
      s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) ∈ D.graph.edgeFinset := fun p _ ↦ by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, WalkDiagram.graph_adj_iff]
    exact ⟨p.1, p.2, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmem
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, WalkDiagram.mult_def]
    using hfib.symm

/-- Simple edge set traversed by the `j`-th walk of `D`. -/
def WalkDiagram.walkEdges {k q : ℕ} (D : WalkDiagram k q) (j : Fin k) :
    Finset (Sym2 (Fin D.V)) :=
  Finset.univ.image (fun t : Fin q ↦ s(D.vmap j t.castSucc, D.vmap j t.succ))

/-- Definitional unfolding of `WalkDiagram.walkEdges`. -/
theorem WalkDiagram.walkEdges_def {k q : ℕ} (D : WalkDiagram k q) (j : Fin k) :
    D.walkEdges j =
      Finset.univ.image (fun t : Fin q ↦ s(D.vmap j t.castSucc, D.vmap j t.succ)) := by
  rfl

/-- Every walk traverses at most `q` distinct edges. -/
theorem WalkDiagram.card_walkEdges_le {k q : ℕ} (D : WalkDiagram k q) (j : Fin k) :
    (D.walkEdges j).card ≤ q := by
  rw [WalkDiagram.walkEdges_def]
  exact Finset.card_image_le.trans (by simp)

/-- Every edge of `D.walkEdges j` belongs to `D.graph.edgeFinset`. -/
theorem WalkDiagram.walkEdges_subset_edgeFinset {k q : ℕ} (D : WalkDiagram k q) (j : Fin k) :
    D.walkEdges j ⊆ D.graph.edgeFinset := by
  intro e he
  rw [WalkDiagram.walkEdges_def, Finset.mem_image] at he
  obtain ⟨t, _, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (D.graph_adj_iff _ _).mpr ⟨j, t, rfl⟩

/-- `D.graph.edgeFinset` is the union of `D.walkEdges j` over all `j : Fin k`. -/
theorem WalkDiagram.edgeFinset_eq_biUnion_walkEdges {k q : ℕ} (D : WalkDiagram k q) :
    D.graph.edgeFinset = Finset.univ.biUnion D.walkEdges := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, WalkDiagram.graph_adj_iff,
    Finset.mem_biUnion, Finset.mem_univ, true_and, WalkDiagram.walkEdges_def, Finset.mem_image]

/-- Multiplicity of edge `e` within walk `j`. -/
def WalkDiagram.walkMult {k q : ℕ} (D : WalkDiagram k q) (j : Fin k) (e : Sym2 (Fin D.V)) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter
    (fun t ↦ s(D.vmap j t.castSucc, D.vmap j t.succ) = e)).card

/-- Positive `walkMult j e` characterizes membership in `D.walkEdges j`. -/
theorem WalkDiagram.one_le_walkMult_iff_mem {k q : ℕ} (D : WalkDiagram k q) (j : Fin k)
    (e : Sym2 (Fin D.V)) : 1 ≤ D.walkMult j e ↔ e ∈ D.walkEdges j := by
  rw [WalkDiagram.walkMult, WalkDiagram.walkEdges_def, Nat.one_le_iff_ne_zero, ne_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_image]
  push Not
  simp

/-- Simple edge set traversed by a subset `B : Finset (Fin k)` of walks. -/
def WalkDiagram.blockEdges {k q : ℕ} (D : WalkDiagram k q) (B : Finset (Fin k)) :
    Finset (Sym2 (Fin D.V)) :=
  B.biUnion D.walkEdges

/-- Total multiplicity of edge `e` across walks in `B : Finset (Fin k)`. -/
def WalkDiagram.blockMult {k q : ℕ} (D : WalkDiagram k q) (B : Finset (Fin k))
    (e : Sym2 (Fin D.V)) : ℕ :=
  ∑ j ∈ B, D.walkMult j e

/-- Positive `blockMult B e` characterizes membership in `D.blockEdges B`. -/
theorem WalkDiagram.one_le_blockMult_iff_mem {k q : ℕ} (D : WalkDiagram k q)
    (B : Finset (Fin k)) (e : Sym2 (Fin D.V)) :
    1 ≤ D.blockMult B e ↔ e ∈ D.blockEdges B := by
  rw [WalkDiagram.blockMult, WalkDiagram.blockEdges, Finset.mem_biUnion]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have h0 : ∑ j ∈ B, D.walkMult j e = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hm := mt (D.one_le_walkMult_iff_mem j e).mp (hnot j hj)
      omega
    omega
  · rintro ⟨j, hjB, hje⟩
    have hj1 : 1 ≤ D.walkMult j e := (D.one_le_walkMult_iff_mem j e).mpr hje
    exact hj1.trans (Finset.single_le_sum (f := fun i ↦ D.walkMult i e)
      (fun _ _ ↦ Nat.zero_le _) hjB)

/-- If `e ∉ D.blockEdges B`, then `D.blockMult B e = 0`. -/
theorem WalkDiagram.blockMult_eq_zero_of_notMem {k q : ℕ} (D : WalkDiagram k q)
    {B : Finset (Fin k)} {e : Sym2 (Fin D.V)} (he : e ∉ D.blockEdges B) :
    D.blockMult B e = 0 := by
  have h := mt (D.one_le_blockMult_iff_mem B e).mp he
  omega

/-- Every edge of `D.blockEdges B` belongs to `D.graph.edgeFinset`. -/
theorem WalkDiagram.blockEdges_subset_edgeFinset {k q : ℕ} (D : WalkDiagram k q)
    (B : Finset (Fin k)) : D.blockEdges B ⊆ D.graph.edgeFinset := by
  rw [WalkDiagram.blockEdges, WalkDiagram.edgeFinset_eq_biUnion_walkEdges]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ B)

/-- Summing `D.walkMult j e` over all `j : Fin k` recovers `D.mult e`. -/
theorem WalkDiagram.sum_walkMult_eq_mult {k q : ℕ} (D : WalkDiagram k q) (e : Sym2 (Fin D.V)) :
    ∑ j : Fin k, D.walkMult j e = D.mult e := by
  rw [WalkDiagram.mult_def]
  simp_rw [WalkDiagram.walkMult]
  have hcard :
      ((Finset.univ : Finset (Fin k × Fin q)).filter
        (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e)).card =
      ∑ j ∈ (Finset.univ : Finset (Fin k)),
        ((Finset.univ : Finset (Fin q)).filter
          (fun t ↦ s(D.vmap j t.castSucc, D.vmap j t.succ) = e)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (t := (Finset.univ : Finset (Fin k)))
      (s := (Finset.univ : Finset (Fin k × Fin q)).filter
        (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2)
      (fun t ht ↦ ⟨(j, t), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [ht], rfl⟩)
  exact hcard.symm

/-- For any partition `P` of `Finset.univ`, summing `D.blockMult B e` over `B ∈ P.parts`
recovers `D.mult e`. -/
theorem WalkDiagram.sum_blockMult_eq_mult {k q : ℕ} (D : WalkDiagram k q)
    (P : Finpartition (Finset.univ : Finset (Fin k))) (e : Sym2 (Fin D.V)) :
    ∑ B ∈ P.parts, D.blockMult B e = D.mult e := by
  change ∑ B ∈ P.parts, ∑ j ∈ id B, D.walkMult j e = D.mult e
  rw [← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts]
  exact D.sum_walkMult_eq_mult e

/-- Walk-connectivity (e-arc) graph on `Fin k`: two distinct walks are adjacent iff they share at
least one simple edge. -/
def WalkDiagram.stepGraph {k q : ℕ} (D : WalkDiagram k q) : SimpleGraph (Fin k) where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `WalkDiagram.stepGraph`. -/
@[simp, grind =]
theorem WalkDiagram.stepGraph_adj_iff {k q : ℕ} (D : WalkDiagram k q) (j₁ j₂ : Fin k) :
    D.stepGraph.Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂) := by
  rfl

/-- Decidability of adjacency in `D.stepGraph`. -/
instance instDecidableRelWalkDiagramStepGraphAdj {k q : ℕ} (D : WalkDiagram k q) :
    DecidableRel D.stepGraph.Adj :=
  fun j₁ j₂ ↦ decidable_of_iff
    (j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂))
    (D.stepGraph_adj_iff j₁ j₂).symm

/-- A walk diagram `D` is e-connected (`\hat D_k^{(q)}`) when `D.stepGraph` is connected. -/
def WalkDiagram.IsEConnected {k q : ℕ} (D : WalkDiagram k q) : Prop :=
  D.stepGraph.Connected

/-- Definitional unfolding of `WalkDiagram.IsEConnected`. -/
theorem WalkDiagram.isEConnected_def {k q : ℕ} (D : WalkDiagram k q) :
    D.IsEConnected = D.stepGraph.Connected := by
  rfl

/-- Equivalence characterization of `WalkDiagram.IsEConnected`. -/
@[simp, grind =]
theorem WalkDiagram.isEConnected_iff {k q : ℕ} {D : WalkDiagram k q} :
    D.IsEConnected ↔ D.stepGraph.Connected := by
  rfl

/-- Decidability of `WalkDiagram.IsEConnected`. -/
instance instDecidablePredIsEConnected (k q : ℕ) :
    DecidablePred (WalkDiagram.IsEConnected (k := k) (q := q)) :=
  fun D ↦ decidable_of_iff D.stepGraph.Connected D.isEConnected_iff.symm

/-- A walk diagram `D` is of tree-type when it is e-connected and `V = E + 1`. -/
def WalkDiagram.IsTreeDiagram {k q : ℕ} (D : WalkDiagram k q) : Prop :=
  D.IsEConnected ∧ D.V = D.graph.edgeFinset.card + 1

/-- Definitional unfolding of `WalkDiagram.IsTreeDiagram`. -/
theorem WalkDiagram.isTreeDiagram_def {k q : ℕ} (D : WalkDiagram k q) :
    D.IsTreeDiagram = (D.IsEConnected ∧ D.V = D.graph.edgeFinset.card + 1) := by
  rfl

/-- Equivalence characterization of `WalkDiagram.IsTreeDiagram`. -/
@[simp, grind =]
theorem WalkDiagram.isTreeDiagram_iff {k q : ℕ} {D : WalkDiagram k q} :
    D.IsTreeDiagram ↔ D.IsEConnected ∧ D.V = D.graph.edgeFinset.card + 1 := by
  rfl

/-- Decidability of `WalkDiagram.IsTreeDiagram`. -/
instance instDecidablePredIsTreeDiagram (k q : ℕ) :
    DecidablePred (WalkDiagram.IsTreeDiagram (k := k) (q := q)) :=
  fun D ↦ decidable_of_iff _ D.isTreeDiagram_iff.symm

/-- A walk diagram `D` is a maximal tree-type diagram when it is e-connected with
`V = k * (q - 1) + 2` vertices and `E = k * (q - 1) + 1` edges. -/
def WalkDiagram.IsMaxTreeDiagram {k q : ℕ} (D : WalkDiagram k q) : Prop :=
  D.IsEConnected ∧ D.V = k * (q - 1) + 2 ∧ D.graph.edgeFinset.card = k * (q - 1) + 1

/-- Definitional unfolding of `WalkDiagram.IsMaxTreeDiagram`. -/
theorem WalkDiagram.isMaxTreeDiagram_def {k q : ℕ} (D : WalkDiagram k q) :
    D.IsMaxTreeDiagram =
      (D.IsEConnected ∧ D.V = k * (q - 1) + 2 ∧ D.graph.edgeFinset.card = k * (q - 1) + 1) := by
  rfl

/-- Decidability of `WalkDiagram.IsMaxTreeDiagram`. -/
instance instDecidablePredIsMaxTreeDiagram (k q : ℕ) :
    DecidablePred (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)) :=
  fun D ↦ decidable_of_iff
    (D.IsEConnected ∧ D.V = k * (q - 1) + 2 ∧ D.graph.edgeFinset.card = k * (q - 1) + 1)
    (by rw [D.isMaxTreeDiagram_def])

/-- A walk diagram `D` is a minimal tree-type diagram when it is e-connected with `V = 2` vertices
and `E = 1` edge. -/
def WalkDiagram.IsMinTreeDiagram {k q : ℕ} (D : WalkDiagram k q) : Prop :=
  D.IsEConnected ∧ D.V = 2 ∧ D.graph.edgeFinset.card = 1

/-- Definitional unfolding of `WalkDiagram.IsMinTreeDiagram`. -/
theorem WalkDiagram.isMinTreeDiagram_def {k q : ℕ} (D : WalkDiagram k q) :
    D.IsMinTreeDiagram = (D.IsEConnected ∧ D.V = 2 ∧ D.graph.edgeFinset.card = 1) := by
  rfl

/-- Equivalence characterization of `WalkDiagram.IsMinTreeDiagram`. -/
@[simp, grind =]
theorem WalkDiagram.isMinTreeDiagram_iff {k q : ℕ} {D : WalkDiagram k q} :
    D.IsMinTreeDiagram ↔ D.IsEConnected ∧ D.V = 2 ∧ D.graph.edgeFinset.card = 1 := by
  rfl

/-- Decidability of `WalkDiagram.IsMinTreeDiagram`. -/
instance instDecidablePredIsMinTreeDiagram (k q : ℕ) :
    DecidablePred (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)) :=
  fun D ↦ decidable_of_iff _ D.isMinTreeDiagram_iff.symm

end WalkDiagramsDef

/-! ### 3. Bijection `(3.9)–(3.12)` and Section 3 Lemmas 3.1–3.3 -/

section DiagramWeights

private lemma sigma_decomp_heq {m : ℕ} {α : Type*}
    {p₁ p₂ : Σ V : ℕ, (Fin m → Fin V) × (Fin V ↪ α)} (h : p₁ = p₂) :
    p₁.1 = p₂.1 ∧ HEq p₁.2.1 p₂.2.1 ∧ HEq p₁.2.2 p₂.2.2 := by
  subst h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma curried_heq_of_flat_heq {k q V₁ V₂ : ℕ}
    {f₁ : Fin (k * (q + 1)) → Fin V₁} {vmap₂ : Fin k → Fin (q + 1) → Fin V₂}
    (hV : V₁ = V₂)
    (hf : HEq f₁ (fun i ↦ Function.uncurry vmap₂ (finProdFinEquiv.symm i))) :
    HEq (fun j t ↦ f₁ (finProdFinEquiv (j, t))) vmap₂ := by
  subst hV
  rcases eq_of_heq hf with rfl
  refine heq_of_eq ?_
  ext j t
  simp

/-- Equivalence decomposing any loopless walk realization `W : WalkRealization k q n` into its
unique canonical `WalkDiagram k q` and an injective vertex labeling `Fin D.V ↪ Vertex n`. -/
noncomputable def looplessWalksEquiv (k q n : ℕ) :
    {W : WalkRealization k q n // IsLooplessWalkTuple W} ≃
      Σ D : WalkDiagram k q, (Fin D.V ↪ Vertex n) where
  toFun W :=
    let g : Fin (k * (q + 1)) → Vertex n := fun i ↦ Function.uncurry W.1 (finProdFinEquiv.symm i)
    let dec := canonicalDecomposition g
    let vmap : Fin k → Fin (q + 1) → Fin dec.1 := fun j t ↦ dec.2.1 (finProdFinEquiv (j, t))
    have hsurj : Function.Surjective (Function.uncurry vmap) := by
      intro v
      obtain ⟨i, hi⟩ := canonicalDecomposition_surjective g v
      refine ⟨finProdFinEquiv.symm i, ?_⟩
      change dec.2.1 (finProdFinEquiv (finProdFinEquiv.symm i)) = v
      rw [Equiv.apply_symm_apply]
      exact hi
    have hcan : IsCanonicalSeq (fun i ↦ Function.uncurry vmap (finProdFinEquiv.symm i)) := by
      have heq : (fun i ↦ Function.uncurry vmap (finProdFinEquiv.symm i)) = dec.2.1 := by
        funext i
        change dec.2.1 (finProdFinEquiv (finProdFinEquiv.symm i)) = dec.2.1 i
        rw [Equiv.apply_symm_apply]
      rw [heq]
      exact canonicalDecomposition_isCanonicalSeq g
    have hloop : ∀ (j : Fin k) (t : Fin q), vmap j t.castSucc ≠ vmap j t.succ := fun j t h ↦ by
      have hcomp := congrFun (canonicalDecomposition_comp g)
      have h1 := hcomp (finProdFinEquiv (j, t.castSucc))
      have h2 := hcomp (finProdFinEquiv (j, t.succ))
      simp only [Function.comp_apply, g, Equiv.symm_apply_apply, Function.uncurry_apply_pair]
        at h1 h2
      have heq : W.1 j t.castSucc = W.1 j t.succ :=
        h1.symm.trans ((congrArg dec.2.2 h).trans h2)
      exact (isLooplessWalkTuple_iff.mp W.2 j t) heq
    ⟨⟨dec.1, vmap, hsurj, hcan, hloop⟩, dec.2.2⟩
  invFun p :=
    ⟨fun j t ↦ p.2 (p.1.vmap j t), (isLooplessWalkTuple_iff).mpr fun j t h ↦
      p.1.loopless j t (p.2.injective h)⟩
  left_inv W := by
    apply Subtype.ext
    funext j t
    dsimp only
    have hcomp := congrFun (canonicalDecomposition_comp
      (fun i ↦ Function.uncurry W.1 (finProdFinEquiv.symm i))) (finProdFinEquiv (j, t))
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Function.uncurry_apply_pair] using
      hcomp
  right_inv p := by
    rcases p with ⟨D, s⟩
    dsimp only
    let g : Fin (k * (q + 1)) → Vertex n :=
      fun i ↦ Function.uncurry (fun j t ↦ s (D.vmap j t)) (finProdFinEquiv.symm i)
    let dec := canonicalDecomposition g
    let f₂ : Fin (k * (q + 1)) → Fin D.V :=
      fun i ↦ Function.uncurry D.vmap (finProdFinEquiv.symm i)
    have hf₂ : Function.Surjective f₂ :=
      D.surj.comp finProdFinEquiv.symm.surjective
    have hcomp₂ : s ∘ f₂ = g := by
      funext i
      dsimp only [Function.comp_apply, g, f₂]
      rcases finProdFinEquiv.symm i with ⟨j, t⟩
      rfl
    have huniq : (⟨dec.1, dec.2.1, dec.2.2⟩ :
        Σ V : ℕ, (Fin (k * (q + 1)) → Fin V) × (Fin V ↪ Vertex n)) = ⟨D.V, f₂, s⟩ :=
      canonicalDecomposition_unique
        (canonicalDecomposition_surjective g) (canonicalDecomposition_isCanonicalSeq g)
        (canonicalDecomposition_comp g) hf₂ D.canonical hcomp₂
    obtain ⟨hV, hf, hs⟩ := sigma_decomp_heq huniq
    refine Sigma.ext ?_ hs
    exact WalkDiagram.ext hV (curried_heq_of_flat_heq hV hf)

/-- Inverse evaluation of `looplessWalksEquiv`. -/
@[simp, grind =]
theorem looplessWalksEquiv_symm_apply_coe {k q n : ℕ}
    (p : Σ D : WalkDiagram k q, (Fin D.V ↪ Vertex n)) (j : Fin k) (t : Fin (q + 1)) :
    ((looplessWalksEquiv k q n).symm p).1 j t = p.2 (p.1.vmap j t) := by
  rfl

/-- Partition-conditioned diagram weight `(3.12)` for a walk diagram `D` and partition `P` of
`Fin k`. -/
noncomputable def walkPartWeight {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) (P : Finpartition (Finset.univ : Finset (Fin k))) : ℝ :=
  ∑ s : Fin D.V ↪ Vertex n,
    ∏ B ∈ P.parts, ∫ G, (∏ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)))
      ∂(erdosRenyiRadiusMeasure n c R ψ)

/-- Definitional unfolding of `walkPartWeight`. -/
theorem walkPartWeight_def {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) (P : Finpartition (Finset.univ : Finset (Fin k))) :
    walkPartWeight n c R α ψ D P =
      ∑ s : Fin D.V ↪ Vertex n,
        ∏ B ∈ P.parts, ∫ G, (∏ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)))
          ∂(erdosRenyiRadiusMeasure n c R ψ) := by
  rfl

/-- Unpartitioned diagram weight `(3.9)–(3.10)` of a walk diagram `D`, summing the kernel product
over all injective vertex assignments `s : Fin D.V ↪ Vertex n`. -/
noncomputable def walkDiagramWeight {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) : ℝ :=
  ∑ s : Fin D.V ↪ Vertex n,
    ∏ e ∈ D.graph.edgeFinset, (c / (Fintype.card (Vertex n) : ℝ)) *
      sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e

/-- Definitional unfolding of `walkDiagramWeight`. -/
theorem walkDiagramWeight_def {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) :
    walkDiagramWeight n c R α ψ D =
      ∑ s : Fin D.V ↪ Vertex n,
        ∏ e ∈ D.graph.edgeFinset, (c / (Fintype.card (Vertex n) : ℝ)) *
          sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
  rfl

/-- Nonnegativity of `walkDiagramWeight` when `0 ≤ α` and `0 ≤ c`. -/
theorem walkDiagramWeight_nonneg {k q : ℕ} {n : ℕ} {c R α : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (ψ : ℝ → ℝ) (D : WalkDiagram k q) :
    0 ≤ walkDiagramWeight n c R α ψ D := by
  rw [walkDiagramWeight_def]
  refine Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun e _ ↦ mul_nonneg ?_ ?_
  · exact div_nonneg hc (vertexCard_pos n).le
  · rcases e with ⟨u, v⟩
    rw [sym2EdgeKernel_mk]
    exact edgeKernel_nonneg hα ψ _ _

private lemma prod_walkTerm_eq_prod_blockEdges {k q n : ℕ} (α R : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) (s : Fin D.V ↪ Vertex n) (B : Finset (Fin k))
    (G : SimpleGraph (Vertex n)) :
    (∏ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t))) =
      ∏ e ∈ D.blockEdges B, sym2EdgeWeight n α R ψ G (e.map s) ^ D.blockMult B e := by
  have hj_prod : ∀ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)) =
      ∏ e ∈ D.blockEdges B,
        sym2EdgeWeight n α R ψ G (e.map s) ^ D.walkMult j e := fun j hjB ↦ by
    rw [walkTerm_def]
    have hsub : D.walkEdges j ⊆ D.blockEdges B := fun e he ↦
      Finset.mem_biUnion.mpr ⟨j, hjB, he⟩
    have hmem : ∀ t ∈ (Finset.univ : Finset (Fin q)),
        s(D.vmap j t.castSucc, D.vmap j t.succ) ∈ D.blockEdges B := fun t _ ↦
      hsub (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    have hfib := Finset.prod_fiberwise_of_maps_to hmem
      (fun t : Fin q ↦ weightedAdjMatrix n α R ψ G
        (s (D.vmap j t.castSucc)) (s (D.vmap j t.succ)))
    rw [← hfib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hcongr : ∀ t ∈ (Finset.univ : Finset (Fin q)).filter
          (fun t ↦ s(D.vmap j t.castSucc, D.vmap j t.succ) = e),
        weightedAdjMatrix n α R ψ G (s (D.vmap j t.castSucc)) (s (D.vmap j t.succ)) =
          sym2EdgeWeight n α R ψ G (e.map s) := fun t ht ↦ by
      have hte : s(D.vmap j t.castSucc, D.vmap j t.succ) = e := (Finset.mem_filter.mp ht).2
      rw [← hte, Sym2.map_mk, sym2EdgeWeight_mk]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, WalkDiagram.walkMult]
  calc (∏ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)))
      = ∏ j ∈ B, ∏ e ∈ D.blockEdges B, sym2EdgeWeight n α R ψ G (e.map s) ^ D.walkMult j e :=
          Finset.prod_congr rfl hj_prod
    _ = ∏ e ∈ D.blockEdges B, ∏ j ∈ B, sym2EdgeWeight n α R ψ G (e.map s) ^ D.walkMult j e :=
          Finset.prod_comm
    _ = ∏ e ∈ D.blockEdges B, sym2EdgeWeight n α R ψ G (e.map s) ^ D.blockMult B e := by
          refine Finset.prod_congr rfl fun e _ ↦ ?_
          rw [Finset.prod_pow_eq_pow_sum, WalkDiagram.blockMult]

private lemma integral_prod_walkTerm_block {k q n : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hcN : c ≤ (Fintype.card (Vertex n) : ℝ))
    (R α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (D : WalkDiagram k q) (s : Fin D.V ↪ Vertex n) (B : Finset (Fin k)) :
    (∫ G, (∏ j ∈ B, walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)))
      ∂(erdosRenyiRadiusMeasure n c R ψ)) =
      ∏ e ∈ D.blockEdges B, (c / (Fintype.card (Vertex n) : ℝ)) *
        sym2EdgeKernel α ψ (D.blockMult B e) R (fun v ↦ (s v : ℤ)) e := by
  classical
  simp_rw [prod_walkTerm_eq_prod_blockEdges]
  have hinj_map : Set.InjOn (fun e : Sym2 (Fin D.V) ↦ e.map s) ↑(D.blockEdges B) :=
    fun _ _ _ _ h ↦ Sym2.map.injective s.injective h
  let S : Finset (Sym2 (Vertex n)) := (D.blockEdges B).image (fun e ↦ e.map s)
  have hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Vertex n) := by
    intro e' he'
    obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp he'
    have heG : e ∈ D.graph.edgeFinset := D.blockEdges_subset_edgeFinset B heB
    rcases e with ⟨u, v⟩
    have hadj : D.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    have huv : s u ≠ s v := fun h ↦ D.graph.ne_of_adj hadj (s.injective h)
    exact SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using huv)
  let mS : Sym2 (Vertex n) → ℕ := fun e' ↦
    if h : ∃ e ∈ D.blockEdges B, e.map s = e' then D.blockMult B h.choose else 1
  have hmS_eq : ∀ e ∈ D.blockEdges B, mS (e.map s) = D.blockMult B e := fun e he ↦ by
    have hex : ∃ e₀ ∈ D.blockEdges B, e₀.map s = e.map s := ⟨e, he, rfl⟩
    dsimp only [mS]
    rw [dite_eq_left hex]
    have hch := hex.choose_spec
    exact congrArg (D.blockMult B) (Sym2.map.injective s.injective hch.2)
  have hmS_pos : ∀ e' ∈ S, 1 ≤ mS e' := fun e' he' ↦ by
    obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp he'
    rw [hmS_eq e heB]
    exact (D.one_le_blockMult_iff_mem B e).mpr heB
  have hprod_S : ∀ G : SimpleGraph (Vertex n),
      (∏ e ∈ D.blockEdges B, sym2EdgeWeight n α R ψ G (e.map s) ^ D.blockMult B e) =
      ∏ e' ∈ S, sym2EdgeWeight n α R ψ G e' ^ mS e' := fun G ↦ by
    rw [Finset.prod_image hinj_map]
    exact Finset.prod_congr rfl fun e he ↦ by rw [hmS_eq e he]
  simp_rw [hprod_S]
  have hcN' : c ≤ 2 * (n : ℝ) + 1 := by rwa [← vertexCard_real]
  rw [integral_prod_edgeWeight_pow hc0 hcN' α R hψ S hS mS hmS_pos, Finset.prod_image hinj_map]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [hmS_eq e he, vertexCard_real]
  congr 1
  rcases e with ⟨u, v⟩
  rw [Sym2.map_mk, sym2EdgeKernel_mk]
  have hout : s(s u, s v) = s((s(s u, s v)).out.1, (s(s u, s v)).out.2) :=
    (Sym2.mk_fst_out_snd_out _).symm
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
  · rw [← h1, ← h2, abs_sub_comm]

/-- Explicit kernel-product formula for `walkPartWeight` when `0 ≤ c ≤ N` and `ψ` is even. -/
theorem walkPartWeight_eq_kernelProd {k q n : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hcN : c ≤ (Fintype.card (Vertex n) : ℝ))
    (R α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (D : WalkDiagram k q) (P : Finpartition (Finset.univ : Finset (Fin k))) :
    walkPartWeight n c R α ψ D P =
      ∑ s : Fin D.V ↪ Vertex n, ∏ B ∈ P.parts, ∏ e ∈ D.blockEdges B,
        (c / (Fintype.card (Vertex n) : ℝ)) *
          sym2EdgeKernel α ψ (D.blockMult B e) R (fun v ↦ (s v : ℤ)) e := by
  rw [walkPartWeight_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  exact integral_prod_walkTerm_block hc0 hcN R α hψ D s B

private lemma finpartition_parts_top_of_ne_empty {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s ≠ ∅) : (⊤ : Finpartition s).parts = {s} := by
  ext B
  refine ⟨fun hB ↦ Finpartition.parts_top_subset s hB, ?_⟩
  rw [Finset.mem_singleton]
  intro hBs
  rw [hBs]
  by_contra hnot
  have hsub : (⊤ : Finpartition s).parts ⊆ ∅ := fun C hC ↦ by
    have hCs := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hC)
    exact False.elim (hnot (hCs ▸ hC))
  have hemp : (⊤ : Finpartition s).parts = ∅ := Finset.subset_empty.mp hsub
  have hsup := (⊤ : Finpartition s).sup_parts
  rw [hemp, Finset.sup_empty] at hsup
  exact hs hsup.symm

/-- On the trivial 1-block partition `⊤` (for `k ≥ 1`), `walkPartWeight` coincides with
`walkDiagramWeight`. -/
theorem walkPartWeight_top {k q n : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc0 : 0 ≤ c) (hcN : c ≤ (Fintype.card (Vertex n) : ℝ))
    (R α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (D : WalkDiagram k q) :
    walkPartWeight n c R α ψ D ⊤ = walkDiagramWeight n c R α ψ D := by
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [walkPartWeight_eq_kernelProd hc0 hcN R α hψ D ⊤, walkDiagramWeight_def,
    finpartition_parts_top_of_ne_empty huniv_ne]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_singleton]
  have hbe : D.blockEdges Finset.univ = D.graph.edgeFinset :=
    D.edgeFinset_eq_biUnion_walkEdges.symm
  rw [hbe]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [show D.blockMult Finset.univ e = D.mult e from D.sum_walkMult_eq_mult e]

/-- **Diagram cumulant expansion `(3.11)`**: for `1 ≤ k`, the `k`-th cumulant of `openWalkCount`
equals the sum over all normalized walk diagrams `D : WalkDiagram k q` of the Möbius partition sum
of `walkPartWeight`. -/
theorem cumulant_openWalkCount_eq_sum_diagrams {k : ℕ} (hk : 1 ≤ k) (q n : ℕ)
    (α c R : ℝ) (ψ : ℝ → ℝ) :
    cumulant (openWalkCount n q α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) =
      ∑ D : WalkDiagram k q, ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          walkPartWeight n c R α ψ D P := by
  rw [cumulant_openWalkCount_eq_sum_loopless,
    Fintype.sum_equiv (looplessWalksEquiv k q n) _
      (fun p : Σ D : WalkDiagram k q, (Fin D.V ↪ Vertex n) ↦
        mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
          (fun j G ↦ walkTerm n q α R ψ G (fun t ↦ p.2 (p.1.vmap j t))))
      (fun W ↦ by
        congr 1; funext j G; congr 1; funext t
        have h := congrFun (congrFun (congrArg Subtype.val
          ((looplessWalksEquiv k q n).left_inv W)) j) t
        exact h.symm),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  simp_rw [mixedCumulant_of_pos hk, walkPartWeight_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Vanishing of non-e-connected diagrams `(3.13)` (Lemma 3.1)**: if `1 ≤ k` and
`¬D.IsEConnected`, then the Möbius partition sum of `walkPartWeight` for `D` vanishes
identically. -/
theorem sum_walkPartWeight_eq_zero_of_not_isEConnected {k : ℕ} (hk : 1 ≤ k) {q n : ℕ}
    (c R α : ℝ) (ψ : ℝ → ℝ) {D : WalkDiagram k q} (hD : ¬D.IsEConnected) :
    (∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        walkPartWeight n c R α ψ D P) = 0 := by
  classical
  simp_rw [walkPartWeight_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← mixedCumulant_of_pos hk (erdosRenyiRadiusMeasure n c R ψ)
    (fun j G ↦ walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t))), mixedCumulant_def]
  let j₀ : Fin k := ⟨0, hk⟩
  let A : Finset (Fin k) := Finset.univ.filter (fun j ↦ D.stepGraph.Reachable j₀ j)
  let B : Finset (Fin k) := Finset.univ \ A
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  have hB : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hD; rw [WalkDiagram.isEConnected_iff]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨j₀⟩ }
    have hmemA : ∀ j : Fin k, j ∈ A := fun j ↦ by
      by_contra hnot
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    exact (Finset.mem_filter.mp (hmemA j₁)).2.symm.trans (Finset.mem_filter.mp (hmemA j₂)).2
  have hAB : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hdisj_walk : ∀ j₁ ∈ A, ∀ j₂ ∈ B, Disjoint (D.walkEdges j₁) (D.walkEdges j₂) := by
    intro j₁ hj₁ j₂ hj₂; by_contra hnd
    have hne : j₁ ≠ j₂ := fun h ↦ (Finset.mem_sdiff.mp hj₂).2 (h ▸ hj₁)
    have hadj : D.stepGraph.Adj j₁ j₂ := (D.stepGraph_adj_iff j₁ j₂).mpr ⟨hne, hnd⟩
    exact (Finset.mem_sdiff.mp hj₂).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₁).2.trans hadj.reachable⟩)
  let κ := {e : Sym2 (Vertex n) // ¬e.IsDiag}
  let ξ : κ → SimpleGraph (Vertex n) → ℝ := fun e G ↦ if edgeBool e.1 G then 1 else 0
  have hξ_indep : iIndepFun ξ (erdosRenyiRadiusMeasure n c R ψ) :=
    (iIndepFun_edgeBool_erdosRenyiRadiusMeasure n c R ψ).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hξ_meas : ∀ e : κ, AEMeasurable (ξ e) (erdosRenyiRadiusMeasure n c R ψ) :=
    fun _ ↦ Measurable.aemeasurable Measurable.of_discrete
  let embStep : ∀ (j : Fin k) (t : Fin q), κ := fun j t ↦
    ⟨s(s (D.vmap j t.castSucc), s (D.vmap j t.succ)),
      Sym2.mk_isDiag_iff.not.mpr fun h ↦ D.loopless j t (s.injective h)⟩
  let E : Fin k → Finset κ := fun j ↦ Finset.univ.image (embStep j)
  let wt : Fin k → Fin q → ℝ := fun j t ↦
    1 + α * (ψ (|((s (D.vmap j t.castSucc) : ℝ) - (s (D.vmap j t.succ) : ℝ))| / R)) ^ 2
  let g : ∀ j : Fin k, (E j → ℝ) → ℝ := fun j u ↦
    ∏ t : Fin q, wt j t * u ⟨embStep j t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  have hg : ∀ j : Fin k, Measurable (g j) := fun j ↦
    Finset.measurable_prod Finset.univ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hX : ∀ (j : Fin k) (G : SimpleGraph (Vertex n)),
      walkTerm n q α R ψ G (fun t ↦ s (D.vmap j t)) = g j (fun e : E j ↦ ξ e.1 G) := by
    intro j G; rw [walkTerm_def]; refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp only [g, ξ, wt, embStep]; rw [weightedAdjMatrix_apply]
    by_cases hadj : G.Adj (s (D.vmap j t.castSucc)) (s (D.vmap j t.succ))
    · have hb : edgeBool s(s (D.vmap j t.castSucc), s (D.vmap j t.succ)) G = true :=
        (edgeBool_eq_true_iff _ G).mpr hadj
      simp [hadj, hb]
    · have hb : edgeBool s(s (D.vmap j t.castSucc), s (D.vmap j t.succ)) G = false := by
        rwa [Bool.eq_false_iff, ne_eq, edgeBool_eq_true_iff]
      simp [hadj, hb]
  have hE_disj : Disjoint (A.biUnion E) (B.biUnion E) := by
    rw [Finset.disjoint_left]; intro e heA heB
    obtain ⟨j₁, hj₁, he1⟩ := Finset.mem_biUnion.mp heA
    obtain ⟨j₂, hj₂, he2⟩ := Finset.mem_biUnion.mp heB
    obtain ⟨t₁, _, ht1⟩ := Finset.mem_image.mp he1
    obtain ⟨t₂, _, ht2⟩ := Finset.mem_image.mp he2
    have hmap_eq : (s(D.vmap j₁ t₁.castSucc, D.vmap j₁ t₁.succ) : Sym2 (Fin D.V)).map s =
        (s(D.vmap j₂ t₂.castSucc, D.vmap j₂ t₂.succ) : Sym2 (Fin D.V)).map s := by
      rw [Sym2.map_mk, Sym2.map_mk]; exact congrArg Subtype.val (ht1.trans ht2.symm)
    have he_eq := Sym2.map.injective s.injective hmap_eq
    exact Finset.disjoint_left.mp (hdisj_walk j₁ hj₁ j₂ hj₂)
      (Finset.mem_image_of_mem _ (Finset.mem_univ t₁))
      (he_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t₂))
  exact mixedCumulantOn_eq_zero_of_iIndepFun_disjoint (erdosRenyiRadiusMeasure n c R ψ)
    hξ_indep hξ_meas E g hg hX hAB hdisj hA hB hE_disj

/-- Any walk diagram with `1 ≤ k` and `1 ≤ q` has at least two vertices (`2 ≤ D.V`). -/
theorem WalkDiagram.two_le_V {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (D : WalkDiagram k q) :
    2 ≤ D.V := by
  let j₀ : Fin k := ⟨0, hk⟩; let t₀ : Fin q := ⟨0, hq⟩
  have hval : (D.vmap j₀ t₀.castSucc).1 ≠ (D.vmap j₀ t₀.succ).1 :=
    fun h ↦ D.loopless j₀ t₀ (Fin.ext h)
  have h1 := (D.vmap j₀ t₀.castSucc).2; have h2 := (D.vmap j₀ t₀.succ).2; omega

/-- Every vertex along walk `j` is reachable in `D.graph` from `D.vmap j 0`. -/
private lemma WalkDiagram.graph_reachable_vmap {k q : ℕ} (D : WalkDiagram k q)
    (j : Fin k) (t : Fin (q + 1)) :
    D.graph.Reachable (D.vmap j 0) (D.vmap j t) := by
  obtain ⟨m, hm⟩ := t
  induction m with
  | zero => exact .rfl
  | succ m ih =>
    let t' : Fin q := ⟨m, by omega⟩
    exact (ih (Nat.lt_of_succ_lt hm)).trans
      ((D.graph_adj_iff _ _).mpr ⟨j, t', rfl⟩).reachable

/-- If `D` is e-connected (`D.IsEConnected`) and `1 ≤ k`, then the underlying graph
`D.graph` on `Fin D.V` is connected. -/
theorem WalkDiagram.graph_connected_of_isEConnected {k q : ℕ} (hk : 1 ≤ k)
    {D : WalkDiagram k q} (hD : D.IsEConnected) : D.graph.Connected := by
  let j₀ : Fin k := ⟨0, hk⟩
  have hwalk_conn : ∀ {j₁ j₂ : Fin k}, D.stepGraph.Adj j₁ j₂ →
      D.graph.Reachable (D.vmap j₁ 0) (D.vmap j₂ 0) := fun {j₁ j₂} hadj ↦ by
    obtain ⟨_, hnd⟩ := (D.stepGraph_adj_iff j₁ j₂).mp hadj
    obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨t₁, _, ht1⟩ := Finset.mem_image.mp he1
    obtain ⟨t₂, _, ht2⟩ := Finset.mem_image.mp he2
    rcases Sym2.eq_iff.mp (ht1.trans ht2.symm) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (D.graph_reachable_vmap j₁ t₁.castSucc).trans
        (h1 ▸ (D.graph_reachable_vmap j₂ t₂.castSucc).symm)
    · exact (D.graph_reachable_vmap j₁ t₁.castSucc).trans
        (h1 ▸ (D.graph_reachable_vmap j₂ t₂.succ).symm)
  have hwalk_reach : ∀ {a b : Fin k}, D.stepGraph.Walk a b →
      D.graph.Reachable (D.vmap a 0) (D.vmap b 0) := by
    intro a b w; induction w with
    | nil => exact .rfl
    | @cons _ _ _ huv _ ih => exact (hwalk_conn huv).trans ih
  have hstep_reach : ∀ j : Fin k, D.graph.Reachable (D.vmap j₀ 0) (D.vmap j 0) := fun j ↦
    let ⟨w⟩ := hD.preconnected j₀ j; hwalk_reach w
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨D.vmap j₀ 0⟩ }
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := D.surj u; obtain ⟨⟨j₂, t₂⟩, rfl⟩ := D.surj v
  exact (D.graph_reachable_vmap j₁ t₁).symm.trans
    ((hstep_reach j₁).symm.trans ((hstep_reach j₂).trans (D.graph_reachable_vmap j₂ t₂)))

/-- **Diagram weight upper bound `(3.14)` (Lemma 3.2)**: for an e-connected walk diagram `D`
with `1 ≤ k`, `1 ≤ q`, and valid profile moments (`α = 0 ∨ HasAllProfileMoments ψ`),
`|walkDiagramWeight n c R α ψ D| ≤ C * (c / N)^E * N * R^(V - 1)` uniformly for `0 ≤ c` and
`1 ≤ R`. -/
theorem exists_walkDiagramWeight_le {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hD : D.IsEConnected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ (n : ℕ) (c R : ℝ), 0 ≤ c → 1 ≤ R →
      |walkDiagramWeight n c R α ψ D| ≤
        C * (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
          (Fintype.card (Vertex n) : ℝ) * R ^ (D.V - 1) := by
  classical
  have hV2 : 2 ≤ D.V := D.two_le_V hk hq
  have hVeq : D.V = (D.V - 1) + 1 := by omega
  let eFin : Fin D.V ≃ Fin ((D.V - 1) + 1) := finCongr hVeq
  let isoG : D.graph ≃g D.graph.map eFin.toEmbedding := SimpleGraph.Iso.map eFin D.graph
  let G' : SimpleGraph (Fin ((D.V - 1) + 1)) := D.graph.map eFin.toEmbedding
  have hG'_conn : G'.Connected := by
    have hconn := D.graph_connected_of_isEConnected hk hD
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨eFin ⟨0, by omega⟩⟩ }
    obtain ⟨w⟩ := hconn.preconnected (isoG.symm u) (isoG.symm v)
    simpa [isoG, G'] using (w.map isoG.toHom).reachable
  let mult' : Sym2 (Fin ((D.V - 1) + 1)) → ℕ := fun e' ↦ D.mult (e'.map eFin.symm)
  have hmom' : ∀ e' ∈ G'.edgeSet, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
    fun _ _ ↦ hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  obtain ⟨C, hCpos, hC⟩ := exists_sum_connectedGraph_abs_edgeKernel_le G' hG'_conn hψ mult' hmom'
  refine ⟨C, hCpos, fun n c R hc0 hR1 ↦ ?_⟩
  have hp_nn : 0 ≤ c / (Fintype.card (Vertex n) : ℝ) := div_nonneg hc0 (vertexCard_pos n).le
  rw [walkDiagramWeight_def]
  have htri : |∑ s : Fin D.V ↪ Vertex n,
      ∏ e ∈ D.graph.edgeFinset, (c / (Fintype.card (Vertex n) : ℝ)) *
        sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e| ≤
      (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
        ∑ s : Fin D.V ↪ Vertex n,
          ∏ e ∈ D.graph.edgeFinset,
            |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.abs_prod, Finset.prod_congr rfl fun e _ ↦ by
      rw [abs_mul, abs_of_nonneg hp_nn], Finset.prod_mul_distrib, Finset.prod_const]
  have hinj_emb : Function.Injective
      (fun (s : Fin D.V ↪ Vertex n) (w : Fin ((D.V - 1) + 1)) ↦ s (eFin.symm w)) :=
    fun _ _ hEq ↦ DFunLike.ext _ _ fun v ↦ by simpa using congrFun hEq (eFin v)
  have hedge_eq : ∀ s : Fin D.V ↪ Vertex n,
      (∏ e ∈ D.graph.edgeFinset,
        |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e|) =
      ∏ e' ∈ G'.edgeFinset,
        |sym2EdgeKernel α ψ (mult' e') R (fun w ↦ (s (eFin.symm w) : ℤ)) e'| := by
    intro s
    have hmap_fin : G'.edgeFinset = D.graph.edgeFinset.map eFin.toEmbedding.sym2Map := by
      ext e'; induction e' using Sym2.ind with | _ u' v' =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
      constructor
      · rintro ⟨_, u, v, hadj, rfl, rfl⟩
        exact ⟨s(u, v), hadj, rfl⟩
      · rintro ⟨e, he, hmap⟩
        induction e using Sym2.ind with | _ u v =>
        have hadj : D.graph.Adj u v := he
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj), u, v, hadj, rfl, rfl⟩
        · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj.symm), v, u, hadj.symm, rfl, rfl⟩
    rw [hmap_fin, Finset.prod_map]; refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => dsimp [mult']; simp [sym2EdgeKernel_mk]
  have hsum_le : (∑ s : Fin D.V ↪ Vertex n,
      ∏ e ∈ D.graph.edgeFinset,
        |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e|) ≤
      ∑ s' : Fin ((D.V - 1) + 1) → Vertex n,
        ∏ e' ∈ G'.edgeFinset,
          |sym2EdgeKernel α ψ (mult' e') R (fun w ↦ (s' w : ℤ)) e'| := by
    simp_rw [hedge_eq]
    rw [← Finset.sum_image (f := fun s' : Fin ((D.V - 1) + 1) → Vertex n ↦
      ∏ e' ∈ G'.edgeFinset, |sym2EdgeKernel α ψ (mult' e') R (fun w ↦ (s' w : ℤ)) e'|)
      (fun _ _ _ _ h ↦ hinj_emb h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hbound := hC n hR1; rw [← vertexCard_real] at hbound
  calc |walkDiagramWeight n c R α ψ D|
      ≤ (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
          (C * (Fintype.card (Vertex n) : ℝ) * R ^ (D.V - 1)) := by
        rw [← walkDiagramWeight_def] at htri
        exact htri.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hbound) (pow_nonneg hp_nn _))
    _ = C * (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
          (Fintype.card (Vertex n) : ℝ) * R ^ (D.V - 1) := by ring

private lemma prod_edge_split_le {k : ℕ} (n : ℕ) {c α : ℝ} (hα : 0 ≤ α)
    (hc0 : 0 ≤ c) (ψ : ℝ → ℝ) {I : Finset (Finset (Fin k))} (hI : I.Nonempty)
    (κ : Finset (Fin k) → ℕ) (x : ℝ) :
    (∏ B ∈ I, (c / (Fintype.card (Vertex n) : ℝ)) * edgeKernel α ψ (κ B) x) ≤
      (c / (Fintype.card (Vertex n) : ℝ)) ^ I.card *
        edgeKernel α ψ (∑ B ∈ I, κ B) x := by
  have hp0 : 0 ≤ c / (Fintype.card (Vertex n) : ℝ) := div_nonneg hc0 (vertexCard_pos n).le
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
  simp_rw [edgeKernel_def]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
  obtain ⟨B₀, hB₀⟩ := hI; rw [← Finset.mul_prod_erase I _ hB₀]
  have hrest : (∏ _ ∈ I.erase B₀, Real.exp (-(ψ x) ^ 2)) ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ψ x)]))
  exact (mul_le_mul_of_nonneg_left hrest (Real.exp_pos _).le).trans_eq (mul_one _)

/-- **Subleading partition weight domination `(3.18)` (Lemma 3.3)**: for any e-connected diagram
`D`, `0 ≤ α`, `0 ≤ c ≤ N`, even `ψ`, and non-trivial partition `P` (`2 ≤ P.parts.card`),
`0 ≤ walkPartWeight n c R α ψ D P ≤ (c / N) * walkDiagramWeight n c R α ψ D`. -/
theorem abs_walkPartWeight_le {k q n : ℕ} {c R α : ℝ} (hα : 0 ≤ α)
    (hc0 : 0 ≤ c) (hcN : c ≤ (Fintype.card (Vertex n) : ℝ))
    {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    {D : WalkDiagram k q} (hD : D.IsEConnected)
    {P : Finpartition (Finset.univ : Finset (Fin k))} (hP : 2 ≤ P.parts.card) :
    0 ≤ walkPartWeight n c R α ψ D P ∧
      walkPartWeight n c R α ψ D P ≤
        (c / (Fintype.card (Vertex n) : ℝ)) * walkDiagramWeight n c R α ψ D := by
  classical
  have hp0 : 0 ≤ c / (Fintype.card (Vertex n) : ℝ) := div_nonneg hc0 (vertexCard_pos n).le
  have hp1 : c / (Fintype.card (Vertex n) : ℝ) ≤ 1 := (div_le_one (vertexCard_pos n)).mpr hcN
  rw [walkPartWeight_eq_kernelProd hc0 hcN R α hψ D P]
  have hnn : 0 ≤ ∑ s : Fin D.V ↪ Vertex n, ∏ B ∈ P.parts, ∏ e ∈ D.blockEdges B,
      (c / (Fintype.card (Vertex n) : ℝ)) *
        sym2EdgeKernel α ψ (D.blockMult B e) R (fun v ↦ (s v : ℤ)) e := by
    refine Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun B _ ↦
      Finset.prod_nonneg fun e _ ↦ mul_nonneg hp0 ?_
    induction e using Sym2.ind with | _ u v =>
    rw [sym2EdgeKernel_mk]; exact edgeKernel_nonneg hα ψ _ _
  refine ⟨hnn, ?_⟩
  obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
  obtain ⟨j₁, hj₁B⟩ := P.nonempty_of_mem_parts hB₁
  obtain ⟨j₂, hj₂B⟩ := P.nonempty_of_mem_parts hB₂
  have hcut : ∃ e₀ ∈ D.graph.edgeFinset,
      2 ≤ (P.parts.filter (fun B ↦ e₀ ∈ D.blockEdges B)).card := by
    obtain ⟨w⟩ := hD.preconnected j₁ j₂
    have hex_adj : ∃ a b : Fin k, D.stepGraph.Adj a b ∧ P.part a ≠ P.part b := by
      have hpne : P.part j₁ ≠ P.part j₂ := by
        rw [P.part_eq_of_mem hB₁ hj₁B, P.part_eq_of_mem hB₂ hj₂B]; exact hBne
      clear hj₁B hj₂B hB₁ hB₂ hBne
      induction w with
      | nil => exact absurd rfl hpne
      | @cons a b _ hab _ ih =>
        by_cases habP : P.part a = P.part b
        · exact ih (habP ▸ hpne)
        · exact ⟨a, b, hab, habP⟩
    obtain ⟨a, b, hab, habP⟩ := hex_adj
    obtain ⟨e₀, hea, heb⟩ := Finset.not_disjoint_iff.mp ((D.stepGraph_adj_iff a b).mp hab).2
    exact ⟨e₀, D.walkEdges_subset_edgeFinset a hea, Finset.one_lt_card.mpr
      ⟨P.part a, Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ a),
        Finset.mem_biUnion.mpr ⟨a, P.mem_part (Finset.mem_univ a), hea⟩⟩,
       P.part b, Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ b),
        Finset.mem_biUnion.mpr ⟨b, P.mem_part (Finset.mem_univ b), heb⟩⟩, habP⟩⟩
  obtain ⟨e₀, he₀G, he₀_card⟩ := hcut
  rw [walkDiagramWeight_def, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
  let f : Finset (Fin k) → Sym2 (Fin D.V) → ℝ := fun B e ↦
    (c / (Fintype.card (Vertex n) : ℝ)) *
      sym2EdgeKernel α ψ (D.blockMult B e) R (fun v ↦ (s v : ℤ)) e
  have hswap : (∏ B ∈ P.parts, ∏ e ∈ D.blockEdges B, f B e) =
      ∏ e ∈ D.graph.edgeFinset,
        ∏ B ∈ P.parts.filter (fun B ↦ e ∈ D.blockEdges B), f B e := by
    have hB_ext : ∀ B ∈ P.parts, (∏ e ∈ D.blockEdges B, f B e) =
        ∏ e ∈ D.graph.edgeFinset, if e ∈ D.blockEdges B then f B e else 1 := fun B _ ↦ by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (D.blockEdges_subset_edgeFinset B)]
    rw [Finset.prod_congr rfl hB_ext, Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_filter _ _).symm
  rw [hswap]
  have hedge_bound : ∀ e ∈ D.graph.edgeFinset,
      (∏ B ∈ P.parts.filter (fun B ↦ e ∈ D.blockEdges B), f B e) ≤
        (if e = e₀ then (c / (Fintype.card (Vertex n) : ℝ)) else 1) *
          ((c / (Fintype.card (Vertex n) : ℝ)) *
            sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e) := by
    intro e he
    let I := P.parts.filter (fun B ↦ e ∈ D.blockEdges B)
    have hI_ne : I.Nonempty := by
      have hm1 : 1 ≤ D.mult e := (D.one_le_mult_iff_mem_edgeFinset e).mpr he
      rw [← D.sum_walkMult_eq_mult e] at hm1
      obtain ⟨j, _, hj_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin k)), 0 < D.walkMult j e := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin k, D.walkMult j e = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have h := hall j (Finset.mem_univ j); omega
        omega
      have hje : e ∈ D.walkEdges j := (D.one_le_walkMult_iff_mem j e).mp hj_pos
      exact ⟨P.part j, Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ j),
        Finset.mem_biUnion.mpr ⟨j, P.mem_part (Finset.mem_univ j), hje⟩⟩⟩
    have hsum_I : ∑ B ∈ I, D.blockMult B e = D.mult e := by
      rw [← D.sum_blockMult_eq_mult P e, ← Finset.sum_filter_add_sum_filter_not P.parts
        (fun B ↦ e ∈ D.blockEdges B)]
      have h0 : ∑ B ∈ P.parts.filter (fun B ↦ e ∉ D.blockEdges B), D.blockMult B e = 0 :=
        Finset.sum_eq_zero fun B hB ↦ D.blockMult_eq_zero_of_notMem (Finset.mem_filter.mp hB).2
      rw [h0, add_zero]
    induction e using Sym2.ind with | _ u v =>
    dsimp only [f]; simp_rw [sym2EdgeKernel_mk]
    have hsplit := prod_edge_split_le n hα hc0 ψ hI_ne (fun B ↦ D.blockMult B s(u, v))
      (|(s u : ℝ) - (s v : ℝ)| / R)
    rw [hsum_I] at hsplit
    rw [← mul_assoc]
    refine hsplit.trans (mul_le_mul_of_nonneg_right ?_
      (edgeKernel_nonneg hα ψ (D.mult s(u, v)) _))
    by_cases he0 : (s(u, v) : Sym2 (Fin D.V)) = e₀
    · rw [ite_eq_left he0, ← pow_two]
      exact pow_le_pow_of_le_one hp0 hp1 (by simpa [I, he0] using he₀_card)
    · rw [ite_eq_right he0, one_mul]
      exact (pow_le_pow_of_le_one hp0 hp1 hI_ne.card_pos).trans_eq (pow_one _)
  calc (∏ e ∈ D.graph.edgeFinset,
        ∏ B ∈ P.parts.filter (fun B ↦ e ∈ D.blockEdges B), f B e)
      ≤ ∏ e ∈ D.graph.edgeFinset,
          (if e = e₀ then (c / (Fintype.card (Vertex n) : ℝ)) else 1) *
            ((c / (Fintype.card (Vertex n) : ℝ)) *
              sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e) := by
        gcongr with e he
        · intro e _
          refine Finset.prod_nonneg fun B _ ↦ ?_
          induction e using Sym2.ind with | _ u v =>
          exact mul_nonneg hp0 (edgeKernel_nonneg hα ψ _ _)
        · exact hedge_bound e he
    _ = (c / (Fintype.card (Vertex n) : ℝ)) *
          ∏ e ∈ D.graph.edgeFinset, (c / (Fintype.card (Vertex n) : ℝ)) *
            sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
        rw [Finset.prod_mul_distrib]; congr 1
        rw [← Finset.mul_prod_erase D.graph.edgeFinset _ he₀G, ite_eq_left rfl,
          Finset.prod_eq_one (fun _ he ↦ ite_eq_right (Finset.ne_of_mem_erase he)), mul_one]

/-- **Leading connected-diagram cumulant approximation `(3.19)` (Lemmas 3.1 & 3.3)**:
for `1 ≤ k`, `0 ≤ α`, `0 ≤ c ≤ N`, and even `ψ`, the difference between
`cumulant (openWalkCount n q α R ψ) k` and the sum of `walkDiagramWeight` over e-connected
diagrams is bounded by `C_k * (c / N)` times that sum, with `C_k ≥ 0` depending only on `k`. -/
theorem abs_cumulant_openWalkCount_sub_sum_connected_le {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    ∃ C_k ≥ (0 : ℝ), ∀ (n : ℕ) {c R α : ℝ} {ψ : ℝ → ℝ},
      0 ≤ α → 0 ≤ c → c ≤ (Fintype.card (Vertex n) : ℝ) → Function.Even ψ →
      |cumulant (openWalkCount n q α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) -
        ∑ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsEConnected),
          walkDiagramWeight n c R α ψ D| ≤
        C_k * (c / (Fintype.card (Vertex n) : ℝ)) *
          ∑ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsEConnected),
            walkDiagramWeight n c R α ψ D := by
  classical
  let C_k : ℝ := ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).erase ⊤,
    ((P.parts.card - 1).factorial : ℝ)
  refine ⟨C_k, Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, fun n {c R α ψ} hα hc0 hcN hψ ↦ ?_⟩
  rw [cumulant_openWalkCount_eq_sum_diagrams hk q n α c R ψ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : WalkDiagram k q ↦ D.IsEConnected)]
  have hdisc : (∑ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ ¬D.IsEConnected),
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          walkPartWeight n c R α ψ D P) = 0 :=
    Finset.sum_eq_zero fun D hD ↦
      sum_walkPartWeight_eq_zero_of_not_isEConnected hk c R α ψ (Finset.mem_filter.mp hD).2
  rw [hdisc, add_zero]
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have htop_split : ∀ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsEConnected),
      (∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          walkPartWeight n c R α ψ D P) =
      walkDiagramWeight n c R α ψ D +
        ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).erase ⊤,
          (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
            walkPartWeight n c R α ψ D P := fun D _ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Finpartition Finset.univ))]
    congr 1
    rw [finpartition_parts_top_of_ne_empty huniv_ne, Finset.card_singleton, Nat.sub_self, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, walkPartWeight_top hk hc0 hcN R α hψ D]
  rw [Finset.sum_congr rfl htop_split, Finset.sum_add_distrib, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D hD ↦ ?_
  have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
  have hP_ge2 : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).erase ⊤,
      2 ≤ P.parts.card := fun P hP ↦ by
    have hne_top : P ≠ ⊤ := Finset.ne_of_mem_erase hP
    have hpos : 1 ≤ P.parts.card := Finset.card_pos.mpr (P.parts_nonempty huniv_ne)
    by_contra hlt2
    obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp (by omega : P.parts.card = 1)
    have hsup := P.sup_parts; rw [hB_eq, Finset.sup_singleton, id_eq] at hsup
    apply hne_top; ext C; rw [hB_eq, hsup, finpartition_parts_top_of_ne_empty huniv_ne]
  calc |∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).erase ⊤,
          (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
            walkPartWeight n c R α ψ D P|
      ≤ ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).erase ⊤,
          ((P.parts.card - 1).factorial : ℝ) *
            ((c / (Fintype.card (Vertex n) : ℝ)) * walkDiagramWeight n c R α ψ D) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P hP ↦ ?_)
        obtain ⟨hP_nn, hP_le⟩ := abs_walkPartWeight_le hα hc0 hcN hψ hDc (hP_ge2 P hP)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hP_nn]
        exact mul_le_mul_of_nonneg_left hP_le (Nat.cast_nonneg _)
    _ = C_k * (c / (Fintype.card (Vertex n) : ℝ)) * walkDiagramWeight n c R α ψ D := by
        rw [← Finset.sum_mul]; ring

end DiagramWeights

end Papers.arxiv_2407_11667


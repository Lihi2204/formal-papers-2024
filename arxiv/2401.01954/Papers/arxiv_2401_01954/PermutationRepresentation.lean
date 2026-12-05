module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityRecomposition
public import Papers.arxiv_2401_01954.WordRepresentability
public import PaperLib.Order.Dimension.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find

/-!
# Permutation-Representation Number and the Poset-Realizer Bridge

This module formalizes permutation representations, the permutation-representation number
$\mathcal{R}^p(G)$, Lemma 1, and Remark 4 of
Subsection 4.2 of Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with respect to
Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.IsPermutationWord`,
  `Papers.arxiv_2401_01954.alternates_flatten_perms_iff`: permutation words and the
  unidirectional alternation characterization.
- `Papers.arxiv_2401_01954.IsPermutationallyRepresentable`, `Papers.arxiv_2401_01954.prn`:
  $k$-permutational representability and the permutation-representation number $\mathcal{R}^p(G)$.
- `Papers.arxiv_2401_01954.IsSource.isMin_toPartialOrder`,
  `Papers.arxiv_2401_01954.IsSink.isMax_toPartialOrder`: Lemma 1.
- `Papers.arxiv_2401_01954.IsPermutationallyRepresentable.of_isRealizer`,
  `Papers.arxiv_2401_01954.IsPermutationallyRepresentable.exists_partialOrder_realizer`,
  `Papers.arxiv_2401_01954.IsPermutationallyRepresentable.isComparabilityGraph`,
  `Papers.arxiv_2401_01954.prn_le_max_one_posetDim`: Remark 4 and the
  poset-dimension / comparability-graph bridge.

## Source correspondence

- Subsection 4.2 (`paper.tex`, lines 292–310): Lemma 1 and Remark 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PermutationWords

variable {V : Type*} {W : Type*}

/-- A list $p$ over a vertex type $V$ is a **permutation word** on $V$ if it contains every
vertex of $V$ without duplicates (`paper.tex`, line 83). -/
def IsPermutationWord (V : Type*) (p : List V) : Prop :=
  p.Nodup ∧ ∀ v : V, v ∈ p

lemma IsPermutationWord.count_eq_one [DecidableEq V] {p : List V}
    (hp : IsPermutationWord V p) (v : V) : p.count v = 1 :=
  List.count_eq_one_of_mem hp.1 (hp.2 v)

lemma IsPermutationWord.subword_pair_eq {p : List V} (hp : IsPermutationWord V p)
    {x y : V} (hxy : x ≠ y) :
    subword p {x, y} = [x, y] ∨ subword p {x, y} = [y, x] := by
  classical
  have hnodup : (subword p {x, y}).Nodup := hp.1.sublist (subword_sublist p {x, y})
  have hx : x ∈ subword p {x, y} := mem_subword_iff.mpr ⟨hp.2 x, by simp⟩
  have hy : y ∈ subword p {x, y} := mem_subword_iff.mpr ⟨hp.2 y, by simp⟩
  have hsub : ∀ z ∈ subword p {x, y}, z = x ∨ z = y := by
    intro z hz
    simpa using (mem_subword_iff.mp hz).2
  cases h : subword p {x, y} with
  | nil => simp [h] at hx
  | cons a l =>
    rw [h] at hnodup hx hy hsub
    cases l with
    | nil =>
      rcases hsub a (by simp) with rfl | rfl
      · simp [hxy.symm] at hy
      · simp [hxy] at hx
    | cons b l' =>
      cases l' with
      | nil =>
        rcases hsub a (by simp) with rfl | rfl <;> rcases hsub b (by simp) with rfl | rfl
        · simp at hnodup
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hnodup
      | cons c l'' =>
        exfalso
        rcases hsub a (by simp) with rfl | rfl <;>
          rcases hsub b (by simp) with rfl | rfl <;>
          rcases hsub c (by simp) with rfl | rfl <;>
          simp at hnodup

lemma IsPermutationWord.append_sum {V' : Type*} {p : List V} {p' : List V'}
    (hp : IsPermutationWord V p) (hp' : IsPermutationWord V' p') :
    IsPermutationWord (V ⊕ V') (p.map Sum.inl ++ p'.map Sum.inr) := by
  refine ⟨List.nodup_append.mpr ⟨hp.1.map Sum.inl_injective, hp'.1.map Sum.inr_injective, ?_⟩, ?_⟩
  · intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact Sum.inl_ne_inr heq
  · intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (hp.2 a))
    | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (hp'.2 b))

lemma IsPermutationWord.filter_append (P : V → Bool) {p : List V}
    (hp : IsPermutationWord V p) :
    IsPermutationWord V (p.filter P ++ p.filter (fun x ↦ !P x)) := by
  refine ⟨List.nodup_append.mpr ⟨hp.1.filter P, hp.1.filter _, ?_⟩, fun v ↦ ?_⟩
  · intro x hx y hy heq
    subst heq
    have h1 : P x = true := (List.mem_filter.mp hx).2
    have h2 : (!P x) = true := (List.mem_filter.mp hy).2
    simp [h1] at h2
  · by_cases hP : P v = true
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hp.2 v, hP⟩)
    · have hP' : (!P v) = true := by simp [hP]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp.2 v, hP'⟩)

lemma IsPermutationWord.filterMap_of_partialInv (f : V → W)
    (_hf : Function.Injective f) (g : W → Option V) (hfg : ∀ v w, g w = some v ↔ f v = w)
    {p : List W} (hp : IsPermutationWord W p) :
    IsPermutationWord V (p.filterMap g) := by
  refine ⟨hp.1.filterMap fun w₁ w₂ v hv₁ hv₂ ↦ ?_, fun v ↦ ?_⟩
  · rw [← (hfg v w₁).mp hv₁, ← (hfg v w₂).mp hv₂]
  · exact List.mem_filterMap.mpr ⟨f v, hp.2 (f v), (hfg v (f v)).mpr rfl⟩

lemma subword_flatten_eq_altPairList_of_forall {x y : V} (hxy : x ≠ y) :
    ∀ {ls : List (List V)}, (∀ p ∈ ls, subword p {x, y} = [x, y]) →
      subword ls.flatten {x, y} = altPairList x y ls.length
  | [], _ => by simp [subword_nil, altPairList_zero]
  | p :: ps, hall => by
    rw [List.flatten_cons, subword_append, hall p (by simp), List.length_cons, altPairList_succ,
      subword_flatten_eq_altPairList_of_forall hxy (fun q hq ↦ hall q (by simp [hq]))]
    simp

/-- Two distinct letters alternate in the concatenation of a nonempty list of permutation words if
and only if all permutation words place them in the same relative order (`[x, y]` or `[y, x]`). -/
theorem alternates_flatten_perms_iff {x y : V} (hxy : x ≠ y) :
    ∀ {ls : List (List V)}, ls ≠ [] → (∀ p ∈ ls, IsPermutationWord V p) →
      (Alternates ls.flatten x y ↔
        (∀ p ∈ ls, subword p {x, y} = [x, y]) ∨ (∀ p ∈ ls, subword p {x, y} = [y, x]))
  | [], hne, _ => absurd rfl hne
  | [p], _, hp => by
    have hp0 := hp p (by simp)
    refine ⟨fun _ ↦ (hp0.subword_pair_eq hxy).imp (fun h q hq ↦ ?_) (fun h q hq ↦ ?_), fun _ ↦ ?_⟩
    · simp only [List.mem_singleton] at hq; exact hq ▸ h
    · simp only [List.mem_singleton] at hq; exact hq ▸ h
    · rcases hp0.subword_pair_eq hxy with h1 | h2
      · exact alternates_of_subword_eq_altPairList hxy (le_refl 1) (by simpa using h1)
      · rw [Set.pair_comm] at h2
        exact (alternates_of_subword_eq_altPairList hxy.symm (le_refl 1) (by simpa using h2)).symm
  | p₁ :: p₂ :: ps, _, hp => by
    have hp₁ := hp p₁ (by simp)
    have hrest : ∀ q ∈ p₂ :: ps, IsPermutationWord V q := fun q hq ↦ hp q (by simp [hq])
    have ih := alternates_flatten_perms_iff hxy (List.cons_ne_nil p₂ ps) hrest
    refine ⟨fun halt ↦ ?_, fun hor ↦ ?_⟩
    · have halt_rest : Alternates (p₂ :: ps).flatten x y := by
        refine ⟨hxy, ?_, ?_, ?_⟩
        · exact List.mem_flatten.mpr ⟨p₂, by simp, (hp p₂ (by simp)).2 x⟩
        · exact List.mem_flatten.mpr ⟨p₂, by simp, (hp p₂ (by simp)).2 y⟩
        · have hch := halt.isChain
          rw [List.flatten_cons, subword_append] at hch
          exact hch.right_of_append
      rcases ih.mp halt_rest with hall_xy | hall_yx
      · left
        have hsub_rest : subword (p₂ :: ps).flatten {x, y} =
            x :: y :: altPairList x y ps.length := by
          have := subword_flatten_eq_altPairList_of_forall hxy hall_xy
          simpa [List.length_cons, altPairList_succ] using this
        rcases hp₁.subword_pair_eq hxy with h1 | h2
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact h1
          · exact hall_xy q hq'
        · exfalso
          have hch := halt.isChain
          rw [List.flatten_cons, subword_append, h2, hsub_rest] at hch
          simp [List.isChain_cons_cons] at hch
      · right
        have hsub_rest : subword (p₂ :: ps).flatten {x, y} =
            y :: x :: altPairList y x ps.length := by
          have := subword_flatten_eq_altPairList_of_forall hxy.symm
            (fun q hq ↦ by rw [Set.pair_comm]; exact hall_yx q hq)
          simpa [Set.pair_comm, List.length_cons, altPairList_succ] using this
        rcases hp₁.subword_pair_eq hxy with h1 | h2
        · exfalso
          have hch := halt.isChain
          rw [List.flatten_cons, subword_append, h1, hsub_rest] at hch
          simp [List.isChain_cons_cons] at hch
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact h2
          · exact hall_yx q hq'
    · rcases hor with hall_xy | hall_yx
      · exact alternates_of_subword_eq_altPairList hxy (by simp)
          (subword_flatten_eq_altPairList_of_forall hxy hall_xy)
      · have hsub := subword_flatten_eq_altPairList_of_forall hxy.symm
          (fun q hq ↦ by rw [Set.pair_comm]; exact hall_yx q hq)
        exact (alternates_of_subword_eq_altPairList hxy.symm (Nat.succ_pos _) hsub).symm

/-- A graph $G$ is **$k$-permutationally representable** if it is represented by the
concatenation of $k$ permutation words on $V(G)$ (`paper.tex`, line 87). -/
def IsPermutationallyRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ ps : Fin k → List V, (∀ i, IsPermutationWord V (ps i)) ∧
    IsWordRepresentedBy G (List.ofFn ps).flatten

theorem IsPermutationallyRepresentable.pos [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : IsPermutationallyRepresentable G k) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨ps, _, hrep⟩ := h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcnt := hrep.1 v
  simp at hcnt

private lemma ofFn_ne_nil {α : Type*} {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    List.ofFn f ≠ [] := by
  cases k with
  | zero => omega
  | succ m => rw [List.ofFn_succ]; simp

theorem IsPermutationallyRepresentable.isKWordRepresentable {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : IsPermutationallyRepresentable G k) : IsKWordRepresentable G k := by
  classical
  obtain ⟨ps, hperm, hrep⟩ := h
  refine ⟨hk, (List.ofFn ps).flatten, fun v ↦ ?_, hrep⟩
  let rec haux : ∀ (m : ℕ) (f : Fin m → List V),
      (∀ i, (f i).count v = 1) → (List.ofFn f).flatten.count v = m
    | 0, _, _ => by simp
    | m + 1, f, hf => by
      rw [List.ofFn_succ, List.flatten_cons, List.count_append, hf 0,
        haux m (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
      omega
  exact haux k ps (fun i ↦ (hperm i).count_eq_one v)

theorem IsPermutationallyRepresentable.isWordRepresentable {G : SimpleGraph V} {k : ℕ}
    (h : IsPermutationallyRepresentable G k) : IsWordRepresentable G :=
  let ⟨_, _, hrep⟩ := h; ⟨_, hrep⟩

theorem IsPermutationallyRepresentable.of_le {G : SimpleGraph V} {k k' : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ k') (h : IsPermutationallyRepresentable G k) :
    IsPermutationallyRepresentable G k' := by
  obtain ⟨ps, hperm, hrep⟩ := h
  let idx : Fin k' → Fin k := fun i ↦ if hi : i.1 < k then ⟨i.1, hi⟩ else ⟨k - 1, by omega⟩
  have hk' : 1 ≤ k' := by omega
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil hk ps
  have hne' : List.ofFn (fun i : Fin k' ↦ ps (idx i)) ≠ [] := ofFn_ne_nil hk' _
  refine ⟨fun i ↦ ps (idx i), fun i ↦ hperm (idx i), ⟨fun v ↦ ?_, fun {x y} hxy ↦ ?_⟩⟩
  · exact List.mem_flatten.mpr ⟨ps (idx ⟨0, by omega⟩),
      List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩
  · rw [hrep.2 x y hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i),
      alternates_flatten_perms_iff hxy hne' (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm (idx i))]
    refine ⟨fun hor ↦ hor.imp (fun hall p hp ↦ ?_) (fun hall p hp ↦ ?_),
      fun hor ↦ hor.imp (fun hall p hp ↦ ?_) (fun hall p hp ↦ ?_)⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hall (ps (idx i)) (List.mem_ofFn.mpr ⟨idx i, rfl⟩)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hall (ps (idx i)) (List.mem_ofFn.mpr ⟨idx i, rfl⟩)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hi : idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = i := by simp [idx, i.2]
      exact hi ▸ hall (ps (idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩))
        (List.mem_ofFn.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩, rfl⟩)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hi : idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = i := by simp [idx, i.2]
      exact hi ▸ hall (ps (idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩))
        (List.mem_ofFn.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩, rfl⟩)

theorem IsPermutationallyRepresentable.of_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {k : ℕ} (hG : IsPermutationallyRepresentable G k) :
    IsPermutationallyRepresentable H k := by
  classical
  obtain ⟨ps, hperm, hrep⟩ := hG
  let g : W → Option V := fun w ↦ if h : ∃ v, f v = w then some h.choose else none
  have hfg : ∀ v w, g w = some v ↔ f v = w := by
    intro v w
    dsimp [g]
    split_ifs with h
    · exact ⟨fun hs ↦ (Option.some.inj hs) ▸ h.choose_spec,
        fun heq ↦ congrArg some (f.injective (h.choose_spec.trans heq.symm))⟩
    · exact ⟨fun hs ↦ by simp at hs, fun heq ↦ absurd ⟨v, heq⟩ h⟩
  have hmap : ∀ (s : List W), (s.filterMap g).map f = subword s (Set.range f) := by
    intro s
    induction s with
    | nil => simp [subword_nil]
    | cons w ws ih =>
      by_cases hw : w ∈ Set.range f
      · obtain ⟨v, hv⟩ := hw
        have hgw : g w = some v := (hfg v w).mpr hv
        rw [List.filterMap_cons_some hgw, List.map_cons, hv,
          subword_cons_of_mem _ (hv ▸ Set.mem_range_self v), ih]
      · have hgw : g w = none := by
          cases hgw' : g w with
          | none => rfl
          | some v => exact absurd ⟨v, (hfg v w).mp hgw'⟩ hw
        rw [List.filterMap_cons_none hgw, subword_cons_of_notMem _ hw, ih]
  have hflat_map : ((List.ofFn (fun i ↦ (ps i).filterMap g)).flatten).map f =
      subword (List.ofFn ps).flatten (Set.range f) := by
    let rec haux : ∀ (m : ℕ) (q : Fin m → List W),
        ((List.ofFn (fun i ↦ (q i).filterMap g)).flatten).map f =
          subword (List.ofFn q).flatten (Set.range f)
      | 0, _ => by simp [subword_nil]
      | m + 1, q => by
        rw [List.ofFn_succ, List.flatten_cons, List.map_append, hmap,
          List.ofFn_succ, List.flatten_cons, subword_append,
          haux m (fun i ↦ q i.succ)]
    exact haux k ps
  refine ⟨fun i ↦ (ps i).filterMap g,
    fun i ↦ (hperm i).filterMap_of_partialInv f f.injective g hfg, ⟨fun v ↦ ?_, fun {x y} hxy ↦ ?_⟩⟩
  · have : Nonempty V := ⟨v⟩
    have : Nonempty W := ⟨f v⟩
    have hk : 1 ≤ k := IsPermutationallyRepresentable.pos ⟨ps, hperm, hrep⟩
    exact List.mem_flatten.mpr ⟨(ps ⟨0, by omega⟩).filterMap g,
      List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩,
      ((hperm ⟨0, by omega⟩).filterMap_of_partialInv f f.injective g hfg).2 v⟩
  · rw [← alternates_map_iff (f := f) f.injective, hflat_map]
    have hsub_eq : subword (subword (List.ofFn ps).flatten (Set.range f)) {f x, f y} =
        subword (List.ofFn ps).flatten {f x, f y} := by
      rw [subword_subword]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      rintro (rfl | rfl)
      · exact Set.mem_range_self x
      · exact Set.mem_range_self y
    rw [alternates_iff_of_subword_eq hsub_eq, ← hrep.2 (f x) (f y) (f.injective.ne hxy),
      f.map_rel_iff]

theorem IsPermutationallyRepresentable.congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    IsPermutationallyRepresentable G k ↔ IsPermutationallyRepresentable H k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

theorem IsPermutationallyRepresentable.of_top [Finite V] {G : SimpleGraph V} (hG : G = ⊤) :
    IsPermutationallyRepresentable G 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun _ ↦ Finset.univ.toList,
    fun _ ↦ ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)⟩,
    ⟨fun v ↦ by simp, fun {x y} hxy ↦ ?_⟩⟩
  rw [hG, top_adj]
  simp only [hxy, ne_eq, not_false_eq_true, true_iff, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hp : IsPermutationWord V Finset.univ.toList :=
    ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)⟩
  rcases hp.subword_pair_eq hxy with h1 | h2
  · exact alternates_of_subword_eq_altPairList hxy (le_refl 1) (by simpa using h1)
  · exact (alternates_of_subword_eq_altPairList hxy.symm (le_refl 1)
      (by simpa [Set.pair_comm] using h2)).symm

/-- The **permutation-representation number** (*prn*) $\mathcal{R}^p(G)$ of a simple graph
$G$: the smallest nonnegative integer $k$ such that $G$ is $k$-permutationally representable
(or $0$ if $G$ is not permutationally representable) (`paper.tex`, line 87). -/
noncomputable def prn (G : SimpleGraph V) : ℕ := by
  classical exact if h : ∃ k, IsPermutationallyRepresentable G k then Nat.find h else 0

theorem prn_eq_zero_of_not_exists {G : SimpleGraph V}
    (h : ¬ ∃ k, IsPermutationallyRepresentable G k) : prn G = 0 := by
  classical
  unfold prn
  simp [h]

theorem prn_pos [Nonempty V] {G : SimpleGraph V}
    (h : ∃ k, IsPermutationallyRepresentable G k) : 1 ≤ prn G := by
  classical
  have heq : prn G = Nat.find h := by unfold prn; split_ifs; rfl
  rw [heq]
  exact (Nat.find_spec h).pos

theorem isPermutationallyRepresentable_prn {G : SimpleGraph V}
    (h : ∃ k, IsPermutationallyRepresentable G k) : IsPermutationallyRepresentable G (prn G) := by
  classical
  have heq : prn G = Nat.find h := by unfold prn; split_ifs; rfl
  rw [heq]
  exact Nat.find_spec h

theorem IsPermutationallyRepresentable.prn_le {G : SimpleGraph V} {k : ℕ}
    (h : IsPermutationallyRepresentable G k) : prn G ≤ k := by
  classical
  have hex : ∃ m, IsPermutationallyRepresentable G m := ⟨k, h⟩
  have heq : prn G = Nat.find hex := by unfold prn; split_ifs; rfl
  rw [heq]
  exact Nat.find_min' hex h

theorem prn_le_iff [Nonempty V] {G : SimpleGraph V}
    (h : ∃ k, IsPermutationallyRepresentable G k) {k : ℕ} :
    prn G ≤ k ↔ IsPermutationallyRepresentable G k :=
  ⟨fun hle ↦ (isPermutationallyRepresentable_prn h).of_le (prn_pos h) hle,
    fun hk ↦ hk.prn_le⟩

theorem prn_le_of_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) (hG : ∃ k, IsPermutationallyRepresentable G k) :
    prn H ≤ prn G :=
  ((isPermutationallyRepresentable_prn hG).of_embedding f).prn_le

theorem prn_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : prn G = prn H := by
  by_cases hG : ∃ k, IsPermutationallyRepresentable G k
  · have hH : ∃ k, IsPermutationallyRepresentable H k :=
      let ⟨k, hk⟩ := hG; ⟨k, (IsPermutationallyRepresentable.congr e).mp hk⟩
    exact le_antisymm (prn_le_of_embedding e.toEmbedding hH)
      (prn_le_of_embedding e.symm.toEmbedding hG)
  · have hH : ¬ ∃ k, IsPermutationallyRepresentable H k := fun ⟨k, hk⟩ ↦
      hG ⟨k, (IsPermutationallyRepresentable.congr e).mpr hk⟩
    classical
    unfold prn
    simp [hG, hH]

theorem prn_top [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G = ⊤) : prn G = 1 :=
  le_antisymm (IsPermutationallyRepresentable.of_top hG).prn_le
    (prn_pos ⟨1, IsPermutationallyRepresentable.of_top hG⟩)

end PermutationWords

section PosetRealizerBridge

variable {V : Type*}

/-- **Lemma 1 (`\label{lemma_3}`, source part)**: if $m$ is a source with respect to a transitive
orientation $T$ of a comparability graph $G$, then $m$ is a minimal element of the induced poset
$P_G$. -/
theorem IsSource.isMin_toPartialOrder {G : SimpleGraph V} {ρ : G.TransitiveOrientation} {m : V}
    (hsrc : IsSource ρ m) :
    @IsMin V ρ.toPartialOrder.toLE m := by
  let _ : PartialOrder V := ρ.toPartialOrder
  intro a ha
  change a = m ∨ ρ.toDigraph.Adj a m at ha
  rcases ha with rfl | hadj
  · exact le_rfl
  · exact absurd hadj (hsrc a)

/-- **Lemma 1 (`\label{lemma_3}`, sink part)**: if $m$ is a sink with respect to a transitive
orientation $T$ of a comparability graph $G$, then $m$ is a maximal element of the induced poset
$P_G$. -/
theorem IsSink.isMax_toPartialOrder {G : SimpleGraph V} {ρ : G.TransitiveOrientation} {m : V}
    (hsink : IsSink ρ m) :
    @IsMax V ρ.toPartialOrder.toLE m := by
  let _ : PartialOrder V := ρ.toPartialOrder
  intro a ha
  change m = a ∨ ρ.toDigraph.Adj m a at ha
  rcases ha with rfl | hadj
  · exact le_rfl
  · exact absurd hadj (hsink a)

private noncomputable def permOfLinearOrder [Finite V] (r : V → V → Prop)
    (hr : IsLinearOrder V r) : List V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
  have : Std.Antisymm r := ⟨hr.antisymm⟩
  have : Std.Total r := ⟨hr.total⟩
  exact Finset.univ.sort r

private lemma permOfLinearOrder_isPerm [Finite V] (r : V → V → Prop) (hr : IsLinearOrder V r) :
    IsPermutationWord V (permOfLinearOrder r hr) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
  have : Std.Antisymm r := ⟨hr.antisymm⟩
  have : Std.Total r := ⟨hr.total⟩
  unfold permOfLinearOrder
  exact ⟨Finset.univ.sort_nodup r, fun v ↦ (Finset.mem_sort r).mpr (Finset.mem_univ v)⟩

private lemma subword_permOfLinearOrder_eq [Finite V] (r : V → V → Prop) (hr : IsLinearOrder V r)
    {x y : V} (hxy : x ≠ y) (hrxy : r x y) :
    subword (permOfLinearOrder r hr) {x, y} = [x, y] := by
  rcases (permOfLinearOrder_isPerm r hr).subword_pair_eq hxy with h1 | h2
  · exact h1
  · exfalso
    have hpw : (subword (permOfLinearOrder r hr) {x, y}).Pairwise r := by
      classical
      let : Fintype V := Fintype.ofFinite V
      have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
      have : Std.Antisymm r := ⟨hr.antisymm⟩
      have : Std.Total r := ⟨hr.total⟩
      unfold permOfLinearOrder
      exact (Finset.univ.pairwise_sort r).sublist (subword_sublist _ _)
    rw [h2, List.pairwise_cons] at hpw
    have hryx : r y x := hpw.1 x (by simp)
    exact hxy (hr.antisymm x y hrxy hryx)

/-- **Remark 4**: if $\{L_1, \dots, L_k\}$ ($k \ge 1$) is a realizer of
the poset induced by a transitive orientation of a comparability graph $C$, then the concatenation
$p_1 \cdots p_k$ of the corresponding linear-extension permutations represents $C$. -/
theorem IsPermutationallyRepresentable.of_isRealizer [Finite V] {C : SimpleGraph V}
    (inst : PartialOrder V) (hcomp : @Order.comparabilityGraph V inst = C)
    {k : ℕ} (hk : 1 ≤ k) {L : Fin k → V → V → Prop}
    (hL : @Order.IsRealizer V inst.toLE (Fin k) L) :
    IsPermutationallyRepresentable C k := by
  let ps : Fin k → List V := fun i ↦ permOfLinearOrder (L i) (hL.isLinearOrder i)
  have hperm : ∀ i, IsPermutationWord V (ps i) := fun i ↦
    permOfLinearOrder_isPerm (L i) (hL.isLinearOrder i)
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil hk ps
  refine ⟨ps, hperm, ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun {x y} hxy ↦ ?_⟩⟩
  rw [alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  rw [← hcomp, Order.comparabilityGraph_adj]
  let _ : PartialOrder V := inst
  refine ⟨fun hor ↦ hor.imp (fun hlt ↦ fun p hp ↦ ?_) (fun hgt ↦ fun p hp ↦ ?_), fun hor ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy (hL.le_of_le i (le_of_lt hlt))
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rw [Set.pair_comm]
    exact subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy.symm
      (hL.le_of_le i (le_of_lt hgt))
  · rcases hor with hall_xy | hall_yx
    · left
      refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hxy
      have hsub := hall_xy (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rcases (hL.isLinearOrder i).total x y with h1 | h2
      · exact h1
      · exfalso
        have hsub' := subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy.symm h2
        rw [Set.pair_comm, hsub] at hsub'
        injection hsub' with hyx
        exact hxy hyx
    · right
      refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hxy.symm
      have hsub := hall_yx (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rcases (hL.isLinearOrder i).total y x with h1 | h2
      · exact h1
      · exfalso
        have hsub' := subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy h2
        rw [hsub] at hsub'
        injection hsub' with hxy'
        exact hxy hxy'.symm

/-- Converse of Remark 4 (`\cite[Lemma 4]{MR2914710}`): any permutation representation of size
$k \ge 1$ of a finite graph $C$ arises from a $k$-element realizer of a partial order whose
comparability graph is $C$. -/
theorem IsPermutationallyRepresentable.exists_partialOrder_realizer
    {C : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : IsPermutationallyRepresentable C k) :
    ∃ (inst : PartialOrder V) (L : Fin k → V → V → Prop),
      @Order.comparabilityGraph V inst = C ∧ @Order.IsRealizer V inst.toLE (Fin k) L := by
  classical
  obtain ⟨ps, hperm, hrep⟩ := h
  let L : Fin k → V → V → Prop := fun i x y ↦ (ps i).idxOf x ≤ (ps i).idxOf y
  have hlin : ∀ i, IsLinearOrder V (L i) := fun i ↦
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun x y hxy hyx ↦ by
        have heq : (ps i).idxOf x = (ps i).idxOf y := le_antisymm hxy hyx
        exact (List.idxOf_inj ((hperm i).2 x)).mp heq
      total := fun _ _ ↦ le_total _ _ }
  let inst : PartialOrder V :=
    { le := fun x y ↦ ∀ i, L i x y
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h1 h2 i ↦ le_trans (h1 i) (h2 i)
      le_antisymm := fun x y h1 h2 ↦ (hlin ⟨0, by omega⟩).antisymm x y (h1 _) (h2 _) }
  have hlt_sub : ∀ (i : Fin k) {x y : V}, x ≠ y → (L i x y ↔ subword (ps i) {x, y} = [x, y]) := by
    intro i x y hxy
    have hidx_ne : (ps i).idxOf x ≠ (ps i).idxOf y := fun h ↦
      hxy ((List.idxOf_inj ((hperm i).2 x)).mp h)
    have hidx_iff : (ps i).idxOf x < (ps i).idxOf y ↔ subword (ps i) {x, y} = [x, y] := by
      let rec haux : ∀ (s : List V), s.Nodup → x ∈ s → y ∈ s → x ≠ y →
          (s.idxOf x < s.idxOf y ↔ subword s {x, y} = [x, y])
        | [], _, hx, _, _ => by simp at hx
        | a :: as, hnodup, hx, hy, hxy' => by
          rw [List.nodup_cons] at hnodup
          by_cases hxa : a = x
          · subst hxa
            have hya : a ≠ y := hxy'
            have hy_mem : y ∈ as := (List.mem_cons.mp hy).resolve_left hya.symm
            rw [List.idxOf_cons_self, subword_cons_of_mem _ (by simp)]
            simp only [List.idxOf_cons, beq_iff_eq, hya, ↓reduceIte]
            have hsub_y : subword as {a, y} = [y] := by
              have hsub_as : (subword as {a, y}).Nodup := hnodup.2.sublist (subword_sublist _ _)
              have hy_in : y ∈ subword as {a, y} := mem_subword_iff.mpr ⟨hy_mem, by simp⟩
              have ha_not : a ∉ subword as {a, y} := fun h ↦ hnodup.1 (mem_subword_iff.mp h).1
              cases hs : subword as {a, y} with
              | nil => simp [hs] at hy_in
              | cons u us =>
                rw [hs] at hsub_as hy_in ha_not
                have hu_eq : u = y := by
                  have hmem := (mem_subword_iff.mp (hs ▸ (List.mem_cons_self : u ∈ u :: us))).2
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
                  rcases hmem with rfl | h2
                  · exact absurd List.mem_cons_self ha_not
                  · exact h2
                subst hu_eq
                cases us with
                | nil => rfl
                | cons v vs =>
                  exfalso
                  have hv_mem : v ∈ u :: v :: vs := List.mem_cons_of_mem _ (by simp)
                  have hmem := (mem_subword_iff.mp (hs ▸ hv_mem)).2
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
                  rcases hmem with h1 | h2
                  · exact ha_not (h1 ▸ by simp)
                  · subst h2; simp at hsub_as
            simp [hsub_y]
          · by_cases hya : a = y
            · subst hya
              have hx_mem : x ∈ as := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
              rw [List.idxOf_cons_self, subword_cons_of_mem _ (by simp)]
              simp [hxa]
            · have hx_mem : x ∈ as := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
              have hy_mem : y ∈ as := (List.mem_cons.mp hy).resolve_left (Ne.symm hya)
              have ha_not : a ∉ ({x, y} : Set V) := by simp [hxa, hya]
              rw [subword_cons_of_notMem _ ha_not]
              simp only [List.idxOf_cons, beq_iff_eq, hxa, hya, ↓reduceIte,
                Nat.add_lt_add_iff_right]
              exact haux as hnodup.2 hx_mem hy_mem hxy'
      exact haux (ps i) (hperm i).1 ((hperm i).2 x) ((hperm i).2 y) hxy
    exact ⟨fun hle ↦ hidx_iff.mp (lt_of_le_of_ne hle hidx_ne),
      fun hsub ↦ le_of_lt (hidx_iff.mpr hsub)⟩
  refine ⟨inst, L, ?_, Order.IsRealizer.of_forall_isLinearOrder hlin (fun _ _ ↦ Iff.rfl)⟩
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil hk ps
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Order.comparabilityGraph_adj, hrep.2 x y hxy,
      alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
    let _ : PartialOrder V := inst
    have hlt_iff : ∀ a b : V, a ≠ b → (a < b ↔ ∀ i, subword (ps i) {a, b} = [a, b]) := by
      intro a b hab
      rw [lt_iff_le_not_ge]
      refine ⟨fun ⟨hle, _⟩ i ↦ (hlt_sub i hab).mp (hle i), fun hall ↦ ?_⟩
      refine ⟨fun i ↦ (hlt_sub i hab).mpr (hall i), fun hge ↦ ?_⟩
      exact hab (inst.le_antisymm a b (fun i ↦ (hlt_sub i hab).mpr (hall i)) hge)
    rw [hlt_iff x y hxy, hlt_iff y x (Ne.symm hxy)]
    simp only [Set.pair_comm y x]
    exact ⟨fun hor ↦ hor.imp (fun hall p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hall i)
      (fun hall p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hall i),
      fun hor ↦ hor.imp (fun hall i ↦ hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
        (fun hall i ↦ hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

theorem IsPermutationallyRepresentable.isComparabilityGraph {C : SimpleGraph V} {k : ℕ}
    (h : IsPermutationallyRepresentable C k) : C.IsComparabilityGraph := by
  by_cases hne : Nonempty V
  · obtain ⟨inst, _, hcomp, _⟩ := h.exists_partialOrder_realizer h.pos
    exact SimpleGraph.isComparabilityGraph_iff_exists_partialOrder.mpr ⟨inst, hcomp⟩
  · have hbot : C = ⊥ := by
      ext x y
      exact False.elim (hne ⟨x⟩)
    subst hbot
    exact ⟨default⟩

theorem prn_le_max_one_posetDim [Finite V] {C : SimpleGraph V} (ρ : C.TransitiveOrientation) :
    prn C ≤ max 1 (@Order.posetDim V ρ.toPartialOrder _) := by
  let _ : PartialOrder V := ρ.toPartialOrder
  have hex := Order.exists_isRealizer_posetDim (P := V)
  obtain ⟨L, hL⟩ := Order.exists_isRealizer_of_le (Or.inl (le_max_left 1 _)) hex (le_max_right 1 _)
  exact (IsPermutationallyRepresentable.of_isRealizer ρ.toPartialOrder
    ρ.comparabilityGraph_toPartialOrder (le_max_left 1 _) hL).prn_le

theorem IsComparabilityGraph.exists_isPermutationallyRepresentable [Finite V]
    {C : SimpleGraph V} (hC : C.IsComparabilityGraph) :
    ∃ k, IsPermutationallyRepresentable C k := by
  obtain ⟨ρ⟩ := hC
  let _ : PartialOrder V := ρ.toPartialOrder
  obtain ⟨L, hL⟩ := Order.exists_isRealizer_of_le (Or.inl (le_max_left 1 _))
    (Order.exists_isRealizer_posetDim (P := V)) (le_max_right 1 _)
  exact ⟨_, IsPermutationallyRepresentable.of_isRealizer
    ρ.toPartialOrder ρ.comparabilityGraph_toPartialOrder (le_max_left 1 _) hL⟩

end PosetRealizerBridge

end Papers.arxiv_2401_01954


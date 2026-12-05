module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Qiang Zhang, "A note on test
   elements for monomorphisms of free groups", arXiv:2408.13449 (v5),
   https://arxiv.org/abs/2408.13449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import PaperLib.GroupTheory.FreeGroup.WhiteheadGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.Tactic.Group
import TauCeti.Combinatorics.Graph.Serre.Basic
import TauCeti.Combinatorics.Graph.Stallings.Basic
import TauCeti.Combinatorics.Graph.Stallings.Construction
import TauCeti.Combinatorics.Graph.Stallings.Flower
import TauCeti.Combinatorics.Graph.Stallings.Fold.Basic
import TauCeti.Combinatorics.Graph.Stallings.Fold.Subgroup
import TauCeti.Combinatorics.Graph.Stallings.Fold.Termination
import TauCeti.Combinatorics.Graph.Stallings.Folded
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic

/-!
# Whitehead's Cut-Vertex Lemma via Stallings Folding

This module proves Whitehead's Cut-Vertex Lemma (`Lemma 2.5`, `\label{Whitehead}`) for simple
elements in finitely generated free groups of rank $r \ge 2$ using `TauCeti.StallingsGraph` folding
and the two-vertex local star cover argument.

## Main declarations

- `Papers.«arxiv-2408.13449».hasDisconnectingVertex_whiteheadGraph_of_isSimpleElement`:
  every simple element of a group equipped with a finite free basis of rank $r \ge 2$ has a
  disconnecting vertex in its cyclic Whitehead graph.

## Source correspondence

Corresponds to `Lemma 2.5` (`\label{Whitehead}`) in `26-10-3.tex` (`arXiv:2408.13449v5`).
-/

public section

namespace Papers.arxiv_2408_13449

section WhiteheadCutVertexProof

/-! ### Part 1: Omitted Generators in Simple Elements -/

private def omitsGen {g : ℕ} (x : FreeGroup (Fin g)) (i₀ : Fin g) : Prop :=
  ∀ s : Bool, (i₀, s) ∉ FreeGroup.reduceCyclically x.toWord

private lemma inv_conjugator_mul_reduceCyclically {α : Type*} [DecidableEq α] (x : FreeGroup α) :
    (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord))⁻¹ * x *
      FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord) =
      FreeGroup.mk (FreeGroup.reduceCyclically x.toWord) := by
  have hx : x = FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord) *
      FreeGroup.mk (FreeGroup.reduceCyclically x.toWord) *
      (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord))⁻¹ := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x),
      ← FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord]
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
  nth_rw 2 [hx]
  group

private lemma mk_mem_closure_ne_of_not_mem {g : ℕ} (i₀ : Fin g) {L : List (Fin g × Bool)}
    (hL : ∀ s : Bool, (i₀, s) ∉ L) :
    FreeGroup.mk L ∈ Subgroup.closure
      ((FreeGroup.of : Fin g → FreeGroup (Fin g)) '' {i : Fin g | i ≠ i₀}) := by
  classical
  induction L with
  | nil => rw [← FreeGroup.one_eq_mk]; exact Subgroup.one_mem _
  | cons p rest ih =>
    rw [show p :: rest = [p] ++ rest from rfl, ← FreeGroup.mul_mk]
    refine Subgroup.mul_mem _ ?_ (ih fun t ht ↦ hL t (List.mem_cons_of_mem p ht))
    have hp_ne : p.1 ≠ i₀ := fun h1 ↦ hL p.2 (by rw [← h1]; exact List.mem_cons_self)
    rcases p with ⟨i, b⟩
    rw [FreeGroup.mk_singleton_eq]
    split_ifs
    · exact Subgroup.subset_closure ⟨i, hp_ne, rfl⟩
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, hp_ne, rfl⟩)

private lemma not_mem_toWord_of_mem_closure_ne {g : ℕ} (i₀ : Fin g) {u : FreeGroup (Fin g)}
    (hu : u ∈ Subgroup.closure
      ((FreeGroup.of : Fin g → FreeGroup (Fin g)) '' {i : Fin g | i ≠ i₀})) :
    ∀ t : Bool, (i₀, t) ∉ u.toWord := by
  classical
  refine Subgroup.closure_induction ?_ (by simp) (fun u₁ u₂ _ _ hu₁ hu₂ t ht ↦ ?_)
    (fun u₁ _ hu₁ t ht ↦ ?_) hu
  · rintro _ ⟨i, hi, rfl⟩ t ht
    rw [FreeGroup.toWord_of, List.mem_singleton, Prod.mk.injEq] at ht
    exact hi ht.1.symm
  · rw [FreeGroup.toWord_mul] at ht
    rcases List.mem_append.mp (FreeGroup.reduce.red.sublist.mem ht) with h1 | h2
    · exact hu₁ t h1
    · exact hu₂ t h2
  · rw [FreeGroup.toWord_inv, FreeGroup.invRev, List.mem_reverse, List.mem_map] at ht
    rcases ht with ⟨⟨i, b⟩, hib, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, _⟩
    exact hu₁ b hib

private lemma omitsGen_iff_mem_closure_ne {g : ℕ} (x : FreeGroup (Fin g)) (i₀ : Fin g) :
    omitsGen x i₀ ↔
      ∃ c : FreeGroup (Fin g),
        c * x * c⁻¹ ∈ Subgroup.closure
          ((FreeGroup.of : Fin g → FreeGroup (Fin g)) '' {i : Fin g | i ≠ i₀}) := by
  classical
  refine ⟨fun homit ↦ ?_, fun ⟨c, hc⟩ s hs ↦ ?_⟩
  · refine ⟨(FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord))⁻¹, ?_⟩
    rw [inv_inv, inv_conjugator_mul_reduceCyclically]
    exact mk_mem_closure_ne_of_not_mem i₀ homit
  · have hconj_cx : IsConj (c * x * c⁻¹) x := isConj_iff.mpr ⟨c⁻¹, by group⟩
    exact not_mem_toWord_of_mem_closure_ne i₀ hc s
      (List.IsInfix.mem
        (hl := ⟨FreeGroup.reduceCyclically.conjugator _,
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator _),
          FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _⟩)
        ((FreeGroup.isConj_iff_isRotated_reduceCyclically.mp hconj_cx).mem_iff.mpr hs))

private lemma exists_omitted_gen_in_simple_element {g : ℕ}
    {x : FreeGroup (Fin g)} (hx : Group.IsSimpleElement x) :
    ∃ (Φ : MulAut (FreeGroup (Fin g))) (i₀ : Fin g), omitsGen (Φ x) i₀ := by
  classical
  obtain ⟨H, hH_prop, hxH⟩ := Group.isSimpleElement_iff.mp hx
  obtain ⟨hH_ff, hH_ne⟩ := Subgroup.isProperFreeFactor_iff.mp hH_prop
  obtain ⟨ι', b', S', rfl⟩ := Subgroup.isFreeFactor_iff.mp hH_ff
  let e : ι' ≃ Fin g := Equiv.ofFreeGroupEquiv b'.repr.symm
  have hS'_ne : S' ≠ Set.univ := fun huniv ↦
    hH_ne (by rw [huniv, Set.image_univ]; exact b'.closure_range)
  have hex_j₀ : ∃ j₀ : ι', j₀ ∉ S' := by
    by_contra! hall_in
    exact hS'_ne (Set.eq_univ_of_forall hall_in)
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let Φ : MulAut (FreeGroup (Fin g)) := b'.repr.trans (FreeGroup.freeGroupCongr e)
  refine ⟨Φ, e j₀, (omitsGen_iff_mem_closure_ne (Φ x) (e j₀)).mpr ⟨1, ?_⟩⟩
  rw [one_mul, inv_one, mul_one]
  have hΦx_cl : Φ x ∈
      Subgroup.closure ((FreeGroup.of : Fin g → FreeGroup (Fin g)) '' (e '' S')) := by
    have hmap : Φ x ∈ (Subgroup.closure (b' '' S')).map Φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ hxH
    rw [MonoidHom.map_closure, Set.image_image] at hmap
    convert hmap using 2
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨j, hj, hfy⟩ ↦ ⟨j, hj, ?_⟩, fun ⟨j, hj, hfy⟩ ↦ ⟨j, hj, ?_⟩⟩
    · simp only [Φ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, FreeGroupBasis.repr_apply_coe,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of] at hfy ⊢
      exact hfy
    · simp only [Φ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, FreeGroupBasis.repr_apply_coe,
        FreeGroup.freeGroupCongr_apply, FreeGroup.map.of] at hfy ⊢
      exact hfy
  have hj₀_not : e j₀ ∉ e '' S' := fun ⟨j, hj, hej⟩ ↦ hj₀ (e.injective hej ▸ hj)
  refine Subgroup.closure_mono ?_ hΦx_cl
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, fun heq ↦ hj₀_not (heq ▸ hi), rfl⟩

/-! ### Part 2: `TauCeti.StallingsGraph` Local Star Sets and Reduced-Word Core Invariant -/

private def wordInCore {α : Type*} (S : TauCeti.StallingsGraph α) (v : S.graph.V) : Prop :=
  ∃ (p : S.graph.Path S.base v) (q : S.graph.Path v S.base),
    FreeGroup.IsReduced (S.word p ++ S.word q)

private def stallingsPathCast {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b a' b' : S.graph.V} (ha : a = a') (hb : b = b') (p : S.graph.Path a b) :
    S.graph.Path a' b' :=
  ha ▸ hb ▸ p

private lemma stallingsPathCast_word {α : Type*} (S : TauCeti.StallingsGraph α)
    {a b a' b' : S.graph.V} (ha : a = a') (hb : b = b') (p : S.graph.Path a b) :
    S.word (stallingsPathCast S ha hb p) = S.word p := by
  subst ha hb; rfl

private def homMapPathCast {α : Type*} {S T : TauCeti.StallingsGraph α}
    (f : S.Hom T) {a b : S.graph.V} {a' b' : T.graph.V}
    (ha : f.graphHom.mapV a = a') (hb : f.graphHom.mapV b = b')
    (p : S.graph.Path a b) : T.graph.Path a' b' :=
  ha ▸ hb ▸ (f.graphHom.toPrefunctor.mapPath p :
    T.graph.Path (f.graphHom.mapV a) (f.graphHom.mapV b))

private lemma homMapPathCast_word {α : Type*} {S T : TauCeti.StallingsGraph α}
    (f : S.Hom T) {a b : S.graph.V} {a' b' : T.graph.V}
    (ha : f.graphHom.mapV a = a') (hb : f.graphHom.mapV b = b')
    (p : S.graph.Path a b) :
    T.word (homMapPathCast f ha hb p) = S.word p := by
  subst ha hb; exact f.word_mapPath p

private lemma wordInCore_of_surjective_hom {α : Type*} {S T : TauCeti.StallingsGraph α}
    (f : S.Hom T) (hsurj : Function.Surjective f.graphHom.mapV)
    (hS : ∀ u : S.graph.V, wordInCore S u) :
    ∀ v : T.graph.V, wordInCore T v := by
  intro v
  obtain ⟨u, rfl⟩ := hsurj v
  obtain ⟨p, q, hred⟩ := hS u
  refine ⟨homMapPathCast f f.map_base rfl p, homMapPathCast f rfl f.map_base q, ?_⟩
  rw [homMapPathCast_word, homMapPathCast_word]
  exact hred

private lemma eq_of_word_eq_nil {α : Type*} {S : TauCeti.StallingsGraph α}
    {a b : S.graph.V} (p : S.graph.Path a b) (h : S.word p = []) : a = b := by
  cases p with
  | nil => rfl
  | cons p₀ e =>
    rw [S.word_cons] at h
    exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h).elim

private lemma exists_tgt_label_of_word_snoc {α : Type*} {S : TauCeti.StallingsGraph α}
    {a b : S.graph.V} (p : S.graph.Path a b) {init : List (α × Bool)} {s : α × Bool}
    (h : S.word p = init ++ [s]) :
    ∃ e : S.graph.E, S.graph.tgt e = b ∧ S.label e = s := by
  cases p with
  | nil =>
    rw [S.word_nil] at h
    exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h.symm).elim
  | cons p₀ e =>
    rw [S.word_cons] at h
    have hs : S.label e.1 = s := by
      have hlen : [S.label e.1].length = [s].length := rfl
      exact List.singleton_inj.mp (List.append_inj_right' h hlen)
    exact ⟨e.1, e.2.2, hs⟩

private lemma exists_tgt_bar_of_word_cons {α : Type*} {S : TauCeti.StallingsGraph α}
    {a b : S.graph.V} (p : S.graph.Path a b) {s : α × Bool} {rest : List (α × Bool)}
    (h : S.word p = s :: rest) :
    ∃ e : S.graph.E, S.graph.tgt e = a ∧ S.label e = FreeGroup.SignedGen.bar s := by
  have hrev : S.word p.reverse = FreeGroup.invRev rest ++ [FreeGroup.SignedGen.bar s] := by
    rw [S.word_reverse, h, FreeGroup.invRev_cons]
    simp [FreeGroup.invRev, FreeGroup.SignedGen.bar_def]
  exact exists_tgt_label_of_word_snoc p.reverse hrev

private lemma split_path_of_word_append {α : Type*} {S : TauCeti.StallingsGraph α} :
    ∀ {w₂ w₁ : List (α × Bool)} {a c : S.graph.V} (p : S.graph.Path a c),
      S.word p = w₁ ++ w₂ →
      ∃ (b : S.graph.V) (p₁ : S.graph.Path a b) (p₂ : S.graph.Path b c),
        S.word p₁ = w₁ ∧ S.word p₂ = w₂ := by
  intro w₂
  induction w₂ using List.reverseRecOn with
  | nil =>
    intro w₁ a c p hp
    rw [List.append_nil] at hp
    exact ⟨c, p, .nil, hp, S.word_nil c⟩
  | append_singleton w₂' s ih =>
    intro w₁ a c p hp
    cases p with
    | nil =>
      rw [S.word_nil, ← List.append_assoc] at hp
      exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hp.symm).elim
    | @cons b' _ p' e =>
      rw [S.word_cons, ← List.append_assoc] at hp
      have hlen : [S.label e.1].length = [s].length := rfl
      have h1 : S.word p' = w₁ ++ w₂' := List.append_inj_left' hp hlen
      have h2 : S.label e.1 = s := List.singleton_inj.mp (List.append_inj_right' hp hlen)
      obtain ⟨b, p₁, p₂, hw₁, hw₂⟩ := ih p' h1
      exact ⟨b, p₁, p₂.cons e, hw₁, by rw [S.word_cons, hw₂, h2]⟩

private noncomputable def inLabels {r : ℕ} (S : TauCeti.StallingsGraph (Fin r))
    (u : S.graph.V) : Finset (Fin r × Bool) := by
  classical
  exact Finset.univ.filter fun s ↦ ∃ e : S.graph.E, S.graph.tgt e = u ∧ S.label e = s

private lemma mem_inLabels_iff {r : ℕ} {S : TauCeti.StallingsGraph (Fin r)}
    {u : S.graph.V} {s : Fin r × Bool} :
    s ∈ inLabels S u ↔ ∃ e : S.graph.E, S.graph.tgt e = u ∧ S.label e = s := by
  classical
  simp [inLabels]

private lemma pair_getElem_infix {α : Type*} (M : List α) (k : ℕ) (hk : k + 1 < M.length) :
    [M[k], M[k + 1]] <:+: M := by
  refine ⟨M.take k, M.drop (k + 2), ?_⟩
  have h1 : M.drop k = M[k] :: M.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : M.drop (k + 1) = M[k + 1] :: M.drop (k + 2) := List.drop_eq_getElem_cons hk
  rw [List.append_assoc, List.cons_append, List.singleton_append, ← h2, ← h1,
    List.take_append_drop]

private lemma whiteheadGraph_adj_subset_inLabels {r : ℕ}
    {S : TauCeti.StallingsGraph (Fin r)} {v₀ : S.graph.V}
    {w₀ : List (Fin r × Bool)} (hw₀_cyc : FreeGroup.IsCyclicallyReduced w₀)
    {p_loop : S.graph.Path v₀ v₀} (hword : S.word p_loop = w₀)
    {s₁ s₂ : Fin r × Bool} (hadj : (FreeGroup.wordWhiteheadGraph w₀).Adj s₁ s₂) :
    ∃ u : S.graph.V, s₁ ∈ inLabels S u ∧ s₂ ∈ inLabels S u := by
  rw [FreeGroup.wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw₀_cyc] at hadj
  have hpair_mem : ∀ p ∈ FreeGroup.cyclicAdjPairs w₀,
      ∃ u : S.graph.V, p.1 ∈ inLabels S u ∧ FreeGroup.SignedGen.bar p.2 ∈ inLabels S u := by
    intro p hp
    have hinf : [p.1, p.2] <:+: w₀ ++ w₀ := by
      cases w₀ with
      | nil => simp at hp
      | cons a l =>
        rw [FreeGroup.cyclicAdjPairs_cons] at hp
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
        simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
          min_self] at hk
        simp only [List.getElem_zip] at hget
        rw [← hget]
        have hk1 : k + 1 < ((a :: l) ++ (a :: l)).length := by simp; omega
        have hfst : ((a :: l) ++ (a :: l))[k]'(by omega) = (a :: l)[k] :=
          List.getElem_append_left hk
        have hsnd : ((a :: l) ++ (a :: l))[k + 1]'hk1 = (l ++ [a])[k]'(by simp; omega) := by
          by_cases hlt : k < l.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]; rfl
          · have hk_eq : k = l.length := by omega
            subst hk_eq
            rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
            simp
        rw [← hfst, ← hsnd]
        exact pair_getElem_infix ((a :: l) ++ (a :: l)) k hk1
    obtain ⟨pre, suf, heq⟩ := hinf
    have hword2 : S.word (p_loop.comp p_loop) = (pre ++ [p.1]) ++ (p.2 :: suf) := by
      rw [S.word_comp, hword, ← heq]
      simp [List.append_assoc]
    obtain ⟨u, p₁, p₂, hw₁, hw₂⟩ := split_path_of_word_append (p_loop.comp p_loop) hword2
    exact ⟨u, mem_inLabels_iff.mpr (exists_tgt_label_of_word_snoc p₁ hw₁),
      mem_inLabels_iff.mpr (exists_tgt_bar_of_word_cons p₂ hw₂)⟩
  rcases hadj.2 with h1 | h2
  · obtain ⟨u, hu1, hu2⟩ := hpair_mem _ h1
    rw [FreeGroup.SignedGen.bar_bar] at hu2
    exact ⟨u, hu1, hu2⟩
  · obtain ⟨u, hu2, hu1⟩ := hpair_mem _ h2
    rw [FreeGroup.SignedGen.bar_bar] at hu1
    exact ⟨u, hu1, hu2⟩

private lemma two_le_card_inLabels {r : ℕ}
    {S : TauCeti.StallingsGraph (Fin r)} {w₀ : List (Fin r × Bool)}
    (hw₀_cyc : FreeGroup.IsCyclicallyReduced w₀) (hw₀_ne : w₀ ≠ [])
    {p_loop : S.graph.Path S.base S.base} (hword : S.word p_loop = w₀)
    (hcore : ∀ v : S.graph.V, wordInCore S v)
    (u : S.graph.V) : 2 ≤ (inLabels S u).card := by
  classical
  have hex_two : ∀ {s₁ s₂ : Fin r × Bool}, s₁ ≠ s₂ →
      s₁ ∈ inLabels S u → s₂ ∈ inLabels S u → 2 ≤ (inLabels S u).card :=
    fun {s₁ s₂} hne hs1 hs2 ↦ by
    have hsub : (insert s₁ {s₂} : Finset (Fin r × Bool)) ⊆ inLabels S u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact hs1
      · rw [Finset.mem_singleton.mp hz2]; exact hs2
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
  by_cases hub : u = S.base
  · subst hub
    cases hw : w₀ with
    | nil => exact (hw₀_ne hw).elim
    | cons s₁ rest =>
      rw [hw] at hword hw₀_cyc hw₀_ne
      have hs₁_in : FreeGroup.SignedGen.bar s₁ ∈ inLabels S S.base :=
        mem_inLabels_iff.mpr (exists_tgt_bar_of_word_cons p_loop hword)
      have hsplit : s₁ :: rest = (s₁ :: rest).dropLast ++ [(s₁ :: rest).getLast hw₀_ne] :=
        (List.dropLast_append_getLast hw₀_ne).symm
      have hs₂_in : (s₁ :: rest).getLast hw₀_ne ∈ inLabels S S.base :=
        mem_inLabels_iff.mpr (exists_tgt_label_of_word_snoc p_loop (hword.trans hsplit))
      have hne_bar : FreeGroup.SignedGen.bar s₁ ≠ (s₁ :: rest).getLast hw₀_ne := by
        intro hbar
        have hlast_some : (s₁ :: rest).getLast? = some ((s₁ :: rest).getLast hw₀_ne) :=
          List.getLast?_eq_some_getLast hw₀_ne
        exact ((FreeGroup.isCyclicallyReduced_iff_head_getLast (s₁ :: rest)).mp hw₀_cyc).2
          s₁ ((s₁ :: rest).getLast hw₀_ne) rfl hlast_some
          (by rw [← hbar, FreeGroup.SignedGen.bar_bar])
      exact hex_two hne_bar hs₁_in hs₂_in
  · obtain ⟨p, q, hr⟩ := hcore u
    have hp_ne : S.word p ≠ [] := fun hp0 ↦ hub (eq_of_word_eq_nil p hp0).symm
    have hq_ne : S.word q ≠ [] := fun hq0 ↦ hub (eq_of_word_eq_nil q hq0)
    have hp_split : S.word p = (S.word p).dropLast ++ [(S.word p).getLast hp_ne] :=
      (List.dropLast_append_getLast hp_ne).symm
    have hs₁_in : (S.word p).getLast hp_ne ∈ inLabels S u :=
      mem_inLabels_iff.mpr (exists_tgt_label_of_word_snoc p hp_split)
    cases hqw : S.word q with
    | nil => exact (hq_ne hqw).elim
    | cons s₂ q' =>
      have hs₂_in : FreeGroup.SignedGen.bar s₂ ∈ inLabels S u :=
        mem_inLabels_iff.mpr (exists_tgt_bar_of_word_cons q hqw)
      have hne12 : (S.word p).getLast hp_ne ≠ FreeGroup.SignedGen.bar s₂ := by
        rw [hp_split, hqw] at hr
        have hsub : FreeGroup.IsReduced ((S.word p).getLast hp_ne :: s₂ :: q') := by
          rw [List.append_assoc, List.singleton_append] at hr
          exact hr.right_of_append
        intro hbar
        have h1 := (FreeGroup.isReduced_cons_cons.mp hsub).1
          (by rw [hbar, FreeGroup.SignedGen.bar_fst])
        rw [hbar, FreeGroup.SignedGen.bar_snd] at h1
        cases hs₂ : s₂.2 <;> simp [hs₂] at h1
      exact hex_two hne12 hs₁_in hs₂_in

private lemma hasDisconnectingVertex_of_two_vertex_cover {r : ℕ}
    {G : SimpleGraph (Fin r × Bool)} {B₀ B₁ : Finset (Fin r × Bool)} {s_cut : Fin r × Bool}
    (hcover : ∀ x y : Fin r × Bool, G.Adj x y → (x ∈ B₀ ∧ y ∈ B₀) ∨ (x ∈ B₁ ∧ y ∈ B₁))
    (hinter : B₀ ∩ B₁ = {s_cut})
    (hB₀ : 2 ≤ B₀.card) (hB₁ : 2 ≤ B₁.card) :
    G.HasDisconnectingVertex := by
  obtain ⟨u₀, hu₀B₀, hu₀_ne⟩ := Finset.exists_mem_ne (by omega : 1 < B₀.card) s_cut
  obtain ⟨u₁, hu₁B₁, hu₁_ne⟩ := Finset.exists_mem_ne (by omega : 1 < B₁.card) s_cut
  have hu₁_not_B₀ : u₁ ∉ B₀ := fun h ↦
    hu₁_ne (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h, hu₁B₁⟩))
  refine SimpleGraph.hasDisconnectingVertex_iff.mpr
    ⟨s_cut, SimpleGraph.isDisconnectingVertex_iff.mpr fun hpre ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨u₀, hu₀_ne⟩ ⟨u₁, hu₁_ne⟩
  have hstay : ∀ {a b : { x : Fin r × Bool // x ≠ s_cut }},
      (G.induce { x | x ≠ s_cut }).Walk a b → a.1 ∈ B₀ → b.1 ∈ B₀ := by
    intro a b q haB₀
    induction q with
    | nil => exact haB₀
    | @cons x y z hadj _ ih =>
      rcases hcover x.1 y.1 hadj with ⟨_, hyB₀⟩ | ⟨hxB₁, _⟩
      · exact ih hyB₀
      · exfalso
        exact x.2 (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨haB₀, hxB₁⟩))
  exact hu₁_not_B₀ (hstay p hu₀B₀)

/-! ### Part 3: Dart/Vertex Counts under `foldAt`, `flower`, and `attachPetal` -/

private lemma card_foldAt_darts_add_two {α : Type*} (S : TauCeti.StallingsGraph α)
    [Finite S.graph.E] (f₁ f₂ : S.graph.E) (hne : f₁ ≠ f₂)
    (hsrc : S.graph.src f₁ = S.graph.src f₂) (hlabel : S.label f₁ = S.label f₂) :
    Nat.card (S.foldAt f₁ f₂ hsrc hlabel).graph.E + 2 = Nat.card S.graph.E := by
  classical
  let _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
  let _ : Fintype (S.foldAt f₁ f₂ hsrc hlabel).graph.E :=
    Fintype.ofFinite (S.foldAt f₁ f₂ hsrc hlabel).graph.E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let π := (S.foldHom f₁ f₂ hsrc hlabel).graphHom.mapE
  have hrev_ne : ∀ x y : S.graph.E,
      (x = f₁ ∨ x = f₂) → (y = S.graph.rev f₁ ∨ y = S.graph.rev f₂) → x ≠ y := by
    intro x y hx hy hxy
    have hlx : S.label x = S.label f₁ := by rcases hx with rfl | rfl <;> simp [hlabel]
    have hly : S.label y = ((S.label f₁).1, !(S.label f₁).2) := by
      rcases hy with rfl | rfl <;> simp [S.label_rev, hlabel]
    rw [hxy, hly] at hlx
    have hb := congrArg Prod.snd hlx
    cases h : (S.label f₁).2 <;> simp [h] at hb
  let U : Finset S.graph.E := (Finset.univ.erase f₂).erase (S.graph.rev f₂)
  have hf₂_ne_rev : S.graph.rev f₂ ≠ f₂ := S.graph.rev_ne f₂
  have hU_card : U.card + 2 = Fintype.card S.graph.E := by
    have hmem1 : S.graph.rev f₂ ∈ (Finset.univ : Finset S.graph.E).erase f₂ :=
      Finset.mem_erase.mpr ⟨hf₂_ne_rev, Finset.mem_univ _⟩
    have h1 := Finset.card_erase_add_one hmem1
    have h2 := Finset.card_erase_add_one (Finset.mem_univ f₂)
    dsimp only [U]
    rw [Finset.card_univ] at h2
    omega
  have hbij : Set.BijOn π (↑U) Set.univ := by
    refine ⟨fun _ _ ↦ trivial, fun a ha b hb hab ↦ ?_, fun y _ ↦ ?_⟩
    · simp only [U, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
      rcases (S.foldHom_mapE_eq_iff f₁ f₂ hsrc hlabel a b).mp hab with
        rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact (hb.1.2 rfl).elim
      · exact (ha.1.2 rfl).elim
      · exact (hb.2 rfl).elim
      · exact (ha.2 rfl).elim
    · obtain ⟨e, rfl⟩ := S.foldHom_mapE_surjective f₁ f₂ hsrc hlabel y
      by_cases he₂ : e = f₂
      · rw [he₂]
        refine ⟨f₁, ?_, S.foldHom_mapE_eq f₁ f₂ hsrc hlabel⟩
        simp only [U, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hrev_ne f₁ (S.graph.rev f₂) (Or.inl rfl) (Or.inr rfl), hne⟩
      · by_cases herev : e = S.graph.rev f₂
        · rw [herev]
          refine ⟨S.graph.rev f₁, ?_, ?_⟩
          · simp only [U, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ hne (S.graph.rev_injective h),
              (hrev_ne f₂ (S.graph.rev f₁) (Or.inr rfl) (Or.inl rfl)).symm⟩
          · dsimp only [π]
            rw [(S.foldHom f₁ f₂ hsrc hlabel).graphHom.map_rev,
              (S.foldHom f₁ f₂ hsrc hlabel).graphHom.map_rev,
              S.foldHom_mapE_eq f₁ f₂ hsrc hlabel]
        · exact ⟨e, by simp [U, he₂, herev], rfl⟩
  have hcard_eq : U.card = Fintype.card (S.foldAt f₁ f₂ hsrc hlabel).graph.E := by
    have hc := Finset.card_bij (s := U) (t := Finset.univ) (i := fun e _ ↦ π e)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ hbij.injOn ha hb hab)
      (fun y _ ↦ let ⟨e, he, hye⟩ := hbij.surjOn trivial; ⟨e, he, hye⟩)
    simpa using hc
  omega

private lemma card_foldAt_vertices_cases {α : Type*} (S : TauCeti.StallingsGraph α)
    [Finite S.graph.V] (f₁ f₂ : S.graph.E)
    (hsrc : S.graph.src f₁ = S.graph.src f₂) (hlabel : S.label f₁ = S.label f₂) :
    (S.graph.tgt f₁ = S.graph.tgt f₂ ∧
      Nat.card (S.foldAt f₁ f₂ hsrc hlabel).graph.V = Nat.card S.graph.V) ∨
    (S.graph.tgt f₁ ≠ S.graph.tgt f₂ ∧
      Nat.card (S.foldAt f₁ f₂ hsrc hlabel).graph.V + 1 = Nat.card S.graph.V) := by
  classical
  let _ : Fintype S.graph.V := Fintype.ofFinite S.graph.V
  let _ : Fintype (S.foldAt f₁ f₂ hsrc hlabel).graph.V :=
    Fintype.ofFinite (S.foldAt f₁ f₂ hsrc hlabel).graph.V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let πV := (S.foldHom f₁ f₂ hsrc hlabel).graphHom.mapV
  by_cases htgt : S.graph.tgt f₁ = S.graph.tgt f₂
  · left
    refine ⟨htgt, ?_⟩
    refine (Fintype.card_of_bijective ⟨fun x y h ↦ ?_,
      S.foldHom_mapV_surjective f₁ f₂ hsrc hlabel⟩).symm
    rcases (S.foldHom_mapV_eq_iff f₁ f₂ hsrc hlabel x y).mp h with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact htgt
    · exact htgt.symm
  · right
    refine ⟨htgt, ?_⟩
    let U : Finset S.graph.V := Finset.univ.erase (S.graph.tgt f₂)
    have hU_card : U.card + 1 = Fintype.card S.graph.V := by
      simpa [U] using Finset.card_erase_add_one (Finset.mem_univ (S.graph.tgt f₂))
    have hcard_eq : U.card = Fintype.card (S.foldAt f₁ f₂ hsrc hlabel).graph.V := by
      refine Finset.card_bij (s := U) (t := Finset.univ) (i := fun x _ ↦ πV x)
        (fun _ _ ↦ Finset.mem_univ _) (fun x hx y hy hxy ↦ ?_) (fun z _ ↦ ?_)
      · simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
        rcases (S.foldHom_mapV_eq_iff f₁ f₂ hsrc hlabel x y).mp hxy with
          rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact (hy rfl).elim
        · exact (hx rfl).elim
      · obtain ⟨x, rfl⟩ := S.foldHom_mapV_surjective f₁ f₂ hsrc hlabel z
        by_cases hx2 : x = S.graph.tgt f₂
        · rw [hx2]
          exact ⟨S.graph.tgt f₁, Finset.mem_erase.mpr ⟨htgt, Finset.mem_univ _⟩,
            S.foldHom_mapV_tgt_eq f₁ f₂ hsrc hlabel⟩
        · exact ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_univ _⟩, rfl⟩
    omega

private lemma card_foldSequence_euler {α : Type*} {S T : TauCeti.StallingsGraph α}
    [Finite S.graph.V] [Finite S.graph.E]
    (h : TauCeti.StallingsGraph.FoldSequence S T) :
    have _ : Finite T.graph.V := h.finite_V
    have _ : Finite T.graph.E := h.finite_E
    Nat.card T.graph.E + 2 * Nat.card S.graph.V ≤
      Nat.card S.graph.E + 2 * Nat.card T.graph.V := by
  induction h with
  | refl => exact le_rfl
  | @tail B C hSB hstep ih =>
    rw [TauCeti.StallingsGraph.foldStep_iff] at hstep
    obtain ⟨e, f, hsrc, hlabel, hne, rfl⟩ := hstep
    have _ : Finite B.graph.V := TauCeti.StallingsGraph.FoldSequence.finite_V hSB
    have _ : Finite B.graph.E := TauCeti.StallingsGraph.FoldSequence.finite_E hSB
    have hE := card_foldAt_darts_add_two B e f hne hsrc hlabel
    have hV := card_foldAt_vertices_cases B e f hsrc hlabel
    rcases hV with ⟨_, hV0⟩ | ⟨_, hV1⟩ <;> omega

private lemma exists_flower_suffix {α : Type*} (ws : List (List (α × Bool)))
    (i : Fin ws.length) :
    ∀ d : ℕ, d ≤ ws[i].length →
      ∃ q : (TauCeti.StallingsGraph.flower ws).graph.Path
        (TauCeti.StallingsGraph.flowerPos ws i (ws[i].length - d))
        (TauCeti.StallingsGraph.flower ws).base,
        (TauCeti.StallingsGraph.flower ws).word q = (ws[i]).drop (ws[i].length - d) := by
  let F := TauCeti.StallingsGraph.flower ws
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, List.drop_length]
    have hpos : (TauCeti.StallingsGraph.flowerPos ws i ws[i].length : F.graph.V) = F.base := by
      change TauCeti.StallingsGraph.flowerPos ws i ws[i].length =
        (TauCeti.StallingsGraph.flower ws).base
      have hlen : ws[i].length = ws[i.1].length := by simp only [Fin.getElem_fin]
      rw [hlen, TauCeti.StallingsGraph.flowerPos_length, TauCeti.StallingsGraph.flower_base]
    exact ⟨stallingsPathCast F hpos.symm rfl Quiver.Path.nil,
      (stallingsPathCast_word F hpos.symm rfl Quiver.Path.nil).trans (F.word_nil F.base)⟩
  | succ d ih =>
    intro hd
    obtain ⟨q₀, hq₀⟩ := ih (by omega)
    let k : ℕ := ws[i].length - (d + 1)
    have hk_lt : k < ws[i].length := by omega
    have hk1_eq : k + 1 = ws[i].length - d := by omega
    have hk_pos : (TauCeti.StallingsGraph.flowerPos ws i (k + 1) : F.graph.V) =
        (TauCeti.StallingsGraph.flowerPos ws i (ws[i].length - d) : F.graph.V) :=
      congrArg (fun n ↦ (TauCeti.StallingsGraph.flowerPos ws i n : F.graph.V)) hk1_eq
    let step := stallingsPathCast F rfl hk_pos
      (TauCeti.StallingsGraph.flowerForward ws i k hk_lt)
    have hw_step : F.word step = [ws[i][k]] :=
      (stallingsPathCast_word F rfl hk_pos _).trans
        (TauCeti.StallingsGraph.flower_word_forward ws i k hk_lt)
    refine ⟨step.comp q₀, (F.word_comp step q₀).trans ?_⟩
    change F.word step ++ F.word q₀ = _
    rw [hw_step, hq₀, ← hk1_eq, List.singleton_append, ← List.drop_eq_getElem_cons hk_lt]

private lemma wordInCore_flower {α : Type*} (ws : List (List (α × Bool)))
    (hws : ∀ w ∈ ws, w ≠ [] ∧ FreeGroup.IsReduced w) :
    ∀ v : (TauCeti.StallingsGraph.flower ws).graph.V,
      wordInCore (TauCeti.StallingsGraph.flower ws) v := by
  let F := TauCeti.StallingsGraph.flower ws
  intro v
  rcases (show ∃ v' : TauCeti.StallingsGraph.FlowerVertex ws, v = v' from ⟨v, rfl⟩) with
    ⟨none | ⟨i, j⟩, hv⟩
  · have hv_base : v = F.base := hv
    rw [hv_base]
    refine ⟨Quiver.Path.nil, Quiver.Path.nil, ?_⟩
    have hw0 : F.word (Quiver.Path.nil : F.graph.Path F.base F.base) = [] := F.word_nil F.base
    rw [hw0, List.append_nil]
    exact FreeGroup.IsReduced.nil
  · have hj_lt : j.1 + 1 < ws[i].length := by omega
    have hpos : (TauCeti.StallingsGraph.flowerPos ws i (j.1 + 1) : F.graph.V) = v := by
      rw [hv, TauCeti.StallingsGraph.flowerPos_of_pos_of_lt ws i (j.1 + 1) (by omega) hj_lt]
      congr 1
    obtain ⟨p₁, hp₁⟩ := TauCeti.StallingsGraph.exists_flower_prefix ws i (j.1 + 1) (by omega)
    let d : ℕ := ws[i].length - (j.1 + 1)
    have hd_sub : ws[i].length - d = j.1 + 1 := by omega
    obtain ⟨q₁, hq₁⟩ := exists_flower_suffix ws i d (by omega)
    have hq_pos : (TauCeti.StallingsGraph.flowerPos ws i (ws[i].length - d) : F.graph.V) = v :=
      (congrArg (fun n ↦ (TauCeti.StallingsGraph.flowerPos ws i n : F.graph.V)) hd_sub).trans hpos
    let p₁' := stallingsPathCast F rfl hpos p₁
    let q₁' := stallingsPathCast F hq_pos rfl q₁
    have hwp : F.word p₁' = (ws[i]).take (j.1 + 1) :=
      (stallingsPathCast_word F rfl hpos p₁).trans hp₁
    have hwq : F.word q₁' = (ws[i]).drop (ws[i].length - d) :=
      (stallingsPathCast_word F hq_pos rfl q₁).trans hq₁
    refine ⟨p₁', q₁', ?_⟩
    change FreeGroup.IsReduced (F.word p₁' ++ F.word q₁')
    rw [hwp, hwq, hd_sub, List.take_append_drop]
    exact (hws ws[i] (List.getElem_mem i.2)).2

private lemma card_flower_euler {α : Type*} (ws : List (List (α × Bool)))
    (hws : ∀ w ∈ ws, w ≠ []) :
    Nat.card (TauCeti.StallingsGraph.flower ws).graph.E + 2 =
      2 * (Nat.card (TauCeti.StallingsGraph.flower ws).graph.V + ws.length) := by
  have hV : Nat.card (TauCeti.StallingsGraph.flower ws).graph.V =
      1 + ∑ i : Fin ws.length, (ws[i].length - 1) := by
    change Nat.card (Option (Σ i : Fin ws.length, Fin (ws[i].length - 1))) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    simp [Nat.add_comm]
  have hE : Nat.card (TauCeti.StallingsGraph.flower ws).graph.E =
      (∑ i : Fin ws.length, ws[i].length) * 2 := by
    change Nat.card ((Σ i : Fin ws.length, Fin ws[i].length) × Bool) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
    simp
  have hsum : ∑ i : Fin ws.length, ws[i].length =
      (∑ i : Fin ws.length, (ws[i].length - 1)) + ws.length := by
    have h1 : ∀ i : Fin ws.length, ws[i].length = (ws[i].length - 1) + 1 := fun i ↦ by
      have hne := hws ws[i] (List.getElem_mem i.2)
      have hpos : 0 < ws[i].length := List.length_pos_iff.mpr hne
      omega
    calc ∑ i : Fin ws.length, ws[i].length
        = ∑ i : Fin ws.length, ((ws[i].length - 1) + 1) :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (∑ i : Fin ws.length, (ws[i].length - 1)) + ws.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  rw [hV, hE, hsum]
  omega

private def petalPos {α : Type*} (S : TauCeti.StallingsGraph α) (m : ℕ) (k : ℕ) :
    S.graph.V ⊕ Fin m :=
  if h : 0 < k ∧ k < m + 1 then Sum.inr ⟨k - 1, by omega⟩ else Sum.inl S.base

private def attachPetal {α : Type*} (S : TauCeti.StallingsGraph α)
    (sy : α × Bool) (resty : List (α × Bool)) : TauCeti.StallingsGraph α where
  graph := {
    V := S.graph.V ⊕ Fin resty.length
    E := S.graph.E ⊕ (Fin (sy :: resty).length × Bool)
    src := fun
      | Sum.inl e => Sum.inl (S.graph.src e)
      | Sum.inr (j, b) =>
          if b then petalPos S resty.length j.1 else petalPos S resty.length (j.1 + 1)
    rev := fun
      | Sum.inl e => Sum.inl (S.graph.rev e)
      | Sum.inr (j, b) => Sum.inr (j, !b)
    rev_rev := by
      rintro (e | ⟨j, b⟩)
      · exact congrArg Sum.inl (S.graph.rev_rev e)
      · cases b <;> rfl
    rev_ne := by
      rintro (e | ⟨j, b⟩) h
      · exact S.graph.rev_ne e (Sum.inl.inj h)
      · have hb := congrArg Prod.snd (Sum.inr.inj h)
        cases b <;> simp at hb }
  base := Sum.inl S.base
  label := fun
    | Sum.inl e => S.label e
    | Sum.inr (j, b) =>
        let l := (sy :: resty)[j.1]
        if b then l else (l.1, !l.2)
  label_rev := by
    rintro (e | ⟨j, b⟩)
    · exact S.label_rev e
    · cases b <;> simp

private def attachPetalInlHom {α : Type*} (S : TauCeti.StallingsGraph α)
    (sy : α × Bool) (resty : List (α × Bool)) :
    S.Hom (attachPetal S sy resty) where
  graphHom := {
    mapV := Sum.inl
    mapE := Sum.inl
    map_src := fun _ ↦ rfl
    map_rev := fun _ ↦ rfl }
  map_base := rfl
  map_label := fun _ ↦ rfl

private def attachPetalFlowerMapV {α : Type*} (S : TauCeti.StallingsGraph α)
    (sy : α × Bool) (resty : List (α × Bool)) :
    (TauCeti.StallingsGraph.flower [sy :: resty]).graph.V → (attachPetal S sy resty).graph.V
  | none => Sum.inl S.base
  | some ⟨⟨0, _⟩, j⟩ => Sum.inr j
  | some ⟨⟨_ + 1, hn⟩, _⟩ => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hn)).elim

private def attachPetalFlowerHom {α : Type*} (S : TauCeti.StallingsGraph α)
    (sy : α × Bool) (resty : List (α × Bool)) :
    (TauCeti.StallingsGraph.flower [sy :: resty]).Hom (attachPetal S sy resty) where
  graphHom := {
    mapV := attachPetalFlowerMapV S sy resty
    mapE := fun
      | (⟨⟨0, _⟩, j⟩, b) => Sum.inr (j, b)
      | (⟨⟨_ + 1, hn⟩, _⟩, _) => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hn)).elim
    map_src := by
      rintro ⟨⟨⟨k, hi⟩, j⟩, b⟩
      cases k with
      | zero =>
        let idx0 : Fin [sy :: resty].length := ⟨0, hi⟩
        have hj : j.1 < resty.length + 1 := j.2
        cases b
        · change petalPos S resty.length (j.1 + 1) =
            attachPetalFlowerMapV S sy resty
              (TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0 (j.1 + 1))
          by_cases hlt : j.1 + 1 < resty.length + 1
          · have hpos := TauCeti.StallingsGraph.flowerPos_of_pos_of_lt
              [sy :: resty] idx0 (j.1 + 1) (by omega) hlt
            have hp : petalPos S resty.length (j.1 + 1) = Sum.inr ⟨j.1 + 1 - 1, by omega⟩ :=
              dite_eq_left ⟨by omega, hlt⟩
            exact hp.trans (congrArg (attachPetalFlowerMapV S sy resty) hpos).symm
          · have hjeq : j.1 + 1 = ([sy :: resty][idx0.1]).length := by
              change j.1 + 1 = resty.length + 1; omega
            have hpos : TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0 (j.1 + 1) = none :=
              (congrArg (TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0) hjeq).trans
                (TauCeti.StallingsGraph.flowerPos_length [sy :: resty] idx0)
            have hp : petalPos S resty.length (j.1 + 1) = Sum.inl S.base :=
              dite_eq_right (fun h ↦ hlt h.2)
            exact hp.trans (congrArg (attachPetalFlowerMapV S sy resty) hpos).symm
        · change petalPos S resty.length j.1 =
            attachPetalFlowerMapV S sy resty
              (TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0 j.1)
          by_cases h0 : 0 < j.1
          · have hpos := TauCeti.StallingsGraph.flowerPos_of_pos_of_lt
              [sy :: resty] idx0 j.1 h0 hj
            have hp : petalPos S resty.length j.1 = Sum.inr ⟨j.1 - 1, by omega⟩ :=
              dite_eq_left ⟨h0, hj⟩
            exact hp.trans (congrArg (attachPetalFlowerMapV S sy resty) hpos).symm
          · have hj0 : j.1 = 0 := by omega
            have hpos : TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0 j.1 = none :=
              (congrArg (TauCeti.StallingsGraph.flowerPos [sy :: resty] idx0) hj0).trans
                (TauCeti.StallingsGraph.flowerPos_zero [sy :: resty] idx0)
            have hp : petalPos S resty.length j.1 = Sum.inl S.base :=
              dite_eq_right (fun h ↦ h0 h.1)
            exact hp.trans (congrArg (attachPetalFlowerMapV S sy resty) hpos).symm
      | succ n => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim
    map_rev := by
      rintro ⟨⟨⟨k, hi⟩, j⟩, b⟩
      cases k with
      | zero => cases b <;> rfl
      | succ n => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim }
  map_base := rfl
  map_label := by
    rintro ⟨⟨⟨k, hi⟩, j⟩, b⟩
    cases k with
    | zero => cases b <;> rfl
    | succ n => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim

/-! ### Part 4: Two-Vertex Cover & Folding Induction -/

private lemma not_mem_word_of_no_dart {α : Type*} {S : TauCeti.StallingsGraph α}
    {a b : S.graph.V} (p : S.graph.Path a b) {i₀ : α}
    (hno : ∀ e : S.graph.E, (S.label e).1 ≠ i₀) :
    ∀ s : Bool, (i₀, s) ∉ S.word p := by
  induction p with
  | nil => simp
  | cons p₀ e ih =>
    intro s hs
    rw [S.word_cons, List.mem_append, List.mem_singleton] at hs
    rcases hs with h1 | h2
    · exact ih s h1
    · exact hno e.1 (congrArg Prod.fst h2).symm

private lemma eq_base_of_isFolded_of_subgroup_eq_top {r : ℕ}
    {S : TauCeti.StallingsGraph (Fin r)} (hfold : S.IsFolded)
    (htop : S.subgroup S.base = ⊤) {v : S.graph.V} (p : S.graph.Path S.base v) :
    v = S.base := by
  have hex_loop : ∀ w : List (Fin r × Bool),
      ∃ q : S.graph.Path S.base S.base, S.word q = w := by
    intro w
    induction w with
    | nil => exact ⟨.nil, S.word_nil S.base⟩
    | cons s rest ih =>
      obtain ⟨q_rest, hq_rest⟩ := ih
      have hmem : FreeGroup.mk [s] ∈ S.subgroup S.base := htop ▸ Subgroup.mem_top _
      obtain ⟨q_s, hred_s, hread_s⟩ := S.mem_subgroup_iff_exists_reduced_path.mp hmem
      have hword_s : S.word q_s = [s] := by
        have htw := hfold.toWord_read_eq_word S q_s hred_s
        rw [hread_s, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq] at htw
        exact htw.symm
      exact ⟨q_s.comp q_rest, by rw [S.word_comp, hword_s, hq_rest]; rfl⟩
  obtain ⟨q, hq⟩ := hex_loop (S.word p)
  exact hfold.eq_tgt_of_word_eq S p q hq.symm

private lemma subcaseTwoVertices_nonparallel {r : ℕ}
    (S : TauCeti.StallingsGraph (Fin r)) [Finite S.graph.V] [Finite S.graph.E]
    (hV2 : Nat.card S.graph.V = 2)
    (hedge : Nat.card S.graph.E + 2 ≤ 2 * (Nat.card S.graph.V + r))
    {f₁ f₂ : S.graph.E} (hne : f₁ ≠ f₂)
    (hsrc : S.graph.src f₁ = S.graph.src f₂)
    (hlabel : S.label f₁ = S.label f₂)
    (htgt_ne : S.graph.tgt f₁ ≠ S.graph.tgt f₂)
    (hcore : ∀ v : S.graph.V, wordInCore S v)
    {w₀ : List (Fin r × Bool)} (hw₀_cyc : FreeGroup.IsCyclicallyReduced w₀) (hw₀_ne : w₀ ≠ [])
    {p_loop : S.graph.Path S.base S.base} (hword : S.word p_loop = w₀)
    (homit_imp : (∃ a₀ : Fin r, ∀ s : Bool, (a₀, s) ∉ w₀) →
      (FreeGroup.wordWhiteheadGraph w₀).HasDisconnectingVertex) :
    (FreeGroup.wordWhiteheadGraph w₀).HasDisconnectingVertex := by
  classical
  let _ : Fintype S.graph.V := Fintype.ofFinite S.graph.V
  let _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
  by_cases hex_miss : ∃ a₀ : Fin r, ∀ e : S.graph.E, (S.label e).1 ≠ a₀
  · obtain ⟨a₀, ha₀⟩ := hex_miss
    exact homit_imp ⟨a₀, fun s hs ↦ not_mem_word_of_no_dart p_loop ha₀ s (hword ▸ hs)⟩
  · push Not at hex_miss
    let PosE := { e : S.graph.E // (S.label e).2 = true }
    let toPos : S.graph.E → PosE := fun e ↦
      if h : (S.label e).2 = true then ⟨e, h⟩
      else ⟨S.graph.rev e, by
        rw [S.label_rev]
        cases hb : (S.label e).2
        · rfl
        · exact (h hb).elim⟩
    have hcard_posE : 2 * Fintype.card PosE = Fintype.card S.graph.E := by
      let eqv : PosE ⊕ PosE ≃ S.graph.E :=
        { toFun := Sum.elim Subtype.val (fun e ↦ S.graph.rev e.1)
          invFun := fun e ↦ if h : (S.label e).2 = true then Sum.inl ⟨e, h⟩
            else Sum.inr ⟨S.graph.rev e, by
              rw [S.label_rev]
              cases hb : (S.label e).2
              · rfl
              · exact (h hb).elim⟩
          left_inv := by
            rintro (⟨e, he⟩ | ⟨e, he⟩)
            · simp [he]
            · have hrev_f : (S.label (S.graph.rev e)).2 = false := by simp [S.label_rev, he]
              simp [hrev_f, S.graph.rev_rev]
          right_inv := fun e ↦ by
            by_cases he : (S.label e).2 = true
            · simp [he]
            · simp [he, S.graph.rev_rev] }
      have hc := Fintype.card_congr eqv
      rw [Fintype.card_sum] at hc
      omega
    have hposE_le : Fintype.card PosE ≤ r + 1 := by
      rw [Nat.card_eq_fintype_card] at hV2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hedge
      omega
    let E (a : Fin r) : Finset PosE :=
      Finset.univ.filter fun e ↦ (S.label e.1).1 = a
    have hdisj : Pairwise (fun a b ↦ Disjoint (E a) (E b)) := fun a b hab ↦ by
      change Disjoint (E a) (E b)
      rw [Finset.disjoint_left]
      intro e ha hb
      rw [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
    have hbiU : (Finset.univ : Finset (Fin r)).biUnion E = Finset.univ := by
      ext e; simp [E]
    have hsum_eq : ∑ a : Fin r, (E a).card = Fintype.card PosE := by
      rw [← Finset.card_univ, ← hbiU, Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]
    have hge1 : ∀ a : Fin r, 1 ≤ (E a).card := fun a ↦ by
      obtain ⟨e, he⟩ := hex_miss a
      refine Finset.card_pos.mpr ⟨toPos e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [toPos]
      split_ifs <;> simp [S.label_rev, he]
    let s_cut : Fin r × Bool := S.label f₁
    let a₀ : Fin r := s_cut.1
    let p₁ : PosE := toPos f₁
    let p₂ : PosE := toPos f₂
    have hp₁_mem : p₁ ∈ E a₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [p₁, toPos, a₀, s_cut]
      split_ifs <;> simp [S.label_rev]
    have hp₂_mem : p₂ ∈ E a₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [p₂, toPos, a₀, s_cut]
      split_ifs <;> simp [S.label_rev, hlabel]
    have hp_ne : p₁ ≠ p₂ := by
      dsimp only [p₁, p₂, toPos]
      have hb_eq : (S.label f₂).2 = (S.label f₁).2 := congrArg Prod.snd hlabel.symm
      by_cases hb1 : (S.label f₁).2 = true
      · have hb2 : (S.label f₂).2 = true := hb_eq.trans hb1
        rw [dite_eq_left hb1, dite_eq_left hb2]
        exact fun h ↦ hne (Subtype.ext_iff.mp h)
      · have hb2 : ¬ (S.label f₂).2 = true := hb_eq ▸ hb1
        rw [dite_eq_right hb1, dite_eq_right hb2]
        exact fun h ↦ hne (S.graph.rev_injective (Subtype.ext_iff.mp h))
    have hEa₀_and_other : E a₀ = {p₁, p₂} ∧ ∀ a : Fin r, a ≠ a₀ → (E a).card = 1 := by
      have h2_le : 2 ≤ (E a₀).card := by
        have hsub : ({p₁, p₂} : Finset PosE) ⊆ E a₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hp₁_mem
          · rw [Finset.mem_singleton.mp hx2]; exact hp₂_mem
        exact (Finset.card_pair hp_ne).symm.trans_le (Finset.card_le_card hsub)
      have hsum_split : (E a₀).card +
          ∑ a ∈ (Finset.univ : Finset (Fin r)).erase a₀, (E a).card = Fintype.card PosE := by
        rw [← hsum_eq, Finset.add_sum_erase Finset.univ (fun a ↦ (E a).card) (Finset.mem_univ a₀)]
      have hrest_ge : r - 1 ≤ ∑ a ∈ (Finset.univ : Finset (Fin r)).erase a₀, (E a).card := by
        have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)).erase a₀)
          (fun a _ ↦ hge1 a)
        simpa [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_fin] using h1
      have hr1 : 1 ≤ r := Fin.pos a₀
      have hcard_a₀ : (E a₀).card = 2 := by omega
      have hEa₀ : E a₀ = {p₁, p₂} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hp₁_mem
          · rw [Finset.mem_singleton.mp hx2]; exact hp₂_mem
        · rw [Finset.card_pair hp_ne, hcard_a₀]
      refine ⟨hEa₀, fun a ha ↦ ?_⟩
      by_contra hne1
      have h2_a : 2 ≤ (E a).card := by have := hge1 a; omega
      have hmem_erase : a ∈ (Finset.univ : Finset (Fin r)).erase a₀ :=
        Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hsum_erase2 :
          (E a).card + ∑ b ∈ ((Finset.univ : Finset (Fin r)).erase a₀).erase a, (E b).card =
          ∑ b ∈ (Finset.univ : Finset (Fin r)).erase a₀, (E b).card :=
        Finset.add_sum_erase ((Finset.univ : Finset (Fin r)).erase a₀)
          (fun b ↦ (E b).card) hmem_erase
      have hrest2_ge : r - 2 ≤
          ∑ b ∈ ((Finset.univ : Finset (Fin r)).erase a₀).erase a, (E b).card := by
        have h1 := Finset.sum_le_sum
          (s := ((Finset.univ : Finset (Fin r)).erase a₀).erase a) (fun b _ ↦ hge1 b)
        simpa [Finset.card_erase_of_mem hmem_erase,
          Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_fin] using h1
      have hr2 : 2 ≤ r := by
        have h1 : 1 < Fintype.card (Fin r) := Fintype.one_lt_card_iff.mpr ⟨a, a₀, ha⟩
        simp only [Fintype.card_fin] at h1; omega
      omega
    obtain ⟨hEa₀, hother⟩ := hEa₀_and_other
    let x₀ : S.graph.V := S.graph.tgt f₁
    let x₁ : S.graph.V := S.graph.tgt f₂
    have hV_univ : ({x₀, x₁} : Finset S.graph.V) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (fun _ _ ↦ Finset.mem_univ _) ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV2, Finset.card_pair htgt_ne]
    have hcov_V : ∀ u : S.graph.V, u = x₀ ∨ u = x₁ := fun u ↦ by
      have hm : u ∈ ({x₀, x₁} : Finset S.graph.V) := hV_univ.symm ▸ Finset.mem_univ u
      simpa using hm
    have htoPos_inj_same_bool : ∀ {e₁ e₂ : S.graph.E},
        (S.label e₁).2 = (S.label e₂).2 → toPos e₁ = toPos e₂ → e₁ = e₂ := by
      intro e₁ e₂ hb heq
      dsimp only [toPos] at heq
      by_cases h1 : (S.label e₁).2 = true
      · have h2 : (S.label e₂).2 = true := hb.symm.trans h1
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        exact Subtype.ext_iff.mp heq
      · have h2 : ¬ (S.label e₂).2 = true := hb ▸ h1
        rw [dite_eq_right h1, dite_eq_right h2] at heq
        exact S.graph.rev_injective (Subtype.ext_iff.mp heq)
    have hlabel_s_cut_iff : ∀ e : S.graph.E, S.label e = s_cut → e = f₁ ∨ e = f₂ := by
      intro e he
      have hmem : toPos e ∈ E a₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [toPos]
        split_ifs <;> simp [S.label_rev, he, a₀]
      rw [hEa₀, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl (htoPos_inj_same_bool (congrArg Prod.snd he) h1)
      · exact Or.inr (htoPos_inj_same_bool
          ((congrArg Prod.snd he).trans (congrArg Prod.snd hlabel)) h2)
    have hinter : inLabels S x₀ ∩ inLabels S x₁ = {s_cut} := by
      ext s
      rw [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hs₀, hs₁⟩ ↦ ?_, fun hs ↦ ?_⟩
      · rw [mem_inLabels_iff] at hs₀ hs₁
        obtain ⟨e₀, ht₀, hl₀⟩ := hs₀
        obtain ⟨e₁, ht₁, hl₁⟩ := hs₁
        have he_ne : e₀ ≠ e₁ := fun h ↦ htgt_ne (ht₀.symm.trans (h ▸ ht₁))
        have hb01 : (S.label e₀).2 = (S.label e₁).2 := by rw [hl₀, hl₁]
        have hp01_ne : toPos e₀ ≠ toPos e₁ := fun h ↦ he_ne (htoPos_inj_same_bool hb01 h)
        by_cases ha : s.1 = a₀
        · by_cases hbs : s.2 = s_cut.2
          · exact Prod.ext ha hbs
          · exfalso
            have hrev0 : S.label (S.graph.rev e₀) = s_cut := by
              rw [S.label_rev, hl₀]
              refine Prod.ext ha ?_
              revert hbs; cases s.2 <;> cases s_cut.2 <;> simp
            have hrev1 : S.label (S.graph.rev e₁) = s_cut := by
              rw [S.label_rev, hl₁, ← hl₀, ← S.label_rev, hrev0]
            have hsrc_rev0 : S.graph.src (S.graph.rev e₀) = S.graph.src f₁ := by
              rcases hlabel_s_cut_iff _ hrev0 with h | h
              · rw [h]
              · rw [h, hsrc]
            have hsrc_rev1 : S.graph.src (S.graph.rev e₁) = S.graph.src f₁ := by
              rcases hlabel_s_cut_iff _ hrev1 with h | h
              · rw [h]
              · rw [h, hsrc]
            rw [S.graph.src_rev, ht₀] at hsrc_rev0
            rw [S.graph.src_rev, ht₁] at hsrc_rev1
            exact htgt_ne (hsrc_rev0.trans hsrc_rev1.symm)
        · exfalso
          have hm0 : toPos e₀ ∈ E s.1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [toPos]; split_ifs <;> simp [S.label_rev, hl₀]
          have hm1 : toPos e₁ ∈ E s.1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [toPos]; split_ifs <;> simp [S.label_rev, hl₁]
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hother s.1 ha)
          rw [hq, Finset.mem_singleton] at hm0 hm1
          exact hp01_ne (hm0.trans hm1.symm)
      · rw [hs]
        exact ⟨mem_inLabels_iff.mpr ⟨f₁, rfl, rfl⟩,
          mem_inLabels_iff.mpr ⟨f₂, rfl, hlabel.symm⟩⟩
    have hcover : ∀ s₁ s₂ : Fin r × Bool, (FreeGroup.wordWhiteheadGraph w₀).Adj s₁ s₂ →
        (s₁ ∈ inLabels S x₀ ∧ s₂ ∈ inLabels S x₀) ∨
        (s₁ ∈ inLabels S x₁ ∧ s₂ ∈ inLabels S x₁) := by
      intro s₁ s₂ hadj
      obtain ⟨u, hu1, hu2⟩ := whiteheadGraph_adj_subset_inLabels hw₀_cyc hword hadj
      rcases hcov_V u with rfl | rfl
      · exact Or.inl ⟨hu1, hu2⟩
      · exact Or.inr ⟨hu1, hu2⟩
    exact hasDisconnectingVertex_of_two_vertex_cover hcover hinter
      (two_le_card_inLabels hw₀_cyc hw₀_ne hword hcore x₀)
      (two_le_card_inLabels hw₀_cyc hw₀_ne hword hcore x₁)

private lemma exists_cut_of_unfolded_ge_two {r : ℕ}
    {w₀ : List (Fin r × Bool)} (hw₀_cyc : FreeGroup.IsCyclicallyReduced w₀) (hw₀_ne : w₀ ≠ [])
    (homit_imp : (∃ a₀ : Fin r, ∀ s : Bool, (a₀, s) ∉ w₀) →
      (FreeGroup.wordWhiteheadGraph w₀).HasDisconnectingVertex) :
    ∀ (k : ℕ) (S : TauCeti.StallingsGraph.{0, 0, 0} (Fin r)),
      Finite S.graph.V →
      Finite S.graph.E →
      Nat.card S.graph.E ≤ k →
      2 ≤ Nat.card S.graph.V →
      (∀ v : S.graph.V, wordInCore S v) →
      S.subgroup S.base = ⊤ →
      Nat.card S.graph.E + 2 ≤ 2 * (Nat.card S.graph.V + r) →
      (∃ p_loop : S.graph.Path S.base S.base, S.word p_loop = w₀) →
      (FreeGroup.wordWhiteheadGraph w₀).HasDisconnectingVertex := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hfinV hfinE hk hV2 hcore htop hedge ⟨p_loop, hword⟩
    by_cases hfold : S.IsFolded
    · exfalso
      let _ : Fintype S.graph.V := Fintype.ofFinite S.graph.V
      rw [Nat.card_eq_fintype_card] at hV2
      obtain ⟨v_other, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) S.base
      obtain ⟨p, _, _⟩ := hcore v_other
      exact hne (eq_base_of_isFolded_of_subgroup_eq_top hfold htop p)
    · rw [S.isFolded_def] at hfold
      push Not at hfold
      obtain ⟨f₁, f₂, hsrc, hlabel, hne⟩ := hfold
      let Q := S.foldAt f₁ f₂ hsrc hlabel
      have hfinVQ : Finite Q.graph.V := inferInstance
      have hfinEQ : Finite Q.graph.E := inferInstance
      have hE_step : Nat.card Q.graph.E + 2 = Nat.card S.graph.E :=
        card_foldAt_darts_add_two S f₁ f₂ hne hsrc hlabel
      have hlt_k : Nat.card Q.graph.E < k := by omega
      let π := S.foldHom f₁ f₂ hsrc hlabel
      have hcoreQ : ∀ v : Q.graph.V, wordInCore Q v :=
        wordInCore_of_surjective_hom π (S.foldHom_mapV_surjective f₁ f₂ hsrc hlabel) hcore
      have htopQ : Q.subgroup Q.base = ⊤ :=
        (S.foldAt_subgroup_base f₁ f₂ hsrc hlabel).trans htop
      have hloopQ : ∃ q_loop : Q.graph.Path Q.base Q.base, Q.word q_loop = w₀ :=
        ⟨homMapPathCast π π.map_base π.map_base p_loop, by rw [homMapPathCast_word, hword]⟩
      rcases card_foldAt_vertices_cases S f₁ f₂ hsrc hlabel with
        ⟨_, hV_same⟩ | ⟨htgt_ne, hV_dec⟩
      · change Nat.card Q.graph.V = Nat.card S.graph.V at hV_same
        exact ih (Nat.card Q.graph.E) hlt_k Q hfinVQ hfinEQ le_rfl (by omega) hcoreQ htopQ
          (by omega) hloopQ
      · change Nat.card Q.graph.V + 1 = Nat.card S.graph.V at hV_dec
        by_cases hV3 : 3 ≤ Nat.card S.graph.V
        · exact ih (Nat.card Q.graph.E) hlt_k Q hfinVQ hfinEQ le_rfl (by omega) hcoreQ htopQ
            (by omega) hloopQ
        · have hV_eq2 : Nat.card S.graph.V = 2 := by omega
          exact subcaseTwoVertices_nonparallel S hV_eq2 hedge hne hsrc hlabel htgt_ne
            hcore hw₀_cyc hw₀_ne hword homit_imp

end WhiteheadCutVertexProof

/-- For `2 ≤ r` and any free basis `b : FreeGroupBasis (Fin r) G`, if `w : G` is a simple element
(belongs to some proper free factor of `G`), then `b.whiteheadGraph w` contains a disconnecting
vertex. -/
theorem hasDisconnectingVertex_whiteheadGraph_of_isSimpleElement {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) {w : G} (hw : Group.IsSimpleElement w) :
    (b.whiteheadGraph w).HasDisconnectingVertex := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  let x : FreeGroup (Fin r) := b.repr w
  have hx : Group.IsSimpleElement x := b.repr.isSimpleElement_map_iff.mpr hw
  let w₀ : List (Fin r × Bool) := FreeGroup.reduceCyclically x.toWord
  have hwg_eq : b.whiteheadGraph w = FreeGroup.wordWhiteheadGraph w₀ := by
    rw [b.whiteheadGraph_eq_wordWhiteheadGraph, ← FreeGroup.wordWhiteheadGraph_reduceCyclically]
  have homit_imp : (∃ a₀ : Fin r, ∀ s : Bool, (a₀, s) ∉ w₀) →
      (FreeGroup.wordWhiteheadGraph w₀).HasDisconnectingVertex := by
    rintro ⟨a₀, ha₀⟩
    rw [← hwg_eq]
    exact b.hasDisconnectingVertex_whiteheadGraph_of_not_mem_reduceCyclically hcard ha₀
  by_cases hw₀_nil : w₀ = []
  · exact hwg_eq.symm ▸ homit_imp ⟨⟨0, by omega⟩, fun s h ↦ by simp [hw₀_nil] at h⟩
  · have hw₀_cyc : FreeGroup.IsCyclicallyReduced w₀ :=
      FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
    have hw₀_red : FreeGroup.IsReduced w₀ := hw₀_cyc.isReduced
    let x₀ : FreeGroup (Fin r) := FreeGroup.mk w₀
    have hx₀_toWord : x₀.toWord = w₀ := by
      rw [FreeGroup.toWord_mk, hw₀_red.reduce_eq]
    have hx₀_eq : (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord))⁻¹ * x *
        FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord) = x₀ :=
      inv_conjugator_mul_reduceCyclically x
    have hx₀_simp : Group.IsSimpleElement x₀ := by
      have h := (Group.isSimpleElement_conj_iff
        (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord))⁻¹ x).mpr hx
      rwa [inv_inv, hx₀_eq] at h
    obtain ⟨Φ, i₀, homit_Φ⟩ := exists_omitted_gen_in_simple_element hx₀_simp
    let c : FreeGroup (Fin r) :=
      (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (Φ x₀).toWord))⁻¹
    let Ψ : MulAut (FreeGroup (Fin r)) := Φ.trans (MulAut.conj c)
    let H : Subgroup (FreeGroup (Fin r)) :=
      Subgroup.closure ((FreeGroup.of : Fin r → FreeGroup (Fin r)) '' {j : Fin r | j ≠ i₀})
    have hΨx₀_mem : Ψ x₀ ∈ H := by
      change c * Φ x₀ * c⁻¹ ∈ H
      dsimp only [c]
      rw [inv_inv, inv_conjugator_mul_reduceCyclically]
      exact mk_mem_closure_ne_of_not_mem i₀ homit_Φ
    let K : Subgroup (FreeGroup (Fin r)) := H.map Ψ.symm.toMonoidHom
    have hx₀_mem_K : x₀ ∈ K := ⟨Ψ x₀, hΨx₀_mem, Ψ.symm_apply_apply x₀⟩
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hmem : FreeGroup.of i₀ ∈ H := by
        have : Ψ.symm (FreeGroup.of i₀) ∈ K := htop ▸ Subgroup.mem_top _
        rcases this with ⟨h, hh, heq⟩
        exact Ψ.symm.injective heq ▸ hh
      exact not_mem_toWord_of_mem_closure_ne i₀ hmem true (by simp)
    let filt := (List.finRange r).filter fun j : Fin r ↦ decide (j ≠ i₀)
    have hfilt_nd : filt.Nodup := (List.nodup_finRange r).filter _
    have hfilt_len : filt.length = r - 1 := by
      rw [← List.toFinset_card_of_nodup hfilt_nd]
      have htf : filt.toFinset = (Finset.univ : Finset (Fin r)).erase i₀ := by
        ext j; simp [filt, Finset.mem_erase]
      rw [htf, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    let gensK : List (List (Fin r × Bool)) := filt.map fun j ↦ (Ψ.symm (FreeGroup.of j)).toWord
    have hgensK : ∀ L ∈ gensK, L ≠ [] ∧ FreeGroup.IsReduced L := by
      intro L hL
      rcases List.mem_map.mp hL with ⟨j, _, rfl⟩
      refine ⟨fun hnil ↦ ?_, FreeGroup.isReduced_toWord⟩
      have h1 : Ψ.symm (FreeGroup.of j) = 1 := by
        rw [← FreeGroup.mk_toWord (x := Ψ.symm (FreeGroup.of j)), hnil, ← FreeGroup.one_eq_mk]
      exact FreeGroup.of_ne_one j (Ψ.symm.injective (h1.trans (map_one Ψ.symm).symm))
    let F_K := TauCeti.StallingsGraph.flower gensK
    let Γ_K := TauCeti.StallingsGraph.foldedFlower gensK
    have hseq_K : TauCeti.StallingsGraph.FoldSequence F_K Γ_K :=
      TauCeti.StallingsGraph.flower_foldSequence gensK
    have hfinV_K : Finite Γ_K.graph.V := hseq_K.finite_V
    have hfinE_K : Finite Γ_K.graph.E := hseq_K.finite_E
    have hfold_K : Γ_K.IsFolded := TauCeti.StallingsGraph.foldedFlower_isFolded gensK
    obtain ⟨f_K, hsurjV_K, _⟩ := hseq_K.exists_surjective_hom
    have hcore_K : ∀ v : Γ_K.graph.V, wordInCore Γ_K v :=
      wordInCore_of_surjective_hom f_K hsurjV_K (wordInCore_flower gensK hgensK)
    have hsub_K : Γ_K.subgroup Γ_K.base = K := by
      rw [hseq_K.subgroup_base, TauCeti.StallingsGraph.flower_subgroup]
      dsimp only [K, H]
      rw [MonoidHom.map_closure, Set.image_image]
      congr 1
      ext g
      simp only [Set.mem_image, gensK, List.mem_map, filt, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨w', ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (FreeGroup.mk_toWord (x := Ψ.symm (FreeGroup.of j))).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(Ψ.symm (FreeGroup.of j)).toWord, ⟨j, hj, rfl⟩,
          FreeGroup.mk_toWord (x := Ψ.symm (FreeGroup.of j))⟩
    have hedge_K : Nat.card Γ_K.graph.E + 4 ≤ 2 * (Nat.card Γ_K.graph.V + r) := by
      have heul_F := card_flower_euler gensK (fun L hL ↦ (hgensK L hL).1)
      have heul_seq := card_foldSequence_euler hseq_K
      have hlen_gensK : gensK.length = r - 1 := by simp [gensK, hfilt_len]
      change Nat.card F_K.graph.E + 2 = 2 * (Nat.card F_K.graph.V + gensK.length) at heul_F
      omega
    obtain ⟨p_K, hred_pK, hread_pK⟩ :=
      Γ_K.mem_subgroup_iff_exists_reduced_path.mp (hsub_K.symm ▸ hx₀_mem_K)
    have hword_pK : Γ_K.word p_K = w₀ := by
      have htw := hfold_K.toWord_read_eq_word Γ_K p_K hred_pK
      rw [hread_pK, hx₀_toWord] at htw
      exact htw.symm
    by_cases hV_K1 : Nat.card Γ_K.graph.V ≤ 1
    · have hex_miss : ∃ a₀ : Fin r, ∀ e : Γ_K.graph.E, (Γ_K.label e).1 ≠ a₀ := by
        by_contra! hall
        apply hK_ne_top
        rw [← hsub_K, eq_top_iff]
        let _ : Fintype Γ_K.graph.V := Fintype.ofFinite Γ_K.graph.V
        rw [Nat.card_eq_fintype_card] at hV_K1
        have hv_eq : ∀ v : Γ_K.graph.V, v = Γ_K.base := fun v ↦
          Fintype.card_le_one_iff.mp hV_K1 v Γ_K.base
        have h_all : ∀ g : FreeGroup (Fin r), g ∈ Γ_K.subgroup Γ_K.base := by
          intro g
          induction g using FreeGroup.induction_on with
          | one => exact Subgroup.one_mem _
          | of a =>
            obtain ⟨e₀, he₀⟩ := hall a
            let e_pos : Γ_K.graph.E := if (Γ_K.label e₀).2 then e₀ else Γ_K.graph.rev e₀
            have hl_pos : Γ_K.label e_pos = (a, true) := by
              dsimp only [e_pos]
              split_ifs with hb
              · exact Prod.ext he₀ hb
              · rw [Γ_K.label_rev]
                cases hb' : (Γ_K.label e₀).2
                · exact Prod.ext he₀ rfl
                · exact (hb hb').elim
            let hom_a : Quiver.Hom Γ_K.base Γ_K.base :=
              ⟨e_pos, hv_eq _, hv_eq _⟩
            exact Γ_K.mem_subgroup_iff.mpr ⟨hom_a.toPath, by rw [Γ_K.read_toPath, hl_pos]; rfl⟩
          | inv_of _ ha => exact Subgroup.inv_mem _ ha
          | mul _ _ ihu ihv => exact Subgroup.mul_mem _ ihu ihv
        exact fun g _ ↦ h_all g
      obtain ⟨a₀, ha₀⟩ := hex_miss
      rw [hwg_eq]
      exact homit_imp ⟨a₀, fun s hs ↦ not_mem_word_of_no_dart p_K ha₀ s (hword_pK ▸ hs)⟩
    · have hV_K2 : 2 ≤ Nat.card Γ_K.graph.V := by omega
      let y : FreeGroup (Fin r) := Ψ.symm (FreeGroup.of i₀)
      have hy_ne1 : y ≠ 1 := fun hy1 ↦
        FreeGroup.of_ne_one i₀ (Ψ.symm.injective (hy1.trans (map_one Ψ.symm).symm))
      have hy_ne_nil : y.toWord ≠ [] := fun hnil ↦
        hy_ne1 (by rw [← FreeGroup.mk_toWord (x := y), hnil, ← FreeGroup.one_eq_mk])
      cases hy_w : y.toWord with
      | nil => exact (hy_ne_nil hy_w).elim
      | cons sy resty =>
        have hy_red : FreeGroup.IsReduced (sy :: resty) := hy_w ▸ FreeGroup.isReduced_toWord
        let Γ₁ := attachPetal Γ_K sy resty
        let _ : Fintype Γ_K.graph.V := Fintype.ofFinite Γ_K.graph.V
        let _ : Fintype Γ_K.graph.E := Fintype.ofFinite Γ_K.graph.E
        have hfinV₁ : Finite Γ₁.graph.V :=
          inferInstanceAs (Finite (Γ_K.graph.V ⊕ Fin resty.length))
        have hfinE₁ : Finite Γ₁.graph.E :=
          inferInstanceAs (Finite (Γ_K.graph.E ⊕ (Fin (sy :: resty).length × Bool)))
        have hcardV₁ : Nat.card Γ₁.graph.V = Nat.card Γ_K.graph.V + resty.length := by
          change Nat.card (Γ_K.graph.V ⊕ Fin resty.length) = _
          rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
            Fintype.card_fin]
        have hcardE₁ : Nat.card Γ₁.graph.E = Nat.card Γ_K.graph.E + (resty.length + 1) * 2 := by
          change Nat.card (Γ_K.graph.E ⊕ (Fin (sy :: resty).length × Bool)) = _
          rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          rfl
        let inlH := attachPetalInlHom Γ_K sy resty
        let flwH := attachPetalFlowerHom Γ_K sy resty
        have hcore_flw := wordInCore_flower [sy :: resty]
          (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨List.cons_ne_nil _ _, hy_red⟩)
        have hcore₁ : ∀ v : Γ₁.graph.V, wordInCore Γ₁ v := by
          rintro (u | k)
          · obtain ⟨p, q, hred⟩ := hcore_K u
            let p' := homMapPathCast inlH inlH.map_base (rfl : inlH.graphHom.mapV u = Sum.inl u) p
            let q' := homMapPathCast inlH (rfl : inlH.graphHom.mapV u = Sum.inl u) inlH.map_base q
            have hwp : Γ₁.word p' = Γ_K.word p := homMapPathCast_word inlH _ _ p
            have hwq : Γ₁.word q' = Γ_K.word q := homMapPathCast_word inlH _ _ q
            refine ⟨p', q', ?_⟩
            change FreeGroup.IsReduced (Γ₁.word p' ++ Γ₁.word q')
            rw [hwp, hwq]
            exact hred
          · let fv : (TauCeti.StallingsGraph.flower [sy :: resty]).graph.V :=
              some ⟨⟨0, by simp⟩, ⟨k.1, by simp [k.2]⟩⟩
            obtain ⟨p, q, hred⟩ := hcore_flw fv
            have hfv : flwH.graphHom.mapV fv = Sum.inr k := rfl
            let p' := homMapPathCast flwH flwH.map_base hfv p
            let q' := homMapPathCast flwH hfv flwH.map_base q
            have hwp : Γ₁.word p' = (TauCeti.StallingsGraph.flower [sy :: resty]).word p :=
              homMapPathCast_word flwH _ _ p
            have hwq : Γ₁.word q' = (TauCeti.StallingsGraph.flower [sy :: resty]).word q :=
              homMapPathCast_word flwH _ _ q
            refine ⟨p', q', ?_⟩
            change FreeGroup.IsReduced (Γ₁.word p' ++ Γ₁.word q')
            rw [hwp, hwq]
            exact hred
        have htop₁ : Γ₁.subgroup Γ₁.base = ⊤ := by
          refine eq_top_iff.mpr fun g _ ↦ ?_
          have hK_le : K ≤ Γ₁.subgroup Γ₁.base := hsub_K ▸ inlH.subgroup_le
          have hy_mem : y ∈ Γ₁.subgroup Γ₁.base := by
            let idx0 : Fin [sy :: resty].length := ⟨0, by simp⟩
            have hm := TauCeti.StallingsGraph.mk_mem_flower_subgroup [sy :: resty] idx0
            have hmk_y : FreeGroup.mk ([sy :: resty][idx0]) = y := by
              simp only [idx0, Fin.getElem_fin, List.getElem_cons_zero, ← hy_w, FreeGroup.mk_toWord]
            rw [hmk_y] at hm
            exact flwH.subgroup_le hm
          have h_all : ∀ z : FreeGroup (Fin r), Ψ.symm z ∈ Γ₁.subgroup Γ₁.base := by
            intro z
            induction z using FreeGroup.induction_on with
            | one => rw [map_one]; exact Subgroup.one_mem _
            | of j =>
              by_cases hj : j = i₀
              · rw [hj]; exact hy_mem
              · exact hK_le ⟨FreeGroup.of j, Subgroup.subset_closure ⟨j, hj, rfl⟩, rfl⟩
            | inv_of _ hj => rw [map_inv]; exact Subgroup.inv_mem _ hj
            | mul _ _ ihu ihv => rw [map_mul]; exact Subgroup.mul_mem _ ihu ihv
          rw [← Ψ.symm_apply_apply g]
          exact h_all (Ψ g)
        have hloop₁ : ∃ p₁ : Γ₁.graph.Path Γ₁.base Γ₁.base, Γ₁.word p₁ = w₀ :=
          ⟨homMapPathCast inlH inlH.map_base inlH.map_base p_K,
            (homMapPathCast_word inlH inlH.map_base inlH.map_base p_K).trans hword_pK⟩
        rw [hwg_eq]
        exact exists_cut_of_unfolded_ge_two hw₀_cyc hw₀_nil homit_imp (Nat.card Γ₁.graph.E) Γ₁
          hfinV₁ hfinE₁ le_rfl (by omega) hcore₁ htop₁ (by omega) hloop₁

end Papers.arxiv_2408_13449

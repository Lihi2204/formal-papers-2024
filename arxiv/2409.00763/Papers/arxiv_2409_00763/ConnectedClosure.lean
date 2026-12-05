module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lyons, McCabe Olsen,
   "Self-Reachable Chip Configurations on Trees", arXiv:2409.00763 (v1),
   https://arxiv.org/abs/2409.00763v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2409_00763.FiringSequences

import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Connected-Graph Self-Reachability Closure and Leaf Lifting (`arXiv:2409.00763v1`)

This module formalizes the connected-graph self-reachability closure results of Section 4
(`srcfireeachvertexonce`, `closureofsrcs`, `srcequivalencerelation`,
`everyvertexcaneventuallyfire`), together with leaf deletion, leaf configuration extension, and
leaf firing-sequence lifting for inductive arguments on trees, from Benjamin Lyons and McCabe Olsen,
*Self-Reachable Chip Configurations on Trees*, `arXiv:2409.00763v1`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_00763.exists_legalFiringSeq_count_eq_one`,
  `Papers.arxiv_2409_00763.exists_legalFiringSeq_count_eq_one_head`
- `Papers.arxiv_2409_00763.reachable_of_fire_isSelfReachable`,
  `Papers.arxiv_2409_00763.isSelfReachable_fire`,
  `Papers.arxiv_2409_00763.isSelfReachable_of_mem_reachableConfigs`,
  `Papers.arxiv_2409_00763.reachable_symm_of_isSelfReachable`,
  `Papers.arxiv_2409_00763.closure_of_isSelfReachable`
- `Papers.arxiv_2409_00763.equivalence_selfReachableFinset`,
  `Papers.arxiv_2409_00763.selfReachableSetoid`,
  `Papers.arxiv_2409_00763.rel_selfReachableSetoid_iff`
- `Papers.arxiv_2409_00763.exists_reachable_isLegalFiring`
- `Papers.arxiv_2409_00763.isTree_induce_compl_of_degree_eq_one`,
  `Papers.arxiv_2409_00763.exists_leaf_adj_and_isTree_induce`
- `Papers.arxiv_2409_00763.extendLeafConfig`, `Papers.arxiv_2409_00763.sum_extendLeafConfig`,
  `Papers.arxiv_2409_00763.extendLeafConfig_inj_iff`
- `Papers.arxiv_2409_00763.exists_liftLeafSeq_reachable`,
  `Papers.arxiv_2409_00763.fire_leaf_extendLeafConfig`,
  `Papers.arxiv_2409_00763.fireSeq_replicate_leaf`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.00763v1`), Section 4
(`\label{Sec:self}` connected-graph results):
- `\label{srcfireeachvertexonce}` (`lines 543–551`):
  `exists_legalFiringSeq_count_eq_one`, `exists_legalFiringSeq_count_eq_one_head`.
- `\label{closureofsrcs}` (`lines 656–669`): `reachable_of_fire_isSelfReachable`,
  `isSelfReachable_fire`, `isSelfReachable_of_mem_reachableConfigs`,
  `reachable_symm_of_isSelfReachable`, `closure_of_isSelfReachable`.
- `\label{srcequivalencerelation}` (`lines 762–764`): `equivalence_selfReachableFinset`,
  `selfReachableSetoid`.
- `\label{everyvertexcaneventuallyfire}` (`lines 1009–1011`): `exists_reachable_isLegalFiring`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00763

open SimpleGraph

/-! ### 1. Connected-Graph Self-Reachability Closure (Section 4) -/

section ConnectedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem list_split_first_mem {α : Type*} {x : α} :
    ∀ l : List α, x ∈ l → ∃ p q : List α, l = p ++ x :: q ∧ x ∉ p
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    classical
    by_cases hy : x = y
    · subst hy
      exact ⟨[], ys, rfl, List.not_mem_nil⟩
    · have hmem : x ∈ ys := (List.mem_cons.mp h).resolve_left hy
      obtain ⟨p, q, rfl, hp⟩ := list_split_first_mem ys hmem
      exact ⟨y :: p, q, rfl, fun hx ↦ (List.mem_cons.mp hx).elim hy hp⟩

/-- Every self-reachable configuration `s` on a connected simple graph `G` admits a legal firing
sequence that fires every vertex of `G` with multiplicity `1`. -/
theorem exists_legalFiringSeq_count_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) :
    ∃ Φ : List V, G.IsLegalFiringSeq s Φ ∧ ∀ v : V, Φ.count v = 1 := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨seq0, hseq0_ne, hseq0_leg, hseq0_eq⟩ := (isSelfReachable_iff G).mp hs
  suffices h : ∀ (n : ℕ) (seq : List V), seq.length ≤ n → seq ≠ [] →
      G.IsLegalFiringSeq s seq → G.fireSeq seq s = s →
      ∃ Φ : List V, G.IsLegalFiringSeq s Φ ∧ ∀ v : V, Φ.count v = 1 from
    h seq0.length seq0 le_rfl hseq0_ne hseq0_leg hseq0_eq
  intro n
  induction n with
  | zero =>
    intro seq hlen hne_list
    cases seq with
    | nil => exact absurd rfl hne_list
    | cons _ _ => simp at hlen
  | succ _ ih =>
    intro seq hlen hne_list hleg heq
    by_cases hall : ∀ v : V, v ∈ seq
    · by_cases hall1 : ∀ v : V, seq.count v = 1
      · exact ⟨seq, hleg, hall1⟩
      · obtain ⟨hred_leg, hred_eq⟩ := eraseFirstOccurrences_legal_and_fireSeq_eq G hleg hall
        have hlen_er : (eraseFirstOccurrences seq).length < seq.length := by
          rw [length_eraseFirstOccurrences]
          have hpos : 0 < seq.toFinset.card := by
            obtain ⟨v₀⟩ := hne
            exact Finset.card_pos.mpr ⟨v₀, List.mem_toFinset.mpr (hall v₀)⟩
          have hle : seq.toFinset.card ≤ seq.length := by
            simpa using List.toFinset_card_le seq
          omega
        have hne_er : eraseFirstOccurrences seq ≠ [] := by
          push Not at hall1
          obtain ⟨v, hv⟩ := hall1
          have hv1 : 1 ≤ seq.count v := List.count_pos_iff.mpr (hall v)
          have hv2 : 2 ≤ seq.count v := by omega
          intro hemp
          have hmem : v ∈ eraseFirstOccurrences seq := mem_eraseFirstOccurrences_iff.mpr hv2
          rw [hemp] at hmem
          simp at hmem
        exact ih (eraseFirstOccurrences seq) (by omega) hne_er hred_leg (hred_eq.symm.trans heq)
    · exfalso
      push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hstep : ∀ {a b : V}, G.Adj a b → a ∉ seq → b ∉ seq := by
        intro a b hadj ha hb
        have hcast := congr_fun hleg.coe_fireSeq_eq_fireSeqInt a
        rw [heq, G.fireSeqInt_def, Pi.sub_apply, G.lapMatrix_mulVec_apply'] at hcast
        have hca : firingVector seq a = 0 := by
          rw [firingVector_apply, List.count_eq_zero.mpr ha, Nat.cast_zero]
        have hsum_pos : 0 < ∑ u ∈ G.neighborFinset a, firingVector seq u := by
          have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj
          have hpos_b : 0 < firingVector seq b := by
            rw [firingVector_apply]
            exact_mod_cast List.count_pos_iff.mpr hb
          exact Finset.sum_pos' (fun u _ ↦ Int.natCast_nonneg _) ⟨b, hb_mem, hpos_b⟩
        have hsum_zero : ∑ u ∈ G.neighborFinset a, (firingVector seq a - firingVector seq u) =
            -(∑ u ∈ G.neighborFinset a, firingVector seq u) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hca, zero_sub]
        omega
      have hzero : ∀ w : V, w ∉ seq := by
        intro w
        obtain ⟨p⟩ := hconn v₀ w
        suffices ∀ {x y : V} (q : G.Walk x y), x ∉ seq → y ∉ seq from this p hv₀
        intro x y q hx
        induction q with
        | nil => exact hx
        | cons hadj _ ih_p => exact ih_p (hstep hadj hx)
      exact hne_list (List.eq_nil_iff_forall_not_mem.mpr hzero)

/-- For any self-reachable configuration `s` on a connected simple graph `G` and any legally
fireable vertex `u`, there exists a legal firing sequence starting with `u` that fires every vertex
of `G` exactly once. -/
theorem exists_legalFiringSeq_count_eq_one_head (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) {u : V}
    (hu : G.IsLegalFiring s u) :
    ∃ tail : List V,
      G.IsLegalFiringSeq s (u :: tail) ∧
      (∀ v : V, (u :: tail).count v = 1) ∧
      G.fireSeq (u :: tail) s = s := by
  obtain ⟨Ψ, hΨ_leg, hΨ_cnt⟩ := exists_legalFiringSeq_count_eq_one G hconn hs
  have hu_mem : u ∈ Ψ := List.count_pos_iff.mp (by rw [hΨ_cnt u]; exact Nat.one_pos)
  obtain ⟨p, q, hΨ_eq, hu_notin_p⟩ := list_split_first_mem Ψ hu_mem
  have hleg_split : G.IsLegalFiringSeq s p ∧ G.IsLegalFiringSeq (G.fireSeq p s) (u :: q) := by
    rwa [hΨ_eq, G.isLegalFiringSeq_append] at hΨ_leg
  have hu_leg_seq : G.IsLegalFiringSeq s [u] := ⟨hu, trivial⟩
  have hdisj : List.Disjoint [u] p := by
    intro v hv hvp
    rw [List.mem_singleton] at hv
    exact hu_notin_p (hv ▸ hvp)
  obtain ⟨hup_leg_raw, hp_u_leg⟩ :=
    isLegalFiringSeq_append_and_symm_of_disjoint G hu_leg_seq hleg_split.1 hdisj
  have hup_leg : G.IsLegalFiringSeq s (u :: p) := by simpa using hup_leg_raw
  have heq_prefix : G.fireSeq (u :: p) s = G.fireSeq (p ++ [u]) s := by
    refine fireSeq_eq_of_count_eq G hup_leg hp_u_leg fun v ↦ ?_
    simp [List.count_cons, List.count_append]
  have hq_leg_from_pu : G.IsLegalFiringSeq (G.fireSeq (p ++ [u]) s) q := by
    rw [G.fireSeq_append, G.fireSeq_cons, G.fireSeq_nil]
    exact ((G.isLegalFiringSeq_cons _ _ _).mp hleg_split.2).2
  have hq_leg_from_up : G.IsLegalFiringSeq (G.fireSeq (u :: p) s) q := by
    rwa [heq_prefix]
  have hfull_leg : G.IsLegalFiringSeq s (u :: (p ++ q)) := by
    rw [← List.cons_append, G.isLegalFiringSeq_append]
    exact ⟨hup_leg, hq_leg_from_up⟩
  have hfull_cnt : ∀ v : V, (u :: (p ++ q)).count v = 1 := by
    intro v
    have hcnt : (u :: (p ++ q)).count v = Ψ.count v := by
      rw [hΨ_eq]
      simp [List.count_cons, List.count_append]
      omega
    exact hcnt.trans (hΨ_cnt v)
  exact ⟨p ++ q, hfull_leg, hfull_cnt, fireSeq_eq_self_of_count_eq_one G hfull_leg hfull_cnt⟩

/-- If `s` is self-reachable on a connected graph `G` and `u` can legally fire from `s`, then `s` is
reachable from `G.fire s u` via a nonempty legal firing sequence. -/
theorem reachable_of_fire_isSelfReachable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) {u : V}
    (hu : G.IsLegalFiring s u) :
    s ∈ G.reachableConfigs (G.fire s u) := by
  by_cases hsub : Subsingleton V
  · have hfire : G.fire s u = s := by
      ext w
      rw [Subsingleton.elim w u, G.fire_apply_self]
      have hdeg : G.degree u = 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact ((G.mem_neighborFinset u x).mp hx).ne (Subsingleton.elim u x)
      rw [hdeg, Nat.sub_zero]
    rwa [hfire]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨tail, hleg, hcnt, heq⟩ :=
      exists_legalFiringSeq_count_eq_one_head G hconn hs hu
    have htail_ne : tail ≠ [] := by
      intro hemp
      obtain ⟨w, hw⟩ := exists_ne u
      have := hcnt w
      rw [hemp, List.count_cons_of_ne hw.symm, List.count_nil] at this
      omega
    rw [G.isLegalFiringSeq_cons] at hleg
    rw [G.fireSeq_cons] at heq
    exact ⟨tail, htail_ne, hleg.2, heq⟩

/-- If `s` is self-reachable on a connected graph `G` and `u` can legally fire from `s`, then
`G.fire s u` is self-reachable on `G`. -/
theorem isSelfReachable_fire {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) {u : V}
    (hu : G.IsLegalFiring s u) :
    IsSelfReachable G (G.fire s u) :=
  G.mem_reachableConfigs_trans
    (reachable_of_fire_isSelfReachable hconn hs hu) (G.fire_mem_reachableConfigs hu)

private theorem isSelfReachable_and_symm_of_legalSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) {Φ : List V}
    (hΦ : G.IsLegalFiringSeq s Φ) :
    IsSelfReachable G (G.fireSeq Φ s) ∧
      (Φ ≠ [] → s ∈ G.reachableConfigs (G.fireSeq Φ s)) := by
  induction Φ generalizing s with
  | nil => exact ⟨hs, fun h ↦ absurd rfl h⟩
  | cons u rest ih =>
    rw [G.isLegalFiringSeq_cons] at hΦ
    have hfire_sr : IsSelfReachable G (G.fire s u) := isSelfReachable_fire hconn hs hΦ.1
    have hreach_u : s ∈ G.reachableConfigs (G.fire s u) :=
      reachable_of_fire_isSelfReachable hconn hs hΦ.1
    obtain ⟨hrest_sr, hrest_symm⟩ := ih hfire_sr hΦ.2
    refine ⟨hrest_sr, fun _ ↦ ?_⟩
    cases rest with
    | nil => exact hreach_u
    | cons v rest' =>
      exact G.mem_reachableConfigs_trans (hrest_symm (List.cons_ne_nil v rest')) hreach_u

/-- Every configuration reachable from a self-reachable configuration on a connected graph `G` is
itself self-reachable. -/
theorem isSelfReachable_of_mem_reachableConfigs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s c : V → ℕ} (hs : IsSelfReachable G s)
    (hc : c ∈ G.reachableConfigs s) :
    IsSelfReachable G c := by
  obtain ⟨Φ, -, hleg, rfl⟩ := hc
  exact (isSelfReachable_and_symm_of_legalSeq hconn hs hleg).1

/-- Reachability from a self-reachable configuration on a connected graph `G` is symmetric. -/
theorem reachable_symm_of_isSelfReachable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s c : V → ℕ} (hs : IsSelfReachable G s)
    (hc : c ∈ G.reachableConfigs s) :
    s ∈ G.reachableConfigs c := by
  obtain ⟨Φ, hne, hleg, rfl⟩ := hc
  exact (isSelfReachable_and_symm_of_legalSeq hconn hs hleg).2 hne

/-- Combined four-part closure and symmetry statement for self-reachable configurations on a
connected simple graph `G`. -/
theorem closure_of_isSelfReachable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) {u : V}
    (hu : G.IsLegalFiring s u) :
    s ∈ G.reachableConfigs (G.fire s u) ∧
      IsSelfReachable G (G.fire s u) ∧
      (∀ c ∈ G.reachableConfigs s, IsSelfReachable G c) ∧
      (∀ c ∈ G.reachableConfigs s, s ∈ G.reachableConfigs c) :=
  ⟨reachable_of_fire_isSelfReachable hconn hs hu,
    isSelfReachable_fire hconn hs hu,
    fun _ hc ↦ isSelfReachable_of_mem_reachableConfigs hconn hs hc,
    fun _ hc ↦ reachable_symm_of_isSelfReachable hconn hs hc⟩

/-- Reachability defines an equivalence relation on `selfReachableFinset G ℓ` for any connected
finite simple graph `G`. -/
theorem equivalence_selfReachableFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (ℓ : ℕ) :
    Equivalence (fun s₁ s₂ : selfReachableFinset G ℓ ↦ s₁.1 ∈ G.reachableConfigs s₂.1) where
  refl x := ((mem_selfReachableFinset_iff G).mp x.2).1
  symm {_ y} h := reachable_symm_of_isSelfReachable hconn
    ((mem_selfReachableFinset_iff G).mp y.2).1 h
  trans h₁₂ h₂₃ := G.mem_reachableConfigs_trans h₂₃ h₁₂

/-- The reachability setoid on `selfReachableFinset G ℓ` for a connected finite simple graph `G`. -/
def selfReachableSetoid (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (ℓ : ℕ) : Setoid (selfReachableFinset G ℓ) where
  r s₁ s₂ := s₁.1 ∈ G.reachableConfigs s₂.1
  iseqv := equivalence_selfReachableFinset G hconn ℓ

@[simp]
theorem rel_selfReachableSetoid_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (ℓ : ℕ) (s₁ s₂ : selfReachableFinset G ℓ) :
    (selfReachableSetoid G hconn ℓ) s₁ s₂ ↔ s₁.1 ∈ G.reachableConfigs s₂.1 := Iff.rfl

/-- Every vertex of a connected simple graph can legally fire from some configuration reachable from
a given self-reachable configuration `s`. -/
theorem exists_reachable_isLegalFiring {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {s : V → ℕ} (hs : IsSelfReachable G s) (v : V) :
    ∃ c ∈ G.reachableConfigs s, G.IsLegalFiring c v := by
  obtain ⟨Φ, hΦ_leg, hΦ_cnt⟩ := exists_legalFiringSeq_count_eq_one G hconn hs
  have hv_mem : v ∈ Φ := List.count_pos_iff.mp (by rw [hΦ_cnt v]; exact Nat.one_pos)
  obtain ⟨p, q, hΦ_eq, -⟩ := list_split_first_mem Φ hv_mem
  have hsplit : G.IsLegalFiringSeq s p ∧ G.IsLegalFiringSeq (G.fireSeq p s) (v :: q) := by
    rwa [hΦ_eq, G.isLegalFiringSeq_append] at hΦ_leg
  have hv_leg : G.IsLegalFiring (G.fireSeq p s) v :=
    ((G.isLegalFiringSeq_cons _ _ _).mp hsplit.2).1
  cases p with
  | nil =>
    rw [G.fireSeq_nil] at hv_leg
    exact ⟨s, hs, hv_leg⟩
  | cons a p' =>
    exact ⟨G.fireSeq (a :: p') s, ⟨a :: p', List.cons_ne_nil a p', hsplit.1, rfl⟩, hv_leg⟩

end ConnectedGraph

/-! ### 2. Leaf Deletion, Leaf Configuration Extension, and Leaf Sequence Lifting -/

section LeafLifting

/-- Deleting a degree-1 vertex from a finite tree leaves an induced tree on the complementary
vertex set. -/
theorem isTree_induce_compl_of_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} (hdeg : T.degree u = 1) :
    (T.induce ({u}ᶜ : Set V)).IsTree := by
  obtain ⟨v, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  set T' : SimpleGraph ↥({u}ᶜ : Set V) := T.induce ({u}ᶜ : Set V)
  have hacyc : T'.IsAcyclic :=
    hT.isAcyclic.comap (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom
      (Embedding.induce (G := T) ({u}ᶜ : Set V)).injective
  have hsub_nb : Subsingleton ↥(T.neighborSet u) :=
    ⟨fun x y ↦ Subtype.ext ((huniq x.1 x.2).trans (huniq y.1 y.2).symm)⟩
  have hsub_cc : Subsingleton T'.ConnectedComponent :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT u).symm.injective.subsingleton
  have hconn : T'.Connected :=
    { preconnected := fun x y ↦
        ConnectedComponent.exact (Subsingleton.elim (T'.connectedComponentMk x) _)
      nonempty := ⟨⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩⟩ }
  exact ⟨hconn, hacyc⟩

/-- Every finite tree on at least two vertices has a leaf `u` adjacent to a vertex `v` whose
deletion leaves a tree on `{u}ᶜ`. -/
theorem exists_leaf_adj_and_isTree_induce {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, T.degree u = 1 ∧ T.Adj u v ∧ (T.induce ({u}ᶜ : Set V)).IsTree := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨v, hadj, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact ⟨u, v, hdeg, hadj, isTree_induce_compl_of_degree_eq_one hT hdeg⟩

/-- Extend a chip configuration `σ` on `{u}ᶜ` to `V` by assigning `ku` chips to `u`. -/
def extendLeafConfig {V : Type*} [DecidableEq V] (u : V)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) : V → ℕ :=
  fun w ↦ if h : w = u then ku else σ ⟨w, Set.mem_compl_singleton_iff.mpr h⟩

/-- Definitional unfolding of `extendLeafConfig`. -/
theorem extendLeafConfig_def {V : Type*} [DecidableEq V] (u : V)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    extendLeafConfig u σ ku =
      fun w ↦ if h : w = u then ku else σ ⟨w, Set.mem_compl_singleton_iff.mpr h⟩ := rfl

@[simp]
theorem extendLeafConfig_self {V : Type*} [DecidableEq V] (u : V)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    extendLeafConfig u σ ku u = ku := by
  simp [extendLeafConfig]

@[simp]
theorem extendLeafConfig_coe {V : Type*} [DecidableEq V] (u : V)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) (w : ↥({u}ᶜ : Set V)) :
    extendLeafConfig u σ ku w.1 = σ w := by
  have hne : w.1 ≠ u := Set.mem_compl_singleton_iff.mp w.2
  simp [extendLeafConfig, hne]

/-- Value of `extendLeafConfig u σ ku` at any vertex `w ≠ u`. -/
theorem extendLeafConfig_of_ne {V : Type*} [DecidableEq V] {u w : V} (hw : w ≠ u)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    extendLeafConfig u σ ku w = σ ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩ := by
  simp [extendLeafConfig, hw]

@[simp]
theorem extendLeafConfig_restrict {V : Type*} [DecidableEq V] (u : V) (s : V → ℕ) :
    extendLeafConfig u (fun w : ↥({u}ᶜ : Set V) ↦ s w.1) (s u) = s := by
  ext w
  by_cases hw : w = u
  · subst hw
    simp
  · simp [extendLeafConfig_of_ne hw]

/-- Total chip sum of `extendLeafConfig u σ ku` across `V`. -/
theorem sum_extendLeafConfig {V : Type*} [Fintype V] [DecidableEq V] (u : V)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    ∑ w, extendLeafConfig u σ ku w = ∑ w : ↥({u}ᶜ : Set V), σ w + ku := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), extendLeafConfig_self, add_comm]
  congr 1
  refine Finset.sum_bij (fun (w : V) (hw : w ∈ Finset.univ.erase u) ↦
    (⟨w, Set.mem_compl_singleton_iff.mpr (Finset.ne_of_mem_erase hw)⟩ : ↥({u}ᶜ : Set V)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h) ?_
    (fun a ha ↦ extendLeafConfig_of_ne (Finset.ne_of_mem_erase ha) σ ku)
  intro b _
  exact ⟨b.1, Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp b.2, Finset.mem_univ _⟩,
    Subtype.ext rfl⟩

/-- Two leaf-extended configurations coincide iff both their restrictions to `{u}ᶜ` and their leaf
chip counts coincide. -/
@[simp]
theorem extendLeafConfig_inj_iff {V : Type*} [DecidableEq V] {u : V}
    {σ₁ σ₂ : ↥({u}ᶜ : Set V) → ℕ} {k₁ k₂ : ℕ} :
    extendLeafConfig u σ₁ k₁ = extendLeafConfig u σ₂ k₂ ↔ σ₁ = σ₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    exact ⟨funext fun w ↦ by simpa using congr_fun h w.1, by simpa using congr_fun h u⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem adj_leaf_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u t w : V} (hdeg : G.degree u = 1) (hadj : G.Adj u t) (huw : G.Adj u w) :
    w = t := by
  obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact (huniq w huw).trans (huniq t hadj).symm

private theorem degree_eq_induce_compl_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u t : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u t) {x : ↥({u}ᶜ : Set V)} (hxt : x.1 ≠ t) :
    G.degree x.1 = (G.induce ({u}ᶜ : Set V)).degree x := by
  set G' := G.induce ({u}ᶜ : Set V)
  have hnadj : ¬G.Adj u x.1 := fun h ↦ hxt (adj_leaf_eq hdeg hadj h)
  rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : V) (hw : w ∈ G.neighborFinset x.1) ↦
    (⟨w, Set.mem_compl_singleton_iff.mpr fun hwu ↦
      hnadj (hwu ▸ ((G.mem_neighborFinset x.1 w).mp hw).symm)⟩ : ↥({u}ᶜ : Set V)))
    (fun w hw ↦ (G'.mem_neighborFinset x _).mpr ((G.mem_neighborFinset x.1 w).mp hw))
    (fun _ _ _ _ h ↦ congr_arg Subtype.val h) fun y hy ↦
      ⟨y.1, (G.mem_neighborFinset x.1 y.1).mpr ((G'.mem_neighborFinset x y).mp hy),
        Subtype.ext rfl⟩

/-- Deleting an adjacent vertex `u` reduces the degree of `t` by `1` in `G.induce {u}ᶜ`. -/
theorem degree_adj_leaf_eq_induce_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u t : V} (hadj : G.Adj u t) :
    G.degree t =
      (G.induce ({u}ᶜ : Set V)).degree ⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ + 1 := by
  set G' := G.induce ({u}ᶜ : Set V)
  let tS : ↥({u}ᶜ : Set V) := ⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
  have himg : (G'.neighborFinset tS).image Subtype.val = (G.neighborFinset t).erase u := by
    ext w
    simp only [Finset.mem_image, Finset.mem_erase, G'.mem_neighborFinset, G.mem_neighborFinset]
    exact ⟨fun ⟨⟨x, hx⟩, hxt, hxw⟩ ↦ hxw ▸ ⟨Set.mem_compl_singleton_iff.mp hx, hxt⟩,
      fun ⟨hwu, hwt⟩ ↦ ⟨⟨w, Set.mem_compl_singleton_iff.mpr hwu⟩, hwt, rfl⟩⟩
  rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    Finset.card_erase_add_one ((G.mem_neighborFinset t u).mpr hadj.symm)]

private theorem fire_val_of_ne_adj_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u t : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u t) {x : ↥({u}ᶜ : Set V)} (hxt : x.1 ≠ t)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    (G.IsLegalFiring (extendLeafConfig u σ ku) x.1 ↔
      (G.induce ({u}ᶜ : Set V)).IsLegalFiring σ x) ∧
    G.fire (extendLeafConfig u σ ku) x.1 =
      extendLeafConfig u ((G.induce ({u}ᶜ : Set V)).fire σ x) ku := by
  set G' := G.induce ({u}ᶜ : Set V)
  have hnadj : ¬G.Adj x.1 u := fun h ↦ hxt (adj_leaf_eq hdeg hadj h.symm)
  have hxu : x.1 ≠ u := Set.mem_compl_singleton_iff.mp x.2
  refine ⟨by simp [isLegalFiring_iff, degree_eq_induce_compl_of_ne hdeg hadj hxt], ?_⟩
  ext w
  by_cases hwu : w = u
  · subst hwu
    rw [G.fire_apply_of_ne_not_adj _ hxu.symm hnadj, extendLeafConfig_self, extendLeafConfig_self]
  · let wS : ↥({u}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwu⟩
    change G.fire (extendLeafConfig u σ ku) x.1 wS.1 = extendLeafConfig u (G'.fire σ x) ku wS.1
    rw [extendLeafConfig_coe]
    by_cases hwx : wS = x
    · rw [hwx, G.fire_apply_self, G'.fire_apply_self, extendLeafConfig_coe,
        degree_eq_induce_compl_of_ne hdeg hadj hxt]
    · have hwx_val : wS.1 ≠ x.1 := fun h ↦ hwx (Subtype.ext h)
      by_cases hadj_wx : G.Adj x.1 wS.1
      · have hadj' : G'.Adj x wS := hadj_wx
        rw [G.fire_apply_of_adj _ hadj_wx, G'.fire_apply_of_adj _ hadj', extendLeafConfig_coe]
      · have hnadj' : ¬G'.Adj x wS := hadj_wx
        rw [G.fire_apply_of_ne_not_adj _ hwx_val hadj_wx,
          G'.fire_apply_of_ne_not_adj _ hwx hnadj', extendLeafConfig_coe]

/-- Any firing sequence on `{u}ᶜ` avoiding the unique neighbor `t` of a degree-1 vertex `u` has the
same legality and induced state transition on `G` under `extendLeafConfig u _ ku`. -/
theorem legal_and_fireSeq_map_val_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u t : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u t) {L : List ↥({u}ᶜ : Set V)}
    (ht : (⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ : ↥({u}ᶜ : Set V)) ∉ L)
    (σ : ↥({u}ᶜ : Set V) → ℕ) (ku : ℕ) :
    (G.IsLegalFiringSeq (extendLeafConfig u σ ku) (L.map Subtype.val) ↔
      (G.induce ({u}ᶜ : Set V)).IsLegalFiringSeq σ L) ∧
    G.fireSeq (L.map Subtype.val) (extendLeafConfig u σ ku) =
      extendLeafConfig u ((G.induce ({u}ᶜ : Set V)).fireSeq L σ) ku := by
  induction L generalizing σ with
  | nil => simp
  | cons x rest ih =>
    have hxt : x.1 ≠ t := fun h ↦
      ht ((Subtype.ext h : x = ⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩) ▸
        List.mem_cons_self)
    have hrest : ⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ ∉ rest :=
      fun h ↦ ht (List.mem_cons_of_mem x h)
    obtain ⟨hleg1, hfire1⟩ := fire_val_of_ne_adj_leaf hdeg hadj hxt σ ku
    obtain ⟨hleg_ih, hfire_ih⟩ := ih hrest ((G.induce ({u}ᶜ : Set V)).fire σ x)
    rw [List.map_cons, G.isLegalFiringSeq_cons,
      (G.induce ({u}ᶜ : Set V)).isLegalFiringSeq_cons, G.fireSeq_cons,
      (G.induce ({u}ᶜ : Set V)).fireSeq_cons, hfire1, hleg1, hleg_ih, hfire_ih]
    exact ⟨Iff.rfl, rfl⟩

/-- Whenever `1 ≤ ku` at a degree-1 vertex `u` adjacent to `v`, any nonempty legal firing sequence
reaching `τ` from `σ` on `G.induce {u}ᶜ` lifts to a nonempty legal firing sequence reaching
`extendLeafConfig u τ ku` from `extendLeafConfig u σ ku` on `G` by replacing each firing of `v`
with `[u, v]`. -/
theorem exists_liftLeafSeq_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u v) {σ τ : ↥({u}ᶜ : Set V) → ℕ} {ku : ℕ} (hku : 1 ≤ ku)
    (hreach : τ ∈ (G.induce ({u}ᶜ : Set V)).reachableConfigs σ) :
    extendLeafConfig u τ ku ∈ G.reachableConfigs (extendLeafConfig u σ ku) := by
  set G' := G.induce ({u}ᶜ : Set V)
  let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
  obtain ⟨Φ, hΦ_ne, hΦ_leg, rfl⟩ := hreach
  let liftSeq : List ↥({u}ᶜ : Set V) → List V := fun L ↦
    L.flatMap fun w ↦ if w.1 = v then [u, v] else [w.1]
  have hne : liftSeq Φ ≠ [] := by
    cases Φ with
    | nil => exact absurd rfl hΦ_ne
    | cons w rest =>
      simp only [liftSeq, List.flatMap_cons]
      split_ifs <;> simp
  have hmain : ∀ (L : List ↥({u}ᶜ : Set V)) (ρ : ↥({u}ᶜ : Set V) → ℕ),
      G'.IsLegalFiringSeq ρ L →
        G.IsLegalFiringSeq (extendLeafConfig u ρ ku) (liftSeq L) ∧
          G.fireSeq (liftSeq L) (extendLeafConfig u ρ ku) =
            extendLeafConfig u (G'.fireSeq L ρ) ku := by
    intro L
    induction L with
    | nil => intro ρ _; simp [liftSeq]
    | cons w rest ih =>
      intro ρ hL
      rw [G'.isLegalFiringSeq_cons] at hL
      simp only [liftSeq, List.flatMap_cons]
      by_cases hwv : w.1 = v
      · have hw_eq : w = v' := Subtype.ext hwv
        subst hw_eq
        have hleg_ind : G'.IsLegalFiring
            (fun x : ↥({u}ᶜ : Set V) ↦ extendLeafConfig u ρ ku x.1) v' := by simpa using hL.1
        obtain ⟨hpair_leg, hpair_compl, hpair_u⟩ :=
          leaf_pair_legal_and_fireSeq_induce G hdeg hadj (by simpa using hku) hleg_ind
        have hstate : G.fireSeq [u, v] (extendLeafConfig u ρ ku) =
            extendLeafConfig u (G'.fire ρ v') ku := by
          ext z
          by_cases hzu : z = u
          · subst z
            rw [hpair_u, extendLeafConfig_self, extendLeafConfig_self]
          · let zS : ↥({u}ᶜ : Set V) := ⟨z, Set.mem_compl_singleton_iff.mpr hzu⟩
            change G.fireSeq [u, v] (extendLeafConfig u ρ ku) zS.1 =
              extendLeafConfig u (G'.fire ρ v') ku zS.1
            rw [hpair_compl zS, extendLeafConfig_coe]
            congr 1
            ext y
            exact extendLeafConfig_coe u ρ ku y
        simp only [hwv, ↓reduceIte, G.isLegalFiringSeq_append, G.fireSeq_append, hstate]
        obtain ⟨hrest_leg, hrest_eq⟩ := ih (G'.fire ρ v') hL.2
        exact ⟨⟨hpair_leg, hrest_leg⟩, hrest_eq⟩
      · simp only [hwv, ↓reduceIte, List.singleton_append, G.isLegalFiringSeq_cons, G.fireSeq_cons]
        obtain ⟨hleg1, hfire1⟩ := fire_val_of_ne_adj_leaf hdeg hadj hwv ρ ku
        rw [hfire1]
        obtain ⟨hrest_leg, hrest_eq⟩ := ih (G'.fire ρ w) hL.2
        exact ⟨⟨hleg1.mpr hL.1, hrest_leg⟩, hrest_eq⟩
  obtain ⟨hleg, heq⟩ := hmain Φ σ hΦ_leg
  exact ⟨liftSeq Φ, hne, hleg, heq⟩

/-- Firing a degree-1 vertex `u` once when `1 ≤ ku` transfers `1` chip from `u` to its unique
neighbor `v`. -/
theorem fire_leaf_extendLeafConfig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u v) (σ : ↥({u}ᶜ : Set V) → ℕ) {ku : ℕ} (hku : 1 ≤ ku) :
    G.IsLegalFiring (extendLeafConfig u σ ku) u ∧
      G.fire (extendLeafConfig u σ ku) u =
        extendLeafConfig u
          (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) (ku - 1) := by
  let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
  refine ⟨by rw [isLegalFiring_iff, hdeg, extendLeafConfig_self]; exact hku, ?_⟩
  ext w
  by_cases hwu : w = u
  · subst w
    rw [G.fire_apply_self, hdeg, extendLeafConfig_self, extendLeafConfig_self]
  · let wS : ↥({u}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwu⟩
    change G.fire (extendLeafConfig u σ ku) u wS.1 =
      extendLeafConfig u (σ + Pi.single v' 1) (ku - 1) wS.1
    rw [extendLeafConfig_coe, Pi.add_apply]
    by_cases hwv : wS.1 = v
    · have hwS_eq : wS = v' := Subtype.ext hwv
      rw [hwS_eq, Pi.single_eq_same]
      change G.fire (extendLeafConfig u σ ku) u v'.1 = σ v' + 1
      rw [G.fire_apply_of_adj (extendLeafConfig u σ ku) hadj, ← extendLeafConfig_coe u σ ku v']
    · have hnadj : ¬G.Adj u wS.1 := fun h ↦ hwv (adj_leaf_eq hdeg hadj h)
      have hwS_ne : wS ≠ v' := fun h ↦ hwv (congr_arg Subtype.val h)
      rw [Pi.single_eq_of_ne hwS_ne, add_zero, G.fire_apply_of_ne_not_adj _ hwu hnadj,
        extendLeafConfig_of_ne hwu]

/-- Firing a degree-1 vertex `u` repeatedly `k ≤ ku` times legally transfers `k` chips from `u` to
its unique neighbor `v`. -/
theorem fireSeq_replicate_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hdeg : G.degree u = 1)
    (hadj : G.Adj u v) (σ : ↥({u}ᶜ : Set V) → ℕ) :
    ∀ {k ku : ℕ}, k ≤ ku →
      G.IsLegalFiringSeq (extendLeafConfig u σ ku) (List.replicate k u) ∧
        G.fireSeq (List.replicate k u) (extendLeafConfig u σ ku) =
          extendLeafConfig u
            (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ k) (ku - k)
  | 0, _, _ => by simp
  | k + 1, ku, hk => by
    obtain ⟨hleg1, hfire1⟩ := fire_leaf_extendLeafConfig hdeg hadj σ (by omega : 1 ≤ ku)
    simp only [List.replicate_succ, G.isLegalFiringSeq_cons, G.fireSeq_cons, hfire1]
    obtain ⟨hleg_ih, hfire_ih⟩ :=
      fireSeq_replicate_leaf hdeg hadj
        (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1)
        (k := k) (ku := ku - 1) (by omega)
    refine ⟨⟨hleg1, hleg_ih⟩, hfire_ih.trans ?_⟩
    congr 1
    · ext w
      by_cases hw : w = ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
      · subst hw
        simp [add_assoc, add_comm]
      · simp [Pi.single_eq_of_ne hw]
    · omega

end LeafLifting

end Papers.arxiv_2409_00763

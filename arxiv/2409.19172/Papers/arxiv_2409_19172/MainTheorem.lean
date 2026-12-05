module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172, https://arxiv.org/abs/2409.19172.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19172.Imprimitivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card

/-!
# Non-Reachability, Invariance, and Main Characterization Theorem

Formalizes Section 4.3 (*Non-reachability and invariance*) and the Section 5 concluding
characterization of `arXiv:2409.19172` (*Completely Reachable Almost Group Automata* by David
Fernando Casas Torres):

- **Lemma 5**: if `C_e → X` is an edge in `Γ_k(A)` and
  `Cr(leaf(C_e))` acts transitively on `leaf(C_e)`, then every state `q ∈ leaf(X)` is duplicated
  by a word `v` of defect `k` with `excl(v) ⊆ leaf(C_e)`.
- **Corollary 2**: same covering property for any edge
  `X → Y` in `Γ_k(A)`.
- **Defect-Bumping Lemma** (`duplSet_subset_of_stabilized`): for a stabilized component
  `B = leaf(C_e^{[k]}) = leaf(C_e^{[k+1]})`, every word `v` with `1 ≤ defect(v) ≤ k + 1` and
  `excl(v) ⊆ B` satisfies `dupl(v) ⊆ B` (establishing `D_{k+1}(A) ⊆ leaf(C_e^{[k+1]})`).
- **Theorem 3**: if `A` is a standardized
  almost-group automaton whose Rystsov graph `Γ(A) = Γ_k(A)` is not strongly connected, and for
  every `1 ≤ ℓ ≤ k` the core `Cr(leaf(C_e^{[ℓ]}))` acts transitively on `leaf(C_e^{[ℓ]})`, then
  `leaf(C_e^{[k]})` is a non-trivial block of imprimitivity containing `e` that is invariant under
  `a`.
- **Characterization Corollaries** (`main.tex:582`, `main.tex:587`): equivalence between complete
  reachability and the absence of an `a`-invariant non-trivial block containing `e`, both under
  the core-transitivity condition and automatically for abelian permutation groups `G`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2409_19172

namespace AlmostPermAutomaton

variable {Q : Type*} {α₀ : Type*} [Finite Q]

/-- **Corollary 2** (`\label{lemma:cover with dupl general}`, `main.tex:535-539`): if in
`Γ_k(A)` (`k ≥ 1`) there is an edge `X → Y` and `Cr(leaf(C_e^{[k-1]}))` acts transitively on
`leaf(C_e^{[k-1]})`, then for every state `q ∈ Y` there is a word `v` of defect `k` with
`excl(v) ⊆ X` and `q ∈ dupl(v)`. -/
theorem exists_word_cover_dupl_of_adj (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    {k : ℕ} (hk : 1 ≤ k) {X Y : Set Q} (hXY : rystsovAdj A.toFLTS k X Y)
    (htrans : ActsTransitivelyOn
      (blockCore A.permGroup (rystsovComp A.toFLTS (k - 1) A.exclState))
      (rystsovComp A.toFLTS (k - 1) A.exclState)) :
    ∀ q ∈ Y, ∃ v : List (Option α₀),
      defect A.toFLTS v = k ∧ exclSet A.toFLTS v ⊆ X ∧ q ∈ duplSet A.toFLTS v := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub] at htrans
  have hnew := (A.rystsovAdj_iff_rystsovNewEdge hG (Nat.succ_pos m) X Y).mp hXY
  obtain ⟨hX, hY, _, w, hdef, hex, ⟨p, hpdu, hpY⟩⟩ := (rystsovNewEdge_iff _ _ _ _).mp hnew
  have himp := A.isImprimitivitySystem_rystsovVerts hG (Nat.succ_pos m)
  have hCe_mem : rystsovComp A.toFLTS m A.exclState ∈ rystsovVerts A.toFLTS (m + 1) :=
    rystsovComp_mem_verts A.toFLTS m A.exclState
  have hcore_eq : blockSystemCore A.permGroup (rystsovVerts A.toFLTS (m + 1)) =
      blockCore A.permGroup (rystsovComp A.toFLTS m A.exclState) :=
    blockSystemCore_eq_blockCore himp hCe_mem
  have htrans_sys : ActsTransitivelyOn
      (blockSystemCore A.permGroup (rystsovVerts A.toFLTS (m + 1)))
      (rystsovComp A.toFLTS m A.exclState) := by
    rwa [hcore_eq]
  have htrans_Y := actsTransitivelyOn_all_of_mem himp hCe_mem htrans_sys Y hY
  intro q hqY
  obtain ⟨σ, hσmem, hσeq⟩ := (actsTransitivelyOn_iff).mp htrans_Y p hpY q hqY
  have hσX : σ • X = X := blockSystemCore_le_stabilizer hX hσmem
  obtain ⟨v, hvdef, hvex, hvdu⟩ := A.exists_word_smul_excl_dupl w σ
  refine ⟨v, hvdef.trans hdef, ?_, ?_⟩
  · rw [hvex, ← hσX]
    exact Set.smul_set_mono hex
  · rw [hvdu, ← hσeq]
    exact Set.smul_mem_smul_set hpdu

/-- **Lemma 5** (`\label{lemma:cover with dupl}`, `main.tex:519-523`): if in `Γ_k(A)` (`k ≥ 1`)
there is an edge `C_e^{[k-1]} → X` and `Cr(leaf(C_e^{[k-1]}))` acts transitively on
`leaf(C_e^{[k-1]})`, then for every state `q ∈ X` there is a word `v` of defect `k` with
`excl(v) ⊆ leaf(C_e^{[k-1]})` and `q ∈ dupl(v)`. -/
theorem exists_word_cover_dupl_of_adj_comp (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    {k : ℕ} (hk : 1 ≤ k) {X : Set Q}
    (hCX : rystsovAdj A.toFLTS k (rystsovComp A.toFLTS (k - 1) A.exclState) X)
    (htrans : ActsTransitivelyOn
      (blockCore A.permGroup (rystsovComp A.toFLTS (k - 1) A.exclState))
      (rystsovComp A.toFLTS (k - 1) A.exclState)) :
    ∀ q ∈ X, ∃ v : List (Option α₀),
      defect A.toFLTS v = k ∧
      exclSet A.toFLTS v ⊆ rystsovComp A.toFLTS (k - 1) A.exclState ∧
      q ∈ duplSet A.toFLTS v :=
  A.exists_word_cover_dupl_of_adj hG hk hCX htrans

/-- Auxiliary cardinality lower bound: if `k₀ ≥ 1` is the minimal positive index with
`rystsovComp A.toFLTS k₀ e = B`, then `2 * k₀ ≤ B.ncard`. -/
private theorem two_mul_le_ncard_of_min_comp (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k₀ →
      rystsovComp A.toFLTS j A.exclState ≠ rystsovComp A.toFLTS k₀ A.exclState) :
    2 * k₀ ≤ (rystsovComp A.toFLTS k₀ A.exclState).ncard := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  by_cases hk1 : k₀ = 1
  · subst hk1
    simpa using A.two_le_ncard_rystsovComp_one hG
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    have hm1 : 1 ≤ m := by omega
    have hne : rystsovComp A.toFLTS m A.exclState ≠ rystsovComp A.toFLTS (m + 1) A.exclState :=
      hmin m hm1 (Nat.lt_succ_self m)
    have hsub : rystsovComp A.toFLTS m A.exclState ⊆ rystsovComp A.toFLTS (m + 1) A.exclState :=
      rystsovComp_subset_succ A.toFLTS m A.exclState
    have hex_diff : ∃ p ∈ rystsovComp A.toFLTS (m + 1) A.exclState,
        p ∉ rystsovComp A.toFLTS m A.exclState := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm hsub hall)
    obtain ⟨p, hp_succ, hp_not_m⟩ := hex_diff
    have hp_reach := (mem_rystsovComp_succ_iff A.toFLTS m p A.exclState).mp hp_succ
    have hCp_ne : rystsovComp A.toFLTS m A.exclState ≠ rystsovComp A.toFLTS m p := by
      intro heq
      exact hp_not_m (heq ▸ mem_rystsovComp_self A.toFLTS m p)
    -- Step 1: `m + 1 ≤ (rystsovComp A.toFLTS m e).ncard` via the first outgoing edge in `Γ_{m+1}`.
    have hm_le : m + 1 ≤ (rystsovComp A.toFLTS m A.exclState).ncard := by
      rcases Relation.ReflTransGen.cases_head hp_reach.1 with heq | ⟨U, hstep, _⟩
      · exact (hCp_ne heq).elim
      · have hnew := (A.rystsovAdj_iff_rystsovNewEdge hG (Nat.succ_pos m) _ _).mp hstep
        obtain ⟨_, _, _, w, hdef, hex, _⟩ := (rystsovNewEdge_iff _ _ _ _).mp hnew
        have hcard := Set.ncard_le_ncard hex (Set.toFinite _)
        rw [← defect_eq_ncard, hdef] at hcard
        exact hcard
    -- Step 2: `2 * |C_e^{[m]}| ≤ |C_e^{[m+1]}|` via disjoint translates.
    have hCp_sub : rystsovComp A.toFLTS m p ⊆ rystsovComp A.toFLTS (m + 1) A.exclState := by
      rw [← rystsovComp_eq_of_mem hp_succ]
      exact rystsovComp_subset_succ A.toFLTS m p
    have hdisj : Disjoint (rystsovComp A.toFLTS m A.exclState) (rystsovComp A.toFLTS m p) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := rystsovComp_eq_of_mem hx1
      have h2 := rystsovComp_eq_of_mem hx2
      exact hCp_ne (h1.symm.trans h2)
    have hcard_eq :
        (rystsovComp A.toFLTS m p).ncard = (rystsovComp A.toFLTS m A.exclState).ncard := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A.permGroup A.exclState p
      have heqv := (A.rystsov_equivariance_invariants hG m).2.2.2 g A.exclState
      rw [hg] at heqv
      rw [heqv]
      exact Set.ncard_image_of_injective _ (MulAction.injective g)
    have hunion_sub : rystsovComp A.toFLTS m A.exclState ∪ rystsovComp A.toFLTS m p ⊆
        rystsovComp A.toFLTS (m + 1) A.exclState := Set.union_subset hsub hCp_sub
    have hcard_union := Set.ncard_le_ncard hunion_sub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard_eq] at hcard_union
    change 2 * (m + 1) ≤ (rystsovComp A.toFLTS (m + 1) A.exclState).ncard
    omega

/-- Defect-bumping step: if `v` has defect `r` with `1 ≤ r ≤ k₀`, `excl(v) ⊆ B`, `2 * k₀ ≤ |B|`,
and `q ∈ dupl(v) \ B`, then pre-composing `v` with a suitable defect-1 word yields a word `v'` of
defect `r + 1` with `excl(v') ⊆ B` and `q ∈ dupl(v')`. -/
private theorem exists_word_bump_defect (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    {B : Set Q} {k₀ : ℕ} (hBcard : 2 * k₀ ≤ B.ncard) {v : List (Option α₀)}
    (hv_pos : 1 ≤ defect A.toFLTS v)
    (hv_le : defect A.toFLTS v ≤ k₀) (hv_ex : exclSet A.toFLTS v ⊆ B)
    {q : Q} (hq_du : q ∈ duplSet A.toFLTS v) (hq_notB : q ∉ B) :
    ∃ v' : List (Option α₀),
      defect A.toFLTS v' = defect A.toFLTS v + 1 ∧
      exclSet A.toFLTS v' ⊆ B ∧
      q ∈ duplSet A.toFLTS v' := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  let f : Q → Q := wordAct A.toFLTS v
  let T : Set Q := B \ exclSet A.toFLTS v
  -- Show there exists `t ∈ T` with a unique preimage under `f`.
  have hex_uniq : ∃ t ∈ T, (Finset.univ.filter fun p ↦ f p = t).card = 1 := by
    have hsum := ncard_compl_range_eq_sum_fiber_pred f
    have hdef_eq : (Set.range f)ᶜ.ncard = defect A.toFLTS v := by
      rw [defect_eq_ncard, exclSet_eq_compl_range]
    rw [hdef_eq] at hsum
    obtain ⟨p₁, p₂, hpne, hp1, hp2⟩ := (mem_duplSet_iff A.toFLTS v q).mp hq_du
    have hq_img : q ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, hp1⟩
    have hq_ge2 : 2 ≤ (Finset.univ.filter fun p ↦ f p = q).card := by
      have hsub : ({p₁, p₂} : Finset Q) ⊆ Finset.univ.filter fun p ↦ f p = q := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [f, hp1, hp2]
      simpa [Finset.card_pair hpne] using Finset.card_le_card hsub
    have hT_sub : T.toFinset ⊆ (Finset.univ.image f).erase q := by
      intro t ht
      rw [Set.mem_toFinset] at ht
      refine Finset.mem_erase.mpr ⟨fun htq ↦ hq_notB (htq ▸ ht.1), ?_⟩
      have htin : t ∈ Set.range f := by
        have hnot : t ∉ (Set.range f)ᶜ := fun hc ↦ ht.2 (by rwa [exclSet_eq_compl_range])
        simpa using hnot
      obtain ⟨x, rfl⟩ := htin
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hsum_T_le :
        ∑ t ∈ T.toFinset, ((Finset.univ.filter fun p ↦ f p = t).card - 1) ≤
          defect A.toFLTS v - 1 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun z ↦ (Finset.univ.filter fun p ↦ f p = z).card - 1)
        hT_sub (fun _ _ _ ↦ Nat.zero_le _)
      have h2 := Finset.add_sum_erase (Finset.univ.image f)
        (fun z ↦ (Finset.univ.filter fun p ↦ f p = z).card - 1) hq_img
      omega
    have hT_card : B.ncard - defect A.toFLTS v ≤ T.toFinset.card := by
      have h1 : T.ncard = B.ncard - (exclSet A.toFLTS v).ncard :=
        Set.ncard_sdiff hv_ex (Set.toFinite _)
      rw [← Set.ncard_eq_toFinset_card' T, h1, ← defect_eq_ncard]
    by_contra hno
    push Not at hno
    have hall_ge1 : ∀ t ∈ T.toFinset, 1 ≤ (Finset.univ.filter fun p ↦ f p = t).card - 1 := by
      intro t ht
      have htT : t ∈ T := Set.mem_toFinset.mp ht
      have htin : t ∈ Set.range f := by
        have hnot : t ∉ (Set.range f)ᶜ := fun hc ↦ htT.2 (by rwa [exclSet_eq_compl_range])
        simpa using hnot
      obtain ⟨x, rfl⟩ := htin
      have hpos : 1 ≤ (Finset.univ.filter fun p ↦ f p = f x).card :=
        Finset.card_pos.mpr ⟨x, by simp⟩
      have hne1 := hno (f x) htT
      omega
    have hsum_T_ge : T.toFinset.card ≤
        ∑ t ∈ T.toFinset, ((Finset.univ.filter fun p ↦ f p = t).card - 1) := by
      calc
        T.toFinset.card = ∑ _t ∈ T.toFinset, 1 := by simp
        _ ≤ ∑ t ∈ T.toFinset, ((Finset.univ.filter fun p ↦ f p = t).card - 1) :=
          Finset.sum_le_sum hall_ge1
    omega
  obtain ⟨t, htT, ht_card⟩ := hex_uniq
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp ht_card
  have hfs : f s = t := by
    have : s ∈ Finset.univ.filter fun p ↦ f p = t := by rw [hs_eq]; simp
    simpa using this
  have hs_uniq : ∀ p : Q, f p = t → p = s := by
    intro p hp
    have : p ∈ Finset.univ.filter fun p ↦ f p = t := by simpa using hp
    rw [hs_eq, Finset.mem_singleton] at this
    exact this
  -- Choose `σ ∈ G` sending `e ↦ s` and form `w₁ = a · σ` with `excl(w₁) = {s}`.
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq A.permGroup A.exclState s
  obtain ⟨u, hu⟩ := A.exists_word_of_mem_permGroup σ.2
  let w₁ : List (Option α₀) := [none] ++ u.map some
  have hw₁_excl : exclSet A.toFLTS w₁ = {s} := by
    have hfun : wordAct A.toFLTS (u.map some) = (σ : Equiv.Perm Q) := funext hu
    have hbij : Function.Bijective (wordAct A.toFLTS (u.map some)) := by
      rw [hfun]; exact (σ : Equiv.Perm Q).bijective
    rw [exclSet_append_of_bijective A.toFLTS [none] (u.map some) hbij, A.exclSet_defectLetter,
      hfun, Set.image_singleton]
    exact congrArg Singleton.singleton hσ
  have hw₁_range : Set.range (wordAct A.toFLTS w₁) = {s}ᶜ := by
    rw [← compl_compl (Set.range (wordAct A.toFLTS w₁)), ← exclSet_eq_compl_range, hw₁_excl]
  -- Now `v' := w₁ ++ v` adds `t` to `excl(v)` while keeping `q ∈ dupl(v')`.
  refine ⟨w₁ ++ v, ?_, ?_, ?_⟩
  · have hex_v' : exclSet A.toFLTS (w₁ ++ v) = insert t (exclSet A.toFLTS v) := by
      ext z
      rw [mem_exclSet_iff, Set.mem_insert_iff, mem_exclSet_iff]
      constructor
      · intro hz
        by_cases hzt : z = t
        · exact Or.inl hzt
        · right
          intro p hp
          have hps : p ≠ s := fun h ↦ hzt (hp.symm.trans (h ▸ hfs))
          have hp_in : p ∈ Set.range (wordAct A.toFLTS w₁) := by
            rw [hw₁_range]; exact hps
          obtain ⟨x, hx⟩ := hp_in
          exact hz x (by rw [wordAct_append, hx]; exact hp)
      · rintro (rfl | hz) x hx
        · rw [wordAct_append] at hx
          have hxs : wordAct A.toFLTS w₁ x = s := hs_uniq _ hx
          have : s ∈ Set.range (wordAct A.toFLTS w₁) := ⟨x, hxs⟩
          rw [hw₁_range] at this
          exact this rfl
        · rw [wordAct_append] at hx
          exact hz _ hx
    rw [defect_eq_ncard, hex_v', Set.ncard_insert_of_notMem htT.2 (Set.toFinite _), defect_eq_ncard]
  · intro z hz
    have hnot : ∀ x : Q, wordAct A.toFLTS (w₁ ++ v) x ≠ z := (mem_exclSet_iff _ _ _).mp hz
    by_cases hzt : z = t
    · exact hzt ▸ htT.1
    · apply hv_ex
      rw [mem_exclSet_iff]
      intro p hp
      have hps : p ≠ s := fun h ↦ hzt (hp.symm.trans (h ▸ hfs))
      have hp_in : p ∈ Set.range (wordAct A.toFLTS w₁) := by rw [hw₁_range]; exact hps
      obtain ⟨x, hx⟩ := hp_in
      exact hnot x (by rw [wordAct_append, hx]; exact hp)
  · obtain ⟨p₁, p₂, hpne, hp1, hp2⟩ := (mem_duplSet_iff A.toFLTS v q).mp hq_du
    have htq : t ≠ q := fun h ↦ hq_notB (h ▸ htT.1)
    have hp1s : p₁ ≠ s := fun h ↦ htq (hfs.symm.trans (h ▸ hp1))
    have hp2s : p₂ ≠ s := fun h ↦ htq (hfs.symm.trans (h ▸ hp2))
    obtain ⟨x₁, hx₁⟩ : p₁ ∈ Set.range (wordAct A.toFLTS w₁) := by rw [hw₁_range]; exact hp1s
    obtain ⟨x₂, hx₂⟩ : p₂ ∈ Set.range (wordAct A.toFLTS w₁) := by rw [hw₁_range]; exact hp2s
    rw [mem_duplSet_iff]
    refine ⟨x₁, x₂, fun h ↦ hpne (hx₁.symm.trans (h ▸ hx₂)), ?_, ?_⟩
    · rw [wordAct_append, hx₁]; exact hp1
    · rw [wordAct_append, hx₂]; exact hp2

/-- Stabilized duplication closure (`D_{k₀+1}(A) ⊆ leaf(C_e^{[k₀+1]}) = B`): if `k₀ ≥ 1` is the
minimal positive index with `C_e^{[k₀]} = B` and `C_e^{[k₀+1]} = B`, then every word `v` with
`1 ≤ defect(v) ≤ k₀ + 1` and `excl(v) ⊆ B` satisfies `dupl(v) ⊆ B`. -/
private theorem duplSet_subset_of_min_stabilized (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k₀ →
      rystsovComp A.toFLTS j A.exclState ≠ rystsovComp A.toFLTS k₀ A.exclState)
    (hstab : rystsovComp A.toFLTS (k₀ + 1) A.exclState = rystsovComp A.toFLTS k₀ A.exclState) :
    ∀ v : List (Option α₀),
      1 ≤ defect A.toFLTS v → defect A.toFLTS v ≤ k₀ + 1 →
      exclSet A.toFLTS v ⊆ rystsovComp A.toFLTS k₀ A.exclState →
      duplSet A.toFLTS v ⊆ rystsovComp A.toFLTS k₀ A.exclState := by
  have hBcard := A.two_mul_le_ncard_of_min_comp hG hk₀ hmin
  suffices ∀ d : ℕ, ∀ v : List (Option α₀),
      k₀ + 1 - defect A.toFLTS v = d →
      1 ≤ defect A.toFLTS v → defect A.toFLTS v ≤ k₀ + 1 →
      exclSet A.toFLTS v ⊆ rystsovComp A.toFLTS k₀ A.exclState →
      duplSet A.toFLTS v ⊆ rystsovComp A.toFLTS k₀ A.exclState by
    intro v h1 hle hex
    exact this (k₀ + 1 - defect A.toFLTS v) v rfl h1 hle hex
  intro d
  induction d with
  | zero =>
    intro v hd _ hle hex q hqdu
    have hdef : defect A.toFLTS v = k₀ + 1 := by omega
    by_contra hq_notB
    let Y := rystsovComp A.toFLTS k₀ q
    have hne : rystsovComp A.toFLTS k₀ A.exclState ≠ Y := by
      intro heq
      exact hq_notB (heq ▸ mem_rystsovComp_self A.toFLTS k₀ q)
    have hnew : rystsovNewEdge A.toFLTS (k₀ + 1) (rystsovComp A.toFLTS k₀ A.exclState) Y := by
      rw [rystsovNewEdge_iff]
      exact ⟨rystsovComp_mem_verts A.toFLTS k₀ A.exclState, rystsovComp_mem_verts A.toFLTS k₀ q,
        hne, v, hdef, hex, ⟨q, hqdu, mem_rystsovComp_self A.toFLTS k₀ q⟩⟩
    have hadj : rystsovAdj A.toFLTS (k₀ + 1) (rystsovComp A.toFLTS k₀ A.exclState) Y :=
      (A.rystsovAdj_iff_rystsovNewEdge hG (Nat.succ_pos k₀) _ _).mpr hnew
    have hrev := A.reflTransGen_rev_of_rystsovAdj hG k₀ hadj
    have hqin : q ∈ rystsovComp A.toFLTS (k₀ + 1) A.exclState :=
      (mem_rystsovComp_succ_iff A.toFLTS k₀ q A.exclState).mpr
        ⟨Relation.ReflTransGen.single hadj, hrev⟩
    rw [hstab] at hqin
    exact hq_notB hqin
  | succ d ih =>
    intro v hd h1 hle hex q hqdu
    by_contra hq_notB
    have hv_le : defect A.toFLTS v ≤ k₀ := by omega
    obtain ⟨v', hdef', hex', hqdu'⟩ :=
      A.exists_word_bump_defect hG hBcard h1 hv_le hex hqdu hq_notB
    have hqin := ih v' (by omega) (by omega) (by omega) hex' hqdu'
    exact hq_notB hqin

/-- Core stabilization form of **Theorem 3** (`\label{prop:a-invariance implies compreach}`,
`main.tex:543-550`): if `A` is a standardized almost-group automaton, `k ≥ 1`,
`leaf(C_e^{[k+1]}) = leaf(C_e^{[k]})`, and for every `1 ≤ ℓ < k` the core `Cr(leaf(C_e^{[ℓ]}))`
acts transitively on `leaf(C_e^{[ℓ]})`, then `leaf(C_e^{[k]})` is invariant under `a`. -/
theorem isLetterInvariant_rystsovComp_of_stabilized (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) (hstd : A.IsStandardized) {k : ℕ} (hk : 1 ≤ k)
    (hstab : rystsovComp A.toFLTS (k + 1) A.exclState = rystsovComp A.toFLTS k A.exclState)
    (hcores : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k →
      ActsTransitivelyOn (blockCore A.permGroup (rystsovComp A.toFLTS ℓ A.exclState))
        (rystsovComp A.toFLTS ℓ A.exclState)) :
    IsLetterInvariant A.toFLTS none (rystsovComp A.toFLTS k A.exclState) := by
  classical
  let B := rystsovComp A.toFLTS k A.exclState
  have hex_k : ∃ j : ℕ, 1 ≤ j ∧ rystsovComp A.toFLTS j A.exclState = B := ⟨k, hk, rfl⟩
  let k₀ := Nat.find hex_k
  have hk₀_spec : 1 ≤ k₀ ∧ rystsovComp A.toFLTS k₀ A.exclState = B := Nat.find_spec hex_k
  have hk₀_le : k₀ ≤ k := Nat.find_min' hex_k ⟨hk, rfl⟩
  have hmin : ∀ j : ℕ, 1 ≤ j → j < k₀ →
      rystsovComp A.toFLTS j A.exclState ≠ rystsovComp A.toFLTS k₀ A.exclState := by
    intro j hj1 hjk heq
    exact Nat.find_min hex_k hjk ⟨hj1, heq.trans hk₀_spec.2⟩
  have hstab₀ :
      rystsovComp A.toFLTS (k₀ + 1) A.exclState = rystsovComp A.toFLTS k₀ A.exclState := by
    apply Set.Subset.antisymm _ (rystsovComp_subset_succ A.toFLTS k₀ A.exclState)
    calc
      rystsovComp A.toFLTS (k₀ + 1) A.exclState ⊆ rystsovComp A.toFLTS (k + 1) A.exclState :=
        rystsovComp_mono A.toFLTS (Nat.add_le_add_right hk₀_le 1) A.exclState
      _ = B := hstab
      _ = rystsovComp A.toFLTS k₀ A.exclState := hk₀_spec.2.symm
  have hdupl_closed := A.duplSet_subset_of_min_stabilized hG hk₀_spec.1 hmin hstab₀
  -- Outer induction on `0 ≤ ℓ ≤ k₀`: `A.defectLetter '' rystsovComp ℓ e ⊆ B`.
  have hind : ∀ ℓ : ℕ, ℓ ≤ k₀ → A.defectLetter '' rystsovComp A.toFLTS ℓ A.exclState ⊆ B := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      rw [rystsovComp_zero, Set.image_singleton, Set.singleton_subset_iff]
      rw [A.isStandardized_iff.mp hstd]
      exact rystsovComp_mono A.toFLTS hk A.exclState (A.duplState_mem_rystsovComp_one hG)
    | succ ℓ ih =>
      intro hℓ_le
      have hℓ_lt : ℓ < k := by omega
      have hcore_ℓ : ActsTransitivelyOn
          (blockCore A.permGroup (rystsovComp A.toFLTS ℓ A.exclState))
          (rystsovComp A.toFLTS ℓ A.exclState) := by
        cases ℓ with
        | zero =>
          rw [rystsovComp_zero, actsTransitivelyOn_iff]
          rintro p rfl q rfl
          exact ⟨1, Subgroup.one_mem _, one_smul _ _⟩
        | succ m =>
          exact hcores (m + 1) (Nat.succ_pos m) hℓ_lt
      -- Inner induction along paths `C_e^{[ℓ]} ⇝ X` in `Γ_{ℓ+1}(A)`.
      have hpath : ∀ X : Set Q,
          Relation.ReflTransGen (rystsovAdj A.toFLTS (ℓ + 1))
            (rystsovComp A.toFLTS ℓ A.exclState) X →
          A.defectLetter '' X ⊆ B := by
        intro X hX
        induction hX with
        | refl => exact ih (by omega)
        | tail _ hstep ihY =>
          rename_i Y Z
          rintro _ ⟨p, hpZ, rfl⟩
          have htrans' : ActsTransitivelyOn
              (blockCore A.permGroup (rystsovComp A.toFLTS (ℓ + 1 - 1) A.exclState))
              (rystsovComp A.toFLTS (ℓ + 1 - 1) A.exclState) := by
            simpa using hcore_ℓ
          obtain ⟨w, hdefw, hexw, hpdu⟩ :=
            A.exists_word_cover_dupl_of_adj hG (Nat.succ_pos ℓ) hstep htrans' p hpZ
          let v : List (Option α₀) := w ++ [none]
          have hv_pos : 1 ≤ defect A.toFLTS v := by
            rw [defect_eq_ncard]
            exact (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨A.exclState, A.exclSet_concat_defectLetter_mem w⟩
          have hv_le : defect A.toFLTS v ≤ k₀ + 1 := by
            have h1 := defect_append_le_add A.toFLTS w [none]
            rw [hdefw, A.defect_defectLetter] at h1
            exact h1.trans (by omega)
          have hv_ex : exclSet A.toFLTS v ⊆ rystsovComp A.toFLTS k₀ A.exclState := by
            rw [hk₀_spec.2]
            intro z hz
            have hsub := exclSet_append_subset A.toFLTS w [none] hz
            rcases hsub with ⟨x, hx, rfl⟩ | hze
            · rw [wordAct_singleton, toFLTS_tr_none]
              exact ihY ⟨x, hexw hx, rfl⟩
            · rw [A.exclSet_defectLetter, Set.mem_singleton_iff] at hze
              rw [hze]
              exact mem_rystsovComp_self A.toFLTS k A.exclState
          have hpa_du : A.defectLetter p ∈ duplSet A.toFLTS v := by
            have hsub := duplSet_image_subset_duplSet_append A.toFLTS w [none]
            exact hsub ⟨p, hpdu, by rw [wordAct_singleton, toFLTS_tr_none]⟩
          exact hk₀_spec.2 ▸ hdupl_closed v hv_pos hv_le hv_ex hpa_du
      rintro _ ⟨p, hp, rfl⟩
      have hreach := ((mem_rystsovComp_succ_iff A.toFLTS ℓ p A.exclState).mp hp).1
      exact hpath (rystsovComp A.toFLTS ℓ p) hreach ⟨p, mem_rystsovComp_self A.toFLTS ℓ p, rfl⟩
  rw [A.isLetterInvariant_none_iff]
  have := hind k₀ le_rfl
  rwa [hk₀_spec.2] at this

/-- **Theorem 3** (`\label{prop:a-invariance implies compreach}`, `main.tex:543-550`): let `A` be
a standardized almost-group automaton whose Rystsov graph `Γ(A) = Γ_k(A)` is not strongly
connected (`k = rystsovStopIndex A.toFLTS`). Suppose that for every `1 ≤ ℓ ≤ k` the core
`Cr(leaf(C_e^{[ℓ]}))` acts transitively on `leaf(C_e^{[ℓ]})`. Then `leaf(C_e^{[k]})` is a
non-trivial block of imprimitivity containing `e = excl(a)` that is invariant under `a`. -/
theorem rystsovComp_invariant_of_not_stronglyConnected (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) (hstd : A.IsStandardized)
    (hnsc : ¬ IsStronglyConnectedLevel A.toFLTS (rystsovStopIndex A.toFLTS))
    (hcores : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ rystsovStopIndex A.toFLTS →
      ActsTransitivelyOn (blockCore A.permGroup (rystsovComp A.toFLTS ℓ A.exclState))
        (rystsovComp A.toFLTS ℓ A.exclState)) :
    IsNonTrivialBlock A.permGroup (rystsovComp A.toFLTS (rystsovStopIndex A.toFLTS) A.exclState) ∧
      A.exclState ∈ rystsovComp A.toFLTS (rystsovStopIndex A.toFLTS) A.exclState ∧
      IsLetterInvariant A.toFLTS none
        (rystsovComp A.toFLTS (rystsovStopIndex A.toFLTS) A.exclState) := by
  have hk := one_le_rystsovStopIndex A.toFLTS
  have hstab := rystsovComp_stabilizes_of_not_stronglyConnected A.toFLTS hnsc
    (rystsovStopIndex A.toFLTS + 1) (Nat.le_succ _) A.exclState
  refine ⟨A.isNonTrivialBlock_rystsovComp_of_not_stronglyConnected hG hk hnsc,
    mem_rystsovComp_self A.toFLTS (rystsovStopIndex A.toFLTS) A.exclState,
    A.isLetterInvariant_rystsovComp_of_stabilized hG hstd hk hstab
      fun ℓ h1 hlt ↦ hcores ℓ h1 hlt.le⟩

/-- **Main Characterization Corollary** (`main.tex:582`): for a standardized almost-group automaton
satisfying the core-transitivity condition on `C_e^{[ℓ]}` (`1 ≤ ℓ ≤ k`), `A` is completely
reachable if and only if no non-trivial block of imprimitivity containing `e` is invariant under
`a`. -/
theorem isCompletelyReachable_iff_no_invariant_block_of_cores_transitive
    (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) (hstd : A.IsStandardized)
    (hcores : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ rystsovStopIndex A.toFLTS →
      ActsTransitivelyOn (blockCore A.permGroup (rystsovComp A.toFLTS ℓ A.exclState))
        (rystsovComp A.toFLTS ℓ A.exclState)) :
    IsCompletelyReachable A.toFLTS ↔
      ∀ B : Set Q, IsNonTrivialBlock A.permGroup B → A.exclState ∈ B →
        ¬ IsLetterInvariant A.toFLTS none B := by
  constructor
  · intro hCR
    exact (A.isAlmostGroup_and_not_invariant_of_isCompletelyReachable hCR).2
  · intro hno
    by_cases hsc : IsStronglyConnectedLevel A.toFLTS (rystsovStopIndex A.toFLTS)
    · exact (isCompletelyReachable_of_rystsovGraph_stronglyConnected A.toFLTS hsc).1
    · exfalso
      obtain ⟨hnt, he, hinv⟩ :=
        A.rystsovComp_invariant_of_not_stronglyConnected hG hstd hsc hcores
      exact hno _ hnt he hinv

/-- **Abelian / Cyclic Specialization** (`main.tex:587`, generalizing Casas–Volkov 2022): when
`G = ⟨α₀⟩` is abelian, every core `Cr(B) = St_G(B)` acts transitively on `B` automatically, so
complete reachability is equivalent to the absence of an `a`-invariant non-trivial block
containing `e`. -/
theorem isCompletelyReachable_iff_no_invariant_block_of_comm
    (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) (hstd : A.IsStandardized)
    (hcomm : ∀ g h : A.permGroup, g * h = h * g) :
    IsCompletelyReachable A.toFLTS ↔
      ∀ B : Set Q, IsNonTrivialBlock A.permGroup B → A.exclState ∈ B →
        ¬ IsLetterInvariant A.toFLTS none B := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  exact A.isCompletelyReachable_iff_no_invariant_block_of_cores_transitive hG hstd
    fun ℓ _ _ ↦ actsTransitivelyOn_blockCore_of_comm hcomm (A.isBlock_rystsovComp hG ℓ)

end AlmostPermAutomaton

end Papers.arxiv_2409_19172

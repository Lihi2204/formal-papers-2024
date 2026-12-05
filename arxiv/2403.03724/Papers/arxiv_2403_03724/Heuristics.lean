module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2403_03724.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_03724.TreeDistance

/-!
# Mathematical Analysis of Optimization Heuristics (`arXiv:2403.03724`, Section 4)

This module formalizes the mathematical properties underlying the initialization algorithms and
mutation operators in Section 4 (`main.tex:518-822`) of Buzdalov, Martynov, Pankratov, Aksenov,
and Schmid, *In the Search of Optimal Tree Networks: Hardness and Heuristics* (`arXiv:2403.03724`):

- **Section 4.3.1 (Optimal BSTs & symmetry breaking, `main.tex:551-578`)**:
  - `obtCost_eq_sum_edgeCuts`: tree arrangement cost equals the sum of edge-cut demands.
  - `IsBSTCompatible` and `bst_reversal_symmetry`: reversing a vertex ordering `π` leaves the
    family of compatible binary search tree topologies invariant (`main.tex:578`).
- **Section 4.3.2 (Lexicographical permutation enumeration, `main.tex:567-576`)**:
  - `HasChangedSuffixLen` and `card_hasChangedSuffixLen`: the exact number of permutations of
    `Fin n` whose lexicographical successor changes a suffix of length `u` (`2 ≤ u ≤ n`) is
    `(u - 1) * n.choose u * (n - u)!`.
  - `sum_lex_suffix_lengths_eq` and `sum_lex_suffix_lengths_lt_exp`: the total changed suffix
    length over all consecutive permutation pairs equals `∑_{u=2}^n n! / (u - 2)! < n! · e`.
  - **Formalization Note 2** (`counterexample_lex_perm_typo`): at `n = 3`, the literal `u!` factor
    written in `main.tex:570, 572` yields `48 ≠ 12`.
- **Section 4.3.3 (Maximum spanning tree component linking, `main.tex:587`)**:
  - `mst_component_connection_invariance`: adding arbitrary edges to link disconnected components
    of the demand graph leaves the tree cost invariant.
- **Section 4.4.1 (Edge switch operator, `main.tex:595-637`)**:
  - `edgeSwitch`, `isBinaryTree_edgeSwitch`, `edgeSwitch_dist_cases`, and
    `edgeSwitch_networkCost_diff`: preserves `IsBinaryTree` and changes distances only for pairs
    involving `u` or `v`, giving the exact local cost-delta formula.
- **Section 4.4.2 & 4.4.3 (Random & optimal edge replacement, `main.tex:639-772`)**:
  - `edgeReplace`, `isBinaryTree_edgeReplace`, `edgeReplace_networkCost_decomp`, and
    `optimalReplace_step_delta`: preserves `IsBinaryTree` when the new endpoints have residual
    degree `≤ 2`, decomposes the replacement cost independently over the two components, and
    establishes the adjacent-vertex traversal delta formula (`main.tex:768`).
- **Section 4.4.4 (Subtree swap operator, `main.tex:774-821`)**:
  - `subtreeSwap`, `subtreeSwap_degree_eq`, `isTree_subtreeSwap`, and `isBinaryTree_subtreeSwap`:
    swapping two non-adjacent subtrees preserves all vertex degrees, `IsTree`, and `IsBinaryTree`.

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open SimpleGraph

/-! ### Section 4.3.1: Edge-Cut Cost Formula and BST Reversal Symmetry -/

/-- **Edge-cut cost decomposition**: for any finite tree `T`, the unordered-pair arrangement cost
equals the sum over all tree edges `e` of the total demand separated by removing `e`. -/
theorem obtCost_eq_sum_edgeCuts {V : Type*} [Fintype V] [LinearOrder V]
    (W : V → V → ℕ) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    let _ : ∀ e i j, Decidable (¬(T.deleteEdges {e}).Reachable i j) := fun _ _ _ => Classical.dec _
    obtCost W T =
      ∑ e ∈ T.edgeFinset, ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i),
        if ¬(T.deleteEdges {e}).Reachable i j then W i j else 0 := by
  intro _
  have hterm : ∀ i j : V,
      W i j * T.dist i j =
      ∑ e ∈ T.edgeFinset, if ¬(T.deleteEdges {e}).Reachable i j then W i j else 0 := by
    intro i j
    rw [dist_eq_ncard_separating_edges hT i j]
    have hset : {e ∈ T.edgeSet | ¬(T.deleteEdges {e}).Reachable i j} =
        ((T.edgeFinset.filter fun e => ¬(T.deleteEdges {e}).Reachable i j) : Set _) := by
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    rw [hset, Set.ncard_coe_finset, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [obtCost_eq_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

/-- A tree `T` on `V` is **BST-compatible** with a vertex permutation `π : Fin n ≃ V` if it
admits a height assignment `h : V → ℕ` with a unique maximum-height root `r`, a unique higher
neighbor (parent) for every non-root vertex, and every parent-cut subtree forming a contiguous
interval in `π` (`main.tex:558-560`). -/
@[expose] def IsBSTCompatible {V : Type*} {n : ℕ} (π : Fin n ≃ V) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ (h : V → ℕ) (r : V),
    (∀ v, v ≠ r → h v < h r) ∧
    (∀ v, v ≠ r → ∃! p : V, T.Adj v p ∧ h v < h p) ∧
    (∀ v p : V, T.Adj v p → h v < h p →
      ∃ l r' : ℕ, l ≤ r' ∧ r' < n ∧
        ∀ k : Fin n, (T.deleteEdges {s(v, p)}).Reachable v (π k) ↔ l ≤ k.val ∧ k.val ≤ r')

/-- **BST reversal symmetry** (`main.tex:578`): reversing a vertex ordering `π` yields the exact
same class of BST-compatible trees (justifying symmetry breaking `π₁ ≤ πₙ`). -/
theorem bst_reversal_symmetry {V : Type*} {n : ℕ} (π : Fin n ≃ V) (T : SimpleGraph V) :
    let revEquiv : Fin n ≃ Fin n :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    IsBSTCompatible π T ↔ IsBSTCompatible (revEquiv.trans π) T := by
  intro revEquiv
  have hrev_inv : ∀ (π₁ π₂ : Fin n ≃ V),
      (∀ k : Fin n, π₂ k = π₁ (Fin.rev k)) →
      IsBSTCompatible π₁ T → IsBSTCompatible π₂ T := by
    intro π₁ π₂ hrel ⟨hT, h, r, hmax, hpar, hint⟩
    refine ⟨hT, h, r, hmax, hpar, fun v p hvp hlt => ?_⟩
    obtain ⟨l, r', hlr, hrn, hiff⟩ := hint v p hvp hlt
    refine ⟨n - 1 - r', n - 1 - l, by omega, by omega, fun k => ?_⟩
    rw [hrel k, hiff (Fin.rev k)]
    simp only [Fin.val_rev]
    have hk := k.isLt
    omega
  refine ⟨hrev_inv π (revEquiv.trans π) (fun k => rfl),
    hrev_inv (revEquiv.trans π) π (fun k => ?_)⟩
  change π k = π (revEquiv (Fin.rev k))
  simp [revEquiv]

/-! ### Section 4.3.2: Lexicographical Permutation Suffix-Length Analysis -/

/-- A permutation `σ : Equiv.Perm (Fin n)` has **lexicographical changed suffix length `u`**
(`2 ≤ u ≤ n`) if its last `u - 1` entries are strictly decreasing (`v₂ > v₃ > ... > v_u`) and
the entry immediately before them satisfies `v₁ < v₂` (`main.tex:570`). -/
@[expose] def HasChangedSuffixLen (n u : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  2 ≤ u ∧ u ≤ n ∧
  (∀ j : ℕ, (hj : j + 1 < n) → n - u + 1 ≤ j → σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩) ∧
  (∀ h1 : n - u < n, ∀ h2 : n - u + 1 < n, σ ⟨n - u, h1⟩ < σ ⟨n - u + 1, h2⟩)

/-- **Exact combinatorial count of consecutive lexicographical permutation pairs with changed
suffix length `u`** (`main.tex:570`, corrected from `u!` to `(n - u)!`):
`#{σ ∈ S_n | HasChangedSuffixLen n u σ} = (u - 1) · C(n, u) · (n - u)!`. -/
theorem card_hasChangedSuffixLen (n u : ℕ) (hu2 : 2 ≤ u) (hun : u ≤ n) :
    let _ : DecidablePred (HasChangedSuffixLen n u) := Classical.decPred _
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => HasChangedSuffixLen n u σ).card =
      (u - 1) * n.choose u * (n - u).factorial := by
  intro _
  classical
  -- Bijection onto `Σ (S : Finset (Fin n) of card u), {a ∈ S | a ≠ S.max'} × (Fin (n-u) ≃ Sᶜ)`.
  let Dom := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => HasChangedSuffixLen n u σ
  let SubU := Finset.powersetCard u (Finset.univ : Finset (Fin n))
  let Cod := Σ (S : SubU), {a : Fin n // a ∈ S.val ∧ ∃ b ∈ S.val, a < b} ×
    (Fin (n - u) ≃ {x : Fin n // x ∉ S.val})
  have hS_card : ∀ S : SubU, S.val.card = u := fun S => (Finset.mem_powersetCard.mp S.property).2
  -- Compute `Fintype.card Cod = (u - 1) * n.choose u * (n - u)!`.
  have hCod_card : Fintype.card Cod = (u - 1) * n.choose u * (n - u).factorial := by
    rw [Fintype.card_sigma]
    have hfiber : ∀ S : SubU,
        Fintype.card ({a : Fin n // a ∈ S.val ∧ ∃ b ∈ S.val, a < b} ×
          (Fin (n - u) ≃ {x : Fin n // x ∉ S.val})) = (u - 1) * (n - u).factorial := by
      intro S
      rw [Fintype.card_prod]
      have hne : S.val.Nonempty := Finset.card_pos.mp (by rw [hS_card S]; omega)
      let m := S.val.max' hne
      have hm_mem : m ∈ S.val := Finset.max'_mem S.val hne
      have ha_card : Fintype.card {a : Fin n // a ∈ S.val ∧ ∃ b ∈ S.val, a < b} = u - 1 := by
        have heq : (Finset.univ.filter fun a : Fin n => a ∈ S.val ∧ ∃ b ∈ S.val, a < b) =
            S.val.erase m := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨ha, b, hb, hab⟩
            refine ⟨fun h => ?_, ha⟩
            subst h
            exact not_lt.mpr (Finset.le_max' S.val b hb) hab
          · rintro ⟨hne_m, ha⟩
            exact ⟨ha, m, hm_mem, lt_of_le_of_ne (Finset.le_max' S.val a ha) hne_m⟩
        rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem hm_mem, hS_card S]
      have hcompl_card : Fintype.card {x : Fin n // x ∉ S.val} = n - u := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Fintype.card_fin, hS_card S]
      have hequiv_card : Fintype.card (Fin (n - u) ≃ {x : Fin n // x ∉ S.val}) =
          (n - u).factorial := by
        have e : {x : Fin n // x ∉ S.val} ≃ Fin (n - u) := Fintype.equivFinOfCardEq hcompl_card
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm,
          Fintype.card_fin]
      rw [ha_card, hequiv_card]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    simp only [SubU, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    ring
  rw [← hCod_card]
  -- Define the explicit bijection `Dom ≃ Cod`.
  let toCod : {σ : Equiv.Perm (Fin n) // σ ∈ Dom} → Cod := fun ⟨σ, hσ⟩ =>
    have hσ' : HasChangedSuffixLen n u σ := (Finset.mem_filter.mp hσ).2
    let S : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => n - u ≤ i.val).image σ
    have hS_mem : S ∈ SubU := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ σ.injective]
      have hfilt : (Finset.univ.filter fun i : Fin n => n - u ≤ i.val).card = u := by
        have : (Finset.univ.filter fun i : Fin n => n - u ≤ i.val) =
            (Finset.Ico (n - u) n).attach.image fun k =>
              ⟨k.val, (Finset.mem_Ico.mp k.property).2⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun hi => ⟨i.val, ⟨hi, i.isLt⟩, Fin.ext rfl⟩,
            fun ⟨k, ⟨hk1, _⟩, hk_eq⟩ => (congrArg Fin.val hk_eq) ▸ hk1⟩
        rw [this, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
        · omega
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact hfilt
    let a : Fin n := σ ⟨n - u, by omega⟩
    have ha_mem : a ∈ S :=
      Finset.mem_image.mpr
        ⟨⟨n - u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
    have ha_lt : ∃ b ∈ S, a < b :=
      ⟨σ ⟨n - u + 1, by omega⟩,
        Finset.mem_image.mpr ⟨⟨n - u + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩,
        hσ'.2.2.2 (by omega) (by omega)⟩
    let prefFun : Fin (n - u) → {x : Fin n // x ∉ S} := fun i =>
      ⟨σ ⟨i.val, by omega⟩, fun hmem => by
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
        have hij := σ.injective hj_eq
        have hj_ge : n - u ≤ j.val := (Finset.mem_filter.mp hj).2
        have := congrArg Fin.val hij
        dsimp at this
        omega⟩
    have hpref_inj : Function.Injective prefFun := fun i₁ i₂ heq =>
      Fin.ext (by
        have h1 := σ.injective (congrArg Subtype.val heq)
        have := congrArg Fin.val h1; dsimp at this; exact this)
    have hpref_card : Fintype.card (Fin (n - u)) = Fintype.card {x : Fin n // x ∉ S} := by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hS_mem).2]
    let pref : Fin (n - u) ≃ {x : Fin n // x ∉ S} :=
      Equiv.ofBijective prefFun
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpref_inj, hpref_card⟩)
    ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩
  -- Inverse map: given `(S, a, pref)`, place `pref` in `0 .. n - u - 1`, `a` at `n - u`, and
  -- `S.erase a` in strictly decreasing order at `n - u + 1 .. n - 1`.
  let ofCod : Cod → {σ : Equiv.Perm (Fin n) // σ ∈ Dom} :=
    fun ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩ =>
    let R : Finset (Fin n) := S.erase a
    have hR_card : R.card = u - 1 := by
      rw [Finset.card_erase_of_mem ha_mem, (Finset.mem_powersetCard.mp hS_mem).2]
    let descList : List (Fin n) := R.sort (· ≥ ·)
    have hdesc_len : descList.length = u - 1 := by
      rw [Finset.length_sort, hR_card]
    have hdesc_mem : ∀ x, x ∈ descList ↔ x ∈ R := fun x => Finset.mem_sort (· ≥ ·)
    have hdesc_nodup : descList.Nodup := R.sort_nodup (· ≥ ·)
    have hdesc_anti : ∀ i j : ℕ, (hi : i < descList.length) → (hj : j < descList.length) →
        i < j → descList[j] < descList[i] := by
      intro i j hi hj hij
      have hge : descList[i] ≥ descList[j] :=
        List.pairwise_iff_getElem.mp (Finset.pairwise_sort R (· ≥ ·)) i j hi hj hij
      have hne : descList[i] ≠ descList[j] := by
        intro heq
        have := (List.nodup_iff_injective_getElem.mp hdesc_nodup)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        exact Nat.ne_of_lt hij (congrArg Fin.val this)
      exact lt_of_le_of_ne hge hne.symm
    let σFun : Fin n → Fin n := fun i =>
      if h1 : i.val < n - u then (pref ⟨i.val, h1⟩).val
      else if h2 : i.val = n - u then a
      else descList[i.val - (n - u + 1)]'(by omega)
    have hσ_inj : Function.Injective σFun := by
      intro i j heq
      by_cases hi1 : i.val < n - u <;> by_cases hj1 : j.val < n - u
      · simp only [σFun, dite_eq_left hi1, dite_eq_left hj1] at heq
        exact Fin.ext (congrArg (Fin.val (n := n - u)) (pref.injective (Subtype.ext heq)))
      · by_cases hj2 : j.val = n - u
        · simp only [σFun, dite_eq_left hi1, dite_eq_right hj1, dite_eq_left hj2] at heq
          exact absurd (heq ▸ ha_mem) (pref ⟨i.val, hi1⟩).property
        · simp only [σFun, dite_eq_left hi1, dite_eq_right hj1, dite_eq_right hj2] at heq
          have hmem : descList[j.val - (n - u + 1)]'(by omega) ∈ S :=
            Finset.mem_of_mem_erase ((hdesc_mem _).mp (List.getElem_mem _))
          exact absurd (heq ▸ hmem) (pref ⟨i.val, hi1⟩).property
      · by_cases hi2 : i.val = n - u
        · simp only [σFun, dite_eq_right hi1, dite_eq_left hi2, dite_eq_left hj1] at heq
          exact absurd (heq.symm ▸ ha_mem) (pref ⟨j.val, hj1⟩).property
        · simp only [σFun, dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hj1] at heq
          have hmem : descList[i.val - (n - u + 1)]'(by omega) ∈ S :=
            Finset.mem_of_mem_erase ((hdesc_mem _).mp (List.getElem_mem _))
          exact absurd (heq.symm ▸ hmem) (pref ⟨j.val, hj1⟩).property
      · by_cases hi2 : i.val = n - u <;> by_cases hj2 : j.val = n - u
        · exact Fin.ext (by omega)
        · simp only [σFun, dite_eq_right hi1, dite_eq_left hi2, dite_eq_right hj1,
            dite_eq_right hj2] at heq
          have hmem : a ∈ R := heq ▸ ((hdesc_mem _).mp (List.getElem_mem _))
          exact absurd hmem (Finset.notMem_erase a S)
        · simp only [σFun, dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1,
            dite_eq_left hj2] at heq
          have hmem : a ∈ R := heq.symm ▸ ((hdesc_mem _).mp (List.getElem_mem _))
          exact absurd hmem (Finset.notMem_erase a S)
        · simp only [σFun, dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1,
            dite_eq_right hj2] at heq
          have hidx := (List.nodup_iff_injective_getElem.mp hdesc_nodup)
            (a₁ := ⟨i.val - (n - u + 1), by omega⟩) (a₂ := ⟨j.val - (n - u + 1), by omega⟩) heq
          have hval := congrArg Fin.val hidx
          dsimp at hval
          exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ_dom : σ ∈ Dom := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hu2, hun, ?_, ?_⟩
      · intro j hj hge
        change σFun ⟨j + 1, hj⟩ < σFun ⟨j, by omega⟩
        simp only [σFun, dite_eq_right (by omega : ¬j + 1 < n - u),
          dite_eq_right (by omega : ¬j + 1 = n - u),
          dite_eq_right (by omega : ¬j < n - u),
          dite_eq_right (by omega : ¬j = n - u)]
        exact hdesc_anti (j - (n - u + 1)) (j + 1 - (n - u + 1)) (by omega) (by omega) (by omega)
      · intro h1 h2
        change σFun ⟨n - u, h1⟩ < σFun ⟨n - u + 1, h2⟩
        simp only [σFun, dite_eq_right (by omega : ¬n - u < n - u),
          dite_eq_right (by omega : ¬n - u + 1 < n - u),
          dite_eq_right (by omega : ¬n - u + 1 = n - u), ↓reduceDIte]
        have hzero : n - u + 1 - (n - u + 1) = 0 := Nat.sub_self _
        obtain ⟨b, hbS, hab⟩ := ha_lt
        have hbR : b ∈ R := Finset.mem_erase.mpr ⟨ne_of_gt hab, hbS⟩
        obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.mp ((hdesc_mem b).mpr hbR)
        have hle : descList[k] ≤ descList[0]'(by omega) := by
          by_cases hk0 : k = 0
          · subst hk0; exact le_rfl
          · exact le_of_lt (hdesc_anti 0 k (by omega) hk (by omega))
        have h0eq : descList[n - u + 1 - (n - u + 1)]'(by omega) = descList[0]'(by omega) := by
          congr 1
        rw [h0eq]
        exact lt_of_lt_of_le (hbk ▸ hab) hle
    ⟨σ, hσ_dom⟩
  have hleft : Function.LeftInverse ofCod toCod := by
    rintro ⟨σ, hσ⟩
    ext i
    have hσ' : HasChangedSuffixLen n u σ := (Finset.mem_filter.mp hσ).2
    by_cases hi1 : i.val < n - u
    · simp only [ofCod, toCod, Equiv.ofBijective_apply, dite_eq_left hi1]
    · by_cases hi2 : i.val = n - u
      · simp only [ofCod, toCod, Equiv.ofBijective_apply, dite_eq_right hi1, dite_eq_left hi2]
        exact congrArg (fun j => (σ j).val) (Fin.ext hi2.symm)
      · -- On `n - u + 1 .. n - 1`, `σ` is strictly decreasing and enumerates `R`, so it must equal
        -- the unique strictly decreasing sorted list `R.sort (· ≥ ·)`.
        have hlist_eq :
            ((Finset.univ.filter fun j : Fin n => n - u ≤ j.val).image σ |>.erase
              (σ ⟨n - u, by omega⟩)).sort (· ≥ ·) =
            (List.range (u - 1)).map fun k =>
              if hk : n - u + 1 + k < n then σ ⟨n - u + 1 + k, hk⟩ else ⟨0, by omega⟩ := by
          let L2 := (List.range (u - 1)).map fun k =>
            if hk : n - u + 1 + k < n then σ ⟨n - u + 1 + k, hk⟩ else ⟨0, by omega⟩
          let R' := ((Finset.univ.filter fun j : Fin n => n - u ≤ j.val).image σ).erase
            (σ ⟨n - u, by omega⟩)
          have hperm : L2.Perm (R'.sort (· ≥ ·)) := by
            refine (List.perm_ext_iff_of_nodup ?_ (R'.sort_nodup (· ≥ ·))).mpr fun x => ?_
            · rw [List.nodup_map_iff_inj_on List.nodup_range]
              intro k1 hk1 k2 hk2 hkeq
              rw [List.mem_range] at hk1 hk2
              simp only [dite_eq_left (by omega : n - u + 1 + k1 < n),
                dite_eq_left (by omega : n - u + 1 + k2 < n)] at hkeq
              have := congrArg Fin.val (σ.injective hkeq)
              dsimp at this
              omega
            · rw [Finset.mem_sort]
              simp only [L2, R', List.mem_map, List.mem_range, Finset.mem_erase, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨k, hk, rfl⟩
                rw [dite_eq_left (by omega)]
                refine ⟨fun h => ?_, ⟨n - u + 1 + k, by omega⟩, by dsimp; omega, rfl⟩
                have := congrArg Fin.val (σ.injective h); dsimp at this; omega
              · rintro ⟨hne, j, hj, rfl⟩
                have hjne : j.val ≠ n - u := fun h => hne (by congr 1; exact Fin.ext h)
                refine ⟨j.val - (n - u + 1), by omega, ?_⟩
                rw [dite_eq_left (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
          have hpair : L2.Pairwise (· ≥ ·) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simp only [L2, List.length_map, List.length_range] at ha hb
            simp only [L2, List.getElem_map, List.getElem_range,
              dite_eq_left (by omega : n - u + 1 + a < n),
              dite_eq_left (by omega : n - u + 1 + b < n)]
            suffices ∀ d, (hd : n - u + 1 + a + d < n) →
                σ ⟨n - u + 1 + a + d, hd⟩ ≤ σ ⟨n - u + 1 + a, by omega⟩ by
              have := this (b - a) (by omega)
              convert this using 2
              exact Fin.ext (by dsimp; omega)
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ih =>
              intro hd
              have hstep := hσ'.2.2.1 (n - u + 1 + a + d) (by omega) (by omega)
              have hprev := ih (by omega)
              have hlt : σ ⟨n - u + 1 + a + (d + 1), hd⟩ < σ ⟨n - u + 1 + a + d, by omega⟩ := by
                convert hstep using 2
              exact le_trans (le_of_lt hlt) hprev
          exact (List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => le_antisymm h2 h1)
            (Finset.pairwise_sort R' (· ≥ ·)) hpair hperm.symm)
        simp only [ofCod, toCod, Equiv.ofBijective_apply, dite_eq_right hi1, dite_eq_right hi2]
        have hget : (((Finset.univ.filter fun j : Fin n => n - u ≤ j.val).image σ |>.erase
            (σ ⟨n - u, by omega⟩)).sort (· ≥ ·))[i.val - (n - u + 1)]'(by
              rw [hlist_eq]; simp; omega) = σ i := by
          simp only [hlist_eq, List.getElem_map, List.getElem_range,
            dite_eq_left (by omega : n - u + 1 + (i.val - (n - u + 1)) < n)]
          congr 1; exact Fin.ext (by dsimp; omega)
        exact congrArg Fin.val hget
  have hright : Function.RightInverse ofCod toCod := by
    rintro ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩
    have hS_eq :
        (Finset.univ.filter fun i : Fin n => n - u ≤ i.val).image
          (ofCod ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩).val = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        change (if h1 : i.val < n - u then (pref ⟨i.val, h1⟩).val
          else if h2 : i.val = n - u then a
          else ((S.erase a).sort (· ≥ ·))[i.val - (n - u + 1)]'(by
            rw [Finset.length_sort, Finset.card_erase_of_mem ha_mem,
              (Finset.mem_powersetCard.mp hS_mem).2]; omega)) ∈ S
        rw [dite_eq_right (by omega)]
        by_cases h2 : i.val = n - u
        · rw [dite_eq_left h2]; exact ha_mem
        · rw [dite_eq_right h2]
          exact Finset.mem_of_mem_erase ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
      · intro hxS
        by_cases hxa : x = a
        · subst x
          refine ⟨⟨n - u, by omega⟩, le_rfl, ?_⟩
          change (if h1 : n - u < n - u then _ else if h2 : n - u = n - u then a else _) = a
          simp
        · have hxR : x ∈ (S.erase a).sort (· ≥ ·) :=
            (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_erase.mpr ⟨hxa, hxS⟩)
          obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxR
          have hk_lt : k < u - 1 := by
            rwa [Finset.length_sort, Finset.card_erase_of_mem ha_mem,
              (Finset.mem_powersetCard.mp hS_mem).2] at hk
          refine ⟨⟨n - u + 1 + k, by omega⟩, by dsimp; omega, ?_⟩
          change (if h1 : n - u + 1 + k < n - u then _
            else if h2 : n - u + 1 + k = n - u then _
            else ((S.erase a).sort (· ≥ ·))[n - u + 1 + k - (n - u + 1)]'_) = x
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hsub : n - u + 1 + k - (n - u + 1) = k := by omega
          simpa [hsub] using hkx
    have ha_eq : (ofCod ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩).val ⟨n - u, by omega⟩ = a := by
      change (if h1 : n - u < n - u then _ else if h2 : n - u = n - u then a else _) = a
      simp
    have hpref_eq : ∀ i : Fin (n - u),
        (ofCod ⟨⟨S, hS_mem⟩, ⟨a, ha_mem, ha_lt⟩, pref⟩).val ⟨i.val, by omega⟩ = (pref i).val := by
      intro i
      change (if h1 : i.val < n - u then (pref ⟨i.val, h1⟩).val else _) = (pref i).val
      rw [dite_eq_left i.isLt]
    have hcod_ext : ∀ {S₁ S₂ : SubU} (hS : S₁ = S₂)
        {p₁ : {x : Fin n // x ∈ S₁.val ∧ ∃ b ∈ S₁.val, x < b} ×
          (Fin (n - u) ≃ {x : Fin n // x ∉ S₁.val})}
        {p₂ : {x : Fin n // x ∈ S₂.val ∧ ∃ b ∈ S₂.val, x < b} ×
          (Fin (n - u) ≃ {x : Fin n // x ∉ S₂.val})},
        p₁.1.val = p₂.1.val → (∀ i, (p₁.2 i).val = (p₂.2 i).val) →
        (⟨S₁, p₁⟩ : Cod) = ⟨S₂, p₂⟩ := by
      rintro S₁ _ rfl ⟨⟨a₁, _⟩, f₁⟩ ⟨⟨a₂, _⟩, f₂⟩ ha hf
      congr 1
      exact Prod.ext (Subtype.ext ha) (Equiv.ext fun i => Subtype.ext (hf i))
    exact hcod_ext (Subtype.ext hS_eq) ha_eq hpref_eq
  have hbij : Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ Dom} = Fintype.card Cod :=
    Fintype.card_congr ⟨toCod, ofCod, hleft, hright⟩
  rw [Fintype.card_coe] at hbij
  exact hbij

/-- **Exact sum identity for lexicographical suffix lengths** (`main.tex:572`, corrected factor
`(n - u)!`):
`∑_{u=2}^n u · (u - 1) · C(n, u) · (n - u)! = ∑_{u=2}^n n! / (u - 2)!`. -/
theorem sum_lex_suffix_lengths_eq (n : ℕ) :
    (∑ u ∈ Finset.Icc 2 n, u * (u - 1) * n.choose u * (n - u).factorial) =
      ∑ u ∈ Finset.Icc 2 n, n.factorial / (u - 2).factorial := by
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  have hchoose := Nat.choose_mul_factorial_mul_factorial hu.2
  have hufac : u.factorial = u * (u - 1) * (u - 2).factorial := by
    have h1 : u = (u - 2) + 2 := by omega
    conv_lhs => rw [h1]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have h2 : (u - 2) + 1 = u - 1 := by omega
    have h3 : (u - 1) + 1 = u := by omega
    rw [h2, h3, mul_assoc]
  have hmul : (u * (u - 1) * n.choose u * (n - u).factorial) * (u - 2).factorial = n.factorial := by
    calc (u * (u - 1) * n.choose u * (n - u).factorial) * (u - 2).factorial
        = n.choose u * (u * (u - 1) * (u - 2).factorial) * (n - u).factorial := by ring
      _ = n.choose u * u.factorial * (n - u).factorial := by rw [← hufac]
      _ = n.factorial := hchoose
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) hmul

/-- **Amortized `O(1)` suffix-length bound** (`main.tex:572-574`): for every `n ≥ 2`, the total
changed suffix length across all `n! - 1` consecutive lexicographical permutation pairs is
strictly less than `n! · e`. -/
theorem sum_lex_suffix_lengths_lt_exp {n : ℕ} (hn : 2 ≤ n) :
    (∑ u ∈ Finset.Icc 2 n, ((u * (u - 1) * n.choose u * (n - u).factorial : ℕ) : ℝ)) <
      (n.factorial : ℝ) * Real.exp 1 := by
  have hnat : ∀ u ∈ Finset.Icc 2 n,
      ((u * (u - 1) * n.choose u * (n - u).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((u - 2).factorial : ℝ) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hchoose := Nat.choose_mul_factorial_mul_factorial hu.2
    have hufac : u.factorial = u * (u - 1) * (u - 2).factorial := by
      have h1 : u = (u - 2) + 2 := by omega
      conv_lhs => rw [h1]
      rw [Nat.factorial_succ, Nat.factorial_succ]
      have h2 : (u - 2) + 1 = u - 1 := by omega
      have h3 : (u - 1) + 1 = u := by omega
      rw [h2, h3, mul_assoc]
    have hmul :
        (u * (u - 1) * n.choose u * (n - u).factorial) * (u - 2).factorial = n.factorial := by
      calc (u * (u - 1) * n.choose u * (n - u).factorial) * (u - 2).factorial
          = n.choose u * (u * (u - 1) * (u - 2).factorial) * (n - u).factorial := by ring
        _ = n.choose u * u.factorial * (n - u).factorial := by rw [← hufac]
        _ = n.factorial := hchoose
    have hpos : ((u - 2).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hpos]
    exact_mod_cast hmul
  rw [Finset.sum_congr rfl hnat]
  have hreindex :
      (∑ u ∈ Finset.Icc 2 n, (n.factorial : ℝ) / ((u - 2).factorial : ℝ)) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n - 1), (1 : ℝ) / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun k => k + 2)
      (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun a _ b _ h => by dsimp at h; omega)
      (fun u hu => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hu
        exact ⟨u - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩)
      fun k _ => by simp [div_eq_mul_inv]
  rw [hreindex]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hfac_pos
  have hsum_le :
      (∑ k ∈ Finset.range n, (1 : ℝ) ^ k / (k.factorial : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) n
  have hsplit :
      (∑ k ∈ Finset.range n, (1 : ℝ) ^ k / (k.factorial : ℝ)) =
      (∑ k ∈ Finset.range (n - 1), (1 : ℝ) / (k.factorial : ℝ)) +
        (1 : ℝ) / ((n - 1).factorial : ℝ) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq]
    rw [Finset.sum_range_succ]
    simp
  have hlast_pos : (0 : ℝ) < (1 : ℝ) / ((n - 1).factorial : ℝ) := by positivity
  linarith

/-- **Formalization Note 2 counterexample** (`main.tex:570, 572`): at `n = 3`, using the literal
`u!` factor printed on line 572 gives LHS `48`, whereas the RHS evaluates to `12`. -/
theorem counterexample_lex_perm_typo :
    (∑ u ∈ Finset.Icc 2 3, u * (u - 1) * Nat.choose 3 u * u.factorial) = 48 ∧
    (∑ u ∈ Finset.Icc 2 3, Nat.factorial 3 / (u - 2).factorial) = 12 ∧
    (∑ u ∈ Finset.Icc 2 3, u * (u - 1) * Nat.choose 3 u * u.factorial) ≠
      ∑ u ∈ Finset.Icc 2 3, Nat.factorial 3 / (u - 2).factorial := by
  decide

/-! ### Section 4.3.3: MST Component-Connection Cost Invariance -/

/-- **Component-connection invariance** (`main.tex:587`): if an acyclic forest `F` already spans
every positive-demand pair (`¬F.Reachable i j → W i j = 0`), then any two ways of completing `F`
into a tree yield the exact same network cost. -/
theorem mst_component_connection_invariance {V : Type*} [Fintype V]
    {F T₁ T₂ : SimpleGraph V} {W : V → V → ℕ}
    (h1 : F ≤ T₁) (h2 : F ≤ T₂) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hW : ∀ i j, ¬F.Reachable i j → W i j = 0) :
    networkCost W T₁ = networkCost W T₂ := by
  rw [networkCost_eq_sum, networkCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hreach : F.Reachable i j
  · rw [← dist_eq_of_le_of_isAcyclic h1 hT₁.isAcyclic hreach,
      ← dist_eq_of_le_of_isAcyclic h2 hT₂.isAcyclic hreach]
  · rw [hW i j hreach, zero_mul, zero_mul]

/-! ### Section 4.4.1: Edge Switch Operator -/

/-- **Edge switch operator** (`main.tex:595-597`): switching the neighborhoods of the endpoints
of an edge `uv` in `T` is precisely relabeling `T` by the transposition `Equiv.swap u v`. -/
@[expose] def edgeSwitch {V : Type*} [DecidableEq V] (T : SimpleGraph V) (u v : V) :
    SimpleGraph V :=
  T.comap (Equiv.swap u v)

/-- The edge switch operator preserves the `IsBinaryTree` property. -/
theorem isBinaryTree_edgeSwitch {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : IsBinaryTree T) (u v : V) :
    IsBinaryTree (edgeSwitch T u v) := by
  let iso : T ≃g edgeSwitch T u v :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        simp [edgeSwitch] }
  exact hT.iso iso

/-- **Exact distance changes under edge switch** (`main.tex:625-631`):
for an edge `uv` of a tree `T` splitting `T \ {uv}` into `u`-component `U` and `v`-component
`V_c`:
1. `D_{T'}(u, v) = 1 = D_T(u, v)`;
2. for `i ∈ U \ {u}`, `D_{T'}(i, u) = D_T(i, u) + 1` and `D_{T'}(i, v) + 1 = D_T(i, v)`;
3. for `j ∈ V_c \ {v}`, `D_{T'}(j, v) = D_T(j, v) + 1` and `D_{T'}(j, u) + 1 = D_T(j, u)`;
4. for all `x, y ∉ {u, v}`, `D_{T'}(x, y) = D_T(x, y)`. -/
theorem edgeSwitch_dist_cases {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    let S := edgeSwitch T u v
    let T' := T.deleteEdges {s(u, v)}
    S.dist u v = T.dist u v ∧
    (∀ i, T'.Reachable u i → i ≠ u →
      S.dist i u = T.dist i u + 1 ∧ S.dist i v + 1 = T.dist i v) ∧
    (∀ j, T'.Reachable v j → j ≠ v →
      S.dist j v = T.dist j v + 1 ∧ S.dist j u + 1 = T.dist j u) ∧
    (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → S.dist x y = T.dist x y) := by
  intro S T'
  let iso : S ≃g T :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := Iff.rfl }
  have hdist : ∀ a b, S.dist a b = T.dist (Equiv.swap u v a) (Equiv.swap u v b) :=
    fun a b => (iso.dist_eq a b).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdist, Equiv.swap_apply_left, Equiv.swap_apply_right, T.dist_comm]
  · intro i hi hiu
    have hiv : i ≠ v := by rintro rfl; exact not_reachable_deleteEdge hT huv hi
    have hswap : Equiv.swap u v i = i := Equiv.swap_apply_of_ne_of_ne hiu hiv
    have hdv : T.dist i v = T.dist i u + 1 := dist_eq_add_one_of_deleteEdge hT huv hi
    rw [hdist i u, hdist i v, hswap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨hdv, hdv.symm⟩
  · intro j hj hjv
    have hju : j ≠ u := by rintro rfl; exact not_reachable_deleteEdge hT huv hj.symm
    have hswap : Equiv.swap u v j = j := Equiv.swap_apply_of_ne_of_ne hju hjv
    have hdu : T.dist j u = T.dist j v + 1 := by
      have hsymm : T.deleteEdges {s(v, u)} = T.deleteEdges {s(u, v)} := by rw [Sym2.eq_swap]
      exact dist_eq_add_one_of_deleteEdge hT huv.symm (hsymm ▸ hj)
    rw [hdist j v, hdist j u, hswap, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact ⟨hdu, hdu.symm⟩
  · intro x y hxu hxv hyu hyv
    rw [hdist, Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- **Exact incremental cost-change formula for edge switch** (`main.tex:625-633`):
for symmetric demand `W`, the change in `networkCost` depends only on the components `U`, `V_c`
and the rows of `W` incident to `u` and `v`. -/
theorem edgeSwitch_networkCost_diff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {W : V → V → ℕ} (hW : ∀ i j, W i j = W j i) :
    let _ : DecidablePred (fun x => (T.deleteEdges {s(u, v)}).Reachable u x) := Classical.decPred _
    let _ : DecidablePred (fun x => (T.deleteEdges {s(u, v)}).Reachable v x) := Classical.decPred _
    let U : Finset V :=
      (Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable u x).erase u
    let Vc : Finset V :=
      (Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable v x).erase v
    (networkCost W (edgeSwitch T u v) : ℤ) - (networkCost W T : ℤ) =
      2 * ((∑ i ∈ U, ((W i u : ℤ) - (W i v : ℤ))) +
        (∑ j ∈ Vc, ((W j v : ℤ) - (W j u : ℤ)))) := by
  intro _ _ U Vc
  let T' := T.deleteEdges {s(u, v)}
  set S := edgeSwitch T u v
  obtain ⟨huv_eq, hU_cases, hV_cases, hrest_cases⟩ := edgeSwitch_dist_cases hT huv
  have hne_uv : u ≠ v := huv.ne
  -- Partition `V` into `{u}`, `{v}`, `U`, `Vc`.
  have hpart : ∀ x : V, x = u ∨ x = v ∨ x ∈ U ∨ x ∈ Vc := by
    intro x
    by_cases hxu : x = u
    · exact Or.inl hxu
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    rcases reachable_deleteEdge_or hT u v x with hru | hrv
    · exact Or.inr (Or.inr (Or.inl
        (Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr
        (Finset.mem_erase.mpr ⟨hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩⟩)))
  have hdisj_UV : Disjoint U Vc := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    exact not_reachable_deleteEdge hT huv
      ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hxU)).2.trans
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxV)).2.symm)
  have hu_not_U : u ∉ U := Finset.notMem_erase _ _
  have hv_not_V : v ∉ Vc := Finset.notMem_erase _ _
  have hv_not_U : v ∉ U := fun h =>
    not_reachable_deleteEdge hT huv (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have hu_not_V : u ∉ Vc := fun h =>
    not_reachable_deleteEdge hT huv (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2.symm
  have huniv_eq : (Finset.univ : Finset V) = insert u (insert v (U ∪ Vc)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    exact hpart x
  have hsum_split : ∀ f : V → ℤ,
      ∑ x : V, f x = f u + f v + (∑ x ∈ U, f x) + (∑ x ∈ Vc, f x) := by
    intro f
    conv_lhs => rw [huniv_eq]
    rw [Finset.sum_insert (by simp [hne_uv, hu_not_U, hu_not_V]),
      Finset.sum_insert (by simp [hv_not_U, hv_not_V]),
      Finset.sum_union hdisj_UV]
    ring
  have hdiff_sum :
      (networkCost W S : ℤ) - (networkCost W T : ℤ) =
      ∑ i : V, ∑ j : V, (W i j : ℤ) * ((S.dist i j : ℤ) - (T.dist i j : ℤ)) := by
    rw [networkCost_eq_sum, networkCost_eq_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff_sum]
  have hrow_u :
      (∑ j : V, (W u j : ℤ) * ((S.dist u j : ℤ) - (T.dist u j : ℤ))) =
      (∑ i ∈ U, (W i u : ℤ)) - (∑ j ∈ Vc, (W j u : ℤ)) := by
    rw [hsum_split]
    have h1 : (S.dist u u : ℤ) - (T.dist u u : ℤ) = 0 := by simp [SimpleGraph.dist_self]
    have h2 : (S.dist u v : ℤ) - (T.dist u v : ℤ) = 0 := by rw [huv_eq]; ring
    have hU : ∑ i ∈ U, (W u i : ℤ) * ((S.dist u i : ℤ) - (T.dist u i : ℤ)) =
        ∑ i ∈ U, (W i u : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := hU_cases i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        (Finset.ne_of_mem_erase hi)
      rw [S.dist_comm, T.dist_comm, hi1.1, hW u i]
      push_cast; ring
    have hV : ∑ j ∈ Vc, (W u j : ℤ) * ((S.dist u j : ℤ) - (T.dist u j : ℤ)) =
        -(∑ j ∈ Vc, (W j u : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := hV_cases j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        (Finset.ne_of_mem_erase hj)
      rw [S.dist_comm, T.dist_comm, ← hj1.2, hW u j]
      push_cast; ring
    rw [h1, h2, hU, hV]
    ring
  have hrow_v :
      (∑ j : V, (W v j : ℤ) * ((S.dist v j : ℤ) - (T.dist v j : ℤ))) =
      (∑ j ∈ Vc, (W j v : ℤ)) - (∑ i ∈ U, (W i v : ℤ)) := by
    rw [hsum_split]
    have h1 : (S.dist v u : ℤ) - (T.dist v u : ℤ) = 0 := by
      rw [S.dist_comm, T.dist_comm, huv_eq]; ring
    have h2 : (S.dist v v : ℤ) - (T.dist v v : ℤ) = 0 := by simp [SimpleGraph.dist_self]
    have hU : ∑ i ∈ U, (W v i : ℤ) * ((S.dist v i : ℤ) - (T.dist v i : ℤ)) =
        -(∑ i ∈ U, (W i v : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := hU_cases i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        (Finset.ne_of_mem_erase hi)
      rw [S.dist_comm, T.dist_comm, ← hi1.2, hW v i]
      push_cast; ring
    have hV : ∑ j ∈ Vc, (W v j : ℤ) * ((S.dist v j : ℤ) - (T.dist v j : ℤ)) =
        ∑ j ∈ Vc, (W j v : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := hV_cases j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        (Finset.ne_of_mem_erase hj)
      rw [S.dist_comm, T.dist_comm, hj1.1, hW v j]
      push_cast; ring
    rw [h1, h2, hU, hV]
    ring
  have hrow_U : ∀ i ∈ U,
      (∑ j : V, (W i j : ℤ) * ((S.dist i j : ℤ) - (T.dist i j : ℤ))) =
      (W i u : ℤ) - (W i v : ℤ) := by
    intro i hi
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hiv : i ≠ v := fun h => hv_not_U (h ▸ hi)
    have hi1 := hU_cases i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2 hiu
    rw [hsum_split]
    have hU0 : ∑ j ∈ U, (W i j : ℤ) * ((S.dist i j : ℤ) - (T.dist i j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hrest_cases i j hiu hiv (Finset.ne_of_mem_erase hj) (fun h => hv_not_U (h ▸ hj))]; ring
    have hV0 : ∑ j ∈ Vc, (W i j : ℤ) * ((S.dist i j : ℤ) - (T.dist i j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hrest_cases i j hiu hiv (fun h => hu_not_V (h ▸ hj)) (Finset.ne_of_mem_erase hj)]; ring
    rw [hU0, hV0, hi1.1, ← hi1.2]
    push_cast; ring
  have hrow_V : ∀ j ∈ Vc,
      (∑ k : V, (W j k : ℤ) * ((S.dist j k : ℤ) - (T.dist j k : ℤ))) =
      (W j v : ℤ) - (W j u : ℤ) := by
    intro j hj
    have hju : j ≠ u := fun h => hu_not_V (h ▸ hj)
    have hjv : j ≠ v := Finset.ne_of_mem_erase hj
    have hj1 := hV_cases j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2 hjv
    rw [hsum_split]
    have hU0 : ∑ k ∈ U, (W j k : ℤ) * ((S.dist j k : ℤ) - (T.dist j k : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hrest_cases j k hju hjv (Finset.ne_of_mem_erase hk) (fun h => hv_not_U (h ▸ hk))]; ring
    have hV0 : ∑ k ∈ Vc, (W j k : ℤ) * ((S.dist j k : ℤ) - (T.dist j k : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hrest_cases j k hju hjv (fun h => hu_not_V (h ▸ hk)) (Finset.ne_of_mem_erase hk)]; ring
    rw [hU0, hV0, hj1.1, ← hj1.2]
    push_cast; ring
  rw [hsum_split, hrow_u, hrow_v, Finset.sum_congr rfl hrow_U, Finset.sum_congr rfl hrow_V]
  simp only [U, Vc, Finset.sum_sub_distrib]
  ring

/-! ### Section 4.4.2 & 4.4.3: Random and Optimal Edge Replacement -/

/-- **Edge replacement operator** (`main.tex:639-641`): remove edge `uv` from `T` and reconnect
the two components via `u'v'`. -/
@[expose] def edgeReplace {V : Type*} (T : SimpleGraph V) (u v u' v' : V) : SimpleGraph V :=
  T.deleteEdges {s(u, v)} ⊔ edge u' v'

/-- Edge replacement preserves `IsBinaryTree` whenever `u'` and `v'` lie in opposite components
of `T \ {uv}` and have degree at most `2` in `T \ {uv}` (`main.tex:683`). -/
theorem isBinaryTree_edgeReplace {V : Type*} {T : SimpleGraph V}
    (hT : IsBinaryTree T) {u v u' v' : V} (huv : T.Adj u v)
    (hu' : (T.deleteEdges {s(u, v)}).Reachable u u')
    (hv' : (T.deleteEdges {s(u, v)}).Reachable v v')
    (hdu' : ((T.deleteEdges {s(u, v)}).neighborSet u').encard ≤ 2)
    (hdv' : ((T.deleteEdges {s(u, v)}).neighborSet v').encard ≤ 2) :
    IsBinaryTree (edgeReplace T u v u' v') := by
  classical
  let T' := T.deleteEdges {s(u, v)}
  refine ⟨isTree_replaceEdge hT.1 huv hu' hv', fun w => ?_⟩
  by_cases hwu' : w = u'
  · subst hwu'
    have hsub : (edgeReplace T u v w v').neighborSet w ⊆ insert v' (T'.neighborSet w) := by
      intro z hz
      simp only [edgeReplace, SimpleGraph.mem_neighborSet, sup_adj, edge_adj,
        Set.mem_insert_iff] at hz ⊢
      rcases hz with h1 | ⟨h2, _⟩
      · exact Or.inr h1
      · rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact absurd (hu'.trans hv'.symm) (not_reachable_deleteEdge hT.1 huv)
    calc ((edgeReplace T u v w v').neighborSet w).encard
        ≤ (insert v' (T'.neighborSet w)).encard := Set.encard_le_encard hsub
      _ ≤ (T'.neighborSet w).encard + 1 := Set.encard_insert_le _ _
      _ ≤ 2 + 1 := by gcongr
      _ = 3 := by norm_num
  by_cases hwv' : w = v'
  · subst hwv'
    have hsub : (edgeReplace T u v u' w).neighborSet w ⊆ insert u' (T'.neighborSet w) := by
      intro z hz
      simp only [edgeReplace, SimpleGraph.mem_neighborSet, sup_adj, edge_adj,
        Set.mem_insert_iff] at hz ⊢
      rcases hz with h1 | ⟨h2, _⟩
      · exact Or.inr h1
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd (hu'.trans hv'.symm) (not_reachable_deleteEdge hT.1 huv)
        · exact Or.inl rfl
    calc ((edgeReplace T u v u' w).neighborSet w).encard
        ≤ (insert u' (T'.neighborSet w)).encard := Set.encard_le_encard hsub
      _ ≤ (T'.neighborSet w).encard + 1 := Set.encard_insert_le _ _
      _ ≤ 2 + 1 := by gcongr
      _ = 3 := by norm_num
  · have hsub : (edgeReplace T u v u' v').neighborSet w ⊆ T.neighborSet w := by
      intro z hz
      simp only [edgeReplace, SimpleGraph.mem_neighborSet, sup_adj, edge_adj] at hz ⊢
      rcases hz with h1 | ⟨h2, _⟩
      · exact (T.deleteEdges_le _) h1
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hwu'
        · exact absurd h hwv'
    exact (Set.encard_le_encard hsub).trans (hT.2 w)

/-- **Optimal edge replacement additive decomposition** (`main.tex:766-770`):
for symmetric demand `W`, the cost of `edgeReplace T u v u' v'` splits additively into an
endpoint-independent base cost plus `2 · f_U(u') + 2 · f_V(v')`, so the optimal replacement
endpoints `u' ∈ U` and `v' ∈ V_c` can be chosen independently. -/
theorem edgeReplace_networkCost_decomp {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v u' v' : V} (huv : T.Adj u v)
    (hu' : (T.deleteEdges {s(u, v)}).Reachable u u')
    (hv' : (T.deleteEdges {s(u, v)}).Reachable v v')
    {W : V → V → ℕ} (hW : ∀ i j, W i j = W j i) :
    let _ : DecidablePred (fun x => (T.deleteEdges {s(u, v)}).Reachable u x) := Classical.decPred _
    let U : Finset V := Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable u x
    let Vc : Finset V := Finset.univ.filter fun x => ¬(T.deleteEdges {s(u, v)}).Reachable u x
    networkCost W (edgeReplace T u v u' v') =
      (∑ i ∈ U, ∑ j ∈ U, W i j * T.dist i j) +
      (∑ i ∈ Vc, ∑ j ∈ Vc, W i j * T.dist i j) +
      2 * (∑ i ∈ U, ∑ j ∈ Vc, W i j) +
      2 * (∑ i ∈ U, T.dist i u' * (∑ j ∈ Vc, W i j)) +
      2 * (∑ j ∈ Vc, T.dist j v' * (∑ i ∈ U, W i j)) := by
  intro _ U Vc
  let T' := T.deleteEdges {s(u, v)}
  set R := edgeReplace T u v u' v'
  have hVc_reach : ∀ y ∈ Vc, T'.Reachable v y := by
    intro y hy
    have hnot : ¬T'.Reachable u y := (Finset.mem_filter.mp hy).2
    exact (reachable_deleteEdge_or hT u v y).resolve_left hnot
  have hsplit : ∀ f : V → ℕ, ∑ x : V, f x = (∑ x ∈ U, f x) + (∑ x ∈ Vc, f x) := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => T'.Reachable u x) f).symm
  rw [networkCost_eq_sum, hsplit]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hUU : (∑ i ∈ U, ∑ j ∈ U, W i j * R.dist i j) = ∑ i ∈ U, ∑ j ∈ U, W i j * T.dist i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    dsimp only [R, edgeReplace]
    rw [dist_replaceEdge_same hT huv hu' hv'
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)]
  have hVV : (∑ i ∈ Vc, ∑ j ∈ Vc, W i j * R.dist i j) =
      ∑ i ∈ Vc, ∑ j ∈ Vc, W i j * T.dist i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    dsimp only [R, edgeReplace]
    rw [dist_replaceEdge_same hT huv hu' hv'
      ((hVc_reach i hi).symm.trans (hVc_reach j hj))]
  have hUV : (∑ i ∈ U, ∑ j ∈ Vc, W i j * R.dist i j) =
      (∑ i ∈ U, ∑ j ∈ Vc, W i j) +
      (∑ i ∈ U, T.dist i u' * (∑ j ∈ Vc, W i j)) +
      (∑ j ∈ Vc, T.dist j v' * (∑ i ∈ U, W i j)) := by
    have hterm : ∀ i ∈ U, ∀ j ∈ Vc,
        W i j * R.dist i j = W i j + T.dist i u' * W i j + T.dist j v' * W i j := by
      intro i hi j hj
      dsimp only [R, edgeReplace]
      rw [dist_replaceEdge_across hT huv hu' hv' (Finset.mem_filter.mp hi).2 (hVc_reach j hj),
        T.dist_comm (u := v') (v := j)]
      ring
    have h1 : (∑ i ∈ U, ∑ j ∈ Vc, W i j * R.dist i j) =
        ∑ i ∈ U, ∑ j ∈ Vc, (W i j + T.dist i u' * W i j + T.dist j v' * W i j) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
  have hVU : (∑ i ∈ Vc, ∑ j ∈ U, W i j * R.dist i j) =
      ∑ i ∈ U, ∑ j ∈ Vc, W i j * R.dist i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, R.dist_comm]
  rw [hUU, hVV, hVU, hUV]
  ring

/-- **Adjacent-vertex traversal delta for optimal edge replacement** (`main.tex:768`, Fig. 4):
moving the connection endpoint `u'` across an edge `u'w'` inside component `U` decreases the
objective `f_U(x) = ∑_{i ∈ U} D_T(i, x) · w(i)` by `∑_{i ∈ A} w(i)` (vertices closer to `w'`) and
increases it by `∑_{i ∈ B} w(i)` (vertices closer to `u'`). -/
theorem optimalReplace_step_delta {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {u' w' : V} (huw : T.Adj u' w')
    (U : Finset V) (w : V → ℕ) :
    let _ : DecidablePred (fun x => (T.deleteEdges {s(u', w')}).Reachable w' x) :=
      Classical.decPred _
    let A : Finset V := U.filter fun x => (T.deleteEdges {s(u', w')}).Reachable w' x
    let B : Finset V := U.filter fun x => ¬(T.deleteEdges {s(u', w')}).Reachable w' x
    (∑ i ∈ U, (T.dist i w' : ℤ) * (w i : ℤ)) - (∑ i ∈ U, (T.dist i u' : ℤ) * (w i : ℤ)) =
      (∑ i ∈ B, (w i : ℤ)) - (∑ i ∈ A, (w i : ℤ)) := by
  intro _ A B
  let T' := T.deleteEdges {s(u', w')}
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not U (fun x => T'.Reachable w' x)]
  have hA : (∑ i ∈ A, ((T.dist i w' : ℤ) * (w i : ℤ) - (T.dist i u' : ℤ) * (w i : ℤ))) =
      -(∑ i ∈ A, (w i : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hri : T'.Reachable w' i := (Finset.mem_filter.mp hi).2
    have hsymm : T.deleteEdges {s(w', u')} = T' := by rw [Sym2.eq_swap]
    have hdu : T.dist i u' = T.dist i w' + 1 :=
      dist_eq_add_one_of_deleteEdge hT huw.symm (hsymm ▸ hri)
    rw [hdu]; push_cast; ring
  have hB : (∑ i ∈ B, ((T.dist i w' : ℤ) * (w i : ℤ) - (T.dist i u' : ℤ) * (w i : ℤ))) =
      ∑ i ∈ B, (w i : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : ¬T'.Reachable w' i := (Finset.mem_filter.mp hi).2
    have hri : T'.Reachable u' i := (reachable_deleteEdge_or hT u' w' i).resolve_right hnot
    have hdw : T.dist i w' = T.dist i u' + 1 := dist_eq_add_one_of_deleteEdge hT huw hri
    rw [hdw]; push_cast; ring
  change (∑ i ∈ A, _) + (∑ i ∈ B, _) = _
  rw [hA, hB]
  ring

/-! ### Section 4.4.4: Subtree Swap Operator -/

/-- **Subtree swap operator** (`main.tex:819`, Fig. 5): given two non-adjacent vertices `v₁, v₂`
with path-neighbors `u₁, u₂` on the unique `v₁`–`v₂` path in `T`, remove edges `v₁u₁` and `v₂u₂`
and add edges `v₁u₂` and `v₂u₁`. -/
@[expose] def subtreeSwap {V : Type*} (T : SimpleGraph V) (v₁ v₂ u₁ u₂ : V) : SimpleGraph V :=
  T.deleteEdges {s(v₁, u₁), s(v₂, u₂)} ⊔ edge v₁ u₂ ⊔ edge v₂ u₁

/-- Subtree swap along the unique path between two distinct non-adjacent vertices `v₁, v₂` in a
tree preserves `IsTree`, every vertex's degree, and therefore `IsBinaryTree` (`main.tex:819`). -/
theorem isBinaryTree_subtreeSwap {V : Type*} {T : SimpleGraph V}
    (hT : IsBinaryTree T) {v₁ v₂ u₁ u₂ : V} (hvne : v₁ ≠ v₂) (hnadj : ¬T.Adj v₁ v₂)
    {p : T.Walk v₁ v₂} (hp : p.IsPath)
    (hu₁ : T.Adj v₁ u₁ ∧ u₁ ∈ p.support)
    (hu₂ : T.Adj v₂ u₂ ∧ u₂ ∈ p.support) :
    IsBinaryTree (subtreeSwap T v₁ v₂ u₁ u₂) ∧
    ∀ w : V, ((subtreeSwap T v₁ v₂ u₁ u₂).neighborSet w).encard = (T.neighborSet w).encard := by
  classical
  -- First handle the degenerate case `u₁ = u₂` (`D_T(v₁, v₂) = 2`), where `subtreeSwap = T`.
  by_cases hu_eq : u₁ = u₂
  · subst hu_eq
    have heq : subtreeSwap T v₁ v₂ u₁ u₁ = T := by
      ext a b
      simp only [subtreeSwap, sup_adj, deleteEdges_adj, edge_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro ((⟨h, _, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
        · exact h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu₁.1
          · exact hu₁.1.symm
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu₂.1
          · exact hu₂.1.symm
      · intro h
        by_cases h1 : s(a, b) = s(v₁, u₁)
        · left; right; exact ⟨Sym2.eq_iff.mp h1, h.ne⟩
        · by_cases h2 : s(a, b) = s(v₂, u₁)
          · right; exact ⟨Sym2.eq_iff.mp h2, h.ne⟩
          · left; left; exact ⟨h, h1, h2⟩
    rw [heq]
    exact ⟨hT, fun _ => rfl⟩
  -- Non-degenerate case `u₁ ≠ u₂`: `v₁, v₂, u₁, u₂` are all pairwise distinct!
  have hv1u1 : v₁ ≠ u₁ := hu₁.1.ne
  have hv2u2 : v₂ ≠ u₂ := hu₂.1.ne
  have hv1u2 : v₁ ≠ u₂ := fun h => hnadj (h ▸ hu₂.1.symm)
  have hv2u1 : v₂ ≠ u₁ := fun h => hnadj (h ▸ hu₁.1)
  -- Check `u₁ = p.snd` and `u₂ = p.penultimate`, so `p` decomposes as `v₁ - u₁ ↝ u₂ - v₂`.
  have hnot_v1u2 : ¬T.Adj v₁ u₂ := by
    intro hadj
    have heq := hT.1.isAcyclic.eq_snd_of_adj_start hp hadj hu₂.2
    have heq1 := hT.1.isAcyclic.eq_snd_of_adj_start hp hu₁.1 hu₁.2
    exact hu_eq (heq1.trans heq.symm)
  have hnot_v2u1 : ¬T.Adj v₂ u₁ := by
    intro hadj
    have heq := hT.1.isAcyclic.eq_penultimate_of_adj_end hp hadj hu₁.2
    have heq2 := hT.1.isAcyclic.eq_penultimate_of_adj_end hp hu₂.1 hu₂.2
    exact hu_eq (heq.trans heq2.symm)
  -- Show the 3-component structure of `T₀ = T.deleteEdges {s(v₁, u₁), s(v₂, u₂)}`.
  let T₀ := T.deleteEdges {s(v₁, u₁), s(v₂, u₂)}
  have hT₀_acyc : T₀.IsAcyclic := hT.1.isAcyclic.anti (T.deleteEdges_le _)
  -- Extract the middle path `q` from `u₁` to `u₂` inside `T₀`.
  have hq_reach : T₀.Reachable u₁ u₂ := by
    have hp_snd : u₁ = p.snd := hT.1.isAcyclic.eq_snd_of_adj_start hp hu₁.1 hu₁.2
    have hp_pen : u₂ = p.penultimate := hT.1.isAcyclic.eq_penultimate_of_adj_end hp hu₂.1 hu₂.2
    cases p with
    | nil => exact absurd rfl hvne
    | @cons _ b _ h1b p1 =>
      have hbu1 : u₁ = b := by simpa using hp_snd
      subst hbu1
      rw [Walk.cons_isPath_iff] at hp
      cases p1 with
      | nil => exact absurd rfl hv2u1.symm
      | @cons _ c _ hbc p2 =>
        obtain ⟨w, qmid, hwv2, hqeq⟩ := Walk.exists_cons_eq_concat hbc p2
        have hp1_path : (Walk.cons hbc p2).IsPath := hp.1
        have hwu2 : u₂ = w := by
          have : (Walk.cons h1b (Walk.cons hbc p2)).penultimate = w := by
            rw [hqeq]
            change ((Walk.cons h1b qmid).concat hwv2).penultimate = w
            exact Walk.penultimate_concat _ _
          exact hp_pen.trans this
        subst hwu2
        have hqmid_sub : ∀ x ∈ qmid.support, x ∈ (Walk.cons hbc p2).support := by
          intro x hx
          rw [hqeq, Walk.support_concat, List.mem_append]
          exact Or.inl hx
        have hv1_not : v₁ ∉ qmid.support := fun hmem => hp.2 (hqmid_sub v₁ hmem)
        have hv2_not : v₂ ∉ qmid.support := by
          rw [hqeq, Walk.isPath_concat] at hp1_path
          exact hp1_path.2
        refine ⟨qmid.transfer T₀ fun e he => ?_⟩
        rw [edgeSet_deleteEdges]
        refine ⟨qmid.edges_subset_edgeSet he, fun hmem => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hv1_not (qmid.fst_mem_support_of_mem_edges he)
        · exact hv2_not (qmid.fst_mem_support_of_mem_edges he)
  -- `v₁` is disconnected from `{u₁, u₂}` in `T₀`; `v₂` is disconnected from `{u₁, u₂, v₁}`.
  have hnot_v1u1 : ¬T₀.Reachable v₁ u₁ := fun h =>
    not_reachable_deleteEdge hT.1 hu₁.1
      (h.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
  have hnot_v1u2_r : ¬T₀.Reachable v₁ u₂ := fun h => hnot_v1u1 (h.trans hq_reach.symm)
  have hnot_v2u2 : ¬T₀.Reachable v₂ u₂ := fun h =>
    not_reachable_deleteEdge hT.1 hu₂.1
      (h.mono (SimpleGraph.deleteEdges_anti
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hnot_v2u1_r : ¬T₀.Reachable v₂ u₁ := fun h => hnot_v2u2 (h.trans hq_reach)
  have hnot_v1v2 : ¬T₀.Reachable v₁ v₂ := by
    intro h
    have h1 : (T.deleteEdges {s(v₁, u₁)}).Reachable v₁ v₂ :=
      h.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    have h2 : (T.deleteEdges {s(v₁, u₁)}).Reachable u₁ v₂ :=
      (hq_reach.mono (SimpleGraph.deleteEdges_anti
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))).trans
        (by
          have : (T.deleteEdges {s(v₁, u₁)}).Adj u₂ v₂ := by
            rw [deleteEdges_adj]
            refine ⟨hu₂.1.symm, fun heq => ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨h', _⟩ | ⟨h', _⟩
            · exact hv1u2 h'.symm
            · exact hu_eq h'.symm
          exact this.reachable)
    exact not_reachable_deleteEdge hT.1 hu₁.1 (h1.trans h2.symm)
  -- Step 1: Adding `edge v₁ u₂` preserves acyclicity; Step 2: Adding `edge v₂ u₁` does too.
  let T₁ := T₀ ⊔ edge v₁ u₂
  have hT₁_acyc : T₁.IsAcyclic := hT₀_acyc.sup_edge_of_not_reachable hnot_v1u2_r
  have hnot_v2u1_T1 : ¬T₁.Reachable v₂ u₁ := by
    intro hreach
    obtain ⟨w, hw⟩ := hreach.exists_isPath
    by_cases hmem : s(v₁, u₂) ∈ w.edges
    · -- Split `w` before `s(v₁, u₂)`: either `v₂` reaches `v₁` or `v₂` reaches `u₂` in `T₀`!
      have : T₀.Reachable v₂ v₁ ∨ T₀.Reachable v₂ u₂ := by
        -- Prefix to the first hit of `{v₁, u₂}` avoids `s(v₁, u₂)`, hence lies in `T₀`.
        have hv1u2_in : v₁ ∈ w.support ∨ u₂ ∈ w.support :=
          Or.inl (w.fst_mem_support_of_mem_edges hmem)
        have hhit : ∀ {a b : V} (q : T₁.Walk a b), q.IsPath → (v₁ ∈ q.support ∨ u₂ ∈ q.support) →
            T₀.Reachable a v₁ ∨ T₀.Reachable a u₂ := by
          intro a b q hq hin
          induction q with
          | @nil x =>
            simp only [Walk.support_nil, List.mem_singleton] at hin
            rcases hin with rfl | rfl
            · exact Or.inl Reachable.rfl
            · exact Or.inr Reachable.rfl
          | @cons x y c hxy q' ih =>
            by_cases hx1 : x = v₁
            · subst hx1; exact Or.inl Reachable.rfl
            by_cases hx2 : x = u₂
            · subst hx2; exact Or.inr Reachable.rfl
            have hxy0 : T₀.Adj x y := by
              simp only [T₁, sup_adj, edge_adj] at hxy
              rcases hxy with h0 | ⟨he, _⟩
              · exact h0
              · rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact absurd rfl hx1
                · exact absurd rfl hx2
            rw [Walk.cons_isPath_iff] at hq
            have hin' : v₁ ∈ q'.support ∨ u₂ ∈ q'.support := by
              simp only [Walk.support_cons, List.mem_cons] at hin
              rcases hin with (h | h) | (h | h)
              · exact absurd h.symm hx1
              · exact Or.inl h
              · exact absurd h.symm hx2
              · exact Or.inr h
            rcases ih hq.1 hin' with hr | hr
            · exact Or.inl (hxy0.reachable.trans hr)
            · exact Or.inr (hxy0.reachable.trans hr)
        exact hhit w hw hv1u2_in
      rcases this with h1 | h2
      · exact hnot_v1v2 h1.symm
      · exact hnot_v2u2 h2
    · apply hnot_v2u1_r
      refine ⟨w.transfer T₀ fun e he => ?_⟩
      have heT1 : e ∈ T₁.edgeSet := w.edges_subset_edgeSet he
      simp only [T₁, edgeSet_sup, edgeSet_edge, Set.mem_union] at heT1
      rcases heT1 with h0 | h1
      · exact h0
      · exact absurd (Set.mem_singleton_iff.mp h1.1 ▸ he) hmem
  have hswap_acyc : (subtreeSwap T v₁ v₂ u₁ u₂).IsAcyclic :=
    hT₁_acyc.sup_edge_of_not_reachable hnot_v2u1_T1
  -- Connectivity: every `x` reaches `v₁`, `u₁` (or `u₂`), or `v₂` in `T₀`, all joined in `S`.
  have hT₀_tri : ∀ x : V, T₀.Reachable v₁ x ∨ T₀.Reachable u₁ x ∨ T₀.Reachable v₂ x := by
    intro x
    obtain ⟨w, hw⟩ := hT.1.connected.exists_isPath u₁ x
    have hsplit_walk : ∀ {a b : V} (q : T.Walk a b),
        (T₀.Reachable v₁ a ∨ T₀.Reachable u₁ a ∨ T₀.Reachable v₂ a) →
        (T₀.Reachable v₁ b ∨ T₀.Reachable u₁ b ∨ T₀.Reachable v₂ b) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons y z c hyz q' ih =>
        intro hy
        apply ih
        by_cases h1 : s(y, z) = s(v₁, u₁)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl Reachable.rfl)
          · exact Or.inl Reachable.rfl
        · by_cases h2 : s(y, z) = s(v₂, u₂)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inl hq_reach)
            · exact Or.inr (Or.inr Reachable.rfl)
          · have hyz0 : T₀.Adj y z := ⟨hyz, by simp [h1, h2]⟩
            rcases hy with hr | hr | hr
            · exact Or.inl (hr.trans hyz0.reachable)
            · exact Or.inr (Or.inl (hr.trans hyz0.reachable))
            · exact Or.inr (Or.inr (hr.trans hyz0.reachable))
    exact hsplit_walk w (Or.inr (Or.inl Reachable.rfl))
  have hswap_conn : (subtreeSwap T v₁ v₂ u₁ u₂).Connected := by
    have : Nonempty V := hT.1.connected.nonempty
    let S := subtreeSwap T v₁ v₂ u₁ u₂
    have hT0_le : T₀ ≤ S := le_sup_left.trans le_sup_left
    have hv1u2_adj : S.Adj v₁ u₂ := Or.inl (Or.inr (by simp [edge, hv1u2]))
    have hv2u1_adj : S.Adj v₂ u₁ := Or.inr (by simp [edge, hv2u1])
    have hreach_u1 : ∀ x : V, S.Reachable u₁ x := by
      intro x
      rcases hT₀_tri x with hr | hr | hr
      · exact ((hq_reach.mono hT0_le).trans hv1u2_adj.symm.reachable).trans (hr.mono hT0_le)
      · exact hr.mono hT0_le
      · exact hv2u1_adj.symm.reachable.trans (hr.mono hT0_le)
    exact ⟨fun x y => (hreach_u1 x).symm.trans (hreach_u1 y)⟩
  -- Every vertex's neighbor set has the exact same `encard` (via explicit neighbor-set bijection).
  have hdeg_eq : ∀ w : V,
      ((subtreeSwap T v₁ v₂ u₁ u₂).neighborSet w).encard = (T.neighborSet w).encard := by
    intro w
    let S := subtreeSwap T v₁ v₂ u₁ u₂
    have hadj_iff : ∀ a b : V, S.Adj a b ↔
        (T.Adj a b ∧ s(a, b) ≠ s(v₁, u₁) ∧ s(a, b) ≠ s(v₂, u₂)) ∨
        s(a, b) = s(v₁, u₂) ∨ s(a, b) = s(v₂, u₁) := by
      intro a b
      simp only [S, subtreeSwap, sup_adj, deleteEdges_adj, edge_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or, ne_eq, Sym2.eq_iff]
      constructor
      · rintro ((h | ⟨h, _⟩) | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · left; right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv1u2
          · exact hv1u2.symm
        · right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv2u1
          · exact hv2u1.symm
    have hswap_nbhd : ∀ (x y z : V), x ≠ y → x ≠ z → y ≠ z →
        T.Adj x y → ¬T.Adj x z →
        S.neighborSet x = insert z ((T.neighborSet x) \ {y}) →
        (S.neighborSet x).encard = (T.neighborSet x).encard := by
      intro x y z _ _ hyz hxy hxz hset
      rw [hset]
      have hz_not : z ∉ (T.neighborSet x) \ {y} := fun h => hxz h.1
      have hy_mem : y ∈ T.neighborSet x := hxy
      rw [Set.encard_insert_of_notMem hz_not, Set.encard_sdiff_singleton_add_one hy_mem]
    by_cases hw1 : w = v₁
    · subst w
      apply hswap_nbhd v₁ u₁ u₂ hv1u1 hv1u2 hu_eq hu₁.1 hnot_v1u2
      ext z
      simp only [SimpleGraph.mem_neighborSet, hadj_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, ne_eq, Sym2.eq_iff, true_and]
      constructor
      · rintro (⟨hadj, h1, _⟩ | (rfl | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
        · right; refine ⟨hadj, fun rfl => h1 (Or.inl rfl)⟩
        · exact Or.inl rfl
        · exact absurd h hv1u2
        · exact absurd h hvne
        · exact absurd h hv1u1
      · rintro (rfl | ⟨hadj, hzu1⟩)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · left
          refine ⟨hadj, ?_, ?_⟩
          · rintro (rfl | ⟨h, _⟩)
            · exact hzu1 rfl
            · exact hv1u1 h
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hvne h
            · exact hv1u2 h
    by_cases hw2 : w = v₂
    · subst w
      apply hswap_nbhd v₂ u₂ u₁ hv2u2 hv2u1 (Ne.symm hu_eq) hu₂.1 hnot_v2u1
      ext z
      simp only [SimpleGraph.mem_neighborSet, hadj_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, ne_eq, Sym2.eq_iff, true_and]
      constructor
      · rintro (⟨hadj, _, h2⟩ | (⟨h, _⟩ | ⟨h, _⟩) | (rfl | ⟨h, _⟩))
        · right; refine ⟨hadj, fun rfl => h2 (Or.inl rfl)⟩
        · exact absurd h hvne.symm
        · exact absurd h hv2u2
        · exact Or.inl rfl
        · exact absurd h hv2u1
      · rintro (rfl | ⟨hadj, hzu2⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · left
          refine ⟨hadj, ?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hvne.symm h
            · exact hv2u1 h
          · rintro (rfl | ⟨h, _⟩)
            · exact hzu2 rfl
            · exact hv2u2 h
    by_cases hwu1 : w = u₁
    · subst w
      apply hswap_nbhd u₁ v₁ v₂ hv1u1.symm hv2u1.symm hvne hu₁.1.symm (fun h => hnot_v2u1 h.symm)
      ext z
      simp only [SimpleGraph.mem_neighborSet, hadj_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, ne_eq, Sym2.eq_iff, true_and]
      constructor
      · rintro (⟨hadj, h1, _⟩ | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | rfl))
        · right; refine ⟨hadj, fun rfl => h1 (Or.inr rfl)⟩
        · exact absurd h hv1u1.symm
        · exact absurd h hu_eq
        · exact absurd h hv2u1.symm
        · exact Or.inl rfl
      · rintro (rfl | ⟨hadj, hzv1⟩)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · left
          refine ⟨hadj, ?_, ?_⟩
          · rintro (⟨h, _⟩ | rfl)
            · exact hv1u1.symm h
            · exact hzv1 rfl
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hv2u1.symm h
            · exact hu_eq h
    by_cases hwu2 : w = u₂
    · subst w
      apply hswap_nbhd u₂ v₂ v₁ hv2u2.symm hv1u2.symm hvne.symm hu₂.1.symm
        (fun h => hnot_v1u2 h.symm)
      ext z
      simp only [SimpleGraph.mem_neighborSet, hadj_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, ne_eq, Sym2.eq_iff, true_and]
      constructor
      · rintro (⟨hadj, _, h2⟩ | (⟨h, _⟩ | rfl) | (⟨h, _⟩ | ⟨h, _⟩))
        · right; refine ⟨hadj, fun rfl => h2 (Or.inr rfl)⟩
        · exact absurd h hv1u2.symm
        · exact Or.inl rfl
        · exact absurd h hv2u2.symm
        · exact absurd h (Ne.symm hu_eq)
      · rintro (rfl | ⟨hadj, hzv2⟩)
        · exact Or.inr (Or.inl (Or.inr rfl))
        · left
          refine ⟨hadj, ?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hv1u2.symm h
            · exact Ne.symm hu_eq h
          · rintro (⟨h, _⟩ | rfl)
            · exact hv2u2.symm h
            · exact hzv2 rfl
    · have hset_eq : S.neighborSet w = T.neighborSet w := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, hadj_iff, ne_eq, Sym2.eq_iff]
        constructor
        · rintro (⟨hadj, _, _⟩ | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
          · exact hadj
          · exact absurd h hw1
          · exact absurd h hwu2
          · exact absurd h hw2
          · exact absurd h hwu1
        · intro hadj
          left
          refine ⟨hadj, ?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hw1 h
            · exact hwu1 h
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hw2 h
            · exact hwu2 h
      rw [hset_eq]
  refine ⟨⟨⟨hswap_conn, hswap_acyc⟩, fun w => ?_⟩, hdeg_eq⟩
  rw [hdeg_eq w]
  exact hT.2 w

end Papers.arxiv_2403_03724

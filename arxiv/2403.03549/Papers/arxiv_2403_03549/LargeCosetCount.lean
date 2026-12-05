module

public import PaperLib.Combinatorics.Additive.RestrictedSumset.Basic

import PaperLib.Combinatorics.Additive.RestrictedSumset.PrimeField
import Mathlib.Tactic.Ring

/-!
# Restricted Sumsets with At Least `k + 1` Occupied Cosets

This module formalizes the `m ≥ k + 1` regime of the restricted `k`-fold sumset lower bound in a
finite additive commutative group `G` of composite order, relative to an additive subgroup
`H : AddSubgroup G` of prime index `H.index = (Fintype.card G).minFac`, where
`m = #(A.image (QuotientAddGroup.mk' H))` denotes the number of `H`-cosets met by `A : Finset G`:

1. **Omitted-coset fiber sumsets**: selecting any `k` of the first `k + 1` occupied cosets produces
   pairwise disjoint subsets `b_j +ᵥ U_j` inside `A.val.subsumSet k` lying in `k + 1` distinct
   cosets of `H`, each satisfying the iterated Cauchy–Davenport lower bound in `H`
   (`Papers.arxiv_2403_03549.coset_erase_subsumSet_subset_and_card_ge`).
2. **Telescoping quotient shells and discrete Abel summation**: when
   `#((A.image π).val.subsumSet k)` is strictly smaller than `H.index`, the Dias da Silva–Hamidoune
   bound in the prime-order quotient `G ⧸ H` forces prefix lower bounds `k * (r + 1)` on the
   cardinalities of the incremental coset shells `V_s`, while each coset in `V_s` meets
   `A.val.subsumSet k` in at least `#(A_sub (s + 2))` elements; discrete Abel summation yields the
   total shell contribution bound (`Papers.arxiv_2403_03549.sum_card_subsumSet_coset_shell_ge`).
3. **Complete `m ≥ k + 1` restricted sumset bound**: combining the `k + 1` base cosets with the
   remaining coset shells establishes
   `min ((Fintype.card G).minFac : ℤ) (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k)` whenever `1 ≤ k`
   and `k + 1 ≤ #(A.image (QuotientAddGroup.mk' H))`
   (`Papers.arxiv_2403_03549.card_subsumSet_ge_of_coset_card_ge_succ`).

## Main declarations

- `Papers.arxiv_2403_03549.coset_erase_subsumSet_subset_and_card_ge`: omitting one of the first
  `k + 1` cosets yields a subset of `A.val.subsumSet k` in a distinct `H`-coset bounded below via
  `(Nat.card H).minFac`.
- `Papers.arxiv_2403_03549.sum_card_subsumSet_coset_shell_ge`: weighted and unweighted lower
  bounds on the elements of `A.val.subsumSet k` lying over the incremental quotient shells `V_s`.
- `Papers.arxiv_2403_03549.card_subsumSet_ge_of_coset_card_ge_succ`: sharp restricted `k`-fold
  sumset lower bound when `A` meets at least `k + 1` cosets of an index-`minFac` subgroup `H`.

## Source correspondence

- `main.tex` (`arXiv:2403.03549v1`):
  - Section 2, `m ≥ k + 1` case (lines 207–262);
  - `\label{Bj+Ui}` (`Papers.arxiv_2403_03549.coset_erase_subsumSet_subset_and_card_ge`);
  - `\label{1mgeqk+2}` (`Papers.arxiv_2403_03549.sum_card_subsumSet_coset_shell_ge`);
  - Summary inequality chain, lines 252–261
    (`Papers.arxiv_2403_03549.card_subsumSet_ge_of_coset_card_ge_succ`).

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2403_03549

open Finset

/-! ### Private combinatorial and coset-shell helpers -/

private lemma sum_finset_nonempty_add {ι M : Type*} [AddCommMonoid M] [DecidableEq M]
    (s : Finset ι) {f : ι → Finset M} (hf : ∀ i ∈ s, (f i).Nonempty) :
    (∑ i ∈ s, f i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma card_le_card_sum_of_mem {ι M : Type*} [AddCommGroup M] [DecidableEq M]
    {s : Finset ι} {f : ι → Finset M} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hf : ∀ i ∈ s, (f i).Nonempty) :
    #(f i₀) ≤ #(∑ i ∈ s, f i) := by
  classical
  have hrest : (∑ i ∈ s.erase i₀, f i).Nonempty :=
    sum_finset_nonempty_add (s.erase i₀) fun i hi ↦ hf i (mem_of_mem_erase hi)
  obtain ⟨u, hu⟩ := hrest
  rw [← insert_erase hi₀, sum_insert (notMem_erase i₀ s)]
  calc
    #(f i₀) = #((f i₀).image (· + u)) := (card_image_of_injective _ (add_left_injective u)).symm
    _ ≤ #(f i₀ + ∑ i ∈ s.erase i₀, f i) := by
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact add_mem_add hy hu

private lemma card_filter_mem_eq_sum_card_filter_eq {α β : Type*} [DecidableEq β]
    (B : Finset α) (f : α → β) (T : Finset β) :
    #{x ∈ B | f x ∈ T} = ∑ q ∈ T, #{x ∈ B | f x = q} := by
  classical
  have hbi : {x ∈ B | f x ∈ T} = T.biUnion (fun q ↦ {x ∈ B | f x = q}) := by
    ext x
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hx, hf⟩ ↦ ⟨f x, hf, hx, rfl⟩, fun ⟨_, hq, hx, hfx⟩ ↦ ⟨hx, hfx ▸ hq⟩⟩
  have hdisj : (T : Set β).PairwiseDisjoint (fun q ↦ {x ∈ B | f x = q}) := by
    intro q₁ _ q₂ _ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    exact (mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2
  rw [hbi, card_biUnion hdisj]

private lemma card_filter_mem_add_le {α β : Type*} [DecidableEq β]
    (B : Finset α) (f : α → β) {T₁ T₂ : Finset β} (hdisj : Disjoint T₁ T₂) :
    #{x ∈ B | f x ∈ T₁} + #{x ∈ B | f x ∈ T₂} ≤ #B := by
  classical
  have hd : Disjoint {x ∈ B | f x ∈ T₁} {x ∈ B | f x ∈ T₂} := by
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact disjoint_left.mp hdisj (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ B) (filter_subset _ B))

private lemma coset_finset_indicator_subsumSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} [DecidableEq (G ⧸ H)] {A : Finset G} {m k : ℕ}
    {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hne : ∀ i, (A_sub i).Nonempty)
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    {S : Finset (Fin m)} (hS_card : #S = k) :
    let b := ∑ i ∈ S, a i
    let U := ∑ i ∈ S, A_sub i
    b +ᵥ U.map (Function.Embedding.subtype _) ⊆ A.val.subsumSet k ∧
      (∀ x ∈ b +ᵥ U.map (Function.Embedding.subtype _),
        QuotientAddGroup.mk' H x = ∑ i ∈ S, QuotientAddGroup.mk' H (a i)) ∧
      #(b +ᵥ U.map (Function.Embedding.subtype _)) = #U ∧
      #U ≤ #{x ∈ A.val.subsumSet k |
        QuotientAddGroup.mk' H x = ∑ i ∈ S, QuotientAddGroup.mk' H (a i)} := by
  dsimp only
  let l : Fin m → ℕ := fun i ↦ if i ∈ S then 1 else 0
  have hl_le : ∀ i, l i ≤ #(A_sub i) := by
    intro i
    have hpos : 1 ≤ #(A_sub i) := (hne i).card_pos
    dsimp only [l]
    split_ifs <;> omega
  have hl_sum : ∑ i : Fin m, l i = k := by
    simp [l, hS_card]
  have hb_eq : (∑ i : Fin m, l i • a i) = ∑ i ∈ S, a i := by
    have hfun : (fun i : Fin m ↦ l i • a i) = fun i ↦ if i ∈ S then a i else 0 := by
      ext i
      dsimp only [l]
      split_ifs <;> simp
    rw [hfun, sum_ite_mem, univ_inter]
  have hπ_eq : (∑ i : Fin m, l i • QuotientAddGroup.mk' H (a i)) =
      ∑ i ∈ S, QuotientAddGroup.mk' H (a i) := by
    have hfun : (fun i : Fin m ↦ l i • QuotientAddGroup.mk' H (a i)) =
        fun i ↦ if i ∈ S then QuotientAddGroup.mk' H (a i) else 0 := by
      ext i
      dsimp only [l]
      split_ifs <;> simp
    rw [hfun, sum_ite_mem, univ_inter]
  have hU_eq : (∑ i : Fin m, (A_sub i).val.subsumSet (l i)) = ∑ i ∈ S, A_sub i := by
    have hfun : (fun i : Fin m ↦ (A_sub i).val.subsumSet (l i)) =
        fun i ↦ if i ∈ S then A_sub i else 0 := by
      ext i
      dsimp only [l]
      split_ifs
      · simp
      · rw [Multiset.subsumSet_zero, singleton_zero]
    rw [hfun, sum_ite_mem, univ_inter]
  obtain ⟨h1, h2, h3, _⟩ := coset_subsumSet_subset hinj hsub hl_le hl_sum
  rw [hb_eq, hU_eq] at h1 h2 h3
  rw [hπ_eq] at h2
  refine ⟨h1, h2, h3, ?_⟩
  rw [← h3]
  exact card_le_card fun x hx ↦ mem_filter.mpr ⟨h1 hx, h2 x hx⟩

private lemma card_prefix_coset_image {Q : Type*} [DecidableEq Q] {m r : ℕ} (hr : r ≤ m)
    {q : Fin m → Q} (hq : Function.Injective q) :
    #(({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image q) = r := by
  rw [card_image_of_injective _ hq]
  have himg : ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image Fin.val = range r := by
    ext n
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    refine ⟨fun ⟨i, hi, hval⟩ ↦ hval ▸ hi, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]

private lemma prefix_subsumSet_eq_image_shift {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    {m k : ℕ} (hm : k + 1 ≤ m) {q : Fin m → Q} (hq : Function.Injective q) :
    ((({i : Fin m | (i : ℕ) < k + 1} : Finset (Fin m)).image q).val.subsumSet k) =
      univ.image (fun j : Fin (k + 1) ↦
        (∑ i : Fin (k + 1), q (Fin.castLE hm i)) - q (Fin.castLE hm j)) := by
  set P := ({i : Fin m | (i : ℕ) < k + 1} : Finset (Fin m)).image q
  let emb : Fin (k + 1) → Fin m := Fin.castLE hm
  let q_B : Fin (k + 1) → Q := fun j ↦ (∑ i : Fin (k + 1), q (emb i)) - q (emb j)
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hm
  have hq_emb_inj : Function.Injective (fun i ↦ q (emb i)) := hq.comp hemb_inj
  have hq_B_inj : Function.Injective q_B := sub_right_injective.comp hq_emb_inj
  have hsub : univ.image q_B ⊆ P.val.subsumSet k := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    rw [subsumSet_val_eq_powersetCard_image, mem_image]
    let B : Finset Q := (univ.erase j).image (fun i ↦ q (emb i))
    refine ⟨B, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨emb i, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩
    · rw [card_image_of_injective _ hq_emb_inj, card_erase_of_mem (mem_univ j), card_fin]
      omega
    · rw [sum_image fun i₁ _ i₂ _ h ↦ hq_emb_inj h]
      exact sum_erase_eq_sub (mem_univ j)
  have hcard_P : #P = k + 1 := card_prefix_coset_image hm hq
  have hcard_le : #(P.val.subsumSet k) ≤ #(univ.image q_B) := by
    calc
      #(P.val.subsumSet k) ≤ #(P.powersetCard k) := by
        rw [subsumSet_val_eq_powersetCard_image]
        exact card_image_le
      _ = (k + 1).choose k := by rw [card_powersetCard, hcard_P]
      _ = k + 1 := Nat.choose_succ_self_right k
      _ = #(univ.image q_B) := by rw [card_image_of_injective _ hq_B_inj, card_fin]
  exact (eq_of_subset_of_card_le hsub hcard_le).symm

private lemma monotone_shell_disjoint_and_sum {Q : Type*} [DecidableEq Q] {F : ℕ → Finset Q}
    (hF : ∀ t₁ t₂, t₁ ≤ t₂ → F t₁ ⊆ F t₂) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun s ↦ F (s + 1) \ F s) ∧
      (∀ s, Disjoint (F 0) (F (s + 1) \ F s)) ∧
      (∀ t, #(F 0) + ∑ s ∈ range t, #(F (s + 1) \ F s) = #(F t)) := by
  have hlt : ∀ {s₁ s₂ : ℕ}, s₁ < s₂ → Disjoint (F (s₁ + 1) \ F s₁) (F (s₂ + 1) \ F s₂) := by
    intro s₁ s₂ hs
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact (mem_sdiff.mp hx₂).2 (hF (s₁ + 1) s₂ hs (mem_sdiff.mp hx₁).1)
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ _ s₂ _ hne
    rcases lt_trichotomy s₁ s₂ with h | rfl | h
    · exact hlt h
    · exact absurd rfl hne
    · exact (hlt h).symm
  · intro s
    refine disjoint_left.mpr fun x hx₀ hxs ↦ ?_
    exact (mem_sdiff.mp hxs).2 (hF 0 s (Nat.zero_le s) hx₀)
  · intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, ← add_assoc, ih, ← card_union_of_disjoint disjoint_sdiff_self_right,
        union_sdiff_of_subset (hF t (t + 1) (Nat.le_succ t))]

private lemma exists_subset_of_mem_prefix_subsumSet {Q : Type*} [AddCommMonoid Q] [DecidableEq Q]
    {m r k : ℕ} {q : Fin m → Q} (hq : Function.Injective q) {c : Q}
    (hc : c ∈ ((({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image q).val.subsumSet k)) :
    ∃ S : Finset (Fin m), #S = k ∧ (∀ i ∈ S, (i : ℕ) < r) ∧ ∑ i ∈ S, q i = c := by
  set I : Finset (Fin m) := {i : Fin m | (i : ℕ) < r}
  rw [subsumSet_val_eq_powersetCard_image, mem_image] at hc
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨hBI, hB_card⟩ := mem_powersetCard.mp hB
  let S : Finset (Fin m) := {i ∈ I | q i ∈ B}
  have hSB : S.image q = B := by
    ext y
    simp only [S, mem_image, mem_filter]
    refine ⟨fun ⟨i, ⟨_, hqi⟩, hiy⟩ ↦ hiy ▸ hqi, fun hy ↦ ?_⟩
    obtain ⟨i, hiI, rfl⟩ := mem_image.mp (hBI hy)
    exact ⟨i, ⟨hiI, hy⟩, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [← hB_card, ← hSB, card_image_of_injective _ hq]
  · intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  · rw [← hSB, sum_image fun i₁ _ i₂ _ h ↦ hq h]

private lemma min_le_of_card_eq_and_lt_bound {m k s : ℕ} (hk : 1 ≤ k) {S : Finset (Fin m)}
    (hS_card : #S = k) (hS_ne : S.Nonempty) (hS_lt : ∀ i ∈ S, (i : ℕ) < k + s + 2) :
    ((S.min' hS_ne : Fin m) : ℕ) ≤ s + 2 := by
  set i₀ := S.min' hS_ne
  have himg_sub : S.image Fin.val ⊆ Ico (i₀ : ℕ) (k + s + 2) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨Fin.le_def.mp (min'_le S i hi), hS_lt i hi⟩
  have hcard_le : k ≤ k + s + 2 - (i₀ : ℕ) := by
    calc
      k = #S := hS_card.symm
      _ = #(S.image Fin.val) := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ #(Ico (i₀ : ℕ) (k + s + 2)) := card_le_card himg_sub
      _ = k + s + 2 - (i₀ : ℕ) := Nat.card_Ico _ _
  omega

private lemma split_sum_fin_coset_cards {m k : ℕ} (hm : k + 1 ≤ m) (f : Fin m → ℕ) :
    (∑ i : Fin (k + 1), f (Fin.castLE hm i)) +
      ∑ j : Fin (m - (k + 1)), f ⟨k + 1 + (j : ℕ), by omega⟩ = ∑ i : Fin m, f i := by
  let g : ℕ → ℕ := fun n ↦ if h : n < m then f ⟨n, h⟩ else 0
  have h1 : ∑ i : Fin (k + 1), f (Fin.castLE hm i) = ∑ n ∈ range (k + 1), g n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < m := Nat.lt_of_lt_of_le i.2 hm
    simp [g, hi, Fin.castLE]
  have h2 : (∑ j : Fin (m - (k + 1)), f ⟨k + 1 + (j : ℕ), by omega⟩) =
      ∑ n ∈ range (m - (k + 1)), g (k + 1 + n) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj : k + 1 + (j : ℕ) < m := by omega
    simp [g, hj]
  have h3 : ∑ i : Fin m, f i = ∑ n ∈ range m, g n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [g, i.2]
  have hm_eq : (k + 1) + (m - (k + 1)) = m := by omega
  rw [h1, h2, h3, ← sum_range_add, hm_eq]

private lemma sum_erase_sub_eq_int {k : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∀ i, 1 ≤ c i) :
    (∑ j : Fin (k + 1), ((∑ i ∈ univ.erase j, c i + 1 - k : ℕ) : ℤ)) =
      (k : ℤ) * (∑ i : Fin (k + 1), (c i : ℤ)) - (k : ℤ) ^ 2 + 1 := by
  have hterm : ∀ j : Fin (k + 1),
      ((∑ i ∈ univ.erase j, c i + 1 - k : ℕ) : ℤ) =
        ((∑ i : Fin (k + 1), (c i : ℤ)) + 1 - (k : ℤ)) - (c j : ℤ) := by
    intro j
    have hk_le : k ≤ ∑ i ∈ univ.erase j, c i + 1 := by
      have h1 : k = #(univ.erase j) := by
        rw [card_erase_of_mem (mem_univ j), card_fin]
        omega
      have h2 : #(univ.erase j) ≤ ∑ i ∈ univ.erase j, c i := by
        calc
          #(univ.erase j) = ∑ _i ∈ univ.erase j, 1 := by simp
          _ ≤ ∑ i ∈ univ.erase j, c i := sum_le_sum fun i _ ↦ hc i
      omega
    rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
      sum_erase_eq_sub (mem_univ j)]
    ring
  rw [sum_congr rfl fun j _ ↦ hterm j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma prefix_shell_disjoint_and_sum {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    {m k : ℕ} (q : Fin m → Q) :
    let P : ℕ → Finset Q := fun r ↦ ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image q
    let F0 : Finset Q := (P (k + 1)).val.subsumSet k
    let V : ℕ → Finset Q :=
      fun s ↦ (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k
    (Set.univ : Set ℕ).PairwiseDisjoint V ∧
      (∀ s, Disjoint F0 (V s)) ∧
      (∀ t, #F0 + ∑ s ∈ range t, #(V s) = #((P (k + 1 + t)).val.subsumSet k)) := by
  dsimp only
  set P : ℕ → Finset Q := fun r ↦ ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image q
  set F : ℕ → Finset Q := fun t ↦ (P (k + 1 + t)).val.subsumSet k
  set V : ℕ → Finset Q :=
    fun s ↦ (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k
  change (Set.univ : Set ℕ).PairwiseDisjoint V ∧
    (∀ s, Disjoint (F 0) (V s)) ∧
    (∀ t, #(F 0) + ∑ s ∈ range t, #(V s) = #(F t))
  have hF_mono : ∀ t₁ t₂, t₁ ≤ t₂ → F t₁ ⊆ F t₂ := by
    intro t₁ t₂ ht
    dsimp only [F]
    rw [subsumSet_val_eq_powersetCard_image, subsumSet_val_eq_powersetCard_image]
    refine image_subset_image (powersetCard_mono (image_subset_image fun i hi ↦ ?_))
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hV_pt : ∀ s, F (s + 1) \ F s = V s := by
    intro s
    dsimp only [V, F]
    have h1 : k + s + 2 = k + 1 + (s + 1) := by omega
    have h2 : k + s + 1 = k + 1 + s := by omega
    rw [h1, h2]
  have hV_eq_F : (fun s ↦ F (s + 1) \ F s) = V := funext hV_pt
  obtain ⟨hpair, hdisj, hsum⟩ := monotone_shell_disjoint_and_sum hF_mono
  rw [hV_eq_F] at hpair
  refine ⟨hpair, fun s ↦ ?_, fun t ↦ ?_⟩
  · rw [← hV_pt s]
    exact hdisj s
  · rw [← hsum t]
    congr 1
    exact sum_congr rfl fun s _ ↦ by rw [hV_pt s]

/-! ### Public intermediate lemmas and main `m ≥ k + 1` theorem -/

/-- Given `m ≥ k + 1` coset representatives `a : Fin m → G` in distinct cosets of
`H : AddSubgroup G` (`1 < Nat.card H`, with projection `π := QuotientAddGroup.mk' H`) and nonempty
fiber subsets `A_sub : Fin m → Finset H` satisfying
`a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A`, omitting the `j`-th coset among the
first `k + 1` cosets yields a subset `b +ᵥ U.map (Function.Embedding.subtype _)` of
`A.val.subsumSet k` lying in the coset
`(∑ i : Fin (k + 1), π (a (Fin.castLE hm i))) - π (a (Fin.castLE hm j))` of cardinality `#U` at
least `min (Nat.card H).minFac (∑ i ∈ univ.erase j, #(A_sub (Fin.castLE hm i)) + 1 - k)`. -/
theorem coset_erase_subsumSet_subset_and_card_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} (hH : 1 < Nat.card H)
    {A : Finset G} {m k : ℕ} (hm : k + 1 ≤ m) {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hne : ∀ i, (A_sub i).Nonempty)
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    (j : Fin (k + 1)) :
    let emb := Fin.castLE hm
    let b := ∑ i ∈ univ.erase j, a (emb i)
    let U := ∑ i ∈ univ.erase j, A_sub (emb i)
    let q := (∑ i : Fin (k + 1), QuotientAddGroup.mk' H (a (emb i))) -
      QuotientAddGroup.mk' H (a (emb j))
    b +ᵥ U.map (Function.Embedding.subtype _) ⊆ A.val.subsumSet k ∧
      (∀ x ∈ b +ᵥ U.map (Function.Embedding.subtype _), QuotientAddGroup.mk' H x = q) ∧
      #(b +ᵥ U.map (Function.Embedding.subtype _)) = #U ∧
      min (Nat.card H).minFac (∑ i ∈ univ.erase j, #(A_sub (emb i)) + 1 - k) ≤
        #(b +ᵥ U.map (Function.Embedding.subtype _)) := by
  classical
  dsimp only
  let emb : Fin (k + 1) → Fin m := Fin.castLE hm
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hm
  let S : Finset (Fin m) := (univ.erase j).image emb
  have hS_card : #S = k := by
    rw [card_image_of_injective _ hemb_inj, card_erase_of_mem (mem_univ j), card_fin]
    omega
  have hb_eq : ∑ x ∈ S, a x = ∑ i ∈ univ.erase j, a (emb i) :=
    sum_image fun i₁ _ i₂ _ h ↦ hemb_inj h
  have hU_eq : ∑ x ∈ S, A_sub x = ∑ i ∈ univ.erase j, A_sub (emb i) :=
    sum_image fun i₁ _ i₂ _ h ↦ hemb_inj h
  have hq_eq : (∑ x ∈ S, QuotientAddGroup.mk' H (a x)) =
      (∑ i : Fin (k + 1), QuotientAddGroup.mk' H (a (emb i))) -
        QuotientAddGroup.mk' H (a (emb j)) := by
    rw [sum_image fun i₁ _ i₂ _ h ↦ hemb_inj h]
    exact sum_erase_eq_sub (mem_univ j)
  obtain ⟨h1, h2, h3, _⟩ := coset_finset_indicator_subsumSet hinj hne hsub hS_card
  rw [hb_eq, hU_eq] at h1 h2 h3
  rw [hq_eq] at h2
  refine ⟨h1, h2, h3, ?_⟩
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hH_fin : 1 < Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
  have hcd := card_sum_finset_ge_min_minFac hH_fin (univ.erase j) (fun i ↦ A_sub (emb i))
    (fun i _ ↦ hne (emb i))
  have herase_card : #(univ.erase j) = k := by
    rw [card_erase_of_mem (mem_univ j), card_fin]
    omega
  rw [herase_card, ← Nat.card_eq_fintype_card] at hcd
  exact h3 ▸ hcd

/-- When `H : AddSubgroup G` has prime index `H.index` and the quotient restricted sumset
`(A.image π).val.subsumSet k` has cardinality strictly smaller than `H.index`, let `P r` be the
image under `π := QuotientAddGroup.mk' H` of the first `r` coset representatives `a : Fin m → G`
ordered so that `#(A_sub i)` is antitone, and let
`V s := (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k` be the incremental
quotient coset shells. Then for `1 ≤ k`,
`k * ∑ j : Fin (m - (k + 1)), #(A_sub (j + 2)) ≤ ∑ j, #(V j) * #(A_sub (j + 2))` and the latter is
at most `∑ j, #{x ∈ A.val.subsumSet k | π x ∈ V j}`. -/
theorem sum_card_subsumSet_coset_shell_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} [DecidableEq (G ⧸ H)] (hp : H.index.Prime)
    {A : Finset G} {m k : ℕ} (hk : 1 ≤ k)
    (hlt : #((A.image (QuotientAddGroup.mk' H)).val.subsumSet k) < H.index)
    {a : Fin m → G} {A_sub : Fin m → Finset H}
    (ha : ∀ i, a i ∈ A)
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hne : ∀ i, (A_sub i).Nonempty)
    (hanti : ∀ i j, i ≤ j → #(A_sub j) ≤ #(A_sub i))
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A) :
    let π := QuotientAddGroup.mk' H
    let P : ℕ → Finset (G ⧸ H) :=
      fun r ↦ ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image (fun i ↦ π (a i))
    let V : ℕ → Finset (G ⧸ H) :=
      fun s ↦ (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k
    k * ∑ j : Fin (m - (k + 1)), #(A_sub ⟨(j : ℕ) + 2, by omega⟩) ≤
        ∑ j : Fin (m - (k + 1)), #(V j) * #(A_sub ⟨(j : ℕ) + 2, by omega⟩) ∧
      ∑ j : Fin (m - (k + 1)), #(V j) * #(A_sub ⟨(j : ℕ) + 2, by omega⟩) ≤
        ∑ j : Fin (m - (k + 1)), #{x ∈ A.val.subsumSet k | π x ∈ V j} := by
  classical
  dsimp only
  set π := QuotientAddGroup.mk' H
  set P : ℕ → Finset (G ⧸ H) :=
    fun r ↦ ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image (fun i ↦ π (a i))
  set V : ℕ → Finset (G ⧸ H) :=
    fun s ↦ (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k
  have hQ_ne0 : Nat.card (G ⧸ H) ≠ 0 := by
    rw [← AddSubgroup.index_eq_card]
    exact hp.ne_zero
  have hfinQ : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hQ_ne0
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hQ_card : Fintype.card (G ⧸ H) = H.index := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
  have hQ_prime : (Fintype.card (G ⧸ H)).Prime := hQ_card ▸ hp
  obtain ⟨_, _, hF_sum⟩ := prefix_shell_disjoint_and_sum (k := k) (fun i ↦ π (a i))
  have hP_sub : ∀ r, P r ⊆ A.image π := by
    intro r q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem π (ha i)
  let x_seq : ℕ → ℕ := fun s ↦ if hs : s < m - (k + 1) then #(A_sub ⟨s + 2, by omega⟩) else 0
  refine ⟨?_, ?_⟩
  · have hx_anti : ∀ i j, i ≤ j → j < m - (k + 1) → x_seq j ≤ x_seq i := by
      intro i j hij hj
      have hi : i < m - (k + 1) := Nat.lt_of_le_of_lt hij hj
      simp only [x_seq, hi, hj, ↓reduceDIte]
      exact hanti ⟨i + 2, by omega⟩ ⟨j + 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    have hc_pref : ∀ r < m - (k + 1), k * (r + 1) ≤ ∑ s ∈ range (r + 1), #(V s) := by
      intro r hr
      have hm_le : k + 1 ≤ m := by omega
      have hrt_le : k + 1 + (r + 1) ≤ m := by omega
      have hcard_F0 : #((P (k + 1)).val.subsumSet k) = k + 1 := by
        have hshift_inj : Function.Injective
            (fun j : Fin (k + 1) ↦
              (∑ i : Fin (k + 1), π (a (Fin.castLE hm_le i))) - π (a (Fin.castLE hm_le j))) :=
          sub_right_injective.comp (fun i₁ i₂ h ↦ Fin.castLE_injective hm_le (hinj h))
        rw [prefix_subsumSet_eq_image_shift hm_le hinj,
          card_image_of_injective _ hshift_inj, card_fin]
      have hcard_P : #(P (k + 1 + (r + 1))) = k + 1 + (r + 1) :=
        card_prefix_coset_image hrt_le hinj
      have hP_ne : (P (k + 1 + (r + 1))).Nonempty := card_pos.mp (by omega)
      have hFt_lt : #((P (k + 1 + (r + 1))).val.subsumSet k) < Fintype.card (G ⧸ H) := by
        have hsub_A : (P (k + 1 + (r + 1))).val.subsumSet k ⊆ (A.image π).val.subsumSet k := by
          rw [subsumSet_val_eq_powersetCard_image, subsumSet_val_eq_powersetCard_image]
          exact image_subset_image (powersetCard_mono (hP_sub _))
        exact (card_le_card hsub_A).trans_lt (hQ_card ▸ hlt)
      have hdsh := AddCommGroup.card_subsumSet_ge_of_prime_card hQ_prime hP_ne k
      rw [hcard_P] at hdsh
      have hbranch : (k : ℤ) * ((k + 1 + (r + 1) : ℕ) : ℤ) - (k : ℤ) ^ 2 + 1 ≤
          (#((P (k + 1 + (r + 1))).val.subsumSet k) : ℤ) := by
        rcases min_cases (Fintype.card (G ⧸ H) : ℤ)
            ((k : ℤ) * ((k + 1 + (r + 1) : ℕ) : ℤ) - (k : ℤ) ^ 2 + 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hdsh
          omega
        · rwa [hmin] at hdsh
      have htel : (k + 1) + ∑ s ∈ range (r + 1), #(V s) =
          #((P (k + 1 + (r + 1))).val.subsumSet k) := by
        rw [← hF_sum (r + 1), hcard_F0]
      have hring : (k : ℤ) * ((k + 1 + (r + 1) : ℕ) : ℤ) - (k : ℤ) ^ 2 + 1 =
          ((k + 1 : ℕ) : ℤ) + (k : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hring, ← htel] at hbranch
      push_cast at hbranch
      omega
    have habel := mul_sum_le_sum_mul_of_prefix_le hx_anti hc_pref
    have hlhs : (∑ j : Fin (m - (k + 1)), #(A_sub ⟨(j : ℕ) + 2, by omega⟩)) =
        ∑ s ∈ range (m - (k + 1)), x_seq s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [x_seq, j.2]
    have hrhs : (∑ j : Fin (m - (k + 1)), #(V j) * #(A_sub ⟨(j : ℕ) + 2, by omega⟩)) =
        ∑ s ∈ range (m - (k + 1)), #(V s) * x_seq s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [x_seq, j.2]
    rwa [hlhs, hrhs]
  · refine sum_le_sum fun j _ ↦ ?_
    have hfib : ∀ q ∈ V j,
        #(A_sub ⟨(j : ℕ) + 2, by omega⟩) ≤ #{x ∈ A.val.subsumSet k | π x = q} := by
      intro q hqV
      have hqP : q ∈ (P (k + (j : ℕ) + 2)).val.subsumSet k := (mem_sdiff.mp hqV).1
      obtain ⟨S, hS_card, hS_lt, rfl⟩ := exists_subset_of_mem_prefix_subsumSet hinj hqP
      have hS_ne : S.Nonempty := card_pos.mp (by omega)
      have hi₀_le : ((S.min' hS_ne : Fin m) : ℕ) ≤ (j : ℕ) + 2 :=
        min_le_of_card_eq_and_lt_bound hk hS_card hS_ne hS_lt
      obtain ⟨_, _, _, hU_le⟩ := coset_finset_indicator_subsumSet hinj hne hsub hS_card
      have hmin_le_sum : #(A_sub (S.min' hS_ne)) ≤ #(∑ i ∈ S, A_sub i) :=
        card_le_card_sum_of_mem (min'_mem S hS_ne) (fun i _ ↦ hne i)
      have hj_le_min : #(A_sub ⟨(j : ℕ) + 2, by omega⟩) ≤ #(A_sub (S.min' hS_ne)) :=
        hanti (S.min' hS_ne) ⟨(j : ℕ) + 2, by omega⟩ (Fin.le_def.mpr hi₀_le)
      exact (hj_le_min.trans hmin_le_sum).trans hU_le
    rw [card_filter_mem_eq_sum_card_filter_eq _ π (V j)]
    calc
      #(V j) * #(A_sub ⟨(j : ℕ) + 2, by omega⟩) =
          ∑ _q ∈ V j, #(A_sub ⟨(j : ℕ) + 2, by omega⟩) := by simp
      _ ≤ ∑ q ∈ V j, #{x ∈ A.val.subsumSet k | π x = q} := sum_le_sum hfib

/-- In a finite additive commutative group `G` of composite order `Fintype.card G > 1`, if
`H : AddSubgroup G` has index `(Fintype.card G).minFac`, `1 ≤ k`, and `A : Finset G` meets at
least `k + 1` cosets of `H`, then the restricted `k`-fold sumset `A.val.subsumSet k` has
cardinality at least `min ((Fintype.card G).minFac : ℤ) (k * #A - k ^ 2 + 1)`. -/
theorem card_subsumSet_ge_of_coset_card_ge_succ {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) (hnp : ¬ (Fintype.card G).Prime)
    {H : AddSubgroup G} [DecidableEq (G ⧸ H)] (hH : H.index = (Fintype.card G).minFac)
    {A : Finset G} {k : ℕ} (hk : 1 ≤ k)
    (hm : k + 1 ≤ #(A.image (QuotientAddGroup.mk' H))) :
    min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
      (#(A.val.subsumSet k) : ℤ) := by
  classical
  set π := QuotientAddGroup.mk' H
  set p := (Fintype.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hG.ne'
  have hH_card_gt1 : 1 < Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact AddCommGroup.one_lt_card_of_index_eq_minFac hG hnp hH
  have hp_le_H : p ≤ (Nat.card H).minFac := by
    rw [Nat.card_eq_fintype_card]
    exact AddCommGroup.minFac_le_minFac_of_index_eq_minFac hG hnp hH
  rcases le_or_gt p #((A.image π).val.subsumSet k) with hge_p | hlt_p
  · have hle : p ≤ #(A.val.subsumSet k) := hge_p.trans (card_subsumSet_val_image_le π A k)
    exact (min_le_left _ _).trans (by exact_mod_cast hle)
  obtain ⟨a, A_sub, ha, hinj, hzero, hanti, hsum_card, hsub, _⟩ := exists_sorted_coset_decomp H A
  let m := #(A.image (QuotientAddGroup.mk' H))
  have hne : ∀ i : Fin m, (A_sub i).Nonempty := fun i ↦ ⟨0, hzero i⟩
  let emb : Fin (k + 1) → Fin m := Fin.castLE hm
  let q_B : Fin (k + 1) → G ⧸ H :=
    fun j ↦ (∑ i : Fin (k + 1), π (a (emb i))) - π (a (emb j))
  have hq_B_inj : Function.Injective q_B :=
    sub_right_injective.comp (fun i₁ i₂ h ↦ Fin.castLE_injective hm (hinj h))
  have hbase_fib : ∀ j : Fin (k + 1),
      min (Nat.card H).minFac (∑ i ∈ univ.erase j, #(A_sub (emb i)) + 1 - k) ≤
        #{x ∈ A.val.subsumSet k | π x = q_B j} := by
    intro j
    obtain ⟨h1, h2, _, h4⟩ :=
      coset_erase_subsumSet_subset_and_card_ge hH_card_gt1 hm hinj hne hsub j
    exact h4.trans (card_le_card fun x hx ↦ mem_filter.mpr ⟨h1 hx, h2 x hx⟩)
  by_cases hex_H : ∃ j : Fin (k + 1),
      (Nat.card H).minFac ≤ #{x ∈ A.val.subsumSet k | π x = q_B j}
  · obtain ⟨j, hj⟩ := hex_H
    have hle : p ≤ #(A.val.subsumSet k) :=
      (hp_le_H.trans hj).trans (card_le_card (filter_subset _ _))
    exact (min_le_left _ _).trans (by exact_mod_cast hle)
  push Not at hex_H
  have hbase_each : ∀ j : Fin (k + 1),
      ∑ i ∈ univ.erase j, #(A_sub (emb i)) + 1 - k ≤
        #{x ∈ A.val.subsumSet k | π x = q_B j} := by
    intro j
    have h := hbase_fib j
    have hlt_j := hex_H j
    omega
  set P : ℕ → Finset (G ⧸ H) :=
    fun r ↦ ({i : Fin m | (i : ℕ) < r} : Finset (Fin m)).image (fun i ↦ π (a i))
  set F0 : Finset (G ⧸ H) := (P (k + 1)).val.subsumSet k
  set V : ℕ → Finset (G ⧸ H) :=
    fun s ↦ (P (k + s + 2)).val.subsumSet k \ (P (k + s + 1)).val.subsumSet k
  obtain ⟨hV_pair, hF0_disj, _⟩ := prefix_shell_disjoint_and_sum (k := k) (fun i ↦ π (a i))
  have hF0_eq : F0 = univ.image q_B :=
    prefix_subsumSet_eq_image_shift hm hinj
  let U_V : Finset (G ⧸ H) := (univ : Finset (Fin (m - (k + 1)))).biUnion (fun j ↦ V j)
  have hdisj_F0_UV : Disjoint F0 U_V := by
    refine disjoint_left.mpr fun q hq0 hqUV ↦ ?_
    obtain ⟨j, _, hqV⟩ := mem_biUnion.mp hqUV
    exact disjoint_left.mp (hF0_disj j) hq0 hqV
  have hV_fin_disj :
      ((univ : Finset (Fin (m - (k + 1)))) : Set (Fin (m - (k + 1)))).PairwiseDisjoint
        (fun j ↦ V j) :=
    fun _ _ _ _ hne_j ↦ hV_pair (Set.mem_univ _) (Set.mem_univ _) (Fin.val_injective.ne hne_j)
  have hS1_eq : #{x ∈ A.val.subsumSet k | π x ∈ F0} =
      ∑ j : Fin (k + 1), #{x ∈ A.val.subsumSet k | π x = q_B j} := by
    rw [hF0_eq, card_filter_mem_eq_sum_card_filter_eq, sum_image fun j₁ _ j₂ _ h ↦ hq_B_inj h]
  have hS2_eq : #{x ∈ A.val.subsumSet k | π x ∈ U_V} =
      ∑ j : Fin (m - (k + 1)), #{x ∈ A.val.subsumSet k | π x ∈ V j} := by
    rw [card_filter_mem_eq_sum_card_filter_eq, sum_biUnion hV_fin_disj]
    exact sum_congr rfl fun j _ ↦ (card_filter_mem_eq_sum_card_filter_eq _ π (V j)).symm
  have htot_nat : #{x ∈ A.val.subsumSet k | π x ∈ F0} +
      #{x ∈ A.val.subsumSet k | π x ∈ U_V} ≤ #(A.val.subsumSet k) :=
    card_filter_mem_add_le _ π hdisj_F0_UV
  obtain ⟨hshell_1, hshell_2⟩ := sum_card_subsumSet_coset_shell_ge (hH ▸ hp) hk (hH ▸ hlt_p)
    ha hinj hne hanti hsub
  have hshift_le : (∑ j : Fin (m - (k + 1)), #(A_sub ⟨k + 1 + (j : ℕ), by omega⟩)) ≤
      ∑ j : Fin (m - (k + 1)), #(A_sub ⟨(j : ℕ) + 2, by omega⟩) :=
    sum_le_sum fun j _ ↦
      hanti ⟨(j : ℕ) + 2, by omega⟩ ⟨k + 1 + (j : ℕ), by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hS2_ge : k * ∑ j : Fin (m - (k + 1)), #(A_sub ⟨k + 1 + (j : ℕ), by omega⟩) ≤
      #{x ∈ A.val.subsumSet k | π x ∈ U_V} := by
    rw [hS2_eq]
    exact (Nat.mul_le_mul_left k hshift_le).trans (hshell_1.trans hshell_2)
  have hS1_ge_int : (k : ℤ) * (∑ i : Fin (k + 1), (#(A_sub (emb i)) : ℤ)) - (k : ℤ) ^ 2 + 1 ≤
      (#{x ∈ A.val.subsumSet k | π x ∈ F0} : ℤ) := by
    rw [hS1_eq, Nat.cast_sum, ← sum_erase_sub_eq_int (fun i ↦ #(A_sub (emb i)))
      (fun i ↦ (hne (emb i)).card_pos)]
    exact sum_le_sum fun j _ ↦ by exact_mod_cast hbase_each j
  have hsplit_A : (∑ i : Fin (k + 1), #(A_sub (emb i))) +
      ∑ j : Fin (m - (k + 1)), #(A_sub ⟨k + 1 + (j : ℕ), by omega⟩) = #A :=
    (split_sum_fin_coset_cards hm (fun i ↦ #(A_sub i))).trans hsum_card
  have hS2_ge_int : (k : ℤ) *
      (∑ j : Fin (m - (k + 1)), (#(A_sub ⟨k + 1 + (j : ℕ), by omega⟩) : ℤ)) ≤
      (#{x ∈ A.val.subsumSet k | π x ∈ U_V} : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_mul]
    exact_mod_cast hS2_ge
  have htot_int : (#{x ∈ A.val.subsumSet k | π x ∈ F0} : ℤ) +
      (#{x ∈ A.val.subsumSet k | π x ∈ U_V} : ℤ) ≤ (#(A.val.subsumSet k) : ℤ) := by
    exact_mod_cast htot_nat
  have hsplit_int : (∑ i : Fin (k + 1), (#(A_sub (emb i)) : ℤ)) +
      (∑ j : Fin (m - (k + 1)), (#(A_sub ⟨k + 1 + (j : ℕ), by omega⟩) : ℤ)) = (#A : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, hsplit_A]
  refine (min_le_right _ _).trans ?_
  calc
    (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1
        = ((k : ℤ) * (∑ i : Fin (k + 1), (#(A_sub (emb i)) : ℤ)) - (k : ℤ) ^ 2 + 1) +
            (k : ℤ) * (∑ j : Fin (m - (k + 1)), (#(A_sub ⟨k + 1 + (j : ℕ), by omega⟩) : ℤ)) := by
      rw [← hsplit_int]
      ring
    _ ≤ (#{x ∈ A.val.subsumSet k | π x ∈ F0} : ℤ) +
          (#{x ∈ A.val.subsumSet k | π x ∈ U_V} : ℤ) :=
      add_le_add hS1_ge_int hS2_ge_int
    _ ≤ (#(A.val.subsumSet k) : ℤ) := htot_int

end Papers.arxiv_2403_03549

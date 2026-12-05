module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence
public import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Huang–Zhao `d = 1` Set Degree Erdős–Ko–Rado Theorem

Unconditional formalization in Lean under standard Lean axioms of the Huang–Zhao `d = 1` set degree
Erdős–Ko–Rado upper bound and equality characterization recalled in
`main.tex` (`arXiv:2411.17985v1`, `\ref{1}`):

1. `huangZhao_set_deg_one_le`: for `1 ≤ k`, `2 * k + 1 ≤ Fintype.card α`, any `k`-sized
   intersecting family `ℱ` satisfies `ℱ.minDegreeAt 1 ≤ if 2 ≤ k then C(n - 2, k - 2) else 0`.
2. `huangZhao_set_deg_one_counterexample_k_one`: concrete `k = 1`, `ℱ = ∅` counterexample on
   `Fin 3` showing that `δ_1(∅) = 0 = C(n - 2, -1)` holds without `∅` being a `1`-star family.
3. `huangZhao_set_deg_one_eq_iff` and `huangZhao_set_deg_one_eq_iff_of_two_le`: sharp repaired
   equality characterization for `k ≥ 1` and classical equality characterization for `k ≥ 2`.

## Main declarations

- `Papers.arxiv_2411_17985.huangZhao_set_deg_one_le`
- `Papers.arxiv_2411_17985.huangZhao_set_deg_one_counterexample_k_one`
- `Papers.arxiv_2411_17985.huangZhao_set_deg_one_eq_iff`
- `Papers.arxiv_2411_17985.huangZhao_set_deg_one_eq_iff_of_two_le`

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`):
- `\ref{1}` (lines 77–83): `huangZhao_set_deg_one_le`,
  `huangZhao_set_deg_one_counterexample_k_one`, `huangZhao_set_deg_one_eq_iff`,
  `huangZhao_set_deg_one_eq_iff_of_two_le`.

## Formalization Notes

In `main.tex`, the `d = 1` set equality characterization (`\ref{1}`,
lines 77–83) states `k ≥ 1` while omitting the empty-family case `ℱ = ∅` at `k = 1`, where
`δ_1(∅) = 0` attains the bound `0` (`\binom{n-2}{-1} = 0`) without being a star family. This is
witnessed in `huangZhao_set_deg_one_counterexample_k_one` and repaired in
`huangZhao_set_deg_one_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17985

open Finset PaperLib
open scoped RealInnerProductSpace

private lemma choose_sub_antitone_one {a b r : ℕ} (hba : b ≤ a) :
    (a - r).choose (b - r) ≤ a.choose b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases lt_or_ge b (r + 1) with hlt | hle
    · rw [show b - (r + 1) = 0 by omega, Nat.choose_zero_right]; exact Nat.choose_pos hba
    · refine le_trans ?_ ih
      rw [show a - r = (a - (r + 1)) + 1 by omega, show b - r = (b - (r + 1)) + 1 by omega,
        Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

private lemma choose_pred_mul_cast_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a - 1).choose (b - 1) : ℝ) * (a : ℝ) = (b : ℝ) * (a.choose b : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h
  exact_mod_cast (by linarith only [h] : (a - 1).choose (b - 1) * a = b * a.choose b)

private lemma choose_succ_right_cast_one {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ((a - 1).choose b : ℝ) * (b : ℝ) = ((a - 1).choose (b - 1) : ℝ) * ((a - b : ℕ) : ℝ) := by
  have h := Nat.choose_succ_right_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel hb, show a - 1 - (b - 1) = a - b by omega] at h
  exact_mod_cast h

private lemma choose_pred_mul_sub_cast_one {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) :
    ((a - 1).choose b : ℝ) * (a : ℝ) = (a.choose b : ℝ) * ((a - b : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hba with hba' | hlt
  · rw [hba', Nat.choose_eq_zero_of_lt (by omega : a - 1 < a), Nat.sub_self]; simp
  · have h := Nat.add_one_mul_choose_eq (a - 1) (a - b - 1)
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : 1 ≤ a - b),
      Nat.choose_symm hba, show a - b - 1 = a - 1 - b by omega,
      Nat.choose_symm (by omega : b ≤ a - 1)] at h
    exact_mod_cast (by linarith only [h] : (a - 1).choose b * a = a.choose b * (a - b))

private lemma slice_disjoint_card_one {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (S : Johnson.Slice α d) :
    #(Finset.univ.filter fun T : Johnson.Slice α d ↦ Disjoint S.1 T.1) =
      (Fintype.card α - d).choose d := by
  have h := Johnson.card_slice_filter_subset (empty_subset (Finset.univ \ S.1)) d
  simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset, true_and,
    card_sdiff_of_subset (subset_univ S.1), card_univ, S.2] at h
  rw [show (Finset.univ.filter fun T : Johnson.Slice α d ↦ Disjoint S.1 T.1) =
      Finset.univ.filter fun T : Johnson.Slice α d ↦ T.1 ⊆ Finset.univ \ S.1 by
    ext T; simp [subset_sdiff, subset_univ, disjoint_comm]]
  exact h

private lemma johnson_disj_quad_expand_one {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hsz : (ℱ : Set (Finset α)).Sized k) (M : ℕ) :
    let u := Johnson.inclOp d k (Johnson.sliceIndicator k ℱ)
    ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0) =
      ⟪u, Johnson.disjOp d d u⟫ -
        2 * (((Fintype.card α - d).choose d : ℕ) : ℝ) * (M : ℝ) * ((k.choose d : ℕ) : ℝ) *
          (#ℱ : ℝ) +
        ((Fintype.card α).choose d : ℝ) * (((Fintype.card α - d).choose d : ℕ) : ℝ) *
          (M : ℝ) ^ 2 := by
  intro u
  have hsum_u : ∑ S : Johnson.Slice α d, u S = (k.choose d : ℝ) * (#ℱ : ℝ) := by
    have h1 : ∑ S : Johnson.Slice α d, u S =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard d, (#(ℱ.starAt S) : ℝ) := by
      refine Finset.sum_bij (fun S _ ↦ S.1)
        (fun S _ ↦ mem_powersetCard.mpr ⟨subset_univ S.1, S.2⟩)
        (fun _ _ _ _ hST ↦ Subtype.ext hST)
        (fun S hS ↦ ⟨⟨S, (mem_powersetCard.mp hS).2⟩, mem_univ _, rfl⟩)
        fun S _ ↦ Johnson.inclOp_sliceIndicator_apply hsz S
    rw [h1]; exact_mod_cast Finset.sum_card_starAt_powersetCard (d := d) hsz
  have hsplit : ∀ S T : Johnson.Slice α d,
      (if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0) =
        (u S * (if Disjoint S.1 T.1 then u T else 0)) -
        (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) -
        (M : ℝ) * (if Disjoint S.1 T.1 then u T else 0) +
        (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) := fun S T ↦ by
    by_cases hd : Disjoint S.1 T.1 <;> simp [hd]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      u S * (if Disjoint S.1 T.1 then u T else 0) = ⟪u, Johnson.disjOp d d u⟫ := by
    rw [Johnson.inner_space_eq]
    exact sum_congr rfl fun S _ ↦ by rw [Johnson.disjOp_apply, ← Finset.mul_sum]
  have hcard1 : ∀ S : Johnson.Slice α d,
      ∑ T : Johnson.Slice α d, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
        ((Fintype.card α - d).choose d : ℝ) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast slice_disjoint_card_one S
  have ht2 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) =
      ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * ((k.choose d : ℝ) * (#ℱ : ℝ)) := by
    have hrow : ∀ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
        (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) =
        ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * u S := fun S ↦ by
      calc ∑ T : Johnson.Slice α d, (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0)
          = (M : ℝ) * u S *
              ∑ T : Johnson.Slice α d, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) :=
            by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ = ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * u S := by rw [hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, ← Finset.mul_sum, hsum_u]
  have ht3 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) * (if Disjoint S.1 T.1 then u T else 0) =
      ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * ((k.choose d : ℝ) * (#ℱ : ℝ)) := by
    rw [Finset.sum_comm]
    simp_rw [fun T S : Johnson.Slice α d ↦ disjoint_comm (a := S.1) (b := T.1)]
    exact ht2
  have ht4 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
      ((Fintype.card α).choose d : ℝ) * ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) ^ 2 := by
    have hrow : ∀ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
        (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
        ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) ^ 2 := fun S ↦ by
      rw [← Finset.mul_sum, hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, Finset.sum_const, Finset.card_univ, Johnson.card_slice,
      nsmul_eq_mul]
    ring
  rw [ht1, ht2, ht3, ht4]; ring

private lemma inclOp_const_apply {α : Type*} [Fintype α] [DecidableEq α] {i k : ℕ}
    (hik : i ≤ k) (c : ℝ) (S : Johnson.Slice α i) :
    Johnson.inclOp i k (WithLp.toLp 2 fun _ ↦ c) S =
      ((Fintype.card α - i).choose (k - i) : ℝ) * c := by
  rw [Johnson.inclOp_apply, ← sum_filter, sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun A : Johnson.Slice α k ↦ S.1 ⊆ A.1) =
      Finset.univ.filter fun A : Johnson.Slice α k ↦ S.1 ⊆ A.1 ∧ A.1 ⊆ Finset.univ by
      ext A; simp [subset_univ],
    Johnson.card_slice_filter_subset (subset_univ S.1) k, S.2, card_univ, ite_eq_left hik]

private lemma sum_range_two_add_zero {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 2 ≤ k)
    (f : ℕ → M) (hf : ∀ i ∈ Ico 2 (k + 1), f i = 0) :
    ∑ i ∈ range (k + 1), f i = f 0 + f 1 := by
  rw [← Finset.sum_range_add_sum_Ico f (by omega : 2 ≤ k + 1), Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_eq_zero hf, add_zero]

private lemma minDegreeAt_starFamily_one {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α) :
    (Finset.starFamily x₀ k).minDegreeAt 1 = (Fintype.card α - 2).choose (k - 2) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x₀
  apply le_antisymm
  · refine (Finset.minDegreeAt_le_card_starAt (Finset.starFamily x₀ k)
      (X := ({y} : Finset α)) (card_singleton y)).trans_eq ?_
    have hbij : ((Finset.starFamily x₀ k).starAt {y}).card =
        ((Finset.univ \ ({x₀, y} : Finset α)).powersetCard (k - 2)).card := by
      refine Finset.card_bij (fun A _ ↦ A \ {x₀, y}) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff] at hA
        have hsub : ({x₀, y} : Finset α) ⊆ A := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> tauto
        rw [mem_powersetCard, subset_sdiff, card_sdiff_of_subset hsub, hA.1.1,
          card_pair hy.symm]
        exact ⟨⟨subset_univ _, disjoint_sdiff_self_left⟩, rfl⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff] at hA₁ hA₂
        have hs1 : ({x₀, y} : Finset α) ⊆ A₁ := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> tauto
        have hs2 : ({x₀, y} : Finset α) ⊆ A₂ := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> tauto
        have hu := congrArg (· ∪ {x₀, y}) heq
        rwa [Finset.sdiff_union_of_subset hs1, Finset.sdiff_union_of_subset hs2] at hu
      · intro B hB
        rw [mem_powersetCard, subset_sdiff] at hB
        refine ⟨B ∪ {x₀, y}, ?_, ?_⟩
        · rw [Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff,
            card_union_of_disjoint hB.1.2, hB.2, card_pair hy.symm]
          refine ⟨⟨by omega, mem_union_right _ (mem_insert_self _ _)⟩,
            mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩
        · exact union_sdiff_cancel_right hB.1.2
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      card_pair hy.symm]
  · rw [Finset.le_minDegreeAt_iff (by omega : 1 ≤ Fintype.card α)]
    intro X hX; obtain ⟨z, rfl⟩ := card_eq_one.mp hX
    by_cases hzx : z = x₀
    · subst hzx
      have hsub : ((Finset.univ \ ({z} : Finset α)).powersetCard (k - 1)).card ≤
          ((Finset.starFamily z k).starAt {z}).card := by
        refine Finset.card_le_card_of_injOn (fun B ↦ insert z B) ?_ ?_
        · intro B hB
          rw [mem_coe, mem_powersetCard, subset_sdiff, disjoint_singleton_right] at hB
          rw [mem_coe, Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff,
            card_insert_of_notMem hB.1.2, hB.2]
          exact ⟨⟨by omega, mem_insert_self _ _⟩, mem_insert_self _ _⟩
        · intro B₁ hB₁ B₂ hB₂ heq
          rw [mem_coe, mem_powersetCard, subset_sdiff, disjoint_singleton_right] at hB₁ hB₂
          have := congrArg (·.erase z) heq
          simpa [erase_insert hB₁.1.2, erase_insert hB₂.1.2] using this
      calc (Fintype.card α - 2).choose (k - 2)
          ≤ (Fintype.card α - 1).choose (k - 1) := by
            rw [show Fintype.card α - 1 = (Fintype.card α - 2) + 1 by omega,
              show k - 1 = (k - 2) + 1 by omega, Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
        _ = ((Finset.univ \ ({z} : Finset α)).powersetCard (k - 1)).card := by
            rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, card_singleton]
        _ ≤ ((Finset.starFamily z k).starAt {z}).card := hsub
    · have hbij : ((Finset.univ \ ({x₀, z} : Finset α)).powersetCard (k - 2)).card ≤
          ((Finset.starFamily x₀ k).starAt {z}).card := by
        refine Finset.card_le_card_of_injOn (fun B ↦ B ∪ {x₀, z}) ?_ ?_
        · intro B hB
          rw [mem_coe, mem_powersetCard, subset_sdiff] at hB
          rw [mem_coe, Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff,
            card_union_of_disjoint hB.1.2, hB.2, card_pair (Ne.symm hzx)]
          exact ⟨⟨by omega, mem_union_right _ (mem_insert_self _ _)⟩,
            mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩
        · intro B₁ hB₁ B₂ hB₂ heq
          rw [mem_coe, mem_powersetCard, subset_sdiff] at hB₁ hB₂
          have h := congrArg (· \ {x₀, z}) heq
          rwa [union_sdiff_cancel_right hB₁.1.2, union_sdiff_cancel_right hB₂.1.2] at h
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        card_pair (Ne.symm hzx)] at hbij
      exact hbij

private lemma minDegreeAt_starFamily_one_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (h1n : 3 ≤ Fintype.card α) :
    (Finset.starFamily x₀ 1).minDegreeAt 1 = 0 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x₀
  apply Nat.eq_zero_of_le_zero
  refine (Finset.minDegreeAt_le_card_starAt (Finset.starFamily x₀ 1)
    (X := ({y} : Finset α)) (card_singleton y)).trans_eq ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [Finset.mem_starAt, Finset.mem_starFamily, Finset.singleton_subset_iff] at hA
  obtain ⟨z, rfl⟩ := card_eq_one.mp hA.1.1
  simp only [Finset.mem_singleton] at hA
  exact hy (hA.2.trans hA.1.2.symm)

private lemma huangZhao_const_contra {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k M : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hF_pos : 0 < #ℱ)
    (hF_lt : #ℱ < (Fintype.card α).choose k)
    (h : Johnson.Space α k) (hh : h = Johnson.sliceIndicator k ℱ)
    (p : ℕ → Johnson.Space α k) (hp_sum : ∑ i ∈ range (k + 1), p i = h)
    (hp0_mem : p 0 ∈ Johnson.inclSubspace α k 0) (hp1_mem : p 1 ∈ Johnson.harmonicSubspace α k 1)
    (hp_tail : ∀ i ∈ Ico 2 (k + 1), p i = 0)
    (hu_const : ∀ S : Johnson.Slice α 1, Johnson.inclOp 1 k h S = (M : ℝ)) : False := by
  set n := Fintype.card α; set B := (n - 1).choose (k - 1)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_p_01 : h = p 0 + p 1 := hp_sum.symm.trans (sum_range_two_add_zero hk p hp_tail)
  have hu_split : Johnson.inclOp 1 k h = Johnson.inclOp 1 k (p 0) + Johnson.inclOp 1 k (p 1) := by
    rw [hsum_p_01, map_add]
  obtain ⟨c₀, hc₀⟩ := Johnson.mem_inclSubspace_zero_iff.mp hp0_mem
  have hp0_eq : p 0 = WithLp.toLp 2 fun _ ↦ c₀ := by ext A; exact hc₀ A
  have h_incl_p0 : ∀ S : Johnson.Slice α 1, Johnson.inclOp 1 k (p 0) S = (B : ℝ) * c₀ :=
    fun S ↦ by rw [hp0_eq, inclOp_const_apply (by omega) c₀ S]
  have h_incl_p1_const : ∀ S : Johnson.Slice α 1,
      Johnson.inclOp 1 k (p 1) S = (M : ℝ) - (B : ℝ) * c₀ := fun S ↦ by
    have hS := congrArg (fun v : Johnson.Space α 1 ↦ v S) hu_split
    rw [PiLp.add_apply, hu_const S, h_incl_p0 S] at hS; linarith only [hS]
  have h01_p1 : Johnson.inclOp 0 1 (Johnson.inclOp 1 k (p 1)) = 0 := by
    rw [Johnson.inclOp_comp_inclOp (Nat.zero_le 1)]
    have hker0 : Johnson.inclOp 0 k (p 1) = 0 := by
      rw [Johnson.harmonicSubspace_succ] at hp1_mem
      have hmem : p 1 ∈ (Johnson.inclSubspace α k 0)ᗮ := hp1_mem.2
      rw [Johnson.orthogonal_inclSubspace_eq_ker_inclOp] at hmem
      exact LinearMap.mem_ker.mp hmem
    rw [hker0, smul_zero]
  have hc1_zero : (M : ℝ) - (B : ℝ) * c₀ = 0 := by
    have h0 := congrArg (fun v : Johnson.Space α 0 ↦ v ⟨∅, card_empty⟩) h01_p1
    rw [Johnson.inclOp_apply] at h0
    simp only [empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at h0
    have hsum_c : ∑ S : Johnson.Slice α 1, Johnson.inclOp 1 k (p 1) S =
        (n : ℝ) * ((M : ℝ) - (B : ℝ) * c₀) := by
      rw [Finset.sum_congr rfl fun S _ ↦ h_incl_p1_const S, Finset.sum_const, Finset.card_univ,
        Johnson.card_slice, Nat.choose_one_right, nsmul_eq_mul]
    rw [hsum_c] at h0; exact (mul_eq_zero.mp h0).resolve_left hnpos.ne'
  have hp1_zero : p 1 = 0 := by
    have hp1_ker : Johnson.inclOp 1 k (p 1) = 0 := by
      ext S; rw [h_incl_p1_const S, hc1_zero]; rfl
    have hmem : p 1 ∈ Johnson.inclSubspace α k 1 ⊓ (Johnson.inclSubspace α k 1)ᗮ := by
      refine ⟨Johnson.harmonicSubspace_le_inclSubspace k 1 hp1_mem, ?_⟩
      rw [Johnson.orthogonal_inclSubspace_eq_ker_inclOp]; exact LinearMap.mem_ker.mpr hp1_ker
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem
  have hh_const : ∀ A : Johnson.Slice α k, h A = c₀ := fun A ↦ by
    rw [hsum_p_01, hp1_zero, add_zero, hc₀ A]
  obtain ⟨A, hAF⟩ := Finset.card_pos.mp hF_pos
  have h1 : h ⟨A, hsz hAF⟩ = 1 := by simp [hh, hAF]
  have h_not_all : ¬ ∀ S : Johnson.Slice α k, S.1 ∈ ℱ := by
    intro hall
    have hle : Fintype.card (Johnson.Slice α k) ≤ Fintype.card ℱ :=
      Fintype.card_le_of_injective (fun S : Johnson.Slice α k ↦ (⟨S.1, hall S⟩ : ↥ℱ))
        (fun _ _ heq ↦ by injection heq with hval; exact Subtype.ext hval)
    rw [Johnson.card_slice, Fintype.card_coe] at hle
    exact Nat.not_le_of_lt hF_lt hle
  push Not at h_not_all; obtain ⟨S₀, hS₀⟩ := h_not_all
  have h0 : h S₀ = 0 := by simp [hh, hS₀]
  have hcontra := (hh_const ⟨A, hsz hAF⟩).trans (hh_const S₀).symm
  rw [h1, h0] at hcontra; norm_num at hcontra

private lemma huangZhao_core {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting)
    (hmin : (Fintype.card α - 2).choose (k - 2) ≤ ℱ.minDegreeAt 1) :
    ℱ.minDegreeAt 1 = (Fintype.card α - 2).choose (k - 2) ∧
      ∃ x₀ : α, ℱ = Finset.starFamily x₀ k := by
  set n := Fintype.card α; set M := (n - 2).choose (k - 2)
  set B := (n - 1).choose (k - 1); set N := n.choose k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 2 ≤ n - 2)
  have hnk1_pos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
  have hnk2_pos : (0 : ℝ) < ((n - 2).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 2)
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hnk_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega : k ≤ n)]
  obtain ⟨h, hh⟩ : ∃ h : Johnson.Space α k, h = Johnson.sliceIndicator k ℱ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Johnson.Space α k, p = fun i ↦ Johnson.harmonicProj k i h := ⟨_, rfl⟩
  have hp_apply : ∀ i, p i = Johnson.harmonicProj k i h := fun i ↦ congrFun hp i
  obtain ⟨u, hu⟩ : ∃ u : Johnson.Space α 1, u = Johnson.inclOp 1 k h := ⟨_, rfl⟩
  let lam : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * (((n - k - i).choose (k - i) : ℕ) : ℝ)
  let c : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ) * (((n - k - 1).choose (k - 1) : ℕ) : ℝ)
  have hquad : ∑ i ∈ range (k + 1), lam i * ‖p i‖ ^ 2 = 0 := by
    have h0 := Johnson.inner_sliceIndicator_kneserOp_eq_zero (k := k) hint
    rw [← hh, Johnson.inner_kneserOp_eq_sum_harmonicProj (by omega) (by omega) h] at h0
    rw [hp]; exact h0
  have hnorm : ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 = (#ℱ : ℝ) := by
    rw [hp, ← Johnson.norm_sq_eq_sum_harmonicProj, hh, Johnson.norm_sq_sliceIndicator hsz]
  have hp0 : ‖p 0‖ ^ 2 = (#ℱ : ℝ) ^ 2 / (N : ℝ) := by
    rw [hp, Johnson.norm_sq_harmonicProj_zero (by omega) h, hh, Johnson.sum_sliceIndicator hsz]
  have hcomb : ∑ i ∈ range (k + 1), (c + lam i) * ‖p i‖ ^ 2 = c * (#ℱ : ℝ) := by
    have hsum : ∑ i ∈ range (k + 1), (c + lam i) * ‖p i‖ ^ 2 =
        c * (∑ i ∈ range (k + 1), ‖p i‖ ^ 2) + ∑ i ∈ range (k + 1), lam i * ‖p i‖ ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hnorm, hquad, add_zero]
  have hca0 : (k : ℝ) * (c + lam 0) =
      ((n - 1 : ℕ) : ℝ) * (((n - k - 1).choose (k - 1) : ℕ) : ℝ) := by
    have habs := choose_pred_mul_cast_one (by omega : 1 ≤ n - k) (by omega : 1 ≤ k)
    rw [hnk_sub] at habs
    dsimp only [c, lam]; simp only [pow_zero, Nat.sub_zero, one_mul]
    rw [hk_sub, hn_sub]; field_simp [hkpos.ne']; linarith only [habs]
  have hca1 : (k : ℝ) * (c + lam 1) = -(((n - k - 1).choose (k - 1) : ℕ) : ℝ) := by
    dsimp only [c, lam]; simp only [pow_one, neg_mul, one_mul]; rw [hk_sub]
    field_simp [hkpos.ne']; ring
  have htail_pos : ∀ i ∈ Ico 2 (k + 1), 0 < c + lam i := fun i hi ↦ by
    have hi2 : 2 ≤ i := (mem_Ico.mp hi).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_Ico.mp hi).2
    have hc_pos : 0 < c :=
      mul_pos (div_pos (by exact_mod_cast (by omega : 0 < k - 1)) hkpos) hnk1_pos
    rcases Nat.even_or_odd i with hev | hod
    · dsimp only [lam]; rw [hev.neg_one_pow, one_mul]
      linarith only [hc_pos, (Nat.cast_nonneg ((n - k - i).choose (k - i)) : (0 : ℝ) ≤ _)]
    · have hi3 : 3 ≤ i := by
        rcases eq_or_lt_of_le hi2 with rfl | hlt
        · exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr hod)
        · exact hlt
      have hnat_lt : (n - k - i).choose (k - i) * k < (n - k - 1).choose (k - 1) * (k - 1) := by
        have h1 : (n - k - i).choose (k - i) ≤ (n - k - 3).choose (k - 3) := by
          rw [show n - k - i = (n - k - 3) - (i - 3) by omega,
            show k - i = (k - 3) - (i - 3) by omega]
          exact choose_sub_antitone_one (by omega)
        have h2 : (n - k - 3).choose (k - 3) < (n - k - 2).choose (k - 2) := by
          rw [show n - k - 2 = (n - k - 3) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
            Nat.choose_succ_succ]
          exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega : k - 3 + 1 ≤ n - k - 3))
        have habs := Nat.add_one_mul_choose_eq (n - k - 2) (k - 2)
        rw [show n - k - 2 + 1 = n - k - 1 by omega, show k - 2 + 1 = k - 1 by omega] at habs
        rw [show (n - k - 1).choose (k - 1) * (k - 1) =
            (n - k - 2).choose (k - 2) * (n - k - 1) by linarith only [habs]]
        exact (Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) (by omega : 0 < k)).trans_le
          (Nat.mul_le_mul_left _ (by omega : k ≤ n - k - 1))
      have hreal_lt : (((n - k - i).choose (k - i) : ℕ) : ℝ) < c := by
        dsimp only [c]
        rw [mul_comm (_ / _), ← mul_div_assoc, lt_div_iff₀ hkpos]; exact_mod_cast hnat_lt
      dsimp only [lam]; rw [hod.neg_one_pow, neg_one_mul]; linarith only [hreal_lt]
  let tailWeight : ℕ → ℝ := fun i ↦ (k : ℝ) * (c + lam i) / (((n - k - 1).choose (k - 1) : ℕ) : ℝ)
  let tail : ℝ := ∑ i ∈ Ico 2 (k + 1), tailWeight i * ‖p i‖ ^ 2
  have htailWeight_pos : ∀ i ∈ Ico 2 (k + 1), 0 < tailWeight i := fun i hi ↦
    div_pos (mul_pos hkpos (htail_pos i hi)) hnk1_pos
  have htail_nonneg : 0 ≤ tail := sum_nonneg fun i hi ↦
    mul_nonneg (htailWeight_pos i hi).le (sq_nonneg _)
  have hp1_eq : ‖p 1‖ ^ 2 = ((n - 1 : ℕ) : ℝ) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
      ((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ) + tail := by
    have hsplit : range (k + 1) = insert 0 (insert 1 (Ico 2 (k + 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)] at hcomb
    have hmulk := congrArg ((k : ℝ) * ·) hcomb
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hca0, hca1, mul_sum] at hmulk
    have hc_eq : (k : ℝ) * (c * (#ℱ : ℝ)) =
        (((n - k - 1).choose (k - 1) : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ)) := by
      dsimp only [c]; field_simp [hkpos.ne']
    have htail_eq : ∑ x ∈ Ico 2 (k + 1), (k : ℝ) * ((c + lam x) * ‖p x‖ ^ 2) =
        (((n - k - 1).choose (k - 1) : ℕ) : ℝ) * tail := by
      dsimp only [tail, tailWeight]; rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by field_simp [hnk1_pos.ne']
    rw [hc_eq, htail_eq, hp0] at hmulk
    exact mul_left_cancel₀ hnk1_pos.ne' (by linarith only [hmulk])
  have hu_ge : ∀ S : Johnson.Slice α 1, (M : ℝ) ≤ u S := fun S ↦ by
    rw [hu, hh, Johnson.inclOp_sliceIndicator_apply hsz S]
    exact_mod_cast hmin.trans (Finset.minDegreeAt_le_card_starAt ℱ S.2)
  have hdeg_nonneg : 0 ≤ ∑ S : Johnson.Slice α 1, ∑ T : Johnson.Slice α 1,
      if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0 :=
    sum_nonneg fun S _ ↦ sum_nonneg fun T _ ↦ by
      split_ifs
      · exact mul_nonneg (sub_nonneg.mpr (hu_ge S)) (sub_nonneg.mpr (hu_ge T))
      · exact le_rfl
  have hsum_u : ∑ S : Johnson.Slice α 1, u S = (k : ℝ) * (#ℱ : ℝ) := by
    have hsum1 : ∑ S : Johnson.Slice α 1, u S =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard 1, (#(ℱ.starAt S) : ℝ) := by
      refine Finset.sum_bij (fun S _ ↦ S.1)
        (fun S _ ↦ mem_powersetCard.mpr ⟨subset_univ S.1, S.2⟩)
        (fun _ _ _ _ hST ↦ Subtype.ext hST)
        (fun S hS ↦ ⟨⟨S, (mem_powersetCard.mp hS).2⟩, mem_univ _, rfl⟩)
        fun S _ ↦ by rw [hu, hh, Johnson.inclOp_sliceIndicator_apply hsz S]
    have hdc := Finset.sum_card_starAt_powersetCard (d := 1) hsz
    rw [Nat.choose_one_right] at hdc; rw [hsum1]; exact_mod_cast hdc
  have hdisj_u : ⟪u, Johnson.disjOp 1 1 u⟫ =
      ((k : ℝ) * (#ℱ : ℝ)) ^ 2 - (k : ℝ) * (B : ℝ) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
        ((n - 2).choose (k - 1) : ℝ) * ‖p 1‖ ^ 2 := by
    rw [Johnson.inner_disjOp_self_eq_sum_norm_sq_inclOp, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [pow_zero, one_mul, pow_one, neg_mul, Johnson.inclOp_self_eq_id]
    have h01 : ‖Johnson.inclOp 0 1 u‖ ^ 2 = ((k : ℝ) * (#ℱ : ℝ)) ^ 2 := by
      have h01_eq : Johnson.inclOp 0 1 u = (k : ℝ) • Johnson.inclOp 0 k h := by
        rw [hu, Johnson.inclOp_comp_inclOp (Nat.zero_le 1), Nat.sub_zero, Nat.sub_zero,
          Nat.choose_one_right]
      have h0k_val : Johnson.inclOp 0 k h ⟨∅, card_empty⟩ = (#ℱ : ℝ) := by
        rw [Johnson.inclOp_apply]; simp only [empty_subset, ↓reduceIte]
        rw [hh]; exact Johnson.sum_sliceIndicator hsz
      rw [← real_inner_self_eq_norm_sq, Johnson.inner_space_eq, h01_eq,
        Finset.sum_eq_single (⟨∅, card_empty⟩ : Johnson.Slice α 0)
          (fun R _ hR ↦ absurd (Subtype.ext (card_eq_zero.mp R.2)) hR)
          (fun hR ↦ absurd (mem_univ _) hR)]
      simp [h0k_val, sq]
    have hu_norm : ‖u‖ ^ 2 = (k : ℝ) * (B : ℝ) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) +
        ((n - 2).choose (k - 1) : ℝ) * ‖p 1‖ ^ 2 := by
      rw [hu, Johnson.norm_sq_inclOp_eq_sum_harmonicProj (by omega) (by omega) h,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul]
      rw [show (k : ℕ).choose (k - 1) = k by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
          Nat.choose_one_right], ← hp_apply 0, ← hp_apply 1, hp0]; rfl
    rw [h01, hu_norm]; ring
  have hdeg_expand : ∑ S : Johnson.Slice α 1, ∑ T : Johnson.Slice α 1,
      (if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0) =
      ⟪u, Johnson.disjOp 1 1 u⟫ - 2 * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * ((k : ℝ) * (#ℱ : ℝ)) +
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 := by
    have hq := johnson_disj_quad_expand_one (d := 1) hsz M
    dsimp only at hq
    simp only [Nat.choose_one_right] at hq
    rw [hu, hh]; dsimp only [n]; linarith only [hq]
  have hB_eq_N : (n : ℝ) * (B : ℝ) = (k : ℝ) * (N : ℝ) := by
    have h := choose_pred_mul_cast_one (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    linarith only [h]
  have hC2_M : ((k : ℝ) - 1) * ((n - 2).choose (k - 1) : ℝ) = ((n : ℝ) - (k : ℝ)) * (M : ℝ) := by
    have h := choose_succ_right_cast_one (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n - 1)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (k - 1) = n - k by omega,
      show k - 1 - 1 = k - 2 by omega, hk_sub, hnk_sub] at h
    linarith only [h]
  have hC2_B : ((n : ℝ) - 1) * ((n - 2).choose (k - 1) : ℝ) = ((n : ℝ) - (k : ℝ)) * (B : ℝ) := by
    have h := choose_pred_mul_sub_cast_one (by omega : 1 ≤ n - 1) (by omega : k - 1 ≤ n - 1)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (k - 1) = n - k by omega,
      hn_sub, hnk_sub] at h
    linarith only [h]
  have hB_M : ((k - 1 : ℕ) : ℝ) * (B : ℝ) = ((n - 1 : ℕ) : ℝ) * (M : ℝ) := by
    have h := choose_pred_mul_cast_one (by omega : 1 ≤ n - 1) (by omega : 1 ≤ k - 1)
    rw [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] at h
    linarith only [h]
  have hfactor : 0 ≤ ((k : ℝ) * (#ℱ : ℝ) - (n : ℝ) * (M : ℝ)) *
      (((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ) - ((n - 1 : ℕ) : ℝ) * (M : ℝ)) -
      ((n - 2).choose (k - 1) : ℝ) * tail := by
    have hr := hdeg_nonneg
    rw [hdeg_expand, hdisj_u, hp1_eq, hk_sub, hn_sub] at hr
    have hcoeff_sq : (k : ℝ) ^ 2 - (k : ℝ) * (B : ℝ) / (N : ℝ) -
        ((n - 2).choose (k - 1) : ℝ) * ((n : ℝ) - 1) / (N : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      field_simp [hNpos.ne']; linear_combination -hB_eq_N - hC2_B
    have hcoeff_lin : 2 * ((n : ℝ) - 1) * (M : ℝ) * (k : ℝ) -
        ((n - 2).choose (k - 1) : ℝ) * ((k : ℝ) - 1) =
        (k : ℝ) * ((n : ℝ) - 1) * (M : ℝ) + (n : ℝ) * ((k : ℝ) - 1) * (M : ℝ) := by
      linear_combination -hC2_M
    have h_alg : ((k : ℝ) * (#ℱ : ℝ) - (n : ℝ) * (M : ℝ)) *
        (((k : ℝ) - 1) * (#ℱ : ℝ) - ((n : ℝ) - 1) * (M : ℝ)) -
        ((n - 2).choose (k - 1) : ℝ) * tail =
        ((k : ℝ) * (#ℱ : ℝ)) ^ 2 - (k : ℝ) * (B : ℝ) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
          ((n - 2).choose (k - 1) : ℝ) * (((n : ℝ) - 1) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
            ((k : ℝ) - 1) * (#ℱ : ℝ) + tail) -
          2 * ((n : ℝ) - 1) * (M : ℝ) * ((k : ℝ) * (#ℱ : ℝ)) +
          (n : ℝ) * ((n : ℝ) - 1) * (M : ℝ) ^ 2 := by
      linear_combination (#ℱ : ℝ) ^ 2 * (-hcoeff_sq) + (#ℱ : ℝ) * hcoeff_lin
    rw [hk_sub, hn_sub, h_alg]; exact hr
  have hEKR : #ℱ ≤ B := Finset.card_le_choose_sub_of_sized_isTIntersecting (by omega)
    (by dsimp only [n] at hkn; omega) hsz (Set.isTIntersecting_one_iff.mpr hint)
  have hEKR_lin : ((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (M : ℝ) := by
    rw [← hB_M]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEKR) (Nat.cast_nonneg _)
  have hdc_real : (n : ℝ) * (M : ℝ) ≤ (k : ℝ) * (#ℱ : ℝ) := by
    have hdc := Finset.minDegreeAt_mul_choose_le_card_mul_choose (𝒜 := ℱ) (by omega : 1 ≤ n) hsz
    rw [Nat.choose_one_right, Nat.choose_one_right] at hdc
    exact_mod_cast (by linarith only [(Nat.mul_le_mul_right n hmin).trans hdc] :
      n * M ≤ k * #ℱ)
  have hprod_eq_zero : ((k : ℝ) * (#ℱ : ℝ) - (n : ℝ) * (M : ℝ)) *
      (((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ) - ((n - 1 : ℕ) : ℝ) * (M : ℝ)) = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdc_real) (sub_nonpos.mpr hEKR_lin)
    have h2 : 0 ≤ ((n - 2).choose (k - 1) : ℝ) * tail := mul_nonneg hnk2_pos.le htail_nonneg
    linarith only [hfactor, h1, h2]
  rcases mul_eq_zero.mp hprod_eq_zero with hdc_eq | hekr_eq
  · have htail_zero : tail = 0 := by
      have hf0 := hfactor; rw [hdc_eq, zero_mul, zero_sub] at hf0
      have hle : ((n - 2).choose (k - 1) : ℝ) * tail ≤ 0 := by linarith only [hf0]
      exact le_antisymm (by nlinarith only [hle, hnk2_pos]) htail_nonneg
    have hp_tail_zero : ∀ i ∈ Ico 2 (k + 1), p i = 0 := fun i hi ↦ by
      have hterm0 := (sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (htailWeight_pos j hj).le (sq_nonneg _)).mp htail_zero i hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hterm0).resolve_left (htailWeight_pos i hi).ne'))
    have hu_const : ∀ S : Johnson.Slice α 1, u S = (M : ℝ) := fun S ↦ by
      have hsum_dc : ∑ S : Johnson.Slice α 1, u S = (n : ℝ) * (M : ℝ) := by
        rw [hsum_u]; linarith only [hdc_eq]
      have hsum_diff : ∑ T : Johnson.Slice α 1, (u T - (M : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_dc, Finset.sum_const, Finset.card_univ,
          Johnson.card_slice, Nat.choose_one_right, nsmul_eq_mul, sub_self]
      linarith only [(sum_eq_zero_iff_of_nonneg fun T _ ↦ sub_nonneg.mpr (hu_ge T)).mp hsum_diff S
        (mem_univ S)]
    have hF_pos : 0 < #ℱ := by
      have : (0 : ℝ) < (k : ℝ) * (#ℱ : ℝ) := by
        rw [show (k : ℝ) * (#ℱ : ℝ) = (n : ℝ) * (M : ℝ) by linarith only [hdc_eq]]
        exact mul_pos hnpos hMpos
      exact_mod_cast (pos_of_mul_pos_right this hkpos.le)
    have hF_lt_N : #ℱ < N := by
      refine hEKR.trans_lt ?_; dsimp only [B, N]
      rw [show n = (n - 1) + 1 by omega, show k = (k - 1) + 1 by omega, Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega : k - 1 + 1 ≤ n - 1))
    have hp0_mem : p 0 ∈ Johnson.inclSubspace α k 0 := by
      rw [hp_apply 0]
      exact Johnson.harmonicSubspace_le_inclSubspace k 0 (Johnson.harmonicProj_mem k 0 h)
    have hp1_mem : p 1 ∈ Johnson.harmonicSubspace α k 1 := by
      rw [hp_apply 1]; exact Johnson.harmonicProj_mem k 1 h
    exact False.elim (huangZhao_const_contra hk hkn hsz hF_pos hF_lt_N h hh p
      (by rw [hp]; exact Johnson.sum_harmonicProj_eq k h) hp0_mem hp1_mem hp_tail_zero
      (fun S ↦ by rw [← hu]; exact hu_const S))
  · have hF_eq_B : #ℱ = B := by
      have : ((k - 1 : ℕ) : ℝ) * (#ℱ : ℝ) = ((k - 1 : ℕ) : ℝ) * (B : ℝ) := by
        rw [hB_M]; linarith only [hekr_eq]
      exact_mod_cast mul_left_cancel₀ (by exact_mod_cast (by omega : k - 1 ≠ 0) :
        ((k - 1 : ℕ) : ℝ) ≠ 0) this
    obtain ⟨x₀, rfl⟩ := (Finset.card_eq_choose_pred_iff_exists_starFamily (by omega : 1 ≤ k)
      (by dsimp only [n] at hkn; omega) hsz hint).mp hF_eq_B
    exact ⟨minDegreeAt_starFamily_one x₀ hk hkn, x₀, rfl⟩

/-- **Huang–Zhao `d = 1` Set EKR Upper Bound**: for `1 ≤ k` and `2 * k + 1 ≤ Fintype.card α`, any
`k`-sized intersecting family `ℱ` on `α` satisfies `ℱ.minDegreeAt 1 ≤ C(n - 2, k - 2)` (with the
bound equal to `0` when `k = 1`). -/
theorem huangZhao_set_deg_one_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt 1 ≤ if 2 ≤ k then (Fintype.card α - 2).choose (k - 2) else 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [ite_eq_right (by decide : ¬ 2 ≤ 1)]
    rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
    · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      exact (Finset.minDegreeAt_le_card_starAt (∅ : Finset (Finset α))
        (X := ({x₀} : Finset α)) (card_singleton x₀)).trans_eq (by simp [Finset.starAt_def])
    · obtain ⟨x₀, rfl⟩ := card_eq_one.mp (hsz hA)
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne x₀
      refine (Finset.minDegreeAt_le_card_starAt ℱ (X := ({y} : Finset α))
        (card_singleton y)).trans_eq ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro B hB; rw [Finset.mem_starAt, Finset.singleton_subset_iff] at hB
      obtain ⟨z, rfl⟩ := card_eq_one.mp (hsz hB.1)
      have hnd := hint hA hB.1; rw [Finset.disjoint_singleton, not_not] at hnd
      simp only [Finset.mem_singleton] at hB; exact hy (hB.2.trans hnd.symm)
  · have hk2' : 2 ≤ k := by omega
    rw [ite_eq_left hk2']; by_contra! hgt
    obtain ⟨heq, _⟩ := huangZhao_core hk2' hkn hsz hint hgt.le; omega

/-- Counterexample for `k = 1` in the `d = 1` set degree equality claim: on `Fin 3`, the empty
family `∅` is `1`-sized and intersecting with minimum `1`-degree `0`, yet is not a `1`-star
family. -/
theorem huangZhao_set_deg_one_counterexample_k_one :
    ((∅ : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).Sized 1 ∧
      ((∅ : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).Intersecting ∧
      (∅ : Finset (Finset (Fin 3))).minDegreeAt 1 = 0 ∧
      ¬ ∃ x : Fin 3, (∅ : Finset (Finset (Fin 3))) = Finset.starFamily x 1 := by
  refine ⟨by simp [Set.Sized], by simp [Set.Intersecting], ?_, ?_⟩
  · exact Nat.eq_zero_of_le_zero ((Finset.minDegreeAt_le_card_starAt (∅ : Finset (Finset (Fin 3)))
      (X := ({0} : Finset (Fin 3))) rfl).trans_eq (by simp [Finset.starAt_def]))
  · rintro ⟨x, hx⟩
    have hmem : ({x} : Finset (Fin 3)) ∈ Finset.starFamily x 1 := by simp
    rw [← hx] at hmem; simp at hmem

/-- **Huang–Zhao `d = 1` Set EKR Equality Characterization (sharp repaired statement)**: for
`1 ≤ k` and `2 * k + 1 ≤ Fintype.card α`, a `k`-sized intersecting family `ℱ` attains the `d = 1`
degree bound if and only if either `k = 1 ∧ ℱ = ∅` or `∃ x, ℱ = Finset.starFamily x k`. -/
theorem huangZhao_set_deg_one_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt 1 = (if 2 ≤ k then (Fintype.card α - 2).choose (k - 2) else 0) ↔
      (k = 1 ∧ ℱ = ∅) ∨ ∃ x : α, ℱ = Finset.starFamily x k := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨x₀, rfl⟩ := card_eq_one.mp (hsz hA); refine Or.inr ⟨x₀, ?_⟩
        ext B; simp only [Finset.mem_starFamily]; constructor
        · intro hB; obtain ⟨z, rfl⟩ := card_eq_one.mp (hsz hB)
          have hnd := hint hA hB; rw [Finset.disjoint_singleton, not_not] at hnd; subst hnd
          exact ⟨rfl, mem_singleton_self _⟩
        · rintro ⟨hcard, hmem⟩; obtain ⟨z, rfl⟩ := card_eq_one.mp hcard
          rw [← mem_singleton.mp hmem]; exact hA
    · have hk2' : 2 ≤ k := by omega
      rw [ite_eq_left hk2'] at heq
      exact Or.inr (huangZhao_core hk2' hkn hsz hint heq.ge).2
  · rintro (⟨rfl, rfl⟩ | ⟨x₀, rfl⟩)
    · rw [ite_eq_right (by decide : ¬ 2 ≤ 1)]
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      exact Nat.eq_zero_of_le_zero ((Finset.minDegreeAt_le_card_starAt (∅ : Finset (Finset α))
        (X := ({x₀} : Finset α)) (card_singleton x₀)).trans_eq (by simp [Finset.starAt_def]))
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [ite_eq_right (by decide : ¬ 2 ≤ 1)]; exact minDegreeAt_starFamily_one_eq_zero x₀ hkn
      · have hk2' : 2 ≤ k := by omega
        rw [ite_eq_left hk2']; exact minDegreeAt_starFamily_one x₀ hk2' hkn

/-- Equality characterization for the `d = 1` set degree Erdős–Ko–Rado bound when `2 ≤ k`:
equality holds if and only if `ℱ = Finset.starFamily x k` for some `x : α`. -/
theorem huangZhao_set_deg_one_eq_iff_of_two_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt 1 = (Fintype.card α - 2).choose (k - 2) ↔
      ∃ x : α, ℱ = Finset.starFamily x k := by
  have heq := huangZhao_set_deg_one_eq_iff (by omega : 1 ≤ k) hkn hsz hint
  rw [ite_eq_left hk] at heq
  simpa [show k ≠ 1 by omega] using heq

end Papers.arxiv_2411_17985

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Kravitz, "Relative sizes of iterated
   sumsets", arXiv:2412.18598, https://arxiv.org/abs/2412.18598, DOI:
   https://doi.org/10.1016/j.jnt.2025.01.007. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18598.Basic
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of the Main Theorem on Relative Sizes of Iterated Sumsets

Formalization of Section 2 (`sec:proofs`) of Noah Kravitz, *Relative sizes of iterated sumsets*
(`arXiv:2412.18598`), establishing the building-block assembly proposition, the model cases in
positive characteristic $(\mathbb{Z}/p\mathbb{Z})^N$ and characteristic zero $\mathbb{Z}$, and the
reduction to arbitrary sufficiently large abelian groups.

## Main declarations

* `prop_putting_together_the_pieces_uniform`, `prop_putting_together_the_pieces`: uniform and
  per-permutation Cartesian-product assembly of building blocks
  (`prop:putting-together-the-pieces`).
* `sparseZModSet`, `nsmul_sparseZModSet_eq`, `card_nsmul_sparseZModSet_lt`,
  `card_nsmul_sparseZModSet_eq_pow`, `prop_positive`: sparse subsets `X(s, t)` in
  `Fin t → ZMod p` and the positive-characteristic model case (`sec:positive`, `prop:positive`).
* `twoIntervalSet`, `nsmul_twoIntervalSet_eq_biUnion`, `card_nsmul_twoIntervalSet_lt`,
  `nsmul_twoIntervalSet_eq_Icc`, `prop_zero`: two-interval subsets $Y(u, v) \subseteq \mathbb{Z}$
  and the characteristic-zero model case via base-`B` Freiman embedding (`sec:zero`, `prop:zero`).
* `thm_main`: every sufficiently large abelian group realizes all prescribed relative orders of
  iterated sumsets up to order `H` (`thm:main`, `sec:reduction`).

## Source correspondence

* Section 2.2 (`prop:putting-together-the-pieces`) — `prop_putting_together_the_pieces_uniform`,
  `prop_putting_together_the_pieces`.
* Section 2.3 (`sec:positive`, `prop:positive`) — `sparseZModSet`, `nsmul_sparseZModSet_eq`,
  `card_nsmul_sparseZModSet_lt`, `card_nsmul_sparseZModSet_eq_pow`, `prop_positive`.
* Section 2.4 (`sec:zero`, `prop:zero`) — `twoIntervalSet`, `nsmul_twoIntervalSet_eq_biUnion`,
  `card_nsmul_twoIntervalSet_lt`, `nsmul_twoIntervalSet_eq_Icc`, `prop_zero`.
* Section 2.1 (`sec:reduction`, `thm:main`) — `thm_main`.

## Formalization Notes

None in this module. In the proof of `prop_putting_together_the_pieces_uniform`, the block
multiplicities $\mu_0 > \mu_1 > \dots > \mu_{H-1}$ are chosen in decreasing order because the
second hypothesis makes the $j < h$ factors constant when evaluating $(h + 1)$-fold sumsets.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2412_18598

/-! ### Section 2.2: Putting together the pieces -/

section PuttingTogether

private lemma nsmul_finset_nonempty_iff {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (hk : 1 ≤ k) : (k • S).Nonempty ↔ S.Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    constructor
    · rintro ⟨_, hx⟩
      obtain ⟨_, _, _, hS, _⟩ := Finset.mem_add.mp hx
      exact ⟨_, hS⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := (ih (Nat.succ_pos m)).mpr ⟨a, ha⟩
      exact ⟨b + a, Finset.add_mem_add hb ha⟩

private lemma nsmul_finset_subset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A B : Finset G} (h : A ⊆ B) (j : ℕ) : j • A ⊆ j • B := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add ih h

private lemma pow_succ_ge_add_mul {M k : ℕ} :
    M ^ (k + 1) + (k + 1) * M ^ k ≤ (M + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      M ^ (k + 2) + (k + 2) * M ^ (k + 1)
          ≤ M * M ^ (k + 1) + (k + 2) * M ^ (k + 1) + (k + 1) * M ^ k := by
            rw [pow_succ']
            exact Nat.le_add_right _ _
      _ = (M + 1) * (M ^ (k + 1) + (k + 1) * M ^ k) := by
            rw [pow_succ']; ring
      _ ≤ (M + 1) * (M + 1) ^ (k + 1) := Nat.mul_le_mul_left _ ih
      _ = (M + 1) ^ (k + 2) := by rw [← pow_succ']

private lemma mul_pow_lt_succ_pow {M R : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    M ^ (R * M) * R < (M + 1) ^ (R * M) := by
  have hμ : 0 < R * M := Nat.mul_pos hR hM
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hμ.ne'
  rw [Nat.succ_eq_add_one] at hk
  have hge := pow_succ_ge_add_mul (M := M) (k := k)
  rw [← hk] at hge
  have hpow : (k + 1) * M ^ k = R * M ^ (R * M) := by
    rw [← hk]
    conv_rhs => rw [hk, pow_succ]
    ring
  rw [← hk] at hpow
  rw [hpow] at hge
  have hpos : 0 < M ^ (R * M) := pow_pos hM _
  linarith

private lemma pow_domination_of_le {a b M R μ : ℕ} (ha : 1 ≤ a) (hab : a < b) (haM : a ≤ M)
    (hdom : M ^ μ * R < (M + 1) ^ μ) :
    a ^ μ * R < b ^ μ := by
  have hM : 1 ≤ M := le_trans ha haM
  have ha_pow_pos : 0 < a ^ μ := pow_pos ha μ
  have hstep : a * (M + 1) ≤ (a + 1) * M := by nlinarith
  have hpow_le : a ^ μ * (M + 1) ^ μ ≤ (a + 1) ^ μ * M ^ μ := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hstep μ
  have h1 : a ^ μ * R * M ^ μ < a ^ μ * (M + 1) ^ μ := by
    calc
      a ^ μ * R * M ^ μ = a ^ μ * (M ^ μ * R) := by ring
      _ < a ^ μ * (M + 1) ^ μ := Nat.mul_lt_mul_of_pos_left hdom ha_pow_pos
  have h2 : a ^ μ * R * M ^ μ < (a + 1) ^ μ * M ^ μ := lt_of_lt_of_le h1 hpow_le
  have h3 : a ^ μ * R < (a + 1) ^ μ := Nat.lt_of_mul_lt_mul_right h2
  exact lt_of_lt_of_le h3 (Nat.pow_le_pow_left hab μ)

private def chooseMu {H : ℕ} (M : Fin H → Fin H → ℕ) (h : Fin H) : ℕ :=
  let R := ∏ j : Fin H, if h < j then (M h j) ^ chooseMu M j else 1
  R * M h h
termination_by H - 1 - (h : ℕ)
decreasing_by
  have _hj : (j : ℕ) < H := j.isLt
  have _hh : (h : ℕ) < (j : ℕ) := by assumption
  omega

private lemma chooseMu_eq {H : ℕ} (M : Fin H → Fin H → ℕ) (h : Fin H) :
    chooseMu M h =
      (∏ j : Fin H, if h < j then (M h j) ^ chooseMu M j else 1) * M h h := by
  rw [chooseMu]

private theorem putting_together_pieces_aux
    {n H : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t_blk : Fin H → ℕ)
    (B : ∀ h : Fin H, Fin n → Finset (Fin (t_blk h) → G))
    (h_lt : ∀ h : Fin H, StrictMono (fun i ↦ #(((h : ℕ) + 1) • B h i)))
    (h_eq : ∀ h : Fin H, ∀ h' : ℕ, (h : ℕ) + 1 < h' →
      ∀ i j : Fin n, #(h' • B h i) = #(h' • B h j))
    (S : Set G) (h0 : (0 : G) ∈ S)
    (hB_mem : ∀ h i, ∀ x ∈ B h i, ∀ k, x k ∈ S) :
    ∃ t : ℕ, ∀ σ : Fin H → Equiv.Perm (Fin n),
      ∃ A : Fin n → Finset (Fin t → G),
        (∀ i, (A i).Nonempty) ∧
        (∀ i, ∀ x ∈ A i, ∀ k, x k ∈ S) ∧
        ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  classical
  rcases le_or_gt n 1 with hn | hn
  · refine ⟨0, fun σ ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun h i ↦ Fin.elim0 i⟩
    · refine ⟨fun _ ↦ {0}, fun _ ↦ Finset.singleton_nonempty 0, ?_, fun h i j ↦ ?_⟩
      · intro _ x hx k
        rw [Finset.mem_singleton] at hx
        subst hx
        exact h0
      · have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj; simp
  · have hB_ne : ∀ h : Fin H, ∀ i : Fin n, (B h i).Nonempty := by
      intro h i
      by_contra hempty
      have h0_lt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by
        simp [Fin.lt_def]
      have hstrict := h_lt h h0_lt
      have h_all_empty : ∀ j : Fin n, B h j = ∅ := by
        intro j
        have hcard_eq := h_eq h ((h : ℕ) + 2) (by omega) i j
        have hi_empty : ((h : ℕ) + 2) • B h i = ∅ := by
          by_contra hne
          change ((h : ℕ) + 2) • B h i ≠ ∅ at hne
          rw [← Finset.nonempty_iff_ne_empty] at hne
          exact hempty ((nsmul_finset_nonempty_iff (by omega)).mp hne)
        have h0c : #(((h : ℕ) + 2) • B h i) = 0 := by
          rw [hi_empty, Finset.card_empty]
        rw [h0c] at hcard_eq
        have hj_empty : ((h : ℕ) + 2) • B h j = ∅ := Finset.card_eq_zero.mp hcard_eq.symm
        by_contra hjne
        change B h j ≠ ∅ at hjne
        rw [← Finset.nonempty_iff_ne_empty] at hjne
        have hne' := (nsmul_finset_nonempty_iff (k := (h : ℕ) + 2) (by omega)).mpr hjne
        rw [hj_empty] at hne'
        exact Finset.not_nonempty_empty hne'
      have hB0 : B h ⟨0, by omega⟩ = ∅ := h_all_empty _
      have hB1 : B h ⟨1, by omega⟩ = ∅ := h_all_empty _
      have hne0 : ((h : ℕ) + 1) • B h ⟨0, by omega⟩ = ∅ := by
        rw [hB0]
        by_contra hne
        change ((h : ℕ) + 1) • (∅ : Finset (Fin (t_blk h) → G)) ≠ ∅ at hne
        rw [← Finset.nonempty_iff_ne_empty] at hne
        exact Finset.not_nonempty_empty ((nsmul_finset_nonempty_iff (by omega)).mp hne)
      have hne1 : ((h : ℕ) + 1) • B h ⟨1, by omega⟩ = ∅ := by
        rw [hB1]
        by_contra hne
        change ((h : ℕ) + 1) • (∅ : Finset (Fin (t_blk h) → G)) ≠ ∅ at hne
        rw [← Finset.nonempty_iff_ne_empty] at hne
        exact Finset.not_nonempty_empty ((nsmul_finset_nonempty_iff (by omega)).mp hne)
      dsimp only at hstrict
      rw [hne0, hne1, Finset.card_empty] at hstrict
      exact lt_irrefl 0 hstrict
    have hcard_pos : ∀ h j : Fin H, ∀ i : Fin n, 1 ≤ #(((h : ℕ) + 1) • B j i) := by
      intro h j i
      exact Finset.one_le_card.mpr ((nsmul_finset_nonempty_iff (by omega)).mpr (hB_ne j i))
    let M : Fin H → Fin H → ℕ := fun h j ↦
      Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ #(((h : ℕ) + 1) • B j i))
    have hM_le : ∀ h j : Fin H, ∀ i : Fin n, #(((h : ℕ) + 1) • B j i) ≤ M h j :=
      fun h j i ↦ Finset.le_sup' (fun i : Fin n ↦ #(((h : ℕ) + 1) • B j i)) (Finset.mem_univ i)
    have hM_pos : ∀ h j : Fin H, 1 ≤ M h j :=
      fun h j ↦ le_trans (hcard_pos h j ⟨0, by omega⟩) (hM_le h j ⟨0, by omega⟩)
    let μ : Fin H → ℕ := chooseMu M
    let ι : Type := Σ h : Fin H, Fin (μ h) × Fin (t_blk h)
    let t : ℕ := Fintype.card ι
    let eIdx : ι ≃ Fin t := Fintype.equivFin ι
    let Φ : (∀ h : Fin H, Fin (μ h) → (Fin (t_blk h) → G)) ≃+ (Fin t → G) :=
      { toFun := fun f k ↦ f (eIdx.symm k).1 (eIdx.symm k).2.1 (eIdx.symm k).2.2
        invFun := fun g h m p ↦ g (eIdx ⟨h, m, p⟩)
        left_inv := fun f ↦ funext fun h ↦ funext fun m ↦ funext fun p ↦ by
          dsimp only
          rw [eIdx.symm_apply_apply]
        right_inv := fun g ↦ funext fun k ↦ by
          simp
        map_add' := fun f₁ f₂ ↦ funext fun k ↦ rfl }
    refine ⟨t, fun σ ↦ ?_⟩
    let A : Fin n → Finset (Fin t → G) := fun i ↦
      (Fintype.piFinset fun h : Fin H ↦
        Fintype.piFinset fun _ : Fin (μ h) ↦ B h (σ h i)).image Φ.toAddMonoidHom
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i
      refine Finset.Nonempty.image ?_ _
      choose w hw using fun h : Fin H ↦ hB_ne h (σ h i)
      refine ⟨fun h _ ↦ w h, ?_⟩
      rw [Fintype.mem_piFinset]
      intro h
      rw [Fintype.mem_piFinset]
      intro _
      exact hw h
    · intro i x hx k
      rw [Finset.mem_image] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      rw [Fintype.mem_piFinset] at hf
      have hf1 := hf (eIdx.symm k).1
      rw [Fintype.mem_piFinset] at hf1
      exact hB_mem _ _ _ (hf1 _) _
    · intro h
      rw [HasSameRelOrder.perm_iff_lt]
      intro i₁ i₂
      have hcard_eq : ∀ i : Fin n,
          #(((h : ℕ) + 1) • A i) =
            ∏ j : Fin H, (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j := by
        intro i
        dsimp only [A]
        rw [card_nsmul_image_of_injOn Φ.toAddMonoidHom Φ.injective.injOn,
          card_nsmul_piFinset]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [card_nsmul_piFinset]
        simp
      rw [hcard_eq i₁, hcard_eq i₂]
      have hsplit_eq : ∀ i : Fin n,
          (∏ j : Fin H, (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) =
            (∏ j ∈ Finset.univ.filter (· < h), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) *
              ((#(((h : ℕ) + 1) • B h (σ h i))) ^ μ h *
                (∏ j ∈ Finset.univ.filter (h < ·),
                  (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j)) := by
        intro i
        have hpart1 :
            (∏ j : Fin H, (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) =
              (∏ j ∈ Finset.univ.filter (· ≤ h), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) *
                (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := (· ≤ h))]
          congr 1
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext j; simp [not_le]
        have hpart2 :
            (∏ j ∈ Finset.univ.filter (· ≤ h), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) =
              (∏ j ∈ Finset.univ.filter (· < h), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) *
                (#(((h : ℕ) + 1) • B h (σ h i))) ^ μ h := by
          have hmem : h ∈ Finset.univ.filter (· ≤ h) := by simp
          rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
          congr 1
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.ne, hlt.le⟩⟩
        rw [hpart1, hpart2, mul_assoc]
      rw [hsplit_eq i₁, hsplit_eq i₂]
      have hleft_eq :
          (∏ j ∈ Finset.univ.filter (· < h), (#(((h : ℕ) + 1) • B j (σ j i₁))) ^ μ j) =
            (∏ j ∈ Finset.univ.filter (· < h), (#(((h : ℕ) + 1) • B j (σ j i₂))) ^ μ j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        rw [h_eq j ((h : ℕ) + 1) (by omega) (σ j i₁) (σ j i₂)]
      have hleft_pos :
          0 < ∏ j ∈ Finset.univ.filter (· < h), (#(((h : ℕ) + 1) • B j (σ j i₂))) ^ μ j :=
        Finset.prod_pos fun j _ ↦ pow_pos (hcard_pos h j _) _
      rw [hleft_eq]
      let R : ℕ := ∏ j : Fin H, if h < j then (M h j) ^ μ j else 1
      have hR_pos : 1 ≤ R := Finset.one_le_prod fun j _ ↦ by
        split_ifs
        · exact Nat.one_le_pow _ _ (hM_pos h j)
        · exact le_rfl
      have hμ_eq : μ h = R * M h h := chooseMu_eq M h
      have hdom : (M h h) ^ μ h * R < (M h h + 1) ^ μ h := by
        rw [hμ_eq]
        exact mul_pow_lt_succ_pow (hM_pos h h) hR_pos
      have hright_le : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j) ≤ R := by
        intro i
        dsimp only [R]
        rw [← Finset.prod_filter (p := (h < ·)) (f := fun j ↦ (M h j) ^ μ j)]
        refine Finset.prod_le_prod fun j _ ↦ ?_
        exact Nat.pow_le_pow_left (hM_le h j (σ j i)) _
      have hright_pos : ∀ i : Fin n,
          1 ≤ ∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j i))) ^ μ j := by
        intro i
        exact Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (hcard_pos h j (σ j i))
      have hcompare : ∀ x y : Fin n, σ h x < σ h y →
          (#(((h : ℕ) + 1) • B h (σ h x))) ^ μ h *
            (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j x))) ^ μ j) <
          (#(((h : ℕ) + 1) • B h (σ h y))) ^ μ h *
            (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j y))) ^ μ j) := by
        intro x y hxy
        have hlt_b : #(((h : ℕ) + 1) • B h (σ h x)) < #(((h : ℕ) + 1) • B h (σ h y)) :=
          h_lt h hxy
        have hdom_xy := pow_domination_of_le (hcard_pos h h (σ h x)) hlt_b (hM_le h h (σ h x))
          hdom
        calc
          (#(((h : ℕ) + 1) • B h (σ h x))) ^ μ h *
              (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j x))) ^ μ j)
              ≤ (#(((h : ℕ) + 1) • B h (σ h x))) ^ μ h * R :=
            Nat.mul_le_mul_left _ (hright_le x)
          _ < (#(((h : ℕ) + 1) • B h (σ h y))) ^ μ h := hdom_xy
          _ ≤ (#(((h : ℕ) + 1) • B h (σ h y))) ^ μ h *
              (∏ j ∈ Finset.univ.filter (h < ·), (#(((h : ℕ) + 1) • B j (σ j y))) ^ μ j) :=
            Nat.le_mul_of_pos_right _ (hright_pos y)
      constructor
      · intro hlt
        have hlt' := Nat.lt_of_mul_lt_mul_left hlt
        by_contra hge
        rw [not_lt] at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hi_eq : i₂ = i₁ := (σ h).injective heq
          subst hi_eq
          exact lt_irrefl _ hlt'
        · have hrev := hcompare i₂ i₁ hgt
          exact lt_asymm hlt' hrev
      · intro hxy
        exact Nat.mul_lt_mul_of_pos_left (hcompare i₁ i₂ hxy) hleft_pos

/-- Uniform building-block assembly (`prop:putting-together-the-pieces`): given building-block
families `B h i ⊆ Fin (t_blk h) → G` satisfying strict monotonicity at `(h + 1)`-fold sumsets and
equality at all higher sumsets `h' > h + 1`, there is a single dimension `t` such that every tuple
of permutations `σ` is realized by nonempty subsets `A i ⊆ Fin t → G`. -/
theorem prop_putting_together_the_pieces_uniform
    {n H : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t_blk : Fin H → ℕ)
    (B : ∀ h : Fin H, Fin n → Finset (Fin (t_blk h) → G))
    (h_lt : ∀ h : Fin H, StrictMono (fun i ↦ #(((h : ℕ) + 1) • B h i)))
    (h_eq : ∀ h : Fin H, ∀ h' : ℕ, (h : ℕ) + 1 < h' →
      ∀ i j : Fin n, #(h' • B h i) = #(h' • B h j)) :
    ∃ t : ℕ, ∀ σ : Fin H → Equiv.Perm (Fin n),
      ∃ A : Fin n → Finset (Fin t → G),
        (∀ i, (A i).Nonempty) ∧
        ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  obtain ⟨t, ht⟩ := putting_together_pieces_aux t_blk B h_lt h_eq Set.univ (Set.mem_univ 0)
    (fun _ _ _ _ _ ↦ Set.mem_univ _)
  exact ⟨t, fun σ ↦ let ⟨A, hne, _, hord⟩ := ht σ; ⟨A, hne, hord⟩⟩

/-- Building-block assembly (`prop:putting-together-the-pieces`), quantified per permutation tuple
`σ`. -/
theorem prop_putting_together_the_pieces
    {n H : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t_blk : Fin H → ℕ)
    (B : ∀ h : Fin H, Fin n → Finset (Fin (t_blk h) → G))
    (h_lt : ∀ h : Fin H, StrictMono (fun i ↦ #(((h : ℕ) + 1) • B h i)))
    (h_eq : ∀ h : Fin H, ∀ h' : ℕ, (h : ℕ) + 1 < h' →
      ∀ i j : Fin n, #(h' • B h i) = #(h' • B h j)) :
    ∀ σ : Fin H → Equiv.Perm (Fin n),
      ∃ t : ℕ, ∃ A : Fin n → Finset (Fin t → G),
        (∀ i, (A i).Nonempty) ∧
        ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  obtain ⟨t, ht⟩ := prop_putting_together_the_pieces_uniform t_blk B h_lt h_eq
  exact fun σ ↦ ⟨t, ht σ⟩

end PuttingTogether

/-! ### Section 2.3: Positive characteristic -/

section PositiveChar

/-- The set `X(s, t)` of vectors in `Fin t → ZMod p` with at most `s` nonzero coordinates (for
`p ≠ 0`; returns `{0}` when `p = 0`). -/
def sparseZModSet (p s t : ℕ) : Finset (Fin t → ZMod p) :=
  if hp : p = 0 then {0}
  else
    have : NeZero p := ⟨hp⟩
    Finset.univ.filter fun x ↦ #{i : Fin t | x i ≠ 0} ≤ s

/-- Definitional unfolding of `sparseZModSet`. -/
theorem sparseZModSet_def (p s t : ℕ) :
    sparseZModSet p s t =
      if hp : p = 0 then {0}
      else
        have : NeZero p := ⟨hp⟩
        Finset.univ.filter fun x ↦ #{i : Fin t | x i ≠ 0} ≤ s :=
  rfl

/-- Membership characterization for `sparseZModSet` when `NeZero p`. -/
@[simp, grind =]
theorem mem_sparseZModSet_iff {p s t : ℕ} [NeZero p] {x : Fin t → ZMod p} :
    x ∈ sparseZModSet p s t ↔ #{i : Fin t | x i ≠ 0} ≤ s := by
  rw [sparseZModSet_def]
  split_ifs with h
  · exact absurd h (NeZero.ne p)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The zero vector always belongs to `sparseZModSet p s t`. -/
theorem zero_mem_sparseZModSet (p s t : ℕ) : (0 : Fin t → ZMod p) ∈ sparseZModSet p s t := by
  rw [sparseZModSet_def]
  split_ifs with hp
  · simp
  · have : NeZero p := ⟨hp⟩
    simp [Finset.mem_filter]

private lemma sparseZModSet_zero (p t : ℕ) [NeZero p] :
    sparseZModSet p 0 t = {0} := by
  ext x
  simp only [mem_sparseZModSet_iff, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, not_not, true_implies,
    Finset.mem_singleton, funext_iff, Pi.zero_apply]

private lemma sparseZModSet_add_sparseZModSet (p a b t : ℕ) [NeZero p] :
    sparseZModSet p a t + sparseZModSet p b t = sparseZModSet p (min (a + b) t) t := by
  ext z
  rw [Finset.mem_add, mem_sparseZModSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_sparseZModSet_iff] at hx hy
    have hsub : Finset.univ.filter (fun i : Fin t ↦ (x + y) i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin t ↦ x i ≠ 0) ∪
          Finset.univ.filter (fun i : Fin t ↦ y i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Finset.mem_union] at hi ⊢
      by_contra hneither
      push Not at hneither
      apply hi
      rw [hneither.1, hneither.2, add_zero]
    have hcard_sum : #{i : Fin t | (x + y) i ≠ 0} ≤ a + b :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hx hy))
    have hcard_t : #{i : Fin t | (x + y) i ≠ 0} ≤ t := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin t ↦ (x + y) i ≠ 0))
    exact le_min hcard_sum hcard_t
  · intro hz
    let S : Finset (Fin t) := Finset.univ.filter fun i ↦ z i ≠ 0
    have hS_le : #S ≤ a + b := le_trans hz (min_le_left _ _)
    have hS_split : ∃ S₁ S₂ : Finset (Fin t),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ #S₁ ≤ a ∧ #S₂ ≤ b := by
      by_cases hSa : #S ≤ a
      · exact ⟨S, ∅, Finset.disjoint_empty_right S, Finset.union_empty S, hSa, by simp⟩
      · have haS : a ≤ #S := le_of_not_ge hSa
        obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq haS
        refine ⟨S₁, S \ S₁, disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hS₁_sub, hS₁_card.le, ?_⟩
        rw [Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]
        omega
    obtain ⟨S₁, S₂, hdisj, hunion, hcard₁, hcard₂⟩ := hS_split
    let x : Fin t → ZMod p := fun i ↦ if i ∈ S₁ then z i else 0
    let y : Fin t → ZMod p := fun i ↦ if i ∈ S₂ then z i else 0
    refine ⟨x, ?_, y, ?_, ?_⟩
    · rw [mem_sparseZModSet_iff]
      have hsub : Finset.univ.filter (fun i : Fin t ↦ x i ≠ 0) ⊆ S₁ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hi
        by_contra hi1
        simp [hi1] at hi
      exact le_trans (Finset.card_le_card hsub) hcard₁
    · rw [mem_sparseZModSet_iff]
      have hsub : Finset.univ.filter (fun i : Fin t ↦ y i ≠ 0) ⊆ S₂ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hi
        by_contra hi2
        simp [hi2] at hi
      exact le_trans (Finset.card_le_card hsub) hcard₂
    · ext i
      simp only [Pi.add_apply, x, y]
      by_cases hi1 : i ∈ S₁
      · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
        simp [hi1, hi2]
      · by_cases hi2 : i ∈ S₂
        · simp [hi1, hi2]
        · have hiS : i ∉ S := by
            rw [← hunion, Finset.mem_union]
            exact not_or.mpr ⟨hi1, hi2⟩
          have hzi : z i = 0 := by
            simpa [S] using hiS
          simp [hi1, hi2, hzi]

/-- Exact sumset identity for `sparseZModSet`: `j • X(s, t) = X(min (j * s) t, t)` for prime `p`,
`s ≤ t`, and `j : ℕ`. -/
theorem nsmul_sparseZModSet_eq {p s t j : ℕ} (hp : p.Prime) (_hs : s ≤ t) :
    j • sparseZModSet p s t = sparseZModSet p (min (j * s) t) t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction j with
  | zero =>
    rw [zero_nsmul, zero_mul, Nat.zero_min, sparseZModSet_zero]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, sparseZModSet_add_sparseZModSet]
    congr 1
    rw [Nat.succ_mul]
    omega

/-- Consequence (i): strict monotonicity of `|j • X(s, t)|` when `s < s'` and `j * s' ≤ t`,
`1 ≤ j`. -/
theorem card_nsmul_sparseZModSet_lt {p s s' t j : ℕ} (hp : p.Prime) (hss' : s < s')
    (hs't : j * s' ≤ t) (hj : 1 ≤ j) :
    #(j • sparseZModSet p s t) < #(j • sparseZModSet p s' t) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs_le : s ≤ t := by nlinarith
  have hs'_le : s' ≤ t := by nlinarith
  rw [nsmul_sparseZModSet_eq hp hs_le, nsmul_sparseZModSet_eq hp hs'_le]
  have hmin1 : min (j * s) t = j * s := min_eq_left (le_trans (Nat.mul_le_mul_left j hss'.le) hs't)
  have hmin2 : min (j * s') t = j * s' := min_eq_left hs't
  rw [hmin1, hmin2]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
  · rw [mem_sparseZModSet_iff] at hx ⊢
    exact le_trans hx (Nat.mul_le_mul_left j hss'.le)
  · let w : Fin t → ZMod p := fun i ↦ if (i : ℕ) < j * s' then 1 else 0
    have hw_supp : (Finset.univ.filter fun i : Fin t ↦ w i ≠ 0) =
        Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < j * s' := by
      ext i
      simp [w, one_ne_zero]
    have hw_card : #{i : Fin t | w i ≠ 0} = j * s' := by
      rw [hw_supp]
      have hcard_eq : #{i : Fin t | (i : ℕ) < j * s'} = #(Finset.range (j * s')) := by
        refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun m hm ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · rw [Finset.mem_range] at hm
          exact ⟨⟨m, lt_of_lt_of_le hm hs't⟩, by simp [hm], rfl⟩
      rw [hcard_eq, Finset.card_range]
    intro hsub
    have hw_mem' : w ∈ sparseZModSet p (j * s') t := by
      rw [mem_sparseZModSet_iff, hw_card]
    have hw_mem := hsub hw_mem'
    rw [mem_sparseZModSet_iff, hw_card] at hw_mem
    nlinarith

/-- Consequence (ii): saturation `|j • X(s, t)| = p ^ t` when `1 ≤ s ≤ t` and `t ≤ j * s`. -/
theorem card_nsmul_sparseZModSet_eq_pow {p s t j : ℕ} (hp : p.Prime) (_hs1 : 1 ≤ s)
    (hst : s ≤ t) (htjs : t ≤ j * s) :
    #(j • sparseZModSet p s t) = p ^ t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [nsmul_sparseZModSet_eq hp hst, min_eq_right htjs]
  have huniv : sparseZModSet p t t = Finset.univ := by
    ext x
    simp only [mem_sparseZModSet_iff, Finset.mem_univ, iff_true]
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin t ↦ x i ≠ 0)
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Positive-characteristic model case (`prop:positive`): for any prime `p` and `n, H : ℕ`, there
exists `Np : ℕ` such that every tuple of permutations `σ : Fin H → Equiv.Perm (Fin n)` is
realized by nonempty subsets of `Fin Np → ZMod p`. -/
theorem prop_positive {p : ℕ} (hp : p.Prime) (n H : ℕ) :
    ∃ Np : ℕ, ∀ σ : Fin H → Equiv.Perm (Fin n),
      ∃ A : Fin n → Finset (Fin Np → ZMod p),
        (∀ i, (A i).Nonempty) ∧
        ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases le_or_gt n 1 with hn | hn
  · refine ⟨0, fun σ ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun h i ↦ Fin.elim0 i⟩
    · exact ⟨fun _ ↦ {0}, fun _ ↦ Finset.singleton_nonempty 0, fun h i j ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj; simp⟩
  · let t_blk : Fin H → ℕ := fun h ↦ ((h : ℕ) + 1) * ((h : ℕ) + 2) * n
    let s_blk : ∀ h : Fin H, Fin n → ℕ := fun h i ↦ ((h : ℕ) + 1) * n + (i : ℕ)
    let B : ∀ h : Fin H, Fin n → Finset (Fin (t_blk h) → ZMod p) :=
      fun h i ↦ sparseZModSet p (s_blk h i) (t_blk h)
    refine prop_putting_together_the_pieces_uniform t_blk B ?_ ?_
    · intro h i j hij
      have hk1 : 1 ≤ (h : ℕ) + 1 := by omega
      have hs_lt : s_blk h i < s_blk h j := by
        dsimp only [s_blk]
        exact Nat.add_lt_add_left hij _
      have hs'_le : ((h : ℕ) + 1) * s_blk h j ≤ t_blk h := by
        dsimp only [s_blk, t_blk]
        have hj : (j : ℕ) + 1 ≤ n := j.isLt
        calc
          ((h : ℕ) + 1) * (((h : ℕ) + 1) * n + (j : ℕ))
              ≤ ((h : ℕ) + 1) * (((h : ℕ) + 1) * n + n) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
          _ = ((h : ℕ) + 1) * ((h : ℕ) + 2) * n := by ring
      exact card_nsmul_sparseZModSet_lt hp hs_lt hs'_le hk1
    · intro h h' hh' i j
      have hi1 : 1 ≤ s_blk h i := by dsimp only [s_blk]; nlinarith
      have hj1 : 1 ≤ s_blk h j := by dsimp only [s_blk]; nlinarith
      have hs_le : ∀ k : Fin n, s_blk h k ≤ t_blk h := fun k ↦ by
        dsimp only [s_blk, t_blk]
        have hk : (k : ℕ) + 1 ≤ n := k.isLt
        calc
          ((h : ℕ) + 1) * n + (k : ℕ) ≤ ((h : ℕ) + 1) * n + n := Nat.add_le_add_left (by omega) _
          _ = 1 * (((h : ℕ) + 2) * n) := by ring
          _ ≤ ((h : ℕ) + 1) * (((h : ℕ) + 2) * n) := Nat.mul_le_mul_right _ (by omega)
          _ = ((h : ℕ) + 1) * ((h : ℕ) + 2) * n := by ring
      have ht_le : ∀ k : Fin n, t_blk h ≤ h' * s_blk h k := fun k ↦ by
        dsimp only [s_blk, t_blk]
        have h'le : (h : ℕ) + 2 ≤ h' := hh'
        calc
          ((h : ℕ) + 1) * ((h : ℕ) + 2) * n = ((h : ℕ) + 2) * (((h : ℕ) + 1) * n) := by ring
          _ ≤ h' * (((h : ℕ) + 1) * n + (k : ℕ)) :=
            Nat.mul_le_mul h'le (Nat.le_add_right _ _)
      dsimp only [B]
      rw [card_nsmul_sparseZModSet_eq_pow hp hi1 (hs_le i) (ht_le i),
        card_nsmul_sparseZModSet_eq_pow hp hj1 (hs_le j) (ht_le j)]

end PositiveChar

/-! ### Section 2.4: Characteristic zero -/

section CharZero

/-- The two-interval building block `Y(u, v) = [0, u] ∪ [v - u, v] ⊆ ℤ`. -/
def twoIntervalSet (u v : ℕ) : Finset ℤ :=
  Finset.Icc 0 (u : ℤ) ∪ Finset.Icc ((v : ℤ) - u) v

/-- Definitional unfolding of `twoIntervalSet`. -/
theorem twoIntervalSet_def (u v : ℕ) :
    twoIntervalSet u v = Finset.Icc 0 (u : ℤ) ∪ Finset.Icc ((v : ℤ) - u) v :=
  rfl

/-- `0` always belongs to `twoIntervalSet u v`. -/
theorem zero_mem_twoIntervalSet (u v : ℕ) : (0 : ℤ) ∈ twoIntervalSet u v := by
  rw [twoIntervalSet_def, Finset.mem_union, Finset.mem_Icc]
  left
  exact ⟨le_rfl, Nat.cast_nonneg u⟩

/-- For `u ≤ v`, `twoIntervalSet u v` is contained in `[0, v]`. -/
theorem twoIntervalSet_subset_Icc {u v : ℕ} (huv : u ≤ v) :
    twoIntervalSet u v ⊆ Finset.Icc 0 (v : ℤ) := by
  intro x hx
  rw [twoIntervalSet_def, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hx
  rw [Finset.mem_Icc]
  omega

/-- Exact union expansion of `j • Y(u, v)` into `j + 1` translates of `[0, j * u]`. -/
theorem nsmul_twoIntervalSet_eq_biUnion {u v : ℕ} (_huv : u ≤ v) (j : ℕ) :
    j • twoIntervalSet u v =
      (Finset.range (j + 1)).biUnion fun l ↦
        Finset.Icc ((l : ℤ) * ((v : ℤ) - u)) ((l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u) := by
  rw [twoIntervalSet_def, nsmul_union_eq_biUnion]
  refine Finset.biUnion_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have h0u : (0 : ℤ) ≤ u := Nat.cast_nonneg u
  have hvu : (v : ℤ) - u ≤ v := by omega
  rw [nsmul_Icc_int h0u (j - l), nsmul_Icc_int hvu l,
    Icc_add_Icc_int (mul_le_mul_of_nonneg_left h0u (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hvu (Nat.cast_nonneg _))]
  have hjl : ((j - l : ℕ) : ℤ) = (j : ℤ) - l := Int.ofNat_sub (by omega)
  congr 1
  · ring
  · rw [hjl]; ring

/-- Monotonicity of `twoIntervalSet u v` in `u`. -/
theorem twoIntervalSet_subset_of_le {u u' v : ℕ} (hu : u ≤ u') :
    twoIntervalSet u v ⊆ twoIntervalSet u' v := by
  intro x hx
  rw [twoIntervalSet_def, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hx ⊢
  omega

/-- Consequence (iii): strict monotonicity of `|j • Y(u, v)|` when `u < u'`, `(j + 1) * u' ≤ v`,
and `1 ≤ j`. -/
theorem card_nsmul_twoIntervalSet_lt {u u' v j : ℕ} (huu' : u < u') (hu'v : (j + 1) * u' ≤ v)
    (hj : 1 ≤ j) :
    #(j • twoIntervalSet u v) < #(j • twoIntervalSet u' v) := by
  have huv : u ≤ v := by nlinarith
  have hu'v' : u' ≤ v := by nlinarith
  refine Finset.card_lt_card ⟨nsmul_finset_subset (twoIntervalSet_subset_of_le huu'.le) j, ?_⟩
  intro hsub
  have hmem_rhs : (j : ℤ) * u' ∈ j • twoIntervalSet u' v := by
    rw [nsmul_twoIntervalSet_eq_biUnion hu'v' j, Finset.mem_biUnion]
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.cast_zero, zero_mul, zero_add, Finset.mem_Icc]
    exact ⟨by positivity, le_rfl⟩
  have hmem_lhs := hsub hmem_rhs
  rw [nsmul_twoIntervalSet_eq_biUnion huv j, Finset.mem_biUnion] at hmem_lhs
  obtain ⟨l, hl, hlmem⟩ := hmem_lhs
  rw [Finset.mem_range] at hl
  rw [Finset.mem_Icc] at hlmem
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp only [Nat.cast_zero, zero_mul, zero_add] at hlmem
    have hj_pos : (0 : ℤ) < j := by exact_mod_cast hj
    have hle : (u' : ℤ) ≤ u := le_of_mul_le_mul_left hlmem.2 hj_pos
    omega
  · have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast hl_pos
    have hvu_nn : (0 : ℤ) ≤ (v : ℤ) - u := by omega
    have hstep : (v : ℤ) - u ≤ (l : ℤ) * ((v : ℤ) - u) :=
      le_mul_of_one_le_left hvu_nn hl1
    have hcontra : (v : ℤ) - u ≤ (j : ℤ) * u' := le_trans hstep hlmem.1
    have hcontra_nat : v ≤ j * u' + u := by omega
    nlinarith

/-- Consequence (iv): saturation `j • Y(u, v) = [0, j * v]` when `1 ≤ u ≤ v`, `v - 1 ≤ (j + 1) * u`,
and `1 ≤ j`. -/
theorem nsmul_twoIntervalSet_eq_Icc {u v j : ℕ} (_hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v - 1 ≤ (j + 1) * u) (_hj : 1 ≤ j) :
    j • twoIntervalSet u v = Finset.Icc 0 ((j : ℤ) * v) := by
  refine Finset.Subset.antisymm ?_ ?_
  · calc
      j • twoIntervalSet u v ⊆ j • Finset.Icc 0 (v : ℤ) :=
        nsmul_finset_subset (twoIntervalSet_subset_Icc huv) j
      _ = Finset.Icc 0 ((j : ℤ) * v) := by
        rw [nsmul_Icc_int (Nat.cast_nonneg v) j, mul_zero]
  · rw [nsmul_twoIntervalSet_eq_biUnion huv j]
    have hv_nat : v ≤ (j + 1) * u + 1 := Nat.sub_le_iff_le_add.mp hv
    have hv_z : (v : ℤ) ≤ ((j + 1) * u : ℕ) + 1 := by exact_mod_cast hv_nat
    have hmul_z : (((j + 1) * u : ℕ) : ℤ) = (j : ℤ) * u + u := by push_cast; ring
    have hstep : (v : ℤ) - u ≤ (j : ℤ) * u + 1 := by linarith
    have hcov : ∀ k : ℕ, k ≤ j →
        ∀ z : ℤ, 0 ≤ z → z ≤ (k : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u →
          z ∈ (Finset.range (k + 1)).biUnion fun l ↦
            Finset.Icc ((l : ℤ) * ((v : ℤ) - u)) ((l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u) := by
      intro k hk
      induction k with
      | zero =>
        intro z hz0 hzk
        rw [Finset.mem_biUnion]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Nat.cast_zero, zero_mul, zero_add] at hzk ⊢
        exact Finset.mem_Icc.mpr ⟨hz0, hzk⟩
      | succ k ih =>
        intro z hz0 hzk
        by_cases hle : z ≤ (k : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u
        · have hmem := ih (by omega) z hz0 hle
          rw [Finset.mem_biUnion] at hmem ⊢
          obtain ⟨l, hl, hlmem⟩ := hmem
          exact ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)), hlmem⟩
        · rw [Finset.mem_biUnion]
          refine ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), Finset.mem_Icc.mpr ⟨?_, hzk⟩⟩
          push_cast
          linarith
    intro z hz
    rw [Finset.mem_Icc] at hz
    have htop : (j : ℤ) * v = (j : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u := by ring
    exact hcov j le_rfl z hz.1 (htop ▸ hz.2)

/-- Characteristic-zero model case (`prop:zero`): for any `n, H : ℕ`, there exists `Ninf ≥ 1` such
that every tuple of permutations `σ : Fin H → Equiv.Perm (Fin n)` is realized by nonempty subsets of
`Finset.Icc 0 (Ninf : ℤ)`. -/
theorem prop_zero (n H : ℕ) :
    ∃ Ninf : ℕ, 1 ≤ Ninf ∧
      ∀ σ : Fin H → Equiv.Perm (Fin n),
        ∃ A : Fin n → Finset ℤ,
          (∀ i, (A i).Nonempty) ∧
          (∀ i, A i ⊆ Finset.Icc 0 (Ninf : ℤ)) ∧
          ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  classical
  rcases le_or_gt n 1 with hn | hn
  · refine ⟨1, le_rfl, fun σ ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun h i ↦ Fin.elim0 i⟩
    · exact ⟨fun _ ↦ {0}, fun _ ↦ Finset.singleton_nonempty 0,
        fun _ x hx ↦ by simp_all,
        fun h i j ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          have hj : j = 0 := Subsingleton.elim j 0
          subst hi; subst hj; simp⟩
  · let u_blk : Fin H → Fin n → ℕ := fun h i ↦ ((h : ℕ) + 2) * n + (i : ℕ)
    let v_blk : Fin H → ℕ := fun h ↦ ((h : ℕ) + 2) * ((h : ℕ) + 3) * n
    let M : ℕ := (H + 2) * (H + 3) * n
    let e1 : ℤ ≃+ (Fin 1 → ℤ) :=
      { toFun := fun z _ ↦ z
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun k ↦ by rw [Fin.eq_zero k]
        map_add' := fun _ _ ↦ rfl }
    let t_blk : Fin H → ℕ := fun _ ↦ 1
    let B : ∀ h : Fin H, Fin n → Finset (Fin (t_blk h) → ℤ) :=
      fun h i ↦ (twoIntervalSet (u_blk h i) (v_blk h)).image e1.toAddMonoidHom
    have hv_le_M : ∀ h : Fin H, v_blk h ≤ M := fun h ↦ by
      dsimp only [v_blk, M]
      have hh : (h : ℕ) ≤ H := h.isLt.le
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul (by omega) (by omega))
    have hu_le_v : ∀ h : Fin H, ∀ i : Fin n, u_blk h i ≤ v_blk h := fun h i ↦ by
      dsimp only [u_blk, v_blk]
      have hi : (i : ℕ) < n := i.isLt
      calc
        ((h : ℕ) + 2) * n + (i : ℕ) ≤ ((h : ℕ) + 2) * n + n := Nat.add_le_add_left (by omega) _
        _ = 1 * (((h : ℕ) + 3) * n) := by ring
        _ ≤ ((h : ℕ) + 2) * (((h : ℕ) + 3) * n) := Nat.mul_le_mul_right _ (by omega)
        _ = ((h : ℕ) + 2) * ((h : ℕ) + 3) * n := by ring
    have hB_lt : ∀ h : Fin H, StrictMono (fun i ↦ #(((h : ℕ) + 1) • B h i)) := by
      intro h i j hij
      dsimp only [B]
      rw [card_nsmul_image_of_injOn e1.toAddMonoidHom e1.injective.injOn,
        card_nsmul_image_of_injOn e1.toAddMonoidHom e1.injective.injOn]
      have hu_lt : u_blk h i < u_blk h j := by
        dsimp only [u_blk]
        exact Nat.add_lt_add_left hij _
      have hu_v : (((h : ℕ) + 1) + 1) * u_blk h j ≤ v_blk h := by
        dsimp only [u_blk, v_blk]
        have hj : (j : ℕ) + 1 ≤ n := j.isLt
        calc
          (((h : ℕ) + 1) + 1) * (((h : ℕ) + 2) * n + (j : ℕ))
              ≤ ((h : ℕ) + 2) * (((h : ℕ) + 2) * n + n) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
          _ = ((h : ℕ) + 2) * ((h : ℕ) + 3) * n := by ring
      exact card_nsmul_twoIntervalSet_lt hu_lt hu_v (by omega)
    have hB_eq : ∀ h : Fin H, ∀ h' : ℕ, (h : ℕ) + 1 < h' →
        ∀ i j : Fin n, #(h' • B h i) = #(h' • B h j) := by
      intro h h' hh' i j
      dsimp only [B]
      rw [card_nsmul_image_of_injOn e1.toAddMonoidHom e1.injective.injOn,
        card_nsmul_image_of_injOn e1.toAddMonoidHom e1.injective.injOn]
      have hi1 : 1 ≤ u_blk h i := by dsimp only [u_blk]; nlinarith
      have hj1 : 1 ≤ u_blk h j := by dsimp only [u_blk]; nlinarith
      have hsat : ∀ k : Fin n, v_blk h - 1 ≤ (h' + 1) * u_blk h k := fun k ↦ by
        dsimp only [u_blk, v_blk]
        have hh'' : (h : ℕ) + 3 ≤ h' + 1 := by omega
        have hmul : ((h : ℕ) + 3) * (((h : ℕ) + 2) * n) ≤
            (h' + 1) * (((h : ℕ) + 2) * n + (k : ℕ)) :=
          Nat.mul_le_mul hh'' (Nat.le_add_right _ _)
        calc
          ((h : ℕ) + 2) * ((h : ℕ) + 3) * n - 1
              ≤ ((h : ℕ) + 2) * ((h : ℕ) + 3) * n := Nat.sub_le _ 1
          _ = ((h : ℕ) + 3) * (((h : ℕ) + 2) * n) := by ring
          _ ≤ (h' + 1) * (((h : ℕ) + 2) * n + (k : ℕ)) := hmul
      rw [nsmul_twoIntervalSet_eq_Icc hi1 (hu_le_v h i) (hsat i) (by omega),
        nsmul_twoIntervalSet_eq_Icc hj1 (hu_le_v h j) (hsat j) (by omega)]
    have hB_mem : ∀ h i, ∀ x ∈ B h i, ∀ k, x k ∈ Set.Icc (0 : ℤ) (M : ℤ) := by
      intro h i x hx k
      dsimp only [B] at hx
      rw [Finset.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hz' := twoIntervalSet_subset_Icc (hu_le_v h i) hz
      rw [Finset.mem_Icc] at hz'
      have hvM : (v_blk h : ℤ) ≤ M := by exact_mod_cast hv_le_M h
      exact ⟨hz'.1, le_trans hz'.2 hvM⟩
    obtain ⟨t, ht⟩ := putting_together_pieces_aux t_blk B hB_lt hB_eq
      (Set.Icc (0 : ℤ) (M : ℤ)) ⟨le_rfl, Nat.cast_nonneg M⟩ hB_mem
    let B_base : ℕ := (H + 1) * M + 1
    have hB_base_pos : 1 ≤ B_base := by omega
    refine ⟨max 1 (B_base ^ t - 1), le_max_left _ _, fun σ ↦ ?_⟩
    obtain ⟨A', hA'_ne, hA'_mem, hA'_ord⟩ := ht σ
    let A : Fin n → Finset ℤ := fun i ↦ (A' i).image (baseBHom B_base t)
    refine ⟨A, fun i ↦ (hA'_ne i).image _, fun i z hz ↦ ?_, fun h ↦ ?_⟩
    · rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hbox : ∀ k : Fin t, 0 ≤ x k ∧ x k < B_base := by
        intro k
        have hxk := hA'_mem i x hx k
        refine ⟨hxk.1, lt_of_le_of_lt hxk.2 ?_⟩
        have hM_lt : M < B_base := by
          dsimp only [B_base]
          have hM1 : M ≤ (H + 1) * M := Nat.le_mul_of_pos_left M (by omega)
          omega
        exact_mod_cast hM_lt
      have hbij := (baseBHom_bijOn_Icc (t := t) hB_base_pos).mapsTo hbox
      rw [Set.mem_Icc] at hbij
      rw [Finset.mem_Icc]
      have hpow_ge : 1 ≤ B_base ^ t := Nat.one_le_pow t B_base hB_base_pos
      have hcast : ((B_base ^ t - 1 : ℕ) : ℤ) = (B_base : ℤ) ^ t - 1 := by
        rw [Int.ofNat_sub hpow_ge]
        push_cast
        rfl
      have hle_max : ((B_base ^ t - 1 : ℕ) : ℤ) ≤ (max 1 (B_base ^ t - 1) : ℕ) := by
        exact_mod_cast le_max_right 1 (B_base ^ t - 1)
      exact ⟨hbij.1, le_trans hbij.2 (hcast ▸ hle_max)⟩
    · have hcard_eq : ∀ i : Fin n, #(((h : ℕ) + 1) • A i) = #(((h : ℕ) + 1) • A' i) := by
        intro i
        apply card_nsmul_image_baseBHom (M := M)
        · intro x hx k
          exact hA'_mem i x hx k
        · dsimp only [B_base]
          have hh : (h : ℕ) + 1 ≤ H + 1 := Nat.le_trans h.isLt (Nat.le_succ H)
          have hmul : ((h : ℕ) + 1) * M ≤ (H + 1) * M := Nat.mul_le_mul_right M hh
          omega
      have hfun : (fun i ↦ #(((h : ℕ) + 1) • A i)) = (fun i ↦ #(((h : ℕ) + 1) • A' i)) :=
        funext hcard_eq
      rw [hfun]
      exact hA'_ord h

end CharZero

/-! ### Section 2.1: Reduction to model cases and the main theorem -/

section MainTheorem

private noncomputable def NpFun (n H p : ℕ) : ℕ :=
  if hp : p.Prime then (prop_positive hp n H).choose else 0

private lemma exists_finite_closure_zmultiples {G : Type*} [AddCommGroup G]
    (htor : ∀ x : G, 0 < addOrderOf x) (S : Finset G) :
    Finite (AddSubgroup.closure (S : Set G)) := by
  classical
  have hfin_zmult : ∀ x : G, Finite (AddSubgroup.zmultiples x) := by
    intro x
    have hpos : 0 < addOrderOf x := htor x
    let f : Fin (addOrderOf x) → AddSubgroup.zmultiples x := fun k ↦
      ⟨(k : ℕ) • x, AddSubgroup.nsmul_mem_zmultiples x k⟩
    refine Finite.of_surjective f fun y ↦ ?_
    obtain ⟨z, hz⟩ := y.2
    have hpos_z : (0 : ℤ) < addOrderOf x := by exact_mod_cast hpos
    let r : ℤ := z % (addOrderOf x : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z hpos_z.ne'
    have hrl : r < addOrderOf x := Int.emod_lt_of_pos z hpos_z
    let rN : ℕ := r.toNat
    have hrN_lt : rN < addOrderOf x := by omega
    refine ⟨⟨rN, hrN_lt⟩, Subtype.ext ?_⟩
    change (rN • x) = y.1
    rw [← hz]
    have hq : (z / (addOrderOf x : ℤ)) * (addOrderOf x : ℤ) + r = z := by
      have h := Int.mul_ediv_add_emod z (addOrderOf x : ℤ)
      rw [mul_comm] at h
      exact h
    have hkill : ((z / (addOrderOf x : ℤ)) * (addOrderOf x : ℤ)) • x = 0 := by
      rw [mul_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hrN_eq : (rN : ℤ) = r := Int.toNat_of_nonneg hr0
    change rN • x = z • x
    rw [← natCast_zsmul, hrN_eq, ← hq, add_zsmul, hkill, zero_add]
  let sumHom : (∀ s : S, AddSubgroup.zmultiples s.1) →+ G :=
    { toFun := fun f ↦ ∑ s : S, (f s).1
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib] }
  have hrange : sumHom.range = AddSubgroup.closure (S : Set G) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      refine AddSubgroup.sum_mem _ fun s _ ↦ ?_
      have hs : AddSubgroup.zmultiples s.1 ≤ AddSubgroup.closure (S : Set G) :=
        AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure s.2)
      exact hs (f s).2
    · rw [AddSubgroup.closure_le]
      intro x hx
      let f0 : ∀ s : S, AddSubgroup.zmultiples s.1 :=
        Pi.single (M := fun s : S ↦ AddSubgroup.zmultiples s.1) ⟨x, hx⟩
          ⟨x, AddSubgroup.mem_zmultiples x⟩
      refine ⟨f0, ?_⟩
      change ∑ s : S, (f0 s).1 = x
      rw [Finset.sum_eq_single (⟨x, hx⟩ : S)]
      · simp [f0]
      · intro s _ hne
        simp [f0, Pi.single_eq_of_ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨x, hx⟩ : S)) hmem
  have hfin_dom : Finite (∀ s : S, AddSubgroup.zmultiples s.1) :=
    Pi.finite
  have hfin_range : Finite sumHom.range := Set.finite_range sumHom
  rwa [hrange] at hfin_range

private noncomputable def zmodToPrimePowHom (p m : ℕ) [NeZero p] :
    ZMod p →+ ZMod (p ^ (m + 1)) where
  toFun x := ((x.val * p ^ m : ℕ) : ZMod (p ^ (m + 1)))
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add]
    have hdiv : (x.val + y.val) % p * p ^ m + (x.val + y.val) / p * p ^ (m + 1) =
        (x.val + y.val) * p ^ m := by
      calc
        (x.val + y.val) % p * p ^ m + (x.val + y.val) / p * p ^ (m + 1)
            = ((x.val + y.val) % p + p * ((x.val + y.val) / p)) * p ^ m := by
              rw [pow_succ]; ring
        _ = (x.val + y.val) * p ^ m := by rw [Nat.mod_add_div]
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (p ^ (m + 1)))) hdiv
    rw [Nat.cast_add, Nat.cast_mul ((x.val + y.val) / p), ZMod.natCast_self,
      mul_zero, add_zero] at hcast
    rw [hcast]
    push_cast
    ring

private lemma zmodToPrimePowHom_injective (p m : ℕ) (hp : p.Prime) :
    Function.Injective (@zmodToPrimePowHom p m ⟨hp.ne_zero⟩) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  change ((x.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = 0 at hx
  rw [ZMod.natCast_eq_zero_iff] at hx
  rw [pow_succ'] at hx
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hdvd : p ∣ x.val := (Nat.mul_dvd_mul_iff_right hpm_pos).mp hx
  have hlt : x.val < p := ZMod.val_lt x
  have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  rw [← ZMod.natCast_zmod_val x, hval0, Nat.cast_zero]

private lemma finset_prod_lt_prod_nat {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hs : s.Nonempty) (hf_pos : ∀ a ∈ s, 1 ≤ f a) (hfg : ∀ a ∈ s, f a < g a) :
    ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa_lt : f a < g a := hfg a (Finset.mem_insert_self a t)
    have hfa_pos : 0 < f a := hf_pos a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simpa using hfa_lt
    · have ht_lt := ih ht_ne (fun b hb ↦ hf_pos b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
      calc
        f a * ∏ b ∈ t, f b < f a * ∏ b ∈ t, g b := Nat.mul_lt_mul_of_pos_left ht_lt hfa_pos
        _ ≤ g a * ∏ b ∈ t, g b := Nat.mul_le_mul_right _ hfa_lt.le

/-- Main theorem (`thm:main`): for any `n, H : ℕ`, there exists `N : ℕ` such that in every abelian
group `G` with `ENat.card G ≥ N` and for every `H`-tuple of permutations
`σ : Fin H → Equiv.Perm (Fin n)`, there exist nonempty finite subsets `A 0, ..., A (n - 1) ⊆ G`
such that `|((h : ℕ) + 1) • A i|` has the same relative order as `σ h` for all `h : Fin H`. -/
theorem thm_main (n H : ℕ) :
    ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [DecidableEq G], (N : ℕ∞) ≤ ENat.card G →
      ∀ σ : Fin H → Equiv.Perm (Fin n),
        ∃ A : Fin n → Finset G,
          (∀ i, (A i).Nonempty) ∧
          ∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (σ h) := by
  classical
  obtain ⟨Ninf, hNinf_pos, hzero⟩ := prop_zero n H
  let M₀ : ℕ := max 2 (H * Ninf)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 (H * Ninf)
  have hHNinf_le : H * Ninf ≤ M₀ := le_max_right 2 (H * Ninf)
  let P : Finset ℕ := (Finset.range (M₀ + 1)).filter Nat.Prime
  have hP_ne : P.Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let N : ℕ := M₀ ^ (∑ p ∈ P, NpFun n H p)
  refine ⟨N, fun G _ _ hcard σ ↦ ?_⟩
  by_cases hbig : ∃ x : G, addOrderOf x = 0 ∨ M₀ < addOrderOf x
  · obtain ⟨x, hx⟩ := hbig
    obtain ⟨A', hA'_ne, hA'_sub, hA'_ord⟩ := hzero σ
    let φ : ℤ →+ G :=
      { toFun := fun k ↦ k • x
        map_zero' := zero_zsmul x
        map_add' := fun a b ↦ add_zsmul x a b }
    refine ⟨fun i ↦ (A' i).image φ, fun i ↦ (hA'_ne i).image φ, fun h ↦ ?_⟩
    have hcard_eq : ∀ i : Fin n, #(((h : ℕ) + 1) • (A' i).image φ) = #(((h : ℕ) + 1) • A' i) := by
      intro i
      refine card_nsmul_image_of_injOn φ ?_
      have hbound : ∀ y ∈ ((h : ℕ) + 1) • A' i, 0 ≤ y ∧ y ≤ (M₀ : ℤ) := by
        intro y hy
        have hsub : ((h : ℕ) + 1) • A' i ⊆ ((h : ℕ) + 1) • Finset.Icc 0 (Ninf : ℤ) :=
          nsmul_finset_subset (hA'_sub i) ((h : ℕ) + 1)
        have hy' := hsub hy
        rw [nsmul_Icc_int (Nat.cast_nonneg Ninf) ((h : ℕ) + 1), mul_zero, Finset.mem_Icc] at hy'
        have hle1 : (((h : ℕ) + 1 : ℕ) : ℤ) * Ninf ≤ H * Ninf := by
          exact_mod_cast Nat.mul_le_mul_right Ninf h.isLt
        have hle2 : (H * Ninf : ℤ) ≤ M₀ := by exact_mod_cast hHNinf_le
        exact ⟨hy'.1, le_trans hy'.2 (le_trans hle1 hle2)⟩
      intro y₁ hy₁ y₂ hy₂ hy_eq
      have hb₁ := hbound y₁ hy₁
      have hb₂ := hbound y₂ hy₂
      have hdiff_kill : (y₁ - y₂) • x = 0 := by
        have hy_eq' : y₁ • x = y₂ • x := hy_eq
        rw [sub_zsmul, hy_eq', add_neg_cancel]
      have hnat_kill : (y₁ - y₂).natAbs • x = 0 := by
        rcases Int.natAbs_eq (y₁ - y₂) with hpos | hneg
        · rw [← natCast_zsmul, ← hpos]; exact hdiff_kill
        · rw [← natCast_zsmul, ← neg_eq_iff_eq_neg.mpr hneg, neg_zsmul, hdiff_kill, neg_zero]
      have hdvd : addOrderOf x ∣ (y₁ - y₂).natAbs := addOrderOf_dvd_of_nsmul_eq_zero hnat_kill
      have hle_M₀ : (y₁ - y₂).natAbs ≤ M₀ := by omega
      have habs0 : (y₁ - y₂).natAbs = 0 := by
        rcases hx with hx0 | hxgt
        · rw [hx0] at hdvd
          exact zero_dvd_iff.mp hdvd
        · exact Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt hle_M₀ hxgt)
      omega
    have hfun : (fun i ↦ #(((h : ℕ) + 1) • (A' i).image φ)) =
        (fun i ↦ #(((h : ℕ) + 1) • A' i)) := funext hcard_eq
    rw [hfun]
    exact hA'_ord h
  · push Not at hbig
    have htor : ∀ x : G, 0 < addOrderOf x ∧ addOrderOf x ≤ M₀ := fun x ↦
      ⟨Nat.pos_of_ne_zero (hbig x).1, (hbig x).2⟩
    have hex_K : ∃ K : AddSubgroup G, Finite K ∧ N ≤ Nat.card K := by
      by_cases hfinG : Finite G
      · refine ⟨⊤, inferInstance, ?_⟩
        let _ : Fintype G := Fintype.ofFinite G
        rw [Nat.card_congr (AddSubgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card]
        rw [ENat.card_eq_coe_fintype_card] at hcard
        exact Nat.cast_le.mp hcard
      · have : Infinite G := not_finite_iff_infinite.mp hfinG
        obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G N
        have hfin_cl : Finite (AddSubgroup.closure (S : Set G)) :=
          exists_finite_closure_zmultiples (fun x ↦ (htor x).1) S
        refine ⟨AddSubgroup.closure (S : Set G), hfin_cl, ?_⟩
        let f : S → AddSubgroup.closure (S : Set G) := fun s ↦ ⟨s.1, AddSubgroup.subset_closure s.2⟩
        have hf_inj : Function.Injective f := fun s₁ s₂ h ↦
          Subtype.ext (congrArg (Subtype.val : AddSubgroup.closure (S : Set G) → G) h)
        have hcard_le : Nat.card S ≤ Nat.card (AddSubgroup.closure (S : Set G)) :=
          Nat.card_le_card_of_injective f hf_inj
        simpa [Nat.card_eq_fintype_card, hScard] using hcard_le
    obtain ⟨K, hfinK, hK_card⟩ := hex_K
    have : Finite K := hfinK
    obtain ⟨ι, q, e, hfin_ι, hq_prime, he_pos, ⟨E⟩⟩ :=
      AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv K
    let _ : Fintype ι := Fintype.ofFinite ι
    have hne_z : ∀ i : ι, NeZero (q i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hq_prime i).ne_zero⟩
    have hpow_le_M₀ : ∀ i : ι, q i ^ e i ≤ M₀ := by
      intro i
      let x₀ : ∀ j : ι, ZMod (q j ^ e j) := Pi.single i (1 : ZMod (q i ^ e i))
      let y : K := E.symm x₀
      have hord_x₀ : addOrderOf x₀ = q i ^ e i := by
        apply (addOrderOf_eq_iff (pow_pos (hq_prime i).pos (e i))).mpr
        constructor
        · ext j
          simp only [x₀, Pi.smul_apply, Pi.zero_apply]
          by_cases hj : j = i
          · subst hj
            rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
          · rw [Pi.single_eq_of_ne hj, smul_zero]
        · intro m hm hm_pos hm0
          have hcomp := congrFun hm0 i
          simp only [x₀, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_eq_mul,
            mul_one] at hcomp
          have hdvd : addOrderOf (1 : ZMod (q i ^ e i)) ∣ m := by
            apply addOrderOf_dvd_of_nsmul_eq_zero
            simpa [nsmul_eq_mul] using hcomp
          rw [ZMod.addOrderOf_one] at hdvd
          exact Nat.not_lt_of_le (Nat.le_of_dvd hm_pos hdvd) hm
      have hord_y : addOrderOf y = q i ^ e i := by
        rw [← hord_x₀]
        have hpos_ord : 0 < addOrderOf x₀ := by
          rw [hord_x₀]; exact pow_pos (hq_prime i).pos (e i)
        apply (addOrderOf_eq_iff hpos_ord).mpr
        constructor
        · rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
        · intro m hm hm_pos hm0
          have hm0' : m • x₀ = 0 := E.symm.injective (by rw [map_nsmul, map_zero]; exact hm0)
          exact Nat.not_lt_of_le (Nat.le_of_dvd hm_pos (addOrderOf_dvd_of_nsmul_eq_zero hm0')) hm
      have hord_G : addOrderOf (y : G) = addOrderOf y := AddSubgroup.addOrderOf_coe y
      have hle := (htor (y : G)).2
      omega
    have hq_mem_P : ∀ i : ι, q i ∈ P := by
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq_prime i⟩
      have hle1 : q i ≤ q i ^ e i := Nat.le_self_pow (he_pos i).ne' (q i)
      have hle2 := hpow_le_M₀ i
      omega
    have hcard_prod : Nat.card K = ∏ p ∈ P, ∏ i ∈ Finset.univ.filter (fun i ↦ q i = p),
        q i ^ e i := by
      rw [Nat.card_congr E.toEquiv, Nat.card_pi]
      simp only [Nat.card_zmod]
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := q)
        (fun i _ ↦ hq_mem_P i)]
    have hex_p : ∃ p ∈ P, M₀ ^ NpFun n H p ≤
        ∏ i ∈ Finset.univ.filter (fun i ↦ q i = p), q i ^ e i := by
      by_contra hnone
      push Not at hnone
      have hf_pos : ∀ p ∈ P, 1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ q i = p), q i ^ e i :=
        fun p _ ↦ Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (hq_prime i).pos
      have hprod_lt := finset_prod_lt_prod_nat hP_ne hf_pos hnone
      rw [← hcard_prod, Finset.prod_pow_eq_pow_sum] at hprod_lt
      exact not_lt_of_ge hK_card hprod_lt
    obtain ⟨p, hpP, hp_bound⟩ := hex_p
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    let fiber := Finset.univ.filter (fun i : ι ↦ q i = p)
    have hp_pow_le : M₀ ^ NpFun n H p ≤ M₀ ^ #fiber := by
      refine le_trans hp_bound ?_
      calc
        ∏ i ∈ fiber, q i ^ e i ≤ ∏ _i ∈ fiber, M₀ :=
          Finset.prod_le_prod fun i _ ↦ hpow_le_M₀ i
        _ = M₀ ^ #fiber := by simp
    have hNp_le_fiber : NpFun n H p ≤ #fiber :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < M₀)).mp hp_pow_le
    have hNp_eq : NpFun n H p = (prop_positive hp n H).choose := by
      simp only [NpFun, hp, ↓reduceDIte]
    have hpos_spec := (prop_positive hp n H).choose_spec
    rw [← hNp_eq] at hpos_spec
    obtain ⟨A_p, hA_p_ne, hA_p_ord⟩ := hpos_spec σ
    let emb : Fin (NpFun n H p) ↪ Fin #fiber := Fin.castLEEmb hNp_le_fiber
    let fibEquiv := (Finset.equivFin fiber).symm
    let idxEmb : Fin (NpFun n H p) ↪ ι :=
      ⟨fun j ↦ (fibEquiv (emb j)).1, fun j₁ j₂ h ↦ by
        apply emb.injective
        apply fibEquiv.injective
        exact Subtype.ext h⟩
    have hidx_q : ∀ j, q (idxEmb j) = p := fun j ↦
      (Finset.mem_filter.mp (fibEquiv (emb j)).2).2
    have : NeZero p := ⟨hp.ne_zero⟩
    let compHom (j : Fin (NpFun n H p)) : ZMod p →+ ZMod (q (idxEmb j) ^ e (idxEmb j)) :=
      (ZMod.ringEquivCongr
        (by rw [hidx_q j, Nat.sub_add_cancel (he_pos (idxEmb j))])
        ).toAddEquiv.symm.toAddMonoidHom.comp
        (zmodToPrimePowHom p (e (idxEmb j) - 1))
    have hcomp_inj : ∀ j, Function.Injective (compHom j) := fun j ↦
      (ZMod.ringEquivCongr _).symm.injective.comp
        (zmodToPrimePowHom_injective p (e (idxEmb j) - 1) hp)
    let φ_pi : (Fin (NpFun n H p) → ZMod p) →+ (∀ i : ι, ZMod (q i ^ e i)) :=
      { toFun := fun v ↦ ∑ j : Fin (NpFun n H p), Pi.single (idxEmb j) (compHom j (v j))
        map_zero' := by simp
        map_add' := fun v w ↦ by
          simp only [Pi.add_apply, map_add, Pi.single_add, Finset.sum_add_distrib] }
    have hφ_pi_inj : Function.Injective φ_pi := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      ext j₀
      have hcomp := congrFun hv (idxEmb j₀)
      simp only [φ_pi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
        Pi.zero_apply] at hcomp
      rw [Finset.sum_eq_single j₀] at hcomp
      · rw [Pi.single_eq_same] at hcomp
        exact (hcomp_inj j₀) (by simpa using hcomp)
      · intro j _ hj
        exact Pi.single_eq_of_ne (fun heq ↦ hj (idxEmb.injective heq.symm)) _
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    let φ : (Fin (NpFun n H p) → ZMod p) →+ G :=
      K.subtype.comp (E.symm.toAddMonoidHom.comp φ_pi)
    have hφ_inj : Function.Injective φ :=
      K.subtype_injective.comp (E.symm.injective.comp hφ_pi_inj)
    refine ⟨fun i ↦ (A_p i).image φ, fun i ↦ (hA_p_ne i).image φ, fun h ↦ ?_⟩
    have hcard_eq : ∀ i : Fin n, #(((h : ℕ) + 1) • (A_p i).image φ) = #(((h : ℕ) + 1) • A_p i) :=
      fun i ↦ card_nsmul_image_of_injOn φ hφ_inj.injOn
    have hfun : (fun i ↦ #(((h : ℕ) + 1) • (A_p i).image φ)) =
        (fun i ↦ #(((h : ℕ) + 1) • A_p i)) := funext hcard_eq
    rw [hfun]
    exact hA_p_ord h

end MainTheorem

end Papers.arxiv_2412_18598

end

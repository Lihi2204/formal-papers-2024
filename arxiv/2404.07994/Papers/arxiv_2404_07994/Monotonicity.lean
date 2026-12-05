module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Monotonicity Characterization of the Choquet-like Operator

This module formalizes Section 3.2 and Appendix B of Boczek, Józefiak, Kaluszka, and Okolewski
(`arXiv:2404.07994v1`): the reduction from monotonicity `(M)` to single-coordinate monotonicity
`(M')` (Lemma B.1 / `lem:10`), and the complete characterizations of `(M)` for `n = 2`, `n = 3`,
and `n ≥ 4` (Theorems 3.6–3.8 / `tw:mon_2`, `tw:mon_3`, `tw:mon_n`). All results are proved under
standard Lean axioms.

## Main declarations

- `monotoneCond_of_singleCoordMono`: Lemma B.1 (`lem:10`), deducing `MonotoneCond` from
  `WellDefined` and `SingleCoordMono`.
- `monotoneCond_two_iff`: Theorem 3.6 (`tw:mon_2`), characterizing `MonotoneCond` for `n = 2`.
- `monotoneCond_three_iff`: Theorem 3.7 (`tw:mon_3`), characterizing `MonotoneCond` for `n = 3`.
- `monotoneCond_ge_four_iff`: Theorem 3.8 (`tw:mon_n`), characterizing `MonotoneCond` for `4 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Appendix B (`lem:10`): `monotoneCond_of_singleCoordMono`.
  - Section 3.2 and Appendix B (`tw:mon_2`): `monotoneCond_two_iff`.
  - Section 3.2 and Appendix B (`tw:mon_3`): `monotoneCond_three_iff`.
  - Section 3.2 and Appendix B (`tw:mon_n`): `monotoneCond_ge_four_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section Helpers

/-- Cardinality-based capacity on `Fin n` taking values `0, b₃, b₂, b₁, 1` on sets of cardinality
`0, 1, 2, 3, ≥ 4` respectively. -/
private def chainCap {n : ℕ} (b₁ b₂ b₃ : unitInterval) (hb32 : b₃ ≤ b₂) (hb21 : b₂ ≤ b₁)
    (hn : (match n with | 0 => 0 | 1 => b₃ | 2 => b₂ | 3 => b₁ | _ => 1) = 1) : Capacity n where
  toFun s := match s.card with | 0 => 0 | 1 => b₃ | 2 => b₂ | 3 => b₁ | _ => 1
  map_empty' := by simp
  map_univ' := by simp [hn]
  mono' s t hst := by
    have hc : s.card ≤ t.card := Finset.card_le_card hst
    dsimp only
    match h1 : s.card, h2 : t.card with
    | 0, 0 => exact le_refl 0
    | 0, 1 => exact unitInterval.nonneg'
    | 0, 2 => exact unitInterval.nonneg'
    | 0, 3 => exact unitInterval.nonneg'
    | 0, _ + 4 => exact unitInterval.nonneg'
    | 1, 0 => omega
    | 1, 1 => exact le_refl b₃
    | 1, 2 => exact hb32
    | 1, 3 => exact le_trans hb32 hb21
    | 1, _ + 4 => exact unitInterval.le_one'
    | 2, 0 | 2, 1 => omega
    | 2, 2 => exact le_refl b₂
    | 2, 3 => exact hb21
    | 2, _ + 4 => exact unitInterval.le_one'
    | 3, 0 | 3, 1 | 3, 2 => omega
    | 3, 3 => exact le_refl b₁
    | 3, _ + 4 => exact unitInterval.le_one'
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 => omega
    | _ + 4, _ + 4 => exact le_refl 1

private lemma chainCap_apply {n : ℕ} {b₁ b₂ b₃ : unitInterval} {hb32 : b₃ ≤ b₂} {hb21 : b₂ ≤ b₁}
    {hn : (match n with | 0 => 0 | 1 => b₃ | 2 => b₂ | 3 => b₁ | _ => 1) = 1}
    (s : Finset (Fin n)) :
    chainCap b₁ b₂ b₃ hb32 hb21 hn s =
      match s.card with | 0 => 0 | 1 => b₃ | 2 => b₂ | 3 => b₁ | _ => 1 := rfl

private lemma card_upperSet_one {n : ℕ} (i : Fin n) :
    (upperSet (1 : Equiv.Perm (Fin n)) i).card = n - i.val := by
  rw [upperSet_def, Finset.card_image_of_injective _ (Equiv.injective _)]
  exact Fin.card_Ici i

private lemma upperSet_of_val_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (hj : j.val = 0) : upperSet σ j = Finset.univ := by
  ext x
  simp only [mem_upperSet_iff, Finset.mem_univ, iff_true, Fin.le_def]
  omega

private lemma nextUpperSet_of_val_succ_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (hj : j.val + 1 = n) : nextUpperSet σ j = ∅ := by
  ext x
  simp only [mem_nextUpperSet_iff, Finset.notMem_empty, iff_false, Fin.lt_def]
  have := (σ.symm x).isLt
  omega

private lemma prevVal_of_val_eq_zero {U : Type*} {K : Set U} {n : ℕ} (zeroK : K)
    (X : Fin n → K) (σ : Equiv.Perm (Fin n)) (j : Fin n) (hj : j.val = 0) :
    prevVal zeroK X σ j = zeroK := by
  simp [prevVal_def, hj]

private lemma prevVal_of_val_pos {U : Type*} {K : Set U} {n : ℕ} (zeroK : K)
    (X : Fin n → K) (σ : Equiv.Perm (Fin n)) (j : Fin n) (hj : 0 < j.val) :
    prevVal zeroK X σ j = X (σ ⟨j.val - 1, by omega⟩) := by
  have hne : j.val ≠ 0 := by omega
  simp [prevVal_def, hne]

private lemma prevVal_le_self {U : Type*} {leP : PartialOrder U} {leA : LinearOrder U}
    {K : Set U} {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK)
    (hadm : IsAdmissibleOrder leP leA) {n : ℕ} {X : Fin n → K} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAdmissiblePerm leA X σ) (j : Fin n) :
    leA.le (prevVal ⟨zeroK, hK.zero_mem⟩ X σ j).1 (X (σ j)).1 := by
  by_cases hj0 : j.val = 0
  · rw [prevVal_of_val_eq_zero _ X σ j hj0]
    exact (hK.le_admissible hadm (X (σ j)).2).1
  · rw [prevVal_of_val_pos _ X σ j (by omega)]
    exact (isAdmissiblePerm_iff.mp hσ)
      (show (⟨j.val - 1, by omega⟩ : Fin n) ≤ j by simp [Fin.le_def])

private lemma le_of_lt_leA {U : Type*} {leA : LinearOrder U} {x y : U} (h : leA.lt x y) :
    leA.le x y := ((leA.lt_iff_le_not_ge x y).mp h).1

private lemma lt_of_le_ne_leA {U : Type*} {leA : LinearOrder U} {x y : U}
    (hle : leA.le x y) (hne : x ≠ y) : leA.lt x y :=
  (leA.lt_iff_le_not_ge x y).mpr ⟨hle, fun hge ↦ hne (leA.le_antisymm _ _ hle hge)⟩

end Helpers

section LemmaB1

variable {U : Type*}

/-- Lemma B.1 (`lem:10`): if the Choquet-like operator is well-defined and satisfies the
single-coordinate monotonicity condition `(M')` (`SingleCoordMono`), then it satisfies the full
monotonicity condition `(M)` (`MonotoneCond`). -/
theorem monotoneCond_of_singleCoordMono [AddCommSemigroup U] {leA : LinearOrder U}
    {K : Set U} {zeroK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K}
    (hWD : WellDefined leA zeroK hn L) (hM' : SingleCoordMono leA zeroK hn L) :
    MonotoneCond leA zeroK hn L := by
  have hsingle : ∀ (X Z : Fin n → K) (p : Fin n), leA.lt (X p).1 (Z p).1 →
      (∀ i : Fin n, i ≠ p → X i = Z i) →
      ∀ (σ τ : Equiv.Perm (Fin n)), IsAdmissiblePerm leA X σ → IsAdmissiblePerm leA Z τ →
        ∀ (μ : Capacity n),
          leA.le (choquetOp zeroK hn L X μ σ) (choquetOp zeroK hn L Z μ τ) := by
    intro X Z p hp hrest σ τ hσ hτ μ
    let X' : Fin n → K := X ∘ σ
    let Z' : Fin n → K := Z ∘ σ
    let μ' : Capacity n := μ.comap σ
    let τ' : Equiv.Perm (Fin n) := σ⁻¹ * τ
    let p' : Fin n := σ.symm p
    have hX'1 : IsAdmissiblePerm leA X' 1 :=
      isAdmissiblePerm_iff.mpr fun i j hij ↦ (isAdmissiblePerm_iff.mp hσ) hij
    have hp' : leA.lt (X' p').1 (Z' p').1 := by
      simpa [X', Z', p', Function.comp] using hp
    have hrest' : ∀ i : Fin n, i ≠ p' → X' i = Z' i := fun i hi ↦
      hrest (σ i) fun hEq ↦ hi (by simp [p', ← hEq])
    obtain ⟨τ₀, hτ₀, hle⟩ := (singleCoordMono_iff.mp hM') X' Z' hX'1 p' hp' hrest' μ'
    have hτ' : IsAdmissiblePerm leA Z' τ' := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
      simpa [Z', τ', Function.comp, Equiv.Perm.mul_apply] using (isAdmissiblePerm_iff.mp hτ) hij
    have heqZ : choquetOp zeroK hn L Z' μ' τ₀ = choquetOp zeroK hn L Z' μ' τ' :=
      (wellDefined_iff.mp hWD) Z' μ' τ₀ τ' hτ₀ hτ'
    have hcomapX : choquetOp zeroK hn L X' μ' 1 = choquetOp zeroK hn L X μ σ := by
      have h1 : (1 : Equiv.Perm (Fin n)) = σ⁻¹ * σ := by simp
      rw [h1]
      exact choquetOp_comap zeroK hn L X μ σ σ
    have hcomapZ : choquetOp zeroK hn L Z' μ' τ' = choquetOp zeroK hn L Z μ τ :=
      choquetOp_comap zeroK hn L Z μ σ τ
    rw [heqZ, hcomapX, hcomapZ] at hle
    exact hle
  refine monotoneCond_iff.mpr fun X Z hXZ σ τ hσ hτ μ ↦ ?_
  let Zseq : ℕ → Fin n → K := fun k i ↦ if i.val < k then Z i else X i
  have hind : ∀ k : ℕ, k ≤ n →
      ∀ ρ : Equiv.Perm (Fin n), IsAdmissiblePerm leA (Zseq k) ρ →
        leA.le (choquetOp zeroK hn L X μ σ) (choquetOp zeroK hn L (Zseq k) μ ρ) := by
    intro k hk
    induction k with
    | zero =>
      intro ρ hρ
      have hZ0 : Zseq 0 = X := funext fun i ↦ by simp [Zseq]
      rw [hZ0] at hρ ⊢
      rw [(wellDefined_iff.mp hWD) X μ σ ρ hσ hρ]
    | succ k ih =>
      intro ρ hρ
      obtain ⟨ρ₀, hρ₀⟩ := exists_isAdmissiblePerm leA (Zseq k)
      have hprev := ih (by omega) ρ₀ hρ₀
      let p : Fin n := ⟨k, by omega⟩
      have hrest : ∀ i : Fin n, i ≠ p → Zseq k i = Zseq (k + 1) i := by
        intro i hi
        have hval : i.val ≠ k := fun h ↦ hi (Fin.ext h)
        dsimp only [Zseq]
        split_ifs <;> first | rfl | omega
      have hpk : Zseq k p = X p := by simp [Zseq, p]
      have hpk1 : Zseq (k + 1) p = Z p := by simp [Zseq, p]
      by_cases heq : X p = Z p
      · have hseqEq : Zseq k = Zseq (k + 1) := funext fun i ↦ by
          by_cases hi : i = p
          · subst hi; rw [hpk, hpk1, heq]
          · exact hrest i hi
        rw [hseqEq] at hρ₀ hprev
        rw [(wellDefined_iff.mp hWD) (Zseq (k + 1)) μ ρ₀ ρ hρ₀ hρ] at hprev
        exact hprev
      · have hlt : leA.lt (Zseq k p).1 (Zseq (k + 1) p).1 := by
          rw [hpk, hpk1]
          exact lt_of_le_ne_leA ((pointwiseLe_iff.mp hXZ) p) fun h ↦ heq (Subtype.ext h)
        exact leA.le_trans _ _ _ hprev (hsingle (Zseq k) (Zseq (k + 1)) p hlt hrest ρ₀ ρ hρ₀ hρ μ)
  have hZn : Zseq n = Z := funext fun i ↦ by simp [Zseq, i.isLt]
  have hres := hind n (le_refl n) τ (hZn.symm ▸ hτ)
  rwa [hZn] at hres

end LemmaB1

section CyclicShift

variable {U : Type*}

/-- Cyclic-shift permutation `τ^(k)` from Appendix B: fixes `i < p` and `i > p + k`, shifts
`i ↦ i + 1` on `p ≤ i < p + k`, and maps `p + k ↦ p`. -/
private def shiftPerm {n : ℕ} (p : Fin n) : ∀ (k : ℕ), p.val + k < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, hk =>
    shiftPerm p k (by omega) * Equiv.swap ⟨p.val + k, by omega⟩ ⟨p.val + k + 1, hk⟩

private lemma shiftPerm_apply {n : ℕ} (p : Fin n) :
    ∀ (k : ℕ) (hk : p.val + k < n) (i : Fin n),
      (shiftPerm p k hk i).val =
        if i.val < p.val ∨ p.val + k < i.val then i.val
        else if i.val < p.val + k then i.val + 1
        else p.val
  | 0, _, i => by
    simp only [shiftPerm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | k + 1, hk, i => by
    simp only [shiftPerm, Equiv.Perm.mul_apply]
    have ih := shiftPerm_apply p k (by omega)
    let a : Fin n := ⟨p.val + k, by omega⟩
    let b : Fin n := ⟨p.val + k + 1, hk⟩
    by_cases hia : i = a
    · subst hia
      rw [Equiv.swap_apply_left, ih b]
      simp only [a, b]
      split_ifs <;> omega
    · by_cases hib : i = b
      · subst hib
        rw [Equiv.swap_apply_right, ih a]
        simp only [a, b]
        split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, ih i]
        have hne1 : i.val ≠ p.val + k := fun h ↦ hia (Fin.ext h)
        have hne2 : i.val ≠ p.val + k + 1 := fun h ↦ hib (Fin.ext h)
        split_ifs <;> omega

private lemma shiftPerm_at_add {n : ℕ} (p : Fin n) (k : ℕ) (hk : p.val + k < n) :
    shiftPerm p k hk ⟨p.val + k, hk⟩ = p := by
  ext; rw [shiftPerm_apply]; simp

private lemma shiftPerm_ne_of_ne {n : ℕ} (p : Fin n) (k : ℕ) (hk : p.val + k < n)
    {i : Fin n} (hi : i ≠ ⟨p.val + k, hk⟩) : shiftPerm p k hk i ≠ p := fun hEq ↦
  hi ((shiftPerm p k hk).injective (by rw [hEq, shiftPerm_at_add]))

/-- Core Appendix B reduction: given well-definedness and monotonicity under any single-position
increase preserving a common admissible permutation, `(M')` (`SingleCoordMono`) holds via the
cyclic-shift chain `X^(k)` and `τ^(k)`. -/
private lemma singleCoordMono_of_posStep [AddCommSemigroup U] {leA : LinearOrder U}
    {K : Set U} {zeroK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K}
    (hWD : WellDefined leA zeroK hn L)
    (hstep : ∀ (Y₁ Y₂ : Fin n → K) (ρ : Equiv.Perm (Fin n)) (j : Fin n),
      IsAdmissiblePerm leA Y₁ ρ → IsAdmissiblePerm leA Y₂ ρ →
        (∀ i : Fin n, i ≠ j → Y₁ (ρ i) = Y₂ (ρ i)) →
        leA.le (Y₁ (ρ j)).1 (Y₂ (ρ j)).1 →
        ∀ μ : Capacity n,
          leA.le (choquetOp zeroK hn L Y₁ μ ρ) (choquetOp zeroK hn L Y₂ μ ρ)) :
    SingleCoordMono leA zeroK hn L := by
  classical
  refine singleCoordMono_iff.mpr fun X Z hX1 p hp hrest μ ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ p ≤ i ∧ leA.lt (X i).1 (Z p).1
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_refl p, hp⟩
  let q : Fin n := S.max' ⟨p, hpS⟩
  have hqS : q ∈ S := Finset.max'_mem S ⟨p, hpS⟩
  have hpq : p ≤ q := (Finset.mem_filter.mp hqS).2.1
  have hXq_lt : leA.lt (X q).1 (Z p).1 := (Finset.mem_filter.mp hqS).2.2
  have hZp_le : ∀ j : Fin n, q < j → leA.le (Z p).1 (X j).1 := by
    intro j hqj
    rcases leA.le_total (Z p).1 (X j).1 with hle | hge
    · exact hle
    · by_cases heq : (X j).1 = (Z p).1
      · exact heq ▸ leA.le_refl _
      · have hjS : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, le_trans hpq (le_of_lt hqj), lt_of_le_ne_leA hge heq⟩
        exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hqj)
  let Xstep : ∀ (k : ℕ), p.val + k < n → Fin n → K :=
    fun k hk ↦ Function.update X p (X ⟨p.val + k, hk⟩)
  have hXstep_eval : ∀ (k : ℕ) (hk : p.val + k < n) (i : Fin n),
      Xstep k hk (shiftPerm p k hk i) =
        X ⟨if p.val ≤ i.val ∧ i.val < p.val + k then i.val + 1 else i.val, by
          have := i.isLt; split_ifs <;> omega⟩ := by
    intro k hk i
    by_cases hi : i = ⟨p.val + k, hk⟩
    · subst hi
      rw [shiftPerm_at_add]
      dsimp only [Xstep]
      rw [Function.update_self]
      have hp_le : ¬ (p.val ≤ p.val + k ∧ p.val + k < p.val + k) := by omega
      congr 1; ext; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_le)]
    · have hne := shiftPerm_ne_of_ne p k hk hi
      simp only [Xstep, Function.update_of_ne hne]
      congr 1; ext
      have hsp := shiftPerm_apply p k hk i
      have hne' : i.val ≠ p.val + k := fun h ↦ hi (Fin.ext h)
      dsimp only
      rw [hsp]
      split_ifs <;> omega
  have hXstep_adm : ∀ (k : ℕ) (hk : p.val + k < n),
      IsAdmissiblePerm leA (Xstep k hk) (shiftPerm p k hk) := by
    intro k hk
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    rw [hXstep_eval k hk i, hXstep_eval k hk j]
    apply (isAdmissiblePerm_iff.mp hX1)
    change (if p.val ≤ i.val ∧ i.val < p.val + k then i.val + 1 else i.val) ≤
      if p.val ≤ j.val ∧ j.val < p.val + k then j.val + 1 else j.val
    rw [Fin.le_def] at hij
    split_ifs <;> omega
  have hXstep_next_eval : ∀ (k : ℕ) (hk : p.val + (k + 1) < n) (i : Fin n),
      Xstep (k + 1) hk (shiftPerm p k (by omega) i) =
        X ⟨if p.val ≤ i.val ∧ i.val ≤ p.val + k then i.val + 1 else i.val, by
          have := i.isLt; split_ifs <;> omega⟩ := by
    intro k hk i
    by_cases hi : i = ⟨p.val + k, by omega⟩
    · subst hi
      rw [shiftPerm_at_add]
      dsimp only [Xstep]
      rw [Function.update_self]
      have hp_le : p.val ≤ p.val + k ∧ p.val + k ≤ p.val + k := by omega
      congr 1; ext; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_le h)]; omega
    · have hne := shiftPerm_ne_of_ne p k (by omega) hi
      simp only [Xstep, Function.update_of_ne hne]
      congr 1; ext
      have hsp := shiftPerm_apply p k (by omega) i
      have hne' : i.val ≠ p.val + k := fun h ↦ hi (Fin.ext h)
      dsimp only
      rw [hsp]
      split_ifs <;> omega
  have hXstep_next_adm : ∀ (k : ℕ) (hk : p.val + (k + 1) < n),
      IsAdmissiblePerm leA (Xstep (k + 1) hk) (shiftPerm p k (by omega)) := by
    intro k hk
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    rw [hXstep_next_eval k hk i, hXstep_next_eval k hk j]
    apply (isAdmissiblePerm_iff.mp hX1)
    change (if p.val ≤ i.val ∧ i.val ≤ p.val + k then i.val + 1 else i.val) ≤
      if p.val ≤ j.val ∧ j.val ≤ p.val + k then j.val + 1 else j.val
    rw [Fin.le_def] at hij
    split_ifs <;> omega
  have hchain : ∀ (k : ℕ) (hk : p.val + k < n),
      leA.le (choquetOp zeroK hn L X μ 1)
        (choquetOp zeroK hn L (Xstep k hk) μ (shiftPerm p k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hX0 : Xstep 0 hk = X := funext fun i ↦ by
        by_cases hi : i = p
        · subst hi; simp [Xstep]
        · simp [Xstep, Function.update_of_ne hi]
      rw [hX0]
      exact leA.le_refl _
    | succ k ih =>
      intro hk
      have hk0 : p.val + k < n := by omega
      have hprev := ih hk0
      let j : Fin n := ⟨p.val + k, hk0⟩
      have hstep_k : leA.le
          (choquetOp zeroK hn L (Xstep k hk0) μ (shiftPerm p k hk0))
          (choquetOp zeroK hn L (Xstep (k + 1) hk) μ (shiftPerm p k hk0)) := by
        apply hstep (Xstep k hk0) (Xstep (k + 1) hk) (shiftPerm p k hk0) j
          (hXstep_adm k hk0) (hXstep_next_adm k hk)
        · intro i hi
          simp [Xstep, Function.update_of_ne (shiftPerm_ne_of_ne p k hk0 hi)]
        · rw [shiftPerm_at_add]
          simp only [Xstep, Function.update_self]
          exact (isAdmissiblePerm_iff.mp hX1)
            (show (⟨p.val + k, hk0⟩ : Fin n) ≤ ⟨p.val + (k + 1), hk⟩ by simp [Fin.le_def])
      have hwd_k := (wellDefined_iff.mp hWD) (Xstep (k + 1) hk) μ (shiftPerm p k hk0)
        (shiftPerm p (k + 1) hk) (hXstep_next_adm k hk) (hXstep_adm (k + 1) hk)
      rw [hwd_k] at hstep_k
      exact leA.le_trans _ _ _ hprev hstep_k
  let N : ℕ := q.val - p.val
  have hN : p.val + N < n := by have : p.val ≤ q.val := hpq; have := q.isLt; omega
  have hq_eq : (⟨p.val + N, hN⟩ : Fin n) = q := by
    ext; have : p.val ≤ q.val := hpq; simp only [N]; omega
  let τ : Equiv.Perm (Fin n) := shiftPerm p N hN
  have hZ_eval : ∀ i : Fin n, i ≠ q →
      Z (τ i) = X ⟨if p.val ≤ i.val ∧ i.val < q.val then i.val + 1 else i.val, by
        have := i.isLt; have := q.isLt; split_ifs <;> omega⟩ := by
    intro i hi
    have hne := shiftPerm_ne_of_ne p N hN (hq_eq.symm ▸ hi)
    rw [← hrest (τ i) hne]
    congr 1; ext
    have hsp := shiftPerm_apply p N hN i
    have hne'' : i.val ≠ q.val := fun h ↦ hi (Fin.ext h)
    have hpN : p.val + N = q.val := congrArg Fin.val hq_eq
    dsimp only
    rw [show (τ i).val = (shiftPerm p N hN i).val from rfl, hsp, hpN]
    split_ifs <;> omega
  have hZ_at_q : Z (τ q) = Z p := by rw [← hq_eq, shiftPerm_at_add]
  have hτZ : IsAdmissiblePerm leA Z τ := by
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    by_cases hiq : i = q
    · subst hiq
      by_cases hjq : j = q
      · subst hjq; exact leA.le_refl _
      · rw [hZ_at_q]
        have hqj : q < j := lt_of_le_of_ne hij (Ne.symm hjq)
        rw [hZ_eval j hjq]
        have hqj_val : q.val < j.val := hqj
        have hidx : (⟨if p.val ≤ j.val ∧ j.val < q.val then j.val + 1 else j.val, by
            have := j.isLt; have := q.isLt; split_ifs <;> omega⟩ : Fin n) = j := by
          ext; have hnot : ¬ (p.val ≤ j.val ∧ j.val < q.val) := by omega
          dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        rw [hidx]; exact hZp_le j hqj
    · rw [hZ_eval i hiq]
      by_cases hjq : j = q
      · subst hjq; rw [hZ_at_q]
        have hi_lt : i.val < q.val := by
          have : i ≤ q := hij
          have hne : i.val ≠ q.val := fun h ↦ hiq (Fin.ext h)
          rw [Fin.le_def] at this; omega
        have hle_q : (⟨if p.val ≤ i.val ∧ i.val < q.val then i.val + 1 else i.val, by
            have := i.isLt; have := q.isLt; split_ifs <;> omega⟩ : Fin n) ≤ q := by
          change (if p.val ≤ i.val ∧ i.val < q.val then i.val + 1 else i.val) ≤ q.val
          split_ifs <;> omega
        exact leA.le_trans _ _ _ ((isAdmissiblePerm_iff.mp hX1) hle_q) (le_of_lt_leA hXq_lt)
      · rw [hZ_eval j hjq]
        apply (isAdmissiblePerm_iff.mp hX1)
        change (if p.val ≤ i.val ∧ i.val < q.val then i.val + 1 else i.val) ≤
          if p.val ≤ j.val ∧ j.val < q.val then j.val + 1 else j.val
        have hi_ne : i.val ≠ q.val := fun h ↦ hiq (Fin.ext h)
        have hj_ne : j.val ≠ q.val := fun h ↦ hjq (Fin.ext h)
        rw [Fin.le_def] at hij
        split_ifs <;> omega
  refine ⟨τ, hτZ, leA.le_trans _ _ _ (hchain N hN) ?_⟩
  apply hstep (Xstep N hN) Z τ q (hXstep_adm N hN) hτZ
  · intro i hi
    have hne := shiftPerm_ne_of_ne p N hN (hq_eq.symm ▸ hi)
    rw [← hrest (τ i) hne]
    dsimp only [Xstep]
    rw [Function.update_of_ne hne]
  · rw [← hq_eq, shiftPerm_at_add]
    simp only [Xstep, Function.update_self, hq_eq]
    exact le_of_lt_leA hXq_lt

/-- Reduces a single-position increase of `choquetOp` along a common admissible permutation `ρ` to
either a two-term sum inequality (when `j.val + 1 < n`) or a one-term last-position inequality
(when `j.val + 1 = n`). -/
private lemma choquetOp_le_of_posStep [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {n : ℕ} (hn2 : 2 ≤ n) {L : K → K → unitInterval → unitInterval → K}
    {Y₁ Y₂ : Fin n → K} {ρ : Equiv.Perm (Fin n)} {j : Fin n}
    (hY₁ : IsAdmissiblePerm leA Y₁ ρ) (hY₂ : IsAdmissiblePerm leA Y₂ ρ)
    (hrest : ∀ i : Fin n, i ≠ j → Y₁ (ρ i) = Y₂ (ρ i))
    (μ : Capacity n)
    (hpair : ∀ (hj : j.val + 1 < n),
      leA.le (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j).1 (Y₁ (ρ j)).1 →
      leA.le (Y₂ (ρ j)).1 (Y₁ (ρ ⟨j.val + 1, hj⟩)).1 →
      μ (nextUpperSet ρ ⟨j.val + 1, hj⟩) ≤ μ (upperSet ρ ⟨j.val + 1, hj⟩) →
      μ (upperSet ρ ⟨j.val + 1, hj⟩) ≤ μ (upperSet ρ j) →
      leA.le
        ((L (Y₁ (ρ j)) (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j) (μ (upperSet ρ j))
            (μ (upperSet ρ ⟨j.val + 1, hj⟩)) : U) +
          (L (Y₁ (ρ ⟨j.val + 1, hj⟩)) (Y₁ (ρ j)) (μ (upperSet ρ ⟨j.val + 1, hj⟩))
            (μ (nextUpperSet ρ ⟨j.val + 1, hj⟩)) : U))
        ((L (Y₂ (ρ j)) (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j) (μ (upperSet ρ j))
            (μ (upperSet ρ ⟨j.val + 1, hj⟩)) : U) +
          (L (Y₁ (ρ ⟨j.val + 1, hj⟩)) (Y₂ (ρ j)) (μ (upperSet ρ ⟨j.val + 1, hj⟩))
            (μ (nextUpperSet ρ ⟨j.val + 1, hj⟩)) : U)))
    (hlast : j.val + 1 = n →
      leA.le (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j).1 (Y₁ (ρ j)).1 →
      leA.le
        (L (Y₁ (ρ j)) (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j) (μ (upperSet ρ j)) 0 : U)
        (L (Y₂ (ρ j)) (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j) (μ (upperSet ρ j)) 0 : U)) :
    leA.le (choquetOp ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L Y₁ μ ρ)
      (choquetOp ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L Y₂ μ ρ) := by
  have hcompat : IsOrderCompatAdd leA.toPartialOrder := isOrderCompatAdd_of_strict hstrict
  have hprev_eq : ∀ i : Fin n, i.val ≠ j.val + 1 →
      prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ i = prevVal ⟨zeroK, hK.zero_mem⟩ Y₂ ρ i := by
    intro i hi
    by_cases hi0 : i.val = 0
    · rw [prevVal_of_val_eq_zero _ Y₁ ρ i hi0, prevVal_of_val_eq_zero _ Y₂ ρ i hi0]
    · rw [prevVal_of_val_pos _ Y₁ ρ i (by omega), prevVal_of_val_pos _ Y₂ ρ i (by omega)]
      exact hrest ⟨i.val - 1, by omega⟩
        fun h ↦ hi (by have := congrArg Fin.val h; simp at this; omega)
  have hu_le : leA.le (prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j).1 (Y₁ (ρ j)).1 :=
    prevVal_le_self hK hadm hY₁ j
  rw [choquetOp_def, choquetOp_def]
  by_cases hj : j.val + 1 < n
  · let j' : Fin n := ⟨j.val + 1, hj⟩
    have hjj' : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; simp [j'] at this
    apply finSum_le_of_eq_off_two hcompat hn2 hjj'
    · intro i hij hij'
      rw [hrest i hij, hprev_eq i fun h ↦ hij' (Fin.ext h)]
    · have hp_j : prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j = prevVal ⟨zeroK, hK.zero_mem⟩ Y₂ ρ j :=
        hprev_eq j (by omega)
      have hsub_eq : (⟨j'.val - 1, by omega⟩ : Fin n) = j := by ext; simp [j']
      have hp_j'1 : prevVal ⟨zeroK, hK.zero_mem⟩ Y₁ ρ j' = Y₁ (ρ j) := by
        rw [prevVal_of_val_pos _ Y₁ ρ j' (by simp [j']), hsub_eq]
      have hp_j'2 : prevVal ⟨zeroK, hK.zero_mem⟩ Y₂ ρ j' = Y₂ (ρ j) := by
        rw [prevVal_of_val_pos _ Y₂ ρ j' (by simp [j']), hsub_eq]
      have hYj' : Y₁ (ρ j') = Y₂ (ρ j') := hrest j' hjj'.symm
      have hv_ge : leA.le (Y₂ (ρ j)).1 (Y₁ (ρ j')).1 := by
        rw [hYj']
        exact (isAdmissiblePerm_iff.mp hY₂) (show j ≤ j' by simp [j', Fin.le_def])
      have hb32 : μ (nextUpperSet ρ j') ≤ μ (upperSet ρ j') :=
        μ.mono (nextUpperSet_subset_upperSet ρ j')
      have hb21 : μ (upperSet ρ j') ≤ μ (upperSet ρ j) :=
        μ.mono (upperSet_subset_of_le ρ (by simp [j', Fin.le_def]))
      rw [← hp_j, hp_j'1, hp_j'2, ← hYj', nextUpperSet_eq_upperSet_succ ρ j hj]
      exact hpair hj hu_le hv_ge hb32 hb21
  · have hj_last : j.val + 1 = n := by have := j.isLt; omega
    apply finSum_le_of_eq_off_one hcompat (by omega : 0 < n) j
    · intro i hij
      rw [hrest i hij, hprev_eq i (by have := i.isLt; omega)]
    · rw [← hprev_eq j (by omega), nextUpperSet_of_val_succ_eq ρ j hj_last, μ.map_empty]
      exact hlast hj_last hu_le

end CyclicShift

section MainTheorems

variable {U : Type*}

/-- Theorem 3.6 (`tw:mon_2`): characterization of monotonicity `(M)` of the Choquet-like operator
for `n = 2` under strict addition-compatibility of the admissible linear order `leA`. -/
theorem monotoneCond_two_iff [AddCommSemigroup U] {leP : PartialOrder U} {leA : LinearOrder U}
    {K : Set U} {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK)
    (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {L : K → K → unitInterval → unitInterval → K} :
    MonotoneCond leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 2) L ↔
      WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 2) L ∧
        (∀ (v : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA ⟨zeroK, hK.zero_mem⟩ v)
            (fun x ↦ (L x ⟨zeroK, hK.zero_mem⟩ 1 b : U) + (L v x b 0 : U))) ∧
        (∀ (u : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩)
            (fun x ↦ (L x u b 0 : U))) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  constructor
  · intro hM
    refine ⟨hM.wellDefined, ?_, ?_⟩
    · intro v b
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity 2 := chainCap 1 1 b unitInterval.le_one' (le_refl 1) rfl
      have hμ : μ {1} = b := by simp [μ, chainCap_apply]
      let X : Fin 2 → K := fun i ↦ if i = 0 then x₁ else v
      let Z : Fin 2 → K := fun i ↦ if i = 0 then x₂ else v
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        fin_cases i
        · exact hx12
        · exact leA.le_refl _
      have hX1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact leA.le_refl _
        · exact (mem_orderIcc_iff.mp hx₁).2
        · exact absurd hij (by decide)
        · exact leA.le_refl _
      have hZ1 : IsAdmissiblePerm leA Z 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact leA.le_refl _
        · exact (mem_orderIcc_iff.mp hx₂).2
        · exact absurd hij (by decide)
        · exact leA.le_refl _
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1 hX1 hZ1 μ
      rw [choquetOp_two, choquetOp_two] at hle
      simpa [X, Z, zK, hμ] using hle
    · intro u b
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity 2 := chainCap 1 1 b unitInterval.le_one' (le_refl 1) rfl
      have hμ : μ {1} = b := by simp [μ, chainCap_apply]
      let X : Fin 2 → K := fun i ↦ if i = 0 then u else x₁
      let Z : Fin 2 → K := fun i ↦ if i = 0 then u else x₂
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        fin_cases i
        · exact leA.le_refl _
        · exact hx12
      have hX1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact leA.le_refl _
        · exact (mem_orderIcc_iff.mp hx₁).1
        · exact absurd hij (by decide)
        · exact leA.le_refl _
      have hZ1 : IsAdmissiblePerm leA Z 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact leA.le_refl _
        · exact (mem_orderIcc_iff.mp hx₂).1
        · exact absurd hij (by decide)
        · exact leA.le_refl _
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1 hX1 hZ1 μ
      rw [choquetOp_two, choquetOp_two] at hle
      simp only [Equiv.Perm.one_apply, X, Z, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        hμ] at hle
      exact le_of_add_le_add_left_of_strictCompat hstrict hle
  · rintro ⟨hWD, hb, hc⟩
    apply monotoneCond_of_singleCoordMono hWD
    apply singleCoordMono_of_posStep hWD
    intro Y₁ Y₂ ρ j hY₁ hY₂ hrest hj_le μ
    apply choquetOp_le_of_posStep hK hadm hstrict (by decide : 2 ≤ 2) hY₁ hY₂ hrest μ
    · intro hj _ hv_ge _ _
      have hj0 : j.val = 0 := by omega
      have hnext : nextUpperSet ρ ⟨j.val + 1, hj⟩ = ∅ :=
        nextUpperSet_of_val_succ_eq ρ ⟨j.val + 1, hj⟩ (by dsimp only; omega)
      rw [prevVal_of_val_eq_zero _ Y₁ ρ j hj0, upperSet_of_val_eq_zero ρ j hj0, hnext,
        μ.map_univ, μ.map_empty]
      exact (isNonDecreasingOn_iff.mp
          (hb (Y₁ (ρ ⟨j.val + 1, hj⟩)) (μ (upperSet ρ ⟨j.val + 1, hj⟩))))
        (mem_orderIcc_iff.mpr
          ⟨(hK.le_admissible hadm (Y₁ (ρ j)).2).1, leA.le_trans _ _ _ hj_le hv_ge⟩)
        (mem_orderIcc_iff.mpr ⟨(hK.le_admissible hadm (Y₂ (ρ j)).2).1, hv_ge⟩) hj_le
    · intro _ hu_le
      exact (isNonDecreasingOn_iff.mp (hc (prevVal zK Y₁ ρ j) (μ (upperSet ρ j))))
        (mem_orderIcc_iff.mpr ⟨hu_le, (hK.le_admissible hadm (Y₁ (ρ j)).2).2⟩)
        (mem_orderIcc_iff.mpr
          ⟨leA.le_trans _ _ _ hu_le hj_le, (hK.le_admissible hadm (Y₂ (ρ j)).2).2⟩)
        hj_le

/-- Theorem 3.7 (`tw:mon_3`): characterization of monotonicity `(M)` of the Choquet-like operator
for `n = 3` under strict addition-compatibility of the admissible linear order `leA`. -/
theorem monotoneCond_three_iff [AddCommSemigroup U] {leP : PartialOrder U} {leA : LinearOrder U}
    {K : Set U} {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK)
    (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {L : K → K → unitInterval → unitInterval → K} :
    MonotoneCond leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 3) L ↔
      WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 3) L ∧
        (∀ (v : K) (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          IsNonDecreasingOn leA (orderIcc leA ⟨zeroK, hK.zero_mem⟩ v)
            (fun x ↦ (L x ⟨zeroK, hK.zero_mem⟩ 1 b₁ : U) + (L v x b₁ b₂ : U))) ∧
        (∀ (u v : K), leA.le u.1 v.1 → ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          IsNonDecreasingOn leA (orderIcc leA u v)
            (fun x ↦ (L x u b₁ b₂ : U) + (L v x b₂ 0 : U))) ∧
        (∀ (u : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩)
            (fun x ↦ (L x u b 0 : U))) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  have adm3 : ∀ a b c : K, leA.le a.1 b.1 → leA.le b.1 c.1 →
      IsAdmissiblePerm leA (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c) 1 := by
    intro a b c hab hbc
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · exact leA.le_refl _
    · exact hab
    · exact leA.le_trans _ _ _ hab hbc
    · exact absurd hij (by decide)
    · exact leA.le_refl _
    · exact hbc
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact leA.le_refl _
  constructor
  · intro hM
    refine ⟨hM.wellDefined, ?_, ?_, ?_⟩
    · intro v b₁ b₂ hb
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity 3 := chainCap 1 b₁ b₂ hb unitInterval.le_one' rfl
      have hμ1 : μ (upperSet 1 1) = b₁ := by rw [chainCap_apply, card_upperSet_one]; rfl
      have hμ2 : μ (upperSet 1 2) = b₂ := by rw [chainCap_apply, card_upperSet_one]; rfl
      let X : Fin 3 → K := fun i ↦ match i with | 0 => x₁ | 1 => v | 2 => oK
      let Z : Fin 3 → K := fun i ↦ match i with | 0 => x₂ | 1 => v | 2 => oK
      have hv1 : leA.le v.1 oK.1 := (hK.le_admissible hadm v.2).2
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        fin_cases i
        · exact hx12
        · exact leA.le_refl _
        · exact leA.le_refl _
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1
        (adm3 x₁ v oK (mem_orderIcc_iff.mp hx₁).2 hv1)
        (adm3 x₂ v oK (mem_orderIcc_iff.mp hx₂).2 hv1) μ
      rw [choquetOp_three, choquetOp_three] at hle
      simp only [Equiv.Perm.one_apply, X, Z, hμ1, hμ2] at hle
      exact le_of_add_le_add_right_of_strictCompat hstrict hle
    · intro u v _ b₁ b₂ hb
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity 3 := chainCap 1 b₁ b₂ hb unitInterval.le_one' rfl
      have hμ1 : μ (upperSet 1 1) = b₁ := by rw [chainCap_apply, card_upperSet_one]; rfl
      have hμ2 : μ (upperSet 1 2) = b₂ := by rw [chainCap_apply, card_upperSet_one]; rfl
      let X : Fin 3 → K := fun i ↦ match i with | 0 => u | 1 => x₁ | 2 => v
      let Z : Fin 3 → K := fun i ↦ match i with | 0 => u | 1 => x₂ | 2 => v
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        fin_cases i
        · exact leA.le_refl _
        · exact hx12
        · exact leA.le_refl _
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1
        (adm3 u x₁ v (mem_orderIcc_iff.mp hx₁).1 (mem_orderIcc_iff.mp hx₁).2)
        (adm3 u x₂ v (mem_orderIcc_iff.mp hx₂).1 (mem_orderIcc_iff.mp hx₂).2) μ
      rw [choquetOp_three, choquetOp_three] at hle
      simp only [Equiv.Perm.one_apply, X, Z, hμ1, hμ2, add_assoc] at hle
      exact le_of_add_le_add_left_of_strictCompat hstrict hle
    · intro u b
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity 3 := chainCap 1 1 b unitInterval.le_one' (le_refl 1) rfl
      have hμ2 : μ (upperSet 1 2) = b := by rw [chainCap_apply, card_upperSet_one]; rfl
      let X : Fin 3 → K := fun i ↦ match i with | 0 => zK | 1 => u | 2 => x₁
      let Z : Fin 3 → K := fun i ↦ match i with | 0 => zK | 1 => u | 2 => x₂
      have h0u : leA.le zK.1 u.1 := (hK.le_admissible hadm u.2).1
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        fin_cases i
        · exact leA.le_refl _
        · exact leA.le_refl _
        · exact hx12
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1
        (adm3 zK u x₁ h0u (mem_orderIcc_iff.mp hx₁).1)
        (adm3 zK u x₂ h0u (mem_orderIcc_iff.mp hx₂).1) μ
      rw [choquetOp_three, choquetOp_three] at hle
      simp only [Equiv.Perm.one_apply, X, Z, hμ2] at hle
      exact le_of_add_le_add_left_of_strictCompat hstrict hle
  · rintro ⟨hWD, hb, hc, hd⟩
    apply monotoneCond_of_singleCoordMono hWD
    apply singleCoordMono_of_posStep hWD
    intro Y₁ Y₂ ρ j hY₁ hY₂ hrest hj_le μ
    apply choquetOp_le_of_posStep hK hadm hstrict (by decide : 2 ≤ 3) hY₁ hY₂ hrest μ
    · intro hj hu_le hv_ge hb32 hb21
      by_cases hj0 : j.val = 0
      · rw [prevVal_of_val_eq_zero _ Y₁ ρ j hj0, upperSet_of_val_eq_zero ρ j hj0, μ.map_univ]
        exact (isNonDecreasingOn_iff.mp (hb (Y₁ (ρ ⟨j.val + 1, hj⟩))
            (μ (upperSet ρ ⟨j.val + 1, hj⟩)) (μ (nextUpperSet ρ ⟨j.val + 1, hj⟩)) hb32))
          (mem_orderIcc_iff.mpr
            ⟨(hK.le_admissible hadm (Y₁ (ρ j)).2).1, leA.le_trans _ _ _ hj_le hv_ge⟩)
          (mem_orderIcc_iff.mpr ⟨(hK.le_admissible hadm (Y₂ (ρ j)).2).1, hv_ge⟩) hj_le
      · have hnext : nextUpperSet ρ ⟨j.val + 1, hj⟩ = ∅ :=
          nextUpperSet_of_val_succ_eq ρ ⟨j.val + 1, hj⟩ (by dsimp only; omega)
        rw [hnext, μ.map_empty]
        have huv : leA.le (prevVal zK Y₁ ρ j).1 (Y₁ (ρ ⟨j.val + 1, hj⟩)).1 :=
          leA.le_trans _ _ _ hu_le (leA.le_trans _ _ _ hj_le hv_ge)
        exact (isNonDecreasingOn_iff.mp (hc (prevVal zK Y₁ ρ j) (Y₁ (ρ ⟨j.val + 1, hj⟩)) huv
            (μ (upperSet ρ j)) (μ (upperSet ρ ⟨j.val + 1, hj⟩)) hb21))
          (mem_orderIcc_iff.mpr ⟨hu_le, leA.le_trans _ _ _ hj_le hv_ge⟩)
          (mem_orderIcc_iff.mpr ⟨leA.le_trans _ _ _ hu_le hj_le, hv_ge⟩) hj_le
    · intro _ hu_le
      exact (isNonDecreasingOn_iff.mp (hd (prevVal zK Y₁ ρ j) (μ (upperSet ρ j))))
        (mem_orderIcc_iff.mpr ⟨hu_le, (hK.le_admissible hadm (Y₁ (ρ j)).2).2⟩)
        (mem_orderIcc_iff.mpr
          ⟨leA.le_trans _ _ _ hu_le hj_le, (hK.le_admissible hadm (Y₂ (ρ j)).2).2⟩)
        hj_le

/-- Theorem 3.8 (`tw:mon_n`): characterization of monotonicity `(M)` of the Choquet-like operator
for `4 ≤ n` under strict addition-compatibility of the admissible linear order `leA`. -/
theorem monotoneCond_ge_four_iff [AddCommSemigroup U] {leP : PartialOrder U} {leA : LinearOrder U}
    {K : Set U} {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK)
    (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {n : ℕ} (hn4 : 4 ≤ n) {L : K → K → unitInterval → unitInterval → K} :
    MonotoneCond leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L ↔
      WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L ∧
        (∀ (u v : K), leA.le u.1 v.1 → ∀ (b₁ b₂ b₃ : unitInterval), b₃ ≤ b₂ → b₂ ≤ b₁ →
          IsNonDecreasingOn leA (orderIcc leA u v)
            (fun x ↦ (L x u b₁ b₂ : U) + (L v x b₂ b₃ : U))) ∧
        (∀ (u : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩)
            (fun x ↦ (L x u b 0 : U))) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  have hmatch_n : ∀ b₁ b₂ b₃ : unitInterval,
      (match n with | 0 => 0 | 1 => b₃ | 2 => b₂ | 3 => b₁ | _ => 1) = 1 := by
    intro b₁ b₂ b₃
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rfl
  constructor
  · intro hM
    refine ⟨hM.wellDefined, ?_, ?_⟩
    · intro u v _ b₁ b₂ b₃ hb32 hb21
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity n := chainCap b₁ b₂ b₃ hb32 hb21 (hmatch_n b₁ b₂ b₃)
      let mkT : K → Fin n → K := fun x i ↦
        if i.val < n - 4 then zK else if i.val = n - 4 then u
        else if i.val = n - 3 then x else if i.val = n - 2 then v else oK
      have h0u : leA.le zK.1 u.1 := (hK.le_admissible hadm u.2).1
      have hv1 : leA.le v.1 oK.1 := (hK.le_admissible hadm v.2).2
      have hmkAdm : ∀ x : K, x ∈ orderIcc leA u v → IsAdmissiblePerm leA (mkT x) 1 := by
        intro x hx
        have hux := (mem_orderIcc_iff.mp hx).1
        have hxv := (mem_orderIcc_iff.mp hx).2
        have hmon : ∀ a b : Fin n, a.val ≤ b.val → leA.le (mkT x a).1 (mkT x b).1 := by
          intro a b hab
          have hz_le : ∀ y : K, y = zK ∨ y = u ∨ y = x ∨ y = v ∨ y = oK → leA.le zK.1 y.1 := by
            rintro y (rfl | rfl | rfl | rfl | rfl)
            · exact leA.le_refl _
            · exact h0u
            · exact leA.le_trans _ _ _ h0u hux
            · exact leA.le_trans _ _ _ h0u (leA.le_trans _ _ _ hux hxv)
            · exact (hK.le_admissible hadm oK.2).1
          have hle_o : ∀ y : K, y = zK ∨ y = u ∨ y = x ∨ y = v ∨ y = oK → leA.le y.1 oK.1 := by
            rintro y (rfl | rfl | rfl | rfl | rfl)
            · exact (hK.le_admissible hadm zK.2).2
            · exact (hK.le_admissible hadm y.2).2
            · exact leA.le_trans _ _ _ hxv hv1
            · exact hv1
            · exact leA.le_refl _
          dsimp only [mkT]
          split_ifs
          · exact leA.le_refl _
          · exact hz_le u (Or.inr (Or.inl rfl))
          · exact hz_le x (Or.inr (Or.inr (Or.inl rfl)))
          · exact hz_le v (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact hz_le oK (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · omega
          · exact leA.le_refl _
          · exact hux
          · exact leA.le_trans _ _ _ hux hxv
          · exact hle_o u (Or.inr (Or.inl rfl))
          · omega
          · omega
          · exact leA.le_refl _
          · exact hxv
          · exact hle_o x (Or.inr (Or.inr (Or.inl rfl)))
          · omega
          · omega
          · omega
          · exact leA.le_refl _
          · exact hv1
          · omega
          · omega
          · omega
          · omega
          · exact leA.le_refl _
        exact isAdmissiblePerm_iff.mpr fun i j hij ↦ hmon i j hij
      let X := mkT x₁
      let Z := mkT x₂
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        dsimp only [X, Z, mkT]
        split_ifs
        · exact leA.le_refl _
        · exact leA.le_refl _
        · exact hx12
        · exact leA.le_refl _
        · exact leA.le_refl _
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1 (hmkAdm x₁ hx₁) (hmkAdm x₂ hx₂) μ
      rw [choquetOp_def, choquetOp_def] at hle
      let p : Fin n := ⟨n - 3, by omega⟩
      let q : Fin n := ⟨n - 2, by omega⟩
      have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; simp [p, q] at this; omega
      have hpair := add_le_add_of_finSum_le_of_eq_off_two hstrict (by omega : 2 ≤ n) hpq (by
        intro i hip hiq
        have h1 : i.val ≠ n - 3 := fun h ↦ hip (Fin.ext h)
        have h2 : i.val ≠ n - 2 := fun h ↦ hiq (Fin.ext h)
        have hXi : X i = Z i := by simp [X, Z, mkT, h1]
        have hprevi : prevVal ⟨zeroK, hK.zero_mem⟩ X 1 i =
            prevVal ⟨zeroK, hK.zero_mem⟩ Z 1 i := by
          by_cases hi0 : i.val = 0
          · rw [prevVal_of_val_eq_zero _ X 1 i hi0, prevVal_of_val_eq_zero _ Z 1 i hi0]
          · rw [prevVal_of_val_pos _ X 1 i (by omega), prevVal_of_val_pos _ Z 1 i (by omega)]
            dsimp only [Equiv.Perm.one_apply, X, Z, mkT]
            split_ifs <;> first | rfl | omega
        simp only [Equiv.Perm.one_apply]
        rw [hXi, hprevi]) hle
      have hXp : X p = x₁ := by dsimp only [X, mkT, p]; split_ifs <;> first | rfl | omega
      have hZp : Z p = x₂ := by dsimp only [Z, mkT, p]; split_ifs <;> first | rfl | omega
      have hXq : X q = v := by dsimp only [X, mkT, q]; split_ifs <;> first | rfl | omega
      have hZq : Z q = v := by dsimp only [Z, mkT, q]; split_ifs <;> first | rfl | omega
      have hprevXp : prevVal ⟨zeroK, hK.zero_mem⟩ X 1 p = u := by
        rw [prevVal_of_val_pos _ X 1 p (by simp [p]; omega)]
        dsimp only [Equiv.Perm.one_apply, X, mkT, p]; split_ifs <;> first | rfl | omega
      have hprevZp : prevVal ⟨zeroK, hK.zero_mem⟩ Z 1 p = u := by
        rw [prevVal_of_val_pos _ Z 1 p (by simp [p]; omega)]
        dsimp only [Equiv.Perm.one_apply, Z, mkT, p]; split_ifs <;> first | rfl | omega
      have hprevXq : prevVal ⟨zeroK, hK.zero_mem⟩ X 1 q = x₁ := by
        rw [prevVal_of_val_pos _ X 1 q (by simp [q]; omega)]
        dsimp only [Equiv.Perm.one_apply, X, mkT, q]; split_ifs <;> first | rfl | omega
      have hprevZq : prevVal ⟨zeroK, hK.zero_mem⟩ Z 1 q = x₂ := by
        rw [prevVal_of_val_pos _ Z 1 q (by simp [q]; omega)]
        dsimp only [Equiv.Perm.one_apply, Z, mkT, q]; split_ifs <;> first | rfl | omega
      have hμp : μ (upperSet 1 p) = b₁ := by
        rw [chainCap_apply, card_upperSet_one]
        have : n - p.val = 3 := by simp [p]; omega
        rw [this]
        rfl
      have hμq : μ (upperSet 1 q) = b₂ := by
        rw [chainCap_apply, card_upperSet_one]
        have : n - q.val = 2 := by simp [q]; omega
        rw [this]
        rfl
      have hμnp : μ (nextUpperSet 1 p) = b₂ := by
        have hnext : nextUpperSet (1 : Equiv.Perm (Fin n)) p = upperSet 1 q := by
          simpa [p, q, show n - 3 + 1 = n - 2 by omega] using
            nextUpperSet_eq_upperSet_succ (1 : Equiv.Perm (Fin n)) p (by simp [p]; omega)
        rw [hnext, hμq]
      have hμnq : μ (nextUpperSet 1 q) = b₃ := by
        have hnext : nextUpperSet (1 : Equiv.Perm (Fin n)) q = upperSet 1 ⟨n - 1, by omega⟩ := by
          simpa [q, show n - 2 + 1 = n - 1 by omega] using
            nextUpperSet_eq_upperSet_succ (1 : Equiv.Perm (Fin n)) q (by simp [q]; omega)
        rw [hnext, chainCap_apply, card_upperSet_one]
        have : n - (⟨n - 1, by omega⟩ : Fin n).val = 1 := by simp; omega
        rw [this]
        rfl
      simpa [hXp, hZp, hXq, hZq, hprevXp, hprevZp, hprevXq, hprevZq, hμp, hμq, hμnp, hμnq]
        using hpair
    · intro u b
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
      let μ : Capacity n := chainCap 1 1 b unitInterval.le_one' (le_refl 1) (hmatch_n 1 1 b)
      let mkT : K → Fin n → K := fun x i ↦
        if i.val < n - 2 then zK else if i.val = n - 2 then u else x
      have h0u : leA.le zK.1 u.1 := (hK.le_admissible hadm u.2).1
      have hmkAdm : ∀ x : K, x ∈ orderIcc leA u oK → IsAdmissiblePerm leA (mkT x) 1 := by
        intro x hx
        have hux := (mem_orderIcc_iff.mp hx).1
        refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
        simp only [Equiv.Perm.one_apply, mkT]
        rw [Fin.le_def] at hij
        split_ifs
        · exact leA.le_refl _
        · exact h0u
        · exact leA.le_trans _ _ _ h0u hux
        · omega
        · exact leA.le_refl _
        · exact hux
        · omega
        · omega
        · exact leA.le_refl _
      let X := mkT x₁
      let Z := mkT x₂
      have hXZ : PointwiseLe leA X Z := pointwiseLe_iff.mpr fun i ↦ by
        dsimp only [X, Z, mkT]; split_ifs
        · exact leA.le_refl _
        · exact leA.le_refl _
        · exact hx12
      have hle := (monotoneCond_iff.mp hM) X Z hXZ 1 1 (hmkAdm x₁ hx₁) (hmkAdm x₂ hx₂) μ
      rw [choquetOp_def, choquetOp_def] at hle
      let p : Fin n := ⟨n - 1, by omega⟩
      have hone := le_of_finSum_le_of_eq_off_one hstrict (by omega : 0 < n) p (by
        intro i hip
        have hlt : i.val < n - 1 := by
          have := i.isLt; have hne : i.val ≠ n - 1 := fun h ↦ hip (Fin.ext h); omega
        have hXi : X i = Z i := by
          dsimp only [X, Z, mkT]; split_ifs <;> first | rfl | omega
        have hprevi : prevVal ⟨zeroK, hK.zero_mem⟩ X 1 i =
            prevVal ⟨zeroK, hK.zero_mem⟩ Z 1 i := by
          by_cases hi0 : i.val = 0
          · rw [prevVal_of_val_eq_zero _ X 1 i hi0, prevVal_of_val_eq_zero _ Z 1 i hi0]
          · rw [prevVal_of_val_pos _ X 1 i (by omega), prevVal_of_val_pos _ Z 1 i (by omega)]
            dsimp only [Equiv.Perm.one_apply, X, Z, mkT]; split_ifs <;> first | rfl | omega
        simp only [Equiv.Perm.one_apply]
        rw [hXi, hprevi]) hle
      have hXp : X p = x₁ := by dsimp only [X, mkT, p]; split_ifs <;> first | rfl | omega
      have hZp : Z p = x₂ := by dsimp only [Z, mkT, p]; split_ifs <;> first | rfl | omega
      have hprevXp : prevVal ⟨zeroK, hK.zero_mem⟩ X 1 p = u := by
        rw [prevVal_of_val_pos _ X 1 p (by simp [p]; omega)]
        dsimp only [Equiv.Perm.one_apply, X, mkT, p]; split_ifs <;> first | rfl | omega
      have hprevZp : prevVal ⟨zeroK, hK.zero_mem⟩ Z 1 p = u := by
        rw [prevVal_of_val_pos _ Z 1 p (by simp [p]; omega)]
        dsimp only [Equiv.Perm.one_apply, Z, mkT, p]; split_ifs <;> first | rfl | omega
      have hμp : μ (upperSet 1 p) = b := by
        rw [chainCap_apply, card_upperSet_one]
        have : n - p.val = 1 := by simp [p]; omega
        rw [this]
        rfl
      have hμnp : μ (nextUpperSet 1 p) = 0 := by
        rw [nextUpperSet_of_val_succ_eq _ p (by simp [p]; omega), μ.map_empty]
      simpa [hXp, hZp, hprevXp, hprevZp, hμp, hμnp] using hone
  · rintro ⟨hWD, hb, hc⟩
    apply monotoneCond_of_singleCoordMono hWD
    apply singleCoordMono_of_posStep hWD
    intro Y₁ Y₂ ρ j hY₁ hY₂ hrest hj_le μ
    apply choquetOp_le_of_posStep hK hadm hstrict (by omega : 2 ≤ n) hY₁ hY₂ hrest μ
    · intro hj hu_le hv_ge hb32 hb21
      have huv : leA.le (prevVal zK Y₁ ρ j).1 (Y₁ (ρ ⟨j.val + 1, hj⟩)).1 :=
        leA.le_trans _ _ _ hu_le (leA.le_trans _ _ _ hj_le hv_ge)
      exact (isNonDecreasingOn_iff.mp (hb (prevVal zK Y₁ ρ j) (Y₁ (ρ ⟨j.val + 1, hj⟩)) huv
          (μ (upperSet ρ j)) (μ (upperSet ρ ⟨j.val + 1, hj⟩))
          (μ (nextUpperSet ρ ⟨j.val + 1, hj⟩)) hb32 hb21))
        (mem_orderIcc_iff.mpr ⟨hu_le, leA.le_trans _ _ _ hj_le hv_ge⟩)
        (mem_orderIcc_iff.mpr ⟨leA.le_trans _ _ _ hu_le hj_le, hv_ge⟩) hj_le
    · intro _ hu_le
      exact (isNonDecreasingOn_iff.mp (hc (prevVal zK Y₁ ρ j) (μ (upperSet ρ j))))
        (mem_orderIcc_iff.mpr ⟨hu_le, (hK.le_admissible hadm (Y₁ (ρ j)).2).2⟩)
        (mem_orderIcc_iff.mpr
          ⟨leA.le_trans _ _ _ hu_le hj_le, (hK.le_admissible hadm (Y₂ (ρ j)).2).2⟩)
        hj_le

end MainTheorems

end Papers.arxiv_2404_07994

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "In How
   Ways Can You Play Stanley Solitaire?", arXiv:2406.15980, https://arxiv.org/abs/2406.15980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15980.ThreePileBase
public import Papers.arxiv_2406_15980.TheoremOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of the Three-Pile Fact (`main.tex`, Lines 212--215)

This module completes the proof of the closed-form three-pile **Fact** (`main.tex`, lines 212--215)
from Shalosh B. Ekhad and Doron Zeilberger, *In How Ways Can You Play Stanley Solitaire?*
(`arXiv:2406.15980v1`):

1. **Vexillary boundary walls**:
   - `solitaireCount_wall_b_eq_c`: for `c ≤ a`, the permutation associated to `[c, c, a]` has
     nested Rothe rows (`rotheRow σ 0 = rotheRow σ 1 ⊆ rotheRow σ 2`), hence is `2143`-avoiding
     (vexillary), so `(solitaireCount [c, c, a] : ℚ) = threePileFormulaRat a c c`.
   - `solitaireCount_wall_a_eq_b_sub_one`: for `c < b`, the permutation associated to
     `[b, c, b - 1]` has nested Rothe rows (`rotheRow σ 1 ⊆ rotheRow σ 2 ⊆ rotheRow σ 0`), hence
     is `2143`-avoiding, so
     `(solitaireCount [b, c, b - 1] : ℚ) = threePileFormulaRat (b - 1) b c`.
2. **Left-descent recurrences for `[b, c, a]`**:
   - `solitaireCount_three_pile_rec`: for `0 < c < b ≤ a`,
     `solitaireCount [b, c, a] = solitaireCount [b - 1, c, a] + solitaireCount [b, c - 1, a] +
     solitaireCount [b, c, a - 1]`.
   - `solitaireCount_three_pile_c_zero_rec`: for `0 < b ≤ a`,
     `solitaireCount [b, 0, a] = solitaireCount [b - 1, 0, a] + solitaireCount [b, 0, a - 1]`.
3. **Closed-form Three-Pile Fact**:
   - `solitaireCount_three_pile_eq_threePileFormulaRat`, `three_pile_fact_rat`,
     `three_pile_fact_mul_factorial`, `threePilePoly_pos`, `threePileFormula_dvd`,
     `three_pile_fact`, and `three_pile_fact_nonvacuous`.
-/

public section

namespace Papers.arxiv_2406_15980

open Finset TauCeti TauCeti.BraidGroup EdelmanGreene

/-! ### Part 1: Three-Entry Lehmer Codes, Rothe Rows, and Vexillary Boundary Walls -/

private theorem getD_three (x₀ x₁ x₂ i : ℕ) :
    ([x₀, x₁, x₂] : List ℕ).getD i 0 =
      if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then x₂ else 0 := by
  rcases i with _ | _ | _ | i <;> rfl

private theorem mem_rotheRow_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (v : Fin n) :
    v ∈ rotheRow σ ⟨0, by omega⟩ ↔ v.val < (σ ⟨0, by omega⟩).val := by
  rw [mem_rotheRow_iff_lt_and_forall_lt_ne]
  exact and_iff_left fun q hq ↦ absurd hq (Nat.not_lt_zero q.val)

private theorem mem_rotheRow_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (v : Fin n) :
    v ∈ rotheRow σ ⟨1, by omega⟩ ↔
      v.val < (σ ⟨1, by omega⟩).val ∧ v.val ≠ (σ ⟨0, by omega⟩).val := by
  rw [mem_rotheRow_iff_lt_and_forall_lt_ne]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ h ⟨0, by omega⟩ Nat.zero_lt_one, fun h0 q hq ↦ ?_⟩
  change q.val < 1 at hq
  rw [show q = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
  exact h0

private theorem mem_rotheRow_two_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (v : Fin n) :
    v ∈ rotheRow σ ⟨2, by omega⟩ ↔
      v.val < (σ ⟨2, by omega⟩).val ∧
        v.val ≠ (σ ⟨0, by omega⟩).val ∧
        v.val ≠ (σ ⟨1, by omega⟩).val := by
  rw [mem_rotheRow_iff_lt_and_forall_lt_ne]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h ⟨0, by omega⟩ (by simp), h ⟨1, by omega⟩ (by simp)⟩,
      fun ⟨h0, h1⟩ q hq ↦ ?_⟩
  change q.val < 2 at hq
  rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
  · rw [show q = ⟨0, by omega⟩ from Fin.ext hq0]; exact h0
  · rw [show q = ⟨1, by omega⟩ from Fin.ext hq1]; exact h1

private theorem cardReducedWords_eq_standardCount_rightInversionDiagram_of_avoids_perm2143
    {n : ℕ} {σ : Equiv.Perm (Fin n)} (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    cardReducedWords n σ = standardCount (rightInversionDiagram σ) := by
  rw [cardReducedWords_def]
  change Fintype.card {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
    standardCount (rightInversionDiagram σ)
  rw [card_reducedWords_eq_standardCount_of_avoids_perm2143 hav,
    (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff σ).mpr hav,
    standardCount_transpose]

/-- On the boundary wall `b = c` (`c ≤ a`), the permutation associated to `[c, c, a]` is
`2143`-avoiding (vexillary) with sorted Lehmer partition `(a, c, c)`, so
`(solitaireCount [c, c, a] : ℚ) = threePileFormulaRat a c c`. -/
theorem solitaireCount_wall_b_eq_c {a c : ℕ} (hca : c ≤ a) :
    (solitaireCount [c, c, a] : ℚ) = threePileFormulaRat a c c := by
  let l : List ℕ := [c, c, a]
  let n : ℕ := l.length + l.sum + 1
  have hn : 3 ≤ n := by simp [n, l]; omega
  let hl := getD_lt_length_add_sum_add_one_sub l
  let σ : Equiv.Perm (Fin n) := permOfPosition n l hl
  have hL0 : σ.lehmerCode ⟨0, by omega⟩ = c := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL1 : σ.lehmerCode ⟨1, by omega⟩ = c := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL2 : σ.lehmerCode ⟨2, by omega⟩ = a := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL_ge : ∀ i : Fin n, 3 ≤ i.val → σ.lehmerCode i = 0 := fun i hi ↦ by
    rw [lehmerCode_permOfPosition, getD_three]
    split_ifs <;> omega
  have hσ0 : (σ ⟨0, by omega⟩).val = c := by
    rw [val_apply_zero σ hn, hL0]
  have hσ1 : (σ ⟨1, by omega⟩).val = c + 1 := by
    rw [val_apply_one σ hn, hL0, hL1]
    split_ifs <;> omega
  have hσ2 : (σ ⟨2, by omega⟩).val = a + 2 := by
    rw [val_apply_two σ hn (Or.inl ⟨by rw [hL0, hL1], by rw [hL0, hL2]; exact hca⟩), hL2]
  let S₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val < c
  let S₃ : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ v.val < a + 2 ∧ v.val ≠ c ∧ v.val ≠ c + 1
  have hR0 : rotheRow σ ⟨0, by omega⟩ = S₁ := by
    ext v
    simp only [mem_rotheRow_zero_iff σ hn, hσ0, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR1 : rotheRow σ ⟨1, by omega⟩ = S₁ := by
    ext v
    simp only [mem_rotheRow_one_iff σ hn, hσ0, hσ1, S₁, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hR2 : rotheRow σ ⟨2, by omega⟩ = S₃ := by
    ext v
    simp only [mem_rotheRow_two_iff σ hn, hσ0, hσ1, hσ2, S₃, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hS₁₃ : S₁ ⊆ S₃ := fun v hv ↦ by
    simp only [S₁, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hchain : ∀ i : Fin n,
      rotheRow σ i = ∅ ∨ rotheRow σ i = S₁ ∨ rotheRow σ i = S₁ ∨ rotheRow σ i = S₃ := by
    intro i
    by_cases hi : i.val < 3
    · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hR0]; exact Or.inr (Or.inl rfl)
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hR1]; exact Or.inr (Or.inl rfl)
      · rw [show i = ⟨2, by omega⟩ from Fin.ext h2, hR2]; exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (rotheRow_eq_empty_of_lehmerCode_eq_zero σ (hL_ge i (by omega)))
  have hav : σ.AvoidsPattern PatternPerm.perm2143 :=
    (rotheRow_nested_iff_avoidsPattern_perm2143 σ).mp
      (nested_of_four_chain Subset.rfl hS₁₃ hchain)
  have hdiag :
      rightInversionDiagram σ =
        YoungDiagram.ofRowLensFin ![a, c, c] (antitone_vecThree hca le_rfl) := by
    refine rightInversionDiagram_eq_ofRowLensFin_three σ hn hca le_rfl hL_ge fun k ↦ ?_
    rw [hL0, hL1, hL2]
    omega
  rw [solitaireCount_eq_cardReducedWords_permOfPosition hl (by simp [l]; omega),
    cardReducedWords_eq_standardCount_rightInversionDiagram_of_avoids_perm2143 hav, hdiag,
    standardCount_ofRowLensFin_three_rat hca le_rfl, threePileFormulaRat_wall_b_eq_c]

/-- On the boundary wall `a = b - 1` (`c < b`), the permutation associated to `[b, c, b - 1]` is
`2143`-avoiding (vexillary) with sorted Lehmer partition `(b, b - 1, c)`, so
`(solitaireCount [b, c, b - 1] : ℚ) = threePileFormulaRat (b - 1) b c`. -/
theorem solitaireCount_wall_a_eq_b_sub_one {b c : ℕ} (hcb : c < b) :
    (solitaireCount [b, c, b - 1] : ℚ) = threePileFormulaRat (b - 1) b c := by
  let l : List ℕ := [b, c, b - 1]
  let n : ℕ := l.length + l.sum + 1
  have hn : 3 ≤ n := by simp [n, l]; omega
  let hl := getD_lt_length_add_sum_add_one_sub l
  let σ : Equiv.Perm (Fin n) := permOfPosition n l hl
  have hL0 : σ.lehmerCode ⟨0, by omega⟩ = b := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL1 : σ.lehmerCode ⟨1, by omega⟩ = c := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL2 : σ.lehmerCode ⟨2, by omega⟩ = b - 1 := by
    rw [lehmerCode_permOfPosition]; rfl
  have hL_ge : ∀ i : Fin n, 3 ≤ i.val → σ.lehmerCode i = 0 := fun i hi ↦ by
    rw [lehmerCode_permOfPosition, getD_three]
    split_ifs <;> omega
  have hσ0 : (σ ⟨0, by omega⟩).val = b := by
    rw [val_apply_zero σ hn, hL0]
  have hσ1 : (σ ⟨1, by omega⟩).val = c := by
    rw [val_apply_one σ hn, hL0, hL1]
    split_ifs; omega
  have hσ2 : (σ ⟨2, by omega⟩).val = b + 1 := by
    rw [val_apply_two σ hn (Or.inr ⟨by rw [hL0, hL1]; exact hcb, by rw [hL0, hL2]; omega⟩), hL2]
    omega
  let S₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val < c
  let S₂ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val < b ∧ v.val ≠ c
  let S₃ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val < b
  have hR0 : rotheRow σ ⟨0, by omega⟩ = S₃ := by
    ext v
    simp only [mem_rotheRow_zero_iff σ hn, hσ0, S₃, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR1 : rotheRow σ ⟨1, by omega⟩ = S₁ := by
    ext v
    simp only [mem_rotheRow_one_iff σ hn, hσ0, hσ1, S₁, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hR2 : rotheRow σ ⟨2, by omega⟩ = S₂ := by
    ext v
    simp only [mem_rotheRow_two_iff σ hn, hσ0, hσ1, hσ2, S₂, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hS₁₂ : S₁ ⊆ S₂ := fun v hv ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hS₂₃ : S₂ ⊆ S₃ := fun v hv ↦ by
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.1
  have hchain : ∀ i : Fin n,
      rotheRow σ i = ∅ ∨ rotheRow σ i = S₁ ∨ rotheRow σ i = S₂ ∨ rotheRow σ i = S₃ := by
    intro i
    by_cases hi : i.val < 3
    · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hR0]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hR1]; exact Or.inr (Or.inl rfl)
      · rw [show i = ⟨2, by omega⟩ from Fin.ext h2, hR2]; exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (rotheRow_eq_empty_of_lehmerCode_eq_zero σ (hL_ge i (by omega)))
  have hav : σ.AvoidsPattern PatternPerm.perm2143 :=
    (rotheRow_nested_iff_avoidsPattern_perm2143 σ).mp
      (nested_of_four_chain hS₁₂ hS₂₃ hchain)
  have hb_le : b - 1 ≤ b := Nat.sub_le b 1
  have hcb_le : c ≤ b - 1 := by omega
  have hdiag :
      rightInversionDiagram σ =
        YoungDiagram.ofRowLensFin ![b, b - 1, c] (antitone_vecThree hb_le hcb_le) := by
    refine rightInversionDiagram_eq_ofRowLensFin_three σ hn hb_le hcb_le hL_ge fun k ↦ ?_
    rw [hL0, hL1, hL2]
    omega
  rw [solitaireCount_eq_cardReducedWords_permOfPosition hl (by simp [l]; omega),
    cardReducedWords_eq_standardCount_rightInversionDiagram_of_avoids_perm2143 hav, hdiag,
    standardCount_ofRowLensFin_three_rat hb_le hcb_le,
    threePileFormulaRat_wall_a_eq_b_sub_one (by omega : 0 < b)]

/-! ### Part 2: Left-Descent Recurrences for Three-Pile Permutations -/

private theorem cardReducedWords_eq_solitaireCount_of_lehmerCode_eq_getD {n : ℕ}
    {τ : Equiv.Perm (Fin n)} {l : List ℕ} (hlen : l.length ≤ n)
    (hcode : ∀ x : Fin n, τ.lehmerCode x = l.getD x.val 0) :
    cardReducedWords n τ = solitaireCount l := by
  have hl : ∀ x : Fin n, l.getD x.val 0 < n - x.val := fun x ↦ by
    rw [← hcode x]
    exact τ.lehmerCode_lt x
  have hlist : permLehmerList τ = permLehmerList (permOfPosition n l hl) := by
    rw [permLehmerList_def, permLehmerList_def]
    exact congrArg List.ofFn (funext fun x ↦ by rw [hcode x, lehmerCode_permOfPosition])
  rw [← solitaireCount_permPosition_eq_cardReducedWords, permPosition_def, hlist,
    ← permPosition_def, permPosition_permOfPosition hl hlen, solitaireCount_trim]

private theorem strandSucc_sub_one_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : Fin n}
    (hr : 0 < (σ r).val) :
    strandSucc (⟨(σ r).val - 1, by omega⟩ : Fin (n - 1)) = σ r :=
  Fin.ext (by rw [val_strandSucc]; dsimp; omega)

private theorem inv_strandSucc_sub_one_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : Fin n}
    (hr : 0 < (σ r).val) :
    σ⁻¹ (strandSucc (⟨(σ r).val - 1, by omega⟩ : Fin (n - 1))) = r := by
  rw [strandSucc_sub_one_eq σ hr]
  exact σ.symm_apply_apply r

private theorem isLeftDescent_sub_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : Fin n}
    (hr : 0 < (σ r).val) :
    (permCoxeterSystem n).IsLeftDescent σ ⟨(σ r).val - 1, by omega⟩ ↔
      ∀ q : Fin n, q.val < r.val → (σ q).val + 1 ≠ (σ r).val := by
  rw [isLeftDescent_permCoxeterSystem_iff, inv_strandSucc_sub_one_eq σ hr, Fin.lt_def]
  set i : Fin (n - 1) := ⟨(σ r).val - 1, by omega⟩
  set s : Fin n := σ⁻¹ (strand i)
  have hσs : (σ s).val = (σ r).val - 1 := by
    have hs : σ s = strand i := σ.apply_symm_apply (strand i)
    rw [hs, val_strand]
  have hne_sr : s.val ≠ r.val := fun hval ↦ by
    have heq : s = r := Fin.ext hval
    rw [heq] at hσs
    omega
  constructor
  · intro hrs q hqr hq
    have hqs : σ q = σ s := Fin.ext (by omega)
    have hq_eq : q = s := σ.injective hqs
    rw [hq_eq] at hqr
    omega
  · intro hall
    by_contra hnot
    have hlt : s.val < r.val := by omega
    exact hall s hlt (by omega)

private theorem eq_sub_one_of_inv_strandSucc_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) {r : Fin n} (hr : σ⁻¹ (strandSucc i) = r) (hpos : 0 < (σ r).val) :
    i = ⟨(σ r).val - 1, by omega⟩ := by
  have hσr : σ r = strandSucc i := by
    rw [← hr]
    exact σ.apply_symm_apply (strandSucc i)
  apply Fin.ext
  dsimp only
  have hval : (σ r).val = i.val + 1 := by rw [hσr, val_strandSucc]
  omega

private theorem inv_strandSucc_of_isLeftDescent_three {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hn : 3 ≤ n) (hzero : ∀ r : Fin n, 3 ≤ r.val → σ.lehmerCode r = 0)
    {i : Fin (n - 1)} (h : (permCoxeterSystem n).IsLeftDescent σ i) :
    σ⁻¹ (strandSucc i) = ⟨0, by omega⟩ ∨
      σ⁻¹ (strandSucc i) = ⟨1, by omega⟩ ∨
      σ⁻¹ (strandSucc i) = ⟨2, by omega⟩ := by
  have hpos := lehmerCode_pos_of_isLeftDescent h
  set r := σ⁻¹ (strandSucc i)
  have hr : r.val < 3 := by
    by_contra hge
    rw [hzero r (by omega)] at hpos
    omega
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h0 | h1 | h2
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Fin.ext h2))

private theorem cardReducedWords_simple_mul_three {n x₀ x₁ x₂ y₀ y₁ y₂ : ℕ} (hn : 3 ≤ n)
    (hl : ∀ x : Fin n, ([x₀, x₁, x₂] : List ℕ).getD x.val 0 < n - x.val)
    {i : Fin (n - 1)} {r : Fin n}
    (hdesc : (permCoxeterSystem n).IsLeftDescent (permOfPosition n [x₀, x₁, x₂] hl) i)
    (hinv : (permOfPosition n [x₀, x₁, x₂] hl)⁻¹ (strandSucc i) = r)
    (hy : ∀ k : ℕ,
      (if k = r.val then ([x₀, x₁, x₂] : List ℕ).getD k 0 - 1
        else ([x₀, x₁, x₂] : List ℕ).getD k 0) =
        ([y₀, y₁, y₂] : List ℕ).getD k 0) :
    cardReducedWords n ((permCoxeterSystem n).simple i * permOfPosition n [x₀, x₁, x₂] hl) =
      solitaireCount [y₀, y₁, y₂] := by
  refine cardReducedWords_eq_solitaireCount_of_lehmerCode_eq_getD (by simp; omega) fun x ↦ ?_
  rw [lehmerCode_simple_mul_of_isLeftDescent hdesc x, hinv, lehmerCode_permOfPosition, ← hy x.val]
  simp only [Fin.ext_iff]

private theorem cardReducedWords_simple_mul_three_zero {n x₀ x₁ x₂ : ℕ} (hn : 3 ≤ n)
    (hl : ∀ x : Fin n, ([x₀, x₁, x₂] : List ℕ).getD x.val 0 < n - x.val)
    {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsLeftDescent (permOfPosition n [x₀, x₁, x₂] hl) i)
    (hinv : (permOfPosition n [x₀, x₁, x₂] hl)⁻¹ (strandSucc i) = ⟨0, by omega⟩) :
    cardReducedWords n ((permCoxeterSystem n).simple i * permOfPosition n [x₀, x₁, x₂] hl) =
      solitaireCount [x₀ - 1, x₁, x₂] :=
  cardReducedWords_simple_mul_three hn hl hdesc hinv fun k ↦ by
    rcases k with _ | _ | _ | k <;> rfl

private theorem cardReducedWords_simple_mul_three_one {n x₀ x₁ x₂ : ℕ} (hn : 3 ≤ n)
    (hl : ∀ x : Fin n, ([x₀, x₁, x₂] : List ℕ).getD x.val 0 < n - x.val)
    {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsLeftDescent (permOfPosition n [x₀, x₁, x₂] hl) i)
    (hinv : (permOfPosition n [x₀, x₁, x₂] hl)⁻¹ (strandSucc i) = ⟨1, by omega⟩) :
    cardReducedWords n ((permCoxeterSystem n).simple i * permOfPosition n [x₀, x₁, x₂] hl) =
      solitaireCount [x₀, x₁ - 1, x₂] :=
  cardReducedWords_simple_mul_three hn hl hdesc hinv fun k ↦ by
    rcases k with _ | _ | _ | k <;> rfl

private theorem cardReducedWords_simple_mul_three_two {n x₀ x₁ x₂ : ℕ} (hn : 3 ≤ n)
    (hl : ∀ x : Fin n, ([x₀, x₁, x₂] : List ℕ).getD x.val 0 < n - x.val)
    {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsLeftDescent (permOfPosition n [x₀, x₁, x₂] hl) i)
    (hinv : (permOfPosition n [x₀, x₁, x₂] hl)⁻¹ (strandSucc i) = ⟨2, by omega⟩) :
    cardReducedWords n ((permCoxeterSystem n).simple i * permOfPosition n [x₀, x₁, x₂] hl) =
      solitaireCount [x₀, x₁, x₂ - 1] :=
  cardReducedWords_simple_mul_three hn hl hdesc hinv fun k ↦ by
    rcases k with _ | _ | _ | k <;> rfl

/-- Three-term left-descent recurrence for `solitaireCount [b, c, a]` in the interior region
`0 < c < b ≤ a`. -/
theorem solitaireCount_three_pile_rec {a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b ≤ a) :
    solitaireCount [b, c, a] =
      solitaireCount [b - 1, c, a] +
        solitaireCount [b, c - 1, a] +
        solitaireCount [b, c, a - 1] := by
  let l : List ℕ := [b, c, a]
  let n : ℕ := l.length + l.sum + 1
  have hn : 3 ≤ n := by simp [n, l]; omega
  let hl := getD_lt_length_add_sum_add_one_sub l
  let σ : Equiv.Perm (Fin n) := permOfPosition n l hl
  let r₀ : Fin n := ⟨0, by omega⟩
  let r₁ : Fin n := ⟨1, by omega⟩
  let r₂ : Fin n := ⟨2, by omega⟩
  have hL0 : σ.lehmerCode r₀ = b := by rw [lehmerCode_permOfPosition]; rfl
  have hL1 : σ.lehmerCode r₁ = c := by rw [lehmerCode_permOfPosition]; rfl
  have hL2 : σ.lehmerCode r₂ = a := by rw [lehmerCode_permOfPosition]; rfl
  have hL_ge : ∀ r : Fin n, 3 ≤ r.val → σ.lehmerCode r = 0 := fun r hr ↦ by
    rw [lehmerCode_permOfPosition, getD_three]
    split_ifs <;> omega
  have hσ0 : (σ r₀).val = b := by rw [val_apply_zero σ hn, hL0]
  have hσ1 : (σ r₁).val = c := by
    rw [val_apply_one σ hn, hL0, hL1]
    split_ifs; omega
  have hσ2 : (σ r₂).val = a + 2 := by
    rw [val_apply_two σ hn
      (Or.inl ⟨by rw [hL0, hL1]; omega, by rw [hL0, hL2]; exact hba⟩), hL2]
  have hp0 : 0 < (σ r₀).val := by omega
  have hp1 : 0 < (σ r₁).val := by omega
  have hp2 : 0 < (σ r₂).val := by omega
  let i₀ : Fin (n - 1) := ⟨(σ r₀).val - 1, by omega⟩
  let i₁ : Fin (n - 1) := ⟨(σ r₁).val - 1, by omega⟩
  let i₂ : Fin (n - 1) := ⟨(σ r₂).val - 1, by omega⟩
  have hd0 : (permCoxeterSystem n).IsLeftDescent σ i₀ :=
    (isLeftDescent_sub_one_iff σ hp0).mpr fun q hq ↦ absurd hq (Nat.not_lt_zero q.val)
  have hd1 : (permCoxeterSystem n).IsLeftDescent σ i₁ :=
    (isLeftDescent_sub_one_iff σ hp1).mpr fun q hq ↦ by
      change q.val < 1 at hq
      have hq0 : q = r₀ := Fin.ext (by dsimp [r₀]; omega)
      rw [hq0, hσ0, hσ1]; omega
  have hd2 : (permCoxeterSystem n).IsLeftDescent σ i₂ :=
    (isLeftDescent_sub_one_iff σ hp2).mpr fun q hq ↦ by
      change q.val < 2 at hq
      rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
      · rw [show q = r₀ from Fin.ext hq0, hσ0, hσ2]; omega
      · rw [show q = r₁ from Fin.ext hq1, hσ1, hσ2]; omega
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have h0 : σ.lehmerCode r₀ = 0 := by rw [h1, Equiv.Perm.lehmerCode_one]
    omega
  have hfilt :
      Finset.univ.filter (fun i : Fin (n - 1) ↦ (permCoxeterSystem n).IsLeftDescent σ i) =
        {i₀, i₁, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases inv_strandSucc_of_isLeftDescent_three hn hL_ge h with h0 | h1 | h2
      · exact Or.inl (eq_sub_one_of_inv_strandSucc_eq σ i h0 hp0)
      · exact Or.inr (Or.inl (eq_sub_one_of_inv_strandSucc_eq σ i h1 hp1))
      · exact Or.inr (Or.inr (eq_sub_one_of_inv_strandSucc_eq σ i h2 hp2))
    · rintro (rfl | rfl | rfl)
      · exact hd0
      · exact hd1
      · exact hd2
  have hne01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hne02 : i₀ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
  have hne12 : i₁ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  rw [solitaireCount_eq_cardReducedWords_permOfPosition hl (by simp [l]; omega),
    cardReducedWords_eq_sum_isLeftDescent hσ_ne, hfilt,
    Finset.sum_insert (by simp [hne01, hne02]),
    Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton,
    cardReducedWords_simple_mul_three_zero hn hl hd0 (inv_strandSucc_sub_one_eq σ hp0),
    cardReducedWords_simple_mul_three_one hn hl hd1 (inv_strandSucc_sub_one_eq σ hp1),
    cardReducedWords_simple_mul_three_two hn hl hd2 (inv_strandSucc_sub_one_eq σ hp2),
    add_assoc]

/-- Two-term left-descent recurrence for `solitaireCount [b, 0, a]` when `0 < b ≤ a`. -/
theorem solitaireCount_three_pile_c_zero_rec {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    solitaireCount [b, 0, a] =
      solitaireCount [b - 1, 0, a] + solitaireCount [b, 0, a - 1] := by
  let l : List ℕ := [b, 0, a]
  let n : ℕ := l.length + l.sum + 1
  have hn : 3 ≤ n := by simp [n, l]; omega
  let hl := getD_lt_length_add_sum_add_one_sub l
  let σ : Equiv.Perm (Fin n) := permOfPosition n l hl
  let r₀ : Fin n := ⟨0, by omega⟩
  let r₁ : Fin n := ⟨1, by omega⟩
  let r₂ : Fin n := ⟨2, by omega⟩
  have hL0 : σ.lehmerCode r₀ = b := by rw [lehmerCode_permOfPosition]; rfl
  have hL1 : σ.lehmerCode r₁ = 0 := by rw [lehmerCode_permOfPosition]; rfl
  have hL2 : σ.lehmerCode r₂ = a := by rw [lehmerCode_permOfPosition]; rfl
  have hL_ge : ∀ r : Fin n, 3 ≤ r.val → σ.lehmerCode r = 0 := fun r hr ↦ by
    rw [lehmerCode_permOfPosition, getD_three]
    split_ifs <;> omega
  have hσ0 : (σ r₀).val = b := by rw [val_apply_zero σ hn, hL0]
  have hσ1 : (σ r₁).val = 0 := by
    rw [val_apply_one σ hn, hL0, hL1]
    split_ifs; omega
  have hσ2 : (σ r₂).val = a + 2 := by
    rw [val_apply_two σ hn
      (Or.inl ⟨by rw [hL0, hL1]; omega, by rw [hL0, hL2]; exact hba⟩), hL2]
  have hp0 : 0 < (σ r₀).val := by omega
  have hp2 : 0 < (σ r₂).val := by omega
  let i₀ : Fin (n - 1) := ⟨(σ r₀).val - 1, by omega⟩
  let i₂ : Fin (n - 1) := ⟨(σ r₂).val - 1, by omega⟩
  have hd0 : (permCoxeterSystem n).IsLeftDescent σ i₀ :=
    (isLeftDescent_sub_one_iff σ hp0).mpr fun q hq ↦ absurd hq (Nat.not_lt_zero q.val)
  have hd2 : (permCoxeterSystem n).IsLeftDescent σ i₂ :=
    (isLeftDescent_sub_one_iff σ hp2).mpr fun q hq ↦ by
      change q.val < 2 at hq
      rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
      · rw [show q = r₀ from Fin.ext hq0, hσ0, hσ2]; omega
      · rw [show q = r₁ from Fin.ext hq1, hσ1, hσ2]; omega
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have h0 : σ.lehmerCode r₀ = 0 := by rw [h1, Equiv.Perm.lehmerCode_one]
    omega
  have hfilt :
      Finset.univ.filter (fun i : Fin (n - 1) ↦ (permCoxeterSystem n).IsLeftDescent σ i) =
        {i₀, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases inv_strandSucc_of_isLeftDescent_three hn hL_ge h with h0 | h1 | h2
      · exact Or.inl (eq_sub_one_of_inv_strandSucc_eq σ i h0 hp0)
      · have hpos := lehmerCode_pos_of_isLeftDescent h
        rw [h1, hL1] at hpos
        omega
      · exact Or.inr (eq_sub_one_of_inv_strandSucc_eq σ i h2 hp2)
    · rintro (rfl | rfl)
      · exact hd0
      · exact hd2
  have hne02 : i₀ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
  rw [solitaireCount_eq_cardReducedWords_permOfPosition hl (by simp [l]; omega),
    cardReducedWords_eq_sum_isLeftDescent hσ_ne, hfilt,
    Finset.sum_insert (by simp [hne02]),
    Finset.sum_singleton,
    cardReducedWords_simple_mul_three_zero hn hl hd0 (inv_strandSucc_sub_one_eq σ hp0),
    cardReducedWords_simple_mul_three_two hn hl hd2 (inv_strandSucc_sub_one_eq σ hp2)]

/-! ### Part 3: Proof of the Three-Pile Fact (`main.tex`, Lines 212--215) -/

/-- For all `a b c : ℕ` with `c ≤ b ≤ a`, the number of ways `S([b, c, a])` to play Stanley
Solitaire starting from `[b, c, a]` equals `threePileFormulaRat a b c`. -/
theorem solitaireCount_three_pile_eq_threePileFormulaRat {a b c : ℕ}
    (hcb : c ≤ b) (hba : b ≤ a) :
    (solitaireCount [b, c, a] : ℚ) = threePileFormulaRat a b c := by
  generalize hm : a + b + c = m
  induction m using Nat.strong_induction_on generalizing a b c with
  | ind m ih =>
    rcases eq_or_lt_of_le hcb with rfl | hcb_lt
    · exact solitaireCount_wall_b_eq_c hba
    · rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · have hrec := congrArg (Nat.cast : ℕ → ℚ) (solitaireCount_three_pile_c_zero_rec hcb_lt hba)
        push_cast at hrec
        rw [hrec, threePileFormulaRat_rec_c_zero hcb_lt hba]
        have h1 : (solitaireCount [b - 1, 0, a] : ℚ) = threePileFormulaRat a (b - 1) 0 :=
          ih (a + (b - 1) + 0) (by omega) (Nat.zero_le _) (by omega) rfl
        have h2 : (solitaireCount [b, 0, a - 1] : ℚ) = threePileFormulaRat (a - 1) b 0 := by
          rcases eq_or_lt_of_le hba with rfl | hba_lt
          · exact solitaireCount_wall_a_eq_b_sub_one hcb_lt
          · exact ih ((a - 1) + b + 0) (by omega) (Nat.zero_le _) (by omega) rfl
        rw [h1, h2]
      · have hrec := congrArg (Nat.cast : ℕ → ℚ) (solitaireCount_three_pile_rec hc_pos hcb_lt hba)
        push_cast at hrec
        rw [hrec, threePileFormulaRat_rec_three hc_pos hcb_lt hba]
        have h1 : (solitaireCount [b - 1, c, a] : ℚ) = threePileFormulaRat a (b - 1) c :=
          ih (a + (b - 1) + c) (by omega) (by omega) (by omega) rfl
        have h2 : (solitaireCount [b, c - 1, a] : ℚ) = threePileFormulaRat a b (c - 1) :=
          ih (a + b + (c - 1)) (by omega) (by omega) hba rfl
        have h3 : (solitaireCount [b, c, a - 1] : ℚ) = threePileFormulaRat (a - 1) b c := by
          rcases eq_or_lt_of_le hba with rfl | hba_lt
          · exact solitaireCount_wall_a_eq_b_sub_one hcb_lt
          · exact ih ((a - 1) + b + c) (by omega) (le_of_lt hcb_lt) (by omega) rfl
        rw [h1, h2, h3]

/-- **Three-Pile Fact (`ℚ` form)** (`main.tex`, lines 212--215): for all `a ≥ b ≥ c > 0`, the
number of ways `S([b, c, a])` to play Stanley Solitaire starting from `[b, c, a]` is given by
`threePileFormulaRat a b c`. -/
theorem three_pile_fact_rat {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    (solitaireCount [b, c, a] : ℚ) = threePileFormulaRat a b c := by
  rcases eq_or_lt_of_le hcb with rfl | hcb_lt
  · exact solitaireCount_wall_b_eq_c hba
  · have hrec := congrArg (Nat.cast : ℕ → ℚ) (solitaireCount_three_pile_rec hc hcb_lt hba)
    push_cast at hrec
    rw [hrec, threePileFormulaRat_rec_three hc hcb_lt hba,
      solitaireCount_three_pile_eq_threePileFormulaRat (by omega) (by omega),
      solitaireCount_three_pile_eq_threePileFormulaRat (by omega) hba]
    rcases eq_or_lt_of_le hba with rfl | hba_lt
    · rw [solitaireCount_wall_a_eq_b_sub_one hcb_lt]
    · rw [solitaireCount_three_pile_eq_threePileFormulaRat (le_of_lt hcb_lt) (by omega)]

/-- **Three-Pile Fact (cleared-denominator `ℤ` form)** (`main.tex`, lines 212--215): for all
`a ≥ b ≥ c > 0`,
`S([b, c, a]) * ((a + 3)! * (b + 1)! * c!) = (a + b + c)! * threePilePoly a b c * (a - b + 2)`. -/
theorem three_pile_fact_mul_factorial {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    (solitaireCount [b, c, a] : ℤ) *
        ((a + 3).factorial * (b + 1).factorial * c.factorial : ℤ) =
      ((a + b + c).factorial : ℤ) * threePilePoly a b c * ((a : ℤ) - (b : ℤ) + 2) := by
  have hrat := three_pile_fact_rat hc hcb hba
  rw [threePileFormulaRat_def] at hrat
  have hfa : ((a + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb : ((b + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq :
      (solitaireCount [b, c, a] : ℚ) *
        (((a + 3).factorial : ℚ) * ((b + 1).factorial : ℚ) * (c.factorial : ℚ)) =
      ((a + b + c).factorial : ℚ) * (threePilePoly a b c : ℚ) * ((a : ℚ) - (b : ℚ) + 2) := by
    rw [hrat]
    field_simp
  exact_mod_cast hq

/-- For all `a b c : ℕ` with `c ≤ b ≤ a`, the polynomial factor `threePilePoly a b c` is strictly
positive (`main.tex`, lines 212--215). -/
theorem threePilePoly_pos {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    0 < threePilePoly a b c := by
  have hdecomp := threePilePoly_mul_decomp (a : ℤ) (b : ℤ) (c : ℤ)
  have ha3 : (0 : ℤ) < (a : ℤ) + 3 := by omega
  have hab1 : (0 : ℤ) < (a : ℤ) - (b : ℤ) + 1 := by omega
  have hac2 : (0 : ℤ) < (a : ℤ) - (c : ℤ) + 2 := by omega
  have hbc1 : (0 : ℤ) < (b : ℤ) - (c : ℤ) + 1 := by omega
  have hb1 : (0 : ℤ) ≤ (b : ℤ) + 1 := by omega
  have hbc0 : (0 : ℤ) ≤ (b : ℤ) - (c : ℤ) := by omega
  have hab3 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) + 3 := by omega
  have hac3 : (0 : ℤ) ≤ (a : ℤ) - (c : ℤ) + 3 := by omega
  have hterm1 :
      (0 : ℤ) <
        ((a : ℤ) + 3) * ((a : ℤ) - (b : ℤ) + 1) * ((a : ℤ) - (c : ℤ) + 2) *
          ((b : ℤ) - (c : ℤ) + 1) := by
    positivity
  have hterm2 :
      (0 : ℤ) ≤
        ((b : ℤ) + 1) * ((b : ℤ) - (c : ℤ)) * ((a : ℤ) - (b : ℤ) + 3) *
          ((a : ℤ) - (c : ℤ) + 3) := by
    positivity
  have hprod : (0 : ℤ) < threePilePoly (a : ℤ) (b : ℤ) (c : ℤ) * ((a : ℤ) - (b : ℤ) + 2) := by
    linarith [hdecomp, hterm1, hterm2]
  exact pos_of_mul_pos_left hprod (by omega : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) + 2)

private theorem solitaireCount_three_pile_mul_factorial_nat {a b c : ℕ}
    (hcb : c ≤ b) (hba : b ≤ a) :
    solitaireCount [b, c, a] * ((a + 3).factorial * (b + 1).factorial * c.factorial) =
      (a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) := by
  have hrat := solitaireCount_three_pile_eq_threePileFormulaRat hcb hba
  rw [threePileFormulaRat_def] at hrat
  have hfa : ((a + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb : ((b + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpoly : ((threePilePoly a b c).toNat : ℚ) = (threePilePoly a b c : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt (threePilePoly_pos hcb hba))
  have hab : ((a - b : ℕ) : ℚ) + 2 = (a : ℚ) - (b : ℚ) + 2 := by
    rw [Nat.cast_sub hba]
  have hq :
      ((solitaireCount [b, c, a] * ((a + 3).factorial * (b + 1).factorial * c.factorial) : ℕ) :
          ℚ) =
        (((a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) : ℕ) : ℚ) := by
    push_cast
    rw [hpoly, hab, hrat]
    field_simp
  exact Nat.cast_injective hq

/-- For all `a b c : ℕ` with `c ≤ b ≤ a`, the denominator `(a + 3)! * (b + 1)! * c!` divides the
numerator `(a + b + c)! * (threePilePoly a b c).toNat * (a - b + 2)`, so natural-number division in
the three-pile formula is exact (`main.tex`, lines 212--215). -/
theorem threePileFormula_dvd {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    (a + 3).factorial * (b + 1).factorial * c.factorial ∣
      (a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) :=
  ⟨solitaireCount [b, c, a], by
    rw [mul_comm _ (solitaireCount [b, c, a])]
    exact (solitaireCount_three_pile_mul_factorial_nat hcb hba).symm⟩

/-- **Three-Pile Fact (`ℕ` form)** (`main.tex`, lines 212--215): for all `a ≥ b ≥ c > 0`, the
number of ways `S([b, c, a])` to play Stanley Solitaire starting from `[b, c, a]` equals
`((a + b + c)! * (threePilePoly a b c).toNat * (a - b + 2)) / ((a + 3)! * (b + 1)! * c!)`. -/
theorem three_pile_fact {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    solitaireCount [b, c, a] =
      ((a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2)) /
        ((a + 3).factorial * (b + 1).factorial * c.factorial) := by
  have hmul :
      solitaireCount [b, c, a] * ((a + 3).factorial * (b + 1).factorial * c.factorial) =
        (a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) := by
    have hz := three_pile_fact_mul_factorial hc hcb hba
    have hpoly : ((threePilePoly a b c).toNat : ℤ) = threePilePoly a b c :=
      Int.toNat_of_nonneg (le_of_lt (threePilePoly_pos hcb hba))
    have hab : ((a - b : ℕ) : ℤ) + 2 = (a : ℤ) - (b : ℤ) + 2 := by
      rw [Nat.cast_sub hba]
    have hz' :
        ((solitaireCount [b, c, a] * ((a + 3).factorial * (b + 1).factorial * c.factorial) : ℕ) :
            ℤ) =
          (((a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) : ℕ) : ℤ) := by
      push_cast
      rw [hpoly, hab, hz]
    exact Int.ofNat.inj hz'
  have hden_pos : 0 < (a + 3).factorial * (b + 1).factorial * c.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  rw [← hmul, Nat.mul_div_cancel _ hden_pos]

/-- Joint-hypothesis non-vacuity witness for the **Three-Pile Fact** (`main.tex`, lines 212--215)
on `a = 3`, `b = 2`, `c = 1`. -/
theorem three_pile_fact_nonvacuous :
    let a : ℕ := 3
    let b : ℕ := 2
    let c : ℕ := 1
    0 < c ∧ c ≤ b ∧ b ≤ a ∧
      0 < threePilePoly a b c ∧
      (a + 3).factorial * (b + 1).factorial * c.factorial ∣
        (a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2) ∧
      solitaireCount [b, c, a] =
        ((a + b + c).factorial * (threePilePoly a b c).toNat * (a - b + 2)) /
          ((a + 3).factorial * (b + 1).factorial * c.factorial) ∧
      solitaireCount [b, c, a] = 26 := by
  dsimp only
  refine ⟨by decide, by decide, by decide,
    threePilePoly_pos (by decide) (by decide),
    threePileFormula_dvd (by decide) (by decide),
    three_pile_fact (by decide) (by decide) (by decide),
    by decide⟩

end Papers.arxiv_2406_15980

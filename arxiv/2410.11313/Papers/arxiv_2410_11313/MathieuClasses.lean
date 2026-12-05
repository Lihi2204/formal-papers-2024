module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "Non-vanishing elements and
   complex group algebras", arXiv:2410.11313 (v1), https://arxiv.org/abs/2410.11313. Original
   paper copyright (c) 2024 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.VanishingElement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Eleven

import TauCeti.Algebra.Group.Conj

/-!
# Conjugacy Classes and 5-Elements of the Sporadic Mathieu Group $M_{11}$

This module classifies all $10$ conjugacy classes of the sporadic Mathieu group
$M_{11}$ (`TauCeti.Sporadic.M11`) directly from its permutation action on `Fin 11`, using its
$4$-point stabilizer triviality (`TauCeti.Sporadic.M11.stabilizerChain_four_eq_bot`), evenness,
and centralizer upper bounds. It supplies the class sizes, centralizer orders, power-map formulas
for the classes of order $8$ and $11$, and the rationality and centralizer order $5$ of every
element of order $5$ in $M_{11}$, used for Example 3.1 of Mahdi Ebrahimi, *Non-vanishing elements
and complex group algebras* (`arXiv:2410.11313v1`).

## Main declarations

* `Papers.arxiv_2410_11313.m11_sign_eq_one`,
  `Papers.arxiv_2410_11313.m11_eq_one_of_fix_four`,
  `Papers.arxiv_2410_11313.m11_eq_of_agree_on_four`: evenness and $4$-point determinism of
  elements of `TauCeti.Sporadic.M11`.
* `Papers.arxiv_2410_11313.m11Rep`, `Papers.arxiv_2410_11313.m11CentralizerCard`,
  `Papers.arxiv_2410_11313.m11ClassCard`, `Papers.arxiv_2410_11313.m11Rep_orderOf`:
  the $10$ conjugacy class representatives (`1A`, `2A`, `3A`, `4A`, `5A`, `6A`, `8A`, `8B`,
  `11A`, `11B`), their orders, centralizer sizes, and class sizes.
* `Papers.arxiv_2410_11313.m11_card_centralizer_rep`,
  `Papers.arxiv_2410_11313.m11_card_class_rep`,
  `Papers.arxiv_2410_11313.m11ClassEquiv`,
  `Papers.arxiv_2410_11313.card_conjClasses_m11`,
  `Papers.arxiv_2410_11313.sum_m11_eq_sum_classes`: complete classification of the $10$
  conjugacy classes of $M_{11}$ and class-function summation formula.
* `Papers.arxiv_2410_11313.m11Elem5`,
  `Papers.arxiv_2410_11313.isConj_m11Elem5_of_orderOf_eq_five`,
  `Papers.arxiv_2410_11313.isRationalElement_of_orderOf_eq_five`,
  `Papers.arxiv_2410_11313.card_centralizer_of_orderOf_eq_five`: uniqueness of the conjugacy
  class `5A`, rationality, and centralizer order $5$ for all elements of order $5$ in $M_{11}$.
* `Papers.arxiv_2410_11313.m11ClassEquiv_symm_pow_rep6`,
  `Papers.arxiv_2410_11313.m11ClassEquiv_symm_pow_rep8`: power-map formulas on the classes
  `8A` and `11A`.

## Source correspondence

* `main.tex` (`arXiv:2410.11313v1`), Example 3.1 (lines 108--112):
  structural input on `M11` conjugacy classes, element orders, centralizer sizes, and rationality
  of elements of order $5$.
-/

public section

namespace Papers.arxiv_2410_11313

open TauCeti.Sporadic

private abbrev P11 := Equiv.Perm (Fin 11)

private def mkP (f g : Fin 11 → Fin 11)
    (hl : ∀ x, g (f x) = x := by decide +kernel)
    (hr : ∀ x, f (g x) = x := by decide +kernel) : P11 :=
  ⟨f, g, hl, hr⟩

private def aM : M11 := ⟨M11.a, M11.a_mem⟩
private def bM : M11 := ⟨M11.b, M11.b_mem⟩

private def aTable : P11 :=
  mkP ![0, 9, 2, 10, 6, 5, 4, 8, 7, 1, 3] ![0, 9, 2, 10, 6, 5, 4, 8, 7, 1, 3]

private def bTable : P11 :=
  mkP ![3, 4, 7, 2, 5, 8, 6, 0, 1, 9, 10] ![7, 8, 3, 0, 1, 4, 6, 2, 5, 9, 10]

private lemma aTable_eq : aTable = M11.a := by rw [M11.a_def]; decide +kernel
private lemma bTable_eq : bTable = M11.b := by rw [M11.b_def]; decide +kernel

private inductive Gen | a | b | bi

private def evalM : List Gen → M11
  | [] => 1
  | .a :: l => aM * evalM l
  | .b :: l => bM * evalM l
  | .bi :: l => bM⁻¹ * evalM l

private def evalT : List Gen → P11
  | [] => 1
  | .a :: l => aTable * evalT l
  | .b :: l => bTable * evalT l
  | .bi :: l => bTable⁻¹ * evalT l

private lemma evalM_val (l : List Gen) : (evalM l).1 = evalT l := by
  induction l with
  | nil => rfl
  | cons g l ih => cases g <;> simp [evalM, evalT, aM, bM, aTable_eq, bTable_eq, ih]

private def swapProd : List (Fin 11 × Fin 11) → P11
  | [] => 1
  | (i, j) :: l => Equiv.swap i j * swapProd l

private lemma sign_swapProd (l : List (Fin 11 × Fin 11))
    (hl : l.all (fun q ↦ decide (q.1 ≠ q.2)) = true) :
    Equiv.Perm.sign (swapProd l) = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => simp [swapProd]
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [swapProd, map_mul, List.length_cons, pow_succ', Equiv.Perm.sign_swap hl.1, ih hl.2]

private lemma sign_of_swaps (p : P11) (l : List (Fin 11 × Fin 11))
    (hp : p = swapProd l) (hl : l.all (fun q ↦ decide (q.1 ≠ q.2)) = true) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ l.length := hp ▸ sign_swapProd l hl

/-- Every element of `TauCeti.Sporadic.M11` is an even permutation of `Fin 11`. -/
theorem m11_sign_eq_one (g : M11) : Equiv.Perm.sign g.1 = 1 := by
  have hg : g.1 ∈ Subgroup.closure ({M11.a, M11.b} : Set P11) := by
    rw [← M11.M11_def]; exact g.2
  refine Subgroup.closure_induction (p := fun x _ ↦ Equiv.Perm.sign x = 1) ?_ ?_ ?_ ?_ hg
  · rintro x (rfl | rfl)
    · rw [← aTable_eq, sign_of_swaps aTable [(1, 9), (3, 10), (4, 6), (7, 8)]
        (by decide +kernel) rfl]
      decide
    · rw [← bTable_eq, sign_of_swaps bTable [(0, 3), (3, 2), (2, 7), (1, 4), (4, 5), (5, 8)]
        (by decide +kernel) rfl]
      decide
  · exact map_one _
  · intro x y _ _ hx hy; rw [map_mul, hx, hy, one_mul]
  · intro x _ hx; rw [map_inv, hx, inv_one]

/-- An element of `M11` fixing `0, 1, 2, 3` is the identity. -/
theorem m11_eq_one_of_fix_four {x : M11} (h0 : x.1 0 = 0) (h1 : x.1 1 = 1)
    (h2 : x.1 2 = 2) (h3 : x.1 3 = 3) : x = 1 := by
  have hmem : x.1 ∈ M11.stabilizerChain (Fin.ofNat 11) 4 := by
    rw [Subgroup.mem_stabilizerChain_iff]
    refine ⟨x.2, fun j hj ↦ ?_⟩
    interval_cases j <;> assumption
  rw [M11.stabilizerChain_four_eq_bot, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- Two elements of `M11` agreeing on the image of `0, 1, 2, 3` under any `w : M11` are equal. -/
theorem m11_eq_of_agree_on_four (w : M11) {x y : M11}
    (h : ∀ i : Fin 4, x.1 (w.1 (Fin.ofNat 11 i)) = y.1 (w.1 (Fin.ofNat 11 i))) : x = y := by
  have hfix : ∀ i : Fin 4, (w⁻¹ * (x⁻¹ * y) * w).1 (Fin.ofNat 11 i) = Fin.ofNat 11 i := by
    intro i
    change w.1⁻¹ (x.1⁻¹ (y.1 (w.1 (Fin.ofNat 11 i)))) = Fin.ofNat 11 i
    rw [← h i]
    simp
  have hone : w⁻¹ * (x⁻¹ * y) * w = 1 :=
    m11_eq_one_of_fix_four (hfix 0) (hfix 1) (hfix 2) (hfix 3)
  have hxy : x⁻¹ * y = 1 := by
    simpa [mul_assoc] using congrArg (fun z ↦ w * z * w⁻¹) hone
  exact inv_mul_eq_one.mp hxy

/-! ### The 10 conjugacy class representatives -/

private def repWord : Fin 10 → List Gen
  | 0 => []
  | 1 => [.a]
  | 2 => [.bi, .a, .b, .b, .a, .bi]
  | 3 => [.b]
  | 4 => [.bi, .a, .b, .a, .bi, .a, .bi]
  | 5 => [.bi, .a, .bi]
  | 6 => [.bi, .a, .bi, .a, .bi, .a, .b, .a]
  | 7 => [.a, .bi, .a, .b, .a, .b, .a, .b]
  | 8 => [.a, .b]
  | 9 => [.bi, .a]

/-- Canonical representatives for the 10 conjugacy classes of `M11` (`1A`, `2A`, `3A`, `4A`,
`5A`, `6A`, `8A`, `8B`, `11A`, `11B`). -/
def m11Rep (i : Fin 10) : M11 :=
  match i with
  | 0 => 1
  | 1 => aM
  | 2 => evalM (repWord 2)
  | 3 => bM
  | 4 => evalM (repWord 4)
  | 5 => evalM (repWord 5)
  | 6 => evalM (repWord 6)
  | 7 => (evalM (repWord 6))⁻¹
  | 8 => aM * bM
  | 9 => (aM * bM)⁻¹

/-- Centralizer orders for the 10 conjugacy classes of `M11`. -/
def m11CentralizerCard : Fin 10 → ℕ := ![7920, 48, 18, 8, 5, 6, 8, 8, 11, 11]

/-- Conjugacy class sizes for the 10 conjugacy classes of `M11`. -/
def m11ClassCard : Fin 10 → ℕ := ![1, 165, 440, 990, 1584, 1320, 990, 990, 720, 720]

/-- Defining formula for `m11CentralizerCard`. -/
@[simp] theorem m11CentralizerCard_def :
    m11CentralizerCard = ![7920, 48, 18, 8, 5, 6, 8, 8, 11, 11] := by rfl

/-- Defining formula for `m11ClassCard`. -/
@[simp] theorem m11ClassCard_def :
    m11ClassCard = ![1, 165, 440, 990, 1584, 1320, 990, 990, 720, 720] := by rfl

/-- The `0`-th representative is the identity element. -/
@[simp] theorem m11Rep_zero : m11Rep 0 = 1 := by rfl

/-- The `7`-th representative (`8B`) is the inverse of the `6`-th representative (`8A`). -/
theorem m11Rep_seven : m11Rep 7 = (m11Rep 6)⁻¹ := by rfl

/-- The `9`-th representative (`11B`) is the inverse of the `8`-th representative (`11A`). -/
theorem m11Rep_nine : m11Rep 9 = (m11Rep 8)⁻¹ := by rfl

private def repTable : Fin 10 → P11
  | 0 => 1
  | 1 => aTable
  | 2 => mkP ![6, 10, 0, 3, 8, 1, 2, 7, 9, 4, 5] ![2, 5, 6, 3, 9, 10, 0, 7, 4, 8, 1]
  | 3 => bTable
  | 4 => mkP ![2, 5, 3, 9, 6, 4, 8, 0, 1, 7, 10] ![7, 8, 0, 2, 5, 1, 4, 9, 6, 3, 10]
  | 5 => mkP ![5, 2, 10, 7, 9, 6, 1, 3, 4, 8, 0] ![10, 6, 1, 7, 8, 0, 5, 3, 9, 4, 2]
  | 6 => mkP ![7, 3, 6, 5, 8, 10, 1, 2, 4, 9, 0] ![10, 6, 7, 1, 8, 3, 2, 0, 4, 9, 5]
  | 7 => mkP ![10, 6, 7, 1, 8, 3, 2, 0, 4, 9, 5] ![7, 3, 6, 5, 8, 10, 1, 2, 4, 9, 0]
  | 8 => mkP ![10, 6, 8, 2, 5, 7, 4, 0, 9, 1, 3] ![7, 9, 3, 10, 6, 4, 1, 5, 2, 8, 0]
  | 9 => mkP ![7, 9, 3, 10, 6, 4, 1, 5, 2, 8, 0] ![10, 6, 8, 2, 5, 7, 4, 0, 9, 1, 3]

private lemma m11Rep_val (i : Fin 10) : (m11Rep i).1 = repTable i := by
  fin_cases i
  · rfl
  · exact aTable_eq.symm
  · change (evalM (repWord 2)).1 = repTable 2; rw [evalM_val]; decide +kernel
  · exact bTable_eq.symm
  · change (evalM (repWord 4)).1 = repTable 4; rw [evalM_val]; decide +kernel
  · change (evalM (repWord 5)).1 = repTable 5; rw [evalM_val]; decide +kernel
  · change (evalM (repWord 6)).1 = repTable 6; rw [evalM_val]; decide +kernel
  · change ((evalM (repWord 6)).1)⁻¹ = repTable 7; rw [evalM_val]; decide +kernel
  · change M11.a * M11.b = repTable 8; rw [← aTable_eq, ← bTable_eq]; decide +kernel
  · change (M11.a * M11.b)⁻¹ = repTable 9; rw [← aTable_eq, ← bTable_eq]; decide +kernel

private lemma orderOf_eq_of_check {p : P11} {n : ℕ} (hn : 0 < n)
    (h1 : p ^ n = 1) (h2 : ∀ k : Fin n, 0 < k.1 → p ^ k.1 ≠ 1) : orderOf p = n := by
  rw [orderOf_eq_iff hn]
  exact ⟨h1, fun m hm hm0 ↦ h2 ⟨m, hm⟩ hm0⟩

/-- Orders of the 10 conjugacy class representatives of `M11`. -/
theorem m11Rep_orderOf (i : Fin 10) :
    orderOf (m11Rep i) = ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] i := by
  have hcoe : orderOf (m11Rep i) = orderOf (m11Rep i).1 :=
    (orderOf_injective M11.subtype Subtype.val_injective (m11Rep i)).symm
  rw [hcoe, m11Rep_val]
  fin_cases i <;>
    exact orderOf_eq_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-! ### Commutation helpers and non-conjugacy of `8A`/`8B` and `11A`/`11B` -/

private lemma isConj_orderOf_eq {x y : M11} (h : IsConj x y) : orderOf x = orderOf y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq x).symm

private lemma commute_of_conj_inv {g h c : P11}
    (hc : c * g * c⁻¹ = g⁻¹) (hh : h * g * h⁻¹ = g⁻¹) : Commute (h⁻¹ * c) g := by
  have hc' : c * g = g⁻¹ * c := mul_inv_eq_iff_eq_mul.mp hc
  have hh' : h⁻¹ * g⁻¹ = g * h⁻¹ := by
    have h1 : h * g = g⁻¹ * h := mul_inv_eq_iff_eq_mul.mp hh
    simpa [mul_assoc] using (congrArg (fun x ↦ h⁻¹ * x * h⁻¹) h1).symm
  change h⁻¹ * c * g = g * (h⁻¹ * c)
  rw [mul_assoc, hc', ← mul_assoc, hh', mul_assoc]

private lemma commute_pow_apply {h g : P11} (hc : Commute h g) (k : ℕ) (x : Fin 11) :
    h ((g ^ k) x) = (g ^ k) (h x) := by
  simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp (hc.pow_right k) x

private lemma commute_pres_fix {h g : P11} (hc : Commute h g) {x : Fin 11} (hx : g x = x) :
    g (h x) = h x := by
  have e := commute_pow_apply hc 1 x; simpa [hx] using e.symm

private lemma commute_pres_moved {h g : P11} (hc : Commute h g) (k : ℕ) {x : Fin 11}
    (hx : (g ^ k) x ≠ x) : (g ^ k) (h x) ≠ h x := fun heq ↦
  hx (h.injective ((commute_pow_apply hc k x).trans heq))

private def t11Table : P11 :=
  mkP ![0, 9, 4, 5, 2, 3, 8, 10, 6, 1, 7] ![0, 9, 4, 5, 2, 3, 8, 10, 6, 1, 7]

private lemma not_isConj_rep8_rep9 : ¬ IsConj (m11Rep 8) (m11Rep 9) := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have hval : c.1 * repTable 8 * c.1⁻¹ = (repTable 8)⁻¹ := by
    have h1 := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, m11Rep_val] at h1
    have h9 : repTable 9 = (repTable 8)⁻¹ := by decide +kernel
    rwa [h9] at h1
  have ht : t11Table * repTable 8 * t11Table⁻¹ = (repTable 8)⁻¹ := by decide +kernel
  set p : P11 := t11Table⁻¹ * c.1
  have hcomm : Commute p (repTable 8) := commute_of_conj_inv hval ht
  have hcyc : ∀ x : Fin 11, ∃ j : Fin 11, (repTable 8 ^ j.1) 0 = x := by decide +kernel
  obtain ⟨k, hk⟩ := hcyc (p 0)
  have hp : p = repTable 8 ^ k.1 := Equiv.Perm.ext fun x ↦ by
    obtain ⟨j, rfl⟩ := hcyc x
    rw [commute_pow_apply hcomm j.1 0, ← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← pow_add, ← pow_add, add_comm]
  have hsign1 : Equiv.Perm.sign p = 1 := by
    rw [hp, map_pow, ← m11Rep_val 8, m11_sign_eq_one, one_pow]
  have hst11 : Equiv.Perm.sign t11Table = -1 := by
    rw [sign_of_swaps t11Table [(1, 9), (2, 4), (3, 5), (6, 8), (7, 10)]
      (by decide +kernel) rfl]
    decide
  have hsign2 : Equiv.Perm.sign p = -1 := by
    simp only [p, map_mul, map_inv, hst11, m11_sign_eq_one, inv_neg, inv_one, mul_one]
  exact absurd (hsign1.symm.trans hsign2) (by decide)

private def h0Table : P11 :=
  mkP ![7, 3, 10, 1, 4, 6, 5, 0, 8, 9, 2] ![7, 3, 10, 1, 4, 6, 5, 0, 8, 9, 2]

private def mWord : List Gen :=
  [.a, .bi, .a, .b, .a, .b, .b, .a, .b, .a, .bi, .a, .b, .b, .a, .bi]

private def mTable : P11 :=
  mkP ![7, 3, 10, 1, 5, 2, 9, 4, 6, 8, 0] ![10, 3, 5, 1, 7, 4, 8, 0, 9, 6, 2]

private lemma evalT_mWord : evalT mWord = mTable := by decide +kernel

private lemma not_isConj_rep6_rep7 : ¬ IsConj (m11Rep 6) (m11Rep 7) := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have hval : c.1 * repTable 6 * c.1⁻¹ = (repTable 6)⁻¹ := by
    have h1 := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, m11Rep_val] at h1
    have h7 : repTable 7 = (repTable 6)⁻¹ := by decide +kernel
    rwa [h7] at h1
  have hh0 : h0Table * repTable 6 * h0Table⁻¹ = (repTable 6)⁻¹ := by decide +kernel
  set p : P11 := h0Table⁻¹ * c.1
  have hcomm : Commute p (repTable 6) := commute_of_conj_inv hval hh0
  have hsh0 : Equiv.Perm.sign h0Table = 1 := by
    rw [sign_of_swaps h0Table [(0, 7), (1, 3), (2, 10), (5, 6)] (by decide +kernel) rfl]
    decide
  have hsignp : Equiv.Perm.sign p = 1 := by
    simp only [p, map_mul, map_inv, hsh0, m11_sign_eq_one, inv_one, mul_one]
  have ho8 : ∀ x : Fin 11, (repTable 6 ^ 2) x ≠ x ↔ ∃ j : Fin 8, (repTable 6 ^ j.1) 0 = x := by
    decide +kernel
  have hfix9 : ∀ x : Fin 11, repTable 6 x = x ↔ x = 9 := by decide +kernel
  have hcase : ∀ x : Fin 11, (repTable 6 ^ 2) x ≠ x ∨ x = 9 ∨ x = 4 ∨ x = 8 := by decide +kernel
  obtain ⟨k, hk⟩ := (ho8 (p 0)).mp (commute_pres_moved hcomm 2 (by decide +kernel))
  set q : P11 := (repTable 6 ^ k.1)⁻¹ * p
  have hq_o8 : ∀ x : Fin 11, (repTable 6 ^ 2) x ≠ x → q x = x := by
    intro x hx
    obtain ⟨j, rfl⟩ := (ho8 x).mp hx
    have h1 : (repTable 6 ^ k.1)⁻¹ ((repTable 6 ^ j.1) ((repTable 6 ^ k.1) 0)) =
        ((repTable 6 ^ k.1)⁻¹ * (repTable 6 ^ j.1 * repTable 6 ^ k.1)) 0 := rfl
    change ((repTable 6 ^ k.1)⁻¹ * p) ((repTable 6 ^ j.1) 0) = (repTable 6 ^ j.1) 0
    rw [Equiv.Perm.mul_apply, commute_pow_apply hcomm j.1 0, ← hk, h1, ← pow_add,
      add_comm j.1 k.1, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
  have hq_comm : Commute q (repTable 6) :=
    ((Commute.refl (repTable 6)).pow_left k.1).inv_left.mul_left hcomm
  have hq9 : q 9 = 9 := (hfix9 _).mp (commute_pres_fix hq_comm ((hfix9 9).mpr rfl))
  have hq4_mem : q 4 = 4 ∨ q 4 = 8 := by
    rcases hcase (q 4) with h1 | h2 | h3 | h4
    · exfalso
      have h4ne : (4 : Fin 11) ≠ q 4 := fun heq ↦ by rw [← heq] at h1; exact h1 (by decide +kernel)
      exact h4ne (q.injective (hq_o8 (q 4) h1).symm)
    · exfalso; exact (by decide : (4 : Fin 11) ≠ 9) (q.injective (h2.trans hq9.symm))
    · exact Or.inl h3
    · exact Or.inr h4
  have h48 : repTable 6 4 = 8 := by decide +kernel
  have hq_eq_one : q = 1 := by
    rcases hq4_mem with hq4 | hq4
    · have hq8 : q 8 = 8 := by
        have e := commute_pow_apply hq_comm 1 4
        simp only [pow_one, h48, hq4] at e; exact e.trans h48
      exact Equiv.Perm.ext fun x ↦ by
        rcases hcase x with h1 | rfl | rfl | rfl
        · exact hq_o8 x h1
        · exact hq9
        · exact hq4
        · exact hq8
    · exfalso
      have hq8 : q 8 = 4 := by
        have h84 : repTable 6 8 = 4 := by decide +kernel
        have e := commute_pow_apply hq_comm 1 4
        simp only [pow_one, h48, hq4] at e; exact e.trans h84
      have hq_swap : q = Equiv.swap (4 : Fin 11) 8 := Equiv.Perm.ext fun x ↦ by
        rcases hcase x with h1 | rfl | rfl | rfl
        · rw [hq_o8 x h1]
          have hne4 : x ≠ 4 := fun heq ↦ by subst heq; exact h1 (by decide +kernel)
          have hne8 : x ≠ 8 := fun heq ↦ by subst heq; exact h1 (by decide +kernel)
          exact (Equiv.swap_apply_of_ne_of_ne hne4 hne8).symm
        · rw [hq9]; decide
        · rw [hq4]; decide
        · rw [hq8]; decide
      have hs1 : Equiv.Perm.sign q = 1 := by
        simp only [q, map_mul, map_inv, map_pow, ← m11Rep_val 6, m11_sign_eq_one, hsignp,
          one_pow, inv_one, mul_one]
      have hs2 : Equiv.Perm.sign q = -1 := by
        rw [hq_swap, Equiv.Perm.sign_swap (by decide : (4 : Fin 11) ≠ 8)]
      exact absurd (hs1.symm.trans hs2) (by decide)
  have hp_eq : p = repTable 6 ^ k.1 := (inv_mul_eq_one.mp hq_eq_one).symm
  have hh0_mem : h0Table ∈ M11 := by
    have hmul : h0Table = (c * (m11Rep 6 ^ k.1)⁻¹).1 := by
      have h1 : h0Table = c.1 * p⁻¹ := by simp [p]
      rw [h1, hp_eq, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, m11Rep_val]
    rw [hmul]; exact (c * (m11Rep 6 ^ k.1)⁻¹).2
  set h0M : M11 := ⟨h0Table, hh0_mem⟩
  set mM : M11 := evalM mWord
  have hmM_val : mM.1 = mTable := by rw [evalM_val, evalT_mWord]
  have hagree : ∀ i : Fin 4, h0M.1 (Fin.ofNat 11 i) = mM.1 (Fin.ofNat 11 i) := fun i ↦ by
    change h0Table (Fin.ofNat 11 i) = mM.1 (Fin.ofNat 11 i)
    rw [hmM_val]; fin_cases i <;> decide +kernel
  have heq : h0M = mM := m11_eq_of_agree_on_four 1 (fun i ↦ by simpa using hagree i)
  have h4 := congrArg (fun g : M11 ↦ g.1 4) heq
  change h0Table 4 = mM.1 4 at h4
  rw [hmM_val] at h4
  exact absurd h4 (by decide +kernel)

private lemma rep_eq_of_order_eq {i j : Fin 10}
    (h : ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] i = ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] j) :
    i = j ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨ (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) := by
  revert i j; decide

private lemma m11Rep_mk_injective :
    Function.Injective (fun i : Fin 10 ↦ ConjClasses.mk (m11Rep i)) := by
  intro i j hij
  have hconj : IsConj (m11Rep i) (m11Rep j) := ConjClasses.mk_eq_mk_iff_isConj.mp hij
  have hord := isConj_orderOf_eq hconj
  rw [m11Rep_orderOf i, m11Rep_orderOf j] at hord
  rcases rep_eq_of_order_eq hord with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hconj not_isConj_rep6_rep7
  · exact absurd hconj.symm not_isConj_rep6_rep7
  · exact absurd hconj not_isConj_rep8_rep9
  · exact absurd hconj.symm not_isConj_rep8_rep9

/-! ### Centralizer upper bounds -/

private def detWord : Fin 10 → List Gen
  | 0 => []
  | 1 => [.b, .a, .bi, .a, .b, .a, .b, .b, .a, .b, .a, .bi, .a, .bi, .a, .bi, .a, .bi]
  | 2 => [.a, .bi, .a, .b, .a, .b, .a, .b, .b, .a, .b, .a, .b, .b, .a, .bi]
  | 3 => [.b, .a, .b, .b, .a, .b, .a, .b, .a, .b, .a, .bi, .a, .bi, .a, .bi, .a, .bi, .a, .bi]
  | 4 => [.b, .a, .b, .a, .b, .b, .a, .b, .a, .b, .a, .b, .b, .a, .b, .a, .b, .a]
  | 5 => [.b, .b, .a, .b, .b, .a, .b, .a, .b, .a, .bi, .a, .bi]
  | 6 => [.b, .a, .b, .a, .bi, .a, .b, .a, .bi, .a, .bi, .a, .b, .a, .b, .a, .bi]
  | 7 => [.a, .b, .a, .b, .b, .a, .b, .a, .b, .a, .b, .a, .b, .b, .a, .bi, .a, .bi]
  | 8 => [.a, .bi, .a, .b, .b, .a, .b, .a, .b, .b, .a, .b, .a, .b, .a, .b, .a]
  | 9 => [.bi, .a, .b, .a, .bi, .a, .b, .b, .a, .bi, .a, .b, .b, .a, .b]

private lemma natCard_le_of_inj_finset {α β : Type*} (s : Finset β)
    (f : α → β) (hmem : ∀ a, f a ∈ s) (hinj : Function.Injective f) :
    Nat.card α ≤ s.card := by
  have h1 : Nat.card α ≤ Nat.card s :=
    Nat.card_le_card_of_injective (fun a ↦ ⟨f a, hmem a⟩)
      fun _ _ h ↦ hinj (congrArg Subtype.val h)
  simpa using h1

private lemma centralizer_commute {g : M11} (h : Subgroup.centralizer ({g} : Set M11)) :
    Commute h.1.1 g.1 := by
  have hc : h.1 * g = g * h.1 := Subgroup.mem_centralizer_singleton_iff.mp h.2
  exact congrArg Subtype.val hc

private lemma centralizer_commute_rep {i : Fin 10}
    (h : Subgroup.centralizer ({m11Rep i} : Set M11)) : Commute h.1.1 (repTable i) := by
  rw [← m11Rep_val i]; exact centralizer_commute h

private lemma centralizer_le_of_eval_zero (i : Fin 10) (S : Finset (Fin 11))
    (hmem : ∀ h : Subgroup.centralizer ({m11Rep i} : Set M11), h.1.1 0 ∈ S)
    (hw : ∀ k : Fin 4, evalT (detWord i) (Fin.ofNat 11 k) = (repTable i ^ k.1) 0) :
    Nat.card (Subgroup.centralizer ({m11Rep i} : Set M11)) ≤ S.card := by
  refine natCard_le_of_inj_finset S (fun h ↦ h.1.1 0) hmem fun h₁ h₂ h0 ↦ ?_
  dsimp only at h0
  apply Subtype.ext
  apply m11_eq_of_agree_on_four (evalM (detWord i))
  intro k
  rw [evalM_val, hw k, ← m11Rep_val i, commute_pow_apply (centralizer_commute h₁) k.1 0,
    commute_pow_apply (centralizer_commute h₂) k.1 0, h0]

private def c5ATable : P11 :=
  mkP ![2, 1, 3, 9, 4, 5, 6, 0, 8, 7, 10] ![7, 1, 0, 2, 4, 5, 6, 9, 8, 3, 10]

private def c5BTable : P11 :=
  mkP ![0, 5, 2, 3, 6, 4, 8, 7, 1, 9, 10] ![0, 8, 2, 3, 5, 1, 4, 7, 6, 9, 10]

private def swap5Table : P11 :=
  mkP ![1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 10] ![1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 10]

private lemma centralizer_rep4_eval_zero_mem
    (h : Subgroup.centralizer ({m11Rep 4} : Set M11)) :
    h.1.1 0 ∈ ({0, 2, 3, 9, 7} : Finset (Fin 11)) := by
  have hcomm := centralizer_commute_rep h
  have hfix10 : ∀ x : Fin 11, repTable 4 x = x ↔ x = 10 := by decide +kernel
  have hh10 : h.1.1 10 = 10 := (hfix10 _).mp (commute_pres_fix hcomm ((hfix10 10).mpr rfl))
  by_contra hnotA
  have hpart : ∀ x : Fin 11, x = 10 ∨ x ∈ ({0, 2, 3, 9, 7} : Finset (Fin 11)) ∨
      ∃ k : Fin 5, (repTable 4 ^ k.1) 1 = x := by decide +kernel
  have hh0_ne10 : h.1.1 0 ≠ 10 := fun heq ↦
    (by decide : (0 : Fin 11) ≠ 10) (h.1.1.injective (heq.trans hh10.symm))
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, (repTable 4 ^ k.1) 1 = h.1.1 0 := by
    rcases hpart (h.1.1 0) with h1 | h2 | h3
    · exact absurd h1 hh0_ne10
    · exact absurd h2 hnotA
    · exact h3
  have hh1_ne10 : h.1.1 1 ≠ 10 := fun heq ↦
    (by decide : (1 : Fin 11) ≠ 10) (h.1.1.injective (heq.trans hh10.symm))
  have hh1_A : h.1.1 1 ∈ ({0, 2, 3, 9, 7} : Finset (Fin 11)) := by
    rcases hpart (h.1.1 1) with h1 | h2 | ⟨r, hr⟩
    · exact absurd h1 hh1_ne10
    · exact h2
    · exfalso
      let s : ℕ := (r.1 + 5 - k.1) % 5
      have heq1 : h.1.1 ((repTable 4 ^ s) 0) = h.1.1 1 := by
        rw [commute_pow_apply hcomm s 0, ← hk, ← Equiv.Perm.mul_apply, ← pow_add, ← hr]
        have hpow5 : repTable 4 ^ 5 = 1 := by decide +kernel
        have hmod : (s + k.1) % 5 = r.1 := by omega
        have hpow_mod : ∀ n : ℕ, repTable 4 ^ n = repTable 4 ^ (n % 5) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, hpow5, one_pow, one_mul]
        rw [hpow_mod (s + k.1), hmod]
      have hne : ∀ t : Fin 5, (repTable 4 ^ t.1) 0 ≠ 1 := by decide +kernel
      exact hne ⟨s, Nat.mod_lt _ (by decide)⟩ (h.1.1.injective heq1)
  have hA_orb : ∀ x : Fin 11, x ∈ ({0, 2, 3, 9, 7} : Finset (Fin 11)) ↔
      ∃ m : Fin 5, (repTable 4 ^ m.1) 0 = x := by decide +kernel
  obtain ⟨m, hm⟩ := (hA_orb (h.1.1 1)).mp hh1_A
  have hcandA : ∀ a b j : Fin 5,
      (swap5Table * c5ATable ^ a.1 * c5BTable ^ b.1) ((repTable 4 ^ j.1) 0) =
        (repTable 4 ^ (j.1 + a.1)) 1 := by decide +kernel
  have hcandB : ∀ a b j : Fin 5,
      (swap5Table * c5ATable ^ a.1 * c5BTable ^ b.1) ((repTable 4 ^ j.1) 1) =
        (repTable 4 ^ (j.1 + b.1)) 0 := by decide +kernel
  have hcand10 : ∀ a b : Fin 5,
      (swap5Table * c5ATable ^ a.1 * c5BTable ^ b.1) 10 = 10 := by decide +kernel
  have hEq : h.1.1 = swap5Table * c5ATable ^ k.1 * c5BTable ^ m.1 := Equiv.Perm.ext fun x ↦ by
    rcases hpart x with rfl | hxA | ⟨j, rfl⟩
    · rw [hh10, hcand10]
    · obtain ⟨j, rfl⟩ := (hA_orb x).mp hxA
      rw [commute_pow_apply hcomm j.1 0, ← hk, ← Equiv.Perm.mul_apply, ← pow_add, hcandA]
    · rw [commute_pow_apply hcomm j.1 1, ← hm, ← Equiv.Perm.mul_apply, ← pow_add, hcandB]
  have hsA : Equiv.Perm.sign c5ATable = 1 := by
    rw [sign_of_swaps c5ATable [(0, 2), (2, 3), (3, 9), (9, 7)] (by decide +kernel) rfl]
    decide
  have hsB : Equiv.Perm.sign c5BTable = 1 := by
    rw [sign_of_swaps c5BTable [(1, 5), (5, 4), (4, 6), (6, 8)] (by decide +kernel) rfl]
    decide
  have hsS : Equiv.Perm.sign swap5Table = -1 := by
    rw [sign_of_swaps swap5Table [(0, 1), (2, 5), (3, 4), (9, 6), (7, 8)]
      (by decide +kernel) rfl]
    decide
  have hsign1 : Equiv.Perm.sign h.1.1 = 1 := m11_sign_eq_one h.1
  have hsign2 : Equiv.Perm.sign h.1.1 = -1 := by
    rw [hEq]; simp only [map_mul, map_pow, hsS, hsA, hsB, one_pow, mul_one]
  exact absurd (hsign1.symm.trans hsign2) (by decide)

private lemma m11_card_centralizer_le (i : Fin 10) :
    Nat.card (Subgroup.centralizer ({m11Rep i} : Set M11)) ≤ m11CentralizerCard i := by
  fin_cases i
  · change Nat.card (Subgroup.centralizer ({m11Rep 0} : Set M11)) ≤ 7920
    calc Nat.card (Subgroup.centralizer ({m11Rep 0} : Set M11))
        ≤ Nat.card M11 := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 7920 := card_M11
  · change Nat.card (Subgroup.centralizer ({m11Rep 1} : Set M11)) ≤ 48
    set fixSet : Finset (Fin 11) := {0, 2, 5}
    set movSet : Finset (Fin 11) := {1, 3, 4, 6, 7, 8, 9, 10}
    set S1 : Finset (Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
      (fixSet ×ˢ fixSet ×ˢ fixSet ×ˢ movSet).filter
        fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.1
    refine (natCard_le_of_inj_finset S1
      (fun h : Subgroup.centralizer ({m11Rep 1} : Set M11) ↦
        (h.1.1 0, h.1.1 2, h.1.1 5, h.1.1 1)) ?_ ?_).trans_eq (by decide +kernel)
    · intro h
      have hcomm := centralizer_commute_rep h
      have hfix : ∀ x : Fin 11, repTable 1 x = x ↔ x ∈ fixSet := by decide +kernel
      have hmov : ∀ x : Fin 11, repTable 1 x ≠ x ↔ x ∈ movSet := by decide +kernel
      simp only [S1, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(hfix _).mp (commute_pres_fix hcomm (by decide +kernel)),
        (hfix _).mp (commute_pres_fix hcomm (by decide +kernel)),
        (hfix _).mp (commute_pres_fix hcomm (by decide +kernel)),
        (hmov _).mp (by simpa using commute_pres_moved hcomm 1 (by decide +kernel))⟩,
        fun heq ↦ (by decide : (0 : Fin 11) ≠ 2) (h.1.1.injective heq),
        fun heq ↦ (by decide : (0 : Fin 11) ≠ 5) (h.1.1.injective heq),
        fun heq ↦ (by decide : (2 : Fin 11) ≠ 5) (h.1.1.injective heq)⟩
    · intro h₁ h₂ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e0, e2, e5, e1⟩ := heq
      apply Subtype.ext
      apply m11_eq_of_agree_on_four (evalM (detWord 1))
      have hw : ∀ k : Fin 4, (evalM (detWord 1)).1 (Fin.ofNat 11 k) = ![0, 2, 5, 1] k := fun k ↦ by
        rw [evalM_val]; fin_cases k <;> decide +kernel
      intro k; rw [hw k]; fin_cases k <;> assumption
  · change Nat.card (Subgroup.centralizer ({m11Rep 2} : Set M11)) ≤ 18
    set fixSet : Finset (Fin 11) := {3, 7}
    set movSet : Finset (Fin 11) := {0, 1, 2, 4, 5, 6, 8, 9, 10}
    refine (natCard_le_of_inj_finset (fixSet ×ˢ movSet)
      (fun h : Subgroup.centralizer ({m11Rep 2} : Set M11) ↦ (h.1.1 3, h.1.1 0)) ?_ ?_).trans_eq
      (by decide)
    · intro h
      have hcomm := centralizer_commute_rep h
      have hfix : ∀ x : Fin 11, repTable 2 x = x ↔ x ∈ fixSet := by decide +kernel
      have hmov : ∀ x : Fin 11, repTable 2 x ≠ x ↔ x ∈ movSet := by decide +kernel
      exact Finset.mem_product.mpr ⟨(hfix _).mp (commute_pres_fix hcomm (by decide +kernel)),
        (hmov _).mp (by simpa using commute_pres_moved hcomm 1 (by decide +kernel))⟩
    · intro h₁ h₂ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e3, e0⟩ := heq
      have hc₁ := centralizer_commute_rep h₁
      have hc₂ := centralizer_commute_rep h₂
      have hfix : ∀ x : Fin 11, repTable 2 x = x ↔ x ∈ fixSet := by decide +kernel
      have huniq : ∀ u v w : Fin 11, u ∈ fixSet → v ∈ fixSet → w ∈ fixSet →
          u ≠ v → u ≠ w → v = w := by decide
      have e7 : h₁.1.1 7 = h₂.1.1 7 := huniq (h₁.1.1 3) (h₁.1.1 7) (h₂.1.1 7)
        ((hfix _).mp (commute_pres_fix hc₁ (by decide +kernel)))
        ((hfix _).mp (commute_pres_fix hc₁ (by decide +kernel)))
        ((hfix _).mp (commute_pres_fix hc₂ (by decide +kernel)))
        (fun h ↦ (by decide : (3 : Fin 11) ≠ 7) (h₁.1.1.injective h))
        (fun h ↦ (by decide : (3 : Fin 11) ≠ 7) (h₂.1.1.injective (e3.symm.trans h)))
      have e6 : h₁.1.1 6 = h₂.1.1 6 := by
        have h06 : repTable 2 0 = 6 := by decide +kernel
        have c1 := commute_pow_apply hc₁ 1 0; have c2 := commute_pow_apply hc₂ 1 0
        simp only [pow_one, h06] at c1 c2; rw [c1, c2, e0]
      apply Subtype.ext
      apply m11_eq_of_agree_on_four (evalM (detWord 2))
      have hw : ∀ k : Fin 4, (evalM (detWord 2)).1 (Fin.ofNat 11 k) = ![3, 7, 0, 6] k := fun k ↦ by
        rw [evalM_val]; fin_cases k <;> decide +kernel
      intro k; rw [hw k]; fin_cases k <;> assumption
  · change Nat.card (Subgroup.centralizer ({m11Rep 3} : Set M11)) ≤ 8
    refine (centralizer_le_of_eval_zero 3 {0, 1, 2, 3, 4, 5, 7, 8} (fun h ↦ ?_)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
    have hmov : ∀ x : Fin 11, repTable 3 x ≠ x ↔ x ∈ ({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 11)) :=
      by decide +kernel
    exact (hmov _).mp
      (by simpa using commute_pres_moved (centralizer_commute_rep h) 1 (by decide +kernel))
  · change Nat.card (Subgroup.centralizer ({m11Rep 4} : Set M11)) ≤ 5
    exact (centralizer_le_of_eval_zero 4 {0, 2, 3, 9, 7} centralizer_rep4_eval_zero_mem
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
  · change Nat.card (Subgroup.centralizer ({m11Rep 5} : Set M11)) ≤ 6
    refine (centralizer_le_of_eval_zero 5 {0, 5, 6, 1, 2, 10} (fun h ↦ ?_)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
    have hchar : ∀ x : Fin 11, ((repTable 5 ^ 2) x ≠ x ∧ (repTable 5 ^ 3) x ≠ x) ↔
        x ∈ ({0, 5, 6, 1, 2, 10} : Finset (Fin 11)) := by decide +kernel
    exact (hchar _).mp ⟨commute_pres_moved (centralizer_commute_rep h) 2 (by decide +kernel),
      commute_pres_moved (centralizer_commute_rep h) 3 (by decide +kernel)⟩
  · change Nat.card (Subgroup.centralizer ({m11Rep 6} : Set M11)) ≤ 8
    refine (centralizer_le_of_eval_zero 6 {0, 7, 2, 6, 1, 3, 5, 10} (fun h ↦ ?_)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
    have hchar : ∀ x : Fin 11, (repTable 6 ^ 2) x ≠ x ↔
        x ∈ ({0, 7, 2, 6, 1, 3, 5, 10} : Finset (Fin 11)) := by decide +kernel
    exact (hchar _).mp (commute_pres_moved (centralizer_commute_rep h) 2 (by decide +kernel))
  · change Nat.card (Subgroup.centralizer ({m11Rep 7} : Set M11)) ≤ 8
    refine (centralizer_le_of_eval_zero 7 {0, 10, 5, 3, 1, 6, 2, 7} (fun h ↦ ?_)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
    have hchar : ∀ x : Fin 11, (repTable 7 ^ 2) x ≠ x ↔
        x ∈ ({0, 10, 5, 3, 1, 6, 2, 7} : Finset (Fin 11)) := by decide +kernel
    exact (hchar _).mp (commute_pres_moved (centralizer_commute_rep h) 2 (by decide +kernel))
  · change Nat.card (Subgroup.centralizer ({m11Rep 8} : Set M11)) ≤ 11
    exact (centralizer_le_of_eval_zero 8 Finset.univ (fun _ ↦ Finset.mem_univ _)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)
  · change Nat.card (Subgroup.centralizer ({m11Rep 9} : Set M11)) ≤ 11
    exact (centralizer_le_of_eval_zero 9 Finset.univ (fun _ ↦ Finset.mem_univ _)
      (fun k ↦ by fin_cases k <;> decide +kernel)).trans_eq (by decide)

/-! ### Sum-of-class-sizes exhaustion and complete classification -/

private lemma m11_card_class_mul_centralizer (g : M11) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card (Subgroup.centralizer ({g} : Set M11)) =
      7920 := by
  rw [ConjClasses.card_carrier_mk, mul_comm, Subgroup.card_mul_index, card_M11]

private lemma m11_card_class_ge (i : Fin 10) :
    m11ClassCard i ≤ Nat.card (ConjClasses.mk (m11Rep i)).carrier := by
  have hprod : m11ClassCard i * m11CentralizerCard i = 7920 := by fin_cases i <;> decide
  have hzpos : 0 < m11CentralizerCard i := by fin_cases i <;> decide
  have hle : m11ClassCard i * m11CentralizerCard i ≤
      Nat.card (ConjClasses.mk (m11Rep i)).carrier * m11CentralizerCard i := by
    rw [hprod, ← m11_card_class_mul_centralizer (m11Rep i)]
    exact Nat.mul_le_mul_left _ (m11_card_centralizer_le i)
  exact Nat.le_of_mul_le_mul_right hle hzpos

private lemma conjClassFilter_pairwiseDisjoint {G : Type*} [Group G] [Fintype G]
    [DecidableEq (ConjClasses G)] {n : ℕ} {r : Fin n → G}
    (hr : Function.Injective fun j ↦ ConjClasses.mk (r j)) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun j ↦ Finset.univ.filter fun g : G ↦ ConjClasses.mk g = ConjClasses.mk (r j)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
  exact hne (hr (hg₁.symm.trans hg₂))

/-- Exact conjugacy class sizes of the 10 representatives of `M11`. -/
theorem m11_card_class_rep (i : Fin 10) :
    Nat.card (ConjClasses.mk (m11Rep i)).carrier = m11ClassCard i := by
  classical
  let _ : Fintype M11 := Fintype.ofFinite M11
  set S : Fin 10 → Finset M11 :=
    fun j ↦ Finset.univ.filter fun g : M11 ↦ ConjClasses.mk g = ConjClasses.mk (m11Rep j)
  have hScard : ∀ j : Fin 10, (S j).card = Nat.card (ConjClasses.mk (m11Rep j)).carrier :=
    fun j ↦ (ConjClasses.card_carrier_mk_eq_card_filter (m11Rep j)).symm
  have hsum_le : ∑ j : Fin 10, (S j).card ≤ 7920 := by
    rw [← Finset.card_biUnion (conjClassFilter_pairwiseDisjoint m11Rep_mk_injective)]
    calc (Finset.univ.biUnion S).card ≤ (Finset.univ : Finset M11).card := Finset.card_le_univ _
      _ = Nat.card M11 := (Nat.card_eq_fintype_card).symm
      _ = 7920 := card_M11
  have hsum_eq : ∑ j : Fin 10, m11ClassCard j = 7920 := by decide
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin 10)), m11ClassCard j ≤ (S j).card := fun j _ ↦ by
    rw [hScard j]; exact m11_card_class_ge j
  have hsum_ge : 7920 ≤ ∑ j : Fin 10, (S j).card := by
    rw [← hsum_eq]; exact Finset.sum_le_sum hle
  have hEq : ∑ j : Fin 10, m11ClassCard j = ∑ j : Fin 10, (S j).card :=
    hsum_eq.trans (le_antisymm hsum_le hsum_ge).symm
  rw [← hScard i]
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hEq i (Finset.mem_univ i)).symm

/-- Exact centralizer orders of the 10 conjugacy class representatives of `M11`. -/
theorem m11_card_centralizer_rep (i : Fin 10) :
    Nat.card (Subgroup.centralizer ({m11Rep i} : Set M11)) = m11CentralizerCard i := by
  have hmul := m11_card_class_mul_centralizer (m11Rep i)
  rw [m11_card_class_rep i] at hmul
  have hprod : m11ClassCard i * m11CentralizerCard i = 7920 := by fin_cases i <;> decide
  have hcpos : 0 < m11ClassCard i := by fin_cases i <;> decide
  exact Nat.eq_of_mul_eq_mul_left hcpos (hmul.trans hprod.symm)

private lemma m11Rep_mk_surjective :
    Function.Surjective (fun i : Fin 10 ↦ ConjClasses.mk (m11Rep i)) := by
  classical
  let _ : Fintype M11 := Fintype.ofFinite M11
  set S : Fin 10 → Finset M11 :=
    fun j ↦ Finset.univ.filter fun g : M11 ↦ ConjClasses.mk g = ConjClasses.mk (m11Rep j)
  have hcard : (Finset.univ.biUnion S).card = Fintype.card M11 := by
    rw [Finset.card_biUnion (conjClassFilter_pairwiseDisjoint m11Rep_mk_injective)]
    have h1 : ∀ j : Fin 10, (S j).card = m11ClassCard j := fun j ↦ by
      rw [← ConjClasses.card_carrier_mk_eq_card_filter, m11_card_class_rep j]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← Nat.card_eq_fintype_card, card_M11]
    decide
  have huniv : Finset.univ.biUnion S = Finset.univ := Finset.eq_univ_of_card _ hcard
  intro C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have hg : g ∈ Finset.univ.biUnion S := by rw [huniv]; exact Finset.mem_univ g
  rw [Finset.mem_biUnion] at hg
  obtain ⟨i, _, hi⟩ := hg
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, hi.symm⟩

/-- Bijection between `Fin 10` and the conjugacy classes of `TauCeti.Sporadic.M11`. -/
noncomputable def m11ClassEquiv : Fin 10 ≃ ConjClasses M11 :=
  Equiv.ofBijective (fun i ↦ ConjClasses.mk (m11Rep i))
    ⟨m11Rep_mk_injective, m11Rep_mk_surjective⟩

/-- `m11ClassEquiv i` is the conjugacy class of `m11Rep i`. -/
@[simp] theorem m11ClassEquiv_apply (i : Fin 10) :
    m11ClassEquiv i = ConjClasses.mk (m11Rep i) := by rfl

/-- `M11` has exactly 10 conjugacy classes. -/
theorem card_conjClasses_m11 : Nat.card (ConjClasses M11) = 10 := by
  rw [Nat.card_congr m11ClassEquiv.symm, Nat.card_fin]

/-- Summation of a class function over `M11` weighted by conjugacy class sizes. -/
theorem sum_m11_eq_sum_classes {f : M11 → ℂ} (hf : ∀ x y, IsConj x y → f x = f y)
    {_ : Fintype M11} :
    ∑ g : M11, f g = ∑ i : Fin 10, (m11ClassCard i : ℂ) * f (m11Rep i) := by
  classical
  set S : Fin 10 → Finset M11 :=
    fun j ↦ Finset.univ.filter fun g : M11 ↦ ConjClasses.mk g = ConjClasses.mk (m11Rep j)
  have huniv : Finset.univ.biUnion S = Finset.univ := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    obtain ⟨i, hi⟩ := m11Rep_mk_surjective (ConjClasses.mk g)
    exact iff_true_intro ⟨i, hi.symm⟩
  rw [← huniv, Finset.sum_biUnion (conjClassFilter_pairwiseDisjoint m11Rep_mk_injective)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ g ∈ S i, f g = f (m11Rep i) := fun g hg ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hf g (m11Rep i) (ConjClasses.mk_eq_mk_iff_isConj.mp hg)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S i).card = m11ClassCard i := by
    rw [← ConjClasses.card_carrier_mk_eq_card_filter, m11_card_class_rep i]
  rw [hcard]

/-! ### 5-elements of `M11` and power-map formulas -/

/-- Canonical representative of the unique conjugacy class `5A` of elements of order `5` in
`M11`. -/
def m11Elem5 : M11 := m11Rep 4

/-- `m11Elem5` is `m11Rep 4`. -/
@[simp] theorem m11Elem5_def : m11Elem5 = m11Rep 4 := by rfl

/-- `m11Elem5` has order `5`. -/
theorem orderOf_m11Elem5 : orderOf m11Elem5 = 5 := m11Rep_orderOf 4

private lemma m11ClassEquiv_symm_eq_of_isConj {x : M11} {i : Fin 10}
    (h : IsConj x (m11Rep i)) : m11ClassEquiv.symm (ConjClasses.mk x) = i := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr h, ← m11ClassEquiv_apply, Equiv.symm_apply_apply]

private lemma orderOf_m11ClassEquiv_symm (x : M11) :
    ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] (m11ClassEquiv.symm (ConjClasses.mk x)) = orderOf x := by
  rw [← m11Rep_orderOf]
  have hmk : ConjClasses.mk (m11Rep (m11ClassEquiv.symm (ConjClasses.mk x))) =
      ConjClasses.mk x := by
    rw [← m11ClassEquiv_apply, Equiv.apply_symm_apply]
  exact isConj_orderOf_eq (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)

/-- Every element of order `5` in `M11` is conjugate to `m11Elem5`. -/
theorem isConj_m11Elem5_of_orderOf_eq_five {x : M11} (hx : orderOf x = 5) :
    IsConj x m11Elem5 := by
  have hord : ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] (m11ClassEquiv.symm (ConjClasses.mk x)) = 5 :=
    (orderOf_m11ClassEquiv_symm x).trans hx
  have hi : m11ClassEquiv.symm (ConjClasses.mk x) = 4 := by
    generalize m11ClassEquiv.symm (ConjClasses.mk x) = i at hord ⊢
    fin_cases i <;> simp_all
  have hmk : ConjClasses.mk x = ConjClasses.mk (m11Rep 4) := by
    rw [← m11ClassEquiv_apply, ← hi, Equiv.apply_symm_apply]
  exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk

/-- Every element of order `5` in `M11` is a rational element. -/
theorem isRationalElement_of_orderOf_eq_five {x : M11} (hx : orderOf x = 5) :
    CharacterTheory.IsRationalElement x := by
  rw [CharacterTheory.isRationalElement_iff_nat_coprime, hx]
  intro j hj
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  have hpow : orderOf (x ^ j) = 5 := by
    rw [orderOf_pow' x hj0, hx, hj.symm.gcd_eq_one, Nat.div_one]
  exact (isConj_m11Elem5_of_orderOf_eq_five hx).trans
    (isConj_m11Elem5_of_orderOf_eq_five hpow).symm

/-- Every element of order `5` in `M11` has centralizer of order `5`. -/
theorem card_centralizer_of_orderOf_eq_five {x : M11} (hx : orderOf x = 5) :
    Nat.card (Subgroup.centralizer ({x} : Set M11)) = 5 := by
  have hmk : ConjClasses.mk x = ConjClasses.mk (m11Rep 4) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_m11Elem5_of_orderOf_eq_five hx)
  have hmul := m11_card_class_mul_centralizer x
  rw [hmk, m11_card_class_rep 4] at hmul
  change 1584 * Nat.card (Subgroup.centralizer ({x} : Set M11)) = 7920 at hmul
  omega

/-- Power-map classification for the conjugacy class `8A` (`m11Rep 6`). -/
theorem m11ClassEquiv_symm_pow_rep6 (k : Fin 8) :
    m11ClassEquiv.symm (ConjClasses.mk (m11Rep 6 ^ (k : ℕ))) =
      ![0, 6, 3, 6, 1, 7, 3, 7] k := by
  have hord6 : orderOf (m11Rep 6) = 8 := m11Rep_orderOf 6
  have h2_cls : ∀ x : M11, orderOf x = 2 → m11ClassEquiv.symm (ConjClasses.mk x) = 1 :=
    fun x hx ↦ by
      have hord := (orderOf_m11ClassEquiv_symm x).trans hx
      generalize m11ClassEquiv.symm (ConjClasses.mk x) = i at hord ⊢
      fin_cases i <;> simp_all
  have h4_cls : ∀ x : M11, orderOf x = 4 → m11ClassEquiv.symm (ConjClasses.mk x) = 3 :=
    fun x hx ↦ by
      have hord := (orderOf_m11ClassEquiv_symm x).trans hx
      generalize m11ClassEquiv.symm (ConjClasses.mk x) = i at hord ⊢
      fin_cases i <;> simp_all
  have h3 : IsConj (m11Rep 6 ^ 3) (m11Rep 6) := by
    refine (isConj_iff.mpr ⟨bM ^ 2, Subtype.ext ?_⟩).symm
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, m11Rep_val, bM, ← bTable_eq]
    decide +kernel
  have h5 : IsConj (m11Rep 6 ^ 5) (m11Rep 7) := by
    refine (isConj_iff.mpr ⟨bM ^ 2, Subtype.ext ?_⟩).symm
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, m11Rep_val, bM, ← bTable_eq]
    decide +kernel
  have h7 : m11Rep 6 ^ 7 = m11Rep 7 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, m11Rep_val]; decide +kernel
  fin_cases k <;> dsimp only
  · exact m11ClassEquiv_symm_eq_of_isConj (i := 0) (by rw [pow_zero]; exact IsConj.refl _)
  · exact m11ClassEquiv_symm_eq_of_isConj (i := 6) (by rw [pow_one])
  · exact h4_cls _ (by rw [orderOf_pow' _ (by decide), hord6]; decide)
  · exact m11ClassEquiv_symm_eq_of_isConj h3
  · exact h2_cls _ (by rw [orderOf_pow' _ (by decide), hord6]; decide)
  · exact m11ClassEquiv_symm_eq_of_isConj h5
  · exact h4_cls _ (by rw [orderOf_pow' _ (by decide), hord6]; decide)
  · exact m11ClassEquiv_symm_eq_of_isConj (i := 7) (by rw [h7])

private def c3Word : List Gen :=
  [.b, .a, .b, .a, .b, .a, .b, .b, .a, .b, .a, .b, .b, .a, .b, .a]

/-- Power-map classification for the conjugacy class `11A` (`m11Rep 8`). -/
theorem m11ClassEquiv_symm_pow_rep8 (k : Fin 11) :
    m11ClassEquiv.symm (ConjClasses.mk (m11Rep 8 ^ (k : ℕ))) =
      ![0, 8, 9, 8, 8, 8, 9, 9, 9, 8, 9] k := by
  set c3 : M11 := evalM c3Word
  have hc3 : c3 * m11Rep 8 * c3⁻¹ = m11Rep 8 ^ 3 := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, m11Rep_val, c3, evalM_val]
    decide +kernel
  have hord8 : orderOf (m11Rep 8) = 11 := m11Rep_orderOf 8
  have hpow11 : m11Rep 8 ^ 11 = 1 := by
    have h1 := pow_orderOf_eq_one (m11Rep 8)
    rwa [hord8] at h1
  have hstep : ∀ n : ℕ, IsConj (m11Rep 8 ^ n) (m11Rep 8 ^ (3 * n % 11)) := fun n ↦ by
    refine isConj_iff.mpr ⟨c3, ?_⟩
    rw [← conj_pow, hc3, ← pow_mul]
    conv_lhs => rw [← Nat.div_add_mod (3 * n) 11]
    rw [pow_add, pow_mul, hpow11, one_pow, one_mul]
  have h10 : m11Rep 8 ^ 10 = m11Rep 9 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, m11Rep_val]; decide +kernel
  have h3 : IsConj (m11Rep 8 ^ 3) (m11Rep 8) := (hstep 1).symm
  have h9 : IsConj (m11Rep 8 ^ 9) (m11Rep 8) := (hstep 3).symm.trans h3
  have h5 : IsConj (m11Rep 8 ^ 5) (m11Rep 8) := (hstep 9).symm.trans h9
  have h4 : IsConj (m11Rep 8 ^ 4) (m11Rep 8) := (hstep 5).symm.trans h5
  have h10c : IsConj (m11Rep 8 ^ 10) (m11Rep 9) := by rw [h10]
  have h8 : IsConj (m11Rep 8 ^ 8) (m11Rep 9) := (hstep 10).symm.trans h10c
  have h2 : IsConj (m11Rep 8 ^ 2) (m11Rep 9) := (hstep 8).symm.trans h8
  have h6 : IsConj (m11Rep 8 ^ 6) (m11Rep 9) := (hstep 2).symm.trans h2
  have h7 : IsConj (m11Rep 8 ^ 7) (m11Rep 9) := (hstep 6).symm.trans h6
  fin_cases k <;> dsimp only
  · exact m11ClassEquiv_symm_eq_of_isConj (i := 0) (by rw [pow_zero]; exact IsConj.refl _)
  · exact m11ClassEquiv_symm_eq_of_isConj (i := 8) (by rw [pow_one])
  · exact m11ClassEquiv_symm_eq_of_isConj h2
  · exact m11ClassEquiv_symm_eq_of_isConj h3
  · exact m11ClassEquiv_symm_eq_of_isConj h4
  · exact m11ClassEquiv_symm_eq_of_isConj h5
  · exact m11ClassEquiv_symm_eq_of_isConj h6
  · exact m11ClassEquiv_symm_eq_of_isConj h7
  · exact m11ClassEquiv_symm_eq_of_isConj h8
  · exact m11ClassEquiv_symm_eq_of_isConj h9
  · exact m11ClassEquiv_symm_eq_of_isConj h10c

end Papers.arxiv_2410_11313

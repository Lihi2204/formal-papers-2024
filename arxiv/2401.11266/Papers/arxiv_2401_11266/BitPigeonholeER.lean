module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.BitPigeonhole
import Papers.arxiv_2401_11266.CookPHP
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size Extended Resolution Proofs of `BPHP_n`

This module proves unconditionally under standard Lean axioms that the bit pigeonhole principle
`BPHP_n` admits polynomial-size extended resolution (`ER`) refutations (`sizeER (bphp n) ≤ 40 * n^4`
for all `n ≥ 2`), formalizing the cited upper bound from [BT21, Theorem 4.4] / [Coo76] used in
Theorems `thm:separation-RAT-from-SBC` and `thm:separation-GER-from-SBC` (`main.tex:1073-1076`,
`main.tex:1390-1396`).

## Main results

* `sizeER_bphpPow_le`: `sizeER (bphpPow k) ≤ 40 * (2 ^ k) ^ 4` for all `k ≥ 1`.
* `sizeER_bphp_le`: `sizeER (bphp n) ≤ 40 * n ^ 4` for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

section BPHPER

/-- Direct 5-step resolution refutation of `BPHP_2` (`k = 1`). -/
private theorem sizeER_bphpPow_one : sizeER (bphpPow 1) ≤ ((40 * (2 ^ 1) ^ 4 : ℕ) : ℕ∞) := by
  let Γ := bphpPow 1
  let v (x : Fin (2 ^ 1 + 1)) : ℕ := bphpVar 1 x 0
  have hv_inj : ∀ {x y : Fin (2 ^ 1 + 1)}, v x = v y → x = y := fun h => (bphpVar_inj h).1
  have hv01 : v 0 ≠ v 1 := fun h => absurd (hv_inj h) (by decide)
  have hv02 : v 0 ≠ v 2 := fun h => absurd (hv_inj h) (by decide)
  have hv12 : v 1 ≠ v 2 := fun h => absurd (hv_inj h) (by decide)
  have hmem_f : ∀ (x y : Fin (2 ^ 1 + 1)), x ≠ y →
      ({(v x, true), (v y, true)} : Finset (Literal ℕ)) ∈ Γ := by
    intro x y hxy
    have h := mem_bphpPow.mpr ⟨x, y, hxy, fun _ => false, rfl⟩
    have heq : bphpClause 1 x y (fun _ => false) = {(v x, true), (v y, true)} := by
      ext l
      simp only [mem_bphpClause, Fin.exists_fin_one, Bool.not_false, mem_insert, mem_singleton, v]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    rwa [heq] at h
  have hmem_t : ∀ (x y : Fin (2 ^ 1 + 1)), x ≠ y →
      ({(v x, false), (v y, false)} : Finset (Literal ℕ)) ∈ Γ := by
    intro x y hxy
    have h := mem_bphpPow.mpr ⟨x, y, hxy, fun _ => true, rfl⟩
    have heq : bphpClause 1 x y (fun _ => true) = {(v x, false), (v y, false)} := by
      ext l
      simp only [mem_bphpClause, Fin.exists_fin_one, Bool.not_true, mem_insert, mem_singleton, v]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    rwa [heq] at h
  have h01p : ({(v 0, true), (v 1, true)} : Finset (Literal ℕ)) ∈ Γ := hmem_f 0 1 (by decide)
  have h02p : ({(v 0, true), (v 2, true)} : Finset (Literal ℕ)) ∈ Γ := hmem_f 0 2 (by decide)
  have h12p : ({(v 1, true), (v 2, true)} : Finset (Literal ℕ)) ∈ Γ := hmem_f 1 2 (by decide)
  have h01n : ({(v 0, false), (v 1, false)} : Finset (Literal ℕ)) ∈ Γ := hmem_t 0 1 (by decide)
  have h02n : ({(v 0, false), (v 2, false)} : Finset (Literal ℕ)) ∈ Γ := hmem_t 0 2 (by decide)
  have h12n : ({(v 1, false), (v 2, false)} : Finset (Literal ℕ)) ∈ Γ := hmem_t 1 2 (by decide)
  let c1 : Finset (Literal ℕ) := {(v 1, true), (v 2, false)}
  let c2 : Finset (Literal ℕ) := {(v 1, true)}
  let c3 : Finset (Literal ℕ) := {(v 1, false), (v 2, true)}
  let c4 : Finset (Literal ℕ) := {(v 1, false)}
  let cs : List (Finset (Literal ℕ)) := [c1, c2, c3, c4, ∅]
  have hd : IsClauseDerivation IsResStep Γ cs := by
    rw [isClauseDerivation_iff]
    intro i hi
    have hi5 : i < 5 := hi
    interval_cases i
    · change IsResStep _ c1
      refine isResStep_of_lit (C₁ := {(v 0, true), (v 1, true)})
        (C₂ := {(v 0, false), (v 2, false)}) (l := (v 0, true))
        (mem_union_left _ h01p) (mem_union_left _ h02n)
        (by simp) (by simp [Std.Sat.Literal.negate])
        (isNontaut_of_var_inj fun a ha b hb h => by
          simp only [c1, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · exact absurd h hv12
          · exact absurd h.symm hv12
          · rfl) ?_
      ext l
      simp only [c1, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase, mem_insert,
        mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨fun h => hv01 (congrArg Prod.fst h).symm, Or.inr rfl⟩
        · exact Or.inr ⟨fun h => hv02 (congrArg Prod.fst h).symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
    · change IsResStep _ c2
      refine isResStep_of_lit (C₁ := c1) (C₂ := {(v 1, true), (v 2, true)})
        (l := (v 2, false)) (mem_union_right _ (by simp [cs]))
        (mem_union_left _ h12p) (by simp [c1]) (by simp [Std.Sat.Literal.negate])
        (isNontaut_singleton _) ?_
      ext l
      simp only [c1, c2, Std.Sat.Literal.negate, Bool.not_false, mem_union, mem_erase, mem_insert,
        mem_singleton]
      constructor
      · rintro rfl
        exact Or.inl ⟨fun h => hv12 (congrArg Prod.fst h), Or.inl rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · rfl
        · exact absurd rfl hne
        · rfl
        · exact absurd rfl hne
    · change IsResStep _ c3
      refine isResStep_of_lit (C₁ := {(v 0, true), (v 2, true)})
        (C₂ := {(v 0, false), (v 1, false)}) (l := (v 0, true))
        (mem_union_left _ h02p) (mem_union_left _ h01n)
        (by simp) (by simp [Std.Sat.Literal.negate])
        (isNontaut_of_var_inj fun a ha b hb h => by
          simp only [c3, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · exact absurd h hv12
          · exact absurd h.symm hv12
          · rfl) ?_
      ext l
      simp only [c3, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase, mem_insert,
        mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨fun h => hv01 (congrArg Prod.fst h).symm, Or.inr rfl⟩
        · exact Or.inl ⟨fun h => hv02 (congrArg Prod.fst h).symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
    · change IsResStep _ c4
      refine isResStep_of_lit (C₁ := c3) (C₂ := {(v 1, false), (v 2, false)})
        (l := (v 2, true)) (mem_union_right _ (by simp [cs]))
        (mem_union_left _ h12n) (by simp [c3]) (by simp [Std.Sat.Literal.negate])
        (isNontaut_singleton _) ?_
      ext l
      simp only [c3, c4, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase, mem_insert,
        mem_singleton]
      constructor
      · rintro rfl
        exact Or.inl ⟨fun h => hv12 (congrArg Prod.fst h), Or.inl rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · rfl
        · exact absurd rfl hne
        · rfl
        · exact absurd rfl hne
    · change IsResStep _ ∅
      refine isResStep_of_lit (C₁ := c2) (C₂ := c4)
        (l := (v 1, true)) (mem_union_right _ (by simp [cs]))
        (mem_union_right _ (by simp [cs])) (by simp [c2]) (by simp [c4, Std.Sat.Literal.negate])
        isNontaut_empty ?_
      simp [c2, c4, Std.Sat.Literal.negate]
  have hres : IsResProof (Γ ∪ ∅) (traceOfClauses Γ cs) := by
    rw [union_empty]
    exact isResProof_iff.mpr (isClauseProof_traceOfClauses hd (by simp [cs]))
  have hER : IsERProof Γ ∅ (traceOfClauses Γ cs) :=
    isERProof_iff.mpr ⟨isExtension_iff.mpr ⟨[], .nil Γ⟩, hres⟩
  exact (sizeER_le_of_proof hER).trans (ENat.natCast_le_natCast.mpr (by
    rw [card_empty, zero_add, traceOfClauses_length]; simp [cs]))

private lemma bphp_er_arith_bound {N k : ℕ} (hN4 : 4 ≤ N) (h2k : 2 * k ≤ N) :
    3 * ((k - 1) * ((N + 1) * N)) + 3 * N ^ 3 +
      ((N + 1) * N * (2 * (k - 1)) + (N + 1) * ((N + 1) * N) * (2 * k) +
        (N + 1) * N * (k - 2) + (N + 1) * N + 12 * N ^ 4 + 1) ≤ 40 * N ^ 4 := by
  have hN1 : 1 ≤ N := by omega
  have hNplus : N + 1 ≤ 2 * N := by omega
  have hkm1 : k - 1 ≤ N := by omega
  have hkm2 : k - 2 ≤ N := by omega
  have hNN : (N + 1) * N ≤ 2 * N ^ 2 := by
    calc (N + 1) * N ≤ (2 * N) * N := Nat.mul_le_mul_right N hNplus
      _ = 2 * N ^ 2 := by ring
  have hN2_le_N4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by decide)
  have hN3_le_N4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by decide)
  have h1 : 3 * ((k - 1) * ((N + 1) * N)) ≤ 6 * N ^ 4 := by
    calc 3 * ((k - 1) * ((N + 1) * N))
        ≤ 3 * (N * (2 * N ^ 2)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hkm1 hNN)
      _ = 6 * N ^ 3 := by ring
      _ ≤ 6 * N ^ 4 := Nat.mul_le_mul_left 6 hN3_le_N4
  have h2 : (N + 1) * N * (2 * (k - 1)) ≤ 4 * N ^ 4 := by
    calc (N + 1) * N * (2 * (k - 1))
        ≤ (2 * N ^ 2) * (2 * N) := Nat.mul_le_mul hNN (Nat.mul_le_mul_left 2 hkm1)
      _ = 4 * N ^ 3 := by ring
      _ ≤ 4 * N ^ 4 := Nat.mul_le_mul_left 4 hN3_le_N4
  have h3 : (N + 1) * ((N + 1) * N) * (2 * k) ≤ 4 * N ^ 4 := by
    calc (N + 1) * ((N + 1) * N) * (2 * k)
        ≤ (2 * N) * (2 * N ^ 2) * N := Nat.mul_le_mul (Nat.mul_le_mul hNplus hNN) h2k
      _ = 4 * N ^ 4 := by ring
  have h4 : (N + 1) * N * (k - 2) ≤ 2 * N ^ 4 := by
    calc (N + 1) * N * (k - 2)
        ≤ (2 * N ^ 2) * N := Nat.mul_le_mul hNN hkm2
      _ = 2 * N ^ 3 := by ring
      _ ≤ 2 * N ^ 4 := Nat.mul_le_mul_left 2 hN3_le_N4
  have h5 : (N + 1) * N ≤ 2 * N ^ 4 :=
    hNN.trans (Nat.mul_le_mul_left 2 hN2_le_N4)
  have h6 : 3 * N ^ 3 ≤ 3 * N ^ 4 := Nat.mul_le_mul_left 3 hN3_le_N4
  have h7 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
  omega

/-- Binary resolution tree deriving the unary pigeon clause `{ (u h, true) | h : Fin (2^k) }`
from the `2^k` leaf clauses `insert (u h, true) { (bphpVar k x l, !holeOfNat h l) | l : Fin k }`
in at most `2^k` resolution steps. -/
private lemma derive_bphp_pigeon_tree {k : ℕ} {Φ_D : ClauseSet ℕ}
    (x : Fin (2 ^ k + 1)) (holeOfNat : Fin (2 ^ k) → Fin k → Bool)
    (hhole_inj : Function.Injective holeOfNat) (hhole_surj : Function.Surjective holeOfNat)
    (u : Fin (2 ^ k) → ℕ) (hu_ge : ∀ h, (2 ^ k + 1) * k ≤ u h)
    (hD : ∀ h : Fin (2 ^ k),
      insert (u h, true) (univ.image fun l : Fin k => (bphpVar k x l, !holeOfNat h l)) ∈ Φ_D) :
    ∃ cs : List (Finset (Literal ℕ)),
      cs.length ≤ 2 ^ k ∧ IsClauseDerivation IsResStep Φ_D cs ∧
        (univ.image fun h : Fin (2 ^ k) => (u h, true)) ∈ Φ_D ∪ cs.toFinset := by
  let treeClause (d : ℕ) (hd : d ≤ k) (w : Fin (k - d) → Bool) : Finset (Literal ℕ) :=
    ((univ.filter fun h : Fin (2 ^ k) =>
        ∀ l : Fin (k - d), holeOfNat h ⟨l.val, by omega⟩ = w l).image
      fun h => (u h, true)) ∪
    (univ.image fun l : Fin (k - d) => (bphpVar k x ⟨l.val, by omega⟩, !w l))
  have htree : ∀ (d : ℕ) (hd : d ≤ k) (w : Fin (k - d) → Bool),
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ 2 ^ d - 1 ∧ IsClauseDerivation IsResStep Φ_D cs ∧
          treeClause d hd w ∈ Φ_D ∪ cs.toFinset := by
    intro d
    induction d with
    | zero =>
      intro hd w
      obtain ⟨h, hh⟩ := hhole_surj (fun l => w ⟨l.val, by omega⟩)
      have hTeq : treeClause 0 hd w =
          insert (u h, true) (univ.image fun l : Fin k => (bphpVar k x l, !holeOfNat h l)) := by
        ext lit
        simp only [treeClause, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro (⟨h', hh', rfl⟩ | ⟨l, rfl⟩)
          · have hheq : h' = h := hhole_inj (funext fun l => by
              rw [hh' ⟨l.val, by omega⟩]
              exact (congrFun hh l).symm)
            subst hheq; exact Or.inl rfl
          · refine Or.inr ⟨⟨l.val, by omega⟩, ?_⟩
            have hwl : holeOfNat h ⟨l.val, by omega⟩ = w l := by
              simpa using congrFun hh ⟨l.val, by omega⟩
            rw [hwl]
        · rintro (rfl | ⟨l, rfl⟩)
          · exact Or.inl ⟨h, fun l => by simpa using congrFun hh ⟨l.val, by omega⟩, rfl⟩
          · refine Or.inr ⟨⟨l.val, by omega⟩, ?_⟩
            have hwl : holeOfNat h l = w ⟨l.val, by omega⟩ := congrFun hh l
            rw [← hwl]
      refine ⟨[], by simp, IsClauseDerivation.nil _ _, ?_⟩
      rw [hTeq, List.toFinset_nil, union_empty]
      exact hD h
    | succ d ih =>
      intro hd w
      let bBit : Fin k := ⟨k - (d + 1), by omega⟩
      let w0 : Fin (k - d) → Bool := fun l =>
        if hlt : l.val < k - (d + 1) then w ⟨l.val, hlt⟩ else false
      let w1 : Fin (k - d) → Bool := fun l =>
        if hlt : l.val < k - (d + 1) then w ⟨l.val, hlt⟩ else true
      obtain ⟨cs0, hlen0, hd0, hmem0⟩ := ih (by omega) w0
      obtain ⟨cs1, hlen1, hd1, hmem1⟩ := ih (by omega) w1
      have hd1' : IsClauseDerivation IsResStep (Φ_D ∪ cs0.toFinset) cs1 :=
        hd1.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
      have hstep : IsResStep (Φ_D ∪ (cs0 ++ cs1).toFinset) (treeClause (d + 1) hd w) := by
        have hm0 : treeClause d (by omega) w0 ∈ Φ_D ∪ (cs0 ++ cs1).toFinset := by
          rw [List.toFinset_append, ← union_assoc]; exact mem_union_left _ hmem0
        have hm1 : treeClause d (by omega) w1 ∈ Φ_D ∪ (cs0 ++ cs1).toFinset := by
          rw [List.toFinset_append]
          rcases mem_union.mp hmem1 with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_right _ h)
        have hntT : IsNontaut (treeClause (d + 1) hd w) := by
          refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
          simp only [treeClause, mem_union, mem_image, mem_filter, mem_univ, true_and] at hl₁ hl₂
          rcases hl₁ with ⟨h₁, -, rfl⟩ | ⟨l₁, rfl⟩ <;> rcases hl₂ with ⟨h₂, -, rfl⟩ | ⟨l₂, rfl⟩
          · rfl
          · have := bphpVar_lt k x ⟨l₂.val, by omega⟩; have := hu_ge h₁; dsimp at hv; omega
          · have := bphpVar_lt k x ⟨l₁.val, by omega⟩; have := hu_ge h₂; dsimp at hv; omega
          · have := congrArg Fin.val (bphpVar_inj hv).2
            have hl_eq : l₁ = l₂ := Fin.ext this
            subst hl_eq; rfl
        refine isResStep_of_lit (l := (bphpVar k x bBit, true)) hm0 hm1
          (mem_union_right _ (mem_image.mpr ⟨⟨k - (d + 1), by omega⟩, mem_univ _, by
            simp [w0, bBit]⟩))
          (mem_union_right _ (mem_image.mpr ⟨⟨k - (d + 1), by omega⟩, mem_univ _, by
            simp [w1, bBit, Std.Sat.Literal.negate]⟩)) hntT ?_
        ext lit
        simp only [treeClause, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase,
          mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨h, hh, rfl⟩ | ⟨l, rfl⟩)
          · cases hb : holeOfNat h bBit
            · refine Or.inl ⟨fun heq => ?_, Or.inl ⟨h, fun l' => ?_, rfl⟩⟩
              · have := bphpVar_lt k x bBit; have := hu_ge h
                have := congrArg Prod.fst heq; dsimp at this; omega
              · dsimp [w0]
                split_ifs with hlt
                · exact hh ⟨l'.val, hlt⟩
                · have hleq : (⟨l'.val, by omega⟩ : Fin k) = bBit :=
                    Fin.ext (by dsimp [bBit]; omega)
                  rw [hleq, hb]
            · refine Or.inr ⟨fun heq => ?_, Or.inl ⟨h, fun l' => ?_, rfl⟩⟩
              · have := bphpVar_lt k x bBit; have := hu_ge h
                have := congrArg Prod.fst heq; dsimp at this; omega
              · dsimp [w1]
                split_ifs with hlt
                · exact hh ⟨l'.val, hlt⟩
                · have hleq : (⟨l'.val, by omega⟩ : Fin k) = bBit :=
                    Fin.ext (by dsimp [bBit]; omega)
                  rw [hleq, hb]
          · refine Or.inl ⟨fun heq => ?_, Or.inr ⟨⟨l.val, by omega⟩, by simp [w0, l.isLt]⟩⟩
            have hval := congrArg Fin.val (bphpVar_inj (congrArg Prod.fst heq)).2
            dsimp only [bBit] at hval
            have := l.isLt; omega
        · rintro (⟨hne, ⟨h, hh, rfl⟩ | ⟨l, rfl⟩⟩ | ⟨hne, ⟨h, hh, rfl⟩ | ⟨l, rfl⟩⟩)
          · exact Or.inl ⟨h, fun l => by simpa [w0, l.isLt] using hh ⟨l.val, by omega⟩, rfl⟩
          · by_cases hlt : l.val < k - (d + 1)
            · exact Or.inr ⟨⟨l.val, hlt⟩, by simp [w0, hlt]⟩
            · exfalso
              have hleq : (⟨l.val, by omega⟩ : Fin k) = bBit := Fin.ext (by dsimp [bBit]; omega)
              apply hne
              simp [w0, hlt, ← hleq]
          · exact Or.inl ⟨h, fun l => by simpa [w1, l.isLt] using hh ⟨l.val, by omega⟩, rfl⟩
          · by_cases hlt : l.val < k - (d + 1)
            · exact Or.inr ⟨⟨l.val, hlt⟩, by simp [w1, hlt]⟩
            · exfalso
              have hleq : (⟨l.val, by omega⟩ : Fin k) = bBit := Fin.ext (by dsimp [bBit]; omega)
              apply hne
              simp [w1, hlt, ← hleq]
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      refine ⟨(cs0 ++ cs1) ++ [treeClause (d + 1) hd w], ?_,
        (hd0.append hd1').append (IsClauseDerivation.singleton hstep), by simp⟩
      simp only [List.length_append, List.length_singleton]
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
  obtain ⟨cs, hlen, hd, hmem⟩ :=
    htree k le_rfl (fun l => False.elim (by have := l.isLt; omega))
  have hroot : treeClause k le_rfl (fun l => False.elim (by have := l.isLt; omega)) =
      (univ.image fun h : Fin (2 ^ k) => (u h, true)) := by
    ext lit
    simp only [treeClause, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨h, -, rfl⟩ | ⟨l, _⟩)
      · exact ⟨h, rfl⟩
      · exact absurd l.isLt (by omega)
    · rintro ⟨h, rfl⟩
      exact Or.inl ⟨h, fun l => absurd l.isLt (by omega), rfl⟩
  rw [hroot] at hmem
  exact ⟨cs, hlen.trans (Nat.sub_le _ _), hd, hmem⟩

/-- Binary-to-unary encoding plus Cook's `PHP` proof gives `sizeER (bphpPow k) ≤ 40 * (2^k)^4`. -/
theorem sizeER_bphpPow_le {k : ℕ} (hk : 1 ≤ k) :
    sizeER (bphpPow k) ≤ ((40 * (2 ^ k) ^ 4 : ℕ) : ℕ∞) := by
  by_cases hk1 : k = 1
  · subst hk1; exact sizeER_bphpPow_one
  have hk2 : 2 ≤ k := by omega
  set N := 2 ^ k
  have hN4 : 4 ≤ N := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have h2k_le_N : 2 * k ≤ N := by
    have haux : ∀ n, 2 ≤ n → 2 * n ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hn
        by_cases hn2 : n < 2
        · have : n = 1 := by omega
          subst this; norm_num
        · have := ih (by omega)
          rw [pow_succ]; omega
    exact haux k hk2
  let holeOfNat (h : Fin N) : Fin k → Bool := fun l => Nat.testBit h.val l.val
  have hhole_inj : Function.Injective holeOfNat := by
    intro h₁ h₂ heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : h₁.val < 2 ^ i := lt_of_lt_of_le h₁.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega))
      have h2 : h₂.val < 2 ^ i := lt_of_lt_of_le h₂.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hhole_surj : Function.Surjective holeOfNat := by
    have hcard : Fintype.card (Fin N) = Fintype.card (Fin k → Bool) := by
      rw [Fintype.card_fin, Fintype.card_pi]; simp [N]
    exact (Fintype.bijective_iff_injective_and_card holeOfNat).mpr ⟨hhole_inj, hcard⟩ |>.2
  let M : ℕ := (N + 1) * k
  have hbphp_lt_M : ∀ (x : Fin (N + 1)) (l : Fin k), bphpVar k x l < M := fun x l =>
    bphpVar_lt k x l
  let eVar (x : Fin (N + 1)) (h : Fin N) (r : Fin (k - 1)) : ℕ :=
    M + (x.val * N + h.val) * (k - 1) + r.val
  have heVar_ge : ∀ x h r, M ≤ eVar x h r := fun _ _ _ => by dsimp [eVar]; omega
  have heVar_inj : ∀ x₁ h₁ r₁ x₂ h₂ r₂,
      eVar x₁ h₁ r₁ = eVar x₂ h₂ r₂ → x₁ = x₂ ∧ h₁ = h₂ ∧ r₁ = r₂ := by
    intro x₁ h₁ r₁ x₂ h₂ r₂ heq
    have hk1pos : 0 < k - 1 := by omega
    have hNpos : 0 < N := by omega
    have h1 : (x₁.val * N + h₁.val) * (k - 1) + r₁.val =
        (x₂.val * N + h₂.val) * (k - 1) + r₂.val := by dsimp [eVar] at heq; omega
    have hr : r₁.val = r₂.val := by
      have hm1 := Nat.mul_add_mod_self_right (x₁.val * N + h₁.val) (k - 1) r₁.val
      have hm2 := Nat.mul_add_mod_self_right (x₂.val * N + h₂.val) (k - 1) r₂.val
      rw [Nat.mod_eq_of_lt r₁.isLt] at hm1
      rw [Nat.mod_eq_of_lt r₂.isLt] at hm2
      rw [← hm1, ← hm2, h1]
    have hxh : x₁.val * N + h₁.val = x₂.val * N + h₂.val := by
      have hd1 : ((x₁.val * N + h₁.val) * (k - 1) + r₁.val) / (k - 1) = x₁.val * N + h₁.val := by
        rw [mul_comm _ (k - 1), Nat.mul_add_div hk1pos, Nat.div_eq_of_lt r₁.isLt, Nat.add_zero]
      have hd2 : ((x₂.val * N + h₂.val) * (k - 1) + r₂.val) / (k - 1) = x₂.val * N + h₂.val := by
        rw [mul_comm _ (k - 1), Nat.mul_add_div hk1pos, Nat.div_eq_of_lt r₂.isLt, Nat.add_zero]
      rw [← hd1, ← hd2, h1]
    have hh : h₁.val = h₂.val := by
      have hm1 := Nat.mul_add_mod_self_right x₁.val N h₁.val
      have hm2 := Nat.mul_add_mod_self_right x₂.val N h₂.val
      rw [Nat.mod_eq_of_lt h₁.isLt] at hm1
      rw [Nat.mod_eq_of_lt h₂.isLt] at hm2
      rw [← hm1, ← hm2, hxh]
    have hx : x₁.val = x₂.val := by
      have hd1 : (x₁.val * N + h₁.val) / N = x₁.val := by
        rw [mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt h₁.isLt, Nat.add_zero]
      have hd2 : (x₂.val * N + h₂.val) / N = x₂.val := by
        rw [mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt h₂.isLt, Nat.add_zero]
      rw [← hd1, ← hd2, hxh]
    exact ⟨Fin.ext hx, Fin.ext hh, Fin.ext hr⟩
  let uLit (x : Fin (N + 1)) (h : Fin N) (r : Fin k) : Literal ℕ :=
    if hr : r.val = 0 then (bphpVar k x ⟨0, by omega⟩, holeOfNat h ⟨0, by omega⟩)
    else (eVar x h ⟨r.val - 1, by omega⟩, true)
  let extTriples := (List.finRange (k - 1)).flatMap fun r =>
    (List.finRange (N + 1)).flatMap fun x =>
      (List.finRange N).map fun h => (r, x, h)
  have hextTriples_len : extTriples.length = (k - 1) * ((N + 1) * N) := by
    simp [extTriples, List.length_flatMap]
  have hextTriples_nd : extTriples.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ =>
        (List.nodup_finRange N).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2), ?_⟩
      refine (List.nodup_finRange (N + 1)).imp fun {x₁ x₂} hne => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro t h₁ h₂
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, -, heq⟩ := List.mem_map.mp h₂
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · refine (List.nodup_finRange (k - 1)).imp fun {r₁ r₂} hne => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro t h₁ h₂
      obtain ⟨_, -, h₁'⟩ := List.mem_flatMap.mp h₁
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h₁'
      obtain ⟨_, -, h₂'⟩ := List.mem_flatMap.mp h₂
      obtain ⟨_, -, heq⟩ := List.mem_map.mp h₂'
      exact hne (Prod.mk.inj heq).1.symm
  let extItems : List (ℕ × Literal ℕ × Literal ℕ) :=
    extTriples.map fun t =>
      (eVar t.2.1 t.2.2 t.1,
       uLit t.2.1 t.2.2 ⟨t.1.val, by omega⟩,
       (bphpVar k t.2.1 ⟨t.1.val + 1, by omega⟩, holeOfNat t.2.2 ⟨t.1.val + 1, by omega⟩))
  have hextItems_nd : (extItems.map Prod.fst).Nodup := by
    rw [List.map_map]
    exact hextTriples_nd.map fun t₁ t₂ h => by
      obtain ⟨hx, hh, hr⟩ := heVar_inj t₁.2.1 t₁.2.2 t₁.1 t₂.2.1 t₂.2.2 t₂.1 h
      exact Prod.ext hr (Prod.ext hx hh)
  have hr_mono : ∀ (i j : ℕ) (hi : i < extTriples.length) (hj : j < extTriples.length),
      j < i → extTriples[j].1.val ≤ extTriples[i].1.val := by
    have hpair_r : extTriples.Pairwise fun a b => a.1.val ≤ b.1.val := by
      rw [List.pairwise_flatMap]
      refine ⟨fun r _ => ?_, ?_⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun x _ => ?_, ?_⟩
        · rw [List.pairwise_map]
          exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_lt_finRange N)
        · refine List.Pairwise.imp (fun _ => fun a ha b hb => ?_)
            (List.pairwise_lt_finRange (N + 1))
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
          exact le_rfl
      · refine List.Pairwise.imp (fun hlt => fun a ha b hb => ?_)
          (List.pairwise_lt_finRange (k - 1))
        obtain ⟨_, -, ha'⟩ := List.mem_flatMap.mp ha
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨_, -, hb'⟩ := List.mem_flatMap.mp hb
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb'
        exact Nat.le_of_lt hlt
    intro i j hi hj hji
    exact (List.pairwise_iff_getElem.mp hpair_r) j i hj hi hji
  have hextItems_prior : ∀ (i j : ℕ) (hi : i < extItems.length) (hj : j < extItems.length),
      j < i → extItems[i].1 ≠ extItems[j].2.1.1 ∧ extItems[i].1 ≠ extItems[j].2.2.1 := by
    intro i j hi hj hji
    have hi' : i < extTriples.length := by simpa [extItems] using hi
    have hj' : j < extTriples.length := by simpa [extItems] using hj
    have hle := hr_mono i j hi' hj' hji
    simp only [extItems, List.getElem_map]
    refine ⟨?_, ?_⟩
    · dsimp [uLit]
      split_ifs with h0
      · have := hbphp_lt_M extTriples[j].2.1 ⟨0, by omega⟩
        have := heVar_ge extTriples[i].2.1 extTriples[i].2.2 extTriples[i].1
        omega
      · intro heq
        obtain ⟨-, -, hr_eq⟩ := heVar_inj _ _ _ _ _ _ heq
        have := congrArg Fin.val hr_eq
        dsimp at this; omega
    · have := hbphp_lt_M extTriples[j].2.1 ⟨extTriples[j].1.val + 1, by omega⟩
      have := heVar_ge extTriples[i].2.1 extTriples[i].2.2 extTriples[i].1
      omega
  obtain ⟨steps_enc, Λ_enc, hext_enc, hcard_enc, hsub_enc, -⟩ :=
    build_fresh_extensions_rev extItems hextItems_nd
      (fun it hit hΦ => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hit
        rw [varsFormula_bphpPow hk, mem_range] at hΦ
        have := heVar_ge t.2.1 t.2.2 t.1
        have hM_eq : (2 ^ k + 1) * k = M := rfl
        omega)
      (fun it hit => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hit
        dsimp [uLit]
        split_ifs with h0
        · have := hbphp_lt_M t.2.1 ⟨0, by omega⟩; have := heVar_ge t.2.1 t.2.2 t.1; omega
        · intro heq
          obtain ⟨-, -, hr_eq⟩ := heVar_inj _ _ _ _ _ _ heq
          have := congrArg Fin.val hr_eq; dsimp at this h0; omega)
      (fun it hit => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hit
        have := hbphp_lt_M t.2.1 ⟨t.1.val + 1, by omega⟩
        have := heVar_ge t.2.1 t.2.2 t.1; dsimp only; omega)
      (fun it hit => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hit
        intro heq
        have hf := congrArg Prod.fst heq
        dsimp [uLit, Std.Sat.Literal.negate] at hf
        split_ifs at hf with h0
        · have := congrArg Fin.val (bphpVar_inj hf).2; simp at this
        · have := hbphp_lt_M t.2.1 ⟨t.1.val + 1, by omega⟩
          have := heVar_ge t.2.1 t.2.2 ⟨t.1.val - 1, by omega⟩; omega)
      hextItems_prior
  set Φ_enc := bphpPow k ∪ Λ_enc
  have hext_in : ∀ (x : Fin (N + 1)) (h : Fin N) (r : Fin (k - 1)),
      extensionClauses (eVar x h r) (uLit x h ⟨r.val, by omega⟩)
        (bphpVar k x ⟨r.val + 1, by omega⟩, holeOfNat h ⟨r.val + 1, by omega⟩) ⊆ Φ_enc := by
    intro x h r
    have ht : (r, x, h) ∈ extTriples := List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
      List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩⟩
    exact (hsub_enc _ (List.mem_map.mpr ⟨(r, x, h), ht, rfl⟩)).trans subset_union_right
  let rLast : Fin (k - 1) := ⟨k - 2, by omega⟩
  let G : PHPGrid N := {
    lit := fun x h => (eVar x h rLast, true)
    var_inj := fun x₁ h₁ x₂ h₂ heq => by
      obtain ⟨hx, hh, -⟩ := heVar_inj x₁ h₁ rLast x₂ h₂ rLast heq
      exact ⟨hx, hh⟩
  }
  let xhPairs := (List.finRange (N + 1)).flatMap fun x => (List.finRange N).map fun h => (x, h)
  have hxh_len : xhPairs.length = (N + 1) * N := by
    simp [xhPairs, List.length_flatMap]
  have hderive_bits : ∀ p ∈ xhPairs,
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ 2 * (k - 1) ∧ IsClauseDerivation IsResStep Φ_enc cs ∧
          ∀ l : Fin k, {(eVar p.1 p.2 rLast, false), (bphpVar k p.1 l, holeOfNat p.2 l)} ∈
            Φ_enc ∪ cs.toFinset := by
    rintro ⟨x, h⟩ _
    have hdown : ∀ (d : ℕ) (hd : d ≤ k - 2),
        ∃ cs : List (Finset (Literal ℕ)),
          cs.length ≤ 2 * d ∧ IsClauseDerivation IsResStep Φ_enc cs ∧
            {(eVar x h rLast, false), uLit x h ⟨k - 2 - d, by omega⟩} ∈ Φ_enc ∪ cs.toFinset ∧
            ∀ (l : Fin k), k - 1 - d ≤ l.val →
              {(eVar x h rLast, false), (bphpVar k x l, holeOfNat h l)} ∈ Φ_enc ∪ cs.toFinset := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_, ?_⟩
        · simpa [rLast] using hext_in x h rLast (mem_extensionClauses.mpr (Or.inl rfl))
        · intro l hl
          have hleq : l = ⟨k - 2 + 1, by omega⟩ := Fin.ext (by have := l.isLt; dsimp; omega)
          rw [hleq]
          simpa [rLast] using hext_in x h rLast (mem_extensionClauses.mpr (Or.inr (Or.inl rfl)))
      | succ d ih =>
        intro hd
        obtain ⟨cs, hlen, hder, hlink, hbits⟩ := ih (by omega)
        set rCur : Fin (k - 1) := ⟨k - 2 - (d + 1), by omega⟩
        have hprev_eq : uLit x h ⟨k - 2 - d, by omega⟩ = (eVar x h rCur, true) := by
          simp only [uLit, rCur]
          have hne0 : k - 2 - d ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 2
        rw [hprev_eq] at hlink
        have hne_rr : eVar x h rLast ≠ eVar x h rCur := fun heq => by
          obtain ⟨-, -, hr⟩ := heVar_inj _ _ _ _ _ _ heq
          have := congrArg Fin.val hr; dsimp [rLast, rCur] at this; omega
        have hA : {(eVar x h rCur, false), uLit x h ⟨rCur.val, by omega⟩} ∈ Φ_enc :=
          hext_in x h rCur (mem_extensionClauses.mpr (Or.inl rfl))
        have hB : {(eVar x h rCur, false),
            (bphpVar k x ⟨rCur.val + 1, by omega⟩, holeOfNat h ⟨rCur.val + 1, by omega⟩)} ∈
            Φ_enc :=
          hext_in x h rCur (mem_extensionClauses.mpr (Or.inr (Or.inl rfl)))
        let C_next : Finset (Literal ℕ) :=
          {(eVar x h rLast, false), uLit x h ⟨k - 2 - (d + 1), by omega⟩}
        let C_bit : Finset (Literal ℕ) :=
          {(eVar x h rLast, false),
           (bphpVar k x ⟨rCur.val + 1, by omega⟩, holeOfNat h ⟨rCur.val + 1, by omega⟩)}
        have hne_u_last : eVar x h rLast ≠ (uLit x h ⟨rCur.val, by omega⟩).1 := by
          dsimp [uLit]; split_ifs with h0
          · have := hbphp_lt_M x ⟨0, by omega⟩; have := heVar_ge x h rLast; omega
          · intro heq; obtain ⟨-, -, hr⟩ := heVar_inj _ _ _ _ _ _ heq
            have := congrArg Fin.val hr; dsimp [rLast, rCur] at this; omega
        have hne_u_cur : eVar x h rCur ≠ (uLit x h ⟨rCur.val, by omega⟩).1 := by
          dsimp [uLit]; split_ifs with h0
          · have := hbphp_lt_M x ⟨0, by omega⟩; have := heVar_ge x h rCur; omega
          · intro heq; obtain ⟨-, -, hr⟩ := heVar_inj _ _ _ _ _ _ heq
            have hval := congrArg Fin.val hr
            dsimp at h0 hval; omega
        have hstep1 : IsResStep (Φ_enc ∪ cs.toFinset) C_next := by
          refine isResStep_of_lit (l := (eVar x h rCur, true)) hlink (mem_union_left _ hA)
            (by simp) (by simp [Std.Sat.Literal.negate])
            (isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => by
              simp only [C_next, mem_insert, mem_singleton] at hl₁ hl₂
              rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
              · rfl
              · exact absurd hv hne_u_last
              · exact absurd hv.symm hne_u_last
              · rfl) ?_
          ext l
          simp only [C_next, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase,
            mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨fun h => hne_rr (congrArg Prod.fst h), Or.inl rfl⟩
            · exact Or.inr ⟨fun h => hne_u_cur.symm (congrArg Prod.fst h), Or.inr rfl⟩
          · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact absurd rfl hne
            · exact Or.inr rfl
        have hne_b_last : eVar x h rLast ≠ bphpVar k x ⟨rCur.val + 1, by omega⟩ := by
          have := hbphp_lt_M x ⟨rCur.val + 1, by omega⟩; have := heVar_ge x h rLast; omega
        have hne_b_cur : eVar x h rCur ≠ bphpVar k x ⟨rCur.val + 1, by omega⟩ := by
          have := hbphp_lt_M x ⟨rCur.val + 1, by omega⟩; have := heVar_ge x h rCur; omega
        have hstep2 : IsResStep (Φ_enc ∪ cs.toFinset) C_bit := by
          refine isResStep_of_lit (l := (eVar x h rCur, true)) hlink (mem_union_left _ hB)
            (by simp) (by simp [Std.Sat.Literal.negate])
            (isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => by
              simp only [C_bit, mem_insert, mem_singleton] at hl₁ hl₂
              rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
              · rfl
              · exact absurd hv hne_b_last
              · exact absurd hv.symm hne_b_last
              · rfl) ?_
          ext l
          simp only [C_bit, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase,
            mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨fun h => hne_rr (congrArg Prod.fst h), Or.inl rfl⟩
            · exact Or.inr ⟨fun h => hne_b_cur.symm (congrArg Prod.fst h), Or.inr rfl⟩
          · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact absurd rfl hne
            · exact Or.inr rfl
        have hd_next : IsClauseDerivation IsResStep Φ_enc ((cs ++ [C_next]) ++ [C_bit]) :=
          (hder.append (IsClauseDerivation.singleton hstep1)).append
            (IsClauseDerivation.singleton (hstep2.mono (by
              rw [List.toFinset_append, ← union_assoc]; exact subset_union_left)))
        refine ⟨(cs ++ [C_next]) ++ [C_bit], by simp; omega, hd_next,
          mem_union_right _ (by simp [C_next]), ?_⟩
        intro l hl
        by_cases hgt : k - 1 - d ≤ l.val
        · have hm := hbits l hgt
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rcases mem_union.mp hm with h1 | h1
          · exact mem_union_left _ h1
          · exact mem_union_right _ (mem_union_left _ (mem_union_left _ h1))
        · have hleq : l = ⟨rCur.val + 1, by omega⟩ := Fin.ext (by dsimp [rCur]; omega)
          rw [hleq]
          exact mem_union_right _ (by simp [C_bit])
    obtain ⟨cs, hlen, hder, h0, hbits⟩ := hdown (k - 2) le_rfl
    refine ⟨cs, by omega, hder, fun l => ?_⟩
    by_cases hl0 : l.val = 0
    · have hleq : l = ⟨0, by omega⟩ := Fin.ext hl0
      rw [hleq]
      simpa [uLit, Nat.sub_self] using h0
    · exact hbits l (by omega)
  obtain ⟨csBits, hlenBits, hdBits, hmemBits⟩ := derive_list_bound xhPairs (2 * (k - 1))
    (fun p Ψ => ∀ l : Fin k,
      {(eVar p.1 p.2 rLast, false), (bphpVar k p.1 l, holeOfNat p.2 l)} ∈ Ψ)
    (fun _ hsub h l => hsub (h l)) hderive_bits
  set Φ_bits := Φ_enc ∪ csBits.toFinset
  have hbit_in : ∀ (x : Fin (N + 1)) (h : Fin N) (l : Fin k),
      {(eVar x h rLast, false), (bphpVar k x l, holeOfNat h l)} ∈ Φ_bits := fun x h l =>
    hmemBits (x, h) (List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
      List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩) l
  let xyhTriples := (List.finRange (N + 1)).flatMap fun x =>
    (List.finRange (N + 1)).flatMap fun y =>
      (List.finRange N).map fun h => (x, y, h)
  have hxyh_len : xyhTriples.length = (N + 1) * ((N + 1) * N) := by
    simp [xyhTriples, List.length_flatMap]
  have hderive_holes : ∀ t ∈ xyhTriples,
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ 2 * k ∧ IsClauseDerivation IsResStep Φ_bits cs ∧
          (t.1 ≠ t.2.1 → G.holeClause t.1 t.2.1 t.2.2 ∈ Φ_bits ∪ cs.toFinset) := by
    rintro ⟨x, y, h⟩ _
    by_cases hxy : x = y
    · exact ⟨[], by simp, IsClauseDerivation.nil _ _, fun hne => absurd hxy hne⟩
    · have hbase : bphpClause k x y (holeOfNat h) ∈ Φ_bits :=
        mem_union_left _ (mem_union_left _ (mem_bphpPow.mpr ⟨x, y, hxy, holeOfNat h, rfl⟩))
      let Sy := ((List.finRange k).map fun l => (bphpVar k y l, !holeOfNat h l)).toFinset
      have hbase_eq :
          Sy ∪ ((List.finRange k).map fun l => (bphpVar k x l, !holeOfNat h l)).toFinset =
          bphpClause k x y (holeOfNat h) := by
        ext lit
        simp only [Sy, mem_bphpClause, mem_union, List.mem_toFinset, List.mem_map,
          List.mem_finRange, true_and]
        exact or_comm
      have helim_x := derive_elim_list (List.finRange k) Sy
        (fun l => (bphpVar k x l, !holeOfNat h l))
        (fun _ => {(eVar x h rLast, false)})
        (by
          rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
          intro l₁ _ l₂ _ heq; exact (bphpVar_inj heq).2)
        (fun l _ hv => by
          obtain ⟨b, hb⟩ := mem_varsClause.mp hv
          obtain ⟨l', -, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
          exact hxy (bphpVar_inj (congrArg Prod.fst heq)).1.symm)
        (fun l _ _ _ hv => by
          obtain ⟨b, hb⟩ := mem_varsClause.mp hv
          have := congrArg Prod.fst (mem_singleton.mp hb)
          have := hbphp_lt_M x l; have := heVar_ge x h rLast; omega)
        (by
          refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
          simp only [Sy, mem_union, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
            mem_biUnion, mem_singleton] at hl₁ hl₂
          rcases hl₁ with ⟨l₁, rfl⟩ | ⟨-, rfl⟩ <;> rcases hl₂ with ⟨l₂, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨-, hl⟩ := bphpVar_inj hv; subst hl; rfl
          · have := hbphp_lt_M y l₁; have := heVar_ge x h rLast; dsimp at hv; omega
          · have := hbphp_lt_M y l₂; have := heVar_ge x h rLast; dsimp at hv; omega
          · rfl)
        (hbase_eq.symm ▸ hbase)
        (fun l _ => by
          have hneg : Std.Sat.Literal.negate (bphpVar k x l, !holeOfNat h l) =
              (bphpVar k x l, holeOfNat h l) := by
            simp [Std.Sat.Literal.negate]
          rw [hneg, Finset.pair_comm]
          exact hbit_in x h l)
      obtain ⟨csx, hlenx, hdx, hmemx⟩ := helim_x
      have hmid_eq : Sy ∪ (List.finRange k).toFinset.biUnion (fun _ => {(eVar x h rLast, false)}) =
          {(eVar x h rLast, false)} ∪ Sy := by
        ext lit
        simp only [mem_union, mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and,
          mem_singleton]
        constructor
        · rintro (h1 | ⟨_, rfl⟩)
          · exact Or.inr h1
          · exact Or.inl rfl
        · rintro (rfl | h1)
          · exact Or.inr ⟨⟨0, hk⟩, rfl⟩
          · exact Or.inl h1
      rw [hmid_eq] at hmemx
      have helim_y := derive_elim_list (List.finRange k)
        ({(eVar x h rLast, false)} : Finset (Literal ℕ))
        (fun l => (bphpVar k y l, !holeOfNat h l))
        (fun _ => {(eVar y h rLast, false)})
        (by
          rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
          intro l₁ _ l₂ _ heq; exact (bphpVar_inj heq).2)
        (fun l _ hv => by
          obtain ⟨b, hb⟩ := mem_varsClause.mp hv
          have := congrArg Prod.fst (mem_singleton.mp hb)
          have := hbphp_lt_M y l; have := heVar_ge x h rLast; omega)
        (fun l _ _ _ hv => by
          obtain ⟨b, hb⟩ := mem_varsClause.mp hv
          have := congrArg Prod.fst (mem_singleton.mp hb)
          have := hbphp_lt_M y l; have := heVar_ge y h rLast; omega)
        (by
          refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
          simp only [mem_union, mem_singleton, mem_biUnion, List.mem_toFinset, List.mem_finRange,
            true_and] at hl₁ hl₂
          rcases hl₁ with rfl | ⟨-, rfl⟩ <;> rcases hl₂ with rfl | ⟨-, rfl⟩
          · rfl
          · exact absurd (heVar_inj _ _ _ _ _ _ hv).1 hxy
          · exact absurd (heVar_inj _ _ _ _ _ _ hv).1.symm hxy
          · rfl)
        hmemx
        (fun l _ => by
          have hneg : Std.Sat.Literal.negate (bphpVar k y l, !holeOfNat h l) =
              (bphpVar k y l, holeOfNat h l) := by
            simp [Std.Sat.Literal.negate]
          rw [hneg, Finset.pair_comm]
          exact mem_union_left _ (hbit_in y h l))
      obtain ⟨csy, hleny, hdy, hmemy⟩ := helim_y
      have hfin_eq : ({(eVar x h rLast, false)} : Finset (Literal ℕ)) ∪
          (List.finRange k).toFinset.biUnion (fun _ => {(eVar y h rLast, false)}) =
          G.holeClause x y h := by
        ext lit
        simp only [G.mem_holeClause, G, Std.Sat.Literal.negate, Bool.not_true, mem_union,
          mem_singleton, mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and]
        constructor
        · rintro (rfl | ⟨_, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨0, hk⟩, rfl⟩
      rw [hfin_eq] at hmemy
      refine ⟨csx ++ csy, ?_, hdx.append hdy, fun _ => ?_⟩
      · simp only [List.length_append]
        simp only [List.length_finRange] at hlenx hleny
        omega
      · simpa [List.toFinset_append, union_assoc] using hmemy
  obtain ⟨csHoles, hlenHoles, hdHoles, hmemHoles⟩ := derive_list_bound xyhTriples (2 * k)
    (fun t Ψ => t.1 ≠ t.2.1 → G.holeClause t.1 t.2.1 t.2.2 ∈ Ψ)
    (fun _ hsub h hne => hsub (h hne)) hderive_holes
  let Dclause (x : Fin (N + 1)) (h : Fin N) : Finset (Literal ℕ) :=
    insert (eVar x h rLast, true) (univ.image fun l : Fin k => (bphpVar k x l, !holeOfNat h l))
  have hderive_D : ∀ p ∈ xhPairs,
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ k - 2 ∧ IsClauseDerivation IsResStep Φ_enc cs ∧
          Dclause p.1 p.2 ∈ Φ_enc ∪ cs.toFinset := by
    rintro ⟨x, h⟩ _
    have hup : ∀ (r : ℕ) (hr : r < k - 1),
        ∃ cs : List (Finset (Literal ℕ)),
          cs.length ≤ r ∧ IsClauseDerivation IsResStep Φ_enc cs ∧
            insert (eVar x h ⟨r, hr⟩, true)
              ((univ.filter fun l : Fin k => l.val ≤ r + 1).image
                fun l => (bphpVar k x l, !holeOfNat h l)) ∈ Φ_enc ∪ cs.toFinset := by
      intro r
      induction r with
      | zero =>
        intro hr
        refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_⟩
        have hC := hext_in x h ⟨0, hr⟩ (mem_extensionClauses.mpr (Or.inr (Or.inr rfl)))
        have heq : insert (eVar x h ⟨0, hr⟩, true)
            ((univ.filter fun l : Fin k => l.val ≤ 1).image
              fun l => (bphpVar k x l, !holeOfNat h l)) =
            {(eVar x h ⟨0, hr⟩, true),
             (uLit x h ⟨0, by omega⟩).negate,
             Std.Sat.Literal.negate (bphpVar k x ⟨1, by omega⟩, holeOfNat h ⟨1, by omega⟩)} := by
          ext lit
          simp only [uLit, ↓reduceDIte, Std.Sat.Literal.negate, mem_insert, mem_image, mem_filter,
            mem_univ, true_and, mem_singleton]
          constructor
          · rintro (rfl | ⟨l, hl, rfl⟩)
            · exact Or.inl rfl
            · have : l.val = 0 ∨ l.val = 1 := by omega
              rcases this with h0 | h1
              · have hleq : l = ⟨0, by omega⟩ := Fin.ext h0
                rw [hleq]; exact Or.inr (Or.inl rfl)
              · have hleq : l = ⟨1, by omega⟩ := Fin.ext h1
                rw [hleq]; exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
            · exact Or.inr ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩
        simpa [heq] using hC
      | succ r ih =>
        intro hr
        obtain ⟨cs, hlen, hder, hprev⟩ := ih (by omega)
        have hC := hext_in x h ⟨r + 1, hr⟩ (mem_extensionClauses.mpr (Or.inr (Or.inr rfl)))
        have hu_eq : uLit x h ⟨r + 1, by omega⟩ = (eVar x h ⟨r, by omega⟩, true) := by
          simp [uLit]
        rw [hu_eq] at hC
        let R_next : Finset (Literal ℕ) :=
          insert (eVar x h ⟨r + 1, hr⟩, true)
            ((univ.filter fun l : Fin k => l.val ≤ r + 2).image
              fun l => (bphpVar k x l, !holeOfNat h l))
        have hne_rr : eVar x h ⟨r + 1, hr⟩ ≠ eVar x h ⟨r, by omega⟩ := fun heq => by
          obtain ⟨-, -, hreq⟩ := heVar_inj _ _ _ _ _ _ heq
          have := congrArg Fin.val hreq; dsimp at this; omega
        have hstep : IsResStep (Φ_enc ∪ cs.toFinset) R_next := by
          refine isResStep_of_lit (l := (eVar x h ⟨r, by omega⟩, true))
            hprev (mem_union_left _ hC) (mem_insert_self _ _) (by simp [Std.Sat.Literal.negate])
            (isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => by
              simp only [R_next, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hl₁ hl₂
              rcases hl₁ with rfl | ⟨l₁, -, rfl⟩ <;> rcases hl₂ with rfl | ⟨l₂, -, rfl⟩
              · rfl
              · have := hbphp_lt_M x l₂; have := heVar_ge x h ⟨r + 1, hr⟩; dsimp at hv; omega
              · have := hbphp_lt_M x l₁; have := heVar_ge x h ⟨r + 1, hr⟩; dsimp at hv; omega
              · obtain ⟨-, hl⟩ := bphpVar_inj hv; subst hl; rfl) ?_
          ext lit
          simp only [R_next, Std.Sat.Literal.negate, Bool.not_true, mem_insert, mem_image,
            mem_filter, mem_univ, true_and, mem_union, mem_erase, mem_singleton]
          constructor
          · rintro (rfl | ⟨l, hl, rfl⟩)
            · exact Or.inr ⟨fun h => hne_rr (congrArg Prod.fst h), Or.inl rfl⟩
            · by_cases hle : l.val ≤ r + 1
              · refine Or.inl ⟨fun heq => ?_, Or.inr ⟨l, hle, rfl⟩⟩
                have := hbphp_lt_M x l; have := heVar_ge x h ⟨r, by omega⟩
                have := congrArg Prod.fst heq; dsimp at this; omega
              · have hleq : l = ⟨r + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hleq]
                refine Or.inr ⟨fun heq => ?_, Or.inr (Or.inr rfl)⟩
                have := hbphp_lt_M x ⟨r + 2, by omega⟩; have := heVar_ge x h ⟨r, by omega⟩
                have := congrArg Prod.fst heq; dsimp at this; omega
          · rintro (⟨hne, rfl | ⟨l, hl, rfl⟩⟩ | ⟨hne, rfl | rfl | rfl⟩)
            · exact absurd rfl hne
            · exact Or.inr ⟨l, by omega, rfl⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr ⟨⟨r + 2, by omega⟩, by dsimp; omega, rfl⟩
        exact ⟨cs ++ [R_next], by simp; omega,
          hder.append (IsClauseDerivation.singleton hstep),
          mem_union_right _ (by simp [R_next])⟩
    obtain ⟨cs, hlen, hder, hmem⟩ := hup (k - 2) (by omega)
    have hD_eq : insert (eVar x h ⟨k - 2, by omega⟩, true)
        ((univ.filter fun l : Fin k => l.val ≤ k - 2 + 1).image
          fun l => (bphpVar k x l, !holeOfNat h l)) = Dclause x h := by
      ext lit
      simp only [Dclause, rLast, mem_insert, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨l, -, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨l, rfl⟩
      · rintro (rfl | ⟨l, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨l, by have := l.isLt; omega, rfl⟩
    rw [hD_eq] at hmem
    exact ⟨cs, hlen, hder, hmem⟩
  obtain ⟨csD, hlenD, hdD, hmemD⟩ := derive_list_bound xhPairs (k - 2)
    (fun p Ψ => Dclause p.1 p.2 ∈ Ψ) (fun _ hsub h => hsub h) hderive_D
  set Φ_D := Φ_enc ∪ csD.toFinset
  have hderive_pigeons : ∀ x ∈ List.finRange (N + 1),
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ N ∧ IsClauseDerivation IsResStep Φ_D cs ∧
          G.pigeonClause x ∈ Φ_D ∪ cs.toFinset := by
    intro x _
    obtain ⟨cs, hlen, hd, hmem⟩ := derive_bphp_pigeon_tree x holeOfNat hhole_inj hhole_surj
      (fun h => eVar x h rLast) (fun h => heVar_ge x h rLast)
      (fun h => hmemD (x, h) (List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
        List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩))
    have hpeq : (univ.image fun h : Fin N => (eVar x h rLast, true)) = G.pigeonClause x := by
      ext lit
      simp only [G.mem_pigeonClause, G, mem_image, mem_univ, true_and]
    rw [hpeq] at hmem
    exact ⟨cs, hlen, hd, hmem⟩
  obtain ⟨csPigs, hlenPigs, hdPigs, hmemPigs⟩ := derive_list_bound (List.finRange (N + 1)) N
    (fun x Ψ => G.pigeonClause x ∈ Ψ) (fun _ hsub h => hsub h) hderive_pigeons
  have hdHoles_enc : IsClauseDerivation IsResStep Φ_enc (csBits ++ csHoles) :=
    hdBits.append hdHoles
  have hdD' : IsClauseDerivation IsResStep (Φ_enc ∪ (csBits ++ csHoles).toFinset) csD :=
    hdD.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
  have hdPigs' : IsClauseDerivation IsResStep
      (Φ_enc ∪ ((csBits ++ csHoles) ++ csD).toFinset) csPigs :=
    hdPigs.mono_axioms (fun hsub h => h.mono hsub) (by
      intro C hC
      simp only [Φ_D, List.toFinset_append, mem_union] at hC ⊢
      rcases hC with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
  let cs_enc := ((csBits ++ csHoles) ++ csD) ++ csPigs
  have hd_enc : IsClauseDerivation IsResStep Φ_enc cs_enc :=
    (hdHoles_enc.append hdD').append hdPigs'
  set Φ_php := Φ_enc ∪ cs_enc.toFinset
  have hG_php : G.HasClauses Φ_php := by
    refine PHPGrid.hasClauses_iff.mpr ⟨fun x => ?_, fun x y hxy h => ?_⟩
    · have hx := hmemPigs x (List.mem_finRange x)
      simp only [Φ_php, cs_enc, Φ_D, List.toFinset_append, mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    · have ht : (x, y, h) ∈ xyhTriples := List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
        List.mem_flatMap.mpr ⟨y, List.mem_finRange y,
          List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩⟩
      have hh := hmemHoles (x, y, h) ht hxy
      simp only [Φ_php, cs_enc, Φ_bits, List.toFinset_append, mem_union] at hh ⊢
      rcases hh with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  obtain ⟨steps_cook, Λ_cook, cs_cook, hext_cook, hd_cook, hbot_cook, hcard_cook, hlen_cook⟩ :=
    cook_php_er N (by omega) Φ_php G hG_php
  have hext_cook_on_enc : IsExtensionSeq Φ_enc steps_cook Λ_cook := by
    have hsub : Φ_enc ⊆ Φ_php := subset_union_left
    clear hG_php hd_cook hbot_cook hcard_cook hlen_cook hd_enc
    induction hext_cook with
    | nil => exact .nil Φ_enc
    | @cons Λ steps x p q _ hfresh hxp hxq hpq ih_ext =>
      have hfresh' : x ∉ varsFormula (Φ_enc ∪ Λ) := fun hv =>
        hfresh (varsFormula_mono (union_subset_union_left hsub) hv)
      exact .cons ih_ext hfresh' hxp hxq hpq
  have hext_total : IsExtensionSeq (bphpPow k) (steps_cook ++ steps_enc) (Λ_enc ∪ Λ_cook) :=
    isExtensionSeq_append hext_enc hext_cook_on_enc
  have hd_enc' : IsClauseDerivation IsResStep (bphpPow k ∪ (Λ_enc ∪ Λ_cook)) cs_enc :=
    hd_enc.mono_axioms (fun hsub h => h.mono hsub) (by
      rw [← union_assoc]; exact subset_union_left)
  have hd_cook' : IsClauseDerivation IsResStep
      ((bphpPow k ∪ (Λ_enc ∪ Λ_cook)) ∪ cs_enc.toFinset) cs_cook :=
    hd_cook.mono_axioms (fun hsub h => h.mono hsub) (by
      intro C hC
      simp only [Φ_php, Φ_enc, mem_union] at hC ⊢
      rcases hC with ((h | h) | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h)))
  have hbot_total : (∅ : Finset (Literal ℕ)) ∈
      (bphpPow k ∪ (Λ_enc ∪ Λ_cook)) ∪ (cs_enc ++ cs_cook).toFinset := by
    simp only [Φ_php, Φ_enc, List.toFinset_append, mem_union] at hbot_cook ⊢
    rcases hbot_cook with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)
  have hER_total : IsERProof (bphpPow k) (Λ_enc ∪ Λ_cook)
      (traceOfClauses (bphpPow k ∪ (Λ_enc ∪ Λ_cook)) (cs_enc ++ cs_cook)) :=
    isERProof_iff.mpr ⟨isExtension_iff.mpr ⟨steps_cook ++ steps_enc, hext_total⟩,
      isResProof_iff.mpr (isClauseProof_traceOfClauses (hd_enc'.append hd_cook') hbot_total)⟩
  refine (sizeER_le_of_proof hER_total).trans (ENat.natCast_le_natCast.mpr ?_)
  rw [traceOfClauses_length]
  have hcard_total : (Λ_enc ∪ Λ_cook).card ≤ Λ_enc.card + Λ_cook.card := Finset.card_union_le _ _
  have hcard_enc' : Λ_enc.card ≤ 3 * ((k - 1) * ((N + 1) * N)) := by
    simpa [extItems, hextTriples_len] using hcard_enc
  have hlen_bits' : csBits.length ≤ (N + 1) * N * (2 * (k - 1)) := by
    rwa [hxh_len] at hlenBits
  have hlen_holes' : csHoles.length ≤ (N + 1) * ((N + 1) * N) * (2 * k) := by
    rwa [hxyh_len] at hlenHoles
  have hlen_D' : csD.length ≤ (N + 1) * N * (k - 2) := by
    rwa [hxh_len] at hlenD
  have hlen_pigs' : csPigs.length ≤ (N + 1) * N := by
    simpa [List.length_finRange] using hlenPigs
  have hcs_len : (cs_enc ++ cs_cook).length =
      csBits.length + csHoles.length + csD.length + csPigs.length + cs_cook.length := by
    simp only [cs_enc, List.length_append]
  have hpoly := bphp_er_arith_bound hN4 h2k_le_N
  omega

/-- Polynomial-size extended resolution refutation of general `BPHP_n` (`n ≥ 2`):
`size_ER(BPHP_n) ≤ 40 * n^4`. -/
theorem sizeER_bphp_le {n : ℕ} (hn : 2 ≤ n) :
    sizeER (bphp n) ≤ ((40 * n ^ 4 : ℕ) : ℕ∞) := by
  have hlog1 : 1 ≤ Nat.log 2 n := by
    have hle := Nat.log_mono_right (b := 2) hn
    have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    omega
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [bphp_eq_bphpPow_log hn]
  exact (sizeER_bphpPow_le hlog1).trans (ENat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hpow_le 4)))

end BPHPER

end Papers.arxiv_2401_11266

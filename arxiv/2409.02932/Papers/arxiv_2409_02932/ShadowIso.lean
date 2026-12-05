module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.Benchmarks
public import PaperLib.KnotTheory.PDCode.RegularIsotopy
public import Papers.arxiv_2409_02932.Defs
public import TauCeti.KnotTheory.PDCode.Trefoil

import Mathlib.Data.Rat.Defs
import TauCeti.KnotTheory.PDCode.Kauffman

/-!
# Knot Types, Vertical Symmetry, and Shadow Isomorphism Transport (`arXiv:2409.02932v1`)

This module defines the knot predicates (`IsTrivialKnot`, `IsTrefoilKnot`, `IsFigureEightKnot`)
and proves their mutual separation under standard Lean axioms, defines vertical reflection symmetry
(`verticalFlip`, `IsVerticallySymmetric`), and proves the general shadow-isomorphism transport
theorems (`IsShadowIso`, `reidemeisterEquiv_of_isShadowIso`, `exists_overPair_of_isShadowIso`,
`reidemeisterEquiv_transport_overPair`).

## Source correspondence

* `main.tex`: Figures `\label{trefoil}` (`IsTrefoilKnot`) and
  `\label{eightknot}` (`IsFigureEightKnot`), plus Section 2 vertical-reflection symmetry and
  diagram-isomorphism transport.

## Formalization Notes

None in this module (the vertical-symmetry repair for `(D1, D2)` vs `(D2, D3)` is proved in
`RemainingCases.lean`).

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv Equiv.Perm

/-! ### Knot type predicates and mutual separation -/

/-- A `PDCode` presents the **trivial knot** (unknot / circle) if it is unoriented Reidemeister
equivalent to `(OrientedPDCode.unknot true).toPDCode`. -/
def IsTrivialKnot {m : ℕ} (D : PDCode m) : Prop :=
  PDCode.ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode

/-- A `PDCode` presents a **trefoil knot** if it is unoriented Reidemeister equivalent to either
the right-handed or left-handed trefoil. -/
def IsTrefoilKnot {m : ℕ} (D : PDCode m) : Prop :=
  PDCode.ReidemeisterEquiv D rightHandedTrefoilPDCode.toPDCode ∨
    PDCode.ReidemeisterEquiv D rightHandedTrefoilPDCode.toPDCode.mirror

/-- A `PDCode` presents the **figure-eight knot** if it is unoriented Reidemeister equivalent to
`OrientedPDCode.figureEightPDCode.toPDCode`. -/
def IsFigureEightKnot {m : ℕ} (D : PDCode m) : Prop :=
  PDCode.ReidemeisterEquiv D OrientedPDCode.figureEightPDCode.toPDCode

theorem isTrivialKnot_def {m : ℕ} (D : PDCode m) :
    IsTrivialKnot D ↔ PDCode.ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := Iff.rfl

theorem isTrefoilKnot_def {m : ℕ} (D : PDCode m) :
    IsTrefoilKnot D ↔ PDCode.ReidemeisterEquiv D rightHandedTrefoilPDCode.toPDCode ∨
      PDCode.ReidemeisterEquiv D rightHandedTrefoilPDCode.toPDCode.mirror := Iff.rfl

theorem isFigureEightKnot_def {m : ℕ} (D : PDCode m) :
    IsFigureEightKnot D ↔
      PDCode.ReidemeisterEquiv D OrientedPDCode.figureEightPDCode.toPDCode := Iff.rfl

theorem IsTrivialKnot.of_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (hDE : PDCode.ReidemeisterEquiv D E) (hE : IsTrivialKnot E) : IsTrivialKnot D :=
  hDE.trans hE

theorem IsTrefoilKnot.of_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (hDE : PDCode.ReidemeisterEquiv D E) (hE : IsTrefoilKnot E) : IsTrefoilKnot D :=
  hE.elim (fun h ↦ Or.inl (hDE.trans h)) (fun h ↦ Or.inr (hDE.trans h))

theorem IsFigureEightKnot.of_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (hDE : PDCode.ReidemeisterEquiv D E) (hE : IsFigureEightKnot E) : IsFigureEightKnot D :=
  hDE.trans hE

private theorem mirror_unknot_toPDCode :
    (OrientedPDCode.unknot true).toPDCode.mirror = (OrientedPDCode.unknot true).toPDCode := by
  apply PDCode.ext <;> simp

@[simp] theorem isTrivialKnot_mirror_iff {m : ℕ} (D : PDCode m) :
    IsTrivialKnot D.mirror ↔ IsTrivialKnot D := by
  rw [isTrivialKnot_def, isTrivialKnot_def]
  nth_rw 1 [← mirror_unknot_toPDCode]
  exact PDCode.reidemeisterEquiv_mirror_iff

@[simp] theorem isTrefoilKnot_mirror_iff {m : ℕ} (D : PDCode m) :
    IsTrefoilKnot D.mirror ↔ IsTrefoilKnot D := by
  rw [isTrefoilKnot_def, isTrefoilKnot_def]
  have h1 : PDCode.ReidemeisterEquiv D.mirror rightHandedTrefoilPDCode.toPDCode ↔
      PDCode.ReidemeisterEquiv D rightHandedTrefoilPDCode.toPDCode.mirror := by
    nth_rw 1 [← PDCode.mirror_mirror rightHandedTrefoilPDCode.toPDCode]
    exact PDCode.reidemeisterEquiv_mirror_iff
  rw [h1, PDCode.reidemeisterEquiv_mirror_iff, or_comm]

@[simp] theorem isFigureEightKnot_mirror_iff {m : ℕ} (D : PDCode m) :
    IsFigureEightKnot D.mirror ↔ IsFigureEightKnot D := by
  rw [isFigureEightKnot_def, isFigureEightKnot_def]
  constructor
  · intro h
    have hmir := h.trans OrientedPDCode.reidemeisterEquiv_toPDCode_figureEightPDCode_mirror
    rw [OrientedPDCode.mirror_toPDCode] at hmir
    exact PDCode.reidemeisterEquiv_mirror_iff.mp hmir
  · intro h
    have hmir := PDCode.reidemeisterEquiv_mirror_iff.mpr h
    rw [← OrientedPDCode.mirror_toPDCode] at hmir
    exact hmir.trans OrientedPDCode.reidemeisterEquiv_toPDCode_figureEightPDCode_mirror.symm

private theorem not_reidemeisterEquiv_rightHandedTrefoil_unknot :
    ¬ PDCode.ReidemeisterEquiv rightHandedTrefoilPDCode.toPDCode
      (OrientedPDCode.unknot true).toPDCode := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_kauffmanBracket_eq
  let a : ℚˣ := Units.mk0 2 (by norm_num)
  have hq := hk (R := ℚ) a
  have hunk : (OrientedPDCode.unknot true).toPDCode.kauffmanBracket a = (1 : ℚ) := by
    rw [PDCode.kauffmanBracket_eq_jonesDelta_pow]
    simp [← OrientedPDCode.card_crossinglessComponents,
      OrientedPDCode.crossinglessComponents_unknot]
  have htref : rightHandedTrefoilPDCode.toPDCode.kauffmanBracket a = (-4111 / 128 : ℚ) := by
    rw [kauffmanBracket_rightHandedTrefoilPDCode]; norm_num [a]
  rw [hunk, htref] at hq
  have ha3 : (((-a ^ 3 : ℚˣ) : ℚ)) = (-8 : ℚ) := by norm_num [a]
  have hk0 : ((((-a ^ 3) ^ k : ℚˣ) : ℚ)) = (-8 : ℚ) ^ k := by
    rw [Units.val_zpow_eq_zpow_val, ha3]
  rw [hk0] at hq
  rcases le_or_gt 0 k with hnonneg | hneg
  · lift k to ℕ using hnonneg with n
    have h128q : ((-8 : ℚ) ^ n) * (-4111 : ℚ) = 128 := by rw [zpow_natCast] at hq; linarith
    have h128 : ((-8 : ℤ) ^ n) * (-4111 : ℤ) = 128 := by exact_mod_cast h128q
    have hd : (4111 : ℤ) ∣ 128 := ⟨-((-8 : ℤ) ^ n), by linarith⟩
    norm_num at hd
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [hn, zpow_neg, zpow_natCast] at hq
    have hne : ((-8 : ℚ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hmul : (-4111 : ℚ) = 128 * ((-8 : ℚ) ^ (n + 1)) := by
      calc (-4111 : ℚ) = 128 * (((-8 : ℚ) ^ (n + 1)) *
          (((-8 : ℚ) ^ (n + 1))⁻¹ * (-4111 / 128))) := by rw [mul_inv_cancel_left₀ hne]; ring
        _ = 128 * ((-8 : ℚ) ^ (n + 1)) := by rw [← hq, mul_one]
    have hz : (-4111 : ℤ) = 128 * ((-8 : ℤ) ^ (n + 1)) := by exact_mod_cast hmul
    have hd : (2 : ℤ) ∣ -4111 := by rw [hz]; exact ⟨64 * ((-8 : ℤ) ^ (n + 1)), by ring⟩
    norm_num at hd

theorem not_trefoil_of_trivial {m : ℕ} {D : PDCode m} (h : IsTrivialKnot D) :
    ¬ IsTrefoilKnot D := by
  rintro (ht | hm)
  · exact not_reidemeisterEquiv_rightHandedTrefoil_unknot (ht.symm.trans h)
  · have hmir := hm.symm.trans h
    nth_rw 1 [← mirror_unknot_toPDCode] at hmir
    exact not_reidemeisterEquiv_rightHandedTrefoil_unknot
      (PDCode.reidemeisterEquiv_mirror_iff.mp hmir)

theorem not_figureEight_of_trivial {m : ℕ} {D : PDCode m} (h : IsTrivialKnot D) :
    ¬ IsFigureEightKnot D := fun hf ↦
  OrientedPDCode.not_reidemeisterEquiv_toPDCode_figureEightPDCode_unknot true (hf.symm.trans h)

open OrientedPDCode in
theorem not_figureEight_of_trefoil {m : ℕ} {D : PDCode m} (h : IsTrefoilKnot D) :
    ¬ IsFigureEightKnot D := fun hf ↦ by
  rcases h with ht | hm
  · exact not_reidemeisterEquiv_toPDCode_figureEightPDCode_rightHandedTrefoilPDCode
      (hf.symm.trans ht)
  · rw [← mirror_toPDCode] at hm
    exact not_reidemeisterEquiv_toPDCode_figureEightPDCode_mirror_rightHandedTrefoilPDCode
      (hf.symm.trans hm)

/-! ### Vertical symmetry of end types -/

/-- Vertical reflection across the horizontal midline sends blade `k` (`0..5`) to `5 - k` and maps
each `EndType` to its vertically reflected `EndType`. -/
@[expose] def verticalFlip : EndType → EndType
  | .A1 => .A1 | .A2 => .A2 | .B1 => .B2 | .B2 => .B1 | .B3 => .B3
  | .C1 => .C5 | .C2 => .C4 | .C3 => .C3 | .C4 => .C2 | .C5 => .C1 | .C6 => .C6
  | .D1 => .D3 | .D2 => .D2 | .D3 => .D1 | .E1 => .E1 | .E2 => .E2

@[simp] theorem verticalFlip_involutive (e : EndType) : verticalFlip (verticalFlip e) = e := by
  cases e <;> rfl

@[simp] theorem verticalFlip_crossingCount (e : EndType) :
    (verticalFlip e).crossingCount = e.crossingCount := by
  cases e <;> rfl

theorem verticalFlip_endMatchingFun (e : EndType) (x : Fin 6) :
    endMatchingFun (verticalFlip e) x.rev = (endMatchingFun e x).rev := by
  cases e <;> fin_cases x <;> decide

@[simp] theorem hasCommonColumn_verticalFlip (L R : EndType) :
    HasCommonColumn (verticalFlip L) (verticalFlip R) ↔ HasCommonColumn L R := by
  cases L <;> cases R <;> decide

/-- Two six-blade diagrams `(L₁, R₁)` and `(L₂, R₂)` are vertically symmetrical iff reflecting
both ends across the horizontal midline maps `(L₁, R₁)` to `(L₂, R₂)`. -/
def IsVerticallySymmetric (L₁ R₁ L₂ R₂ : EndType) : Prop :=
  L₂ = verticalFlip L₁ ∧ R₂ = verticalFlip R₁

theorem isVerticallySymmetric_iff (L₁ R₁ L₂ R₂ : EndType) :
    IsVerticallySymmetric L₁ R₁ L₂ R₂ ↔ L₂ = verticalFlip L₁ ∧ R₂ = verticalFlip R₁ :=
  Iff.rfl

instance instDecidableIsVerticallySymmetric (L₁ R₁ L₂ R₂ : EndType) :
    Decidable (IsVerticallySymmetric L₁ R₁ L₂ R₂) :=
  inferInstanceAs (Decidable (L₂ = verticalFlip L₁ ∧ R₂ = verticalFlip R₁))

/-! ### Shadow isomorphism transport (`relabel` + `rotateCrossing`) -/

private theorem reidemeisterEquiv_rotate_k {n : ℕ} (D : PDCode n) (i : Fin n) :
    ∀ k : ℕ, PDCode.ReidemeisterEquiv D (Nat.iterate (fun E ↦ E.rotateCrossing i) k D)
  | 0 => .refl D
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (reidemeisterEquiv_rotate_k D i k).trans (PDCode.reidemeisterEquiv_rotateCrossing _ i)

private theorem rotate_k_edgePair {n : ℕ} (D : PDCode n) (i : Fin n) :
    ∀ k : ℕ, (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).edgePair = D.edgePair
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', PDCode.rotateCrossing_edgePair, rotate_k_edgePair D i k]

private theorem rotate_k_crossingless {n : ℕ} (D : PDCode n) (i : Fin n) :
    ∀ k : ℕ, (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).crossinglessComponentCount =
      D.crossinglessComponentCount
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', PDCode.rotateCrossing_crossinglessComponentCount,
      rotate_k_crossingless D i k]

private theorem rotate_k_overPair {n : ℕ} (D : PDCode n) (i j : Fin n) :
    ∀ k : ℕ, (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).overPair j =
      if j = i then xor (D.overPair j) (decide (k % 2 = 1)) else D.overPair j
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    by_cases hji : j = i
    · subst hji
      simp only [PDCode.rotateCrossing_overPair_self, rotate_k_overPair D j j k, ↓reduceIte]
      cases D.overPair j <;> rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [hk, Nat.add_mod]
    · simp [rotate_k_overPair D i j k, hji]

private theorem rotate_k_crossing {n : ℕ} (D : PDCode n) (i j : Fin n) :
    ∀ (k : ℕ) (s : Fin 4), (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).crossing j s =
      if j = i then D.crossing j (s + ⟨k % 4, Nat.mod_lt _ (by decide)⟩) else D.crossing j s
  | 0, s => by simp
  | k + 1, s => by
    rw [Function.iterate_succ_apply', PDCode.crossing_apply]
    by_cases hji : j = i
    · subst hji
      rw [PDCode.rotateCrossing_crossing_self, ← PDCode.crossing_apply,
        rotate_k_crossing D j j k (s + 1)]
      simp only [↓reduceIte]
      congr 1; apply Fin.ext; simp only [Fin.val_add, Fin.val_one]; omega
    · rw [PDCode.rotateCrossing_crossing_of_ne _ _ hji, ← PDCode.crossing_apply,
        rotate_k_crossing D i j k s]
      simp only [hji, ↓reduceIte]

private def rotateCrossingsAux {n : ℕ} (rot : Fin n → Fin 4) :
    (k : ℕ) → k ≤ n → PDCode n → PDCode n
  | 0, _, D => D
  | k + 1, hk, D =>
    Nat.iterate (fun E ↦ E.rotateCrossing ⟨k, hk⟩) (rot ⟨k, hk⟩).1
      (rotateCrossingsAux rot k (Nat.le_of_lt hk) D)

private theorem reidemeisterEquiv_rotateCrossingsAux {n : ℕ} (rot : Fin n → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ n) (D : PDCode n),
      PDCode.ReidemeisterEquiv D (rotateCrossingsAux rot k hk D)
  | 0, _, D => .refl D
  | k + 1, hk, D =>
    (reidemeisterEquiv_rotateCrossingsAux rot k (Nat.le_of_lt hk) D).trans
      (reidemeisterEquiv_rotate_k _ ⟨k, hk⟩ (rot ⟨k, hk⟩).1)

private theorem rotateCrossingsAux_edgePair {n : ℕ} (rot : Fin n → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ n) (D : PDCode n), (rotateCrossingsAux rot k hk D).edgePair = D.edgePair
  | 0, _, _ => rfl
  | k + 1, hk, D => by
    rw [rotateCrossingsAux, rotate_k_edgePair, rotateCrossingsAux_edgePair rot k (Nat.le_of_lt hk)]

private theorem rotateCrossingsAux_crossingless {n : ℕ} (rot : Fin n → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ n) (D : PDCode n),
      (rotateCrossingsAux rot k hk D).crossinglessComponentCount = D.crossinglessComponentCount
  | 0, _, _ => rfl
  | k + 1, hk, D => by
    rw [rotateCrossingsAux, rotate_k_crossingless,
      rotateCrossingsAux_crossingless rot k (Nat.le_of_lt hk)]

private theorem rotateCrossingsAux_overPair {n : ℕ} (rot : Fin n → Fin 4)
    (k : ℕ) (hk : k ≤ n) (D : PDCode n) (j : Fin n) :
    (rotateCrossingsAux rot k hk D).overPair j =
      if j.1 < k then xor (D.overPair j) (decide ((rot j).1 % 2 = 1)) else D.overPair j := by
  induction k with
  | zero => simp [rotateCrossingsAux]
  | succ k ih =>
    rw [rotateCrossingsAux, rotate_k_overPair, ih (Nat.le_of_lt hk)]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simp
    · have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
      have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
      simp [hjk, hiff]

private theorem rotateCrossingsAux_crossing {n : ℕ} (rot : Fin n → Fin 4)
    (k : ℕ) (hk : k ≤ n) (D : PDCode n) (j : Fin n) (s : Fin 4) :
    (rotateCrossingsAux rot k hk D).crossing j s =
      if j.1 < k then D.crossing j (s + rot j) else D.crossing j s := by
  induction k generalizing s with
  | zero => simp [rotateCrossingsAux]
  | succ k ih =>
    rw [rotateCrossingsAux, rotate_k_crossing]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simp only [↓reduceIte, ih (Nat.le_of_lt hk), Nat.lt_irrefl, Nat.lt_succ_self]
      congr 1; apply Fin.ext
      simp only [Fin.val_add]
      omega
    · have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
      have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
      simp only [hjk, ↓reduceIte, hiff]
      exact ih (Nat.le_of_lt hk) s

/-- Shadow isomorphism condition relating diagrams `D : PDCode n` and `E : PDCode m` along a
crossing bijection `cross : Fin n ≃ Fin m` and slot shift `r : Fin n → Fin 4` (sending slot
`(i, s)` in `D` to `(cross i, s + r i)` in `E`). -/
@[expose] def IsShadowIso {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (r : Fin n → Fin 4) : Prop :=
  D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
  D.crossinglessComponentCount = E.crossinglessComponentCount ∧
  ∀ (i : Fin n) (s : Fin 4),
    let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
    E.edgePair.val (slotFin m (cross i, s + r i)) = slotFin m (cross j.1, j.2 + r j.1)

theorem isShadowIso_iff {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (r : Fin n → Fin 4) :
    IsShadowIso D E cross r ↔
      D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
      D.crossinglessComponentCount = E.crossinglessComponentCount ∧
      ∀ (i : Fin n) (s : Fin 4),
        let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
        E.edgePair.val (slotFin m (cross i, s + r i)) = slotFin m (cross j.1, j.2 + r j.1) :=
  Iff.rfl

instance instDecidableIsShadowIso {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (r : Fin n → Fin 4) : Decidable (IsShadowIso D E cross r) :=
  inferInstanceAs (Decidable (
    D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
    D.crossinglessComponentCount = E.crossinglessComponentCount ∧
    ∀ (i : Fin n) (s : Fin 4),
      let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
      E.edgePair.val (slotFin m (cross i, s + r i)) = slotFin m (cross j.1, j.2 + r j.1)))

/-- If `D` and `E` share the same planar shadow up to `(cross, r)` and their `overPair` bits
agree after accounting for the parity of `r`, then `D` and `E` are Reidemeister equivalent. -/
theorem reidemeisterEquiv_of_isShadowIso {n m : ℕ} {D : PDCode n} {E : PDCode m}
    {cross : Fin n ≃ Fin m} {r : Fin n → Fin 4}
    (hsh : IsShadowIso D E cross r)
    (hover : ∀ j : Fin m,
      E.overPair j = xor (D.overPair (cross.symm j)) (decide ((r (cross.symm j)).1 % 2 = 1))) :
    PDCode.ReidemeisterEquiv D E := by
  rcases hsh with ⟨hDhe, hEhe, hcc, hedge⟩
  let rot : Fin n → Fin 4 := fun i ↦ - r i
  let D₁ := rotateCrossingsAux rot n (le_refl n) D
  have h1 : PDCode.ReidemeisterEquiv D D₁ :=
    reidemeisterEquiv_rotateCrossingsAux rot n (le_refl n) D
  let half : Fin (4 * n) ≃ Fin (4 * m) :=
    D₁.halfEdge.symm.trans (PDCode.crossingBlockEquiv cross)
  let D₂ := D₁.relabel half cross
  have h2 : PDCode.ReidemeisterEquiv D₁ D₂ := PDCode.reidemeisterEquiv_relabel D₁ half cross
  have hD₁_cr (i : Fin n) (s : Fin 4) :
      D₁.halfEdge (PDCode.crossingSlotEquiv n (i, s)) =
        PDCode.crossingSlotEquiv n (i, s + rot i) := by
    have hcr1 : D₁.crossing i s = D.crossing i (s + rot i) := by
      dsimp only [D₁]
      rw [rotateCrossingsAux_crossing]
      simp [i.isLt]
    rw [← PDCode.crossing_apply, hcr1, PDCode.crossing_apply, hDhe, Perm.coe_one, id_eq]
  have hD₁_symm (i : Fin n) (t : Fin 4) :
      D₁.halfEdge.symm (PDCode.crossingSlotEquiv n (i, t)) =
        PDCode.crossingSlotEquiv n (i, t + r i) := by
    rw [Equiv.symm_apply_eq, hD₁_cr]
    congr 1
    exact Prod.ext rfl (by dsimp [rot]; abel)
  have hhalf_apply (i : Fin n) (t : Fin 4) :
      half (slotFin n (i, t)) = slotFin m (cross i, t + r i) := by
    simp only [half, Equiv.trans_apply, slotFin_eq_crossingSlotEquiv, hD₁_symm,
      PDCode.crossingBlockEquiv_apply_crossingSlotEquiv]
  have hEq : D₂ = E := by
    apply PDCode.ext
    · apply Equiv.ext; intro x
      obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv m).surjective x
      have hcr : D₂.crossing j s = half (D₁.crossing (cross.symm j) s) :=
        PDCode.crossing_relabel D₁ half cross j s
      rw [PDCode.crossing_apply] at hcr
      rw [hcr, PDCode.crossing_apply, hEhe, Perm.coe_one, id_eq]
      simp only [half, Equiv.trans_apply, Equiv.symm_apply_apply,
        PDCode.crossingBlockEquiv_apply_crossingSlotEquiv, Equiv.apply_symm_apply]
    · apply Subtype.ext; apply Equiv.ext; intro y
      obtain ⟨x, rfl⟩ := half.surjective y
      obtain ⟨⟨i, s⟩, rfl⟩ := (slotFin n).surjective x
      rw [PDCode.relabel_edgePair, PerfectMatching.congr_val_apply_apply,
        rotateCrossingsAux_edgePair, hhalf_apply]
      have hj := hedge i s
      dsimp only at hj
      rw [hj, ← hhalf_apply, Equiv.apply_symm_apply]
    · rw [PDCode.relabel_crossinglessComponentCount, rotateCrossingsAux_crossingless, hcc]
    · funext j
      dsimp only [D₂, D₁]
      rw [PDCode.relabel_overPair, rotateCrossingsAux_overPair]
      simp only [(cross.symm j).isLt, ↓reduceIte, hover j]
      have hmod : ∀ v : Fin 4, decide ((-v).1 % 2 = 1) = decide (v.1 % 2 = 1) := by decide
      rw [show rot (cross.symm j) = -r (cross.symm j) from rfl, hmod (r (cross.symm j))]
  exact h1.trans (hEq ▸ h2)

/-- Transfer knot properties across any shadow isomorphism between `mkD` (a diagram family with
fixed shadow) and a template diagram `E`. -/
theorem exists_overPair_of_isShadowIso {n m : ℕ}
    (mkD : (Fin n → Bool) → PDCode n)
    (hDhe : ∀ b, (mkD b).halfEdge = 1)
    (hDep : ∀ b, (mkD b).edgePair = (mkD (fun _ ↦ false)).edgePair)
    (hDcc : ∀ b, (mkD b).crossinglessComponentCount =
      (mkD (fun _ ↦ false)).crossinglessComponentCount)
    (hDov : ∀ b i, (mkD b).overPair i = b i)
    {E : PDCode m} {cross : Fin n ≃ Fin m} {r : Fin n → Fin 4}
    (hsh : IsShadowIso (mkD (fun _ ↦ false)) E cross r) :
    ∃ b : Fin n → Bool, PDCode.ReidemeisterEquiv (mkD b) E := by
  let b : Fin n → Bool := fun i ↦ xor (E.overPair (cross i)) (decide ((r i).1 % 2 = 1))
  refine ⟨b, reidemeisterEquiv_of_isShadowIso (cross := cross) (r := r) ?_ ?_⟩
  · refine ⟨hDhe b, hsh.2.1, (hDcc b).trans hsh.2.2.1, fun i s ↦ ?_⟩
    have h0 := hsh.2.2.2 i s
    dsimp only at h0 ⊢
    rw [hDep b]
    exact h0
  · intro j
    rw [hDov]
    simp only [b, Equiv.apply_symm_apply]
    cases E.overPair j <;> cases decide ((r (cross.symm j)).1 % 2 = 1) <;> rfl

/-- Opposite direction of `exists_overPair_of_isShadowIso`: transport any `overPair` assignment
`bD` on `mkD` to an `overPair` assignment on `mkE` along a shadow isomorphism, giving a
bijection on the `2^n` crossing assignments. -/
theorem reidemeisterEquiv_transport_overPair {n m : ℕ}
    (mkD : (Fin n → Bool) → PDCode n) (mkE : (Fin m → Bool) → PDCode m)
    (hDhe : ∀ b, (mkD b).halfEdge = 1)
    (hDep : ∀ b, (mkD b).edgePair = (mkD (fun _ ↦ false)).edgePair)
    (hDcc : ∀ b, (mkD b).crossinglessComponentCount =
      (mkD (fun _ ↦ false)).crossinglessComponentCount)
    (hDov : ∀ b i, (mkD b).overPair i = b i)
    (hEhe : ∀ b, (mkE b).halfEdge = 1)
    (hEep : ∀ b, (mkE b).edgePair = (mkE (fun _ ↦ false)).edgePair)
    (hEcc : ∀ b, (mkE b).crossinglessComponentCount =
      (mkE (fun _ ↦ false)).crossinglessComponentCount)
    (hEov : ∀ b j, (mkE b).overPair j = b j)
    {cross : Fin n ≃ Fin m} {r : Fin n → Fin 4}
    (hsh : IsShadowIso (mkD (fun _ ↦ false)) (mkE (fun _ ↦ false)) cross r) :
    ∃ e : (Fin n → Bool) ≃ (Fin m → Bool),
      ∀ b, PDCode.ReidemeisterEquiv (mkD b) (mkE (e b)) := by
  let flip : Fin m → Bool := fun j ↦ decide ((r (cross.symm j)).1 % 2 = 1)
  let e : (Fin n → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun b j ↦ xor (b (cross.symm j)) (flip j)
      invFun := fun b' i ↦ xor (b' (cross i)) (flip (cross i))
      left_inv := fun b ↦ funext fun i ↦ by
        simp only [Equiv.symm_apply_apply]
        cases b i <;> cases flip (cross i) <;> rfl
      right_inv := fun b' ↦ funext fun j ↦ by
        simp only [Equiv.apply_symm_apply]
        cases b' j <;> cases flip j <;> rfl }
  refine ⟨e, fun b ↦ reidemeisterEquiv_of_isShadowIso (cross := cross) (r := r) ?_ ?_⟩
  · refine ⟨hDhe b, hEhe (e b), (hDcc b).trans (hsh.2.2.1.trans (hEcc (e b)).symm), fun i s ↦ ?_⟩
    have h0 := hsh.2.2.2 i s
    dsimp only at h0 ⊢
    rw [hDep b, hEep (e b)]
    exact h0
  · intro j
    rw [hEov, hDov]
    rfl

end Papers.arxiv_2409_02932

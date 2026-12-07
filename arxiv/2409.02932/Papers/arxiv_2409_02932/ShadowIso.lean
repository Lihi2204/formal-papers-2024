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
via planar tangle reflection (`IsTangleVerticalReflection`, `IsVerticallySymmetric`, linked to
`verticalFlip` and `IsShadowReflectedIso` on `gluedPDCode`), and proves the general
shadow-isomorphism transport theorems (`IsShadowIso`, `reidemeisterEquiv_of_isShadowIso`,
`exists_overPair_of_isShadowIso`, `reidemeisterEquiv_transport_overPair`).

## Source correspondence

* `main.tex`: Figure 58 (`IsTrefoilKnot`) and Figure 62 (`IsFigureEightKnot`), plus Section 2
  vertical-reflection symmetry and diagram-isomorphism transport.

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

/-- Planar vertical reflection of tangle half-edge indices: sends boundary blades `k < 6` to
`5 - k` and sends crossing slot `(c, s)` (`6 + s + 4 * c`) to `(cross c, shift c - s)` (reversing
the counterclockwise slot orientation around each crossing). -/
@[expose] def reflectTanglePos {n₁ n₂ : ℕ} (cross : Fin n₁ ≃ Fin n₂) (shift : Fin n₁ → Fin 4)
    (pos : ℕ) : ℕ :=
  if h6 : pos < 6 then 5 - pos
  else if h : pos < 6 + 4 * n₁ then
    have hc : (pos - 6) / 4 < n₁ :=
      Nat.div_lt_of_lt_mul
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h6) h : pos - 6 < 4 * n₁)
    6 + (shift ⟨(pos - 6) / 4, hc⟩ - ⟨(pos - 6) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩).1 +
      4 * (cross ⟨(pos - 6) / 4, hc⟩).1
  else pos

private theorem reflectTanglePos_lt_six {n₁ n₂ : ℕ} (cross : Fin n₁ ≃ Fin n₂)
    (shift : Fin n₁ → Fin 4) {pos : ℕ} (h : pos < 6) :
    reflectTanglePos cross shift pos = 5 - pos := by
  dsimp only [reflectTanglePos]
  simp only [h, ↓reduceDIte]

private theorem reflectTanglePos_slot {n₁ n₂ : ℕ} (cross : Fin n₁ ≃ Fin n₂)
    (shift : Fin n₁ → Fin 4) {pos : ℕ} (h6 : ¬ pos < 6) (hlt : pos < 6 + 4 * n₁) :
    reflectTanglePos cross shift pos =
      6 + (shift ⟨(pos - 6) / 4, by omega⟩ - ⟨(pos - 6) % 4, by omega⟩).1 +
        4 * (cross ⟨(pos - 6) / 4, by omega⟩).1 := by
  dsimp only [reflectTanglePos]
  simp only [h6, hlt, ↓reduceDIte]

private theorem reflectTanglePos_lt_six_iff {n₁ n₂ : ℕ} (cross : Fin n₁ ≃ Fin n₂)
    (shift : Fin n₁ → Fin 4) {pos : ℕ} (hp : pos < 6 + 4 * n₁) :
    reflectTanglePos cross shift pos < 6 ↔ pos < 6 := by
  dsimp only [reflectTanglePos]
  split_ifs with h6 <;> omega

/-- Two right-end tangles `e₁` and `e₂` are related by planar vertical reflection iff there exist a
crossing bijection `cross` and slot-reflection shifts `shift` such that
`reflectTanglePos cross shift` intertwines `tangleNat e₁` and `tangleNat e₂`. -/
def IsTangleVerticalReflection (e₁ e₂ : EndType) : Prop :=
  ∃ (cross : Fin e₁.crossingCount ≃ Fin e₂.crossingCount)
    (shift : Fin e₁.crossingCount → Fin 4),
    ∀ pos : Fin (6 + 4 * e₁.crossingCount),
      reflectTanglePos cross shift (tangleNat e₁ pos.1) =
        tangleNat e₂ (reflectTanglePos cross shift pos.1)

private def oppositeTangleSlot (p : ℕ) : ℕ :=
  if p < 6 then p else 6 + (p - 6 + 2) % 4 + 4 * ((p - 6) / 4)

private theorem reflectTanglePos_oppositeTangleSlot {n₁ n₂ : ℕ} (cross : Fin n₁ ≃ Fin n₂)
    (shift : Fin n₁ → Fin 4) {p : ℕ} (hp : p < 6 + 4 * n₁) :
    reflectTanglePos cross shift (oppositeTangleSlot p) =
      oppositeTangleSlot (reflectTanglePos cross shift p) := by
  by_cases h6 : p < 6
  · rw [reflectTanglePos_lt_six _ _ h6]
    simp only [oppositeTangleSlot, h6, ↓reduceIte]
    rw [reflectTanglePos_lt_six _ _ h6]
    have h6' : 5 - p < 6 := by omega
    simp only [h6', ↓reduceIte]
  · have hlt_opp : oppositeTangleSlot p < 6 + 4 * n₁ := by
      simp only [oppositeTangleSlot, h6, ↓reduceIte]
      have : (p - 6 + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
    have h6_opp : ¬ oppositeTangleSlot p < 6 := by
      simp only [oppositeTangleSlot, h6, ↓reduceIte]
      omega
    rw [reflectTanglePos_slot cross shift h6_opp hlt_opp,
      reflectTanglePos_slot cross shift h6 hp]
    have hsub : 6 + (p - 6 + 2) % 4 + 4 * ((p - 6) / 4) - 6 =
        (p - 6 + 2) % 4 + 4 * ((p - 6) / 4) := by omega
    have hdiv : ((p - 6 + 2) % 4 + 4 * ((p - 6) / 4)) / 4 = (p - 6) / 4 := by omega
    have hmod : ((p - 6 + 2) % 4 + 4 * ((p - 6) / 4)) % 4 = (p - 6 + 2) % 4 := by omega
    have h6r : ¬ 6 + (shift ⟨(p - 6) / 4, by omega⟩ - ⟨(p - 6) % 4, by omega⟩).1 +
        4 * (cross ⟨(p - 6) / 4, by omega⟩).1 < 6 := by omega
    simp only [oppositeTangleSlot, h6, h6r, ↓reduceIte]
    have hdiv_r : (6 + (shift ⟨(p - 6) / 4, by omega⟩ - ⟨(p - 6) % 4, by omega⟩).1 +
        4 * (cross ⟨(p - 6) / 4, by omega⟩).1 - 6) / 4 =
        (cross ⟨(p - 6) / 4, by omega⟩).1 := by
      have hs : (shift ⟨(p - 6) / 4, by omega⟩ - ⟨(p - 6) % 4, by omega⟩).1 < 4 := Fin.isLt _
      omega
    have hmod_r : (6 + (shift ⟨(p - 6) / 4, by omega⟩ - ⟨(p - 6) % 4, by omega⟩).1 +
        4 * (cross ⟨(p - 6) / 4, by omega⟩).1 - 6 + 2) % 4 =
        ((shift ⟨(p - 6) / 4, by omega⟩ - ⟨(p - 6) % 4, by omega⟩).1 + 2) % 4 := by
      omega
    rw [hdiv_r, hmod_r]
    have hc_eq : (⟨(6 + (p - 6 + 2) % 4 + 4 * ((p - 6) / 4) - 6) / 4, by omega⟩ : Fin n₁) =
        ⟨(p - 6) / 4, by omega⟩ := by
      apply Fin.ext; dsimp only; rw [hsub, hdiv]
    have hs_eq : (⟨(6 + (p - 6 + 2) % 4 + 4 * ((p - 6) / 4) - 6) % 4, by omega⟩ : Fin 4) =
        ⟨(p - 6) % 4, by omega⟩ + 2 := by
      apply Fin.ext
      simp only [Fin.val_add]
      rw [hsub, hmod]
      have : (2 : Fin 4).1 = 2 := rfl
      rw [this]
      omega
    rw [hc_eq, hs_eq]
    have hfin : ∀ a b : Fin 4, (a - (b + 2)).1 = ((a - b).1 + 2) % 4 := by decide
    rw [hfin]

private def traceTangle (e : EndType) : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel + 1, p =>
    let q := tangleNat e p
    if q < 6 then q else traceTangle e fuel (oppositeTangleSlot q)

private theorem tangleNat_eq (e : EndType) (pos : ℕ) :
    tangleNat e pos =
      if h : pos < 6 + 4 * e.crossingCount then tangleRawFun e ⟨pos, h⟩ else pos := rfl

private theorem tangleNat_lt_local (e : EndType) {pos : ℕ}
    (hp : pos < 6 + 4 * e.crossingCount) :
    tangleNat e pos < 6 + 4 * e.crossingCount := by
  have hraw : ∀ x : Fin (6 + 4 * e.crossingCount),
      tangleRawFun e x < 6 + 4 * e.crossingCount := by
    intro x; cases e <;> revert x <;> decide
  simpa [tangleNat_eq, hp] using hraw ⟨pos, hp⟩

private theorem oppositeTangleSlot_lt {n p : ℕ} (hp : p < 6 + 4 * n) :
    oppositeTangleSlot p < 6 + 4 * n := by
  dsimp only [oppositeTangleSlot]
  split_ifs with h6
  · omega
  · have : (p - 6 + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    omega

private theorem reflectTanglePos_traceTangle {e₁ e₂ : EndType}
    (cross : Fin e₁.crossingCount ≃ Fin e₂.crossingCount)
    (shift : Fin e₁.crossingCount → Fin 4)
    (hconj : ∀ pos : Fin (6 + 4 * e₁.crossingCount),
      reflectTanglePos cross shift (tangleNat e₁ pos.1) =
        tangleNat e₂ (reflectTanglePos cross shift pos.1)) :
    ∀ (fuel p : ℕ), p < 6 + 4 * e₁.crossingCount →
      reflectTanglePos cross shift (traceTangle e₁ fuel p) =
        traceTangle e₂ fuel (reflectTanglePos cross shift p)
  | 0, _, _ => rfl
  | fuel + 1, p, hp => by
    dsimp only [traceTangle]
    have hq_lt : tangleNat e₁ p < 6 + 4 * e₁.crossingCount := tangleNat_lt_local e₁ hp
    have hq : reflectTanglePos cross shift (tangleNat e₁ p) =
        tangleNat e₂ (reflectTanglePos cross shift p) := hconj ⟨p, hp⟩
    by_cases h6 : tangleNat e₁ p < 6
    · have h6' : tangleNat e₂ (reflectTanglePos cross shift p) < 6 := by
        rw [← hq]; exact (reflectTanglePos_lt_six_iff cross shift hq_lt).mpr h6
      simp [h6, h6', hq]
    · have h6' : ¬ tangleNat e₂ (reflectTanglePos cross shift p) < 6 := by
        rw [← hq]; exact mt (reflectTanglePos_lt_six_iff cross shift hq_lt).mp h6
      simp only [h6, ↓reduceIte, h6']
      rw [reflectTanglePos_traceTangle cross shift hconj fuel _ (oppositeTangleSlot_lt hq_lt),
        reflectTanglePos_oppositeTangleSlot cross shift hq_lt, hq]

private theorem traceTangle_four_eq_endMatchingFun (e : EndType) (b : Fin 6) :
    traceTangle e 4 b.1 = (endMatchingFun e b).1 := by
  cases e <;> fin_cases b <;> decide

private def verticalFlipCross :
    (e : EndType) → Fin e.crossingCount ≃ Fin (verticalFlip e).crossingCount
  | .A1 | .A2 | .B1 | .B2 | .B3 => Equiv.refl _
  | .C1 | .C2 | .C3 | .C4 | .C5 | .C6 => Equiv.refl _
  | .D1 | .D2 | .D3 => Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  | .E1 => Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩
  | .E2 => Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩

private theorem div4_slot (a : Fin 4) (b : ℕ) : (6 + a.1 + 4 * b - 6) / 4 = b := by
  have := a.isLt; omega

private theorem verticalFlip_reflectTanglePos (e : EndType)
    (pos : Fin (6 + 4 * e.crossingCount)) :
    reflectTanglePos (verticalFlipCross e) (fun _ ↦ 3) (tangleNat e pos.1) =
      tangleNat (verticalFlip e)
        (reflectTanglePos (verticalFlipCross e) (fun _ ↦ 3) pos.1) := by
  cases e <;> revert pos <;> decide

private theorem endMatchingFun_eq_imp_eq_or_E (e₁ e₂ : EndType)
    (hc : e₁.crossingCount = e₂.crossingCount)
    (hm : ∀ x : Fin 6, endMatchingFun e₂ x = endMatchingFun e₁ x) :
    e₂ = e₁ ∨ (e₁ = .E1 ∧ e₂ = .E2) ∨ (e₁ = .E2 ∧ e₂ = .E1) := by
  cases e₁ <;> cases e₂ <;> revert hc hm <;> decide

/-- `IsTangleVerticalReflection e₁ e₂` holds if and only if `e₂ = verticalFlip e₁`. -/
theorem isTangleVerticalReflection_iff_eq_verticalFlip (e₁ e₂ : EndType) :
    IsTangleVerticalReflection e₁ e₂ ↔ e₂ = verticalFlip e₁ := by
  constructor
  · rintro ⟨cross, shift, hconj⟩
    have hc : (verticalFlip e₁).crossingCount = e₂.crossingCount := by
      rw [verticalFlip_crossingCount]
      simpa using Fintype.card_congr cross
    have hm : ∀ x : Fin 6, endMatchingFun e₂ x = endMatchingFun (verticalFlip e₁) x := by
      intro x
      have hy : x.rev.rev = x := Fin.rev_rev x
      nth_rw 2 [← hy]
      rw [verticalFlip_endMatchingFun]
      apply Fin.ext
      have htr := reflectTanglePos_traceTangle cross shift hconj 4 x.rev.1 (by omega)
      rw [traceTangle_four_eq_endMatchingFun e₁ x.rev] at htr
      have hy_refl : reflectTanglePos cross shift x.rev.1 = x.1 := by
        rw [reflectTanglePos_lt_six _ _ x.rev.isLt, Fin.val_rev]; omega
      rw [hy_refl, traceTangle_four_eq_endMatchingFun e₂ x] at htr
      have hm_lt : (endMatchingFun e₁ x.rev).1 < 6 := Fin.isLt _
      have hrev_eq : reflectTanglePos cross shift (endMatchingFun e₁ x.rev).1 =
          (endMatchingFun e₁ x.rev).rev.1 := by
        rw [reflectTanglePos_lt_six _ _ hm_lt, Fin.val_rev]; omega
      rw [hrev_eq] at htr
      exact htr.symm
    rcases endMatchingFun_eq_imp_eq_or_E (verticalFlip e₁) e₂ hc hm with
        h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have hL1 : e₁ = .E1 := by cases e₁ <;> simp_all [verticalFlip]
      subst hL1; subst h2
      have h0 : reflectTanglePos cross shift (tangleNat .E1 0) =
          tangleNat .E2 (reflectTanglePos cross shift 0) := hconj ⟨0, by decide⟩
      have h1' : reflectTanglePos cross shift (tangleNat .E1 1) =
          tangleNat .E2 (reflectTanglePos cross shift 1) := hconj ⟨1, by decide⟩
      have hr0 : reflectTanglePos cross shift 0 = 5 := reflectTanglePos_lt_six _ _ (by decide)
      have hr1 : reflectTanglePos cross shift 1 = 4 := reflectTanglePos_lt_six _ _ (by decide)
      have ht0 : tangleNat .E1 0 = 6 := by decide
      have ht1 : tangleNat .E1 1 = 7 := by decide
      have hu0 : tangleNat .E2 5 = 9 := by decide
      have hu1 : tangleNat .E2 4 = 13 := by decide
      rw [hr0, hu0, ht0] at h0
      rw [hr1, hu1, ht1] at h1'
      have hdiv0 : (reflectTanglePos cross shift 6 - 6) / 4 = (cross ⟨0, by decide⟩).1 := by
        rw [reflectTanglePos_slot cross shift (by decide) (by decide), div4_slot]
      have hdiv1 : (reflectTanglePos cross shift 7 - 6) / 4 = (cross ⟨0, by decide⟩).1 := by
        rw [reflectTanglePos_slot cross shift (by decide) (by decide), div4_slot]
      rw [h0] at hdiv0
      rw [h1'] at hdiv1
      have : (9 - 6) / 4 = (13 - 6) / 4 := hdiv0.trans hdiv1.symm
      omega
    · exfalso
      have hL2 : e₁ = .E2 := by cases e₁ <;> simp_all [verticalFlip]
      subst hL2; subst h2
      have h0 : reflectTanglePos cross shift (tangleNat .E2 0) =
          tangleNat .E1 (reflectTanglePos cross shift 0) := hconj ⟨0, by decide⟩
      have h1' : reflectTanglePos cross shift (tangleNat .E2 1) =
          tangleNat .E1 (reflectTanglePos cross shift 1) := hconj ⟨1, by decide⟩
      have hr0 : reflectTanglePos cross shift 0 = 5 := reflectTanglePos_lt_six _ _ (by decide)
      have hr1 : reflectTanglePos cross shift 1 = 4 := reflectTanglePos_lt_six _ _ (by decide)
      have ht0 : tangleNat .E2 0 = 6 := by decide
      have ht1 : tangleNat .E2 1 = 14 := by decide
      have hu0 : tangleNat .E1 5 = 17 := by decide
      have hu1 : tangleNat .E1 4 = 16 := by decide
      rw [hr0, hu0, ht0] at h0
      rw [hr1, hu1, ht1] at h1'
      have hdiv0 : (reflectTanglePos cross shift 6 - 6) / 4 = (cross ⟨0, by decide⟩).1 := by
        rw [reflectTanglePos_slot cross shift (by decide) (by decide), div4_slot]
      have hdiv1 : (reflectTanglePos cross shift 14 - 6) / 4 = (cross ⟨2, by decide⟩).1 := by
        rw [reflectTanglePos_slot cross shift (by decide) (by decide), div4_slot]
      rw [h0] at hdiv0
      rw [h1'] at hdiv1
      have hEq : (cross ⟨0, by decide⟩).1 = (cross ⟨2, by decide⟩).1 := by
        have h17 : (17 - 6) / 4 = 2 := rfl
        have h16 : (16 - 6) / 4 = 2 := rfl
        omega
      have hne := cross.injective (Fin.ext hEq)
      exact absurd hne (by decide)
  · rintro rfl
    exact ⟨verticalFlipCross e₁, fun _ ↦ 3, verticalFlip_reflectTanglePos e₁⟩

/-- Two six-blade diagrams `(L₁, R₁)` and `(L₂, R₂)` are vertically symmetrical iff both the left
and right ends of `(L₂, R₂)` are planar vertical reflections of the corresponding ends of
`(L₁, R₁)`. -/
def IsVerticallySymmetric (L₁ R₁ L₂ R₂ : EndType) : Prop :=
  IsTangleVerticalReflection L₁ L₂ ∧ IsTangleVerticalReflection R₁ R₂

theorem isVerticallySymmetric_iff (L₁ R₁ L₂ R₂ : EndType) :
    IsVerticallySymmetric L₁ R₁ L₂ R₂ ↔ L₂ = verticalFlip L₁ ∧ R₂ = verticalFlip R₁ := by
  simp only [IsVerticallySymmetric, isTangleVerticalReflection_iff_eq_verticalFlip]

instance instDecidableIsVerticallySymmetric (L₁ R₁ L₂ R₂ : EndType) :
    Decidable (IsVerticallySymmetric L₁ R₁ L₂ R₂) :=
  decidable_of_iff _ (isVerticallySymmetric_iff L₁ R₁ L₂ R₂).symm

/-! ### Shadow reflection isomorphism (`IsShadowReflectedIso`) and `gluedPDCode` -/

/-- Orientation-reversing shadow isomorphism (planar reflection) between `D : PDCode n` and
`E : PDCode m` along a crossing bijection `cross : Fin n ≃ Fin m` and slot-reflection shifts
`shift : Fin n → Fin 4` (sending slot `(i, s)` in `D` to `(cross i, shift i - s)` in `E`). -/
@[expose] def IsShadowReflectedIso {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (shift : Fin n → Fin 4) : Prop :=
  D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
  D.crossinglessComponentCount = E.crossinglessComponentCount ∧
  ∀ (i : Fin n) (s : Fin 4),
    let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
    E.edgePair.val (slotFin m (cross i, shift i - s)) =
      slotFin m (cross j.1, shift j.1 - j.2)

theorem isShadowReflectedIso_iff {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (shift : Fin n → Fin 4) :
    IsShadowReflectedIso D E cross shift ↔
      D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
      D.crossinglessComponentCount = E.crossinglessComponentCount ∧
      ∀ (i : Fin n) (s : Fin 4),
        let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
        E.edgePair.val (slotFin m (cross i, shift i - s)) =
          slotFin m (cross j.1, shift j.1 - j.2) :=
  Iff.rfl

instance instDecidableIsShadowReflectedIso {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (cross : Fin n ≃ Fin m) (shift : Fin n → Fin 4) :
    Decidable (IsShadowReflectedIso D E cross shift) :=
  inferInstanceAs (Decidable (
    D.halfEdge = 1 ∧ E.halfEdge = 1 ∧
    D.crossinglessComponentCount = E.crossinglessComponentCount ∧
    ∀ (i : Fin n) (s : Fin 4),
      let j := (slotFin n).symm (D.edgePair.val (slotFin n (i, s)))
      E.edgePair.val (slotFin m (cross i, shift i - s)) =
        slotFin m (cross j.1, shift j.1 - j.2)))

private theorem fin4_sub_sub_cancel (a b : Fin 4) : a - (a - b) = b := by
  revert a b; decide

private def reflectSlotEquiv {n m : ℕ} (cross : Fin n ≃ Fin m) (shift : Fin n → Fin 4) :
    Fin (4 * n) ≃ Fin (4 * m) :=
  (slotFin n).symm.trans
    ((Equiv.mk
      (fun p : Fin n × Fin 4 ↦ (cross p.1, shift p.1 - p.2))
      (fun q : Fin m × Fin 4 ↦ (cross.symm q.1, shift (cross.symm q.1) - q.2))
      (fun p ↦ Prod.ext (cross.symm_apply_apply p.1) (by
        simp only [Equiv.symm_apply_apply]; exact fin4_sub_sub_cancel _ _))
      (fun q ↦ Prod.ext (cross.apply_symm_apply q.1) (fin4_sub_sub_cancel _ _))).trans
    (slotFin m))

/-- A planar shadow-reflection isomorphism preserves the link component count. -/
theorem IsShadowReflectedIso.componentCount_eq {n m : ℕ} {D : PDCode n} {E : PDCode m}
    {cross : Fin n ≃ Fin m} {shift : Fin n → Fin 4}
    (h : IsShadowReflectedIso D E cross shift) :
    D.componentCount = E.componentCount := by
  rcases h with ⟨hDhe, hEhe, hcc, hedge⟩
  let half := reflectSlotEquiv cross shift
  have hhalf_apply : ∀ (i : Fin n) (s : Fin 4),
      half (slotFin n (i, s)) = slotFin m (cross i, shift i - s) := by
    intro i s
    dsimp only [half, reflectSlotEquiv, Equiv.trans_apply]
    rw [(slotFin n).symm_apply_apply]
    rfl
  have hEdge : E.edgePair.val = half.permCongr D.edgePair.val := by
    apply Equiv.ext; intro y
    obtain ⟨x, rfl⟩ := half.surjective y
    obtain ⟨⟨i, s⟩, rfl⟩ := (slotFin n).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hhalf_apply]
    have hj := hedge i s
    dsimp only at hj
    rw [hj, ← hhalf_apply, (slotFin n).apply_symm_apply]
  have hTurn : E.crossingTurn = half.permCongr D.crossingTurn := by
    apply Equiv.ext; intro y
    obtain ⟨x, rfl⟩ := half.surjective y
    obtain ⟨⟨i, s⟩, rfl⟩ := (slotFin n).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hhalf_apply]
    have hDtr : D.crossingTurn (slotFin n (i, s)) = slotFin n (i, s + 2) := by
      have hcr : slotFin n (i, s) = D.halfEdge (PDCode.crossingSlotEquiv n (i, s)) := by
        rw [hDhe, Perm.coe_one, id_eq, slotFin_eq_crossingSlotEquiv]
      rw [hcr, PDCode.crossingTurn_crossing, PDCode.crossing_apply, hDhe, Perm.coe_one, id_eq,
        slotFin_eq_crossingSlotEquiv, PDCode.oppositeCrossingSlot_apply]
    have hEtr : E.crossingTurn (slotFin m (cross i, shift i - s)) =
        slotFin m (cross i, (shift i - s) + 2) := by
      have hcr : slotFin m (cross i, shift i - s) =
          E.halfEdge (PDCode.crossingSlotEquiv m (cross i, shift i - s)) := by
        rw [hEhe, Perm.coe_one, id_eq, slotFin_eq_crossingSlotEquiv]
      rw [hcr, PDCode.crossingTurn_crossing, PDCode.crossing_apply, hEhe, Perm.coe_one, id_eq,
        slotFin_eq_crossingSlotEquiv, PDCode.oppositeCrossingSlot_apply]
    rw [hEtr, hDtr, hhalf_apply]
    congr 1; exact Prod.ext rfl (by
      have : ∀ a b : Fin 4, a - (b + 2) = (a - b) + 2 := by decide
      exact (this (shift i) s).symm)
  have hComp : E.componentPerm = half.permCongr D.componentPerm := by
    rw [PDCode.componentPerm_def, PDCode.componentPerm_def, hTurn, hEdge]
    apply Equiv.ext; intro y
    simp [Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq, PDCode.crossingComponentCount_def,
    PDCode.crossingComponentCount_def, hComp, Equiv.orbitCount_permCongr, hcc]

private theorem gluedEdgeFun_val (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    (gluedEdgeFun L R x).1 = gluedEdgeNat L R x.1 := rfl

private theorem reflectLeftNat_eq (pos : ℕ) :
    reflectLeftNat pos =
      if pos < 6 then pos
      else 6 + ((4 - (pos - 6) % 4) % 4) + 4 * ((pos - 6) / 4) := rfl

private theorem leftTangleNat_eq (e : EndType) (pos : ℕ) :
    leftTangleNat e pos = reflectLeftNat (tangleNat e (reflectLeftNat pos)) := rfl

private theorem followToSlotNat_succ_false (L R : EndType) (default fuel pos : ℕ) :
    followToSlotNat L R default (fuel + 1) false pos =
      let nxt := leftTangleNat L pos
      if nxt < 6 then followToSlotNat L R default fuel true nxt else nxt - 6 := rfl

private theorem followToSlotNat_succ_true (L R : EndType) (default fuel pos : ℕ) :
    followToSlotNat L R default (fuel + 1) true pos =
      let nxt := tangleNat R pos
      if nxt < 6 then followToSlotNat L R default fuel false nxt
      else (nxt - 6) + 4 * L.crossingCount := rfl

private theorem gluedEdgeNat_eq (L R : EndType) (x : ℕ) :
    gluedEdgeNat L R x =
      if x < 4 * L.crossingCount then followToSlotNat L R x 8 false (6 + x)
      else if x < 4 * (L.crossingCount + R.crossingCount) then
        followToSlotNat L R x 8 true (6 + (x - 4 * L.crossingCount))
      else x := rfl

private theorem reflectLeftNat_involutive (p : ℕ) :
    reflectLeftNat (reflectLeftNat p) = p := by
  by_cases h6 : p < 6
  · rw [reflectLeftNat_eq p, ite_eq_left_iff.mpr (fun h ↦ absurd h6 h),
      reflectLeftNat_eq p, ite_eq_left_iff.mpr (fun h ↦ absurd h6 h)]
  · have hmod : (4 - (p - 6) % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [reflectLeftNat_eq p, ite_eq_right_iff.mpr (fun h ↦ absurd h h6),
      reflectLeftNat_eq, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hsub : 6 + (4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4) - 6 =
        (4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4) := by omega
    rw [hsub]
    have hdiv : ((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4 = (p - 6) / 4 := by omega
    have hmod' : ((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4 =
        (4 - (p - 6) % 4) % 4 := by omega
    rw [hdiv, hmod']
    have hinv : (4 - (4 - (p - 6) % 4) % 4) % 4 = (p - 6) % 4 := by omega
    rw [hinv]
    omega

private theorem reflectLeftNat_lt_six_iff (p : ℕ) : reflectLeftNat p < 6 ↔ p < 6 := by
  rw [reflectLeftNat_eq]
  split_ifs with h <;> omega

private theorem reflectLeftNat_reflectTanglePos_reflectLeftNat {n₁ n₂ : ℕ}
    (cross : Fin n₁ ≃ Fin n₂) (shift : Fin n₁ → Fin 4) {p : ℕ} (hp : p < 6 + 4 * n₁) :
    reflectLeftNat (reflectTanglePos cross shift (reflectLeftNat p)) =
      reflectTanglePos cross (-shift) p := by
  by_cases h6 : p < 6
  · have hrp : reflectLeftNat p = p := by
      rw [reflectLeftNat_eq, ite_eq_left_iff.mpr (fun h ↦ absurd h6 h)]
    have h6' : reflectLeftNat p < 6 := (reflectLeftNat_lt_six_iff p).mpr h6
    rw [reflectTanglePos_lt_six cross shift h6', reflectTanglePos_lt_six cross (-shift) h6, hrp,
      reflectLeftNat_eq, ite_eq_left_iff.mpr (fun h ↦ by omega)]
  · have hp_r : reflectLeftNat p < 6 + 4 * n₁ := by
      simp only [reflectLeftNat_eq, h6, ↓reduceIte]
      have : (4 - (p - 6) % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
    have h6_r : ¬ reflectLeftNat p < 6 := by rwa [reflectLeftNat_lt_six_iff]
    rw [reflectTanglePos_slot cross shift h6_r hp_r, reflectTanglePos_slot cross (-shift) h6 hp,
      reflectLeftNat_eq, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]
    simp only [reflectLeftNat_eq, h6, ↓reduceIte]
    have hsub1 : 6 + (4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4) - 6 =
        (4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4) := by omega
    have hdiv1 : ((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4 = (p - 6) / 4 := by omega
    have hmod1 : ((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4 =
        (4 - (p - 6) % 4) % 4 := by omega
    have hs1 : (shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
        ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 < 4 := Fin.isLt _
    have hsub2 : 6 + (shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
        ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 +
        4 * (cross ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩).1 - 6 =
        (shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
          ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 +
        4 * (cross ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩).1 := by omega
    simp only [hsub1]
    rw [hsub2]
    have hdiv2 : ((shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
        ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 +
        4 * (cross ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩).1) / 4 =
        (cross ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩).1 := by omega
    have hmod2 : ((shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
        ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 +
        4 * (cross ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩).1) % 4 =
        (shift ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ -
          ⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩).1 := by omega
    rw [hdiv2, hmod2]
    have hc_eq : (⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) / 4, by omega⟩ : Fin n₁) =
        ⟨(p - 6) / 4, by omega⟩ := by ext; exact hdiv1
    have hs_eq : (⟨((4 - (p - 6) % 4) % 4 + 4 * ((p - 6) / 4)) % 4, by omega⟩ : Fin 4) =
        -⟨(p - 6) % 4, by omega⟩ := by
      have hm4 : ∀ m : Fin 4,
          (⟨(4 - m.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = -m := by decide
      exact (Fin.ext hmod1).trans (hm4 ⟨(p - 6) % 4, Nat.mod_lt _ (by decide)⟩)
    rw [hc_eq, hs_eq]
    have hneg_fin : ∀ a b : Fin 4, (4 - (a - (-b)).1) % 4 = (-a - b).1 := by decide
    rw [hneg_fin]; rfl

private theorem reflectTanglePos_reflectLeftNat {n₁ n₂ : ℕ}
    (cross : Fin n₁ ≃ Fin n₂) (shift : Fin n₁ → Fin 4) {p : ℕ} (hp : p < 6 + 4 * n₁) :
    reflectTanglePos cross (-shift) (reflectLeftNat p) =
      reflectLeftNat (reflectTanglePos cross shift p) := by
  have h := reflectLeftNat_reflectTanglePos_reflectLeftNat cross (-shift) hp
  rw [neg_neg] at h
  rw [← h, reflectLeftNat_involutive]

private theorem followToSlotNat_reflect {L₁ R₁ L₂ R₂ : EndType}
    (crossL : Fin L₁.crossingCount ≃ Fin L₂.crossingCount) (shiftL : Fin L₁.crossingCount → Fin 4)
    (hL : ∀ pos : Fin (6 + 4 * L₁.crossingCount),
      reflectTanglePos crossL shiftL (tangleNat L₁ pos.1) =
        tangleNat L₂ (reflectTanglePos crossL shiftL pos.1))
    (crossR : Fin R₁.crossingCount ≃ Fin R₂.crossingCount) (shiftR : Fin R₁.crossingCount → Fin 4)
    (hR : ∀ pos : Fin (6 + 4 * R₁.crossingCount),
      reflectTanglePos crossR shiftR (tangleNat R₁ pos.1) =
        tangleNat R₂ (reflectTanglePos crossR shiftR pos.1))
    (reflectHalf : ℕ → ℕ)
    (hrefL : ∀ x < 4 * L₁.crossingCount,
      reflectTanglePos crossL (-shiftL) (6 + x) = 6 + reflectHalf x)
    (hrefR : ∀ y < 4 * R₁.crossingCount,
      reflectTanglePos crossR shiftR (6 + y) =
        6 + (reflectHalf (y + 4 * L₁.crossingCount) - 4 * L₂.crossingCount))
    (hrefR_add : ∀ y < 4 * R₁.crossingCount,
      4 * L₂.crossingCount ≤ reflectHalf (y + 4 * L₁.crossingCount)) :
    ∀ (fuel d₁ : ℕ) (onRight : Bool) (pos : ℕ),
      pos < 6 + 4 * (cond onRight R₁ L₁).crossingCount →
      reflectHalf (followToSlotNat L₁ R₁ d₁ fuel onRight pos) =
        followToSlotNat L₂ R₂ (reflectHalf d₁) fuel onRight
          (cond onRight (reflectTanglePos crossR shiftR pos)
            (reflectTanglePos crossL (-shiftL) pos))
  | 0, _, _, _, _ => rfl
  | fuel + 1, d₁, false, pos, hp => by
    dsimp only [cond] at hp ⊢
    rw [followToSlotNat_succ_false, followToSlotNat_succ_false]
    have hlt_ref : reflectLeftNat pos < 6 + 4 * L₁.crossingCount := by
      rw [reflectLeftNat_eq]
      split_ifs with h
      · omega
      · have : (4 - (pos - 6) % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
        omega
    have htan_lt : tangleNat L₁ (reflectLeftNat pos) < 6 + 4 * L₁.crossingCount :=
      tangleNat_lt_local L₁ hlt_ref
    have hleft_lt : leftTangleNat L₁ pos < 6 + 4 * L₁.crossingCount := by
      rw [leftTangleNat_eq, reflectLeftNat_eq]
      split_ifs with h
      · omega
      · have : (4 - (tangleNat L₁ (reflectLeftNat pos) - 6) % 4) % 4 < 4 :=
          Nat.mod_lt _ (by decide)
        omega
    have hleft_eq : reflectTanglePos crossL (-shiftL) (leftTangleNat L₁ pos) =
        leftTangleNat L₂ (reflectTanglePos crossL (-shiftL) pos) := by
      have hstep : reflectTanglePos crossL shiftL (reflectLeftNat pos) =
          reflectLeftNat (reflectTanglePos crossL (-shiftL) pos) := by
        rw [← reflectLeftNat_reflectTanglePos_reflectLeftNat crossL shiftL hp,
          reflectLeftNat_involutive]
      rw [leftTangleNat_eq, reflectTanglePos_reflectLeftNat crossL shiftL htan_lt,
        hL ⟨reflectLeftNat pos, hlt_ref⟩, hstep, ← leftTangleNat_eq]
    by_cases h6 : leftTangleNat L₁ pos < 6
    · have h6' : leftTangleNat L₂ (reflectTanglePos crossL (-shiftL) pos) < 6 := by
        rw [← hleft_eq]
        exact (reflectTanglePos_lt_six_iff crossL (-shiftL) hleft_lt).mpr h6
      simp only [h6, ↓reduceIte, h6']
      have ih := followToSlotNat_reflect crossL shiftL hL crossR shiftR hR reflectHalf
        hrefL hrefR hrefR_add fuel d₁ true (leftTangleNat L₁ pos) (by omega)
      have h5 : reflectTanglePos crossR shiftR (leftTangleNat L₁ pos) =
          leftTangleNat L₂ (reflectTanglePos crossL (-shiftL) pos) := by
        rw [← hleft_eq, reflectTanglePos_lt_six _ _ h6, reflectTanglePos_lt_six _ _ h6]
      simpa [cond, h5] using ih
    · have h6' : ¬ leftTangleNat L₂ (reflectTanglePos crossL (-shiftL) pos) < 6 := by
        rw [← hleft_eq]
        exact mt (reflectTanglePos_lt_six_iff crossL (-shiftL) hleft_lt).mp h6
      simp only [h6, ↓reduceIte, h6']
      have hx_lt : leftTangleNat L₁ pos - 6 < 4 * L₁.crossingCount := by omega
      have h6x : 6 + (leftTangleNat L₁ pos - 6) = leftTangleNat L₁ pos := by omega
      have h_eq := hrefL (leftTangleNat L₁ pos - 6) hx_lt
      rw [h6x, hleft_eq] at h_eq
      omega
  | fuel + 1, d₁, true, pos, hp => by
    dsimp only [cond] at hp ⊢
    rw [followToSlotNat_succ_true, followToSlotNat_succ_true]
    have htan_lt : tangleNat R₁ pos < 6 + 4 * R₁.crossingCount := tangleNat_lt_local R₁ hp
    have hright_eq : reflectTanglePos crossR shiftR (tangleNat R₁ pos) =
        tangleNat R₂ (reflectTanglePos crossR shiftR pos) := hR ⟨pos, hp⟩
    by_cases h6 : tangleNat R₁ pos < 6
    · have h6' : tangleNat R₂ (reflectTanglePos crossR shiftR pos) < 6 := by
        rw [← hright_eq]
        exact (reflectTanglePos_lt_six_iff crossR shiftR htan_lt).mpr h6
      simp only [h6, ↓reduceIte, h6']
      have ih := followToSlotNat_reflect crossL shiftL hL crossR shiftR hR reflectHalf
        hrefL hrefR hrefR_add fuel d₁ false (tangleNat R₁ pos) (by omega)
      have h5 : reflectTanglePos crossL (-shiftL) (tangleNat R₁ pos) =
          tangleNat R₂ (reflectTanglePos crossR shiftR pos) := by
        rw [← hright_eq, reflectTanglePos_lt_six _ _ h6, reflectTanglePos_lt_six _ _ h6]
      simpa [cond, h5] using ih
    · have h6' : ¬ tangleNat R₂ (reflectTanglePos crossR shiftR pos) < 6 := by
        rw [← hright_eq]
        exact mt (reflectTanglePos_lt_six_iff crossR shiftR htan_lt).mp h6
      simp only [h6, ↓reduceIte, h6']
      have hy_lt : tangleNat R₁ pos - 6 < 4 * R₁.crossingCount := by omega
      have h6y : 6 + (tangleNat R₁ pos - 6) = tangleNat R₁ pos := by omega
      have h_eq := hrefR (tangleNat R₁ pos - 6) hy_lt
      have h_le := hrefR_add (tangleNat R₁ pos - 6) hy_lt
      rw [h6y, hright_eq] at h_eq
      omega

private theorem gluedCrossinglessCount_verticalFlip (L R : EndType) :
    gluedCrossinglessCount (verticalFlip L) (verticalFlip R) = gluedCrossinglessCount L R := by
  cases L <;> cases R <;> decide

/-- Vertically symmetrical six-blade diagrams induce a planar shadow-reflection isomorphism
`IsShadowReflectedIso` between their glued `PDCode` diagrams. -/
theorem gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric
    {L₁ R₁ L₂ R₂ : EndType} (h : IsVerticallySymmetric L₁ R₁ L₂ R₂) :
    ∃ (cross : Fin (L₁.crossingCount + R₁.crossingCount) ≃
        Fin (L₂.crossingCount + R₂.crossingCount))
      (shift : Fin (L₁.crossingCount + R₁.crossingCount) → Fin 4),
      IsShadowReflectedIso (gluedPDCode L₁ R₁ (fun _ ↦ false))
        (gluedPDCode L₂ R₂ (fun _ ↦ false)) cross shift := by
  have hvf : L₂ = verticalFlip L₁ ∧ R₂ = verticalFlip R₁ :=
    (isVerticallySymmetric_iff L₁ R₁ L₂ R₂).mp h
  rcases h with ⟨⟨crossL, shiftL, hL⟩, ⟨crossR, shiftR, hR⟩⟩
  let cross : Fin (L₁.crossingCount + R₁.crossingCount) ≃
      Fin (L₂.crossingCount + R₂.crossingCount) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr crossL crossR).trans finSumFinEquiv)
  let shift : Fin (L₁.crossingCount + R₁.crossingCount) → Fin 4 := fun i ↦
    if hi : i.1 < L₁.crossingCount then -shiftL ⟨i.1, hi⟩
    else shiftR ⟨i.1 - L₁.crossingCount, by omega⟩
  refine ⟨cross, shift, gluedPDCode_halfEdge L₁ R₁ _, gluedPDCode_halfEdge L₂ R₂ _, ?_, ?_⟩
  · simp only [gluedPDCode_crossinglessComponentCount, hvf.1, hvf.2,
      gluedCrossinglessCount_verticalFlip]
  · let reflectHalf (x : ℕ) : ℕ :=
      if hx1 : x < 4 * L₁.crossingCount then
        ((-shiftL ⟨x / 4, by omega⟩ - ⟨x % 4, by omega⟩) : Fin 4).1 +
          4 * (crossL ⟨x / 4, by omega⟩).1
      else if hx2 : x < 4 * (L₁.crossingCount + R₁.crossingCount) then
        (shiftR ⟨(x - 4 * L₁.crossingCount) / 4, by omega⟩ -
            ⟨(x - 4 * L₁.crossingCount) % 4, by omega⟩).1 +
          4 * (L₂.crossingCount + (crossR ⟨(x - 4 * L₁.crossingCount) / 4, by omega⟩).1)
      else x
    have hcross_lt : ∀ (i : Fin (L₁.crossingCount + R₁.crossingCount))
        (hi : i.1 < L₁.crossingCount),
        (cross i).1 = (crossL ⟨i.1, hi⟩).1 := by
      intro i hi
      have hi' : i = finSumFinEquiv (.inl ⟨i.1, hi⟩) := Fin.ext rfl
      dsimp only [cross, Equiv.trans_apply]
      conv_lhs => rw [hi']
      rw [Equiv.symm_apply_apply]
      rfl
    have hcross_ge : ∀ (i : Fin (L₁.crossingCount + R₁.crossingCount))
        (hi : ¬ i.1 < L₁.crossingCount),
        (cross i).1 = L₂.crossingCount + (crossR ⟨i.1 - L₁.crossingCount, by omega⟩).1 := by
      intro i hi
      have hi' : i = finSumFinEquiv (.inr ⟨i.1 - L₁.crossingCount, by omega⟩) :=
        Fin.ext (by dsimp [finSumFinEquiv]; omega)
      dsimp only [cross, Equiv.trans_apply]
      conv_lhs => rw [hi']
      rw [Equiv.symm_apply_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have href_slot : ∀ (i : Fin (L₁.crossingCount + R₁.crossingCount)) (s : Fin 4),
        reflectHalf (slotFin _ (i, s)).1 = (slotFin _ (cross i, shift i - s)).1 := by
      intro i s
      rw [slotFin_val, slotFin_val]
      by_cases hi : i.1 < L₁.crossingCount
      · have hx1 : s.1 + 4 * i.1 < 4 * L₁.crossingCount := by omega
        have hdiv : (s.1 + 4 * i.1) / 4 = i.1 := by omega
        have hmod : (s.1 + 4 * i.1) % 4 = s.1 := by omega
        simp only [reflectHalf, hx1, ↓reduceDIte, shift, hi, hcross_lt i hi]
        congr 2
        · simp [hdiv, hmod]
        · simp [hdiv]
      · have hx1 : ¬ s.1 + 4 * i.1 < 4 * L₁.crossingCount := by omega
        have hx2 : s.1 + 4 * i.1 < 4 * (L₁.crossingCount + R₁.crossingCount) := by omega
        have hdiv : (s.1 + 4 * i.1 - 4 * L₁.crossingCount) / 4 = i.1 - L₁.crossingCount := by
          omega
        have hmod : (s.1 + 4 * i.1 - 4 * L₁.crossingCount) % 4 = s.1 := by omega
        simp only [reflectHalf, hx1, hx2, ↓reduceDIte, shift, hi, hcross_ge i hi]
        congr 2
        · simp [hdiv, hmod]
        · simp [hdiv]
    have hrefL : ∀ x < 4 * L₁.crossingCount,
        reflectTanglePos crossL (-shiftL) (6 + x) = 6 + reflectHalf x := by
      intro x hx
      have h6 : ¬ (6 + x) < 6 := by omega
      have hlt : 6 + x < 6 + 4 * L₁.crossingCount := by omega
      rw [reflectTanglePos_slot crossL (-shiftL) h6 hlt]
      simp only [reflectHalf, hx, ↓reduceDIte]
      have hsub : 6 + x - 6 = x := by omega
      simp only [hsub, Pi.neg_apply]; omega
    have hrefR : ∀ y < 4 * R₁.crossingCount,
        reflectTanglePos crossR shiftR (6 + y) =
          6 + (reflectHalf (y + 4 * L₁.crossingCount) - 4 * L₂.crossingCount) := by
      intro y hy
      have h6 : ¬ (6 + y) < 6 := by omega
      have hlt : 6 + y < 6 + 4 * R₁.crossingCount := by omega
      have hx1 : ¬ y + 4 * L₁.crossingCount < 4 * L₁.crossingCount := by omega
      have hx2 : y + 4 * L₁.crossingCount < 4 * (L₁.crossingCount + R₁.crossingCount) := by
        omega
      rw [reflectTanglePos_slot crossR shiftR h6 hlt]
      simp only [reflectHalf, hx1, hx2, ↓reduceDIte]
      have hsub : 6 + y - 6 = y := by omega
      have hsub2 : y + 4 * L₁.crossingCount - 4 * L₁.crossingCount = y := by omega
      simp only [hsub, hsub2]
      omega
    have hrefR_add : ∀ y < 4 * R₁.crossingCount,
        4 * L₂.crossingCount ≤ reflectHalf (y + 4 * L₁.crossingCount) := by
      intro y hy
      have hx1 : ¬ y + 4 * L₁.crossingCount < 4 * L₁.crossingCount := by omega
      have hx2 : y + 4 * L₁.crossingCount < 4 * (L₁.crossingCount + R₁.crossingCount) := by
        omega
      simp only [reflectHalf, hx1, hx2, ↓reduceDIte]
      omega
    have hfollow := followToSlotNat_reflect crossL shiftL hL crossR shiftR hR reflectHalf
      hrefL hrefR hrefR_add
    intro i s
    dsimp only
    apply Fin.ext
    have hLHS : ((gluedPDCode L₂ R₂ (fun _ ↦ false)).edgePair.val
        (slotFin _ (cross i, shift i - s))).1 =
        gluedEdgeNat L₂ R₂ (slotFin _ (cross i, shift i - s)).1 := by
      rw [gluedPDCode_edgePair_apply, gluedEdgeFun_val]
    rw [hLHS, gluedEdgeNat_eq]
    set j := (slotFin _).symm
      ((gluedPDCode L₁ R₁ (fun _ ↦ false)).edgePair.val (slotFin _ (i, s)))
    have hj_val : (slotFin _ j).1 =
        ((gluedPDCode L₁ R₁ (fun _ ↦ false)).edgePair.val (slotFin _ (i, s))).1 := by
      simp [j]
    have hRHS : (slotFin _ (cross j.1, shift j.1 - j.2)).1 =
        reflectHalf (gluedEdgeNat L₁ R₁ (slotFin _ (i, s)).1) := by
      rw [← href_slot j.1 j.2, hj_val, gluedPDCode_edgePair_apply, gluedEdgeFun_val]
    rw [hRHS, gluedEdgeNat_eq]
    by_cases hi : i.1 < L₁.crossingCount
    · have hx1 : (slotFin _ (i, s)).1 < 4 * L₁.crossingCount := by rw [slotFin_val]; omega
      have hy1 : (slotFin _ (cross i, shift i - s)).1 < 4 * L₂.crossingCount := by
        rw [slotFin_val, hcross_lt i hi]; have := (crossL ⟨i.1, hi⟩).isLt; omega
      simp only [hx1, ↓reduceIte, hy1]
      have hx_eq : 6 + (slotFin _ (cross i, shift i - s)).1 =
          reflectTanglePos crossL (-shiftL) (6 + (slotFin _ (i, s)).1) := by
        rw [hrefL _ hx1, href_slot i s]
      have hfl := hfollow 8 (slotFin _ (i, s)).1 false (6 + (slotFin _ (i, s)).1)
        (by dsimp only [cond]; omega)
      dsimp only [cond] at hfl
      rw [href_slot i s, ← hx_eq] at hfl
      exact hfl.symm
    · have hx1 : ¬ (slotFin _ (i, s)).1 < 4 * L₁.crossingCount := by rw [slotFin_val]; omega
      have hx2 : (slotFin _ (i, s)).1 < 4 * (L₁.crossingCount + R₁.crossingCount) := by
        rw [slotFin_val]; omega
      have hy1 : ¬ (slotFin _ (cross i, shift i - s)).1 < 4 * L₂.crossingCount := by
        rw [slotFin_val, hcross_ge i hi]; omega
      have hy2 : (slotFin _ (cross i, shift i - s)).1 <
          4 * (L₂.crossingCount + R₂.crossingCount) :=
        (slotFin _ (cross i, shift i - s)).isLt
      simp only [hx1, hx2, ↓reduceIte, hy1, hy2]
      have hy_sub : (slotFin _ (i, s)).1 - 4 * L₁.crossingCount < 4 * R₁.crossingCount := by
        omega
      have hy_add : ((slotFin _ (i, s)).1 - 4 * L₁.crossingCount) + 4 * L₁.crossingCount =
          (slotFin _ (i, s)).1 := by omega
      have h_eqR := hrefR ((slotFin _ (i, s)).1 - 4 * L₁.crossingCount) hy_sub
      rw [hy_add, href_slot i s] at h_eqR
      have hy_eq : 6 + ((slotFin _ (cross i, shift i - s)).1 - 4 * L₂.crossingCount) =
          reflectTanglePos crossR shiftR (6 + ((slotFin _ (i, s)).1 - 4 * L₁.crossingCount)) :=
        h_eqR.symm
      have hfl := hfollow 8 (slotFin _ (i, s)).1 true
        (6 + ((slotFin _ (i, s)).1 - 4 * L₁.crossingCount)) (by dsimp only [cond]; omega)
      dsimp only [cond] at hfl
      rw [href_slot i s, ← hy_eq] at hfl
      exact hfl.symm

/-- Vertically symmetrical six-blade diagrams have equal link component counts for all crossing
assignments. -/
theorem gluedPDCode_componentCount_eq_of_isVerticallySymmetric
    {L₁ R₁ L₂ R₂ : EndType} (h : IsVerticallySymmetric L₁ R₁ L₂ R₂)
    (b₁ : Fin (L₁.crossingCount + R₁.crossingCount) → Bool)
    (b₂ : Fin (L₂.crossingCount + R₂.crossingCount) → Bool) :
    (gluedPDCode L₁ R₁ b₁).componentCount = (gluedPDCode L₂ R₂ b₂).componentCount := by
  obtain ⟨cross, shift, hiso⟩ := gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h
  have h0 := hiso.componentCount_eq
  have hb1 : (gluedPDCode L₁ R₁ b₁).componentCount =
      (gluedPDCode L₁ R₁ (fun _ ↦ false)).componentCount := by
    have hturn : (gluedPDCode L₁ R₁ b₁).crossingTurn =
        (gluedPDCode L₁ R₁ (fun _ ↦ false)).crossingTurn := by
      rw [PDCode.crossingTurn_def, PDCode.crossingTurn_def,
        gluedPDCode_halfEdge, gluedPDCode_halfEdge]
    have hedge : (gluedPDCode L₁ R₁ b₁).edgePair =
        (gluedPDCode L₁ R₁ (fun _ ↦ false)).edgePair := by
      apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
      simp only [gluedPDCode_edgePair_apply]
    have hperm : (gluedPDCode L₁ R₁ b₁).componentPerm =
        (gluedPDCode L₁ R₁ (fun _ ↦ false)).componentPerm := by
      rw [PDCode.componentPerm_def, PDCode.componentPerm_def, hturn, hedge]
    rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
      PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
      hperm, gluedPDCode_crossinglessComponentCount, gluedPDCode_crossinglessComponentCount]
  have hb2 : (gluedPDCode L₂ R₂ b₂).componentCount =
      (gluedPDCode L₂ R₂ (fun _ ↦ false)).componentCount := by
    have hturn : (gluedPDCode L₂ R₂ b₂).crossingTurn =
        (gluedPDCode L₂ R₂ (fun _ ↦ false)).crossingTurn := by
      rw [PDCode.crossingTurn_def, PDCode.crossingTurn_def,
        gluedPDCode_halfEdge, gluedPDCode_halfEdge]
    have hedge : (gluedPDCode L₂ R₂ b₂).edgePair =
        (gluedPDCode L₂ R₂ (fun _ ↦ false)).edgePair := by
      apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
      simp only [gluedPDCode_edgePair_apply]
    have hperm : (gluedPDCode L₂ R₂ b₂).componentPerm =
        (gluedPDCode L₂ R₂ (fun _ ↦ false)).componentPerm := by
      rw [PDCode.componentPerm_def, PDCode.componentPerm_def, hturn, hedge]
    rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
      PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
      hperm, gluedPDCode_crossinglessComponentCount, gluedPDCode_crossinglessComponentCount]
  rw [hb1, hb2, h0]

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

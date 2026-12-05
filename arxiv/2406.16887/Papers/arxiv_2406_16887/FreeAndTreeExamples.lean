module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16887.CyclicDihedralExamples
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Infinite Dihedral, Free Product, and Rooted Tree Examples (Section 3.1)

Formalization of the remaining compiled examples from Section 3.1 of Néstor Jara and Emir Molina,
*Generalized nonautonomous dynamics through groupoid morphisms* (`arXiv:2406.16887`):
- Infinite dihedral group `D_∞ = ⟨a, b | a² = b² = e⟩` and Examples 3.21–3.22;
- Free product `C_2 ∗ C_3 = ⟨a, b | a² = b³ = e⟩`, normal forms, and Example 3.23 on prodiscrete
  `ℕ → Fin 3`;
- Free groups `F_2` and `F_n` acting via localized subtree automorphisms on rooted `d`-ary trees
  (Examples 3.24–3.26).
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

/-! ### 1. Infinite dihedral group `D_∞` (Examples 3.21–3.22) -/

/-- The infinite dihedral group `D_∞ = ⟨a, b | a² = b² = e⟩`. -/
abbrev DInfGroup : Type :=
  PresentedGroup ({FreeGroup.of true ^ 2, FreeGroup.of false ^ 2} : Set (FreeGroup Bool))

/-- Canonical homomorphism `D_∞ →* DihedralGroup 0` identifying `a ↦ sr 0` and `b ↦ sr 1`. -/
def dInfToDihedral : DInfGroup →* DihedralGroup 0 :=
  PresentedGroup.toGroup (f := fun b ↦ if b then DihedralGroup.sr 0 else DihedralGroup.sr 1)
    fun r hr ↦ by rcases hr with rfl | rfl <;> simp [sq, DihedralGroup.sr_mul_sr]

/-- Canonical coercion `ZMod 0 → ℤ` (since `ZMod 0 = ℤ`). -/
def zmodZeroToInt (k : ZMod 0) : ℤ := k

/-- Alternating word length in `D_∞` computed in `DihedralGroup 0`. -/
def dInfWordLen : DihedralGroup 0 → ℕ
  | DihedralGroup.r k => 2 * (zmodZeroToInt k).natAbs
  | DihedralGroup.sr k => (2 * zmodZeroToInt k - 1).natAbs

/-- `true` iff the reduced alternating word in `D_∞` begins with `a = sr 0`. -/
def dInfBeginsA : DihedralGroup 0 → Bool
  | DihedralGroup.r k => decide (0 < zmodZeroToInt k)
  | DihedralGroup.sr k => decide (zmodZeroToInt k ≤ 0)

/-- `true` iff the reduced alternating word in `D_∞` begins with `b = sr 1`. -/
def dInfBeginsB : DihedralGroup 0 → Bool
  | DihedralGroup.r k => decide (zmodZeroToInt k < 0)
  | DihedralGroup.sr k => decide (0 < zmodZeroToInt k)

private theorem dInf_mul_a_props (w : DihedralGroup 0) :
    dInfBeginsA (DihedralGroup.sr 0 * w) = !dInfBeginsA w ∧
      (dInfBeginsA w = false → dInfWordLen (DihedralGroup.sr 0 * w) = dInfWordLen w + 1) ∧
      (dInfBeginsA w = true → dInfWordLen w = dInfWordLen (DihedralGroup.sr 0 * w) + 1) := by
  cases w with
  | r k =>
    simp only [DihedralGroup.sr_mul_r, dInfBeginsA, dInfWordLen, zero_add]
    by_cases hk : 0 < zmodZeroToInt k <;> simp [hk] <;> omega
  | sr k =>
    simp only [DihedralGroup.sr_mul_sr, dInfBeginsA, dInfWordLen, sub_zero]
    by_cases hk : zmodZeroToInt k ≤ 0 <;> simp [hk] <;> omega

private theorem dInf_mul_b_props (w : DihedralGroup 0) :
    dInfBeginsB (DihedralGroup.sr 1 * w) = !dInfBeginsB w ∧
      (dInfBeginsB w = false → dInfWordLen (DihedralGroup.sr 1 * w) = dInfWordLen w + 1) ∧
      (dInfBeginsB w = true → dInfWordLen w = dInfWordLen (DihedralGroup.sr 1 * w) + 1) := by
  cases w with
  | r k =>
    simp only [DihedralGroup.sr_mul_r, dInfBeginsB, dInfWordLen,
      show zmodZeroToInt (1 + k) = 1 + zmodZeroToInt k from rfl]
    by_cases hk : zmodZeroToInt k < 0 <;> simp [hk] <;> omega
  | sr k =>
    simp only [DihedralGroup.sr_mul_sr, dInfBeginsB, dInfWordLen,
      show zmodZeroToInt (k - 1) = zmodZeroToInt k - 1 from rfl]
    by_cases hk : 0 < zmodZeroToInt k <;> simp [hk] <;> omega

private theorem dInfToDihedral_a : dInfToDihedral (PresentedGroup.of true) = DihedralGroup.sr 0 :=
  by simp [dInfToDihedral, PresentedGroup.toGroup.of]

private theorem dInfToDihedral_b : dInfToDihedral (PresentedGroup.of false) = DihedralGroup.sr 1 :=
  by simp [dInfToDihedral, PresentedGroup.toGroup.of]

/-- Cotranslation of `D_∞` determined by two arbitrary sequences `g, h : ℕ → M` (lines 708–709).
-/
noncomputable def dInfCotranslationOfSeqs {M : Type*} [Group M] (g h : ℕ → M) :
    DInfGroup → DInfGroup → M :=
  let A_pres : Bool → DInfGroup → M := fun b η ↦ let w := dInfToDihedral η
    if b then if dInfBeginsA w then g (dInfWordLen w - 1) else (g (dInfWordLen w))⁻¹
    else if dInfBeginsB w then h (dInfWordLen w - 1) else (h (dInfWordLen w))⁻¹
  have hrel : PreservesRelations
      ({FreeGroup.of true ^ 2, FreeGroup.of false ^ 2} : Set (FreeGroup Bool))
      PresentedGroup.of A_pres := by
    rintro _ (rfl | rfl) η
    · simp only [sq, freeGroupWordCocycle_mul, freeGroupWordCocycle_of, FreeGroup.lift_apply_of,
        A_pres, ↓reduceIte, map_mul, dInfToDihedral_a]
      generalize dInfToDihedral η = w
      obtain ⟨hb, hfalse, htrue⟩ := dInf_mul_a_props w
      cases hba : dInfBeginsA w <;> simp [hba, hb, hfalse, htrue]
    · simp only [sq, freeGroupWordCocycle_mul, freeGroupWordCocycle_of, FreeGroup.lift_apply_of,
        A_pres, Bool.false_eq_true, ↓reduceIte, map_mul, dInfToDihedral_b]
      generalize dInfToDihedral η = w
      obtain ⟨hb, hfalse, htrue⟩ := dInf_mul_b_props w
      cases hbb : dInfBeginsB w <;> simp [hbb, hb, hfalse, htrue]
  (presentedGroupCotranslationEquiv _ M ⟨A_pres, hrel⟩).1

theorem isCotranslation_dInfCotranslationOfSeqs {M : Type*} [Group M] (g h : ℕ → M) :
    IsCotranslation (dInfCotranslationOfSeqs g h) := (presentedGroupCotranslationEquiv _ M _).2

private def dInfAltWords : ℕ → DInfGroup × DInfGroup
  | 0 => (1, 1)
  | n + 1 =>
    let p := dInfAltWords n
    (PresentedGroup.of true * p.2, PresentedGroup.of false * p.1)

private theorem dInfToDihedral_altWords (n : ℕ) :
    (dInfBeginsA (dInfToDihedral (dInfAltWords (n + 1)).1) = true ∧
      dInfWordLen (dInfToDihedral (dInfAltWords (n + 1)).1) = n + 1) ∧
    (dInfBeginsB (dInfToDihedral (dInfAltWords (n + 1)).2) = true ∧
      dInfWordLen (dInfToDihedral (dInfAltWords (n + 1)).2) = n + 1) := by
  have hformula (k : ℕ) :
      (dInfToDihedral (dInfAltWords (k * 2)).1 = DihedralGroup.r (k : ℤ) ∧
        dInfToDihedral (dInfAltWords (k * 2)).2 = DihedralGroup.r (-(k : ℤ))) ∧
      (dInfToDihedral (dInfAltWords (k * 2 + 1)).1 = DihedralGroup.sr (-(k : ℤ)) ∧
        dInfToDihedral (dInfAltWords (k * 2 + 1)).2 = DihedralGroup.sr ((k : ℤ) + 1)) := by
    induction k with
    | zero =>
      refine ⟨⟨by simp [dInfAltWords], by simp [dInfAltWords]⟩, ⟨?_, ?_⟩⟩
      · simp [dInfAltWords, dInfToDihedral_a]
      · simp [dInfAltWords, dInfToDihedral_b]
    | succ k ih =>
      obtain ⟨_, ⟨h21, h22⟩⟩ := ih
      have hstep : dInfAltWords ((k + 1) * 2) =
          (PresentedGroup.of true * (dInfAltWords (k * 2 + 1)).2,
            PresentedGroup.of false * (dInfAltWords (k * 2 + 1)).1) := by
        rw [Nat.succ_mul]; rfl
      have h_even1 : dInfToDihedral (dInfAltWords ((k + 1) * 2)).1 =
          DihedralGroup.r ((k + 1 : ℕ) : ℤ) := by
        rw [hstep, map_mul, dInfToDihedral_a, h22, DihedralGroup.sr_mul_sr]
        exact congrArg DihedralGroup.r (by push_cast; ring)
      have h_even2 : dInfToDihedral (dInfAltWords ((k + 1) * 2)).2 =
          DihedralGroup.r (-((k + 1 : ℕ) : ℤ)) := by
        rw [hstep, map_mul, dInfToDihedral_b, h21, DihedralGroup.sr_mul_sr]
        exact congrArg DihedralGroup.r (by push_cast; ring)
      refine ⟨⟨h_even1, h_even2⟩, ⟨?_, ?_⟩⟩
      · simp only [dInfAltWords, map_mul, dInfToDihedral_a, h_even2, DihedralGroup.sr_mul_r]
        exact congrArg DihedralGroup.sr (by push_cast; ring)
      · simp only [dInfAltWords, map_mul, dInfToDihedral_b, h_even1, DihedralGroup.sr_mul_r]
        exact congrArg DihedralGroup.sr (by push_cast; ring)
  rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : dInfAltWords (n + 1) = dInfAltWords (k * 2) := by
      congr 1
      omega
    obtain ⟨⟨h1, h2⟩, _⟩ := hformula k
    rw [h2k, h1, h2]
    simp only [dInfBeginsA, dInfBeginsB, dInfWordLen, zmodZeroToInt]
    have hk_pos : 0 < k := by omega
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> omega
  · have h2k1 : dInfAltWords (n + 1) = dInfAltWords (k * 2 + 1) := by
      congr 1
      omega
    obtain ⟨_, ⟨h1, h2⟩⟩ := hformula k
    rw [h2k1, h1, h2]
    simp only [dInfBeginsA, dInfBeginsB, dInfWordLen, zmodZeroToInt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> omega

/-- Classical-action characterization for `D_∞` (line 708): `dInfCotranslationOfSeqs g h` arises
from a group homomorphism `D_∞ →* M` if and only if both sequences `{g_n}` and `{h_n}` are constant
and equal to involutions (`g 0 * g 0 = 1` and `h 0 * h 0 = 1`). -/
theorem dInfCotranslationOfSeqs_eq_monoidHom_iff {M : Type*} [Group M] (g h : ℕ → M) :
    (∃ γ : DInfGroup →* M, dInfCotranslationOfSeqs g h = cotranslationOfMonoidHom γ) ↔
      (∀ n, g n = g 0) ∧ g 0 * g 0 = 1 ∧ (∀ n, h n = h 0) ∧ h 0 * h 0 = 1 := by
  have ha (η : DInfGroup) : dInfCotranslationOfSeqs g h η (PresentedGroup.of true) =
      if dInfBeginsA (dInfToDihedral η) then g (dInfWordLen (dInfToDihedral η) - 1)
      else (g (dInfWordLen (dInfToDihedral η)))⁻¹ :=
    presentedGroupCotranslationEquiv_apply_of _ _ _ true η
  have hb (η : DInfGroup) : dInfCotranslationOfSeqs g h η (PresentedGroup.of false) =
      if dInfBeginsB (dInfToDihedral η) then h (dInfWordLen (dInfToDihedral η) - 1)
      else (h (dInfWordLen (dInfToDihedral η)))⁻¹ :=
    presentedGroupCotranslationEquiv_apply_of _ _ _ false η
  have hr0 : (1 : DihedralGroup 0) = DihedralGroup.r 0 := rfl
  constructor
  · rintro ⟨γ, hγ⟩
    have ha0_inv : (g 0)⁻¹ = γ (PresentedGroup.of true) := by
      have h1 := (ha 1).symm
      rw [hγ, map_one, hr0] at h1
      simpa [dInfBeginsA, dInfWordLen, zmodZeroToInt, cotranslationOfMonoidHom_apply] using h1
    have ha_seq (n : ℕ) : g n = γ (PresentedGroup.of true) := by
      have h1 := (ha (dInfAltWords (n + 1)).1).symm
      obtain ⟨⟨hba, hlen⟩, _⟩ := dInfToDihedral_altWords n
      rw [hγ, hba, hlen] at h1
      simpa [cotranslationOfMonoidHom_apply] using h1
    have hb0_inv : (h 0)⁻¹ = γ (PresentedGroup.of false) := by
      have h1 := (hb 1).symm
      rw [hγ, map_one, hr0] at h1
      simpa [dInfBeginsB, dInfWordLen, zmodZeroToInt, cotranslationOfMonoidHom_apply] using h1
    have hb_seq (n : ℕ) : h n = γ (PresentedGroup.of false) := by
      have h1 := (hb (dInfAltWords (n + 1)).2).symm
      obtain ⟨_, ⟨hbb, hlen⟩⟩ := dInfToDihedral_altWords n
      rw [hγ, hbb, hlen] at h1
      simpa [cotranslationOfMonoidHom_apply] using h1
    refine ⟨fun n ↦ (ha_seq n).trans (ha_seq 0).symm, ?_,
      fun n ↦ (hb_seq n).trans (hb_seq 0).symm, ?_⟩
    · have hinv : (g 0)⁻¹ = g 0 := ha0_inv.trans (ha_seq 0).symm
      calc
        g 0 * g 0 = (g 0)⁻¹ * g 0 := by rw [hinv]
        _ = 1 := inv_mul_cancel _
    · have hinv : (h 0)⁻¹ = h 0 := hb0_inv.trans (hb_seq 0).symm
      calc
        h 0 * h 0 = (h 0)⁻¹ * h 0 := by rw [hinv]
        _ = 1 := inv_mul_cancel _
  · rintro ⟨hg, hg0, hh, hh0⟩
    have hginv : (g 0)⁻¹ = g 0 := inv_eq_of_mul_eq_one_left hg0
    have hhinv : (h 0)⁻¹ = h 0 := inv_eq_of_mul_eq_one_left hh0
    let γ : DInfGroup →* M :=
      PresentedGroup.toGroup (f := fun b ↦ if b then g 0 else h 0) fun r hr ↦ by
        rcases hr with rfl | rfl <;> simp [sq, hg0, hh0]
    refine ⟨γ, ?_⟩
    have heq_sub :
        (⟨dInfCotranslationOfSeqs g h, isCotranslation_dInfCotranslationOfSeqs g h⟩ :
          {Z : DInfGroup → DInfGroup → M // IsCotranslation Z}) =
        ⟨cotranslationOfMonoidHom γ, isCotranslation_cotranslationOfMonoidHom γ⟩ := by
      apply (presentedGroupCotranslationEquiv _ M).symm.injective
      ext b η
      cases b with
      | true =>
        change dInfCotranslationOfSeqs g h η (PresentedGroup.of true) = γ (PresentedGroup.of true)
        rw [ha, PresentedGroup.toGroup.of]
        simp only [↓reduceIte, hg, hginv, ite_self]
      | false =>
        change dInfCotranslationOfSeqs g h η (PresentedGroup.of false) = γ (PresentedGroup.of false)
        rw [hb, PresentedGroup.toGroup.of]
        simp only [Bool.false_eq_true, ↓reduceIte, hh, hhinv, ite_self]
    exact congrArg Subtype.val heq_sub

/-- Horizontal shift homeomorphism `(x, y) ↦ (x + 1, y)` on `ℝ × ℝ` in Example 3.21. -/
def ex320HorizShift : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl ℝ)

/-- `D_∞` cotranslation on `ℝ × ℝ` built from `g_n = f^n` and rotations by `π / 2^{n+1}`
(Example 3.21). -/
noncomputable def ex320Cotranslation : DInfGroup → DInfGroup → ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :=
  dInfCotranslationOfSeqs (fun n ↦ ex320HorizShift ^ n)
    (fun n ↦ rot2DHomeo (Real.pi / (2 : ℝ) ^ (n + 1)))

theorem isCotranslation_ex320 : IsCotranslation ex320Cotranslation :=
  isCotranslation_dInfCotranslationOfSeqs _ _

private theorem rot2D_inv_pi_pow (k : ℕ) :
    (rot2DHomeo (Real.pi / (2 : ℝ) ^ k))⁻¹ = rot2DHomeo (-(Real.pi / (2 : ℝ) ^ k)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← rot2DHomeo_add]
  rw [show -(Real.pi / (2 : ℝ) ^ k) + Real.pi / (2 : ℝ) ^ k = 2 * Real.pi * (0 : ℤ) by ring]
  exact rot2DHomeo_two_pi_mul_int 0

theorem ex320_explicit_evaluations : let a : DInfGroup := PresentedGroup.of true
    let b : DInfGroup := PresentedGroup.of false
    ex320Cotranslation (b * a * b) (a * b) = ex320HorizShift * rot2DHomeo (Real.pi / (2 : ℝ) ^ 3) ∧
    ex320Cotranslation (a * b * a * b) (a * b) =
      ex320HorizShift⁻¹ ^ 5 * rot2DHomeo (-(Real.pi / (2 : ℝ) ^ 5)) ∧
    ex320Cotranslation (a * b) (a * b * a * b * a) = ex320HorizShift⁻¹ ^ 2 *
        rot2DHomeo (Real.pi / 2 - Real.pi / 4) * ex320HorizShift := by
  intro a b
  have hZ := isCotranslation_ex320
  have ha (η : DInfGroup) : ex320Cotranslation η a =
      if dInfBeginsA (dInfToDihedral η) then ex320HorizShift ^ (dInfWordLen (dInfToDihedral η) - 1)
      else (ex320HorizShift ^ (dInfWordLen (dInfToDihedral η)))⁻¹ :=
    presentedGroupCotranslationEquiv_apply_of _ _ _ true η
  have hb (η : DInfGroup) : ex320Cotranslation η b = if dInfBeginsB (dInfToDihedral η) then
        rot2DHomeo (Real.pi / (2 : ℝ) ^ (dInfWordLen (dInfToDihedral η) - 1 + 1))
      else (rot2DHomeo (Real.pi / (2 : ℝ) ^ (dInfWordLen (dInfToDihedral η) + 1)))⁻¹ :=
    presentedGroupCotranslationEquiv_apply_of _ _ _ false η
  have hr (u : DInfGroup) (k : ZMod 0) (h : dInfToDihedral u = DihedralGroup.r k) := h
  have hsr (u : DInfGroup) (k : ZMod 0) (h : dInfToDihedral u = DihedralGroup.sr k) := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ (b * a * b) b a, ha, hb,
      hr (b * (b * a * b)) 1 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]),
      hsr (b * a * b) 2 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]; congr 1)]
    simp only [dInfWordLen, dInfBeginsA, dInfBeginsB, zmodZeroToInt]
    norm_num
  · rw [hZ (a * b * a * b) b a, ha, hb,
      hsr (b * (a * b * a * b)) 3 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]; congr 1),
      hr (a * b * a * b) 2 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]; congr 1)]
    simp only [dInfWordLen, dInfBeginsA, dInfBeginsB, zmodZeroToInt]
    norm_num
    rw [show Real.pi / 32 = Real.pi / (2 : ℝ) ^ 5 by norm_num, rot2D_inv_pi_pow 5]
  · rw [show a * b * a * b * a = a * (b * (a * (b * a))) by group,
      hZ (a * b) (b * (a * (b * a))) a, hZ (a * b) (a * (b * a)) b,
      hZ (a * b) (b * a) a, hZ (a * b) a b, ha, hb, ha, hb, ha,
      hr (a * b) 1 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]),
      hsr (a * (a * b)) 1 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]),
      hr (b * a * (a * b)) 0 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]),
      hsr (a * (b * a) * (a * b)) 0 (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b]),
      hr (b * (a * (b * a)) * (a * b)) (-1) (by simp [a, b, dInfToDihedral_a, dInfToDihedral_b])]
    simp only [dInfWordLen, dInfBeginsA, dInfBeginsB, zmodZeroToInt]
    norm_num
    rw [show Real.pi / 4 = Real.pi / (2 : ℝ) ^ 2 by norm_num, rot2D_inv_pi_pow 2,
      ← mul_assoc (rot2DHomeo _), ← rot2DHomeo_add]
    simp only [mul_assoc]
    congr 2
    rw [show -(Real.pi / (2 : ℝ) ^ 2) + Real.pi / 2 = Real.pi / 2 - Real.pi / 4 by ring]
    norm_num

/-- Reflection across the line through the origin at angle `φ` in `ℝ × ℝ`. -/
noncomputable def lineReflection2DHomeo (φ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  linear2DHomeo (Real.cos (2 * φ)) (Real.sin (2 * φ)) (Real.sin (2 * φ)) (-Real.cos (2 * φ))
    (Real.cos (2 * φ)) (Real.sin (2 * φ)) (Real.sin (2 * φ)) (-Real.cos (2 * φ))
    (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq]) (by ring) (by ring)
    (by rw [neg_mul_neg, ← sq, ← sq, add_comm, Real.cos_sq_add_sin_sq])
    (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq]) (by ring) (by ring)
    (by rw [neg_mul_neg, ← sq, ← sq, add_comm, Real.cos_sq_add_sin_sq])

/-- `D_∞` cotranslation on `ℝ × ℝ` generated by reflections `L_n` and rotations `θ_{ζ_n}`
(Example 3.22). -/
noncomputable def ex321Cotranslation (φ ζ : ℕ → ℝ) :
    DInfGroup → DInfGroup → ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :=
  dInfCotranslationOfSeqs (fun n ↦ lineReflection2DHomeo (φ n)) (fun n ↦ rot2DHomeo (ζ n))

theorem isCotranslation_ex321 (φ ζ : ℕ → ℝ) : IsCotranslation (ex321Cotranslation φ ζ) :=
  isCotranslation_dInfCotranslationOfSeqs _ _

/-! ### 2. Free product `C_2 ∗ C_3` and Example 3.23 (lines 771–803) -/

/-- The free product `C_2 ∗ C_3 = ⟨a, b | a² = b³ = e⟩`. -/
abbrev C2FreeC3Group : Type :=
  PresentedGroup ({FreeGroup.of true ^ 2, FreeGroup.of false ^ 3} : Set (FreeGroup Bool))

/-- Left multiplication by `a` on alternating `C_2 ∗ C_3` normal-form lists. -/
def mulANormalC2C3 : List (Unit ⊕ ZMod 3) → List (Unit ⊕ ZMod 3)
  | [] => [Sum.inl ()]
  | Sum.inl _ :: t => t
  | Sum.inr j :: t => Sum.inl () :: Sum.inr j :: t

/-- Left multiplication by `b` on alternating `C_2 ∗ C_3` normal-form lists. -/
def mulBNormalC2C3 : List (Unit ⊕ ZMod 3) → List (Unit ⊕ ZMod 3)
  | [] => [Sum.inr 1]
  | Sum.inl u :: t => Sum.inr 1 :: Sum.inl u :: t
  | Sum.inr j :: t => if j + 1 = 0 then t else Sum.inr (j + 1) :: t

/-- Predicate characterizing reduced alternating words in `C_2 ∗ C_3`. -/
def IsValidC2C3NF : List (Unit ⊕ ZMod 3) → Prop
  | [] => True
  | [Sum.inl _] => True
  | [Sum.inr j] => j ≠ 0
  | Sum.inl _ :: Sum.inr j :: t => IsValidC2C3NF (Sum.inr j :: t)
  | Sum.inr j :: Sum.inl u :: t => j ≠ 0 ∧ IsValidC2C3NF (Sum.inl u :: t)
  | _ :: _ :: _ => False

theorem isValidC2C3NF_mulA {l : List (Unit ⊕ ZMod 3)} (hl : IsValidC2C3NF l) :
    IsValidC2C3NF (mulANormalC2C3 l) := by
  rcases l with _ | ⟨⟨⟩ | j, _ | ⟨⟨⟩ | j', t⟩⟩ <;> simp_all [mulANormalC2C3, IsValidC2C3NF]

theorem isValidC2C3NF_mulB {l : List (Unit ⊕ ZMod 3)} (hl : IsValidC2C3NF l) :
    IsValidC2C3NF (mulBNormalC2C3 l) := by
  rcases l with _ | ⟨⟨⟩ | j, _ | ⟨⟨⟩ | j', t⟩⟩ <;> try exact False.elim hl
  · exact (by decide : (1 : ZMod 3) ≠ 0)
  · exact ⟨by decide, trivial⟩
  · exact ⟨by decide, hl⟩
  · dsimp only [mulBNormalC2C3]; split_ifs with hj; exacts [trivial, hj]
  · dsimp only [mulBNormalC2C3]; split_ifs with hj; exacts [hl.2, ⟨hj, hl.2⟩]

theorem mulANormalC2C3_invol {w : List (Unit ⊕ ZMod 3)} (hw : IsValidC2C3NF w) :
    mulANormalC2C3 (mulANormalC2C3 w) = w := by
  rcases w with _ | ⟨⟨⟩ | j, _ | ⟨⟨⟩ | j', t⟩⟩ <;> simp_all [mulANormalC2C3, IsValidC2C3NF]

private theorem zmod3_cases_ne_zero {j : ZMod 3} (hj : j ≠ 0) : j = 1 ∨ j = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, ((k : ℕ) : ZMod 3) = j :=
    ⟨⟨j.val, ZMod.val_lt _⟩, ZMod.natCast_zmod_val j⟩
  fin_cases k
  exacts [absurd rfl hj, Or.inl rfl, Or.inr rfl]

private theorem mulBNormalC2C3_step1 (t : List (Unit ⊕ ZMod 3)) :
    mulBNormalC2C3 (Sum.inr (1 : ZMod 3) :: t) = Sum.inr (2 : ZMod 3) :: t := by
  dsimp only [mulBNormalC2C3]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), show (1 : ZMod 3) + 1 = 2 by decide]

private theorem mulBNormalC2C3_step2 (t : List (Unit ⊕ ZMod 3)) :
    mulBNormalC2C3 (Sum.inr (2 : ZMod 3) :: t) = t := by
  dsimp only [mulBNormalC2C3]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (2 : ZMod 3) + 1 = 0) h

theorem mulBNormalC2C3_order3 {w : List (Unit ⊕ ZMod 3)} (hw : IsValidC2C3NF w) :
    mulBNormalC2C3 (mulBNormalC2C3 (mulBNormalC2C3 w)) = w := by
  rcases w with _ | ⟨⟨⟩ | j, _ | ⟨⟨⟩ | j', t⟩⟩ <;> try exact False.elim hw
  · decide
  · exact Eq.trans (congrArg mulBNormalC2C3 (mulBNormalC2C3_step1 _)) (mulBNormalC2C3_step2 _)
  · change mulBNormalC2C3 (mulBNormalC2C3 (Sum.inr 1 :: Sum.inl () :: _ :: t)) = _
    rw [mulBNormalC2C3_step1, mulBNormalC2C3_step2]
  · rcases zmod3_cases_ne_zero hw with rfl | rfl
    · rw [mulBNormalC2C3_step1, mulBNormalC2C3_step2]; rfl
    · rw [mulBNormalC2C3_step2]; exact mulBNormalC2C3_step1 []
  · rcases zmod3_cases_ne_zero hw.1 with rfl | rfl
    · rw [mulBNormalC2C3_step1, mulBNormalC2C3_step2]; rfl
    · rw [mulBNormalC2C3_step2]; exact mulBNormalC2C3_step1 _

/-- Subtype of valid reduced alternating words in `C_2 ∗ C_3`. -/
abbrev C2C3NF : Type := {l : List (Unit ⊕ ZMod 3) // IsValidC2C3NF l}

/-- Permutation of `C2C3NF` given by left multiplication by generator `a`. -/
def mulAPermC2C3 : Equiv.Perm C2C3NF where
  toFun l := ⟨mulANormalC2C3 l.1, isValidC2C3NF_mulA l.2⟩
  invFun l := ⟨mulANormalC2C3 l.1, isValidC2C3NF_mulA l.2⟩
  left_inv l := Subtype.ext (mulANormalC2C3_invol l.2)
  right_inv l := Subtype.ext (mulANormalC2C3_invol l.2)

/-- Permutation of `C2C3NF` given by left multiplication by generator `b`. -/
def mulBPermC2C3 : Equiv.Perm C2C3NF where
  toFun l := ⟨mulBNormalC2C3 l.1, isValidC2C3NF_mulB l.2⟩
  invFun l := ⟨mulBNormalC2C3 (mulBNormalC2C3 l.1), isValidC2C3NF_mulB (isValidC2C3NF_mulB l.2)⟩
  left_inv l := Subtype.ext (mulBNormalC2C3_order3 l.2)
  right_inv l := Subtype.ext (mulBNormalC2C3_order3 l.2)

/-- Group homomorphism `C_2 ∗ C_3 →* Equiv.Perm C2C3NF` computing normal forms. -/
def c2FreeC3ToPerm : C2FreeC3Group →* Equiv.Perm C2C3NF :=
  PresentedGroup.toGroup (f := fun b ↦ if b then mulAPermC2C3 else mulBPermC2C3) fun r hr ↦ by
    rcases hr with rfl | rfl <;> apply Equiv.ext <;> intro l <;> apply Subtype.ext
    · exact mulANormalC2C3_invol l.2
    · exact mulBNormalC2C3_order3 l.2

/-- Reduced alternating normal form of an element `w : C2FreeC3Group`. -/
def c2FreeC3NormalForm (w : C2FreeC3Group) : List (Unit ⊕ ZMod 3) :=
  (c2FreeC3ToPerm w ⟨[], trivial⟩).1

private theorem c2FreeC3NormalForm_valid (w : C2FreeC3Group) :
    IsValidC2C3NF (c2FreeC3NormalForm w) := (c2FreeC3ToPerm w ⟨[], trivial⟩).2

private theorem c2FreeC3NormalForm_mul_a (w : C2FreeC3Group) :
    c2FreeC3NormalForm (PresentedGroup.of true * w) = mulANormalC2C3 (c2FreeC3NormalForm w) := by
  simp [c2FreeC3NormalForm, c2FreeC3ToPerm, PresentedGroup.toGroup.of, mulAPermC2C3]

private theorem c2FreeC3NormalForm_mul_b (w : C2FreeC3Group) :
    c2FreeC3NormalForm (PresentedGroup.of false * w) = mulBNormalC2C3 (c2FreeC3NormalForm w) := by
  simp [c2FreeC3NormalForm, c2FreeC3ToPerm, PresentedGroup.toGroup.of, mulBPermC2C3]

/-- Cotranslation of `C_2 ∗ C_3` generated by sequences `g` and `(h₀, h₁, h₂)` with
`h₂ n * h₁ n * h₀ n = 1` (lines 777–782). -/
noncomputable def c2FreeC3CotranslationOfSeqs {M : Type*} [Group M]
    (g : ℕ → M) (h₀ h₁ h₂ : ℕ → M) (hh : ∀ n, h₂ n * h₁ n * h₀ n = 1) :
    C2FreeC3Group → C2FreeC3Group → M :=
  let A_pres : Bool → C2FreeC3Group → M := fun b w ↦
    if b then match c2FreeC3NormalForm w with | Sum.inl _ :: t => g t.length | l => (g l.length)⁻¹
    else match c2FreeC3NormalForm w with
      | Sum.inr j :: t => if j = 1 then h₁ t.length else h₂ t.length | l => h₀ l.length
  have hrel : PreservesRelations
      ({FreeGroup.of true ^ 2, FreeGroup.of false ^ 3} : Set (FreeGroup Bool))
      PresentedGroup.of A_pres := by
    have hcyc1 (n : ℕ) : h₀ n * h₂ n * h₁ n = 1 := by
      rw [show h₀ n * h₂ n * h₁ n = h₀ n * (h₂ n * h₁ n * h₀ n) * (h₀ n)⁻¹ by group, hh n]
      group
    have hcyc2 (n : ℕ) : h₁ n * h₀ n * h₂ n = 1 := by
      rw [show h₁ n * h₀ n * h₂ n = h₁ n * (h₀ n * h₂ n * h₁ n) * (h₁ n)⁻¹ by group, hcyc1 n]
      group
    have heq2 (a b : M) : (if (2 : ZMod 3) = 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rintro _ (rfl | rfl) w
    · simp only [sq, freeGroupWordCocycle_mul, freeGroupWordCocycle_of,
        FreeGroup.lift_apply_of, A_pres, ↓reduceIte, c2FreeC3NormalForm_mul_a]
      have hval := c2FreeC3NormalForm_valid w
      rcases hnf : c2FreeC3NormalForm w with _ | ⟨⟨⟩ | j, _ | ⟨⟨⟩ | j', t'⟩⟩ <;>
        simp_all [mulANormalC2C3, IsValidC2C3NF]
    · conv_lhs => arg 3; rw [show (FreeGroup.of false : FreeGroup Bool) ^ 3 =
          FreeGroup.of false * (FreeGroup.of false * FreeGroup.of false) by
        rw [pow_succ, pow_two, mul_assoc]]
      simp only [freeGroupWordCocycle_mul, freeGroupWordCocycle_of,
        FreeGroup.lift_apply_of, A_pres, Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
      rw [show PresentedGroup.of false * PresentedGroup.of false * w =
          PresentedGroup.of false * (PresentedGroup.of false * w) from mul_assoc _ _ _,
        c2FreeC3NormalForm_mul_b, c2FreeC3NormalForm_mul_b]
      have hval := c2FreeC3NormalForm_valid w
      rcases hnf : c2FreeC3NormalForm w with _ | ⟨⟨⟩ | j, t⟩
      · rw [show mulBNormalC2C3 ([] : List _) = [Sum.inr 1] from rfl, mulBNormalC2C3_step1]
        dsimp only [A_pres]; simp only [heq2]; exact hh 0
      · rw [show mulBNormalC2C3 (Sum.inl () :: t) = Sum.inr 1 :: Sum.inl () :: t from rfl,
          mulBNormalC2C3_step1]
        dsimp only [A_pres]; simp only [heq2]; exact hh (Sum.inl () :: t).length
      · rw [hnf] at hval
        rcases t with _ | ⟨⟨⟩ | j', t'⟩
        · rcases zmod3_cases_ne_zero hval with rfl | rfl
          · rw [mulBNormalC2C3_step1, mulBNormalC2C3_step2]; dsimp only [A_pres]; simp only [heq2]
            exact hcyc1 0
          · rw [mulBNormalC2C3_step2, show mulBNormalC2C3 ([] : List _) = [Sum.inr 1] from rfl]
            dsimp only [A_pres]; simp only [heq2]; exact hcyc2 0
        · rcases zmod3_cases_ne_zero hval.1 with rfl | rfl
          · rw [mulBNormalC2C3_step1, mulBNormalC2C3_step2]; dsimp only [A_pres]; simp only [heq2]
            exact hcyc1 (Sum.inl () :: t').length
          · rw [mulBNormalC2C3_step2, show mulBNormalC2C3 (Sum.inl () :: t') =
              Sum.inr 1 :: Sum.inl () :: t' from rfl]
            dsimp only [A_pres]; simp only [heq2]; exact hcyc2 (Sum.inl () :: t').length
        · exact False.elim hval
  (presentedGroupCotranslationEquiv _ M ⟨A_pres, hrel⟩).1

theorem isCotranslation_c2FreeC3CotranslationOfSeqs {M : Type*} [Group M]
    (g : ℕ → M) (h₀ h₁ h₂ : ℕ → M) (hh : ∀ n, h₂ n * h₁ n * h₀ n = 1) :
    IsCotranslation (c2FreeC3CotranslationOfSeqs g h₀ h₁ h₂ hh) :=
  (presentedGroupCotranslationEquiv _ M _).2

theorem prodiscreteZeroPerm_cont (τ : Equiv.Perm (Fin 3)) :
    Continuous (fun (x : ℕ → Fin 3) k ↦ if k = 0 then τ (x 0) else x k) :=
  continuous_pi fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact (continuous_of_discreteTopology (f := τ)).comp (continuous_apply 0)
    · simpa [hk] using continuous_apply k

/-- Homeomorphism of the prodiscrete space `ℕ → Fin 3` permuting coordinate `0` by `σ`. -/
def prodiscreteZeroPermHomeo (σ : Equiv.Perm (Fin 3)) : (ℕ → Fin 3) ≃ₜ (ℕ → Fin 3) where
  toFun x k := if k = 0 then σ (x 0) else x k
  invFun x k := if k = 0 then σ.symm (x 0) else x k
  left_inv x := by funext k; dsimp only; by_cases hk : k = 0 <;> simp [hk]
  right_inv x := by funext k; dsimp only; by_cases hk : k = 0 <;> simp [hk]
  continuous_toFun := prodiscreteZeroPerm_cont σ
  continuous_invFun := prodiscreteZeroPerm_cont σ.symm

/-- Coordinate-swap homeomorphism `(0 n)` on the prodiscrete space `ℕ → Fin 3`. -/
def prodiscreteSwapHomeo (n : ℕ) : (ℕ → Fin 3) ≃ₜ (ℕ → Fin 3) where
  toFun x k := x (Equiv.swap 0 n k)
  invFun x k := x (Equiv.swap 0 n k)
  left_inv x := by funext k; dsimp only; rw [Equiv.swap_apply_self]
  right_inv x := by funext k; dsimp only; rw [Equiv.swap_apply_self]
  continuous_toFun := continuous_pi fun k ↦ continuous_apply _
  continuous_invFun := continuous_pi fun k ↦ continuous_apply _

/-- Coordinate-0 transposition `(0 1)` on `ℕ → Fin 3` in Example 3.23. -/
def ex322S0 : (ℕ → Fin 3) ≃ₜ (ℕ → Fin 3) := prodiscreteZeroPermHomeo (Equiv.swap 0 1)

/-- Coordinate-0 transposition `(1 2)` on `ℕ → Fin 3` in Example 3.23. -/
def ex322S1 : (ℕ → Fin 3) ≃ₜ (ℕ → Fin 3) := prodiscreteZeroPermHomeo (Equiv.swap 1 2)

/-- Coordinate-0 3-cycle `(0 1 2)` on `ℕ → Fin 3` in Example 3.23. -/
def ex322S2 : (ℕ → Fin 3) ≃ₜ (ℕ → Fin 3) :=
  prodiscreteZeroPermHomeo (Equiv.swap 0 1 * Equiv.swap 1 2)

theorem ex322_hh (_ : ℕ) : ex322S2 * ex322S1 * ex322S0 = 1 := by
  rw [Homeomorph.ext_iff]
  intro x
  funext k
  change ex322S2 (ex322S1 (ex322S0 x)) k = x k
  dsimp only [ex322S0, ex322S1, ex322S2, prodiscreteZeroPermHomeo]
  by_cases hk : k = 0 <;> simp [hk]

/-- `C_2 ∗ C_3` cotranslation on the prodiscrete Cantor space `ℕ → Fin 3` (Example 3.23). -/
noncomputable def ex322Cotranslation :
    C2FreeC3Group → C2FreeC3Group → ((ℕ → Fin 3) ≃ₜ (ℕ → Fin 3)) :=
  c2FreeC3CotranslationOfSeqs (fun n ↦ if n = 0 then 1 else prodiscreteSwapHomeo n)
    (fun _ ↦ ex322S0) (fun _ ↦ ex322S1) (fun _ ↦ ex322S2) ex322_hh

theorem isCotranslation_ex322 : IsCotranslation ex322Cotranslation :=
  isCotranslation_c2FreeC3CotranslationOfSeqs _ _ _ _ _

/-! ### 3. Free groups `F_2` and `F_n` on rooted trees (Examples 3.24–3.26, lines 808–875) -/

/-- The rooted `L`-ary tree as a `SimpleGraph` on `List L` with edges between `u` and `u ++ [a]`.
-/
def rootedTreeGraph (L : Type*) : SimpleGraph (List L) where
  Adj u v := ∃ a : L, v = u ++ [a] ∨ u = v ++ [a]
  symm := ⟨fun _ _ ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ by
    rcases h with h | h <;> have := congrArg List.length h <;> simp at this⟩

/-- Localized subtree action `g̃_{(w)}` acting on `w ++ l` via `g` and fixing vertices outside
`wL*` (line 833). -/
def subtreeLocalPerm {L : Type*} [DecidableEq L] (w : List L)
    (g : Equiv.Perm (List L)) : Equiv.Perm (List L) where
  toFun v := if w <+: v then w ++ g (v.drop w.length) else v
  invFun v := if w <+: v then w ++ g.symm (v.drop w.length) else v
  left_inv v := by
    dsimp only
    by_cases h : w <+: v
    · obtain ⟨l, rfl⟩ := h; simp
    · simp [h]
  right_inv v := by
    dsimp only
    by_cases h : w <+: v
    · obtain ⟨l, rfl⟩ := h; simp
    · simp [h]

/-- Level-1 tree automorphism of `List L` induced by permuting the first letter by `σ`. -/
def letterPermTreeAuto {L : Type*} (σ : Equiv.Perm L) : Equiv.Perm (List L) where
  toFun l := match l with | [] => [] | a :: t => σ a :: t
  invFun l := match l with | [] => [] | a :: t => σ.symm a :: t
  left_inv l := by cases l <;> simp
  right_inv l := by cases l <;> simp

theorem letterPermTreeAuto_isGraphIso {L : Type*} (σ : Equiv.Perm L) :
    ∀ u v : List L, (rootedTreeGraph L).Adj u v ↔
      (rootedTreeGraph L).Adj (letterPermTreeAuto σ u) (letterPermTreeAuto σ v) := by
  have hfwd (τ : Equiv.Perm L) (u v : List L) (h : (rootedTreeGraph L).Adj u v) :
      (rootedTreeGraph L).Adj (letterPermTreeAuto τ u) (letterPermTreeAuto τ v) := by
    obtain ⟨a, rfl | rfl⟩ := h
    · cases u with | nil => exact ⟨τ a, Or.inl rfl⟩ | cons _ _ => exact ⟨a, Or.inl rfl⟩
    · cases v with | nil => exact ⟨τ a, Or.inr rfl⟩ | cons _ _ => exact ⟨a, Or.inr rfl⟩
  intro u v
  refine ⟨hfwd σ u v, fun hadj ↦ ?_⟩
  have hcancel (z : List L) : letterPermTreeAuto σ.symm (letterPermTreeAuto σ z) = z := by
    cases z <;> simp [letterPermTreeAuto]
  simpa [hcancel] using hfwd σ.symm _ _ hadj

theorem subtreeLocalPerm_letterPerm_isGraphIso {L : Type*} [DecidableEq L]
    (w : List L) (σ : Equiv.Perm L) :
    ∀ u v : List L, (rootedTreeGraph L).Adj u v ↔
      (rootedTreeGraph L).Adj (subtreeLocalPerm w (letterPermTreeAuto σ) u)
        (subtreeLocalPerm w (letterPermTreeAuto σ) v) := by
  have hfwd (τ : Equiv.Perm L) (u v : List L) (hadj : (rootedTreeGraph L).Adj u v) :
      (rootedTreeGraph L).Adj (subtreeLocalPerm w (letterPermTreeAuto τ) u)
        (subtreeLocalPerm w (letterPermTreeAuto τ) v) := by
    suffices hstep : ∀ (x : List L) (a : L),
        (rootedTreeGraph L).Adj (subtreeLocalPerm w (letterPermTreeAuto τ) x)
          (subtreeLocalPerm w (letterPermTreeAuto τ) (x ++ [a])) by
      obtain ⟨a, rfl | rfl⟩ := hadj
      · exact hstep u a
      · obtain ⟨b, hb⟩ := hstep v a; exact ⟨b, hb.symm⟩
    intro x a
    change ∃ b, (if w <+: x ++ [a] then _ else _) = (if w <+: x then _ else _) ++ [b] ∨ _
    by_cases hx : w <+: x
    · obtain ⟨l, rfl⟩ := hx
      have hxa : w <+: (w ++ l) ++ [a] := ⟨l ++ [a], by simp⟩
      dsimp only [subtreeLocalPerm]
      simp only [List.prefix_append, ↓reduceIte, List.append_assoc, List.drop_left]
      cases l with
      | nil => exact ⟨τ a, Or.inl (by simp [letterPermTreeAuto])⟩
      | cons _ _ => exact ⟨a, Or.inl (by simp [letterPermTreeAuto])⟩
    · by_cases hxa : w <+: x ++ [a]
      · obtain ⟨l, hl⟩ := hxa
        cases l using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hl
          subst hl
          dsimp only [subtreeLocalPerm]
          simp only [hx, List.prefix_refl, ↓reduceIte]
          exact ⟨a, Or.inl (by simp [letterPermTreeAuto])⟩
        | append_singleton l' b =>
          rw [← List.append_assoc] at hl
          exact absurd ⟨l', List.append_inj_left' hl rfl⟩ hx
      · simp only [hx, hxa, ↓reduceIte]
        exact ⟨a, Or.inl rfl⟩
  intro u v
  refine ⟨hfwd σ u v, fun hadj ↦ ?_⟩
  have hcancel (z : List L) : subtreeLocalPerm w (letterPermTreeAuto σ.symm)
      (subtreeLocalPerm w (letterPermTreeAuto σ) z) = z :=
    (subtreeLocalPerm w (letterPermTreeAuto σ)).left_inv z
  simpa [hcancel] using hfwd σ.symm _ _ hadj

/-- Localized subtree graph automorphism `g̃_{(w)}` in `rootedTreeGraph L ≃g rootedTreeGraph L`
induced by permuting the first letter below `w` by `σ` (line 833). -/
def subtreeLocalAuto {L : Type*} [DecidableEq L] (w : List L) (σ : Equiv.Perm L) :
    rootedTreeGraph L ≃g rootedTreeGraph L where
  toEquiv := subtreeLocalPerm w (letterPermTreeAuto σ)
  map_rel_iff' := (subtreeLocalPerm_letterPerm_isGraphIso w σ _ _).symm

@[simp]
theorem subtreeLocalAuto_toEquiv {L : Type*} [DecidableEq L] (w : List L) (σ : Equiv.Perm L) :
    (subtreeLocalAuto w σ).toEquiv = subtreeLocalPerm w (letterPermTreeAuto σ) :=
  rfl

/-- Non-injective word encoding `ϕ : FreeGroup (Fin 2) → List (Fin 2)` sending `a, a⁻¹ ↦ 1` and
`b, b⁻¹ ↦ 0` (Example 3.24). -/
def ex323WordEncoding (w : FreeGroup (Fin 2)) : List (Fin 2) :=
  (FreeGroup.toWord w).map fun p ↦ if p.1 = 0 then 1 else 0

/-- Non-injective cotranslation of `F_2` on the binary rooted tree (Example 3.24). -/
noncomputable def ex323Cotranslation :
    FreeGroup (Fin 2) → FreeGroup (Fin 2) → Equiv.Perm (List (Fin 2)) :=
  (freeGroupCotranslationEquiv fun _ w ↦
    subtreeLocalPerm (ex323WordEncoding w) (letterPermTreeAuto (Equiv.swap (0 : Fin 2) 1))).1

theorem isCotranslation_ex323 : IsCotranslation ex323Cotranslation :=
  (freeGroupCotranslationEquiv _).2

/-- Non-injective cotranslation of `F_2` valued in the graph automorphism group
`rootedTreeGraph (Fin 2) ≃g rootedTreeGraph (Fin 2)` (Example 3.24). -/
noncomputable def ex323TreeAutoCotranslation :
    FreeGroup (Fin 2) → FreeGroup (Fin 2) →
      (rootedTreeGraph (Fin 2) ≃g rootedTreeGraph (Fin 2)) :=
  (freeGroupCotranslationEquiv fun _ w ↦
    subtreeLocalAuto (ex323WordEncoding w) (Equiv.swap (0 : Fin 2) 1)).1

theorem isCotranslation_ex323TreeAuto : IsCotranslation ex323TreeAutoCotranslation :=
  (freeGroupCotranslationEquiv _).2

theorem ex323_not_injective : (FreeGroup.of (0 : Fin 2)) ≠ (FreeGroup.of (0 : Fin 2))⁻¹ ∧
      ex323Cotranslation (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (0 : Fin 2)) =
        ex323Cotranslation (FreeGroup.of (0 : Fin 2))⁻¹ (FreeGroup.of (0 : Fin 2)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hw := congrArg (FreeGroup.toWord (α := Fin 2)) h
    simp [FreeGroup.invRev] at hw
  · have ha (w : FreeGroup (Fin 2)) : ex323Cotranslation w (FreeGroup.of (0 : Fin 2)) =
        subtreeLocalPerm (ex323WordEncoding w) (letterPermTreeAuto (Equiv.swap 0 1)) := by
      rw [ex323Cotranslation, freeGroupCotranslationEquiv_apply_of]
    rw [ha, ha]
    congr 1

/-- Cotranslation of `F_n` on the `2n`-ary rooted tree `List (Fin n × Bool)`
(Examples 3.25–3.26). -/
noncomputable def ex325Cotranslation {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n × Bool)) :
    FreeGroup (Fin n) → FreeGroup (Fin n) → Equiv.Perm (List (Fin n × Bool)) :=
  (freeGroupCotranslationEquiv fun i w ↦
    subtreeLocalPerm (FreeGroup.toWord w) (letterPermTreeAuto (σ i))).1

theorem isCotranslation_ex325 {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n × Bool)) :
    IsCotranslation (ex325Cotranslation σ) := (freeGroupCotranslationEquiv _).2

/-- Cotranslation of `F_n` valued in the graph automorphism group
`rootedTreeGraph (Fin n × Bool) ≃g rootedTreeGraph (Fin n × Bool)` (Examples 3.25–3.26). -/
noncomputable def ex325TreeAutoCotranslation {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n × Bool)) :
    FreeGroup (Fin n) → FreeGroup (Fin n) →
      (rootedTreeGraph (Fin n × Bool) ≃g rootedTreeGraph (Fin n × Bool)) :=
  (freeGroupCotranslationEquiv fun i w ↦
    subtreeLocalAuto (FreeGroup.toWord w) (σ i)).1

theorem isCotranslation_ex325TreeAuto {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n × Bool)) :
    IsCotranslation (ex325TreeAutoCotranslation σ) :=
  (freeGroupCotranslationEquiv _).2

theorem ex325_generator_injective {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n × Bool))
    (i : Fin n) {c : Fin n × Bool} (hc : σ i c ≠ c) :
    Function.Injective fun w : FreeGroup (Fin n) ↦ ex325Cotranslation σ w (FreeGroup.of i) := by
  have ha (w : FreeGroup (Fin n)) : ex325Cotranslation σ w (FreeGroup.of i) =
      subtreeLocalPerm (FreeGroup.toWord w) (letterPermTreeAuto (σ i)) := by
    rw [ex325Cotranslation, freeGroupCotranslationEquiv_apply_of]
  have hstep (u v : FreeGroup (Fin n))
      (huv : subtreeLocalPerm (FreeGroup.toWord u) (letterPermTreeAuto (σ i)) =
        subtreeLocalPerm (FreeGroup.toWord v) (letterPermTreeAuto (σ i))) :
      (FreeGroup.toWord u).length ≤ (FreeGroup.toWord v).length ∧
        (FreeGroup.toWord u <+: FreeGroup.toWord v ++ [c]) := by
    have heval := DFunLike.congr_fun huv (FreeGroup.toWord v ++ [c])
    rw [show subtreeLocalPerm (FreeGroup.toWord v) (letterPermTreeAuto (σ i))
        (FreeGroup.toWord v ++ [c]) = FreeGroup.toWord v ++ [σ i c] by
      simp [subtreeLocalPerm, List.prefix_append, letterPermTreeAuto]] at heval
    by_cases hu_pref : FreeGroup.toWord u <+: FreeGroup.toWord v ++ [c]
    · have hlen := hu_pref.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      by_cases hfull : (FreeGroup.toWord u).length = (FreeGroup.toWord v).length + 1
      · rw [hu_pref.eq_of_length (by simpa using hfull)] at heval
        simp [subtreeLocalPerm, letterPermTreeAuto] at heval
        exact absurd heval.symm hc
      · exact ⟨by omega, hu_pref⟩
    · dsimp only [subtreeLocalPerm, Equiv.coe_fn_mk] at heval
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_pref] at heval
      simp only [List.append_cancel_left_eq, List.singleton_inj] at heval
      exact absurd heval.symm hc
  intro w₁ w₂ heq
  dsimp only at heq
  rw [ha, ha] at heq
  obtain ⟨_, l, hl⟩ := hstep w₁ w₂ heq
  obtain ⟨_, _⟩ := hstep w₂ w₁ heq.symm
  have hll : l.length = 1 := by
    have := congrArg List.length hl
    simp at this
    omega
  rcases l with _ | ⟨d, _ | _⟩ <;> simp at hll
  exact FreeGroup.toWord_injective (List.append_inj_left' hl (by simp))

end Papers.arxiv_2406_16887

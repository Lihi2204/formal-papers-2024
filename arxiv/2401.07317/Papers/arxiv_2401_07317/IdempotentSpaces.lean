module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.WithBot

import Mathlib.Analysis.Complex.Norm

/-!
# Idempotent Symmetric Fields and Spaces

Formalizes Section 2.1 (`\subsection{Idempotent Symmetric Fields and Spaces}`, lines 703–935) of
`main.tex` (`arXiv:2401.07317v1`) strictly inside
`namespace Papers.arxiv_2401_07317` under standard Lean axioms.

## Main declarations

* `IsBSpace`, `IsBSpace.boxplus_smul_mem`, `IsBSpace.inter`: `𝔹`-spaces on `ℝ₊ⁿ`.
* `IdempotentPseudoField`, `IdempotentPseudoField.ofEquiv`, `instIdempotentPseudoFieldReal`.
* `MaslovSymm`, `psiLog`, `psiExp`, `maslovBoxplus`, `maslovOtimes`, `maslovFsum`,
  `maslovRealScale`, `tendsto_maslovDequantApprox_maslovFsum`, `maslovCone_dequantization_limit`.
* `RInv`, `rinvBoxplus`, `rinvEquivReal`, `instIdempotentPseudoFieldRInv`.
* `boxplusComplex`, `mul_boxplusComplex`, `not_weak_associative_boxplusComplex`.
* `IdempotentSymmetricSpace`, `symmAdd`, `symmZero`, `symmNeg`, `symmSmul`,
  `IsIdempotentSymmSubspace`, `IsIdempotentSymmSubspace.inter`, `instIdempotentSymmetricSpacePi`,
  `expl_cartes_subspace`, `lpBoxplus`, `lp_integral_boxplus_le`, `instIdempotentSymmetricSpaceLp`,
  `IsMaslovConvex`, `IsInvBConvex`, `isIdempotentSymmSubspace_iff_vecFsum_mem`,
  `isIdempotentSymmSubspace_boxplus_smul_Icc`.

## Formalization Notes

- Definition `SymIdemSpace` (lines 808–817): `x ⊞_X 0_X = 0_X ⊞_X x` intends `= x`, and scalar
  domain `\Real` in `(b)` intends `K`.
- Line 892: `∫ |f ⊞ g|^p ≤ ∫ |f|^p + ∫ |g|^p` holds non-strictly (`lp_integral_boxplus_le`; see
  `README.md#formalization-notes` and `ErrataWitnesses.lean`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2401_07317
universe u v w

/-! ### Classical `𝔹`-spaces on `ℝ₊ⁿ` -/
section BSpace

/-- A finite-dimensional `𝔹`-space (Max-Times space) is a subset `X ⊆ ℝ₊ⁿ` containing `0` and
closed under nonnegative scalar multiplication and `x ⊔ (t • y)` (`t ≥ 0`). -/
def IsBSpace {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ X, ∀ i : Fin n, 0 ≤ x i) ∧ (0 : Fin n → ℝ) ∈ X ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ X, t • x ∈ X) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ t : ℝ, 0 ≤ t → x ⊔ (t • y) ∈ X)
theorem isBSpace_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsBSpace X ↔ (∀ x ∈ X, ∀ i : Fin n, 0 ≤ x i) ∧ (0 : Fin n → ℝ) ∈ X ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ X, t • x ∈ X) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ t : ℝ, 0 ≤ t → x ⊔ (t • y) ∈ X) := Iff.rfl

theorem IsBSpace.boxplus_smul_mem {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsBSpace X)
    {x y : Fin n → ℝ} (hx : x ∈ X) (hy : y ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    vecBoxplus x (t • y) ∈ X := by
  have heq : vecBoxplus x (t • y) = x ⊔ (t • y) := by
    ext i; rw [vecBoxplus_apply, Pi.sup_apply, Pi.smul_apply, smul_eq_mul,
      boxplus_of_nonneg (hX.1 x hx i) (mul_nonneg ht (hX.1 y hy i))]
  rw [heq]; exact hX.2.2.2 x hx y hy t ht

theorem IsBSpace.inter {n : ℕ} {X Y : Set (Fin n → ℝ)} (hX : IsBSpace X) (hY : IsBSpace Y) :
    IsBSpace (X ∩ Y) :=
  ⟨fun _ hx i ↦ hX.1 _ hx.1 i, ⟨hX.2.1, hY.2.1⟩,
    fun _ ht _ hx ↦ ⟨hX.2.2.1 _ ht _ hx.1, hY.2.2.1 _ ht _ hx.2⟩,
    fun _ hx _ hy _ ht ↦ ⟨hX.2.2.2 _ hx.1 _ hy.1 _ ht, hY.2.2.2 _ hx.2 _ hy.2 _ ht⟩⟩
end BSpace

/-! ### Idempotent pseudo-fields -/
section PseudoField

/-- An idempotent pseudo-field `(K, badd, bmul)` (Briec, Section 2.1). -/
class IdempotentPseudoField (K : Type u) where
  /-- Idempotent symmetric addition `⊞_K`. -/
  badd : K → K → K
  /-- Commutative associative multiplication `·_K`. -/
  bmul : K → K → K
  /-- Additive neutral element `0_K`. -/
  bzero : K
  /-- Multiplicative neutral element `1_K`. -/
  bone : K
  /-- Additive symmetric element `-a`. -/
  bneg : K → K
  /-- Multiplicative inverse on `K \ {0_K}`. -/
  binv : K → K
  badd_self : ∀ a : K, badd a a = a
  badd_comm : ∀ a b : K, badd a b = badd b a
  badd_zero : ∀ a : K, badd a bzero = a
  badd_neg_self : ∀ a : K, badd a (bneg a) = bzero
  badd_weak_assoc : ∀ {a b c : K}, a ≠ bneg b → b ≠ bneg c → a ≠ bneg c →
    badd (badd a b) c = badd a (badd b c)
  bmul_comm : ∀ a b : K, bmul a b = bmul b a
  bmul_assoc : ∀ a b c : K, bmul (bmul a b) c = bmul a (bmul b c)
  one_bmul : ∀ a : K, bmul bone a = a
  bmul_inv_cancel : ∀ {a : K}, a ≠ bzero → bmul a (binv a) = bone
  bmul_badd : ∀ a b c : K, bmul a (badd b c) = badd (bmul a b) (bmul a c)

namespace IdempotentPseudoField

section

variable {K : Type u} [IdempotentPseudoField K]

@[simp, grind =] theorem zero_badd (a : K) : badd bzero a = a := by rw [badd_comm, badd_zero]
@[simp, grind =] theorem neg_badd_self (a : K) : badd (bneg a) a = bzero := by
  rw [badd_comm, badd_neg_self]
@[simp, grind =] theorem bmul_one (a : K) : bmul a bone = a := by rw [bmul_comm, one_bmul]
theorem inv_bmul_cancel {a : K} (ha : a ≠ bzero) : bmul (binv a) a = bone := by
  rw [bmul_comm, bmul_inv_cancel ha]
theorem badd_bmul (a b c : K) : bmul (badd a b) c = badd (bmul a c) (bmul b c) := by
  rw [bmul_comm, bmul_badd, bmul_comm c a, bmul_comm c b]

theorem badd_eq_zero_iff {a b : K} : badd a b = bzero ↔ b = bneg a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ badd_neg_self a⟩
  rcases eq_or_ne a bzero with rfl | ha
  · rw [zero_badd] at h
    have h0 : bneg (bzero : K) = bzero := by simpa only [badd_zero] using neg_badd_self (bzero : K)
    rw [h, h0]
  · by_contra hne
    have hxx : a ≠ bneg a := fun h0 ↦ ha (by simpa [← h0, badd_self] using badd_neg_self a)
    have hwa := badd_weak_assoc hne hxx hne
    rw [badd_comm b a, h, zero_badd, badd_self, badd_comm b a, h] at hwa; exact ha hwa

@[simp, grind =] theorem bneg_bneg (a : K) : bneg (bneg a) = a :=
  (badd_eq_zero_iff.mp (neg_badd_self a)).symm
@[simp, grind =] theorem bneg_bzero : bneg (bzero : K) = bzero :=
  (badd_eq_zero_iff.mp (badd_self (bzero : K))).symm

private lemma bzero_bmul_bzero : bmul (bzero : K) bzero = bzero := by
  by_contra hne
  set z : K := bmul bzero bzero; set w : K := bmul bzero (binv z)
  have hbw : bmul bzero w = bone := by rw [← bmul_assoc]; exact bmul_inv_cancel hne
  have hfix (v : K) : badd v z = v := by
    have hmul : bmul bzero (badd (bmul w v) bzero) =
        badd (bmul bzero (bmul w v)) z := bmul_badd _ _ _
    have hwu : bmul bzero (bmul w v) = v := by rw [← bmul_assoc, hbw, one_bmul]
    rw [badd_zero, hwu] at hmul; exact hmul.symm
  exact hne (by simpa [zero_badd] using hfix bzero)

private lemma eq_bzero_of_bone_eq_bzero (h01 : (bone : K) = bzero) (x : K) : x = bzero := by
  by_contra hx
  exact hx (calc x = bmul x bone := (bmul_one x).symm
    _ = badd (bmul x bone) bzero := (badd_zero _).symm
    _ = badd (bmul x bone) (bmul x (binv x)) := by rw [bmul_inv_cancel hx, h01]
    _ = bmul x (badd bone (binv x)) := (bmul_badd _ _ _).symm
    _ = bmul x (badd bzero (binv x)) := by rw [h01]
    _ = bmul x (binv x) := by rw [zero_badd]
    _ = bone := bmul_inv_cancel hx
    _ = bzero := h01)

@[simp, grind =] theorem bzero_bmul (a : K) : bmul bzero a = bzero := by
  by_contra hne
  set y : K := bmul bzero a
  have hby : bmul bzero y = y := by rw [← bmul_assoc, bzero_bmul_bzero]
  have h01 : (bone : K) = bzero := by
    calc (bone : K) = bmul y (binv y) := (bmul_inv_cancel hne).symm
      _ = bmul (bmul bzero y) (binv y) := by rw [hby]
      _ = bmul bzero (bmul y (binv y)) := bmul_assoc _ _ _
      _ = bmul bzero bone := by rw [bmul_inv_cancel hne]
      _ = bzero := bmul_one bzero
  exact hne (eq_bzero_of_bone_eq_bzero h01 y)

@[simp, grind =] theorem bmul_bzero (a : K) : bmul a bzero = bzero := by rw [bmul_comm, bzero_bmul]

theorem bneg_eq_bneg_one_bmul (a : K) : bneg a = bmul (bneg bone) a := by
  refine (badd_eq_zero_iff.mp ?_).symm
  calc badd a (bmul (bneg bone) a) = badd (bmul bone a) (bmul (bneg bone) a) := by rw [one_bmul]
    _ = bmul (badd bone (bneg bone)) a := (badd_bmul _ _ _).symm
    _ = bzero := by rw [badd_neg_self, bzero_bmul]

theorem bmul_bneg (a b : K) : bmul a (bneg b) = bneg (bmul a b) :=
  badd_eq_zero_iff.mp (by rw [← bmul_badd, badd_neg_self, bmul_bzero])
theorem bneg_bmul (a b : K) : bmul (bneg a) b = bneg (bmul a b) := by
  rw [bmul_comm, bmul_bneg, bmul_comm]

end

/-- Transport an `IdempotentPseudoField` structure along an equivalence `e : K ≃ L`. -/
@[instance_reducible]
def ofEquiv {K : Type u} {L : Type v} [IdempotentPseudoField K] (e : K ≃ L) :
    IdempotentPseudoField L where
  badd x y := e (badd (e.symm x) (e.symm y))
  bmul x y := e (bmul (e.symm x) (e.symm y))
  bzero := e bzero; bone := e bone
  bneg x := e (bneg (e.symm x)); binv x := e (binv (e.symm x))
  badd_self x := by simp [badd_self]
  badd_comm x y := by simp [badd_comm]
  badd_zero x := by simp [badd_zero]
  badd_neg_self x := by simp [badd_neg_self]
  badd_weak_assoc {a b c} hab hbc hac := by
    have h1 : e.symm a ≠ bneg (e.symm b) := fun h ↦ hab (by simpa using congrArg e h)
    have h2 : e.symm b ≠ bneg (e.symm c) := fun h ↦ hbc (by simpa using congrArg e h)
    have h3 : e.symm a ≠ bneg (e.symm c) := fun h ↦ hac (by simpa using congrArg e h)
    simp only [Equiv.symm_apply_apply]; exact congrArg e (badd_weak_assoc h1 h2 h3)
  bmul_comm x y := by simp [bmul_comm]
  bmul_assoc x y z := by simp [bmul_assoc]
  one_bmul x := by simp [one_bmul]
  bmul_inv_cancel {a} ha := by
    have ha' : e.symm a ≠ bzero := fun h ↦ ha (by simpa using congrArg e h)
    simp [bmul_inv_cancel ha']
  bmul_badd a b c := by simp [bmul_badd]

end IdempotentPseudoField

/-- `(ℝ, ⊞, ·)` is an idempotent pseudo-field (Briec, Section 2.1, Example 1). -/
noncomputable instance instIdempotentPseudoFieldReal : IdempotentPseudoField ℝ where
  badd := boxplus; bmul := (· * ·); bzero := 0; bone := 1; bneg := Neg.neg; binv := Inv.inv
  badd_self := boxplus_self; badd_comm := boxplus_comm; badd_zero := boxplus_zero
  badd_neg_self := boxplus_neg_self
  badd_weak_assoc {a b c} hab hbc hac := boxplus_weak_assoc
    (fun h ↦ hab (by linarith)) (fun h ↦ hbc (by linarith)) (fun h ↦ hac (by linarith))
  bmul_comm := mul_comm; bmul_assoc := mul_assoc; one_bmul := one_mul
  bmul_inv_cancel {a} ha := mul_inv_cancel₀ ha; bmul_badd := mul_boxplus

@[simp, grind =] theorem real_badd (x y : ℝ) : IdempotentPseudoField.badd x y = boxplus x y := rfl
@[simp, grind =] theorem real_bmul (x y : ℝ) : IdempotentPseudoField.bmul x y = x * y := rfl
@[simp, grind =] theorem real_bzero : (IdempotentPseudoField.bzero : ℝ) = 0 := rfl
@[simp, grind =] theorem real_bone : (IdempotentPseudoField.bone : ℝ) = 1 := rfl
@[simp, grind =] theorem real_bneg (x : ℝ) : IdempotentPseudoField.bneg x = -x := rfl
@[simp, grind =] theorem real_binv (x : ℝ) : IdempotentPseudoField.binv x = x⁻¹ := rfl

end PseudoField

/-! ### Maslov symmetrization `𝕄̃` and dequantization -/

section MaslovSymm

/-- The symmetrized Maslov space `𝕄̃ = (ℝ ∪ {-∞}) ∪ (ℝ + iπ)` as a subtype of `WithBot ℂ`. -/
def MaslovSymm : Type :=
  {z : WithBot ℂ //
    z = ⊥ ∨ ∃ r : ℝ, z = ((r : ℂ) : WithBot ℂ) ∨ z = (((r : ℂ) + Real.pi * Complex.I) : ℂ)}
theorem maslovSymm_def : MaslovSymm = {z : WithBot ℂ //
    z = ⊥ ∨ ∃ r : ℝ, z = ((r : ℂ) : WithBot ℂ) ∨ z = (((r : ℂ) + Real.pi * Complex.I) : ℂ)} :=
  rfl
@[ext] theorem MaslovSymm.ext {z w : MaslovSymm} (h : z.1 = w.1) : z = w := Subtype.ext h

/-- Additive zero element `-∞` of `MaslovSymm`. -/
def maslovZero : MaslovSymm := ⟨⊥, Or.inl rfl⟩
/-- Positive branch element `r ∈ ℝ` of `MaslovSymm`. -/
def maslovPos (r : ℝ) : MaslovSymm := ⟨((r : ℂ) : WithBot ℂ), Or.inr ⟨r, Or.inl rfl⟩⟩
/-- Negative branch element `r + iπ` of `MaslovSymm`. -/
noncomputable def maslovNeg (r : ℝ) : MaslovSymm :=
  ⟨(((r : ℂ) + Real.pi * Complex.I) : ℂ), Or.inr ⟨r, Or.inr rfl⟩⟩
@[simp, grind =] theorem maslovZero_coe : (maslovZero : MaslovSymm).1 = ⊥ := rfl
@[simp, grind =] theorem maslovPos_coe (r : ℝ) : (maslovPos r).1 = ((r : ℂ) : WithBot ℂ) := rfl
@[simp, grind =] theorem maslovNeg_coe (r : ℝ) :
    (maslovNeg r).1 = (((r : ℂ) + Real.pi * Complex.I) : ℂ) := rfl
theorem maslovPos_ne_zero (r : ℝ) : maslovPos r ≠ maslovZero := fun h ↦
  WithBot.coe_ne_bot (congrArg Subtype.val h)
theorem maslovNeg_ne_zero (r : ℝ) : maslovNeg r ≠ maslovZero := fun h ↦
  WithBot.coe_ne_bot (congrArg Subtype.val h)
theorem maslovPos_ne_neg (r s : ℝ) : maslovPos r ≠ maslovNeg s := fun h ↦ by
  have h1 := congrArg Complex.im (WithBot.coe_eq_coe.mp (congrArg Subtype.val h))
  simp at h1; exact Real.pi_ne_zero h1.symm
theorem maslovPos_injective : Function.Injective maslovPos := fun _ _ h ↦
  Complex.ofReal_inj.mp (WithBot.coe_eq_coe.mp (congrArg Subtype.val h))
theorem maslovNeg_injective : Function.Injective maslovNeg := fun _ _ h ↦
  Complex.ofReal_inj.mp (add_right_cancel (WithBot.coe_eq_coe.mp (congrArg Subtype.val h)))
theorem maslovSymm_cases (z : MaslovSymm) :
    z = maslovZero ∨ (∃ r : ℝ, z = maslovPos r) ∨ (∃ r : ℝ, z = maslovNeg r) := by
  rcases z.2 with h | ⟨r, h | h⟩
  · exact Or.inl (MaslovSymm.ext h)
  · exact Or.inr (Or.inl ⟨r, MaslovSymm.ext h⟩)
  · exact Or.inr (Or.inr ⟨r, MaslovSymm.ext h⟩)

/-- The inverse map `ψ_exp : 𝕄̃ → ℝ`, sending `-∞ ↦ 0`, `r ↦ exp r`, `r + iπ ↦ -exp r`. -/
noncomputable def psiExp (z : MaslovSymm) : ℝ :=
  WithBot.recBotCoe 0 (fun w : ℂ ↦ if w.im = 0 then Real.exp w.re else -Real.exp w.re) z.1
theorem psiExp_def (z : MaslovSymm) : psiExp z = WithBot.recBotCoe 0
    (fun w : ℂ ↦ if w.im = 0 then Real.exp w.re else -Real.exp w.re) z.1 := rfl
@[simp, grind =] theorem psiExp_maslovZero : psiExp maslovZero = 0 := rfl
@[simp, grind =] theorem psiExp_maslovPos (r : ℝ) : psiExp (maslovPos r) = Real.exp r := by
  rw [psiExp_def, maslovPos_coe, WithBot.recBotCoe_coe]; simp
@[simp, grind =] theorem psiExp_maslovNeg (r : ℝ) : psiExp (maslovNeg r) = -Real.exp r := by
  rw [psiExp_def, maslovNeg_coe, WithBot.recBotCoe_coe]; simp [Real.pi_ne_zero]

/-- The extended logarithm bijection `ψ_ln : ℝ ≃ 𝕄̃` (Eq. (743)–(748)) with inverse `ψ_exp`. -/
noncomputable def psiLog : ℝ ≃ MaslovSymm where
  toFun x := if 0 < x then maslovPos (Real.log x)
    else if x = 0 then maslovZero else maslovNeg (Real.log (-x))
  invFun := psiExp
  left_inv x := by
    dsimp only; split_ifs with h1 h2
    · rw [psiExp_maslovPos, Real.exp_log h1]
    · simp [h2]
    · rw [psiExp_maslovNeg, Real.exp_log (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) h2)), neg_neg]
  right_inv z := by
    dsimp only; rcases maslovSymm_cases z with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp
    · rw [psiExp_maslovPos, ite_eq_left_iff.mpr fun h ↦ absurd (Real.exp_pos r) h, Real.log_exp]
    · have hlt : -Real.exp r < 0 := neg_lt_zero.mpr (Real.exp_pos r)
      rw [psiExp_maslovNeg, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, neg_neg, Real.log_exp]
theorem psiLog_def (x : ℝ) : psiLog x = if 0 < x then maslovPos (Real.log x)
    else if x = 0 then maslovZero else maslovNeg (Real.log (-x)) := rfl
@[simp, grind =] theorem psiLog_symm_apply (z : MaslovSymm) : psiLog.symm z = psiExp z := rfl
@[simp, grind =] theorem psiLog_psiExp (z : MaslovSymm) : psiLog (psiExp z) = z :=
  psiLog.apply_symm_apply z
@[simp, grind =] theorem psiExp_psiLog (x : ℝ) : psiExp (psiLog x) = x :=
  psiLog.symm_apply_apply x
theorem psiLog_of_pos {x : ℝ} (hx : 0 < x) : psiLog x = maslovPos (Real.log x) := by
  rw [psiLog_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
@[simp, grind =] theorem psiLog_zero : psiLog 0 = maslovZero := by simp [psiLog_def]
theorem psiLog_of_neg {x : ℝ} (hx : x < 0) : psiLog x = maslovNeg (Real.log (-x)) := by
  rw [psiLog_def]; split_ifs with h1 h2 <;> [linarith; exact absurd h2 hx.ne; rfl]
@[simp, grind =] theorem psiLog_one : psiLog 1 = maslovPos 0 := by
  rw [psiLog_of_pos one_pos, Real.log_one]
@[simp, grind =] theorem psiLog_neg_one : psiLog (-1) = maslovNeg 0 := by
  rw [psiLog_of_neg (by norm_num), neg_neg, Real.log_one]

/-- Transported idempotent symmetric addition `z ⊞̃ u = ψ_ln(ψ_exp(z) ⊞ ψ_exp(u))` on `𝕄̃`. -/
noncomputable def maslovBoxplus (z u : MaslovSymm) : MaslovSymm :=
  psiLog (boxplus (psiExp z) (psiExp u))
theorem maslovBoxplus_def (z u : MaslovSymm) :
    maslovBoxplus z u = psiLog (boxplus (psiExp z) (psiExp u)) := rfl
/-- Transported multiplication `z ⊗̃ u = ψ_ln(ψ_exp(z) · ψ_exp(u))` on `𝕄̃`. -/
noncomputable def maslovOtimes (z u : MaslovSymm) : MaslovSymm := psiLog (psiExp z * psiExp u)
theorem maslovOtimes_def (z u : MaslovSymm) :
    maslovOtimes z u = psiLog (psiExp z * psiExp u) := rfl
/-- Additive negation `z ↦ ψ_ln(-ψ_exp(z))` on `𝕄̃`. -/
noncomputable def maslovNegate (z : MaslovSymm) : MaslovSymm := psiLog (-psiExp z)
theorem maslovNegate_def (z : MaslovSymm) : maslovNegate z = psiLog (-psiExp z) := rfl
/-- Multiplicative inverse `z ↦ ψ_ln(ψ_exp(z)⁻¹)` on `𝕄̃`. -/
noncomputable def maslovInv (z : MaslovSymm) : MaslovSymm := psiLog (psiExp z)⁻¹
theorem maslovInv_def (z : MaslovSymm) : maslovInv z = psiLog (psiExp z)⁻¹ := rfl

@[simp, grind =] theorem psiExp_maslovBoxplus (z u : MaslovSymm) :
    psiExp (maslovBoxplus z u) = boxplus (psiExp z) (psiExp u) := psiExp_psiLog _
@[simp, grind =] theorem psiExp_maslovOtimes (z u : MaslovSymm) :
    psiExp (maslovOtimes z u) = psiExp z * psiExp u := psiExp_psiLog _
theorem psiLog_boxplus (x y : ℝ) : psiLog (boxplus x y) = maslovBoxplus (psiLog x) (psiLog y) := by
  simp [maslovBoxplus_def]
theorem psiLog_mul (x y : ℝ) : psiLog (x * y) = maslovOtimes (psiLog x) (psiLog y) := by
  simp [maslovOtimes_def]

@[simp, grind =] theorem maslovNegate_zero : maslovNegate maslovZero = maslovZero := by
  simp [maslovNegate_def]
@[simp, grind =] theorem maslovNegate_pos (r : ℝ) : maslovNegate (maslovPos r) = maslovNeg r := by
  rw [maslovNegate_def, psiExp_maslovPos, psiLog_of_neg (neg_lt_zero.mpr (Real.exp_pos r)),
    neg_neg, Real.log_exp]
@[simp, grind =] theorem maslovNegate_neg (r : ℝ) : maslovNegate (maslovNeg r) = maslovPos r := by
  rw [maslovNegate_def, psiExp_maslovNeg, neg_neg, psiLog_of_pos (Real.exp_pos r), Real.log_exp]

@[simp, grind =] theorem maslovBoxplus_pos_pos (r s : ℝ) :
    maslovBoxplus (maslovPos r) (maslovPos s) = maslovPos (max r s) := by
  rw [maslovBoxplus_def, psiExp_maslovPos, psiExp_maslovPos,
    boxplus_of_nonneg (Real.exp_pos r).le (Real.exp_pos s).le]
  rcases le_total r s with h | h <;>
    simp [Real.exp_le_exp.mpr h, h, psiLog_of_pos (Real.exp_pos _)]
@[simp, grind =] theorem maslovBoxplus_neg_neg (r s : ℝ) :
    maslovBoxplus (maslovNeg r) (maslovNeg s) = maslovNeg (max r s) := by
  rw [maslovBoxplus_def, psiExp_maslovNeg, psiExp_maslovNeg,
    boxplus_of_nonpos (neg_nonpos.mpr (Real.exp_pos r).le) (neg_nonpos.mpr (Real.exp_pos s).le)]
  rcases le_total r s with h | h <;>
    simp [Real.exp_le_exp.mpr h, h, psiLog_of_neg (neg_lt_zero.mpr (Real.exp_pos _))]
@[simp, grind =] theorem maslovOtimes_pos_pos (r s : ℝ) :
    maslovOtimes (maslovPos r) (maslovPos s) = maslovPos (r + s) := by
  rw [maslovOtimes_def, psiExp_maslovPos, psiExp_maslovPos, ← Real.exp_add,
    psiLog_of_pos (Real.exp_pos _), Real.log_exp]
@[simp, grind =] theorem maslovOtimes_pos_neg (r s : ℝ) :
    maslovOtimes (maslovPos r) (maslovNeg s) = maslovNeg (r + s) := by
  rw [maslovOtimes_def, psiExp_maslovPos, psiExp_maslovNeg, mul_neg, ← Real.exp_add,
    psiLog_of_neg (neg_lt_zero.mpr (Real.exp_pos _)), neg_neg, Real.log_exp]
@[simp, grind =] theorem maslovOtimes_neg_neg (r s : ℝ) :
    maslovOtimes (maslovNeg r) (maslovNeg s) = maslovPos (r + s) := by
  rw [maslovOtimes_def, psiExp_maslovNeg, psiExp_maslovNeg, neg_mul_neg, ← Real.exp_add,
    psiLog_of_pos (Real.exp_pos _), Real.log_exp]

/-- `(𝕄̃, ⊞̃, ⊗̃)` is an idempotent pseudo-field isomorphic to `(ℝ, ⊞, ·)` via `ψ_ln`. -/
noncomputable instance instIdempotentPseudoFieldMaslovSymm : IdempotentPseudoField MaslovSymm where
  badd := maslovBoxplus; bmul := maslovOtimes; bzero := maslovZero
  bone := maslovPos 0; bneg := maslovNegate; binv := maslovInv
  badd_self z := by simp [maslovBoxplus_def]
  badd_comm z u := by simp [maslovBoxplus_def, boxplus_comm]
  badd_zero z := by simp [maslovBoxplus_def]
  badd_neg_self z := by simp [maslovBoxplus_def, maslovNegate_def]
  badd_weak_assoc {z u w} hzu huw hzw := by
    have hne (a b : MaslovSymm) (hab : a ≠ maslovNegate b) : psiExp a + psiExp b ≠ 0 := fun h ↦
      hab (by rw [← psiLog_psiExp a, ← psiLog_psiExp b, maslovNegate_def, psiExp_psiLog]
              congr 1; linarith)
    simp only [maslovBoxplus_def, psiExp_psiLog]
    rw [boxplus_weak_assoc (hne z u hzu) (hne u w huw) (hne z w hzw)]
  bmul_comm z u := by simp [maslovOtimes_def, mul_comm]
  bmul_assoc z u w := by simp [maslovOtimes_def, mul_assoc]
  one_bmul z := by simp [maslovOtimes_def]
  bmul_inv_cancel {z} hz := by
    have hz' : psiExp z ≠ 0 := fun h ↦ hz (by rw [← psiLog_psiExp z, h, psiLog_zero])
    simp [maslovOtimes_def, maslovInv_def, mul_inv_cancel₀ hz']
  bmul_badd z u w := by simp [maslovOtimes_def, maslovBoxplus_def, mul_boxplus]

@[simp, grind =] theorem maslov_badd (z u : MaslovSymm) :
    IdempotentPseudoField.badd z u = maslovBoxplus z u := rfl
@[simp, grind =] theorem maslov_bmul (z u : MaslovSymm) :
    IdempotentPseudoField.bmul z u = maslovOtimes z u := rfl
@[simp, grind =] theorem maslov_bzero :
    (IdempotentPseudoField.bzero : MaslovSymm) = maslovZero := rfl
@[simp, grind =] theorem maslov_bone :
    (IdempotentPseudoField.bone : MaslovSymm) = maslovPos 0 := rfl

/-- The finite `n`-ary Maslov sum `⊞̃_{i ∈ I} z_i = ψ_ln(ϝ_I(ψ_exp ∘ z))` (Eq. (761)). -/
noncomputable def maslovFsum {ι : Type*} (I : Finset ι) (z : ι → MaslovSymm) : MaslovSymm :=
  psiLog (fsum I (fun i ↦ psiExp (z i)))
theorem maslovFsum_def {ι : Type*} (I : Finset ι) (z : ι → MaslovSymm) :
    maslovFsum I z = psiLog (fsum I (fun i ↦ psiExp (z i))) := rfl

/-- Real-part scaling on `MaslovSymm`, preserving `-∞` and the `+ iπ` sign phase.
Line 763 of `main.tex` uses this real-part scaling on `𝕄̃` (which
agrees with ordinary scalar multiplication on the positive cone `WithBot ℝ`). -/
noncomputable def maslovRealScale (c : ℝ) (z : MaslovSymm) : MaslovSymm :=
  WithBot.recBotCoe maslovZero
    (fun w : ℂ ↦ if w.im = 0 then maslovPos (c * w.re) else maslovNeg (c * w.re)) z.1
theorem maslovRealScale_def (c : ℝ) (z : MaslovSymm) : maslovRealScale c z =
    WithBot.recBotCoe maslovZero
      (fun w : ℂ ↦ if w.im = 0 then maslovPos (c * w.re) else maslovNeg (c * w.re)) z.1 := rfl
@[simp, grind =] theorem maslovRealScale_zero (c : ℝ) :
    maslovRealScale c maslovZero = maslovZero := rfl
@[simp, grind =] theorem maslovRealScale_pos (c r : ℝ) :
    maslovRealScale c (maslovPos r) = maslovPos (c * r) := by
  rw [maslovRealScale_def, maslovPos_coe, WithBot.recBotCoe_coe]; simp
@[simp, grind =] theorem maslovRealScale_neg (c r : ℝ) :
    maslovRealScale c (maslovNeg r) = maslovNeg (c * r) := by
  rw [maslovRealScale_def, maslovNeg_coe, WithBot.recBotCoe_coe]; simp [Real.pi_ne_zero]

private lemma psiExp_maslovRealScale_odd (p : ℕ) (z : MaslovSymm) :
    psiExp (maslovRealScale (2 * (p : ℝ) + 1) z) = realOddPow p (psiExp z) := by
  rcases maslovSymm_cases z with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp
  · rw [maslovRealScale_pos, psiExp_maslovPos, psiExp_maslovPos, realOddPow_def,
      ← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [maslovRealScale_neg, psiExp_maslovNeg, psiExp_maslovNeg, realOddPow_neg, realOddPow_def,
      ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma maslovRealScale_inv_odd_psiLog (p : ℕ) (y : ℝ) :
    maslovRealScale (1 / (2 * (p : ℝ) + 1)) (psiLog y) = psiLog (realOddRoot p y) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hr : realOddRoot p y < 0 := (realOddRoot_neg_iff p).mpr hy
    rw [psiLog_of_neg hy, maslovRealScale_neg, psiLog_of_neg hr, realOddRoot_of_neg hy, neg_neg,
      Real.log_rpow (neg_pos.mpr hy), mul_comm]
  · simp
  · have hr : 0 < realOddRoot p y := (realOddRoot_pos_iff p).mpr hy
    rw [psiLog_of_pos hy, maslovRealScale_pos, psiLog_of_pos hr, realOddRoot_of_nonneg hy.le,
      Real.log_rpow hy, mul_comm]

/-- The `p`-th Maslov dequantization approximation inside `𝕄̃`. -/
noncomputable def maslovDequantApprox {ι : Type*} (p : ℕ) (I : Finset ι)
    (z : ι → MaslovSymm) : MaslovSymm :=
  maslovRealScale (1 / (2 * (p : ℝ) + 1))
    (psiLog (∑ i ∈ I, psiExp (maslovRealScale (2 * (p : ℝ) + 1) (z i))))

theorem maslovDequantApprox_eq_psiLog {ι : Type*} (p : ℕ) (I : Finset ι) (z : ι → MaslovSymm) :
    maslovDequantApprox p I z = psiLog (phiFinsetSum p I (fun i ↦ psiExp (z i))) := by
  rw [maslovDequantApprox, maslovRealScale_inv_odd_psiLog, phiFinsetSum_def]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ psiExp_maslovRealScale_odd p (z i)

/-- Transported topology on `MaslovSymm` making `ψ_ln : ℝ ≃ₜ 𝕄̃` a homeomorphism. -/
noncomputable instance instTopologicalSpaceMaslovSymm : TopologicalSpace MaslovSymm :=
  TopologicalSpace.induced psiExp inferInstance

/-- `ψ_ln : ℝ ≃ₜ 𝕄̃` as a homeomorphism under `instTopologicalSpaceMaslovSymm`. -/
noncomputable def psiLogHomeomorph : ℝ ≃ₜ MaslovSymm where
  toEquiv := psiLog
  continuous_toFun := by
    have h : Continuous (psiExp ∘ ⇑psiLog) := by
      rw [show psiExp ∘ ⇑psiLog = id from funext psiExp_psiLog]; exact continuous_id
    exact continuous_induced_rng.mpr h
  continuous_invFun := continuous_induced_dom
@[simp] theorem psiLogHomeomorph_apply (x : ℝ) : psiLogHomeomorph x = psiLog x := rfl

/-- Maslov dequantization limit theorem on `𝕄̃` (line 763). -/
theorem tendsto_maslovDequantApprox_maslovFsum {ι : Type*} (I : Finset ι) (z : ι → MaslovSymm) :
    Tendsto (fun p ↦ maslovDequantApprox p I z) atTop (𝓝 (maslovFsum I z)) := by
  have hlim := tendsto_phiFinsetSum_fsum I (fun i ↦ psiExp (z i))
  simpa only [Function.comp_def, psiLogHomeomorph_apply, maslovDequantApprox_eq_psiLog,
    maslovFsum_def] using (psiLogHomeomorph.continuous.tendsto _).comp hlim

private lemma tendsto_log_of_tendsto_exp {u : ℕ → ℝ} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 (Real.exp r))) : Tendsto (fun p ↦ Real.log (u p)) atTop (𝓝 r) := by
  simpa [Function.comp_def, Real.log_exp] using
    (Real.continuousAt_log (Real.exp_pos r).ne').tendsto.comp hu

/-- Explicit `WithBot ℂ` branchwise convergence of `maslovDequantApprox`. -/
theorem maslovDequantApprox_cases_tendsto {ι : Type*} (I : Finset ι) (z : ι → MaslovSymm) :
    (maslovFsum I z = maslovZero → ∀ p, maslovDequantApprox p I z = maslovZero) ∧
    (∀ r : ℝ, maslovFsum I z = maslovPos r →
      (∀ᶠ p in atTop, ∃ r_p : ℝ, maslovDequantApprox p I z = maslovPos r_p) ∧
      Tendsto (fun p ↦ (maslovDequantApprox p I z).1.recBotCoe 0 Complex.re) atTop (𝓝 r)) ∧
    (∀ r : ℝ, maslovFsum I z = maslovNeg r →
      (∀ᶠ p in atTop, ∃ r_p : ℝ, maslovDequantApprox p I z = maslovNeg r_p) ∧
      Tendsto (fun p ↦ (maslovDequantApprox p I z).1.recBotCoe 0 Complex.re) atTop (𝓝 r)) := by
  have hlim := tendsto_phiFinsetSum_fsum I (fun i ↦ psiExp (z i))
  refine ⟨fun hz p ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h0 : fsum I (fun i ↦ psiExp (z i)) = 0 := by
      have h := congrArg psiExp hz; rwa [maslovFsum_def, psiExp_psiLog, psiExp_maslovZero] at h
    rw [maslovDequantApprox_eq_psiLog, phiFinsetSum_eq_zero_of_fsum_eq_zero h0, psiLog_zero]
  · have hval : fsum I (fun i ↦ psiExp (z i)) = Real.exp r := by
      have h := congrArg psiExp hr; rwa [maslovFsum_def, psiExp_psiLog, psiExp_maslovPos] at h
    rw [hval] at hlim
    have hev := hlim.eventually (lt_mem_nhds (Real.exp_pos r))
    refine ⟨hev.mono fun p hp ↦ ⟨_, by rw [maslovDequantApprox_eq_psiLog, psiLog_of_pos hp]⟩,
      (tendsto_log_of_tendsto_exp hlim).congr' (hev.mono fun p hp ↦ ?_)⟩
    dsimp only; rw [maslovDequantApprox_eq_psiLog, psiLog_of_pos hp, maslovPos_coe,
      WithBot.recBotCoe_coe, Complex.ofReal_re]
  · have hval : fsum I (fun i ↦ psiExp (z i)) = -Real.exp r := by
      have h := congrArg psiExp hr; rwa [maslovFsum_def, psiExp_psiLog, psiExp_maslovNeg] at h
    rw [hval] at hlim
    have hev := hlim.eventually (gt_mem_nhds (neg_lt_zero.mpr (Real.exp_pos r)))
    have hneg : Tendsto (fun p ↦ -phiFinsetSum p I (fun i ↦ psiExp (z i))) atTop
        (𝓝 (Real.exp r)) := by simpa using hlim.neg
    refine ⟨hev.mono fun p hp ↦ ⟨_, by rw [maslovDequantApprox_eq_psiLog, psiLog_of_neg hp]⟩,
      (tendsto_log_of_tendsto_exp hneg).congr' (hev.mono fun p hp ↦ ?_)⟩
    dsimp only; rw [maslovDequantApprox_eq_psiLog, psiLog_of_neg hp, maslovNeg_coe,
      WithBot.recBotCoe_coe]; simp

/-- Positive-cone Maslov exponential on `WithBot ℝ`, sending `⊥ ↦ 0` and `r ↦ exp r`. -/
noncomputable def maslovConeExp (y : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp y
/-- Positive-cone Maslov logarithm `ℝ → WithBot ℝ`, mapping `x > 0` to `log x` and `x ≤ 0` to
`⊥`. -/
noncomputable def maslovConeLog (x : ℝ) : WithBot ℝ :=
  if 0 < x then ((Real.log x : ℝ) : WithBot ℝ) else ⊥
/-- Scalar multiplication `c · y` on `WithBot ℝ` fixing `⊥`. -/
def maslovConeScale (c : ℝ) (y : WithBot ℝ) : WithBot ℝ :=
  WithBot.recBotCoe ⊥ (fun r : ℝ ↦ ((c * r : ℝ) : WithBot ℝ)) y
/-- Finite-`p` Maslov dequantization approximant on the positive cone `WithBot ℝ`. -/
noncomputable def maslovConeDequantApprox {ι : Type*} (p : ℕ) (I : Finset ι)
    (y : ι → WithBot ℝ) : WithBot ℝ :=
  maslovConeScale (1 / (2 * (p : ℝ) + 1))
    (maslovConeLog (∑ i ∈ I, maslovConeExp (maslovConeScale (2 * (p : ℝ) + 1) (y i))))

private lemma maslovConeExp_nonneg (y : WithBot ℝ) : 0 ≤ maslovConeExp y := by
  induction y using WithBot.recBotCoe <;> [simp [maslovConeExp]; exact (Real.exp_pos _).le]
private lemma maslovConeExp_scale_odd (p : ℕ) (y : WithBot ℝ) :
    maslovConeExp (maslovConeScale (2 * (p : ℝ) + 1) y) = realOddPow p (maslovConeExp y) := by
  induction y using WithBot.recBotCoe with
  | bot => simp [maslovConeScale, maslovConeExp]
  | coe r => simp only [maslovConeScale, maslovConeExp, WithBot.recBotCoe_coe, realOddPow_def,
      ← Real.exp_nat_mul]; congr 1; push_cast; ring
private lemma maslovConeScale_inv_odd_log (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    maslovConeScale (1 / (2 * (p : ℝ) + 1)) (maslovConeLog x) =
      maslovConeLog (realOddRoot p x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [maslovConeLog, maslovConeScale]
  · have hr : 0 < realOddRoot p x := (realOddRoot_pos_iff p).mpr hpos
    rw [maslovConeLog, maslovConeLog, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
      ite_eq_left_iff.mpr fun h ↦ absurd hr h, maslovConeScale, WithBot.recBotCoe_coe]
    congr 1; rw [realOddRoot_of_nonneg hpos.le, Real.log_rpow hpos, mul_comm]

/-- Positive-cone dequantization limit theorem on `WithBot ℝ` with ordinary scalar
multiplication. -/
theorem maslovCone_dequantization_limit {ι : Type*} (I : Finset ι) (y : ι → WithBot ℝ) :
    (I.sup y = ⊥ → ∀ p, maslovConeDequantApprox p I y = ⊥) ∧
    (∀ r : ℝ, I.sup y = (r : WithBot ℝ) →
      (∀ᶠ p : ℕ in atTop, ∃ r_p : ℝ, maslovConeDequantApprox p I y = (r_p : WithBot ℝ)) ∧
      Tendsto (fun p : ℕ ↦ (1 / (2 * (p : ℝ) + 1)) *
        Real.log (∑ i ∈ I, maslovConeExp (maslovConeScale (2 * (p : ℝ) + 1) (y i))))
        atTop (𝓝 r)) := by
  have hnonneg : ∀ i ∈ I, 0 ≤ maslovConeExp (y i) := fun i _ ↦ maslovConeExp_nonneg (y i)
  have hsum_rw (p : ℕ) : (∑ i ∈ I, maslovConeExp (maslovConeScale (2 * (p : ℝ) + 1) (y i))) =
      ∑ i ∈ I, realOddPow p (maslovConeExp (y i)) :=
    Finset.sum_congr rfl fun i _ ↦ maslovConeExp_scale_odd p (y i)
  have heq (p : ℕ) : maslovConeDequantApprox p I y =
      maslovConeLog (phiFinsetSum p I (fun i ↦ maslovConeExp (y i))) := by
    rw [maslovConeDequantApprox, hsum_rw p]
    exact maslovConeScale_inv_odd_log p
      (Finset.sum_nonneg fun i hi ↦ (realOddPow_nonneg_iff p).mpr (hnonneg i hi))
  refine ⟨fun hbot p ↦ ?_, fun r hr ↦ ?_⟩
  · have hsum0 : ∑ i ∈ I, realOddPow p (maslovConeExp (y i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hy : y i = ⊥ := le_bot_iff.mp ((Finset.le_sup hi).trans hbot.le)
      simp [hy, maslovConeExp]
    rw [heq p, phiFinsetSum_def, hsum0, realOddRoot_zero]; simp [maslovConeLog]
  · have hne : I.Nonempty := (Finset.eq_empty_or_nonempty I).elim (fun h ↦ by simp [h] at hr) id
    have hfs : fsum I (fun i ↦ maslovConeExp (y i)) = Real.exp r := by
      rw [fsum_of_nonneg hne hnonneg]
      refine le_antisymm (Finset.sup'_le hne _ fun i hi ↦ ?_) ?_
      · have hle : y i ≤ (r : WithBot ℝ) := (Finset.le_sup hi).trans hr.le
        induction hyi : y i using WithBot.recBotCoe with
        | bot => simp [maslovConeExp, (Real.exp_pos r).le]
        | coe s => rw [hyi] at hle; exact Real.exp_le_exp.mpr (WithBot.coe_le_coe.mp hle)
      · obtain ⟨j, hj, hj_le⟩ : ∃ j ∈ I, (r : WithBot ℝ) ≤ y j := by
          by_contra hno; push Not at hno
          exact ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr hno).ne hr
        induction hyj : y j using WithBot.recBotCoe with
        | bot => simp [hyj] at hj_le
        | coe s =>
          rw [hyj, WithBot.coe_le_coe] at hj_le
          have hexp : Real.exp r ≤ maslovConeExp (y j) := by
            simpa [maslovConeExp, hyj] using Real.exp_le_exp.mpr hj_le
          exact hexp.trans (Finset.le_sup' (fun i ↦ maslovConeExp (y i)) hj)
    have hlim : Tendsto (fun p ↦ phiFinsetSum p I (fun i ↦ maslovConeExp (y i))) atTop
        (𝓝 (Real.exp r)) := hfs ▸ tendsto_phiFinsetSum_fsum I (fun i ↦ maslovConeExp (y i))
    have hev := hlim.eventually (lt_mem_nhds (Real.exp_pos r))
    have hsum_pos : ∀ᶠ p : ℕ in atTop,
        0 < ∑ i ∈ I, maslovConeExp (maslovConeScale (2 * (p : ℝ) + 1) (y i)) :=
      hev.mono fun p hp ↦ by rw [hsum_rw p]; rwa [phiFinsetSum_def, realOddRoot_pos_iff] at hp
    refine ⟨hev.mono fun p hp ↦ ⟨_, by
      rw [heq p, maslovConeLog, ite_eq_left_iff.mpr fun h ↦ absurd hp h]⟩,
      (tendsto_log_of_tendsto_exp hlim).congr' (hsum_pos.mono fun p hp ↦ ?_)⟩
    dsimp only; rw [hsum_rw p] at hp ⊢
    rw [phiFinsetSum_def, realOddRoot_of_nonneg hp.le, Real.log_rpow hp, mul_comm]
end MaslovSymm

/-! ### Inverse reals `ℝ⁻¹` -/
section RInv

/-- The inverse-real idempotent pseudo-field `ℝ⁻¹ = (ℝ \ {0}) ∪ {∞}` as
`WithTop {x : ℝ // x ≠ 0}`. -/
def RInv : Type := WithTop {x : ℝ // x ≠ 0}
theorem rinv_def : RInv = WithTop {x : ℝ // x ≠ 0} := rfl
/-- The neutral element `∞` of `RInv`. -/
def rinvTop : RInv := (⊤ : WithTop {x : ℝ // x ≠ 0})
/-- Inclusion of a nonzero real number into `RInv`. -/
def rinvCoe (a : {x : ℝ // x ≠ 0}) : RInv := (a : WithTop {x : ℝ // x ≠ 0})

/-- Binary operation `⊞⁻¹` on `ℝ⁻¹` (Eq. (773)–(780)). -/
noncomputable def rinvBoxplus (x y : RInv) : RInv :=
  WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) y (fun a ↦
    WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) x (fun b ↦
      if |a.1| < |b.1| then rinvCoe a else if |b.1| < |a.1| then rinvCoe b
      else if a.1 + b.1 = 0 then rinvTop else rinvCoe a) y) x
theorem rinvBoxplus_def (x y : RInv) : rinvBoxplus x y =
    WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) y (fun a ↦
      WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) x (fun b ↦
        if |a.1| < |b.1| then rinvCoe a else if |b.1| < |a.1| then rinvCoe b
        else if a.1 + b.1 = 0 then rinvTop else rinvCoe a) y) x := rfl
@[simp, grind =] theorem top_rinvBoxplus (y : RInv) : rinvBoxplus rinvTop y = y := rfl
@[simp, grind =] theorem rinvBoxplus_top (x : RInv) : rinvBoxplus x rinvTop = x := by
  cases x using WithTop.recTopCoe <;> rfl
@[simp] theorem rinvBoxplus_coe_coe (a b : {r : ℝ // r ≠ 0}) :
    rinvBoxplus (rinvCoe a) (rinvCoe b) = if |a.1| < |b.1| then rinvCoe a
      else if |b.1| < |a.1| then rinvCoe b else if a.1 + b.1 = 0 then rinvTop else rinvCoe a := rfl

/-- Multiplication on `RInv` extending nonzero real multiplication with `∞` absorbing. -/
def rinvMul (x y : RInv) : RInv :=
  WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) rinvTop (fun a ↦
    WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) rinvTop
      (fun b ↦ rinvCoe ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩) y) x
@[simp] theorem top_rinvMul (y : RInv) : rinvMul rinvTop y = rinvTop := rfl
@[simp] theorem rinvMul_top (x : RInv) : rinvMul x rinvTop = rinvTop := by
  cases x using WithTop.recTopCoe <;> rfl
@[simp] theorem rinvMul_coe_coe (a b : {r : ℝ // r ≠ 0}) :
    rinvMul (rinvCoe a) (rinvCoe b) = rinvCoe ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ := rfl
/-- Multiplicative identity `1` in `RInv`. -/
def rinvOne : RInv := rinvCoe ⟨1, one_ne_zero⟩
/-- Additive negation on `RInv` fixing `∞`. -/
def rinvNeg (x : RInv) : RInv :=
  WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) rinvTop
    (fun a ↦ rinvCoe ⟨-a.1, neg_ne_zero.mpr a.2⟩) x
/-- Multiplicative reciprocal on `RInv` fixing `∞`. -/
noncomputable def rinvInv (x : RInv) : RInv :=
  WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) rinvTop
    (fun a ↦ rinvCoe ⟨a.1⁻¹, inv_ne_zero a.2⟩) x
@[simp] theorem rinvNeg_top : rinvNeg rinvTop = rinvTop := rfl
@[simp] theorem rinvNeg_coe (a : {r : ℝ // r ≠ 0}) :
    rinvNeg (rinvCoe a) = rinvCoe ⟨-a.1, neg_ne_zero.mpr a.2⟩ := rfl
@[simp] theorem rinvInv_top : rinvInv rinvTop = rinvTop := rfl
@[simp] theorem rinvInv_coe (a : {r : ℝ // r ≠ 0}) :
    rinvInv (rinvCoe a) = rinvCoe ⟨a.1⁻¹, inv_ne_zero a.2⟩ := rfl

/-- Equivalence `ℝ ≃ ℝ⁻¹` sending `0 ↦ ∞` and `x ≠ 0 ↦ x⁻¹`. -/
noncomputable def rinvEquivReal : ℝ ≃ RInv where
  toFun x := if hx : x = 0 then rinvTop else rinvCoe ⟨x⁻¹, inv_ne_zero hx⟩
  invFun z := WithTop.recTopCoe (α := {r : ℝ // r ≠ 0}) 0 (fun a ↦ a.1⁻¹) z
  left_inv x := by
    dsimp only; split_ifs with hx
    · exact hx.symm
    · exact inv_inv x
  right_inv z := by
    dsimp only; cases z using WithTop.recTopCoe with
    | top => change (if hx : (0 : ℝ) = 0 then rinvTop else _) = rinvTop; simp
    | coe a =>
      have hne : a.1⁻¹ ≠ 0 := inv_ne_zero a.2
      change (if hx : a.1⁻¹ = 0 then rinvTop else rinvCoe ⟨(a.1⁻¹)⁻¹, inv_ne_zero hx⟩) =
        rinvCoe a
      split_ifs with h
      · exact absurd h hne
      · congr 1; ext; exact inv_inv a.1

theorem rinvEquivReal_def (x : ℝ) : rinvEquivReal x =
    if hx : x = 0 then rinvTop else rinvCoe ⟨x⁻¹, inv_ne_zero hx⟩ := rfl
@[simp, grind =] theorem rinvEquivReal_zero : rinvEquivReal 0 = rinvTop := by
  simp [rinvEquivReal_def]
theorem rinvEquivReal_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    rinvEquivReal x = rinvCoe ⟨x⁻¹, inv_ne_zero hx⟩ := by simp [rinvEquivReal_def, hx]
@[simp, grind =] theorem rinvEquivReal_one : rinvEquivReal 1 = rinvOne := by
  rw [rinvEquivReal_of_ne_zero one_ne_zero]; simp [rinvOne]
@[simp, grind =] theorem rinvEquivReal_symm_top : rinvEquivReal.symm rinvTop = 0 := rfl
@[simp, grind =] theorem rinvEquivReal_symm_coe (a : {r : ℝ // r ≠ 0}) :
    rinvEquivReal.symm (rinvCoe a) = a.1⁻¹ := rfl

theorem rinvEquivReal_boxplus (x y : ℝ) :
    rinvEquivReal (boxplus x y) = rinvBoxplus (rinvEquivReal x) (rinvEquivReal y) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [rinvEquivReal_of_ne_zero hx, rinvEquivReal_of_ne_zero hy, rinvBoxplus_coe_coe]
  simp only [abs_inv]
  have hlt1 : |x|⁻¹ < |y|⁻¹ ↔ |y| < |x| := inv_lt_inv₀ (abs_pos.mpr hx) (abs_pos.mpr hy)
  have hlt2 : |y|⁻¹ < |x|⁻¹ ↔ |x| < |y| := inv_lt_inv₀ (abs_pos.mpr hy) (abs_pos.mpr hx)
  rcases lt_trichotomy |y| |x| with hgt | heq | hlt
  · rw [boxplus_of_abs_gt hgt, rinvEquivReal_of_ne_zero hx,
      ite_eq_left_iff.mpr fun h ↦ absurd (hlt1.mpr hgt) h]
  · have heq' : |x| = |y| := heq.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (hlt1.mp h) heq.not_lt,
      ite_eq_right_iff.mpr fun h ↦ absurd (hlt2.mp h) heq'.not_lt]
    rcases abs_eq_abs.mp heq' with rfl | hneg
    · have hne : x⁻¹ + x⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hx (by linarith)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, boxplus_self, rinvEquivReal_of_ne_zero hx]
    · have hinv : x⁻¹ + y⁻¹ = 0 := by rw [hneg, inv_neg, neg_add_cancel]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hinv h, hneg, neg_boxplus_self, rinvEquivReal_zero]
  · rw [boxplus_of_abs_lt hlt, rinvEquivReal_of_ne_zero hy,
      ite_eq_right_iff.mpr fun h ↦ absurd (hlt1.mp h) hlt.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd (hlt2.mpr hlt) h]

theorem rinvEquivReal_mul (x y : ℝ) :
    rinvEquivReal (x * y) = rinvMul (rinvEquivReal x) (rinvEquivReal y) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp [rinvEquivReal_of_ne_zero hx]
  rw [rinvEquivReal_of_ne_zero hx, rinvEquivReal_of_ne_zero hy,
    rinvEquivReal_of_ne_zero (mul_ne_zero hx hy), rinvMul_coe_coe]
  congr 1; ext; simp [mul_comm]
theorem rinvEquivReal_neg (x : ℝ) : rinvEquivReal (-x) = rinvNeg (rinvEquivReal x) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [rinvEquivReal_of_ne_zero hx, rinvEquivReal_of_ne_zero (neg_ne_zero.mpr hx), rinvNeg_coe]
  congr 1; ext; simp [inv_neg]
theorem rinvEquivReal_inv (x : ℝ) : rinvEquivReal x⁻¹ = rinvInv (rinvEquivReal x) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [rinvEquivReal_of_ne_zero hx, rinvEquivReal_of_ne_zero (inv_ne_zero hx), rinvInv_coe]

/-- `(ℝ⁻¹, ⊞⁻¹, ·)` is an idempotent pseudo-field isomorphic to `(ℝ, ⊞, ·)` via `x ↦ x⁻¹`. -/
noncomputable instance instIdempotentPseudoFieldRInv : IdempotentPseudoField RInv where
  badd := rinvBoxplus; bmul := rinvMul; bzero := rinvTop
  bone := rinvOne; bneg := rinvNeg; binv := rinvInv
  badd_self x := by rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal_boxplus, boxplus_self]
  badd_comm x y := by
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal.apply_symm_apply y,
      ← rinvEquivReal_boxplus, ← rinvEquivReal_boxplus, boxplus_comm]
  badd_zero x := rinvBoxplus_top x
  badd_neg_self x := by
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal_neg, ← rinvEquivReal_boxplus,
      boxplus_neg_self, rinvEquivReal_zero]
  badd_weak_assoc {a b c} hab hbc hac := by
    have hne (u v : RInv) (huv : u ≠ rinvNeg v) :
        rinvEquivReal.symm u + rinvEquivReal.symm v ≠ 0 := fun h ↦ huv (by
      rw [← rinvEquivReal.apply_symm_apply u, ← rinvEquivReal.apply_symm_apply v,
        ← rinvEquivReal_neg]
      exact congrArg rinvEquivReal (by linarith))
    rw [← rinvEquivReal.apply_symm_apply a, ← rinvEquivReal.apply_symm_apply b,
      ← rinvEquivReal.apply_symm_apply c]
    simp only [← rinvEquivReal_boxplus,
      boxplus_weak_assoc (hne a b hab) (hne b c hbc) (hne a c hac)]
  bmul_comm x y := by
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal.apply_symm_apply y,
      ← rinvEquivReal_mul, ← rinvEquivReal_mul, mul_comm]
  bmul_assoc x y z := by
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal.apply_symm_apply y,
      ← rinvEquivReal.apply_symm_apply z]; simp only [← rinvEquivReal_mul, mul_assoc]
  one_bmul x := by
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal_one, ← rinvEquivReal_mul, one_mul]
  bmul_inv_cancel {x} hx := by
    have hx' : rinvEquivReal.symm x ≠ 0 := fun h ↦ hx (by
      rw [← rinvEquivReal.apply_symm_apply x, h, rinvEquivReal_zero])
    rw [← rinvEquivReal.apply_symm_apply x, ← rinvEquivReal_inv, ← rinvEquivReal_mul,
      mul_inv_cancel₀ hx', rinvEquivReal_one]
  bmul_badd a b c := by
    rw [← rinvEquivReal.apply_symm_apply a, ← rinvEquivReal.apply_symm_apply b,
      ← rinvEquivReal.apply_symm_apply c]; simp only [← rinvEquivReal_boxplus,
      ← rinvEquivReal_mul, mul_boxplus]

@[simp, grind =] theorem rinv_badd (x y : RInv) :
    IdempotentPseudoField.badd x y = rinvBoxplus x y := rfl
@[simp, grind =] theorem rinv_bmul (x y : RInv) :
    IdempotentPseudoField.bmul x y = rinvMul x y := rfl
@[simp, grind =] theorem rinv_bzero : (IdempotentPseudoField.bzero : RInv) = rinvTop := rfl
@[simp, grind =] theorem rinv_bone : (IdempotentPseudoField.bone : RInv) = rinvOne := rfl

end RInv

/-! ### Complex non-example `boxplusComplex` -/

section ComplexNonExample

/-- The complex idempotent binary operation `⊞_ℂ` from Viro [ov10] / Briec Section 2.1,
Eq. (787)–(792). -/
noncomputable def boxplusComplex (z w : ℂ) : ℂ :=
  if ‖w‖ < ‖z‖ then z else if ‖z‖ < ‖w‖ then w
  else if z + w = 0 then 0 else (‖z‖ : ℂ) * ((z + w) / (‖z + w‖ : ℂ))
theorem boxplusComplex_def (z w : ℂ) : boxplusComplex z w =
    if ‖w‖ < ‖z‖ then z else if ‖z‖ < ‖w‖ then w
    else if z + w = 0 then 0 else (‖z‖ : ℂ) * ((z + w) / (‖z + w‖ : ℂ)) := rfl

theorem boxplusComplex_of_norm_gt {z w : ℂ} (h : ‖w‖ < ‖z‖) : boxplusComplex z w = z := by
  rw [boxplusComplex_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem boxplusComplex_of_norm_lt {z w : ℂ} (h : ‖z‖ < ‖w‖) : boxplusComplex z w = w := by
  rw [boxplusComplex_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_gt,
    ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem boxplusComplex_of_norm_eq_of_add_zero {z w : ℂ} (hn : ‖z‖ = ‖w‖) (hadd : z + w = 0) :
    boxplusComplex z w = 0 := by
  rw [boxplusComplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_lt, ite_eq_left_iff.mpr fun h ↦ absurd hadd h]
theorem boxplusComplex_of_norm_eq_of_add_ne {z w : ℂ} (hn : ‖z‖ = ‖w‖) (hadd : z + w ≠ 0) :
    boxplusComplex z w = (‖z‖ : ℂ) * ((z + w) / (‖z + w‖ : ℂ)) := by
  rw [boxplusComplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_lt, ite_eq_right_iff.mpr fun h ↦ absurd h hadd]

@[simp, grind =] theorem boxplusComplex_self (z : ℂ) : boxplusComplex z z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [boxplusComplex_def]
  · have h2 : z + z ≠ 0 := fun h ↦ hz (add_self_eq_zero.mp h)
    rw [boxplusComplex_of_norm_eq_of_add_ne rfl h2]
    have hnorm : ‖z + z‖ = 2 * ‖z‖ := by rw [← two_mul, norm_mul, Complex.norm_ofNat]
    rw [hnorm, ← two_mul]; push_cast
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hnz]

theorem boxplusComplex_comm (z w : ℂ) : boxplusComplex z w = boxplusComplex w z := by
  rcases lt_trichotomy ‖z‖ ‖w‖ with h | h | h
  · rw [boxplusComplex_of_norm_lt h, boxplusComplex_of_norm_gt h]
  · by_cases hadd : z + w = 0
    · rw [boxplusComplex_of_norm_eq_of_add_zero h hadd,
        boxplusComplex_of_norm_eq_of_add_zero h.symm (by rwa [add_comm])]
    · rw [boxplusComplex_of_norm_eq_of_add_ne h hadd,
        boxplusComplex_of_norm_eq_of_add_ne h.symm (by rwa [add_comm]), add_comm z w, h]
  · rw [boxplusComplex_of_norm_gt h, boxplusComplex_of_norm_lt h]

@[simp, grind =] theorem boxplusComplex_zero (z : ℂ) : boxplusComplex z 0 = z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  exact boxplusComplex_of_norm_gt (by simpa using norm_pos_iff.mpr hz)
@[simp, grind =] theorem zero_boxplusComplex (z : ℂ) : boxplusComplex 0 z = z := by
  rw [boxplusComplex_comm, boxplusComplex_zero]
@[simp, grind =] theorem boxplusComplex_neg_self (z : ℂ) : boxplusComplex z (-z) = 0 := by
  simp [boxplusComplex_def]
@[simp, grind =] theorem neg_boxplusComplex_self (z : ℂ) : boxplusComplex (-z) z = 0 := by
  rw [boxplusComplex_comm, boxplusComplex_neg_self]

/-- Complex multiplication distributes over `boxplusComplex` (Eq. (795)–(796)). -/
theorem mul_boxplusComplex (u z w : ℂ) :
    u * boxplusComplex z w = boxplusComplex (u * z) (u * w) := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rcases lt_trichotomy ‖w‖ ‖z‖ with hgt | heq | hlt
  · rw [boxplusComplex_of_norm_gt hgt,
      boxplusComplex_of_norm_gt (by simpa [norm_mul] using mul_lt_mul_of_pos_left hgt hu_pos)]
  · have heq' : ‖u * z‖ = ‖u * w‖ := by simp [heq]
    by_cases hadd : z + w = 0
    · have hadd' : u * z + u * w = 0 := by rw [← mul_add, hadd, mul_zero]
      rw [boxplusComplex_of_norm_eq_of_add_zero heq.symm hadd,
        boxplusComplex_of_norm_eq_of_add_zero heq' hadd', mul_zero]
    · have hadd' : u * z + u * w ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hu hadd
      rw [boxplusComplex_of_norm_eq_of_add_ne heq.symm hadd,
        boxplusComplex_of_norm_eq_of_add_ne heq' hadd', norm_mul, ← mul_add, norm_mul]
      push_cast
      have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hnsw : (‖z + w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hadd)
      field_simp [hnu, hnsw]
  · rw [boxplusComplex_of_norm_lt hlt,
      boxplusComplex_of_norm_lt (by simpa [norm_mul] using mul_lt_mul_of_pos_left hlt hu_pos)]

private lemma norm_boxplusComplex_of_norm_eq {z w : ℂ} (hn : ‖z‖ = ‖w‖) (hadd : z + w ≠ 0) :
    ‖boxplusComplex z w‖ = ‖z‖ := by
  rw [boxplusComplex_of_norm_eq_of_add_ne hn hadd, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    Real.norm_of_nonneg (norm_nonneg (z + w)), div_self (norm_ne_zero_iff.mpr hadd), mul_one]

private lemma complex_ofReal_mul_div_ofReal_re (c : ℝ) (w : ℂ) (d : ℝ) :
    ((c : ℂ) * (w / (d : ℂ))).re = c * w.re / d := by
  simp only [Complex.re_ofReal_mul, Complex.div_ofReal_re]; ring

/-- Counterexample showing `boxplusComplex` fails weak associativity on mutually non-opposite
triples (`z = 5`, `w = 5 * i`, `u = -4 + 3 * i`, Remark 785–797). -/
theorem not_weak_associative_boxplusComplex :
    ∃ z w u : ℂ, z ≠ -w ∧ w ≠ -u ∧ z ≠ -u ∧
      boxplusComplex (boxplusComplex z w) u ≠ boxplusComplex z (boxplusComplex w u) := by
  let z : ℂ := 5; let w : ℂ := 5 * Complex.I; let u : ℂ := -4 + 3 * Complex.I
  have hnorm (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : c.re * c.re + c.im * c.im = r ^ 2) : ‖c‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_sq hr]
  refine ⟨z, w, u, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; norm_num [z, w] at this
  · intro h; have := congrArg Complex.re h; norm_num [w, u] at this
  · intro h; have := congrArg Complex.re h; norm_num [z, u] at this
  · have hnz : ‖z‖ = 5 := by simp [z]
    have hnw : ‖w‖ = 5 := by simp [w]
    have hnu : ‖u‖ = 5 := hnorm u 5 (by norm_num) (by norm_num [u])
    have hzw_ne : z + w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [z, w] at this
    have hwu_ne : w + u ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [w, u] at this
    have hnzw : ‖boxplusComplex z w‖ = 5 := by
      rw [norm_boxplusComplex_of_norm_eq (hnz.trans hnw.symm) hzw_ne, hnz]
    have hnwu : ‖boxplusComplex w u‖ = 5 := by
      rw [norm_boxplusComplex_of_norm_eq (hnw.trans hnu.symm) hwu_ne, hnw]
    have hzw_norm : ‖z + w‖ = 5 * Real.sqrt 2 := hnorm (z + w) _ (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [z, w])
    have hwu_norm : ‖w + u‖ = 4 * Real.sqrt 5 := hnorm (w + u) _ (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [w, u])
    have hzw_re : (boxplusComplex z w).re = 5 / Real.sqrt 2 := by
      rw [boxplusComplex_of_norm_eq_of_add_ne (hnz.trans hnw.symm) hzw_ne, hnz, hzw_norm,
        complex_ofReal_mul_div_ofReal_re, show (z + w).re = 5 by norm_num [z, w]]; field_simp
    have hwu_re : (boxplusComplex w u).re = -Real.sqrt 5 := by
      rw [boxplusComplex_of_norm_eq_of_add_ne (hnw.trans hnu.symm) hwu_ne, hnw, hwu_norm,
        complex_ofReal_mul_div_ofReal_re, show (w + u).re = -4 by norm_num [w, u],
        div_eq_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hs1_re : (boxplusComplex z w + u).re < 0 := by
      rw [Complex.add_re, hzw_re, show u.re = -4 by norm_num [u]]
      have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
        (by nlinarith [Real.sqrt_nonneg 2] : 5 < 4 * Real.sqrt 2)]
    have hs2_re : 0 < (z + boxplusComplex w u).re := by
      rw [Complex.add_re, show z.re = 5 by norm_num [z], hwu_re]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    have hs1_ne : boxplusComplex z w + u ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs1_re; exact lt_irrefl 0 hs1_re
    have hs2_ne : z + boxplusComplex w u ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs2_re; exact lt_irrefl 0 hs2_re
    have hL : (boxplusComplex (boxplusComplex z w) u).re < 0 := by
      rw [boxplusComplex_of_norm_eq_of_add_ne (hnzw.trans hnu.symm) hs1_ne, hnzw,
        complex_ofReal_mul_div_ofReal_re]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 5) hs1_re)
        (norm_pos_iff.mpr hs1_ne)
    have hR : 0 < (boxplusComplex z (boxplusComplex w u)).re := by
      rw [boxplusComplex_of_norm_eq_of_add_ne (hnz.trans hnwu.symm) hs2_ne, hnz,
        complex_ofReal_mul_div_ofReal_re]
      exact div_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hs2_re) (norm_pos_iff.mpr hs2_ne)
    intro heq; rw [heq] at hL; exact hL.not_ge hR.le

end ComplexNonExample

/-! ### Idempotent symmetric spaces, subspaces, and examples -/
section SymmetricSpace

/-- An idempotent symmetric space `(X, ⊞_X, ·_K)` over an idempotent pseudo-field `K`
(Briec, Definition `SymIdemSpace`, lines 804–823). -/
class IdempotentSymmetricSpace (K : Type u) (X : Type v) [IdempotentPseudoField K] where
  /-- Idempotent symmetric addition `⊞_X`. -/
  sadd : X → X → X
  /-- Neutral element `0_X`. -/
  szero : X
  /-- Symmetric negation `-x` on `X`. -/
  sneg : X → X
  /-- Scalar multiplication `·_K : K → X → X`. -/
  ssmul : K → X → X
  sadd_self : ∀ x : X, sadd x x = x
  sadd_comm : ∀ x y : X, sadd x y = sadd y x
  sadd_zero : ∀ x : X, sadd x szero = x
  sadd_neg_self : ∀ x : X, sadd x (sneg x) = szero
  ssmul_sadd : ∀ (a : K) (x y : X), ssmul a (sadd x y) = sadd (ssmul a x) (ssmul a y)
  badd_ssmul : ∀ (a b : K) (x : X),
    ssmul (IdempotentPseudoField.badd a b) x = sadd (ssmul a x) (ssmul b x)
  bmul_ssmul : ∀ (a b : K) (x : X),
    ssmul (IdempotentPseudoField.bmul a b) x = ssmul a (ssmul b x)
  one_ssmul : ∀ x : X, ssmul (IdempotentPseudoField.bone : K) x = x
  sneg_eq_neg_one_ssmul : ∀ x : X,
    sneg x = ssmul (IdempotentPseudoField.bneg (IdempotentPseudoField.bone : K)) x

/-- Addition `x ⊞_X y` on an idempotent symmetric space `X` over `K`. -/
def symmAdd (K : Type u) {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X]
    (x y : X) : X := IdempotentSymmetricSpace.sadd K x y
/-- Neutral element `0_X` of an idempotent symmetric space `X` over `K`. -/
def symmZero (K : Type u) {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X] :
    X := IdempotentSymmetricSpace.szero K
/-- Symmetric element `-x` in an idempotent symmetric space `X` over `K`. -/
def symmNeg (K : Type u) {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X]
    (x : X) : X := IdempotentSymmetricSpace.sneg K x
/-- Scalar multiplication `a ·_K x` on an idempotent symmetric space `X` over `K`. -/
def symmSmul {K : Type u} {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X]
    (a : K) (x : X) : X := IdempotentSymmetricSpace.ssmul a x
theorem symmAdd_def (K : Type u) {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] (x y : X) :
    symmAdd K x y = IdempotentSymmetricSpace.sadd K x y := rfl
theorem symmZero_def (K : Type u) {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] : (symmZero K : X) = IdempotentSymmetricSpace.szero K := rfl
theorem symmNeg_def (K : Type u) {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] (x : X) :
    symmNeg K x = IdempotentSymmetricSpace.sneg K x := rfl
theorem symmSmul_def {K : Type u} {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] (a : K) (x : X) :
    symmSmul a x = IdempotentSymmetricSpace.ssmul a x := rfl

namespace IdempotentSymmetricSpace
variable {K : Type u} {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X]

@[simp, grind =] theorem zero_sadd (x : X) : sadd K (szero K) x = x := by
  rw [sadd_comm, sadd_zero]
@[simp, grind =] theorem neg_sadd_self (x : X) : sadd K (sneg K x) x = szero K := by
  rw [sadd_comm, sadd_neg_self]
/-- Lemma (line 832): `λ ·_K 0_X = 0_X`. -/
@[simp, grind =] theorem ssmul_szero (a : K) : ssmul a (szero K : X) = szero K := by
  have h1 : (szero K : X) = sadd K (szero K) (sneg K (szero K)) :=
    (sadd_neg_self (szero K : X)).symm
  nth_rw 1 [h1]
  rw [ssmul_sadd, sneg_eq_neg_one_ssmul (szero K : X), ← bmul_ssmul,
    IdempotentPseudoField.bmul_comm a, bmul_ssmul, ← sneg_eq_neg_one_ssmul, sadd_neg_self]
/-- Lemma (line 834): `0_K ·_K x = 0_X`. -/
@[simp, grind =] theorem bzero_ssmul (x : X) :
    ssmul (IdempotentPseudoField.bzero : K) x = szero K := by
  rw [← IdempotentPseudoField.badd_neg_self (IdempotentPseudoField.bone : K), badd_ssmul,
    one_ssmul, ← sneg_eq_neg_one_ssmul, sadd_neg_self]
/-- Lemma (line 836): `((-y) ⊞_X (-x)) ⊞_X (x ⊞_X y) = 0_X`. -/
theorem sneg_sadd_pair (x y : X) :
    sadd K (sadd K (sneg K y) (sneg K x)) (sadd K x y) = szero K := by
  rw [sneg_eq_neg_one_ssmul y, sneg_eq_neg_one_ssmul x, ← ssmul_sadd,
    ← sneg_eq_neg_one_ssmul (sadd K y x), sadd_comm y x, neg_sadd_self]
end IdempotentSymmetricSpace

/-- An idempotent symmetric subspace `Y ⊆ X` (line 825): closed under `x ⊞_X (t ·_K y)`. -/
def IsIdempotentSymmSubspace {K : Type u} {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ t : K, symmAdd K x (symmSmul t y) ∈ Y
theorem isIdempotentSymmSubspace_def {K : Type u} {X : Type v} [IdempotentPseudoField K]
    [IdempotentSymmetricSpace K X] (Y : Set X) :
    IsIdempotentSymmSubspace (K := K) Y ↔
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ t : K, symmAdd K x (symmSmul t y) ∈ Y := Iff.rfl

namespace IsIdempotentSymmSubspace
variable {K : Type u} {X : Type v} [IdempotentPseudoField K] [IdempotentSymmetricSpace K X]

theorem sadd_mem {Y : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y) {x y : X}
    (hx : x ∈ Y) (hy : y ∈ Y) : symmAdd K x y ∈ Y := by
  simpa [symmSmul_def, IdempotentSymmetricSpace.one_ssmul] using
    hY x hx y hy IdempotentPseudoField.bone
theorem szero_mem {Y : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y) (hne : Y.Nonempty) :
    (symmZero K : X) ∈ Y := by
  obtain ⟨x, hx⟩ := hne
  simpa [symmZero_def, symmAdd_def, symmSmul_def, ← IdempotentSymmetricSpace.sneg_eq_neg_one_ssmul,
    IdempotentSymmetricSpace.sadd_neg_self] using
    hY x hx x hx (IdempotentPseudoField.bneg IdempotentPseudoField.bone)
theorem ssmul_mem {Y : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y) (t : K) {x : X}
    (hx : x ∈ Y) : symmSmul t x ∈ Y := by
  simpa [symmZero_def, symmAdd_def, IdempotentSymmetricSpace.zero_sadd] using
    hY (symmZero K) (hY.szero_mem ⟨x, hx⟩) x hx t
theorem sneg_mem {Y : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y) {x : X} (hx : x ∈ Y) :
    symmNeg K x ∈ Y := by
  rw [symmNeg_def, IdempotentSymmetricSpace.sneg_eq_neg_one_ssmul (K := K)]
  exact hY.ssmul_mem _ hx

/-- Proposition (line 854): intersection of two idempotent symmetric subspaces. -/
theorem inter {Y Z : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y)
    (hZ : IsIdempotentSymmSubspace (K := K) Z) : IsIdempotentSymmSubspace (K := K) (Y ∩ Z) :=
  fun _ hx _ hy t ↦ ⟨hY _ hx.1 _ hy.1 t, hZ _ hx.2 _ hy.2 t⟩

/-- Any nonempty idempotent symmetric subspace `Y` inherits `IdempotentSymmetricSpace`. -/
@[instance_reducible]
def subtype {Y : Set X} (hY : IsIdempotentSymmSubspace (K := K) Y) (hne : Y.Nonempty) :
    IdempotentSymmetricSpace K Y where
  sadd x y := ⟨symmAdd K x.1 y.1, hY.sadd_mem x.2 y.2⟩
  szero := ⟨symmZero K, hY.szero_mem hne⟩
  sneg x := ⟨symmNeg K x.1, hY.sneg_mem x.2⟩
  ssmul a x := ⟨symmSmul a x.1, hY.ssmul_mem a x.2⟩
  sadd_self x := Subtype.ext (IdempotentSymmetricSpace.sadd_self x.1)
  sadd_comm x y := Subtype.ext (IdempotentSymmetricSpace.sadd_comm x.1 y.1)
  sadd_zero x := Subtype.ext (IdempotentSymmetricSpace.sadd_zero x.1)
  sadd_neg_self x := Subtype.ext (IdempotentSymmetricSpace.sadd_neg_self x.1)
  ssmul_sadd a x y := Subtype.ext (IdempotentSymmetricSpace.ssmul_sadd a x.1 y.1)
  badd_ssmul a b x := Subtype.ext (IdempotentSymmetricSpace.badd_ssmul a b x.1)
  bmul_ssmul a b x := Subtype.ext (IdempotentSymmetricSpace.bmul_ssmul a b x.1)
  one_ssmul x := Subtype.ext (IdempotentSymmetricSpace.one_ssmul x.1)
  sneg_eq_neg_one_ssmul x := Subtype.ext (IdempotentSymmetricSpace.sneg_eq_neg_one_ssmul x.1)
end IsIdempotentSymmSubspace

/-- `(ℝ, ⊞, ·)` is an idempotent symmetric space over `ℝ` (line 828). -/
noncomputable instance instIdempotentSymmetricSpaceReal : IdempotentSymmetricSpace ℝ ℝ where
  sadd := boxplus; szero := 0; sneg := Neg.neg; ssmul := (· * ·)
  sadd_self := boxplus_self; sadd_comm := boxplus_comm; sadd_zero := boxplus_zero
  sadd_neg_self := boxplus_neg_self; ssmul_sadd := mul_boxplus
  badd_ssmul a b x := by
    rw [real_badd, mul_comm (boxplus a b), mul_boxplus, mul_comm x a, mul_comm x b]
  bmul_ssmul a b x := by rw [real_bmul, mul_assoc]
  one_ssmul x := by rw [real_bone, one_mul]
  sneg_eq_neg_one_ssmul x := by rw [real_bneg, real_bone, neg_one_mul]

/-- Product idempotent symmetric space `ι → K` for any `IdempotentPseudoField K`
(Eq. (864)–(870); covers `ℝⁿ`, `𝕄̃ⁿ`, and `(ℝ⁻¹)ⁿ`). -/
instance instIdempotentSymmetricSpacePi {K : Type u} [IdempotentPseudoField K] (ι : Type w) :
    IdempotentSymmetricSpace K (ι → K) where
  sadd x y i := IdempotentPseudoField.badd (x i) (y i)
  szero _ := IdempotentPseudoField.bzero
  sneg x i := IdempotentPseudoField.bneg (x i)
  ssmul a x i := IdempotentPseudoField.bmul a (x i)
  sadd_self x := funext fun i ↦ IdempotentPseudoField.badd_self (x i)
  sadd_comm x y := funext fun i ↦ IdempotentPseudoField.badd_comm (x i) (y i)
  sadd_zero x := funext fun i ↦ IdempotentPseudoField.badd_zero (x i)
  sadd_neg_self x := funext fun i ↦ IdempotentPseudoField.badd_neg_self (x i)
  ssmul_sadd a x y := funext fun i ↦ IdempotentPseudoField.bmul_badd a (x i) (y i)
  badd_ssmul a b x := funext fun i ↦ IdempotentPseudoField.badd_bmul a b (x i)
  bmul_ssmul a b x := funext fun i ↦ IdempotentPseudoField.bmul_assoc a b (x i)
  one_ssmul x := funext fun i ↦ IdempotentPseudoField.one_bmul (x i)
  sneg_eq_neg_one_ssmul x := funext fun i ↦ IdempotentPseudoField.bneg_eq_bneg_one_bmul (x i)

@[simp, grind =] theorem pi_sadd_apply {K : Type u} [IdempotentPseudoField K] {ι : Type w}
    (x y : ι → K) (i : ι) : symmAdd K x y i = IdempotentPseudoField.badd (x i) (y i) := rfl
@[simp, grind =] theorem pi_ssmul_apply {K : Type u} [IdempotentPseudoField K] {ι : Type w}
    (a : K) (x : ι → K) (i : ι) : symmSmul a x i = IdempotentPseudoField.bmul a (x i) := rfl
@[simp, grind =] theorem real_pi_sadd {n : ℕ} (x y : Fin n → ℝ) :
    symmAdd ℝ x y = vecBoxplus x y := rfl
@[simp, grind =] theorem real_pi_ssmul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    symmSmul t x = t • x := rfl

theorem IsIdempotentSymmSubspace.isBSpace_nonneg {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) (hne : Y.Nonempty) :
    IsBSpace (Y ∩ {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i}) := by
  refine ⟨fun _ hx i ↦ hx.2 i, ⟨hY.szero_mem hne, fun _ ↦ le_rfl⟩,
    fun t ht _ hx ↦ ⟨hY.ssmul_mem t hx.1, fun i ↦ mul_nonneg ht (hx.2 i)⟩, ?_⟩
  intro x hx y hy t ht
  have hsup : x ⊔ (t • y) = vecBoxplus x (t • y) := by
    ext i; rw [Pi.sup_apply, vecBoxplus_apply, Pi.smul_apply, smul_eq_mul,
      boxplus_of_nonneg (hx.2 i) (mul_nonneg ht (hy.2 i))]
  refine ⟨by rw [hsup]; simpa using hY x hx.1 y hy.1 t, fun i ↦ ?_⟩
  rw [Pi.sup_apply]; exact le_sup_of_le_left (hx.2 i)

/-- Example `cartes` (line 860): `Y = {(x₁, x₂, x₃, x₄) ∈ ℝ⁴ | x₁ = x₂ ∧ x₃ = x₄}` is an
idempotent symmetric subspace of `ℝ⁴`. -/
theorem expl_cartes_subspace :
    IsIdempotentSymmSubspace (K := ℝ) {x : Fin 4 → ℝ | x 0 = x 1 ∧ x 2 = x 3} := by
  rintro x ⟨hx01, hx23⟩ y ⟨hy01, hy23⟩ t; exact ⟨by simp [hx01, hy01], by simp [hx23, hy23]⟩

/-- Example `cartesMaslov` (line 872): `(𝕄̃ⁿ, ⊞̃, ⊗̃)` is an idempotent symmetric space. -/
@[instance_reducible]
noncomputable def maslovSymm_idempotentSymmetricSpace (n : ℕ) :
    IdempotentSymmetricSpace MaslovSymm (Fin n → MaslovSymm) := inferInstance

/-- Example `cartesAdil` (line 875): `(ℝ⁻ⁿ, ⊞⁻¹, ·)` is an idempotent symmetric space. -/
@[instance_reducible]
noncomputable def rinv_idempotentSymmetricSpace (n : ℕ) :
    IdempotentSymmetricSpace RInv (Fin n → RInv) := inferInstance
end SymmetricSpace

/-! ### Infinite-dimensional `L_p(λ)` idempotent symmetric space (lines 879–896) -/
section LpExample

private lemma measurable_boxplus_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ boxplus (f x) (g x)) := by
  have hf_abs : Measurable fun x ↦ |f x| := continuous_abs.measurable.comp hf
  have hg_abs : Measurable fun x ↦ |g x| := continuous_abs.measurable.comp hg
  have hbody : (fun x ↦ boxplus (f x) (g x)) =
      fun x ↦ if |g x| < |f x| then f x else if |f x| < |g x| then g x else (f x + g x) / 2 := by
    ext x; rw [boxplus_def]
  rw [hbody]
  exact hf.ite (measurableSet_lt hg_abs hf_abs)
    (hg.ite (measurableSet_lt hf_abs hg_abs) ((hf.add hg).div_const 2))

theorem abs_boxplus_rpow_le (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |boxplus a b| ^ r ≤ |a| ^ r + |b| ^ r := by
  have hmax : |boxplus a b| ≤ max |a| |b| := by
    simpa [boxplus_of_nonneg (abs_nonneg a) (abs_nonneg b)] using abs_boxplus_le a b
  refine (Real.rpow_le_rpow (abs_nonneg _) hmax hr).trans ?_
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) r)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) r)

theorem memLp_boxplus {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : MeasureTheory.Lp ℝ p μ) : MeasureTheory.MemLp (fun x ↦ boxplus (f x) (g x)) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ boxplus (f x) (g x)) μ :=
    (measurable_boxplus_comp (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
  refine ((Lp.memLp f).abs.add (Lp.memLp g).abs).of_le hm (ae_of_all μ fun x ↦ ?_)
  have hle : |boxplus (f x) (g x)| ≤ |f x| + |g x| :=
    (abs_boxplus_le (f x) (g x)).trans (by
      rw [boxplus_of_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg (g x)))
        (le_add_of_nonneg_left (abs_nonneg (f x))))
  simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)))]
    using hle

/-- Pointwise `boxplus` on `MeasureTheory.Lp ℝ p μ`. -/
noncomputable def lpBoxplus {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : MeasureTheory.Lp ℝ p μ) : MeasureTheory.Lp ℝ p μ :=
  (memLp_boxplus f g).toLp (fun x ↦ boxplus (f x) (g x))
theorem lpBoxplus_def {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : MeasureTheory.Lp ℝ p μ) :
    lpBoxplus f g = (memLp_boxplus f g).toLp (fun x ↦ boxplus (f x) (g x)) := rfl
theorem lpBoxplus_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : MeasureTheory.Lp ℝ p μ) : ⇑(lpBoxplus f g) =ᵐ[μ] fun x ↦ boxplus (f x) (g x) :=
   (memLp_boxplus f g).coeFn_toLp

/-- Integral bound (line 892): for `I : Set ℝ`, `1 < p < ∞`, and `f, g ∈ L_p(I)`,
`∫ x in I, |f ⊞ g x| ^ p.toReal ≤ ∫ x in I, |f x| ^ p.toReal + ∫ x in I, |g x| ^ p.toReal`. -/
theorem lp_integral_boxplus_le (I : Set ℝ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤)
    (f g : MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict I)) :
    ∫ x in I, |lpBoxplus f g x| ^ p.toReal ≤
      (∫ x in I, |f x| ^ p.toReal) + ∫ x in I, |g x| ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hint (h : MeasureTheory.Lp ℝ p (volume.restrict I)) :
      Integrable (fun x ↦ |h x| ^ p.toReal) (volume.restrict I) := by
    simpa [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hp0 hp_top.ne
  have hae : ∀ᵐ x ∂(volume.restrict I),
      |lpBoxplus f g x| ^ p.toReal ≤ |f x| ^ p.toReal + |g x| ^ p.toReal := by
    filter_upwards [lpBoxplus_coeFn f g] with x hx
    rw [hx]; exact abs_boxplus_rpow_le (f x) (g x) ENNReal.toReal_nonneg
  calc ∫ x in I, |lpBoxplus f g x| ^ p.toReal
      ≤ ∫ x in I, (|f x| ^ p.toReal + |g x| ^ p.toReal) :=
        integral_mono_ae (hint (lpBoxplus f g)) ((hint f).add (hint g)) hae
    _ = (∫ x in I, |f x| ^ p.toReal) + ∫ x in I, |g x| ^ p.toReal :=
        integral_add (hint f) (hint g)

/-- `(L_p(μ), ⊞, ·)` is an idempotent symmetric space over `ℝ` (lines 879–896). -/
noncomputable instance instIdempotentSymmetricSpaceLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) : IdempotentSymmetricSpace ℝ (MeasureTheory.Lp ℝ p μ) where
  sadd := lpBoxplus; szero := 0; sneg := Neg.neg; ssmul := HSMul.hSMul
  sadd_self f := Lp.ext (by filter_upwards [lpBoxplus_coeFn f f] with x hx; rw [hx, boxplus_self])
  sadd_comm f g := Lp.ext (by
    filter_upwards [lpBoxplus_coeFn f g, lpBoxplus_coeFn g f] with x h1 h2
    rw [h1, h2, boxplus_comm])
  sadd_zero f := Lp.ext (by
    filter_upwards [lpBoxplus_coeFn f 0, Lp.coeFn_zero ℝ p μ] with x h1 h2
    rw [h1, h2, Pi.zero_apply, boxplus_zero])
  sadd_neg_self f := Lp.ext (by
    filter_upwards [lpBoxplus_coeFn f (-f), Lp.coeFn_neg f, Lp.coeFn_zero ℝ p μ] with x h1 h2 h0
    rw [h1, h2, Pi.neg_apply, boxplus_neg_self, h0, Pi.zero_apply])
  ssmul_sadd a f g := Lp.ext (by
    filter_upwards [Lp.coeFn_smul a (lpBoxplus f g), lpBoxplus_coeFn f g,
      lpBoxplus_coeFn (a • f) (a • g), Lp.coeFn_smul a f, Lp.coeFn_smul a g] with x h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, h5, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_boxplus])
  badd_ssmul a b f := Lp.ext (by
    rw [real_badd]
    filter_upwards [Lp.coeFn_smul (boxplus a b) f, lpBoxplus_coeFn (a • f) (b • f),
      Lp.coeFn_smul a f, Lp.coeFn_smul b f] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_comm (boxplus a b), mul_boxplus, mul_comm (f x) a,
      mul_comm (f x) b])
  bmul_ssmul a b f := by simp [mul_smul]
  one_ssmul f := by simp
  sneg_eq_neg_one_ssmul f := by simp

/-- `(L_p(λ|_I), ⊞, ·)` on `I ⊆ ℝ` with Lebesgue measure as an `IdempotentSymmetricSpace`. -/
@[instance_reducible]
noncomputable def lp_idempotentSymmetricSpace (I : Set ℝ) (p : ℝ≥0∞) :
    IdempotentSymmetricSpace ℝ (MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict I)) :=
  inferInstance
@[simp, grind =] theorem lp_sadd_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : MeasureTheory.Lp ℝ p μ) : symmAdd ℝ f g = lpBoxplus f g := rfl
end LpExample

/-! ### Maslov convexity, inverse-`𝔹`-convexity, and Proposition `comb` (lines 901–935) -/

section SubspaceCharacterization

/-- Membership in the nonnegative Maslov cone `𝕄 = ℝ ∪ {-∞} ⊆ 𝕄̃`. -/
def InMaslovCone (t : MaslovSymm) : Prop := t = maslovZero ∨ ∃ r : ℝ, t = maslovPos r
theorem inMaslovCone_def (t : MaslovSymm) :
    InMaslovCone t ↔ t = maslovZero ∨ ∃ r : ℝ, t = maslovPos r := Iff.rfl

@[simp, grind =] theorem inMaslovCone_iff_nonneg (t : MaslovSymm) :
    InMaslovCone t ↔ 0 ≤ psiExp t := by
  rcases maslovSymm_cases t with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp [inMaslovCone_def]
  · simp [inMaslovCone_def, (Real.exp_pos r).le]
  · simp only [inMaslovCone_def, maslovNeg_ne_zero, false_or, psiExp_maslovNeg,
      Left.nonneg_neg_iff]
    exact ⟨fun ⟨s, hs⟩ ↦ absurd hs.symm (maslovPos_ne_neg s r),
      fun h ↦ absurd h (Real.exp_pos r).not_ge⟩

/-- `M ⊆ 𝕄̃ⁿ` is `𝕄`-convex if `x ⊞̃ t y ∈ M` for all `x, y ∈ M` and `t ∈ 𝕄` (Remark 901). -/
def IsMaslovConvex {n : ℕ} (M : Set (Fin n → MaslovSymm)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ t : MaslovSymm, InMaslovCone t → symmAdd MaslovSymm x (symmSmul t y) ∈ M
theorem isMaslovConvex_def {n : ℕ} (M : Set (Fin n → MaslovSymm)) :
    IsMaslovConvex M ↔ ∀ x ∈ M, ∀ y ∈ M, ∀ t : MaslovSymm, InMaslovCone t →
      symmAdd MaslovSymm x (symmSmul t y) ∈ M := Iff.rfl

theorem isMaslovConvex_iff_psiExp {n : ℕ} (M : Set (Fin n → MaslovSymm)) :
    IsMaslovConvex M ↔
      ∀ x ∈ (fun z i ↦ psiExp (z i)) '' M, ∀ y ∈ (fun z i ↦ psiExp (z i)) '' M,
        ∀ t : ℝ, 0 ≤ t → vecBoxplus x (t • y) ∈ (fun z i ↦ psiExp (z i)) '' M := by
  let φ : (Fin n → MaslovSymm) ≃ (Fin n → ℝ) :=
    { toFun := fun z i ↦ psiExp (z i), invFun := fun x i ↦ psiLog (x i)
      left_inv := fun z ↦ funext fun i ↦ psiLog_psiExp (z i)
      right_inv := fun x ↦ funext fun i ↦ psiExp_psiLog (x i) }
  have hmap (x y : Fin n → MaslovSymm) (t : MaslovSymm) :
      φ (symmAdd MaslovSymm x (symmSmul t y)) = vecBoxplus (φ x) (psiExp t • φ y) := by
    ext i; dsimp [φ]; simp
  refine ⟨fun hM x hx y hy t ht ↦ ?_, fun hC x hx y hy t ht ↦ ?_⟩
  · rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    refine ⟨symmAdd MaslovSymm x₀ (symmSmul (psiLog t) y₀),
      hM x₀ hx₀ y₀ hy₀ (psiLog t) ((inMaslovCone_iff_nonneg _).mpr (by simpa using ht)), ?_⟩
    simpa [φ] using hmap x₀ y₀ (psiLog t)
  · obtain ⟨w, hw, hweq⟩ := hC (φ x) ⟨x, hx, rfl⟩ (φ y) ⟨y, hy, rfl⟩ (psiExp t)
      ((inMaslovCone_iff_nonneg t).mp ht)
    rw [← hmap x y t] at hweq; rwa [← φ.injective hweq]

theorem IsIdempotentSymmSubspace.isMaslovConvex {n : ℕ} {M : Set (Fin n → MaslovSymm)}
    (hM : IsIdempotentSymmSubspace (K := MaslovSymm) M) : IsMaslovConvex M :=
  fun x hx y hy t _ ↦ hM x hx y hy t

/-- Membership in `[1, +∞] ⊆ ℝ⁻¹`. -/
def InRInvUnitAbove (t : RInv) : Prop :=
  t = rinvTop ∨ ∃ a : {s : ℝ // s ≠ 0}, 1 ≤ a.1 ∧ t = rinvCoe a
theorem inRInvUnitAbove_def (t : RInv) :
    InRInvUnitAbove t ↔ t = rinvTop ∨ ∃ a : {s : ℝ // s ≠ 0}, 1 ≤ a.1 ∧ t = rinvCoe a := Iff.rfl

@[simp, grind =] theorem inRInvUnitAbove_iff_Icc (t : RInv) :
    InRInvUnitAbove t ↔ rinvEquivReal.symm t ∈ Set.Icc (0 : ℝ) 1 := by
  cases t using WithTop.recTopCoe with
  | top =>
    change InRInvUnitAbove rinvTop ↔ rinvEquivReal.symm rinvTop ∈ Set.Icc (0 : ℝ) 1
    simp [inRInvUnitAbove_def]
  | coe a =>
    change InRInvUnitAbove (rinvCoe a) ↔ rinvEquivReal.symm (rinvCoe a) ∈ Set.Icc (0 : ℝ) 1
    constructor
    · rintro (h | ⟨b, hb1, hb⟩)
      · exact absurd h (WithTop.coe_ne_top : (a : WithTop {s : ℝ // s ≠ 0}) ≠ ⊤)
      · have hab : a = b := WithTop.coe_eq_coe.mp hb
        rw [rinvEquivReal_symm_coe, hab]
        exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hb1⟩
    · rintro ⟨ha0, ha1⟩
      rw [rinvEquivReal_symm_coe] at ha0 ha1
      have ha_pos : 0 < a.1 := lt_of_le_of_ne (inv_nonneg.mp ha0) a.2.symm
      exact Or.inr ⟨a, inv_inv a.1 ▸ (one_le_inv₀ (inv_pos.mpr ha_pos)).mpr ha1, rfl⟩

/-- `C ⊆ ℝ⁻ⁿ` is inverse-`𝔹`-convex if `x ⊞⁻¹ t y ∈ C` for `x, y ∈ C`, `t ∈ [1, +∞]`. -/
def IsInvBConvex {n : ℕ} (C : Set (Fin n → RInv)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t : RInv, InRInvUnitAbove t → symmAdd RInv x (symmSmul t y) ∈ C
theorem isInvBConvex_def {n : ℕ} (C : Set (Fin n → RInv)) :
    IsInvBConvex C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ t : RInv, InRInvUnitAbove t →
      symmAdd RInv x (symmSmul t y) ∈ C := Iff.rfl

theorem isInvBConvex_iff_real {n : ℕ} (C : Set (Fin n → RInv)) :
    IsInvBConvex C ↔
      ∀ x ∈ (fun z i ↦ rinvEquivReal.symm (z i)) '' C,
        ∀ y ∈ (fun z i ↦ rinvEquivReal.symm (z i)) '' C,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          vecBoxplus x (t • y) ∈ (fun z i ↦ rinvEquivReal.symm (z i)) '' C := by
  let φ : (Fin n → RInv) ≃ (Fin n → ℝ) :=
    { toFun := fun z i ↦ rinvEquivReal.symm (z i), invFun := fun x i ↦ rinvEquivReal (x i)
      left_inv := fun z ↦ funext fun i ↦ rinvEquivReal.apply_symm_apply (z i)
      right_inv := fun x ↦ funext fun i ↦ rinvEquivReal.symm_apply_apply (x i) }
  have hmap (x y : Fin n → RInv) (t : RInv) :
      φ (symmAdd RInv x (symmSmul t y)) = vecBoxplus (φ x) (rinvEquivReal.symm t • φ y) := by
    ext i; dsimp [φ]; apply rinvEquivReal.injective
    rw [rinvEquivReal_boxplus, rinvEquivReal_mul]; simp
  refine ⟨fun hC x hx y hy t ht ↦ ?_, fun hD x hx y hy t ht ↦ ?_⟩
  · rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    refine ⟨symmAdd RInv x₀ (symmSmul (rinvEquivReal t) y₀),
      hC x₀ hx₀ y₀ hy₀ (rinvEquivReal t) ((inRInvUnitAbove_iff_Icc _).mpr (by simpa using ht)),
      ?_⟩
    simpa [φ] using hmap x₀ y₀ (rinvEquivReal t)
  · obtain ⟨w, hw, hweq⟩ := hD (φ x) ⟨x, hx, rfl⟩ (φ y) ⟨y, hy, rfl⟩ (rinvEquivReal.symm t)
      ((inRInvUnitAbove_iff_Icc t).mp ht)
    rw [← hmap x y t] at hweq; rwa [← φ.injective hweq]

theorem IsIdempotentSymmSubspace.isInvBConvex {n : ℕ} {C : Set (Fin n → RInv)}
    (hC : IsIdempotentSymmSubspace (K := RInv) C) : IsInvBConvex C :=
  fun x hx y hy t _ ↦ hC x hx y hy t

private lemma fsum_map {α β : Type*} (e : α ↪ β) (s : Finset α) (x : β → ℝ) :
    fsum (s.map e) x = fsum s (x ∘ e) := by
  refine tendsto_nhds_unique (tendsto_phiFinsetSum_fsum (s.map e) x) ?_
  have heq (p : ℕ) : phiFinsetSum p (s.map e) x = phiFinsetSum p s (x ∘ e) := by
    rw [phiFinsetSum_def, phiFinsetSum_def, Finset.sum_map]; rfl
  simpa only [heq] using tendsto_phiFinsetSum_fsum s (x ∘ e)

private lemma fin_univ_erase_eq_map {k : ℕ} (i : Fin (k + 1)) :
    (Finset.univ : Finset (Fin (k + 1))).erase i = Finset.univ.map (Fin.succAboveEmb i) := by
  ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
    Fin.succAboveEmb_apply]
  exact ⟨fun h ↦ (Fin.exists_succAbove_eq h).imp fun m hm ↦ ⟨trivial, hm⟩,
    fun ⟨m, _, hm⟩ ↦ hm ▸ Fin.succAbove_ne i m⟩

private noncomputable def finBoxplusFold {n : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → Fin n → ℝ) → (Fin n → ℝ)
  | 0, w => w 0
  | _ + 1, w => vecBoxplus (w 0) (finBoxplusFold (fun i ↦ w i.succ))

private lemma finBoxplusFold_mem {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) :
    ∀ {m : ℕ} (w : Fin (m + 1) → Fin n → ℝ), (∀ i, w i ∈ Y) → finBoxplusFold w ∈ Y
  | 0, _w, hw => hw 0
  | _ + 1, w, hw =>
    hY.sadd_mem (hw 0) (finBoxplusFold_mem hY (fun i ↦ w i.succ) (fun i ↦ hw i.succ))

private lemma fsum_univ_succ_nonneg {m : ℕ} (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    fsum Finset.univ a = boxplus (a 0) (fsum Finset.univ (fun i : Fin (m + 1) ↦ a i.succ)) := by
  have h1 := fsum_of_nonneg (I := (Finset.univ : Finset (Fin (m + 2)))) Finset.univ_nonempty
    fun i _ ↦ ha i
  have h2 := fsum_of_nonneg (I := (Finset.univ : Finset (Fin (m + 1)))) Finset.univ_nonempty
    fun i _ ↦ ha i.succ
  have h2_nn : 0 ≤ fsum Finset.univ (fun i : Fin (m + 1) ↦ a i.succ) := by
    rw [h2]; exact (ha (0 : Fin (m + 1)).succ).trans
      (Finset.le_sup' (fun i : Fin (m + 1) ↦ a i.succ) (Finset.mem_univ (0 : Fin (m + 1))))
  rw [h1, boxplus_of_nonneg (ha 0) h2_nn, h2]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' a (Finset.mem_univ (0 : Fin (m + 2))))
      (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' a (Finset.mem_univ j.succ)))
  cases i using Fin.cases with
  | zero => exact le_max_left _ _
  | succ j =>
    exact le_trans (Finset.le_sup' (fun i : Fin (m + 1) ↦ a i.succ) (Finset.mem_univ j))
      (le_max_right _ _)

private lemma vecFsum_eq_finBoxplusFold_of_same_sign {n : ℕ} :
    ∀ {m : ℕ} (w : Fin (m + 1) → Fin n → ℝ),
      (∀ r : Fin n, (∀ i, 0 ≤ w i r) ∨ (∀ i, w i r ≤ 0)) →
      vecFsum Finset.univ w = finBoxplusFold w := by
  intro m w hsign; ext r
  induction m with
  | zero =>
    rw [vecFsum_apply, finBoxplusFold,
      show (Finset.univ : Finset (Fin 1)) = {0} by ext i; fin_cases i; simp, fsum_singleton]
  | succ m ih =>
    rw [vecFsum_apply, finBoxplusFold, vecBoxplus_apply]
    have hsub : ∀ r' : Fin n,
        (∀ i : Fin (m + 1), 0 ≤ w i.succ r') ∨ (∀ i : Fin (m + 1), w i.succ r' ≤ 0) :=
      fun r' ↦ (hsign r').elim (fun h ↦ Or.inl fun i ↦ h i.succ) (fun h ↦ Or.inr fun i ↦ h i.succ)
    have ihr := ih (fun i ↦ w i.succ) hsub
    rw [vecFsum_apply] at ihr; rw [← ihr]
    rcases hsign r with hpos | hneg
    · exact fsum_univ_succ_nonneg (fun i ↦ w i r) hpos
    · have h := fsum_univ_succ_nonneg (fun i ↦ -w i r) fun i ↦ neg_nonneg.mpr (hneg i)
      rw [← neg_fsum Finset.univ (fun i ↦ w i r),
        ← neg_fsum Finset.univ (fun i : Fin (m + 1) ↦ w i.succ r),
        ← neg_boxplus (w 0 r) (fsum Finset.univ (fun i : Fin (m + 1) ↦ w i.succ r))] at h
      exact neg_inj.mp h

private lemma vecFsum_smul_mem_succ {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) :
    ∀ (k : ℕ) (x : Fin (k + 1) → Fin n → ℝ), (∀ i, x i ∈ Y) → ∀ t : Fin (k + 1) → ℝ,
      vecFsum Finset.univ (fun i ↦ t i • x i) ∈ Y
  | 0, x, hx, t => by
    have heq : vecFsum Finset.univ (fun i : Fin 1 ↦ t i • x i) = t 0 • x 0 := by
      ext r; rw [vecFsum_apply,
        show (Finset.univ : Finset (Fin 1)) = {0} by ext i; fin_cases i; simp, fsum_singleton,
        Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact hY.ssmul_mem (t 0) (hx 0)
  | k + 1, x, hx, t => by
    let y : Fin (k + 2) → Fin n → ℝ := fun i ↦ t i • x i
    let w : Fin (k + 2) → Fin n → ℝ := fun i ↦ vecBoxplus (y i) (vecFsum (Finset.univ.erase i) y)
    have hw_mem : ∀ i, w i ∈ Y := fun i ↦ by
      have herase : vecFsum (Finset.univ.erase i) y =
          vecFsum Finset.univ (fun j : Fin (k + 1) ↦ t (i.succAbove j) • x (i.succAbove j)) := by
        ext r; simp only [vecFsum_apply, fin_univ_erase_eq_map, fsum_map]; rfl
      refine hY.sadd_mem (hY.ssmul_mem (t i) (hx i)) ?_
      rw [herase]
      exact vecFsum_smul_mem_succ hY k (fun j ↦ x (i.succAbove j)) (fun j ↦ hx (i.succAbove j))
        (fun j ↦ t (i.succAbove j))
    have hdecompos : vecFsum Finset.univ y = vecFsum Finset.univ w := by
      ext r; simpa only [vecFsum_apply, w, vecBoxplus_apply] using
        fsum_eq_fsum_boxplus_erase Finset.univ (fun i ↦ y i r)
    have hsign : ∀ r : Fin n, (∀ i, 0 ≤ w i r) ∨ (∀ i, w i r ≤ 0) := fun r ↦ by
      have hmem : ∀ i, w i r = 0 ∨ w i r = fsum Finset.univ (fun j ↦ y j r) := fun i ↦
        fsum_erase_boxplus_mem (Finset.mem_univ i)
      rcases le_total 0 (fsum Finset.univ (fun j ↦ y j r)) with hpos | hneg
      · left; intro i; rcases hmem i with h0 | hz <;> linarith
      · right; intro i; rcases hmem i with h0 | hz <;> linarith
    rw [hdecompos, vecFsum_eq_finBoxplusFold_of_same_sign w hsign]
    exact finBoxplusFold_mem hY w hw_mem

/-- Proposition `comb` (lines 904–927): `Y ⊆ ℝⁿ` is an idempotent symmetric subspace iff it is
closed under arbitrary finite combinations `vecFsum Finset.univ (fun i ↦ t i • x i)` (`0 < m`). -/
theorem isIdempotentSymmSubspace_iff_vecFsum_mem {n : ℕ} (Y : Set (Fin n → ℝ)) :
    IsIdempotentSymmSubspace (K := ℝ) Y ↔
      ∀ m : ℕ, 0 < m → ∀ x : Fin m → Fin n → ℝ, (∀ i : Fin m, x i ∈ Y) →
        ∀ t : Fin m → ℝ, vecFsum Finset.univ (fun i ↦ t i • x i) ∈ Y := by
  refine ⟨fun hY m hm x hx t ↦ ?_, fun hcomb x hx y hy t ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact vecFsum_smul_mem_succ hY k x hx t
  · have h2 := hcomb 2 (by norm_num) ![x, y] (fun i ↦ by fin_cases i <;> assumption) ![1, t]
    have heq : vecFsum Finset.univ (fun i : Fin 2 ↦ (![1, t] i) • ![x, y] i) =
        vecBoxplus x (t • y) := by
      ext r; rw [vecFsum_apply, vecBoxplus_apply,
        show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
        fsum_pair (by decide : (0 : Fin 2) ≠ 1)]; simp
    rw [real_pi_sadd, real_pi_ssmul, ← heq]; exact h2

/-- Proposition (line 931): every idempotent symmetric subspace `Y ⊆ ℝⁿ` is idempotent symmetric
convex (`∀ x, y ∈ Y, ∀ t ∈ [0, 1], x ⊞ t y ∈ Y`). -/
theorem isIdempotentSymmSubspace_boxplus_smul_Icc {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) :
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ t ∈ Set.Icc (0 : ℝ) 1, vecBoxplus x (t • y) ∈ Y :=
  fun x hx y hy t _ ↦ by simpa using hY x hx y hy t

end SubspaceCharacterization

end Papers.arxiv_2401_07317

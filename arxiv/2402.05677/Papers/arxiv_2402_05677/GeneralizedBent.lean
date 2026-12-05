module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BooleanBent4
public import Papers.arxiv_2402_05677.CyclotomicRigidity

/-!
# Generalized Boolean Functions, `ℤ_{2^k}`-Bentness, and Bent Duals

This module formalizes generalized Walsh–Hadamard transforms, `ℤ_{2^k}`-bent and generalized bent
(`gbent`) functions, unique `2`-adic bit decompositions, Boolean bent duals and the affine dual
additivity criterion (Proposition 3.1), and Maiorana–McFarland duals from
Section 3 and Section 4 of Anbar, Kudin, Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`).
(Dyadic scaling characterizations, odd-dimension non-existence, and bent partitions live in
`BentPartitions.lean`.)

## Main declarations

* `zmodTwoPowFromBits`, `zmodTwoPowBit`, `zmodTwoPowBitsEquiv`, `genBoolBitsEquiv`: unique base-`2`
  digit expansion of `ZMod (2 ^ k)` and generalized Boolean functions `α → ZMod (2 ^ k)`.
* `mvGenHadamard`, `IsMvZ2kBent`, `IsMvGbent`, `univariateGenHadamard`, `IsUnivariateZ2kBent`,
  `IsUnivariateGbent`, `bivariateWalshReal`, `bivariateWalsh`, `IsBivariateBent`,
  `bivariateGenHadamard`, `IsBivariateZ2kBent`, `IsBivariateGbent`, and their equivalences with
  `IsAbelianBent`.
* `mvBentDual`, `univariateBentDual`, `bivariateBentDual`, `bitAffineSpace`,
  `add_three_mem_bitAffineSpace`, and Proposition 3.1:
  `isMvGbent_iff_dual_add`, `isUnivariateGbent_iff_dual_add`, `isBivariateGbent_iff_dual_add`
  (in both three-term and four-term forms), together with `univariateBentDual_add_trace`,
  `isBivariateBent_maioranaMcFarland`, and `bivariateBentDual_maioranaMcFarland`.

## Source correspondence

* Section 3 (`\label{sec3}`, lines 383–428): `mvGenHadamard`, `IsMvZ2kBent`, `IsMvGbent`,
  `zmodTwoPowBitsEquiv`, `genBoolBitsEquiv`, `mvBentDual`, `isMvGbent_iff_dual_add`.
* Section 3.2 & Section 4 (`\label{equiv}`, lines 950–968, 1050–1059, 1206–1252):
  `univariateGenHadamard`, `IsUnivariateZ2kBent`, `IsUnivariateGbent`, `univariateBentDual`,
  `univariateBentDual_add_trace`, `isUnivariateGbent_iff_dual_add`, `bivariateWalsh`,
  `IsBivariateBent`, `bivariateGenHadamard`, `IsBivariateZ2kBent`, `IsBivariateGbent`,
  `bivariateBentDual`, `isBivariateBent_maioranaMcFarland`, `bivariateBentDual_maioranaMcFarland`,
  `isBivariateGbent_iff_dual_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### 1. Shared Characteristic-2 Pairing Helpers and Base-`2` Digit Expansion -/

private lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add_complex (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma neg_one_pow_zmod2_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_one_pow_zmod2_add_complex, ih]

private lemma two_rpow_half_sq_eq (d : ℕ) : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma norm_eq_two_rpow_half_iff (z : ℂ) (d : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((d : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ d := by
  have hpos : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  refine ⟨fun h ↦ by rw [h, two_rpow_half_sq_eq], fun h ↦ ?_⟩
  have h1 : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 := h.trans (two_rpow_half_sq_eq d).symm
  nlinarith [norm_nonneg z]

private lemma two_rpow_even_half {d m : ℕ} (hd : d = 2 * m) :
    (2 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ m := by
  subst hd
  have hexp : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private structure PairingData (α : Type*) [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    (d : ℕ) where
  card_eq : Fintype.card α = 2 ^ d
  B : α → α → ZMod 2
  B_add_left : ∀ u₁ u₂ x, B (u₁ + u₂) x = B u₁ x + B u₂ x
  B_symm : ∀ u x, B u x = B x u
  B_nondeg : ∀ x, x ≠ 0 → ∃ u, B u x = 1

private lemma PairingData.B_zero_right {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    {d : ℕ} (P : PairingData α d) (u : α) : P.B u 0 = 0 := by
  have h := P.B_add_left 0 0 u
  rw [zero_add, CharTwo.add_self_eq_zero] at h
  exact (P.B_symm u 0).trans h

private lemma PairingData.B_add_right {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    {d : ℕ} (P : PairingData α d) (u x₁ x₂ : α) : P.B u (x₁ + x₂) = P.B u x₁ + P.B u x₂ := by
  rw [P.B_symm, P.B_add_left, P.B_symm x₁ u, P.B_symm x₂ u]

private lemma PairingData.add_self_eq_zero {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    (x : α) : x + x = 0 := by
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private def PairingData.toAddChar {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    {d : ℕ} (P : PairingData α d) (u : α) : AddChar α ℂ where
  toFun x := (-1 : ℂ) ^ (P.B u x).val
  map_zero_eq_one' := by rw [P.B_zero_right, ZMod.val_zero, pow_zero]
  map_add_eq_mul' x y := by rw [P.B_add_right, neg_one_pow_zmod2_add_complex]

@[simp]
private lemma PairingData.toAddChar_apply {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) (u x : α) :
    P.toAddChar u x = (-1 : ℂ) ^ (P.B u x).val := rfl

private lemma PairingData.toAddChar_bijective {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) : Function.Bijective P.toAddChar := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ h ↦ ?_, AddChar.card_eq.symm⟩
  by_contra hne
  have hdiff : u₁ + u₂ ≠ 0 := fun h0 ↦ hne (by
    calc u₁ = (u₁ + u₂) + u₂ := by rw [add_assoc, PairingData.add_self_eq_zero, add_zero]
      _ = u₂ := by rw [h0, zero_add])
  obtain ⟨x, hx⟩ := P.B_nondeg (u₁ + u₂) hdiff
  have hx' : P.B u₁ x + P.B u₂ x = 1 :=
    (P.B_add_left u₁ u₂ x).symm.trans ((P.B_symm (u₁ + u₂) x).trans hx)
  have heval : (-1 : ℂ) ^ (P.B u₁ x).val = (-1 : ℂ) ^ (P.B u₂ x).val := DFunLike.congr_fun h x
  rcases zmod2_cases (P.B u₁ x) with h1 | h1 <;> rcases zmod2_cases (P.B u₂ x) with h2 | h2
  · rw [h1, h2] at hx'; revert hx'; decide
  · rw [h1, h2, ZMod.val_zero, ZMod.val_one] at heval; norm_num at heval
  · rw [h1, h2, ZMod.val_one, ZMod.val_zero] at heval; norm_num at heval
  · rw [h1, h2] at hx'; revert hx'; decide

private lemma PairingData.sum_neg_one_pow_eq {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] [DecidableEq α] {d : ℕ} (P : PairingData α d) (x : α) :
    ∑ u : α, (-1 : ℂ) ^ (P.B u x).val = if x = 0 then (2 : ℂ) ^ d else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [P.B_zero_right, P.card_eq]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    obtain ⟨u₀, hu₀⟩ := P.B_nondeg x hx
    set S : ℂ := ∑ u : α, (-1 : ℂ) ^ (P.B u x).val
    have hneg : S = -S := by
      calc S = ∑ u : α, (-1 : ℂ) ^ (P.B (u + u₀) x).val :=
            (Equiv.sum_comp (Equiv.addRight u₀) (fun u ↦ (-1 : ℂ) ^ (P.B u x).val)).symm
        _ = ∑ u : α, (-1 : ℂ) ^ (P.B u x).val * (-1 : ℂ) :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [P.B_add_left, neg_one_pow_zmod2_add_complex, hu₀, ZMod.val_one, pow_one]
        _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
    exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * S = 0)).resolve_left two_ne_zero

/-- Reconstructs an element of `ZMod (2 ^ k)` from its `k` base-`2` digits `a : Fin k → ZMod 2` via
`∑ j : Fin k, 2 ^ j.val * (a j).val` (Section 3, line 406). -/
def zmodTwoPowFromBits {k : ℕ} (a : Fin k → ZMod 2) : ZMod (2 ^ k) :=
  ∑ j : Fin k, (2 ^ j.val : ZMod (2 ^ k)) * ((a j).val : ZMod (2 ^ k))

theorem zmodTwoPowFromBits_def {k : ℕ} (a : Fin k → ZMod 2) :
    zmodTwoPowFromBits a =
      ∑ j : Fin k, (2 ^ j.val : ZMod (2 ^ k)) * ((a j).val : ZMod (2 ^ k)) := by rfl

/-- Extracts the `j`-th base-`2` digit `((z.val / 2 ^ j.val) % 2 : ℕ)` of `z : ZMod (2 ^ k)`. -/
def zmodTwoPowBit {k : ℕ} (z : ZMod (2 ^ k)) (j : Fin k) : ZMod 2 :=
  (((z.val / 2 ^ j.val) % 2 : ℕ) : ZMod 2)

theorem zmodTwoPowBit_def {k : ℕ} (z : ZMod (2 ^ k)) (j : Fin k) :
    zmodTwoPowBit z j = (((z.val / 2 ^ j.val) % 2 : ℕ) : ZMod 2) := by rfl

@[simp, grind =]
theorem val_zmodTwoPowBit {k : ℕ} (z : ZMod (2 ^ k)) (j : Fin k) :
    (zmodTwoPowBit z j).val = (z.val / 2 ^ j.val) % 2 := by
  rw [zmodTwoPowBit_def, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))]

private lemma sum_two_pow_mul_val_lt (k : ℕ) (a : Fin k → ZMod 2) :
    ∑ j : Fin k, 2 ^ j.val * (a j).val < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun j ↦ a j.castSucc)
    have hmul : 2 ^ k * (a (Fin.last k)).val ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_lt_succ (ZMod.val_lt _))
    rw [pow_succ']; omega

@[simp, grind =]
theorem val_zmodTwoPowFromBits {k : ℕ} (a : Fin k → ZMod 2) :
    (zmodTwoPowFromBits a).val = ∑ j : Fin k, 2 ^ j.val * (a j).val := by
  have hcast : zmodTwoPowFromBits a =
      ((∑ j : Fin k, 2 ^ j.val * (a j).val : ℕ) : ZMod (2 ^ k)) := by simp [zmodTwoPowFromBits_def]
  rw [hcast, ZMod.val_natCast_of_lt (sum_two_pow_mul_val_lt k a)]

private lemma nat_sum_two_pow_div_mod_two (k m : ℕ) :
    ∑ j : Fin k, 2 ^ j.val * ((m / 2 ^ j.val) % 2) = m % 2 ^ k := by
  induction k generalizing m with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, one_mul, Fin.val_succ]
    have hstep : ∑ i : Fin k, 2 ^ (i.val + 1) * ((m / 2 ^ (i.val + 1)) % 2) =
        2 * ∑ i : Fin k, 2 ^ i.val * (((m / 2) / 2 ^ i.val) % 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show m / 2 ^ (i.val + 1) = (m / 2) / 2 ^ i.val by
        rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm], pow_succ']; ring
    rw [hstep, ih (m / 2), pow_succ']
    have hmod2 : m % 2 + 2 * ((m / 2) % 2 ^ k) < 2 * 2 ^ k := by
      have h1 := Nat.mod_lt m (by positivity : 0 < 2)
      have h2 := Nat.mod_lt (m / 2) (by positivity : 0 < 2 ^ k)
      omega
    have heq : m = (m % 2 + 2 * ((m / 2) % 2 ^ k)) + (2 * 2 ^ k) * ((m / 2) / 2 ^ k) := by
      calc m = m % 2 + 2 * (m / 2) := (Nat.mod_add_div m 2).symm
        _ = m % 2 + 2 * ((m / 2) % 2 ^ k + 2 ^ k * ((m / 2) / 2 ^ k)) := by
              rw [Nat.mod_add_div (m / 2) (2 ^ k)]
        _ = (m % 2 + 2 * ((m / 2) % 2 ^ k)) + (2 * 2 ^ k) * ((m / 2) / 2 ^ k) := by ring
    conv_rhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]

@[simp, grind =]
theorem zmodTwoPowFromBits_zmodTwoPowBit {k : ℕ} (z : ZMod (2 ^ k)) :
    zmodTwoPowFromBits (zmodTwoPowBit z) = z := by
  apply ZMod.val_injective
  rw [val_zmodTwoPowFromBits]; simp_rw [val_zmodTwoPowBit]
  rw [nat_sum_two_pow_div_mod_two, Nat.mod_eq_of_lt z.val_lt]

@[simp, grind =]
theorem zmodTwoPowBit_zmodTwoPowFromBits {k : ℕ} (a : Fin k → ZMod 2) (j : Fin k) :
    zmodTwoPowBit (zmodTwoPowFromBits a) j = a j := by
  have hsurj : Function.Surjective (zmodTwoPowFromBits (k := k)) :=
    fun z ↦ ⟨zmodTwoPowBit z, zmodTwoPowFromBits_zmodTwoPowBit z⟩
  have hcard : Fintype.card (Fin k → ZMod 2) = Fintype.card (ZMod (2 ^ k)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ZMod.card]
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩).injective
  exact congrFun (hinj (zmodTwoPowFromBits_zmodTwoPowBit (zmodTwoPowFromBits a))) j

/-- Canonical base-`2` digit equivalence `(Fin k → ZMod 2) ≃ ZMod (2 ^ k)`. -/
def zmodTwoPowBitsEquiv (k : ℕ) : (Fin k → ZMod 2) ≃ ZMod (2 ^ k) where
  toFun := zmodTwoPowFromBits
  invFun := zmodTwoPowBit
  left_inv a := funext (zmodTwoPowBit_zmodTwoPowFromBits a)
  right_inv := zmodTwoPowFromBits_zmodTwoPowBit

@[simp, grind =]
theorem zmodTwoPowBitsEquiv_apply {k : ℕ} (a : Fin k → ZMod 2) :
    zmodTwoPowBitsEquiv k a = zmodTwoPowFromBits a := by rfl

@[simp, grind =]
theorem zmodTwoPowBitsEquiv_symm_apply {k : ℕ} (z : ZMod (2 ^ k)) :
    (zmodTwoPowBitsEquiv k).symm z = zmodTwoPowBit z := by rfl

/-- Function-level base-`2` bit decomposition equivalence
`(Fin k → α → ZMod 2) ≃ (α → ZMod (2 ^ k))` for generalized Boolean functions (lines 403–408). -/
def genBoolBitsEquiv {α : Type*} {k : ℕ} : (Fin k → α → ZMod 2) ≃ (α → ZMod (2 ^ k)) where
  toFun a x := zmodTwoPowFromBits (fun j ↦ a j x)
  invFun f j x := zmodTwoPowBit (f x) j
  left_inv a := funext fun j ↦ funext fun x ↦ zmodTwoPowBit_zmodTwoPowFromBits (fun i ↦ a i x) j
  right_inv f := funext fun x ↦ zmodTwoPowFromBits_zmodTwoPowBit (f x)

@[simp, grind =]
theorem genBoolBitsEquiv_apply {α : Type*} {k : ℕ} (a : Fin k → α → ZMod 2) (x : α) :
    genBoolBitsEquiv a x = zmodTwoPowFromBits (fun j ↦ a j x) := by rfl

@[simp, grind =]
theorem genBoolBitsEquiv_symm_apply {α : Type*} {k : ℕ} (f : α → ZMod (2 ^ k)) (j : Fin k)
    (x : α) : genBoolBitsEquiv.symm f j x = zmodTwoPowBit (f x) j := by rfl

/-! ### 2. Generalized Walsh–Hadamard Transforms, `ℤ_{2^k}`-Bentness, and `gbent`ness -/

private noncomputable def PairingData.genHadamard {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d k : ℕ} (P : PairingData α d) (f : α → ZMod (2 ^ k))
    (c : ZMod (2 ^ k)) (u : α) : ℂ :=
  ∑ x : α, (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (P.B u x).val

private lemma PairingData.genHadamard_eq_stdAddChar {α : Type*} [AddCommGroup α]
    [Module (ZMod 2) α] [Fintype α] {d k : ℕ} (P : PairingData α d) (f : α → ZMod (2 ^ k))
    (c : ZMod (2 ^ k)) (u : α) :
    P.genHadamard f c u = ∑ x : α, (-1 : ℂ) ^ (P.B u x).val * ZMod.stdAddChar (c * f x) :=
  Finset.sum_congr rfl fun x _ ↦ by rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, mul_comm]

private lemma PairingData.isZ2kBent_iff_isAbelianBent {α : Type*} [AddCommGroup α]
    [Module (ZMod 2) α] [Fintype α] {d k : ℕ} (P : PairingData α d) (f : α → ZMod (2 ^ k)) :
    (∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : α,
        ‖P.genHadamard f c u‖ = (2 : ℝ) ^ ((d : ℝ) / 2)) ↔ IsAbelianBent f := by
  have hsqrt : Real.sqrt (Fintype.card α) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [P.card_eq, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  rw [isAbelianBent_iff, hsqrt]
  have hbij : Function.Bijective (ZMod.stdAddChar (N := 2 ^ k)).mulShift :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar (2 ^ k)),
        AddChar.card_eq.symm⟩
  refine ⟨fun hf χ ⟨y, hy⟩ ↦ ?_, fun ha c hc u ↦ ?_⟩
  · let ψ : AddChar α ℂ := χ.compAddMonoidHom (.inl _ _)
    let φ : AddChar (ZMod (2 ^ k)) ℂ := χ.compAddMonoidHom (.inr _ _)
    obtain ⟨u, hu⟩ := P.toAddChar_bijective.surjective ψ
    obtain ⟨c, hc⟩ := hbij.surjective φ
    have hc0 : c ≠ 0 := fun h0 ↦ hy (by
      change φ y = 1; rw [← hc, h0, AddChar.mulShift_zero, one_apply])
    have hsum : (∑ x : α, χ (x, f x)) = P.genHadamard f c u := by
      rw [P.genHadamard_eq_stdAddChar]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsplit : χ (x, f x) = ψ x * φ (f x) := by
        rw [show (x, f x) = (x, (0 : ZMod (2 ^ k))) + ((0 : α), f x) by simp,
          χ.map_add_eq_mul]; rfl
      rw [hsplit, ← hu, ← hc]; rfl
    rw [hsum]; exact hf c hc0 u
  · let χ : AddChar (α × ZMod (2 ^ k)) ℂ :=
      (P.toAddChar u).compAddMonoidHom (.fst _ _) *
        ((ZMod.stdAddChar (N := 2 ^ k)).mulShift c).compAddMonoidHom (.snd _ _)
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (ZMod.isPrimitive_stdAddChar (2 ^ k) hc)
    have hsum : P.genHadamard f c u = ∑ x : α, χ (x, f x) := by
      rw [P.genHadamard_eq_stdAddChar]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [χ, AddChar.mulShift_apply]
    rw [hsum]; exact ha χ ⟨y, by simpa [χ] using hy⟩

private def mvPairingData (n : ℕ) : PairingData (Fin n → ZMod 2) n where
  card_eq := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  B u x := u ⬝ᵥ x
  B_add_left := add_dotProduct
  B_symm := dotProduct_comm
  B_nondeg x hx := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    exact ⟨Pi.single i 1, by simp [(zmod2_cases (x i)).resolve_left hi]⟩

private lemma exists_trace_mul_eq_one {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {x : E} (hx : x ≠ 0) : ∃ u : E, Algebra.trace (ZMod 2) E (u * x) = 1 := by
  classical
  let _ := Fintype.ofFinite E
  suffices hex : ∃ a : E, Algebra.trace (ZMod 2) E a = 1 by
    rcases hex with ⟨a, ha⟩; exact ⟨a * x⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hx, mul_one, ha]⟩
  by_contra hall; push Not at hall
  have htr0 : ∀ a : E, Algebra.trace (ZMod 2) E a = 0 := fun a ↦
    (zmod2_cases _).resolve_right (hall a)
  have hcard := card_eq_two_pow_finrank (E := E)
  have hge2 : 2 ≤ Fintype.card E := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  by_cases hr1 : Module.finrank (ZMod 2) E ≤ 1
  · have hfin1 : Module.finrank (ZMod 2) E = 1 := by
      rcases Nat.eq_zero_or_pos (Module.finrank (ZMod 2) E) with h0 | _
      · rw [h0, pow_zero] at hcard; omega
      · omega
    have h1 := algebraMap_trace_eq_sum_pow_two (E := E) 1
    rw [htr0 1, map_zero, hfin1] at h1; simp at h1
  · have hcard4 : 4 ≤ Fintype.card E := by
      have hle : 2 ≤ Module.finrank (ZMod 2) E := by omega
      have := Nat.pow_le_pow_right (by positivity : 0 < 2) hle
      omega
    have hlt_s : #( ({0, 1} : Finset E) ) < #(Finset.univ : Finset E) := by
      have h1 : ({1} : Finset E).card = 1 := Finset.card_singleton 1
      have h2 := Finset.card_insert_le (0 : E) {1}
      rw [Finset.card_univ]; omega
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_s
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    let h : E → ℂ := fun z ↦ if z = 1 then 1 else if z = y then -1 else 0
    have hsum : ∀ u : E,
        ∑ z : E, h z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaBool 0 z).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E ((0 : E) * z)).val = h 0 := fun u ↦ by
      simp_rw [show ∀ z : E, h z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) +
          sigmaBool 0 z).val * Complex.I ^ (Algebra.trace (ZMod 2) E ((0 : E) * z)).val = h z
        from fun z ↦ by simp [htr0]]
      rw [← Finset.sum_subset (Finset.subset_univ ({1, y} : Finset E)) (fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; simp [h, hz.1, hz.2]),
        Finset.sum_pair (Ne.symm hy.2)]
      have h0y : (0 : E) ≠ y := Ne.symm hy.1
      simp [h, hy.2, h0y, (zero_ne_one (α := E))]
    have h10 := (forall_sum_sigmaBool_eq_apply_zero_iff h 0).mp hsum 1 one_ne_zero
    simp [h] at h10

private noncomputable def univariatePairingData (E : Type*) [Field E] [Fintype E]
    [Algebra (ZMod 2) E] : PairingData E (Module.finrank (ZMod 2) E) where
  card_eq := card_eq_two_pow_finrank
  B u x := Algebra.trace (ZMod 2) E (u * x)
  B_add_left u₁ u₂ x := by rw [add_mul, map_add]
  B_symm u x := by rw [mul_comm]
  B_nondeg _ hx := exists_trace_mul_eq_one hx

@[simp]
private lemma univariatePairingData_B {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (u x : E) : (univariatePairingData E).B u x = Algebra.trace (ZMod 2) E (u * x) := rfl

private noncomputable def bivariatePairingData (E : Type*) [Field E] [Fintype E]
    [Algebra (ZMod 2) E] : PairingData (E × E) (2 * Module.finrank (ZMod 2) E) where
  card_eq := by rw [Fintype.card_prod, card_eq_two_pow_finrank, two_mul, pow_add]
  B u x := Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)
  B_add_left u₁ u₂ x := by simp only [Prod.fst_add, Prod.snd_add, add_mul, ← map_add]; congr 1; ring
  B_symm u x := by congr 1; ring
  B_nondeg x hx := by
    by_cases hx1 : x.1 = 0
    · obtain ⟨u₂, hu₂⟩ := exists_trace_mul_eq_one (fun h2 ↦ hx (Prod.ext hx1 h2))
      exact ⟨(0, u₂), by simp [hu₂]⟩
    · obtain ⟨u₁, hu₁⟩ := exists_trace_mul_eq_one hx1
      exact ⟨(u₁, 0), by simp [hu₁]⟩

@[simp]
private lemma bivariatePairingData_B {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (u x : E × E) :
    (bivariatePairingData E).B u x = Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2) := rfl

/-- Multivariate generalized Walsh–Hadamard transform (`\label{sec3}`, line 386):
`ℋ_f(c, u) = ∑_{x ∈ 𝔽₂ⁿ} ζ_{2^k}^{c f(x)} (-1)^{u · x}`. -/
noncomputable def mvGenHadamard {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k))
    (c : ZMod (2 ^ k)) (u : Fin n → ZMod 2) : ℂ :=
  ∑ x : Fin n → ZMod 2, (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (u ⬝ᵥ x).val

theorem mvGenHadamard_def {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) :
    mvGenHadamard f = fun c u ↦ ∑ x : Fin n → ZMod 2,
      (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (u ⬝ᵥ x).val := by rfl

@[simp, grind =]
theorem mvGenHadamard_apply {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k))
    (c : ZMod (2 ^ k)) (u : Fin n → ZMod 2) :
    mvGenHadamard f c u = ∑ x : Fin n → ZMod 2,
      (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (u ⬝ᵥ x).val := by rfl

/-- Multivariate `ℤ_{2^k}`-bentness (Section 3, lines 388–389). -/
def IsMvZ2kBent {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) : Prop :=
  ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : Fin n → ZMod 2,
    ‖mvGenHadamard f c u‖ = (2 : ℝ) ^ ((n : ℝ) / 2)

theorem isMvZ2kBent_def {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) :
    IsMvZ2kBent f = ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : Fin n → ZMod 2,
      ‖mvGenHadamard f c u‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := by rfl

@[simp, grind =]
theorem isMvZ2kBent_iff {n k : ℕ} {f : (Fin n → ZMod 2) → ZMod (2 ^ k)} :
    IsMvZ2kBent f ↔ ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : Fin n → ZMod 2,
      ‖mvGenHadamard f c u‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := Iff.rfl

/-- Multivariate generalized bentness (*gbent*, Section 3, lines 394–396). -/
def IsMvGbent {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) : Prop :=
  ∀ u : Fin n → ZMod 2, ‖mvGenHadamard f 1 u‖ = (2 : ℝ) ^ ((n : ℝ) / 2)

theorem isMvGbent_def {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) :
    IsMvGbent f = ∀ u : Fin n → ZMod 2, ‖mvGenHadamard f 1 u‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := by rfl

@[simp, grind =]
theorem isMvGbent_iff {n k : ℕ} {f : (Fin n → ZMod 2) → ZMod (2 ^ k)} :
    IsMvGbent f ↔ ∀ u : Fin n → ZMod 2, ‖mvGenHadamard f 1 u‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := Iff.rfl

/-- `IsMvZ2kBent` agrees with `IsAbelianBent` (connecting to splitting relative difference sets
in `(Fin n → ZMod 2) × ZMod (2 ^ k)` via `isAbelianBent_iff_isRelativeDifferenceSet`, lines
390–391). -/
theorem isMvZ2kBent_iff_isAbelianBent {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) :
    IsMvZ2kBent f ↔ IsAbelianBent f :=
  (mvPairingData n).isZ2kBent_iff_isAbelianBent f

/-- Univariate generalized Walsh–Hadamard transform over a finite field `E` of characteristic
`2`. -/
noncomputable def univariateGenHadamard {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E, (zetaTwoPow k) ^ (c.val * (f x).val) *
    (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val

theorem univariateGenHadamard_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E → ZMod (2 ^ k)) :
    univariateGenHadamard f = fun c u ↦ let _ := Fintype.ofFinite E
      ∑ x : E, (zetaTwoPow k) ^ (c.val * (f x).val) *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val := by rfl

theorem univariateGenHadamard_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) :
    univariateGenHadamard f c u = ∑ x : E, (zetaTwoPow k) ^ (c.val * (f x).val) *
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val := by
  rw [univariateGenHadamard_def]; dsimp only; congr!

/-- Univariate `ℤ_{2^k}`-bentness on `E → ZMod (2 ^ k)`. -/
def IsUnivariateZ2kBent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) : Prop :=
  ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E,
    ‖univariateGenHadamard f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isUnivariateZ2kBent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent f = ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E,
      ‖univariateGenHadamard f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by rfl

@[simp, grind =]
theorem isUnivariateZ2kBent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E → ZMod (2 ^ k)} :
    IsUnivariateZ2kBent f ↔ ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E,
      ‖univariateGenHadamard f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := Iff.rfl

/-- Univariate generalized bentness (*gbent*) on `E → ZMod (2 ^ k)`. -/
def IsUnivariateGbent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) : Prop :=
  ∀ u : E, ‖univariateGenHadamard f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isUnivariateGbent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsUnivariateGbent f = ∀ u : E,
      ‖univariateGenHadamard f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by rfl

@[simp, grind =]
theorem isUnivariateGbent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E → ZMod (2 ^ k)} :
    IsUnivariateGbent f ↔ ∀ u : E,
      ‖univariateGenHadamard f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := Iff.rfl

/-- `IsUnivariateZ2kBent` agrees with `IsAbelianBent` on `E → ZMod (2 ^ k)`. -/
theorem isUnivariateZ2kBent_iff_isAbelianBent {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {k : ℕ} (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent f ↔ IsAbelianBent f := by
  rw [isUnivariateZ2kBent_iff]; simp_rw [univariateGenHadamard_eq_sum]
  exact (univariatePairingData E).isZ2kBent_iff_isAbelianBent f

/-- `IsUnivariateBent` agrees with `IsAbelianBent` on `E → ZMod 2`. -/
theorem isUnivariateBent_iff_isAbelianBent {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] (f : E → ZMod 2) :
    IsUnivariateBent f ↔ IsAbelianBent f := by
  rw [← isUnivariateZ2kBent_iff_isAbelianBent (k := 1) f, isUnivariateZ2kBent_iff,
    isUnivariateBent_iff]
  have hc1 : ∀ c : ZMod 2, c ≠ 0 ↔ c = 1 := by decide
  simp_rw [hc1, forall_eq, univariateGenHadamard_eq_sum, univariateWalsh_eq_sum]
  refine forall_congr' fun u ↦ ?_
  have hsum : (∑ x : E, zetaTwoPow 1 ^ ((1 : ZMod 2).val * (f x).val) *
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val) =
      ∑ x : E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (u * x)).val :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [ZMod.val_one, one_mul, zetaTwoPow_one, ← neg_one_pow_zmod2_add_complex]
  rw [hsum]

/-- Real-valued bivariate Boolean Walsh–Hadamard transform on `E × E`. -/
noncomputable def bivariateWalshReal {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) (u : E × E) : ℝ :=
  let _ := Fintype.ofFinite E
  ∑ x : E × E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val

theorem bivariateWalshReal_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) :
    bivariateWalshReal f = fun u ↦ let _ := Fintype.ofFinite E
      ∑ x : E × E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by
  rfl

theorem bivariateWalshReal_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) (u : E × E) :
    bivariateWalshReal f u =
      ∑ x : E × E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by
  rw [bivariateWalshReal_def]; dsimp only; congr!

/-- Complex-valued bivariate Boolean Walsh–Hadamard transform on `E × E`. -/
noncomputable def bivariateWalsh {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) (u : E × E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E × E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val

theorem bivariateWalsh_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) :
    bivariateWalsh f = fun u ↦ let _ := Fintype.ofFinite E
      ∑ x : E × E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by
  rfl

theorem bivariateWalsh_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) (u : E × E) :
    bivariateWalsh f u =
      ∑ x : E × E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by
  rw [bivariateWalsh_def]; dsimp only; congr!

@[simp, grind =]
theorem ofReal_bivariateWalshReal {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) (u : E × E) :
    (bivariateWalshReal f u : ℂ) = bivariateWalsh f u := by
  simp [bivariateWalshReal_def, bivariateWalsh_def]

/-- Bivariate Boolean bentness on `E × E → ZMod 2`. -/
def IsBivariateBent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) : Prop :=
  ∀ u : E × E, ‖bivariateWalsh f u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E

theorem isBivariateBent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E × E → ZMod 2) :
    IsBivariateBent f =
      ∀ u : E × E, ‖bivariateWalsh f u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by rfl

@[simp, grind =]
theorem isBivariateBent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {f : E × E → ZMod 2} :
    IsBivariateBent f ↔
      ∀ u : E × E, ‖bivariateWalsh f u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := Iff.rfl

/-- Bivariate generalized Walsh–Hadamard transform on `E × E` (Section 4, lines 1186–1187). -/
noncomputable def bivariateGenHadamard {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E × E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E × E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E × E, (zetaTwoPow k) ^ (c.val * (f x).val) *
    (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val

theorem bivariateGenHadamard_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E × E → ZMod (2 ^ k)) :
    bivariateGenHadamard f = fun c u ↦ let _ := Fintype.ofFinite E
      ∑ x : E × E, (zetaTwoPow k) ^ (c.val * (f x).val) *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by rfl

theorem bivariateGenHadamard_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E × E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E × E) :
    bivariateGenHadamard f c u = ∑ x : E × E, (zetaTwoPow k) ^ (c.val * (f x).val) *
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val := by
  rw [bivariateGenHadamard_def]; dsimp only; congr!

/-- Bivariate `ℤ_{2^k}`-bentness on `E × E → ZMod (2 ^ k)`. -/
def IsBivariateZ2kBent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E × E → ZMod (2 ^ k)) : Prop :=
  ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E × E,
    ‖bivariateGenHadamard f c u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E

theorem isBivariateZ2kBent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E × E → ZMod (2 ^ k)) :
    IsBivariateZ2kBent f = ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E × E,
      ‖bivariateGenHadamard f c u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by rfl

@[simp, grind =]
theorem isBivariateZ2kBent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E × E → ZMod (2 ^ k)} :
    IsBivariateZ2kBent f ↔ ∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : E × E,
      ‖bivariateGenHadamard f c u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := Iff.rfl

/-- Bivariate generalized bentness (*gbent*) on `E × E → ZMod (2 ^ k)`. -/
def IsBivariateGbent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E × E → ZMod (2 ^ k)) : Prop :=
  ∀ u : E × E, ‖bivariateGenHadamard f 1 u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E

theorem isBivariateGbent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E × E → ZMod (2 ^ k)) :
    IsBivariateGbent f = ∀ u : E × E,
      ‖bivariateGenHadamard f 1 u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by rfl

@[simp, grind =]
theorem isBivariateGbent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E × E → ZMod (2 ^ k)} :
    IsBivariateGbent f ↔ ∀ u : E × E,
      ‖bivariateGenHadamard f 1 u‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E := Iff.rfl

/-- `IsBivariateZ2kBent` agrees with `IsAbelianBent` on `E × E → ZMod (2 ^ k)`. -/
theorem isBivariateZ2kBent_iff_isAbelianBent {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {k : ℕ} (f : E × E → ZMod (2 ^ k)) :
    IsBivariateZ2kBent f ↔ IsAbelianBent f := by
  rw [isBivariateZ2kBent_iff, ← (bivariatePairingData E).isZ2kBent_iff_isAbelianBent f,
    two_rpow_even_half rfl]
  simp_rw [bivariateGenHadamard_eq_sum]; rfl

/-- `IsBivariateBent` agrees with `IsAbelianBent` on `E × E → ZMod 2`. -/
theorem isBivariateBent_iff_isAbelianBent {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] (f : E × E → ZMod 2) :
    IsBivariateBent f ↔ IsAbelianBent f := by
  rw [← isBivariateZ2kBent_iff_isAbelianBent (k := 1) f, isBivariateZ2kBent_iff,
    isBivariateBent_iff]
  have hc1 : ∀ c : ZMod 2, c ≠ 0 ↔ c = 1 := by decide
  simp_rw [hc1, forall_eq, bivariateGenHadamard_eq_sum, bivariateWalsh_eq_sum]
  refine forall_congr' fun u ↦ ?_
  have hsum : (∑ x : E × E, zetaTwoPow 1 ^ ((1 : ZMod 2).val * (f x).val) *
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val) =
      ∑ x : E × E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)).val :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [ZMod.val_one, one_mul, zetaTwoPow_one, ← neg_one_pow_zmod2_add_complex]
  rw [hsum]

/-! ### 3. Boolean Bent Duals and Proposition 3.1 -/

private def PairingData.walshReal {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    {d : ℕ} (P : PairingData α d) (g : α → ZMod 2) (u : α) : ℝ :=
  ∑ x : α, (-1 : ℝ) ^ (g x + P.B u x).val

private noncomputable def PairingData.walsh {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) (g : α → ZMod 2) (u : α) : ℂ :=
  ∑ x : α, (-1 : ℂ) ^ (g x + P.B u x).val

private lemma PairingData.ofReal_walshReal {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) (g : α → ZMod 2) (u : α) :
    (P.walshReal g u : ℂ) = P.walsh g u := by simp [PairingData.walshReal, PairingData.walsh]

private def PairingData.isBent {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] [Fintype α]
    {d : ℕ} (P : PairingData α d) (g : α → ZMod 2) : Prop :=
  ∀ u : α, ‖P.walsh g u‖ = (2 : ℝ) ^ ((d : ℝ) / 2)

private noncomputable def PairingData.dual {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) (g : α → ZMod 2) (u : α) : ZMod 2 :=
  if 0 ≤ P.walshReal g u then 0 else 1

private lemma PairingData.walsh_eq_dual {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) {g : α → ZMod 2} (hg : P.isBent g) (u : α) :
    P.walsh g u =
      (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (-1 : ℂ) ^ (P.dual g u).val := by
  have hnorm : |P.walshReal g u| = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    simpa [← P.ofReal_walshReal, Real.norm_eq_abs] using hg u
  rw [← P.ofReal_walshReal]; dsimp only [PairingData.dual]
  by_cases h0 : 0 ≤ P.walshReal g u
  · rw [abs_of_nonneg h0] at hnorm
    rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, ZMod.val_zero, pow_zero, mul_one, hnorm]
  · rw [abs_of_neg (not_le.mp h0)] at hnorm
    rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, ZMod.val_one, pow_one, mul_neg_one,
      show P.walshReal g u = -(2 : ℝ) ^ ((d : ℝ) / 2) by linarith]
    simp

private lemma PairingData.eq_dual_of_walsh_eq {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) {g h : α → ZMod 2}
    (hw : ∀ u : α, P.walsh g u =
      (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (-1 : ℂ) ^ (h u).val) :
    P.isBent g ∧ P.dual g = h := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have hbent : P.isBent g := fun u ↦ by
    rw [hw u, norm_mul, Complex.norm_of_nonneg hpos.le, norm_pow, norm_neg, norm_one, one_pow,
      mul_one]
  refine ⟨hbent, funext fun u ↦ ?_⟩
  have hpow := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
    ((P.walsh_eq_dual hbent u).symm.trans (hw u))
  rcases zmod2_cases (P.dual g u) with h1 | h1 <;> rcases zmod2_cases (h u) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2, ZMod.val_zero, ZMod.val_one] at hpow; norm_num at hpow
  · rw [h1, h2, ZMod.val_one, ZMod.val_zero] at hpow; norm_num at hpow
  · rw [h1, h2]

private lemma PairingData.walsh_dual_even {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d : ℕ} (P : PairingData α d) (hd : Even d) {g : α → ZMod 2} (hg : P.isBent g) :
    P.isBent (P.dual g) ∧ P.dual (P.dual g) = g := by
  classical
  rcases hd with ⟨m, hm⟩
  have hm2 : d = 2 * m := by omega
  apply P.eq_dual_of_walsh_eq; intro x
  rw [two_rpow_even_half hm2, Complex.ofReal_pow, Complex.ofReal_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0))
  have hL : (2 : ℂ) ^ m * P.walsh (P.dual g) x =
      ∑ u : α, P.walsh g u * (-1 : ℂ) ^ (P.B u x).val := by
    rw [PairingData.walsh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hw := P.walsh_eq_dual hg u
    rw [two_rpow_even_half hm2, Complex.ofReal_pow, Complex.ofReal_ofNat] at hw
    rw [neg_one_pow_zmod2_add_complex, ← mul_assoc, ← hw, P.B_symm x u]
  have hR : (∑ u : α, P.walsh g u * (-1 : ℂ) ^ (P.B u x).val) =
      ∑ y : α, (-1 : ℂ) ^ (g y).val * ∑ u : α, (-1 : ℂ) ^ (P.B u (y + x)).val := by
    simp_rw [PairingData.walsh, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [neg_one_pow_zmod2_add_complex, P.B_add_right, neg_one_pow_zmod2_add_complex, mul_assoc]
  rw [hL, hR]
  simp_rw [P.sum_neg_one_pow_eq]
  rw [Finset.sum_eq_single x]
  · rw [PairingData.add_self_eq_zero, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hm2, two_mul,
      pow_add]; ring
  · intro y _ hyx
    have hne : y + x ≠ 0 := fun h0 ↦ hyx (by
      calc y = (y + x) + x := by rw [add_assoc, PairingData.add_self_eq_zero, add_zero]
        _ = x := by rw [h0, zero_add])
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ x))

/-- The affine space `𝒜 = a_{k-1} + ⟨a_0, …, a_{k-2}⟩` of Boolean functions attached to
`a : Fin k → α → ZMod 2` (Proposition 3.1, line 414). -/
def bitAffineSpace {α : Type*} {k : ℕ} (a : Fin k → α → ZMod 2) : Set (α → ZMod 2) :=
  {g | ∃ (hk : 1 ≤ k) (c : Fin (k - 1) → ZMod 2),
    g = fun x ↦ a ⟨k - 1, by omega⟩ x + ∑ j : Fin (k - 1), c j * a ⟨j.val, by omega⟩ x}

theorem bitAffineSpace_def {α : Type*} {k : ℕ} (a : Fin k → α → ZMod 2) :
    bitAffineSpace a = {g | ∃ (hk : 1 ≤ k) (c : Fin (k - 1) → ZMod 2),
      g = fun x ↦ a ⟨k - 1, by omega⟩ x + ∑ j : Fin (k - 1), c j * a ⟨j.val, by omega⟩ x} := by
  rfl

@[simp, grind =]
theorem mem_bitAffineSpace_iff {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → α → ZMod 2} {g : α → ZMod 2} :
    g ∈ bitAffineSpace a ↔ ∃ c : Fin (k - 1) → ZMod 2,
      g = fun x ↦ a ⟨k - 1, by omega⟩ x + ∑ j : Fin (k - 1), c j * a ⟨j.val, by omega⟩ x :=
  ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨hk, c, hc⟩⟩

/-- Three-term affine closure of `bitAffineSpace`: if `g₀, g₁, g₂ ∈ 𝒜`, then `g₀ + g₁ + g₂ ∈ 𝒜`. -/
theorem add_three_mem_bitAffineSpace {α : Type*} {k : ℕ} {a : Fin k → α → ZMod 2}
    {g₀ g₁ g₂ : α → ZMod 2} (h₀ : g₀ ∈ bitAffineSpace a) (h₁ : g₁ ∈ bitAffineSpace a)
    (h₂ : g₂ ∈ bitAffineSpace a) : g₀ + g₁ + g₂ ∈ bitAffineSpace a := by
  rcases h₀ with ⟨hk, c₀, rfl⟩; rcases h₁ with ⟨_, c₁, rfl⟩; rcases h₂ with ⟨_, c₂, rfl⟩
  refine ⟨hk, c₀ + c₁ + c₂, funext fun x ↦ ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have htop : a ⟨k - 1, by omega⟩ x + a ⟨k - 1, by omega⟩ x = 0 := CharTwo.add_self_eq_zero _
  linear_combination htop

private lemma prod_zeta_pow_bits (ζ : ℂ) (k' : ℕ) (v : Fin k' → ZMod 2) :
    ζ ^ (∑ j : Fin k', 2 ^ j.val * (v j).val) =
      ∑ c : Fin k' → ZMod 2,
        (∏ j : Fin k', (if c j = 0 then (1 + ζ ^ (2 ^ j.val)) / 2
          else (1 - ζ ^ (2 ^ j.val)) / 2)) *
          (-1 : ℂ) ^ (∑ j : Fin k', c j * v j).val := by
  have hsingle : ∀ (z : ℂ) (t : ZMod 2),
      z ^ t.val = ∑ s : ZMod 2,
        (if s = 0 then (1 + z) / 2 else (1 - z) / 2) * (-1 : ℂ) ^ (s * t).val := fun z t ↦ by
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rcases zmod2_cases t with rfl | rfl <;>
      simp only [h10, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero,
        ZMod.val_one, pow_zero, pow_one] <;> ring
  have hpow : ζ ^ (∑ j : Fin k', 2 ^ j.val * (v j).val) =
      ∏ j : Fin k', (ζ ^ (2 ^ j.val)) ^ (v j).val := by
    induction k' with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, pow_add, pow_mul]
      simp only [Fin.val_castSucc]; rw [ih (fun j ↦ v j.castSucc)]
  rw [hpow, Finset.prod_congr rfl fun j _ ↦ hsingle _ _, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [Finset.prod_mul_distrib, neg_one_pow_zmod2_sum_complex]

private lemma PairingData.isGbent_iff_dual_add {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    [Fintype α] {d k : ℕ} (P : PairingData α d) (hd : Even d) (hk : 1 ≤ k)
    (a : Fin k → α → ZMod 2) :
    (∀ u : α, ‖P.genHadamard (genBoolBitsEquiv a) 1 u‖ = (2 : ℝ) ^ ((d : ℝ) / 2)) ↔
      (∀ g ∈ bitAffineSpace a, P.isBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          P.dual (g₀ + g₁ + g₂) = P.dual g₀ + P.dual g₁ + P.dual g₂ := by
  classical
  rcases hd with ⟨m, hm⟩
  have hm2 : d = 2 * m := by omega
  simp_rw [two_rpow_even_half hm2]
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let top : α → ZMod 2 := a (Fin.last k')
  let alo : Fin k' → α → ZMod 2 := fun j ↦ a j.castSucc
  let gOf : (Fin k' → ZMod 2) → α → ZMod 2 := fun c x ↦ top x + ∑ j : Fin k', c j * alo j x
  have hmem : ∀ g : α → ZMod 2, g ∈ bitAffineSpace a ↔ ∃ c : Fin k' → ZMod 2, g = gOf c :=
    fun g ↦ mem_bitAffineSpace_iff hk
  let D : ℕ := 2 ^ k'
  let ζ : ℂ := zetaTwoPow (k' + 1)
  let lo : α → Fin D := fun x ↦
    ⟨(zmodTwoPowFromBits (fun j : Fin k' ↦ alo j x)).val,
      (zmodTwoPowFromBits (fun j : Fin k' ↦ alo j x)).val_lt⟩
  have hval_split : ∀ x : α, (genBoolBitsEquiv a x).val = (lo x).val + D * (top x).val :=
    fun x ↦ by
      rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_castSucc]
      simp only [lo, val_zmodTwoPowFromBits, alo, top, D, Fin.val_castSucc, Fin.val_last]
  have hζ_term : ∀ x u : α,
      ζ ^ ((1 : ZMod (2 ^ (k' + 1))).val * (genBoolBitsEquiv a x).val) *
        (-1 : ℂ) ^ (P.B u x).val = (-1 : ℂ) ^ (top x + P.B u x).val * ζ ^ (lo x).val :=
    fun x u ↦ by
      have h1val : (1 : ZMod (2 ^ (k' + 1))).val = 1 :=
        ZMod.val_one_eq_one_mod (2 ^ (k' + 1)) ▸ Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by positivity : 0 < 2) hk; omega)
      have hhalf : ζ ^ D = -1 := by simpa [ζ, D] using zetaTwoPow_pow_half (k := k' + 1) hk
      rw [h1val, one_mul, hval_split x, pow_add, pow_mul, hhalf, neg_one_pow_zmod2_add_complex]
      ring
  refine ⟨fun hgb ↦ ?_, fun ⟨hbent, hadd⟩ u ↦ ?_⟩
  · have hfiber : ∀ u : α, ∃ (s₀ : ZMod 2) (i₀ : Fin D), ∀ c : Fin k' → ZMod 2,
        P.walsh (gOf c) u = (2 : ℂ) ^ m *
          (-1 : ℂ) ^ (s₀ + ∑ j : Fin k', c j * zmodTwoPowBit (i₀.val : ZMod D) j).val :=
      fun u ↦ by
        let S : Fin D → ℤ := fun i ↦
          ∑ x ∈ Finset.univ.filter (fun x ↦ lo x = i), (-1 : ℤ) ^ (top x + P.B u x).val
        have hH_eq : P.genHadamard (genBoolBitsEquiv a) 1 u =
            ∑ i : Fin D, (S i : ℂ) * ζ ^ i.val := by
          rw [PairingData.genHadamard, Finset.sum_congr rfl fun x _ ↦ hζ_term x u]
          rw [← Finset.sum_fiberwise_of_maps_to (g := lo) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [S, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        have hnorm : ‖∑ i : Fin D, (S i : ℂ) * ζ ^ i.val‖ = (2 : ℝ) ^ m := hH_eq ▸ hgb u
        obtain ⟨r, hr⟩ := exists_eq_two_pow_mul_stdAddChar_of_norm_eq (k := k' + 1) hk S hnorm
        let s₀ : ZMod 2 := zmodTwoPowBit r (Fin.last k')
        let rlo : ZMod D := zmodTwoPowFromBits (fun j : Fin k' ↦ zmodTwoPowBit r j.castSucc)
        let i₀ : Fin D := ⟨rlo.val, rlo.val_lt⟩
        have hr_val : r.val = i₀.val + D * s₀.val := by
          conv_lhs => rw [← zmodTwoPowFromBits_zmodTwoPowBit r, val_zmodTwoPowFromBits,
            Fin.sum_univ_castSucc]
          simp only [i₀, rlo, s₀, D, val_zmodTwoPowFromBits, Fin.val_castSucc, Fin.val_last]
        have hr_pow : (2 : ℂ) ^ m * ZMod.stdAddChar r =
            (((2 ^ m * (-1 : ℤ) ^ s₀.val : ℤ)) : ℂ) * ζ ^ i₀.val := by
          have hhalf : zetaTwoPow (k' + 1) ^ D = -1 := by
            simpa [D] using zetaTwoPow_pow_half (k := k' + 1) hk
          rw [← zetaTwoPow_pow_val_eq_stdAddChar, hr_val, pow_add, pow_mul, hhalf]
          push_cast; dsimp only [ζ]; ring
        let B : Fin D → ℤ := fun i ↦ if i = i₀ then 2 ^ m * (-1 : ℤ) ^ s₀.val else 0
        have hB_sum : ∑ i : Fin D, (B i : ℂ) * ζ ^ i.val =
            (((2 ^ m * (-1 : ℤ) ^ s₀.val : ℤ)) : ℂ) * ζ ^ i₀.val := by
          rw [Finset.sum_eq_single i₀]
          · simp [B]
          · intro i _ hi; simp [B, hi]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
        have hli :=
          Fintype.linearIndependent_iff.mp (linearIndependent_zetaTwoPow_pow (k := k' + 1) hk)
        have hr' : ∑ l : Fin D, (S l : ℂ) * ζ ^ l.val = (2 : ℂ) ^ m * ZMod.stdAddChar r := hr
        have hSB : ∀ i : Fin D, S i = B i := fun i ↦ by
          have h0 : ∑ l : Fin D, ((S l - B l : ℤ) : ℚ) • ζ ^ l.val = 0 := by
            rw [Finset.sum_congr rfl fun l _ ↦
                show (((S l - B l : ℤ) : ℚ) • ζ ^ l.val : ℂ) =
                    (S l : ℂ) * ζ ^ l.val - (B l : ℂ) * ζ ^ l.val
                  from by simp [Algebra.smul_def, sub_mul]]
            rw [Finset.sum_sub_distrib, hr', hr_pow, hB_sum, sub_self]
          have hi : S i - B i = 0 := Int.cast_eq_zero.mp (hli _ h0 i)
          omega
        refine ⟨s₀, i₀, fun c ↦ ?_⟩
        have hlo_bit : ∀ (x : α) (j : Fin k'),
            alo j x = zmodTwoPowBit ((lo x).val : ZMod D) j := fun x j ↦ by
          have hcast : ((lo x).val : ZMod D) = zmodTwoPowFromBits (fun l : Fin k' ↦ alo l x) :=
            ZMod.natCast_zmod_val (zmodTwoPowFromBits (fun l : Fin k' ↦ alo l x))
          rw [hcast, zmodTwoPowBit_zmodTwoPowFromBits]
        rw [PairingData.walsh, ← Finset.sum_fiberwise_of_maps_to (g := lo) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        have hfib_sum : ∀ i : Fin D,
            (∑ x ∈ Finset.univ.filter (fun x ↦ lo x = i), (-1 : ℂ) ^ (gOf c x + P.B u x).val) =
              (-1 : ℂ) ^ (∑ j : Fin k', c j * zmodTwoPowBit (i.val : ZMod D) j).val * (S i : ℂ) :=
          fun i ↦ by
            simp only [S, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxi : lo x = i := (Finset.mem_filter.mp hx).2
            have hlin : ∑ j : Fin k', c j * alo j x =
                ∑ j : Fin k', c j * zmodTwoPowBit (i.val : ZMod D) j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hlo_bit x j, hxi]
            rw [show gOf c x + P.B u x =
                (∑ j : Fin k', c j * zmodTwoPowBit (i.val : ZMod D) j) + (top x + P.B u x)
              by dsimp only [gOf]; rw [hlin]; ring, neg_one_pow_zmod2_add_complex]
        simp_rw [hfib_sum, hSB]
        rw [Finset.sum_eq_single i₀]
        · simp only [B, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
            Int.cast_one, neg_one_pow_zmod2_add_complex]; ring
        · intro i _ hi; simp [B, hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    choose s₀ i₀ hwalsh using hfiber
    have hdual_c : ∀ c : Fin k' → ZMod 2, P.isBent (gOf c) ∧ ∀ u : α, P.dual (gOf c) u =
        s₀ u + ∑ j : Fin k', c j * zmodTwoPowBit ((i₀ u).val : ZMod D) j := fun c ↦ by
      have heq := P.eq_dual_of_walsh_eq
        (h := fun u ↦ s₀ u + ∑ j : Fin k', c j * zmodTwoPowBit ((i₀ u).val : ZMod D) j)
        (fun u ↦ by
          rw [two_rpow_even_half hm2, Complex.ofReal_pow, Complex.ofReal_ofNat]
          exact hwalsh u c)
      exact ⟨heq.1, fun u ↦ congrFun heq.2 u⟩
    refine ⟨fun g hg ↦ ?_, fun g₀ hg₀ g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    · rcases (hmem g).mp hg with ⟨c, rfl⟩; exact (hdual_c c).1
    · rcases (hmem g₀).mp hg₀ with ⟨c₀, rfl⟩
      rcases (hmem g₁).mp hg₁ with ⟨c₁, rfl⟩
      rcases (hmem g₂).mp hg₂ with ⟨c₂, rfl⟩
      have hg3 : gOf c₀ + gOf c₁ + gOf c₂ = gOf (c₀ + c₁ + c₂) := funext fun x ↦ by
        simp only [Pi.add_apply, gOf, add_mul, Finset.sum_add_distrib]
        have ht : top x + top x = 0 := CharTwo.add_self_eq_zero _
        linear_combination ht
      ext u; rw [hg3, (hdual_c (c₀ + c₁ + c₂)).2 u]
      simp only [Pi.add_apply, (hdual_c c₀).2 u, (hdual_c c₁).2 u, (hdual_c c₂).2 u,
        add_mul, Finset.sum_add_distrib]
      have hs : s₀ u + s₀ u = 0 := CharTwo.add_self_eq_zero _
      linear_combination -hs
  · have hg_mem : ∀ c : Fin k' → ZMod 2, gOf c ∈ bitAffineSpace a := fun c ↦ (hmem _).mpr ⟨c, rfl⟩
    let ψ : (Fin k' → ZMod 2) → ZMod 2 := fun c ↦ P.dual (gOf c) u + P.dual (gOf 0) u
    have hψ_add : ∀ c₁ c₂ : Fin k' → ZMod 2, ψ (c₁ + c₂) = ψ c₁ + ψ c₂ := fun c₁ c₂ ↦ by
      have hg_eq : gOf c₁ + gOf c₂ + gOf 0 = gOf (c₁ + c₂) := funext fun x ↦ by
        simp only [Pi.add_apply, gOf, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          add_mul, Finset.sum_add_distrib]
        calc top x + ∑ x_1, c₁ x_1 * alo x_1 x + (top x + ∑ x_1, c₂ x_1 * alo x_1 x) + top x
            = (top x + top x) + top x + (∑ x_1, c₁ x_1 * alo x_1 x + ∑ x_1, c₂ x_1 * alo x_1 x) :=
                by abel
          _ = top x + (∑ x_1, c₁ x_1 * alo x_1 x + ∑ x_1, c₂ x_1 * alo x_1 x) := by
                rw [CharTwo.add_self_eq_zero, zero_add]
      have h3 := congrFun (hadd (gOf c₁) (hg_mem c₁) (gOf c₂) (hg_mem c₂) (gOf 0) (hg_mem 0)) u
      rw [hg_eq] at h3
      simp only [ψ, Pi.add_apply] at h3 ⊢
      rw [h3]
      calc P.dual (gOf c₁) u + P.dual (gOf c₂) u + P.dual (gOf 0) u + P.dual (gOf 0) u
          = P.dual (gOf c₁) u + P.dual (gOf c₂) u + (P.dual (gOf 0) u + P.dual (gOf 0) u) := by
              abel
        _ = (P.dual (gOf c₁) u + P.dual (gOf 0) u) + (P.dual (gOf c₂) u + P.dual (gOf 0) u) := by
              calc _ = P.dual (gOf c₁) u + P.dual (gOf c₂) u +
                      (P.dual (gOf 0) u + P.dual (gOf 0) u) := rfl
                _ = (P.dual (gOf c₁) u + P.dual (gOf 0) u) +
                      (P.dual (gOf c₂) u + P.dual (gOf 0) u) := by abel
    have hψ_zero : ψ 0 = 0 := CharTwo.add_self_eq_zero _
    let b : Fin k' → ZMod 2 := fun j ↦ ψ (Pi.single j 1)
    have hψ_lin : ∀ c : Fin k' → ZMod 2, ψ c = ∑ j : Fin k', c j * b j := fun c ↦ by
      conv_lhs => rw [pi_eq_sum_univ' c]
      have hrec : ∀ s : Finset (Fin k'),
          ψ (∑ j ∈ s, c j • Pi.single j 1) = ∑ j ∈ s, c j * b j := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [hψ_zero]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, hψ_add, ih, Finset.sum_insert hj]; congr 1
          rcases zmod2_cases (c j) with hcj | hcj <;> simp [hcj, hψ_zero, b]
      exact hrec Finset.univ
    have hdual_u : ∀ c : Fin k' → ZMod 2,
        P.dual (gOf c) u = P.dual (gOf 0) u + ∑ j : Fin k', c j * b j := fun c ↦ by
      calc P.dual (gOf c) u
          = P.dual (gOf 0) u + (P.dual (gOf 0) u + P.dual (gOf c) u) := by
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = P.dual (gOf 0) u + ψ c := by rw [add_comm (P.dual (gOf 0) u) (P.dual (gOf c) u)]
        _ = P.dual (gOf 0) u + ∑ j : Fin k', c j * b j := by rw [hψ_lin c]
    let K : (Fin k' → ZMod 2) → ℂ := fun c ↦
      ∏ j : Fin k', (if c j = 0 then (1 + ζ ^ (2 ^ j.val)) / 2 else (1 - ζ ^ (2 ^ j.val)) / 2)
    have hH_expand : P.genHadamard (genBoolBitsEquiv a) 1 u =
        (2 : ℂ) ^ m * (-1 : ℂ) ^ (P.dual (gOf 0) u).val *
          ζ ^ (∑ j : Fin k', 2 ^ j.val * (b j).val) := by
      rw [PairingData.genHadamard, Finset.sum_congr rfl fun x _ ↦ hζ_term x u]
      have hlo_pow : ∀ x : α, ζ ^ (lo x).val =
          ∑ c : Fin k' → ZMod 2, K c * (-1 : ℂ) ^ (∑ j : Fin k', c j * alo j x).val := fun x ↦ by
        rw [show (lo x).val = ∑ j : Fin k', 2 ^ j.val * (alo j x).val from val_zmodTwoPowFromBits _]
        exact prod_zeta_pow_bits ζ k' (fun j ↦ alo j x)
      simp_rw [hlo_pow, Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm_c : ∀ c : Fin k' → ZMod 2,
          (∑ x : α, (-1 : ℂ) ^ (top x + P.B u x).val *
            (K c * (-1 : ℂ) ^ (∑ j : Fin k', c j * alo j x).val)) = K c * P.walsh (gOf c) u :=
        fun c ↦ by
          rw [PairingData.walsh, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [show gOf c x + P.B u x = (top x + P.B u x) + ∑ j : Fin k', c j * alo j x by
            dsimp only [gOf]; ring, neg_one_pow_zmod2_add_complex (top x + P.B u x)]
          ring
      have hw_c : ∀ c : Fin k' → ZMod 2, P.walsh (gOf c) u =
          (2 : ℂ) ^ m * (-1 : ℂ) ^ (P.dual (gOf 0) u).val *
            (-1 : ℂ) ^ (∑ j : Fin k', c j * b j).val := fun c ↦ by
        have hw := P.walsh_eq_dual (hbent (gOf c) (hg_mem c)) u
        rw [two_rpow_even_half hm2, Complex.ofReal_pow, Complex.ofReal_ofNat, hdual_u c,
          neg_one_pow_zmod2_add_complex, ← mul_assoc] at hw
        exact hw
      simp_rw [hterm_c, hw_c]
      have hback := (prod_zeta_pow_bits ζ k' b).symm
      change (∑ c : Fin k' → ZMod 2, K c * (-1 : ℂ) ^ (∑ j : Fin k', c j * b j).val) = _ at hback
      calc
        (∑ c : Fin k' → ZMod 2, K c * ((2 : ℂ) ^ m * (-1 : ℂ) ^ (P.dual (gOf 0) u).val *
            (-1 : ℂ) ^ (∑ j : Fin k', c j * b j).val))
          = (2 : ℂ) ^ m * (-1 : ℂ) ^ (P.dual (gOf 0) u).val *
              ∑ c : Fin k' → ZMod 2, K c * (-1 : ℂ) ^ (∑ j : Fin k', c j * b j).val := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (2 : ℂ) ^ m * (-1 : ℂ) ^ (P.dual (gOf 0) u).val *
              ζ ^ (∑ j : Fin k', 2 ^ j.val * (b j).val) := by rw [hback]
    have hnorm_ζ : ‖ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one
        (isPrimitiveRoot_zetaTwoPow (k' + 1)).pow_eq_one (by positivity)
    rw [hH_expand, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
      one_pow, mul_one, norm_pow, hnorm_ζ, one_pow, mul_one]

/-- Boolean bent dual `g^*` of `g : (Fin n → ZMod 2) → ZMod 2` (Section 3, line 415). -/
noncomputable def mvBentDual {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) (u : Fin n → ZMod 2) :
    ZMod 2 :=
  if 0 ≤ multivariateWalshReal g u then 0 else 1

theorem mvBentDual_def {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) :
    mvBentDual g = fun u ↦ if 0 ≤ multivariateWalshReal g u then 0 else 1 := by rfl

@[simp, grind =]
theorem mvBentDual_apply {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) (u : Fin n → ZMod 2) :
    mvBentDual g u = if 0 ≤ multivariateWalshReal g u then 0 else 1 := by rfl

/-- Exact Walsh sign identity `𝒲_g(u) = 2^{n/2} (-1)^{g^*(u)}` for multivariate bent `g`. -/
theorem IsMultivariateBent.multivariateWalsh_eq_dual {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsMultivariateBent g) (u : Fin n → ZMod 2) :
    multivariateWalsh g u =
      (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (-1 : ℂ) ^ (mvBentDual g u).val :=
  (mvPairingData n).walsh_eq_dual hg u

/-- Uniqueness of the multivariate bent dual `mvBentDual`. -/
theorem eq_mvBentDual_of_multivariateWalsh_eq {n : ℕ} {g h : (Fin n → ZMod 2) → ZMod 2}
    (hw : ∀ u : Fin n → ZMod 2,
      multivariateWalsh g u =
        (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (-1 : ℂ) ^ (h u).val) :
    IsMultivariateBent g ∧ mvBentDual g = h :=
  (mvPairingData n).eq_dual_of_walsh_eq hw

/-- The dual `g^*` of a multivariate bent function `g` is bent. -/
theorem IsMultivariateBent.bentDual {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsMultivariateBent g) : IsMultivariateBent (mvBentDual g) :=
  ((mvPairingData n).walsh_dual_even hg.even hg).1

/-- Duality involution `(g^*)^* = g` for multivariate bent functions. -/
theorem IsMultivariateBent.mvBentDual_involutive {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsMultivariateBent g) : mvBentDual (mvBentDual g) = g :=
  ((mvPairingData n).walsh_dual_even hg.even hg).2

/-- Univariate Boolean bent dual `g^*` on a finite field `E` of characteristic `2`. -/
noncomputable def univariateBentDual {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E → ZMod 2) (u : E) : ZMod 2 :=
  if 0 ≤ univariateWalshReal g u then 0 else 1

theorem univariateBentDual_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E → ZMod 2) :
    univariateBentDual g = fun u ↦ if 0 ≤ univariateWalshReal g u then 0 else 1 := by rfl

@[simp, grind =]
theorem univariateBentDual_apply {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E → ZMod 2) (u : E) :
    univariateBentDual g u = if 0 ≤ univariateWalshReal g u then 0 else 1 := by rfl

private lemma univariatePairing_walsh_eq {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (g : E → ZMod 2) :
    (univariatePairingData E).walsh g = univariateWalsh g ∧
      (univariatePairingData E).dual g = univariateBentDual g :=
  ⟨funext fun u ↦ by rw [PairingData.walsh, univariateWalsh_eq_sum]; rfl,
    funext fun u ↦ by
      rw [univariateBentDual_apply, PairingData.dual, PairingData.walshReal,
        univariateWalshReal_eq_sum]; rfl⟩

/-- Exact Walsh sign identity `𝒲_g(u) = 2^{[E : 𝔽₂]/2} (-1)^{g^*(u)}` for univariate bent `g`. -/
theorem IsUnivariateBent.univariateWalsh_eq_dual {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {g : E → ZMod 2} (hg : IsUnivariateBent g) (u : E) :
    univariateWalsh g u =
      (((2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) : ℝ) : ℂ) *
        (-1 : ℂ) ^ (univariateBentDual g u).val := by
  let _ := Fintype.ofFinite E
  obtain ⟨hw, hd⟩ := univariatePairing_walsh_eq g
  have hg' : (univariatePairingData E).isBent g := by simpa [PairingData.isBent, hw] using hg
  simpa [hw, hd] using (univariatePairingData E).walsh_eq_dual hg' u

/-- Uniqueness of `univariateBentDual`. -/
theorem eq_univariateBentDual_of_univariateWalsh_eq {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {g h : E → ZMod 2}
    (hw : ∀ u : E, univariateWalsh g u =
      (((2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) : ℝ) : ℂ) * (-1 : ℂ) ^ (h u).val) :
    IsUnivariateBent g ∧ univariateBentDual g = h := by
  let _ := Fintype.ofFinite E
  obtain ⟨hw_eq, hd_eq⟩ := univariatePairing_walsh_eq g
  obtain ⟨hb, hd⟩ := (univariatePairingData E).eq_dual_of_walsh_eq (h := h)
    (fun u ↦ by rw [congrFun hw_eq u]; exact hw u)
  exact ⟨by simpa [PairingData.isBent, hw_eq] using hb, hd_eq.symm.trans hd⟩

/-- The dual `g^*` of a univariate bent function `g` is bent, and `(g^*)^* = g`. -/
theorem IsUnivariateBent.bentDual {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {g : E → ZMod 2} (hg : IsUnivariateBent g) :
    IsUnivariateBent (univariateBentDual g) ∧
      univariateBentDual (univariateBentDual g) = g := by
  let _ := Fintype.ofFinite E
  obtain ⟨hw, hd⟩ := univariatePairing_walsh_eq g
  obtain ⟨hw2, hd2⟩ := univariatePairing_walsh_eq (univariateBentDual g)
  have hg' : (univariatePairingData E).isBent g := by simpa [PairingData.isBent, hw] using hg
  obtain ⟨hb_d, hinv⟩ := (univariatePairingData E).walsh_dual_even hg.even hg'
  rw [hd] at hb_d hinv
  exact ⟨by simpa [PairingData.isBent, hw2] using hb_d, hd2.symm.trans hinv⟩

/-- Adding a linear trace term `x ↦ Tr(α * x)` preserves `IsUnivariateBent`. -/
theorem isUnivariateBent_add_trace_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (h : E → ZMod 2) (α : E) :
    IsUnivariateBent (fun x ↦ h x + Algebra.trace (ZMod 2) E (α * x)) ↔ IsUnivariateBent h := by
  let _ := Fintype.ofFinite E
  have hshift : ∀ u : E,
      univariateWalsh (fun x ↦ h x + Algebra.trace (ZMod 2) E (α * x)) u =
        univariateWalsh h (u + α) := fun u ↦ by
    rw [univariateWalsh_eq_sum, univariateWalsh_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [add_mul, map_add, add_assoc, add_comm (Algebra.trace (ZMod 2) E (α * x))]
  simp only [isUnivariateBent_iff, hshift]
  exact ⟨fun hf u ↦ by
    have hu := hf (u + α); rwa [add_assoc, PairingData.add_self_eq_zero, add_zero] at hu,
    fun hf u ↦ hf (u + α)⟩

/-- Trace-shift identity `(h(x) + Tr(α x))^* (u) = h^*(u + α)` (Section 3.2, line 960). -/
theorem univariateBentDual_add_trace {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (h : E → ZMod 2) (α u : E) :
    univariateBentDual (fun x ↦ h x + Algebra.trace (ZMod 2) E (α * x)) u =
      univariateBentDual h (u + α) := by
  let _ := Fintype.ofFinite E
  have hshift : univariateWalshReal (fun x ↦ h x + Algebra.trace (ZMod 2) E (α * x)) u =
      univariateWalshReal h (u + α) := by
    rw [univariateWalshReal_eq_sum, univariateWalshReal_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [add_mul, map_add, add_assoc, add_comm (Algebra.trace (ZMod 2) E (α * x))]
  simp [hshift]

/-- Bivariate Boolean bent dual `g^*` on `E × E`. -/
noncomputable def bivariateBentDual {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E × E → ZMod 2) (u : E × E) : ZMod 2 :=
  if 0 ≤ bivariateWalshReal g u then 0 else 1

theorem bivariateBentDual_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E × E → ZMod 2) :
    bivariateBentDual g = fun u ↦ if 0 ≤ bivariateWalshReal g u then 0 else 1 := by rfl

@[simp, grind =]
theorem bivariateBentDual_apply {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (g : E × E → ZMod 2) (u : E × E) :
    bivariateBentDual g u = if 0 ≤ bivariateWalshReal g u then 0 else 1 := by rfl

private lemma bivariatePairing_walsh_eq {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (g : E × E → ZMod 2) :
    (bivariatePairingData E).walsh g = bivariateWalsh g ∧
      (bivariatePairingData E).dual g = bivariateBentDual g ∧
      ((bivariatePairingData E).isBent g ↔ IsBivariateBent g) :=
  ⟨funext fun u ↦ by rw [PairingData.walsh, bivariateWalsh_eq_sum]; rfl,
    funext fun u ↦ by
      rw [bivariateBentDual_apply, PairingData.dual, PairingData.walshReal,
        bivariateWalshReal_eq_sum]; rfl,
    by rw [PairingData.isBent, isBivariateBent_iff, two_rpow_even_half rfl]
       exact forall_congr' fun u ↦ by rw [PairingData.walsh, bivariateWalsh_eq_sum]; rfl⟩

/-- Exact Walsh sign identity `𝒲_g(u) = 2^{[E : 𝔽₂]} (-1)^{g^*(u)}` for bivariate bent `g`. -/
theorem IsBivariateBent.bivariateWalsh_eq_dual {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {g : E × E → ZMod 2} (hg : IsBivariateBent g) (u : E × E) :
    bivariateWalsh g u =
      (2 : ℂ) ^ Module.finrank (ZMod 2) E * (-1 : ℂ) ^ (bivariateBentDual g u).val := by
  let _ := Fintype.ofFinite E
  obtain ⟨hw, hd, hb⟩ := bivariatePairing_walsh_eq g
  have h := (bivariatePairingData E).walsh_eq_dual (hb.mpr hg) u
  rwa [congrFun hw u, congrFun hd u, two_rpow_even_half rfl, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at h

/-- Uniqueness of `bivariateBentDual`. -/
theorem eq_bivariateBentDual_of_bivariateWalsh_eq {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {g h : E × E → ZMod 2}
    (hw : ∀ u : E × E,
      bivariateWalsh g u = (2 : ℂ) ^ Module.finrank (ZMod 2) E * (-1 : ℂ) ^ (h u).val) :
    IsBivariateBent g ∧ bivariateBentDual g = h := by
  let _ := Fintype.ofFinite E
  obtain ⟨hw_eq, hd_eq, hb_eq⟩ := bivariatePairing_walsh_eq g
  obtain ⟨hb, hd⟩ := (bivariatePairingData E).eq_dual_of_walsh_eq (h := h) (fun u ↦ by
    rw [congrFun hw_eq u, two_rpow_even_half rfl, Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact hw u)
  exact ⟨hb_eq.mp hb, hd_eq.symm.trans hd⟩

/-- The dual `g^*` of a bivariate bent function `g` is bent, and `(g^*)^* = g`. -/
theorem IsBivariateBent.bentDual {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {g : E × E → ZMod 2} (hg : IsBivariateBent g) :
    IsBivariateBent (bivariateBentDual g) ∧
      bivariateBentDual (bivariateBentDual g) = g := by
  let _ := Fintype.ofFinite E
  obtain ⟨_, hd, hb⟩ := bivariatePairing_walsh_eq g
  obtain ⟨_, hd2, hb2⟩ := bivariatePairing_walsh_eq (bivariateBentDual g)
  obtain ⟨hb_d, hinv⟩ := (bivariatePairingData E).walsh_dual_even (even_two_mul _) (hb.mpr hg)
  rw [hd] at hb_d hinv
  exact ⟨hb2.mp hb_d, hd2.symm.trans hinv⟩

private lemma maioranaMcFarland_bivariateWalsh {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] (π : Equiv.Perm E) (h : E → ZMod 2) (u : E × E) :
    bivariateWalsh (fun q : E × E ↦ Algebra.trace (ZMod 2) E (q.1 * π q.2) + h q.2) u =
      (2 : ℂ) ^ Module.finrank (ZMod 2) E *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.2 * π.symm u.1) + h (π.symm u.1)).val := by
  classical
  let _ := Fintype.ofFinite E
  rw [bivariateWalsh_eq_sum, Fintype.sum_prod_type_right]
  have hinner : ∀ y : E,
      (∑ x : E, (-1 : ℂ) ^ ((Algebra.trace (ZMod 2) E (x * π y) + h y) +
          Algebra.trace (ZMod 2) E (u.1 * x + u.2 * y)).val) =
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u.2 * y) + h y).val *
          ∑ x : E, (-1 : ℂ) ^ ((univariatePairingData E).B x (π y + u.1)).val := fun y ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show (Algebra.trace (ZMod 2) E (x * π y) + h y) +
        Algebra.trace (ZMod 2) E (u.1 * x + u.2 * y) =
        (Algebra.trace (ZMod 2) E (u.2 * y) + h y) + (univariatePairingData E).B x (π y + u.1)
      by simp only [univariatePairingData_B, map_add, mul_add, mul_comm u.1 x]; ring,
      neg_one_pow_zmod2_add_complex]
  simp_rw [hinner, (univariatePairingData E).sum_neg_one_pow_eq]
  rw [Finset.sum_eq_single (π.symm u.1)]
  · rw [π.apply_symm_apply, PairingData.add_self_eq_zero,
      ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim, mul_comm]
  · intro y _ hy
    have hne : π y + u.1 ≠ 0 := fun h0 ↦ hy (π.injective <| by
      calc π y = (π y + u.1) + u.1 := by rw [add_assoc, PairingData.add_self_eq_zero, add_zero]
        _ = π (π.symm u.1) := by rw [h0, zero_add, π.apply_symm_apply])
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Every Maiorana–McFarland function `(x, y) ↦ Tr(x * π y) + h y` on `E × E` with `π : Perm E` is
bivariate bent (Section 4, lines 1052, 1218). -/
theorem isBivariateBent_maioranaMcFarland {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (π : Equiv.Perm E) (h : E → ZMod 2) :
    IsBivariateBent (fun q : E × E ↦ Algebra.trace (ZMod 2) E (q.1 * π q.2) + h q.2) :=
  (eq_bivariateBentDual_of_bivariateWalsh_eq (maioranaMcFarland_bivariateWalsh π h)).1

/-- Dual of a Maiorana–McFarland bent function (`\label{eq: dualsofalpha}`, lines 1218, 1249):
for `f(x, y) = Tr(x * π y) + h y`, `f^*(u, v) = Tr(v * π⁻¹ u) + h(π⁻¹ u)`. -/
theorem bivariateBentDual_maioranaMcFarland {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (π : Equiv.Perm E) (h : E → ZMod 2) (p : E × E) :
    bivariateBentDual (fun q : E × E ↦ Algebra.trace (ZMod 2) E (q.1 * π q.2) + h q.2) p =
      Algebra.trace (ZMod 2) E (p.2 * π.symm p.1) + h (π.symm p.1) :=
  congrFun (eq_bivariateBentDual_of_bivariateWalsh_eq (maioranaMcFarland_bivariateWalsh π h)).2 p

/-- **Proposition 3.1 (Multivariate, line 415)**: for `1 ≤ k` and even `n`,
`f = ∑_{j=0}^{k-1} 2^j a_j` is gbent if and only if `𝒜 = a_{k-1} + ⟨a_0, …, a_{k-2}⟩` consists of
bent functions and `(g₀ + g₁ + g₂)^* = g₀^* + g₁^* + g₂^*` for all `g₀, g₁, g₂ ∈ 𝒜`. -/
theorem isMvGbent_iff_dual_add {n k : ℕ} (hn : Even n) (hk : 1 ≤ k)
    (a : Fin k → (Fin n → ZMod 2) → ZMod 2) :
    IsMvGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsMultivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          mvBentDual (g₀ + g₁ + g₂) = mvBentDual g₀ + mvBentDual g₁ + mvBentDual g₂ :=
  (mvPairingData n).isGbent_iff_dual_add hn hk a

private lemma dual_add_iff_dual_add_eq {α : Type*} {k : ℕ} (a : Fin k → α → ZMod 2)
    (dual : (α → ZMod 2) → α → ZMod 2) :
    (∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
      dual (g₀ + g₁ + g₂) = dual g₀ + dual g₁ + dual g₂) ↔
      (∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
        ∀ g₃ ∈ bitAffineSpace a, g₀ + g₁ + g₂ = g₃ →
          dual g₀ + dual g₁ + dual g₂ = dual g₃) :=
  ⟨fun h g₀ hg₀ g₁ hg₁ g₂ hg₂ _ _ heq ↦ heq ▸ (h g₀ hg₀ g₁ hg₁ g₂ hg₂).symm,
    fun h g₀ hg₀ g₁ hg₁ g₂ hg₂ ↦
      (h g₀ hg₀ g₁ hg₁ g₂ hg₂ (g₀ + g₁ + g₂)
        (add_three_mem_bitAffineSpace hg₀ hg₁ hg₂) rfl).symm⟩

/-- Four-term equivalent form of Proposition 3.1 (`\label{cor:dualiff}`, line 416) on
`Fin n → ZMod 2`: `g₀ + g₁ + g₂ = g₃ → g₀^* + g₁^* + g₂^* = g₃^*`. -/
theorem isMvGbent_iff_dual_add_eq {n k : ℕ} (hn : Even n) (hk : 1 ≤ k)
    (a : Fin k → (Fin n → ZMod 2) → ZMod 2) :
    IsMvGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsMultivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          ∀ g₃ ∈ bitAffineSpace a, g₀ + g₁ + g₂ = g₃ →
            mvBentDual g₀ + mvBentDual g₁ + mvBentDual g₂ = mvBentDual g₃ := by
  rw [isMvGbent_iff_dual_add hn hk a]
  exact and_congr_right fun _ ↦ dual_add_iff_dual_add_eq a mvBentDual

/-- **Proposition 3.1 (Univariate)**: for `1 ≤ k` and even `[E : 𝔽₂]`,
`f = ∑_{j=0}^{k-1} 2^j a_j` is univariate gbent if and only if `𝒜 = a_{k-1} + ⟨a_0, …, a_{k-2}⟩`
consists of univariate bent functions satisfying `(g₀ + g₁ + g₂)^* = g₀^* + g₁^* + g₂^*`. -/
theorem isUnivariateGbent_iff_dual_add {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (hn : Even (Module.finrank (ZMod 2) E)) (hk : 1 ≤ k) (a : Fin k → E → ZMod 2) :
    IsUnivariateGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsUnivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          univariateBentDual (g₀ + g₁ + g₂) =
            univariateBentDual g₀ + univariateBentDual g₁ + univariateBentDual g₂ := by
  let _ := Fintype.ofFinite E
  have hgb : IsUnivariateGbent (genBoolBitsEquiv a) ↔
      ∀ u : E, ‖(univariatePairingData E).genHadamard (genBoolBitsEquiv a) 1 u‖ =
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by
    rw [isUnivariateGbent_iff]
    exact forall_congr' fun u ↦ by rw [univariateGenHadamard_eq_sum, PairingData.genHadamard]; rfl
  have hbent : ∀ g : E → ZMod 2, (univariatePairingData E).isBent g ↔ IsUnivariateBent g :=
    fun g ↦ by rw [PairingData.isBent, (univariatePairing_walsh_eq g).1, isUnivariateBent_iff]
  have hdual : ∀ g : E → ZMod 2, (univariatePairingData E).dual g = univariateBentDual g :=
    fun g ↦ (univariatePairing_walsh_eq g).2
  rw [hgb, (univariatePairingData E).isGbent_iff_dual_add hn hk a]
  simp_rw [hbent, hdual]

/-- Four-term equivalent form of univariate Proposition 3.1. -/
theorem isUnivariateGbent_iff_dual_add_eq {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (hn : Even (Module.finrank (ZMod 2) E)) (hk : 1 ≤ k) (a : Fin k → E → ZMod 2) :
    IsUnivariateGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsUnivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          ∀ g₃ ∈ bitAffineSpace a, g₀ + g₁ + g₂ = g₃ →
            univariateBentDual g₀ + univariateBentDual g₁ + univariateBentDual g₂ =
              univariateBentDual g₃ := by
  rw [isUnivariateGbent_iff_dual_add hn hk a]
  exact and_congr_right fun _ ↦ dual_add_iff_dual_add_eq a univariateBentDual

/-- **Proposition 3.1 (Bivariate)**: for `1 ≤ k`, `f = ∑_{j=0}^{k-1} 2^j a_j`
on `E × E` is bivariate gbent if and only if `𝒜 = a_{k-1} + ⟨a_0, …, a_{k-2}⟩` consists of
bivariate bent functions satisfying `(g₀ + g₁ + g₂)^* = g₀^* + g₁^* + g₂^*`. -/
theorem isBivariateGbent_iff_dual_add {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (hk : 1 ≤ k) (a : Fin k → E × E → ZMod 2) :
    IsBivariateGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsBivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          bivariateBentDual (g₀ + g₁ + g₂) =
            bivariateBentDual g₀ + bivariateBentDual g₁ + bivariateBentDual g₂ := by
  let _ := Fintype.ofFinite E
  have hgb : IsBivariateGbent (genBoolBitsEquiv a) ↔
      ∀ u : E × E, ‖(bivariatePairingData E).genHadamard (genBoolBitsEquiv a) 1 u‖ =
        (2 : ℝ) ^ (((2 * Module.finrank (ZMod 2) E : ℕ) : ℝ) / 2) := by
    rw [isBivariateGbent_iff, two_rpow_even_half rfl]
    exact forall_congr' fun u ↦ by rw [bivariateGenHadamard_eq_sum, PairingData.genHadamard]; rfl
  have hbent : ∀ g : E × E → ZMod 2, (bivariatePairingData E).isBent g ↔ IsBivariateBent g :=
    fun g ↦ (bivariatePairing_walsh_eq g).2.2
  have hdual : ∀ g : E × E → ZMod 2, (bivariatePairingData E).dual g = bivariateBentDual g :=
    fun g ↦ (bivariatePairing_walsh_eq g).2.1
  rw [hgb, (bivariatePairingData E).isGbent_iff_dual_add (even_two_mul _) hk a]
  simp_rw [hbent, hdual]

/-- Four-term equivalent form of bivariate Proposition 3.1 (`\label{cor:dualiff}`, lines 1050,
1213–1215). -/
theorem isBivariateGbent_iff_dual_add_eq {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (hk : 1 ≤ k) (a : Fin k → E × E → ZMod 2) :
    IsBivariateGbent (genBoolBitsEquiv a) ↔
      (∀ g ∈ bitAffineSpace a, IsBivariateBent g) ∧
        ∀ g₀ ∈ bitAffineSpace a, ∀ g₁ ∈ bitAffineSpace a, ∀ g₂ ∈ bitAffineSpace a,
          ∀ g₃ ∈ bitAffineSpace a, g₀ + g₁ + g₂ = g₃ →
            bivariateBentDual g₀ + bivariateBentDual g₁ + bivariateBentDual g₂ =
              bivariateBentDual g₃ := by
  rw [isBivariateGbent_iff_dual_add hk a]
  exact and_congr_right fun _ ↦ dual_add_iff_dual_add_eq a bivariateBentDual

end Papers.arxiv_2402_05677

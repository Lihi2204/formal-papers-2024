module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07753.DuadicExistence

import PaperLib.InformationTheory.Coding.CyclicEvaluation
import PaperLib.InformationTheory.Coding.CyclicIdempotent
import Mathlib.Data.List.Sort
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Extended Splitting and Degenerate Quantum CSS Duadic Codes

This module formalizes Section 4 (`\label{S:Extended splitting}`) of Dastbasteh et al., *Quantum
CSS Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`), covering:

1. **Extended splitting (`extendedSplittingX`, `extendedSplittingSide`, `extendedTwoSplitting`,
   Definition 3 `\label{D:extended Splitting}`) and CRT multiplier gluing**: given positive odd
   $n_1, n_2$, a $2$-splitting $T = (T_0, T_1, T_2)$ of $\mathbb{Z}/n_1\mathbb{Z}$, and a
   $2$-splitting $U = (\{0\}, U_1, U_2)$ of $\mathbb{Z}/n_2\mathbb{Z}$, the extended tuple
   $S = (S_0, S_1, S_2)$ is a $2$-splitting of $\mathbb{Z}/(n_1 n_2)\mathbb{Z}$ with
   $|S_0| = |T_0|$, and coprime multipliers glue via the Chinese remainder theorem when
   $\gcd(n_1, n_2) = 1$.
2. **Even-like distance preservation and upper bound (Theorem 4.1, `\label{T:Even distance}`)**:
   embedding $c(x) \mapsto c(x^{n_1})$ maps $C_U$ weight-preservingly into $C_S$, giving
   $0 < d(C_S) \le d(C_U) < n_2$.
3. **Degenerate quantum CSS duadic codes (Corollary 1, `\label{C:deg duadic}`)**: when
   $|T_0| n_2 \le n_1$, the extended splitting produces a degenerate $[\![n_1 n_2, |T_0|, d]\!]_2$
   quantum CSS duadic code with $d > n_2$.
4. **Minimum odd-like distance bounds and exact formula (Theorem 4.2, `\label{T:duadic distance}`
   and Corollary 2)**: $d_o(C_1) d(C_2) \le d_o(C) \le d_o(C_1) d_o(C_2)$, with equality
   $d_o(C) = d_o(C_1) d_o(C_2)$ whenever $d(C_2) = d_o(C_2)$ (in particular for QR codes).
5. **Infinite families and concrete examples**: the $[\![7^m, 1, 3^m]\!]_2$ family (degenerate
   with even-like distance $4$ for $m \ge 2$) and the $[\![7^i \cdot 15, 7, 3^{i+1}]\!]_2$
   family ($i \ge 1$, degenerate with even-like distance $4$).

All results are proved under standard Lean axioms.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2407_07753

/-! ### 1. Extended splitting (Definition 3) and CRT multiplier gluing -/

/-- Fixed set `S₀ = {i * n₂ : i ∈ T₀}` of an extended splitting modulo `n₁ * n₂`
(Definition 3, `\label{D:extended Splitting}`). -/
def extendedSplittingX (n₁ n₂ : ℕ) (T₀ : Finset (ZMod n₁)) :
    Finset (ZMod (n₁ * n₂)) :=
  T₀.image fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))

/-- Definitional unfolding of `extendedSplittingX`. -/
theorem extendedSplittingX_def (n₁ n₂ : ℕ) (T₀ : Finset (ZMod n₁)) :
    extendedSplittingX n₁ n₂ T₀ = T₀.image fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂)) := (rfl)

/-- Membership characterization for `extendedSplittingX`. -/
@[simp]
theorem mem_extendedSplittingX_iff (n₁ n₂ : ℕ)
    (T₀ : Finset (ZMod n₁)) (x : ZMod (n₁ * n₂)) :
    x ∈ extendedSplittingX n₁ n₂ T₀ ↔
      ∃ i ∈ T₀, ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂)) = x := Finset.mem_image

/-- Swapped component `Sₖ = {i * n₂ : i ∈ Tₖ} ∪ {i + j * n₂ : i ∈ Uₖ, 0 ≤ j < n₁}` of an
extended splitting modulo `n₁ * n₂` (Definition 3, `\label{E:S def}`). -/
def extendedSplittingSide (n₁ n₂ : ℕ)
    (Tk : Finset (ZMod n₁)) (Uk : Finset (ZMod n₂)) :
    Finset (ZMod (n₁ * n₂)) :=
  (Tk.image fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))) ∪
    (Uk ×ˢ Finset.range n₁).image fun ij ↦ ((ij.1.val + ij.2 * n₂ : ℕ) : ZMod (n₁ * n₂))

/-- Definitional unfolding of `extendedSplittingSide`. -/
theorem extendedSplittingSide_def (n₁ n₂ : ℕ)
    (Tk : Finset (ZMod n₁)) (Uk : Finset (ZMod n₂)) :
    extendedSplittingSide n₁ n₂ Tk Uk = (Tk.image fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))) ∪
        (Uk ×ˢ Finset.range n₁).image fun ij ↦
          ((ij.1.val + ij.2 * n₂ : ℕ) : ZMod (n₁ * n₂)) := (rfl)

/-- Membership characterization for `extendedSplittingSide`. -/
@[simp]
theorem mem_extendedSplittingSide_iff (n₁ n₂ : ℕ)
    (Tk : Finset (ZMod n₁)) (Uk : Finset (ZMod n₂)) (x : ZMod (n₁ * n₂)) :
    x ∈ extendedSplittingSide n₁ n₂ Tk Uk ↔
      (∃ i ∈ Tk, ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂)) = x) ∨
        (∃ i ∈ Uk, ∃ j ∈ Finset.range n₁, ((i.val + j * n₂ : ℕ) : ZMod (n₁ * n₂)) = x) := by
  simp only [extendedSplittingSide_def, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  exact ⟨by rintro (h | ⟨i, j, ⟨hi, hj⟩, rfl⟩); exacts [Or.inl h, Or.inr ⟨i, hi, j, hj, rfl⟩],
    by rintro (h | ⟨i, hi, j, hj, rfl⟩); exacts [Or.inl h, Or.inr ⟨i, j, ⟨hi, hj⟩, rfl⟩]⟩

private lemma val_natCast_mul_n₂ (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (i : ZMod n₁) :
    (((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))).val = i.val * n₂ := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right i.val_lt (NeZero.pos n₂))]

private lemma add_mul_n₂_lt_mul (n₁ n₂ : ℕ) [NeZero n₂]
    (i : ZMod n₂) {j : ℕ} (hj : j < n₁) : i.val + j * n₂ < n₁ * n₂ := by
  have : (j + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hj
  have : i.val < n₂ := i.val_lt; linarith

private lemma val_natCast_add_mul_n₂ (n₁ n₂ : ℕ) [NeZero n₂]
    (i : ZMod n₂) {j : ℕ} (hj : j < n₁) :
    (((i.val + j * n₂ : ℕ) : ZMod (n₁ * n₂))).val = i.val + j * n₂ := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (add_mul_n₂_lt_mul n₁ n₂ i hj)]

private lemma div_n₂_lt_n₁ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (x : ZMod (n₁ * n₂)) :
    x.val / n₂ < n₁ := Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ x.val_lt)

private lemma mem_image_mul_n₂_iff (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (Tk : Finset (ZMod n₁)) (x : ZMod (n₁ * n₂)) :
    (∃ i ∈ Tk, ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂)) = x) ↔
      x.val % n₂ = 0 ∧ ((x.val / n₂ : ℕ) : ZMod n₁) ∈ Tk := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rw [val_natCast_mul_n₂, Nat.mul_div_cancel i.val (NeZero.pos n₂), ZMod.natCast_zmod_val]
    exact ⟨Nat.mul_mod_left i.val n₂, hi⟩
  · rintro ⟨hmod, hdiv⟩; refine ⟨((x.val / n₂ : ℕ) : ZMod n₁), hdiv, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (div_n₂_lt_n₁ x),
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), ZMod.natCast_zmod_val]

private lemma mem_image_add_mul_n₂_iff (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (Uk : Finset (ZMod n₂)) (x : ZMod (n₁ * n₂)) :
    (∃ i ∈ Uk, ∃ j ∈ Finset.range n₁, ((i.val + j * n₂ : ℕ) : ZMod (n₁ * n₂)) = x) ↔
      ((x.val % n₂ : ℕ) : ZMod n₂) ∈ Uk := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    rw [val_natCast_add_mul_n₂ n₁ n₂ i (Finset.mem_range.mp hj), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.val_lt, ZMod.natCast_zmod_val]; exact hi
  · intro hrem; refine ⟨((x.val % n₂ : ℕ) : ZMod n₂), hrem, x.val / n₂,
      Finset.mem_range.mpr (div_n₂_lt_n₁ x), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt x.val (NeZero.pos n₂)),
      Nat.mod_add_div', ZMod.natCast_zmod_val]

private lemma val_natCast_mul_zmod (n b : ℕ) [NeZero n] (x : ZMod n) :
    ((b : ZMod n) * x).val = (b * x.val) % n := by
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast, ZMod.natCast_zmod_val]

private lemma isTwoCosetUnion_extendedSplittingX {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) {T₀ : Finset (ZMod n₁)} (hT₀ : IsTwoCosetUnion n₁ T₀) :
    IsTwoCosetUnion (n₁ * n₂) (extendedSplittingX n₁ n₂ T₀) := by
  rw [isTwoCosetUnion_iff_mul_two (hn₁.mul hn₂)]; intro x hx
  rw [mem_extendedSplittingX_iff, mem_image_mul_n₂_iff] at hx ⊢; rcases hx with ⟨hmod, hdiv⟩
  have h2val : ((2 : ZMod (n₁ * n₂)) * x).val = (2 * x.val) % (n₁ * n₂) := by
    rw [← Nat.cast_ofNat, val_natCast_mul_zmod]
  refine ⟨Nat.mod_eq_zero_of_dvd (by
    rw [h2val]; exact (Nat.dvd_mod_iff (dvd_mul_left n₂ n₁)).mpr
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) 2)), ?_⟩
  convert (isTwoCosetUnion_iff_mul_two hn₁ T₀).mp hT₀ _ hdiv using 1
  apply ZMod.val_injective n₁
  have h2_n₁ : ((2 : ZMod n₁) * ((x.val / n₂ : ℕ) : ZMod n₁)).val = (2 * (x.val / n₂)) % n₁ := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ZMod.val_natCast]
  rw [ZMod.val_natCast, h2val, h2_n₁]; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rw [hk, Nat.mul_div_cancel_left _ (NeZero.pos n₂), mul_comm n₂ k, ← mul_assoc,
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (NeZero.pos n₂), Nat.mod_mod]

private lemma isTwoCosetUnion_extendedSplittingSide {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) {Tk : Finset (ZMod n₁)} {Uk : Finset (ZMod n₂)}
    (hTk : IsTwoCosetUnion n₁ Tk) (hUk : IsTwoCosetUnion n₂ Uk) :
    IsTwoCosetUnion (n₁ * n₂) (extendedSplittingSide n₁ n₂ Tk Uk) := by
  have hn12 : Odd (n₁ * n₂) := hn₁.mul hn₂; rw [isTwoCosetUnion_iff_mul_two hn12]; intro x hx
  rw [mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff] at hx ⊢
  rcases hx with ⟨hmod, hdiv⟩ | hrem
  · left; have h2x := (isTwoCosetUnion_iff_mul_two hn12 _).mp
      (isTwoCosetUnion_extendedSplittingX hn₁ hn₂ hTk) x
      ((mem_extendedSplittingX_iff n₁ n₂ Tk x).mpr
        ((mem_image_mul_n₂_iff n₁ n₂ Tk x).mpr ⟨hmod, hdiv⟩))
    exact (mem_image_mul_n₂_iff n₁ n₂ Tk _).mp ((mem_extendedSplittingX_iff n₁ n₂ Tk _).mp h2x)
  · right; convert (isTwoCosetUnion_iff_mul_two hn₂ Uk).mp hUk _ hrem using 1
    apply ZMod.val_injective n₂
    have h2val : ((2 : ZMod (n₁ * n₂)) * x).val = (2 * x.val) % (n₁ * n₂) := by
      rw [← Nat.cast_ofNat, val_natCast_mul_zmod]
    have h2_n₂ : ((2 : ZMod n₂) * ((x.val % n₂ : ℕ) : ZMod n₂)).val = (2 * (x.val % n₂)) % n₂ := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, ZMod.val_natCast]
    rw [ZMod.val_natCast, h2val, h2_n₂, Nat.mod_mod_of_dvd _ (dvd_mul_left n₂ n₁),
      Nat.mul_mod 2 x.val n₂, Nat.mul_mod 2 (x.val % n₂) n₂]; simp only [Nat.mod_mod]

private lemma zmod_mul_left_cancel_of_coprime {n b : ℕ}
    (hcop : Nat.Coprime n b) {x y : ZMod n} (h : (b : ZMod n) * x = (b : ZMod n) * y) : x = y := by
  let u := ZMod.unitOfCoprime b hcop.symm; rw [(ZMod.coe_unitOfCoprime b hcop.symm).symm] at h
  have h2 := congrArg (fun w : ZMod n ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * w) h
  rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h2

private lemma coprime_of_cast_eq {n b b₁ : ℕ}
    (hcop : Nat.Coprime n b) (hb : (b : ZMod n) = (b₁ : ZMod n)) : Nat.Coprime n b₁ := by
  have hunit : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr hcop.symm
  rw [hb] at hunit; exact ((ZMod.isUnit_iff_coprime b₁ n).mp hunit).symm

private lemma image_mul_b_extendedSplittingSide {n₁ n₂ b b₁ b₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (b₁ : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (b₂ : ZMod n₂))
    (Tk : Finset (ZMod n₁)) (Uk : Finset (ZMod n₂)) :
    (extendedSplittingSide n₁ n₂ Tk Uk).image ((b : ZMod (n₁ * n₂)) * ·) =
      extendedSplittingSide n₁ n₂
        (Tk.image ((b₁ : ZMod n₁) * ·)) (Uk.image ((b₂ : ZMod n₂) * ·)) := by
  have hcop1 := coprime_of_cast_eq (Nat.coprime_mul_iff_left.mp hcop).1 hb₁
  have hcop2 := coprime_of_cast_eq (Nat.coprime_mul_iff_left.mp hcop).2 hb₂
  let u := ZMod.unitOfCoprime b hcop.symm
  have hb_u : (b : ZMod (n₁ * n₂)) = (u : ZMod (n₁ * n₂)) :=
    (ZMod.coe_unitOfCoprime b hcop.symm).symm
  have hmul_inv : ∀ y : ZMod (n₁ * n₂),
      (b : ZMod (n₁ * n₂)) * (((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * y) = y := fun y ↦ by
    rw [hb_u, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hrem_mul : ∀ x : ZMod (n₁ * n₂), ((((b : ZMod (n₁ * n₂)) * x).val % n₂ : ℕ) : ZMod n₂) =
        (b₂ : ZMod n₂) * ((x.val % n₂ : ℕ) : ZMod n₂) := fun x ↦ by
    apply ZMod.val_injective n₂
    have hb₂val : ((b₂ : ZMod n₂) * ((x.val % n₂ : ℕ) : ZMod n₂)).val =
        (b * (x.val % n₂)) % n₂ := by
      rw [← hb₂, ← Nat.cast_mul, ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [ZMod.val_natCast, val_natCast_mul_zmod, hb₂val,
      Nat.mod_mod_of_dvd _ (dvd_mul_left n₂ n₁),
      Nat.mul_mod b x.val n₂, Nat.mul_mod b (x.val % n₂) n₂]; simp only [Nat.mod_mod]
  have hT_part : ∀ x : ZMod (n₁ * n₂),
      (((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * x).val % n₂ = 0 ∧
        (((((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * x).val / n₂ : ℕ) : ZMod n₁) ∈ Tk ↔
      x.val % n₂ = 0 ∧ ((x.val / n₂ : ℕ) : ZMod n₁) ∈ Tk.image ((b₁ : ZMod n₁) * ·) := by
    intro x; let z := ((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * x
    have hxz := hmul_inv x
    have hbx_val : x.val = (b * z.val) % (n₁ * n₂) := by
      rw [← hxz]; exact val_natCast_mul_zmod (n₁ * n₂) b z
    have hdiv_eq : ∀ {k : ℕ}, z.val = n₂ * k →
        ((x.val / n₂ : ℕ) : ZMod n₁) = (b₁ : ZMod n₁) * (k : ZMod n₁) := fun {k} hk ↦ by
      apply ZMod.val_injective n₁
      rw [ZMod.val_natCast, hbx_val, hk, (show b * (n₂ * k) = (b * k) * n₂ by ring),
        Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (NeZero.pos n₂), ← hb₁, ← Nat.cast_mul,
        ZMod.val_natCast, Nat.mod_mod]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz_mod, hz_div⟩; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz_mod
      have hx_mod : x.val % n₂ = 0 := by
        rw [hbx_val, hk, (show b * (n₂ * k) = (b * k) * n₂ by ring)]
        exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (dvd_mul_left n₂ n₁)).mpr (dvd_mul_left _ _))
      refine ⟨hx_mod, Finset.mem_image.mpr ⟨_, hz_div, ?_⟩⟩
      rw [hdiv_eq hk, hk, Nat.mul_div_cancel_left _ (NeZero.pos n₂)]
    · rintro ⟨hx_mod, hx_div⟩; rcases Finset.mem_image.mp hx_div with ⟨q, hq, hbq⟩
      have hz_rem : ((z.val % n₂ : ℕ) : ZMod n₂) = 0 := by
        have h1 := hrem_mul z; rw [hxz, hx_mod, Nat.cast_zero, ← mul_zero (b₂ : ZMod n₂)] at h1
        exact zmod_mul_left_cancel_of_coprime hcop2 h1.symm
      have hz_mod : z.val % n₂ = 0 := by
        have hv := congrArg ZMod.val hz_rem
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt z.val (NeZero.pos n₂)),
          ZMod.val_zero] at hv
      refine ⟨hz_mod, ?_⟩; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz_mod
      have hmul_eq : (b₁ : ZMod n₁) * ((z.val / n₂ : ℕ) : ZMod n₁) = (b₁ : ZMod n₁) * q := by
        rw [hbq, hk, Nat.mul_div_cancel_left _ (NeZero.pos n₂), hdiv_eq hk]
      rwa [zmod_mul_left_cancel_of_coprime hcop1 hmul_eq]
  ext x; rw [Finset.mem_image, mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff,
    mem_image_add_mul_n₂_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff] at hz
    rcases hz with hzT | hzU
    · left; have hinv : ((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) *
          ((b : ZMod (n₁ * n₂)) * z) = z := zmod_mul_left_cancel_of_coprime hcop (hmul_inv _)
      exact (hT_part ((b : ZMod (n₁ * n₂)) * z)).mp (by rwa [hinv])
    · right; rw [hrem_mul]; exact Finset.mem_image_of_mem _ hzU
  · intro hx; refine ⟨((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * x, ?_, hmul_inv x⟩
    rw [mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff]
    rcases hx with hxT | hxU
    · exact Or.inl ((hT_part x).mpr hxT)
    · right; rcases Finset.mem_image.mp hxU with ⟨r, hrU, hbr⟩
      have h1 := hrem_mul (((u⁻¹ : (ZMod (n₁ * n₂))ˣ) : ZMod (n₁ * n₂)) * x)
      rw [hmul_inv, ← hbr] at h1; rwa [← zmod_mul_left_cancel_of_coprime hcop2 h1]

private lemma disjoint_extendedSplittingX_side {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {T₀ Tk : Finset (ZMod n₁)} {Uk : Finset (ZMod n₂)}
    (hdisjT : Disjoint T₀ Tk) (h0Uk : (0 : ZMod n₂) ∉ Uk) :
    Disjoint (extendedSplittingX n₁ n₂ T₀) (extendedSplittingSide n₁ n₂ Tk Uk) := by
  rw [Finset.disjoint_left]; intro x hxX hxS
  rw [mem_extendedSplittingX_iff, mem_image_mul_n₂_iff] at hxX
  rw [mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff] at hxS
  rcases hxS with ⟨_, hq⟩ | hr
  · exact Finset.disjoint_left.mp hdisjT hxX.2 hq
  · exact h0Uk ((by rw [hxX.1]; simp : ((x.val % n₂ : ℕ) : ZMod n₂) = 0) ▸ hr)

/-- **Definition 3 (`\label{D:extended Splitting}`)**: given positive odd `n₁, n₂`, a $2$-splitting
`T` of `ZMod n₁`, a $2$-splitting `U` of `ZMod n₂` with `U.X = {0}`, and a common multiplier
`b` coprime to `n₁ * n₂` satisfying `(b : ZMod n₁) = (T.b : ZMod n₁)` and
`(b : ZMod n₂) = (U.b : ZMod n₂)`, `(extendedSplittingX n₁ n₂ T.X,
extendedSplittingSide n₁ n₂ T.S₁ U.S₁, extendedSplittingSide n₁ n₂ T.S₂ U.S₂)` is a $2$-splitting
of `ZMod (n₁ * n₂)` given by `μ_b`. -/
def extendedTwoSplitting {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    TwoSplitting (n₁ * n₂) where
  X := extendedSplittingX n₁ n₂ T.X
  S₁ := extendedSplittingSide n₁ n₂ T.S₁ U.S₁
  S₂ := extendedSplittingSide n₁ n₂ T.S₂ U.S₂
  b := b
  isTwoCosetUnion_X := isTwoCosetUnion_extendedSplittingX hn₁ hn₂ T.isTwoCosetUnion_X
  isTwoCosetUnion_S₁ :=
    isTwoCosetUnion_extendedSplittingSide hn₁ hn₂ T.isTwoCosetUnion_S₁ U.isTwoCosetUnion_S₁
  isTwoCosetUnion_S₂ :=
    isTwoCosetUnion_extendedSplittingSide hn₁ hn₂ T.isTwoCosetUnion_S₂ U.isTwoCosetUnion_S₂
  union_eq_univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, mem_extendedSplittingX_iff,
      mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff]
    have hr : ((x.val % n₂ : ℕ) : ZMod n₂) ∈ U.X ∪ U.S₁ ∪ U.S₂ := U.union_eq_univ ▸ mem_univ _
    simp only [mem_union, hU0, mem_singleton] at hr; rcases hr with (hr0 | hr1) | hr2
    · have hmod0 : x.val % n₂ = 0 := by
        have hv := congrArg ZMod.val hr0
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt x.val (NeZero.pos n₂)),
          ZMod.val_zero] at hv
      have hq : ((x.val / n₂ : ℕ) : ZMod n₁) ∈ T.X ∪ T.S₁ ∪ T.S₂ := T.union_eq_univ ▸ mem_univ _
      simp only [mem_union] at hq; rcases hq with (hqX | hq1) | hq2
      · exact Or.inl (Or.inl ⟨hmod0, hqX⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hmod0, hq1⟩))
      · exact Or.inr (Or.inl ⟨hmod0, hq2⟩)
    · exact Or.inl (Or.inr (Or.inr hr1))
    · exact Or.inr (Or.inr hr2)
  nonempty_X := T.nonempty_X.image _
  nonempty_S₁ := (T.nonempty_S₁.image _).mono subset_union_left
  nonempty_S₂ := (T.nonempty_S₂.image _).mono subset_union_left
  disjoint_X_S₁ := disjoint_extendedSplittingX_side T.disjoint_X_S₁
    (disjoint_left.mp U.disjoint_X_S₁ (hU0 ▸ mem_singleton_self 0))
  disjoint_X_S₂ := disjoint_extendedSplittingX_side T.disjoint_X_S₂
    (disjoint_left.mp U.disjoint_X_S₂ (hU0 ▸ mem_singleton_self 0))
  disjoint_S₁_S₂ := by
    rw [disjoint_left]; intro x hxS₁ hxS₂
    rw [mem_extendedSplittingSide_iff, mem_image_mul_n₂_iff, mem_image_add_mul_n₂_iff]
      at hxS₁ hxS₂
    rcases hxS₁ with ⟨hmod1, hq1⟩ | hr1 <;> rcases hxS₂ with ⟨hmod2, hq2⟩ | hr2
    · exact disjoint_left.mp T.disjoint_S₁_S₂ hq1 hq2
    · exact disjoint_left.mp U.disjoint_X_S₂ (hU0 ▸ mem_singleton_self 0)
        ((by rw [hmod1]; simp : ((x.val % n₂ : ℕ) : ZMod n₂) = 0) ▸ hr2)
    · exact disjoint_left.mp U.disjoint_X_S₁ (hU0 ▸ mem_singleton_self 0)
        ((by rw [hmod2]; simp : ((x.val % n₂ : ℕ) : ZMod n₂) = 0) ▸ hr1)
    · exact disjoint_left.mp U.disjoint_S₁_S₂ hr1 hr2
  coprime_b := hcop
  image_S₁ := by rw [image_mul_b_extendedSplittingSide hcop hb₁ hb₂, T.image_S₁, U.image_S₁]
  image_S₂ := by rw [image_mul_b_extendedSplittingSide hcop hb₁ hb₂, T.image_S₂, U.image_S₂]
  image_coset_X := by
    intro s hs; rcases (mem_extendedSplittingX_iff _ _ _ _).mp hs with ⟨q, hqX, rfl⟩
    let φ : ZMod n₁ → ZMod (n₁ * n₂) := fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))
    have hφ_mul : ∀ (c : ℕ) (i : ZMod n₁), φ ((c : ZMod n₁) * i) = (c : ZMod (n₁ * n₂)) * φ i := by
      intro c i; apply ZMod.val_injective (n₁ * n₂); dsimp only [φ]
      rw [val_natCast_mul_n₂, val_natCast_mul_zmod, ← Nat.cast_mul, ZMod.val_natCast,
        ← mul_assoc, Nat.mul_mod_mul_right]
    have hφ_pow2 : ∀ (k : ℕ), φ (q * (2 : ZMod n₁) ^ k) = φ q * (2 : ZMod (n₁ * n₂)) ^ k :=
      fun k ↦ by
        have h1 : (2 : ZMod n₁) ^ k = ((2 ^ k : ℕ) : ZMod n₁) := by norm_num
        have h2 : (2 : ZMod (n₁ * n₂)) ^ k = ((2 ^ k : ℕ) : ZMod (n₁ * n₂)) := by norm_num
        rw [mul_comm q, h1, hφ_mul, ← h2, mul_comm ((2 : ZMod (n₁ * n₂)) ^ k) (φ q)]
    have hcos_eq : ZMod.cyclotomicCoset (n₁ * n₂) 2 (φ q) =
        (ZMod.cyclotomicCoset n₁ 2 q).image φ := by
      ext y; simp only [ZMod.mem_cyclotomicCoset, mem_image]
      exact ⟨by rintro ⟨k, rfl⟩; exact ⟨q * (2 : ZMod n₁) ^ k, ⟨k, rfl⟩, hφ_pow2 k⟩,
        by rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, hφ_pow2 k⟩⟩
    have hb_comm : ((ZMod.cyclotomicCoset n₁ 2 q).image φ).image ((b : ZMod (n₁ * n₂)) * ·) =
        ((ZMod.cyclotomicCoset n₁ 2 q).image ((T.b : ZMod n₁) * ·)).image φ := by
      ext y; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, by rw [← hb₁, hφ_mul]⟩,
        by rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨φ i, ⟨i, hi, rfl⟩, by rw [← hb₁, hφ_mul]⟩⟩
    rw [hcos_eq, hb_comm, T.image_coset_X q hqX]

@[simp]
theorem extendedTwoSplitting_X {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    (extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂).X = extendedSplittingX n₁ n₂ T.X := by rfl

@[simp]
theorem extendedTwoSplitting_S₁ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    (extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂).S₁ =
      extendedSplittingSide n₁ n₂ T.S₁ U.S₁ := by rfl

@[simp]
theorem extendedTwoSplitting_S₂ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    (extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂).S₂ =
      extendedSplittingSide n₁ n₂ T.S₂ U.S₂ := by rfl

@[simp]
theorem extendedTwoSplitting_b {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    (extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂).b = b := by rfl

/-- The fixed set of `extendedTwoSplitting` has the same cardinality as `T.X`. -/
theorem card_extendedTwoSplitting_X {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    #(extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂).X = #T.X := by
  dsimp only [extendedTwoSplitting]; rw [extendedSplittingX_def, card_image_of_injective]
  intro i₁ i₂ h; have hv := congrArg ZMod.val h; rw [val_natCast_mul_n₂, val_natCast_mul_n₂] at hv
  exact ZMod.val_injective n₁ (Nat.mul_right_cancel (NeZero.pos n₂) hv)

/-- Predicate form of Definition 3 (`\label{D:extended Splitting}`): the extended tuple
`(extendedSplittingX n₁ n₂ T.X, extendedSplittingSide n₁ n₂ T.S₁ U.S₁,
extendedSplittingSide n₁ n₂ T.S₂ U.S₂)` is a $2$-splitting of `ZMod (n₁ * n₂)` given by `μ_b`. -/
theorem isTwoSplitting_extended {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (b : ℕ) (hcop : Nat.Coprime (n₁ * n₂) b)
    (hb₁ : (b : ZMod n₁) = (T.b : ZMod n₁)) (hb₂ : (b : ZMod n₂) = (U.b : ZMod n₂)) :
    IsTwoSplitting (n₁ * n₂) b (extendedSplittingX n₁ n₂ T.X)
      (extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
      (extendedSplittingSide n₁ n₂ T.S₂ U.S₂) :=
  (isTwoSplitting_def _ _ _ _ _).mpr
    ⟨extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂, rfl, rfl, rfl, rfl⟩

/-- **CRT multiplier gluing** (lines 442–443): when `Nat.Coprime n₁ n₂`, `Nat.Coprime n₁ a`, and
`Nat.Coprime n₂ b`, there exists a common multiplier `c : ℕ` coprime to `n₁ * n₂` with
`(c : ZMod n₁) = (a : ZMod n₁)` and `(c : ZMod n₂) = (b : ZMod n₂)`. -/
theorem exists_common_multiplier_of_coprime {n₁ n₂ a b : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (ha : Nat.Coprime n₁ a) (hb : Nat.Coprime n₂ b) :
    ∃ c : ℕ, Nat.Coprime (n₁ * n₂) c ∧
      (c : ZMod n₁) = (a : ZMod n₁) ∧ (c : ZMod n₂) = (b : ZMod n₂) := by
  cases n₁ with
  | zero =>
    obtain rfl : n₂ = 1 := by simpa using hcop
    obtain rfl : a = 1 := by simpa using ha
    exact ⟨1, Nat.coprime_one_right _, rfl, Subsingleton.elim _ _⟩
  | succ m₁ =>
    cases n₂ with
    | zero =>
      have hm₁0 : m₁ = 0 := by simp only [Nat.Coprime, Nat.gcd_zero_right] at hcop; omega
      obtain rfl : b = 1 := by simpa using hb
      subst hm₁0; exact ⟨1, by decide, Subsingleton.elim (α := ZMod 1) _ _, rfl⟩
    | succ m₂ =>
      have : NeZero (m₁ + 1) := ⟨Nat.succ_ne_zero m₁⟩
      have : NeZero (m₂ + 1) := ⟨Nat.succ_ne_zero m₂⟩; let crt := ZMod.chineseRemainder hcop
      let z : ZMod ((m₁ + 1) * (m₂ + 1)) := crt.symm ((a : ZMod (m₁ + 1)), (b : ZMod (m₂ + 1)))
      have happ := crt.apply_symm_apply ((a : ZMod (m₁ + 1)), (b : ZMod (m₂ + 1)))
      have h1 : ((z.val : ℕ) : ZMod (m₁ + 1)) = (a : ZMod (m₁ + 1)) := by
        have hf := congrArg Prod.fst happ
        change ZMod.castHom (dvd_mul_right (m₁ + 1) (m₂ + 1)) (ZMod (m₁ + 1)) z = _ at hf
        rwa [← ZMod.natCast_zmod_val z, map_natCast] at hf
      have h2 : ((z.val : ℕ) : ZMod (m₂ + 1)) = (b : ZMod (m₂ + 1)) := by
        have hs := congrArg Prod.snd happ
        change ZMod.castHom (dvd_mul_left (m₂ + 1) (m₁ + 1)) (ZMod (m₂ + 1)) z = _ at hs
        rwa [← ZMod.natCast_zmod_val z, map_natCast] at hs
      exact ⟨z.val, Nat.coprime_mul_iff_left.mpr
        ⟨coprime_of_cast_eq ha h1.symm, coprime_of_cast_eq hb h2.symm⟩, h1, h2⟩

/-- Common multiplier existence when two multipliers coincide or the lengths are coprime. -/
theorem exists_common_multiplier_of_eq_or_coprime {n₁ n₂ a b : ℕ}
    (ha : Nat.Coprime n₁ a) (hb : Nat.Coprime n₂ b) (h : a = b ∨ Nat.Coprime n₁ n₂) :
    ∃ c : ℕ, Nat.Coprime (n₁ * n₂) c ∧
      (c : ZMod n₁) = (a : ZMod n₁) ∧ (c : ZMod n₂) = (b : ZMod n₂) := by
  rcases h with rfl | hcop12
  · exact ⟨a, Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩, rfl, rfl⟩
  · exact exists_common_multiplier_of_coprime hcop12 ha hb

/-! ### 2. Even-like distance bound (Theorem 4.1) -/

private lemma isPrimitiveRoot_pow_right_of_mul {E : Type*} [CommMonoidWithZero E]
    {n₁ n₂ : ℕ} (hn₂ : 0 < n₂) {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    IsPrimitiveRoot (δ ^ n₂) n₁ := by
  rw [IsPrimitiveRoot.iff_def] at hδ ⊢
  refine ⟨by rw [← pow_mul, mul_comm n₂ n₁, hδ.1], fun l hl ↦ ?_⟩; rw [← pow_mul] at hl
  exact Nat.dvd_of_mul_dvd_mul_left hn₂ (by rw [mul_comm n₂ n₁]; exact hδ.2 (n₂ * l) hl)

private lemma isPrimitiveRoot_pow_left_of_mul {E : Type*} [CommMonoidWithZero E]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    IsPrimitiveRoot (δ ^ n₁) n₂ :=
  isPrimitiveRoot_pow_right_of_mul hn₁ (mul_comm n₁ n₂ ▸ hδ)

private lemma linearCode_toAddSubgroup_ne_bot {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
  hC (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)

private lemma ne_bot_of_hammingMinDist_pos {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    (hpos : 0 < Set.hammingMinDist (C : Set (Fin n → ZMod 2))) : C ≠ ⊥ := fun hbot ↦ by
  have : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) = 0 := hbot ▸ Set.hammingMinDist_singleton 0
  omega

private lemma odd_zmod2_eq_one {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  rcases hn with ⟨k, rfl⟩; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring

private lemma codewordToPoly_eq_sum {n : ℕ} (c : Fin n → ZMod 2) :
    codewordToPoly c = ∑ i : Fin n, monomial (i : ℕ) (c i) := (rfl)

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := map_sum (lcoeff R m) f s

private lemma finset_sum_comp {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_comp]
  | @insert a s ha ih => rw [sum_insert ha, add_comp, ih, sum_insert ha]

private lemma eval_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := map_sum (evalRingHom x) f s

private lemma coeff_comp_X_pow {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (f : R[X]) (m : ℕ) :
    (f.comp (X ^ n)).coeff m = if n ∣ m then f.coeff (m / n) else 0 := by
  refine Polynomial.induction_on' f (fun p₁ p₂ ih₁ ih₂ ↦ ?_) (fun d c ↦ ?_)
  · simp only [add_comp, coeff_add, ih₁, ih₂]; split_ifs <;> simp
  · rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : n * d = m
    · subst h1; simp [Nat.mul_div_cancel_left d (NeZero.pos n)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]; split_ifs with hdvd heq
      · rcases hdvd with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (NeZero.pos n)] at heq; subst heq; exact (h1 rfl).elim
      all_goals rfl

/-- Embedding `c(x) ↦ c(x^{n₁})` sending a length-`n₂` binary word `c` to a length-`n₁ * n₂`
binary word supported on indices divisible by `n₁`. -/
def spreadCodeword (n₁ n₂ : ℕ) (c : Fin n₂ → ZMod 2) :
    Fin (n₁ * n₂) → ZMod 2 :=
  fun idx ↦ if (idx : ℕ) % n₁ = 0 then c ⟨(idx : ℕ) / n₁, Nat.div_lt_of_lt_mul idx.isLt⟩ else 0

/-- Definitional unfolding of `spreadCodeword`. -/
theorem spreadCodeword_def (n₁ n₂ : ℕ) (c : Fin n₂ → ZMod 2) :
    spreadCodeword n₁ n₂ c = fun (idx : Fin (n₁ * n₂)) ↦
      if (idx : ℕ) % n₁ = 0 then c ⟨(idx : ℕ) / n₁, Nat.div_lt_of_lt_mul idx.isLt⟩ else 0 := (rfl)

private lemma codewordToPoly_spreadCodeword (n₁ n₂ : ℕ) [NeZero n₁]
    (c : Fin n₂ → ZMod 2) :
    codewordToPoly (spreadCodeword n₁ n₂ c) = (codewordToPoly c).comp (X ^ n₁) := by
  ext m; rw [coeff_comp_X_pow]
  by_cases hm : m < n₁ * n₂
  · rw [coeff_codewordToPoly (spreadCodeword n₁ n₂ c) ⟨m, hm⟩, spreadCodeword_def]; dsimp only
    by_cases hdvd : n₁ ∣ m
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (Nat.mod_eq_zero_of_dvd hdvd)).elim,
        coeff_codewordToPoly c ⟨m / n₁, Nat.div_lt_of_lt_mul hm⟩]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim,
        ite_eq_right_iff.mpr fun hmod ↦ (hdvd (Nat.dvd_of_mod_eq_zero hmod)).elim]
  · rw [coeff_codewordToPoly_of_ge (spreadCodeword n₁ n₂ c) (not_lt.mp hm)]
    split_ifs with hdvd
    · rcases hdvd with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left _ (NeZero.pos n₁)]
      exact (coeff_codewordToPoly_of_ge c (not_lt.mp fun hlt ↦
        hm (Nat.mul_lt_mul_of_pos_left hlt (NeZero.pos n₁)))).symm
    · rfl

/-- `spreadCodeword n₁ n₂` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_spreadCodeword (n₁ n₂ : ℕ) [NeZero n₁] (c : Fin n₂ → ZMod 2) :
    hammingNorm (spreadCodeword n₁ n₂ c) = hammingNorm c := by
  rw [hammingNorm, hammingNorm]; symm; refine card_bij
    (fun (j : Fin n₂) (_ : j ∈ univ.filter fun j ↦ c j ≠ 0) ↦
      (⟨(j : ℕ) * n₁, by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos n₁)⟩ :
        Fin (n₁ * n₂))) ?_ ?_ ?_
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rw [spreadCodeword_def]; dsimp only
    simp [Nat.mul_mod_left, Nat.mul_div_cancel _ (NeZero.pos n₁), hj]
  · intro j₁ _ j₂ _ h; exact Fin.ext (Nat.mul_right_cancel (NeZero.pos n₁) (congrArg Fin.val h))
  · intro idx hidx; simp only [mem_filter, mem_univ, true_and] at hidx
    rw [spreadCodeword_def] at hidx; dsimp only at hidx; split_ifs at hidx with hmod
    · exact ⟨⟨(idx : ℕ) / n₁, Nat.div_lt_of_lt_mul idx.isLt⟩, by simp [hidx],
        Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod))⟩
    · exact (hidx rfl).elim

/-- **Theorem 4.1, codeword embedding**: if
`c ∈ evenLikeDuadicCode₁ U (δ ^ n₁)`, then `spreadCodeword n₁ n₂ c ∈ evenLikeDuadicCode₁ S δ`
and has the same Hamming weight. -/
theorem exists_mem_evenLikeDuadic_extended_hammingNorm_eq {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (T : TwoSplitting n₁) (U : TwoSplitting n₂) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂))
    {c : Fin n₂ → ZMod 2} (hc : c ∈ evenLikeDuadicCode₁ U (δ ^ n₁)) :
    ∃ c' ∈ evenLikeDuadicCode₁ S δ, hammingNorm c' = hammingNorm c := by
  refine ⟨spreadCodeword n₁ n₂ c, ?_, hammingNorm_spreadCodeword n₁ n₂ c⟩
  rw [evenLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hc ⊢; intro s hs
  rw [codewordToPoly_spreadCodeword, aeval_comp, map_pow, aeval_X, ← pow_mul]
  have h0_mem : (0 : ZMod n₂) ∈ U.S₁ ∪ U.X := by
    have huniv : (0 : ZMod n₂) ∈ U.X ∪ U.S₁ ∪ U.S₂ := U.union_eq_univ ▸ mem_univ 0
    simp only [mem_union] at huniv; rcases huniv with (h0X | h0S₁) | h0S₂
    · exact mem_union_right _ h0X
    · exact mem_union_left _ h0S₁
    · exact absurd (U.image_S₂ ▸ mem_image.mpr ⟨0, h0S₂, mul_zero _⟩ : (0 : ZMod n₂) ∈ U.S₁)
        (fun h ↦ disjoint_left.mp U.disjoint_S₁_S₂ h h0S₂)
  have hmul_zero :
      ∀ q : ZMod n₁, aeval (δ ^ ((q.val * n₂) * n₁)) (codewordToPoly c) = 0 := fun q ↦ by
    rw [(show (q.val * n₂) * n₁ = (n₁ * n₂) * q.val by ring), pow_mul, hδ.pow_eq_one, one_pow]
    simpa using hc 0 h0_mem
  rw [mem_union, hSS₁, hSX, mem_extendedSplittingSide_iff, mem_extendedSplittingX_iff] at hs
  rcases hs with (⟨q, _, rfl⟩ | ⟨i, hiU, j, hj, rfl⟩) | ⟨q, _, rfl⟩
  · rw [val_natCast_mul_n₂]; exact hmul_zero q
  · rw [val_natCast_add_mul_n₂ n₁ n₂ i (mem_range.mp hj),
      (show (i.val + j * n₂) * n₁ = n₁ * i.val + (n₁ * n₂) * j by ring),
      pow_add, pow_mul, pow_mul, hδ.pow_eq_one, one_pow, mul_one]
    exact hc i (mem_union_left _ hiU)
  · rw [val_natCast_mul_n₂]; exact hmul_zero q

/-- **Theorem 4.1, minimum distance inequality**: for odd `n₁, n₂` and
an extended splitting `S` with `U.X = {0}`, `0 < d(C_S) ≤ d(C_U) < n₂`. -/
theorem hammingMinDist_evenLikeDuadic_extended_le {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    let C_S := evenLikeDuadicCode₁ S δ; let C_U := evenLikeDuadicCode₁ U (δ ^ n₁)
    0 < Set.hammingMinDist (C_S : Set (Fin (n₁ * n₂) → ZMod 2)) ∧
      Set.hammingMinDist (C_S : Set (Fin (n₁ * n₂) → ZMod 2)) ≤
        Set.hammingMinDist (C_U : Set (Fin n₂ → ZMod 2)) ∧
      Set.hammingMinDist (C_U : Set (Fin n₂ → ZMod 2)) < n₂ := by
  intro C_S C_U
  have hU_dim : 0 < Module.finrank (ZMod 2) C_U := by
    dsimp only [C_U]; rw [finrank_evenLikeDuadicCode₁ hn₂ U
      (isPrimitiveRoot_pow_left_of_mul hn₁.pos hδ), hU0, card_singleton]
    have := U.card_X_add_two_mul_card_S₁; have : #U.X = 1 := by rw [hU0, card_singleton]
    have := U.nonempty_S₁.card_pos; omega
  have hCU_ne : C_U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hU_dim; omega
  obtain ⟨c, hc_mem, hc0, hc_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (E := C_U.toAddSubgroup) (linearCode_toAddSubgroup_ne_bot hCU_ne)
  obtain ⟨c', hc'_mem, hc'_wt⟩ :=
    exists_mem_evenLikeDuadic_extended_hammingNorm_eq T U S hSX hSS₁ hδ hc_mem
  have hc'_ne : c' ≠ 0 := fun h0 ↦ by
    rw [h0, hammingNorm_zero] at hc'_wt
    have := Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hc0); omega
  have hCS_pos : 0 < Set.hammingMinDist (C_S : Set (Fin (n₁ * n₂) → ZMod 2)) := by
    have hCS_ne : C_S ≠ ⊥ := fun hbot ↦ hc'_ne (by
      dsimp only [C_S] at hbot; rw [hbot] at hc'_mem; exact hc'_mem)
    obtain ⟨w, _, hw0, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := C_S.toAddSubgroup) (linearCode_toAddSubgroup_ne_bot hCS_ne)
    have hw_wt' : hammingNorm w = Set.hammingMinDist (C_S : Set (Fin (n₁ * n₂) → ZMod 2)) := hw_wt
    rw [← hw_wt']; exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hw0)
  have hc_wt' : hammingNorm c = Set.hammingMinDist (C_U : Set (Fin n₂ → ZMod 2)) := hc_wt
  refine ⟨hCS_pos, ?_, ?_⟩
  · rw [← hc_wt', ← hc'_wt]; exact Set.hammingMinDist_le_hammingNorm C_S.zero_mem hc'_mem hc'_ne
  · rw [← hc_wt']; refine lt_of_le_of_ne ((card_le_univ _).trans (by simp)) fun heq ↦ ?_
    have hsub := eq_univ_of_card (univ.filter fun i : Fin n₂ ↦ c i ≠ 0)
      (by rw [← hammingNorm, heq, Fintype.card_fin])
    have hall_one : ∀ j : Fin n₂, c j = 1 := fun j ↦ by
      have hj_mem : j ∈ univ.filter (fun i : Fin n₂ ↦ c i ≠ 0) := by rw [hsub]; exact mem_univ j
      exact ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c j)).resolve_left
        (mem_filter.mp hj_mem).2
    have hev0 : aeval ((δ ^ n₁) ^ (0 : ZMod n₂).val) (codewordToPoly c) = 0 := by
      have hc' : c ∈ evenLikeDuadicCode₁ U (δ ^ n₁) := hc_mem
      rw [evenLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hc'
      exact hc' 0 (mem_union_right _ (hU0 ▸ mem_singleton_self 0))
    rw [ZMod.val_zero, pow_zero, aeval_codewordToPoly] at hev0
    simp only [one_pow, mul_one, hall_one, map_one, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hev0
    have hchar : ((n₂ : ℕ) : E) = algebraMap (ZMod 2) E (n₂ : ZMod 2) := by simp
    rw [hchar, odd_zmod2_eq_one hn₂, map_one] at hev0; exact one_ne_zero hev0

/-! ### 3. Generator polynomial factorization and Theorem 4.2 -/

private lemma prod_X_pow_sub_C_eq_prod_range {E : Type*} [Field E]
    {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂))
    (u : ZMod n₂) :
    (X ^ n₁ - C ((δ ^ n₁) ^ u.val) : E[X]) =
      ∏ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂))) := by
  have hlin : ∀ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂))) ∣
      (X ^ n₁ - C ((δ ^ n₁) ^ u.val) : E[X]) := fun j _ ↦ by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X_pow, eval_C, ← pow_mul,
      (show (u.val + j * n₂) * n₁ = n₁ * u.val + (n₁ * n₂) * j by ring),
      pow_add, pow_mul, pow_mul, hδ.pow_eq_one, one_pow, mul_one, sub_self]
  have hcop : ((range n₁ : Finset ℕ) : Set ℕ).Pairwise (fun j₁ j₂ ↦
      IsCoprime (X - C (δ ^ (u.val + j₁ * n₂))) (X - C (δ ^ (u.val + j₂ * n₂)))) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [mem_coe, mem_range] at hj₁ hj₂
    refine isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦
      hne (Nat.mul_right_cancel (NeZero.pos n₂) (Nat.add_left_cancel (hδ.injOn_pow
        (mem_coe.mpr (mem_range.mpr (add_mul_n₂_lt_mul n₁ n₂ u hj₁)))
        (mem_coe.mpr (mem_range.mpr (add_mul_n₂_lt_mul n₁ n₂ u hj₂))) heq)))))
  have hdeg₁ : (∏ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂)))).natDegree = n₁ := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  exact eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _) (monic_X_pow_sub_C _ (NeZero.ne n₁))
    (prod_dvd_of_coprime hcop hlin) (le_of_eq ((natDegree_X_pow_sub_C _).trans hdeg₁.symm))

private lemma genPoly_extended_oddLikeDuadicCode₁ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    ∃ gS f₁ e₁ : (ZMod 2)[X], gS.Monic ∧ gS ∣ X ^ (n₁ * n₂) - 1 ∧
        oddLikeDuadicCode₁ S δ = cyclicCodeOfGenPoly (n₁ * n₂) gS ∧
      f₁.Monic ∧ f₁ ∣ X ^ n₁ - 1 ∧ oddLikeDuadicCode₁ T (δ ^ n₂) = cyclicCodeOfGenPoly n₁ f₁ ∧
      e₁.Monic ∧ e₁ ∣ X ^ n₂ - 1 ∧ oddLikeDuadicCode₁ U (δ ^ n₁) = cyclicCodeOfGenPoly n₂ e₁ ∧
      gS = f₁ * e₁.comp (X ^ n₁) := by
  classical
  obtain ⟨gS, hgS_mon, hgS_dvd, _, hgS_map, hgS_code⟩ :=
    exists_genPoly_cyclicCodeOfDefiningSet (hn₁.mul hn₂) hδ S.isTwoCosetUnion_S₁
  obtain ⟨f₁, hf₁_mon, hf₁_dvd, _, hf₁_map, hf₁_code⟩ :=
    exists_genPoly_cyclicCodeOfDefiningSet hn₁ (isPrimitiveRoot_pow_right_of_mul hn₂.pos hδ)
      T.isTwoCosetUnion_S₁
  obtain ⟨e₁, he₁_mon, he₁_dvd, _, he₁_map, he₁_code⟩ :=
    exists_genPoly_cyclicCodeOfDefiningSet hn₂ (isPrimitiveRoot_pow_left_of_mul hn₁.pos hδ)
      U.isTwoCosetUnion_S₁
  refine ⟨gS, f₁, e₁, hgS_mon, hgS_dvd, by rw [oddLikeDuadicCode₁_def, hgS_code],
    hf₁_mon, hf₁_dvd, by rw [oddLikeDuadicCode₁_def, hf₁_code],
    he₁_mon, he₁_dvd, by rw [oddLikeDuadicCode₁_def, he₁_code], ?_⟩
  apply map_injective (algebraMap (ZMod 2) E) (algebraMap (ZMod 2) E).injective
  rw [hgS_map, Polynomial.map_mul, hf₁_map, map_comp, Polynomial.map_pow, map_X, he₁_map]
  have hdisj_parts : Disjoint (T.S₁.image fun i ↦ ((i.val * n₂ : ℕ) : ZMod (n₁ * n₂)))
      ((U.S₁ ×ˢ range n₁).image fun ij ↦ ((ij.1.val + ij.2 * n₂ : ℕ) : ZMod (n₁ * n₂))) := by
    rw [disjoint_left]; intro x hx₁ hx₂; rcases mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨⟨u, j⟩, huj, h_eq⟩; have hv := congrArg ZMod.val h_eq
    rw [val_natCast_add_mul_n₂ n₁ n₂ u (mem_range.mp (mem_product.mp huj).2),
      val_natCast_mul_n₂] at hv
    have hu0 : u = 0 := ZMod.val_injective n₂ (by
      have hm := congrArg (· % n₂) hv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.val_lt, Nat.mul_mod_left] at hm
      exact hm.trans ZMod.val_zero.symm)
    exact disjoint_left.mp U.disjoint_X_S₁
      (hU0 ▸ mem_singleton_self 0) (hu0 ▸ (mem_product.mp huj).1)
  rw [hSS₁, extendedSplittingSide_def, prod_union hdisj_parts]; congr 1
  · rw [prod_image]
    · exact prod_congr rfl fun i _ ↦ by
        rw [val_natCast_mul_n₂, ← pow_mul, mul_comm i.val n₂, pow_mul]
    · intro i₁ _ i₂ _ h; have hv := congrArg ZMod.val h
      rw [val_natCast_mul_n₂, val_natCast_mul_n₂] at hv
      exact ZMod.val_injective n₁ (Nat.mul_right_cancel (NeZero.pos n₂) hv)
  · rw [prod_image]
    · rw [prod_product, Polynomial.prod_comp]; refine prod_congr rfl fun u _ ↦ ?_
      rw [sub_comp, X_comp, C_comp, prod_X_pow_sub_C_eq_prod_range hδ u]
      exact prod_congr rfl fun j hj ↦ by rw [val_natCast_add_mul_n₂ n₁ n₂ u (mem_range.mp hj)]
    · rintro ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ h; have hv := congrArg ZMod.val h
      rw [val_natCast_add_mul_n₂ n₁ n₂ u₁ (mem_range.mp (mem_product.mp h₁).2),
        val_natCast_add_mul_n₂ n₁ n₂ u₂ (mem_range.mp (mem_product.mp h₂).2)] at hv
      have hu : u₁ = u₂ := ZMod.val_injective n₂ (by
        have hm := congrArg (· % n₂) hv
        rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₁.val_lt,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₂.val_lt] at hm)
      subst hu; have hj : j₁ = j₂ := Nat.mul_right_cancel (NeZero.pos n₂) (Nat.add_left_cancel hv)
      subst hj; rfl

private lemma coeff_sum_fin_mul_comp {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (f : Fin n → R[X]) (m : ℕ) :
    (∑ r : Fin n, X ^ (r : ℕ) * (f r).comp (X ^ n)).coeff m =
      (f ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩).coeff (m / n) := by
  rw [coeff_finset_sum, sum_eq_single ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩]
  · rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun hlt ↦ (hlt (Nat.mod_le m n)).elim),
      coeff_comp_X_pow]
    have hdvd : n ∣ m - m % n := ⟨m / n, by have := Nat.mod_add_div m n; omega⟩
    have hdiv : (m - m % n) / n = m / n := by
      rw [show m - m % n = n * (m / n) by have := Nat.mod_add_div m n; omega,
        Nat.mul_div_cancel_left _ (NeZero.pos n)]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim, hdiv]
  · intro r _ hr; rw [coeff_X_pow_mul']; split_ifs with hle
    · rw [coeff_comp_X_pow, ite_eq_right_iff]; rintro ⟨k, hk⟩
      have hmod := congrArg (· % n) (by omega : m = (r : ℕ) + n * k)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2] at hmod
      exact (hr (Fin.ext hmod.symm)).elim
    · rfl
  · intro h; exact (h (mem_univ _)).elim

private lemma hammingNorm_sum_mul_comp {n₁ n₂ : ℕ} [NeZero n₁]
    (w : Fin (n₁ * n₂) → ZMod 2) (p : Fin n₁ → Fin n₂ → ZMod 2)
    (hw : codewordToPoly w = ∑ r : Fin n₁, X ^ (r : ℕ) * (codewordToPoly (p r)).comp (X ^ n₁)) :
    hammingNorm w = ∑ r : Fin n₁, hammingNorm (p r) := by
  rw [hammingNorm]; simp_rw [hammingNorm]; rw [← card_sigma]; refine card_bij
    (fun (idx : Fin (n₁ * n₂)) (_ : idx ∈ univ.filter fun idx ↦ w idx ≠ 0) ↦
      (⟨⟨(idx : ℕ) % n₁, Nat.mod_lt _ (NeZero.pos n₁)⟩,
        ⟨(idx : ℕ) / n₁, Nat.div_lt_of_lt_mul idx.2⟩⟩ : Σ _ : Fin n₁, Fin n₂)) ?_ ?_ ?_
  · intro idx hidx; simp only [mem_filter, mem_univ, true_and, mem_sigma] at hidx ⊢
    have hc := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff (idx : ℕ)) hw
    rw [coeff_codewordToPoly w idx, coeff_sum_fin_mul_comp,
      coeff_codewordToPoly (p _) ⟨(idx : ℕ) / n₁, Nat.div_lt_of_lt_mul idx.2⟩] at hc
    rwa [hc] at hidx
  · intro idx₁ _ idx₂ _ h; have h1 := congrArg (fun q : Σ _ : Fin n₁, Fin n₂ ↦ (q.1 : ℕ)) h
    have h2 := congrArg (fun q : Σ _ : Fin n₁, Fin n₂ ↦ (q.2 : ℕ)) h; dsimp only at h1 h2; ext
    rw [← Nat.mod_add_div' (idx₁ : ℕ) n₁, ← Nat.mod_add_div' (idx₂ : ℕ) n₁, h1, h2]
  · rintro ⟨r, k⟩ hrk; simp only [mem_sigma, mem_univ, mem_filter, true_and] at hrk
    have hlt : (r : ℕ) + n₁ * (k : ℕ) < n₁ * n₂ := by
      have : n₁ * ((k : ℕ) + 1) ≤ n₁ * n₂ := Nat.mul_le_mul_left n₁ k.2
      have : (r : ℕ) < n₁ := r.2; linarith
    refine ⟨⟨(r : ℕ) + n₁ * (k : ℕ), hlt⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hc := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff ((r : ℕ) + n₁ * (k : ℕ))) hw
      rw [coeff_codewordToPoly w ⟨(r : ℕ) + n₁ * (k : ℕ), hlt⟩, coeff_sum_fin_mul_comp,
        coeff_codewordToPoly (p _) ⟨_, Nat.div_lt_of_lt_mul hlt⟩] at hc
      have hr_eq : (⟨((r : ℕ) + n₁ * (k : ℕ)) % n₁, Nat.mod_lt _ (NeZero.pos n₁)⟩ : Fin n₁) = r :=
        Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2])
      have hk_eq : (⟨((r : ℕ) + n₁ * (k : ℕ)) / n₁, Nat.div_lt_of_lt_mul hlt⟩ : Fin n₂) = k :=
        Fin.ext (by dsimp only; rw [Nat.add_mul_div_left _ _ (NeZero.pos n₁),
          Nat.div_eq_of_lt r.2, zero_add])
      rw [hr_eq, hk_eq] at hc; rwa [hc]
    · refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
      · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      · dsimp only; rw [Nat.add_mul_div_left _ _ (NeZero.pos n₁), Nat.div_eq_of_lt r.2, zero_add]

private lemma polyToCodeword_mul_comp_hammingNorm {n₁ n₂ : ℕ} [NeZero n₁]
    (u : Fin n₁ → ZMod 2) (v : Fin n₂ → ZMod 2) :
    let wPoly := codewordToPoly u * (codewordToPoly v).comp (X ^ n₁)
    wPoly.degree < ((n₁ * n₂ : ℕ) : WithBot ℕ) ∧
      hammingNorm (polyToCodeword (n₁ * n₂) wPoly) = hammingNorm u * hammingNorm v := by
  intro wPoly
  let p : Fin n₁ → Fin n₂ → ZMod 2 := fun r j ↦ u r * v j
  have hp_poly : ∀ r : Fin n₁, codewordToPoly (p r) = C (u r) * codewordToPoly v := fun r ↦ by
    ext k; rw [coeff_C_mul]; by_cases hk : k < n₂
    · rw [coeff_codewordToPoly (p r) ⟨k, hk⟩, coeff_codewordToPoly v ⟨k, hk⟩]
    · rw [coeff_codewordToPoly_of_ge (p r) (not_lt.mp hk),
        coeff_codewordToPoly_of_ge v (not_lt.mp hk), mul_zero]
  have hw_eq : wPoly = ∑ r : Fin n₁, X ^ (r : ℕ) * (codewordToPoly (p r)).comp (X ^ n₁) := by
    dsimp only [wPoly]; rw [codewordToPoly_eq_sum u, sum_mul]; refine sum_congr rfl fun r _ ↦ ?_
    rw [hp_poly r, mul_comp, C_comp, ← C_mul_X_pow_eq_monomial, mul_comm (C (u r)), mul_assoc]
  have hdeg : wPoly.degree < ((n₁ * n₂ : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro m hm; rw [hw_eq, coeff_sum_fin_mul_comp]
    apply coeff_codewordToPoly_of_ge
    by_contra hlt; have hlt' : m / n₁ < n₂ := not_le.mp hlt
    have h1 : (m / n₁ + 1) * n₁ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ hlt'
    have h2 : (m / n₁ + 1) * n₁ = (m / n₁) * n₁ + n₁ := by ring
    have := Nat.mod_add_div' m n₁; have := Nat.mod_lt m (NeZero.pos n₁); rw [mul_comm n₁ n₂] at hm
    omega
  refine ⟨hdeg, (hammingNorm_sum_mul_comp _ p
    ((codewordToPoly_polyToCodeword_of_degree_lt hdeg).trans hw_eq)).trans ?_⟩
  have hrow : ∀ r : Fin n₁, hammingNorm (p r) = if u r ≠ 0 then hammingNorm v else 0 := fun r ↦ by
    split_ifs with hr
    · rw [hammingNorm, hammingNorm]; congr 1; ext j; simp [p, hr]
    · rw [hammingNorm, card_eq_zero, filter_eq_empty_iff]; intro j _; simp [p, not_ne_iff.mp hr]
  simp_rw [hrow, hammingNorm, card_filter, sum_mul]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private lemma map_eval_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    (p.map f).eval 1 = f (p.eval 1) := by simp [eval_map]

private lemma minOddLikeWeight_extended_upper {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    minOddLikeWeightWrt δ S.X (oddLikeDuadicCode₁ S δ) ≤
      minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂)) *
        minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) := by
  obtain ⟨u, huC₁, hu_odd, hu_wt⟩ := exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt
      (isOddLikeCodeWrt_oddLikeDuadicCode₁ hn₁ T (isPrimitiveRoot_pow_right_of_mul hn₂.pos hδ))
  obtain ⟨v, hvC₂, hv_odd, hv_wt⟩ := exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt
      (isOddLikeCodeWrt_oddLikeDuadicCode₁ hn₂ U (isPrimitiveRoot_pow_left_of_mul hn₁.pos hδ))
  obtain ⟨gS, f₁, e₁, _, _, hgS_code, _, _, hf₁_code, _, _, he₁_code, hgS_eq⟩ :=
    genPoly_extended_oddLikeDuadicCode₁ hn₁ hn₂ T U hU0 S hSS₁ hδ
  let wPoly := codewordToPoly u * (codewordToPoly v).comp (X ^ n₁)
  obtain ⟨hdeg, hnorm_w⟩ := polyToCodeword_mul_comp_hammingNorm u v
  let w := polyToCodeword (n₁ * n₂) wPoly
  have hw_poly : codewordToPoly w = wPoly := codewordToPoly_polyToCodeword_of_degree_lt hdeg
  have hwC : w ∈ oddLikeDuadicCode₁ S δ := by
    rw [hgS_code, mem_cyclicCodeOfGenPoly, hw_poly, hgS_eq]
    rw [hf₁_code, mem_cyclicCodeOfGenPoly] at huC₁
    rw [he₁_code, mem_cyclicCodeOfGenPoly] at hvC₂; rcases hvC₂ with ⟨q₂, hq₂⟩
    exact mul_dvd_mul huC₁ ⟨q₂.comp (X ^ n₁), by rw [hq₂, mul_comp]⟩
  have hw_odd : ¬ IsEvenLikeWrt δ S.X w := by
    rw [isEvenLikeWrt_def] at hu_odd hv_odd ⊢; push Not at hu_odd hv_odd ⊢
    obtain ⟨i₀, hi₀T, hi₀_ne⟩ := hu_odd; obtain ⟨u₀, hu₀U, hu₀_ne⟩ := hv_odd
    rw [hU0, mem_singleton] at hu₀U; subst hu₀U; rw [ZMod.val_zero, pow_zero] at hu₀_ne
    refine ⟨((i₀.val * n₂ : ℕ) : ZMod (n₁ * n₂)), hSX ▸ mem_image_of_mem _ hi₀T, ?_⟩
    have hpow1 : (δ ^ (i₀.val * n₂)) ^ n₁ = 1 := by
      rw [← pow_mul, (show i₀.val * n₂ * n₁ = (n₁ * n₂) * i₀.val by ring), pow_mul,
        hδ.pow_eq_one, one_pow]
    have hpow2 : δ ^ (i₀.val * n₂) = (δ ^ n₂) ^ i₀.val := by rw [← pow_mul, mul_comm i₀.val n₂]
    rw [hw_poly, val_natCast_mul_n₂, map_mul, aeval_comp, map_pow, aeval_X, hpow1, hpow2]
    exact mul_ne_zero hi₀_ne hu₀_ne
  rw [← hu_wt, ← hv_wt, ← hnorm_w]; exact minOddLikeWeightWrt_le hwC hw_odd

private lemma minOddLikeWeight_extended_lower {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂)) *
        minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) ≤
      minOddLikeWeightWrt δ S.X (oddLikeDuadicCode₁ S δ) := by
  obtain ⟨w, hwC, hw_odd, hw_wt⟩ := exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt
    (isOddLikeCodeWrt_oddLikeDuadicCode₁ (hn₁.mul hn₂) S hδ)
  obtain ⟨gS, f₁, e₁, _, _, hgS_code, _, _, hf₁_code, he₁_mon, _, he₁_code, hgS_eq⟩ :=
    genPoly_extended_oddLikeDuadicCode₁ hn₁ hn₂ T U hU0 S hSS₁ hδ
  have hwC_dvd := hwC; rw [hgS_code, mem_cyclicCodeOfGenPoly, hgS_eq] at hwC_dvd
  rcases hwC_dvd with ⟨q, hq⟩; let A : (ZMod 2)[X] := f₁ * q
  have hw_eq_A : codewordToPoly w = A * e₁.comp (X ^ n₁) := by dsimp only [A]; rw [hq]; ring
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_odd (h0 ▸ isEvenLikeWrt_zero δ S.X)
  have hAw_ne : codewordToPoly w ≠ 0 := fun h0 ↦
    hw_ne (codewordToPoly_injective (by simpa using h0))
  have he₁_comp_mon : (e₁.comp (X ^ n₁)).Monic :=
    he₁_mon.comp (monic_X_pow n₁) (by simp [NeZero.ne n₁])
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hw_eq_A; exact hAw_ne hw_eq_A
  have hA_deg : A.natDegree < n₁ * n₂ := by
    have hdeg_w := natDegree_codewordToPoly_lt w
    rw [hw_eq_A, natDegree_mul hA_ne he₁_comp_mon.ne_zero] at hdeg_w; omega
  let Q : Fin n₁ → (ZMod 2)[X] := fun r ↦ ∑ k ∈ range n₂, C (A.coeff ((r : ℕ) + n₁ * k)) * X ^ k
  let P : Fin n₁ → (ZMod 2)[X] := fun r ↦ Q r * e₁
  have hA_decomp : A = ∑ r : Fin n₁, X ^ (r : ℕ) * (Q r).comp (X ^ n₁) := by
    ext m; rw [coeff_sum_fin_mul_comp]; dsimp only [Q]; rw [coeff_finset_sum]
    by_cases hk : m / n₁ < n₂
    · rw [sum_eq_single (m / n₁)]
      · simp [Nat.mod_add_div]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (mem_range.mpr hk)).elim
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hA_deg _), sum_eq_zero]
      · intro j hj; have hne : m / n₁ ≠ j :=
          Nat.ne_of_gt (lt_of_lt_of_le (mem_range.mp hj) (not_lt.mp hk)); simp [hne]
      · have h1 : n₂ * n₁ ≤ (m / n₁) * n₁ := Nat.mul_le_mul_right n₁ (not_lt.mp hk)
        have := Nat.mod_add_div' m n₁; have := Nat.mod_lt m (NeZero.pos n₁); rw [mul_comm n₁ n₂]
        omega
  have hw_decomp : codewordToPoly w = ∑ r : Fin n₁, X ^ (r : ℕ) * (P r).comp (X ^ n₁) := by
    rw [hw_eq_A, hA_decomp, sum_mul]
    exact sum_congr rfl fun r _ ↦ by dsimp only [P]; rw [mul_comp, mul_assoc]
  have hP_coeff : ∀ (r : Fin n₁) (k : ℕ),
      (P r).coeff k = (codewordToPoly w).coeff ((r : ℕ) + n₁ * k) := fun r k ↦ by
    rw [hw_decomp, coeff_sum_fin_mul_comp]
    have hr_eq : (⟨((r : ℕ) + n₁ * k) % n₁, Nat.mod_lt _ (NeZero.pos n₁)⟩ : Fin n₁) = r :=
      Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2])
    have hk_eq : ((r : ℕ) + n₁ * k) / n₁ = k := by
      rw [Nat.add_mul_div_left _ _ (NeZero.pos n₁), Nat.div_eq_of_lt r.2, zero_add]
    rw [hr_eq, hk_eq]
  have hP_deg : ∀ r : Fin n₁, (P r).degree < (n₂ : WithBot ℕ) := fun r ↦ by
    rw [degree_lt_iff_coeff_zero]; intro k hk; rw [hP_coeff r k]
    apply coeff_codewordToPoly_of_ge w; have := Nat.mul_le_mul_left n₁ hk; omega
  let p : Fin n₁ → (Fin n₂ → ZMod 2) := fun r ↦ polyToCodeword n₂ (P r)
  have hp_poly : ∀ r : Fin n₁, codewordToPoly (p r) = P r := fun r ↦
    codewordToPoly_polyToCodeword_of_degree_lt (hP_deg r)
  have hp_mem : ∀ r : Fin n₁, p r ∈ oddLikeDuadicCode₁ U (δ ^ n₁) := fun r ↦ by
    rw [he₁_code, mem_cyclicCodeOfGenPoly, hp_poly]; exact dvd_mul_left e₁ (Q r)
  have hnorm_sum := hammingNorm_sum_mul_comp w p
    (hw_decomp.trans (sum_congr rfl fun r _ ↦ by rw [hp_poly]))
  let wT : Fin n₁ → ZMod 2 := fun r ↦ (P r).eval 1
  have haev_wT : ∀ s : ZMod n₁, aeval ((δ ^ n₂) ^ s.val) (codewordToPoly wT) =
      aeval (δ ^ ((s.val * n₂ : ℕ) : ZMod (n₁ * n₂)).val) (codewordToPoly w) := fun s ↦ by
    rw [val_natCast_mul_n₂, pow_mul, hw_decomp, map_sum, aeval_codewordToPoly]
    refine sum_congr rfl fun r _ ↦ ?_
    have hpow1 : (((δ ^ s.val) ^ n₂) ^ n₁) = 1 := by
      have hexp : s.val * (n₂ * n₁) = (n₁ * n₂) * s.val := by ring
      rw [← pow_mul, ← pow_mul, hexp, pow_mul, hδ.pow_eq_one, one_pow]
    have hpow2 : ((δ ^ s.val) ^ n₂) ^ (r : ℕ) = (δ ^ n₂) ^ (s.val * (r : ℕ)) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [map_mul, map_pow, aeval_X, aeval_comp, map_pow, aeval_X, hpow1, hpow2, aeval_def,
      ← eval_map, map_eval_one]; dsimp only [wT]; ring
  have hwT_mem : wT ∈ oddLikeDuadicCode₁ T (δ ^ n₂) := by
    rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hwC ⊢; intro s hsT; rw [haev_wT]
    exact hwC _ (hSS₁ ▸ (mem_union_left _ (mem_image_of_mem _ hsT)))
  have hwT_odd : ¬ IsEvenLikeWrt (δ ^ n₂) T.X wT := by
    rw [isEvenLikeWrt_def] at hw_odd ⊢; push Not at hw_odd ⊢
    obtain ⟨t, htS, ht_ne⟩ := hw_odd; rw [hSX, mem_extendedSplittingX_iff] at htS
    rcases htS with ⟨s₀, hs₀T, rfl⟩; exact ⟨s₀, hs₀T, by rw [haev_wT]; exact ht_ne⟩
  have hterm_ge : ∀ r : Fin n₁,
      (if wT r ≠ 0 then minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) else 0) ≤
        hammingNorm (p r) := fun r ↦ by
    split_ifs with hr
    · refine minOddLikeWeightWrt_le (hp_mem r) ?_; rw [isEvenLikeWrt_def]; push Not
      refine ⟨0, hU0 ▸ mem_singleton_self 0, ?_⟩
      rw [ZMod.val_zero, pow_zero, hp_poly r, aeval_def, ← eval_map, map_eval_one]
      exact fun h0 ↦ hr ((algebraMap (ZMod 2) E).injective (by simpa using h0))
    · exact Nat.zero_le _
  rw [← hw_wt, hnorm_sum]
  calc minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂)) *
        minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁))
    _ ≤ hammingNorm wT * minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) :=
        Nat.mul_le_mul_right _ (minOddLikeWeightWrt_le hwT_mem hwT_odd)
    _ = ∑ r : Fin n₁, (if wT r ≠ 0 then
          minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) else 0) := by
        rw [hammingNorm, card_filter, sum_mul]; exact sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    _ ≤ ∑ r : Fin n₁, hammingNorm (p r) := sum_le_sum fun r _ ↦ hterm_ge r

/-- Exact multiplicative identity `d_o(C) = d_o(C₁) * d_o(C₂)` for odd-like binary duadic codes
from an extended splitting with `U.X = {0}`. -/
theorem minOddLikeWeight_extended_eq {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    minOddLikeWeightWrt δ S.X (oddLikeDuadicCode₁ S δ) =
      minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂)) *
        minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) :=
  le_antisymm (minOddLikeWeight_extended_upper hn₁ hn₂ T U hU0 S hSX hSS₁ hδ)
    (minOddLikeWeight_extended_lower hn₁ hn₂ T U hU0 S hSX hSS₁ hδ)

private lemma minOddLikeWeightWrt_duadic_eq_relMinWeight {n : ℕ} [NeZero n]
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E] (δ : E) :
    minOddLikeWeightWrt δ sp.X (oddLikeDuadicCode₁ sp δ) =
      relMinWeight (oddLikeDuadicCode₁ sp δ : Set (Fin n → ZMod 2))
        (evenLikeDuadicCode₁ sp δ : Set (Fin n → ZMod 2)) := by
  rw [oddLikeDuadicCode₁_def, evenLikeDuadicCode₁_def, minOddLikeWeightWrt_eq_sInf_sdiff,
    relMinWeight_def]; simp only [SetLike.mem_coe]

/-- **Theorem 4.2**: for odd `n₁, n₂` and odd-like binary duadic codes
`C, C₁, C₂` of lengths `n₁ * n₂, n₁, n₂` constructed via an extended splitting with `U.X = {0}`,
`d_o(C₁) * d(C₂) ≤ d_o(C) ≤ d_o(C₁) * d_o(C₂)`. -/
theorem minOddLikeWeight_extended_bounds {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    let C := oddLikeDuadicCode₁ S δ; let C₁ := oddLikeDuadicCode₁ T (δ ^ n₂)
    let C₂ := oddLikeDuadicCode₁ U (δ ^ n₁)
    minOddLikeWeightWrt (δ ^ n₂) T.X C₁ * Set.hammingMinDist (C₂ : Set (Fin n₂ → ZMod 2)) ≤
        minOddLikeWeightWrt δ S.X C ∧
      minOddLikeWeightWrt δ S.X C ≤
        minOddLikeWeightWrt (δ ^ n₂) T.X C₁ * minOddLikeWeightWrt (δ ^ n₁) U.X C₂ := by
  intro C C₁ C₂
  have hδ₁ := isPrimitiveRoot_pow_left_of_mul hn₁.pos hδ
  have heq := minOddLikeWeight_extended_eq hn₁ hn₂ T U hU0 S hSX hSS₁ hδ
  have hdist_le :=
    hammingMinDist_le_relMinWeight (evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ hn₂ U hδ₁)
  rw [← minOddLikeWeightWrt_duadic_eq_relMinWeight U (δ ^ n₁)] at hdist_le
  exact ⟨heq ▸ Nat.mul_le_mul_left _ hdist_le, le_of_eq heq⟩

/-- **Theorem 4.2 & Corollary 2**: whenever `d(C₂) = d_o(C₂)` (for instance when `C₂` is a quadratic
residue code), `d_o(C) = d_o(C₁) * d_o(C₂)`. -/
theorem minOddLikeWeight_extended_eq_of_hammingMinDist_eq {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (S : TwoSplitting (n₁ * n₂))
    (hSX : S.X = extendedSplittingX n₁ n₂ T.X)
    (hSS₁ : S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂))
    (_hQR : Set.hammingMinDist (oddLikeDuadicCode₁ U (δ ^ n₁) : Set (Fin n₂ → ZMod 2)) =
      minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁))) :
    minOddLikeWeightWrt δ S.X (oddLikeDuadicCode₁ S δ) =
      minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂)) *
        minOddLikeWeightWrt (δ ^ n₁) U.X (oddLikeDuadicCode₁ U (δ ^ n₁)) :=
  minOddLikeWeight_extended_eq hn₁ hn₂ T U hU0 S hSX hSS₁ hδ


end Papers.arxiv_2407_07753

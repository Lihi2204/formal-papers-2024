module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.RackReflections

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Dihedral Quandles and Idempotent Left Non-Degenerate Solutions

This module formalizes the concluding examples and proposition of Section 2 of Andrea Albano,
Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter
equation* (`arXiv:2405.19105`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2405.19105».dihedralAffineHom`,
  `Papers.«arxiv-2405.19105».mem_reflectionSet_leftShelfSol_dihedral_iff`,
  `Papers.«arxiv-2405.19105».bijReflectionSet_leftShelfSol_dihedral_cases`,
  `Papers.«arxiv-2405.19105».card_bijReflectionSet_leftShelfSol_dihedral`: classification and
  $\gcd(n, 4)$ cardinality of bijective reflections on `Quandle.Dihedral n` (`ex:dihedral`).
- `Papers.«arxiv-2405.19105».dihedralThreeInvolutiveAut`,
  `Papers.«arxiv-2405.19105».not_isReflection_dihedralThreeInvolutiveAut`: counterexample to the
  converse of `cor:refl_bilnd`-1 (`red-contrex`).
- `Papers.«arxiv-2405.19105».isReflection_iff_idem_of_isIdempotent_isLeftNondegenerate`,
  `Papers.«arxiv-2405.19105».isReflection_and_isRhoInvariant_iff_eq_id_of_idempotent`:
  idempotent left non-degenerate solution characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Dihedral Quandles (`ex:dihedral`, `red-contrex`) and Idempotent Solutions -/

section DihedralAndIdempotent

private theorem zmod_intCast_surjective' (n : ℕ) (x : ZMod n) :
    ∃ k : ℤ, (k : ZMod n) = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ m => exact ⟨(x.val : ℤ), by simp⟩

/-- Affine endomorphism $f_{b, a}(x) = b + ax$ of the dihedral quandle `Quandle.Dihedral n`. -/
def dihedralAffineHom (n : ℕ) (b a : ZMod n) :
    Quandle.Dihedral n →◃ Quandle.Dihedral n where
  toFun x := .ofZMod (b + a * x.toZMod)
  map_act' {x y} := Quandle.Dihedral.ext <| by
    simp only [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_act]
    ring

lemma dihedralAffineHom_def (n : ℕ) (b a : ZMod n) :
    dihedralAffineHom n b a =
      ⟨fun x ↦ .ofZMod (b + a * x.toZMod), fun {x y} ↦ Quandle.Dihedral.ext <| by
        simp only [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_act]
        ring⟩ := rfl

@[simp, grind =] lemma dihedralAffineHom_apply (n : ℕ) (b a : ZMod n) (x : Quandle.Dihedral n) :
    dihedralAffineHom n b a x = .ofZMod (b + a * x.toZMod) := rfl

@[simp, grind =] lemma toZMod_dihedralAffineHom (n : ℕ) (b a : ZMod n)
    (x : Quandle.Dihedral n) :
    (dihedralAffineHom n b a x).toZMod = b + a * x.toZMod := rfl

theorem dihedralAffineHom_coe_injective (n : ℕ) :
    Function.Injective (fun p : ZMod n × ZMod n ↦ (dihedralAffineHom n p.1 p.2 :
      Quandle.Dihedral n → Quandle.Dihedral n)) := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  have h0 := congrArg Quandle.Dihedral.toZMod (congrFun h (.ofZMod 0))
  have h1 := congrArg Quandle.Dihedral.toZMod (congrFun h (.ofZMod 1))
  simp only [toZMod_dihedralAffineHom, Quandle.Dihedral.toZMod_ofZMod, mul_zero, add_zero,
    mul_one] at h0 h1
  subst h0
  exact Prod.ext rfl (add_left_cancel h1)

/-- Every shelf endomorphism of `Quandle.Dihedral n` (for all `n : ℕ`, including `n = 0`) is an
affine transformation $x \mapsto b + a x$ (`\label{ex:dihedral}`). -/
theorem dihedral_shelfHom_iff_affine (n : ℕ) (f : Quandle.Dihedral n →◃ Quandle.Dihedral n) :
    ∃ a b : ZMod n, ∀ x : ZMod n, (f (.ofZMod x)).toZMod = b + a * x := by
  let g : ZMod n → ZMod n := fun x ↦ (f (.ofZMod x)).toZMod
  let b : ZMod n := g 0
  let a : ZMod n := g 1 - g 0
  have hg_act : ∀ x y : ZMod n, g (2 * x - y) = 2 * g x - g y := fun x y ↦ by
    have h := congrArg Quandle.Dihedral.toZMod
      (f.map_act (x := Quandle.Dihedral.ofZMod x) (y := Quandle.Dihedral.ofZMod y))
    simpa only [Quandle.Dihedral.ofZMod_act, Quandle.Dihedral.toZMod_act] using h
  have hcast : ∀ k : ℤ,
      g (k : ZMod n) = b + a * (k : ZMod n) ∧
        g (((k + 1 : ℤ) : ZMod n)) = b + a * ((k + 1 : ℤ) : ZMod n) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one]
      exact ⟨rfl, by change g 1 = g 0 + (g 1 - g 0); ring⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : (((i : ℤ) + 1 + 1 : ℤ) : ZMod n) =
          2 * (((i : ℤ) + 1 : ℤ) : ZMod n) - ((i : ℤ) : ZMod n) := by push_cast; ring
      rw [h2, hg_act, ih.2, ih.1]; push_cast; ring
    | pred i ih =>
      refine ⟨?_, by simpa only [sub_add_cancel] using ih.1⟩
      have h2 : ((-(i : ℤ) - 1 : ℤ) : ZMod n) =
          2 * ((-(i : ℤ) : ℤ) : ZMod n) - (((-(i : ℤ) + 1 : ℤ) : ZMod n)) := by push_cast; ring
      rw [h2, hg_act, ih.1, ih.2]; push_cast; ring
  refine ⟨a, b, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := zmod_intCast_surjective' n x
  exact (hcast k).1

/-- Bundled `ShelfHom` version of `dihedral_shelfHom_iff_affine`. -/
theorem dihedral_shelfHom_eq_affine (n : ℕ) (f : Quandle.Dihedral n →◃ Quandle.Dihedral n) :
    ∃ a b : ZMod n, f = dihedralAffineHom n b a := by
  obtain ⟨a, b, hab⟩ := dihedral_shelfHom_iff_affine n f
  refine ⟨a, b, DFunLike.ext f (dihedralAffineHom n b a) fun x ↦ Quandle.Dihedral.ext ?_⟩
  simpa only [toZMod_dihedralAffineHom, Quandle.Dihedral.ofZMod_toZMod] using hab x.toZMod

/-- Reflection criterion for affine endomorphisms of `Quandle.Dihedral n` (`\label{ex:dihedral}`):
$f_{b, a} \in \mathcal{K}(\mathbb{Z}_n, r_\triangleright)$ iff $2ab = 0$ and $2a(a - 1) = 0$. -/
theorem mem_reflectionSet_leftShelfSol_dihedralAffineHom_iff (n : ℕ) (b a : ZMod n) :
    (dihedralAffineHom n b a : Quandle.Dihedral n → Quandle.Dihedral n) ∈
        reflectionSet (leftShelfSol (Quandle.Dihedral n)) ↔
      2 * a * b = 0 ∧ 2 * a * (a - 1) = 0 := by
  rw [mem_reflectionSet_iff, isReflection_leftShelfSol_shelfHom_iff]
  constructor
  · intro h
    have h0 := congrArg Quandle.Dihedral.toZMod
      (DFunLike.congr_fun (h (.ofZMod 0)) (.ofZMod 0))
    have h1 := congrArg Quandle.Dihedral.toZMod
      (DFunLike.congr_fun (h (.ofZMod 1)) (.ofZMod 0))
    simp only [shelfHom_mul_apply, leftMul_apply, Quandle.Dihedral.ofZMod_act,
      dihedralAffineHom_apply, Quandle.Dihedral.toZMod_ofZMod] at h0 h1
    have hab : 2 * a * b = 0 := by
      have h0' : 2 * a * b =
          (b + a * (2 * (b + a * 0) - 0)) - (b + a * (2 * 0 - 0)) := by ring
      rwa [← h0, sub_self] at h0'
    refine ⟨hab, ?_⟩
    have h1' : 2 * a * (a - 1) =
        (b + a * (2 * (b + a * 1) - 0)) - (b + a * (2 * 1 - 0)) - 2 * a * b := by ring
    rwa [← h1, sub_self, hab, sub_zero] at h1'
  · rintro ⟨hab, ha⟩ x
    ext y
    change b + a * (2 * x.toZMod - y.toZMod) = b + a * (2 * (b + a * x.toZMod) - y.toZMod)
    calc b + a * (2 * x.toZMod - y.toZMod)
        = b + a * (2 * x.toZMod - y.toZMod) + (2 * a * (a - 1) * x.toZMod + 2 * a * b) := by
          rw [ha, hab]; ring
      _ = b + a * (2 * (b + a * x.toZMod) - y.toZMod) := by ring

/-- Complete characterization of reflections for `leftShelfSol (Quandle.Dihedral n)` for all
`n : ℕ` (`\label{ex:dihedral}`). -/
theorem mem_reflectionSet_leftShelfSol_dihedral_iff (n : ℕ)
    (κ : Quandle.Dihedral n → Quandle.Dihedral n) :
    κ ∈ reflectionSet (leftShelfSol (Quandle.Dihedral n)) ↔
      ∃ a b : ZMod n, κ = dihedralAffineHom n b a ∧ 2 * a * b = 0 ∧ 2 * a * (a - 1) = 0 := by
  rw [mem_reflectionSet_iff, isReflection_leftShelfSol_rack_iff]
  constructor
  · rintro ⟨f, rfl, hmul⟩
    obtain ⟨a, b, rfl⟩ := dihedral_shelfHom_eq_affine n f
    exact ⟨a, b, rfl, (mem_reflectionSet_leftShelfSol_dihedralAffineHom_iff n b a).mp
      ((isReflection_leftShelfSol_shelfHom_iff _).mpr hmul)⟩
  · rintro ⟨a, b, rfl, hab, ha⟩
    exact ⟨dihedralAffineHom n b a, rfl, (isReflection_leftShelfSol_shelfHom_iff _).mp
      ((mem_reflectionSet_leftShelfSol_dihedralAffineHom_iff n b a).mpr ⟨hab, ha⟩)⟩

/-- For `Quandle.Dihedral 0`, the only reflections of `leftShelfSol` are `id` and constant maps
(`\label{ex:dihedral}`). -/
theorem mem_reflectionSet_leftShelfSol_dihedral_zero_iff
    (κ : Quandle.Dihedral 0 → Quandle.Dihedral 0) :
    κ ∈ reflectionSet (leftShelfSol (Quandle.Dihedral 0)) ↔
      κ = id ∨ ∃ c : Quandle.Dihedral 0, κ = fun _ ↦ c := by
  constructor
  · rw [mem_reflectionSet_leftShelfSol_dihedral_iff]
    rintro ⟨a, b, rfl, hab, ha⟩
    have h2 : (2 : ZMod 0) ≠ 0 := by decide
    rcases mul_eq_zero.mp ha with h2a | h1
    · obtain rfl : a = 0 := (mul_eq_zero.mp h2a).resolve_left h2
      exact Or.inr ⟨.ofZMod b, funext fun _ ↦ by simp⟩
    · obtain rfl : a = 1 := sub_eq_zero.mp h1
      obtain rfl : b = 0 := (mul_eq_zero.mp (by simpa using hab)).resolve_left h2
      exact Or.inl (funext fun _ ↦ by simp)
  · rintro (rfl | ⟨c, rfl⟩)
    · exact isReflection_id _
    · exact mem_reflectionSet_leftShelfSol_const c

/-- An affine endomorphism `dihedralAffineHom n b a` is bijective iff `a` is a unit in `ZMod n`. -/
theorem bijective_dihedralAffineHom_iff (n : ℕ) (b a : ZMod n) :
    Function.Bijective (dihedralAffineHom n b a) ↔ IsUnit a := by
  constructor
  · intro hbij
    obtain ⟨x, hx⟩ := hbij.2 (.ofZMod (b + 1))
    have hx' := congrArg Quandle.Dihedral.toZMod hx
    simp only [toZMod_dihedralAffineHom, Quandle.Dihedral.toZMod_ofZMod] at hx'
    exact ⟨⟨a, x.toZMod, add_left_cancel hx', by rw [mul_comm]; exact add_left_cancel hx'⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ .ofZMod (↑u⁻¹ * (y.toZMod - b)), ?_, ?_⟩
    · intro x; apply Quandle.Dihedral.ext; simp [← mul_assoc]
    · intro y; apply Quandle.Dihedral.ext; simp [← mul_assoc]

/-- Characterization of bijective reflections of `leftShelfSol (Quandle.Dihedral n)` for all
`n : ℕ` (`\label{ex:dihedral}`). -/
theorem mem_bijReflectionSet_leftShelfSol_dihedral_iff (n : ℕ)
    (κ : Quandle.Dihedral n → Quandle.Dihedral n) :
    κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n)) ↔
      ∃ a b : ZMod n,
        κ = dihedralAffineHom n b a ∧ IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0 := by
  rw [mem_bijReflectionSet_iff, ← mem_reflectionSet_iff,
    mem_reflectionSet_leftShelfSol_dihedral_iff]
  constructor
  · rintro ⟨⟨a, b, rfl, hab, ha⟩, hbij⟩
    have hua : IsUnit a := (bijective_dihedralAffineHom_iff n b a).mp hbij
    exact ⟨a, b, rfl, hua,
      hua.mul_left_cancel (by simpa only [mul_zero] using show a * (2 * b) = 0 by rw [← hab]; ring),
      hua.mul_left_cancel
        (by simpa only [mul_zero] using show a * (2 * (a - 1)) = 0 by rw [← ha]; ring)⟩
  · rintro ⟨a, b, rfl, hua, hb, ha⟩
    refine ⟨⟨a, b, rfl, ?_, ?_⟩, (bijective_dihedralAffineHom_iff n b a).mpr hua⟩
    · calc 2 * a * b = a * (2 * b) := by ring
        _ = 0 := by rw [hb, mul_zero]
    · calc 2 * a * (a - 1) = a * (2 * (a - 1)) := by ring
        _ = 0 := by rw [ha, mul_zero]

private lemma gcd_four_cases (n : ℕ) :
    Nat.gcd n 4 = 1 ∨ Nat.gcd n 4 = 2 ∨ Nat.gcd n 4 = 4 := by
  have h4 : ∀ d ≤ 4, d ∣ 4 → d = 1 ∨ d = 2 ∨ d = 4 := by decide
  exact h4 _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 4)) (Nat.gcd_dvd_right n 4)

private lemma zmod_two_mul_eq_zero_of_even {n : ℕ} [NeZero n] (hdvd : 2 ∣ n) (x : ZMod n) :
    (2 : ZMod n) * x = 0 ↔ x = 0 ∨ x = ((n / 2 : ℕ) : ZMod n) := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 0 < m := by have := NeZero.pos (2 * m); omega
  rw [Nat.mul_div_right m (by decide)]
  have hcast : (2 : ZMod (2 * m)) * x = ((2 * x.val : ℕ) : ZMod (2 * m)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left (by decide)]
  constructor
  · rintro ⟨q, hq⟩
    have hxlt : x.val < m * 2 := by simpa only [Nat.mul_comm 2 m] using ZMod.val_lt x
    have hlt : m * q < m * 2 := hq ▸ hxlt
    have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; rw [← ZMod.natCast_zmod_val x, hq, mul_zero, Nat.cast_zero]
    · right; rw [← ZMod.natCast_zmod_val x, hq, mul_one]
  · rintro (rfl | rfl)
    · simp
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_half_ne_zero {n : ℕ} [NeZero n] (hdvd : 2 ∣ n) :
    ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 0 < m := by have := NeZero.pos (2 * m); omega
  rw [Nat.mul_div_right m (by decide), ne_eq, ZMod.natCast_eq_zero_iff]
  intro h
  have hle := Nat.le_of_dvd hm h
  omega

/-- Parameter classification of `IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0` (`Nat.gcd n 4 = 1`). -/
theorem dihedral_bijRefl_params_gcd_one {n : ℕ} (hgcd : Nat.gcd n 4 = 1)
    (b a : ZMod n) :
    (IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0) ↔ b = 0 ∧ a = 1 := by
  have hcop : Nat.Coprime 2 n :=
    Nat.coprime_comm.mp (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 4) hgcd)
  have hu2 : IsUnit (2 : ZMod n) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 hcop).isUnit
  constructor
  · rintro ⟨_, hb, ha⟩
    exact ⟨hu2.mul_left_cancel (by simpa using hb),
      sub_eq_zero.mp (hu2.mul_left_cancel (by simpa using ha))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨isUnit_one, by simp, by simp⟩

/-- Parameter classification of `IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0` (`Nat.gcd n 4 = 2`). -/
theorem dihedral_bijRefl_params_gcd_two {n : ℕ} [NeZero n] (hgcd : Nat.gcd n 4 = 2)
    (b a : ZMod n) :
    (IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0) ↔
      (b = 0 ∨ b = ((n / 2 : ℕ) : ZMod n)) ∧ a = 1 := by
  have hdvd2 : 2 ∣ n := hgcd ▸ Nat.gcd_dvd_left n 4
  have hnot4 : ¬ 4 ∣ n := fun h4 ↦ by have : 4 ∣ Nat.gcd n 4 := Nat.dvd_gcd h4 dvd_rfl; omega
  constructor
  · rintro ⟨hua, hb, ha⟩
    rw [zmod_two_mul_eq_zero_of_even hdvd2] at hb ha
    refine ⟨hb, ?_⟩
    rcases ha with ha0 | ham
    · exact sub_eq_zero.mp ha0
    · exfalso
      have ha_eq : a = ((n / 2 : ℕ) : ZMod n) + 1 := eq_add_of_sub_eq ham
      rcases hdvd2 with ⟨m, rfl⟩
      have hdiv : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
      have hmodd : ¬ 2 ∣ m := fun ⟨t, ht⟩ ↦ hnot4 ⟨t, by omega⟩
      obtain ⟨t, ht⟩ : 2 ∣ m + 1 := by omega
      have hzero : (m : ZMod (2 * m)) * a = 0 := by
        rw [ha_eq, hdiv]
        norm_cast
        rw [ht, ZMod.natCast_eq_zero_iff]
        exact ⟨t, by ring⟩
      have hm0 : (m : ZMod (2 * m)) = 0 := hua.mul_right_cancel (hzero.trans (zero_mul a).symm)
      exact zmod_half_ne_zero ⟨m, rfl⟩ (by simpa [hdiv] using hm0)
  · rintro ⟨hb, rfl⟩
    exact ⟨isUnit_one, (zmod_two_mul_eq_zero_of_even hdvd2 b).mpr hb, by simp⟩

/-- Parameter classification of `IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0` (`Nat.gcd n 4 = 4`). -/
theorem dihedral_bijRefl_params_gcd_four {n : ℕ} [NeZero n] (hgcd : Nat.gcd n 4 = 4)
    (b a : ZMod n) :
    (IsUnit a ∧ 2 * b = 0 ∧ 2 * (a - 1) = 0) ↔
      (b = 0 ∨ b = ((n / 2 : ℕ) : ZMod n)) ∧
      (a = 1 ∨ a = ((n / 2 : ℕ) : ZMod n) + 1) := by
  have hdvd4 : 4 ∣ n := hgcd ▸ Nat.gcd_dvd_left n 4
  have hdvd2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) hdvd4
  constructor
  · rintro ⟨_, hb, ha⟩
    rw [zmod_two_mul_eq_zero_of_even hdvd2] at hb ha
    exact ⟨hb, ha.imp sub_eq_zero.mp eq_add_of_sub_eq⟩
  · rintro ⟨hb, ha⟩
    have ha2 : 2 * (a - 1) = 0 := by
      rw [zmod_two_mul_eq_zero_of_even hdvd2]
      rcases ha with rfl | rfl <;> [exact Or.inl (by ring); exact Or.inr (by simp)]
    refine ⟨?_, (zmod_two_mul_eq_zero_of_even hdvd2 b).mpr hb, ha2⟩
    rcases ha with rfl | rfl
    · exact isUnit_one
    · rcases hdvd4 with ⟨k, rfl⟩
      have hsq : (((4 * k / 2 : ℕ) : ZMod (4 * k)) + 1) *
          (((4 * k / 2 : ℕ) : ZMod (4 * k)) + 1) = 1 := by
        rw [show 4 * k / 2 = 2 * k by omega]
        have hzero : ((4 * k * k + 4 * k : ℕ) : ZMod (4 * k)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k + 1, by ring⟩
        calc (((2 * k : ℕ) : ZMod (4 * k)) + 1) * (((2 * k : ℕ) : ZMod (4 * k)) + 1)
            = ((4 * k * k + 4 * k : ℕ) : ZMod (4 * k)) + 1 := by push_cast; ring
          _ = 1 := by rw [hzero, zero_add]
      exact ⟨⟨_, _, hsq, hsq⟩, rfl⟩

/-- Explicit three-case classification of bijective reflections of
`leftShelfSol (Quandle.Dihedral n)` for `[NeZero n]` (`\label{ex:dihedral}`). -/
theorem bijReflectionSet_leftShelfSol_dihedral_cases (n : ℕ) [NeZero n]
    (κ : Quandle.Dihedral n → Quandle.Dihedral n) :
    κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n)) ↔
      (Nat.gcd n 4 = 1 ∧ κ = id) ∨
      (Nat.gcd n 4 = 2 ∧
        (κ = id ∨ κ = dihedralAffineHom n ((n / 2 : ℕ) : ZMod n) 1)) ∨
      (Nat.gcd n 4 = 4 ∧
        (κ = id ∨
         κ = dihedralAffineHom n 0 (((n / 2 : ℕ) : ZMod n) + 1) ∨
         κ = dihedralAffineHom n ((n / 2 : ℕ) : ZMod n) 1 ∨
         κ = dihedralAffineHom n ((n / 2 : ℕ) : ZMod n) (((n / 2 : ℕ) : ZMod n) + 1))) := by
  have hid_eq : (id : Quandle.Dihedral n → Quandle.Dihedral n) = dihedralAffineHom n 0 1 := by
    funext x; ext; simp
  rw [mem_bijReflectionSet_leftShelfSol_dihedral_iff]
  rcases gcd_four_cases n with h1 | h2 | h4
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, hua, hb, ha⟩
      obtain ⟨rfl, rfl⟩ := (dihedral_bijRefl_params_gcd_one h1 b a).mp ⟨hua, hb, ha⟩
      exact Or.inl ⟨h1, hid_eq.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨h4, _⟩) <;> try omega
      exact ⟨1, 0, hid_eq, isUnit_one, by simp, by simp⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, hua, hb, ha⟩
      obtain ⟨hb', rfl⟩ := (dihedral_bijRefl_params_gcd_two h2 b a).mp ⟨hua, hb, ha⟩
      exact Or.inr (Or.inl ⟨h2, hb'.imp (fun h ↦ by rw [h, hid_eq]) (fun h ↦ by rw [h])⟩)
    · rintro (⟨h1, _⟩ | ⟨_, hmem⟩ | ⟨h4, _⟩) <;> try omega
      rcases hmem with rfl | rfl
      · exact ⟨1, 0, hid_eq, isUnit_one, by simp, by simp⟩
      · exact ⟨1, _, rfl, (dihedral_bijRefl_params_gcd_two h2 _ 1).mpr ⟨Or.inr rfl, rfl⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, hua, hb, ha⟩
      obtain ⟨hb', ha'⟩ := (dihedral_bijRefl_params_gcd_four h4 b a).mp ⟨hua, hb, ha⟩
      refine Or.inr (Or.inr ⟨h4, ?_⟩)
      rcases hb' with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact Or.inl hid_eq.symm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hmem⟩) <;> try omega
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, hid_eq, isUnit_one, by simp, by simp⟩
      · exact ⟨_, 0, rfl, (dihedral_bijRefl_params_gcd_four h4 0 _).mpr ⟨Or.inl rfl, Or.inr rfl⟩⟩
      · exact ⟨1, _, rfl, (dihedral_bijRefl_params_gcd_four h4 _ 1).mpr ⟨Or.inr rfl, Or.inl rfl⟩⟩
      · exact ⟨_, _, rfl, (dihedral_bijRefl_params_gcd_four h4 _ _).mpr ⟨Or.inr rfl, Or.inr rfl⟩⟩

/-- Every bijective reflection of `leftShelfSol (Quandle.Dihedral n)` is involutive for all
`n : ℕ` (`\label{ex:dihedral}`). -/
theorem involutive_of_mem_bijReflectionSet_leftShelfSol_dihedral (n : ℕ)
    {κ : Quandle.Dihedral n → Quandle.Dihedral n}
    (hκ : κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n))) :
    Function.Involutive κ := by
  obtain ⟨a, b, rfl, hua, hb, ha⟩ := (mem_bijReflectionSet_leftShelfSol_dihedral_iff n κ).mp hκ
  have hsq : a * a = 1 ∧ b * (a + 1) = 0 := by
    cases n with
    | zero =>
      have h2 : (2 : ZMod 0) ≠ 0 := by decide
      have ha1 : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h2)
      have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_left h2
      simp [ha1, hb0]
    | succ m =>
      rcases gcd_four_cases (m + 1) with h1 | h2 | h4
      · obtain ⟨rfl, rfl⟩ := (dihedral_bijRefl_params_gcd_one h1 b a).mp ⟨hua, hb, ha⟩
        simp
      · obtain ⟨_, rfl⟩ := (dihedral_bijRefl_params_gcd_two h2 b a).mp ⟨hua, hb, ha⟩
        refine ⟨mul_one 1, ?_⟩
        calc b * (1 + 1) = 2 * b := by ring
          _ = 0 := hb
      · have hdvd4 : 4 ∣ m + 1 := h4 ▸ Nat.gcd_dvd_left (m + 1) 4
        obtain ⟨hb', ha'⟩ := (dihedral_bijRefl_params_gcd_four h4 b a).mp ⟨hua, hb, ha⟩
        rcases hdvd4 with ⟨k, hk⟩
        have hdiv : (m + 1) / 2 = 2 * k := by omega
        let h : ZMod (m + 1) := ((2 * k : ℕ) : ZMod (m + 1))
        have h2k_sq : h * h = 0 := by
          dsimp only [h]; norm_cast; rw [ZMod.natCast_eq_zero_iff]; exact ⟨k, by rw [hk]; ring⟩
        have h2k_two : 2 * h = 0 := by
          dsimp only [h]; norm_cast; rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by rw [hk]; ring⟩
        rw [hdiv] at hb' ha'
        have haa : (h + 1) * (h + 1) = 1 := by
          calc (h + 1) * (h + 1) = h * h + 2 * h + 1 := by ring
            _ = 1 := by rw [h2k_sq, h2k_two]; ring
        have hbh : h * (h + 1 + 1) = 0 := by
          calc h * (h + 1 + 1) = h * h + 2 * h := by ring
            _ = 0 := by rw [h2k_sq, h2k_two]; ring
        have hb1 : h * (1 + 1) = 0 := by
          calc h * (1 + 1) = 2 * h := by ring
            _ = 0 := h2k_two
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact ⟨by ring, by ring⟩
        · exact ⟨by ring, hb1⟩
        · exact ⟨haa, by ring⟩
        · exact ⟨haa, hbh⟩
  intro x
  apply Quandle.Dihedral.ext
  simp only [toZMod_dihedralAffineHom]
  calc b + a * (b + a * x.toZMod)
      = b * (a + 1) + (a * a) * x.toZMod := by ring
    _ = x.toZMod := by rw [hsq.2, hsq.1, zero_add, one_mul]

private noncomputable def dihedralBijEquivParams (n : ℕ) :
    {κ : Quandle.Dihedral n → Quandle.Dihedral n //
        κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n))} ≃
      {p : ZMod n × ZMod n // IsUnit p.2 ∧ 2 * p.1 = 0 ∧ 2 * (p.2 - 1) = 0} where
  toFun x :=
    let h := (mem_bijReflectionSet_leftShelfSol_dihedral_iff n x.1).mp x.2
    ⟨(h.choose_spec.choose, h.choose),
      h.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.2.2.1,
      h.choose_spec.choose_spec.2.2.2⟩
  invFun p :=
    ⟨dihedralAffineHom n p.1.1 p.1.2,
      (mem_bijReflectionSet_leftShelfSol_dihedral_iff n _).mpr
        ⟨p.1.2, p.1.1, rfl, p.2.1, p.2.2.1, p.2.2.2⟩⟩
  left_inv x := Subtype.ext <|
    ((mem_bijReflectionSet_leftShelfSol_dihedral_iff n x.1).mp
      x.2).choose_spec.choose_spec.1.symm
  right_inv p := Subtype.ext <| dihedralAffineHom_coe_injective n <|
    ((mem_bijReflectionSet_leftShelfSol_dihedral_iff n _).mp
      ((mem_bijReflectionSet_leftShelfSol_dihedral_iff n _).mpr
        ⟨p.1.2, p.1.1, rfl, p.2.1, p.2.2.1, p.2.2.2⟩)).choose_spec.choose_spec.1.symm

private noncomputable def zmodTwoChoiceEquivFin2 {n : ℕ} [NeZero n] (hdvd : 2 ∣ n)
    (c : ZMod n) :
    {x : ZMod n // x = c ∨ x = c + ((n / 2 : ℕ) : ZMod n)} ≃ Fin 2 where
  toFun x := by classical exact if x.1 = c then 0 else 1
  invFun i := if i = 0 then ⟨c, Or.inl rfl⟩ else ⟨c + ((n / 2 : ℕ) : ZMod n), Or.inr rfl⟩
  left_inv x := by
    classical
    have hne : c + ((n / 2 : ℕ) : ZMod n) ≠ c := fun h ↦
      zmod_half_ne_zero hdvd (by have := congrArg (· - c) h; simpa using this)
    apply Subtype.ext
    rcases x.2 with h0 | hm
    · simp [h0]
    · simp [hm, hne]
  right_inv i := by
    classical
    have hne : c + ((n / 2 : ℕ) : ZMod n) ≠ c := fun h ↦
      zmod_half_ne_zero hdvd (by have := congrArg (· - c) h; simpa using this)
    fin_cases i <;> simp [hne]

/-- Explicit equivalence between `bijReflectionSet (leftShelfSol (Quandle.Dihedral n))` and
`Fin (Nat.gcd n 4)` for `[NeZero n]` (`\label{ex:dihedral}`). -/
theorem nonempty_equiv_bijReflectionSet_dihedral_fin (n : ℕ) [NeZero n] :
    Nonempty
      ({κ : Quandle.Dihedral n → Quandle.Dihedral n //
          κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n))} ≃
        Fin (Nat.gcd n 4)) := by
  have heq := dihedralBijEquivParams n
  rcases gcd_four_cases n with h1 | h2 | h4
  · rw [h1]
    exact ⟨heq.trans
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨(0, 1), isUnit_one, by simp, by simp⟩
        left_inv := fun p ↦ Subtype.ext <| by
          obtain ⟨hb0, ha1⟩ := (dihedral_bijRefl_params_gcd_one h1 p.1.1 p.1.2).mp p.2
          exact Prod.ext hb0.symm ha1.symm
        right_inv := fun i ↦ by fin_cases i; rfl }⟩
  · have hdvd2 : 2 ∣ n := h2 ▸ Nat.gcd_dvd_left n 4
    rw [h2]
    refine ⟨heq.trans <| Equiv.trans ?_ (zmodTwoChoiceEquivFin2 hdvd2 0)⟩
    exact
      { toFun := fun p ↦ ⟨p.1.1, by
          simpa using ((dihedral_bijRefl_params_gcd_two h2 p.1.1 p.1.2).mp p.2).1⟩
        invFun := fun b ↦ ⟨(b.1, 1), (dihedral_bijRefl_params_gcd_two h2 b.1 1).mpr
          ⟨by simpa using b.2, rfl⟩⟩
        left_inv := fun p ↦ Subtype.ext <| by
          obtain ⟨_, ha⟩ := (dihedral_bijRefl_params_gcd_two h2 p.1.1 p.1.2).mp p.2
          exact Prod.ext rfl ha.symm
        right_inv := fun _ ↦ rfl }
  · have hdvd2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) (h4 ▸ Nat.gcd_dvd_left n 4)
    rw [h4]
    let ePair :
        {p : ZMod n × ZMod n // IsUnit p.2 ∧ 2 * p.1 = 0 ∧ 2 * (p.2 - 1) = 0} ≃
          {b : ZMod n // b = 0 ∨ b = 0 + ((n / 2 : ℕ) : ZMod n)} ×
          {a : ZMod n // a = 1 ∨ a = 1 + ((n / 2 : ℕ) : ZMod n)} :=
      { toFun := fun p ↦
          let h := (dihedral_bijRefl_params_gcd_four h4 p.1.1 p.1.2).mp p.2
          (⟨p.1.1, by simpa using h.1⟩, ⟨p.1.2, by simpa [add_comm] using h.2⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1),
          (dihedral_bijRefl_params_gcd_four h4 q.1.1 q.2.1).mpr
            ⟨by simpa using q.1.2, by simpa [add_comm] using q.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eFin : Fin 2 × Fin 2 ≃ Fin 4 :=
      { toFun := fun p ↦ ⟨p.1.1 * 2 + p.2.1, by omega⟩
        invFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨i, j⟩ ↦ Prod.ext (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
    exact ⟨heq.trans <| ePair.trans <|
      (Equiv.prodCongr (zmodTwoChoiceEquivFin2 hdvd2 0)
        (zmodTwoChoiceEquivFin2 hdvd2 1)).trans eFin⟩

/-- Computable decidability of membership in `bijReflectionSet (leftShelfSol (Quandle.Dihedral n))`
for finite `Quandle.Dihedral n`. -/
instance instDecidablePredMemBijReflectionSetDihedral (n : ℕ) [NeZero n] :
    DecidablePred (· ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n))) := fun κ ↦
  decidable_of_iff
    ((∀ x y : Quandle.Dihedral n,
        leftShelfSol (Quandle.Dihedral n)
            (Prod.map id κ (leftShelfSol (Quandle.Dihedral n) (x, κ y))) =
          Prod.map id κ (leftShelfSol (Quandle.Dihedral n)
            (Prod.map id κ (leftShelfSol (Quandle.Dihedral n) (x, y))))) ∧
      (∀ x₁ x₂ : Quandle.Dihedral n, κ x₁ = κ x₂ → x₁ = x₂) ∧
      (∀ y : Quandle.Dihedral n, ∃ x : Quandle.Dihedral n, κ x = y))
    (by
      dsimp only
      rw [mem_bijReflectionSet_iff, isReflection_iff_forall, Function.Bijective,
        Function.Injective, Function.Surjective])

/-- Cardinality of bijective reflections of `leftShelfSol (Quandle.Dihedral n)` equals
$\gcd(n, 4)$ (`\label{ex:dihedral}`). -/
theorem card_bijReflectionSet_leftShelfSol_dihedral (n : ℕ) [NeZero n] :
    Fintype.card {κ : Quandle.Dihedral n → Quandle.Dihedral n //
      κ ∈ bijReflectionSet (leftShelfSol (Quandle.Dihedral n))} = Nat.gcd n 4 := by
  obtain ⟨e⟩ := nonempty_equiv_bijReflectionSet_dihedral_fin n
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Involutive automorphism $f_{1, -1}(x) = 1 - x$ of `Quandle.Dihedral 3`
(`\label{red-contrex}`). -/
def dihedralThreeInvolutiveAut : Quandle.Dihedral 3 ≃◃ Quandle.Dihedral 3 where
  toFun x := .ofZMod (1 - x.toZMod)
  invFun x := .ofZMod (1 - x.toZMod)
  left_inv x := Quandle.Dihedral.ext <| by simp
  right_inv x := Quandle.Dihedral.ext <| by simp
  map_act' {x y} := Quandle.Dihedral.ext <| by
    simp only [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_act]
    ring

@[simp, grind =] lemma dihedralThreeInvolutiveAut_apply (x : Quandle.Dihedral 3) :
    dihedralThreeInvolutiveAut x = .ofZMod (1 - x.toZMod) := rfl

theorem dihedralThreeInvolutiveAut_involutive :
    Function.Involutive dihedralThreeInvolutiveAut := fun x ↦ by
  apply Quandle.Dihedral.ext
  simp

/-- The involutive automorphism `dihedralThreeInvolutiveAut` of `Quandle.Dihedral 3` is not a
reflection for `leftShelfSol (Quandle.Dihedral 3)` (`\label{red-contrex}`), showing the converse
of `\label{cor:refl_bilnd}`-1 fails. -/
theorem not_isReflection_dihedralThreeInvolutiveAut :
    ¬ IsReflection (leftShelfSol (Quandle.Dihedral 3)) dihedralThreeInvolutiveAut := by
  intro h
  have h1 := congrArg Quandle.Dihedral.toZMod
    (congrArg Prod.snd ((isReflection_iff_forall _ _).mp h (.ofZMod 0) (.ofZMod 0)))
  simp only [leftShelfSol_apply, Prod.map_apply, id_eq, dihedralThreeInvolutiveAut_apply,
    Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_act] at h1
  exact absurd h1 (by decide)

/-- The unique bijective reflection for `leftShelfSol (Quandle.Dihedral 3)` is `id`
(`Nat.gcd 3 4 = 1`, `\label{red-contrex}`). -/
theorem bijReflectionSet_leftShelfSol_dihedral_three :
    bijReflectionSet (leftShelfSol (Quandle.Dihedral 3)) = {id} := by
  ext κ
  rw [bijReflectionSet_leftShelfSol_dihedral_cases 3 κ, Set.mem_singleton_iff]
  have hgcd : Nat.gcd 3 4 = 1 := by decide
  refine ⟨?_, fun h ↦ Or.inl ⟨hgcd, h⟩⟩
  rintro (⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨h4, _⟩) <;> try omega
  rfl

/-- For an idempotent left non-degenerate solution, a $\lambda$-centralizing map is a reflection
iff it is idempotent ($\kappa \circ \kappa = \kappa$) (Section 2 Proposition, part 1). -/
theorem isReflection_iff_idem_of_isIdempotent_isLeftNondegenerate {X : Type*} {r : X × X → X × X}
    (hid : IsIdempotentYBESolution r) (hl : IsLeftNondegenerate r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔ κ ∘ κ = κ := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing ⟨hid.1, hl⟩ hcent]
  simp only [leftDerivedOp_eq_of_idempotent hid hl]
  exact ⟨fun ⟨h1, _⟩ ↦ funext fun x ↦ (h1 x x).symm,
    fun hidem ↦ ⟨fun x _ ↦ (congrFun hidem x).symm, fun _ _ ↦ trivial⟩⟩

/-- For an idempotent left non-degenerate solution, a map is a $\rho$-invariant reflection iff
it is the identity map (Section 2 Proposition, part 2). -/
theorem isReflection_and_isRhoInvariant_iff_eq_id_of_idempotent
    {X : Type*} {r : X × X → X × X} (hid : IsIdempotentYBESolution r)
    (hl : IsLeftNondegenerate r) (κ : X → X) :
    IsReflection r κ ∧ IsRhoInvariant r κ ↔ κ = id := by
  constructor
  · rintro ⟨hrefl, hrho⟩
    obtain ⟨ht, hq⟩ := (isReflection_iff_reflT_reflQ r κ).mp hrefl
    have hid_fst : ∀ a b : X, ybeLeft r (ybeLeft r a b) (ybeRight r b a) = ybeLeft r a b :=
      fun a b ↦ congrArg Prod.fst (hid.2 (a, b))
    have hid_snd : ∀ a b : X, ybeRight r (ybeRight r b a) (ybeLeft r a b) = ybeRight r b a :=
      fun a b ↦ congrArg Prod.snd (hid.2 (a, b))
    have hrho' : ∀ y x : X, ybeRight r (κ y) x = ybeRight r y x := (isRhoInvariant_iff r κ).mp hrho
    have hkappa_rho : ∀ x y : X, κ (ybeRight r y x) = ybeRight r y x := fun x y ↦ by
      have hqxy := hq x y
      simp only [reflQ_apply] at hqxy
      rw [hrho' (ybeRight r (κ y) x), hid_snd x (κ y), hrho' y x,
        hrho' (ybeRight r y x), hid_snd x y] at hqxy
      exact hqxy.symm
    funext y
    have htxy := ht y y
    simp only [reflT_apply, hkappa_rho] at htxy
    rw [hid_fst y (κ y), hid_fst y y] at htxy
    exact (hl y).1 htxy
  · rintro rfl
    exact ⟨isReflection_id r, fun _ _ ↦ rfl⟩

end DihedralAndIdempotent

end Papers.arxiv_2405_19105

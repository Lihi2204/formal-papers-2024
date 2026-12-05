module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.AffineConstructions

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.IntervalCases

/-!
# Mutually Orthogoval Affine Space Families

Section 2 (Part B) constructions and infinite dimension-lifting families of mutually orthogoval
affine spaces in Mark Saaltink, *Mutually orthogoval projective and affine spaces*
(`arXiv:2403.12860v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».exists_isMutuallyOrthogoval_ag_mul_right`
- `Papers.«arxiv-2403.12860».threeBaseMap`, `threeBasePerm`,
  `exists_three_isMutuallyOrthogoval_ag_two_char_two`
- `Papers.«arxiv-2403.12860».not_exists_three_isOrthogoval_ag_two_f2`,
  `not_exists_three_isOrthogoval_ag_two_galoisField_two_one`,
  `not_exists_three_isOrthogoval_ag_two_zmod_two`,
  `exists_three_isMutuallyOrthogoval_ag_two_f2_higher`,
  `exists_three_isMutuallyOrthogoval_ag_even_char_two_of_card`,
  `exists_three_isMutuallyOrthogoval_ag_even_char_two`
- `Papers.«arxiv-2403.12860».exists_seven_isMutuallyOrthogoval_ag_two_f4_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_even_f4_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_even_f4`,
  `exists_seven_isMutuallyOrthogoval_ag_two_f8_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_even_f8_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_even_f8`
- `Papers.«arxiv-2403.12860».sigmaAG33`, `sigmaAG33_pow_eight`,
  `exists_eight_isMutuallyOrthogoval_ag_three_zmod_three`,
  `exists_eight_isMutuallyOrthogoval_ag_three_f3_of_card`,
  `exists_eight_isMutuallyOrthogoval_ag_three_f3`,
  `exists_seven_isMutuallyOrthogoval_ag_two_zmod_three`,
  `exists_seven_isMutuallyOrthogoval_ag_two_f3_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_two_f3`,
  `exists_seven_isMutuallyOrthogoval_ag_f3_of_card`,
  `exists_seven_isMutuallyOrthogoval_ag_f3`

## Source correspondence

- `higher-dimensions.tex`:
  - `\label{thm:3-lo-ag2k-f2n}` (lines 240–243):
    `exists_three_isMutuallyOrthogoval_ag_two_char_two`,
    `exists_three_isMutuallyOrthogoval_ag_two_f2_higher`,
    `exists_three_isMutuallyOrthogoval_ag_even_char_two`.
  - `\label{thm:seven-f4-f8}` (lines 245–249):
    `exists_seven_isMutuallyOrthogoval_ag_even_f4`,
    `exists_seven_isMutuallyOrthogoval_ag_even_f8`.
  - Section 2, $\mathrm{AG}(3, \mathbb{F}_3)$ (lines 252–265): `sigmaAG33`, `sigmaAG33_pow_eight`,
    `exists_eight_isMutuallyOrthogoval_ag_three_f3`.
  - `\label{thm:lo-ag3-f3}` (lines 267–270):
    `exists_seven_isMutuallyOrthogoval_ag_f3`.

-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine

/-! ### 1. Transfer, Iterated Product Lifting, and Additive Orthomorphism Helpers -/

private lemma charP_of_card_eq_two_pow {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hcard : Nat.card F = 2 ^ n) : CharP F 2 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨q, hq_char⟩ := CharP.exists F
  have hcard' : Fintype.card F = 2 ^ n := by simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨m, hq_prime, hqm⟩ := FiniteField.card F q
  have hdvd : q ∣ 2 ^ n := by rw [← hcard', hqm]; exact dvd_pow_self q m.ne_zero
  have hq2 : (2 : ℕ) = q :=
    (Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)
  rwa [hq2]

private lemma transferFinsetOfCardEq {K₁ K₂ : Type*} [Field K₁] [Finite K₁]
    [Field K₂] [Finite K₂] {d m : ℕ} (hcard : Nat.card K₁ = Nat.card K₂)
    (h : ∃ calS : Finset (AffineSpaceOn K₁ d (Fin d → K₁)), calS.card = m ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K₁ d (Fin d → K₁)))) :
    ∃ calS : Finset (AffineSpaceOn K₂ d (Fin d → K₂)), calS.card = m ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K₂ d (Fin d → K₂))) := by
  classical
  obtain ⟨calS, hcardS, horth⟩ := h
  let σ : K₁ ≃+* K₂ := ringEquivOfFiniteFieldCardEq hcard
  let eX : (Fin d → K₁) ≃ (Fin d → K₂) := Equiv.piCongrRight fun _ ↦ σ.toEquiv
  let φ : AffineSpaceOn K₁ d (Fin d → K₁) ↪ AffineSpaceOn K₂ d (Fin d → K₂) :=
    ⟨fun S ↦ (AffineSpaceOn.equivRingEquiv σ S).map eX, fun S₁ S₂ heq ↦
      (AffineSpaceOn.equivRingEquiv σ).injective (AffineSpaceOn.map_injective eX heq)⟩
  refine ⟨calS.map φ, by simp [hcardS], ?_⟩
  rw [AffineSpaceOn.isMutuallyOrthogoval_iff]
  rintro _ hS₁ _ hS₂ hne
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hS₁ hS₂
  obtain ⟨S₁, hS₁m, rfl⟩ := hS₁; obtain ⟨S₂, hS₂m, rfl⟩ := hS₂
  have hφ : ∀ S, φ S = (AffineSpaceOn.equivRingEquiv σ S).map eX := fun _ ↦ rfl
  rw [hφ, hφ, AffineSpaceOn.isOrthogoval_map_iff, AffineSpaceOn.isOrthogoval_equivRingEquiv_iff]
  exact horth hS₁m hS₂m (fun heq ↦ hne (by rw [heq]))

/-- Iterated additive dimension lifting (`\label{thm:lo-add-dim}`): for `1 ≤ k`, a set of `m`
mutually orthogoval $\mathrm{AG}(d, F)$ spaces yields a set of `m` mutually orthogoval
$\mathrm{AG}(k \cdot d, F)$ spaces. -/
theorem exists_isMutuallyOrthogoval_ag_mul_right {F : Type*} [DivisionRing F]
    {d k m : ℕ} (hk : 1 ≤ k)
    (hbase : ∃ calS : Finset (AffineSpaceOn F d (Fin d → F)), calS.card = m ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F d (Fin d → F)))) :
    ∃ calS : Finset (AffineSpaceOn F (k * d) (Fin (k * d) → F)), calS.card = m ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (k * d) (Fin (k * d) → F))) := by
  induction k, hk using Nat.le_induction with
  | base => rw [one_mul]; exact hbase
  | succ k hk ih => rw [Nat.succ_mul]; exact exists_isMutuallyOrthogoval_ag_add ih hbase

private lemma exists_point_dir_of_mem_lines_std' {K : Type*} [DivisionRing K] {d : ℕ}
    {l : Set (Fin d → K)} (hl : l ∈ (AffineSpaceOn.std K d).lines) :
    ∃ p₀ v : Fin d → K, v ≠ 0 ∧ l = { x : Fin d → K | ∃ t : K, x = p₀ + t • v } := by
  rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff] at hl
  rcases hl with ⟨W, ⟨p₀, hp₀⟩, hdim, rfl⟩
  obtain ⟨⟨v, hvW⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  refine ⟨p₀, v, Subtype.coe_injective.ne hv0, ?_⟩
  ext x; simp only [SetLike.mem_coe, Set.mem_ofPred]
  refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hspan ⟨x - p₀, AffineSubspace.vsub_mem_direction hx hp₀⟩
    exact ⟨t, by
      have htv : t • v = x - p₀ := congrArg Subtype.val ht
      rw [htv, add_sub_cancel]⟩
  · simpa [ht, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvW) hp₀

private lemma isOrthomorphism_of_add_origin_bound {F : Type*} [Field F] {d : ℕ}
    (f : Equiv.Perm (Fin d → F)) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hbound : ∀ a b : Fin d → F, a ≠ 0 → b ≠ 0 →
      { w : F | ∃ v : F, f (w • b) = v • a }.Finite ∧
        { w : F | ∃ v : F, f (w • b) = v • a }.ncard ≤ 2) :
    (AffineSpaceOn.std F d).IsOrthomorphism f := by
  rw [AffineSpaceOn.isOrthomorphism_iff_isKOrthomorphism_two, AffineSpaceOn.isKOrthomorphism_iff]
  intro l₂ hl₂ l₁ hl₁
  by_cases hne : (f '' l₂ ∩ l₁).Nonempty
  · obtain ⟨z₀, ⟨u₀, hu₀, hfu₀⟩, hz₀⟩ := hne
    obtain ⟨p₁, a, ha, hl₁_eq⟩ := exists_point_dir_of_mem_lines_std' hl₁
    obtain ⟨p₂, b, hb, hl₂_eq⟩ := exists_point_dir_of_mem_lines_std' hl₂
    rw [hl₁_eq] at hz₀; obtain ⟨t₁, rfl⟩ := hz₀
    rw [hl₂_eq] at hu₀; obtain ⟨t₂, rfl⟩ := hu₀
    obtain ⟨hSfin, hScard⟩ := hbound a b ha hb
    let φ : F → (Fin d → F) := fun w ↦ (p₁ + t₁ • a) + f (w • b)
    have hsub : f '' l₂ ∩ l₁ ⊆ φ '' { w : F | ∃ v : F, f (w • b) = v • a } := by
      rintro y ⟨⟨x, hx, rfl⟩, hy₁⟩
      rw [hl₂_eq] at hx; obtain ⟨w, rfl⟩ := hx
      rw [hl₁_eq] at hy₁; obtain ⟨v, hy₁⟩ := hy₁
      have hdecomp : p₂ + w • b = (p₂ + t₂ • b) + (w - t₂) • b := by rw [sub_smul]; abel
      rw [hdecomp, hadd, hfu₀] at hy₁ ⊢
      exact ⟨w - t₂, ⟨v - t₁, by rw [sub_smul v t₁ a]; linear_combination hy₁⟩, rfl⟩
    exact ⟨(hSfin.image φ).subset hsub,
      (Set.ncard_le_ncard hsub (hSfin.image φ)).trans ((Set.ncard_image_le hSfin).trans hScard)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact ⟨Set.finite_empty, by simp⟩

/-! ### 2. Three Mutually Orthogoval $\mathrm{AG}(2, \mathbb{F}_{2^n})$ (`CIJSSS2022` Cor 3.16) -/

private lemma mod_pow_two_one {r : ℕ} (h : 2 ^ r % (2 ^ r - 1) = 1) (k : ℕ) :
    2 ^ (r * k) % (2 ^ r - 1) = 1 := by
  induction k with
  | zero =>
    rw [mul_zero, pow_zero]
    rcases eq_or_ne (2 ^ r - 1) 0 with h0 | hne
    · rw [h0, Nat.mod_zero]
    · have hne1 : 2 ^ r - 1 ≠ 1 := by
        intro h1
        rw [h1, Nat.mod_one] at h
        exact one_ne_zero h.symm
      exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, one_mul,
      Nat.mod_mod_of_dvd _ dvd_rfl, h]

private lemma coprime_three_two_pow_sub_one {n : ℕ} (hndvd : ¬ 2 ∣ n) :
    Nat.Coprime 3 (2 ^ n - 1) := by
  have h2 : 2 ^ (2 * (n / 2)) % 3 = 1 := mod_pow_two_one (r := 2) (by decide) (n / 2)
  have hmod3 : 2 ^ n % 3 = 2 := by
    rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_one, Nat.mul_mod, h2]
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)

private lemma coprime_seven_two_pow_sub_one {n : ℕ} (hndvd : ¬ 3 ∣ n) :
    Nat.Coprime 7 (2 ^ n - 1) := by
  have h3 : 2 ^ (3 * (n / 3)) % 7 = 1 := mod_pow_two_one (r := 3) (by decide) (n / 3)
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hdvd7 : ¬ 7 ∣ 2 ^ n - 1 := by
    rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h | h
    · have hm : 2 ^ n % 7 = 2 := by
        rw [show n = 3 * (n / 3) + 1 by omega, pow_add, pow_one, Nat.mul_mod, h3]
      omega
    · have hm : 2 ^ n % 7 = 4 := by
        rw [show n = 3 * (n / 3) + 2 by omega, pow_add, Nat.mul_mod, h3]; decide
      omega
  exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hdvd7

private lemma eq_one_of_pow_eq_one_of_coprime {F : Type*} [Field F] [Finite F]
    {n m : ℕ} (hm : m ≠ 0) (hcard : Nat.card F = 2 ^ n)
    (hcop : Nat.Coprime m (2 ^ n - 1)) {x : F} (hx : x ^ m = 1) : x = 1 := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype F := Fintype.ofFinite F
  have hx0 : x ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hm] at hx)
  let u : Fˣ := Units.mk0 x hx0
  have hucard : u ^ (2 ^ n - 1) = 1 := by
    have hfc : Fintype.card Fˣ = 2 ^ n - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
    simpa [hfc] using pow_card_eq_one (x := u)
  have hord : orderOf u ∣ Nat.gcd m (2 ^ n - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by ext; simpa [u] using hx))
      (orderOf_dvd_of_pow_eq_one hucard)
  rw [hcop] at hord
  exact congrArg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord))

private lemma pow_three_injective {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hcard : Nat.card F = 2 ^ n) (hcop : Nat.Coprime 3 (2 ^ n - 1)) :
    Function.Injective (fun t : F ↦ t ^ 3) := fun t₁ t₂ h ↦ by
  change t₁ ^ 3 = t₂ ^ 3 at h
  by_cases ht2 : t₂ = 0
  · subst ht2; exact eq_zero_of_pow_eq_zero (h.trans (zero_pow (by decide)))
  · have hq : (t₁ / t₂) ^ 3 = 1 := by rw [div_pow, h, div_self (pow_ne_zero 3 ht2)]
    exact (div_eq_one_iff_eq ht2).mp (eq_one_of_pow_eq_one_of_coprime (by decide) hcard hcop hq)

/-- The quadratic planar orthomorphism $f(x, y) = (x^2 + y, y^2 + y + x)$ on `Fin 2 → F` from
`CIJSSS2022` Corollary 3.16. -/
def threeBaseMap {F : Type*} [Field F] (x : Fin 2 → F) : Fin 2 → F :=
  fun i ↦ if i = 0 then x 0 ^ 2 + x 1 else x 1 ^ 2 + x 1 + x 0

lemma threeBaseMap_def {F : Type*} [Field F] (x : Fin 2 → F) :
    threeBaseMap x = fun i ↦ if i = 0 then x 0 ^ 2 + x 1 else x 1 ^ 2 + x 1 + x 0 := by rfl

@[simp] lemma threeBaseMap_apply_zero {F : Type*} [Field F] (x : Fin 2 → F) :
    threeBaseMap x 0 = x 0 ^ 2 + x 1 := by rfl

@[simp] lemma threeBaseMap_apply_one {F : Type*} [Field F] (x : Fin 2 → F) :
    threeBaseMap x 1 = x 1 ^ 2 + x 1 + x 0 := by rfl

private lemma two_eq_zero_of_charP_two (F : Type*) [Field F] [CharP F 2] : (2 : F) = 0 := by
  simpa using (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl

private lemma threeBaseMap_add {F : Type*} [Field F] [CharP F 2] (x y : Fin 2 → F) :
    threeBaseMap (x + y) = threeBaseMap x + threeBaseMap y := by
  have h2 := two_eq_zero_of_charP_two F
  ext i; fin_cases i
  · change (x 0 + y 0) ^ 2 + (x 1 + y 1) = (x 0 ^ 2 + x 1) + (y 0 ^ 2 + y 1)
    linear_combination (x 0 * y 0) * h2
  · change (x 1 + y 1) ^ 2 + (x 1 + y 1) + (x 0 + y 0) =
      (x 1 ^ 2 + x 1 + x 0) + (y 1 ^ 2 + y 1 + y 0)
    linear_combination (x 1 * y 1) * h2

private lemma false_of_cube_add_sq_add_one {F : Type*} [Field F] [Finite F] {n : ℕ}
    [CharP F 2] (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n)
    {z : F} (hz3 : z ^ 3 + z ^ 2 + 1 = 0) : False := by
  have h2 := two_eq_zero_of_charP_two F
  have hz7 : z ^ 7 = 1 := sub_eq_zero.mp <| by
    linear_combination (z ^ 4 + z ^ 3 + z ^ 2 + 1) * hz3 -
      (z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + 1) * h2
  have hz1 := eq_one_of_pow_eq_one_of_coprime (by decide) hcard
    (coprime_seven_two_pow_sub_one hndvd3) hz7
  rw [hz1, one_pow, one_pow] at hz3
  exact one_ne_zero (by linear_combination hz3 - h2 : (1 : F) = 0)

theorem threeBaseMap_bijective {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) :
    Function.Bijective (threeBaseMap (F := F)) := by
  have _ : CharP F 2 := charP_of_card_eq_two_pow hcard
  have h2 := two_eq_zero_of_charP_two F
  have hinj : Function.Injective (threeBaseMap (F := F)) := fun x y hxy ↦ by
    have h0 : threeBaseMap (x - y) = 0 := by
      have hadd := threeBaseMap_add (x - y) y
      rw [sub_add_cancel, hxy] at hadd; linear_combination -hadd
    set u := (x - y) 0; set v := (x - y) 1
    have hv_eq : v = u ^ 2 := by
      have h00 : u ^ 2 + v = 0 := congrFun h0 0
      linear_combination h00 - u ^ 2 * h2
    have hu4 : u ^ 4 + u ^ 2 + u = 0 := by
      have hx1 : v ^ 2 + v + u = 0 := congrFun h0 1
      rw [hv_eq] at hx1; linear_combination hx1
    have hu0 : u = 0 := by
      by_contra hune
      have hu3 : u ^ 3 + u + 1 = 0 := mul_left_cancel₀ hune (by linear_combination hu4)
      have hu7 : u ^ 7 = 1 := sub_eq_zero.mp <| by
        linear_combination (u ^ 4 + u ^ 2 + u + 1) * hu3 -
          (u ^ 5 + u ^ 4 + u ^ 3 + u ^ 2 + u + 1) * h2
      have hu1 := eq_one_of_pow_eq_one_of_coprime (by decide) hcard
        (coprime_seven_two_pow_sub_one hndvd3) hu7
      rw [hu1, one_pow] at hu3
      exact one_ne_zero (by linear_combination hu3 - h2 : (1 : F) = 0)
    have hv0 : v = 0 := by rw [hv_eq, hu0]; ring
    exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The permutation of `Fin 2 → F` induced by `threeBaseMap`. -/
noncomputable def threeBasePerm {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) : Equiv.Perm (Fin 2 → F) :=
  Equiv.ofBijective threeBaseMap (threeBaseMap_bijective hndvd3 hcard)

lemma threeBasePerm_def {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) :
    threeBasePerm hndvd3 hcard =
      Equiv.ofBijective threeBaseMap (threeBaseMap_bijective hndvd3 hcard) := by rfl

@[simp] lemma threeBasePerm_apply {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) (x : Fin 2 → F) :
    threeBasePerm hndvd3 hcard x = threeBaseMap x := by rfl

private lemma eq_zero_of_mul_vec_eq_zero {F : Type*} [Field F] {D : F} {a : Fin 2 → F}
    (ha : a ≠ 0) (h0 : D * a 0 = 0) (h1 : D * a 1 = 0) : D = 0 := by
  by_cases ha0 : a 0 = 0
  · exact (mul_eq_zero.mp h1).resolve_right fun ha1 ↦ ha (by ext i; fin_cases i <;> assumption)
  · exact (mul_eq_zero.mp h0).resolve_right ha0

private lemma ncard_pow_roots_le_two {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hinj : Function.Injective (fun t : F ↦ t ^ m)) {A B : F} (hAB : A ≠ 0 ∨ B ≠ 0) :
    { w : F | A * w ^ (m + 1) + B * w = 0 }.ncard ≤ 2 := by
  let R : Set F := { w : F | A * w ^ (m + 1) + B * w = 0 }
  by_contra hgt; push Not at hgt
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff (Set.toFinite R)).mp hgt
  change A * x ^ (m + 1) + B * x = 0 at hx
  change A * y ^ (m + 1) + B * y = 0 at hy
  change A * z ^ (m + 1) + B * z = 0 at hz
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB.resolve_left (fun h ↦ h hA)
    rw [hA, zero_mul, zero_add] at hx hy
    exact hxy (((mul_eq_zero.mp hx).resolve_left hB).trans
      ((mul_eq_zero.mp hy).resolve_left hB).symm)
  · have hnz : ∃ u v : F, u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ u ≠ 0 ∧ v ≠ 0 := by
      by_cases hx0 : x = 0
      · exact ⟨y, z, hy, hz, hyz, fun h ↦ hxy (hx0.trans h.symm), fun h ↦ hxz (hx0.trans h.symm)⟩
      · by_cases hy0 : y = 0
        · exact ⟨x, z, hx, hz, hxz, hx0, fun h ↦ hyz (hy0.trans h.symm)⟩
        · exact ⟨x, y, hx, hy, hxy, hx0, hy0⟩
    obtain ⟨u, v, hu, hv, huv, hu0, hv0⟩ := hnz
    change A * u ^ (m + 1) + B * u = 0 at hu
    change A * v ^ (m + 1) + B * v = 0 at hv
    have hu' : A * u ^ m + B = 0 :=
      (mul_eq_zero.mp (by rw [pow_succ'] at hu; linear_combination hu)).resolve_left hu0
    have hv' : A * v ^ m + B = 0 :=
      (mul_eq_zero.mp (by rw [pow_succ'] at hv; linear_combination hv)).resolve_left hv0
    exact huv (hinj (sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination hu' - hv')).resolve_left hA)))

private lemma isOrthomorphism_threeBasePerm {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) :
    (AffineSpaceOn.std F 2).IsOrthomorphism (threeBasePerm hndvd3 hcard) := by
  have _ : CharP F 2 := charP_of_card_eq_two_pow hcard
  have h2 := two_eq_zero_of_charP_two F
  refine isOrthomorphism_of_add_origin_bound (threeBasePerm hndvd3 hcard)
    threeBaseMap_add fun a b ha hb ↦ ?_
  let C₂ : F := a 1 * b 0 ^ 2 + a 0 * b 1 ^ 2
  let C₁ : F := a 1 * b 1 + a 0 * (b 0 + b 1)
  have hC : C₂ ≠ 0 ∨ C₁ ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨hC2, hC1⟩
    let D : F := b 0 ^ 3 + b 0 ^ 2 * b 1 + b 1 ^ 3
    have hD : D = 0 := eq_zero_of_mul_vec_eq_zero ha
      (by dsimp [D, C₂, C₁] at hC2 hC1 ⊢
          linear_combination b 1 * hC2 - b 0 ^ 2 * hC1 +
            (b 0 ^ 3 * a 0 + b 0 ^ 2 * b 1 * a 0) * h2)
      (by dsimp [D, C₂, C₁] at hC2 hC1 ⊢
          linear_combination (b 0 + b 1) * hC2 - b 1 ^ 2 * hC1 + (b 1 ^ 3 * a 1) * h2)
    have hb1 : b 1 ≠ 0 := fun hb1 ↦ hb <| by
      have hb0 : b 0 = 0 := by simpa [D, hb1] using hD
      ext i; fin_cases i <;> assumption
    exact false_of_cube_add_sq_add_one hndvd3 hcard (by
      have hnum : (b 0 ^ 3 + b 0 ^ 2 * b 1 + b 1 ^ 3) / b 1 ^ 3 =
          (b 0 / b 1) ^ 3 + (b 0 / b 1) ^ 2 + 1 := by field_simp [hb1]
      have hD' : b 0 ^ 3 + b 0 ^ 2 * b 1 + b 1 ^ 3 = 0 := hD
      rw [← hnum, hD', zero_div])
  refine ⟨Set.toFinite _, (Set.ncard_le_ncard (fun w hw ↦ ?_) (Set.toFinite _)).trans
    (ncard_pow_roots_le_two (m := 1) (fun a b h ↦ by simpa using h) hC)⟩
  obtain ⟨v, hv⟩ := hw
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  simp only [threeBasePerm_apply, threeBaseMap_apply_zero, threeBaseMap_apply_one,
    Pi.smul_apply, smul_eq_mul, mul_pow] at h0 h1
  change C₂ * w ^ 2 + C₁ * w = 0
  dsimp [C₂, C₁]; linear_combination a 1 * h0 + a 0 * h1 + (a 0 * a 1 * v) * h2

private lemma threeBaseMap_sq_eval {F : Type*} [Field F] [CharP F 2] (x : Fin 2 → F) :
    threeBaseMap (threeBaseMap x) =
      fun i ↦ if i = 0 then x 0 ^ 4 + x 0 + x 1 else x 1 ^ 4 + x 0 := by
  have h2 := two_eq_zero_of_charP_two F
  ext i; fin_cases i
  · change (x 0 ^ 2 + x 1) ^ 2 + (x 1 ^ 2 + x 1 + x 0) = x 0 ^ 4 + x 0 + x 1
    linear_combination (x 0 ^ 2 * x 1 + x 1 ^ 2) * h2
  · change (x 1 ^ 2 + x 1 + x 0) ^ 2 + (x 1 ^ 2 + x 1 + x 0) + (x 0 ^ 2 + x 1) = x 1 ^ 4 + x 0
    linear_combination (x 0 * x 1 ^ 2 + x 0 * x 1 + x 1 ^ 3 + x 1 ^ 2 + x 1 + x 0 ^ 2) * h2

private lemma isOrthomorphism_threeBasePerm_sq {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hndvd2 : ¬ 2 ∣ n) (hndvd3 : ¬ 3 ∣ n) (hcard : Nat.card F = 2 ^ n) :
    (AffineSpaceOn.std F 2).IsOrthomorphism (threeBasePerm hndvd3 hcard ^ 2) := by
  have _ : CharP F 2 := charP_of_card_eq_two_pow hcard
  have h2 := two_eq_zero_of_charP_two F
  have hcop3 := coprime_three_two_pow_sub_one hndvd2
  refine isOrthomorphism_of_add_origin_bound (threeBasePerm hndvd3 hcard ^ 2)
    (fun x y ↦ by simp only [Equiv.Perm.coe_pow, Function.iterate_succ, Function.iterate_zero,
      Function.id_comp, Function.comp_apply, threeBasePerm_apply, threeBaseMap_add])
    fun a b ha hb ↦ ?_
  let A : F := a 1 * b 0 ^ 4 + a 0 * b 1 ^ 4
  let B : F := a 1 * (b 0 + b 1) + a 0 * b 0
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨hA, hB⟩
    let D : F := b 0 ^ 5 + b 0 * b 1 ^ 4 + b 1 ^ 5
    have hD : D = 0 := eq_zero_of_mul_vec_eq_zero ha
      (by dsimp [D, A, B] at hA hB ⊢
          linear_combination (b 0 + b 1) * hA - b 0 ^ 4 * hB + (b 0 ^ 5 * a 0) * h2)
      (by dsimp [D, A, B] at hA hB ⊢
          linear_combination b 0 * hA - b 1 ^ 4 * hB + (b 0 * b 1 ^ 4 * a 1 + b 1 ^ 5 * a 1) * h2)
    have hb1 : b 1 ≠ 0 := fun hb1 ↦ hb <| by
      have hb0 : b 0 = 0 := by simpa [D, hb1] using hD
      ext i; fin_cases i <;> assumption
    let z : F := b 0 / b 1
    have hz5 : z ^ 5 + z + 1 = 0 := by
      have hnum : (b 0 ^ 5 + b 0 * b 1 ^ 4 + b 1 ^ 5) / b 1 ^ 5 = z ^ 5 + z + 1 := by
        dsimp [z]; field_simp [hb1]
      have hD' : b 0 ^ 5 + b 0 * b 1 ^ 4 + b 1 ^ 5 = 0 := hD
      rw [← hnum, hD', zero_div]
    rcases mul_eq_zero.mp (by linear_combination hz5 + (z ^ 4 + z ^ 3 + z ^ 2) * h2 :
        (z ^ 2 + z + 1) * (z ^ 3 + z ^ 2 + 1) = 0) with hz2 | hz3
    · have hz1 := eq_one_of_pow_eq_one_of_coprime (by decide) hcard hcop3
        (by linear_combination (z - 1) * hz2 : z ^ 3 = 1)
      rw [hz1, one_pow] at hz2
      exact one_ne_zero (by linear_combination hz2 - h2 : (1 : F) = 0)
    · exact false_of_cube_add_sq_add_one hndvd3 hcard hz3
  refine ⟨Set.toFinite _, (Set.ncard_le_ncard (fun w hw ↦ ?_) (Set.toFinite _)).trans
    (ncard_pow_roots_le_two (pow_three_injective hcard hcop3) hAB)⟩
  obtain ⟨v, hv⟩ := hw
  have hsq : (threeBasePerm hndvd3 hcard ^ 2) (w • b) = threeBaseMap (threeBaseMap (w • b)) := rfl
  rw [hsq, threeBaseMap_sq_eval] at hv
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1
  change A * w ^ 4 + B * w = 0
  dsimp [A, B]; linear_combination a 1 * h0 + a 0 * h1 + (a 0 * a 1 * v) * h2

/-- `CIJSSS2022` Corollary 3.16: for every finite field `F` of cardinality `2 ^ n` with `2 ≤ n`
and `n.Coprime 6`, there exists a set of `3` mutually orthogoval $\mathrm{AG}(2, F)$ spaces. -/
theorem exists_three_isMutuallyOrthogoval_ag_two_char_two {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 2 ≤ n) (hcop : n.Coprime 6) (hcard : Nat.card F = 2 ^ n) :
    ∃ calS : Finset (AffineSpaceOn F 2 (Fin 2 → F)), calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 2 (Fin 2 → F))) := by
  have hndvd2 : ¬ 2 ∣ n := fun h ↦ by
    have := Nat.dvd_gcd h (by decide : 2 ∣ 6); rw [hcop] at this; omega
  have hndvd3 : ¬ 3 ∣ n := fun h ↦ by
    have := Nat.dvd_gcd h (by decide : 3 ∣ 6); rw [hcop] at this; omega
  have hcard_gt : 2 < Nat.card F := by
    rw [hcard]; exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)
  have hirr := (AffineSpaceOn.std F 2).not_isOrthogoval_self (by omega) hcard_gt
  obtain ⟨calS, hcardS, -, horth⟩ :=
    AffineSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul (S := AffineSpaceOn.std F 2)
      (f := threeBasePerm hndvd3 hcard) (n := 2) hirr fun i hi1 hi2 ↦ by
        interval_cases i
        · simpa using isOrthomorphism_threeBasePerm hndvd3 hcard
        · exact isOrthomorphism_threeBasePerm_sq hndvd2 hndvd3 hcard
  exact ⟨calS, hcardS, horth⟩

/-! ### 3. Erratum 2 at `(n, k) = (1, 1)`, Higher $\mathbb{F}_2$ Case, and Sharp
`\label{thm:3-lo-ag2k-f2n}` -/

/-- Counterexample to `\label{thm:3-lo-ag2k-f2n}` at `(n, k) = (1, 1)`: over any division ring
`F` with `Nat.card F = 2`, there do not exist `3` mutually orthogoval `AffineSpaceOn F 2 X`
spaces. -/
theorem not_exists_three_isOrthogoval_ag_two_f2 {F : Type*} [DivisionRing F] {X : Type*}
    (hF : Nat.card F = 2) :
    ¬ ∃ calS : Finset (AffineSpaceOn F 2 X), calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 2 X)) := by
  have _ : Subsingleton (AffineSpaceOn F 2 X) := AffineSpaceOn.subsingleton_of_natCard_eq_two hF
  rintro ⟨calS, hcard, -⟩
  have hle : calS.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  omega

/-- Concrete counterexample to `\label{thm:3-lo-ag2k-f2n}` at `(n, k) = (1, 1)` on
`GaloisField 2 1`. -/
theorem not_exists_three_isOrthogoval_ag_two_galoisField_two_one :
    ¬ ∃ calS : Finset (AffineSpaceOn (GaloisField 2 1) 2 (Fin 2 → GaloisField 2 1)),
      calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 1) 2 (Fin 2 → GaloisField 2 1))) :=
  not_exists_three_isOrthogoval_ag_two_f2 (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])

/-- Concrete counterexample to `\label{thm:3-lo-ag2k-f2n}` at `(n, k) = (1, 1)` on `ZMod 2`. -/
theorem not_exists_three_isOrthogoval_ag_two_zmod_two :
    ¬ ∃ calS : Finset (AffineSpaceOn (ZMod 2) 2 (Fin 2 → ZMod 2)),
      calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (ZMod 2) 2 (Fin 2 → ZMod 2))) :=
  not_exists_three_isOrthogoval_ag_two_f2 (by simp)

private lemma eq_zero_or_one_of_natCard_eq_two {F : Type*} [DivisionRing F]
    (hF : Nat.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  classical
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  have hfc : Fintype.card F = 2 := by simpa [Nat.card_eq_fintype_card] using hF
  have huniv : ({(0 : F), 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hfc])
  simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({(0 : F), 1} : Finset F))

private lemma two_smul_eq_zero_of_natCard_eq_two {F : Type*} [DivisionRing F] {d : ℕ}
    (hF : Nat.card F = 2) (v : Fin d → F) : v + v = 0 := by
  have h11 : (1 : F) + 1 = 0 := by
    rcases eq_zero_or_one_of_natCard_eq_two hF (1 + 1) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (add_right_cancel (h1.trans (zero_add (1 : F)).symm))
  ext i; calc v i + v i = (1 + 1) * v i := by rw [add_mul, one_mul]
    _ = 0 := by rw [h11, zero_mul]

private lemma sum_three_mem_subspaces_two_of_natCard_eq_two {F : Type*} [DivisionRing F]
    {d : ℕ} (hF : Nat.card F = 2) {s : Set (Fin d → F)}
    (hs : s ∈ (AffineSpaceOn.std F d).subspaces 2) {x y z : Fin d → F}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) : x + y + z ∈ s := by
  rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff] at hs
  rcases hs with ⟨W, -, -, rfl⟩
  have hmem := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.add_mem _ (AffineSubspace.vsub_mem_direction hy hx)
      (AffineSubspace.vsub_mem_direction hz hx)) hx
  have heq : ((y -ᵥ x) + (z -ᵥ x)) +ᵥ x = x + y + z := by
    change (y - x) + (z - x) + x = x + y + z
    rw [sub_eq_add_neg, sub_eq_add_neg,
      neg_eq_iff_add_eq_zero.mpr (two_smul_eq_zero_of_natCard_eq_two hF x)]
    calc (y + x) + (z + x) + x = y + z + (x + x) + x := by abel
      _ = x + y + z := by rw [two_smul_eq_zero_of_natCard_eq_two hF x]; abel
  rwa [heq] at hmem

/-- For `Nat.card F = 2` and any dimension `3 ≤ d`, there exist `3` mutually orthogoval
$\mathrm{AG}(d, F)$ spaces. -/
theorem exists_three_isMutuallyOrthogoval_ag_two_f2_higher {F : Type*} [DivisionRing F]
    {d : ℕ} (hd : 3 ≤ d) (hF : Nat.card F = 2) :
    ∃ calS : Finset (AffineSpaceOn F d (Fin d → F)), calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F d (Fin d → F))) := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have h02 : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg Fin.val h
  have h12 : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg Fin.val h
  let e₀ : Fin d → F := Pi.single i₀ (1 : F)
  let e₁ : Fin d → F := Pi.single i₁ (1 : F)
  let e₂ : Fin d → F := Pi.single i₂ (1 : F)
  let e₀₁₂ : Fin d → F := e₀ + e₁ + e₂
  let P : Set (Fin d → F) := {0, e₀, e₁, e₀ + e₁}
  let Q : Set (Fin d → F) := {e₀₁₂, e₀, e₁, e₀ + e₁}
  let σ₁ : Equiv.Perm (Fin d → F) := Equiv.swap (0 : Fin d → F) e₀₁₂
  let σ₂ : Equiv.Perm (Fin d → F) := Equiv.swap e₀ e₀₁₂
  let S₀ := AffineSpaceOn.std F d; let S₁ := σ₁ • S₀; let S₂ := σ₂ • S₀
  have hP_mem : P ∈ S₀.subspaces 2 := by
    rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff]
    let ι : (Fin 2 → F) →ₗ[F] (Fin d → F) :=
      { toFun := fun u ↦ u 0 • e₀ + u 1 • e₁
        map_add' := fun u v ↦ by simp [add_smul]; abel
        map_smul' := fun c u ↦ by simp [smul_add, smul_smul] }
    have hι_inj : Function.Injective ι := fun u v huv ↦ by
      ext k; fin_cases k
      · simpa [ι, e₀, e₁, h01] using congrFun huv i₀
      · simpa [ι, e₀, e₁, h01.symm] using congrFun huv i₁
    let W := AffineSubspace.mk' (0 : Fin d → F) (LinearMap.range ι)
    have hdim : Module.finrank F W.direction = 2 := by
      rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj hι_inj,
        Module.finrank_fin_fun]
    have hW_coe : (W : Set (Fin d → F)) = P := by
      ext x; simp only [W, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
        LinearMap.mem_range, ι, P, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩
        rcases eq_zero_or_one_of_natCard_eq_two hF (u 0) with h0 | h0 <;>
          rcases eq_zero_or_one_of_natCard_eq_two hF (u 1) with h1 | h1 <;> simp [h0, h1]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨Pi.single 0 1, by simp⟩
        · exact ⟨Pi.single 1 1, by simp⟩
        · exact ⟨fun _ ↦ 1, by simp⟩
    exact ⟨W, ⟨0, AffineSubspace.self_mem_mk' _ _⟩, hdim, hW_coe⟩
  have hQ_not_S0 : Q ∉ S₀.subspaces 2 := fun hQ ↦ by
    have h0 := sum_three_mem_subspaces_two_of_natCard_eq_two hF hQ
      (show e₀ ∈ Q by simp [Q]) (show e₁ ∈ Q by simp [Q]) (show e₀ + e₁ ∈ Q by simp [Q])
    rw [two_smul_eq_zero_of_natCard_eq_two hF (e₀ + e₁)] at h0
    rcases h0 with h | h | h | h
    · exact zero_ne_one (α := F) (by simpa [e₀₁₂, e₀, e₁, e₂, h02, h12] using congrFun h i₂)
    · exact zero_ne_one (α := F) (by simpa [e₀] using congrFun h i₀)
    · exact zero_ne_one (α := F) (by simpa [e₁] using congrFun h i₁)
    · exact zero_ne_one (α := F) (by simpa [e₀, e₁, h01] using congrFun h i₀)
  have hne_at : ∀ (k : Fin d) {x y : Fin d → F}, x k ≠ y k → x ≠ y :=
    fun k {_ _} hk h ↦ hk (congrFun h k)
  have he00 : e₀ ≠ 0 := hne_at i₀ (by simp [e₀])
  have he10 : e₁ ≠ 0 := hne_at i₁ (by simp [e₁])
  have he01_0 : e₀ + e₁ ≠ 0 := hne_at i₀ (by simp [e₀, e₁, h01])
  have he1_0 : e₁ ≠ e₀ := hne_at i₁ (by simp [e₀, e₁, h01.symm])
  have he01_e0 : e₀ + e₁ ≠ e₀ := hne_at i₁ (by simp [e₀, e₁, h01.symm])
  have he0e : e₀ ≠ e₀₁₂ := hne_at i₂ (by simp [e₀, e₀₁₂, e₁, e₂, h02, h12])
  have he1e : e₁ ≠ e₀₁₂ := hne_at i₂ (by simp [e₁, e₀₁₂, e₀, e₂, h02, h12])
  have he01_e : e₀ + e₁ ≠ e₀₁₂ := hne_at i₂ (by simp [e₀, e₁, e₀₁₂, e₂, h02, h12])
  have hQ_S1 : Q ∈ S₁.subspaces 2 := by
    rw [AffineSpaceOn.mem_subspaces_smul_iff, Equiv.symm_swap]
    simp only [Q, Set.image_insert_eq, Set.image_singleton]
    rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne he00 he0e,
      Equiv.swap_apply_of_ne_of_ne he10 he1e, Equiv.swap_apply_of_ne_of_ne he01_0 he01_e]
  have hQ_not_S2 : Q ∉ S₂.subspaces 2 := by
    rw [AffineSpaceOn.mem_subspaces_smul_iff, Equiv.symm_swap]
    have himg : σ₂ '' Q = Q := by
      simp only [Q, Set.image_insert_eq, Set.image_singleton]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne he1_0 he1e, Equiv.swap_apply_of_ne_of_ne he01_e0 he01_e]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [himg]
  have hP_not_S2 : P ∉ S₂.subspaces 2 := fun hP2 ↦ by
    rw [AffineSpaceOn.mem_subspaces_smul_iff, Equiv.symm_swap] at hP2
    have hsum := sum_three_mem_subspaces_two_of_natCard_eq_two hF hP2
      ⟨0, by simp [P], Equiv.swap_apply_of_ne_of_ne he00.symm
        (hne_at i₂ (by simp [e₀₁₂, e₀, e₁, e₂, h02, h12]))⟩
      ⟨e₁, by simp [P], Equiv.swap_apply_of_ne_of_ne he1_0 he1e⟩
      ⟨e₀ + e₁, by simp [P], Equiv.swap_apply_of_ne_of_ne he01_e0 he01_e⟩
    have hsum_eq : (0 : Fin d → F) + e₁ + (e₀ + e₁) = e₀ := by
      calc (0 : Fin d → F) + e₁ + (e₀ + e₁) = e₀ + (e₁ + e₁) := by abel
        _ = e₀ := by rw [two_smul_eq_zero_of_natCard_eq_two hF e₁, add_zero]
    rw [hsum_eq] at hsum; rcases hsum with ⟨x, hxP, hx⟩
    have hxe : x = e₀₁₂ := by
      simpa using Equiv.injective σ₂ (hx.trans (Equiv.swap_apply_right e₀ e₀₁₂).symm)
    subst hxe
    rcases hxP with h | h | h | h <;>
      exact one_ne_zero (α := F) (by simpa [e₀₁₂, e₀, e₁, e₂, h02, h12] using congrFun h i₂)
  refine ⟨{S₀, S₁, S₂}, ?_, ?_⟩
  · have h01 : S₀ ≠ S₁ := fun h ↦ hQ_not_S0 (h ▸ hQ_S1)
    have h02 : S₀ ≠ S₂ := fun h ↦ hP_not_S2 (h ▸ hP_mem)
    have h12 : S₁ ≠ S₂ := fun h ↦ hQ_not_S2 (h ▸ hQ_S1)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  · rw [AffineSpaceOn.isMutuallyOrthogoval_iff]; intro A _ B _ _ l₁ hl₁ _ _
    have hfin₁ : l₁.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [A.ncard_of_mem_lines hl₁, hF]; decide)
    exact ⟨hfin₁.subset Set.inter_subset_left,
      (Set.ncard_le_ncard Set.inter_subset_left hfin₁).trans
        (by rw [A.ncard_of_mem_lines hl₁, hF])⟩

/-- Sharp repaired `\label{thm:3-lo-ag2k-f2n}` over any finite field `F` of cardinality `2 ^ n`:
for `1 ≤ n`, `1 ≤ k`, `n.Coprime 6`, and `¬ (n = 1 ∧ k = 1)`, there exists a set of `3` mutually
orthogoval `AffineSpaceOn F (2 * k) (Fin (2 * k) → F)` spaces. -/
theorem exists_three_isMutuallyOrthogoval_ag_even_char_two_of_card
    {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hcop : n.Coprime 6) (hne : ¬ (n = 1 ∧ k = 1))
    (hcard : Nat.card F = 2 ^ n) :
    ∃ calS : Finset (AffineSpaceOn F (2 * k) (Fin (2 * k) → F)), calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (2 * k) (Fin (2 * k) → F))) := by
  by_cases hn2 : 2 ≤ n
  · rw [mul_comm 2 k]
    exact exists_isMutuallyOrthogoval_ag_mul_right hk
      (exists_three_isMutuallyOrthogoval_ag_two_char_two hn2 hcop hcard)
  · obtain rfl : n = 1 := by omega
    rw [pow_one] at hcard
    exact exists_three_isMutuallyOrthogoval_ag_two_f2_higher (by omega) hcard

/-- Sharp repaired `\label{thm:3-lo-ag2k-f2n}` on `GaloisField 2 n`: for `1 ≤ n`, `1 ≤ k`,
`n.Coprime 6`, and `¬ (n = 1 ∧ k = 1)`, there exists a set of `3` mutually orthogoval
$\mathrm{AG}(2k, \mathbb{F}_{2^n})$ spaces. -/
theorem exists_three_isMutuallyOrthogoval_ag_even_char_two {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hcop : n.Coprime 6) (hne : ¬ (n = 1 ∧ k = 1)) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 2 n) (2 * k) (Fin (2 * k) → GaloisField 2 n)),
      calS.card = 3 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 n) (2 * k) (Fin (2 * k) → GaloisField 2 n))) :=
  exists_three_isMutuallyOrthogoval_ag_even_char_two_of_card hn hk hcop hne
    (GaloisField.card 2 n (by omega))

/-! ### 4. `\label{thm:seven-f4-f8}`: $\mathrm{AG}(2k, \mathbb{F}_4)$ and
$\mathrm{AG}(2k, \mathbb{F}_8)$ -/

private def toPair {F : Type*} (v : Fin 2 → F) : F × F := (v 0, v 1)

private def ofPair {F : Type*} (p : F × F) : Fin 2 → F := fun i ↦ if i = 0 then p.1 else p.2

private lemma ofPair_toPair {F : Type*} (v : Fin 2 → F) : ofPair (toPair v) = v := by
  ext i; fin_cases i <;> rfl

private lemma toPair_ofPair {F : Type*} (p : F × F) : toPair (ofPair p) = p := by ext <;> rfl

private def originLinePtPair {F : Type*} [Field F] : Option F → F → F × F
  | none, t => (t, 0)
  | some a, t => (a * t, t)

private def onOriginLinePair {F : Type*} [Field F] [DecidableEq F] : Option F → F × F → Bool
  | none, p => decide (p.2 = 0)
  | some a, p => decide (p.1 = a * p.2)

private lemma exists_seven_of_pair_iter {F K : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field K] [Finite K] (elems : List F) (helem : ∀ t : F, t ∈ elems)
    (hcardF : Nat.card F = Nat.card K) (hgt : 2 < Nat.card F) (T : F × F → F × F)
    (hadd : ∀ p q : F × F, T (p.1 + q.1, p.2 + q.2) = ((T p).1 + (T q).1, (T p).2 + (T q).2))
    (hseven : ∀ p : F × F, T^[7] p = p)
    (hcheck : ∀ i ∈ ([1, 2, 3, 4, 5, 6] : List ℕ),
      (none :: elems.map some).all (fun s₁ ↦ (none :: elems.map some).all (fun s₂ ↦
        decide (elems.countP (fun t ↦
          onOriginLinePair s₂ (T^[i] (originLinePtPair s₁ t))) ≤ 2))) = true) :
    ∃ calS : Finset (AffineSpaceOn K 2 (Fin 2 → K)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K 2 (Fin 2 → K))) := by
  classical
  have hiter_of : ∀ k p, (fun v ↦ ofPair (T (toPair v)))^[k] (ofPair p) = ofPair (T^[k] p) := by
    intro k; induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', ih, toPair_ofPair, ← Function.iterate_succ_apply' T k p]
  let f : Equiv.Perm (Fin 2 → F) :=
    { toFun := fun v ↦ ofPair (T (toPair v))
      invFun := fun v ↦ ofPair (T^[6] (toPair v))
      left_inv := fun v ↦ by
        dsimp only
        rw [toPair_ofPair, ← Function.iterate_succ_apply T 6 (toPair v), hseven, ofPair_toPair]
      right_inv := fun v ↦ by
        dsimp only
        rw [toPair_ofPair, ← Function.iterate_succ_apply' T 6 (toPair v), hseven, ofPair_toPair] }
  have hf_pow : ∀ k (v : Fin 2 → F), (f ^ k) v = ofPair (T^[k] (toPair v)) := fun k v ↦ by
    rw [← Equiv.Perm.iterate_eq_pow]
    change (fun v ↦ ofPair (T (toPair v)))^[k] v = ofPair (T^[k] (toPair v))
    calc (fun v ↦ ofPair (T (toPair v)))^[k] v
        = (fun v ↦ ofPair (T (toPair v)))^[k] (ofPair (toPair v)) := by rw [ofPair_toPair]
      _ = ofPair (T^[k] (toPair v)) := hiter_of k (toPair v)
  have hT_add : ∀ k p q, T^[k] (p.1 + q.1, p.2 + q.2) =
      ((T^[k] p).1 + (T^[k] q).1, (T^[k] p).2 + (T^[k] q).2) := by
    intro k; induction k with
    | zero => intro p q; rfl
    | succ k ih =>
      intro p q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, hadd]
  have hf_add : ∀ k u v, (f ^ k) (u + v) = (f ^ k) u + (f ^ k) v := fun k u v ↦ by
    simp only [hf_pow]
    rw [show toPair (u + v) = ((toPair u).1 + (toPair v).1, (toPair u).2 + (toPair v).2) from rfl,
      hT_add]
    ext j; fin_cases j <;> rfl
  refine transferFinsetOfCardEq hcardF ?_
  have hirr := (AffineSpaceOn.std F 2).not_isOrthogoval_self (by omega) hgt
  obtain ⟨calS, hcardS, -, horth⟩ :=
    AffineSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul (S := AffineSpaceOn.std F 2)
      (f := f) (n := 6) hirr fun i hi1 hi6 ↦ by
        refine isOrthomorphism_of_add_origin_bound (f ^ i) (hf_add i) fun a b ha hb ↦
          ⟨Set.toFinite _, ?_⟩
        let s₁ : Option F := if b 1 = 0 then none else some (b 0 / b 1)
        let s₂ : Option F := if a 1 = 0 then none else some (a 0 / a 1)
        let t₀ : F → F := fun w ↦ if b 1 = 0 then w * b 0 else w * b 1
        have ht₀_inj : Function.Injective t₀ := by
          by_cases hb1 : b 1 = 0
          · have hb0 : b 0 ≠ 0 := fun h ↦ hb (by ext j; fin_cases j <;> assumption)
            simpa [t₀, hb1] using mul_left_injective₀ hb0
          · simpa [t₀, hb1] using mul_left_injective₀ hb1
        let p : F → Bool := fun t ↦ onOriginLinePair s₂ (T^[i] (originLinePtPair s₁ t))
        let S : Finset F := (elems.filter p).toFinset
        have hi_mem : i ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by interval_cases i <;> decide
        have hs_mem : ∀ s : Option F, s ∈ none :: elems.map some := fun s ↦ by
          cases s <;> simp [helem]
        have hcount := of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp (hcheck i hi_mem) s₁ (hs_mem s₁)) s₂ (hs_mem s₂))
        have hS_card : S.card ≤ 2 :=
          (List.toFinset_card_le _).trans (by rwa [← List.countP_eq_length_filter])
        have hsub : t₀ '' { w : F | ∃ v : F, (f ^ i) (w • b) = v • a } ⊆ (S : Set F) := by
          rintro _ ⟨w, ⟨v, hv⟩, rfl⟩
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
          refine ⟨helem _, ?_⟩
          have hwb : toPair (w • b) = originLinePtPair s₁ (t₀ w) := by
            dsimp only [s₁, t₀]; split_ifs with hb1
            · ext <;> simp [toPair, originLinePtPair, hb1]
            · ext <;> simp [toPair, originLinePtPair]; field_simp [hb1]
          have hfi : T^[i] (originLinePtPair s₁ (t₀ w)) = (v * a 0, v * a 1) := by
            rw [← hwb, ← toPair_ofPair (T^[i] (toPair (w • b))), ← hf_pow, hv]; rfl
          change onOriginLinePair s₂ (T^[i] (originLinePtPair s₁ (t₀ w))) = true
          rw [hfi]; dsimp only [s₂]; split_ifs with ha1
          · simp [onOriginLinePair, ha1]
          · simp [onOriginLinePair, decide_eq_true_eq]; field_simp [ha1]
        have hle := Set.ncard_le_ncard hsub S.finite_toSet
        rw [Set.ncard_image_of_injective _ ht₀_inj, Set.ncard_coe_finset] at hle
        exact hle.trans hS_card
  exact ⟨calS, hcardS, horth⟩

private structure F4 where
  b0 : Bool
  b1 : Bool
  deriving DecidableEq

private def f4List : List F4 := [⟨false, false⟩, ⟨true, false⟩, ⟨false, true⟩, ⟨true, true⟩]

private instance instFintypeF4 : Fintype F4 :=
  ⟨⟨f4List, by decide⟩, fun x ↦ by rcases x with ⟨_ | _, _ | _⟩ <;> decide⟩

private def f4Add (a b : F4) : F4 := ⟨xor a.b0 b.b0, xor a.b1 b.b1⟩
private def f4Mul (a b : F4) : F4 :=
  ⟨xor (a.b0 && b.b0) (a.b1 && b.b1),
   xor (xor (a.b0 && b.b1) (a.b1 && b.b0)) (a.b1 && b.b1)⟩
private def f4Inv : F4 → F4
  | ⟨false, false⟩ => ⟨false, false⟩ | ⟨true, false⟩ => ⟨true, false⟩
  | ⟨false, true⟩ => ⟨true, true⟩ | ⟨true, true⟩ => ⟨false, true⟩

private instance instCommRingF4 : CommRing F4 :=
  { zero := ⟨false, false⟩, one := ⟨true, false⟩, add := f4Add, neg := id, sub := f4Add,
    mul := f4Mul, nsmul := @nsmulRec F4 ⟨⟨false, false⟩⟩ ⟨f4Add⟩,
    zsmul := @zsmulRec F4 ⟨⟨false, false⟩⟩ ⟨f4Add⟩ ⟨id⟩
      (@nsmulRec F4 ⟨⟨false, false⟩⟩ ⟨f4Add⟩),
    add_assoc := by decide, zero_add := by decide, add_zero := by decide,
    add_comm := by decide, mul_assoc := by decide, one_mul := by decide, mul_one := by decide,
    zero_mul := by decide, mul_zero := by decide, left_distrib := by decide,
    right_distrib := by decide, neg_add_cancel := by decide,
    sub_eq_add_neg := fun _ _ ↦ rfl, mul_comm := by decide }

private instance instInvF4 : Inv F4 := ⟨f4Inv⟩
private instance instDivF4 : Div F4 := ⟨fun a b ↦ f4Mul a (f4Inv b)⟩
private instance instNNRatCastF4 : NNRatCast F4 := ⟨NNRat.castRec⟩
private instance instRatCastF4 : RatCast F4 := ⟨Rat.castRec⟩
private instance instFieldF4 : Field F4 :=
  { exists_pair_ne := ⟨0, 1, by decide⟩, mul_inv_cancel := by decide, inv_zero := by decide,
    nnqsmul := fun q a ↦ (q : F4) * a, qsmul := fun q a ↦ (q : F4) * a }

private def matF4Pair (p : F4 × F4) : F4 × F4 :=
  (⟨p.2.b1, xor p.1.b0 p.2.b0⟩, ⟨xor p.1.b1 p.2.b0, p.2.b0⟩)

/-- `CIJSSS2022` Theorem 3.19 ($\mathbb{F}_4$): over any finite field `F` of cardinality `4`,
there exists a set of `7` mutually orthogoval $\mathrm{AG}(2, F)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_two_f4_of_card {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 4) :
    ∃ calS : Finset (AffineSpaceOn F 2 (Fin 2 → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 2 (Fin 2 → F))) := by
  refine exists_seven_of_pair_iter f4List (fun t ↦ by rcases t with ⟨_ | _, _ | _⟩ <;> decide)
    (by rw [Nat.card_eq_fintype_card, hcard]; decide)
    (by rw [Nat.card_eq_fintype_card]; decide) matF4Pair ?_ (by decide) ?_
  · intro ⟨a, b⟩ ⟨c, d⟩
    change matF4Pair (f4Add a c, f4Add b d) =
      (f4Add (matF4Pair (a, b)).1 (matF4Pair (c, d)).1,
       f4Add (matF4Pair (a, b)).2 (matF4Pair (c, d)).2)
    simp only [matF4Pair, f4Add]
    exact Prod.ext
      (by congr 1; simp only [Bool.xor_left_comm, Bool.xor_comm])
      (by congr 1; simp only [Bool.xor_left_comm, Bool.xor_comm])
  · exact (by decide : ∀ i ∈ ([1, 2, 3, 4, 5, 6] : List ℕ),
      (none :: f4List.map some).all (fun s₁ ↦ (none :: f4List.map some).all (fun s₂ ↦
        decide (f4List.countP (fun t ↦
          onOriginLinePair s₂ (matF4Pair^[i] (originLinePtPair s₁ t))) ≤ 2))) = true)

/-- Even-dimensional $\mathrm{AG}(2k, F)$ family (`\label{thm:seven-f4-f8}`, $\mathbb{F}_4$) over
any finite field `F` of cardinality `4`: for all `1 ≤ k`, there exist `7` mutually orthogoval
$\mathrm{AG}(2k, F)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_even_f4_of_card {F : Type*} [Field F] [Finite F]
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card F = 4) :
    ∃ calS : Finset (AffineSpaceOn F (2 * k) (Fin (2 * k) → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (2 * k) (Fin (2 * k) → F))) := by
  rw [mul_comm 2 k]
  exact exists_isMutuallyOrthogoval_ag_mul_right hk
    (exists_seven_isMutuallyOrthogoval_ag_two_f4_of_card hcard)

/-- Even-dimensional $\mathrm{AG}(2k, \mathbb{F}_4)$ family (`\label{thm:seven-f4-f8}`) on
`GaloisField 2 2`: for all `1 ≤ k`, there exist `7` mutually orthogoval
$\mathrm{AG}(2k, \mathbb{F}_4)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_even_f4 {k : ℕ} (hk : 1 ≤ k) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 2 2) (2 * k) (Fin (2 * k) → GaloisField 2 2)),
      calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 2) (2 * k) (Fin (2 * k) → GaloisField 2 2))) :=
  exists_seven_isMutuallyOrthogoval_ag_even_f4_of_card hk
    (by rw [GaloisField.card 2 2 (by omega)]; norm_num)

private structure F8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  deriving DecidableEq

private def f8List : List F8 :=
  [⟨false, false, false⟩, ⟨true, false, false⟩, ⟨false, true, false⟩, ⟨true, true, false⟩,
   ⟨false, false, true⟩, ⟨true, false, true⟩, ⟨false, true, true⟩, ⟨true, true, true⟩]

private instance instFintypeF8 : Fintype F8 :=
  ⟨⟨f8List, by decide⟩, fun x ↦ by rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> decide⟩

private def f8Add (a b : F8) : F8 := ⟨xor a.b0 b.b0, xor a.b1 b.b1, xor a.b2 b.b2⟩
private def f8Mul (a b : F8) : F8 :=
  let t0 := a.b0 && b.b0; let t1 := xor (a.b0 && b.b1) (a.b1 && b.b0)
  let t2 := xor (xor (a.b0 && b.b2) (a.b1 && b.b1)) (a.b2 && b.b0)
  let t3 := xor (a.b1 && b.b2) (a.b2 && b.b1); let t4 := a.b2 && b.b2
  ⟨xor t0 t3, xor (xor t1 t3) t4, xor t2 t4⟩
private def f8Inv : F8 → F8
  | ⟨false, false, false⟩ => ⟨false, false, false⟩ | ⟨true, false, false⟩ => ⟨true, false, false⟩
  | ⟨false, true, false⟩ => ⟨true, false, true⟩ | ⟨true, false, true⟩ => ⟨false, true, false⟩
  | ⟨false, false, true⟩ => ⟨true, true, true⟩ | ⟨true, true, true⟩ => ⟨false, false, true⟩
  | ⟨true, true, false⟩ => ⟨false, true, true⟩ | ⟨false, true, true⟩ => ⟨true, true, false⟩

private instance instCommRingF8 : CommRing F8 :=
  { zero := ⟨false, false, false⟩, one := ⟨true, false, false⟩, add := f8Add, neg := id,
    sub := f8Add, mul := f8Mul, nsmul := @nsmulRec F8 ⟨⟨false, false, false⟩⟩ ⟨f8Add⟩,
    zsmul := @zsmulRec F8 ⟨⟨false, false, false⟩⟩ ⟨f8Add⟩ ⟨id⟩
      (@nsmulRec F8 ⟨⟨false, false, false⟩⟩ ⟨f8Add⟩),
    add_assoc := by intro a b c; revert b c; rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> decide,
    zero_add := by decide, add_zero := by decide, add_comm := by decide,
    mul_assoc := by intro a b c; revert b c; rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> decide,
    one_mul := by decide, mul_one := by decide, zero_mul := by decide, mul_zero := by decide,
    left_distrib := by intro a b c; revert b c; rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> decide,
    right_distrib := by intro a b c; revert b c; rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> decide,
    neg_add_cancel := by decide, sub_eq_add_neg := fun _ _ ↦ rfl, mul_comm := by decide }

private instance instInvF8 : Inv F8 := ⟨f8Inv⟩
private instance instDivF8 : Div F8 := ⟨fun a b ↦ f8Mul a (f8Inv b)⟩
private instance instNNRatCastF8 : NNRatCast F8 := ⟨NNRat.castRec⟩
private instance instRatCastF8 : RatCast F8 := ⟨Rat.castRec⟩
private instance instFieldF8 : Field F8 :=
  { exists_pair_ne := ⟨0, 1, by decide⟩, mul_inv_cancel := by decide, inv_zero := by decide,
    nnqsmul := fun q a ↦ (q : F8) * a, qsmul := fun q a ↦ (q : F8) * a }

private def matF8Pair (p : F8 × F8) : F8 × F8 :=
  let x := p.1; let y := p.2
  (⟨xor (xor x.b0 x.b1) (xor x.b2 y.b2), xor x.b0 (xor y.b0 y.b1), xor x.b1 (xor x.b2 y.b2)⟩,
   ⟨xor x.b2 (xor y.b0 y.b2), xor (xor x.b0 x.b1) (xor y.b0 y.b1), xor x.b2 (xor y.b0 y.b1)⟩)

private def f8StepCount (k : ℕ) (s₁ s₂ : Option F8) : ℕ :=
  f8List.countP fun t ↦ onOriginLinePair s₂ (matF8Pair^[k] (originLinePtPair s₁ t))

private lemma checkF8Pow_one : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 1 s₁ s₂ ≤ 2)) = true := by decide
private lemma checkF8Pow_two : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 2 s₁ s₂ ≤ 2)) = true := by decide
private lemma checkF8Pow_three : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 3 s₁ s₂ ≤ 2)) = true := by decide
private lemma checkF8Pow_four : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 4 s₁ s₂ ≤ 2)) = true := by decide
private lemma checkF8Pow_five : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 5 s₁ s₂ ≤ 2)) = true := by decide
private lemma checkF8Pow_six : ∀ s₁ ∈ (none :: f8List.map some),
    (none :: f8List.map some).all (fun s₂ ↦ decide (f8StepCount 6 s₁ s₂ ≤ 2)) = true := by decide

/-- `CIJSSS2022` Theorem 3.19 ($\mathbb{F}_8$): over any finite field `F` of cardinality `8`,
there exists a set of `7` mutually orthogoval $\mathrm{AG}(2, F)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_two_f8_of_card {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 8) :
    ∃ calS : Finset (AffineSpaceOn F 2 (Fin 2 → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 2 (Fin 2 → F))) := by
  refine exists_seven_of_pair_iter f8List
    (fun t ↦ by rcases t with ⟨_ | _, _ | _, _ | _⟩ <;> decide)
    (by rw [Nat.card_eq_fintype_card, hcard]; decide)
    (by rw [Nat.card_eq_fintype_card]; decide) matF8Pair ?_ ?_ ?_
  · intro ⟨a, b⟩ ⟨c, d⟩
    change matF8Pair (f8Add a c, f8Add b d) =
      (f8Add (matF8Pair (a, b)).1 (matF8Pair (c, d)).1,
       f8Add (matF8Pair (a, b)).2 (matF8Pair (c, d)).2)
    simp only [matF8Pair, f8Add]
    exact Prod.ext
      (by congr 1; simp only [Bool.xor_left_comm, Bool.xor_comm])
      (by congr 1; simp only [Bool.xor_left_comm, Bool.xor_comm])
  · intro ⟨x, y⟩; revert y; rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> decide
  · intro i hi
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simpa using hi
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.all_eq_true.mpr checkF8Pow_one
    · exact List.all_eq_true.mpr checkF8Pow_two
    · exact List.all_eq_true.mpr checkF8Pow_three
    · exact List.all_eq_true.mpr checkF8Pow_four
    · exact List.all_eq_true.mpr checkF8Pow_five
    · exact List.all_eq_true.mpr checkF8Pow_six

/-- Even-dimensional $\mathrm{AG}(2k, F)$ family (`\label{thm:seven-f4-f8}`, $\mathbb{F}_8$) over
any finite field `F` of cardinality `8`: for all `1 ≤ k`, there exist `7` mutually orthogoval
$\mathrm{AG}(2k, F)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_even_f8_of_card {F : Type*} [Field F] [Finite F]
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card F = 8) :
    ∃ calS : Finset (AffineSpaceOn F (2 * k) (Fin (2 * k) → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (2 * k) (Fin (2 * k) → F))) := by
  rw [mul_comm 2 k]
  exact exists_isMutuallyOrthogoval_ag_mul_right hk
    (exists_seven_isMutuallyOrthogoval_ag_two_f8_of_card hcard)

/-- Even-dimensional $\mathrm{AG}(2k, \mathbb{F}_8)$ family (`\label{thm:seven-f4-f8}`) on
`GaloisField 2 3`: for all `1 ≤ k`, there exist `7` mutually orthogoval
$\mathrm{AG}(2k, \mathbb{F}_8)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_even_f8 {k : ℕ} (hk : 1 ≤ k) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 2 3) (2 * k) (Fin (2 * k) → GaloisField 2 3)),
      calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 3) (2 * k) (Fin (2 * k) → GaloisField 2 3))) :=
  exists_seven_isMutuallyOrthogoval_ag_even_f8_of_card hk
    (by rw [GaloisField.card 2 3 (by omega)]; norm_num)

/-! ### 5. Eight Mutually Orthogoval $\mathrm{AG}(3, \mathbb{F}_3)$ and All Dimensions $\ge 2$ -/

private lemma isOrthomorphism_of_zmod_three_triple_sum_ne_zero {d : ℕ}
    (σ : Equiv.Perm (Fin d → ZMod 3))
    (h : ∀ x y z : Fin d → ZMod 3, x ≠ y → x ≠ z → y ≠ z → x + y + z = 0 →
      σ x + σ y + σ z ≠ 0) :
    (AffineSpaceOn.std (ZMod 3) d).IsOrthomorphism σ := by
  classical
  have hline : ∀ l ∈ (AffineSpaceOn.std (ZMod 3) d).lines,
      ∃ x₀ x₁ x₂ : Fin d → ZMod 3, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
        l = ({x₀, x₁, x₂} : Finset (Fin d → ZMod 3)) ∧ x₀ + x₁ + x₂ = 0 := by
    intro l hl
    obtain ⟨p₀, v, hv, rfl⟩ := exists_point_dir_of_mem_lines_std' hl
    let x₀ := p₀; let x₁ := p₀ + v; let x₂ := p₀ + (2 : ZMod 3) • v
    have h01 : x₀ ≠ x₁ := fun heq ↦ hv (add_left_cancel (heq.symm.trans (add_zero p₀).symm))
    have h02 : x₀ ≠ x₂ := fun heq ↦
      hv ((smul_eq_zero.mp (add_left_cancel (heq.symm.trans (add_zero p₀).symm))).resolve_left
        (by decide))
    have h12 : x₁ ≠ x₂ := fun heq ↦ by
      have hz : ((2 : ZMod 3) - 1) • v = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]; exact (add_left_cancel heq).symm
      exact hv ((smul_eq_zero.mp hz).resolve_left (by decide))
    refine ⟨x₀, x₁, x₂, h01, h02, h12, ?_, ?_⟩
    · ext u; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl⟩; fin_cases t
        · left; change p₀ + (0 : ZMod 3) • v = p₀; rw [zero_smul, add_zero]
        · right; left; change p₀ + (1 : ZMod 3) • v = p₀ + v; rw [one_smul]
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [x₁]⟩
        · exact ⟨2, rfl⟩
    · ext i; have h3 : (3 : ZMod 3) = 0 := by decide
      simp only [x₀, x₁, x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc p₀ i + (p₀ i + v i) + (p₀ i + 2 * v i) = 3 * p₀ i + 3 * v i := by ring
        _ = 0 := by rw [h3]; ring
  have hsum3 : ∀ {a b c : Fin d → ZMod 3}, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin d → ZMod 3)).sum id = a + b + c := fun hab hac hbc ↦ by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, id, id, id, add_assoc]
  rw [AffineSpaceOn.isOrthomorphism_iff]; intro l hl
  rw [AffineSpaceOn.isCap_iff_forall_three_not_collinear]
  rintro ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hy01, hy02, hy12, l', hl', hy₀', hy₁', hy₂'⟩
  obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, rfl, hxsum⟩ := hline l hl
  obtain ⟨z₀, z₁, z₂, hz01, hz02, hz12, rfl, hzsum⟩ := hline l' hl'
  have hmem_im : ∀ {y}, y ∈ σ '' (({x₀, x₁, x₂} : Finset _) : Set _) →
      y = σ x₀ ∨ y = σ x₁ ∨ y = σ x₂ := by
    rintro y ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> tauto
  have hy_sub1 : ({y₀, y₁, y₂} : Finset (Fin d → ZMod 3)) ⊆ {σ x₀, σ x₁, σ x₂} := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact hmem_im hy₀
    · exact hmem_im hy₁
    · exact hmem_im hy₂
  have hy_sub2 : ({y₀, y₁, y₂} : Finset (Fin d → ZMod 3)) ⊆ {z₀, z₁, z₂} := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl <;> simp_all only [Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
  have hcard_y : ({y₀, y₁, y₂} : Finset (Fin d → ZMod 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy01, hy02]), Finset.card_pair hy12]
  have hle3 : ∀ s t u : Fin d → ZMod 3, ({s, t, u} : Finset (Fin d → ZMod 3)).card ≤ 3 :=
    fun _ _ _ ↦ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have heq_x := Finset.eq_of_subset_of_card_le hy_sub1 ((hle3 _ _ _).trans hcard_y.symm.le)
  have heq_z := Finset.eq_of_subset_of_card_le hy_sub2 ((hle3 _ _ _).trans hcard_y.symm.le)
  have hsum_eq : σ x₀ + σ x₁ + σ x₂ = z₀ + z₁ + z₂ := by
    rw [← hsum3 (σ.injective.ne hx01) (σ.injective.ne hx02) (σ.injective.ne hx12),
      ← heq_x, heq_z, hsum3 hz01 hz02 hz12]
  exact h x₀ x₁ x₂ hx01 hx02 hx12 hxsum (hsum_eq.trans hzsum)

private lemma exists_ordered_triple_of_ne {N : ℕ} {P : Fin N → Fin N → Fin N → Prop}
    (hsym12 : ∀ a b c, P a b c → P b a c) (hsym23 : ∀ a b c, P a b c → P a c b)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hP : P a b c) :
    ∃ x y z : Fin N, x < y ∧ y < z ∧ P x y z := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨a, b, c, h1, h2, hP⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · exact ⟨a, c, b, h3, h2, hsym23 _ _ _ hP⟩
      · exact ⟨c, a, b, h3, h1, hsym12 _ _ _ (hsym23 _ _ _ hP)⟩
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · exact ⟨b, a, c, h1, h2, hsym12 _ _ _ hP⟩
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨b, c, a, h3, h2, hsym23 _ _ _ (hsym12 _ _ _ hP)⟩
      · exact ⟨c, b, a, h3, h1, hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ hP))⟩

private def zmod3Lines {N : ℕ} (addE : Fin N → Fin N → Fin N) (negE : Fin N → Fin N) :
    List (Fin N × Fin N × Fin N) :=
  (List.finRange N).flatMap fun a ↦
    ((List.finRange N).filter fun b ↦ decide (a < b ∧ b < negE (addE a b))).map
      fun b ↦ (a, b, negE (addE a b))

private lemma isOrthomorphism_of_zmod_three_enc {d N : ℕ} [NeZero N]
    (e : Fin N ≃ (Fin d → ZMod 3)) (addE : Fin N → Fin N → Fin N) (negE : Fin N → Fin N)
    (hadd : ∀ x y, e (addE x y) = e x + e y) (hneg : ∀ x, e (negE x) = -e x)
    (hzero : e 0 = 0) (p : Equiv.Perm (Fin N))
    (hc : (zmod3Lines addE negE).all
      (fun t ↦ decide (addE (addE (p t.1) (p t.2.1)) (p t.2.2) ≠ 0)) = true) :
    (AffineSpaceOn.std (ZMod 3) d).IsOrthomorphism (e.permCongr p) := by
  refine isOrthomorphism_of_zmod_three_triple_sum_ne_zero _ fun x y z hxy hxz hyz hsum hσ ↦ ?_
  let a := e.symm x; let b := e.symm y; let c := e.symm z
  obtain ⟨u, v, w, huv, hvw, hu1, hu2⟩ := exists_ordered_triple_of_ne
    (P := fun u v w ↦ e u + e v + e w = 0 ∧ e (p u) + e (p v) + e (p w) = 0)
    (fun u v w ⟨h1, h2⟩ ↦
      ⟨by rw [add_comm (e v)]; exact h1, by rw [add_comm (e (p v))]; exact h2⟩)
    (fun u v w ⟨h1, h2⟩ ↦ ⟨by rw [add_assoc, add_comm (e w), ← add_assoc]; exact h1,
      by rw [add_assoc, add_comm (e (p w)), ← add_assoc]; exact h2⟩)
    (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)
    ⟨by simpa [a, b, c] using hsum, by simpa [a, b, c, Equiv.permCongr_apply] using hσ⟩
  have hw_eq : w = negE (addE u v) :=
    e.injective (by rw [hneg, hadd]; exact eq_neg_of_add_eq_zero_right hu1)
  have hmem : (u, v, w) ∈ zmod3Lines addE negE := by
    rw [hw_eq]; refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨huv, hw_eq ▸ hvw⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp hc (u, v, w) hmem)
    (e.injective (by rw [hadd, hadd, hzero]; exact hu2))

private def sigmaAG33Fun (x : Fin 27) : Fin 27 :=
  match x.1 with
  | 2 => 24 | 24 => 23 | 23 => 10 | 10 => 25 | 25 => 7 | 7 => 3 | 3 => 5 | 5 => 2
  | 4 => 6 | 6 => 11 | 11 => 15 | 15 => 13 | 13 => 12 | 12 => 9 | 9 => 19 | 19 => 4
  | 8 => 21 | 21 => 22 | 22 => 16 | 16 => 17 | 17 => 18 | 18 => 20 | 20 => 26 | 26 => 8
  | _ => x

/-- The explicit order-8 permutation `σ` on `Fin 27` (`9a + 3b + c` encoding of $\mathbb{F}_3^3$)
from Section 2 (lines 252–265) of `higher-dimensions.tex`, with cycle decomposition
`(2,24,23,10,25,7,3,5)(4,6,11,15,13,12,9,19)(8,21,22,16,17,18,20,26)`. -/
def sigmaAG33 : Equiv.Perm (Fin 27) where
  toFun := sigmaAG33Fun
  invFun := sigmaAG33Fun^[7]
  left_inv := by decide
  right_inv := by decide

lemma sigmaAG33_def : (sigmaAG33 : Fin 27 → Fin 27) = fun x ↦
    match x.1 with
    | 2 => 24 | 24 => 23 | 23 => 10 | 10 => 25 | 25 => 7 | 7 => 3 | 3 => 5 | 5 => 2
    | 4 => 6 | 6 => 11 | 11 => 15 | 15 => 13 | 13 => 12 | 12 => 9 | 9 => 19 | 19 => 4
    | 8 => 21 | 21 => 22 | 22 => 16 | 16 => 17 | 17 => 18 | 18 => 20 | 20 => 26 | 26 => 8
    | _ => x := by rfl

@[simp] lemma sigmaAG33_apply (x : Fin 27) : sigmaAG33 x =
    match x.1 with
    | 2 => 24 | 24 => 23 | 23 => 10 | 10 => 25 | 25 => 7 | 7 => 3 | 3 => 5 | 5 => 2
    | 4 => 6 | 6 => 11 | 11 => 15 | 15 => 13 | 13 => 12 | 12 => 9 | 9 => 19 | 19 => 4
    | 8 => 21 | 21 => 22 | 22 => 16 | 16 => 17 | 17 => 18 | 18 => 20 | 20 => 26 | 26 => 8
    | _ => x := by rfl

theorem sigmaAG33_pow_eight : sigmaAG33 ^ 8 = 1 := by
  ext x; simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id_eq]
  change (sigmaAG33Fun^[8] x).1 = x.1; revert x; decide

private def fin27ToCoordFun (x : Fin 27) : Fin 3 → ZMod 3
  | 0 => ((x.1 / 9 : ℕ) : ZMod 3)
  | 1 => (((x.1 / 3) % 3 : ℕ) : ZMod 3)
  | 2 => ((x.1 % 3 : ℕ) : ZMod 3)

private def fin27ToCoord : Fin 27 ≃ (Fin 3 → ZMod 3) where
  toFun := fin27ToCoordFun
  invFun v := ⟨9 * (v 0).val + 3 * (v 1).val + (v 2).val, by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); have := ZMod.val_lt (v 2); omega⟩
  left_inv := by decide
  right_inv v := by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); have := ZMod.val_lt (v 2)
    ext i; fin_cases i
    · change (((9 * (v 0).val + 3 * (v 1).val + (v 2).val) / 9 : ℕ) : ZMod 3) = v 0
      rw [show (9 * (v 0).val + 3 * (v 1).val + (v 2).val) / 9 = (v 0).val by omega,
        ZMod.natCast_zmod_val]
    · change ((((9 * (v 0).val + 3 * (v 1).val + (v 2).val) / 3) % 3 : ℕ) : ZMod 3) = v 1
      rw [show ((9 * (v 0).val + 3 * (v 1).val + (v 2).val) / 3) % 3 = (v 1).val by omega,
        ZMod.natCast_zmod_val]
    · change (((9 * (v 0).val + 3 * (v 1).val + (v 2).val) % 3 : ℕ) : ZMod 3) = v 2
      rw [show (9 * (v 0).val + 3 * (v 1).val + (v 2).val) % 3 = (v 2).val by omega,
        ZMod.natCast_zmod_val]

private def encAdd27 (x y : Fin 27) : Fin 27 :=
  ⟨9 * ((x.1 / 9 + y.1 / 9) % 3) + 3 * (((x.1 / 3) % 3 + (y.1 / 3) % 3) % 3) +
    (x.1 % 3 + y.1 % 3) % 3, by omega⟩

private def encNeg27 (x : Fin 27) : Fin 27 :=
  ⟨9 * ((3 - x.1 / 9) % 3) + 3 * ((3 - (x.1 / 3) % 3) % 3) + (3 - x.1 % 3) % 3, by omega⟩

private lemma fin27ToCoord_add (x y : Fin 27) :
    fin27ToCoord (encAdd27 x y) = fin27ToCoord x + fin27ToCoord y := by
  let a := (x.1 / 9 + y.1 / 9) % 3
  let b := ((x.1 / 3) % 3 + (y.1 / 3) % 3) % 3
  let c := (x.1 % 3 + y.1 % 3) % 3
  ext i; fin_cases i
  · change (((9 * a + 3 * b + c) / 9 : ℕ) : ZMod 3) = _
    rw [show (9 * a + 3 * b + c) / 9 = a by omega, ZMod.natCast_mod, Nat.cast_add]; rfl
  · change ((((9 * a + 3 * b + c) / 3) % 3 : ℕ) : ZMod 3) = _
    rw [show ((9 * a + 3 * b + c) / 3) % 3 = b by omega, ZMod.natCast_mod, Nat.cast_add]; rfl
  · change (((9 * a + 3 * b + c) % 3 : ℕ) : ZMod 3) = _
    rw [show (9 * a + 3 * b + c) % 3 = c by omega, ZMod.natCast_mod, Nat.cast_add]; rfl

private lemma fin27ToCoord_neg (x : Fin 27) :
    fin27ToCoord (encNeg27 x) = -fin27ToCoord x := by ext i; revert x; fin_cases i <;> decide

private lemma fin27ToCoord_zero : fin27ToCoord 0 = 0 := by ext i; fin_cases i <;> decide

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (k : ℕ) :
    e.permCongr p ^ k = e.permCongr (p ^ k) := by
  induction k with
  | zero => ext x; simp
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext x; simp [Equiv.Perm.mul_apply]

private def ag33LinePred' (k : ℕ) (t : Fin 27 × Fin 27 × Fin 27) : Bool :=
  decide (encAdd27 (encAdd27 (sigmaAG33Fun^[k] t.1) (sigmaAG33Fun^[k] t.2.1))
    (sigmaAG33Fun^[k] t.2.2) ≠ 0)

private lemma zmod3Lines_check_eq (k : ℕ)
    (h : (List.finRange 27).all (fun a ↦ (List.finRange 27).all fun b ↦
      if a < b then
        let c := encNeg27 (encAdd27 a b)
        if b < c then ag33LinePred' k (a, b, c) else true
      else true) = true) :
    (zmod3Lines encAdd27 encNeg27).all (ag33LinePred' k) = true := by
  rw [List.all_eq_true]
  intro t ht
  rw [zmod3Lines, List.mem_flatMap] at ht
  obtain ⟨a, ha, hb⟩ := ht
  rw [List.mem_map] at hb
  obtain ⟨b, hb', rfl⟩ := hb
  rw [List.mem_filter] at hb'
  have hab := of_decide_eq_true hb'.2
  have ha' := List.all_eq_true.mp h a ha
  have hb'' := List.all_eq_true.mp ha' b hb'.1
  simpa [hab.1, hab.2] using hb''

private lemma ag33_row_check (k : ℕ)
    (h : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
      if a < b then
        let c := encNeg27 (encAdd27 a b)
        if b < c then ag33LinePred' k (a, b, c) else true
      else true) = true) :
    (zmod3Lines encAdd27 encNeg27).all (ag33LinePred' k) = true :=
  zmod3Lines_check_eq k (List.all_eq_true.mpr fun a _ ↦ h a)

private lemma ag33_check_1 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 1 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_2 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 2 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_3 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 3 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_4 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 4 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_5 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 5 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_6 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 6 (a, b, c) else true else true) = true := by decide
private lemma ag33_check_7 : ∀ a : Fin 27, (List.finRange 27).all (fun b ↦
    if a < b then let c := encNeg27 (encAdd27 a b)
      if b < c then ag33LinePred' 7 (a, b, c) else true else true) = true := by decide

/-- Eight mutually orthogoval $\mathrm{AG}(3, \mathrm{ZMod}\ 3)$ spaces (Section 2, lines
252–265). -/
theorem exists_eight_isMutuallyOrthogoval_ag_three_zmod_three :
    ∃ calS : Finset (AffineSpaceOn (ZMod 3) 3 (Fin 3 → ZMod 3)), calS.card = 8 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (ZMod 3) 3 (Fin 3 → ZMod 3))) := by
  have hirr := (AffineSpaceOn.std (ZMod 3) 3).not_isOrthogoval_self (by omega) (by simp)
  obtain ⟨calS, hcardS, -, horth⟩ :=
    AffineSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul (S := AffineSpaceOn.std (ZMod 3) 3)
      (f := fin27ToCoord.permCongr sigmaAG33) (n := 7) hirr fun i hi1 hi7 ↦ by
        rw [permCongr_pow]
        refine isOrthomorphism_of_zmod_three_enc fin27ToCoord encAdd27 encNeg27
          fin27ToCoord_add fin27ToCoord_neg fin27ToCoord_zero (sigmaAG33 ^ i) ?_
        have hpow : ∀ x : Fin 27, (sigmaAG33 ^ i) x = sigmaAG33Fun^[i] x := fun x ↦ by
          rw [← Equiv.Perm.iterate_eq_pow]; rfl
        simp_rw [hpow]
        interval_cases i
        · exact ag33_row_check 1 ag33_check_1
        · exact ag33_row_check 2 ag33_check_2
        · exact ag33_row_check 3 ag33_check_3
        · exact ag33_row_check 4 ag33_check_4
        · exact ag33_row_check 5 ag33_check_5
        · exact ag33_row_check 6 ag33_check_6
        · exact ag33_row_check 7 ag33_check_7
  exact ⟨calS, hcardS, horth⟩

/-- Eight mutually orthogoval $\mathrm{AG}(3, F)$ spaces (Section 2, lines 252–265) over any
finite field `F` of cardinality `3`. -/
theorem exists_eight_isMutuallyOrthogoval_ag_three_f3_of_card {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 3) :
    ∃ calS : Finset (AffineSpaceOn F 3 (Fin 3 → F)), calS.card = 8 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 3 (Fin 3 → F))) :=
  transferFinsetOfCardEq (by simpa using hcard.symm)
    exists_eight_isMutuallyOrthogoval_ag_three_zmod_three

/-- Eight mutually orthogoval $\mathrm{AG}(3, \mathbb{F}_3)$ spaces (Section 2, lines 252–265)
on `GaloisField 3 1`. -/
theorem exists_eight_isMutuallyOrthogoval_ag_three_f3 :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 3 1) 3 (Fin 3 → GaloisField 3 1)),
      calS.card = 8 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 3 1) 3 (Fin 3 → GaloisField 3 1))) :=
  exists_eight_isMutuallyOrthogoval_ag_three_f3_of_card
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])

private def sigmaAG23Fun (x : Fin 9) : Fin 9 :=
  match x.1 with | 2 => 3 | 3 => 4 | 4 => 8 | 8 => 5 | 5 => 6 | 6 => 7 | 7 => 2 | _ => x

private def sigmaAG23 : Equiv.Perm (Fin 9) :=
  ⟨sigmaAG23Fun, sigmaAG23Fun^[6], by decide, by decide⟩

private def fin9ToCoordFun (x : Fin 9) : Fin 2 → ZMod 3
  | 0 => ((x.1 / 3 : ℕ) : ZMod 3)
  | 1 => ((x.1 % 3 : ℕ) : ZMod 3)

private def fin9ToCoord : Fin 9 ≃ (Fin 2 → ZMod 3) where
  toFun := fin9ToCoordFun
  invFun v := ⟨3 * (v 0).val + (v 1).val, by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); omega⟩
  left_inv := by decide
  right_inv v := by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1)
    ext i; fin_cases i
    · change (((3 * (v 0).val + (v 1).val) / 3 : ℕ) : ZMod 3) = v 0
      rw [show (3 * (v 0).val + (v 1).val) / 3 = (v 0).val by omega, ZMod.natCast_zmod_val]
    · change (((3 * (v 0).val + (v 1).val) % 3 : ℕ) : ZMod 3) = v 1
      rw [show (3 * (v 0).val + (v 1).val) % 3 = (v 1).val by omega, ZMod.natCast_zmod_val]

private def encAdd9 (x y : Fin 9) : Fin 9 :=
  ⟨3 * ((x.1 / 3 + y.1 / 3) % 3) + (x.1 % 3 + y.1 % 3) % 3, by omega⟩

private def encNeg9 (x : Fin 9) : Fin 9 :=
  ⟨3 * ((3 - x.1 / 3) % 3) + (3 - x.1 % 3) % 3, by omega⟩

private lemma fin9ToCoord_add (x y : Fin 9) :
    fin9ToCoord (encAdd9 x y) = fin9ToCoord x + fin9ToCoord y := by
  ext i; revert x y; fin_cases i <;> decide

private lemma fin9ToCoord_neg (x : Fin 9) : fin9ToCoord (encNeg9 x) = -fin9ToCoord x := by
  ext i; revert x; fin_cases i <;> decide

private lemma fin9ToCoord_zero : fin9ToCoord 0 = 0 := by ext i; fin_cases i <;> decide

/-- Seven mutually orthogoval $\mathrm{AG}(2, \mathrm{ZMod}\ 3)$ spaces via the order-7
permutation `(2,3,4,8,5,6,7)` on `3a + b`. -/
theorem exists_seven_isMutuallyOrthogoval_ag_two_zmod_three :
    ∃ calS : Finset (AffineSpaceOn (ZMod 3) 2 (Fin 2 → ZMod 3)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (ZMod 3) 2 (Fin 2 → ZMod 3))) := by
  have hc : ∀ k ∈ ([1, 2, 3, 4, 5, 6] : List ℕ), (zmod3Lines encAdd9 encNeg9).all (fun t ↦
      decide (encAdd9 (encAdd9 (sigmaAG23Fun^[k] t.1) (sigmaAG23Fun^[k] t.2.1))
        (sigmaAG23Fun^[k] t.2.2) ≠ 0)) = true := by decide
  have hirr := (AffineSpaceOn.std (ZMod 3) 2).not_isOrthogoval_self (by omega) (by simp)
  obtain ⟨calS, hcardS, -, horth⟩ :=
    AffineSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul (S := AffineSpaceOn.std (ZMod 3) 2)
      (f := fin9ToCoord.permCongr sigmaAG23) (n := 6) hirr fun i hi1 hi6 ↦ by
        rw [permCongr_pow]
        refine isOrthomorphism_of_zmod_three_enc fin9ToCoord encAdd9 encNeg9
          fin9ToCoord_add fin9ToCoord_neg fin9ToCoord_zero (sigmaAG23 ^ i) ?_
        have hpow : ∀ x : Fin 9, (sigmaAG23 ^ i) x = sigmaAG23Fun^[i] x := fun x ↦ by
          rw [← Equiv.Perm.iterate_eq_pow]; rfl
        simp_rw [hpow]
        exact hc i (by interval_cases i <;> decide)
  exact ⟨calS, hcardS, horth⟩

/-- Seven mutually orthogoval $\mathrm{AG}(2, F)$ spaces over any finite field `F` of
cardinality `3`. -/
theorem exists_seven_isMutuallyOrthogoval_ag_two_f3_of_card {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 3) :
    ∃ calS : Finset (AffineSpaceOn F 2 (Fin 2 → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F 2 (Fin 2 → F))) :=
  transferFinsetOfCardEq (by simpa using hcard.symm)
    exists_seven_isMutuallyOrthogoval_ag_two_zmod_three

/-- Seven mutually orthogoval $\mathrm{AG}(2, \mathbb{F}_3)$ spaces on `GaloisField 3 1`. -/
theorem exists_seven_isMutuallyOrthogoval_ag_two_f3 :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 3 1) 2 (Fin 2 → GaloisField 3 1)),
      calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 3 1) 2 (Fin 2 → GaloisField 3 1))) :=
  exists_seven_isMutuallyOrthogoval_ag_two_f3_of_card
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])

/-- Dimension-lifted $\mathrm{AG}(r, F)$ family (`\label{thm:lo-ag3-f3}`, lines 267–270) over any
finite field `F` of cardinality `3`: for every dimension `2 ≤ r`, there exists a set of `7`
mutually orthogoval $\mathrm{AG}(r, F)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_f3_of_card {F : Type*} [Field F] [Finite F]
    {r : ℕ} (hr : 2 ≤ r) (hcard : Nat.card F = 3) :
    ∃ calS : Finset (AffineSpaceOn F r (Fin r → F)), calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F r (Fin r → F))) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases lt_trichotomy r 3 with hr2 | rfl | hr4
    · obtain rfl : r = 2 := by omega
      exact exists_seven_isMutuallyOrthogoval_ag_two_f3_of_card hcard
    · obtain ⟨calS, hcardS, horth⟩ := exists_eight_isMutuallyOrthogoval_ag_three_f3_of_card hcard
      obtain ⟨calS', hsub, hcard'⟩ := Finset.exists_subset_card_eq (by omega : 7 ≤ calS.card)
      exact ⟨calS', hcard', horth.mono (Finset.coe_subset.mpr hsub)⟩
    · have hsub : 2 ≤ r - 2 := by omega
      rw [show r = (r - 2) + 2 by omega]
      exact exists_isMutuallyOrthogoval_ag_add (ih (r - 2) (by omega) hsub)
        (exists_seven_isMutuallyOrthogoval_ag_two_f3_of_card hcard)

/-- Dimension-lifted $\mathrm{AG}(r, \mathbb{F}_3)$ family (`\label{thm:lo-ag3-f3}`, lines 267–270)
on `GaloisField 3 1`: for every dimension `2 ≤ r`, there exists a set of `7` mutually orthogoval
$\mathrm{AG}(r, \mathbb{F}_3)$ spaces. -/
theorem exists_seven_isMutuallyOrthogoval_ag_f3 {r : ℕ} (hr : 2 ≤ r) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 3 1) r (Fin r → GaloisField 3 1)),
      calS.card = 7 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 3 1) r (Fin r → GaloisField 3 1))) :=
  exists_seven_isMutuallyOrthogoval_ag_f3_of_card hr
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])

end Papers.arxiv_2403_12860

end

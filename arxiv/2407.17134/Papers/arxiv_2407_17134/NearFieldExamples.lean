module

public import PaperLib.LinearAlgebra.NearVectorSpace.Dickson
public import PaperLib.LinearAlgebra.NearVectorSpace.CoordinateSpace
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Boonzaaier, Sophie Marques,
   Daniella Moore, "Distributive decomposition of near-vector spaces", arXiv:2407.17134,
   https://arxiv.org/abs/2407.17134, DOI: https://doi.org/10.1142/s021949882650088x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Concrete Near-Field Constructions, Multiplication Table Verification, and Counterexamples

Concrete Dickson left near-fields and counterexamples for *Distributive decomposition of
near-vector spaces* (`arXiv:2407.17134v1`) under standard Lean axioms:

1. **Order-25 Dickson near-field (`F52NearField`)**: over `F52 := QuadraticAlgebra (ZMod 5) 3 0`
   with Frobenius `z ↦ z ^ 5 = star z` and index-`2` square subgroup `f52Squares ≤ F52ˣ`.
   Includes piecewise multiplication, non-right-distributivity, distributive subring `ZMod 5`,
   verification of all 619 sound cells of Table 1, refutations of all 6 misprinted cells, and
   additive non-closure of `quasiKernel` on `Fin 2 →₀ F52NearField` and
   `F52NearField × F52NearField`.
2. **Quaternion Dickson near-field (`QuatNearField`)**: over `Quaternion ℚ` with conjugation by `i`
   (`quatConjI`) and even `2`-adic-valuation norm subgroup `quatEvenNormSubgroup`, characterizing
   the distributive subring as `ℚ ⊕ ℚ i` and witnessing non-normality (`+_{λ} = +_{γ}` with
   `γ⁻¹ * λ` distributive while `λ * γ⁻¹` is not).

## Source correspondence (`draft20june2024.tex`)

- Example 4.4 (`\label{5^2}`): `F52`, `f52Squares`, `f52Coupling`, `F52NearField`,
  `f52NearField_mul_eq`, `f52NearField_isDistributiveElem_iff`, `f52NearField_addAt_one_ne_omega`,
  and line 772 witnesses (`f52NearField_{finsupp,prod}_quasiKernel_not_add_closed`).
- Table 1 (`\label{table1}`, lines 788–814): `table1_sound_cells_verified` (619 entries),
  `table1_erratum_L802..L813` (6 misprints). Lemma 3.6(3) (line 470): `QuatNearField`,
  `quatNearField_isDistributiveElem_iff`, `quatGamma`, `quatLambda`,
  `quatNearField_addAt_non_normal_witness`.
-/

public section

namespace Papers.arxiv_2407_17134

open DicksonNearField NearVectorSpace
open scoped NearVectorSpace.CoordinateSpace

/-! ### 1. Finite Dickson near-field of order 25 -/

section OrderTwentyFive

/-- Scoped primality witness for `5`, enabling `Field (ZMod 5)`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The finite field of `25` elements realized as `QuadraticAlgebra (ZMod 5) 3 0`. -/
abbrev F52 : Type := QuadraticAlgebra (ZMod 5) 3 0

/-- `3` is not a square in `ZMod 5`. -/
theorem not_isSquare_three_zmod5 : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩
  exact (by decide : ∀ x : ZMod 5, x * x ≠ 3) r hr.symm

/-- Scoped `Fact (¬ IsSquare (3 : ZMod 5))` enabling `Field F52`. -/
scoped instance instNotIsSquareThreeZMod5 : Fact (¬ IsSquare (3 : ZMod 5)) :=
  ⟨not_isSquare_three_zmod5⟩

/-- The subgroup of squares in `F52ˣ`. -/
def f52Squares : Subgroup F52ˣ :=
  (powMonoidHom 2 : F52ˣ →* F52ˣ).range

/-- Membership in `f52Squares` means being a square in `F52ˣ`. -/
@[simp]
theorem mem_f52Squares_iff (u : F52ˣ) : u ∈ f52Squares ↔ ∃ v : F52ˣ, v ^ 2 = u := by
  rw [f52Squares, MonoidHom.mem_range]; simp [powMonoidHom]

private theorem zmod5_pow_five (r : ZMod 5) : r ^ 5 = r :=
  (by decide : ∀ x : ZMod 5, x ^ 5 = x) r

/-- On `F52`, the fifth-power Frobenius map equals `QuadraticAlgebra` star conjugation. -/
theorem f52_star_eq_pow_five (z : F52) : z ^ 5 = star z := by
  rcases z with ⟨x, y⟩
  have h5 : (⟨x, y⟩ : F52) ^ 5 =
      ⟨x ^ 5 + 30 * x ^ 3 * y ^ 2 + 45 * x * y ^ 4,
       5 * x ^ 4 * y + 30 * x ^ 2 * y ^ 3 + 9 * y ^ 5⟩ := by
    ext <;> simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;> ring
  rw [h5, zmod5_pow_five x, zmod5_pow_five y]
  have hmod : (30 : ZMod 5) = 0 ∧ (45 : ZMod 5) = 0 ∧ (5 : ZMod 5) = 0 ∧ (9 : ZMod 5) = -1 := by
    decide
  ext <;> simp [hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2]

private theorem zmod5_norm_sq_or {r : ZMod 5} (hr : r ≠ 0) : r ^ 2 = 1 ∨ r ^ 2 = -1 :=
  (by decide : ∀ x : ZMod 5, x ≠ 0 → x ^ 2 = 1 ∨ x ^ 2 = -1) r hr

private theorem zmod5_sq_sq_eq_one_of_ne_zero {r : ZMod 5} (hr : r ≠ 0) : (r ^ 2) ^ 2 = 1 := by
  rcases zmod5_norm_sq_or hr with h | h <;> rw [h] <;> decide

private theorem f52_exists_sq_of_norm_sq_eq_one {z : F52}
    (hz : (QuadraticAlgebra.norm z) ^ 2 = 1) : ∃ w : F52, w ^ 2 = z := by
  rw [QuadraticAlgebra.norm_def] at hz; rcases z with ⟨x, y⟩; dsimp only at hz
  have hex : ∀ a b : ZMod 5, (a * a + 0 * a * b - 3 * b * b) ^ 2 = 1 →
      ∃ c d : ZMod 5, c * c + 3 * d * d = a ∧ c * d + d * c + 0 * d * d = b := by decide
  rcases hex x y hz with ⟨c, d, hc, hd⟩
  refine ⟨⟨c, d⟩, ?_⟩
  ext
  · simpa [sq, QuadraticAlgebra.re_mul] using hc
  · simpa [sq, QuadraticAlgebra.im_mul] using hd

/-- A unit `u : F52ˣ` lies in `f52Squares` iff `(QuadraticAlgebra.norm (u : F52)) ^ 2 = 1`. -/
theorem mem_f52Squares_iff_norm_sq_eq_one (u : F52ˣ) :
    u ∈ f52Squares ↔ (QuadraticAlgebra.norm (u : F52)) ^ 2 = 1 := by
  rw [mem_f52Squares_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have hvn : QuadraticAlgebra.norm (v : F52) ≠ 0 := fun h0 ↦
      v.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
    simpa [map_pow] using zmod5_sq_sq_eq_one_of_ne_zero hvn
  · intro hnorm
    rcases f52_exists_sq_of_norm_sq_eq_one hnorm with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hw; exact u.ne_zero hw.symm
    exact ⟨Units.mk0 w hw0, Units.ext hw⟩

/-- For nonzero `z : F52`, `Units.mk0 z hz ∈ f52Squares` iff `IsSquare z`. -/
theorem mem_f52Squares_iff_isSquare {z : F52} (hz : z ≠ 0) :
    Units.mk0 z hz ∈ f52Squares ↔ IsSquare z := by
  rw [mem_f52Squares_iff]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨(v : F52), by simpa [sq] using (congrArg Units.val hv).symm⟩
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, MulZeroClass.mul_zero] at hw; exact hz hw
    exact ⟨Units.mk0 w hw0, Units.ext (by simpa [sq] using hw.symm)⟩

private theorem f52Squares_not_mem_mul_not_mem ⦃u v : F52ˣ⦄
    (hu : u ∉ f52Squares) (hv : v ∉ f52Squares) : u * v ∈ f52Squares := by
  rw [mem_f52Squares_iff_norm_sq_eq_one] at hu hv ⊢
  have hun : QuadraticAlgebra.norm (u : F52) ≠ 0 := fun h0 ↦
    u.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
  have hvn : QuadraticAlgebra.norm (v : F52) ≠ 0 := fun h0 ↦
    v.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
  simp [map_mul, mul_pow, (zmod5_norm_sq_or hun).resolve_left hu,
    (zmod5_norm_sq_or hvn).resolve_left hv]

/-- The subgroup of squares `f52Squares ≤ F52ˣ` has index `2`. -/
theorem f52Squares_index_eq_two : f52Squares.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and']
  have hω : (QuadraticAlgebra.omega : F52) ≠ 0 := fun h ↦ by
    have := congrArg QuadraticAlgebra.im h; revert this; decide
  have hω_nmem : Units.mk0 QuadraticAlgebra.omega hω ∉ f52Squares := by
    rw [mem_f52Squares_iff_norm_sq_eq_one]
    simp only [Units.val_mk0, QuadraticAlgebra.norm_def, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]
    decide
  refine ⟨Units.mk0 QuadraticAlgebra.omega hω, hω_nmem, fun b ↦ ?_⟩
  by_cases hb : b ∈ f52Squares
  · exact Or.inr hb
  · exact Or.inl (f52Squares_not_mem_mul_not_mem hω_nmem hb)

/-- The Dickson coupling on `F52` defined by Frobenius conjugation `z ↦ z ^ 5` and
`f52Squares`. -/
noncomputable def f52Coupling : F52 → F52 ≃+* F52 :=
  DicksonCoupling.couplingOfSubgroup QuadraticAlgebra.starAlgEquiv.toRingEquiv f52Squares

/-- `f52Coupling` is a valid Dickson coupling on `F52`. -/
theorem dicksonCoupling_f52Coupling : DicksonCoupling f52Coupling := by
  refine DicksonCoupling.ofSubgroup QuadraticAlgebra.starAlgEquiv.toRingEquiv
    (fun z ↦ by simp) f52Squares f52Squares_not_mem_mul_not_mem fun u ↦ ?_
  rw [mem_f52Squares_iff_norm_sq_eq_one, mem_f52Squares_iff_norm_sq_eq_one]; simp

/-- Scoped `DicksonCoupling` instance for `f52Coupling`. -/
scoped instance instDicksonCouplingF52 : DicksonCoupling f52Coupling :=
  dicksonCoupling_f52Coupling

/-- The proper finite Dickson near-field of order `25`. -/
abbrev F52NearField : Type := DicksonNearField f52Coupling

/-- `F52NearField` is a `LeftNearField`. -/
@[instance_reducible]
noncomputable def f52NearFieldLeftNearField : LeftNearField F52NearField :=
  instLeftNearField f52Coupling

/-- `F52NearField` has cardinality `25`. -/
theorem f52NearField_card : Nat.card F52NearField = 25 := by
  have e : F52NearField ≃ ZMod 5 × ZMod 5 :=
    (equiv f52Coupling).trans (QuadraticAlgebra.equivProd (3 : ZMod 5) 0)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- Piecewise multiplication formula for `F52NearField`. -/
theorem f52NearField_mul_eq (x y : F52NearField) :
    x * y = by classical exact if IsSquare x.val then ⟨x.val * y.val⟩
      else ⟨x.val * y.val ^ 5⟩ := by
  classical
  apply ext
  rw [mul_val]
  by_cases hx : x.val = 0
  · simp [hx]
  · by_cases hsq : IsSquare x.val
    · have hmem : Units.mk0 x.val hx ∈ f52Squares := (mem_f52Squares_iff_isSquare hx).mpr hsq
      have hφ : f52Coupling x.val = RingEquiv.refl F52 :=
        DicksonCoupling.couplingOfSubgroup_of_mem hx hmem
      simp [hsq, hφ]
    · have hnot : Units.mk0 x.val hx ∉ f52Squares := by rwa [mem_f52Squares_iff_isSquare hx]
      have hφ : f52Coupling x.val = QuadraticAlgebra.starAlgEquiv.toRingEquiv :=
        DicksonCoupling.couplingOfSubgroup_of_notMem hx hnot
      simp [hsq, hφ, f52_star_eq_pow_five]

private theorem f52_one_add_omega_notMem_f52Squares :
    (1 + QuadraticAlgebra.omega : F52) ≠ 0 ∧
      Units.mk0 (1 + QuadraticAlgebra.omega : F52)
        (fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide) ∉
        f52Squares := by
  refine ⟨fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide, ?_⟩
  rw [mem_f52Squares_iff_norm_sq_eq_one, QuadraticAlgebra.norm_def]
  intro hnorm; revert hnorm; decide

private theorem f52_two_add_omega_mem_f52Squares :
    (2 + QuadraticAlgebra.omega : F52) ≠ 0 ∧
      Units.mk0 (2 + QuadraticAlgebra.omega : F52)
        (fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide) ∈
        f52Squares := by
  refine ⟨fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide, ?_⟩
  rw [mem_f52Squares_iff_norm_sq_eq_one, QuadraticAlgebra.norm_def]
  have h2 : (2 + QuadraticAlgebra.omega : F52) = ⟨2, 1⟩ :=
    QuadraticAlgebra.ext (by decide) (by decide)
  simp only [Units.val_mk0, h2]; decide

/-- `F52NearField` fails right distributivity and is therefore not a division ring. -/
theorem f52NearField_not_right_distrib :
    ¬ ∀ a b c : F52NearField, (a + b) * c = a * c + b * c := by
  intro h
  have hv := congrArg DicksonNearField.val
    (h ⟨1⟩ ⟨1 + QuadraticAlgebra.omega⟩ ⟨QuadraticAlgebra.omega⟩)
  have hadd_eq : (1 + (1 + QuadraticAlgebra.omega) : F52) = 2 + QuadraticAlgebra.omega :=
    QuadraticAlgebra.ext (by decide) (by decide)
  have hy := f52_one_add_omega_notMem_f52Squares
  have hs := f52_two_add_omega_mem_f52Squares
  have hφ1 : f52Coupling 1 = RingEquiv.refl F52 := DicksonCoupling.map_one f52Coupling
  have hφs : f52Coupling (2 + QuadraticAlgebra.omega) = RingEquiv.refl F52 :=
    DicksonCoupling.couplingOfSubgroup_of_mem hs.1 hs.2
  have hφy : f52Coupling (1 + QuadraticAlgebra.omega) =
      QuadraticAlgebra.starAlgEquiv.toRingEquiv :=
    DicksonCoupling.couplingOfSubgroup_of_notMem hy.1 hy.2
  simp only [add_val, mul_val, hadd_eq, hφs, hφ1, hφy, RingEquiv.refl_apply] at hv
  have hstar_ω : (QuadraticAlgebra.starAlgEquiv.toRingEquiv : F52 ≃+* F52)
      QuadraticAlgebra.omega = star (QuadraticAlgebra.omega : F52) := rfl
  rw [hstar_ω] at hv
  have hre := congrArg QuadraticAlgebra.re hv
  have h2re : (2 : F52).re = 2 := by decide
  have h2im : (2 : F52).im = 0 := by decide
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    h2re, h2im] at hre
  revert hre; decide

/-- An element of `F52NearField` is distributive iff it lies in the embedded prime subfield
`ZMod 5`. -/
theorem f52NearField_isDistributiveElem_iff (c : F52NearField) :
    LeftNearField.IsDistributiveElem F52NearField c ↔
      ∃ r : ZMod 5, c = ⟨algebraMap (ZMod 5) F52 r⟩ := by
  rcases c with ⟨γ⟩
  have hy := f52_one_add_omega_notMem_f52Squares
  have hs := f52_two_add_omega_mem_f52Squares
  have hsum : (1 + (1 + QuadraticAlgebra.omega) : F52) = 2 + QuadraticAlgebra.omega :=
    QuadraticAlgebra.ext (by decide) (by decide)
  have hsum_mem : Units.mk0 (1 + (1 + QuadraticAlgebra.omega) : F52)
      (by rw [hsum]; exact hs.1) ∈ f52Squares :=
    (Units.ext hsum : Units.mk0 (1 + (1 + QuadraticAlgebra.omega) : F52) _ =
      Units.mk0 (2 + QuadraticAlgebra.omega) hs.1) ▸ hs.2
  have hwit : ∃ x y : F52, ∃ (hx : x ≠ 0) (hy' : y ≠ 0) (hxy : x + y ≠ 0),
      Units.mk0 x hx ∈ f52Squares ∧ Units.mk0 y hy' ∉ f52Squares ∧
      Units.mk0 (x + y) hxy ∈ f52Squares :=
    ⟨1, 1 + QuadraticAlgebra.omega, one_ne_zero, hy.1, by rw [hsum]; exact hs.1,
      by simp, hy.2, hsum_mem⟩
  change LeftNearField.IsDistributiveElem
    (DicksonNearField (DicksonCoupling.couplingOfSubgroup
      QuadraticAlgebra.starAlgEquiv.toRingEquiv f52Squares)) ⟨γ⟩ ↔ _
  rw [isDistributiveElem_couplingOfSubgroup_iff hwit]
  change star γ = γ ↔ _
  constructor
  · intro hstar
    have him : -γ.im = γ.im := by
      simpa [QuadraticAlgebra.im_star] using congrArg QuadraticAlgebra.im hstar
    have him0 : γ.im = 0 := by
      have h2 : (2 : ZMod 5) * γ.im = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr him.symm
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    refine ⟨γ.re, ext ?_⟩; ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap, him0]
  · rintro ⟨r, hr⟩
    have hγ : γ = algebraMap (ZMod 5) F52 r := congrArg DicksonNearField.val hr
    rw [hγ]; ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]

/-- Every element of the prime subfield `ZMod 5` commutes multiplicatively in `F52NearField`. -/
theorem f52NearField_mul_primeSubfield_comm (r : ZMod 5) (x : F52NearField) :
    (⟨algebraMap (ZMod 5) F52 r⟩ : F52NearField) * x =
      x * ⟨algebraMap (ZMod 5) F52 r⟩ := by
  have hsq_r : IsSquare (algebraMap (ZMod 5) F52 r) := by
    by_cases hr : r = 0
    · exact ⟨0, by simp [hr]⟩
    · have hne : algebraMap (ZMod 5) F52 r ≠ 0 := by
        simpa using (RingHom.injective (algebraMap (ZMod 5) F52)).ne hr
      have hu : Units.mk0 (algebraMap (ZMod 5) F52 r) hne ∈ f52Squares := by
        rw [mem_f52Squares_iff_norm_sq_eq_one]
        simp only [Units.val_mk0, QuadraticAlgebra.norm_algebraMap]
        simpa [pow_two] using zmod5_sq_sq_eq_one_of_ne_zero hr
      exact (mem_f52Squares_iff_isSquare hne).mp hu
  have hr5 : (algebraMap (ZMod 5) F52 r) ^ 5 = algebraMap (ZMod 5) F52 r := by
    rw [← map_pow, zmod5_pow_five]
  rw [f52NearField_mul_eq, f52NearField_mul_eq]
  simp only [hsq_r, ↓reduceIte, hr5]
  split_ifs <;> exact ext (mul_comm _ _)

end OrderTwentyFive

/-! ### 2. Multiplication table audit and additive non-closure witness -/

section TableAndQuasiKernel

private def f52Circ (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  let (a, b) := x
  let (c, d) := y
  if (a * a - 3 * b * b) ^ 2 == 1 then (a * c + 3 * b * d, a * d + b * c)
  else (a * c - 3 * b * d, b * c - a * d)

private theorem f52NearField_mul_val_eq_f52Circ (x y : F52NearField) :
    (x * y).val =
      ⟨(f52Circ (x.val.re, x.val.im) (y.val.re, y.val.im)).1,
       (f52Circ (x.val.re, x.val.im) (y.val.re, y.val.im)).2⟩ := by
  rcases x with ⟨⟨a, b⟩⟩; rcases y with ⟨⟨c, d⟩⟩
  rw [f52NearField_mul_eq]; dsimp only [f52Circ]
  have hstar : (⟨c, d⟩ : F52) ^ 5 = ⟨c, -d⟩ := by rw [f52_star_eq_pow_five]; ext <;> simp
  by_cases h0 : (⟨a, b⟩ : F52) = 0
  · have ha : a = 0 := congrArg QuadraticAlgebra.re h0
    have hb : b = 0 := congrArg QuadraticAlgebra.im h0
    subst ha; subst hb
    have hsq : IsSquare (0 : F52) := ⟨0, MulZeroClass.mul_zero 0⟩
    simp only [show (⟨0, 0⟩ : F52) = 0 from rfl, hsq, ↓reduceIte]
    split_ifs <;> ext <;> simp
  · have hnorm_iff : (((a * a - 3 * b * b) ^ 2 == 1) = true) ↔ IsSquare (⟨a, b⟩ : F52) := by
      rw [beq_iff_eq, ← mem_f52Squares_iff_isSquare h0, mem_f52Squares_iff_norm_sq_eq_one]
      simp only [Units.val_mk0, QuadraticAlgebra.norm_def]
      rw [MulZeroClass.zero_mul, MulZeroClass.zero_mul, add_zero, mul_assoc 3 b b]
    by_cases hsq : IsSquare (⟨a, b⟩ : F52)
    · have hcond : ((a * a - 3 * b * b) ^ 2 == 1) = true := hnorm_iff.mpr hsq
      simp only [hsq, ↓reduceIte, hcond]; ext <;> simp
    · have hcond : ((a * a - 3 * b * b) ^ 2 == 1) = false :=
        Bool.eq_false_iff.mpr fun hc ↦ hsq (hnorm_iff.mp hc)
      simp only [hsq, ↓reduceIte, hcond, hstar]
      ext <;> simp [sub_eq_add_neg, add_comm]

/-- Explicit enumeration of the `12` nonzero squares in `F52`. -/
theorem f52_nonzero_isSquare_iff_mem_list (a b : ZMod 5) (hz : (⟨a, b⟩ : F52) ≠ 0) :
    IsSquare (⟨a, b⟩ : F52) ↔
      (a, b) ∈ [(1, 0), (2, 0), (3, 0), (4, 0), (2, 1), (3, 1),
        (1, 2), (4, 2), (1, 3), (4, 3), (2, 4), (3, 4)] := by
  rw [← mem_f52Squares_iff_isSquare hz, mem_f52Squares_iff_norm_sq_eq_one]
  simp only [Units.val_mk0, QuadraticAlgebra.norm_def, MulZeroClass.zero_mul, add_zero]
  have hcheck : ∀ x y : ZMod 5, ((x * x - 3 * y * y) ^ 2 = 1) ↔
      (x, y) ∈ [(1, 0), (2, 0), (3, 0), (4, 0), (2, 1), (3, 1),
        (1, 2), (4, 2), (1, 3), (4, 3), (2, 4), (3, 4)] := by decide
  simpa [mul_assoc] using hcheck a b

/-- Canonical ordering of the `25` elements of `F52` as `(re, im)` pairs. -/
@[expose] def table1Elts : List (ZMod 5 × ZMod 5) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (2, 1), (3, 1),
   (4, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (0, 3), (1, 3), (2, 3),
   (3, 3), (4, 3), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]

/-- The `25 × 25` multiplication table entries, with `none` marking the `6` misprinted cells. -/
@[expose] def table1Entries : List (List (Option (ZMod 5 × ZMod 5))) :=
  let s (a b : ZMod 5) : Option (ZMod 5 × ZMod 5) := some (a, b)
  [
    [s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0,
     s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0, s 0 0],
    [s 0 0, s 1 0, s 2 0, s 3 0, s 4 0, s 0 1, s 1 1, s 2 1, s 3 1, s 4 1, s 0 2, s 1 2, s 2 2,
     s 3 2, s 4 2, s 0 3, s 1 3, s 2 3, s 3 3, s 4 3, s 0 4, s 1 4, s 2 4, s 3 4, s 4 4],
    [s 0 0, s 2 0, s 4 0, s 1 0, s 3 0, s 0 2, s 2 2, s 4 2, s 1 2, s 3 2, s 0 4, s 2 4, s 4 4,
     s 1 4, s 3 4, s 0 1, s 2 1, s 4 1, s 1 1, s 3 1, s 0 3, s 2 3, s 4 3, s 1 3, s 3 3],
    [s 0 0, s 3 0, s 1 0, s 4 0, s 2 0, s 0 3, s 3 3, s 1 3, s 4 3, s 2 3, s 0 1, s 3 1, s 1 1,
     s 4 1, s 2 1, s 0 4, s 3 4, s 1 4, s 4 4, s 2 4, s 0 2, s 3 2, s 1 2, s 4 2, s 2 2],
    [s 0 0, s 4 0, s 3 0, s 2 0, s 1 0, s 0 4, s 4 4, s 3 4, s 2 4, s 1 4, s 0 3, s 4 3, s 3 3,
     s 2 3, s 1 3, s 0 2, s 4 2, s 3 2, s 2 2, s 1 2, s 0 1, s 4 1, s 3 1, s 2 1, s 1 1],
    [s 0 0, s 0 1, s 0 2, s 0 3, s 0 4, s 2 0, s 2 1, s 2 2, s 2 3, s 2 4, s 4 0, s 4 1, s 4 2,
     s 4 3, s 4 4, s 1 0, s 1 1, s 1 2, s 1 3, s 1 4, s 3 0, s 3 1, s 3 2, s 3 3, s 3 4],
    [s 0 0, s 1 1, s 2 2, s 3 3, s 4 4, s 2 4, s 3 0, s 4 1, s 0 2, s 1 3, s 4 3, s 0 4, s 1 0,
     s 2 1, s 3 2, s 1 2, s 2 3, s 3 4, s 4 0, s 0 1, s 3 1, s 4 2, s 0 3, s 1 4, s 2 0],
    [s 0 0, s 2 1, s 4 2, s 1 3, s 3 4, s 3 2, s 0 3, s 2 4, s 4 0, s 1 1, s 1 4, s 3 0, s 0 1,
     s 2 2, s 4 3, s 4 1, s 1 2, s 3 3, s 0 4, s 2 0, s 2 3, s 4 4, s 1 0, s 3 1, s 0 2],
    [s 0 0, s 3 1, s 1 2, s 4 3, s 2 4, s 3 3, s 1 4, s 4 0, s 2 1, s 0 2, s 1 1, s 4 2, s 2 3,
     s 0 4, s 3 0, s 4 4, s 2 0, s 0 1, s 3 2, s 1 3, s 2 2, s 0 3, s 3 4, s 1 0, s 4 1],
    [s 0 0, s 4 1, s 3 2, s 2 3, s 1 4, s 2 1, s 1 2, s 0 3, s 4 4, s 3 0, s 4 2, s 3 3, s 2 4,
     s 1 0, s 0 1, s 1 3, s 0 4, s 4 0, s 3 1, s 2 2, s 3 4, s 2 0, s 1 1, s 0 2, s 4 3],
    [s 0 0, s 0 2, s 0 4, s 0 1, s 0 3, s 4 0, s 4 2, s 4 4, s 4 1, s 4 3, s 3 0, s 3 2, s 3 4,
     s 3 1, s 3 3, s 2 0, s 2 2, s 2 4, s 2 1, s 2 3, s 1 0, s 1 2, s 1 4, s 1 1, s 1 3],
    [s 0 0, s 1 2, s 2 4, s 3 1, s 4 3, s 1 1, s 2 3, s 3 0, s 4 2, s 0 4, s 2 2, s 3 4, s 4 1,
     s 0 3, s 1 0, s 3 3, s 4 0, s 0 2, s 1 4, s 2 1, s 4 4, s 0 1, s 1 3, s 2 0, s 3 2],
    [s 0 0, s 2 2, s 4 4, s 1 1, s 3 3, s 4 3, s 1 0, s 3 2, s 0 4, s 2 1, s 3 1, s 0 3, s 2 0,
     s 4 2, s 1 4, s 2 4, s 4 1, s 1 3, s 3 0, s 0 2, none, s 3 4, s 0 1, s 2 3, s 4 0],
    [s 0 0, s 3 2, s 1 4, s 4 1, s 2 3, s 4 2, s 2 4, s 0 1, s 3 3, s 1 0, s 3 4, s 1 1, s 4 3,
     s 2 0, s 0 2, s 2 1, s 0 3, s 3 0, s 1 2, s 4 4, s 1 3, s 4 0, s 2 2, s 0 4, s 3 1],
    [s 0 0, s 4 2, s 3 4, s 2 1, s 1 3, s 1 4, s 0 1, s 4 3, s 3 0, s 2 2, s 2 3, s 1 0, s 0 2,
     s 4 4, s 3 1, s 3 2, s 2 4, s 1 1, s 0 3, s 4 0, s 4 1, s 3 3, s 2 0, s 1 2, s 0 4],
    [s 0 0, s 0 3, s 0 1, s 0 4, s 0 2, s 1 0, s 1 3, s 1 1, s 1 4, s 1 2, s 2 0, s 2 3, s 2 1,
     s 2 4, s 2 2, s 3 0, s 3 3, s 3 1, s 3 4, s 3 2, s 4 0, s 4 3, s 4 1, s 4 4, s 4 2],
    [s 0 0, s 1 3, s 2 1, s 3 4, s 4 2, s 4 1, s 0 4, s 1 2, s 2 0, s 3 3, s 3 2, s 4 0, s 0 3,
     s 1 1, s 2 4, s 2 3, s 3 1, s 4 4, s 0 2, s 1 0, s 1 4, s 2 2, s 3 0, s 4 3, s 0 1],
    [s 0 0, s 2 3, s 4 1, s 1 4, s 3 2, s 1 3, s 3 1, s 0 4, s 2 2, s 4 0, s 2 1, s 4 4, s 1 2,
     s 3 0, s 0 3, s 3 4, s 0 2, s 2 0, s 4 3, s 1 1, s 4 2, s 1 0, s 3 3, none, s 2 4],
    [s 0 0, s 3 3, s 1 1, s 4 4, s 2 2, s 1 2, s 4 0, s 2 3, s 0 1, s 3 4, s 2 4, s 0 2, s 3 0,
     s 1 3, s 4 1, s 3 1, s 1 4, s 4 2, s 2 0, s 0 3, s 4 3, s 2 1, s 0 4, s 3 2, s 1 0],
    [s 0 0, s 4 3, s 3 1, none, s 1 2, s 4 4, s 3 2, s 2 0, s 1 3, s 0 1, s 3 3, s 2 1, s 1 4,
     s 0 2, s 4 0, s 2 2, s 1 0, s 0 3, s 4 1, s 3 4, s 1 1, s 0 4, s 4 2, s 3 0, s 2 3],
    [s 0 0, s 0 4, s 0 3, s 0 2, s 0 1, s 3 0, s 3 4, s 3 3, s 3 2, s 3 1, s 1 0, s 1 4, s 1 3,
     s 1 2, s 1 1, s 4 0, s 4 4, s 4 3, s 4 2, s 4 1, s 2 0, none, s 2 3, s 2 2, s 2 1],
    [s 0 0, s 1 4, s 2 3, s 3 2, s 4 1, s 3 4, s 4 3, s 0 2, s 1 1, s 2 0, s 1 3, s 2 2, s 3 1,
     s 4 0, s 0 4, s 4 2, s 0 1, s 1 0, s 2 4, s 3 3, s 2 1, s 3 0, s 4 4, s 0 3, s 1 2],
    [s 0 0, s 2 4, s 4 3, none, s 3 1, s 2 2, s 4 1, s 1 0, s 3 4, s 0 3, s 4 4, s 1 3, s 3 2,
     s 0 1, s 2 0, s 1 1, s 3 0, s 0 4, s 2 3, s 4 2, s 3 3, s 0 2, s 2 1, s 4 0, s 1 4],
    [s 0 0, s 3 4, s 1 3, none, s 2 1, s 2 3, s 0 2, s 3 1, s 1 0, s 4 4, s 4 1, s 2 0, s 0 4,
     s 3 3, s 1 2, s 1 4, s 4 3, s 2 2, s 0 1, s 3 0, s 3 2, s 1 1, s 4 0, s 2 4, s 0 3],
    [s 0 0, s 4 4, s 3 3, s 2 2, s 1 1, s 3 1, s 2 0, s 1 4, s 0 3, s 4 2, s 1 2, s 0 1, s 4 0,
     s 3 4, s 2 3, s 4 3, s 3 2, s 2 1, s 1 0, s 0 4, s 2 4, s 1 3, s 0 2, s 4 1, s 3 0]
  ]

private def table1CheckBool : Bool :=
  (List.finRange 25).all fun i ↦
    (List.finRange 25).all fun j ↦
      match table1Elts[i.1]?, table1Elts[j.1]?, (table1Entries.getD i.1 []).getD j.1 none with
      | some x, some y, some z => f52Circ x y == z
      | _, _, _ => true

private theorem table1CheckBool_eq_true : table1CheckBool = true := by decide

/-- The multiplication table has `25` rows of length `25` and `619` unmasked entries. -/
theorem table1_shape_and_count :
    table1Elts.length = 25 ∧ table1Entries.length = 25 ∧
      (∀ r ∈ table1Entries, r.length = 25) ∧
      (table1Entries.map fun r ↦ r.countP Option.isSome).sum = 619 := by
  decide

/-- Every one of the `619` unmasked entries in the `25 × 25` multiplication table agrees with
actual multiplication in `F52NearField`. -/
theorem table1_sound_cells_verified (i j : Fin 25) (x y z : ZMod 5 × ZMod 5)
    (hx : table1Elts[i.1]? = some x) (hy : table1Elts[j.1]? = some y)
    (hz : (table1Entries.getD i.1 []).getD j.1 none = some z) :
    ((⟨⟨x.1, x.2⟩⟩ : F52NearField) * ⟨⟨y.1, y.2⟩⟩).val = ⟨z.1, z.2⟩ := by
  have hi := List.all_eq_true.mp table1CheckBool_eq_true i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  simp only [hx, hy, hz, beq_iff_eq] at hj
  rw [f52NearField_mul_val_eq_f52Circ, hj]

private theorem f52NearField_mul_coords (a b c d e f : ZMod 5)
    (h : f52Circ (a, b) (c, d) = (e, f)) :
    ((⟨⟨a, b⟩⟩ : F52NearField) * ⟨⟨c, d⟩⟩) = ⟨⟨e, f⟩⟩ := by
  apply ext; rw [f52NearField_mul_val_eq_f52Circ, h]

private theorem f52NearField_ne_coords {a b c d : ZMod 5} (h : (a, b) ≠ (c, d)) :
    (⟨⟨a, b⟩⟩ : F52NearField) ≠ ⟨⟨c, d⟩⟩ := fun heq ↦
  h (Prod.ext (congrArg (fun x : F52NearField ↦ x.val.re) heq)
    (congrArg (fun x : F52NearField ↦ x.val.im) heq))

private theorem table1_erratum_aux (a b c d e f g h : ZMod 5)
    (hmul : f52Circ (a, b) (c, d) = (e, f)) (hne : (e, f) ≠ (g, h)) :
    (⟨⟨a, b⟩⟩ : F52NearField) * ⟨⟨c, d⟩⟩ = ⟨⟨e, f⟩⟩ ∧
      (⟨⟨a, b⟩⟩ : F52NearField) * ⟨⟨c, d⟩⟩ ≠ ⟨⟨g, h⟩⟩ :=
  have h1 := f52NearField_mul_coords a b c d e f hmul
  ⟨h1, h1 ▸ f52NearField_ne_coords hne⟩

/-- Refutation of the printed entry `(2 + 2γ) * (4γ) = 2 + 2γ` in `F52NearField`. -/
theorem table1_erratum_L802 :
    (⟨⟨2, 2⟩⟩ : F52NearField) * ⟨⟨0, 4⟩⟩ = ⟨⟨1, 2⟩⟩ ∧
      (⟨⟨2, 2⟩⟩ : F52NearField) * ⟨⟨0, 4⟩⟩ ≠ ⟨⟨2, 2⟩⟩ :=
  table1_erratum_aux 2 2 0 4 1 2 2 2 (by decide) (by decide)

/-- Refutation of the printed entry `(2 + 3γ) * (3 + 4γ) = 2γ` in `F52NearField`. -/
theorem table1_erratum_L807 :
    (⟨⟨2, 3⟩⟩ : F52NearField) * ⟨⟨3, 4⟩⟩ = ⟨⟨0, 1⟩⟩ ∧
      (⟨⟨2, 3⟩⟩ : F52NearField) * ⟨⟨3, 4⟩⟩ ≠ ⟨⟨0, 2⟩⟩ :=
  table1_erratum_aux 2 3 3 4 0 1 0 2 (by decide) (by decide)

/-- Refutation of the printed entry `(4 + 3γ) * 3 = 2 + 4` in `F52NearField`. -/
theorem table1_erratum_L809 :
    (⟨⟨4, 3⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ = ⟨⟨2, 4⟩⟩ ∧
      (⟨⟨4, 3⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ ≠ ⟨⟨2 + 4, 0⟩⟩ :=
  table1_erratum_aux 4 3 3 0 2 4 (2 + 4) 0 (by decide) (by decide)

/-- Refutation of the printed entry `(4γ) * (1 + 4γ) = 2 + 4` in `F52NearField`. -/
theorem table1_erratum_L810 :
    (⟨⟨0, 4⟩⟩ : F52NearField) * ⟨⟨1, 4⟩⟩ = ⟨⟨2, 4⟩⟩ ∧
      (⟨⟨0, 4⟩⟩ : F52NearField) * ⟨⟨1, 4⟩⟩ ≠ ⟨⟨2 + 4, 0⟩⟩ :=
  table1_erratum_aux 0 4 1 4 2 4 (2 + 4) 0 (by decide) (by decide)

/-- Refutation of the printed entry `(2 + 4γ) * 3 = 1 + 4γ` in `F52NearField`. -/
theorem table1_erratum_L812 :
    (⟨⟨2, 4⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ = ⟨⟨1, 2⟩⟩ ∧
      (⟨⟨2, 4⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ ≠ ⟨⟨1, 4⟩⟩ :=
  table1_erratum_aux 2 4 3 0 1 2 1 4 (by decide) (by decide)

/-- Refutation of the printed entry `(3 + 4γ) * 3 = 4 + 2` in `F52NearField`. -/
theorem table1_erratum_L813 :
    (⟨⟨3, 4⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ = ⟨⟨4, 2⟩⟩ ∧
      (⟨⟨3, 4⟩⟩ : F52NearField) * ⟨⟨3, 0⟩⟩ ≠ ⟨⟨4 + 2, 0⟩⟩ :=
  table1_erratum_aux 3 4 3 0 4 2 (4 + 2) 0 (by decide) (by decide)

/-- Non-commutativity witness `γ * (1 + γ) ≠ (1 + γ) * γ` in `F52NearField`. -/
theorem table1_noncommutative_witness :
    (⟨⟨0, 1⟩⟩ : F52NearField) * ⟨⟨1, 1⟩⟩ = ⟨⟨2, 1⟩⟩ ∧
      (⟨⟨1, 1⟩⟩ : F52NearField) * ⟨⟨0, 1⟩⟩ = ⟨⟨2, 4⟩⟩ ∧
      (⟨⟨0, 1⟩⟩ : F52NearField) * ⟨⟨1, 1⟩⟩ ≠ (⟨⟨1, 1⟩⟩ : F52NearField) * ⟨⟨0, 1⟩⟩ := by
  have h1 := f52NearField_mul_coords 0 1 1 1 2 1 (by decide)
  have h2 := f52NearField_mul_coords 1 1 0 1 2 4 (by decide)
  exact ⟨h1, h2, by rw [h1, h2]; exact f52NearField_ne_coords (by decide)⟩

/-- In the one-dimensional coordinate space `F52NearField`, the induced additions at `1` and `γ`
are distinct. -/
theorem f52NearField_addAt_one_ne_omega :
    NearVectorSpace.addAt F52NearField (1 : F52NearField) ≠
      NearVectorSpace.addAt F52NearField (⟨QuadraticAlgebra.omega⟩ : F52NearField) := by
  intro h
  have hval := congrArg (fun f ↦ f (1 : F52NearField) ⟨⟨1, 1⟩⟩) h
  have hω : (⟨QuadraticAlgebra.omega⟩ : F52NearField) = ⟨⟨0, 1⟩⟩ := rfl
  have hω0 : (⟨⟨0, 1⟩⟩ : F52NearField) ≠ 0 := f52NearField_ne_coords (by decide)
  rw [NearVectorSpace.addAt_self_one, hω, NearVectorSpace.addAt_self_eq F52NearField hω0] at hval
  have h11ω := f52NearField_mul_coords 1 1 0 1 2 4 (by decide)
  have hsum : (⟨⟨0, 1⟩⟩ : F52NearField) + ⟨⟨2, 4⟩⟩ = ⟨⟨2, 0⟩⟩ := ext (by ext <;> decide)
  have hω_inv : (⟨⟨0, 1⟩⟩ : F52NearField)⁻¹ = ⟨⟨0, 3⟩⟩ :=
    inv_eq_of_mul_eq_one_right (f52NearField_mul_coords 0 1 0 3 1 0 (by decide))
  have h2_mul := f52NearField_mul_coords 2 0 0 3 0 1 (by decide)
  have hlhs : (1 : F52NearField) + ⟨⟨1, 1⟩⟩ = ⟨⟨2, 1⟩⟩ := ext (by ext <;> decide)
  rw [one_mul, h11ω, hsum, hω_inv, h2_mul, hlhs] at hval
  exact f52NearField_ne_coords (by decide) hval

/-- Refutation of additive closure of `quasiKernel` in `Fin 2 →₀ F52NearField`:
`Finsupp.single 0 1` and `Finsupp.single 1 ⟨QuadraticAlgebra.omega⟩` belong to `quasiKernel`,
while their sum does not. -/
theorem f52NearField_finsupp_quasiKernel_not_add_closed :
    (Finsupp.single (0 : Fin 2) (1 : F52NearField) ∈
      quasiKernel F52NearField (Fin 2 →₀ F52NearField)) ∧
    (Finsupp.single (1 : Fin 2) (⟨QuadraticAlgebra.omega⟩ : F52NearField) ∈
      quasiKernel F52NearField (Fin 2 →₀ F52NearField)) ∧
    ((Finsupp.single (0 : Fin 2) (1 : F52NearField) +
      Finsupp.single (1 : Fin 2) (⟨QuadraticAlgebra.omega⟩ : F52NearField)) ∉
      quasiKernel F52NearField (Fin 2 →₀ F52NearField)) := by
  refine ⟨single_mem_quasiKernel 0 1,
    single_mem_quasiKernel 1 (⟨QuadraticAlgebra.omega⟩ : F52NearField), ?_⟩
  intro hQ
  rw [mem_quasiKernel_finsupp_iff] at hQ
  rcases hQ with ⟨lam, k, hk, hxk⟩
  have h0 := congrArg (fun f : Fin 2 →₀ F52NearField ↦ f 0) hxk
  have h1 := congrArg (fun f : Fin 2 →₀ F52NearField ↦ f 1) hxk
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    Finsupp.smul_apply, smul_eq_mul] at h0 h1
  have h0' : (1 : F52NearField) = lam * k 0 := by simpa using h0
  have h1' : (⟨QuadraticAlgebra.omega⟩ : F52NearField) = lam * k 1 := by simpa using h1
  have hx1_dist : LeftNearField.IsDistributiveElem F52NearField
      (⟨QuadraticAlgebra.omega⟩ : F52NearField) := by
    rw [h1', eq_inv_of_mul_eq_one_left h0'.symm]
    exact (mem_distributiveFinsupp_iff.mp hk 0).inv.mul (mem_distributiveFinsupp_iff.mp hk 1)
  obtain ⟨r, hr⟩ := (f52NearField_isDistributiveElem_iff _).mp hx1_dist
  have him := congrArg (fun c : F52NearField ↦ c.val.im) hr
  simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_omega,
    QuadraticAlgebra.im_C] at him
  exact one_ne_zero him

/-- Refutation of additive closure of `quasiKernel` in `F52NearField × F52NearField`:
`(1, 0)` and `(0, γ)` lie in the quasi-kernel while `(1, γ)` does not. -/
theorem f52NearField_prod_quasiKernel_not_add_closed :
    ((1, 0) : F52NearField × F52NearField) ∈
      quasiKernel F52NearField (F52NearField × F52NearField) ∧
    ((0, ⟨QuadraticAlgebra.omega⟩) : F52NearField × F52NearField) ∈
      quasiKernel F52NearField (F52NearField × F52NearField) ∧
    ((1, ⟨QuadraticAlgebra.omega⟩) : F52NearField × F52NearField) ∉
      quasiKernel F52NearField (F52NearField × F52NearField) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_quasiKernel_iff]; intro α β
    exact ⟨α + β, by ext <;> simp [Prod.smul_def, smul_eq_mul]⟩
  · rw [mem_quasiKernel_iff]; intro α β
    have hω : (⟨QuadraticAlgebra.omega⟩ : F52NearField) ≠ 0 := fun h ↦ by
      have him := congrArg (fun c : F52NearField ↦ c.val.im) h; revert him; decide
    refine ⟨(α * ⟨QuadraticAlgebra.omega⟩ + β * ⟨QuadraticAlgebra.omega⟩) *
      (⟨QuadraticAlgebra.omega⟩ : F52NearField)⁻¹, ?_⟩
    ext <;> simp [Prod.smul_def, smul_eq_mul, inv_mul_cancel_right₀ hω]
  · rw [mem_quasiKernel_iff]; intro hQ
    obtain ⟨δ, hδ⟩ := hQ 1 ⟨QuadraticAlgebra.omega⟩
    have hfst := congrArg Prod.fst hδ
    have hsnd := congrArg Prod.snd hδ
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      one_mul, mul_one] at hfst hsnd
    rw [hfst.symm] at hsnd
    have hω2 := f52NearField_mul_coords 0 1 0 1 2 0 (by decide)
    have hlhs : (⟨QuadraticAlgebra.omega⟩ : F52NearField) +
        ⟨QuadraticAlgebra.omega⟩ * ⟨QuadraticAlgebra.omega⟩ = ⟨⟨2, 1⟩⟩ := by
      change (⟨⟨0, 1⟩⟩ : F52NearField) + ⟨⟨0, 1⟩⟩ * ⟨⟨0, 1⟩⟩ = ⟨⟨2, 1⟩⟩
      rw [hω2]; exact ext (by ext <;> decide)
    have hrhs : ((1 : F52NearField) + ⟨QuadraticAlgebra.omega⟩) * ⟨QuadraticAlgebra.omega⟩ =
        ⟨⟨2, 4⟩⟩ := by
      have h1ω : (1 : F52NearField) + ⟨QuadraticAlgebra.omega⟩ = ⟨⟨1, 1⟩⟩ :=
        ext (by ext <;> decide)
      change ((1 : F52NearField) + ⟨QuadraticAlgebra.omega⟩) * ⟨⟨0, 1⟩⟩ = ⟨⟨2, 4⟩⟩
      rw [h1ω]; exact f52NearField_mul_coords 1 1 0 1 2 4 (by decide)
    rw [hlhs, hrhs] at hsnd; exact f52NearField_ne_coords (by decide) hsnd

end TableAndQuasiKernel

/-! ### 3. Quaternion Dickson near-field and non-normality witness -/

section QuaternionNearField

/-- Conjugation by `i` on `Quaternion ℚ`, mapping `a + b i + c j + d k` to
`a + b i - c j - d k`. -/
def quatConjI : Quaternion ℚ ≃+* Quaternion ℚ where
  toFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  invFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring
  map_add' p q := by ext <;> simp <;> ring

theorem quatConjI_apply (q : Quaternion ℚ) :
    quatConjI q = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := by rfl
@[simp] theorem quatConjI_re (q : Quaternion ℚ) : (quatConjI q).re = q.re := by rfl
@[simp] theorem quatConjI_imI (q : Quaternion ℚ) : (quatConjI q).imI = q.imI := by rfl
@[simp] theorem quatConjI_imJ (q : Quaternion ℚ) : (quatConjI q).imJ = -q.imJ := by rfl
@[simp] theorem quatConjI_imK (q : Quaternion ℚ) : (quatConjI q).imK = -q.imK := by rfl
@[simp] theorem quatConjI_symm : quatConjI.symm = quatConjI := by rfl

/-- Conjugation by `i` on `Quaternion ℚ` is an involution. -/
@[simp] theorem quatConjI_involutive (q : Quaternion ℚ) : quatConjI (quatConjI q) = q := by
  ext <;> simp

/-- An element of `Quaternion ℚ` is fixed by `quatConjI` iff its `j` and `k` parts vanish. -/
theorem quatConjI_eq_self_iff (q : Quaternion ℚ) :
    quatConjI q = q ↔ q.imJ = 0 ∧ q.imK = 0 := by
  constructor
  · intro h
    have hj : -q.imJ = q.imJ := congrArg QuaternionAlgebra.imJ h
    have hk : -q.imK = q.imK := congrArg QuaternionAlgebra.imK h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hj, hk⟩; ext <;> simp [hj, hk]

/-- Conjugation by `i` preserves `Quaternion.normSq`. -/
@[simp] theorem normSq_quatConjI (q : Quaternion ℚ) :
    Quaternion.normSq (quatConjI q) = Quaternion.normSq q := by
  simp [Quaternion.normSq_def']

/-- Parity homomorphism `(Quaternion ℚ)ˣ →* Multiplicative (ZMod 2)` via `padicValRat 2` of
`Quaternion.normSq`. -/
noncomputable def quatNormParityHom : (Quaternion ℚ)ˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (padicValRat 2 (Quaternion.normSq (u : Quaternion ℚ)) : ZMod 2)
  map_one' := by simp
  map_mul' u v := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hu := Quaternion.normSq_ne_zero.mpr u.ne_zero
    have hv := Quaternion.normSq_ne_zero.mpr v.ne_zero
    simp only [Units.val_mul, map_mul, padicValRat.mul hu hv, Int.cast_add, ofAdd_add]

theorem quatNormParityHom_apply (u : (Quaternion ℚ)ˣ) :
    quatNormParityHom u =
      Multiplicative.ofAdd (padicValRat 2 (Quaternion.normSq (u : Quaternion ℚ)) : ZMod 2) := by
  rfl

/-- The index-`2` subgroup of `(Quaternion ℚ)ˣ` whose reduced norm has even `2`-adic valuation. -/
noncomputable def quatEvenNormSubgroup : Subgroup (Quaternion ℚ)ˣ :=
  quatNormParityHom.ker

/-- Membership in `quatEvenNormSubgroup` in terms of `ZMod 2`. -/
@[simp] theorem mem_quatEvenNormSubgroup_iff (u : (Quaternion ℚ)ˣ) :
    u ∈ quatEvenNormSubgroup ↔
      (padicValRat 2 (Quaternion.normSq (u : Quaternion ℚ)) : ZMod 2) = 0 := by
  rw [quatEvenNormSubgroup, MonoidHom.mem_ker, quatNormParityHom_apply]
  exact ofAdd_eq_one

/-- Membership in `quatEvenNormSubgroup` means `padicValRat 2 (Quaternion.normSq u)` is even. -/
theorem mem_quatEvenNormSubgroup_iff_even (u : (Quaternion ℚ)ˣ) :
    u ∈ quatEvenNormSubgroup ↔ Even (padicValRat 2 (Quaternion.normSq (u : Quaternion ℚ))) := by
  rw [mem_quatEvenNormSubgroup_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; simp

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem quatEvenNormSubgroup_not_mem_mul_not_mem ⦃u v : (Quaternion ℚ)ˣ⦄
    (hu : u ∉ quatEvenNormSubgroup) (hv : v ∉ quatEvenNormSubgroup) :
    u * v ∈ quatEvenNormSubgroup := by
  rw [mem_quatEvenNormSubgroup_iff] at hu hv ⊢
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hun := Quaternion.normSq_ne_zero.mpr u.ne_zero
  have hvn := Quaternion.normSq_ne_zero.mpr v.ne_zero
  simp only [Units.val_mul, map_mul, padicValRat.mul hun hvn, Int.cast_add,
    zmod2_eq_one_of_ne_zero hu, zmod2_eq_one_of_ne_zero hv, zmod2_one_add_one]

/-- The Dickson coupling on `Quaternion ℚ` defined by `quatConjI` and `quatEvenNormSubgroup`. -/
noncomputable def quatCoupling : Quaternion ℚ → Quaternion ℚ ≃+* Quaternion ℚ :=
  DicksonCoupling.couplingOfSubgroup quatConjI quatEvenNormSubgroup

/-- `quatCoupling` is a valid Dickson coupling on `Quaternion ℚ`. -/
theorem dicksonCoupling_quatCoupling : DicksonCoupling quatCoupling := by
  change DicksonCoupling (DicksonCoupling.couplingOfSubgroup quatConjI quatEvenNormSubgroup)
  refine DicksonCoupling.ofSubgroup quatConjI quatConjI_involutive quatEvenNormSubgroup
    quatEvenNormSubgroup_not_mem_mul_not_mem fun u ↦ ?_
  rw [mem_quatEvenNormSubgroup_iff, mem_quatEvenNormSubgroup_iff]
  change (padicValRat 2 (Quaternion.normSq (quatConjI (u : Quaternion ℚ))) : ZMod 2) = 0 ↔ _
  rw [normSq_quatConjI]

/-- Scoped `DicksonCoupling` instance for `quatCoupling`. -/
scoped instance instDicksonCouplingQuat : DicksonCoupling quatCoupling :=
  dicksonCoupling_quatCoupling

/-- The quaternion Dickson left near-field `H_ℚ` over `Quaternion ℚ`. -/
abbrev QuatNearField : Type := DicksonNearField quatCoupling

/-- `QuatNearField` is a `LeftNearField`. -/
@[instance_reducible]
noncomputable def quatNearFieldLeftNearField : LeftNearField QuatNearField :=
  instLeftNearField quatCoupling

/-- `1 : (Quaternion ℚ)ˣ` belongs to `quatEvenNormSubgroup`. -/
theorem one_mem_quatEvenNormSubgroup : (1 : (Quaternion ℚ)ˣ) ∈ quatEvenNormSubgroup :=
  quatEvenNormSubgroup.one_mem

private theorem quat_normSq_five_mem_evenNorm {q : Quaternion ℚ} (hq : q ≠ 0)
    (hnorm : Quaternion.normSq q = (5 : ℕ)) :
    Units.mk0 q hq ∈ quatEvenNormSubgroup := by
  rw [mem_quatEvenNormSubgroup_iff]
  have h5 : multiplicity 2 5 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  simp only [Units.val_mk0, hnorm, padicValRat.of_nat, h5]; decide

/-- `1 + i : Quaternion ℚ` has reduced norm `2`, so its unit lies outside
`quatEvenNormSubgroup`. -/
theorem one_add_i_notMem_quatEvenNormSubgroup :
    (⟨1, 1, 0, 0⟩ : Quaternion ℚ) ≠ 0 ∧
      Units.mk0 (⟨1, 1, 0, 0⟩ : Quaternion ℚ)
        (fun h ↦ by have := congrArg QuaternionAlgebra.re h; revert this; norm_num) ∉
        quatEvenNormSubgroup := by
  refine ⟨fun h ↦ by have := congrArg QuaternionAlgebra.re h; revert this; norm_num, ?_⟩
  rw [mem_quatEvenNormSubgroup_iff]
  have hnorm : Quaternion.normSq (⟨1, 1, 0, 0⟩ : Quaternion ℚ) = (2 : ℕ) := by
    simp [Quaternion.normSq_def']; norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [Units.val_mk0, hnorm, padicValRat.of_nat, Nat.Prime.multiplicity_self]; decide

/-- `2 + i : Quaternion ℚ` has reduced norm `5`, so its unit belongs to `quatEvenNormSubgroup`. -/
theorem two_add_i_mem_quatEvenNormSubgroup :
    (⟨2, 1, 0, 0⟩ : Quaternion ℚ) ≠ 0 ∧
      Units.mk0 (⟨2, 1, 0, 0⟩ : Quaternion ℚ)
        (fun h ↦ by have := congrArg QuaternionAlgebra.re h; revert this; norm_num) ∈
        quatEvenNormSubgroup :=
  ⟨fun h ↦ by have := congrArg QuaternionAlgebra.re h; revert this; norm_num,
    quat_normSq_five_mem_evenNorm _ (by simp [Quaternion.normSq_def']; norm_num)⟩

/-- An element `⟨q⟩` of `QuatNearField` is distributive iff `q.imJ = 0 ∧ q.imK = 0`. -/
theorem quatNearField_isDistributiveElem_iff (q : Quaternion ℚ) :
    LeftNearField.IsDistributiveElem QuatNearField ⟨q⟩ ↔ q.imJ = 0 ∧ q.imK = 0 := by
  have h1 := one_add_i_notMem_quatEvenNormSubgroup
  have h2 := two_add_i_mem_quatEvenNormSubgroup
  have hsum : (1 + ⟨1, 1, 0, 0⟩ : Quaternion ℚ) = ⟨2, 1, 0, 0⟩ := by ext <;> norm_num
  have hsum_mem : Units.mk0 (1 + ⟨1, 1, 0, 0⟩ : Quaternion ℚ)
      (by rw [hsum]; exact h2.1) ∈ quatEvenNormSubgroup := by
    have hu : ∀ (p : (⟨2, 1, 0, 0⟩ : Quaternion ℚ) ≠ 0),
        Units.mk0 (1 + ⟨1, 1, 0, 0⟩ : Quaternion ℚ) (by rw [hsum]; exact h2.1) =
          Units.mk0 ⟨2, 1, 0, 0⟩ p := fun _ ↦ Units.ext hsum
    rw [hu _]; exact h2.2
  have h1_mem : Units.mk0 (1 : Quaternion ℚ) one_ne_zero ∈ quatEvenNormSubgroup := by
    rw [show Units.mk0 (1 : Quaternion ℚ) one_ne_zero = 1 from Units.ext rfl]
    exact one_mem_quatEvenNormSubgroup
  have hwit : ∃ x y : Quaternion ℚ, ∃ (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0),
      Units.mk0 x hx ∈ quatEvenNormSubgroup ∧ Units.mk0 y hy ∉ quatEvenNormSubgroup ∧
      Units.mk0 (x + y) hxy ∈ quatEvenNormSubgroup :=
    ⟨1, ⟨1, 1, 0, 0⟩, one_ne_zero, h1.1, by rw [hsum]; exact h2.1, h1_mem, h1.2, hsum_mem⟩
  change LeftNearField.IsDistributiveElem
    (DicksonNearField (DicksonCoupling.couplingOfSubgroup quatConjI quatEvenNormSubgroup)) ⟨q⟩ ↔
    _
  rw [isDistributiveElem_couplingOfSubgroup_iff hwit, quatConjI_eq_self_iff]

/-- `QuatNearField` fails right distributivity and is therefore not a division ring. -/
theorem quatNearField_not_right_distrib :
    ¬ ∀ a b c : QuatNearField, (a + b) * c = a * c + b * c := by
  intro h
  have hv := congrArg DicksonNearField.val (h ⟨1⟩ ⟨⟨1, 1, 0, 0⟩⟩ ⟨⟨0, 0, 1, 0⟩⟩)
  have h11 := one_add_i_notMem_quatEvenNormSubgroup
  have h21 := two_add_i_mem_quatEvenNormSubgroup
  have hsum : (1 + ⟨1, 1, 0, 0⟩ : Quaternion ℚ) = ⟨2, 1, 0, 0⟩ := by ext <;> norm_num
  have hφ1 : quatCoupling 1 = RingEquiv.refl (Quaternion ℚ) := DicksonCoupling.map_one quatCoupling
  have hφ21 : quatCoupling ⟨2, 1, 0, 0⟩ = RingEquiv.refl (Quaternion ℚ) :=
    DicksonCoupling.couplingOfSubgroup_of_mem h21.1 h21.2
  have hφ11 : quatCoupling ⟨1, 1, 0, 0⟩ = quatConjI :=
    DicksonCoupling.couplingOfSubgroup_of_notMem h11.1 h11.2
  simp only [add_val, mul_val, hsum, hφ21, hφ1, hφ11, RingEquiv.refl_apply] at hv
  have himJ := congrArg QuaternionAlgebra.imJ hv
  simp at himJ

/-- Distinguished nonzero element `γ = 1 + 2 j` of `QuatNearField`. -/
def quatGamma : QuatNearField := ⟨⟨1, 0, 2, 0⟩⟩

/-- Distinguished nonzero element `λ = i - 2 k` of `QuatNearField`. -/
def quatLambda : QuatNearField := ⟨⟨0, 1, 0, -2⟩⟩

@[simp] theorem quatGamma_val : quatGamma.val = ⟨1, 0, 2, 0⟩ := by rfl
@[simp] theorem quatLambda_val : quatLambda.val = ⟨0, 1, 0, -2⟩ := by rfl

/-- `quatGamma` is nonzero in `QuatNearField`. -/
theorem quatGamma_ne_zero : quatGamma ≠ 0 := fun h ↦ by
  have := congrArg (fun x : QuatNearField ↦ x.val.re) h; revert this; norm_num

/-- `quatLambda` is nonzero in `QuatNearField`. -/
theorem quatLambda_ne_zero : quatLambda ≠ 0 := fun h ↦ by
  have := congrArg (fun x : QuatNearField ↦ x.val.imI) h; revert this; norm_num

private theorem quat_coupling_eq_refl_of_normSq_five {x : QuatNearField} (hx : x ≠ 0)
    (hnorm : Quaternion.normSq x.val = (5 : ℕ)) :
    quatCoupling x.val = RingEquiv.refl (Quaternion ℚ) :=
  DicksonCoupling.couplingOfSubgroup_of_mem (ne_zero_iff_val.mp hx)
    (quat_normSq_five_mem_evenNorm _ hnorm)

private theorem quatGamma_inv_val : quatGamma⁻¹.val = ⟨1 / 5, 0, -2 / 5, 0⟩ := by
  have hnorm : Quaternion.normSq quatGamma.val = 5 := by simp [Quaternion.normSq_def']; norm_num
  have hφ := quat_coupling_eq_refl_of_normSq_five quatGamma_ne_zero (by exact_mod_cast hnorm)
  rw [inv_val, hφ, RingEquiv.symm_refl, RingEquiv.refl_apply, Quaternion.inv_def, hnorm]
  ext <;> simp; norm_num

/-- `quatLambda = quatGamma * ⟨i⟩` in `QuatNearField`. -/
theorem quatLambda_eq_quatGamma_mul_i :
    quatLambda = quatGamma * ⟨⟨0, 1, 0, 0⟩⟩ := by
  have hφ := quat_coupling_eq_refl_of_normSq_five quatGamma_ne_zero
    (by simp [Quaternion.normSq_def']; norm_num)
  apply ext; rw [mul_val, hφ, RingEquiv.refl_apply]; ext <;> simp

/-- `quatGamma⁻¹ * quatLambda = ⟨i⟩` in `QuatNearField`. -/
theorem quatGamma_inv_mul_quatLambda :
    quatGamma⁻¹ * quatLambda = ⟨⟨0, 1, 0, 0⟩⟩ := by
  rw [quatLambda_eq_quatGamma_mul_i, ← mul_assoc, inv_mul_cancel₀ quatGamma_ne_zero, one_mul]

/-- `quatGamma⁻¹ * quatLambda` is distributive in `QuatNearField`. -/
theorem isDistributiveElem_quatGamma_inv_mul_quatLambda :
    LeftNearField.IsDistributiveElem QuatNearField (quatGamma⁻¹ * quatLambda) := by
  rw [quatGamma_inv_mul_quatLambda, quatNearField_isDistributiveElem_iff]; exact ⟨rfl, rfl⟩

/-- The opposite quotient `quatLambda * quatGamma⁻¹` has underlying quaternion
`-3/5 i - 4/5 k`. -/
theorem quatLambda_mul_quatGamma_inv_val :
    (quatLambda * quatGamma⁻¹).val = ⟨0, -3 / 5, 0, -4 / 5⟩ := by
  have hφ := quat_coupling_eq_refl_of_normSq_five quatLambda_ne_zero
    (by simp [Quaternion.normSq_def']; norm_num)
  rw [mul_val, hφ, RingEquiv.refl_apply, quatGamma_inv_val]; ext <;> simp <;> norm_num

/-- `quatLambda * quatGamma⁻¹` is not distributive in `QuatNearField` (its `k`-component is
`-4 / 5 ≠ 0`). -/
theorem not_isDistributiveElem_quatLambda_mul_quatGamma_inv :
    ¬ LeftNearField.IsDistributiveElem QuatNearField (quatLambda * quatGamma⁻¹) := by
  have hval : quatLambda * quatGamma⁻¹ = ⟨⟨0, -3 / 5, 0, -4 / 5⟩⟩ :=
    ext quatLambda_mul_quatGamma_inv_val
  rw [hval, quatNearField_isDistributiveElem_iff]
  rintro ⟨_, hk⟩; norm_num at hk

/-- `quatLambda` and `quatGamma` induce the exact same addition `+_{λ} = +_{γ}` on
`QuatNearField` viewed as a near-vector space over itself. -/
theorem quatNearField_addAt_lambda_eq_gamma (α β : QuatNearField) :
    NearVectorSpace.addAt QuatNearField quatLambda α β =
      NearVectorSpace.addAt QuatNearField quatGamma α β := by
  rw [NearVectorSpace.addAt_self_eq QuatNearField quatLambda_ne_zero,
    NearVectorSpace.addAt_self_eq QuatNearField quatGamma_ne_zero]
  let u : QuatNearField := ⟨⟨0, 1, 0, 0⟩⟩
  have hd : LeftNearField.IsDistributiveElem QuatNearField u :=
    (quatNearField_isDistributiveElem_iff _).mpr ⟨rfl, rfl⟩
  have hu0 : u ≠ 0 := fun h ↦ by
    have := congrArg (fun x : QuatNearField ↦ x.val.imI) h; revert this; norm_num
  calc (α * quatLambda + β * quatLambda) * quatLambda⁻¹
    _ = (α * (quatGamma * u) + β * (quatGamma * u)) * (quatGamma * u)⁻¹ := by
        rw [quatLambda_eq_quatGamma_mul_i]
    _ = ((α * quatGamma + β * quatGamma) * u) * (u⁻¹ * quatGamma⁻¹) := by
        rw [mul_inv_rev, ← mul_assoc α quatGamma u, ← mul_assoc β quatGamma u,
          ← hd (α * quatGamma) (β * quatGamma)]
    _ = (α * quatGamma + β * quatGamma) * quatGamma⁻¹ := by
        rw [← mul_assoc, mul_assoc (α * quatGamma + β * quatGamma), mul_inv_cancel₀ hu0, mul_one]

/-- Non-normality witness in `QuatNearField`: `quatGamma` and `quatLambda` are nonzero scalars
inducing identical additions (`+_{λ} = +_{γ}`) with `quatGamma⁻¹ * quatLambda` distributive,
whereas `quatLambda * quatGamma⁻¹` fails to be distributive. -/
theorem quatNearField_addAt_non_normal_witness :
    quatGamma ≠ 0 ∧ quatLambda ≠ 0 ∧
      (∀ α β : QuatNearField,
        NearVectorSpace.addAt QuatNearField quatLambda α β =
          NearVectorSpace.addAt QuatNearField quatGamma α β) ∧
      LeftNearField.IsDistributiveElem QuatNearField (quatGamma⁻¹ * quatLambda) ∧
      ¬ LeftNearField.IsDistributiveElem QuatNearField (quatLambda * quatGamma⁻¹) :=
  ⟨quatGamma_ne_zero, quatLambda_ne_zero, quatNearField_addAt_lambda_eq_gamma,
    isDistributiveElem_quatGamma_inv_mul_quatLambda,
    not_isDistributiveElem_quatLambda_mul_quatGamma_inv⟩

end QuaternionNearField

end Papers.arxiv_2407_17134

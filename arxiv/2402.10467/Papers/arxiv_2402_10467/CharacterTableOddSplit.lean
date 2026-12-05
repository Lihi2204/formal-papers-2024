module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2402_10467.CharacterTableOddDescent
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.GL2.CharacterValues
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Twist

/-!
# Split Irreducible Representations $\eta_1, \eta_2$ and $\xi_1, \xi_2$ of $\mathrm{PSL}_2(q)$

This module constructs the midpoint split irreducible complex representations of $\mathrm{PSL}_2(F)$
for a finite field $F$ of odd cardinality $q = |F|$ and evaluates all of their character values,
including the quadratic-irrational values on the two unipotent classes `pslRepN` and `pslRepNPrime`:

* **Class-function sum formulas** over `PSL(2, F)` grouped along `pslConjClassEquivThreeModFour`
  ($q \equiv 3 \pmod{4}$) and `pslConjClassEquivOneModFour` ($q \equiv 1 \pmod{4}$).
* **Midpoint cuspidal split ($q \equiv 3 \pmod{4}$)**: `pslOddEta1` and `pslOddEta2` (`\eta_1,
  \eta_2` of degree $(q - 1) / 2$), obtained by splitting the quadratic-twist-invariant midpoint
  cuspidal representation of $\mathrm{GL}_2(F)$ and solving the character norm-`1` equation on
  `pslRepN` and `pslRepNPrime` to obtain $\frac{1}{2}(-1 \pm i\sqrt{q})$.
* **Midpoint principal-series split ($q \equiv 1 \pmod{4}$)**: `pslOddXi1` and `pslOddXi2`
  (`\xi_1, \xi_2` of degree $(q + 1) / 2$), obtained by splitting the quadratic-twist-invariant
  midpoint principal series of $\mathrm{GL}_2(F)$ and solving the character norm-`1` equation on
  `pslRepN` and `pslRepNPrime` to obtain $\frac{1}{2}(1 \pm \sqrt{q})$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.10467».pslOddEta1`, `Papers.«arxiv-2402.10467».pslOddEta2`: the two
  `((q - 1) / 2)`-dimensional simple representations of `PSL(2, F)` when `q ≡ 3 (mod 4)`.
* `Papers.«arxiv-2402.10467».pslOddXi1`, `Papers.«arxiv-2402.10467».pslOddXi2`: the two
  `((q + 1) / 2)`-dimensional simple representations of `PSL(2, F)` when `q ≡ 1 (mod 4)`.

## Source correspondence

* `prelim.tex`, Section 2.1, Table 2-2 (`\label{table-psl(q)34}`): `pslOddEta1`, `pslOddEta2` and
  their character-value theorems on `pslRepI`, `pslRepN`, `pslRepNPrime`, `pslRepS`, and `pslRepT`.
* `prelim.tex`, Section 2.1, Table 2-3 (`\label{table-psl(q)14}`): `pslOddXi1`, `pslOddXi2` and
  their character-value theorems on `pslRepI`, `pslRepN`, `pslRepNPrime`, `pslRepS`, and `pslRepT`.

## Formalization notes

None in this module.
-/

public section

open scoped MatrixGroups
open CategoryTheory Limits

namespace Papers.arxiv_2402_10467

/-! ### Section 1: Class-Function Sums over `PSL(2, F)` Conjugacy Classes -/

section ClassSum

private theorem fdRep_char_isConj {G : Type*} [Group G] (W : FDRep ℂ G) {x y : G}
    (h : IsConj x y) : W.character x = W.character y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (W.char_conj x c).symm

private theorem fdRep_char_inv {G : Type*} [Group G] [Finite G] (W : FDRep ℂ G) (x : G) :
    W.character x⁻¹ = starRingEnd ℂ (W.character x) := by
  have hc := Representation.conj_char W.ρ x
  exact (FDRep.character_ρ W x⁻¹).symm.trans
    (hc.symm.trans (congrArg (starRingEnd ℂ) (FDRep.character_ρ W x)))

private theorem char_mul_inv_isConj {G : Type*} [Group G] (W : FDRep ℂ G) {x y : G}
    (h : IsConj x y) :
    W.character x * W.character x⁻¹ = W.character y * W.character y⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have hinv : IsConj x⁻¹ (c * x * c⁻¹)⁻¹ := isConj_iff.mpr ⟨c, by group⟩
  rw [fdRep_char_isConj W h, fdRep_char_isConj W hinv]

private theorem ncard_carrier_pslRepI_eq_one {F : Type} [Field F] :
    (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard = 1 := by
  rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by
    ext x
    rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_iff_eq_one, eq_comm],
    Set.ncard_singleton]

private theorem cast_natCard_psl_odd {F : Type} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) :
    (Nat.card PSL(2, F) : ℂ) = ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) / 2 := by
  have h2 := congrArg (Nat.cast (R := ℂ)) (two_mul_natCard_psl_of_char_ne_two F hchar)
  have hle : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos; nlinarith
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_pow] at h2
  linear_combination h2 / 2

private theorem cast_card_sq_sub_one_div_two {F : Type} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) = ((Fintype.card F : ℂ) ^ 2 - 1) / 2 := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hle : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  have hdvd : 2 ∣ Fintype.card F ^ 2 - 1 := by
    refine ⟨2 * k * (k + 1), ?_⟩
    zify [hle]; rw [show (Fintype.card F : ℤ) = 2 * k + 1 by exact_mod_cast hk]; ring
  have h2 := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hdvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at h2
  linear_combination h2 / 2

private theorem sum_over_conjClasses_param {G P : Type*} [Group G] [Fintype G] [Fintype P]
    (e : P ≃ ConjClasses G) (rep : P → G) (hrep : ∀ p : P, e p = ConjClasses.mk (rep p))
    (f : G → ℂ) (hf : ∀ x y : G, IsConj x y → f x = f y) :
    (∑ g : G, f g) = ∑ p : P, ((ConjClasses.mk (rep p)).carrier.ncard : ℂ) * f (rep p) := by
  classical
  have hfib : (∑ g : G, f g) =
      ∑ c : ConjClasses G, ∑ g ∈ Finset.univ.filter (ConjClasses.mk · = c), f g :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
  rw [hfib, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hrep p]
  have hconst : ∀ g ∈ Finset.univ.filter (ConjClasses.mk · = ConjClasses.mk (rep p)),
      f g = f (rep p) := fun g hg =>
    hf g (rep p) (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hg).2)
  have hcard : (Finset.univ.filter (ConjClasses.mk · = ConjClasses.mk (rep p))).card =
      (ConjClasses.mk (rep p)).carrier.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]

private noncomputable def repOfThreeModFourParam (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    PSL2ThreeModFourParam (Fintype.card F) → PSL(2, F)
  | .inl _ => pslRepI
  | .inr (.inl _) => pslRepN
  | .inr (.inr (.inl _)) => pslRepNPrime F E
  | .inr (.inr (.inr (.inl a))) => pslRepS F E a.1
  | .inr (.inr (.inr (.inr b))) => pslRepT F E b.1

private theorem sum_psl_three_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    (f : PSL(2, F) → ℂ) (hf : ∀ x y : PSL(2, F), IsConj x y → f x = f y) :
    let _ : Fintype PSL(2, F) := Fintype.ofFinite PSL(2, F)
    (∑ g : PSL(2, F), f g) =
      f pslRepI +
        (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) * f pslRepN +
        (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) * f (pslRepNPrime F E) +
        (∑ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
          ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) * f (pslRepS F E a.1)) +
        (∑ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
          ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) * f (pslRepT F E b.1)) := by
  intro _
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hrep : ∀ p, pslConjClassEquivThreeModFour F E hq3 p =
      ConjClasses.mk (repOfThreeModFourParam F E p) := by
    rintro (_ | _ | _ | a | b) <;> simp [repOfThreeModFourParam]
  rw [sum_over_conjClasses_param (pslConjClassEquivThreeModFour F E hq3)
    (repOfThreeModFourParam F E) hrep f hf]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  dsimp only [repOfThreeModFourParam]
  rw [ncard_carrier_pslRepI_eq_one, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar, Nat.cast_one, one_mul]
  ring

private noncomputable def repOfOneModFourParam (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    PSL2OneModFourParam (Fintype.card F) → PSL(2, F)
  | .inl _ => pslRepI
  | .inr (.inl _) => pslRepN
  | .inr (.inr (.inl _)) => pslRepNPrime F E
  | .inr (.inr (.inr (.inl a))) => pslRepS F E a.1
  | .inr (.inr (.inr (.inr b))) => pslRepT F E b.1

private theorem sum_psl_one_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    (f : PSL(2, F) → ℂ) (hf : ∀ x y : PSL(2, F), IsConj x y → f x = f y) :
    let _ : Fintype PSL(2, F) := Fintype.ofFinite PSL(2, F)
    (∑ g : PSL(2, F), f g) =
      f pslRepI +
        (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) * f pslRepN +
        (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) * f (pslRepNPrime F E) +
        (∑ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
          ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) * f (pslRepS F E a.1)) +
        (∑ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
          ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) * f (pslRepT F E b.1)) := by
  intro _
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hrep : ∀ p, pslConjClassEquivOneModFour F E hq1 p =
      ConjClasses.mk (repOfOneModFourParam F E p) := by
    rintro (_ | _ | _ | a | b) <;> simp [repOfOneModFourParam]
  rw [sum_over_conjClasses_param (pslConjClassEquivOneModFour F E hq1)
    (repOfOneModFourParam F E) hrep f hf]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  dsimp only [repOfOneModFourParam]
  rw [ncard_carrier_pslRepI_eq_one, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar, Nat.cast_one, one_mul]
  ring

end ClassSum

/-! ### Section 2: Midpoint Cuspidal Split `η₁, η₂` for `q ≡ 3 (mod 4)` -/

section ThreeModFourSplit

private theorem prim_even_half_eq_neg_one {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M))
    (hM : 0 < M) : ζ ^ M = -1 := by
  have hsq : (ζ ^ M - 1) * (ζ ^ M + 1) = 0 := by
    calc
      (ζ ^ M - 1) * (ζ ^ M + 1) = (ζ ^ M) ^ 2 - 1 := by ring
      _ = ζ ^ (2 * M) - 1 := by rw [← pow_mul, mul_comm]
      _ = 0 := by rw [hζ.pow_eq_one, sub_self]
  rcases mul_eq_zero.mp hsq with h1 | hneg1
  · exfalso
    have hdvd := hζ.dvd_of_pow_eq_one M (sub_eq_zero.mp h1)
    have := Nat.le_of_dvd hM hdvd
    omega
  · exact eq_neg_of_add_eq_zero_left hneg1

private theorem mid_cusp_pow_eq_one {q : ℕ} {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (q + 1)) :
    (η₀ ^ ((q + 1) / 4)) ^ (q + 1) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hη₀.pow_eq_one, one_pow]

private theorem mid_cusp_sq_eq_neg_one {q : ℕ} (hq3 : q % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) :
    (η₀ ^ ((q + 1) / 4)) ^ 2 = -1 := by
  set s : ℕ := (q + 1) / 4
  have hs : 0 < s := by omega
  have hq1 : q + 1 = 2 * (2 * s) := by omega
  have hprim : IsPrimitiveRoot η₀ (2 * (2 * s)) := hq1 ▸ hη₀
  have hhalf := prim_even_half_eq_neg_one hprim (by omega)
  rwa [← pow_mul, show s * 2 = 2 * s by ring]

private theorem mid_cusp_frob_ne_self {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀)).comp (powMonoidHom (Fintype.card F)) ≠
      pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀) := by
  intro h
  have hval := congrArg (fun φ : Eˣ →* ℂˣ => (φ (pslQuadGen F E) : ℂ)) h
  simp only [MonoidHom.comp_apply, powMonoidHom_apply, map_pow, Units.val_pow_eq_pow_val,
    coe_pslQuadCharOfRoot_gen] at hval
  have hw := mid_cusp_pow_eq_one hη₀
  have hmul : (η₀ ^ ((Fintype.card F + 1) / 4)) ^ Fintype.card F *
      η₀ ^ ((Fintype.card F + 1) / 4) =
      η₀ ^ ((Fintype.card F + 1) / 4) * η₀ ^ ((Fintype.card F + 1) / 4) :=
    congrArg (· * η₀ ^ ((Fintype.card F + 1) / 4)) hval
  rw [← pow_succ, hw, ← sq, mid_cusp_sq_eq_neg_one hq3 hη₀] at hmul
  norm_num at hmul

private theorem mid_cusp_scalar_eq_one {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (u : Fˣ) :
    (TauCeti.GL2Cuspidal (pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀))
        (mid_cusp_frob_ne_self E hq3 hη₀)).character
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
    (TauCeti.GL2Cuspidal (pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀))
        (mid_cusp_frob_ne_self E hq3 hη₀)).character 1 := by
  rw [TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar,
    TauCeti.GL2CuspidalVirtualCharacter_apply_one, pslQuadCharOfRoot_unitsMap_eq_one,
    Units.val_one, mul_one]

private theorem mid_cusp_quad_twist_eq {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (TauCeti.GL2Linear F (pslQuadChar F)).character *
        (TauCeti.GL2Cuspidal (pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀))
          (mid_cusp_frob_ne_self E hq3 hη₀)).character =
      (TauCeti.GL2Cuspidal (pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀))
        (mid_cusp_frob_ne_self E hq3 hη₀)).character := by
  have : Finite E := Module.finite_of_finite F
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  let θ := pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀)
  let hθ := mid_cusp_frob_ne_self E hq3 hη₀
  let V := TauCeti.GL2Cuspidal θ hθ
  ext g
  rw [Pi.mul_apply, TauCeti.character_GL2Linear]
  rcases TauCeti.exists_isConj_normalForm E g with
    ⟨a, rfl⟩ | ⟨a, b, hab, hconj⟩ | ⟨a, hconj⟩ | ⟨x, hx, hconj⟩
  · have hdet : (Matrix.GeneralLinearGroup.scalar (Fin 2) a).det = a * a := by
      ext; simp [Matrix.GeneralLinearGroup.scalar, Matrix.det_diagonal, sq]
    rw [hdet, pslQuadChar_of_isSquare ⟨a, rfl⟩, Units.val_one, one_mul]
  · obtain ⟨c, rfl⟩ := isConj_iff.mp hconj.symm
    have hV : V.character (c * TauCeti.diagGL ![a, b] * c⁻¹) = 0 := by
      rw [V.char_conj, TauCeti.character_GL2Cuspidal,
        TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hab)]
    rw [hV, mul_zero]
  · obtain ⟨c, rfl⟩ := isConj_iff.mp hconj.symm
    have hdet : (c * TauCeti.jordanGL a 1 * c⁻¹).det = a * a := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
        TauCeti.det_jordanGL, sq]
    rw [hdet, pslQuadChar_of_isSquare ⟨a, rfl⟩, Units.val_one, one_mul]
  · obtain ⟨c, rfl⟩ := isConj_iff.mp hconj.symm
    have hdet_c : (c * TauCeti.GL2NonSplitTorusHom F E x * c⁻¹).det =
        TauCeti.Algebra.normUnits F x := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
        TauCeti.GL2NonSplitTorus.det_gl2NonSplitTorusHom]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (pslQuadGen F E) ^ m = x :=
      ⟨TauCeti.cyclicLog (pslQuadGen F E) (fun y => zpowers_pslQuadGen F E ▸ Subgroup.mem_top y) x,
        TauCeti.pow_cyclicLog _ _ x⟩
    rw [hdet_c, map_pow, ← pslSplitGen_def, map_pow, pslQuadChar_pslSplitGen F E hchar,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, V.char_conj,
      TauCeti.character_GL2Cuspidal,
      TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx]
    set ζ : ℂ := η₀ ^ ((Fintype.card F + 1) / 4)
    have hζ_pow : ζ ^ (Fintype.card F + 1) = 1 := mid_cusp_pow_eq_one hη₀
    have hζ_sq : ζ ^ 2 = -1 := mid_cusp_sq_eq_neg_one hq3 hη₀
    have hζ_q : ζ ^ Fintype.card F = -ζ := by
      have hmul : ζ ^ Fintype.card F * ζ = -ζ * ζ := by
        rw [← pow_succ, hζ_pow, neg_mul, ← sq, hζ_sq, neg_neg]
      have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0] at hζ_sq; norm_num at hζ_sq
      exact mul_right_cancel₀ hζ0 hmul
    have hθ_m : (θ ((pslQuadGen F E) ^ m) : ℂ) = ζ ^ m := by
      rw [map_pow, Units.val_pow_eq_pow_val, coe_pslQuadCharOfRoot_gen]
    have hθ_qm : (θ (((pslQuadGen F E) ^ m) ^ Fintype.card F) : ℂ) = (-1 : ℂ) ^ m * ζ ^ m := by
      rw [← pow_mul, mul_comm m, pow_mul, map_pow, Units.val_pow_eq_pow_val, map_pow,
        Units.val_pow_eq_pow_val, coe_pslQuadCharOfRoot_gen, hζ_q, neg_pow]
    rw [hθ_m, hθ_qm]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul]

private theorem mid_cusp_unipotent_values {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    (W : FDRep ℂ PSL(2, F)) [Simple W]
    (hI : W.character pslRepI = ((Fintype.card F : ℂ) - 1) / 2)
    (hS : ∀ a : Finset.Icc 1 ((Fintype.card F - 3) / 4), W.character (pslRepS F E a.1) = 0)
    (hT : ∀ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
      W.character (pslRepT F E b.1) = (-1 : ℂ) ^ (b.1 + 1))
    (hN_sum : W.character pslRepN + W.character (pslRepNPrime F E) = -1) :
    (W.character pslRepN = (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 ∧
      W.character (pslRepNPrime F E) = (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2) ∨
    (W.character pslRepN = (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 ∧
      W.character (pslRepNPrime F E) = (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) := by
  classical
  let _ : Fintype PSL(2, F) := Fintype.ofFinite PSL(2, F)
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hnorm := (FDRep.simple_iff_char_is_norm_one W).mp inferInstance
  rw [sum_psl_three_mod_four F E hq3 (fun g => W.character g * W.character g⁻¹)
    (fun x y hxy => char_mul_inv_isConj W hxy)] at hnorm
  have hI_term : W.character pslRepI * W.character pslRepI⁻¹ =
      (((Fintype.card F : ℂ) - 1) / 2) ^ 2 := by
    rw [pslRepI_def, inv_one, ← pslRepI_def, hI, sq]
  have hN_inv : W.character (pslRepN : PSL(2, F))⁻¹ = W.character (pslRepNPrime F E) :=
    fdRep_char_isConj W (isConj_pslRepN_inv_pslRepNPrime_of_mod_four_eq_three F E hq3)
  have hNP_inv : W.character (pslRepNPrime F E)⁻¹ = W.character pslRepN := by
    have hc : IsConj (pslRepNPrime F E)⁻¹ pslRepN := by
      obtain ⟨g, hg⟩ :=
        isConj_iff.mp (isConj_pslRepN_inv_pslRepNPrime_of_mod_four_eq_three F E hq3)
      refine isConj_iff.mpr ⟨g⁻¹, ?_⟩
      have hinv := congrArg Inv.inv hg
      simp only [mul_inv_rev, inv_inv] at hinv
      rw [← hinv]
      group
    exact fdRep_char_isConj W hc
  have hS_sum : (∑ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
      ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) *
        (W.character (pslRepS F E a.1) * W.character (pslRepS F E a.1)⁻¹)) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hS a, zero_mul, mul_zero]
  have hT_sum : (∑ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
      ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) *
        (W.character (pslRepT F E b.1) * W.character (pslRepT F E b.1)⁻¹)) =
      ∑ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
        ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fdRep_char_inv W, hT b, map_pow, map_neg, map_one, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hncard_eq := congrArg (Nat.cast (R := ℂ)) (sum_ncard_three_mod_four F E hq3)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique] at hncard_eq
  simp only [pslConjClassOfThreeModFourParam_inl, pslConjClassOfThreeModFourParam_inr_inl,
    pslConjClassOfThreeModFourParam_inr_inr_inl,
    pslConjClassOfThreeModFourParam_inr_inr_inr_inl,
    pslConjClassOfThreeModFourParam_inr_inr_inr_inr] at hncard_eq
  set m : ℕ := (Fintype.card F - 3) / 4
  have hq : Fintype.card F = 4 * m + 3 := by omega
  have hS_ncard : (∑ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) =
      m * (Fintype.card F * (Fintype.card F + 1)) := by
    have hconst : ∀ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F + 1) := by
      intro a
      have ha := Finset.mem_Icc.mp a.2
      rw [pslRepS_def]
      refine ncard_carrier_slDiag_of_char_ne_two_ne hchar ?_ ?_
      · intro h
        have h1 : (pslSplitGen F E) ^ (2 * a.1) = 1 := by
          have : (pslSplitGen F E) ^ ((2 * a.1 : ℕ) : ℤ) = 1 := by
            rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
            conv_lhs => lhs; rw [h]
            exact inv_mul_cancel _
          exact_mod_cast this
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [orderOf_pslSplitGen F E] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd; omega
      · intro h
        have h4 : (pslSplitGen F E) ^ (4 * a.1) = 1 := by
          have h2 : ((pslSplitGen F E) ^ (a.1 : ℤ)) ^ 2 = -1 := by
            have hm1 : (pslSplitGen F E) ^ (a.1 : ℤ) * (pslSplitGen F E) ^ (a.1 : ℤ) =
                -((pslSplitGen F E) ^ (a.1 : ℤ))⁻¹ * (pslSplitGen F E) ^ (a.1 : ℤ) :=
              congrArg (· * (pslSplitGen F E) ^ (a.1 : ℤ)) h
            rwa [neg_mul, inv_mul_cancel, ← sq] at hm1
          have : (pslSplitGen F E) ^ ((4 * a.1 : ℕ) : ℤ) = 1 := by
            rw [show ((4 * a.1 : ℕ) : ℤ) = (a.1 : ℤ) * 2 * 2 by push_cast; ring,
              zpow_mul, zpow_mul]
            simp only [zpow_two, ← sq]
            rw [h2]
            norm_num
          exact_mod_cast this
        have hdvd := orderOf_dvd_of_pow_eq_one h4
        rw [orderOf_pslSplitGen F E] at hdvd
        obtain ⟨c, hc⟩ := hdvd
        rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc_pos
        · omega
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc_pos) with rfl | hc2
          · omega
          · have : (Fintype.card F - 1) * 2 ≤ (Fintype.card F - 1) * c :=
              Nat.mul_le_mul_left _ hc2
            omega
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show (Fintype.card F - 3) / 4 + 1 - 1 = m by omega, smul_eq_mul]
  rw [ncard_carrier_pslRepI_eq_one, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar, hS_ncard] at hncard_eq
  push_cast at hncard_eq
  rw [hI_term, hN_inv, hNP_inv, hS_sum, add_zero, hT_sum] at hnorm
  rw [cast_card_sq_sub_one_div_two hchar, cast_natCard_psl_odd hchar] at hncard_eq hnorm
  have hqC : (Fintype.card F : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast hq
  set x : ℂ := W.character pslRepN
  set y : ℂ := W.character (pslRepNPrime F E)
  have hprod_scaled : ((Fintype.card F : ℂ) ^ 2 - 1) * (x * y - ((Fintype.card F : ℂ) + 1) / 4) =
      0 := by
    have h1 := hnorm
    have h2 := hncard_eq
    rw [hqC] at h1 h2 ⊢
    linear_combination h1 - h2
  have hq2_ne : (Fintype.card F : ℂ) ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr (by
      exact_mod_cast (show Fintype.card F ^ 2 ≠ 1 by
        have := Fintype.one_lt_card (α := F); nlinarith))
  have hxy : x * y = ((Fintype.card F : ℂ) + 1) / 4 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod_scaled).resolve_left hq2_ne)
  have hsq_sqrt : ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2 = (Fintype.card F : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hquad_eq :
      (x - (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) *
        (x - (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2) = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (x - (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) *
          (x - (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2)
          = x ^ 2 + x + (1 - Complex.I ^ 2 * ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2) / 4 := by
            ring
      _ = x ^ 2 + x + ((Fintype.card F : ℂ) + 1) / 4 := by rw [hI2, hsq_sqrt]; ring
      _ = x * (x + y + 1) - (x * y - ((Fintype.card F : ℂ) + 1) / 4) := by ring
      _ = 0 := by rw [hN_sum, hxy]; ring
  rcases mul_eq_zero.mp hquad_eq with hx1 | hx2
  · have hx := sub_eq_zero.mp hx1
    exact Or.inl ⟨hx, by linear_combination hN_sum - hx⟩
  · have hx := sub_eq_zero.mp hx2
    exact Or.inr ⟨hx, by linear_combination hN_sum - hx⟩

private noncomputable def pslOddEtaPairRaw (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    FDRep ℂ PSL(2, F) × FDRep ℂ PSL(2, F) := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  let θ := pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀)
  let hθ := mid_cusp_frob_ne_self E hq3 hη₀
  have : Simple (TauCeti.GL2Cuspidal θ hθ) := TauCeti.simple_GL2Cuspidal θ hθ
  let hex := split_descendToPSL_of_quadChar_mul_eq E hchar (TauCeti.GL2Cuspidal θ hθ)
    (mid_cusp_scalar_eq_one E hq3 hη₀) (mid_cusp_quad_twist_eq E hq3 hη₀)
  let W₁ := hex.choose
  let W₂ := hex.choose_spec.choose
  exact if W₁.character pslRepN = (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 then
    (W₁, W₂)
  else
    (W₂, W₁)

section EtaAPI

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- **First `((q - 1) / 2)`-dimensional simple representation `η₁` of `PSL(2, F)`** for
`q ≡ 3 (mod 4)`, normalized with `η₁(N) = (-1 + i√q) / 2`. -/
noncomputable def pslOddEta1 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) : FDRep ℂ PSL(2, F) :=
  (pslOddEtaPairRaw F E hq3 hη₀).1

/-- **Second `((q - 1) / 2)`-dimensional simple representation `η₂` of `PSL(2, F)`** for
`q ≡ 3 (mod 4)`, normalized with `η₂(N) = (-1 - i√q) / 2`. -/
noncomputable def pslOddEta2 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) : FDRep ℂ PSL(2, F) :=
  (pslOddEtaPairRaw F E hq3 hη₀).2

private theorem pslOddEta_spec (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    let η₁ := pslOddEta1 F E hq3 hη₀
    let η₂ := pslOddEta2 F E hq3 hη₀
    Simple η₁ ∧ Simple η₂ ∧ ¬ Nonempty (η₁ ≅ η₂) ∧
      η₁.character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 ∧
      η₂.character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 ∧
      (∀ a : ℤ, (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a) →
        η₁.character (pslRepS F E a) = 0 ∧ η₂.character (pslRepS F E a) = 0) ∧
      (∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
        η₁.character (pslRepT F E b) = -((-1 : ℂ) ^ b) ∧
        η₂.character (pslRepT F E b) = -((-1 : ℂ) ^ b)) ∧
      η₁.character pslRepN = (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 ∧
      η₁.character (pslRepNPrime F E) = (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 ∧
      η₂.character pslRepN = (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 ∧
      η₂.character (pslRepNPrime F E) = (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hψ := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
  let θ := pslQuadCharOfRoot F E (mid_cusp_pow_eq_one hη₀)
  let hθ := mid_cusp_frob_ne_self E hq3 hη₀
  have : Simple (TauCeti.GL2Cuspidal θ hθ) := TauCeti.simple_GL2Cuspidal θ hθ
  let hex := split_descendToPSL_of_quadChar_mul_eq E hchar (TauCeti.GL2Cuspidal θ hθ)
    (mid_cusp_scalar_eq_one E hq3 hη₀) (mid_cusp_quad_twist_eq E hq3 hη₀)
  let W₁ := hex.choose
  let W₂ := hex.choose_spec.choose
  obtain ⟨hW₁, hW₂, hnot12, _, _, hI1, hI2, hS_all, hT_all, hN2, hNP2, hNsum⟩ :=
    hex.choose_spec.choose_spec
  have hV_one : (TauCeti.GL2Cuspidal θ hθ).character 1 = (Fintype.card F : ℂ) - 1 := by
    rw [TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_one]
  have hV_J : (TauCeti.GL2Cuspidal θ hθ).character (TauCeti.jordanGL 1 1) = -1 := by
    rw [TauCeti.character_GL2Cuspidal,
      TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ 1 one_ne_zero]
    simp
  have hI1' : W₁.character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 :=
    hI1.trans (by rw [hV_one])
  have hI2' : W₂.character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 :=
    hI2.trans (by rw [hV_one])
  have hNsum' : W₁.character pslRepN + W₁.character (pslRepNPrime F E) = -1 :=
    hNsum.trans hV_J
  have hS_val : ∀ a : ℤ, (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a) →
      W₁.character (pslRepS F E a) = 0 ∧ W₂.character (pslRepS F E a) = 0 := by
    intro a ha
    have hV_S : (descendToPSL (TauCeti.GL2Cuspidal θ hθ)
        (mid_cusp_scalar_eq_one E hq3 hη₀)).character (pslRepS F E a) = 0 := by
      rw [character_descendToPSL_apply, toPGL_pslRepS, character_descendToPGL_mk,
        TauCeti.character_GL2Cuspidal,
        TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using ha)]
    have hs := hS_all a
    exact ⟨hs.1.trans (by rw [hV_S]; ring), hs.2.trans (by rw [hV_S]; ring)⟩
  have hT_val : ∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
      W₁.character (pslRepT F E b) = -((-1 : ℂ) ^ b) ∧
      W₂.character (pslRepT F E b) = -((-1 : ℂ) ^ b) := by
    intro b hb
    have hV_T : (descendToPSL (TauCeti.GL2Cuspidal θ hθ)
        (mid_cusp_scalar_eq_one E hq3 hη₀)).character (pslRepT F E b) =
        -2 * (-1 : ℂ) ^ b := by
      rw [character_descendToPSL_apply,
        fdRep_char_isConj _ (isConj_toPGL_pslRepT_gl2NonSplitTorusHom F E hb),
        character_descendToPGL_mk, TauCeti.character_GL2Cuspidal,
        TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hb]
      have hpow : ((pslEllipticGen F E) ^ b) ^ Fintype.card F = (pslEllipticGen F E) ^ (-b) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm b, zpow_mul, zpow_natCast,
          pslEllipticGen_pow_card, inv_zpow, ← zpow_neg]
      have hτ0 : (θ (pslEllipticGen F E) : ℂ) = -1 := by
        rw [coe_pslQuadCharOfRoot_pslEllipticGen, mid_cusp_sq_eq_neg_one hq3 hη₀]; norm_num
      have hneg1 : (-1 : ℂ) ^ (-b) = (-1 : ℂ) ^ b := by
        rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
      rw [hpow, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
        hτ0, hneg1]
      ring
    have ht := hT_all b hb
    exact ⟨ht.1.trans (by rw [hV_T]; ring), ht.2.trans (by rw [hV_T]; ring)⟩
  have hS_icc : ∀ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
      W₁.character (pslRepS F E a.1) = 0 := by
    intro a
    have ha := Finset.mem_Icc.mp a.2
    refine (hS_val a.1 fun h => ?_).1
    have h1 : (pslSplitGen F E) ^ (2 * a.1) = 1 := by
      have : (pslSplitGen F E) ^ ((2 * a.1 : ℕ) : ℤ) = 1 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
        conv_lhs => rhs; rw [h, zpow_neg]
        exact mul_inv_cancel _
      exact_mod_cast this
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [orderOf_pslSplitGen F E] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hT_icc : ∀ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
      W₁.character (pslRepT F E b.1) = (-1 : ℂ) ^ (b.1 + 1) := by
    intro b
    have hb := Finset.mem_Icc.mp b.2
    have hnotMem : (((pslEllipticGen F E) ^ (b.1 : ℤ) : Eˣ) : E) ∉
        Set.range (algebraMap F E) := by
      refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
      have := Int.le_of_dvd (by omega) hdvd; omega
    have hval := (hT_val b.1 hnotMem).1
    rw [zpow_natCast] at hval
    rw [hval, pow_succ]
    ring
  have hunip := mid_cusp_unipotent_values E hq3 W₁ hI1' hS_icc hT_icc hNsum'
  dsimp only [pslOddEta1, pslOddEta2]
  unfold pslOddEtaPairRaw
  dsimp only
  split_ifs with hcond
  · rcases hunip with ⟨_, hNP1⟩ | ⟨hx2, _⟩
    · exact ⟨hW₁, hW₂, hnot12, hI1', hI2', hS_val, hT_val, hcond, hNP1,
        hN2.trans hNP1, hNP2.trans hcond⟩
    · exfalso
      have heq := hcond.symm.trans hx2
      have hsq : Real.sqrt (Fintype.card F) = 0 := by
        have him := congrArg Complex.im heq
        simp only [Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.neg_im,
          Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add, neg_zero, zero_sub] at him
        linarith
      have hpos : 0 < Real.sqrt (Fintype.card F) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      linarith
  · rcases hunip with ⟨hx1, _⟩ | ⟨hx2, hNP1⟩
    · exact (hcond hx1).elim
    · have hnot21 : ¬ Nonempty (W₂ ≅ W₁) := fun ⟨e⟩ => hnot12 ⟨e.symm⟩
      exact ⟨hW₂, hW₁, hnot21, hI2', hI1', fun a ha => (hS_val a ha).symm,
        fun b hb => (hT_val b hb).symm, hN2.trans hNP1, hNP2.trans hx2, hx2, hNP1⟩

/-- Simplicity of `pslOddEta1 F E hq3 hη₀`. -/
theorem simple_pslOddEta1 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Simple (pslOddEta1 F E hq3 hη₀) :=
  (pslOddEta_spec F E hq3 hη₀).1

/-- Simplicity of `pslOddEta2 F E hq3 hη₀`. -/
theorem simple_pslOddEta2 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Simple (pslOddEta2 F E hq3 hη₀) :=
  (pslOddEta_spec F E hq3 hη₀).2.1

/-- `pslOddEta1` and `pslOddEta2` are non-isomorphic representations of `PSL(2, F)`. -/
theorem not_nonempty_iso_pslOddEta1_pslOddEta2 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    ¬ Nonempty (pslOddEta1 F E hq3 hη₀ ≅ pslOddEta2 F E hq3 hη₀) :=
  (pslOddEta_spec F E hq3 hη₀).2.2.1

/-- Membership of `(pslOddEta1 ...).character` in `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslOddEta1_mem_irreducibleCharacters (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta1 F E hq3 hη₀).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslOddEta1 F E hq3 hη₀
  exact (pslOddEta1 F E hq3 hη₀).character_mem_irreducibleCharacters

/-- Membership of `(pslOddEta2 ...).character` in `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslOddEta2_mem_irreducibleCharacters (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta2 F E hq3 hη₀).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslOddEta2 F E hq3 hη₀
  exact (pslOddEta2 F E hq3 hη₀).character_mem_irreducibleCharacters

/-- Value of `(pslOddEta1 ...).character` at `pslRepI`. -/
theorem character_pslOddEta1_pslRepI (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta1 F E hq3 hη₀).character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.1

/-- Value of `(pslOddEta2 ...).character` at `pslRepI`. -/
theorem character_pslOddEta2_pslRepI (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta2 F E hq3 hη₀).character pslRepI = ((Fintype.card F : ℂ) - 1) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.2.1

@[simp]
theorem finrank_pslOddEta1 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Module.finrank ℂ (pslOddEta1 F E hq3 hη₀) = (Fintype.card F - 1) / 2 := by
  have hI := character_pslOddEta1_pslRepI F E hq3 hη₀
  rw [pslRepI_def, FDRep.char_one] at hI
  apply Nat.cast_injective (R := ℂ)
  have hdvd : 2 ∣ Fintype.card F - 1 := ⟨2 * ((Fintype.card F - 3) / 4) + 1, by omega⟩
  have hmul := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hdvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hmul
  linear_combination hI - hmul / 2

@[simp]
theorem finrank_pslOddEta2 (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Module.finrank ℂ (pslOddEta2 F E hq3 hη₀) = (Fintype.card F - 1) / 2 := by
  have hI := character_pslOddEta2_pslRepI F E hq3 hη₀
  rw [pslRepI_def, FDRep.char_one] at hI
  apply Nat.cast_injective (R := ℂ)
  have hdvd : 2 ∣ Fintype.card F - 1 := ⟨2 * ((Fintype.card F - 3) / 4) + 1, by omega⟩
  have hmul := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hdvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hmul
  linear_combination hI - hmul / 2

/-- Value of `(pslOddEta1 ...).character` at `pslRepN`. -/
@[simp]
theorem character_pslOddEta1_pslRepN (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta1 F E hq3 hη₀).character pslRepN =
      (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.2.1

/-- Value of `(pslOddEta1 ...).character` at `pslRepNPrime F E`. -/
@[simp]
theorem character_pslOddEta1_pslRepNPrime (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta1 F E hq3 hη₀).character (pslRepNPrime F E) =
      (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.2.2.1

/-- Value of `(pslOddEta2 ...).character` at `pslRepN`. -/
@[simp]
theorem character_pslOddEta2_pslRepN (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta2 F E hq3 hη₀).character pslRepN =
      (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.2.2.2.1

/-- Value of `(pslOddEta2 ...).character` at `pslRepNPrime F E`. -/
@[simp]
theorem character_pslOddEta2_pslRepNPrime (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    (pslOddEta2 F E hq3 hη₀).character (pslRepNPrime F E) =
      (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.2.2.2.2

/-- Value of `(pslOddEta1 ...).character` at `pslRepS F E a` (`σ ^ a ≠ σ ^ (-a)`). -/
theorem character_pslOddEta1_pslRepS (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslOddEta1 F E hq3 hη₀).character (pslRepS F E a) = 0 :=
  ((pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.1 a ha).1

/-- Value of `(pslOddEta2 ...).character` at `pslRepS F E a` (`σ ^ a ≠ σ ^ (-a)`). -/
theorem character_pslOddEta2_pslRepS (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslOddEta2 F E hq3 hη₀).character (pslRepS F E a) = 0 :=
  ((pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.1 a ha).2

/-- Value of `(pslOddEta1 ...).character` at `pslRepT F E b` (`τ₀ ^ b ∉ F`). -/
theorem character_pslOddEta1_pslRepT (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslOddEta1 F E hq3 hη₀).character (pslRepT F E b) = -((-1 : ℂ) ^ b) :=
  ((pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.1 b hb).1

/-- Value of `(pslOddEta2 ...).character` at `pslRepT F E b` (`τ₀ ^ b ∉ F`). -/
theorem character_pslOddEta2_pslRepT (hq3 : Fintype.card F % 4 = 3)
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslOddEta2 F E hq3 hη₀).character (pslRepT F E b) = -((-1 : ℂ) ^ b) :=
  ((pslOddEta_spec F E hq3 hη₀).2.2.2.2.2.2.1 b hb).2

end EtaAPI

end ThreeModFourSplit

/-! ### Section 3: Midpoint Principal-Series Split `ξ₁, ξ₂` for `q ≡ 1 (mod 4)` -/

section OneModFourSplit

private theorem mid_prin_pow_eq_one {q : ℕ} {ε : ℂ} (hε : IsPrimitiveRoot ε (q - 1)) :
    (ε ^ ((q - 1) / 4)) ^ (q - 1) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]

private theorem mid_prin_sq_eq_neg_one {q : ℕ} (hq5 : 5 ≤ q) (hq1 : q % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) :
    (ε ^ ((q - 1) / 4)) ^ 2 = -1 := by
  set r : ℕ := (q - 1) / 4
  have hr : 0 < r := by omega
  have hqm1 : q - 1 = 2 * (2 * r) := by omega
  have hprim : IsPrimitiveRoot ε (2 * (2 * r)) := hqm1 ▸ hε
  have hhalf := prim_even_half_eq_neg_one hprim (by omega)
  rwa [← pow_mul, show r * 2 = 2 * r by ring]

private theorem mid_prin_ne_inv {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε) ≠
      (pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε))⁻¹ := by
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  intro h
  have hval := congrArg (fun φ : Fˣ →* ℂˣ => (φ (pslSplitGen F E) : ℂ)) h
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, coe_pslSplitCharOfRoot_gen] at hval
  have hsq := mid_prin_sq_eq_neg_one hq5 hq1 hε
  have hz0 : ε ^ ((Fintype.card F - 1) / 4) ≠ 0 := fun h0 => by
    rw [h0] at hsq; norm_num at hsq
  have hmul : ε ^ ((Fintype.card F - 1) / 4) * ε ^ ((Fintype.card F - 1) / 4) =
      (ε ^ ((Fintype.card F - 1) / 4))⁻¹ * ε ^ ((Fintype.card F - 1) / 4) :=
    congrArg (· * ε ^ ((Fintype.card F - 1) / 4)) hval
  rw [← sq, hsq, inv_mul_cancel₀ hz0] at hmul
  norm_num at hmul

private theorem mid_prin_scalar_eq_one {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (u : Fˣ) :
    let α := pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε)
    (TauCeti.GL2PrincipalSeries F α α⁻¹).character
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      (TauCeti.GL2PrincipalSeries F α α⁻¹).character 1 := by
  intro α
  rw [TauCeti.character_GL2PrincipalSeries_scalar α α⁻¹ u, MonoidHom.inv_apply, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, mul_one, TauCeti.character_one_GL2PrincipalSeries]

private theorem mid_prin_quad_twist_eq {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    let α := pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε)
    (TauCeti.GL2Linear F (pslQuadChar F)).character *
        (TauCeti.GL2PrincipalSeries F α α⁻¹).character =
      (TauCeti.GL2PrincipalSeries F α α⁻¹).character := by
  intro α
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hα_sq : α * α = pslQuadChar F := by
    refine ext_of_zpowers_eq_top (fun x => zpowers_pslSplitGen F E ▸ Subgroup.mem_top x) ?_
    apply Units.ext
    rw [MonoidHom.mul_apply, Units.val_mul, coe_pslSplitCharOfRoot_gen, ← sq,
      mid_prin_sq_eq_neg_one hq5 hq1 hε, pslQuadChar_pslSplitGen F E hchar, Units.val_neg,
      Units.val_one]
  have hq_mul_α : pslQuadChar F * α = α⁻¹ := by
    rw [← hα_sq]
    exact ext_of_zpowers_eq_top (fun x => zpowers_pslSplitGen F E ▸ Subgroup.mem_top x) <| by
      apply Units.ext
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      have hsq := mid_prin_sq_eq_neg_one hq5 hq1 hε
      have hz0 : (α (pslSplitGen F E) : ℂ) ≠ 0 := Units.ne_zero _
      have ha2 : (α (pslSplitGen F E) : ℂ) ^ 2 = -1 := by
        simpa [α, coe_pslSplitCharOfRoot_gen] using hsq
      apply mul_right_cancel₀ hz0
      rw [inv_mul_cancel₀ hz0]
      calc
        ((α (pslSplitGen F E) : ℂ) * (α (pslSplitGen F E) : ℂ)) *
            (α (pslSplitGen F E) : ℂ) * (α (pslSplitGen F E) : ℂ) =
          ((α (pslSplitGen F E) : ℂ) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [ha2]
        _ = 1 := by norm_num
  have hq_mul_inv : pslQuadChar F * α⁻¹ = α := by
    rw [← hα_sq, mul_assoc, mul_inv_cancel, mul_one]
  rw [← TauCeti.character_GL2PrincipalSeries_mul_eq_mul, hq_mul_α, hq_mul_inv]
  exact FDRep.char_iso (TauCeti.nonempty_iso_GL2PrincipalSeries_swap F α⁻¹ α).some

private theorem mid_prin_unipotent_values {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    (W : FDRep ℂ PSL(2, F)) [Simple W]
    (hI : W.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2)
    (hS : ∀ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      W.character (pslRepS F E a.1) = (-1 : ℂ) ^ a.1)
    (hT : ∀ b : Finset.Icc 1 ((Fintype.card F - 1) / 4), W.character (pslRepT F E b.1) = 0)
    (hN_sum : W.character pslRepN + W.character (pslRepNPrime F E) = 1) :
    (W.character pslRepN = (1 + Real.sqrt (Fintype.card F)) / 2 ∧
      W.character (pslRepNPrime F E) = (1 - Real.sqrt (Fintype.card F)) / 2) ∨
    (W.character pslRepN = (1 - Real.sqrt (Fintype.card F)) / 2 ∧
      W.character (pslRepNPrime F E) = (1 + Real.sqrt (Fintype.card F)) / 2) := by
  classical
  let _ : Fintype PSL(2, F) := Fintype.ofFinite PSL(2, F)
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  have hnorm := (FDRep.simple_iff_char_is_norm_one W).mp inferInstance
  rw [sum_psl_one_mod_four F E hq1 (fun g => W.character g * W.character g⁻¹)
    (fun x y hxy => char_mul_inv_isConj W hxy)] at hnorm
  have hI_term : W.character pslRepI * W.character pslRepI⁻¹ =
      (((Fintype.card F : ℂ) + 1) / 2) ^ 2 := by
    rw [pslRepI_def, inv_one, ← pslRepI_def, hI, sq]
  have hN_inv : W.character (pslRepN : PSL(2, F))⁻¹ = W.character pslRepN :=
    fdRep_char_isConj W (isConj_pslRepN_inv_pslRepN_of_mod_four_eq_one hq1)
  have hNP_inv : W.character (pslRepNPrime F E)⁻¹ = W.character (pslRepNPrime F E) := by
    have hconjNP : IsConj (pslRepNPrime F E)⁻¹ (pslRepNPrime F E) := by
      have hinv : (pslRepNPrime F E)⁻¹ =
          Matrix.ProjectiveSpecialLinearGroup.upperRightHom (-(pslSplitGen F E : F)) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [pslRepNPrime_def, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      rw [hinv]
      refine isConj_upperRightHom_pslRepNPrime F E ?_
      have hsq_neg1 : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
      intro hsq
      obtain ⟨c, hc⟩ := hsq_neg1
      obtain ⟨d, hd⟩ := hsq
      refine not_isSquare_val_pslSplitGen F E hchar ⟨c * d, ?_⟩
      have hcd : (c * d) * (c * d) = (c * c) * (d * d) := by ring
      rw [hcd, ← hc, ← hd]; ring
    exact fdRep_char_isConj W hconjNP
  have hT_sum : (∑ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) *
        (W.character (pslRepT F E b.1) * W.character (pslRepT F E b.1)⁻¹)) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [hT b, zero_mul, mul_zero]
  have hS_sum : (∑ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) *
        (W.character (pslRepS F E a.1) * W.character (pslRepS F E a.1)⁻¹)) =
      ∑ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
        ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fdRep_char_inv W, hS a, map_pow, map_neg, map_one, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hncard_eq := congrArg (Nat.cast (R := ℂ)) (sum_ncard_one_mod_four F E hq1)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique] at hncard_eq
  simp only [pslConjClassOfOneModFourParam_inl, pslConjClassOfOneModFourParam_inr_inl,
    pslConjClassOfOneModFourParam_inr_inr_inl,
    pslConjClassOfOneModFourParam_inr_inr_inr_inl,
    pslConjClassOfOneModFourParam_inr_inr_inr_inr] at hncard_eq
  set m : ℕ := (Fintype.card F - 1) / 4
  have hmpos : 1 ≤ m := by omega
  have hq : Fintype.card F = 4 * m + 1 := by omega
  have hT_ncard : (∑ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard) =
      m * (Fintype.card F * (Fintype.card F - 1)) := by
    have hconst : ∀ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
        (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F - 1) := by
      intro b
      have hbm := Finset.mem_Icc.mp b.2
      have hnotMem : (((pslEllipticGen F E) ^ (b.1 : ℤ) : Eˣ) : E) ∉
          Set.range (algebraMap F E) := by
        refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
        have := Int.le_of_dvd (by omega) hdvd; omega
      refine ncard_carrier_pslRepT_of_trace_ne_zero F E hchar hnotMem ?_
      intro htr0
      have htrE := algebraMap_pslEllipticTrace_eq_add_neg F E (b.1 : ℤ)
      rw [htr0, map_zero] at htrE
      have hmul := congrArg (· * ((pslEllipticGen F E : E) ^ b.1)) htrE.symm
      simp only [zero_mul, add_mul, zpow_neg, zpow_natCast] at hmul
      have h0 : ((pslEllipticGen F E : E) ^ b.1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
      rw [inv_mul_cancel₀ h0] at hmul
      have hpow2 : (pslEllipticGen F E) ^ (2 * b.1) = -1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, two_mul, pow_add]
        linear_combination hmul
      have hpow4 : (pslEllipticGen F E) ^ (4 * b.1) = 1 := by
        rw [show 4 * b.1 = 2 * b.1 * 2 by ring, pow_mul, hpow2, neg_one_sq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow4
      rw [orderOf_pslEllipticGen F E] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show (Fintype.card F - 1) / 4 + 1 - 1 = m by omega, smul_eq_mul]
  rw [ncard_carrier_pslRepI_eq_one, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar, hT_ncard] at hncard_eq
  push_cast [Fintype.card_pos] at hncard_eq
  rw [hI_term, hN_inv, hNP_inv, hT_sum, add_zero, hS_sum] at hnorm
  rw [cast_card_sq_sub_one_div_two hchar, cast_natCard_psl_odd hchar] at hncard_eq hnorm
  have hqC : (Fintype.card F : ℂ) = 4 * (m : ℂ) + 1 := by exact_mod_cast hq
  set x : ℂ := W.character pslRepN
  set y : ℂ := W.character (pslRepNPrime F E)
  have hsq_scaled : (((Fintype.card F : ℂ) ^ 2 - 1) / 2) *
      (x ^ 2 + y ^ 2 - ((Fintype.card F : ℂ) + 1) / 2) = 0 := by
    have h1 := hnorm
    have h2 := hncard_eq
    rw [hqC] at h1 h2 ⊢
    linear_combination h1 - h2
  have hq2_ne : (((Fintype.card F : ℂ) ^ 2 - 1) / 2) ≠ 0 :=
    div_ne_zero
      (sub_ne_zero.mpr (by exact_mod_cast (show Fintype.card F ^ 2 ≠ 1 by nlinarith)))
      two_ne_zero
  have hx2y2 : x ^ 2 + y ^ 2 = ((Fintype.card F : ℂ) + 1) / 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsq_scaled).resolve_left hq2_ne)
  have hsq_sqrt : ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2 = (Fintype.card F : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hquad_eq :
      (x - (1 + Real.sqrt (Fintype.card F)) / 2) *
        (x - (1 - Real.sqrt (Fintype.card F)) / 2) = 0 := by
    calc
      (x - (1 + Real.sqrt (Fintype.card F)) / 2) *
          (x - (1 - Real.sqrt (Fintype.card F)) / 2)
          = x ^ 2 - x + (1 - ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2) / 4 := by ring
      _ = x ^ 2 - x + (1 - (Fintype.card F : ℂ)) / 4 := by rw [hsq_sqrt]
      _ = ((x ^ 2 + y ^ 2 - ((Fintype.card F : ℂ) + 1) / 2) -
            (x + y - 1) * (y - x + 1)) / 2 := by ring
      _ = 0 := by rw [hx2y2, hN_sum]; ring
  rcases mul_eq_zero.mp hquad_eq with hx1 | hx2
  · have hx := sub_eq_zero.mp hx1
    exact Or.inl ⟨hx, by linear_combination hN_sum - hx⟩
  · have hx := sub_eq_zero.mp hx2
    exact Or.inr ⟨hx, by linear_combination hN_sum - hx⟩

private noncomputable def pslOddXiPairRaw (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    FDRep ℂ PSL(2, F) × FDRep ℂ PSL(2, F) := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  let α := pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε)
  have : Simple (TauCeti.GL2PrincipalSeries F α α⁻¹) :=
    (TauCeti.simple_GL2PrincipalSeries_iff F α α⁻¹).mpr (mid_prin_ne_inv E hq1 hε)
  let hex := split_descendToPSL_of_quadChar_mul_eq E hchar (TauCeti.GL2PrincipalSeries F α α⁻¹)
    (mid_prin_scalar_eq_one E hε) (mid_prin_quad_twist_eq E hq1 hε)
  let W₁ := hex.choose
  let W₂ := hex.choose_spec.choose
  exact if W₁.character pslRepN = (1 + Real.sqrt (Fintype.card F)) / 2 then
    (W₁, W₂)
  else
    (W₂, W₁)

section XiAPI

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- **First `((q + 1) / 2)`-dimensional simple representation `ξ₁` of `PSL(2, F)`** for
`q ≡ 1 (mod 4)`, normalized with `ξ₁(N) = (1 + √q) / 2`. -/
noncomputable def pslOddXi1 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : FDRep ℂ PSL(2, F) :=
  (pslOddXiPairRaw F E hq1 hε).1

/-- **Second `((q + 1) / 2)`-dimensional simple representation `ξ₂` of `PSL(2, F)`** for
`q ≡ 1 (mod 4)`, normalized with `ξ₂(N) = (1 - √q) / 2`. -/
noncomputable def pslOddXi2 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : FDRep ℂ PSL(2, F) :=
  (pslOddXiPairRaw F E hq1 hε).2

private theorem pslOddXi_spec (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    let ξ₁ := pslOddXi1 F E hq1 hε
    let ξ₂ := pslOddXi2 F E hq1 hε
    Simple ξ₁ ∧ Simple ξ₂ ∧ ¬ Nonempty (ξ₁ ≅ ξ₂) ∧
      ξ₁.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 ∧
      ξ₂.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 ∧
      (∀ a : ℤ, (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a) →
        ξ₁.character (pslRepS F E a) = (-1 : ℂ) ^ a ∧
        ξ₂.character (pslRepS F E a) = (-1 : ℂ) ^ a) ∧
      (∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
        ξ₁.character (pslRepT F E b) = 0 ∧ ξ₂.character (pslRepT F E b) = 0) ∧
      ξ₁.character pslRepN = (1 + Real.sqrt (Fintype.card F)) / 2 ∧
      ξ₁.character (pslRepNPrime F E) = (1 - Real.sqrt (Fintype.card F)) / 2 ∧
      ξ₂.character pslRepN = (1 - Real.sqrt (Fintype.card F)) / 2 ∧
      ξ₂.character (pslRepNPrime F E) = (1 + Real.sqrt (Fintype.card F)) / 2 := by
  classical
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  have hchar : ringChar F ≠ 2 := fun h2 => by
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2; omega
  let α := pslSplitCharOfRoot F E (mid_prin_pow_eq_one hε)
  have : Simple (TauCeti.GL2PrincipalSeries F α α⁻¹) :=
    (TauCeti.simple_GL2PrincipalSeries_iff F α α⁻¹).mpr (mid_prin_ne_inv E hq1 hε)
  let hex := split_descendToPSL_of_quadChar_mul_eq E hchar (TauCeti.GL2PrincipalSeries F α α⁻¹)
    (mid_prin_scalar_eq_one E hε) (mid_prin_quad_twist_eq E hq1 hε)
  let W₁ := hex.choose
  let W₂ := hex.choose_spec.choose
  obtain ⟨hW₁, hW₂, hnot12, _, _, hI1, hI2, hS_all, hT_all, hN2, hNP2, hNsum⟩ :=
    hex.choose_spec.choose_spec
  have hV_one : (TauCeti.GL2PrincipalSeries F α α⁻¹).character 1 = (Fintype.card F : ℂ) + 1 :=
    TauCeti.character_one_GL2PrincipalSeries F α α⁻¹
  have hV_J : (TauCeti.GL2PrincipalSeries F α α⁻¹).character (TauCeti.jordanGL 1 1) = 1 := by
    rw [TauCeti.character_GL2PrincipalSeries_jordanGL _ _ 1 one_ne_zero]; simp
  have hI1' : W₁.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 :=
    hI1.trans (by rw [hV_one])
  have hI2' : W₂.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 :=
    hI2.trans (by rw [hV_one])
  have hNsum' : W₁.character pslRepN + W₁.character (pslRepNPrime F E) = 1 :=
    hNsum.trans hV_J
  have hS_val : ∀ a : ℤ, (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a) →
      W₁.character (pslRepS F E a) = (-1 : ℂ) ^ a ∧
      W₂.character (pslRepS F E a) = (-1 : ℂ) ^ a := by
    intro a ha
    have hV_S : (descendToPSL (TauCeti.GL2PrincipalSeries F α α⁻¹)
        (mid_prin_scalar_eq_one E hε)).character (pslRepS F E a) = 2 * (-1 : ℂ) ^ a := by
      rw [character_descendToPSL_apply, toPGL_pslRepS, character_descendToPGL_mk,
        TauCeti.character_GL2PrincipalSeries_diagGL _ _ ha]
      simp only [α, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, coe_pslSplitCharOfRoot_zpow]
      rw [zpow_neg, inv_inv, ← mul_zpow, ← sq, mid_prin_sq_eq_neg_one hq5 hq1 hε,
        ← mul_inv, ← mul_zpow, ← sq, mid_prin_sq_eq_neg_one hq5 hq1 hε, ← inv_zpow,
        show (-1 : ℂ)⁻¹ = -1 by norm_num]
      ring
    have hs := hS_all a
    exact ⟨hs.1.trans (by rw [hV_S]; ring), hs.2.trans (by rw [hV_S]; ring)⟩
  have hT_val : ∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
      W₁.character (pslRepT F E b) = 0 ∧ W₂.character (pslRepT F E b) = 0 := by
    intro b hb
    have hV_T : (descendToPSL (TauCeti.GL2PrincipalSeries F α α⁻¹)
        (mid_prin_scalar_eq_one E hε)).character (pslRepT F E b) = 0 := by
      rw [character_descendToPSL_apply,
        fdRep_char_isConj _ (isConj_toPGL_pslRepT_gl2NonSplitTorusHom F E hb),
        character_descendToPGL_mk, TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hb]
    have ht := hT_all b hb
    exact ⟨ht.1.trans (by rw [hV_T]; ring), ht.2.trans (by rw [hV_T]; ring)⟩
  have hS_icc : ∀ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      W₁.character (pslRepS F E a.1) = (-1 : ℂ) ^ a.1 := by
    intro a
    have ha := Finset.mem_Icc.mp a.2
    have hne : (pslSplitGen F E) ^ (a.1 : ℤ) ≠ (pslSplitGen F E) ^ (-(a.1 : ℤ)) := by
      intro h
      have h1 : (pslSplitGen F E) ^ (2 * a.1) = 1 := by
        have : (pslSplitGen F E) ^ ((2 * a.1 : ℕ) : ℤ) = 1 := by
          rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
          conv_lhs => rhs; rw [h, zpow_neg]
          exact mul_inv_cancel _
        exact_mod_cast this
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [orderOf_pslSplitGen F E] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
    simpa [zpow_natCast] using (hS_val a.1 hne).1
  have hT_icc : ∀ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      W₁.character (pslRepT F E b.1) = 0 := by
    intro b
    have hb := Finset.mem_Icc.mp b.2
    refine (hT_val b.1 ?_).1
    refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
    have := Int.le_of_dvd (by omega) hdvd; omega
  have hunip := mid_prin_unipotent_values E hq1 W₁ hI1' hS_icc hT_icc hNsum'
  dsimp only [pslOddXi1, pslOddXi2]
  unfold pslOddXiPairRaw
  dsimp only
  split_ifs with hcond
  · rcases hunip with ⟨_, hNP1⟩ | ⟨hx2, _⟩
    · exact ⟨hW₁, hW₂, hnot12, hI1', hI2', hS_val, hT_val, hcond, hNP1,
        hN2.trans hNP1, hNP2.trans hcond⟩
    · exfalso
      have heq := hcond.symm.trans hx2
      have hsq : Real.sqrt (Fintype.card F) = 0 := by
        have hre := congrArg Complex.re heq
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re] at hre
        linarith
      have hpos : 0 < Real.sqrt (Fintype.card F) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      linarith
  · rcases hunip with ⟨hx1, _⟩ | ⟨hx2, hNP1⟩
    · exact (hcond hx1).elim
    · have hnot21 : ¬ Nonempty (W₂ ≅ W₁) := fun ⟨e⟩ => hnot12 ⟨e.symm⟩
      exact ⟨hW₂, hW₁, hnot21, hI2', hI1', fun a ha => (hS_val a ha).symm,
        fun b hb => (hT_val b hb).symm, hN2.trans hNP1, hNP2.trans hx2, hx2, hNP1⟩

/-- Simplicity of `pslOddXi1 F E hq1 hε`. -/
theorem simple_pslOddXi1 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    Simple (pslOddXi1 F E hq1 hε) :=
  (pslOddXi_spec F E hq1 hε).1

/-- Simplicity of `pslOddXi2 F E hq1 hε`. -/
theorem simple_pslOddXi2 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    Simple (pslOddXi2 F E hq1 hε) :=
  (pslOddXi_spec F E hq1 hε).2.1

/-- `pslOddXi1` and `pslOddXi2` are non-isomorphic representations of `PSL(2, F)`. -/
theorem not_nonempty_iso_pslOddXi1_pslOddXi2 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    ¬ Nonempty (pslOddXi1 F E hq1 hε ≅ pslOddXi2 F E hq1 hε) :=
  (pslOddXi_spec F E hq1 hε).2.2.1

/-- Membership of `(pslOddXi1 ...).character` in `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslOddXi1_mem_irreducibleCharacters (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi1 F E hq1 hε).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslOddXi1 F E hq1 hε
  exact (pslOddXi1 F E hq1 hε).character_mem_irreducibleCharacters

/-- Membership of `(pslOddXi2 ...).character` in `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslOddXi2_mem_irreducibleCharacters (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi2 F E hq1 hε).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslOddXi2 F E hq1 hε
  exact (pslOddXi2 F E hq1 hε).character_mem_irreducibleCharacters

/-- Value of `(pslOddXi1 ...).character` at `pslRepI`. -/
theorem character_pslOddXi1_pslRepI (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi1 F E hq1 hε).character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.1

/-- Value of `(pslOddXi2 ...).character` at `pslRepI`. -/
theorem character_pslOddXi2_pslRepI (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi2 F E hq1 hε).character pslRepI = ((Fintype.card F : ℂ) + 1) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.2.1

@[simp]
theorem finrank_pslOddXi1 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    Module.finrank ℂ (pslOddXi1 F E hq1 hε) = (Fintype.card F + 1) / 2 := by
  have hI := character_pslOddXi1_pslRepI F E hq1 hε
  rw [pslRepI_def, FDRep.char_one] at hI
  apply Nat.cast_injective (R := ℂ)
  have hdvd : 2 ∣ Fintype.card F + 1 := ⟨2 * ((Fintype.card F - 1) / 4) + 1, by omega⟩
  have hmul := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hdvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hmul
  linear_combination hI - hmul / 2

@[simp]
theorem finrank_pslOddXi2 (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    Module.finrank ℂ (pslOddXi2 F E hq1 hε) = (Fintype.card F + 1) / 2 := by
  have hI := character_pslOddXi2_pslRepI F E hq1 hε
  rw [pslRepI_def, FDRep.char_one] at hI
  apply Nat.cast_injective (R := ℂ)
  have hdvd : 2 ∣ Fintype.card F + 1 := ⟨2 * ((Fintype.card F - 1) / 4) + 1, by omega⟩
  have hmul := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hdvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hmul
  linear_combination hI - hmul / 2

/-- Value of `(pslOddXi1 ...).character` at `pslRepN`. -/
@[simp]
theorem character_pslOddXi1_pslRepN (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi1 F E hq1 hε).character pslRepN = (1 + Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.2.1

/-- Value of `(pslOddXi1 ...).character` at `pslRepNPrime F E`. -/
@[simp]
theorem character_pslOddXi1_pslRepNPrime (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi1 F E hq1 hε).character (pslRepNPrime F E) = (1 - Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.2.2.1

/-- Value of `(pslOddXi2 ...).character` at `pslRepN`. -/
@[simp]
theorem character_pslOddXi2_pslRepN (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi2 F E hq1 hε).character pslRepN = (1 - Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.2.2.2.1

/-- Value of `(pslOddXi2 ...).character` at `pslRepNPrime F E`. -/
@[simp]
theorem character_pslOddXi2_pslRepNPrime (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    (pslOddXi2 F E hq1 hε).character (pslRepNPrime F E) = (1 + Real.sqrt (Fintype.card F)) / 2 :=
  (pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.2.2.2.2

/-- Value of `(pslOddXi1 ...).character` at `pslRepS F E a` (`σ ^ a ≠ σ ^ (-a)`). -/
theorem character_pslOddXi1_pslRepS (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslOddXi1 F E hq1 hε).character (pslRepS F E a) = (-1 : ℂ) ^ a :=
  ((pslOddXi_spec F E hq1 hε).2.2.2.2.2.1 a ha).1

/-- Value of `(pslOddXi2 ...).character` at `pslRepS F E a` (`σ ^ a ≠ σ ^ (-a)`). -/
theorem character_pslOddXi2_pslRepS (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslOddXi2 F E hq1 hε).character (pslRepS F E a) = (-1 : ℂ) ^ a :=
  ((pslOddXi_spec F E hq1 hε).2.2.2.2.2.1 a ha).2

/-- Value of `(pslOddXi1 ...).character` at `pslRepT F E b` (`τ₀ ^ b ∉ F`). -/
theorem character_pslOddXi1_pslRepT (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslOddXi1 F E hq1 hε).character (pslRepT F E b) = 0 :=
  ((pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.1 b hb).1

/-- Value of `(pslOddXi2 ...).character` at `pslRepT F E b` (`τ₀ ^ b ∉ F`). -/
theorem character_pslOddXi2_pslRepT (hq1 : Fintype.card F % 4 = 1)
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslOddXi2 F E hq1 hε).character (pslRepT F E b) = 0 :=
  ((pslOddXi_spec F E hq1 hε).2.2.2.2.2.2.1 b hb).2

end XiAPI

end OneModFourSplit

end Papers.arxiv_2402_10467

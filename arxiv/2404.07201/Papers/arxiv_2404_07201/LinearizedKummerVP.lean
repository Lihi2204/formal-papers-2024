module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07201.Recovery
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Virtual Projections for Linearized-Kummer Curves and Hermitian Example

This module formalizes Section 2.3 (`\label{S:vp_Kummer}`) of `arXiv:2404.07201v1`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It proves the general fiber-annihilator
subcode inclusion (Theorem `\label{T:alt}`), constructs and analyzes linearized-Kummer function
fields `L(y) = x^u` together with their unique place at infinity and repaired virtual-projection
corollaries, and formalizes the `q = 2` Hermitian curve example `x^3 = y^2 + y` over `𝔽_4`.

## Main declarations

- `Papers.«arxiv-2404.07201».linearAnnihilator`: product `∏ i ∈ S, (z - algebraMap B K (α i))`
  annihilating the fiber over `S`.
- `Papers.«arxiv-2404.07201».poleDivisor_sub_algebraMap_of_ord_infty`,
  `Papers.«arxiv-2404.07201».poleDivisor_linearAnnihilator`: exact pole divisors and regularity
  away from `P_∞` for `z - α_i` and `linearAnnihilator`.
- `Papers.«arxiv-2404.07201».virtualProjection_le_goppaEvalCode_of_fiberDivisor`: Theorem
  `\label{T:alt}` showing `VP_t(β P_∞, D) ≤ C(D, (β + s |A'_t| (l - m)) P_∞)`.
- `Papers.«arxiv-2404.07201».IsLinearizedKummerCoordinates`,
  `Papers.«arxiv-2404.07201».IsHermitianCoordinates.toLinearizedKummer`,
  `Papers.«arxiv-2404.07201».exists_isLinearizedKummerCoordinates`,
  `Papers.«arxiv-2404.07201».coprime_of_dvd_geomSum`,
  `Papers.«arxiv-2404.07201».IsLinearizedKummerCoordinates.exists_inftyPlace`: coordinate system,
  existence, coprimality from `u ∣ ∑_{j < l'} q^j`, and unique rational place at infinity `P_∞`.
- `Papers.«arxiv-2404.07201».virtualProjection_le_goppaEvalCode_linearizedKummer_x`,
  `Papers.«arxiv-2404.07201».virtualProjection_le_goppaEvalCode_traceKummer_x`,
  `Papers.«arxiv-2404.07201».virtualProjection_le_goppaEvalCode_linearizedKummer_y`: repaired
  virtual-projection corollaries for `L(y) = x^u`.
- `Papers.«arxiv-2404.07201».hermitianQ2_section23_partitions`: construction of all `8` affine
  rational places on `x^3 = y^2 + y` over `𝔽_4`, exact zero divisors of `x - a` and `y - b`,
  `T:alt` (`s = 2`, `s = 3`), and `T:recover1` applicability (`β < 8` vs `β < 6`, failing at
  `β = 6, 7` on the `6`-point `{α, α + 1}` `y`-partition).

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 2.3:
  - Setup and Theorem `\label{T:alt}` (lines 310–328): `linearAnnihilator`,
    `poleDivisor_sub_algebraMap_of_ord_infty`, `poleDivisor_linearAnnihilator`,
    `virtualProjection_le_goppaEvalCode_of_fiberDivisor`.
  - Linearized-Kummer Corollary (lines 332–348): `IsLinearizedKummerCoordinates`,
    `IsLinearizedKummerCoordinates.exists_inftyPlace`,
    `virtualProjection_le_goppaEvalCode_linearizedKummer_x`,
    `virtualProjection_le_goppaEvalCode_traceKummer_x`,
    `virtualProjection_le_goppaEvalCode_linearizedKummer_y`.
  - Section 2.3 Hermitian curve example over `𝔽_4` (lines 353–367):
    `hermitianQ2_section23_partitions`.
-/

public section

namespace Papers.arxiv_2404_07201

open scoped IntermediateField
open Polynomial TauCeti TauCeti.AlgebraicGeometry

section GeneralFiberTheorem

/-- The fiber annihilator product `∏ i ∈ S, (z - algebraMap B K (α i))` attached to a finite
subset `S` of base-field values. -/
@[expose] noncomputable def linearAnnihilator {B K ι' : Type*} [Field B] [Field K]
    [Algebra B K] (z : K) (α : ι' → B) (S : Finset ι') : K :=
  ∏ i ∈ S, (z - algebraMap B K (α i))

theorem linearAnnihilator_def {B K ι' : Type*} [Field B] [Field K] [Algebra B K] (z : K)
    (α : ι' → B) (S : Finset ι') :
    linearAnnihilator z α S = ∏ i ∈ S, (z - algebraMap B K (α i)) :=
  rfl

@[simp]
theorem linearAnnihilator_empty {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    (z : K) (α : ι' → B) :
    linearAnnihilator z α (∅ : Finset ι') = 1 :=
  Finset.prod_empty

@[simp]
theorem linearAnnihilator_singleton {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    (z : K) (α : ι' → B) (i : ι') :
    linearAnnihilator z α ({i} : Finset ι') = z - algebraMap B K (α i) :=
  Finset.prod_singleton _ _

theorem linearAnnihilator_insert {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    [DecidableEq ι'] (z : K) (α : ι' → B) {i : ι'} {S : Finset ι'} (hi : i ∉ S) :
    linearAnnihilator z α (insert i S) =
      (z - algebraMap B K (α i)) * linearAnnihilator z α S :=
  Finset.prod_insert hi

private theorem ord_sub_algebraMap_of_ord_infty {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf : Place B K} {z : K} {s : ℕ} (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (a : B) :
    P_inf.ord (z - algebraMap B K a) = -(s : ℤ) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hPinf; omega
  by_cases ha : a = 0
  · subst ha; simpa using hPinf
  · have hca0 : -algebraMap B K a ≠ 0 :=
      neg_ne_zero.mpr fun h ↦ ha ((algebraMap B K).injective (h.trans (map_zero _).symm))
    have hca_ord : P_inf.ord (-algebraMap B K a) = 0 := by
      rw [Place.ord_neg, Place.ord_algebraMap]
    rw [sub_eq_add_neg, P_inf.ord_add_eq_min_of_ord_ne hz0 hca0 (by omega), hPinf, hca_ord]
    omega

private theorem sub_algebraMap_ne_zero_of_ord_infty {B K : Type*} [Field B] [Field K]
    [Algebra B K] {P_inf : Place B K} {z : K} {s : ℕ} (hs : 0 < s)
    (hPinf : P_inf.ord z = -(s : ℤ)) (a : B) :
    z - algebraMap B K a ≠ 0 := fun h0 ↦ by
  have hord := ord_sub_algebraMap_of_ord_infty hs hPinf a
  rw [h0, Place.ord_zero] at hord
  omega

private theorem sub_algebraMap_mem_integers_of_ord_nonneg {B K : Type*} [Field B] [Field K]
    [Algebra B K] {Q : Place B K} {z : K} (hz : 0 ≤ Q.ord z) (a : B) :
    z - algebraMap B K a ∈ Q.integers :=
  sub_mem (Q.mem_integers_iff_ord_nonneg.mpr hz) (Q.algebraMap_mem_integers a)

private theorem ord_sub_algebraMap_nonneg {B K : Type*} [Field B] [Field K] [Algebra B K]
    {Q : Place B K} {z : K} (hz : 0 ≤ Q.ord z) (a : B) :
    0 ≤ Q.ord (z - algebraMap B K a) :=
  Q.mem_integers_iff_ord_nonneg.mp (sub_algebraMap_mem_integers_of_ord_nonneg hz a)

/-- If `z : K` has a pole of order `s > 0` at `P_∞` and is regular at every other place `Q ≠ P_∞`,
then for any `a : B` the shifted function `z - a` has pole divisor `s • P_∞`. -/
theorem poleDivisor_sub_algebraMap_of_ord_infty {B K : Type*} [Field B] [Field K]
    [Algebra B K] (hK : IsFunctionField B K) {P_inf : Place B K} {z : K} {s : ℕ}
    (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z) (a : B) :
    poleDivisor hK (z - algebraMap B K a) = (s : ℤ) • WeilDivisor.ofPoint P_inf := by
  rw [poleDivisor_def, dite_eq_right (sub_algebraMap_ne_zero_of_ord_infty hs hPinf a)]
  refine Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hK ?_ ?_
  · rw [Units.val_mk0]; exact ord_sub_algebraMap_of_ord_infty hs hPinf a
  · intro Q hQ; rw [Units.val_mk0]; exact ord_sub_algebraMap_nonneg (hreg Q hQ) a

private theorem ord_eq_neg_of_poleDivisor_eq {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {P_inf : Place B K} {s : ℕ} {g : K} (hg0 : g ≠ 0)
    (hpole : poleDivisor hK g = (s : ℤ) • WeilDivisor.ofPoint P_inf) :
    P_inf.ord g = -(s : ℤ) := by
  have hc := WeilDivisor.ext_iff.mp hpole P_inf
  rw [coeff_poleDivisor hK hg0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
    mul_one] at hc
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let u := Units.mk0 g hg0
    have hp0 : Divisor.poles hK u = 0 := by
      have hp := (poleDivisor_units hK u).symm
      rwa [Units.val_mk0, hpole, Nat.cast_zero, zero_smul] at hp
    have hdeg : (Divisor.zeros hK u).degree = 0 := by
      rw [Divisor.degree_zeros_eq_degree_poles, hp0, map_zero]
    have hz0 : Divisor.zeros hK u = 0 :=
      (Divisor.degree_eq_zero_iff hK (Divisor.zeros_nonneg hK u)).mp hdeg
    have hzc := WeilDivisor.ext_iff.mp hz0 P_inf
    rw [Divisor.coeff_zeros, Units.val_mk0, WeilDivisor.coeff_zero] at hzc
    omega
  · omega

/-- If each nonzero factor `f i` (`i ∈ S`) has pole divisor `s • P_∞`, then `∏ i ∈ S, f i` has
pole divisor `(s * |S|) • P_∞`. -/
theorem poleDivisor_prod_of_poleDivisor_eq {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {P_inf : Place B K} {s : ℕ} {f : ι' → K} (S : Finset ι')
    (hf0 : ∀ i ∈ S, f i ≠ 0)
    (hpole : ∀ i ∈ S, poleDivisor hK (f i) = (s : ℤ) • WeilDivisor.ofPoint P_inf) :
    poleDivisor hK (∏ i ∈ S, f i) = ((s * S.card : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf := by
  have hprod0 : ∏ i ∈ S, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hf0
  rw [poleDivisor_def, dite_eq_right hprod0]
  have hP_ord : P_inf.ord (∏ i ∈ S, f i) = -((s * S.card : ℕ) : ℤ) := by
    rw [P_inf.ord_prod S hf0,
      Finset.sum_congr rfl (fun i hi ↦ ord_eq_neg_of_poleDivisor_eq hK (hf0 i hi) (hpole i hi)),
      Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  refine Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hK (by simpa using hP_ord) ?_
  intro Q hQ
  rw [Units.val_mk0, Q.ord_prod S hf0]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hc := WeilDivisor.ext_iff.mp (hpole i hi) Q
  rw [coeff_poleDivisor hK (hf0 i hi), WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero] at hc
  omega

theorem linearAnnihilator_ne_zero {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf : Place B K} {z : K} {s : ℕ} (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (α : ι' → B) (S : Finset ι') :
    linearAnnihilator z α S ≠ 0 :=
  linearAnnihilator_def z α S ▸
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_algebraMap_ne_zero_of_ord_infty hs hPinf (α i)

theorem ord_Pinf_linearAnnihilator {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf : Place B K} {z : K} {s : ℕ} (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (α : ι' → B) (S : Finset ι') :
    P_inf.ord (linearAnnihilator z α S) = -((s * S.card : ℕ) : ℤ) := by
  rw [linearAnnihilator_def, P_inf.ord_prod S
    (fun i _ ↦ sub_algebraMap_ne_zero_of_ord_infty hs hPinf (α i)),
    Finset.sum_congr rfl (fun i _ ↦ ord_sub_algebraMap_of_ord_infty hs hPinf (α i)),
    Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

theorem linearAnnihilator_mem_integers {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf : Place B K} {z : K} (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z)
    {Q : Place B K} (hQ : Q ≠ P_inf) (α : ι' → B) (S : Finset ι') :
    linearAnnihilator z α S ∈ Q.integers :=
  linearAnnihilator_def z α S ▸
    prod_mem fun i _ ↦ sub_algebraMap_mem_integers_of_ord_nonneg (hreg Q hQ) (α i)

theorem ord_linearAnnihilator_nonneg {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf : Place B K} {z : K} (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z)
    {Q : Place B K} (hQ : Q ≠ P_inf) (α : ι' → B) (S : Finset ι') :
    0 ≤ Q.ord (linearAnnihilator z α S) :=
  Q.mem_integers_iff_ord_nonneg.mp (linearAnnihilator_mem_integers hreg hQ α S)

theorem poleDivisor_linearAnnihilator {B K ι' : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {P_inf : Place B K} {z : K} {s : ℕ}
    (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z) (α : ι' → B) (S : Finset ι') :
    poleDivisor hK (linearAnnihilator z α S) =
      ((s * S.card : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf :=
  poleDivisor_prod_of_poleDivisor_eq hK S
    (fun i _ ↦ sub_algebraMap_ne_zero_of_ord_infty hs hPinf (α i))
    (fun i _ ↦ poleDivisor_sub_algebraMap_of_ord_infty hK hs hPinf hreg (α i))

/-- If `z` has no pole at `Q` and `z - α i` has positive order at `Q` for some `i ∈ S`, then
`linearAnnihilator z α S` vanishes at `Q`. -/
theorem evalAtRational_linearAnnihilator_eq_zero_of_ord_pos {B K ι' : Type*} [Field B] [Field K]
    [Algebra B K] {P_inf : Place B K} {z : K} {s : ℕ} (hs : 0 < s)
    (hPinf : P_inf.ord z = -(s : ℤ)) (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z)
    {Q : Place B K} (hQdeg : Q.degree = 1) (hQ : Q ≠ P_inf) (α : ι' → B) (S : Finset ι')
    (hmem : linearAnnihilator z α S ∈ Q.integers)
    (hzero : ∃ i ∈ S, 0 < Q.ord (z - algebraMap B K (α i))) :
    Q.evalAtRational hQdeg ⟨linearAnnihilator z α S, hmem⟩ = 0 := by
  obtain ⟨i, hiS, hiord⟩ := hzero
  rw [Place.evalAtRational_eq_zero_iff,
    Q.mem_maximalIdeal_iff_ord_pos (linearAnnihilator_ne_zero hs hPinf α S)]
  change 0 < Q.ord (linearAnnihilator z α S)
  rw [linearAnnihilator_def, Q.ord_prod S
    (fun k _ ↦ sub_algebraMap_ne_zero_of_ord_infty hs hPinf (α k))]
  have hi_le : Q.ord (z - algebraMap B K (α i)) ≤
      ∑ k ∈ S, Q.ord (z - algebraMap B K (α k)) :=
    Finset.single_le_sum (fun k _ ↦ ord_sub_algebraMap_nonneg (hreg Q hQ) (α k)) hiS
  omega

/-- Fiber characterization of annihilation: when `z ∈ Q.integers`, `linearAnnihilator z α S`
evaluates to `0` at `Q` iff `z(Q) = α i` for some `i ∈ S`. -/
theorem evalAtRational_linearAnnihilator_eq_zero_iff {B K ι' : Type*} [Field B] [Field K]
    [Algebra B K] {Q : Place B K} (hQdeg : Q.degree = 1) {z : K} (hz : z ∈ Q.integers)
    (α : ι' → B) (S : Finset ι') (hmem : linearAnnihilator z α S ∈ Q.integers) :
    Q.evalAtRational hQdeg ⟨linearAnnihilator z α S, hmem⟩ = 0 ↔
      ∃ i ∈ S, Q.evalAtRational hQdeg ⟨z, hz⟩ = α i := by
  have hcoe : (⟨linearAnnihilator z α S, hmem⟩ : Q.integers) =
      ∏ i ∈ S, (⟨z, hz⟩ - algebraMap B Q.integers (α i)) := by
    apply Subtype.ext
    have hprod : ∀ (T : Finset ι') (g : ι' → Q.integers),
        ((∏ i ∈ T, g i : Q.integers) : K) = ∏ i ∈ T, (g i : K) := by
      classical
      intro T g
      induction T using Finset.induction with
      | empty => simp
      | insert a T ha ih => simp [Finset.prod_insert ha, ih]
    rw [hprod]
    dsimp only
    rw [linearAnnihilator_def]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Q.coe_algebraMap_constants]
  rw [hcoe, map_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, hiS, hi⟩ ↦ ⟨i, hiS, ?_⟩, fun ⟨i, hiS, hi⟩ ↦ ⟨i, hiS, ?_⟩⟩
  · rwa [map_sub, Place.evalAtRational_algebraMap, sub_eq_zero] at hi
  · rw [map_sub, Place.evalAtRational_algebraMap, hi, sub_self]

section FiberSubcodes

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- General one-point fiber inclusion: if every `p t` has pole divisor `d • P_∞`, then
`VP_t(β P_∞, D) ≤ C(D, (β + d * (l - m)) P_∞)`. -/
theorem virtualProjection_le_goppaEvalCode_of_poleDivisor_eq
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) (d : ℕ)
    (hpole : poleDivisor hK (p t) = (d : ℤ) • WeilDivisor.ofPoint P_inf) :
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ p t hpP ≤
      Divisor.goppaEvalCode
        (G := (β + ((d * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by
          simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) := by
  refine virtualProjection_le_goppaEvalCode_of_forall_mem hexK hcc hK hP _ _ hm ζ p t hpP
    fun f ↦ ?_
  have hf := virtualProjFun_mem_riemannRochSpace hexK hcc hK hm ζ p t f
  have hdiv : virtualProjDivisor hK (β • WeilDivisor.ofPoint P_inf) l m (p t) =
      (β + ((d * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf := by
    rw [virtualProjDivisor_def, hpole, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  rwa [hdiv] at hf

/-- Fiber inclusion directly from factor pole divisors `poleDivisor (z - α_i) = s • P_∞`. -/
theorem virtualProjection_le_goppaEvalCode_of_poleDivisor_sub_eq
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι ι' : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (z : K) (s : ℕ)
    (α : ι' → B) (A' : Fin m → Finset ι') (t : Fin m)
    (hf0 : ∀ i ∈ A' t, z - algebraMap B K (α i) ≠ 0)
    (hpole : ∀ i ∈ A' t, poleDivisor hK (z - algebraMap B K (α i)) =
      (s : ℤ) • WeilDivisor.ofPoint P_inf)
    (hpP : ∀ j, linearAnnihilator z α (A' t) ∈ (P j).integers) :
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ (fun i ↦ linearAnnihilator z α (A' i)) t hpP ≤
      Divisor.goppaEvalCode
        (G := (β + ((s * (A' t).card * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) :=
  virtualProjection_le_goppaEvalCode_of_poleDivisor_eq hexK hcc hK hP P_inf hPne β hm ζ
    (fun i ↦ linearAnnihilator z α (A' i)) t hpP (s * (A' t).card)
    (poleDivisor_prod_of_poleDivisor_eq hK (A' t) hf0 hpole)

/-- Theorem `\label{T:alt}` (`FDONTC.tex` lines 319–328): for `G = β P_∞` and
`p_t = ∏ i ∈ A' t, (z - α i)` where `v_{P_∞}(z) = -s < 0` and `z` is regular away from `P_∞`,
the `t`-virtual projection of `C_l(β P_∞, D)` is a subcode of
`C(D, (β + s * |A' t| * (l - m)) P_∞)`. -/
theorem virtualProjection_le_goppaEvalCode_of_fiberDivisor
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι ι' : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F)
    (z : K) {s : ℕ} (hs : 0 < s) (hPinf : P_inf.ord z = -(s : ℤ))
    (hreg : ∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord z)
    (α : ι' → B) (A' : Fin m → Finset ι') (t : Fin m) :
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ (fun i ↦ linearAnnihilator z α (A' i)) t
        (fun j ↦ linearAnnihilator_mem_integers hreg (hPne j) α (A' t)) ≤
      Divisor.goppaEvalCode
        (G := (β + ((s * (A' t).card * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) :=
  virtualProjection_le_goppaEvalCode_of_poleDivisor_eq hexK hcc hK hP P_inf hPne β hm ζ
    (fun i ↦ linearAnnihilator z α (A' i)) t
    (fun j ↦ linearAnnihilator_mem_integers hreg (hPne j) α (A' t))
    (s * (A' t).card) (poleDivisor_linearAnnihilator hK hs hPinf hreg α (A' t))

end FiberSubcodes

end GeneralFiberTheorem

section LinearizedKummer

/-- Linearized-Kummer coordinates `(x, y)` for a curve `L(y) = x^u` over `B`, where
`L(y) = ∑ i : Fin (r + 1), a i • y ^ (q ^ i)` has `1 < q`, `0 < u`, and `a 0, a r ≠ 0`. -/
structure IsLinearizedKummerCoordinates (B : Type*) {K : Type*} [Field B] [Field K]
    [Algebra B K] (q r u : ℕ) (a : Fin (r + 1) → B) (x y : K) : Prop where
  transcendental_y : Transcendental B y
  adjoin_eq_top : B⟮x, y⟯ = ⊤
  equation : ∑ i : Fin (r + 1), a i • y ^ (q ^ i.1) = x ^ u
  a_zero_ne_zero : a 0 ≠ 0
  a_top_ne_zero : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0
  one_lt_q : 1 < q
  u_pos : 0 < u

/-- Hermitian coordinates `y^q + y = x^(q + 1)` (`1 < q`) form a linearized-Kummer system with
`r = 1`, `u = q + 1`, and `a = ![1, 1]`. -/
theorem IsHermitianCoordinates.toLinearizedKummer {B K : Type*} [Field B] [Field K]
    [Algebra B K] {q : ℕ} (hq : 1 < q) {x y : K} (h : IsHermitianCoordinates B q x y) :
    IsLinearizedKummerCoordinates B q 1 (q + 1) ![1, 1] x y where
  transcendental_y := h.transcendental_y
  adjoin_eq_top := h.adjoin_eq_top
  equation := by rw [Fin.sum_univ_two]; simpa [add_comm] using h.equation
  a_zero_ne_zero := one_ne_zero
  a_top_ne_zero := one_ne_zero
  one_lt_q := hq
  u_pos := Nat.succ_pos q

private noncomputable def linPoly {B : Type*} [Field B] (q r : ℕ) (a : Fin (r + 1) → B) : B[X] :=
  ∑ i : Fin (r + 1), C (a i) * X ^ (q ^ i.1)

private theorem natDegree_linPoly {B : Type*} [Field B] {q r : ℕ} (hq : 1 < q)
    {a : Fin (r + 1) → B} (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0) :
    (linPoly q r a).natDegree = q ^ r := by
  classical
  rw [linPoly, Fin.sum_univ_castSucc]
  have hlt : (∑ i : Fin r, C (a i.castSucc) * X ^ (q ^ i.1)).degree <
      (C (a ⟨r, Nat.lt_succ_self r⟩) * X ^ (q ^ r)).degree := by
    rw [C_mul_X_pow_eq_monomial, degree_monomial _ har]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.pow_lt_pow_right hq i.isLt)
  rw [Fin.val_last]
  exact (natDegree_add_eq_right_of_degree_lt hlt).trans (by
    rw [C_mul_X_pow_eq_monomial, natDegree_monomial, ite_eq_right har])

private theorem linPoly_ne_zero {B : Type*} [Field B] {q r : ℕ} (hq : 1 < q)
    {a : Fin (r + 1) → B} (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0) :
    linPoly q r a ≠ 0 := fun h0 ↦ by
  have hnd := natDegree_linPoly hq har
  rw [h0, natDegree_zero] at hnd
  have hpow : 0 < q ^ r := pow_pos (by omega) r
  omega

private theorem linPoly_rat_ord_infty {B : Type*} [Field B] {q r : ℕ} (hq : 1 < q)
    {a : Fin (r + 1) → B} (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0) :
    (Place.infty B).ord (algebraMap B[X] (RatFunc B) (linPoly q r a)) = -((q ^ r : ℕ) : ℤ) := by
  rw [Place.ord_infty, RatFunc.intDegree_polynomial, natDegree_linPoly hq har]

namespace IsLinearizedKummerCoordinates

variable {B K : Type*} [Field B] [Field K] [Algebra B K]
  {q r u : ℕ} {a : Fin (r + 1) → B} {x y : K}

private theorem x_pow_eq_algebraMap_linPoly (h : IsLinearizedKummerCoordinates B q r u a x y) :
    let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
    x ^ u = algebraMap (RatFunc B) K (algebraMap B[X] (RatFunc B) (linPoly q r a)) := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  rw [← h.equation]
  simp only [linPoly, map_sum, map_mul, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    RatFunc.algebraMap_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← IsScalarTower.algebraMap_apply B (RatFunc B) K,
    algebraMap_ratFuncAlgebraOfTranscendental_X, Algebra.smul_def]

theorem adjoin_ratFunc_x_eq_top (h : IsLinearizedKummerCoordinates B q r u a x y) :
    let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
    (RatFunc B)⟮x⟯ = ⊤ :=
  adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_y h.adjoin_eq_top

theorem finiteDimensional_ratFunc (h : IsLinearizedKummerCoordinates B q r u a x y) :
    let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
    FiniteDimensional (RatFunc B) K := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
  have hint : IsIntegral (RatFunc B) x := by
    refine ⟨X ^ u - C (algebraMap B[X] (RatFunc B) (linPoly q r a)),
      monic_X_pow_sub_C _ h.u_pos.ne', ?_⟩
    simp [h.x_pow_eq_algebraMap_linPoly]
  have hfin := IntermediateField.adjoin.finiteDimensional hint
  rw [h.adjoin_ratFunc_x_eq_top] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem isFunctionField (h : IsLinearizedKummerCoordinates B q r u a x y) :
    IsFunctionField B K := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := h.finiteDimensional_ratFunc
  exact (IsFunctionField.ratFunc B).finite_extension

theorem transcendental_x (h : IsLinearizedKummerCoordinates B q r u a x y) :
    Transcendental B x := by
  intro hx
  apply h.transcendental_y
  have hnd : (linPoly q r a).natDegree ≠ 0 := by
    rw [natDegree_linPoly h.one_lt_q h.a_top_ne_zero]
    exact (pow_pos (Nat.zero_lt_of_lt h.one_lt_q) r).ne'
  have hlc : (linPoly q r a).leadingCoeff ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (linPoly_ne_zero h.one_lt_q h.a_top_ne_zero))
  have haev : Polynomial.aeval y (linPoly q r a) = x ^ u := by
    simp only [linPoly, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def, ← h.equation]
  exact IsAlgebraic.of_aeval (linPoly q r a) hnd hlc (haev ▸ hx.pow u)

theorem ord_y_neg_of_ord_x_neg (h : IsLinearizedKummerCoordinates B q r u a x y)
    {P : Place B K} (hx : P.ord x < 0) : P.ord y < 0 := by
  by_contra hy
  push Not at hy
  have hy_int := P.mem_integers_iff_ord_nonneg.mpr hy
  have hsum_int : x ^ u ∈ P.integers := by
    rw [← h.equation]
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem_integers _) (pow_mem hy_int _)
  have hord_xu := P.mem_integers_iff_ord_nonneg.mp hsum_int
  rw [P.ord_pow] at hord_xu
  have hu_pos : (0 : ℤ) < u := by exact_mod_cast h.u_pos
  nlinarith

theorem ord_infty_of_ord_y_neg (h : IsLinearizedKummerCoordinates B q r u a x y)
    (hcop : Nat.Coprime u q) {P_inf : Place B K} (hPy : P_inf.ord y < 0) :
    P_inf.degree = 1 ∧ P_inf.ord y = -(u : ℤ) ∧ P_inf.ord x = -((q ^ r : ℕ) : ℤ) ∧
      (∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y) ∧
      IsIntegrallyClosedIn B K := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := h.finiteDimensional_ratFunc
  have hy_alg : y = algebraMap (RatFunc B) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_y).symm
  have hres : P_inf.restrict B (RatFunc B) = Place.infty B := by
    rw [← Place.X_notMem_integers_iff_eq_infty, Place.mem_integers_restrict_iff, ← hy_alg,
      Place.mem_integers_iff_ord_nonneg]
    omega
  have hord_u := linPoly_rat_ord_infty h.one_lt_q h.a_top_ne_zero (B := B)
  have hgcd : Int.gcd u
      ((Place.infty B).ord (algebraMap B[X] (RatFunc B) (linPoly q r a))) = 1 := by
    rw [hord_u, Int.gcd_neg, Int.gcd_natCast_natCast]; exact hcop.pow_right r
  have hfr : Module.finrank (RatFunc B) K = u :=
    (Place.infty B).valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one h.adjoin_ratFunc_x_eq_top
      h.x_pow_eq_algebraMap_linPoly (by rwa [Place.ord_valuation])
  have htot : Place.IsTotallyRamified (RatFunc B) P_inf :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one B (RatFunc B) hfr
      h.x_pow_eq_algebraMap_linPoly h.u_pos.ne' (by rwa [hres])
  have hdeg : P_inf.degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree B (RatFunc B) P_inf
    rwa [Place.relativeDegree_eq_one_of_isTotallyRamified B (RatFunc B) htot, mul_one, hres,
      Place.degree_infty] at hmul
  have hordx : P_inf.ord x = -((q ^ r : ℕ) : ℤ) := by
    rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one B (RatFunc B) hfr
      h.x_pow_eq_algebraMap_linPoly h.u_pos.ne' (by rwa [hres]), hres, hord_u]
  have hordy : P_inf.ord y = -(u : ℤ) := by
    rw [hy_alg, Place.ord_algebraMap_restrict B (RatFunc B) P_inf, hres,
      (Place.isTotallyRamified_iff (RatFunc B)).mp htot, hfr, Place.ord_infty,
      RatFunc.intDegree_X]
    ring
  refine ⟨hdeg, hordy, hordx, fun Q hQ ↦ ?_,
    Place.isIntegrallyClosedIn_of_degree_eq_one P_inf hdeg⟩
  have hQres : Q.restrict B (RatFunc B) ≠ Place.infty B := fun heq ↦
    hQ (Place.eq_of_isTotallyRamified B (RatFunc B) htot (heq.trans hres.symm))
  have hy_int : y ∈ Q.integers := by
    rw [hy_alg, ← Place.mem_integers_restrict_iff B (RatFunc B) Q]
    by_contra hnot
    exact hQres (Place.X_notMem_integers_iff_eq_infty.mp hnot)
  have hxu : x ^ u ∈ Q.integers := by
    rw [← h.equation]
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (Q.algebraMap_mem_integers _) (pow_mem hy_int _)
  have hord_xu := Q.mem_integers_iff_ord_nonneg.mp hxu
  rw [Q.ord_pow] at hord_xu
  have hu_pos : (0 : ℤ) < u := by exact_mod_cast h.u_pos
  exact ⟨by nlinarith, Q.mem_integers_iff_ord_nonneg.mp hy_int⟩

/-- Existence and uniqueness data for the rational place at infinity `P_∞` of a linearized-Kummer
function field `L(y) = x^u` when `Nat.Coprime u q`. -/
theorem exists_inftyPlace (h : IsLinearizedKummerCoordinates B q r u a x y)
    (hcop : Nat.Coprime u q) :
    ∃ P_inf : Place B K, P_inf.degree = 1 ∧ P_inf.ord y = -(u : ℤ) ∧
      P_inf.ord x = -((q ^ r : ℕ) : ℤ) ∧
      (∀ Q : Place B K, Q ≠ P_inf → 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y) ∧
      IsIntegrallyClosedIn B K := by
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  have _ := h.finiteDimensional_ratFunc
  obtain ⟨P_inf, hres⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc B) h.isFunctionField (Place.infty B)
  change P_inf.restrict B (RatFunc B) = Place.infty B at hres
  have hy_alg : y = algebraMap (RatFunc B) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_y).symm
  have hPy_neg : P_inf.ord y < 0 := by
    rw [hy_alg, Place.ord_algebraMap_restrict B (RatFunc B) P_inf, hres, Place.ord_infty,
      RatFunc.intDegree_X]
    have hram := Place.ramificationIdx_pos (RatFunc B) P_inf
    omega
  exact ⟨P_inf, h.ord_infty_of_ord_y_neg hcop hPy_neg⟩

theorem isIntegrallyClosedIn (h : IsLinearizedKummerCoordinates B q r u a x y)
    (hcop : Nat.Coprime u q) : IsIntegrallyClosedIn B K :=
  let ⟨_, _, _, _, _, hex⟩ := h.exists_inftyPlace hcop
  hex

/-- Trace-degree linearized-Kummer form `∑_{i=0}^{r-1} a_i y^{q^i} = x^u` (`0 < r`, `a_{r-1} ≠ 0`)
viewed as `IsLinearizedKummerCoordinates B q (r - 1) u`. -/
theorem ofTrace {q r u : ℕ} (hr : 0 < r) (hq : 1 < q) (hu : 0 < u) {a : Fin r → B}
    (ha0 : a ⟨0, hr⟩ ≠ 0) (hatop : a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0)
    {x y : K} (htr : Transcendental B y) (hgen : B⟮x, y⟯ = ⊤)
    (heq : ∑ i : Fin r, a i • y ^ (q ^ i.1) = x ^ u) :
    IsLinearizedKummerCoordinates B q (r - 1) u (fun i ↦ a ⟨i.1, by omega⟩) x y where
  transcendental_y := htr
  adjoin_eq_top := hgen
  equation := heq ▸ Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  a_zero_ne_zero := ha0
  a_top_ne_zero := hatop
  one_lt_q := hq
  u_pos := hu

end IsLinearizedKummerCoordinates

/-- Explicit existence of a linearized-Kummer function field `L(y) = x^u` over an arbitrary
base field `B`, constructed via `AdjoinRoot (X^u - C (L(y)))` over `RatFunc B`. -/
theorem exists_isLinearizedKummerCoordinates.{v} (B : Type v) [Field B]
    {q r u : ℕ} (hq : 1 < q) (hu : 0 < u) (hcop : Nat.Coprime u q)
    {a : Fin (r + 1) → B} (ha0 : a 0 ≠ 0) (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra B K),
      ∃ x y : K, IsLinearizedKummerCoordinates B q r u a x y := by
  let L_rat : RatFunc B := algebraMap B[X] (RatFunc B) (linPoly q r a)
  let f : (RatFunc B)[X] := X ^ u - C L_rat
  have hgcd : Int.gcd u ((Place.infty B).valuation.ord L_rat) = 1 := by
    rw [Place.ord_valuation, linPoly_rat_ord_infty hq har, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact hcop.pow_right r
  have hirr : Irreducible f :=
    (Place.infty B).valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one hu.ne' hgcd
  have : Fact (Irreducible f) := ⟨hirr⟩
  let K : Type v := AdjoinRoot f
  let x : K := AdjoinRoot.root f
  let y : K := algebraMap (RatFunc B) K RatFunc.X
  refine ⟨K, inferInstance, inferInstance, x, y,
    { transcendental_y := (transcendental_algebraMap_iff (algebraMap (RatFunc B) K).injective).mpr
        RatFunc.transcendental_X
      adjoin_eq_top := eq_top_iff.mpr fun z _ ↦ ?_
      equation := ?_
      a_zero_ne_zero := ha0
      a_top_ne_zero := har
      one_lt_q := hq
      u_pos := hu }⟩
  · have hx_mem : x ∈ B⟮x, y⟯ := IntermediateField.subset_adjoin B _ (Set.mem_insert _ _)
    have hy_mem : y ∈ B⟮x, y⟯ :=
      IntermediateField.subset_adjoin B _ (Set.mem_insert_of_mem _ rfl)
    have hrat_mem : ∀ r' : RatFunc B, algebraMap (RatFunc B) K r' ∈ B⟮x, y⟯ := fun r' ↦ by
      have hle : (B⟮(RatFunc.X : RatFunc B)⟯).map (IsScalarTower.toAlgHom B (RatFunc B) K) ≤
          B⟮x, y⟯ := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨w, rfl, rfl⟩; exact hy_mem
      exact hle ⟨r', by rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top, rfl⟩
    have hz_alg : z ∈ Algebra.adjoin (RatFunc B) ({x} : Set K) := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; exact Algebra.mem_top
    exact Algebra.adjoin_induction (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hx_mem)
      hrat_mem (fun _ _ _ _ ih1 ih2 ↦ add_mem ih1 ih2)
      (fun _ _ _ _ ih1 ih2 ↦ mul_mem ih1 ih2) hz_alg
  · have hroot : x ^ u = algebraMap (RatFunc B) K L_rat := by
      have h0 := AdjoinRoot.eval₂_root f
      rwa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
        ← AdjoinRoot.algebraMap_eq f] at h0
    rw [hroot]
    simp only [L_rat, linPoly, map_sum, map_mul, map_pow, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← IsScalarTower.algebraMap_apply B (RatFunc B) K, Algebra.smul_def]

/-- Any divisor `u` of `∑ j ∈ Finset.range l', q ^ j` with `0 < l'` is coprime to `q`. -/
theorem coprime_of_dvd_geomSum {u q l' : ℕ} (hl' : 0 < l')
    (hdvd : u ∣ ∑ j ∈ Finset.range l', q ^ j) : Nat.Coprime u q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl'.ne'
  rw [Finset.sum_range_succ', pow_zero] at hdvd
  obtain ⟨M, hM⟩ : q ∣ ∑ j ∈ Finset.range k, q ^ (j + 1) :=
    Finset.dvd_sum fun j _ ↦ by rw [pow_succ']; exact dvd_mul_right _ _
  have hsum_cop : Nat.Coprime ((∑ j ∈ Finset.range k, q ^ (j + 1)) + 1) q := by
    rw [hM, add_comm]; simp
  exact hsum_cop.coprime_dvd_left hdvd

section LinearizedKummerSubcodes

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- Repaired Corollary, part (1) (`FDONTC.tex` lines 335–340): on a linearized-Kummer curve
`∑_{i=0}^r a_i y^{q^i} = x^u` (`a_r ≠ 0`, `Nat.Coprime u q`), using `x`-fibers gives
`VP_t(β P_∞, D) ≤ C(D, (β + q^r |A'_t| (l - m)) P_∞)`. -/
theorem virtualProjection_le_goppaEvalCode_linearizedKummer_x
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι ι' : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F)
    {q r u : ℕ} {a : Fin (r + 1) → B} {x y : K}
    (hLK : IsLinearizedKummerCoordinates B q r u a x y) (hcop : Nat.Coprime u q)
    (hPinf : P_inf.ord y < 0) (α : ι' → B) (A' : Fin m → Finset ι') (t : Fin m) :
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ (fun i ↦ linearAnnihilator x α (A' i)) t
        (fun j ↦ linearAnnihilator_mem_integers
          (fun Q hQ ↦ (hLK.ord_infty_of_ord_y_neg hcop hPinf).2.2.2.1 Q hQ |>.1)
          (hPne j) α (A' t)) ≤
      Divisor.goppaEvalCode
        (G := (β + ((q ^ r * (A' t).card * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) :=
  have hdata := hLK.ord_infty_of_ord_y_neg hcop hPinf
  virtualProjection_le_goppaEvalCode_of_fiberDivisor hexK hcc hK hP P_inf hPne β hm ζ x
    (pow_pos (Nat.zero_lt_of_lt hLK.one_lt_q) r) hdata.2.2.1
    (fun Q hQ ↦ (hdata.2.2.2.1 Q hQ).1) α A' t

/-- Trace-degree variant (`FDONTC.tex` line 339): for `∑_{i=0}^{r-1} a_i y^{q^i} = x^u` with
`0 < r` and `a_{r-1} ≠ 0`, `x`-fibers give the degree-`q^(r - 1)` bound
`VP_t(β P_∞, D) ≤ C(D, (β + q^(r - 1) |A'_t| (l - m)) P_∞)`. -/
theorem virtualProjection_le_goppaEvalCode_traceKummer_x
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι ι' : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F)
    {q r u : ℕ} (hr : 0 < r) (hq : 1 < q) (hu : 0 < u) (hcop : Nat.Coprime u q)
    {a : Fin r → B} (ha0 : a ⟨0, hr⟩ ≠ 0) (hatop : a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0)
    {x y : K} (htr : Transcendental B y) (hgen : B⟮x, y⟯ = ⊤)
    (heq : ∑ i : Fin r, a i • y ^ (q ^ i.1) = x ^ u)
    (hPinf : P_inf.ord y < 0) (α : ι' → B) (A' : Fin m → Finset ι') (t : Fin m) :
    let hLK := IsLinearizedKummerCoordinates.ofTrace hr hq hu ha0 hatop htr hgen heq
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ (fun i ↦ linearAnnihilator x α (A' i)) t
        (fun j ↦ linearAnnihilator_mem_integers
          (fun Q hQ ↦ (hLK.ord_infty_of_ord_y_neg hcop hPinf).2.2.2.1 Q hQ |>.1)
          (hPne j) α (A' t)) ≤
      Divisor.goppaEvalCode
        (G := (β + ((q ^ (r - 1) * (A' t).card * (l - m) : ℕ) : ℤ)) •
          WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) :=
  virtualProjection_le_goppaEvalCode_linearizedKummer_x hexK hcc hK hP P_inf hPne β hm ζ
    (IsLinearizedKummerCoordinates.ofTrace hr hq hu ha0 hatop htr hgen heq) hcop hPinf α A' t

/-- Repaired Corollary, part (2) (`FDONTC.tex` lines 341–346): on a linearized-Kummer curve
`∑_{i=0}^r a_i y^{q^i} = x^u` (`a_r ≠ 0`, `Nat.Coprime u q`), using `y`-fibers gives
`VP_t(β P_∞, D) ≤ C(D, (β + u |A'_t| (l - m)) P_∞)`. -/
theorem virtualProjection_le_goppaEvalCode_linearizedKummer_y
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {ι ι' : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (P_inf : Place B K) (hPne : ∀ j, P j ≠ P_inf) (β : ℤ)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F)
    {q r u : ℕ} {a : Fin (r + 1) → B} {x y : K}
    (hLK : IsLinearizedKummerCoordinates B q r u a x y) (hcop : Nat.Coprime u q)
    (hPinf : P_inf.ord y < 0) (α : ι' → B) (A' : Fin m → Finset ι') (t : Fin m) :
    virtualProjection hexK hcc hK hP (G := β • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)])
        hm ζ (fun i ↦ linearAnnihilator y α (A' i)) t
        (fun j ↦ linearAnnihilator_mem_integers
          (fun Q hQ ↦ (hLK.ord_infty_of_ord_y_neg hcop hPinf).2.2.2.1 Q hQ |>.2)
          (hPne j) α (A' t)) ≤
      Divisor.goppaEvalCode
        (G := (β + ((u * (A' t).card * (l - m) : ℕ) : ℤ)) • WeilDivisor.ofPoint P_inf) hP
        (fun j ↦ by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j)]) :=
  have hdata := hLK.ord_infty_of_ord_y_neg hcop hPinf
  virtualProjection_le_goppaEvalCode_of_fiberDivisor hexK hcc hK hP P_inf hPne β hm ζ y
    hLK.u_pos hdata.2.1 (fun Q hQ ↦ (hdata.2.2.2.1 Q hQ).2) α A' t

end LinearizedKummerSubcodes

end LinearizedKummer

section HermitianSection23Example

private theorem f4_exists_prim :
    ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 + α + 1 = 0 ∧ α ^ 2 = α + 1 ∧
      α ^ 3 = 1 ∧ (α + 1) ^ 2 + (α + 1) + 1 = 0 ∧ (α + 1) ^ 3 = 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 2 (by decide))
  obtain ⟨α, hαmem⟩ : (Finset.univ \ ({0, 1} : Finset (GaloisField 2 2))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, hcard] at hle
    have h2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hαmem
  have hα0 : α ≠ 0 := fun h ↦ hαmem.2 (Or.inl h)
  have hα1 : α ≠ 1 := fun h ↦ hαmem.2 (Or.inr h)
  have hpow4 : α ^ 4 = α := by have h := FiniteField.pow_card α; rwa [hcard] at h
  have hpow3 : α ^ 3 = 1 := by
    have hmul : α * (α ^ 3 - 1) = 0 := by linear_combination hpow4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα0)
  have hquad : α ^ 2 + α + 1 = 0 := by
    have hfac : (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
    rw [hpow3, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hα1)
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero _ 2
  have hsq : α ^ 2 = α + 1 := by linear_combination hquad + (-α - 1) * h2
  have hquad2 : (α + 1) ^ 2 + (α + 1) + 1 = 0 := by linear_combination hquad + (α + 1) * h2
  have hpow3_2 : (α + 1) ^ 3 = 1 := by linear_combination hpow3 + hquad + (α ^ 2 + α) * h2
  exact ⟨α, hα0, hα1, hquad, hsq, hpow3, hquad2, hpow3_2⟩

private theorem f4_coords_inj {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hα20 : α + 1 ≠ 0) :
    Function.Injective (fun j : Fin 8 ↦
      (![0, 0, 1, 1, α, α, α + 1, α + 1] j, ![0, 1, α, α + 1, α, α + 1, α, α + 1] j)) := by
  have hα21 : α + 1 ≠ 1 := fun h ↦ hα0 (by linear_combination h)
  have hα2α : α + 1 ≠ α := fun h ↦ one_ne_zero (by linear_combination h)
  intro i j h
  rcases Prod.ext_iff.mp h with ⟨hx, hy⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx hy <;>
    first
    | rfl | exact absurd hx one_ne_zero | exact absurd hx zero_ne_one
    | exact absurd hy one_ne_zero | exact absurd hy zero_ne_one
    | exact absurd hx hα0 | exact absurd hx.symm hα0
    | exact absurd hx hα1 | exact absurd hx.symm hα1
    | exact absurd hx hα20 | exact absurd hx.symm hα20
    | exact absurd hx hα21 | exact absurd hx.symm hα21
    | exact absurd hx hα2α | exact absurd hx.symm hα2α
    | exact absurd hy hα2α | exact absurd hy.symm hα2α

private theorem zeros_eq_sum_of_deg_eq {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) (S : Finset ι) {P : ι → Place B K}
    (hPinj : Set.InjOn P S) (hPdeg : ∀ i ∈ S, (P i).degree = 1) {u : Kˣ}
    (hdeg : (Divisor.zeros hK u).degree = S.card)
    (hord : ∀ i ∈ S, 1 ≤ (P i).ord (u : K)) :
    Divisor.zeros hK u = ∑ i ∈ S, WeilDivisor.ofPoint (P i) := by
  classical
  have hcsum : ∀ Q : Place B K, (∑ i ∈ S, WeilDivisor.ofPoint (P i)).coeff Q =
      ∑ i ∈ S, (WeilDivisor.ofPoint (P i)).coeff Q := fun Q ↦ Finsupp.finsetSum_apply _ _ Q
  have hle : ∑ i ∈ S, WeilDivisor.ofPoint (P i) ≤ Divisor.zeros hK u := fun Q ↦ by
    change (∑ i ∈ S, WeilDivisor.ofPoint (P i)).coeff Q ≤ (Divisor.zeros hK u).coeff Q
    rw [hcsum Q]
    by_cases hQ : ∃ i ∈ S, P i = Q
    · obtain ⟨i, hiS, rfl⟩ := hQ
      rw [Finset.sum_eq_single i (fun j hj hji ↦ WeilDivisor.coeff_ofPoint_of_ne
          fun h ↦ hji (hPinj hiS hj h).symm) (fun h ↦ absurd hiS h),
        WeilDivisor.coeff_ofPoint_self, Divisor.coeff_zeros]
      have := hord i hiS; omega
    · push Not at hQ
      rw [Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i hi).symm,
        Divisor.coeff_zeros]
      exact le_max_right _ _
  refine (Divisor.eq_of_le_of_degree_eq hK hle ?_).symm
  rw [map_sum, Finset.sum_congr rfl (fun i hi ↦ by rw [Divisor.degree_ofPoint, hPdeg i hi,
    Nat.cast_one]), Finset.sum_const, nsmul_eq_mul, mul_one, hdeg]

private theorem hermitianQ2_fiber_x0_pt {K : Type} [Field K] [Algebra (GaloisField 2 2) K]
    {x y : K} (hHerm : IsHermitianCoordinates (GaloisField 2 2) 2 x y)
    (hchar : (2 : GaloisField 2 2) = 0) {u_rat : RatFunc (GaloisField 2 2)}
    (hu_eq : let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
      x ^ 3 = algebraMap (RatFunc (GaloisField 2 2)) K u_rat)
    (hu_poly : u_rat = RatFunc.X ^ 2 + RatFunc.X)
    (hfr : let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
      Module.finrank (RatFunc (GaloisField 2 2)) K = 3)
    (b : GaloisField 2 2) (hb : b ^ 2 + b = 0) :
    ∃ P0b : Place (GaloisField 2 2) K,
      P0b.degree = 1 ∧ P0b.ord x = 1 ∧ P0b.ord (y - algebraMap (GaloisField 2 2) K b) = 3 := by
  let F4 := GaloisField 2 2
  let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ : FiniteDimensional (RatFunc F4) K :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; decide)
  have hy_alg : y = algebraMap (RatFunc F4) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
  let Qb : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X_sub_C b)
  have hu_fac : u_rat = (RatFunc.X - RatFunc.C b) * (RatFunc.X - RatFunc.C (b + 1)) := by
    have h2 : (2 : RatFunc F4) = 0 := by
      simpa [map_ofNat] using congrArg (algebraMap F4 (RatFunc F4)) hchar
    have hb' : algebraMap F4 (RatFunc F4) (b ^ 2 + b) = 0 := by rw [hb, map_zero]
    rw [map_add, map_pow] at hb'
    rw [hu_poly, ← RatFunc.algebraMap_eq_C, map_add, map_one]
    linear_combination (RatFunc.X + RatFunc.X * algebraMap F4 (RatFunc F4) b) * h2 - hb'
  have hna : ¬ Associated (X - C b) (X - C (b + 1)) := fun h ↦ by
    have heq :=
      congrArg (eval b) (eq_of_monic_of_associated (monic_X_sub_C _) (monic_X_sub_C _) h)
    simp at heq
  have hQb_ord : Qb.ord u_rat = 1 := by
    rw [hu_fac, Qb.ord_mul (RatFunc.X_sub_C_ne_zero b) (RatFunc.X_sub_C_ne_zero (b + 1)),
      Place.ord_adicOfIrreducible_X_sub_C_self,
      Place.ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X_sub_C b) hna, add_zero]
  obtain ⟨P0b, hres⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc F4) hHerm.isFunctionField Qb
  change P0b.restrict F4 (RatFunc F4) = Qb at hres
  have hgcd : Int.gcd (3 : ℕ) (Qb.ord u_rat) = 1 := by rw [hQb_ord]; simp
  have htot : Place.IsTotallyRamified (RatFunc F4) P0b :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rwa [hres])
  have hdeg : P0b.degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree F4 (RatFunc F4) P0b
    rwa [Place.relativeDegree_eq_one_of_isTotallyRamified F4 (RatFunc F4) htot, mul_one,
      hres, Place.degree_adicOfIrreducible_X_sub_C] at hmul
  have hordx : P0b.ord x = 1 := by
    rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rwa [hres]), hres, hQb_ord]
  have hordy : P0b.ord (y - algebraMap F4 K b) = 3 := by
    have hyb : y - algebraMap F4 K b = algebraMap (RatFunc F4) K (RatFunc.X - RatFunc.C b) := by
      rw [map_sub, ← hy_alg, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply F4 (RatFunc F4) K]
    rw [hyb, Place.ord_algebraMap_restrict F4 (RatFunc F4) P0b, hres,
      (Place.isTotallyRamified_iff (RatFunc F4)).mp htot, hfr,
      Place.ord_adicOfIrreducible_X_sub_C_self]
    norm_num
  exact ⟨P0b, hdeg, hordx, hordy⟩

private theorem hermitianQ2_fiber_y {K : Type} [Field K] [Algebra (GaloisField 2 2) K]
    {x y : K} (hHerm : IsHermitianCoordinates (GaloisField 2 2) 2 x y)
    {u_rat : RatFunc (GaloisField 2 2)}
    (hu_eq : let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
      x ^ 3 = algebraMap (RatFunc (GaloisField 2 2)) K u_rat)
    (hu_poly : u_rat = RatFunc.X ^ 2 + RatFunc.X)
    (hQ0_ord : (Place.adicOfIrreducible (irreducible_X (R := GaloisField 2 2))).ord u_rat = 1)
    (hfr : let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
      Module.finrank (RatFunc (GaloisField 2 2)) K = 3)
    {α : GaloisField 2 2} (hα1 : α ≠ 1) (hpow3 : α ^ 3 = 1)
    (hpow3_2 : (α + 1) ^ 3 = 1) (hα21 : α + 1 ≠ 1) (hα2α : α + 1 ≠ α)
    (b : GaloisField 2 2) (hb : b ^ 2 + b = 1) :
    let F4 := GaloisField 2 2
    ∃ P1b Pab Pa2b : Place F4 K,
      P1b.degree = 1 ∧ Pab.degree = 1 ∧ Pa2b.degree = 1 ∧
      1 ≤ P1b.ord (x - 1) ∧ 1 ≤ Pab.ord (x - algebraMap F4 K α) ∧
      1 ≤ Pa2b.ord (x - algebraMap F4 K (α + 1)) ∧
      P1b.ord (y - algebraMap F4 K b) = 1 ∧
      Pab.ord (y - algebraMap F4 K b) = 1 ∧
      Pa2b.ord (y - algebraMap F4 K b) = 1 := by
  let F4 := GaloisField 2 2
  let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ : FiniteDimensional (RatFunc F4) K :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; decide)
  have hy_alg : y = algebraMap (RatFunc F4) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
  let Qb : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X_sub_C b)
  let y_int : Qb.integers := ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩
  let φb : Qb.integers[X] := X ^ 3 - C (y_int ^ 2 + y_int)
  have hmin_b : φb.map (algebraMap Qb.integers (RatFunc F4)) = minpoly (RatFunc F4) x := by
    have hφ_map : φb.map (algebraMap Qb.integers (RatFunc F4)) = X ^ 3 - C u_rat := by
      simp only [φb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      congr 2; exact hu_poly.symm
    have hroot : aeval x (X ^ 3 - C u_rat) = 0 := by
      rw [map_sub, aeval_X_pow, aeval_C, hu_eq, sub_self]
    let Q0 : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X (R := F4))
    have hirr : Irreducible (X ^ 3 - C u_rat) :=
      Q0.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one
        (by decide) (by rw [Place.ord_valuation, hQ0_ord]; simp)
    rw [hφ_map]
    exact minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C u_rat (by decide))
  let res := IsLocalRing.residue Qb.integers
  have hφ_res : φb.map res = X ^ 3 - C (1 : Qb.ResidueField) := by
    simp only [φb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [map_add, map_pow, Place.residue_X_adicOfIrreducible_X_sub_C b, ← map_pow, ← map_add, hb,
      map_one]
  have hpt : ∀ a : F4, a ^ 3 = 1 →
      ∃ Pa : Place F4 K, Pa.restrict F4 (RatFunc F4) = Qb ∧
        Pa.valuation (x - algebraMap F4 K a) < 1 := by
    intro a ha3
    let ga : Qb.integers[X] := X - C (algebraMap F4 Qb.integers a)
    have hga_map : ga.map res = X - C (algebraMap F4 Qb.ResidueField a) := by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        IsScalarTower.algebraMap_apply F4 Qb.integers Qb.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hroot : (φb.map res).IsRoot (algebraMap F4 Qb.ResidueField a) := by
      rw [hφ_res, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, ← map_pow, ha3, map_one,
        sub_self]
    obtain ⟨Pa, hPa_res, hPa_val, -⟩ :=
      Place.exists_restrict_eq_of_irreducible_map_residue (k' := F4)
        (IsFunctionField.ratFunc F4) Qb x hmin_b
        (hga_map ▸ irreducible_X_sub_C _) (hga_map ▸ dvd_iff_isRoot.mpr hroot)
    refine ⟨Pa, hPa_res, ?_⟩
    rwa [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hPa_val
  obtain ⟨P1b, hP1b_res, hP1b_val⟩ := hpt 1 (one_pow 3)
  obtain ⟨Pab, hPab_res, hPab_val⟩ := hpt α hpow3
  obtain ⟨Pa2b, hPa2b_res, hPa2b_val⟩ := hpt (α + 1) hpow3_2
  have hne1a : P1b ≠ Pab := fun h ↦
    hα1 (Place.eq_of_valuation_sub_lt_one Pab (h ▸ hP1b_val) hPab_val).symm
  have hne1a2 : P1b ≠ Pa2b := fun h ↦
    hα21 (Place.eq_of_valuation_sub_lt_one Pa2b (h ▸ hP1b_val) hPa2b_val).symm
  have hneaa2 : Pab ≠ Pa2b := fun h ↦
    hα2α (Place.eq_of_valuation_sub_lt_one Pa2b (h ▸ hPab_val) hPa2b_val).symm
  classical
  let S3 : Finset (Place F4 K) := {P1b, Pab, Pa2b}
  have hS3_sum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F4 (RatFunc F4) Qb S3
    (fun P' hP' ↦ by
      rcases Finset.mem_insert.mp hP' with rfl | hP'
      · exact hP1b_res
      · rcases Finset.mem_insert.mp hP' with rfl | hP'
        · exact hPab_res
        · rw [Finset.mem_singleton.mp hP']; exact hPa2b_res)
  rw [hfr, Finset.sum_insert (by simp [hne1a, hne1a2]), Finset.sum_insert (by simp [hneaa2]),
    Finset.sum_singleton] at hS3_sum
  have hpos : ∀ P' : Place F4 K, 1 ≤ Place.ramificationIdx (RatFunc F4) P' *
      Place.relativeDegree F4 (RatFunc F4) P' := fun P' ↦
    Nat.mul_pos (Place.ramificationIdx_pos _ P') (Place.one_le_relativeDegree F4 _ P')
  have hef : ∀ P' ∈ S3, Place.ramificationIdx (RatFunc F4) P' = 1 ∧
      Place.relativeDegree F4 (RatFunc F4) P' = 1 := fun P' hP' ↦ by
    have := hpos P1b; have := hpos Pab; have := hpos Pa2b
    have hp : Place.ramificationIdx (RatFunc F4) P' *
        Place.relativeDegree F4 (RatFunc F4) P' = 1 := by
      rcases Finset.mem_insert.mp hP' with rfl | hP'
      · omega
      · rcases Finset.mem_insert.mp hP' with rfl | hP'
        · omega
        · rw [Finset.mem_singleton.mp hP'] at *; omega
    have h1 := Place.ramificationIdx_pos (RatFunc F4) P'
    have h2 := Place.one_le_relativeDegree F4 (RatFunc F4) P'
    exact ⟨by nlinarith, by nlinarith⟩
  have h1 := hef P1b (Finset.mem_insert_self _ _)
  have ha := hef Pab (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have ha2 := hef Pa2b
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdeg_of : ∀ {P' : Place F4 K}, P'.restrict F4 (RatFunc F4) = Qb →
      Place.relativeDegree F4 (RatFunc F4) P' = 1 → P'.degree = 1 := fun {P'} hres' hf' ↦ by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree F4 (RatFunc F4) P'
    rwa [hres', Place.degree_adicOfIrreducible_X_sub_C b, hf', mul_one] at hmul
  have hordy_of : ∀ {P' : Place F4 K}, P'.restrict F4 (RatFunc F4) = Qb →
      Place.ramificationIdx (RatFunc F4) P' = 1 → P'.ord (y - algebraMap F4 K b) = 1 :=
    fun {P'} hres' he' ↦ by
      have hyb : y - algebraMap F4 K b = algebraMap (RatFunc F4) K (RatFunc.X - RatFunc.C b) := by
        rw [map_sub, ← hy_alg, ← RatFunc.algebraMap_eq_C,
          ← IsScalarTower.algebraMap_apply F4 (RatFunc F4) K]
      rw [hyb, Place.ord_algebraMap_restrict F4 (RatFunc F4) P', hres', he', Nat.cast_one,
        one_mul]
      exact Place.ord_adicOfIrreducible_X_sub_C_self b
  have hordx_of : ∀ {P' : Place F4 K} {a : F4}, P'.valuation (x - algebraMap F4 K a) < 1 →
      1 ≤ P'.ord (x - algebraMap F4 K a) := fun {P'} {a} hv ↦ by
    have hne0 : x - algebraMap F4 K a ≠ 0 := fun h0 ↦
      hHerm.transcendental_x ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap a)
    have := (P'.valuation_lt_one_iff_ord_pos hne0).mp hv; omega
  exact ⟨P1b, Pab, Pa2b,
    hdeg_of hP1b_res h1.2, hdeg_of hPab_res ha.2, hdeg_of hPa2b_res ha2.2,
    by simpa using hordx_of hP1b_val, hordx_of hPab_val, hordx_of hPa2b_val,
    hordy_of hP1b_res h1.1, hordy_of hPab_res ha.1, hordy_of hPa2b_res ha2.1⟩

/-- Section 2.3 Hermitian curve example over `𝔽_4` (`x^3 = y^2 + y`, `FDONTC.tex` lines 353–367):
constructs all `8` affine rational places `P_{a, b}` (ordered as `P_{0,0}, P_{0,1}, P_{1,α},
P_{1,α+1}, P_{α,α}, P_{α,α+1}, P_{α+1,α}, P_{α+1,α+1}`), verifies the zero divisors
`(x)_0 = P_{0,0} + P_{0,1}`, `(x - a)_0 = P_{a,α} + P_{a,α^2}` for `a ≠ 0`, and
`(y - b)_0 = P_{1,b} + P_{α,b} + P_{α+1,b}` for `b ∈ {α, α + 1}`, proves `T:alt` (`s = 2` for
`x`-partitions and `s = 3` for `y`-partitions), proves `T:recover1` applicability and recovery for
`β < 8` on the `x`-partition and `β < 6` on the `6`-point `{α, α + 1}` `y`-partition, and proves
that no subset of the `{α, α + 1}` `y`-partition is an information set for `β = 6, 7`. -/
theorem hermitianQ2_section23_partitions :
    let F4 : Type := GaloisField 2 2
    ∃ (K : Type) (_ : Field K) (_ : Algebra F4 K) (x y : K)
      (hK : IsFunctionField F4 K) (hexK : IsIntegrallyClosedIn F4 K)
      (P_inf : Place F4 K) (α : F4) (P : Fin 8 → Place F4 K),
      IsHermitianCoordinates F4 2 x y ∧
      α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 + α + 1 = 0 ∧ α ^ 2 = α + 1 ∧
      P_inf.degree = 1 ∧ P_inf.ord x = -2 ∧ P_inf.ord y = -3 ∧
      (∀ Q : Place F4 K, Q ≠ P_inf → 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y) ∧
      Function.Injective P ∧ (∀ j, (P j).degree = 1) ∧ (∀ j, P j ≠ P_inf) ∧
      (∀ (hP : ∀ j, (P j).degree = 1) (hxP : ∀ j, x ∈ (P j).integers)
         (hyP : ∀ j, y ∈ (P j).integers),
        (∀ j, (P j).evalAtRational (hP j) ⟨x, hxP j⟩ =
          ![0, 0, 1, 1, α, α, α + 1, α + 1] j) ∧
        (∀ j, (P j).evalAtRational (hP j) ⟨y, hyP j⟩ =
          ![0, 1, α, α + 1, α, α + 1, α, α + 1] j)) ∧
      (∀ hx0 : x ≠ 0,
        Divisor.zeros hK (Units.mk0 x hx0) =
          WeilDivisor.ofPoint (P 0) + WeilDivisor.ofPoint (P 1)) ∧
      (∀ hx1 : x - 1 ≠ 0,
        Divisor.zeros hK (Units.mk0 (x - 1) hx1) =
          WeilDivisor.ofPoint (P 2) + WeilDivisor.ofPoint (P 3)) ∧
      (∀ hxa : x - algebraMap F4 K α ≠ 0,
        Divisor.zeros hK (Units.mk0 (x - algebraMap F4 K α) hxa) =
          WeilDivisor.ofPoint (P 4) + WeilDivisor.ofPoint (P 5)) ∧
      (∀ hxa2 : x - algebraMap F4 K (α ^ 2) ≠ 0,
        Divisor.zeros hK (Units.mk0 (x - algebraMap F4 K (α ^ 2)) hxa2) =
          WeilDivisor.ofPoint (P 6) + WeilDivisor.ofPoint (P 7)) ∧
      (∀ hya : y - algebraMap F4 K α ≠ 0,
        Divisor.zeros hK (Units.mk0 (y - algebraMap F4 K α) hya) =
          WeilDivisor.ofPoint (P 2) + WeilDivisor.ofPoint (P 4) + WeilDivisor.ofPoint (P 6)) ∧
      (∀ hya1 : y - algebraMap F4 K (α + 1) ≠ 0,
        Divisor.zeros hK (Units.mk0 (y - algebraMap F4 K (α + 1)) hya1) =
          WeilDivisor.ofPoint (P 3) + WeilDivisor.ofPoint (P 5) + WeilDivisor.ofPoint (P 7)) ∧
      (∀ {F K_l : Type} [Field F] [Field K_l] [Algebra F4 F] [Algebra F K_l]
         [Algebra F4 K_l] [Algebra K K_l] [IsScalarTower F4 F K_l] [IsScalarTower F4 K K_l]
         [Algebra.IsSeparable F4 F] [Algebra.IsIntegral K K_l]
         [∀ Q : Place F4 K, Finite {Q' : Place F K_l // Q'.restrict F4 K = Q}]
         (hcc : constantCompositum K F K_l = ⊤)
         (hP : ∀ j, (P j).degree = 1)
         (β : ℤ) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F),
         (∀ (A' : Fin m → Finset F4) (t : Fin m)
            (hG : ∀ j, (β • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
            (hpP : ∀ j, linearAnnihilator x id (A' t) ∈ (P j).integers)
            (hGt : ∀ j, ((β + ((2 * (A' t).card * (l - m) : ℕ) : ℤ)) •
              WeilDivisor.ofPoint P_inf).coeff (P j) = 0),
           virtualProjection hexK hcc hK hP hG hm ζ
               (fun i ↦ linearAnnihilator x id (A' i)) t hpP ≤
             Divisor.goppaEvalCode hP hGt) ∧
         (∀ (B' : Fin m → Finset F4) (t : Fin m)
            (hG : ∀ j, (β • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
            (hpP : ∀ j, linearAnnihilator y id (B' t) ∈ (P j).integers)
            (hGt : ∀ j, ((β + ((3 * (B' t).card * (l - m) : ℕ) : ℤ)) •
              WeilDivisor.ofPoint P_inf).coeff (P j) = 0),
           virtualProjection hexK hcc hK hP hG hm ζ
               (fun i ↦ linearAnnihilator y id (B' i)) t hpP ≤
             Divisor.goppaEvalCode hP hGt) ∧
         (0 < m → ∀ {ν : Fin l → F}, IsTraceDualPair F4 ζ ν →
            ∀ (hG : ∀ j, (β • WeilDivisor.ofPoint P_inf).coeff (P j) = 0),
           (β < 8 → ∀ (A' : Fin m → Finset F4), (∀ a : F4, ∃ t, a ∈ A' t) →
              ∀ (hpP : ∀ t j, linearAnnihilator x id (A' t) ∈ (P j).integers),
              Function.Injective (Divisor.goppaEvalLinearMap hP hG) ∧
              (∀ t, linearAnnihilator x id (A' t) ≠ 0) ∧
              (∃ I ⊆ ⋃ t : Fin m,
                {j : Fin 8 | (P j).evalAtRational (hP j)
                  ⟨linearAnnihilator x id (A' t), hpP t j⟩ = 0},
                IsInformationSet (extensionAGCode hK hexK hcc hP hG) I) ∧
              ∀ f f' : riemannRochSpace
                  (Divisor.conorm F K_l (β • WeilDivisor.ofPoint P_inf)),
                (∀ t : Fin m,
                  virtualProjFun hexK hcc hK hm ζ (fun i ↦ linearAnnihilator x id (A' i)) t f =
                    virtualProjFun hexK hcc hK hm ζ
                      (fun i ↦ linearAnnihilator x id (A' i)) t f') →
                f = f') ∧
           (β < 6 → ∀ (B' : Fin m → Finset F4),
              (∀ b : F4, b = α ∨ b = α + 1 → ∃ t, b ∈ B' t) →
              ∀ (hpP : ∀ t j, linearAnnihilator y id (B' t) ∈ (P j).integers),
              Function.Injective (Divisor.goppaEvalLinearMap hP hG) ∧
              (∀ t, linearAnnihilator y id (B' t) ≠ 0) ∧
              (∃ I ⊆ ⋃ t : Fin m,
                {j : Fin 8 | (P j).evalAtRational (hP j)
                  ⟨linearAnnihilator y id (B' t), hpP t j⟩ = 0},
                IsInformationSet (extensionAGCode hK hexK hcc hP hG) I) ∧
              ∀ f f' : riemannRochSpace
                  (Divisor.conorm F K_l (β • WeilDivisor.ofPoint P_inf)),
                (∀ t : Fin m,
                  virtualProjFun hexK hcc hK hm ζ (fun i ↦ linearAnnihilator y id (B' i)) t f =
                    virtualProjFun hexK hcc hK hm ζ
                      (fun i ↦ linearAnnihilator y id (B' i)) t f') →
                f = f')) ∧
         (∀ (hG : ∀ j, (β • WeilDivisor.ofPoint P_inf).coeff (P j) = 0),
           (β = 6 ∨ β = 7) → ∀ (B' : Fin m → Finset F4),
             (∀ t, ∀ b ∈ B' t, b = α ∨ b = α + 1) →
             ∀ (hpP : ∀ t j, linearAnnihilator y id (B' t) ∈ (P j).integers)
               (I : Set (Fin 8)),
             I ⊆ ⋃ t : Fin m,
               {j : Fin 8 | (P j).evalAtRational (hP j)
                 ⟨linearAnnihilator y id (B' t), hpP t j⟩ = 0} →
             ¬ IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)) := by
  classical
  let F4 : Type := GaloisField 2 2
  have hchar : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  obtain ⟨α, hα0, hα1, hquad, hsq, hpow3, hquad2, hpow3_2⟩ := f4_exists_prim
  have hα20 : α + 1 ≠ 0 := fun h ↦ hα1 (by linear_combination h - hchar)
  have hα21 : α + 1 ≠ 1 := fun h ↦ hα0 (by linear_combination h)
  have hα2α : α + 1 ≠ α := fun h ↦ one_ne_zero (by linear_combination h)
  obtain ⟨K, _, _, x, y, hHerm⟩ := TauCeti.exists_isHermitianCoordinates F4 (q := 2) (by decide)
  have hLK := IsHermitianCoordinates.toLinearizedKummer (by decide : 1 < 2) hHerm
  have hK : IsFunctionField F4 K := hHerm.isFunctionField
  have hexK : IsIntegrallyClosedIn F4 K := hHerm.isIntegrallyClosedIn (by decide : 1 < 2) hchar
  obtain ⟨P_inf, hP_inf_deg, hP_inf_ordx, hP_inf_ordy⟩ :=
    exists_hermitian_inftyPlace (by decide : 1 < 2) hHerm
  have hreg_all : ∀ Q : Place F4 K, Q ≠ P_inf → 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y :=
    (hLK.ord_infty_of_ord_y_neg (by decide : Nat.Coprime 3 2) (by omega)).2.2.2.1
  let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have hst := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have htop : (RatFunc F4)⟮x⟯ = ⊤ :=
    adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hHerm.transcendental_y hHerm.adjoin_eq_top
  have hy_alg : y = algebraMap (RatFunc F4) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
  let u_rat : RatFunc F4 := RatFunc.X ^ 2 + RatFunc.X
  have hu_eq : x ^ 3 = algebraMap (RatFunc F4) K u_rat := by
    rw [map_add, map_pow, ← hy_alg]; exact hHerm.equation.symm
  let Q0 : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X (R := F4))
  have hQ0_ord : Q0.ord u_rat = 1 := by
    have hfac : u_rat = RatFunc.X * (RatFunc.X - 1) := by
      have h2 : (2 : RatFunc F4) = 0 := by
        simpa [map_ofNat] using congrArg (algebraMap F4 (RatFunc F4)) hchar
      linear_combination (RatFunc.X) * h2
    have hna : ¬ Associated (X : F4[X]) (X - C 1) := fun h ↦ by
      simpa using congrArg (eval 0) (eq_of_monic_of_associated monic_X (monic_X_sub_C 1) h)
    have hX1_ne : (RatFunc.X - 1 : RatFunc F4) ≠ 0 := by
      simpa using RatFunc.X_sub_C_ne_zero (1 : F4)
    have hX1 : Q0.ord (RatFunc.X - 1 : RatFunc F4) = 0 := by
      simpa [Q0] using Place.ord_adicOfIrreducible_X_sub_C_of_not_associated
        (irreducible_X (R := F4)) hna
    rw [hfac, Q0.ord_mul RatFunc.X_ne_zero hX1_ne, Place.ord_adicOfIrreducible_X_self, hX1,
      add_zero]
  have hfr : Module.finrank (RatFunc F4) K = 3 :=
    Q0.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one htop hu_eq
      (by rw [Place.ord_valuation, hQ0_ord]; simp)
  obtain ⟨P_00, hP_00_deg, hP_00_ordx, hP_00_ordy⟩ :=
    hermitianQ2_fiber_x0_pt hHerm hchar hu_eq rfl hfr 0 (by simp)
  obtain ⟨P_01, hP_01_deg, hP_01_ordx, hP_01_ordy1⟩ :=
    hermitianQ2_fiber_x0_pt hHerm hchar hu_eq rfl hfr 1
      (by rw [one_pow, one_add_one_eq_two, hchar])
  obtain ⟨P1a, Paa, Pa2a, hP1a_deg, hPaa_deg, hPa2a_deg, hP1a_ordx, hPaa_ordx, hPa2a_ordx,
    hP1a_ordy, hPaa_ordy, hPa2a_ordy⟩ :=
    hermitianQ2_fiber_y hHerm hu_eq rfl hQ0_ord hfr hα1 hpow3 hpow3_2 hα21 hα2α α
      (by linear_combination hquad - hchar)
  obtain ⟨P1a2, Paa2, Pa2a2, hP1a2_deg, hPaa2_deg, hPa2a2_deg, hP1a2_ordx, hPaa2_ordx,
    hPa2a2_ordx, hP1a2_ordy, hPaa2_ordy, hPa2a2_ordy⟩ :=
    hermitianQ2_fiber_y hHerm hu_eq rfl hQ0_ord hfr hα1 hpow3 hpow3_2 hα21 hα2α (α + 1)
      (by linear_combination hquad2 - hchar)
  let P : Fin 8 → Place F4 K := ![P_00, P_01, P1a, P1a2, Paa, Paa2, Pa2a, Pa2a2]
  have hP_deg : ∀ j : Fin 8, (P j).degree = 1 := fun j ↦ by
    fin_cases j <;> simp [P, hP_00_deg, hP_01_deg, hP1a_deg, hP1a2_deg, hPaa_deg, hPaa2_deg,
      hPa2a_deg, hPa2a2_deg]
  have hP_ordx : ∀ j : Fin 8,
      1 ≤ (P j).ord (x - algebraMap F4 K (![0, 0, 1, 1, α, α, α + 1, α + 1] j)) := fun j ↦ by
    fin_cases j
    · change 1 ≤ P_00.ord (x - algebraMap F4 K 0); rw [map_zero, sub_zero, hP_00_ordx]
    · change 1 ≤ P_01.ord (x - algebraMap F4 K 0); rw [map_zero, sub_zero, hP_01_ordx]
    · change 1 ≤ P1a.ord (x - algebraMap F4 K 1); rw [map_one]; exact hP1a_ordx
    · change 1 ≤ P1a2.ord (x - algebraMap F4 K 1); rw [map_one]; exact hP1a2_ordx
    · exact hPaa_ordx
    · exact hPaa2_ordx
    · exact hPa2a_ordx
    · exact hPa2a2_ordx
  have hP_ordy : ∀ j : Fin 8,
      1 ≤ (P j).ord (y - algebraMap F4 K (![0, 1, α, α + 1, α, α + 1, α, α + 1] j)) := fun j ↦ by
    fin_cases j
    · change 1 ≤ P_00.ord (y - algebraMap F4 K 0); rw [hP_00_ordy]; decide
    · change 1 ≤ P_01.ord (y - algebraMap F4 K 1); rw [hP_01_ordy1]; decide
    · exact hP1a_ordy.ge
    · exact hP1a2_ordy.ge
    · exact hPaa_ordy.ge
    · exact hPaa2_ordy.ge
    · exact hPa2a_ordy.ge
    · exact hPa2a2_ordy.ge
  have hP_ne_inf : ∀ j : Fin 8, P j ≠ P_inf := fun j heq ↦ by
    have hord := hP_ordy j
    have hinf := ord_sub_algebraMap_of_ord_infty (by decide : 0 < 3) hP_inf_ordy
      (![0, 1, α, α + 1, α, α + 1, α, α + 1] j)
    rw [heq, hinf] at hord; omega
  have heval_coords : ∀ (hP : ∀ j, (P j).degree = 1) (hxP : ∀ j, x ∈ (P j).integers)
      (hyP : ∀ j, y ∈ (P j).integers),
      (∀ j, (P j).evalAtRational (hP j) ⟨x, hxP j⟩ = ![0, 0, 1, 1, α, α, α + 1, α + 1] j) ∧
      (∀ j, (P j).evalAtRational (hP j) ⟨y, hyP j⟩ =
        ![0, 1, α, α + 1, α, α + 1, α, α + 1] j) := by
    intro hP hxP hyP
    have hev : ∀ (j : Fin 8) {z : K} (hz : z ∈ (P j).integers) (c : F4),
        1 ≤ (P j).ord (z - algebraMap F4 K c) → (P j).evalAtRational (hP j) ⟨z, hz⟩ = c := by
      intro j z hz c hord
      rw [Place.evalAtRational_eq_iff_valuation_sub_lt_one]
      by_cases h0 : z - algebraMap F4 K c = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · exact ((P j).valuation_lt_one_iff_ord_pos h0).mpr (by omega)
    exact ⟨fun j ↦ hev j (hxP j) _ (hP_ordx j), fun j ↦ hev j (hyP j) _ (hP_ordy j)⟩
  have hP_inj : Function.Injective P := by
    have hxP : ∀ j, x ∈ (P j).integers := fun j ↦
      (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hP_ne_inf j)).1
    have hyP : ∀ j, y ∈ (P j).integers := fun j ↦
      (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hP_ne_inf j)).2
    obtain ⟨hevx, hevy⟩ := heval_coords hP_deg hxP hyP
    have hvalx : ∀ j, (P j).valuation (x - algebraMap F4 K
        (![0, 0, 1, 1, α, α, α + 1, α + 1] j)) < 1 := fun j ↦
      (Place.evalAtRational_eq_iff_valuation_sub_lt_one (hP_deg j) ⟨x, hxP j⟩ _).mp (hevx j)
    have hvaly : ∀ j, (P j).valuation (y - algebraMap F4 K
        (![0, 1, α, α + 1, α, α + 1, α, α + 1] j)) < 1 := fun j ↦
      (Place.evalAtRational_eq_iff_valuation_sub_lt_one (hP_deg j) ⟨y, hyP j⟩ _).mp (hevy j)
    intro i j hij
    exact f4_coords_inj hα0 hα1 hα20 (Prod.ext
      (Place.eq_of_valuation_sub_lt_one (P j) (hij ▸ hvalx i) (hvalx j))
      (Place.eq_of_valuation_sub_lt_one (P j) (hij ▸ hvaly i) (hvaly j)))
  have hdeg_zeros : ∀ (z : K) {s : ℕ} (hs : 0 < s) (hPz : P_inf.ord z = -(s : ℤ))
      (hregz : ∀ Q : Place F4 K, Q ≠ P_inf → 0 ≤ Q.ord z) (a : F4)
      (hza : z - algebraMap F4 K a ≠ 0),
      (Divisor.zeros hK (Units.mk0 (z - algebraMap F4 K a) hza)).degree = s := by
    intro z s hs hPz hregz a hza
    have hp := poleDivisor_units hK (Units.mk0 (z - algebraMap F4 K a) hza)
    rw [Units.val_mk0, poleDivisor_sub_algebraMap_of_ord_infty hK hs hPz hregz a] at hp
    rw [Divisor.degree_zeros_eq_degree_poles, ← hp, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      hP_inf_deg, Nat.cast_one, mul_one]
  have hz_pair : ∀ (i₁ i₂ : Fin 8) (hne : i₁ ≠ i₂) (a : F4) (hza : x - algebraMap F4 K a ≠ 0),
      1 ≤ (P i₁).ord (x - algebraMap F4 K a) → 1 ≤ (P i₂).ord (x - algebraMap F4 K a) →
      Divisor.zeros hK (Units.mk0 (x - algebraMap F4 K a) hza) =
        WeilDivisor.ofPoint (P i₁) + WeilDivisor.ofPoint (P i₂) := by
    intro i₁ i₂ hne a hza h1 h2
    have hdeg := hdeg_zeros x (by decide) hP_inf_ordx (fun Q hQ ↦ (hreg_all Q hQ).1) a hza
    have hsum := zeros_eq_sum_of_deg_eq hK ({i₁, i₂} : Finset (Fin 8)) hP_inj.injOn
      (fun i _ ↦ hP_deg i) (by rw [hdeg, Finset.card_pair hne]) (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h1
        · rw [Finset.mem_singleton.mp hi]; exact h2)
    rwa [Finset.sum_pair hne] at hsum
  have hz_triple : ∀ (i₁ i₂ i₃ : Fin 8) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
      (b : F4) (hyb : y - algebraMap F4 K b ≠ 0),
      1 ≤ (P i₁).ord (y - algebraMap F4 K b) → 1 ≤ (P i₂).ord (y - algebraMap F4 K b) →
      1 ≤ (P i₃).ord (y - algebraMap F4 K b) →
      Divisor.zeros hK (Units.mk0 (y - algebraMap F4 K b) hyb) =
        WeilDivisor.ofPoint (P i₁) + WeilDivisor.ofPoint (P i₂) + WeilDivisor.ofPoint (P i₃) := by
    intro i₁ i₂ i₃ h12 h13 h23 b hyb h1 h2 h3
    have hdeg := hdeg_zeros y (by decide) hP_inf_ordy (fun Q hQ ↦ (hreg_all Q hQ).2) b hyb
    have hcard : ({i₁, i₂, i₃} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hsum := zeros_eq_sum_of_deg_eq hK ({i₁, i₂, i₃} : Finset (Fin 8)) hP_inj.injOn
      (fun i _ ↦ hP_deg i) (by rw [hdeg, hcard]) (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h1
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h2
          · rw [Finset.mem_singleton.mp hi]; exact h3)
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc] at hsum
    exact hsum
  refine ⟨K, inferInstance, inferInstance, x, y, hK, hexK, P_inf, α, P,
    hHerm, hα0, hα1, hquad, hsq, hP_inf_deg, hP_inf_ordx, hP_inf_ordy, hreg_all,
    hP_inj, hP_deg, hP_ne_inf, heval_coords, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx0
    have hu : Units.mk0 x hx0 = Units.mk0 (x - algebraMap F4 K 0) (by simpa using hx0) :=
      Units.ext (by simp)
    rw [hu]
    exact hz_pair 0 1 (by decide) 0 (by simpa using hx0)
      (by simpa [P] using hP_00_ordx.ge) (by simpa [P] using hP_01_ordx.ge)
  · intro hx1
    have hu : Units.mk0 (x - 1) hx1 = Units.mk0 (x - algebraMap F4 K 1) (by simpa using hx1) :=
      Units.ext (by simp)
    rw [hu]; exact hz_pair 2 3 (by decide) 1 (by simpa using hx1) (by simpa [P] using hP1a_ordx)
      (by simpa [P] using hP1a2_ordx)
  · exact fun hxa ↦ hz_pair 4 5 (by decide) α hxa hPaa_ordx hPaa2_ordx
  · intro hxa2
    have hu : Units.mk0 (x - algebraMap F4 K (α ^ 2)) hxa2 =
        Units.mk0 (x - algebraMap F4 K (α + 1)) (by rwa [← hsq]) :=
      Units.ext (by dsimp only [Units.val_mk0]; rw [hsq])
    rw [hu]; exact hz_pair 6 7 (by decide) (α + 1) (by rwa [← hsq]) hPa2a_ordx hPa2a2_ordx
  · exact fun hya ↦ hz_triple 2 4 6 (by decide) (by decide) (by decide) α hya
      hP1a_ordy.ge hPaa_ordy.ge hPa2a_ordy.ge
  · exact fun hya1 ↦ hz_triple 3 5 7 (by decide) (by decide) (by decide) (α + 1) hya1
      hP1a2_ordy.ge hPaa2_ordy.ge hPa2a2_ordy.ge
  · intro F K_l _ _ _ _ _ _ _ _ _ _ _ hcc hP β l m hm ζ
    have hxP : ∀ j, x ∈ (P j).integers := fun j ↦
      (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hP_ne_inf j)).1
    have hyP : ∀ j, y ∈ (P j).integers := fun j ↦
      (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hP_ne_inf j)).2
    obtain ⟨hevx, hevy⟩ := heval_coords hP hxP hyP
    have hrec_set : ∀ (hG : ∀ j, (β • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
        (S : Finset (Fin 8)), S.card ≤ 8 → β < (S.card : ℤ) →
        Function.Injective (Divisor.goppaEvalLinearMap hP hG) ∧
        ∃ I ⊆ S, IsInformationSet (extensionAGCode hK hexK hcc hP hG) (I : Set (Fin 8)) := by
      intro hG S hS8 hβS
      have hdegG : Divisor.degree (β • WeilDivisor.ofPoint P_inf) < Fintype.card (Fin 8) := by
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP_inf_deg, Fintype.card_fin]; omega
      have hSdeg : Divisor.degree (β • WeilDivisor.ofPoint P_inf) ≤ S.card := by
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP_inf_deg]; omega
      have hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
          (∑ j ∈ S, WeilDivisor.ofPoint (P j)) (β • WeilDivisor.ofPoint P_inf) := by
        intro hlin
        have hdeq := Divisor.degree_eq_of_linearlyEquivalent hK hlin
        rw [map_sum, Finset.sum_congr rfl (fun j _ ↦ by
            rw [Divisor.degree_ofPoint, hP_deg j, Nat.cast_one]), Finset.sum_const, nsmul_eq_mul,
          mul_one, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP_inf_deg] at hdeq
        omega
      obtain ⟨I, hIS, hIinfo⟩ := exists_isInformationSet_extension_subset_of_not_principal
        hK hexK hcc hP_inj hP hG S hSdeg hnp
      exact ⟨Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hP_inj hP hG hdegG,
        I, hIS, hIinfo⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun A' t hG hpP hGt ↦
        virtualProjection_le_goppaEvalCode_of_fiberDivisor hexK hcc hK hP P_inf hP_ne_inf β hm ζ x
          (by decide : 0 < 2) hP_inf_ordx (fun Q hQ ↦ (hreg_all Q hQ).1) id A' t
    · exact fun B' t hG hpP hGt ↦
        virtualProjection_le_goppaEvalCode_of_fiberDivisor hexK hcc hK hP P_inf hP_ne_inf β hm ζ y
          (by decide : 0 < 3) hP_inf_ordy (fun Q hQ ↦ (hreg_all Q hQ).2) id B' t
    · intro hm0 ν hDual hG
      refine ⟨?_, ?_⟩
      · intro hβ8 A' hcov hpP
        obtain ⟨hinj, I, _, hIinfo⟩ := hrec_set hG Finset.univ (by decide)
          (by rw [Finset.card_univ, Fintype.card_fin]; exact hβ8)
        have hp0 : ∀ t, linearAnnihilator x id (A' t) ≠ 0 := fun t ↦
          linearAnnihilator_ne_zero (by decide : 0 < 2) hP_inf_ordx id (A' t)
        have hIsub : (I : Set (Fin 8)) ⊆ ⋃ t : Fin m,
            {j : Fin 8 | (P j).evalAtRational (hP j)
              ⟨linearAnnihilator x id (A' t), hpP t j⟩ = 0} := fun j _ ↦ by
          obtain ⟨t, ht⟩ := hcov ((P j).evalAtRational (hP j) ⟨x, hxP j⟩)
          rw [Set.mem_iUnion]; refine ⟨t, ?_⟩
          rw [Set.mem_ofPred_eq,
            evalAtRational_linearAnnihilator_eq_zero_iff (hP j) (hxP j) id (A' t) (hpP t j)]
          exact ⟨_, ht, rfl⟩
        exact ⟨hinj, hp0, ⟨I, hIsub, hIinfo⟩, fun f f' hT ↦
          eq_of_virtualProjFun_eq hK hexK hcc hP hG hinj hm0 hm hDual _ hp0 hpP _
            (fun _ _ hj ↦ hj) hIsub hIinfo hT⟩
      · intro hβ6 B' hcov hpP
        let S6 : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}
        obtain ⟨hinj, I, hIS6, hIinfo⟩ := hrec_set hG S6 (by decide)
          (by rw [show S6.card = 6 from rfl]; exact hβ6)
        have hp0 : ∀ t, linearAnnihilator y id (B' t) ≠ 0 := fun t ↦
          linearAnnihilator_ne_zero (by decide : 0 < 3) hP_inf_ordy id (B' t)
        have hIsub : (I : Set (Fin 8)) ⊆ ⋃ t : Fin m,
            {j : Fin 8 | (P j).evalAtRational (hP j)
              ⟨linearAnnihilator y id (B' t), hpP t j⟩ = 0} := fun j hjI ↦ by
          have hjS6 : j ∈ S6 := hIS6 hjI
          have hy_mem : (P j).evalAtRational (hP j) ⟨y, hyP j⟩ = α ∨
              (P j).evalAtRational (hP j) ⟨y, hyP j⟩ = α + 1 := by
            rw [hevy j]; fin_cases hjS6 <;> simp
          obtain ⟨t, ht⟩ := hcov _ hy_mem
          rw [Set.mem_iUnion]; refine ⟨t, ?_⟩
          rw [Set.mem_ofPred_eq,
            evalAtRational_linearAnnihilator_eq_zero_iff (hP j) (hyP j) id (B' t) (hpP t j)]
          exact ⟨_, ht, rfl⟩
        exact ⟨hinj, hp0, ⟨I, hIsub, hIinfo⟩, fun f f' hT ↦
          eq_of_virtualProjFun_eq hK hexK hcc hP hG hinj hm0 hm hDual _ hp0 hpP _
            (fun _ _ hj ↦ hj) hIsub hIinfo hT⟩
    · intro hG hβ67 B' hsub hpP I hIsub hIinfo
      have hIB := (isInformationSet_extensionAGCode_iff hK hexK hcc hP hG I).mp hIinfo
      let fbad : K := y ^ 2 + y + 1
      have hfbad_mem : fbad ∈ riemannRochSpace (β • WeilDivisor.ofPoint P_inf) := by
        have hy0 : y ≠ 0 := hHerm.transcendental_y.ne_zero
        have hord_y2 : P_inf.ord (y ^ 2) = -6 := by rw [P_inf.ord_pow, hP_inf_ordy]; norm_num
        have hord_y2_y : P_inf.ord (y ^ 2 + y) = -6 := by
          rw [P_inf.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hy0) hy0
            (by rw [hord_y2, hP_inf_ordy]; decide), hord_y2, hP_inf_ordy]; norm_num
        have hy2y_ne : y ^ 2 + y ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hord_y2_y; omega
        have hord_fbad : P_inf.ord fbad = -6 := by
          dsimp [fbad]
          rw [P_inf.ord_add_eq_min_of_ord_ne hy2y_ne one_ne_zero
            (by rw [hord_y2_y, Place.ord_one]; decide), hord_y2_y, Place.ord_one]; norm_num
        have hfbad_ne : fbad ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hord_fbad; omega
        rw [mem_riemannRochSpace_zsmul_ofPoint_iff hfbad_ne]
        refine ⟨by rw [hord_fbad]; omega, fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp ?_⟩
        exact add_mem (add_mem (pow_mem (Q.mem_integers_iff_ord_nonneg.mpr
          (hreg_all Q hQ).2) 2) (Q.mem_integers_iff_ord_nonneg.mpr (hreg_all Q hQ).2))
          (Q.integers).one_mem
      let fsec : riemannRochSpace (β • WeilDivisor.ofPoint P_inf) := ⟨fbad, hfbad_mem⟩
      let c : Divisor.goppaEvalCode hP hG :=
        ⟨Divisor.goppaEvalLinearMap hP hG fsec, Divisor.mem_goppaEvalCode_iff.mpr ⟨fsec, rfl⟩⟩
      have hc_val : ∀ j : Fin 8, (c : Fin 8 → F4) j =
          ((P j).evalAtRational (hP j) ⟨y, hyP j⟩) ^ 2 +
            (P j).evalAtRational (hP j) ⟨y, hyP j⟩ + 1 := fun j ↦ by
        dsimp [c]; rw [Divisor.goppaEvalLinearMap_apply]
        have hsplit : (⟨fbad, Divisor.mem_integers_of_mem_riemannRochSpace (hG j) hfbad_mem⟩ :
            (P j).integers) = ⟨y, hyP j⟩ ^ 2 + ⟨y, hyP j⟩ + 1 := Subtype.ext (by simp [fbad])
        change (P j).evalAtRational (hP j) ⟨fbad, _⟩ = _
        rw [hsplit, map_add, map_add, map_pow, map_one]
      have hc_zero_I : ∀ j : I, (c : Fin 8 → F4) j.1 = (0 : Fin 8 → F4) j.1 := fun j ↦ by
        obtain ⟨t, hjt⟩ := Set.mem_iUnion.mp (hIsub j.2)
        rw [Set.mem_ofPred_eq,
          evalAtRational_linearAnnihilator_eq_zero_iff (hP j.1) (hyP j.1) id (B' t)
            (hpP t j.1)] at hjt
        obtain ⟨b, hbB, hjb⟩ := hjt
        rw [hc_val j.1, hjb]
        rcases hsub t b hbB with rfl | rfl <;> assumption
      have hc0 : c = 0 := hIB.ext hc_zero_I
      have hc_at0 := congrFun (congrArg Subtype.val hc0) 0
      rw [hc_val 0, hevy 0] at hc_at0
      simp at hc_at0

end HermitianSection23Example

end Papers.arxiv_2404_07201

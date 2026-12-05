module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_10232.Defs

import PaperLib.LinearAlgebra.Matrix.NilClean.CommutativeMatrix
import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.LocalRing.Noncommutative
import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Zorn
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2407_10232.SemilocalMatrix
import TauCeti.RingTheory.Ideal.Primitive
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Matrix Rings over 2-Primal, NI, Abelian, NR, Local, Reduced, and Strongly Regular Rings

This module formalizes in Lean under standard Lean axioms the classifications of generalized
weakly nil-clean (`IsGWNCRing`) matrix rings `Matrix (Fin n) (Fin n) R` (`3 ≤ n`) over
non-commutative ring classes with restricted nilpotents or idempotents from `arXiv:2407.10232v1`:

1. **2-primal and NI rings**: over a `2`-primal ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R`
   is GWNC if and only if `R ⧸ Ring.jacobson R` is Boolean and `Ring.jacobson R` is nil, if and
   only if `R` is strongly nil-clean (`isGWNCRing_matrix_iff_of_isTwoPrimal`,
   `isStronglyNilCleanRing_iff_of_isTwoPrimal`,
   `isGWNCRing_matrix_iff_isStronglyNilCleanRing_of_isTwoPrimal`), via a Zorn-lemma subdirect
   decomposition of reduced rings into domains (`exists_isCompletelyPrime_notMem_of_isReduced`).
   Over an NI ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
   `R ⧸ Ring.jacobson R` is Boolean and `Ring.jacobson (Matrix (Fin n) (Fin n) R)` is nil
   (`isGWNCRing_matrix_iff_of_isNI`).
2. **Abelian (`Ring.IsIdempotentCentral`) and NR rings**: if `R` has central idempotents and
   `Matrix (Fin n) (Fin n) R` (`2 ≤ n`) is GWNC, then `R` is weakly clean
   (`isWeaklyCleanRing_of_isGWNCRing_matrix_of_isIdempotentCentral`). Combining Jacobson density
   on simple modules over primitive quotients with idempotent lifting modulo nil ideals
   (`isIdempotentCentral_quotient_of_isNil`) yields the characterization of GWNC matrix rings of
   size `≥ 3` over abelian rings (`isGWNCRing_matrix_iff_of_isIdempotentCentral`), and Chen's
   theorem on central idempotents modulo `Ring.jacobson R` extends the characterization to NR
   rings (`isIdempotentCentral_quotient_jacobson_of_isNRRing`, `isGWNCRing_matrix_iff_of_isNRRing`).
3. **Local, reduced, and strongly regular rings, plus non-commutative joint non-vacuity**:
   specializations to local rings (`isGWNCRing_matrix_iff_of_isLocalRing`), reduced rings
   (`isGWNCRing_matrix_iff_isBooleanRing_of_isReduced`), and strongly regular rings via
   subdirect products of division rings (`divisionRingOfIsStronglyRegularRingOfIsDomain`,
   `nonempty_quotient_isCompletelyPrime_equiv_zmod_two_of_isStronglyRegularRing`,
   `isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing`), together with a concrete
   non-commutative ring witnessing all standing classes simultaneously
   (`nonvacuity_noncomm_primal_abelian_local_matrix_three`).

## Main declarations

* `exists_isCompletelyPrime_notMem_of_isReduced`: every nonzero element of a reduced ring avoids
  some completely prime two-sided ideal (Andrunakievich–Ryabukhin domain-quotient separation).
* `isGWNCRing_matrix_iff_of_isTwoPrimal`, `isStronglyNilCleanRing_iff_of_isTwoPrimal`,
  `isGWNCRing_matrix_iff_isStronglyNilCleanRing_of_isTwoPrimal`: GWNC matrix and strongly
  nil-clean characterizations over `2`-primal rings.
* `isGWNCRing_matrix_iff_of_isNI`: GWNC matrix characterization over NI rings.
* `isWeaklyCleanRing_of_isGWNCRing_matrix_of_isIdempotentCentral`,
  `isIdempotentCentral_quotient_of_isNil`, `isGWNCRing_matrix_iff_of_isIdempotentCentral`:
  weakly clean descent, abelian quotient invariance modulo nil ideals, and GWNC matrix
  characterization over abelian rings.
* `isIdempotentCentral_quotient_jacobson_of_isNRRing`, `isGWNCRing_matrix_iff_of_isNRRing`:
  abelian radical quotient and GWNC matrix characterization over NR rings.
* `isGWNCRing_matrix_iff_of_isLocalRing`, `isGWNCRing_matrix_iff_isBooleanRing_of_isReduced`,
  `divisionRingOfIsStronglyRegularRingOfIsDomain`,
  `nonempty_quotient_isCompletelyPrime_equiv_zmod_two_of_isStronglyRegularRing`,
  `isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing`: local, reduced, and strongly
  regular matrix characterizations.
* `nonvacuity_noncomm_primal_abelian_local_matrix_three`: concrete non-commutative witness
  `Matrix.constDiagUpperTriangularSubring 3 (ZMod 2)` jointly satisfying all hypotheses.

## Source correspondence

In `main.tex` (`arXiv:2407.10232v1`, lines 1061–1148):

* `\label{proposition 2.41}`: `exists_isCompletelyPrime_notMem_of_isReduced`,
  `isGWNCRing_matrix_iff_of_isTwoPrimal`.
* `\label{corollary 2.42}`: `isStronglyNilCleanRing_iff_of_isTwoPrimal`,
  `isGWNCRing_matrix_iff_isStronglyNilCleanRing_of_isTwoPrimal`.
* `\label{proposition 2.43}`: `isGWNCRing_matrix_iff_of_isNI`.
* `\label{proposition 2.44}`: `isWeaklyCleanRing_of_isGWNCRing_matrix_of_isIdempotentCentral`,
  `isIdempotentCentral_quotient_of_isNil`, `isGWNCRing_matrix_iff_of_isIdempotentCentral`.
* `\label{NR}`: `isIdempotentCentral_quotient_jacobson_of_isNRRing`,
  `isGWNCRing_matrix_iff_of_isNRRing`.
* `\label{corollary 2.45}`: `isGWNCRing_matrix_iff_of_isLocalRing`.
* `\label{corollary 2.46}`: `isGWNCRing_matrix_iff_isBooleanRing_of_isReduced`.
* `\label{corollary 2.47}`: `divisionRingOfIsStronglyRegularRingOfIsDomain`,
  `nonempty_quotient_isCompletelyPrime_equiv_zmod_two_of_isStronglyRegularRing`,
  `isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10232

open PaperLib

/-! ### Matrix Jacobson Radical and Quotient Preliminaries -/

section MatrixRadicalPreliminaries

private lemma jacobson_matrix_eq (R : Type*) [Ring R] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Ring.jacobson (Matrix ι ι R) = (Ring.jacobson R).matrix ι := by
  rw [← Ideal.jacobson_bot, ← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.asIdeal_jacobson,
    ← TwoSidedIdeal.matrix_jacobson_bot, TwoSidedIdeal.asIdeal_matrix,
    TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]

private instance instIsTwoSidedMatrixIdeal {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (ι : Type*) [Fintype ι] [DecidableEq ι] : (I.matrix ι).IsTwoSided where
  mul_mem_of_left {M} N hM i j := by
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem I fun k _ ↦ Ideal.IsTwoSided.mul_mem_of_left (N k j) (hM i k)

private lemma mapMatrix_surjective {R S ι : Type*} [Ring R] [Ring S] [Fintype ι] [DecidableEq ι]
    {φ : R →+* S} (hφ : Function.Surjective φ) :
    Function.Surjective (φ.mapMatrix : Matrix ι ι R →+* Matrix ι ι S) := fun M ↦ by
  choose lift hlift using fun i j ↦ hφ (M i j)
  exact ⟨Matrix.of lift, Matrix.ext fun i j ↦ hlift i j⟩

private lemma mkRingHom_surjective {R : Type*} [Ring R] (P : TwoSidedIdeal R) :
    Function.Surjective (TwoSidedIdeal.Quotient.mkRingHom P) := by
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact TwoSidedIdeal.Quotient.mk_surjective P

private lemma isBooleanRing_zmod_two : IsBooleanRing (ZMod 2) :=
  ⟨fun r ↦ by rw [IsIdempotentElem]; revert r; decide⟩

private noncomputable def matrixQuotientIdealRingEquiv {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι R ⧸ I.matrix ι) ≃+* Matrix ι ι (R ⧸ I) := by
  let Φ : Matrix ι ι R →+* Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
  have hΦ_surj : Function.Surjective Φ := mapMatrix_surjective Ideal.Quotient.mk_surjective
  have hker : I.matrix ι = RingHom.ker Φ := by
    ext M
    simp [Φ, RingHom.mem_ker, ← Matrix.ext_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hΦ_surj)

private lemma pow_apply_col_of_forall_ne_zero {R ι : Type*} [Semiring R] [Fintype ι]
    [DecidableEq ι] {i₀ : ι} {M : Matrix ι ι R} (hcol : ∀ i : ι, i ≠ i₀ → M i i₀ = 0) :
    ∀ (k : ℕ) (i : ι), (M ^ k) i i₀ = if i = i₀ then (M i₀ i₀) ^ k else 0
  | 0, i => by
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [Matrix.one_apply_ne hi, hi]
  | k + 1, i => by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single i₀]
    · rw [pow_apply_col_of_forall_ne_zero hcol k i]
      by_cases hi : i = i₀
      · subst hi; simp [pow_succ]
      · simp [hi]
    · intro r hr; rw [hcol r hr, mul_zero]

private lemma isNilpotent_of_isNilpotent_single {R ι : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {a : R} (h : IsNilpotent (Matrix.single i₀ i₀ a)) :
    IsNilpotent a := by
  obtain ⟨m, hm⟩ := h
  have hcol : ∀ i : ι, i ≠ i₀ → Matrix.single i₀ i₀ a i i₀ = 0 :=
    fun i hi ↦ Matrix.single_apply_of_row_ne hi.symm i₀ i₀ a
  have hdiag := pow_apply_col_of_forall_ne_zero hcol m i₀
  simp only [hm, Matrix.zero_apply, ↓reduceIte, Matrix.single_apply_same] at hdiag
  exact ⟨m, hdiag.symm⟩

private lemma isNilpotent_of_mem_jacobson_of_matrix_jacobson_isNil {R : Type*} [Ring R] {n : ℕ}
    (hn : 1 ≤ n) (hJM : ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M)
    {x : R} (hx : x ∈ Ring.jacobson R) : IsNilpotent x := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hmem : Matrix.single i₀ i₀ x ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) := by
    rw [jacobson_matrix_eq, Ideal.mem_matrix]
    intro i j
    by_cases hij : i₀ = i ∧ i₀ = j
    · rcases hij with ⟨rfl, rfl⟩; simpa using hx
    · rw [Matrix.single_apply_of_ne i₀ i₀ x i j hij]; exact (Ring.jacobson R).zero_mem
  exact isNilpotent_of_isNilpotent_single i₀ (hJM _ hmem)

private lemma isGWNCRing_matrix_of_isBooleanRing_quotient_of_jacobson_matrix_isNil
    {R : Type*} [Ring R] {n : ℕ} (hbool : IsBooleanRing (R ⧸ Ring.jacobson R))
    (hJM : ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) := by
  let _ : BooleanRing (R ⧸ Ring.jacobson R) := @IsBooleanRing.toBooleanRing _ _ hbool
  have hnc : Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) := inferInstance
  have hgwnc_quot : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) := inferInstance
  let eqvQuot : (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R)) ≃+*
      Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R) :=
    (Ideal.quotEquivOfEq (jacobson_matrix_eq R (Fin n))).trans
      (matrixQuotientIdealRingEquiv (Ring.jacobson R) (Fin n))
  exact (isGWNCRing_iff_jacobson_isNil_and_quotient (R := Matrix (Fin n) (Fin n) R)).mpr
    ⟨hJM, (isGWNCRing_iff_of_ringEquiv eqvQuot).mpr hgwnc_quot⟩

private lemma jacobson_quotient_jacobson_eq_bot (R : Type*) [Ring R] :
    Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := by
  ext q
  rw [Ideal.mem_bot]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ (Ring.jacobson _).zero_mem⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq_zero_iff_mem, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hu : IsUnit (Ideal.Quotient.mk (Ring.jacobson R) (1 + y * x)) := by
    rw [map_add, map_one, map_mul]
    exact (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hq)
      (Ideal.Quotient.mk (Ring.jacobson R) y)
  exact Ring.isUnit_quotient_jacobson_iff.mp hu

private lemma isBooleanRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S] [IsBooleanRing R]
    (e : R ≃+* S) : IsBooleanRing S where
  isIdempotentElem s := by
    obtain ⟨r, rfl⟩ := e.surjective s
    exact (IsBooleanRing.isIdempotentElem r).map e.toRingHom

private lemma isBooleanRing_quotient_of_double_quotient {R : Type*} [Ring R]
    (h : IsBooleanRing ((R ⧸ Ring.jacobson R) ⧸ Ring.jacobson (R ⧸ Ring.jacobson R))) :
    IsBooleanRing (R ⧸ Ring.jacobson R) :=
  @isBooleanRing_of_ringEquiv _ _ _ _ h
    ((Ideal.quotEquivOfEq (jacobson_quotient_jacobson_eq_bot R)).trans
      (RingEquiv.quotientBot (R ⧸ Ring.jacobson R)))

private lemma isGWNCRing_matrix_iff_of_quotient_jacobson_isBooleanRing {R : Type*} [Ring R]
    {n : ℕ} (hn : 1 ≤ n)
    (hquot : (∀ x ∈ Ring.jacobson R, IsNilpotent x) →
      IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) →
      IsBooleanRing (R ⧸ Ring.jacobson R)) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧
        ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M := by
  refine ⟨fun hgwnc ↦ ?_, fun ⟨hbool, hJM⟩ ↦
    isGWNCRing_matrix_of_isBooleanRing_quotient_of_jacobson_matrix_isNil hbool hJM⟩
  have hJM : ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M :=
    fun _ hM ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hM
  have hJR : ∀ x ∈ Ring.jacobson R, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_jacobson_of_matrix_jacobson_isNil hn hJM hx
  have hgwnc_S : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) :=
    IsGWNCRing.of_surjective (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix
      (mapMatrix_surjective Ideal.Quotient.mk_surjective)
  exact ⟨hquot hJR hgwnc_S, hJM⟩

end MatrixRadicalPreliminaries

/-! ### 2-Primal and NI Matrix Rings -/

section TwoPrimalAndNI

/-- Every nonzero element `a` of a reduced ring `S` avoids some completely prime two-sided ideal
`P` of `S` (equivalently, `S` embeds into the product of domain quotients `S ⧸ P`). -/
theorem exists_isCompletelyPrime_notMem_of_isReduced {S : Type*} [Ring S] [IsReduced S]
    {a : S} (ha : a ≠ 0) :
    ∃ P : TwoSidedIdeal S, P.IsCompletelyPrime ∧ a ∉ P := by
  let 𝒞 : Set (Submonoid S) := {M : Submonoid S | a ∈ M ∧ (0 : S) ∉ M}
  have hpow : Submonoid.powers a ∈ 𝒞 := by
    refine ⟨⟨1, pow_one a⟩, ?_⟩
    rintro ⟨k, hk⟩
    exact ha (IsReduced.eq_zero a ⟨k, hk⟩)
  obtain ⟨M, -, hMmax⟩ := zorn_le_nonempty₀ 𝒞 (fun c hc_sub hc_chain M₀ hM₀ ↦ by
    refine ⟨sSup c, ⟨?_, ?_⟩, fun N hN ↦ le_sSup hN⟩
    · exact le_sSup hM₀ (hc_sub hM₀).1
    · intro h0
      obtain ⟨N, hNc, h0N⟩ :=
        (Submonoid.mem_sSup_of_directedOn ⟨M₀, hM₀⟩ hc_chain.directedOn).mp h0
      exact (hc_sub hNc).2 h0N) (Submonoid.powers a) hpow
  have haM : a ∈ M := hMmax.prop.1
  have h0M : (0 : S) ∉ M := hMmax.prop.2
  let I : Ideal S :=
    { carrier := {x : S | ∃ m ∈ M, m * x = 0}
      zero_mem' := ⟨1, M.one_mem, mul_zero 1⟩
      add_mem' := fun {x y} ⟨m₁, hm₁, hx⟩ ⟨m₂, hm₂, hy⟩ ↦
        ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, by
          rw [mul_add, mul_assoc m₁ m₂ y, hy, mul_zero, add_zero]
          exact Ring.IsSemicommutative.mul_zero_insert hx m₂⟩
      smul_mem' := fun r {x} ⟨m, hm, hx⟩ ↦
        ⟨m, hm, by
          rw [smul_eq_mul, ← mul_assoc]
          exact Ring.IsSemicommutative.mul_zero_insert hx r⟩ }
  let _ : I.IsTwoSided :=
    ⟨fun {x} r ⟨m, hm, hx⟩ ↦ ⟨m, hm, by rw [← mul_assoc, hx, zero_mul]⟩⟩
  let P : TwoSidedIdeal S := I.toTwoSided
  have hmemP : ∀ x : S, x ∈ P ↔ ∃ m ∈ M, m * x = 0 := fun x ↦ Ideal.mem_toTwoSided
  have hdisj : ∀ x ∈ M, x ∉ P := fun x hx hxP ↦ by
    obtain ⟨m, hm, hmx⟩ := (hmemP x).mp hxP
    exact h0M (hmx ▸ M.mul_mem hm hx)
  have hcompl : ∀ z : S, z ∉ P → z ∈ M := fun z hz ↦ by
    let T : Set S := {w : S | w * z ∉ P}
    have h1T : (1 : S) ∈ T := by simpa [T] using hz
    have h0T : (0 : S) ∉ T := fun h0 ↦ h0 (by simp)
    have hM_right : ∀ m₀ ∈ M, ∀ w ∈ T, w * m₀ ∈ T := fun m₀ hm₀ w hw hwm ↦ by
      obtain ⟨m, hm, hzero⟩ := (hmemP ((w * m₀) * z)).mp hwm
      have hsym : ((m * w) * z) * m₀ = 0 :=
        Ring.IsSymmetric.mul_zero_symm (by simpa only [mul_assoc] using hzero)
      have hrev : (m₀ * m) * (w * z) = 0 := by
        simpa only [mul_assoc] using Ring.IsReversible.mul_zero_comm hsym
      exact hw ((hmemP (w * z)).mpr ⟨m₀ * m, M.mul_mem hm₀ hm, hrev⟩)
    have hz_right : ∀ w ∈ T, w * z ∈ T := fun w hw hwz ↦ by
      obtain ⟨m, hm, hzero⟩ := (hmemP ((w * z) * z)).mp hwz
      have hu_z : (m * w * z) * z = 0 := by simpa only [mul_assoc] using hzero
      have hu_sq : (m * w * z) ^ 2 = 0 := by
        rw [sq, ← mul_assoc (m * w * z) (m * w) z]
        exact Ring.IsSemicommutative.mul_zero_insert hu_z (m * w)
      have hu0 : m * (w * z) = 0 := by
        simpa only [mul_assoc] using IsReduced.eq_zero (m * w * z) ⟨2, hu_sq⟩
      exact hw ((hmemP (w * z)).mpr ⟨m, hm, hu0⟩)
    let Rz : Submonoid S :=
      { carrier := {f : S | ∀ w ∈ T, w * f ∈ T}
        one_mem' := fun w hw ↦ by simpa using hw
        mul_mem' := fun {f g} hf hg w hw ↦ by rw [← mul_assoc]; exact hg _ (hf w hw) }
    let N : Submonoid S := Submonoid.closure ((M : Set S) ∪ {z})
    have hNRz : N ≤ Rz := Submonoid.closure_le.mpr fun x hx ↦ by
      rcases hx with hxM | rfl
      · exact hM_right x hxM
      · exact hz_right
    have hMN : M ≤ N := fun x hx ↦ Submonoid.subset_closure (Or.inl hx)
    have h0N : (0 : S) ∉ N := fun h0 ↦ h0T (by simpa using hNRz h0 1 h1T)
    have hN_le : N ≤ M := hMmax.le_of_ge ⟨hMN haM, h0N⟩ hMN
    exact hN_le (Submonoid.subset_closure (Or.inr rfl))
  refine ⟨P, TwoSidedIdeal.isCompletelyPrime_iff.mpr ⟨?_, fun a₁ b₁ hab ↦ ?_⟩, hdisj a haM⟩
  · intro htop
    exact hdisj 1 M.one_mem (htop ▸ TwoSidedIdeal.mem_top S)
  · by_contra hnot
    push Not at hnot
    exact hdisj (a₁ * b₁) (M.mul_mem (hcompl a₁ hnot.1) (hcompl b₁ hnot.2)) hab

private lemma mem_twoSidedIdeal_primeRadical_bot_of_mem_primeRadical {R : Type*} [Ring R]
    {x : R} (hx : x ∈ Ring.primeRadical R) : x ∈ (⊥ : TwoSidedIdeal R).primeRadical := by
  rw [TwoSidedIdeal.mem_primeRadical_iff]
  intro P hP _
  have hP2 : P.asIdeal.IsTwoSidedPrime := by
    rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
    obtain ⟨hne, hmul⟩ := TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hP
    refine ⟨inferInstance, ?_, fun a b hab ↦ hmul a b hab⟩
    intro htop
    apply hne
    ext z
    exact iff_of_true (htop ▸ Submodule.mem_top : z ∈ P.asIdeal) trivial
  exact Ring.mem_primeRadical_iff.mp hx P.asIdeal hP2

private lemma isNilpotent_of_mem_twoSidedIdeal_primeRadical_bot {A : Type*} [Ring A]
    {x : A} (hx : x ∈ (⊥ : TwoSidedIdeal A).primeRadical) : IsNilpotent x := by
  let S : Set A := {x ^ (k + 1) | k : ℕ}
  have hS : Ring.IsMSystem S := by
    rw [Ring.isMSystem_iff]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    refine ⟨1, ⟨k + l + 1, ?_⟩⟩
    rw [mul_one, ← pow_add]
    congr 1
    omega
  obtain ⟨z, ⟨⟨k, rfl⟩, hz0⟩⟩ :=
    TwoSidedIdeal.mem_primeRadical_iff_forall_isMSystem.mp hx S hS ⟨0, pow_one x⟩
  exact ⟨k + 1, hz0⟩

/-- Over a `2`-primal ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`R ⧸ Ring.jacobson R` is Boolean and `Ring.jacobson R` is nil. -/
theorem isGWNCRing_matrix_iff_of_isTwoPrimal {R : Type*} [Ring R] [Ring.IsTwoPrimal R]
    {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hgwnc ↦ ?_, fun ⟨hbool, hJR⟩ ↦ ?_⟩
  · have hJM : ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M :=
      fun _ hM ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hM
    have hJR : ∀ x ∈ Ring.jacobson R, IsNilpotent x :=
      fun _ hx ↦ isNilpotent_of_mem_jacobson_of_matrix_jacobson_isNil (by omega) hJM hx
    refine ⟨?_, hJR⟩
    have hpr_le_jac : Ring.primeRadical R ≤ Ring.jacobson R :=
      (Ring.primeRadical_le_upperNilradical R).trans (Ring.upperNilradical_le_jacobson R)
    let S := R ⧸ Ring.jacobson R
    have hS_red : IsReduced S := ⟨fun q ⟨k, hqk⟩ ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hqk
      obtain ⟨m, hm⟩ := hJR (x ^ k) hqk
      have hx_nil : IsNilpotent x := ⟨k * m, by rw [pow_mul, hm]⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hpr_le_jac (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent hx_nil))⟩
    have hgwnc_S : IsGWNCRing (Matrix (Fin n) (Fin n) S) :=
      IsGWNCRing.of_surjective (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix
        (mapMatrix_surjective Ideal.Quotient.mk_surjective)
    refine ⟨fun s ↦ ?_⟩
    rw [IsIdempotentElem, ← sub_eq_zero, ← sq]
    by_contra hne
    obtain ⟨P, hPcp, hs_notMem⟩ := exists_isCompletelyPrime_notMem_of_isReduced hne
    let _ : IsDomain (S ⧸ P) := TwoSidedIdeal.isCompletelyPrime_iff_isDomain_quotient.mp hPcp
    have hgwnc_dom : IsGWNCRing (Matrix (Fin n) (Fin n) (S ⧸ P)) :=
      IsGWNCRing.of_surjective (TwoSidedIdeal.Quotient.mkRingHom P).mapMatrix
        (mapMatrix_surjective (mkRingHom_surjective P))
    have hidem_dom : ∀ e : S ⧸ P, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
      have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    rcases (isGWNCRing_matrix_iff_of_idempotent_eq_zero_or_one hidem_dom (by omega : 2 ≤ n)).mp
        hgwnc_dom with ⟨⟨iso2⟩, hJdom_mat⟩ | ⟨_, hn2, _⟩
    · have hJdom_bot : ∀ d ∈ Ring.jacobson (S ⧸ P), d = 0 := fun d hd ↦ by
        have hd_nil : IsNilpotent d := by
          refine isNilpotent_of_mem_jacobson_of_matrix_jacobson_isNil (n := n) (by omega) ?_ hd
          rwa [jacobson_matrix_eq]
        exact IsReduced.eq_zero d hd_nil
      let qbar : (S ⧸ P) ⧸ Ring.jacobson (S ⧸ P) :=
        Ideal.Quotient.mk (Ring.jacobson (S ⧸ P)) (TwoSidedIdeal.Quotient.mkRingHom P s)
      have hqbar_sq : qbar ^ 2 - qbar = 0 := by
        apply iso2.injective
        rw [iso2.map_sub, iso2.map_pow, iso2.map_zero]
        exact (by decide : ∀ z : ZMod 2, z ^ 2 - z = 0) (iso2 qbar)
      have hmem_jac :
          (TwoSidedIdeal.Quotient.mkRingHom P s) ^ 2 - TwoSidedIdeal.Quotient.mkRingHom P s ∈
            Ring.jacobson (S ⧸ P) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa [qbar] using hqbar_sq
      have hdom_eq : TwoSidedIdeal.Quotient.mk P (s ^ 2 - s) = 0 := by
        have h := hJdom_bot _ hmem_jac
        rw [← map_pow, ← map_sub, TwoSidedIdeal.Quotient.coe_mkRingHom] at h
        exact h
      exact hs_notMem ((TwoSidedIdeal.Quotient.eq_zero_iff_mem).mp hdom_eq)
    · omega
  · refine isGWNCRing_matrix_of_isBooleanRing_quotient_of_jacobson_matrix_isNil hbool fun M hM ↦ ?_
    rw [jacobson_matrix_eq, Ideal.mem_matrix] at hM
    have hbot_mat : ((⊥ : TwoSidedIdeal R).matrix (Fin n)) =
        (⊥ : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)) := by
      ext N
      simp [← Matrix.ext_iff]
    have hM_pr : M ∈ (⊥ : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)).primeRadical := by
      rw [← hbot_mat, TwoSidedIdeal.primeRadical_matrix]
      intro i j
      exact mem_twoSidedIdeal_primeRadical_bot_of_mem_primeRadical
        (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent (hJR (M i j) (hM i j)))
    exact isNilpotent_of_mem_twoSidedIdeal_primeRadical_bot hM_pr

/-- A `2`-primal ring `R` is strongly nil-clean if and only if `R ⧸ Ring.jacobson R` is Boolean
and `Ring.jacobson R` is nil. -/
theorem isStronglyNilCleanRing_iff_of_isTwoPrimal {R : Type*} [Ring R] [Ring.IsTwoPrimal R] :
    Ring.IsStronglyNilCleanRing R ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hsnc ↦ ?_, fun ⟨hbool, hJR⟩ ↦ ?_⟩
  · have hJR : ∀ x ∈ Ring.jacobson R, IsNilpotent x :=
      fun _ hx ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hx
    have hpr_le_jac : Ring.primeRadical R ≤ Ring.jacobson R :=
      (Ring.primeRadical_le_upperNilradical R).trans (Ring.upperNilradical_le_jacobson R)
    refine ⟨⟨fun qbar ↦ ?_⟩, hJR⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective qbar
    obtain ⟨e, n, he, hn, _, rfl⟩ := Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement r
    have hn_jac : n ∈ Ring.jacobson R :=
      hpr_le_jac (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent hn)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hn_jac, add_zero]
    exact he.map (Ideal.Quotient.mk (Ring.jacobson R))
  · refine Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil (Ring.jacobson R) hJR fun a ↦ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq,
      (hbool.isIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) a)).eq, sub_self]

/-- Over a `2`-primal ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`R` is strongly nil-clean. -/
theorem isGWNCRing_matrix_iff_isStronglyNilCleanRing_of_isTwoPrimal {R : Type*} [Ring R]
    [Ring.IsTwoPrimal R] {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔ Ring.IsStronglyNilCleanRing R :=
  (isGWNCRing_matrix_iff_of_isTwoPrimal hn).trans isStronglyNilCleanRing_iff_of_isTwoPrimal.symm

/-- Over an NI ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`R ⧸ Ring.jacobson R` is Boolean and `Ring.jacobson (Matrix (Fin n) (Fin n) R)` is nil. -/
theorem isGWNCRing_matrix_iff_of_isNI {R : Type*} [Ring R] [Ring.IsNI R]
    {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧
        ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M := by
  refine isGWNCRing_matrix_iff_of_quotient_jacobson_isBooleanRing (by omega) fun hJR hgwnc_S ↦ ?_
  let S := R ⧸ Ring.jacobson R
  have hS_red : IsReduced S := ⟨fun q ⟨k, hqk⟩ ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hqk
    obtain ⟨m, hm⟩ := hJR (x ^ k) hqk
    have hx_nil : IsNilpotent x := ⟨k * m, by rw [pow_mul, hm]⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ring.upperNilradical_le_jacobson R (Ring.IsNI.mem_upperNilradical_of_isNilpotent hx_nil))⟩
  exact isBooleanRing_quotient_of_double_quotient
    ((isGWNCRing_matrix_iff_of_isTwoPrimal (R := S) hn).mp hgwnc_S).1

end TwoPrimalAndNI

/-! ### Abelian (`Ring.IsIdempotentCentral`) and NR Matrix Rings -/

section AbelianAndNR

private lemma isUnit_of_mul_eq_one_left_of_isIdempotentCentral {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {v c : R} (hvc : v * c = 1) : IsUnit c := by
  let p : R := c * v
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc v c v, hvc, one_mul]
  have h1p_c : (1 - p) * c = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hvc, mul_one, sub_self]
  have hc_1p : c * (1 - p) = 0 := by
    rw [← (Ring.IsIdempotentCentral.commute_of_isIdempotentElem hp.one_sub c).eq, h1p_c]
  have h1p : 1 - p = 0 := by
    calc 1 - p = (v * c) * (1 - p) := by rw [hvc, one_mul]
      _ = v * (c * (1 - p)) := mul_assoc v c (1 - p)
      _ = 0 := by rw [hc_1p, mul_zero]
  exact ⟨⟨c, v, sub_eq_zero.mp h1p |>.symm, hvc⟩, rfl⟩

private lemma exists_idempotent_isUnit_sub_of_one_sub_idem_eq_unit_add_single
    {R : Type*} [Ring R] [Ring.IsIdempotentCentral R] {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) R} (hE : IsIdempotentElem E)
    (U : (Matrix (Fin n) (Fin n) R)ˣ) (b : R)
    (h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) +
      Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
        (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) b) :
    ∃ f : R, IsIdempotentElem f ∧ IsUnit (b - f) := by
  let i₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let B : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₀ b
  let V : Matrix (Fin n) (Fin n) R := ↑U⁻¹
  let F : Matrix (Fin n) (Fin n) R := V * (1 - E) * (U : Matrix (Fin n) (Fin n) R)
  have hF_idem : IsIdempotentElem F := by
    rw [IsIdempotentElem]
    calc (V * (1 - E) * (U : Matrix _ _ R)) * (V * (1 - E) * (U : Matrix _ _ R))
        = V * (1 - E) * ((U : Matrix _ _ R) * V) * (1 - E) * (U : Matrix _ _ R) := by
          simp only [mul_assoc]
      _ = V * ((1 - E) * (1 - E)) * (U : Matrix _ _ R) := by
          rw [U.mul_inv, mul_one]; simp only [mul_assoc]
      _ = F := by rw [hE.one_sub.eq]
  have hFV : F * V = 1 + V * B := by
    calc F * V = V * (1 - E) * ((U : Matrix _ _ R) * V) := by dsimp [F]; simp only [mul_assoc]
      _ = V * (1 - E) := by rw [U.mul_inv, mul_one]
      _ = V * ((U : Matrix _ _ R) + B) := by rw [h1E]
      _ = V * (U : Matrix _ _ R) + V * B := mul_add _ _ _
      _ = 1 + V * B := by rw [U.inv_mul]
  have h1FV : 1 - F * V = -(V * B) := by rw [hFV]; abel
  have h1F_eq : 1 - F = -(((1 - F) * V) * B) := by
    calc 1 - F = (1 - F) - ((1 - F) * F) * V := by
          rw [hF_idem.one_sub_mul_self, zero_mul, sub_zero]
      _ = (1 - F) * (1 - F * V) := by noncomm_ring
      _ = (1 - F) * -(V * B) := by rw [h1FV]
      _ = -(((1 - F) * V) * B) := by noncomm_ring
  have h1F_col : ∀ (i j : Fin n), j ≠ i₀ → (1 - F) i j = 0 := by
    intro i j hj
    rw [h1F_eq, Matrix.neg_apply, Matrix.mul_apply]
    have hsum : ∑ k : Fin n, ((1 - F) * V) i k * B k j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [B]; rw [Matrix.single_apply_of_col_ne i₀ k (Ne.symm hj) b, mul_zero]
    rw [hsum, neg_zero]
  let e : R := (1 - F) i₀ i₀
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    have h := congrFun (congrFun hF_idem.one_sub.eq i₀) i₀
    rw [Matrix.mul_apply, Fintype.sum_eq_single i₀] at h
    · exact h
    · intro k hk; rw [h1F_col i₀ k hk, zero_mul]
  let f : R := 1 - e
  have hf_idem : IsIdempotentElem f := he_idem.one_sub
  have hF_row_ne : ∀ k : Fin n, k ≠ i₀ → F i₀ k = 0 := fun k hk ↦
    neg_eq_zero.mp (by simpa [Matrix.one_apply_ne (Ne.symm hk)] using h1F_col i₀ k hk)
  have hF_diag : F i₀ i₀ = f := by
    change F i₀ i₀ = 1 - (1 - F) i₀ i₀
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_sub_cancel]
  have hFV00 : (F * V) i₀ i₀ = f * V i₀ i₀ := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single i₀]
    · rw [hF_diag]
    · intro k hk; rw [hF_row_ne k hk, zero_mul]
  have hVB00 : (V * B) i₀ i₀ = V i₀ i₀ * b := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single i₀]
    · simp [B]
    · intro k hk
      dsimp only [B]; rw [Matrix.single_apply_of_row_ne (Ne.symm hk) i₀ i₀ b, mul_zero]
  have hentry : V i₀ i₀ * (f - b) = 1 := by
    have h := congrFun (congrFun h1FV i₀) i₀
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hFV00, Matrix.neg_apply, hVB00] at h
    have hf_comm : f * V i₀ i₀ = V i₀ i₀ * f :=
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem hf_idem (V i₀ i₀)).eq
    calc V i₀ i₀ * (f - b) = f * V i₀ i₀ + -(V i₀ i₀ * b) := by
          rw [mul_sub, ← hf_comm, sub_eq_add_neg]
      _ = f * V i₀ i₀ + (1 - f * V i₀ i₀) := by rw [← h]
      _ = 1 := add_sub_cancel _ _
  refine ⟨f, hf_idem, ?_⟩
  rw [← neg_sub f b]
  exact (isUnit_of_mul_eq_one_left_of_isIdempotentCentral hentry).neg

/-- If `R` is an abelian ring (`Ring.IsIdempotentCentral R`) and `Matrix (Fin n) (Fin n) R` is
GWNC for some `2 ≤ n`, then `R` is weakly clean. -/
theorem isWeaklyCleanRing_of_isGWNCRing_matrix_of_isIdempotentCentral {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {n : ℕ} (hn : 2 ≤ n)
    [IsGWNCRing (Matrix (Fin n) (Fin n) R)] : IsWeaklyCleanRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact inferInstance
  · refine ⟨fun a ↦ ?_⟩
    let i₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
    let A : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₀ a
    have hsingle_neg : Matrix.single i₀ i₀ (-a) = -A := by
      ext i j
      by_cases hij : i₀ = i ∧ i₀ = j
      · rcases hij with ⟨rfl, rfl⟩; simp [A]
      · dsimp only [A]
        rw [Matrix.single_apply_of_ne i₀ i₀ (-a) i j hij, Matrix.neg_apply,
          Matrix.single_apply_of_ne i₀ i₀ a i j hij, neg_zero]
    obtain ⟨E, hE, hsub | hadd⟩ :=
      IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit (not_isUnit_single_zero_zero hn a)
    · obtain ⟨U, hU⟩ := hsub.isUnit_one_add
      have h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) + Matrix.single i₀ i₀ (-a) := by
        rw [hU, hsingle_neg]; abel
      obtain ⟨f, hf, hu⟩ :=
        exists_idempotent_isUnit_sub_of_one_sub_idem_eq_unit_add_single hn hE U (-a) h1E
      refine ⟨f, hf, Or.inr ?_⟩
      have heq : a + f = -((-a) - f) := by abel
      exact heq ▸ hu.neg
    · obtain ⟨U, hU⟩ := hadd.isUnit_one_sub
      have h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) + A := by rw [hU]; abel
      obtain ⟨f, hf, hu⟩ :=
        exists_idempotent_isUnit_sub_of_one_sub_idem_eq_unit_add_single hn hE U a h1E
      exact ⟨f, hf, Or.inl hu⟩

/-- If `R` is an abelian ring (`Ring.IsIdempotentCentral R`) and `I` is a nil two-sided ideal of
`R`, then `R ⧸ I` is also abelian. -/
theorem isIdempotentCentral_quotient_of_isNil {R : Type*} [Ring R] [Ring.IsIdempotentCentral R]
    (I : Ideal R) [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) :
    Ring.IsIdempotentCentral (R ⧸ I) := by
  rw [Ring.isIdempotentCentral_iff]
  intro ebar hebar
  rw [Subsemiring.mem_center_iff]
  intro xbar
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ebar
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have ha : a ^ 2 - a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
  obtain ⟨e, he, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI ha
  have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I a := Ideal.Quotient.eq.mpr he_mod
  rw [← hmk_e, ← map_mul, ← map_mul,
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he r).eq]

private lemma primitive_quotient_sq_sub_self_mem_of_abelian_weakly_clean
    {R : Type*} [Ring R] [Ring.IsIdempotentCentral R] [IsWeaklyCleanRing R]
    {n : ℕ} (hn : 3 ≤ n) [IsGWNCRing (Matrix (Fin n) (Fin n) R)]
    {I : Ideal R} (hI : I.IsPrimitive) (r : R) :
    r ^ 2 - r ∈ I := by
  let _ : I.IsTwoSided := hI.isTwoSided
  obtain ⟨J, hJmax, hann⟩ := (Ideal.isPrimitive_iff_exists_isMaximal I).mp hI
  let M := R ⧸ J
  have hM_simple : IsSimpleModule R M :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJmax)
  classical
  let D := Module.End R M
  let _ : DivisionRing D := Module.End.instDivisionRing
  have hidem_mem : ∀ e : R, IsIdempotentElem e → e ∈ I ∨ 1 - e ∈ I := fun e he ↦ by
    let Le : D :=
      { toFun := fun m ↦ e • m
        map_add' := fun m₁ m₂ ↦ smul_add e m₁ m₂
        map_smul' := fun s m ↦ by
          dsimp only [RingHom.id_apply]
          rw [smul_smul, smul_smul,
            (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he s).eq] }
    have hLe_idem : Le * Le = Le := LinearMap.ext fun m ↦ by
      change e • (e • m) = e • m
      rw [smul_smul, he.eq]
    have hLe_01 : Le = 0 ∨ Le = 1 := by
      have hmul : Le * (Le - 1) = 0 := by rw [mul_sub, mul_one, hLe_idem, sub_self]
      exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    rcases hLe_01 with h0 | h1
    · left
      rw [← hann, Module.mem_annihilator]
      intro m
      exact congrArg (fun f : D ↦ f m) h0
    · right
      rw [← hann, Module.mem_annihilator]
      intro m
      have hm : e • m = m := congrArg (fun f : D ↦ f m) h1
      rw [sub_smul, one_smul, hm, sub_self]
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hquot_tri : ∀ b : R ⧸ I, IsUnit b ∨ IsUnit (b - 1) ∨ IsUnit (b + 1) := fun b ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨e, he, hsub | hadd⟩ := IsWeaklyCleanRing.isWeaklyCleanElem x
    · rcases hidem_mem e he with heI | h1eI
      · left
        have hπe : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr heI
        simpa [hπe] using hsub.map π
      · right; left
        have h1 : 1 - π e = 0 := by
          rw [← map_one π, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr h1eI
        have hπe : π e = 1 := (sub_eq_zero.mp h1).symm
        simpa [hπe] using hsub.map π
    · rcases hidem_mem e he with heI | h1eI
      · left
        have hπe : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr heI
        simpa [hπe] using hadd.map π
      · right; right
        have h1 : 1 - π e = 0 := by
          rw [← map_one π, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr h1eI
        have hπe : π e = 1 := (sub_eq_zero.mp h1).symm
        simpa [hπe] using hadd.map π
  have hinj_of_unit : ∀ {x : R}, IsUnit (π x) → ∀ {m : M}, x • m = 0 → m = 0 :=
    fun {x} hux {m} hxm ↦ by
      obtain ⟨u, hu⟩ := hux
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
      have hyx_mem : y * x - 1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul]
        change π y * π x - 1 = 0
        rw [hy, ← hu, u.inv_mul, sub_self]
      rw [← hann, Module.mem_annihilator] at hyx_mem
      have h0 := hyx_mem m
      rw [sub_smul, one_smul, ← smul_smul, hxm, smul_zero, zero_sub, neg_eq_zero] at h0
      exact h0
  have hno_linIndep3 : ¬ ∃ v : Fin 3 → M, LinearIndependent D v := by
    rintro ⟨v, hv⟩
    let f₀ : (Fin 3 → D) →ₗ[D] M :=
      { toFun := fun c ↦ c 0 • v 0 + c 1 • v 1 + c 2 • v 2
        map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun d c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
    have hf₀_inj : Function.Injective f₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hsum : ∑ i : Fin 3, c i • v i = 0 := by
        rw [Fin.sum_univ_three]
        exact hc
      exact funext fun i ↦ Fintype.linearIndependent_iff.mp hv c hsum i
    let w₀ : (Fin 3 → D) →ₗ[D] M :=
      { toFun := fun c ↦ c 1 • v 1 - c 2 • v 2
        map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun d c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub] }
    obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property f₀ hf₀_inj w₀
    have hgv0 : g (v 0) = 0 := by
      have h := LinearMap.congr_fun hg (Pi.single 0 1)
      simpa [f₀, w₀] using h
    have hgv1 : g (v 1) = v 1 := by
      have h := LinearMap.congr_fun hg (Pi.single 1 1)
      simpa [f₀, w₀] using h
    have hgv2 : g (v 2) = -v 2 := by
      have h := LinearMap.congr_fun hg (Pi.single 2 1)
      simpa [f₀, w₀] using h
    obtain ⟨x, hx⟩ := jacobson_density g ({v 0, v 1, v 2} : Finset M)
    have hxv0 : x • v 0 = 0 := (hx (v 0) (by simp)).symm.trans hgv0
    have hxv1 : (x - 1) • v 1 = 0 := by
      rw [sub_smul, one_smul, ← hx (v 1) (by simp), hgv1, sub_self]
    have hxv2 : (x + 1) • v 2 = 0 := by
      rw [add_smul, one_smul, ← hx (v 2) (by simp), hgv2, neg_add_cancel]
    rcases hquot_tri (π x) with hu0 | hu1 | hu2
    · exact hv.ne_zero 0 (hinj_of_unit hu0 hxv0)
    · have hu1' : IsUnit (π (x - 1)) := by simpa [map_sub, map_one] using hu1
      exact hv.ne_zero 1 (hinj_of_unit hu1' hxv1)
    · have hu2' : IsUnit (π (x + 1)) := by simpa [map_add, map_one] using hu2
      exact hv.ne_zero 2 (hinj_of_unit hu2' hxv2)
  have hex_dim12 : ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ Nonempty (M ≃ₗ[D] (Fin m → D)) := by
    have hM_nt : Nontrivial M := IsSimpleModule.nontrivial R M
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M)
    by_cases hspan1 : ∀ m : M, ∃ c : D, m = c • v₀
    · refine ⟨1, Or.inl rfl, ⟨LinearEquiv.symm (LinearEquiv.ofBijective
        { toFun := fun c : Fin 1 → D ↦ c 0 • v₀
          map_add' := fun c₁ c₂ ↦ add_smul (c₁ 0) (c₂ 0) v₀
          map_smul' := fun d c ↦ mul_smul d (c 0) v₀ } ⟨?_, ?_⟩)⟩⟩
      · intro c₁ c₂ hc
        change c₁ 0 • v₀ = c₂ 0 • v₀ at hc
        refine funext fun i ↦ ?_
        fin_cases i
        have hsub : (c₁ 0 - c₂ 0) • v₀ = 0 := by rw [sub_smul, hc, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
      · intro m
        obtain ⟨c, rfl⟩ := hspan1 m
        exact ⟨fun _ ↦ c, rfl⟩
    · push Not at hspan1
      obtain ⟨v₁, hv₁⟩ := hspan1
      have hli2 : ∀ c₀ c₁ : D, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hc ↦ by
        have hc₁ : c₁ = 0 := by
          by_contra hc₁_ne
          have hv₁_eq : v₁ = (-c₁⁻¹ * c₀) • v₀ := by
            calc v₁ = c₁⁻¹ • (c₁ • v₁) := by rw [smul_smul, inv_mul_cancel₀ hc₁_ne, one_smul]
              _ = c₁⁻¹ • (-(c₀ • v₀)) := by rw [eq_neg_of_add_eq_zero_right hc]
              _ = (-c₁⁻¹ * c₀) • v₀ := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
          exact hv₁ (-c₁⁻¹ * c₀) hv₁_eq
        subst hc₁
        rw [zero_smul, add_zero] at hc
        exact ⟨(smul_eq_zero.mp hc).resolve_right hv₀, rfl⟩
      have hspan2 : ∀ m : M, ∃ c₀ c₁ : D, m = c₀ • v₀ + c₁ • v₁ := fun m ↦ by
        have hnot3 : ¬ LinearIndependent D ![v₀, v₁, m] := fun h3 ↦ hno_linIndep3 ⟨_, h3⟩
        rw [Fintype.linearIndependent_iff] at hnot3
        push Not at hnot3
        obtain ⟨d, hd_zero, i, hdi⟩ := hnot3
        rw [Fin.sum_univ_three] at hd_zero
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd_zero
        have hd2_ne : d 2 ≠ 0 := by
          intro hd2
          rw [hd2, zero_smul, add_zero] at hd_zero
          obtain ⟨hd0, hd1⟩ := hli2 (d 0) (d 1) hd_zero
          fin_cases i
          · exact hdi hd0
          · exact hdi hd1
          · exact hdi hd2
        refine ⟨-(d 2)⁻¹ * d 0, -(d 2)⁻¹ * d 1, ?_⟩
        have hm_eq : d 2 • m = -(d 0 • v₀ + d 1 • v₁) := eq_neg_of_add_eq_zero_right hd_zero
        calc m = (d 2)⁻¹ • (d 2 • m) := by rw [smul_smul, inv_mul_cancel₀ hd2_ne, one_smul]
          _ = (d 2)⁻¹ • -(d 0 • v₀ + d 1 • v₁) := by rw [hm_eq]
          _ = (-(d 2)⁻¹ * d 0) • v₀ + (-(d 2)⁻¹ * d 1) • v₁ := by
              rw [smul_neg, smul_add, smul_smul, smul_smul, neg_add,
                ← neg_smul, ← neg_smul, neg_mul, neg_mul]
      refine ⟨2, Or.inr rfl, ⟨LinearEquiv.symm (LinearEquiv.ofBijective
        { toFun := fun c : Fin 2 → D ↦ c 0 • v₀ + c 1 • v₁
          map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
          map_smul' := fun d c ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
        ⟨?_, ?_⟩)⟩⟩
      · intro c₁ c₂ hc
        change c₁ 0 • v₀ + c₁ 1 • v₁ = c₂ 0 • v₀ + c₂ 1 • v₁ at hc
        have hsub : (c₁ 0 - c₂ 0) • v₀ + (c₁ 1 - c₂ 1) • v₁ = 0 := by
          rw [sub_smul, sub_smul]
          calc c₁ 0 • v₀ - c₂ 0 • v₀ + (c₁ 1 • v₁ - c₂ 1 • v₁)
              = (c₁ 0 • v₀ + c₁ 1 • v₁) - (c₂ 0 • v₀ + c₂ 1 • v₁) := by abel
            _ = 0 := by rw [hc, sub_self]
        obtain ⟨h0, h1⟩ := hli2 _ _ hsub
        refine funext fun j ↦ ?_
        fin_cases j
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      · intro m
        obtain ⟨c₀, c₁, rfl⟩ := hspan2 m
        exact ⟨![c₀, c₁], rfl⟩
  obtain ⟨m, hm12, ⟨eM⟩⟩ := hex_dim12
  have _ : Module.Finite D M := Module.Finite.equiv eM.symm
  let toEnd : R →+* Module.End D M := Module.toModuleEnd D (S := R) M
  have htoEnd_surj : Function.Surjective toEnd :=
    Module.Finite.toModuleEnd_moduleEnd_surjective
  have hker_toEnd : I = RingHom.ker toEnd := by
    rw [← hann]
    ext x
    simp [M, toEnd, RingHom.mem_ker, Module.mem_annihilator, LinearMap.ext_iff]
  let eqvEnd : (R ⧸ I) ≃+* Module.End D M :=
    (Ideal.quotEquivOfEq hker_toEnd).trans (RingHom.quotientKerEquivOfSurjective htoEnd_surj)
  let eqvMat : (R ⧸ I) ≃+* Matrix (Fin m) (Fin m) Dᵐᵒᵖ :=
    eqvEnd.trans <| eM.conjRingEquiv.trans <|
      (endVecRingEquivMatrixEnd (A := D) (ι := Fin m) (M := D)).trans
        (RingEquiv.moduleEndSelf (R := D)).symm.mapMatrix
  have hgwnc_RI : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ I)) :=
    IsGWNCRing.of_surjective π.mapMatrix
      (mapMatrix_surjective Ideal.Quotient.mk_surjective)
  let eqvBig : Matrix (Fin n) (Fin n) (R ⧸ I) ≃+* Matrix (Fin (n * m)) (Fin (n * m)) Dᵐᵒᵖ :=
    eqvMat.mapMatrix.trans <|
      (Matrix.compRingEquiv (Fin n) (Fin m) Dᵐᵒᵖ).trans
        (Matrix.reindexRingEquiv Dᵐᵒᵖ finProdFinEquiv)
  have hnm3 : 3 ≤ n * m := by
    rcases hm12 with rfl | rfl <;> omega
  have hgwnc_big : IsGWNCRing (Matrix (Fin (n * m)) (Fin (n * m)) Dᵐᵒᵖ) :=
    (isGWNCRing_iff_of_ringEquiv eqvBig).mp hgwnc_RI
  obtain ⟨iso2⟩ := (isGWNCRing_matrix_divisionRing_iff_of_three_le hnm3).mp hgwnc_big
  let eqvMat2 : (R ⧸ I) ≃+* Matrix (Fin m) (Fin m) (ZMod 2) :=
    eqvMat.trans iso2.mapMatrix
  rcases hm12 with rfl | rfl
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply eqvMat2.injective
    simp only [map_zero, map_sub, map_pow]
    exact (by decide : ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 2), A ^ 2 - A = 0) (eqvMat2 (π r))
  · exfalso
    let B₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    have htri := hquot_tri (eqvMat2.symm B₀)
    have hnu0 : ¬ IsUnit B₀ := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd : B₀.det = 0 := by decide
      rw [hd]; exact not_isUnit_zero
    have hnu1 : ¬ IsUnit (B₀ - 1) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd : (B₀ - 1).det = 0 := by decide
      rw [hd]; exact not_isUnit_zero
    have hnu2 : ¬ IsUnit (B₀ + 1) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd : (B₀ + 1).det = 0 := by decide
      rw [hd]; exact not_isUnit_zero
    rcases htri with hu | hu | hu
    · exact hnu0 (by simpa using hu.map eqvMat2.toRingHom)
    · exact hnu1 (by simpa [map_sub, map_one] using hu.map eqvMat2.toRingHom)
    · exact hnu2 (by simpa [map_add, map_one] using hu.map eqvMat2.toRingHom)

/-- Over an abelian ring `R` (`Ring.IsIdempotentCentral R`) and `3 ≤ n`,
`Matrix (Fin n) (Fin n) R` is GWNC if and only if `R ⧸ Ring.jacobson R` is Boolean and
`Ring.jacobson (Matrix (Fin n) (Fin n) R)` is nil. -/
theorem isGWNCRing_matrix_iff_of_isIdempotentCentral {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧
        ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M := by
  refine isGWNCRing_matrix_iff_of_quotient_jacobson_isBooleanRing (by omega) fun hJR hgwnc_S ↦ ?_
  let S := R ⧸ Ring.jacobson R
  have _ : Ring.IsIdempotentCentral S :=
    isIdempotentCentral_quotient_of_isNil (Ring.jacobson R) hJR
  have _ : IsGWNCRing (Matrix (Fin n) (Fin n) S) := hgwnc_S
  have _ : IsWeaklyCleanRing S :=
    isWeaklyCleanRing_of_isGWNCRing_matrix_of_isIdempotentCentral (R := S) (by omega : 2 ≤ n)
  have hJS_bot : Ring.jacobson S = ⊥ := jacobson_quotient_jacobson_eq_bot R
  refine ⟨fun s ↦ ?_⟩
  rw [IsIdempotentElem, ← sub_eq_zero, ← sq, ← Ideal.mem_bot, ← hJS_bot,
    TauCeti.Ring.mem_jacobson_iff_forall_mem_isPrimitive]
  intro P hP
  exact primitive_quotient_sq_sub_self_mem_of_abelian_weakly_clean hn hP s

/-- Over an NR ring `R` whose Jacobson radical `Ring.jacobson R` is nil, the quotient
`R ⧸ Ring.jacobson R` has central idempotents (`Ring.IsIdempotentCentral`). -/
theorem isIdempotentCentral_quotient_jacobson_of_isNRRing {R : Type*} [Ring R] [IsNRRing R]
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    Ring.IsIdempotentCentral (R ⧸ Ring.jacobson R) := by
  have hcorner_mem : ∀ {e : R}, IsIdempotentElem e → ∀ r : R,
      e * r * (1 - e) ∈ Ring.jacobson R := fun {e} he r ↦ by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro s
    let u : R := e * r * (1 - e)
    let v : R := (1 - e) * s * e
    let w : R := e * (r * (1 - e) * s) * (1 - e)
    have hu : IsNilpotent u := ⟨2, by
      dsimp [u]
      calc (e * r * (1 - e)) ^ 2 = e * r * ((1 - e) * e) * r * (1 - e) := by
            rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]⟩
    have hv : IsNilpotent v := ⟨2, by
      dsimp [v]
      calc ((1 - e) * s * e) ^ 2 = (1 - e) * s * (e * (1 - e)) * s * e := by
            rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]⟩
    have hw : IsNilpotent w := ⟨2, by
      dsimp [w]
      calc (e * (r * (1 - e) * s) * (1 - e)) ^ 2 =
            e * (r * (1 - e) * s) * ((1 - e) * e) * (r * (1 - e) * s) * (1 - e) := by
            rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]⟩
    have hus_eq : u * s = u * v + w := by
      dsimp [u, v, w]
      calc e * r * (1 - e) * s
          = e * r * (1 - e) * s * (e + (1 - e)) := by rw [add_sub_cancel, mul_one]
        _ = e * r * ((1 - e) * (1 - e)) * s * e + e * (r * (1 - e) * s) * (1 - e) := by
            rw [he.one_sub.eq]; noncomm_ring
        _ = (e * r * (1 - e)) * ((1 - e) * s * e) + e * (r * (1 - e) * s) * (1 - e) := by
            simp only [mul_assoc]
    have hus_nil : IsNilpotent (u * s) := hus_eq ▸ IsNRRing.add_mem (IsNRRing.mul_mem hu hv) hw
    exact hus_nil.isUnit_one_add
  rw [Ring.isIdempotentCentral_iff]
  intro ebar hebar
  rw [Subsemiring.mem_center_iff]
  intro xbar
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ebar
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have ha : a ^ 2 - a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
  obtain ⟨e, he, _, he_mod⟩ :=
    Ring.exists_isIdempotentElem_sub_mem_of_isNil (Ring.jacobson R) hJ ha
  have hmk_e : Ideal.Quotient.mk (Ring.jacobson R) e = Ideal.Quotient.mk (Ring.jacobson R) a :=
    Ideal.Quotient.eq.mpr he_mod
  have h1 : e * r * (1 - e) ∈ Ring.jacobson R := hcorner_mem he r
  have h2 : (1 - e) * r * e ∈ Ring.jacobson R := by
    simpa [sub_sub_cancel] using hcorner_mem he.one_sub r
  have hcomm_mem : r * e - e * r ∈ Ring.jacobson R := by
    have heq : r * e - e * r = (1 - e) * r * e - e * r * (1 - e) := by noncomm_ring
    exact heq ▸ (Ring.jacobson R).sub_mem h2 h1
  rw [← hmk_e, ← map_mul, ← map_mul]
  exact Ideal.Quotient.eq.mpr hcomm_mem

/-- Over an NR ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`R ⧸ Ring.jacobson R` is Boolean and `Ring.jacobson (Matrix (Fin n) (Fin n) R)` is nil. -/
theorem isGWNCRing_matrix_iff_of_isNRRing {R : Type*} [Ring R] [IsNRRing R]
    {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      IsBooleanRing (R ⧸ Ring.jacobson R) ∧
        ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M := by
  refine isGWNCRing_matrix_iff_of_quotient_jacobson_isBooleanRing (by omega) fun hJR hgwnc_S ↦ ?_
  let S := R ⧸ Ring.jacobson R
  have _ : Ring.IsIdempotentCentral S := isIdempotentCentral_quotient_jacobson_of_isNRRing hJR
  exact isBooleanRing_quotient_of_double_quotient
    ((isGWNCRing_matrix_iff_of_isIdempotentCentral (R := S) hn).mp hgwnc_S).1

end AbelianAndNR

/-! ### Local, Reduced, and Strongly Regular Matrix Rings -/

section LocalReducedStronglyRegular

/-- Over a local ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`(R ⧸ Ring.jacobson R) ≃+* ZMod 2` and `Ring.jacobson (Matrix (Fin n) (Fin n) R)` is nil. -/
theorem isGWNCRing_matrix_iff_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R]
    {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∧
        ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M := by
  refine ⟨fun hgwnc ↦ ?_, fun ⟨⟨iso2⟩, hJM⟩ ↦ ?_⟩
  · have hJM : ∀ M ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R), IsNilpotent M :=
      fun _ hM ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hM
    have hgwnc_quot : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) :=
      IsGWNCRing.of_surjective (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix
        (mapMatrix_surjective Ideal.Quotient.mk_surjective)
    exact ⟨(isGWNCRing_matrix_divisionRing_iff_of_three_le hn).mp hgwnc_quot, hJM⟩
  · have hbool : IsBooleanRing (R ⧸ Ring.jacobson R) :=
      @isBooleanRing_of_ringEquiv _ _ _ _ isBooleanRing_zmod_two iso2.symm
    exact isGWNCRing_matrix_of_isBooleanRing_quotient_of_jacobson_matrix_isNil hbool hJM

/-- Over a reduced ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`R` is Boolean. -/
theorem isGWNCRing_matrix_iff_isBooleanRing_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔ IsBooleanRing R := by
  refine ⟨fun hgwnc ↦ ?_, fun hbool ↦ ?_⟩
  · obtain ⟨hbool_quot, hJR⟩ := (isGWNCRing_matrix_iff_of_isTwoPrimal hn).mp hgwnc
    have hJ_bot : Ring.jacobson R = ⊥ := by
      ext x
      rw [Ideal.mem_bot]
      exact ⟨fun hx ↦ IsReduced.eq_zero x (hJR x hx), fun hx ↦ hx ▸ (Ring.jacobson R).zero_mem⟩
    let eqvR : (R ⧸ Ring.jacobson R) ≃+* R :=
      (Ideal.quotEquivOfEq hJ_bot).trans (RingEquiv.quotientBot R)
    exact @isBooleanRing_of_ringEquiv _ _ _ _ hbool_quot eqvR
  · let _ : BooleanRing R := @IsBooleanRing.toBooleanRing _ _ hbool
    have : Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := inferInstance
    exact inferInstance

private lemma isStronglyRegularRing_of_surjective {R S : Type*} [Ring R] [Ring S]
    [IsStronglyRegularRing R] (φ : R →+* S) (hφ : Function.Surjective φ) :
    IsStronglyRegularRing S where
  exists_sq_mul_eq s := by
    obtain ⟨r, rfl⟩ := hφ s
    obtain ⟨x, hx⟩ := IsStronglyRegularRing.exists_sq_mul_eq r
    exact ⟨φ x, by rw [← map_pow, ← map_mul, hx]⟩

/-- Every strongly regular domain carries a canonical `DivisionRing` structure extending its
ambient `Ring` structure. -/
@[instance_reducible]
noncomputable def divisionRingOfIsStronglyRegularRingOfIsDomain (D : Type*) [Ring D]
    [IsStronglyRegularRing D] [IsDomain D] : DivisionRing D := by
  classical
  refine DivisionRing.ofIsUnitOrEqZero fun a ↦ ?_
  by_cases ha : a = 0
  · exact Or.inr ha
  · left
    obtain ⟨x, hx⟩ := IsStronglyRegularRing.exists_sq_mul_eq a
    have hax1 : a * x = 1 := by
      have h0 : a * (a * x - 1) = 0 := by
        calc a * (a * x - 1) = a ^ 2 * x - a := by rw [sq]; noncomm_ring
          _ = 0 := sub_eq_zero.mpr hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha)
    have hxa1 : x * a = 1 := by
      have h0 : a * (x * a - 1) = 0 := by
        calc a * (x * a - 1) = (a * x) * a - a := by noncomm_ring
          _ = 0 := by rw [hax1, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha)
    exact ⟨⟨a, x, hax1, hxa1⟩, rfl⟩

/-- If `R` is strongly regular and `Matrix (Fin n) (Fin n) R` (`3 ≤ n`) is GWNC, then for every
completely prime two-sided ideal `P` of `R`, the division-ring quotient `R ⧸ P` is isomorphic to
`ZMod 2`. -/
theorem nonempty_quotient_isCompletelyPrime_equiv_zmod_two_of_isStronglyRegularRing
    {R : Type*} [Ring R] [IsStronglyRegularRing R] {n : ℕ} (hn : 3 ≤ n)
    [IsGWNCRing (Matrix (Fin n) (Fin n) R)] (P : TwoSidedIdeal R) [hP : P.IsCompletelyPrime] :
    Nonempty ((R ⧸ P) ≃+* ZMod 2) := by
  let _ : IsDomain (R ⧸ P) := TwoSidedIdeal.isCompletelyPrime_iff_isDomain_quotient.mp hP
  have _ : IsStronglyRegularRing (R ⧸ P) :=
    isStronglyRegularRing_of_surjective (TwoSidedIdeal.Quotient.mkRingHom P)
      (mkRingHom_surjective P)
  let _ : DivisionRing (R ⧸ P) := divisionRingOfIsStronglyRegularRingOfIsDomain (R ⧸ P)
  have hgwnc_quot : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ P)) :=
    IsGWNCRing.of_surjective (TwoSidedIdeal.Quotient.mkRingHom P).mapMatrix
      (mapMatrix_surjective (mkRingHom_surjective P))
  exact (isGWNCRing_matrix_divisionRing_iff_of_three_le hn).mp hgwnc_quot

/-- Over a strongly regular ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only
if `R` is Boolean. -/
theorem isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing {R : Type*} [Ring R]
    [IsStronglyRegularRing R] {n : ℕ} (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔ IsBooleanRing R := by
  refine ⟨fun _ ↦ ⟨fun r ↦ ?_⟩, fun hbool ↦ ?_⟩
  · have _ : IsReduced R := IsStronglyRegularRing.isReduced
    rw [IsIdempotentElem, ← sub_eq_zero, ← sq]
    by_contra hne
    obtain ⟨P, hPcp, hr_notMem⟩ := exists_isCompletelyPrime_notMem_of_isReduced hne
    obtain ⟨iso2⟩ :=
      @nonempty_quotient_isCompletelyPrime_equiv_zmod_two_of_isStronglyRegularRing
        R _ _ n hn _ P hPcp
    have h0 : TwoSidedIdeal.Quotient.mk P (r ^ 2 - r) = 0 := by
      rw [← TwoSidedIdeal.Quotient.coe_mkRingHom P]
      apply iso2.injective
      change iso2.toRingHom (TwoSidedIdeal.Quotient.mkRingHom P (r ^ 2 - r)) = iso2.toRingHom 0
      rw [map_zero, map_sub, map_pow, map_sub, map_pow]
      exact (by decide : ∀ z : ZMod 2, z ^ 2 - z = 0)
        (iso2.toRingHom (TwoSidedIdeal.Quotient.mkRingHom P r))
    exact hr_notMem (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0)
  · let _ : BooleanRing R := @IsBooleanRing.toBooleanRing _ _ hbool
    have : Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := inferInstance
    exact inferInstance

end LocalReducedStronglyRegular

/-! ### Non-Commutative Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-commutative ring `R₀ := Matrix.constDiagUpperTriangularSubring 3 (ZMod 2)`
jointly witnessing `Nontrivial R₀`, non-commutativity, `IsLocalRing R₀`, `Ring.IsTwoPrimal R₀`,
`Ring.IsNI R₀`, `Ring.IsIdempotentCentral R₀`, `IsNRRing R₀`, and
`IsGWNCRing (Matrix (Fin 3) (Fin 3) R₀)`. -/
theorem nonvacuity_noncomm_primal_abelian_local_matrix_three :
    let R₀ := Matrix.constDiagUpperTriangularSubring 3 (ZMod 2)
    Nontrivial R₀ ∧
      (∃ x y : R₀, x * y ≠ y * x) ∧
      IsLocalRing R₀ ∧
      Ring.IsTwoPrimal R₀ ∧
      Ring.IsNI R₀ ∧
      Ring.IsIdempotentCentral R₀ ∧
      IsNRRing R₀ ∧
      IsGWNCRing (Matrix (Fin 3) (Fin 3) R₀) := by
  dsimp only
  let R₀ := Matrix.constDiagUpperTriangularSubring 3 (ZMod 2)
  have hnt : Nontrivial R₀ :=
    ⟨0, 1, fun h01 ↦ zero_ne_one (congrFun (congrFun (congrArg Subtype.val h01) 0) 0)⟩
  let x₀ : R₀ :=
    ⟨Matrix.single 0 1 1, Matrix.single_mem_constDiagUpperTriangularSubring (by decide) 1⟩
  let y₀ : R₀ :=
    ⟨Matrix.single 1 2 1, Matrix.single_mem_constDiagUpperTriangularSubring (by decide) 1⟩
  have hnoncomm : ∃ x y : R₀, x * y ≠ y * x := by
    refine ⟨x₀, y₀, fun hxy ↦ ?_⟩
    have h02 := congrFun (congrFun (congrArg Subtype.val hxy) 0) 2
    change (x₀.1 * y₀.1) 0 2 = (y₀.1 * x₀.1) 0 2 at h02
    revert h02
    decide
  let diagHom : R₀ →+* ZMod 2 :=
    { toFun := fun A ↦ A.1 0 0
      map_one' := rfl
      map_mul' := fun A B ↦
        Matrix.mul_apply_diag_of_isUpperTriangular
          (Matrix.mem_constDiagUpperTriangularSubring.mp A.2).1
          (Matrix.mem_constDiagUpperTriangularSubring.mp B.2).1 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hdiag_surj : Function.Surjective diagHom := fun z ↦
    ⟨⟨Matrix.diagonal fun _ ↦ z, Matrix.diagonal_const_mem_constDiagUpperTriangularSubring z⟩,
      rfl⟩
  let J : Ideal R₀ := RingHom.ker diagHom
  have hJ_twoSided : J.IsTwoSided :=
    ⟨fun {a} b ha ↦ by
      change diagHom (a * b) = 0
      rw [map_mul, RingHom.mem_ker.mp ha, zero_mul]⟩
  have hmul3_zero : ∀ a b c : R₀, a ∈ J → b ∈ J → c ∈ J → a * b * c = 0 := by
    intro a b c ha hb hc
    have hstrict : ∀ u : R₀, u ∈ J → ∀ i j : Fin 3, j ≤ i → u.1 i j = 0 := fun u hu i j hji ↦ by
      have huM := Matrix.mem_constDiagUpperTriangularSubring.mp u.2
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact huM.1 hlt
      · exact (huM.2 _ 0).trans (RingHom.mem_ker.mp hu)
    have ha0 := hstrict a ha
    have hb0 := hstrict b hb
    have hc0 := hstrict c hc
    apply Subtype.ext
    refine Matrix.ext fun i l ↦ ?_
    change ((a.1 * b.1) * c.1) i l = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : j ≤ i
    · rw [ha0 i j hij, zero_mul, zero_mul]
    · by_cases hjk : k ≤ j
      · rw [hb0 j k hjk, mul_zero, zero_mul]
      · have hkl : l ≤ k := by omega
        rw [hc0 k l hkl, mul_zero]
  have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hJ_le_pr : J ≤ Ring.primeRadical R₀ := fun a ha ↦ by
    rw [Ring.mem_primeRadical_iff_isStronglyNilpotent, isStronglyNilpotent_iff]
    intro f hf0 hf
    obtain ⟨r₀, hr₀⟩ := Ring.isMSequence_iff.mp hf 0
    obtain ⟨r₁, hr₁⟩ := Ring.isMSequence_iff.mp hf 1
    have hf0J : f 0 ∈ J := hf0 ▸ ha
    have hf0r0 : f 0 * r₀ ∈ J := Ideal.IsTwoSided.mul_mem_of_left r₀ hf0J
    have hf0r1 : f 0 * r₁ ∈ J := Ideal.IsTwoSided.mul_mem_of_left r₁ hf0J
    refine ⟨2, ?_⟩
    rw [hr₁, hr₀]
    have heq : (f 0 * r₀ * f 0) * r₁ * (f 0 * r₀ * f 0) =
        (f 0 * r₀) * (f 0 * r₁) * (f 0 * r₀ * f 0) := by simp only [mul_assoc]
    rw [heq]
    exact hmul3_zero _ _ _ hf0r0 hf0r1 (J.mul_mem_right (f 0) hf0r0)
  have h2primal : Ring.IsTwoPrimal R₀ := ⟨fun {a} ha ↦ by
    apply hJ_le_pr
    rw [RingHom.mem_ker]
    obtain ⟨m, hm⟩ := ha.map diagHom
    rcases hz01 (diagHom a) with hd0 | hd1
    · exact hd0
    · exfalso; rw [hd1, one_pow] at hm; exact one_ne_zero hm⟩
  have hni : Ring.IsNI R₀ := Ring.isNI_of_isTwoPrimal R₀
  have hnr : IsNRRing R₀ := isNRRing_of_isNI
  have hpow3_of_mem : ∀ u ∈ J, IsNilpotent u := fun u hu ↦
    ⟨3, by rw [pow_succ, pow_two]; exact hmul3_zero u u u hu hu hu⟩
  have hloc : IsLocalRing R₀ := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
    rcases hz01 (diagHom a) with hd0 | hd1
    · exact Or.inr (hpow3_of_mem a hd0).isUnit_one_sub
    · left
      have h1a : 1 - a ∈ J := by rw [RingHom.mem_ker, map_sub, map_one, hd1, sub_self]
      simpa [sub_sub_cancel] using (hpow3_of_mem (1 - a) h1a).isUnit_one_sub
  have hab : Ring.IsIdempotentCentral R₀ := inferInstance
  have hJR₀_eq : Ring.jacobson R₀ = J := by
    ext a
    rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, RingHom.mem_ker]
    refine ⟨fun hnu ↦ ?_, fun ha0 hu ↦ ?_⟩
    · rcases hz01 (diagHom a) with hd0 | hd1
      · exact hd0
      · exfalso
        have h1a : 1 - a ∈ J := by rw [RingHom.mem_ker, map_sub, map_one, hd1, sub_self]
        exact hnu (by simpa [sub_sub_cancel] using (hpow3_of_mem (1 - a) h1a).isUnit_one_sub)
    · have hu_map : IsUnit (diagHom a) := hu.map diagHom
      rw [ha0] at hu_map
      exact not_isUnit_zero hu_map
  have hJR₀_nil : ∀ a ∈ Ring.jacobson R₀, IsNilpotent a := fun a ha ↦
    hpow3_of_mem a (hJR₀_eq ▸ ha)
  let eqvQuot : (R₀ ⧸ Ring.jacobson R₀) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hJR₀_eq).trans (RingHom.quotientKerEquivOfSurjective hdiag_surj)
  have hbool_quot : IsBooleanRing (R₀ ⧸ Ring.jacobson R₀) :=
    @isBooleanRing_of_ringEquiv _ _ _ _ isBooleanRing_zmod_two eqvQuot.symm
  have hgwnc3 : IsGWNCRing (Matrix (Fin 3) (Fin 3) R₀) :=
    (isGWNCRing_matrix_iff_of_isTwoPrimal (by decide : 3 ≤ 3)).mpr ⟨hbool_quot, hJR₀_nil⟩
  exact ⟨hnt, hnoncomm, hloc, h2primal, hni, hab, hnr, hgwnc3⟩

/-- Concrete nontrivial strongly regular ring witnesses for Corollary 2.48
(`isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing`): `ZMod 2 × ZMod 2` is a
nontrivial non-field strongly regular Boolean ring whose `3 × 3` matrix ring is GWNC, while
`ZMod 3` is a nontrivial strongly regular non-Boolean ring whose `3 × 3` matrix ring is not GWNC. -/
theorem nonvacuity_stronglyRegular_matrix_three :
    (Nontrivial (ZMod 2 × ZMod 2) ∧
      IsStronglyRegularRing (ZMod 2 × ZMod 2) ∧
      IsBooleanRing (ZMod 2 × ZMod 2) ∧
      IsGWNCRing (Matrix (Fin 3) (Fin 3) (ZMod 2 × ZMod 2))) ∧
    (Nontrivial (ZMod 3) ∧
      IsStronglyRegularRing (ZMod 3) ∧
      ¬ IsBooleanRing (ZMod 3) ∧
      ¬ IsGWNCRing (Matrix (Fin 3) (Fin 3) (ZMod 3))) := by
  have hnb3 : ¬ IsBooleanRing (ZMod 3) := fun hb ↦
    absurd (hb.isIdempotentElem 2) (by rw [IsIdempotentElem]; decide)
  exact ⟨⟨inferInstance, inferInstance, inferInstance,
      (isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing (by decide : 3 ≤ 3)).mpr
        inferInstance⟩,
    ⟨inferInstance, inferInstance, hnb3,
      mt (isGWNCRing_matrix_iff_isBooleanRing_of_isStronglyRegularRing (by decide : 3 ≤ 3)).mp
        hnb3⟩⟩

end NonVacuity

end Papers.arxiv_2407_10232

end

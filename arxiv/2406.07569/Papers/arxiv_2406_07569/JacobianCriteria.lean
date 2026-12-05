module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Etale.DifferentialOperator
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Papers.arxiv_2406_07569.EssentialSubalgebras
public import Papers.arxiv_2406_07569.JacobianSimplicity

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.SimpleRing.Congr
import Papers.arxiv_2406_07569.Localization
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field

/-!
# Jacobian Criteria of Regularity and Simplicity for Differential Operators

This module formalizes the Jacobian criterion of regularity, Theorem 1.3(3)
(`\label{CXA9Jul19}`(3)), and Theorem 1.1 (`\label{CX9Jul19}`) together with its smooth corollary
from V. V. Bavula, *$\Delta$-locally nilpotent algebras, their ideal structure and simplicity
criteria*, arXiv:2406.07569, in Lean under standard Lean axioms:

1. `liftDiffOpAlgHomOfFormallyEtale` lifts differential operators along any formally étale map
   $A \to B$ as a $K$-algebra homomorphism $\mathcal{D}(A) \to_K \mathcal{D}(B)$, and
   `isSimpleRing_diffOpSubalgebra_localizationAway` deduces simplicity of $\mathcal{D}(A_\Delta)$
   for every non-singular maximal-rank Jacobian minor $\Delta(\mathbf{i}, \mathbf{j}) \neq 0$.
2. `isRegularRing_iff_jacobianIdeal_eq_top` proves the Jacobian criterion of regularity: a domain
   $A$ of essentially finite type over a perfect field $K$ is regular iff its Jacobian ideal
   $\mathfrak{a}_r$ equals $A$.
3. `exists_jacobianIdeal_pow_le_of_ideal_ne_bot` (Theorem 1.3(3)) proves that every nonzero
   two-sided ideal $I$ of $\mathcal{D}(A)$ satisfies $\mathfrak{a}_r^i \subseteq I \cap A$ for
   some $i \ge 1$.
4. `isSimpleRing_diffOpSubalgebra_tfae_of_presentation` and
   `isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow` (Theorem 1.1) establish the
   simplicity criteria for $\mathcal{D}(A)$ in terms of powers of the Jacobian ideal and powers
   of non-singular Jacobian minors, followed by the smooth corollary
   `isSimpleRing_diffOpSubalgebra_of_isRegularRing`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569 (`main.tex` lines 1130–1139, 1163, 1707–1708).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

open scoped OreLocalization

/-! ### 1. Lifting differential operators along formally étale maps & $\mathcal{D}(A_\Delta)$ -/

section LiftAndLocalizationSimplicity

private noncomputable def liftDiffOpOfFormallyEtale {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] (P : diffOpSubalgebra K A) : diffOpSubalgebra K B :=
  let h := (mem_diffOpSubalgebra_iff K A).mp P.2
  ⟨(DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩ : Module.End K B),
    (mem_diffOpSubalgebra_iff K B).mpr
      ⟨h.choose, (DifferentialOperator.liftEndOfFormallyEtale B _).2⟩⟩

private lemma liftDiffOpOfFormallyEtale_eq_of_mem {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] {m : ℕ} {P : diffOpSubalgebra K A}
    (hm : (P : Module.End K A) ∈ diffOpFiltration K A m) :
    (liftDiffOpOfFormallyEtale (B := B) P : Module.End K B) =
      DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩ := by
  let h := (mem_diffOpSubalgebra_iff K A).mp P.2
  refine DifferentialOperator.ext_of_formallyUnramified (A := A) (m := max h.choose m)
    (TauCeti.differentialOperators_mono (le_max_left _ _)
      (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩).2)
    (TauCeti.differentialOperators_mono (le_max_right _ _)
      (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩).2) fun a ↦ ?_
  change (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩ : Module.End K B)
      (algebraMap A B a) =
    (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩ : Module.End K B) (algebraMap A B a)
  rw [DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
    DifferentialOperator.liftEndOfFormallyEtale_algebraMap]

private lemma eq_liftDiffOpOfFormallyEtale_of_mem {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] {m : ℕ} {P : diffOpSubalgebra K A}
    (hm : (P : Module.End K A) ∈ diffOpFiltration K A m) {D : diffOpSubalgebra K B}
    (hDm : (D : Module.End K B) ∈ diffOpFiltration K B m)
    (h : ∀ a : A, (D : Module.End K B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End K A) a)) :
    D = liftDiffOpOfFormallyEtale P := by
  apply Subtype.ext
  rw [liftDiffOpOfFormallyEtale_eq_of_mem hm]
  exact congrArg Subtype.val
    (DifferentialOperator.eq_liftEndOfFormallyEtale (B := B) ⟨P.1, hm⟩ (D := ⟨D.1, hDm⟩) h)

/-- Canonical $K$-algebra lift $\mathcal{D}(A) \to_K \mathcal{D}(B)$ of Grothendieck differential
operators along a formally étale morphism $A \to B$. -/
noncomputable def liftDiffOpAlgHomOfFormallyEtale {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] :
    diffOpSubalgebra K A →ₐ[K] diffOpSubalgebra K B where
  toFun := liftDiffOpOfFormallyEtale
  map_one' := (eq_liftDiffOpOfFormallyEtale_of_mem (P := (1 : diffOpSubalgebra K A))
    (SetLike.one_mem_graded _) (D := (1 : diffOpSubalgebra K B))
    (SetLike.one_mem_graded _) fun _ ↦ rfl).symm
  map_mul' P Q := by
    obtain ⟨m₁, hm₁⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
    obtain ⟨m₂, hm₂⟩ := (mem_diffOpSubalgebra_iff K A).mp Q.2
    have hLP : (liftDiffOpOfFormallyEtale (B := B) P : Module.End K B) ∈
        diffOpFiltration K B m₁ := by
      rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₁]
      exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    have hLQ : (liftDiffOpOfFormallyEtale (B := B) Q : Module.End K B) ∈
        diffOpFiltration K B m₂ := by
      rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₂]
      exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    refine (eq_liftDiffOpOfFormallyEtale_of_mem (P := P * Q) (SetLike.mul_mem_graded hm₁ hm₂)
      (D := liftDiffOpOfFormallyEtale P * liftDiffOpOfFormallyEtale Q)
      (SetLike.mul_mem_graded hLP hLQ) fun a ↦ ?_).symm
    change (liftDiffOpOfFormallyEtale (B := B) P : Module.End K B)
      ((liftDiffOpOfFormallyEtale (B := B) Q : Module.End K B) (algebraMap A B a)) =
      algebraMap A B (P.1 (Q.1 a))
    rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₁, liftDiffOpOfFormallyEtale_eq_of_mem hm₂,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap]
  map_zero' := (eq_liftDiffOpOfFormallyEtale_of_mem (m := 0) (P := (0 : diffOpSubalgebra K A))
    (zero_mem _) (D := (0 : diffOpSubalgebra K B)) (zero_mem _) fun _ ↦ by simp).symm
  map_add' P Q := by
    obtain ⟨m₁, hm₁⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
    obtain ⟨m₂, hm₂⟩ := (mem_diffOpSubalgebra_iff K A).mp Q.2
    have hm₁' := TauCeti.differentialOperators_mono (le_max_left m₁ m₂) hm₁
    have hm₂' := TauCeti.differentialOperators_mono (le_max_right m₁ m₂) hm₂
    have hLP : (liftDiffOpOfFormallyEtale (B := B) P : Module.End K B) ∈
        diffOpFiltration K B (max m₁ m₂) := by
      rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₁']
      exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    have hLQ : (liftDiffOpOfFormallyEtale (B := B) Q : Module.End K B) ∈
        diffOpFiltration K B (max m₁ m₂) := by
      rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₂']
      exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    refine (eq_liftDiffOpOfFormallyEtale_of_mem (P := P + Q) (add_mem hm₁' hm₂')
      (D := liftDiffOpOfFormallyEtale P + liftDiffOpOfFormallyEtale Q)
      (add_mem hLP hLQ) fun a ↦ ?_).symm
    change (liftDiffOpOfFormallyEtale (B := B) P : Module.End K B) (algebraMap A B a) +
        (liftDiffOpOfFormallyEtale (B := B) Q : Module.End K B) (algebraMap A B a) =
      algebraMap A B (P.1 a + Q.1 a)
    rw [liftDiffOpOfFormallyEtale_eq_of_mem hm₁', liftDiffOpOfFormallyEtale_eq_of_mem hm₂',
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap, map_add]
  commutes' k := (eq_liftDiffOpOfFormallyEtale_of_mem (m := 0)
    (P := algebraMap K (diffOpSubalgebra K A) k)
    (TauCeti.mem_differentialOperators_zero_iff.mpr fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one])
    (D := algebraMap K (diffOpSubalgebra K B) k)
    (TauCeti.mem_differentialOperators_zero_iff.mpr fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one])
    fun a ↦ by
      change k • algebraMap A B a = algebraMap A B (k • a)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A B]).symm

/-- Action of a formally étale lift of a differential operator on elements of `A`. -/
@[simp]
theorem liftDiffOpAlgHomOfFormallyEtale_apply_algebraMap {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] (P : diffOpSubalgebra K A) (a : A) :
    (liftDiffOpAlgHomOfFormallyEtale (B := B) P : Module.End K B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End K A) a) :=
  DifferentialOperator.liftEndOfFormallyEtale_algebraMap _ a

/-- The formally étale lift sends left multiplication by `a : A` to left multiplication by
`algebraMap A B a`. -/
@[simp]
theorem liftDiffOpAlgHomOfFormallyEtale_lmul {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]
    (a : A) :
    liftDiffOpAlgHomOfFormallyEtale
        (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra a) =
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B a) := by
  refine (eq_liftDiffOpOfFormallyEtale_of_mem (m := 0)
    (P := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra a)
    (diffOpFiltration_zero_eq_range_lmul (K := K) (A := A) ▸ ⟨a, rfl⟩)
    (D := diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B a))
    (diffOpFiltration_zero_eq_range_lmul (K := K) (A := B) ▸ ⟨algebraMap A B a, rfl⟩)
    fun x ↦ ?_).symm
  change algebraMap A B a * algebraMap A B x = algebraMap A B (a * x)
  rw [map_mul]

private lemma exists_nonzero_coeff_mem_of_isAlgebraic {R₀ B : Type*} [CommRing R₀] [Nontrivial R₀]
    [CommRing B] [IsDomain B] [Algebra R₀ B] {I₀ : Ideal B} {b : B} (hb : b ∈ I₀) (hb0 : b ≠ 0)
    (halg : IsAlgebraic R₀ b) : ∃ c₀ : R₀, c₀ ≠ 0 ∧ algebraMap R₀ B c₀ ∈ I₀ := by
  classical
  have hS : (∃ n : ℕ, ∃ p : Polynomial R₀, p ≠ 0 ∧ p.natDegree = n ∧ Polynomial.aeval b p = 0) := by
    obtain ⟨p, hp0, hpval⟩ := halg
    exact ⟨p.natDegree, p, hp0, rfl, hpval⟩
  let d := Nat.find hS
  obtain ⟨q, hq0, hqdeg, hqval⟩ := Nat.find_spec hS
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
    have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [hr, h, mul_zero])
    have hrval : Polynomial.aeval b r = 0 := by
      have hmul : b * Polynomial.aeval b r = 0 := by
        simpa [hr, map_mul, Polynomial.aeval_X] using hqval
      exact (mul_eq_zero.mp hmul).resolve_left hb0
    have hdeg_lt : r.natDegree < d := by
      have hdeg : q.natDegree = r.natDegree + 1 := by
        rw [hr, Polynomial.natDegree_X_mul hr0]
      omega
    exact Nat.find_min hS hdeg_lt ⟨r, hr0, rfl, hrval⟩
  refine ⟨q.coeff 0, hc0, ?_⟩
  have hsplit := Polynomial.X_mul_divX_add q
  have heval := congrArg (Polynomial.aeval b) hsplit
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqval] at heval
  have heq : algebraMap R₀ B (q.coeff 0) = (-Polynomial.aeval b q.divX) * b := by
    rw [neg_mul, mul_comm (Polynomial.aeval b q.divX) b]
    exact eq_neg_of_add_eq_zero_right heval
  rw [heq]
  exact I₀.mul_mem_left _ hb

/-- Simplicity of $\mathcal{D}(A_\Delta)$ for any non-singular maximal-rank Jacobian minor
$\Delta(\mathbf{i}, \mathbf{j}) \neq 0$ of an `EssFinitePresentation K A` over a perfect
field $K$. -/
theorem isSimpleRing_diffOpSubalgebra_localizationAway {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] (P : EssFinitePresentation K A)
    {i : Fin P.jacobiRank ↪o Fin P.m} {j : Fin P.jacobiRank ↪o Fin P.n}
    (hminor : P.jacobiMinor i j ≠ 0) :
    IsSimpleRing (diffOpSubalgebra K (Localization.Away (P.jacobiMinor i j))) := by
  classical
  let B := Localization.Away (P.jacobiMinor i j)
  let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
  let R₀ := MvPolynomial CoordIdx K
  let φ : R₀ →ₐ[K] B := MvPolynomial.aeval fun l : CoordIdx ↦ algebraMap A B (P.val l.1)
  let _ : Algebra R₀ B := φ.toAlgebra
  have _ : IsScalarTower K R₀ B := .of_algebraMap_eq fun k ↦ by
    change algebraMap K B k = φ (algebraMap K R₀ k)
    simp [φ]
  have _ : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  obtain ⟨_, _, hB_et, hB_alg⟩ := localizationAway_chart_properties P hminor
  have _ : Algebra.FormallyEtale R₀ B := hB_et
  let ιB := diffOpSubalgebraMap (K := K) (A := B) range_lmul_le_diffOpSubalgebra
  let ι₀ := diffOpSubalgebraMap (K := K) (A := R₀) range_lmul_le_diffOpSubalgebra
  have _ : Nontrivial (diffOpSubalgebra K B) :=
    ⟨⟨ιB 0, ιB 1, fun h ↦ zero_ne_one (diffOpSubalgebraMap_injective _ h)⟩⟩
  rw [isSimpleRing_iff]
  refine ⟨fun I ↦ ?_⟩
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Or.inl rfl
  · right
    let I₀ : Ideal B := (I.comap ιB.toRingHom).asIdeal
    have hI₀_ne : I₀ ≠ ⊥ := (diffOp_ideal_zero_ne_bot hI).1
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_ne
    have hb_alg : IsAlgebraic R₀ b := by
      obtain ⟨p, hp0, hpval⟩ := hB_alg.isAlgebraic (algebraMap B (FractionRing B) b)
      refine ⟨p, hp0, IsFractionRing.injective B (FractionRing B) ?_⟩
      rw [map_zero]
      have hcomm : algebraMap B (FractionRing B) (Polynomial.aeval b p) =
          Polynomial.aeval (algebraMap B (FractionRing B) b) p := by
        simpa using (Polynomial.aeval_algHom_apply
          (IsScalarTower.toAlgHom R₀ B (FractionRing B)) b p).symm
      rw [hcomm, hpval]
    obtain ⟨c₀, hc0, hc0_mem⟩ := exists_nonzero_coeff_mem_of_isAlgebraic hb hb0 hb_alg
    let ψ : diffOpSubalgebra K R₀ →ₐ[K] diffOpSubalgebra K B :=
      liftDiffOpAlgHomOfFormallyEtale
    let J : TwoSidedIdeal (diffOpSubalgebra K R₀) := I.comap ψ.toRingHom
    have hJ_ne : J ≠ ⊥ := by
      intro hbot
      have hmem : ι₀ c₀ ∈ J := by
        rw [TwoSidedIdeal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change ψ (ι₀ c₀) ∈ I
        rw [show ψ (ι₀ c₀) = ιB (algebraMap R₀ B c₀) from liftDiffOpAlgHomOfFormallyEtale_lmul c₀]
        rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hc0_mem
      have h0 : ι₀ c₀ = 0 := (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
      exact hc0 (diffOpSubalgebraMap_injective _ (h0.trans (map_zero ι₀).symm))
    have hsimp₀ : IsSimpleRing (diffOpSubalgebra K R₀) :=
      isSimpleRing_diffOpSubalgebra_mvPolynomial K CoordIdx
    have hJ_top : J = ⊤ :=
      ((isSimpleRing_iff _).mp hsimp₀).eq_bot_or_eq_top J |>.resolve_left hJ_ne
    have h1_J : (1 : diffOpSubalgebra K R₀) ∈ J := hJ_top ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_comap, map_one] at h1_J
    exact (TwoSidedIdeal.one_mem_iff _).mp h1_J

end LiftAndLocalizationSimplicity

/-! ### 2. Jacobian criterion of regularity -/

section JacobianRegularityCriterion

private lemma finrank_kaehler_eq_fractionRing_of_free {K R : Type*} [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] [Module.Free R Ω[R⁄K]] [Module.Finite R Ω[R⁄K]] :
    Module.finrank R Ω[R⁄K] = Module.finrank (FractionRing R) Ω[FractionRing R⁄K] := by
  let Q := FractionRing R
  have _ : Algebra.FormallyEtale R Q :=
    .of_isLocalization (M := nonZeroDivisors R) (Rₘ := Q)
  let b := Module.Free.chooseBasis R Ω[R⁄K]
  let bQ := (b.baseChange Q).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R Q)
  rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis bQ]

/-- **Jacobian criterion of regularity**: an integral domain $A$ of essentially finite type over a
perfect field $K$ is a regular ring if and only if its Jacobian ideal $\mathfrak{a}_r$ equals
$A$. -/
theorem isRegularRing_iff_jacobianIdeal_eq_top (K A : Type*) [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    IsRegularRing A ↔ jacobianIdeal K A = ⊤ := by
  have _ : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  constructor
  · intro hreg
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (jacobianIdeal K A) hne
    let Aₘ := Localization.AtPrime m
    have _ : IsDomain Aₘ := IsLocalization.isDomain_of_le_nonZeroDivisors Aₘ
      m.primeCompl_le_nonZeroDivisors
    have _ : Algebra.EssFiniteType K Aₘ := by
      have _ : Algebra.EssFiniteType A Aₘ := .of_isLocalization Aₘ m.primeCompl
      exact .comp K A Aₘ
    have _ : IsRegularLocalRing Aₘ := (isRegularRing_iff.mp hreg) m
    have _ : Algebra.FormallySmooth K (IsLocalRing.ResidueField Aₘ) :=
      TauCeti.formallySmooth_of_perfectField
    have _ : Algebra.FormallySmooth K Aₘ := TauCeti.formallySmooth_of_isRegularLocalRing
    have _ : Module.Projective Aₘ Ω[Aₘ⁄K] := inferInstance
    have _ : Module.Finite Aₘ Ω[Aₘ⁄K] := inferInstance
    have _ : Module.Free Aₘ Ω[Aₘ⁄K] := Module.free_of_flat_of_isLocalRing
    have hjac_top : jacobianIdeal K Aₘ = ⊤ := by
      rw [jacobianIdeal_def, TauCeti.fittingIdeal_eq_top_iff_finrank_le]
      exact (finrank_kaehler_eq_fractionRing_of_free (K := K) (R := Aₘ)).le
    have hmap_top : (jacobianIdeal K A).map (algebraMap A Aₘ) = ⊤ := by
      rw [← jacobianIdeal_eq_map_of_isLocalization K A Aₘ m.primeCompl
        m.primeCompl_le_nonZeroDivisors]
      exact hjac_top
    have hm_top : m.map (algebraMap A Aₘ) = ⊤ :=
      eq_top_iff.mpr (hmap_top ▸ Ideal.map_mono hle)
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at hm_top
    exact IsLocalRing.maximalIdeal.isMaximal Aₘ |>.ne_top hm_top
  · intro htop
    rw [isRegularRing_iff]
    intro q hq
    let P := EssFinitePresentation.ofEssFiniteType K A
    have hspan : Ideal.span {Δ : A | ∃ i ∈ P.nonSingularRows, ∃ j ∈ P.nonSingularCols,
        P.jacobiMinor i j = Δ} = ⊤ :=
      (span_nonSingular_jacobiMinor_eq_jacobianIdeal P).trans htop
    have hex : ∃ i ∈ P.nonSingularRows, ∃ j ∈ P.nonSingularCols, P.jacobiMinor i j ∉ q := by
      by_contra! hall
      have hle : (⊤ : Ideal A) ≤ q := by
        rw [← hspan, Ideal.span_le]
        rintro _ ⟨i, hi, j, hj, rfl⟩
        exact hall i hi j hj
      exact hq.ne_top (top_le_iff.mp hle)
    obtain ⟨i, hi, j, hj, hnotq⟩ := hex
    have hminor : P.jacobiMinor i j ≠ 0 := (jacobiMinor_ne_zero_iff P i j).mpr ⟨hi, hj⟩
    let Δ := P.jacobiMinor i j
    let B := Localization.Away Δ
    have _ : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
    have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers Δ) B ‹_›
    have hregB : IsRegularRing B := (localizationAway_chart_properties P hminor).1
    have hdisj : Disjoint (Submonoid.powers Δ : Set A) (q : Set A) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ hmem
      exact hnotq (hq.mem_of_pow_mem k hmem)
    let qB : Ideal B := q.map (algebraMap A B)
    have _ : qB.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Δ) B q hq hdisj
    have hcomap : qB.comap (algebraMap A B) = q :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Δ) B hq hdisj
    have _ : IsRegularLocalRing (Localization.AtPrime qB) :=
      (isRegularRing_iff.mp hregB) qB
    have hpc : (qB.comap (algebraMap A B)).primeCompl = q.primeCompl := by
      ext x
      simp [Ideal.mem_primeCompl_iff, hcomap]
    have _ : IsLocalization q.primeCompl (Localization.AtPrime qB) := by
      rw [← hpc]
      exact IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers Δ) qB
    let e : Localization.AtPrime qB ≃ₐ[A] Localization.AtPrime q :=
      IsLocalization.algEquiv q.primeCompl (Localization.AtPrime qB) (Localization.AtPrime q)
    exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

end JacobianRegularityCriterion

/-! ### 3. Theorem 1.3(3): Nonzero ideals of $\mathcal{D}(A)$ contain a power of $\mathfrak{a}_r$ -/

section IdealPowerInclusion

private lemma adLeft_pow_subalg_eq_zero {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {S : Submonoid A} {g : diffOpSubalgebra K A} (hg : g ∈ diffOpSubmonoid K A S)
    (P : diffOpSubalgebra K A) : ∃ n : ℕ, (adLeft g ^ n) P = 0 := by
  obtain ⟨s, _, rfl⟩ := (mem_subalgSubmonoid_iff range_lmul_le_diffOpSubalgebra).mp hg
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
  have hcoe : ∀ (x Q : diffOpSubalgebra K A) (n : ℕ),
      ((adLeft x ^ n) Q : Module.End K A) = (adLeft (x : Module.End K A) ^ n) Q.1 := by
    intro x Q n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' (adLeft x), mul_apply_eq_comp, adLeft_apply, Subalgebra.coe_sub,
        Subalgebra.coe_mul, Subalgebra.coe_mul, ih,
        pow_succ' (adLeft (x : Module.End K A)), mul_apply_eq_comp, adLeft_apply]
  have had_filt : ∀ (k : ℕ) (Q : Module.End K A),
      Q ∈ diffOpFiltration K A k → (adLeft (Algebra.lmul K A s) ^ (k + 1)) Q = 0 := by
    intro k
    induction k with
    | zero =>
      intro Q hQ
      rw [pow_one, adLeft_apply]
      ext x
      have h0 := TauCeti.mem_differentialOperators_zero_iff.mp hQ s x
      simp only [smul_eq_mul] at h0
      simp [h0]
    | succ k ih =>
      intro Q hQ
      rw [pow_succ, mul_apply_eq_comp]
      have hcomm : adLeft (Algebra.lmul K A s) Q = -TauCeti.smulCommutator K s Q := by
        ext x
        simp [adLeft_apply, TauCeti.smulCommutator_apply_apply, smul_eq_mul]
      rw [hcomm]
      exact ih _ (neg_mem (TauCeti.smulCommutator_mem_differentialOperators hQ s))
  refine ⟨i + 1, Subtype.ext ?_⟩
  rw [hcoe]
  change (adLeft (diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra s :
    Module.End K A) ^ (i + 1)) P.1 = 0
  rw [coe_diffOpSubalgebraMap_apply]
  exact had_filt i P.1 hi

/-- For an integral domain $A$ of essentially finite type over a perfect field $K$ and any nonzero
two-sided ideal $I$ of $\mathcal{D}(A)$, there exists $i \ge 1$ such that
$\mathfrak{a}_r^i \subseteq I \cap A$. -/
theorem exists_jacobianIdeal_pow_le_of_ideal_ne_bot {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    {I : TwoSidedIdeal (diffOpSubalgebra K A)} (hI : I ≠ ⊥) :
    ∃ i ≥ 1, jacobianIdeal K A ^ i ≤
      (I.comap (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra).toRingHom).asIdeal := by
  classical
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let I₀ : Ideal A := (I.comap ι.toRingHom).asIdeal
  let P := EssFinitePresentation.ofEssFiniteType K A
  have hle_rad : jacobianIdeal K A ≤ I₀.radical := by
    rw [← span_nonSingular_jacobiMinor_eq_jacobianIdeal P, Ideal.span_le]
    rintro _ ⟨i, hi, j, hj, rfl⟩
    have hminor : P.jacobiMinor i j ≠ 0 := (jacobiMinor_ne_zero_iff P i j).mpr ⟨hi, hj⟩
    let Δ := P.jacobiMinor i j
    let S : Submonoid A := Submonoid.powers Δ
    have hS : S ≤ nonZeroDivisors A := by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hminor)
    let S_D : Submonoid (diffOpSubalgebra K A) := diffOpSubmonoid K A S
    let _ : OreLocalization.OreSet S_D :=
      oreSetSubalgSubmonoid range_lmul_le_diffOpSubalgebra le_rfl hS
    let e : (diffOpSubalgebra K A)[S_D⁻¹] ≃ₐ[K] diffOpSubalgebra K (Localization.Away Δ) :=
      diffOpOreAlgEquiv (Localization.Away Δ) S hS
    have hsimpB : IsSimpleRing (diffOpSubalgebra K (Localization.Away Δ)) :=
      isSimpleRing_diffOpSubalgebra_localizationAway P hminor
    have hsimpOre : IsSimpleRing (diffOpSubalgebra K A)[S_D⁻¹] :=
      IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hsimpB
    have hSG : S_D = Submonoid.closure (S_D : Set (diffOpSubalgebra K A)) :=
      (Submonoid.closure_eq S_D).symm
    have had : ∀ g ∈ (S_D : Set (diffOpSubalgebra K A)), ∀ r : diffOpSubalgebra K A,
        ∃ n : ℕ, (adLeft g ^ n) r = 0 := fun g hg r ↦ adLeft_pow_subalg_eq_zero hg r
    let J : TwoSidedIdeal (diffOpSubalgebra K A)[S_D⁻¹] := locTwoSidedIdeal hSG had I
    have hJ_ne : J ≠ ⊥ := by
      intro hbot
      have hex : ∃ x : diffOpSubalgebra K A, x ∈ I ∧ x ≠ 0 := by
        by_contra! h
        apply hI
        rw [eq_bot_iff]
        intro x hx
        exact (TwoSidedIdeal.mem_bot _).mpr (h x hx)
      obtain ⟨x, hxI, hx0⟩ := hex
      have hmem : (x /ₒ (1 : S_D) : (diffOpSubalgebra K A)[S_D⁻¹]) ∈ J :=
        (mem_locTwoSidedIdeal_iff hSG had).mpr ⟨x, 1, hxI, rfl⟩
      have hzero : (x /ₒ (1 : S_D) : (diffOpSubalgebra K A)[S_D⁻¹]) = 0 :=
        (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
      have hinj : Function.Injective (numeratorAlgHom K S_D) :=
        numeratorAlgHom_injective_of_bot
          (isLeftDenominatorSetWith_bot_subalgSubmonoid range_lmul_le_diffOpSubalgebra le_rfl hS)
      exact hx0 (hinj ((numeratorAlgHom_apply K S_D x).trans (hzero.trans (map_zero _).symm)))
    have hJ_top : J = ⊤ :=
      ((isSimpleRing_iff _).mp hsimpOre).eq_bot_or_eq_top J |>.resolve_left hJ_ne
    obtain ⟨t, htS, htI⟩ := (locTwoSidedIdeal_eq_top_iff hSG had).mp hJ_top
    obtain ⟨s, ⟨k, rfl⟩, rfl⟩ := (mem_subalgSubmonoid_iff range_lmul_le_diffOpSubalgebra).mp htS
    exact ⟨k, by rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]⟩
  have _ : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)
  refine ⟨max m 1, le_max_right m 1, le_trans (Ideal.pow_le_pow_right (le_max_left m 1)) hm⟩

end IdealPowerInclusion

/-! ### 4. Theorem 1.1: Simplicity criteria for $\mathcal{D}(A)$ and smooth corollary -/

section SimplicityCriteria

/-- Jacobian simplicity criterion for an explicit presentation `P : EssFinitePresentation K A`:
equivalence of simplicity of $\mathcal{D}(A)$, generation of $\mathcal{D}(A)$ by every positive
power of the Jacobian ideal $\mathfrak{a}_r$, and generation of $\mathcal{D}(A)$ by every positive
power of every non-singular Jacobian minor $\Delta(\mathbf{i}, \mathbf{j})$. -/
theorem isSimpleRing_diffOpSubalgebra_tfae_of_presentation {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    (P : EssFinitePresentation K A) :
    List.TFAE
      [IsSimpleRing (diffOpSubalgebra K A),
       ∀ i ≥ 1, TwoSidedIdeal.span
         ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
           ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤,
       ∀ k ≥ 1, ∀ i ∈ P.nonSingularRows, ∀ j ∈ P.nonSingularCols,
         TwoSidedIdeal.span
           {diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra
             (P.jacobiMinor i j ^ k)} = ⊤] := by
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  tfae_have 1 → 3 := by
    intro hsimp k _ i hi j hj
    have hminor : P.jacobiMinor i j ≠ 0 := (jacobiMinor_ne_zero_iff P i j).mpr ⟨hi, hj⟩
    have hne : TwoSidedIdeal.span {ι (P.jacobiMinor i j ^ k)} ≠ ⊥ := by
      intro hbot
      have h0 : ι (P.jacobiMinor i j ^ k) = 0 :=
        (TwoSidedIdeal.mem_bot _).mp (hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton _))
      exact pow_ne_zero k hminor (diffOpSubalgebraMap_injective _ (h0.trans (map_zero ι).symm))
    exact ((isSimpleRing_iff _).mp hsimp).eq_bot_or_eq_top _ |>.resolve_left hne
  tfae_have 3 → 2 := by
    intro h3 m hm
    obtain ⟨i, hi⟩ := nonSingularRows_nonempty P
    obtain ⟨j, hj⟩ := nonSingularCols_nonempty P
    have hmem : P.jacobiMinor i j ∈ jacobianIdeal K A := by
      rw [← span_nonSingular_jacobiMinor_eq_jacobianIdeal P]
      exact Ideal.subset_span ⟨i, hi, j, hj, rfl⟩
    have hpow : P.jacobiMinor i j ^ m ∈ jacobianIdeal K A ^ m := Ideal.pow_mem_pow hmem m
    have hle : TwoSidedIdeal.span {ι (P.jacobiMinor i j ^ m)} ≤
        TwoSidedIdeal.span (ι '' ((jacobianIdeal K A ^ m : Ideal A) : Set A)) :=
      TwoSidedIdeal.span_mono (Set.singleton_subset_iff.mpr ⟨P.jacobiMinor i j ^ m, hpow, rfl⟩)
    exact eq_top_iff.mpr (h3 m hm i hi j hj ▸ hle)
  tfae_have 2 → 1 := by
    intro h2
    have _ : Nontrivial (diffOpSubalgebra K A) :=
      ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one (diffOpSubalgebraMap_injective _ h)⟩⟩
    rw [isSimpleRing_iff]
    refine ⟨fun I ↦ ?_⟩
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact Or.inl rfl
    · right
      obtain ⟨i, hi, hle⟩ := exists_jacobianIdeal_pow_le_of_ideal_ne_bot hI
      have hsub : TwoSidedIdeal.span (ι '' ((jacobianIdeal K A ^ i : Ideal A) : Set A)) ≤ I := by
        rw [TwoSidedIdeal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        have ha' := hle ha
        rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at ha'
      exact eq_top_iff.mpr (h2 i hi ▸ hsub)
  tfae_finish

/-- Intrinsic Jacobian simplicity criterion: for an integral domain $A$ of essentially finite type
over a perfect field $K$, $\mathcal{D}(A)$ is simple if and only if every positive power of the
Jacobian ideal $\mathfrak{a}_r$ generates $\mathcal{D}(A)$ as a two-sided ideal. -/
theorem isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow {K A : Type*} [Field K]
    [PerfectField K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    IsSimpleRing (diffOpSubalgebra K A) ↔
      ∀ i ≥ 1, TwoSidedIdeal.span
        ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
          ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤ :=
  (isSimpleRing_diffOpSubalgebra_tfae_of_presentation
    (EssFinitePresentation.ofEssFiniteType K A)).out 1 2

/-- Smooth simplicity corollary: if an integral domain $A$ of essentially finite type over a
perfect field $K$ is regular, then $\mathcal{D}(A)$ is a simple ring. -/
theorem isSimpleRing_diffOpSubalgebra_of_isRegularRing {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] (hreg : IsRegularRing A) :
    IsSimpleRing (diffOpSubalgebra K A) := by
  rw [isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow]
  intro i _
  have htop : jacobianIdeal K A = ⊤ := (isRegularRing_iff_jacobianIdeal_eq_top K A).mp hreg
  have h1 : (1 : A) ∈ jacobianIdeal K A ^ i := by
    rw [htop, Ideal.top_pow]
    exact Submodule.mem_top
  refine (TwoSidedIdeal.one_mem_iff _).mp ?_
  rw [← map_one (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra)]
  exact TwoSidedIdeal.subset_span ⟨1, h1, rfl⟩

end SimplicityCriteria

end Papers.arxiv_2406_07569

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Defs

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Solvable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Killing.DualBasis
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule
import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Quotient
import Mathlib.Tactic.Abel

/-!
# Levi Splitting onto Killing and Simple Lie Algebras

This module formalizes Figueroa-O'Farrill and Stanciu's Levi splitting lemma for surjections onto
Lie algebras with nondegenerate Killing form (and simple Lie algebras) over a field of
characteristic zero, together with the minimal-ideal dichotomy (`IsSimple` vs. 1-dimensional
abelian) used in the double-extension classification of `arXiv:2409.04546`.

## Main results

- `Papers.arxiv_2409_04546.isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top`:
  a nontrivial Lie algebra with no proper nonzero ideals is either simple or one-dimensional
  abelian.
- `Papers.arxiv_2409_04546.exists_lieHom_section_of_isKilling`: every surjective Lie algebra
  homomorphism onto a Lie algebra with nondegenerate Killing form over a characteristic-zero field
  admits a Lie algebra homomorphism section.
- `Papers.arxiv_2409_04546.exists_lieHom_section_of_isSimple`: specialization to a surjective
  homomorphism onto a simple Lie algebra.

## Proof status

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- Figueroa-O'Farrill and Stanciu (1996), Appendix A, Proposition A.1, cited as
  `[Figueroa, Prop. A.1]` in `main.tex`.
- Minimal-ideal dichotomy used in the inductive structure theory of `arXiv:2409.04546`.
-/

public section

namespace Papers.arxiv_2409_04546

open LieAlgebra LieModule Module
open scoped TensorProduct

/-! ### Minimal-ideal dichotomy -/

/-- A nontrivial Lie algebra whose only ideals are `⊥` and `⊤` is either simple or
one-dimensional abelian. -/
theorem isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top
    {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S] [Nontrivial S]
    (hmin : ∀ J : LieIdeal K S, J = ⊥ ∨ J = ⊤) :
    LieAlgebra.IsSimple K S ∨ (IsLieAbelian S ∧ Module.finrank K S = 1) := by
  by_cases hAb : IsLieAbelian S
  · right
    refine ⟨hAb, ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have h0 : ∀ a b : S, ⁅a, b⁆ = 0 := fun a b ↦ trivial_lie_zero S S a b
    let J : LieIdeal K S :=
      { Submodule.span K ({x} : Set S) with
        lie_mem := fun {a b} _ ↦ by
          rw [h0 a b]
          exact Submodule.zero_mem _ }
    have hJne : J ≠ ⊥ := by
      intro hbot
      have hxJ : x ∈ J := Submodule.mem_span_singleton_self x
      rw [hbot] at hxJ
      exact hx hxJ
    have hJtop : J = ⊤ := (hmin J).resolve_left hJne
    have hspan : (⊤ : Submodule K S) = Submodule.span K ({x} : Set S) :=
      congrArg (LieSubmodule.toSubmodule (R := K) (L := S) (M := S)) hJtop.symm
    rw [← finrank_top K S, hspan, finrank_span_singleton hx]
  · left
    have hne : (⊥ : LieIdeal K S) ≠ ⊤ := by
      intro hbot
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      have hxmem : x ∈ (⊥ : LieIdeal K S) := by
        rw [hbot]
        exact LieSubmodule.mem_top x
      exact hx hxmem
    have : Nontrivial (LieIdeal K S) := ⟨⟨⊥, ⊤, hne⟩⟩
    have : IsSimpleOrder (LieIdeal K S) := ⟨hmin⟩
    exact (LieAlgebra.isSimple_iff_of_not_isLieAbelian K S hAb).mp inferInstance

/-! ### Auxiliary lemmas for Levi splitting -/

/-- Any nonzero Lie ideal in a finite-dimensional Lie algebra contains a minimal nonzero Lie
ideal. -/
private theorem exists_minimal_lieIdeal_le {K P : Type*} [Field K] [LieRing P] [LieAlgebra K P]
    [FiniteDimensional K P] {J₀ : LieIdeal K P} (hJ₀ : J₀ ≠ ⊥) :
    ∃ I : LieIdeal K P, I ≤ J₀ ∧ I ≠ ⊥ ∧ ∀ J : LieIdeal K P, J ≤ I → J = ⊥ ∨ J = I := by
  classical
  have hex : ∃ n : ℕ, ∃ I : LieIdeal K P, I ≤ J₀ ∧ I ≠ ⊥ ∧ Module.finrank K I = n :=
    ⟨Module.finrank K J₀, J₀, le_rfl, hJ₀, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨I, hIle, hIne, hIdim⟩ := Nat.find_spec hex
  refine ⟨I, hIle, hIne, fun J hJI ↦ ?_⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · right
    have hle : Module.finrank K J ≤ Module.finrank K I :=
      Submodule.finrank_mono ((LieSubmodule.toSubmodule_le_toSubmodule _ _).mpr hJI)
    have hnotlt : ¬ Module.finrank K J < n₀ :=
      fun hlt ↦ Nat.find_min hex hlt ⟨J, hJI.trans hIle, hJbot, rfl⟩
    have heq : Module.finrank K J = Module.finrank K I := by omega
    exact (LieSubmodule.toSubmodule_inj J I).mp
      (Submodule.eq_of_le_of_finrank_eq
        ((LieSubmodule.toSubmodule_le_toSubmodule _ _).mpr hJI) heq)

/-- A Lie subalgebra complementary to `I ≤ π.ker` lifts a section `χ₀ : S →ₗ⁅K⁆ P ⧸ I` of the
factored surjection `I.liftQ π hI` to a section `S →ₗ⁅K⁆ P` of `π`. -/
private theorem exists_section_of_isCompl {K P S : Type*} [Field K] [LieRing P] [LieAlgebra K P]
    [LieRing S] [LieAlgebra K S] (π : P →ₗ⁅K⁆ S) {I : LieIdeal K P} (hI : I ≤ π.ker)
    (χ₀ : S →ₗ⁅K⁆ P ⧸ I) (hχ₀ : ∀ x : S, I.liftQ π hI (χ₀ x) = x)
    (L' : LieSubalgebra K P) (hcompl : IsCompl I.toSubmodule L'.toSubmodule) :
    ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x := by
  let e : (P ⧸ I) ≃ₗ⁅K⁆ L' := I.quotientEquivOfIsCompl L' hcompl
  refine ⟨L'.incl.comp (e.toLieHom.comp χ₀), fun x ↦ ?_⟩
  have hmk : I.mkQ ((e (χ₀ x) : L') : P) = χ₀ x := by
    have hsymm : e.symm (e (χ₀ x)) = χ₀ x := e.symm_apply_apply (χ₀ x)
    rwa [LieIdeal.quotientEquivOfIsCompl_symm_apply] at hsymm
  calc
    π (L'.incl (e (χ₀ x))) = I.liftQ π hI (I.mkQ ((e (χ₀ x) : L') : P)) := by
      rw [LieSubalgebra.coe_incl, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
    _ = I.liftQ π hI (χ₀ x) := by rw [hmk]
    _ = x := hχ₀ x

/-- Subcase 1 of Proposition A.1: if the minimal nonzero ideal `I ≤ π.ker` is non-abelian, then
its Killing orthogonal complement `I.killingCompl` is a complementary ideal in `P`. -/
private theorem section_of_nonabelian_minimal_ideal {K P S : Type*} [Field K] [CharZero K]
    [LieRing P] [LieAlgebra K P] [FiniteDimensional K P] [LieRing S] [LieAlgebra K S]
    (π : P →ₗ⁅K⁆ S) {I : LieIdeal K P} (hI : I ≤ π.ker) (hIne : I ≠ ⊥)
    (hImin : ∀ J : LieIdeal K P, J ≤ I → J = ⊥ ∨ J = I)
    (hnotab : ¬ IsLieAbelian I) (χ₀ : S →ₗ⁅K⁆ P ⧸ I)
    (hχ₀ : ∀ x : S, I.liftQ π hI (χ₀ x) = x) :
    ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x := by
  have hder_ne : ⁅I, I⁆ ≠ ⊥ := by
    rwa [ne_eq, ← LieSubmodule.lie_abelian_iff_lie_self_eq_bot]
  have hder_eq : ⁅I, I⁆ = I :=
    (hImin ⁅I, I⁆ (LieSubmodule.lie_le_left I I)).resolve_left hder_ne
  have hdisj : Disjoint I.toSubmodule (I.killingCompl).toSubmodule := by
    rw [LieSubmodule.disjoint_toSubmodule, disjoint_iff]
    refine (hImin (I ⊓ I.killingCompl) inf_le_left).resolve_right fun heq ↦ ?_
    have hle : I ≤ I.killingCompl := inf_eq_left.mp heq
    have hsolv : IsSolvable I := by
      refine LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero I fun x hx y hy ↦ ?_
      have hyI : y ∈ I := LieSubmodule.lie_le_left I I hy
      have hykc : y ∈ I.killingCompl := hle hyI
      exact (LieIdeal.mem_killingCompl K P I).mp hykc x hx
    have hder_const : ∀ k : ℕ, derivedSeriesOfIdeal K P k I = I := by
      intro k
      induction k with
      | zero => rw [derivedSeriesOfIdeal_zero]
      | succ k ih => rw [derivedSeriesOfIdeal_succ, ih, hder_eq]
    obtain ⟨k, hk⟩ := IsSolvable.solvable K I
    rw [LieIdeal.derivedSeries_eq_bot_iff, hder_const k] at hk
    exact hIne hk
  have hcompl : IsCompl I.toSubmodule (I.killingCompl : LieSubalgebra K P).toSubmodule := by
    rw [LieIdeal.toLieSubalgebra_toSubmodule, LieIdeal.toSubmodule_killingCompl]
    exact (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
      (LieModule.traceForm_isSymm K P P).isRefl).mpr (by simpa using hdisj)
  exact exists_section_of_isCompl π hI χ₀ hχ₀ (I.killingCompl : LieSubalgebra K P) hcompl

/-- The base change of the Casimir operator on `M` equals the Casimir operator of the base-changed
representation on `A ⊗[K] M`. -/
private theorem casimir_baseChange_eq_representation {K L M A : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [Field A] [Algebra K A]
    [IsKilling A (A ⊗[K] L)] [FiniteDimensional A (A ⊗[K] L)] :
    (TauCeti.UniversalEnvelopingAlgebra.representation K L M
        (TauCeti.casimirElement K L)).baseChange A =
      TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
        (TauCeti.casimirElement A (A ⊗[K] L)) := by
  let b := Module.finBasis K L
  let bA := b.baseChange A
  have hdual_fun :
      (TauCeti.killingDualBasis bA : Fin (finrank K L) → A ⊗[K] L) =
        fun i ↦ (1 : A) ⊗ₜ[K] TauCeti.killingDualBasis b i := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff (IsKilling.killingForm_nondegenerate A (A ⊗[K] L))]
    intro i j
    have hform : killingForm A (A ⊗[K] L) = (killingForm K L).baseChange A :=
      LieModule.traceForm_baseChange K L L A
    rw [hform, Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, one_mul,
      LinearMap.BilinForm.apply_dualBasis_left]
    split_ifs <;> simp
  have hdual : ∀ i, TauCeti.killingDualBasis bA i = (1 : A) ⊗ₜ[K] TauCeti.killingDualBasis b i :=
    fun i ↦ congrFun hdual_fun i
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearMap.baseChange_tmul,
      TauCeti.casimirElement_eq_sum (K := K) (L := L) b,
      TauCeti.casimirElement_eq_sum (K := A) (L := A ⊗[K] L) bA]
    simp only [map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι, LieModule.toEnd_apply_apply]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdual i, Module.Basis.baseChange_apply,
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over any field of characteristic zero, the Casimir operator on a finite-dimensional nontrivial
irreducible module over a Killing Lie algebra is injective. -/
private theorem casimir_injective_of_isIrreducible_of_not_isTrivial {K L M : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
    [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [LieModule.IsIrreducible K L M] (hact : ¬ LieModule.IsTrivial L M) :
    Function.Injective
      (TauCeti.UniversalEnvelopingAlgebra.representation K L M (TauCeti.casimirElement K L)) := by
  let A := AlgebraicClosure K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).2 inferInstance
  have : FiniteDimensional A (A ⊗[K] L) := TauCeti.finite_of_isKilling
  have : FiniteDimensional A (A ⊗[K] M) :=
    Module.Finite.of_basis ((Module.finBasis K M).baseChange A)
  have htriv_M : LieModule.maxTrivSubmodule K L M = ⊥ := by
    by_contra hne
    have : Nontrivial (maxTrivSubmodule K L M) :=
      Submodule.nontrivial_iff_ne_bot.mpr ((LieSubmodule.toSubmodule_eq_bot _).not.mpr hne)
    exact hact ((LieModule.isTrivial_iff_max_triv_eq_top K L M).mpr
      (LieSubmodule.eq_top_of_isIrreducible K L M (maxTrivSubmodule K L M)))
  have htriv_MA : LieModule.maxTrivSubmodule A (A ⊗[K] L) (A ⊗[K] M) = ⊥ := by
    rw [LieModule.maxTrivSubmodule_baseChange, htriv_M, LieSubmodule.baseChange_bot]
  obtain ⟨k, N, hInt, hIrr⟩ :=
    TauCeti.exists_isInternal_isIrreducible_of_isKilling A (A ⊗[K] L) (A ⊗[K] M)
  have hN_nontriv : ∀ i, ¬ LieModule.IsTrivial (A ⊗[K] L) (N i) := by
    intro i htriv
    have : Nontrivial (N i) := LieModule.nontrivial_of_isIrreducible A (A ⊗[K] L) (N i)
    obtain ⟨v, hv⟩ := exists_ne (0 : N i)
    have hmem : (v : A ⊗[K] M) ∈ LieModule.maxTrivSubmodule A (A ⊗[K] L) (A ⊗[K] M) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      have h0 := congrArg (Subtype.val : N i → A ⊗[K] M) (htriv.trivial x v)
      simpa using h0
    rw [htriv_MA] at hmem
    exact hv (Subtype.ext hmem)
  have hN_inj : ∀ i, Function.Injective (TauCeti.UniversalEnvelopingAlgebra.representation A
      (A ⊗[K] L) (N i) (TauCeti.casimirElement A (A ⊗[K] L))) := fun i ↦
    TauCeti.representation_casimirElement_injective_of_isIrreducible_of_not_isTrivial
      (N i) (hN_nontriv i)
  have hinj_A : Function.Injective (TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L)
      (A ⊗[K] M) (TauCeti.casimirElement A (A ⊗[K] L))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    obtain ⟨y, hy⟩ := hInt.surjective w
    have hsum : (DirectSum.coeAddMonoidHom fun i ↦ (N i).toSubmodule)
        (∑ i, DirectSum.of (fun i ↦ ↥(N i).toSubmodule) i
          ⟨TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
            (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩,
            (TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
              (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩).2⟩) = 0 := by
      rw [map_sum]
      calc
        ∑ i, (DirectSum.coeAddMonoidHom fun i ↦ (N i).toSubmodule)
            (DirectSum.of (fun i ↦ ↥(N i).toSubmodule) i
              ⟨TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
                (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩,
                (TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
                  (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩).2⟩)
            = ∑ i, ((TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
                (TauCeti.casimirElement A (A ⊗[K] L))
                  (⟨(y i : A ⊗[K] M), (y i).2⟩ : N i) : N i) : A ⊗[K] M) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [DirectSum.coeAddMonoidHom_of]
        _ = ∑ i, TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
              (TauCeti.casimirElement A (A ⊗[K] L)) ((y i : (N i).toSubmodule) : A ⊗[K] M) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact TauCeti.map_representation_casimirElement (N i).incl ⟨(y i : A ⊗[K] M), (y i).2⟩
        _ = TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (A ⊗[K] M)
              (TauCeti.casimirElement A (A ⊗[K] L))
              ((DirectSum.coeAddMonoidHom fun i ↦ (N i).toSubmodule) y) := by
              rw [← map_sum]
              congr 1
              symm
              calc
                (DirectSum.coeAddMonoidHom fun i ↦ (N i).toSubmodule) y
                    = (DirectSum.coeAddMonoidHom fun i ↦ (N i).toSubmodule)
                        (∑ i, DirectSum.of (fun i ↦ ↥(N i).toSubmodule) i (y i)) := by
                      rw [DirectSum.sum_univ_of]
                _ = ∑ i, ((y i : (N i).toSubmodule) : A ⊗[K] M) := by
                      rw [map_sum]
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [DirectSum.coeAddMonoidHom_of]
        _ = 0 := by rw [hy, hw]
    have hysum : ∑ i, DirectSum.of (fun i ↦ ↥(N i).toSubmodule) i
        ⟨TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
          (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩,
          (TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
            (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩).2⟩ = 0 :=
      hInt.injective (by simpa using hsum)
    have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have hcomp := congrArg (fun z : DirectSum (Fin k) (fun i ↦ ↥(N i).toSubmodule) ↦ z i) hysum
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i] at hcomp
      · simp only [DirectSum.of_eq_same] at hcomp
        have hi : TauCeti.UniversalEnvelopingAlgebra.representation A (A ⊗[K] L) (N i)
            (TauCeti.casimirElement A (A ⊗[K] L)) ⟨(y i : A ⊗[K] M), (y i).2⟩ = 0 :=
          Subtype.ext (congrArg Subtype.val hcomp)
        have hzero : (⟨(y i : A ⊗[K] M), (y i).2⟩ : N i) = 0 :=
          hN_inj i (hi.trans (map_zero _).symm)
        exact Subtype.ext (congrArg Subtype.val hzero)
      · exact fun j _ hj ↦ DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
      · simp
    have hyzero : y = 0 := DirectSum.ext fun i ↦ hy0 i
    rw [← hy, hyzero, map_zero]
  rw [← casimir_baseChange_eq_representation] at hinj_A
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  rw [LinearMap.mem_ker] at hm
  have htmul : (1 : A) ⊗ₜ[K] m = 0 := by
    apply hinj_A
    rw [LinearMap.baseChange_tmul, hm, TensorProduct.tmul_zero, map_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff K m]
  intro φ
  have hdual := congrArg (Module.Dual.baseChange A φ) htmul
  simpa using hdual

section AbelianNoncentral

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Subcase 2b of Proposition A.1: when `I` is a minimal nonzero abelian ideal of `P` not
contained in `center K P`, and `eQS : S ≃ₗ⁅K⁆ P ⧸ I` agrees with `π` via `I.liftQ`, `I` is an
irreducible nontrivial `S`-module, its Casimir operator is invertible, and the Casimir homotopy
corrects any linear section `σ` of `π` into a Lie algebra homomorphism section. -/
private theorem section_of_abelian_noncentral_minimal_ideal {K P S : Type*} [Field K] [CharZero K]
    [LieRing P] [LieAlgebra K P] [FiniteDimensional K P] [LieRing S] [LieAlgebra K S]
    [IsKilling K S] (π : P →ₗ⁅K⁆ S) (hπ : Function.Surjective π) {I : LieIdeal K P}
    (hI : I ≤ π.ker) (hIne : I ≠ ⊥) (hImin : ∀ J : LieIdeal K P, J ≤ I → J = ⊥ ∨ J = I)
    (hIab : IsLieAbelian I) (hnotcent : ¬ I ≤ LieAlgebra.center K P)
    (eQS : S ≃ₗ⁅K⁆ P ⧸ I) (heQS : ∀ x : S, I.liftQ π hI (eQS x) = x) :
    ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x := by
  have : FiniteDimensional K S := TauCeti.finite_of_isKilling
  have hker_eq : π.ker = I := by
    refine le_antisymm (fun p hp ↦ ?_) hI
    have hq : I.liftQ π hI (I.mkQ p) = 0 := by
      rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
      exact (LieHom.mem_ker).mp hp
    have hinj : Function.Injective (I.liftQ π hI) := by
      intro q₁ q₂ hqeq
      rw [← eQS.apply_symm_apply q₁, ← eQS.apply_symm_apply q₂, heQS, heQS] at hqeq
      rw [← eQS.apply_symm_apply q₁, ← eQS.apply_symm_apply q₂, hqeq]
    have hmk0 : I.mkQ p = 0 := hinj (hq.trans (map_zero _).symm)
    exact (LieIdeal.mkQ_eq_zero I).mp hmk0
  -- Equip `I` with its induced `S`-module structure via `P ⧸ I ≃ S`.
  have hadPI_ker : I ≤ (LieModule.toEnd K P I).ker := by
    intro p hp
    rw [LieHom.mem_ker]
    ext ⟨a, ha⟩
    have h0 : ⁅(⟨p, hp⟩ : I), (⟨a, ha⟩ : I)⁆ = 0 := trivial_lie_zero I I _ _
    have h0' := congrArg (Subtype.val : I → P) h0
    simpa [LieModule.toEnd_apply_apply] using h0'
  let ρQ : (P ⧸ I) →ₗ⁅K⁆ Module.End K I := I.liftQ (LieModule.toEnd K P I) hadPI_ker
  let ρ : S →ₗ⁅K⁆ Module.End K I := ρQ.comp eQS.toLieHom
  let _ : LieRingModule S I := LieRingModule.compLieHom I ρ
  have _ : LieModule K S I := LieModule.compLieHom I ρ
  have hact_eq : ∀ (x : S) (p : P) (a : I), π p = x →
      ((⁅x, a⁆ : I) : P) = ⁅p, (a : P)⁆ := by
    intro x p a hpx
    have heq : eQS x = I.mkQ p := by
      apply eQS.symm.injective
      have hp' : I.liftQ π hI (eQS x) = I.liftQ π hI (I.mkQ p) := by
        rw [heQS, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, hpx]
      have hsym : ∀ q : P ⧸ I, eQS.symm q = I.liftQ π hI q := fun q ↦ by
        obtain ⟨y, hy⟩ := eQS.surjective q
        have hq : q = eQS y := hy.symm
        rw [hq, eQS.symm_apply_apply, heQS]
      change eQS.symm (eQS x) = eQS.symm (I.mkQ p)
      rw [hsym, hsym, hp']
    change (ρ x a : P) = ⁅p, (a : P)⁆
    simp only [ρ, LieHom.comp_apply, LieEquiv.coe_toLieHom, heq, ρQ, LieIdeal.mkQ_apply,
      LieIdeal.liftQ_apply, LieModule.toEnd_apply_apply]
    rfl
  -- Verify irreducibility and nontriviality of `I` as an `S`-module.
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr
    ((LieSubmodule.toSubmodule_eq_bot I).not.mpr hIne)
  have _ : LieModule.IsIrreducible K S I := by
    refine LieModule.IsIrreducible.mk fun N hNne ↦ ?_
    let J : LieIdeal K P :=
      { N.toSubmodule.map I.toSubmodule.subtype with
        lie_mem := fun {p y} hy ↦ by
          obtain ⟨a, haN, rfl⟩ := Submodule.mem_map.mp hy
          have hmem : ⁅π p, a⁆ ∈ N := N.lie_mem haN
          refine Submodule.mem_map.mpr ⟨⁅π p, a⁆, hmem, ?_⟩
          exact hact_eq (π p) p a rfl }
    have hJI : J ≤ I := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hy
      exact a.2
    have hJne : J ≠ ⊥ := by
      intro hbot
      apply hNne
      rw [eq_bot_iff]
      intro a ha
      have haJ : (a : P) ∈ J := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
      rw [hbot] at haJ
      exact Subtype.ext haJ
    have hJeq : J = I := (hImin J hJI).resolve_left hJne
    rw [eq_top_iff]
    intro a _
    have haJ : (a : P) ∈ J := by rw [hJeq]; exact a.2
    obtain ⟨b, hbN, hba⟩ := Submodule.mem_map.mp haJ
    have hbeq : b = a := Subtype.ext hba
    rwa [← hbeq]
  have hact : ¬ LieModule.IsTrivial S I := by
    intro htriv
    apply hnotcent
    intro a ha
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
    intro p
    have h0 := htriv.trivial (π p) ⟨a, ha⟩
    have h1 : ((⁅π p, (⟨a, ha⟩ : I)⁆ : I) : P) = ⁅p, a⁆ := hact_eq (π p) p ⟨a, ha⟩ rfl
    rw [h0, ZeroMemClass.coe_zero] at h1
    rw [← lie_skew, h1.symm, neg_zero]
  -- Invert the Casimir operator on `I`.
  let C : I →ₗ⁅K,S⁆ I :=
    { TauCeti.UniversalEnvelopingAlgebra.representation K S I (TauCeti.casimirElement K S) with
      map_lie' := fun {x a} ↦ TauCeti.representation_casimirElement_lie (K := K) x a }
  have hC_inj : Function.Injective C :=
    casimir_injective_of_isIrreducible_of_not_isTrivial hact
  have hC_bij : Function.Bijective C :=
    ⟨hC_inj, LinearMap.injective_iff_surjective.mp hC_inj⟩
  let eC : I ≃ₗ⁅K,S⁆ I :=
    { LinearEquiv.ofBijective (C : I →ₗ[K] I) hC_bij with
      map_lie' := C.map_lie' }
  let Cinv : I →ₗ⁅K,S⁆ I := eC.symm.toLieModuleHom
  have hC_Cinv : ∀ a : I, C (Cinv a) = a := fun a ↦ eC.apply_symm_apply a
  have hCinv_C : ∀ a : I, Cinv (C a) = a := fun a ↦ eC.symm_apply_apply a
  -- Pick a `K`-linear section `σ` of `π`, define its failure `ω` to preserve brackets,
  -- and correct `σ` using the Casimir homotopy.
  obtain ⟨σ, hσ⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hσ_apply : ∀ x : S, π (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
  have hω_mem : ∀ x y : S, ⁅σ x, σ y⁆ - σ ⁅x, y⁆ ∈ I := fun x y ↦ by
    rw [← hker_eq, LieHom.mem_ker, map_sub, LieHom.map_lie, hσ_apply, hσ_apply, hσ_apply, sub_self]
  let ω : S →ₗ[K] S →ₗ[K] I :=
    LinearMap.mk₂ K (fun x y ↦ ⟨⁅σ x, σ y⁆ - σ ⁅x, y⁆, hω_mem x y⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (by simp [add_lie, map_add]; abel))
      (fun c x y ↦ Subtype.ext (by simp [smul_lie, map_smul, smul_sub]))
      (fun x y₁ y₂ ↦ Subtype.ext (by simp [lie_add, map_add]; abel))
      (fun c x y ↦ Subtype.ext (by simp [lie_smul, map_smul, smul_sub]))
  have hω_skew : ∀ x y : S, ω x y = - ω y x := fun x y ↦ Subtype.ext (by
    simp only [ω, LinearMap.mk₂_apply, NegMemClass.coe_neg]
    rw [← lie_skew (σ y) (σ x), ← lie_skew y x, map_neg]
    abel)
  have hact_σ : ∀ (x : S) (a : I), ((⁅x, a⁆ : I) : P) = ⁅σ x, (a : P)⁆ :=
    fun x a ↦ hact_eq x (σ x) a (hσ_apply x)
  have hcocycle : ∀ x y z : S,
      ⁅x, ω y z⁆ + ⁅y, ω z x⁆ + ⁅z, ω x y⁆ + ω x ⁅y, z⁆ + ω y ⁅z, x⁆ + ω z ⁅x, y⁆ = 0 := by
    intro x y z
    apply Subtype.ext
    simp only [AddMemClass.coe_add, ZeroMemClass.coe_zero]
    rw [hact_σ, hact_σ, hact_σ]
    have hP : ⁅σ x, ⁅σ y, σ z⁆⁆ + ⁅σ y, ⁅σ z, σ x⁆⁆ + ⁅σ z, ⁅σ x, σ y⁆⁆ = 0 :=
      lie_jacobi (σ x) (σ y) (σ z)
    have hS : σ ⁅x, ⁅y, z⁆⁆ + σ ⁅y, ⁅z, x⁆⁆ + σ ⁅z, ⁅x, y⁆⁆ = 0 := by
      rw [← map_add, ← map_add, lie_jacobi x y z, map_zero]
    have hdiff : (⁅σ x, ⁅σ y, σ z⁆⁆ + ⁅σ y, ⁅σ z, σ x⁆⁆ + ⁅σ z, ⁅σ x, σ y⁆⁆) -
        (σ ⁅x, ⁅y, z⁆⁆ + σ ⁅y, ⁅z, x⁆⁆ + σ ⁅z, ⁅x, y⁆⁆) = 0 := by
      rw [hP, hS, sub_zero]
    simp only [ω, LinearMap.mk₂_apply, lie_sub]
    rw [← hdiff]
    abel
  let b := Module.finBasis K S
  let g : S →ₗ[K] I :=
    { toFun := fun z ↦ ∑ i, ⁅b i, ω (TauCeti.killingDualBasis b i) z⁆
      map_add' := fun z₁ z₂ ↦ by simp [map_add, lie_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by simp [map_smul, lie_smul, Finset.smul_sum] }
  have hg_eq : ∀ x y : S, ⁅x, g y⁆ - ⁅y, g x⁆ - g ⁅x, y⁆ = C (ω x y) := by
    intro x y
    have hf₁ : ∑ i, ⁅⁅x, b i⁆, ω (TauCeti.killingDualBasis b i) y⁆ =
        - ∑ i, ⁅b i, ω ⁅x, TauCeti.killingDualBasis b i⁆ y⁆ := by
      let F : S →ₗ[K] S →ₗ[K] I :=
        LinearMap.mk₂ K (fun u v ↦ ⁅u, ω v y⁆)
          (fun u₁ u₂ v ↦ by simp [add_lie])
          (fun c u v ↦ by simp [smul_lie])
          (fun u v₁ v₂ ↦ by simp [map_add, lie_add])
          (fun c u v ↦ by simp [map_smul, lie_smul])
      have hsum := TauCeti.sum_apply_lie_killingDualBasis_add_eq_zero F b x
      exact eq_neg_of_add_eq_zero_left hsum
    have hf₂ : ∑ i, ⁅⁅y, b i⁆, ω (TauCeti.killingDualBasis b i) x⁆ =
        - ∑ i, ⁅b i, ω ⁅y, TauCeti.killingDualBasis b i⁆ x⁆ := by
      let F : S →ₗ[K] S →ₗ[K] I :=
        LinearMap.mk₂ K (fun u v ↦ ⁅u, ω v x⁆)
          (fun u₁ u₂ v ↦ by simp [add_lie])
          (fun c u v ↦ by simp [smul_lie])
          (fun u v₁ v₂ ↦ by simp [map_add, lie_add])
          (fun c u v ↦ by simp [map_smul, lie_smul])
      have hsum := TauCeti.sum_apply_lie_killingDualBasis_add_eq_zero F b y
      exact eq_neg_of_add_eq_zero_left hsum
    have hx_expand : ⁅x, g y⁆ =
        - ∑ i, ⁅b i, ω ⁅x, TauCeti.killingDualBasis b i⁆ y⁆ +
          ∑ i, ⁅b i, ⁅x, ω (TauCeti.killingDualBasis b i) y⁆⁆ := by
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, lie_sum]
      have hstep : ∀ i, ⁅x, ⁅b i, ω (TauCeti.killingDualBasis b i) y⁆⁆ =
          ⁅⁅x, b i⁆, ω (TauCeti.killingDualBasis b i) y⁆ +
            ⁅b i, ⁅x, ω (TauCeti.killingDualBasis b i) y⁆⁆ :=
        fun i ↦ leibniz_lie x (b i) _
      simp_rw [hstep, Finset.sum_add_distrib, hf₁]
    have hy_expand : ⁅y, g x⁆ =
        - ∑ i, ⁅b i, ω ⁅y, TauCeti.killingDualBasis b i⁆ x⁆ +
          ∑ i, ⁅b i, ⁅y, ω (TauCeti.killingDualBasis b i) x⁆⁆ := by
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, lie_sum]
      have hstep : ∀ i, ⁅y, ⁅b i, ω (TauCeti.killingDualBasis b i) x⁆⁆ =
          ⁅⁅y, b i⁆, ω (TauCeti.killingDualBasis b i) x⁆ +
            ⁅b i, ⁅y, ω (TauCeti.killingDualBasis b i) x⁆⁆ :=
        fun i ↦ leibniz_lie y (b i) _
      simp_rw [hstep, Finset.sum_add_distrib, hf₂]
    have hC_expand : C (ω x y) = ∑ i, ⁅b i, ⁅TauCeti.killingDualBasis b i, ω x y⁆⁆ := by
      change TauCeti.UniversalEnvelopingAlgebra.representation K S I (TauCeti.casimirElement K S)
        (ω x y) = _
      rw [TauCeti.casimirElement_eq_sum b]
      simp
    rw [hx_expand, hy_expand, hC_expand]
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, neg_add,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set u := TauCeti.killingDualBasis b i
    have hcoc := hcocycle u x y
    have h1 : ω y u = - ω u y := hω_skew y u
    have h2 : ω x ⁅y, u⁆ = - ω ⁅y, u⁆ x := hω_skew x ⁅y, u⁆
    have h3 : ω y ⁅u, x⁆ = ω ⁅x, u⁆ y := by
      rw [hω_skew y ⁅u, x⁆, ← lie_skew u x, map_neg, LinearMap.neg_apply, neg_neg]
    rw [h1, h2, h3, lie_neg] at hcoc
    simp only [← sub_eq_add_neg] at hcoc
    have htarget : ⁅u, ω x y⁆ =
        - ω ⁅x, u⁆ y + ⁅x, ω u y⁆ + ω ⁅y, u⁆ x - ⁅y, ω u x⁆ - ω u ⁅x, y⁆ := by
      calc
        ⁅u, ω x y⁆ = (⁅u, ω x y⁆ - ⁅x, ω u y⁆ + ⁅y, ω u x⁆ + ω u ⁅x, y⁆ - ω ⁅y, u⁆ x +
            ω ⁅x, u⁆ y) + (- ω ⁅x, u⁆ y + ⁅x, ω u y⁆ + ω ⁅y, u⁆ x - ⁅y, ω u x⁆ -
            ω u ⁅x, y⁆) := by abel
        _ = - ω ⁅x, u⁆ y + ⁅x, ω u y⁆ + ω ⁅y, u⁆ x - ⁅y, ω u x⁆ - ω u ⁅x, y⁆ := by
          rw [hcoc, zero_add]
    rw [htarget]
    simp only [lie_add, lie_sub, lie_neg]
    abel
  let h : S →ₗ[K] I := Cinv.toLinearMap.comp g
  have hh : ∀ x y : S, ⁅x, h y⁆ - ⁅y, h x⁆ - h ⁅x, y⁆ = ω x y := fun x y ↦ by
    have := congrArg Cinv (hg_eq x y)
    simpa [h, map_sub, Cinv.map_lie, hCinv_C] using this
  let χ : S →ₗ⁅K⁆ P :=
    { toFun := fun x ↦ σ x - (h x : P)
      map_add' := fun x y ↦ by simp [map_add]; abel
      map_smul' := fun c x ↦ by simp [map_smul, smul_sub]
      map_lie' := fun {x y} ↦ by
        have hIxy : ⁅(h x : P), (h y : P)⁆ = 0 := by
          have := congrArg (Subtype.val : I → P) (trivial_lie_zero I I (h x) (h y))
          simpa using this
        have hcoe : (ω x y : P) =
            ((⁅x, h y⁆ : I) : P) - ((⁅y, h x⁆ : I) : P) - (h ⁅x, y⁆ : P) :=
          congrArg (Subtype.val : I → P) (hh x y).symm
        have hx : ((⁅x, h y⁆ : I) : P) = ⁅σ x, (h y : P)⁆ := hact_σ x (h y)
        have hy : ((⁅y, h x⁆ : I) : P) = ⁅σ y, (h x : P)⁆ := hact_σ y (h x)
        have hxy_lie : ⁅(h x : P), σ y⁆ = - ⁅σ y, (h x : P)⁆ := (lie_skew _ _).symm
        have hωcoe : (ω x y : P) = ⁅σ x, σ y⁆ - σ ⁅x, y⁆ := rfl
        rw [hx, hy, hωcoe] at hcoe
        have hdiff : ⁅σ x - (h x : P), σ y - (h y : P)⁆ - (σ ⁅x, y⁆ - (h ⁅x, y⁆ : P)) = 0 := by
          simp only [sub_lie, lie_sub, hIxy, sub_zero, hxy_lie]
          rw [← sub_eq_zero.mpr hcoe]
          abel
        exact (sub_eq_zero.mp hdiff).symm }
  refine ⟨χ, fun x ↦ ?_⟩
  have hmem : (h x : P) ∈ π.ker := hI (h x).2
  rw [LieHom.mem_ker] at hmem
  change π (σ x - (h x : P)) = x
  rw [map_sub, hσ_apply, hmem, sub_zero]

end AbelianNoncentral

/-! ### Strong induction on `finrank K P` -/

private theorem exists_lieHom_section_aux {K : Type*} {S : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [LieAlgebra.IsKilling K S] :
    ∀ (n : ℕ) (P : Type _) [LieRing P] [LieAlgebra K P] [FiniteDimensional K P]
      (π : P →ₗ⁅K⁆ S),
      Module.finrank K P = n → Function.Surjective π →
        ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P _ _ _ π hn hπ
    by_cases hker : π.ker = ⊥
    · have hinj : Function.Injective π := (LieHom.ker_eq_bot π).mp hker
      let e : P ≃ₗ⁅K⁆ S := LieEquiv.ofBijective π ⟨hinj, hπ⟩
      exact ⟨e.symm.toLieHom, fun x ↦ e.apply_symm_apply x⟩
    · obtain ⟨I, hIle, hIne, hImin⟩ := exists_minimal_lieIdeal_le hker
      let πbar : P ⧸ I →ₗ⁅K⁆ S := I.liftQ π hIle
      have hπbar_surj : Function.Surjective πbar := (LieIdeal.liftQ_surjective_iff I π hIle).mpr hπ
      have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr
        ((LieSubmodule.toSubmodule_eq_bot I).not.mpr hIne)
      have hIpos : 0 < Module.finrank K I := Module.finrank_pos
      have hQlt : Module.finrank K (P ⧸ I) < n := by
        have hsum := Submodule.finrank_quotient_add_finrank I.toSubmodule
        change Module.finrank K (P ⧸ I) + Module.finrank K I = Module.finrank K P at hsum
        omega
      obtain ⟨χ₀, hχ₀⟩ := ih (Module.finrank K (P ⧸ I)) hQlt (P ⧸ I) πbar rfl hπbar_surj
      let P₁ : LieSubalgebra K P := (χ₀.range).comap I.mkQ
      let π₁ : P₁ →ₗ⁅K⁆ S := π.comp P₁.incl
      have hπ₁_surj : Function.Surjective π₁ := fun x ↦ by
        obtain ⟨y, hy⟩ := I.surjective_mkQ (χ₀ x)
        have hyP₁ : y ∈ P₁ := by
          change I.mkQ y ∈ χ₀.range
          rw [hy]
          exact LieHom.mem_range_self χ₀ x
        refine ⟨⟨y, hyP₁⟩, ?_⟩
        calc
          π₁ ⟨y, hyP₁⟩ = π y := rfl
          _ = (I.liftQ π hIle).comp I.mkQ y := by rw [I.liftQ_mkQ]
          _ = I.liftQ π hIle (I.mkQ y) := rfl
          _ = I.liftQ π hIle (χ₀ x) := by rw [hy]
          _ = x := hχ₀ x
      by_cases hP₁lt : Module.finrank K P₁ < n
      · obtain ⟨χ₁, hχ₁⟩ := ih (Module.finrank K P₁) hP₁lt P₁ π₁ rfl hπ₁_surj
        exact ⟨P₁.incl.comp χ₁, fun x ↦ hχ₁ x⟩
      · have hP₁le : Module.finrank K P₁ ≤ Module.finrank K P :=
          Submodule.finrank_le P₁.toSubmodule
        have hP₁eq : Module.finrank K P₁ = Module.finrank K P := by omega
        have hP₁top : P₁ = ⊤ :=
          (LieSubalgebra.toSubmodule_inj P₁ ⊤).mp (Submodule.eq_top_of_finrank_eq hP₁eq)
        have hχ₀_inj : Function.Injective χ₀ := fun x y hxy ↦ by
          have := congrArg πbar hxy
          rwa [hχ₀, hχ₀] at this
        have hχ₀_surj : Function.Surjective χ₀ := fun q ↦ by
          obtain ⟨y, rfl⟩ := I.surjective_mkQ q
          have hy : y ∈ P₁ := by rw [hP₁top]; exact LieSubalgebra.mem_top y
          exact hy
        let eQS : S ≃ₗ⁅K⁆ P ⧸ I := LieEquiv.ofBijective χ₀ ⟨hχ₀_inj, hχ₀_surj⟩
        have heQS : ∀ x : S, I.liftQ π hIle (eQS x) = x := fun x ↦ hχ₀ x
        have : IsKilling K (P ⧸ I) := LieAlgebra.isKilling_of_equiv eQS
        by_cases hIab : IsLieAbelian I
        · by_cases hIcent : I ≤ LieAlgebra.center K P
          · have hIker : I ≤ LieModule.ker K P P := by
              rwa [LieAlgebra.self_module_ker_eq_center]
            obtain ⟨N', hN'⟩ := LieSubmodule.exists_isCompl_of_le_ker
              (I : LieSubmodule K P P) (I := I) hIker
            have hcompl : IsCompl I.toSubmodule (N' : LieSubalgebra K P).toSubmodule := by
              rw [LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.isCompl_toSubmodule]
              exact hN'
            exact exists_section_of_isCompl π hIle χ₀ hχ₀ (N' : LieSubalgebra K P) hcompl
          · exact section_of_abelian_noncentral_minimal_ideal π hπ hIle hIne hImin hIab hIcent
              eQS heQS
        · exact section_of_nonabelian_minimal_ideal π hIle hIne hImin hIab χ₀ hχ₀

/-! ### Main Levi splitting theorems -/

/-- **Proposition A.1 (Figueroa-O'Farrill & Stanciu, 1996).** Every surjective Lie algebra
homomorphism onto a Lie algebra with nondegenerate Killing form over a field of characteristic
zero admits a Lie algebra homomorphism section. -/
theorem exists_lieHom_section_of_isKilling {K P S : Type*} [Field K] [CharZero K]
    [LieRing P] [LieAlgebra K P] [FiniteDimensional K P] [LieRing S] [LieAlgebra K S]
    [LieAlgebra.IsKilling K S] (π : P →ₗ⁅K⁆ S) (hπ : Function.Surjective π) :
    ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x :=
  exists_lieHom_section_aux (Module.finrank K P) P π rfl hπ

/-- **Proposition A.1 (simple target).** Every surjective Lie algebra homomorphism onto a simple
Lie algebra over a field of characteristic zero admits a Lie algebra homomorphism section. -/
theorem exists_lieHom_section_of_isSimple {K P S : Type*} [Field K] [CharZero K]
    [LieRing P] [LieAlgebra K P] [FiniteDimensional K P] [LieRing S] [LieAlgebra K S]
    (π : P →ₗ⁅K⁆ S) [LieAlgebra.IsSimple K S] (hπ : Function.Surjective π) :
    ∃ χ : S →ₗ⁅K⁆ P, ∀ x : S, π (χ x) = x := by
  have : FiniteDimensional K S := Module.Finite.of_surjective π.toLinearMap hπ
  have : LieAlgebra.IsKilling K S := LieAlgebra.HasTrivialRadical.instIsKilling K S
  exact exists_lieHom_section_of_isKilling π hπ

end Papers.arxiv_2409_04546

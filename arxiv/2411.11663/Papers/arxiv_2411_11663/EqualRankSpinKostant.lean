module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11663.EqualRankSpinDecomp
public import TauCeti.Algebra.Lie.HighestWeight.Basic

import Mathlib.Algebra.Lie.UniversalEnveloping
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Isotypic
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Dimension
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Weights.Basis
import TauCeti.Algebra.Lie.Weights.FormalCharacter
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Identity
import TauCeti.LinearAlgebra.RootSystem.Weyl.Dimension
import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.Order.SupIndep
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# Kostant's Spin-Module Decomposition for Equal-Rank Symmetric Pairs

For an arbitrary connected equal-rank complex reductive symmetric pair
`P : EqualRankSymmetricPair 𝔤`, this module proves under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Cartan eigenvalue and positive-root-space annihilation for the vectors
  `v_σ = P.spinHighestWeightVector σ` (`σ ∈ P.W1`);
- Irreducibility of each summand `P.spinComponent σ` over both `P.𝔨ss` and `P.𝔨`, and pairwise
  inequivalence `IsEmpty (spinComponent σ₁ ≃ₗ⁅ℂ,P.𝔨⁆ spinComponent σ₂)` for `σ₁ ≠ σ₂`;
- Kostant's character identity `ch_{𝔱_𝔨}(S) · Δ_𝔨 = ∑_{σ ∈ W^1} ch_{𝔱_𝔨}(E_σ) · Δ_𝔨` and the
  resulting exhaustion `∑_{σ ∈ W^1} finrank ℂ (P.spinComponent σ) = 2 ^ P.noncompactPosRoots.card`,
  yielding the multiplicity-free internal decomposition `isInternal_spinComponent`.
-/

public section

namespace Papers.arxiv_2411_11663

open LieAlgebra LieModule Module CliffordAlgebra
open scoped DirectSum TensorProduct

namespace EqualRankSymmetricPair

section KostantDecompPart1

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-! ### Weight Calculation for Exterior-Basis Vectors and `v_σ` -/

private lemma coe_𝔨ssTo𝔤ss_mem_rootSpace (μ : P.𝔱𝔨 → ℂ) {e : P.𝔨ss}
    (he : e ∈ rootSpace P.𝔱𝔨 μ) (φ : Module.Dual ℂ P.𝔱𝔨) (hφ : ∀ t, φ t = μ t) :
    P.𝔨ssTo𝔤ss e ∈ genWeightSpace (𝔤ss 𝔤) (P.lift𝔨Dual φ) := by
  rw [LieModule.mem_genWeightSpace]
  intro t
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
    one_apply_eq_self]
  have hz := P.𝔱ssTo𝔱In𝔨_sub_proj_mem_center t
  have hcomm :
      ⁅((P.𝔱ssTo𝔱In𝔨 t : P.𝔨) - ((P.proj𝔱ssTo𝔱𝔨 t : P.𝔨ss) : P.𝔨)), (e : P.𝔨)⁆ = 0 := by
    rw [← lie_skew]
    exact neg_eq_zero.mpr ((mem_maxTrivSubmodule ℂ P.𝔨 P.𝔨 _).mp hz (e : P.𝔨))
  have hcomm' : ⁅(P.𝔱ssTo𝔱In𝔨 t : P.𝔨), (e : P.𝔨)⁆ =
      ⁅((P.proj𝔱ssTo𝔱𝔨 t : P.𝔨ss) : P.𝔨), (e : P.𝔨)⁆ := by
    rwa [sub_lie, sub_eq_zero] at hcomm
  have hproj : ⁅P.proj𝔱ssTo𝔱𝔨 t, e⁆ = μ (P.proj𝔱ssTo𝔱𝔨 t) • e :=
    IsKilling.lie_eq_smul_of_mem_rootSpace he (P.proj𝔱ssTo𝔱𝔨 t)
  have hge : ⁅t, P.𝔨ssTo𝔤ss e⁆ = P.lift𝔨Dual φ t • P.𝔨ssTo𝔤ss e := by
    apply Subtype.ext
    have hcoe : ⁅((t : 𝔤ss 𝔤) : 𝔤), (P.𝔨ssTo𝔤ss e : 𝔤)⁆ =
        ((P.𝔨ssTo𝔤ss ⁅P.proj𝔱ssTo𝔱𝔨 t, e⁆ : 𝔤ss 𝔤) : 𝔤) := by
      rw [P.coe_𝔨ssTo𝔤ss, P.coe_𝔨ssTo𝔤ss, ← P.coe_𝔱ssTo𝔱In𝔨 t]
      exact congrArg (fun k : P.𝔨 ↦ (k : 𝔤)) hcomm'
    have hcoe2 : ((P.𝔨ssTo𝔤ss ⁅P.proj𝔱ssTo𝔱𝔨 t, e⁆ : 𝔤ss 𝔤) : 𝔤) =
        P.lift𝔨Dual φ t • (P.𝔨ssTo𝔤ss e : 𝔤) := by
      rw [hproj, map_smul, LieSubmodule.coe_smul, P.coe_𝔨ssTo𝔤ss, P.lift𝔨Dual_apply, hφ]
    exact hcoe.trans hcoe2
  rw [hge, sub_self]

private lemma rho𝔤_sub_lift𝔨Dual_rho𝔨 (t : P.𝔱ss) :
    (P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) t =
      (1 / 2 : ℂ) * ∑ j ∈ P.noncompactPosRoots, j.1 t := by
  classical
  let pos𝔤 := TauCeti.posRootsFinset (IsKilling.rootSystem P.𝔱ss) P.b𝔤
  let pos𝔨 := TauCeti.posRootsFinset (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨
  have hpart : pos𝔤 = pos𝔨.image P.lift𝔨Root ∪ P.noncompactPosRoots := by
    ext r
    simp only [pos𝔤, pos𝔨, Finset.mem_union, Finset.mem_image,
      TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots, P.mem_noncompactPosRoots]
    refine ⟨fun hr ↦ (P.isCompactRoot_or_isNoncompactRoot r.1).elim
        (fun hc ↦ let ⟨i, hi⟩ := P.mem_range_lift𝔨Root_iff.mpr hc
          Or.inl ⟨i, (P.b𝔨_isPos_iff i).mpr (hi ▸ hr), hi⟩)
        (fun hnc ↦ Or.inr ⟨hr, hnc⟩),
      Or.rec (fun ⟨i, hi, h⟩ ↦ h ▸ (P.b𝔨_isPos_iff i).mp hi) (fun h ↦ h.1)⟩
  have hdisj : Disjoint (pos𝔨.image P.lift𝔨Root) P.noncompactPosRoots :=
    Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr1
      exact P.not_isCompactRoot_and_isNoncompactRoot _
        ⟨P.mem_range_lift𝔨Root_iff.mp ⟨i, rfl⟩, (P.mem_noncompactPosRoots.mp hr2).2⟩
  have hsum𝔤 : P.rho𝔤 t = (1 / 2 : ℂ) * ∑ r ∈ pos𝔤, r.1 t := by
    rw [P.rho𝔤_def, TauCeti.weylVector_def, TauCeti.twoWeylVector_def]
    simp [pos𝔤, smul_eq_mul, invOf_eq_inv, IsKilling.rootSystem_root_apply]
  have hsum𝔨 : P.lift𝔨Dual P.rho𝔨 t =
      (1 / 2 : ℂ) * ∑ r ∈ pos𝔨.image P.lift𝔨Root, r.1 t := by
    rw [P.lift𝔨Dual_apply, P.rho𝔨_def, TauCeti.weylVector_def, TauCeti.twoWeylVector_def,
      Finset.sum_image (fun _ _ _ _ h ↦ P.injective_lift𝔨Root h)]
    simp [pos𝔨, smul_eq_mul, invOf_eq_inv, IsKilling.rootSystem_root_apply,
      LieModule.Weight.toLinear_apply]
  change P.rho𝔤 t - P.lift𝔨Dual P.rho𝔨 t = _
  rw [hsum𝔤, hsum𝔨, hpart, Finset.sum_union hdisj, mul_add]; ring

private lemma 𝔭Ad_𝔱ss_minusVec (t : P.𝔱ss) (j : P.noncompactPosRoots) :
    (P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭) (P.minusVec j).1 =
      (-j.1.1 t) • (P.minusVec j).1 := Subtype.ext <| by
  rw [P.coe_𝔭Ad_apply, SetLike.val_smul, P.coe_𝔱ssTo𝔱In𝔨, P.coe_minusVec]
  exact congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤))
    (IsKilling.lie_eq_smul_of_mem_rootSpace (P.isSl2System_sl2System.mem_rootSpace (-j.1.1)) t)

private lemma 𝔭Ad_𝔱ss_plusDualVec (t : P.𝔱ss) (j : P.noncompactPosRoots) :
    (P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭) (P.plusDualVec j).1 =
      (j.1.1 t) • (P.plusDualVec j).1 := Subtype.ext <| by
  rw [P.coe_𝔭Ad_apply, SetLike.val_smul, P.coe_plusDualVec, lie_smul, smul_comm, P.coe_𝔱ssTo𝔱In𝔨]
  congr 1
  exact congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤))
    (IsKilling.lie_eq_smul_of_mem_rootSpace (P.isSl2System_sl2System.mem_rootSpace j.1.1) t)

private lemma ι_plusDualVec_mul_minusVec (j : P.noncompactPosRoots) :
    ι P.𝔭QuadraticForm (P.plusDualVec j).1 * ι P.𝔭QuadraticForm (P.minusVec j).1 =
      (2 : ℂ) • 1 -
        ι P.𝔭QuadraticForm (P.minusVec j).1 * ι P.𝔭QuadraticForm (P.plusDualVec j).1 := by
  classical
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap
    (Q := P.𝔭QuadraticForm) (P.plusDualVec j).1 (P.minusVec j).1
  have hpol : QuadraticMap.polar P.𝔭QuadraticForm (P.plusDualVec j).1 (P.minusVec j).1 = 2 := by
    have hp := P.polarBilin_𝔭QuadraticForm (P.plusDualVec j).1 (P.minusVec j).1
    change QuadraticMap.polar P.𝔭QuadraticForm (P.plusDualVec j).1 (P.minusVec j).1 =
      2 * P.B (P.plusDualVec j : P.𝔭).1 (P.minusVec j : P.𝔭).1 at hp
    rw [hp, P.B_symm.eq, P.B_minusVec_plusDualVec]; simp
  rw [hpol] at hswap
  simpa [Algebra.algebraMap_eq_smul_one] using eq_sub_of_add_eq hswap

private lemma cliffordEquivEndSpin_minus_plusDual (j : P.noncompactPosRoots)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm (P.minusVec j).1 *
        ι P.𝔭QuadraticForm (P.plusDualVec j).1) (P.spinWBasis.ExteriorAlgebra S) =
      (if P.noncompactPosRootsEquivFin j ∈ S then (2 : ℂ) else 0) •
        P.spinWBasis.ExteriorAlgebra S := by
  have hbk : (P.spinWBasis (P.noncompactPosRootsEquivFin j) : P.𝔭) = (P.minusVec j).1 := by
    simp [coe_spinWBasis]
  rw [map_mul, mul_apply_eq_comp, P.spinAction_plusDualVec_extBasis, map_smul,
    P.cliffordEquivEndSpin_apply, ← hbk, TauCeti.spinAction_ι_wedge,
    TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis]
  split_ifs <;> simp

private lemma cliffordEquivEndSpin_term_inr (t : P.𝔱ss) (j : P.noncompactPosRoots)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    P.cliffordEquivEndSpin
        (ι P.𝔭QuadraticForm ((P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭)
          (P.𝔭RootBasis (Sum.inr j))) *
          ι P.𝔭QuadraticForm (P.𝔭RootDualBasis (Sum.inr j)))
        (P.spinWBasis.ExteriorAlgebra S) =
      (if P.noncompactPosRootsEquivFin j ∈ S then 0 else 2 * j.1.1 t) •
        P.spinWBasis.ExteriorAlgebra S := by
  rw [P.𝔭RootBasis_inr, P.𝔭RootDualBasis_inr, P.𝔭Ad_𝔱ss_plusDualVec,
    LinearMap.map_smul, smul_mul_assoc, _root_.map_smul, LinearMap.smul_apply,
    P.ι_plusDualVec_mul_minusVec, map_sub, _root_.map_smul, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    P.cliffordEquivEndSpin_minus_plusDual]
  split_ifs <;> simp [smul_smul, mul_comm]

private lemma cliffordEquivEndSpin_term_inl (t : P.𝔱ss) (j : P.noncompactPosRoots)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    P.cliffordEquivEndSpin
        (ι P.𝔭QuadraticForm ((P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭)
          (P.𝔭RootBasis (Sum.inl j))) *
          ι P.𝔭QuadraticForm (P.𝔭RootDualBasis (Sum.inl j)))
        (P.spinWBasis.ExteriorAlgebra S) =
      (if P.noncompactPosRootsEquivFin j ∈ S then -2 * j.1.1 t else 0) •
        P.spinWBasis.ExteriorAlgebra S := by
  rw [P.𝔭RootBasis_inl, P.𝔭RootDualBasis_inl, P.𝔭Ad_𝔱ss_minusVec,
    LinearMap.map_smul, smul_mul_assoc, _root_.map_smul, LinearMap.smul_apply,
    P.cliffordEquivEndSpin_minus_plusDual, smul_smul]
  split_ifs <;> simp [mul_comm]

/-- Cartan weight action of `P.𝔱ss` on any exterior basis element `P.spinWBasis.ExteriorAlgebra S`:
it acts by `(P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) t - ∑ j : P.noncompactPosRoots with idx ∈ S, j t`. -/
theorem lie_𝔱ss_spinWBasis_exterior (t : P.𝔱ss)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    ⁅P.𝔱ssTo𝔱In𝔨 t, P.spinWBasis.ExteriorAlgebra S⁆ =
      ((P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) t -
        ∑ j : P.noncompactPosRoots,
          if P.noncompactPosRootsEquivFin j ∈ S then (j.1.1 t : ℂ) else 0) •
        P.spinWBasis.ExteriorAlgebra S := by
  classical
  change ⁅(P.𝔱ssTo𝔱In𝔨 t : P.𝔨), P.spinWBasis.ExteriorAlgebra S⁆ = _
  rw [P.lie_equalRankSpinModule_def, P.alphaLie_eq_quarter_sum_mul_dualBasis P.𝔭RootBasis
    P.𝔭RootDualBasis P.B_𝔭RootBasis_𝔭RootDualBasis, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, Fintype.sum_sum_type]
  have hLsum : ∑ j : P.noncompactPosRoots, P.cliffordEquivEndSpin
      (ι P.𝔭QuadraticForm ((P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭)
        (P.𝔭RootBasis (Sum.inl j))) *
        ι P.𝔭QuadraticForm (P.𝔭RootDualBasis (Sum.inl j)))
      (P.spinWBasis.ExteriorAlgebra S) =
      (∑ j : P.noncompactPosRoots,
        if P.noncompactPosRootsEquivFin j ∈ S then -2 * j.1.1 t else 0) •
        P.spinWBasis.ExteriorAlgebra S := by
    rw [Finset.sum_congr rfl fun j _ ↦ P.cliffordEquivEndSpin_term_inl t j S, ← Finset.sum_smul]
  have hRsum : ∑ j : P.noncompactPosRoots, P.cliffordEquivEndSpin
      (ι P.𝔭QuadraticForm ((P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭)
        (P.𝔭RootBasis (Sum.inr j))) *
        ι P.𝔭QuadraticForm (P.𝔭RootDualBasis (Sum.inr j)))
      (P.spinWBasis.ExteriorAlgebra S) =
      (∑ j : P.noncompactPosRoots,
        if P.noncompactPosRootsEquivFin j ∈ S then 0 else 2 * j.1.1 t) •
        P.spinWBasis.ExteriorAlgebra S := by
    rw [Finset.sum_congr rfl fun j _ ↦ P.cliffordEquivEndSpin_term_inr t j S, ← Finset.sum_smul]
  rw [hLsum, hRsum, ← add_smul, ← Finset.sum_add_distrib, smul_smul]
  congr 1
  have hrho_sort : (P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) t =
      (1 / 2 : ℂ) * ∑ j : P.noncompactPosRoots, j.1.1 t := by
    rw [P.rho𝔤_sub_lift𝔨Dual_rho𝔨 t]
    exact congrArg ((1 / 2 : ℂ) * ·)
      (Finset.sum_coe_sort P.noncompactPosRoots fun j ↦ j.1.1 t).symm
  rw [hrho_sort]
  have hterm : ∀ j : P.noncompactPosRoots,
      (1 / 4 : ℂ) * ((if P.noncompactPosRootsEquivFin j ∈ S then -2 * j.1.1 t else 0) +
        (if P.noncompactPosRootsEquivFin j ∈ S then 0 else 2 * j.1.1 t)) =
      (1 / 2 : ℂ) * j.1.1 t -
        (if P.noncompactPosRootsEquivFin j ∈ S then j.1.1 t else 0) := fun j ↦ by
    split_ifs <;> ring
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hterm]

private lemma alphaLie_of_mem_center (z : P.𝔨) (hz : (z : 𝔤) ∈ center ℂ 𝔤) : P.alphaLie z = 0 := by
  classical
  rw [P.alphaLie_eq_quarter_sum_mul_dualBasis P.𝔭RootBasis P.𝔭RootDualBasis
    P.B_𝔭RootBasis_𝔭RootDualBasis]
  have h0 : ∀ i, (P.𝔭Ad z : Module.End ℂ P.𝔭) (P.𝔭RootBasis i) = 0 := fun i ↦ Subtype.ext <| by
    rw [P.coe_𝔭Ad_apply, ZeroMemClass.coe_zero, ← lie_skew,
      (mem_maxTrivSubmodule ℂ 𝔤 𝔤 _).mp hz _, neg_zero]
  simp [h0]

/-- On `v_σ = P.spinHighestWeightVector σ` (`σ ∈ P.W1`), the Cartan subalgebra `P.𝔱In𝔨` acts by
the highest weight `P.spinHighestWeightIn𝔨 σ`. -/
theorem lie_𝔱In𝔨_spinHighestWeightVector {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) (t : P.𝔱In𝔨) :
    ⁅(t : P.𝔨), P.spinHighestWeightVector σ⁆ =
      P.spinHighestWeightIn𝔨 σ t • P.spinHighestWeightVector σ := by
  classical
  let p := P.𝔱In𝔨EquivProd𝔤 t
  let z : P.𝔨 := ⟨p.2.1, P.mem_𝔨_iff.mpr (P.mem_𝔨_iff.mp (P.𝔱_le_fixed (P.center_le_𝔱 p.2.2)))⟩
  let z_in : P.𝔱In𝔨 := ⟨z, P.mem_𝔱In𝔨_iff.mpr (P.center_le_𝔱 p.2.2)⟩
  have hz_center𝔨 : z ∈ center ℂ P.𝔨 := (mem_maxTrivSubmodule ℂ P.𝔨 P.𝔨 z).mpr fun k ↦
    Subtype.ext ((mem_maxTrivSubmodule ℂ 𝔤 𝔤 p.2.1).mp p.2.2 k.1)
  have hpr0 : P.proj𝔱In𝔨To𝔱ss z_in = 0 := Subtype.ext <| by
    rw [← P.fst_𝔱In𝔨EquivProd𝔤, P.coe_𝔱In𝔨EquivProd𝔤_fst]
    exact LieAlgebra.reductiveProjDerived_of_mem_center (K := ℂ) p.2.2
  have ht_eq : t = P.𝔱ssTo𝔱In𝔨 p.1 + z_in := P.𝔱In𝔨EquivProd𝔤.injective <| by
    rw [LieEquiv.coe_toLieHom, map_add]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, P.fst_𝔱In𝔨EquivProd𝔤 (P.𝔱ssTo𝔱In𝔨 p.1),
        P.proj𝔱In𝔨To𝔱ss_𝔱ssTo𝔱In𝔨, P.fst_𝔱In𝔨EquivProd𝔤 z_in, hpr0, add_zero]
    · rw [Prod.snd_add, P.snd_𝔱In𝔨EquivProd𝔤_𝔱ssTo𝔱In𝔨, zero_add, P.coe_𝔱In𝔨EquivProd𝔤_snd z_in]
      exact (LieAlgebra.reductiveProjCenter_of_mem_center (K := ℂ) p.2.2).symm
  have hz_act : ⁅z, P.spinHighestWeightVector σ⁆ = 0 := by
    rw [P.lie_equalRankSpinModule_def, P.alphaLie_of_mem_center z p.2.2, map_zero,
      LinearMap.zero_apply]
  have hwt_z : P.spinHighestWeightIn𝔨 σ z_in = 0 := by
    rw [P.spinHighestWeightIn𝔨_def, P.rho𝔨In𝔨_def, P.rhoIn𝔨_def]
    have hpr_k : P.proj𝔱In𝔨To𝔱𝔨 z_in = 0 := Subtype.ext <| by
      rw [P.coe_proj𝔱In𝔨To𝔱𝔨, show (z_in : P.𝔨) = z from rfl]
      exact LieAlgebra.reductiveProjDerived_of_mem_center (K := ℂ) hz_center𝔨
    rw [LinearMap.sub_apply, LinearMap.comp_apply, P.weylGroupIn𝔨Dual_apply_comp,
      LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.coe_toLinearMap,
      hpr0, hpr_k, map_zero, map_zero, sub_zero]
  rw [ht_eq]
  change ⁅(P.𝔱ssTo𝔱In𝔨 p.1 : P.𝔨) + (z_in : P.𝔨), P.spinHighestWeightVector σ⁆ = _
  rw [add_lie, map_add, hwt_z, add_zero]
  change ⁅P.𝔱ssTo𝔱In𝔨 p.1, P.spinHighestWeightVector σ⁆ + ⁅z, P.spinHighestWeightVector σ⁆ = _
  rw [hz_act, add_zero, P.spinHighestWeightVector_def, P.lie_𝔱ss_spinWBasis_exterior]
  congr 1; rw [P.spinHighestWeightIn𝔨_apply_𝔱ss]
  have hsplit : (σ • P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) p.1 =
      (P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) p.1 + (σ • P.rho𝔤 - P.rho𝔤) p.1 := by
    simp only [LinearMap.sub_apply]; ring
  rw [hsplit, P.smul_rho𝔤_sub_rho𝔤_eq_neg_sum hσ]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LieModule.Weight.toLinear_apply]
  rw [sub_eq_add_neg]; congr 1; rw [neg_inj]
  have hsum_inv : ∑ j : P.noncompactPosRoots,
      (if P.noncompactPosRootsEquivFin j ∈ P.noncompactSupport σ then (j.1.1 p.1 : ℂ) else 0) =
      ∑ j ∈ P.invNoncompact σ, j.1.1 p.1 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_filter] at hj; simpa [P.mem_noncompactSupport] using hj.2
    · intro r hr; exact ⟨⟨r, (P.mem_invNoncompact.mp hr).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P.mem_noncompactSupport] using hr⟩, rfl⟩
  rw [hsum_inv]; rfl

/-- On `v_σ` (`σ ∈ P.W1`), the Cartan subalgebra `P.𝔱𝔨` of `P.𝔨ss` acts by
`P.spinHighestWeight𝔨 σ`. -/
theorem lie_𝔱𝔨_spinHighestWeightVector {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) (t : P.𝔱𝔨) :
    ⁅t, P.spinHighestWeightVector σ⁆ =
      P.spinHighestWeight𝔨 σ t • P.spinHighestWeightVector σ := by
  change ⁅(t : P.𝔨ss), P.spinHighestWeightVector σ⁆ = _; rw [P.lie_𝔨ss_spinModule_def]
  have hcoe : ((t : P.𝔨ss) : P.𝔨) = (P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss t) : P.𝔨) :=
    (P.coe_𝔱ssTo𝔱In𝔨_𝔱𝔨To𝔱ss t).symm
  rw [hcoe, P.lie_𝔱In𝔨_spinHighestWeightVector hσ, P.spinHighestWeightIn𝔨_𝔱𝔨To𝔱ss]

/-! ### Positive-Root-Space Annihilation and `P.𝔨ss`-Highest Weight Property -/

private lemma isNoncompactRoot_of_mem_rootSpace_𝔭 {γ : P.𝔱ss.root} {y : P.𝔭} (hy0 : y ≠ 0)
    (hy : P.𝔭To𝔤ss y ∈ rootSpace P.𝔱ss γ.1) :
    P.IsNoncompactRoot γ.1 := by
  refine (P.isCompactRoot_or_isNoncompactRoot γ.1).resolve_left fun hc ↦ ?_
  have hmem_k0 : P.𝔭To𝔤ss y ∈ P.𝔨₀ := P.isCompactRoot_iff.mp hc hy
  have hθ_pos : P.θss (P.𝔭To𝔤ss y) = P.𝔭To𝔤ss y :=
    Subtype.ext (by rw [P.coe_θss]; exact P.mem_𝔨₀_iff.mp hmem_k0)
  have hθ_neg : P.θss (P.𝔭To𝔤ss y) = -P.𝔭To𝔤ss y := Subtype.ext <| by
    rw [P.coe_θss, P.coe_𝔭To𝔤ss, P.mem_𝔭_iff.mp y.2, Submodule.coe_neg, P.coe_𝔭To𝔤ss]
  have h2 : (2 : ℂ) • P.𝔭To𝔤ss y = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hθ_pos.symm.trans hθ_neg)
  have hyz : P.𝔭To𝔤ss y = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact hy0 (P.𝔭To𝔤ss_injective (hyz.trans (map_zero P.𝔭To𝔤ss).symm))

private lemma isPos_weylGroupToPerm_add (w : (IsKilling.rootSystem P.𝔱ss).weylGroup)
    {α β γ : P.𝔱ss.root} (hα : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w α))
    (hβ : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w β))
    (hγ : γ.1.toLinear = α.1.toLinear + β.1.toLinear) :
    P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w γ) := by
  have hadd : (IsKilling.rootSystem P.𝔱ss).root
      ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w γ) =
      (IsKilling.rootSystem P.𝔱ss).root ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w α) +
      (IsKilling.rootSystem P.𝔱ss).root ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm w β) := by
    rw [← (IsKilling.rootSystem P.𝔱ss).weylGroup_apply_root w γ,
      ← (IsKilling.rootSystem P.𝔱ss).weylGroup_apply_root w α,
      ← (IsKilling.rootSystem P.𝔱ss).weylGroup_apply_root w β,
      IsKilling.rootSystem_root_apply, IsKilling.rootSystem_root_apply,
      IsKilling.rootSystem_root_apply, hγ, smul_add]
  exact RootPairing.Base.IsPos.add hα hβ hadd

private lemma lie_rootSpace_spinHighestWeightVector_term
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} {i : P.𝔱𝔨.root}
    (hσα_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (P.lift𝔨Root i)))
    {x : P.𝔨ss} (hx_mem : P.𝔨ssTo𝔤ss x ∈ genWeightSpace (𝔤ss 𝔤) (P.lift𝔨Root i).1)
    (η : P.𝔱ss.root) (hη_nc : P.IsNoncompactRoot η.1) (b d : P.𝔭)
    (hb : P.𝔭To𝔤ss b ∈ rootSpace P.𝔱ss η.1) (hd : P.𝔭To𝔤ss d ∈ rootSpace P.𝔱ss (-η.1)) :
    P.cliffordEquivEndSpin
        (ι P.𝔭QuadraticForm ((P.𝔭Ad (P.𝔨ss.incl x) : Module.End ℂ P.𝔭) b) *
          ι P.𝔭QuadraticForm d)
        (P.spinHighestWeightVector σ) = 0 := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  have hneg_nc : P.IsNoncompactRoot (-η).1 := by
    rw [P.coe_indexNeg η]; exact (P.isNoncompactRoot_neg_iff η.1).mpr hη_nc
  have hneg_hd : P.𝔭To𝔤ss d ∈ rootSpace P.𝔱ss (-η).1 := by
    rw [P.coe_indexNeg η]; exact hd
  by_cases hneg_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (-η))
  · rw [map_mul, mul_apply_eq_comp,
      P.spinAction_rootSpace_annihilates_vσ hneg_nc hneg_pos hneg_hd, map_zero]
  · have hη_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ η) := by
      have hperm : (IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (-η) =
          -((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ η) := by
        have heq : (IsKilling.rootSystem P.𝔱ss).root
            ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (-η)) =
            (IsKilling.rootSystem P.𝔱ss).root
              (-((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ η)) := by
          rw [← (IsKilling.rootSystem P.𝔱ss).weylGroup_apply_root σ⁻¹ (-η),
            (IsKilling.rootSystem P.𝔱ss).root_neg_index, smul_neg,
            (IsKilling.rootSystem P.𝔱ss).weylGroup_apply_root σ⁻¹ η,
            ← (IsKilling.rootSystem P.𝔱ss).root_neg_index]
        exact Subtype.ext (LieModule.Weight.ext fun t ↦
          congrArg (fun f : Module.Dual ℂ P.𝔱ss ↦ f t) heq)
      rw [hperm] at hneg_pos
      by_contra hnp
      exact hneg_pos ((P.isPos_neg_iff _).mpr hnp)
    let y : P.𝔭 := (P.𝔭Ad (P.𝔨ss.incl x) : Module.End ℂ P.𝔭) b
    by_cases hy0 : y = 0
    · change P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm y * ι P.𝔭QuadraticForm d) _ = 0
      rw [hy0, map_zero, zero_mul, map_zero, LinearMap.zero_apply]
    · have hy_mem : P.𝔭To𝔤ss y ∈
          genWeightSpace (𝔤ss 𝔤) (((P.lift𝔨Root i).1 : P.𝔱ss → ℂ) + (η.1 : P.𝔱ss → ℂ)) := by
        have hbr : P.𝔭To𝔤ss y = ⁅P.𝔨ssTo𝔤ss x, P.𝔭To𝔤ss b⁆ := Subtype.ext <| by
          rw [P.coe_𝔭To𝔤ss]
          change y.1 = ⁅(P.𝔨ssTo𝔤ss x : 𝔤), (P.𝔭To𝔤ss b : 𝔤)⁆
          rw [P.coe_𝔨ssTo𝔤ss, P.coe_𝔭To𝔤ss]
          exact P.coe_𝔭Ad_apply (P.𝔨ss.incl x) b
        rw [hbr]
        exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx_mem hb
      have hsum_ne0 : ((P.lift𝔨Root i).1 : P.𝔱ss → ℂ) + (η.1 : P.𝔱ss → ℂ) ≠ 0 := by
        intro h0
        have heq_neg : η.1 = -(P.lift𝔨Root i).1 :=
          LieModule.Weight.ext fun t ↦ eq_neg_of_add_eq_zero_right (congrFun h0 t)
        have hc : P.IsCompactRoot η.1 := by
          rw [heq_neg, P.isCompactRoot_neg_iff]; exact P.mem_range_lift𝔨Root_iff.mp ⟨i, rfl⟩
        exact P.not_isCompactRoot_and_isNoncompactRoot η.1 ⟨hc, hη_nc⟩
      have hbot : genWeightSpace (𝔤ss 𝔤)
          (((P.lift𝔨Root i).1 : P.𝔱ss → ℂ) + (η.1 : P.𝔱ss → ℂ)) ≠ ⊥ := fun hb0 ↦ by
        have h0 : P.𝔭To𝔤ss y ∈ (⊥ : LieSubmodule ℂ P.𝔱ss (𝔤ss 𝔤)) := hb0 ▸ hy_mem
        rw [LieSubmodule.mem_bot] at h0
        exact hy0 (P.𝔭To𝔤ss_injective (h0.trans (map_zero P.𝔭To𝔤ss).symm))
      let γ : P.𝔱ss.root :=
        ⟨⟨((P.lift𝔨Root i).1 : P.𝔱ss → ℂ) + (η.1 : P.𝔱ss → ℂ), hbot⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_ne0⟩⟩
      have hy_γ : P.𝔭To𝔤ss y ∈ rootSpace P.𝔱ss γ.1 := hy_mem
      have hγ_nc : P.IsNoncompactRoot γ.1 := P.isNoncompactRoot_of_mem_rootSpace_𝔭 hy0 hy_γ
      have hσγ_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ γ) :=
        P.isPos_weylGroupToPerm_add σ⁻¹ hσα_pos hη_pos (LinearMap.ext fun _ ↦ rfl)
      have hB : P.B y.1 d.1 = 0 := by
        rw [← P.coe_𝔭To𝔤ss y, ← P.coe_𝔭To𝔤ss d]
        refine P.B_eq_zero_of_mem_rootSpace (α := γ.1) (β := -η.1) (fun h0 ↦ ?_) hy_γ hd
        exact P.𝔱ss.isNonZero_coe_root (P.lift𝔨Root i) (funext fun t ↦ by
          have ht := congrFun h0 t
          change ((P.lift𝔨Root i).1 t + η.1 t) + (-η.1 t) = 0 at ht
          rw [add_neg_cancel_right] at ht
          exact ht)
      have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := P.𝔭QuadraticForm) y d
      have hpol : QuadraticMap.polar P.𝔭QuadraticForm y d = 0 := by
        have hp := P.polarBilin_𝔭QuadraticForm y d
        change QuadraticMap.polar P.𝔭QuadraticForm y d = 2 * P.B y.1 d.1 at hp
        rw [hp, hB, mul_zero]
      rw [hpol, map_zero, add_eq_zero_iff_eq_neg] at hswap
      change P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm y * ι P.𝔭QuadraticForm d) _ = 0
      rw [hswap, map_neg, LinearMap.neg_apply, map_mul, mul_apply_eq_comp,
        P.spinAction_rootSpace_annihilates_vσ hγ_nc hσγ_pos hy_γ, map_zero, neg_zero]

/-- Every positive root space of `(P.𝔨ss, P.𝔱𝔨, P.b𝔨)` annihilates `v_σ` (`σ ∈ P.W1`). -/
theorem lie_rootSpace_spinHighestWeightVector_eq_zero
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1)
    {i : P.𝔱𝔨.root} (hi : i ∈ TauCeti.posRoots (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨)
    {x : P.𝔨ss} (hx : x ∈ rootSpace P.𝔱𝔨 i.1) :
    ⁅x, P.spinHighestWeightVector σ⁆ = 0 := by
  classical
  have hi_pos : P.b𝔨.IsPos i := (TauCeti.mem_posRoots (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 i).mp hi
  have hσα_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (P.lift𝔨Root i)) :=
    (P.mem_W1_iff.mp hσ) i hi_pos
  have hx_mem : P.𝔨ssTo𝔤ss x ∈ genWeightSpace (𝔤ss 𝔤) (P.lift𝔨Root i).1 := by
    have hx' := P.coe_𝔨ssTo𝔤ss_mem_rootSpace i.1 hx i.1.toLinear fun _ ↦ rfl
    rwa [← P.toLinear_lift𝔨Root i] at hx'
  rw [P.lie_𝔨ss_spinModule_def, P.lie_equalRankSpinModule_def,
    P.alphaLie_eq_quarter_sum_mul_dualBasis P.𝔭RootBasis P.𝔭RootDualBasis
      P.B_𝔭RootBasis_𝔭RootDualBasis, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero,
    add_zero, smul_zero]
  · intro j _
    rw [P.𝔭RootBasis_inr, P.𝔭RootDualBasis_inr]
    have hb : P.𝔭To𝔤ss (P.plusDualVec j).1 ∈ rootSpace P.𝔱ss j.1.1 := by
      have hp := P.isSl2System_sl2System.mem_rootSpace j.1.1
      rw [show P.𝔭To𝔤ss (P.plusDualVec j).1 =
          (P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1)⁻¹ • P.sl2System j.1.1 from
        Subtype.ext <| by rw [P.coe_𝔭To𝔤ss, P.coe_plusDualVec]; rfl]
      exact (rootSpace P.𝔱ss j.1.1).smul_mem _ hp
    have hd : P.𝔭To𝔤ss (P.minusVec j).1 ∈ rootSpace P.𝔱ss (-j.1.1) := by
      have hm := P.isSl2System_sl2System.mem_rootSpace (-j.1.1)
      rwa [show P.𝔭To𝔤ss (P.minusVec j).1 = P.sl2System (-j.1.1) from
        Subtype.ext <| by rw [P.coe_𝔭To𝔤ss, P.coe_minusVec]]
    exact P.lie_rootSpace_spinHighestWeightVector_term hσα_pos hx_mem j.1
      (P.mem_noncompactPosRoots.mp j.2).2 _ _ hb hd
  · intro j _
    rw [P.𝔭RootBasis_inl, P.𝔭RootDualBasis_inl]
    let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
    have hnj_nc : P.IsNoncompactRoot (-j.1).1 := by
      rw [P.coe_indexNeg j.1]
      exact (P.isNoncompactRoot_neg_iff j.1.1).mpr (P.mem_noncompactPosRoots.mp j.2).2
    have hb : P.𝔭To𝔤ss (P.minusVec j).1 ∈ rootSpace P.𝔱ss (-j.1).1 := by
      have hm := P.isSl2System_sl2System.mem_rootSpace (-j.1.1)
      have heqv : P.𝔭To𝔤ss (P.minusVec j).1 = P.sl2System (-j.1.1) :=
        Subtype.ext <| by rw [P.coe_𝔭To𝔤ss, P.coe_minusVec]
      rw [heqv, P.coe_indexNeg j.1]; exact hm
    have hd : P.𝔭To𝔤ss (P.plusDualVec j).1 ∈ rootSpace P.𝔱ss (-(-j.1).1) := by
      have hp := P.isSl2System_sl2System.mem_rootSpace j.1.1
      have hw : (-(-j.1).1 : P.𝔱ss → ℂ) = j.1.1 := funext fun t ↦ by
        change -((-j.1).1 t) = _; rw [P.coe_indexNeg j.1]; simp
      rw [hw, show P.𝔭To𝔤ss (P.plusDualVec j).1 =
          (P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1)⁻¹ • P.sl2System j.1.1 from
        Subtype.ext <| by rw [P.coe_𝔭To𝔤ss, P.coe_plusDualVec]; rfl]
      exact (rootSpace P.𝔱ss j.1.1).smul_mem _ hp
    exact P.lie_rootSpace_spinHighestWeightVector_term hσα_pos hx_mem (-j.1) hnj_nc _ _ hb hd

/-- `v_σ` is a `P.𝔨ss`-highest weight vector of weight `P.spinHighestWeight𝔨 σ` for every
`σ ∈ P.W1`. -/
theorem isHighestWeightVector_spinHighestWeightVector
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1) :
    TauCeti.IsHighestWeightVector P.b𝔨 (P.spinHighestWeight𝔨 σ)
      (P.spinHighestWeightVector σ) :=
  TauCeti.isHighestWeightVector_iff_forall_rootSpace.mpr
    ⟨P.spinHighestWeightVector_ne_zero σ,
      P.lie_𝔱𝔨_spinHighestWeightVector hσ,
      fun _ hi _ hx ↦ P.lie_rootSpace_spinHighestWeightVector_eq_zero hσ hi hx⟩

/-! ### Center Action, Irreducibility over `P.𝔨ss` and `P.𝔨`, and Inequivalence -/

private lemma mem_𝔱In𝔨_of_mem_center {z : P.𝔨} (hz : z ∈ center ℂ P.𝔨) :
    z ∈ P.𝔱In𝔨 :=
  P.center𝔨_le_𝔱In𝔨 (show z ∈ (center ℂ P.𝔨 : Submodule ℂ P.𝔨) from hz)

private lemma lie_center_smul_spinHighestWeightVector
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1) (z : center ℂ P.𝔨) :
    ⁅(z : P.𝔨), P.spinHighestWeightVector σ⁆ =
      P.spinHighestWeightIn𝔨 σ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ •
        P.spinHighestWeightVector σ :=
  P.lie_𝔱In𝔨_spinHighestWeightVector hσ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩

private lemma lie_center_of_mem_lieSpan
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1) (z : center ℂ P.𝔨)
    {w : P.SpinModule}
    (hw : w ∈ LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ}) :
    ⁅(z : P.𝔨), w⁆ =
      P.spinHighestWeightIn𝔨 σ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ • w := by
  let N : LieSubmodule ℂ P.𝔨ss P.SpinModule :=
    { carrier := {u | ⁅(z : P.𝔨), u⁆ =
        P.spinHighestWeightIn𝔨 σ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ • u}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by dsimp at ha hb ⊢; rw [lie_add, ha, hb, smul_add]
      smul_mem' := fun r {a} ha ↦ by dsimp at ha ⊢; rw [lie_smul, ha, smul_comm]
      lie_mem := fun {y a} ha ↦ by
        dsimp at ha ⊢
        change ⁅(z : P.𝔨), ⁅P.𝔨ss.incl y, a⁆⁆ =
          P.spinHighestWeightIn𝔨 σ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ • ⁅P.𝔨ss.incl y, a⁆
        have hzx : ⁅(z : P.𝔨), P.𝔨ss.incl y⁆ = 0 := by
          rw [← lie_skew, (mem_maxTrivSubmodule ℂ P.𝔨 P.𝔨 _).mp z.2 _, neg_zero]
        rw [leibniz_lie (z : P.𝔨) (P.𝔨ss.incl y) a, hzx, zero_lie, zero_add, ha, lie_smul] }
  have hle : LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ} ≤ N :=
    LieSubmodule.lieSpan_le.mpr fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu
      exact P.lie_center_smul_spinHighestWeightVector hσ z
  exact hle hw

private lemma spinComponent_eq_lieSpan_𝔨ss (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup)
    (hσ : σ ∈ P.W1) :
    (P.spinComponent σ : Submodule ℂ P.SpinModule) =
      (LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ} :
        Submodule ℂ P.SpinModule) := by
  let S₀ : LieSubmodule ℂ P.𝔨ss P.SpinModule :=
    LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ}
  let Kmod : LieSubmodule ℂ P.𝔨 P.SpinModule :=
    { toSubmodule := S₀.toSubmodule
      lie_mem := fun {k w} hw ↦ by
        obtain ⟨z, hz, d, hd, hzd⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ P.𝔨 k
        rw [← hzd, add_lie]; refine S₀.add_mem ?_ (S₀.lie_mem (x := ⟨d, hd⟩) hw)
        rw [P.lie_center_of_mem_lieSpan hσ ⟨z, hz⟩ hw]; exact S₀.smul_mem _ hw }
  apply le_antisymm
  · rw [P.spinComponent_def]
    exact show _ ≤ Kmod.toSubmodule from
      (LieSubmodule.lieSpan_le (R := ℂ) (L := P.𝔨) (M := P.SpinModule) (N := Kmod)).mpr
        fun _ hw ↦ LieSubmodule.subset_lieSpan hw
  · let S_res : LieSubmodule ℂ P.𝔨ss P.SpinModule :=
      { toSubmodule := (P.spinComponent σ).toSubmodule
        lie_mem := fun {x m} hm ↦ (P.spinComponent σ).lie_mem (x := (x : P.𝔨)) hm }
    refine show S₀.toSubmodule ≤ (P.spinComponent σ).toSubmodule from
      (LieSubmodule.lieSpan_le (R := ℂ) (L := P.𝔨ss) (M := P.SpinModule) (N := S_res)).mpr
        fun w hw ↦ ?_
    rw [Set.mem_singleton_iff] at hw; subst hw
    exact P.spinHighestWeightVector_mem_spinComponent σ

/-- Each `P.spinComponent σ` (`σ ∈ P.W1`) is irreducible as a `P.𝔨ss`-module. -/
theorem isIrreducible_spinComponent_𝔨ss {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) : LieModule.IsIrreducible ℂ P.𝔨ss (P.spinComponent σ) := by
  have heqv_sub := P.spinComponent_eq_lieSpan_𝔨ss σ hσ
  have hirr_span := TauCeti.isIrreducible_lieSpan_of_isHighestWeightVector
    (P.isHighestWeightVector_spinHighestWeightVector hσ)
  let S₀ := LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ}
  have mem_to : ∀ {w : P.SpinModule}, w ∈ S₀ → w ∈ P.spinComponent σ := fun {w} hw ↦
    (congrArg (fun V : Submodule ℂ P.SpinModule ↦ w ∈ V) heqv_sub).mpr hw
  have mem_from : ∀ {w : P.SpinModule}, w ∈ P.spinComponent σ → w ∈ S₀ := fun {w} hw ↦
    (congrArg (fun V : Submodule ℂ P.SpinModule ↦ w ∈ V) heqv_sub).mp hw
  refine {
    exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
      have hm : (⟨P.spinHighestWeightVector σ, P.spinHighestWeightVector_mem_spinComponent σ⟩ :
          P.spinComponent σ) ∈ (⊤ : LieSubmodule ℂ P.𝔨ss (P.spinComponent σ)) := trivial
      rw [← h, LieSubmodule.mem_bot] at hm
      exact P.spinHighestWeightVector_ne_zero σ (congrArg Subtype.val hm)⟩
    eq_bot_or_eq_top := fun N ↦ by
      let N' : LieSubmodule ℂ P.𝔨ss S₀ :=
        { carrier := {y | (⟨y.1, mem_to y.2⟩ : P.spinComponent σ) ∈ N}
          zero_mem' := N.zero_mem, add_mem' := fun ha hb ↦ N.add_mem ha hb
          smul_mem' := fun r {a} ha ↦ N.smul_mem r ha,
          lie_mem := fun {x y} hy ↦ N.lie_mem (x := x) hy }
      rcases hirr_span.eq_bot_or_eq_top N' with hbot | htop
      · left; ext x
        have hx : (⟨x.1, mem_from x.2⟩ : S₀) ∈ N' ↔ x ∈ N := Iff.rfl
        change x ∈ N ↔ x = 0; rw [← hx, hbot, LieSubmodule.mem_bot]
        exact ⟨fun h ↦ Subtype.ext (congrArg (fun u : S₀ ↦ u.1) h),
          fun h ↦ Subtype.ext (congrArg (fun u : P.spinComponent σ ↦ u.1) h)⟩
      · right; ext x
        have hx : (⟨x.1, mem_from x.2⟩ : S₀) ∈ N' ↔ x ∈ N := Iff.rfl
        change x ∈ N ↔ True; rw [← hx, htop]; simp }

/-- Each `P.spinComponent σ` (`σ ∈ P.W1`) is irreducible as a `P.𝔨`-module. -/
theorem isIrreducible_spinComponent {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) : LieModule.IsIrreducible ℂ P.𝔨 (P.spinComponent σ) := by
  have hirr := P.isIrreducible_spinComponent_𝔨ss hσ
  refine {
    exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
      have hm : (⟨P.spinHighestWeightVector σ, P.spinHighestWeightVector_mem_spinComponent σ⟩ :
          P.spinComponent σ) ∈ (⊤ : LieSubmodule ℂ P.𝔨 (P.spinComponent σ)) := trivial
      rw [← h, LieSubmodule.mem_bot] at hm
      exact P.spinHighestWeightVector_ne_zero σ (congrArg Subtype.val hm)⟩
    eq_bot_or_eq_top := fun N ↦ by
      let N_ss : LieSubmodule ℂ P.𝔨ss (P.spinComponent σ) :=
        { toSubmodule := N.toSubmodule, lie_mem := fun hm ↦ N.lie_mem hm }
      rcases hirr.eq_bot_or_eq_top N_ss with hbot | htop
      · left; ext x; exact iff_of_eq (congrArg (fun S : LieSubmodule ℂ P.𝔨ss _ ↦ x ∈ S) hbot)
      · right; ext x; exact iff_of_eq (congrArg (fun S : LieSubmodule ℂ P.𝔨ss _ ↦ x ∈ S) htop) }

private lemma spinHighestWeightIn𝔨_center_of_lie_center
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1) (z : center ℂ P.𝔨)
    (x : P.spinComponent σ) :
    ⁅(z : P.𝔨), x⁆ = P.spinHighestWeightIn𝔨 σ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ • x :=
  Subtype.ext <| P.lie_center_of_mem_lieSpan hσ z <| by
    change (x.1 : P.SpinModule) ∈
      (LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ} : Submodule ℂ P.SpinModule)
    rw [← P.spinComponent_eq_lieSpan_𝔨ss σ hσ]; exact x.2

private lemma spinHighestWeightIn𝔨_center_eq_of_equiv
    {σ₁ σ₂ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ₁ : σ₁ ∈ P.W1) (hσ₂ : σ₂ ∈ P.W1)
    (e : P.spinComponent σ₁ ≃ₗ⁅ℂ,P.𝔨⁆ P.spinComponent σ₂) (z : center ℂ P.𝔨) :
    P.spinHighestWeightIn𝔨 σ₁ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ =
      P.spinHighestWeightIn𝔨 σ₂ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ := by
  let v₁ : P.spinComponent σ₁ :=
    ⟨P.spinHighestWeightVector σ₁, P.spinHighestWeightVector_mem_spinComponent σ₁⟩
  have hmap := e.map_lie (x := (z : P.𝔨)) (m := v₁)
  simp only [LieModuleEquiv.coe_toLieModuleHom] at hmap
  rw [P.spinHighestWeightIn𝔨_center_of_lie_center hσ₁ z v₁, map_smul,
    P.spinHighestWeightIn𝔨_center_of_lie_center hσ₂ z (e v₁)] at hmap
  have hev₁ : e v₁ ≠ 0 := fun h0 ↦ P.spinHighestWeightVector_ne_zero σ₁
    (congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm)))
  have hdiff : (P.spinHighestWeightIn𝔨 σ₁ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩ -
      P.spinHighestWeightIn𝔨 σ₂ ⟨z.1, P.mem_𝔱In𝔨_of_mem_center z.2⟩) • e v₁ = 0 := by
    rw [sub_smul, hmap, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hev₁)

/-- For distinct `σ₁ ≠ σ₂` in `P.W1`, `P.spinComponent σ₁` and `P.spinComponent σ₂` are
non-isomorphic `P.𝔨`-modules. -/
theorem isEmpty_lieModuleEquiv_spinComponent_of_ne
    {σ₁ σ₂ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ₁ : σ₁ ∈ P.W1) (hσ₂ : σ₂ ∈ P.W1)
    (hne : σ₁ ≠ σ₂) : IsEmpty (P.spinComponent σ₁ ≃ₗ⁅ℂ,P.𝔨⁆ P.spinComponent σ₂) := by
  refine ⟨fun e ↦ hne ?_⟩
  let _ := P.isIrreducible_spinComponent_𝔨ss hσ₁
  let _ := P.isIrreducible_spinComponent_𝔨ss hσ₂
  have mk_hw : ∀ {σ}, σ ∈ P.W1 → TauCeti.IsHighestWeightVector P.b𝔨 (P.spinHighestWeight𝔨 σ)
      (⟨P.spinHighestWeightVector σ, P.spinHighestWeightVector_mem_spinComponent σ⟩ :
        P.spinComponent σ) := fun hσ ↦
    TauCeti.isHighestWeightVector_iff_forall_rootSpace.mpr
      ⟨fun h ↦ P.spinHighestWeightVector_ne_zero _ (congrArg Subtype.val h),
        fun t ↦ Subtype.ext (P.lie_𝔱𝔨_spinHighestWeightVector hσ t),
        fun _ hi _ hx ↦ Subtype.ext (P.lie_rootSpace_spinHighestWeightVector_eq_zero hσ hi hx)⟩
  let e_ss : P.spinComponent σ₁ ≃ₗ⁅ℂ,P.𝔨ss⁆ P.spinComponent σ₂ :=
    { e.toLinearEquiv with map_lie' := fun {x m} ↦ e.map_lie (x := P.𝔨ss.incl x) (m := m) }
  have hwt_ss : P.spinHighestWeight𝔨 σ₁ = P.spinHighestWeight𝔨 σ₂ :=
    (TauCeti.nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
      (mk_hw hσ₁) (mk_hw hσ₂)).mp ⟨e_ss⟩
  have hwt_full : P.spinHighestWeightIn𝔨 σ₁ = P.spinHighestWeightIn𝔨 σ₂ := by
    ext t; let q := P.𝔱In𝔨EquivProd t
    have ht_split : t = P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss q.1) +
        ⟨q.2.1, P.mem_𝔱In𝔨_of_mem_center q.2.2⟩ := Subtype.ext <| by
      change (t : P.𝔨) = (P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss q.1) : P.𝔨) + q.2.1
      rw [P.coe_𝔱ssTo𝔱In𝔨_𝔱𝔨To𝔱ss, P.coe_𝔱In𝔨EquivProd_fst, P.coe_𝔱In𝔨EquivProd_snd]
      exact (LieAlgebra.add_reductiveProjDerived_reductiveProjCenter ℂ P.𝔨 t.1).symm
    rw [ht_split, map_add, map_add, P.spinHighestWeightIn𝔨_𝔱𝔨To𝔱ss,
      P.spinHighestWeightIn𝔨_𝔱𝔨To𝔱ss, LinearMap.congr_fun hwt_ss q.1,
      P.spinHighestWeightIn𝔨_center_eq_of_equiv hσ₁ hσ₂ e q.2]
  have hρ : P.weylGroupIn𝔨Dual σ₁ P.rhoIn𝔨 = P.weylGroupIn𝔨Dual σ₂ P.rhoIn𝔨 := by
    rw [P.spinHighestWeightIn𝔨_def, P.spinHighestWeightIn𝔨_def] at hwt_full
    exact sub_left_inj.mp hwt_full
  exact P.injective_weylGroupIn𝔨Dual_rho hρ

private lemma directSum_coeLinearMap_eq_sum {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    [Fintype ι] [DecidableEq ι] (N : ι → Submodule ℂ M) (z : ⨁ j : ι, N j) :
    DirectSum.coeLinearMap N z = ∑ j : ι, (z j : M) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of j w =>
    rw [DirectSum.coeLinearMap_of, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; rw [DirectSum.of_eq_of_ne _ _ _ hk, ZeroMemClass.coe_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, hz₁, hz₂, ← Finset.sum_add_distrib]; rfl

private lemma exists_ne_zero_lieModuleHom_of_le_iSup {L M ι : Type*} [LieRing L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [Finite ι]
    (A : LieSubmodule ℂ L M) (S : ι → LieSubmodule ℂ L M)
    (hInd : iSupIndep fun i : ι ↦ (S i).toSubmodule)
    (hle : A ≤ ⨆ i : ι, S i) (v : A) (hv0 : v ≠ 0) :
    ∃ i : ι, ∃ h : A →ₗ⁅ℂ,L⁆ S i, h v ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let V : LieSubmodule ℂ L M := ⨆ i : ι, S i
  have hV_sub : V.toSubmodule = ⨆ i : ι, (S i).toSubmodule := by simp [V]
  let N : ι → Submodule ℂ V := fun i ↦ (S i).toSubmodule.comap V.toSubmodule.subtype
  have hN_top : (⨆ i : ι, N i) = ⊤ := by
    apply Submodule.map_injective_of_injective V.toSubmodule.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_iSup]
    refine (iSup_congr fun i ↦ ?_).trans hV_sub.symm
    change Submodule.map V.toSubmodule.subtype ((S i).toSubmodule.comap V.toSubmodule.subtype) = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]
    exact (le_iSup (fun j : ι ↦ (S j).toSubmodule) i).trans hV_sub.symm.le
  let f : (⨁ i : ι, N i) ≃ₗ[ℂ] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap N)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd.comap_subtype hN_top)
  have hf_sum : ∀ z : (⨁ i : ι, N i), (f z : V) = ∑ i : ι, (z i : V) := fun z ↦
    directSum_coeLinearMap_eq_sum N z
  let ιAV : A →ₗ⁅ℂ,L⁆ V :=
    { toFun := fun y ↦ ⟨y.1, hle y.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ Subtype.ext rfl }
  have hv_ne0 : f.symm (ιAV v) ≠ 0 := fun h0 ↦ hv0 <| Subtype.ext <|
    congrArg (fun u : V ↦ u.1) (f.symm.injective (h0.trans (map_zero f.symm).symm))
  obtain ⟨i, hi0⟩ : ∃ i : ι, f.symm (ιAV v) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne0 (DFinsupp.ext hall)
  let proj : V →ₗ⁅ℂ,L⁆ S i :=
    { toFun := fun y ↦ ⟨((f.symm y i : N i) : V).1, (f.symm y i).2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by rw [map_add, DirectSum.add_apply]; rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| by rw [map_smul, DirectSum.smul_apply]; rfl
      map_lie' := fun {x y} ↦ Subtype.ext <| by
        let g : ⨁ j : ι, N j := ∑ j : ι, DirectSum.of (fun j : ι ↦ N j) j
          ⟨⟨⁅x, ((f.symm y j : N j) : V).1⁆, V.lie_mem ((f.symm y j : N j) : V).2⟩,
            (S j).lie_mem (f.symm y j).2⟩
        have hfg : f g = ⁅x, y⁆ := Subtype.ext <| by
          change ((f g : V) : M) = ⁅x, y.1⁆
          have hcg : DirectSum.coeLinearMap N g = ∑ j : ι,
              (⟨⁅x, ((f.symm y j : N j) : V).1⁆, V.lie_mem ((f.symm y j : N j) : V).2⟩ : V) := by
            dsimp [g]; rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ DirectSum.coeLinearMap_of N j _
          have hy_sum : y.1 = ∑ j : ι, ((f.symm y j : N j) : V).1 := by
            have := congrArg (fun u : V ↦ u.1) (f.apply_symm_apply y).symm
            rw [hf_sum] at this; exact this.trans (by simp)
          change ((DirectSum.coeLinearMap N g : V) : M) = _
          rw [hcg, AddSubmonoidClass.coe_finsetSum, hy_sum, lie_sum]
        rw [(f.symm_apply_eq).mpr hfg.symm]
        have hgτ : (g i : N i) =
            ⟨⟨⁅x, ((f.symm y i : N i) : V).1⁆, V.lie_mem ((f.symm y i : N i) : V).2⟩,
              (S i).lie_mem (f.symm y i).2⟩ := by
          dsimp [g]; rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
          · exact DirectSum.of_eq_same i _
          · intro j _ hj; exact DirectSum.of_eq_of_ne j i _ hj.symm
          · intro h; exact absurd (Finset.mem_univ i) h
        exact congrArg (fun u : N i ↦ (u.1 : M)) hgτ }
  exact ⟨i, proj.comp ιAV,
    fun h0 ↦ hi0 (Subtype.ext (Subtype.ext (congrArg (fun u : S i ↦ u.1) h0)))⟩

private lemma disjoint_spinComponent_biSup
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσW : σ ∈ P.W1)
    {T' : Finset (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hT'W : ∀ τ ∈ T', τ ∈ P.W1) (hσT' : σ ∉ T')
    (ih' : iSupIndep fun τ : T' ↦ (P.spinComponent τ.1).toSubmodule) :
    Disjoint (P.spinComponent σ).toSubmodule (⨆ τ : T', P.spinComponent τ.1).toSubmodule := by
  classical
  let M₁ := P.spinComponent σ
  let M₂ : LieSubmodule ℂ P.𝔨 P.SpinModule := ⨆ τ : T', P.spinComponent τ.1
  rw [Submodule.disjoint_def]; intro x hx₁ hx₂; by_contra hx0
  let _ := P.isIrreducible_spinComponent hσW
  have hirr₁ := P.isIrreducible_spinComponent hσW
  have hne_bot : (M₁ ⊓ M₂).comap M₁.incl ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨x, hx₁⟩ : M₁) ∈ (M₁ ⊓ M₂).comap M₁.incl := ⟨hx₁, hx₂⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem; exact hx0 (congrArg Subtype.val hmem)
  have htop : (M₁ ⊓ M₂).comap M₁.incl = ⊤ := (hirr₁.eq_bot_or_eq_top _).resolve_left hne_bot
  have hle : M₁ ≤ M₂ := fun y hy ↦
    (show (⟨y, hy⟩ : M₁) ∈ (M₁ ⊓ M₂).comap M₁.incl by rw [htop]; trivial).2
  let v : M₁ := ⟨P.spinHighestWeightVector σ, P.spinHighestWeightVector_mem_spinComponent σ⟩
  have hv0 : v ≠ 0 := fun h0 ↦ P.spinHighestWeightVector_ne_zero σ (congrArg Subtype.val h0)
  obtain ⟨τ, hom, hhom⟩ := exists_ne_zero_lieModuleHom_of_le_iSup M₁
    (fun τ : T' ↦ P.spinComponent τ.1) ih' hle v hv0
  have hne_hom : hom ≠ 0 := fun h0 ↦ hhom (by rw [h0]; rfl)
  let _ := P.isIrreducible_spinComponent (hT'W τ.1 τ.2)
  exact (P.isEmpty_lieModuleEquiv_spinComponent_of_ne hσW (hT'W τ.1 τ.2)
    (fun heq ↦ hσT' (heq ▸ τ.2))).elim
    (TauCeti.LieModule.nonempty_lieModuleEquiv_of_ne_zero hne_hom).some

private lemma iSupIndep_finset {T : Finset (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hT : ∀ σ ∈ T, σ ∈ P.W1) : iSupIndep fun σ : T ↦ (P.spinComponent σ.1).toSubmodule := by
  classical
  induction T using Finset.induction_on with
  | empty => intro i; exact False.elim (Finset.notMem_empty i.1 i.2)
  | @insert σ T' hσT' ih =>
    have hσW : σ ∈ P.W1 := hT σ (Finset.mem_insert_self σ T')
    have hT'W : ∀ τ ∈ T', τ ∈ P.W1 := fun τ hτ ↦ hT τ (Finset.mem_insert_of_mem hτ)
    have hdisj := P.disjoint_spinComponent_biSup hσW hT'W hσT' (ih hT'W)
    have hM₂_sub : (⨆ τ : T', P.spinComponent τ.1).toSubmodule =
        ⨆ τ : T', (P.spinComponent τ.1).toSubmodule := by simp
    let eSum : (↥(insert σ T')) ≃ Unit ⊕ T' :=
      { toFun := fun x ↦ if hx : x.1 = σ then Sum.inl () else Sum.inr
          ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        invFun := Sum.elim (fun _ ↦ ⟨σ, Finset.mem_insert_self σ T'⟩)
          fun y ↦ ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        left_inv := fun ⟨x, hx⟩ ↦ by dsimp; split_ifs with h <;> simp [h]
        right_inv := fun y ↦ by
          rcases y with _ | ⟨y, hy⟩
          · simp
          · have hne : y ≠ σ := fun h ↦ hσT' (h ▸ hy); simp [hne] }
    have hcomb := iSupIndep.sum_elim
      (fun _ ↦ by simp : iSupIndep (fun _ : Unit ↦ (P.spinComponent σ).toSubmodule))
      (ih hT'W) (by rw [iSup_unique]; exact hdisj.mono_right hM₂_sub.symm.le)
    have heq : ((Sum.elim (fun _ : Unit ↦ (P.spinComponent σ).toSubmodule)
        (fun τ : T' ↦ (P.spinComponent τ.1).toSubmodule)) ∘ eSum) =
        fun x : ↥(insert σ T') ↦ (P.spinComponent x.1).toSubmodule := by
      funext ⟨x, _⟩; dsimp [eSum]; split_ifs with h <;> simp [h]
    exact heq ▸ hcomb.comp eSum.injective

/-- The submodules `P.spinComponent σ` for `σ ∈ P.W1` are mutually independent inside
`P.SpinModule`. -/
theorem iSupIndep_spinComponent :
    iSupIndep fun σ : P.W1 ↦ (P.spinComponent σ.1).toSubmodule :=
  P.iSupIndep_finset fun _ h ↦ h

end KostantDecompPart1

section KostantDecomp

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-! ### Kostant's Weyl Character Identity and Exhaustion -/

private noncomputable def thetaIntWeights : AddSubgroup (Module.Dual ℂ P.𝔱ss) where
  carrier := {μ | ∃ n : ℤ, μ P.tTheta = (n : ℂ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by simp [hm, hn]⟩
  neg_mem' := fun {a} ⟨m, hm⟩ ↦ ⟨-m, by simp [hm]⟩

private noncomputable def thetaIntVal : P.thetaIntWeights →+ ℤ where
  toFun μ := μ.2.choose
  map_zero' := Int.cast_injective (α := ℂ) (by
    simpa using (P.thetaIntWeights.zero_mem).choose_spec.symm)
  map_add' μ ν := Int.cast_injective (α := ℂ) <| by
    have h1 := μ.2.choose_spec
    have h2 := ν.2.choose_spec
    have h3 := (P.thetaIntWeights.add_mem μ.2 ν.2).choose_spec
    push_cast
    change _ = ((μ.2.choose : ℂ) + (ν.2.choose : ℂ))
    rw [← h1, ← h2, ← h3]; simp

private lemma thetaIntVal_spec (μ : P.thetaIntWeights) :
    (P.thetaIntVal μ : ℂ) = μ.1 P.tTheta :=
  μ.2.choose_spec.symm

private noncomputable def thetaTwistHom :
    AddMonoidAlgebra ℤ P.thetaIntWeights →ₐ[ℤ] AddMonoidAlgebra ℤ P.thetaIntWeights :=
  AddMonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ P.thetaIntWeights) P.thetaIntWeights
    { toFun := fun μ ↦
        AddMonoidAlgebra.single (Multiplicative.toAdd μ)
          (Int.negOnePow (P.thetaIntVal (Multiplicative.toAdd μ)) : ℤ)
      map_one' := by simp only [toAdd_one, map_zero, Int.negOnePow_zero, Units.val_one]; rfl
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, map_add, Int.negOnePow_add, Units.val_mul,
          AddMonoidAlgebra.single_mul_single] }

private lemma thetaTwistHom_single (μ : P.thetaIntWeights) (c : ℤ) :
    P.thetaTwistHom (AddMonoidAlgebra.single μ c) =
      AddMonoidAlgebra.single μ (c * (Int.negOnePow (P.thetaIntVal μ) : ℤ)) := by
  have hs : AddMonoidAlgebra.single μ c = c • AddMonoidAlgebra.single μ (1 : ℤ) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]
  simp only [thetaTwistHom, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, AddMonoidAlgebra.smul_single, smul_eq_mul, one_mul]

private lemma smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights
    (w : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    w • P.rho𝔤 - P.rho𝔤 ∈ P.thetaIntWeights := by
  rw [P.rho𝔤_def, TauCeti.smul_weylVector_sub_weylVector]
  refine P.thetaIntWeights.neg_mem (P.thetaIntWeights.sum_mem fun j _ ↦ ?_)
  obtain ⟨m, hm, _⟩ := P.exists_int_root_tTheta j; exact ⟨m, hm⟩

private lemma isIntegralWeight_weylGroup_smul
    (w : (IsKilling.rootSystem P.𝔱ss).weylGroup) {μ : Module.Dual ℂ P.𝔱ss}
    (hμ : TauCeti.IsIntegralWeight (L := 𝔤ss 𝔤) (H := P.𝔱ss) μ) :
    TauCeti.IsIntegralWeight (L := 𝔤ss 𝔤) (H := P.𝔱ss) (w • μ) := by
  rcases w with ⟨w_aut, hw⟩
  induction hw using RootPairing.weylGroup.induction generalizing μ with
  | mem i =>
    let R := IsKilling.rootSystem P.𝔱ss
    have hsub : (⟨_, Subgroup.subset_closure (Set.mem_range_self i)⟩ : R.weylGroup) • μ =
        μ - (TauCeti.coweightPairing μ i) • R.root i := by
      rw [show (⟨_, Subgroup.subset_closure (Set.mem_range_self i)⟩ : R.weylGroup) =
        RootPairing.weylGroup.ofIdx R i from rfl, RootPairing.weylGroup.ofIdx_smul,
        RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply]
      change μ - μ (R.coroot i) • R.root i = _
      rw [← TauCeti.intCast_coweightPairing (K := ℂ) hμ i, Int.cast_smul_eq_zsmul]
    change TauCeti.IsIntegralWeight
      ((⟨_, Subgroup.subset_closure (Set.mem_range_self i)⟩ : R.weylGroup) • μ)
    rw [hsub, ← TauCeti.mem_integralWeightLattice_iff]
    exact (TauCeti.integralWeightLattice P.𝔱ss).sub_mem
      (TauCeti.mem_integralWeightLattice_iff.mpr hμ)
      ((TauCeti.integralWeightLattice P.𝔱ss).smul_mem _ (TauCeti.root_mem_integralWeightLattice i))
  | one => simpa using hμ
  | mul x y hx hy ihx ihy =>
    change TauCeti.IsIntegralWeight
      ((⟨x, hx⟩ * ⟨y, hy⟩ : (IsKilling.rootSystem P.𝔱ss).weylGroup) • μ)
    rw [mul_smul]; exact ihx (ihy hμ)

private lemma weylEmbed_ofIdx_smul (i : P.𝔱𝔨.root) (μ : Module.Dual ℂ P.𝔱ss) :
    P.weylEmbed (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i) • μ =
      μ - μ ((IsKilling.rootSystem P.𝔱ss).coroot (P.lift𝔨Root i)) •
        (P.lift𝔨Root i).1.toLinear := by
  let R := IsKilling.rootSystem P.𝔱ss
  rw [P.weylEmbed_ofIdx, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply]
  change μ - μ (R.coroot (P.lift𝔨Root i)) • R.root (P.lift𝔨Root i) = _
  rw [LieAlgebra.IsKilling.rootSystem_root_apply]

private lemma even_eval_tTheta_sub_of_eq
    (tTheta : P.𝔱ss) (μ ν r : Module.Dual ℂ P.𝔱ss) (c k : ℤ)
    (hν : ν = μ - (c : ℂ) • r) (hr : r tTheta = ((2 * k : ℤ) : ℂ)) :
    (ν - μ) tTheta = ((2 * (-c * k) : ℤ) : ℂ) := by
  rw [hν, sub_sub_cancel_left, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, hr]
  push_cast; ring

private lemma even_thetaIntVal_weylEmbed_ofIdx
    (i : P.𝔱𝔨.root) (μ : Module.Dual ℂ P.𝔱ss)
    (hμ : TauCeti.IsIntegralWeight (L := 𝔤ss 𝔤) (H := P.𝔱ss) μ) :
    ∃ k : ℤ, (P.weylEmbed (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i) • μ - μ)
        P.tTheta = ((2 * k : ℤ) : ℂ) := by
  let ex := P.exists_int_root_tTheta (P.lift𝔨Root i)
  let hk := even_iff_exists_two_mul.mp (ex.choose_spec.2.1.mpr (P.isCompactRoot_lift𝔨Root i))
  have hcor : μ ((IsKilling.rootSystem P.𝔱ss).coroot (P.lift𝔨Root i)) =
      ((TauCeti.coweightPairing μ (P.lift𝔨Root i) : ℤ) : ℂ) :=
    (IsKilling.rootSystem_coroot_apply P.𝔱ss (P.lift𝔨Root i)).symm ▸
      (TauCeti.intCast_coweightPairing (K := ℂ) hμ (P.lift𝔨Root i)).symm
  have hν : P.weylEmbed (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i) • μ =
      μ - ((TauCeti.coweightPairing μ (P.lift𝔨Root i) : ℤ) : ℂ) •
        (P.lift𝔨Root i).1.toLinear :=
    (P.weylEmbed_ofIdx_smul i μ).trans
      (congrArg (fun z : ℂ ↦ μ - z • (P.lift𝔨Root i).1.toLinear) hcor)
  exact ⟨-(TauCeti.coweightPairing μ (P.lift𝔨Root i)) * hk.choose,
    P.even_eval_tTheta_sub_of_eq P.tTheta μ _ (P.lift𝔨Root i).1.toLinear
      (TauCeti.coweightPairing μ (P.lift𝔨Root i)) hk.choose hν
      (ex.choose_spec.1.trans (congrArg (Int.cast (R := ℂ)) hk.choose_spec))⟩

private lemma even_eval_tTheta_one {H G : Type*} [Monoid H] [Monoid G]
    [MulAction G (Module.Dual ℂ P.𝔱ss)] (f : H →* G) (tTheta : P.𝔱ss) (μ : Module.Dual ℂ P.𝔱ss) :
    (f 1 • μ - μ) tTheta = ((2 * (0 : ℤ) : ℤ) : ℂ) := by
  rw [map_one, one_smul, sub_self, LinearMap.zero_apply]; norm_num

private lemma even_eval_tTheta_mul_step {H G : Type*} [Monoid H] [Monoid G]
    [MulAction G (Module.Dual ℂ P.𝔱ss)]
    (f : H →* G) (tTheta : P.𝔱ss) (a b : H) (μ : Module.Dual ℂ P.𝔱ss) (k₁ k₂ : ℤ)
    (h1 : (f a • (f b • μ) - f b • μ) tTheta = ((2 * k₁ : ℤ) : ℂ))
    (h2 : (f b • μ - μ) tTheta = ((2 * k₂ : ℤ) : ℂ)) :
    (f (a * b) • μ - μ) tTheta = ((2 * (k₁ + k₂) : ℤ) : ℂ) := by
  rw [map_mul, mul_smul, ← sub_add_sub_cancel (f a • (f b • μ)) (f b • μ) μ,
    LinearMap.add_apply, h1, h2]; push_cast; ring

private lemma even_thetaIntVal_weylEmbed_sub
    (u : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) (μ : Module.Dual ℂ P.𝔱ss)
    (hμ : TauCeti.IsIntegralWeight (L := 𝔤ss 𝔤) (H := P.𝔱ss) μ) :
    ∃ k : ℤ, (P.weylEmbed u • μ - μ) P.tTheta = ((2 * k : ℤ) : ℂ) := by
  rcases u with ⟨u_aut, hu⟩
  induction hu using RootPairing.weylGroup.induction generalizing μ with
  | mem i => exact P.even_thetaIntVal_weylEmbed_ofIdx i μ hμ
  | one => exact ⟨0, P.even_eval_tTheta_one P.weylEmbed P.tTheta μ⟩
  | mul x y hx hy ihx ihy =>
    have hy_ev := ihy μ hμ
    have hx_ev := ihx (P.weylEmbed ⟨y, hy⟩ • μ)
      (P.isIntegralWeight_weylGroup_smul (P.weylEmbed ⟨y, hy⟩) hμ)
    exact ⟨hx_ev.choose + hy_ev.choose, P.even_eval_tTheta_mul_step P.weylEmbed P.tTheta
      ⟨x, hx⟩ ⟨y, hy⟩ μ hx_ev.choose hy_ev.choose hx_ev.choose_spec hy_ev.choose_spec⟩

private lemma weylSign_weylEmbed (u : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) :
    TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 (P.weylEmbed u) =
      TauCeti.weylSign (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u := by
  let f : (IsKilling.rootSystem P.𝔱𝔨).weylGroup →* ℤˣ :=
    (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤).comp P.weylEmbed
  have hf : ∀ i : P.𝔱𝔨.root,
      f (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i) = -1 := fun i ↦ by
    simp only [f, MonoidHom.comp_apply, P.weylEmbed_ofIdx, TauCeti.weylSign_ofIdx]
  exact congrFun (congrArg DFunLike.coe
    (TauCeti.eq_weylSign_of_forall_ofIdx (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 hf)) u

private lemma comp_weylEmbed_mul_smul {H G : Type*} [Monoid H] [Monoid G]
    [MulAction G (Module.Dual ℂ P.𝔱ss)] [MulAction H (Module.Dual ℂ P.𝔱𝔨)]
    (f : H →* G) (a b : H) (μ : Module.Dual ℂ P.𝔱ss)
    (h1 : (f b • μ).comp P.𝔱𝔨To𝔱ss.toLinearMap = b • (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap))
    (h2 : (f a • (f b • μ)).comp P.𝔱𝔨To𝔱ss.toLinearMap =
      a • ((f b • μ).comp P.𝔱𝔨To𝔱ss.toLinearMap)) :
    (f (a * b) • μ).comp P.𝔱𝔨To𝔱ss.toLinearMap =
      (a * b) • (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap) := by
  rw [map_mul, mul_smul, mul_smul, h2, h1]

private lemma comp_𝔱𝔨To𝔱ss_weylEmbed_smul
    (u : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) (μ : Module.Dual ℂ P.𝔱ss) :
    (P.weylEmbed u • μ).comp P.𝔱𝔨To𝔱ss.toLinearMap = u • (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap) := by
  rcases u with ⟨u_aut, hu⟩
  induction hu using RootPairing.weylGroup.induction generalizing μ with
  | mem i =>
    change (P.weylEmbed (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i) • μ).comp
        P.𝔱𝔨To𝔱ss.toLinearMap =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem P.𝔱𝔨) i •
        (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap)
    rw [P.weylEmbed_ofIdx_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
      LinearMap.sub_comp, LinearMap.smul_comp]
    congr 1; congr 1
    · change μ ((IsKilling.rootSystem P.𝔱ss).coroot (P.lift𝔨Root i)) =
        (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap) (IsKilling.coroot i.1)
      rw [IsKilling.rootSystem_coroot_apply, P.coroot_lift𝔨Root]; rfl
    · rw [P.toLinear_lift𝔨Root, IsKilling.rootSystem_root_apply]
      ext t; exact P.lift𝔨Dual_apply_𝔱𝔨To𝔱ss i.1.toLinear t
  | one =>
    have hsm : P.weylEmbed ⟨1, Subgroup.one_mem _⟩ • μ = μ :=
      (congrArg (· • μ) (map_one P.weylEmbed :
        P.weylEmbed ⟨1, Subgroup.one_mem _⟩ = 1)).trans (MulAction.one_smul μ)
    have h1 : (1 : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) •
        (μ.comp P.𝔱𝔨To𝔱ss.toLinearMap) = μ.comp P.𝔱𝔨To𝔱ss.toLinearMap :=
      one_smul _ _
    exact (congrArg (·.comp P.𝔱𝔨To𝔱ss.toLinearMap) hsm).trans h1.symm
  | mul x y hx hy ihx ihy =>
    exact P.comp_weylEmbed_mul_smul P.weylEmbed ⟨x, hx⟩ ⟨y, hy⟩ μ (ihy μ) (ihx _)

private lemma formalCharacter_irreducibleQuotient_zero_𝔤 :
    let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
      (TauCeti.isDominantIntegral_zero (b := P.b𝔤))
    TauCeti.formalCharacter ℂ P.𝔱ss
        (TauCeti.irreducibleQuotient P.b𝔤 (0 : Module.Dual ℂ P.𝔱ss)) = 1 := by
  classical
  intro _; let M₀ := TauCeti.irreducibleQuotient P.b𝔤 (0 : Module.Dual ℂ P.𝔱ss)
  have hv0 := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator P.b𝔤
    (0 : Module.Dual ℂ P.𝔱ss)
  have hsum := TauCeti.sum_formalCharacter_coeff_eq_finrank ℂ P.𝔱ss M₀
  rw [TauCeti.finrank_irreducibleQuotient_zero P.b𝔤, Nat.cast_one, Finsupp.sum] at hsum
  have h0_le : 1 ≤ (TauCeti.formalCharacter ℂ P.𝔱ss M₀).coeff (0 : Module.Dual ℂ P.𝔱ss) := by
    rw [TauCeti.formalCharacter_coeff]
    exact Nat.cast_le.mpr (Submodule.one_le_finrank_iff.mpr fun hbot ↦
      hv0.ne_zero ((Submodule.mem_bot ℂ).mp (hbot ▸ hv0.mem_genWeightSpace)))
  have hcoeff0 : (TauCeti.formalCharacter ℂ P.𝔱ss M₀).coeff (0 : Module.Dual ℂ P.𝔱ss) = 1 := by
    by_contra hne; have hgt := lt_of_le_of_ne h0_le (Ne.symm hne)
    have hle := Finset.single_le_sum
      (fun χ _ ↦ TauCeti.formalCharacter_coeff_nonneg (K := ℂ) (L := P.𝔱ss) (M := M₀) χ)
      (a := (0 : Module.Dual ℂ P.𝔱ss)) (Finsupp.mem_support_iff.mpr (lt_trans zero_lt_one hgt).ne')
    change (TauCeti.formalCharacter ℂ P.𝔱ss M₀).coeff 0 ≤ _ at hle; omega
  ext χ; rw [AddMonoidAlgebra.one_def]
  change _ = (Finsupp.single (0 : Module.Dual ℂ P.𝔱ss) (1 : ℤ)) χ; rw [Finsupp.single_apply]
  by_cases hχ : χ = 0
  · subst hχ; rw [ite_eq_left rfl]; exact hcoeff0
  · simp only [Ne.symm hχ, ↓reduceIte]; by_contra hpos
    have hge1 : 1 ≤ (TauCeti.formalCharacter ℂ P.𝔱ss M₀).coeff χ := lt_of_le_of_ne
      (TauCeti.formalCharacter_coeff_nonneg (K := ℂ) (L := P.𝔱ss) (M := M₀) χ) (Ne.symm hpos)
    have hsum_ge := Finset.add_le_sum
      (fun a _ ↦ TauCeti.formalCharacter_coeff_nonneg (K := ℂ) (L := P.𝔱ss) (M := M₀) a)
      (Finsupp.mem_support_iff.mpr (by rw [hcoeff0]; norm_num))
      (Finsupp.mem_support_iff.mpr hpos) (Ne.symm hχ)
    rw [hsum, hcoeff0] at hsum_ge; omega

private lemma weylDenominator_eq_weylNumerator_zero_𝔤
    [Fintype (IsKilling.rootSystem P.𝔱ss).weylGroup] :
    TauCeti.weylDenominator (IsKilling.rootSystem P.𝔱ss) P.b𝔤 =
      TauCeti.weylNumerator (IsKilling.rootSystem P.𝔱ss) P.b𝔤 0 := by
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    (TauCeti.isDominantIntegral_zero (b := P.b𝔤))
  have hg := TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator P.b𝔤 (0 : Module.Dual ℂ P.𝔱ss))
    (TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top P.b𝔤 0)
  rw [P.formalCharacter_irreducibleQuotient_zero_𝔤, one_mul] at hg; exact hg

private lemma negOnePow_thetaIntVal_eq_of_mul_smul
    {G : Type*} [Monoid G] [MulAction G (Module.Dual ℂ P.𝔱ss)]
    (x y : P.thetaIntWeights) (w₁ w₂ : G) (ν : Module.Dual ℂ P.𝔱ss) (k : ℤ)
    (hx : (x : Module.Dual ℂ P.𝔱ss) = (w₁ * w₂) • ν - P.rho𝔤)
    (hy : (y : Module.Dual ℂ P.𝔱ss) = w₂ • ν - P.rho𝔤)
    (hk : (w₁ • (w₂ • ν) - w₂ • ν) P.tTheta = ((2 * k : ℤ) : ℂ)) :
    Int.negOnePow (P.thetaIntVal x) = Int.negOnePow (P.thetaIntVal y) := by
  have hev : Even (P.thetaIntVal x - P.thetaIntVal y) := by
    refine ⟨k, Int.cast_injective (α := ℂ) ?_⟩
    rw [Int.cast_sub, P.thetaIntVal_spec, P.thetaIntVal_spec]
    have hdiff : (x : Module.Dual ℂ P.𝔱ss) - (y : Module.Dual ℂ P.𝔱ss) =
        w₁ • (w₂ • ν) - w₂ • ν := by rw [hx, hy, mul_smul, sub_sub_sub_cancel_right]
    rw [← LinearMap.sub_apply, hdiff, hk]; push_cast; ring
  rw [show P.thetaIntVal x = (P.thetaIntVal x - P.thetaIntVal y) + P.thetaIntVal y from
      (sub_add_cancel _ _).symm, Int.negOnePow_add, Int.negOnePow_even _ hev, one_mul]

private lemma weylSign_mul_self_cancel {G H : Type*} [Group G] [Group H]
    (s₁ : G →* ℤˣ) (s₂ : H →* ℤˣ) (f : H →* G) (hs : ∀ u, s₁ (f u) = s₂ u) (u : H) (σ : G) :
    (s₁ (f u * σ) : ℤ) * (s₁ σ : ℤ) = (s₂ u : ℤ) := by
  rw [map_mul, Units.val_mul, hs u, mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, mul_one]

private lemma sign_thetaTwist_weylEmbed_mul
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1)
    (u : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) :
    (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 (P.weylEmbed u * σ) : ℤ) *
      (Int.negOnePow (P.thetaIntVal
        ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤,
          P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩) : ℤ) =
      TauCeti.weylSign (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u := by
  have hρ : TauCeti.IsIntegralWeight (L := 𝔤ss 𝔤) (H := P.𝔱ss) P.rho𝔤 := by
    rw [P.rho𝔤_def]; exact TauCeti.isDominantIntegral_weylVector.isIntegralWeight
  have hex := P.even_thetaIntVal_weylEmbed_sub u (σ • P.rho𝔤)
    (P.isIntegralWeight_weylGroup_smul σ hρ)
  let x : P.thetaIntWeights := ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤,
    P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩
  let y : P.thetaIntWeights := ⟨σ • P.rho𝔤 - P.rho𝔤, P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights σ⟩
  have hpow_eq := P.negOnePow_thetaIntVal_eq_of_mul_smul x y (P.weylEmbed u) σ P.rho𝔤
    hex.choose rfl rfl hex.choose_spec
  have hcast : P.thetaIntVal y = -∑ j ∈ P.invNoncompact σ, (P.exists_int_root_tTheta j).choose := by
    apply Int.cast_injective (α := ℂ)
    rw [P.thetaIntVal_spec]; change (σ • P.rho𝔤 - P.rho𝔤) P.tTheta = _
    rw [P.smul_rho𝔤_sub_rho𝔤_eq_neg_sum hσ]
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, LieModule.Weight.toLinear_apply,
      Int.cast_neg, Int.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (P.exists_int_root_tTheta j).choose_spec.1
  have hev_diff : Even (P.thetaIntVal y - ((P.invNoncompact σ).card : ℤ)) := by
    classical
    have hsum_ev : ∀ s : Finset P.𝔱ss.root, (∀ j ∈ s, j ∈ P.invNoncompact σ) →
        Even (∑ j ∈ s, ((P.exists_int_root_tTheta j).choose + 1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hj ih =>
        intro hs; rw [Finset.sum_insert hj]
        refine Even.add ?_ (ih fun a ha ↦ hs a (Finset.mem_insert_of_mem ha))
        obtain ⟨t, ht⟩ := (P.exists_int_root_tTheta j).choose_spec.2.2.mpr
          (P.mem_noncompactPosRoots.mp (P.mem_invNoncompact.mp
            (hs j (Finset.mem_insert_self j s))).1).2
        exact ⟨t + 1, by omega⟩
    rw [hcast, show (-∑ j ∈ P.invNoncompact σ, (P.exists_int_root_tTheta j).choose) -
        ((P.invNoncompact σ).card : ℤ) =
        -(∑ j ∈ P.invNoncompact σ, ((P.exists_int_root_tTheta j).choose + 1)) by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring]
    exact even_neg.mpr (hsum_ev (P.invNoncompact σ) fun _ hj ↦ hj)
  have hpowσ : Int.negOnePow (P.thetaIntVal y) =
      TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ := by
    rw [show P.thetaIntVal y = (P.thetaIntVal y - ((P.invNoncompact σ).card : ℤ)) +
          ((P.invNoncompact σ).card : ℤ) from (sub_add_cancel _ _).symm,
      Int.negOnePow_add, Int.negOnePow_even _ hev_diff, one_mul]
    have hcard : (P.invNoncompact σ).card =
        (TauCeti.inversions (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ⁻¹).ncard := by
      rw [P.invNoncompact_eq_inversionsFinset hσ, TauCeti.card_inversionsFinset]
    have hinv_sign : TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ⁻¹ =
        TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ := by
      rw [map_inv]; exact Int.units_inv_eq_self _
    rw [← hinv_sign, TauCeti.weylSign_apply, ← hcard, Int.negOnePow_def, zpow_natCast]
  exact (congrArg (fun z : ℤˣ ↦ (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤
    (P.weylEmbed u * σ) : ℤ) * (z : ℤ)) (hpow_eq.trans hpowσ)).trans
    (weylSign_mul_self_cancel (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤)
      (TauCeti.weylSign (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨) P.weylEmbed P.weylSign_weylEmbed u σ)

private lemma char_spinSpan_eq_weylNumerator [Fintype (IsKilling.rootSystem P.𝔱𝔨).weylGroup]
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1) :
    let S₀ := LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ}
    TauCeti.formalCharacter ℂ P.𝔱𝔨 S₀ * TauCeti.weylDenominator (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 =
      TauCeti.weylNumerator (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 (P.spinHighestWeight𝔨 σ) := by
  intro S₀
  let v₀ : S₀ := ⟨P.spinHighestWeightVector σ, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have hv₀ : TauCeti.IsHighestWeightVector P.b𝔨 (P.spinHighestWeight𝔨 σ) v₀ := by
    have hv := P.isHighestWeightVector_spinHighestWeightVector hσ
    exact TauCeti.isHighestWeightVector_iff_forall_rootSpace.mpr
      ⟨fun h0 ↦ hv.ne_zero (congrArg Subtype.val h0), fun t ↦ Subtype.ext (hv.lie_eq_smul t),
        fun i hi x hx ↦ Subtype.ext (hv.lie_eq_zero_of_mem_rootSpace hi hx)⟩
  have hgen : LieSubmodule.lieSpan ℂ P.𝔨ss {v₀} = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨z, hz, hzy⟩ := (LieSubmodule.lieSpan_le.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨v₀, LieSubmodule.subset_lieSpan (Set.mem_singleton _), rfl⟩ :
      S₀ ≤ (LieSubmodule.lieSpan ℂ P.𝔨ss {v₀}).map S₀.incl) y.2
    exact (Subtype.ext hzy : z = y) ▸ hz
  exact TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator hv₀ hgen

private noncomputable def thetaRoot (j : P.𝔱ss.root) : P.thetaIntWeights :=
  ⟨j.1.toLinear, let ⟨m, hm, _⟩ := P.exists_int_root_tTheta j; ⟨m, hm⟩⟩

private noncomputable def thetaWeylDenom : AddMonoidAlgebra ℤ P.thetaIntWeights :=
  ∏ i ∈ TauCeti.posRootsFinset (IsKilling.rootSystem P.𝔱ss) P.b𝔤,
    (1 - AddMonoidAlgebra.single (-P.thetaRoot i) (1 : ℤ))

private noncomputable def resDual : P.thetaIntWeights →+ Module.Dual ℂ P.𝔱𝔨 where
  toFun μ := μ.1.comp P.𝔱𝔨To𝔱ss.toLinearMap; map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma smul_rho𝔤_sub_rho𝔤_eq_dotAction (w : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    w • P.rho𝔤 - P.rho𝔤 = TauCeti.dotAction (IsKilling.rootSystem P.𝔱ss) P.b𝔤 w 0 := by
  rw [TauCeti.dotAction_def, zero_add, P.rho𝔤_def]

private lemma theta_weylDenominator_eq_numerator [Fintype (IsKilling.rootSystem P.𝔱ss).weylGroup] :
    P.thetaWeylDenom = ∑ w : (IsKilling.rootSystem P.𝔱ss).weylGroup,
        AddMonoidAlgebra.single ⟨w • P.rho𝔤 - P.rho𝔤, P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights w⟩
          (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 w : ℤ) := by
  let f : AddMonoidAlgebra ℤ P.thetaIntWeights →ₐ[ℤ] AddMonoidAlgebra ℤ (Module.Dual ℂ P.𝔱ss) :=
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.thetaIntWeights.subtype
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  change f P.thetaWeylDenom = f _; rw [thetaWeylDenom, map_prod, map_sum]
  have hL : (∏ x ∈ TauCeti.posRootsFinset (IsKilling.rootSystem P.𝔱ss) P.b𝔤,
      f (1 - AddMonoidAlgebra.single (-P.thetaRoot x) (1 : ℤ))) =
      TauCeti.weylDenominator (IsKilling.rootSystem P.𝔱ss) P.b𝔤 := by
    rw [TauCeti.weylDenominator_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    simp [thetaRoot, LieAlgebra.IsKilling.rootSystem_root_apply]
  have hR : (∑ w : (IsKilling.rootSystem P.𝔱ss).weylGroup, f (AddMonoidAlgebra.single
      ⟨w • P.rho𝔤 - P.rho𝔤, P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights w⟩
      (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 w : ℤ))) =
      TauCeti.weylNumerator (IsKilling.rootSystem P.𝔱ss) P.b𝔤 0 := by
    rw [TauCeti.weylNumerator_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    exact congrArg (fun μ : Module.Dual ℂ P.𝔱ss ↦ AddMonoidAlgebra.single μ _)
      (P.smul_rho𝔤_sub_rho𝔤_eq_dotAction w)
  rw [hL, hR, P.weylDenominator_eq_weylNumerator_zero_𝔤]

private lemma resAlg_thetaTwist_compact_factor (i : P.𝔱𝔨.root) :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
        (P.thetaTwistHom (1 - AddMonoidAlgebra.single (-P.thetaRoot (P.lift𝔨Root i)) 1)) =
      1 - AddMonoidAlgebra.single (-((IsKilling.rootSystem P.𝔱𝔨).root i)) 1 := by
  obtain ⟨m, hm, hm_ev, _⟩ := P.exists_int_root_tTheta (P.lift𝔨Root i)
  have hneg_ev : Even (P.thetaIntVal (-P.thetaRoot (P.lift𝔨Root i))) := by
    have heqv : P.thetaIntVal (P.thetaRoot (P.lift𝔨Root i)) = m :=
      Int.cast_injective (α := ℂ) (by rw [P.thetaIntVal_spec]; exact hm)
    rw [map_neg, even_neg, heqv]; exact hm_ev.mpr (P.isCompactRoot_lift𝔨Root i)
  rw [map_sub, map_one, map_sub, map_one, P.thetaTwistHom_single, one_mul,
    Int.negOnePow_even _ hneg_ev, Units.val_one, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  congr 2; ext t
  change -(P.lift𝔨Root i).1 (P.𝔱𝔨To𝔱ss t) = -((IsKilling.rootSystem P.𝔱𝔨).root i) t
  rw [LieAlgebra.IsKilling.rootSystem_root_apply, ← LieModule.Weight.toLinear_apply (R := ℂ),
    P.toLinear_lift𝔨Root, P.lift𝔨Dual_apply_𝔱𝔨To𝔱ss]

private lemma resAlg_thetaTwist_noncompact_factor
    {j : P.𝔱ss.root} (hj : j ∈ P.noncompactPosRoots) :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
        (P.thetaTwistHom (1 - AddMonoidAlgebra.single (-P.thetaRoot j) 1)) =
      1 + AddMonoidAlgebra.single (-(j.1.toLinear.comp P.𝔱𝔨To𝔱ss.toLinearMap)) 1 := by
  obtain ⟨m, hm, _, hm_od⟩ := P.exists_int_root_tTheta j
  have hneg_od : Odd (P.thetaIntVal (-P.thetaRoot j)) := by
    have heqv : P.thetaIntVal (P.thetaRoot j) = m :=
      Int.cast_injective (α := ℂ) (by rw [P.thetaIntVal_spec]; exact hm)
    rw [map_neg, odd_neg, heqv]; exact hm_od.mpr (P.mem_noncompactPosRoots.mp hj).2
  rw [map_sub, map_one, map_sub, map_one, P.thetaTwistHom_single, one_mul,
    Int.negOnePow_odd _ hneg_od, Units.val_neg, Units.val_one,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    show AddMonoidAlgebra.single (P.resDual (-P.thetaRoot j)) (-1 : ℤ) =
      -AddMonoidAlgebra.single (P.resDual (-P.thetaRoot j)) (1 : ℤ) from by
        rw [← neg_one_smul ℤ (AddMonoidAlgebra.single _ (1 : ℤ)),
          AddMonoidAlgebra.smul_single, neg_one_smul],
    sub_neg_eq_add,
    show P.resDual (-P.thetaRoot j) = -(j.1.toLinear.comp P.𝔱𝔨To𝔱ss.toLinearMap) from rfl]

private lemma resAlg_thetaTwist_lhs :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual (P.thetaTwistHom P.thetaWeylDenom) =
      TauCeti.weylDenominator (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 *
        ∏ j ∈ P.noncompactPosRoots,
          (1 + AddMonoidAlgebra.single (-(j.1.toLinear.comp P.𝔱𝔨To𝔱ss.toLinearMap)) (1 : ℤ)) := by
  classical
  let R := IsKilling.rootSystem P.𝔱ss; let R𝔨 := IsKilling.rootSystem P.𝔱𝔨
  have hpos_part : TauCeti.posRootsFinset R P.b𝔤 =
      (TauCeti.posRootsFinset R𝔨 P.b𝔨).image P.lift𝔨Root ∪ P.noncompactPosRoots := by
    ext r; simp only [Finset.mem_union, Finset.mem_image, TauCeti.mem_posRootsFinset,
      TauCeti.mem_posRoots, P.mem_noncompactPosRoots]
    exact ⟨fun hr ↦ (P.isCompactRoot_or_isNoncompactRoot r.1).elim
        (fun hc ↦ let ⟨i, hi⟩ := P.mem_range_lift𝔨Root_iff.mpr hc
          Or.inl ⟨i, (P.b𝔨_isPos_iff i).mpr (hi ▸ hr), hi⟩)
        (fun hnc ↦ Or.inr ⟨hr, hnc⟩),
      Or.rec (fun ⟨i, hi, h⟩ ↦ h ▸ (P.b𝔨_isPos_iff i).mp hi) (fun h ↦ h.1)⟩
  have hpos_disj : Disjoint ((TauCeti.posRootsFinset R𝔨 P.b𝔨).image P.lift𝔨Root)
      P.noncompactPosRoots := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr1
    exact P.not_isCompactRoot_and_isNoncompactRoot _
      ⟨P.mem_range_lift𝔨Root_iff.mp ⟨i, rfl⟩, (P.mem_noncompactPosRoots.mp hr2).2⟩
  rw [thetaWeylDenom, map_prod, map_prod, hpos_part, Finset.prod_union hpos_disj,
    Finset.prod_image (fun a _ b _ h ↦ P.injective_lift𝔨Root h)]
  refine congr_arg₂ (· * ·) ?_
    (Finset.prod_congr rfl fun j hj ↦ P.resAlg_thetaTwist_noncompact_factor hj)
  rw [TauCeti.weylDenominator_def]
  exact Finset.prod_congr rfl fun i _ ↦ P.resAlg_thetaTwist_compact_factor i

private lemma resAlg_thetaTwist_mul_single (shift : Module.Dual ℂ P.𝔱𝔨) (μ : P.thetaIntWeights)
    (c : ℤ) (μ' : Module.Dual ℂ P.𝔱𝔨) (c' : ℤ) (hμ : shift + P.resDual μ = μ')
    (hc : c * (Int.negOnePow (P.thetaIntVal μ) : ℤ) = c') :
    AddMonoidAlgebra.single shift (1 : ℤ) * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
        (P.thetaTwistHom (AddMonoidAlgebra.single μ c)) = AddMonoidAlgebra.single μ' c' := by
  rw [P.thetaTwistHom_single, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul, hμ, hc]

private lemma resAlg_thetaTwist_rhs_exponent_aux {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℂ A] [Module ℂ B] (f : B →ₗ[ℂ] A) (ρ₁ lρ₂ y : Module.Dual ℂ A)
    (ρ₂ dot : Module.Dual ℂ B) (hl : lρ₂.comp f = ρ₂) (hxy : y.comp f = dot + ρ₂) :
    (ρ₁ - lρ₂).comp f + (y - ρ₁).comp f = dot := by
  rw [LinearMap.sub_comp, LinearMap.sub_comp, hl, hxy]; abel

private lemma weylEmbed_mul_smul_comp_eq {W𝔨 W𝔤 A B : Type*} [Monoid W𝔨] [Monoid W𝔤]
    [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    [MulAction W𝔤 (Module.Dual ℂ A)] [MulAction W𝔨 (Module.Dual ℂ B)]
    (a : W𝔤) (u : W𝔨) (e : W𝔨 →* W𝔤) (b : W𝔤) (ρ : Module.Dual ℂ A) (f : B →ₗ[ℂ] A)
    (ρ𝔨 hw dot : Module.Dual ℂ B) (heq : a = e u * b)
    (hcomp : (e u • (b • ρ)).comp f = u • ((b • ρ).comp f))
    (hhw : hw = (b • ρ).comp f - ρ𝔨) (hdot : dot = u • (hw + ρ𝔨) - ρ𝔨) :
    (a • ρ).comp f = dot + ρ𝔨 := by
  rw [heq, mul_smul, hcomp, hdot, sub_add_cancel, hhw, sub_add_cancel]

private lemma resAlg_thetaTwist_rhs_term
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} (hσ : σ ∈ P.W1)
    (u : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) :
    AddMonoidAlgebra.single ((P.rho𝔤 - P.lift𝔨Dual P.rho𝔨).comp P.𝔱𝔨To𝔱ss.toLinearMap) (1 : ℤ) *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual (P.thetaTwistHom
          (AddMonoidAlgebra.single
            ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤,
              P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩
            (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 (P.weylEmbed u * σ) : ℤ))) =
      AddMonoidAlgebra.single
        (TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ))
        (TauCeti.weylSign (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u : ℤ) := by
  have hxy : ((P.weylEmbed u * σ) • P.rho𝔤).comp P.𝔱𝔨To𝔱ss.toLinearMap =
      TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ) +
        P.rho𝔨 :=
    weylEmbed_mul_smul_comp_eq (P.weylEmbed u * σ) u P.weylEmbed σ P.rho𝔤
      P.𝔱𝔨To𝔱ss.toLinearMap P.rho𝔨 (P.spinHighestWeight𝔨 σ)
      (TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ)) rfl
      (P.comp_𝔱𝔨To𝔱ss_weylEmbed_smul u (σ • P.rho𝔤)) (P.spinHighestWeight𝔨_def σ)
      (P.rho𝔨_def ▸ TauCeti.dotAction_def (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u
        (P.spinHighestWeight𝔨 σ))
  have hres : P.resDual ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤,
        P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩ =
      ((P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤).comp P.𝔱𝔨To𝔱ss.toLinearMap := rfl
  have hμ : (P.rho𝔤 - P.lift𝔨Dual P.rho𝔨).comp P.𝔱𝔨To𝔱ss.toLinearMap +
      P.resDual ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤,
        P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩ =
      TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ) := by
    rw [hres]
    exact resAlg_thetaTwist_rhs_exponent_aux P.𝔱𝔨To𝔱ss.toLinearMap P.rho𝔤 (P.lift𝔨Dual P.rho𝔨)
      ((P.weylEmbed u * σ) • P.rho𝔤) P.rho𝔨
      (TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ))
      (by ext t; exact P.lift𝔨Dual_apply_𝔱𝔨To𝔱ss P.rho𝔨 t) hxy
  exact P.resAlg_thetaTwist_mul_single
    ((P.rho𝔤 - P.lift𝔨Dual P.rho𝔨).comp P.𝔱𝔨To𝔱ss.toLinearMap)
    ⟨(P.weylEmbed u * σ) • P.rho𝔤 - P.rho𝔤, P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights _⟩
    (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 (P.weylEmbed u * σ) : ℤ)
    (TauCeti.dotAction (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u (P.spinHighestWeight𝔨 σ))
    (TauCeti.weylSign (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨 u : ℤ)
    hμ (P.sign_thetaTwist_weylEmbed_mul hσ u)

private lemma bijective_weylEmbed_mul_W1 :
    Function.Bijective
      (fun q : (IsKilling.rootSystem P.𝔱𝔨).weylGroup × P.W1 ↦ P.weylEmbed q.1 * q.2.1) :=
  ⟨fun a b h ↦ by
    have huniq := (P.existsUnique_mul_mem_W1 (P.weylEmbed a.1 * a.2.1)).unique
      (y₁ := (⟨P.weylEmbed a.1, ⟨a.1, rfl⟩⟩, a.2))
      (y₂ := (⟨P.weylEmbed b.1, ⟨b.1, rfl⟩⟩, b.2)) rfl h.symm
    exact Prod.ext (P.injective_weylEmbed (congrArg (fun q ↦ q.1.1) huniq))
      (congrArg (fun q ↦ q.2) huniq),
   fun g ↦ by
    obtain ⟨⟨⟨k, u, hu⟩, σ⟩, hmul, _⟩ := P.existsUnique_mul_mem_W1 g
    exact ⟨(u, σ), by dsimp only; rw [hu]; exact hmul⟩⟩

private lemma sum_thetaTwist_weylEmbed_mul {W𝔤 W𝔨 α : Type*}
    [Fintype W𝔤] [Fintype W𝔨] (s : Finset α)
    (φ : W𝔨 × s → W𝔤) (hφ : Function.Bijective φ)
    (shift : Module.Dual ℂ P.𝔱𝔨) (μ : W𝔤 → P.thetaIntWeights) (c : W𝔤 → ℤ)
    (rhs : α → W𝔨 → AddMonoidAlgebra ℤ (Module.Dual ℂ P.𝔱𝔨))
    (hrhs : ∀ (σ : s) (u : W𝔨),
      AddMonoidAlgebra.single shift (1 : ℤ) *
          AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
            (P.thetaTwistHom (AddMonoidAlgebra.single (μ (φ (u, σ))) (c (φ (u, σ))))) =
        rhs σ.1 u) :
    AddMonoidAlgebra.single shift (1 : ℤ) *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
          (P.thetaTwistHom (∑ w : W𝔤, AddMonoidAlgebra.single (μ w) (c w))) =
      ∑ σ ∈ s, ∑ u : W𝔨, rhs σ u := by
  classical
  rw [map_sum, map_sum, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hφ)
    (fun q ↦ AddMonoidAlgebra.single shift (1 : ℤ) *
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
        (P.thetaTwistHom (AddMonoidAlgebra.single (μ (φ q)) (c (φ q)))))
    (fun w ↦ AddMonoidAlgebra.single shift (1 : ℤ) *
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
        (P.thetaTwistHom (AddMonoidAlgebra.single (μ w) (c w))))
    (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_coe_sort s fun σ ↦ ∑ u : W𝔨, rhs σ u]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun u _ ↦ hrhs σ u

private lemma resAlg_thetaTwist_rhs [Fintype (IsKilling.rootSystem P.𝔱ss).weylGroup]
    [Fintype (IsKilling.rootSystem P.𝔱𝔨).weylGroup] :
    AddMonoidAlgebra.single ((P.rho𝔤 - P.lift𝔨Dual P.rho𝔨).comp P.𝔱𝔨To𝔱ss.toLinearMap) (1 : ℤ) *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual (P.thetaTwistHom
          (∑ w : (IsKilling.rootSystem P.𝔱ss).weylGroup,
            AddMonoidAlgebra.single
              ⟨w • P.rho𝔤 - P.rho𝔤, P.smul_rho𝔤_sub_rho𝔤_mem_thetaIntWeights w⟩
              (TauCeti.weylSign (IsKilling.rootSystem P.𝔱ss) P.b𝔤 w : ℤ))) =
      ∑ σ ∈ P.W1, TauCeti.weylNumerator (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨
        (P.spinHighestWeight𝔨 σ) := by
  classical
  simp_rw [TauCeti.weylNumerator_def]
  exact P.sum_thetaTwist_weylEmbed_mul P.W1 _ P.bijective_weylEmbed_mul_W1 _ _ _ _
    fun σ u ↦ P.resAlg_thetaTwist_rhs_term σ.2 u

/-- **Kostant's dimension formula for the spin module**: the dimensions of the irreducible
summands `P.spinComponent σ` (`σ ∈ P.W1`) sum to `2 ^ |Δ_𝔭⁺| = finrank ℂ P.SpinModule`. -/
theorem sum_finrank_spinComponent_eq_two_pow :
    ∑ σ ∈ P.W1, Module.finrank ℂ (P.spinComponent σ) = 2 ^ P.noncompactPosRoots.card := by
  classical
  let R := IsKilling.rootSystem P.𝔱ss; let R𝔨 := IsKilling.rootSystem P.𝔱𝔨
  let _ := RootPairing.finite_weylGroup R; let _ := Fintype.ofFinite R.weylGroup
  let _ := RootPairing.finite_weylGroup R𝔨; let _ := Fintype.ofFinite R𝔨.weylGroup
  let eShift := AddMonoidAlgebra.single
    ((P.rho𝔤 - P.lift𝔨Dual P.rho𝔨).comp P.𝔱𝔨To𝔱ss.toLinearMap) (1 : ℤ)
  let f : AddMonoidAlgebra ℤ (Module.Dual ℂ P.𝔱𝔨) :=
    eShift * ∏ j ∈ P.noncompactPosRoots,
      (1 + AddMonoidAlgebra.single (-(j.1.toLinear.comp P.𝔱𝔨To𝔱ss.toLinearMap)) 1)
  let g : AddMonoidAlgebra ℤ (Module.Dual ℂ P.𝔱𝔨) := ∑ σ ∈ P.W1,
    TauCeti.formalCharacter ℂ P.𝔱𝔨 (LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ})
  have hfg : f * TauCeti.weylDenominator R𝔨 P.b𝔨 = g * TauCeti.weylDenominator R𝔨 P.b𝔨 := by
    have hres := congrArg (fun x ↦
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual (P.thetaTwistHom x))
        P.theta_weylDenominator_eq_numerator
    have heq : f * TauCeti.weylDenominator R𝔨 P.b𝔨 =
        eShift * AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ P.resDual
          (P.thetaTwistHom P.thetaWeylDenom) := by
      rw [P.resAlg_thetaTwist_lhs, mul_assoc,
        mul_comm _ (TauCeti.weylDenominator R𝔨 P.b𝔨), ← mul_assoc]
    rw [heq, hres, P.resAlg_thetaTwist_rhs, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun σ hσ ↦ P.char_spinSpan_eq_weylNumerator hσ).symm
  let B : R𝔨.InvariantForm := TauCeti.rootInvariantForm
  let ρ𝔨v := TauCeti.weylVector R𝔨 P.b𝔨
  let φ : Module.Dual ℂ P.𝔱𝔨 →+ ℂ := (B.form ρ𝔨v).toAddMonoidHom
  let E := AddMonoidAlgebra.expAlgHom (k := ℤ) (R := ℂ) φ
  have hpow := congrArg (PowerSeries.coeff (TauCeti.posRootsFinset R𝔨 P.b𝔨).card ∘ E) hfg
  dsimp only [Function.comp_apply] at hpow
  conv_lhs at hpow => rw [_root_.map_mul E, TauCeti.coeff_card_mul_expAlgHom_weylDenominator]
  conv_rhs at hpow => rw [_root_.map_mul E, TauCeti.coeff_card_mul_expAlgHom_weylDenominator]
  have hprod_ne : (∏ i ∈ TauCeti.posRootsFinset R𝔨 P.b𝔨, φ (R𝔨.root i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have h2 := B.two_mul_apply_root ρ𝔨v i
    change B.form ρ𝔨v (R𝔨.root i) = 0 at h0; rw [h0, mul_zero] at h2
    have hcor : R𝔨.coroot' i ρ𝔨v =
        (TauCeti.coweightPairing (L := P.𝔨ss) (H := P.𝔱𝔨) ρ𝔨v i : ℂ) :=
      (TauCeti.intCast_coweightPairing (K := ℂ)
        TauCeti.isDominantIntegral_weylVector.isIntegralWeight i).symm
    have hc_ne : R𝔨.coroot' i ρ𝔨v ≠ 0 := by
      rw [hcor, Int.cast_ne_zero]; exact TauCeti.coweightPairing_weylVector_ne_zero i
    exact absurd h2.symm (mul_ne_zero hc_ne (B.ne_zero i))
  have hconst := mul_right_cancel₀ hprod_ne hpow
  have hconst_single : ∀ μ : Module.Dual ℂ P.𝔱𝔨,
      PowerSeries.constantCoeff (E (AddMonoidAlgebra.single μ (1 : ℤ))) = 1 := fun μ ↦ by
    simp [E, AddMonoidAlgebra.expAlgHom_single]
  have hconst_f : PowerSeries.constantCoeff (E f) = (2 ^ P.noncompactPosRoots.card : ℂ) := by
    simp only [E, f, eShift, _root_.map_mul, map_prod, map_add, map_one, hconst_single, one_mul]
    rw [Finset.prod_congr rfl (g := fun _ ↦ (2 : ℂ)) fun _ _ ↦ by norm_num, Finset.prod_const]
  have hconst_g : PowerSeries.constantCoeff (E g) =
      ((∑ σ ∈ P.W1, Module.finrank ℂ (P.spinComponent σ) : ℕ) : ℂ) := by
    have hdim_eq (σ : R.weylGroup) (hσ : σ ∈ P.W1) :
        Module.finrank ℂ (LieSubmodule.lieSpan ℂ P.𝔨ss {P.spinHighestWeightVector σ}) =
          Module.finrank ℂ (P.spinComponent σ) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (P.spinComponent_eq_lieSpan_𝔨ss σ hσ).symm)
    simp only [E, g, map_sum, AddMonoidAlgebra.constantCoeff_expAlgHom,
      algebraMap_int_eq, eq_intCast]
    rw [Finset.sum_congr rfl fun σ hσ ↦ by
      rw [TauCeti.sum_formalCharacter_coeff_eq_finrank, hdim_eq σ hσ]]
    push_cast; rfl
  exact (Nat.cast_injective (R := ℂ)
    (by push_cast; rw [← hconst_f, hconst, hconst_g]; push_cast; rfl)).symm

private lemma finrank_iSup_eq_sum_of_iSupIndep {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [Fintype ι] (V : ι → Submodule ℂ M) (hV : iSupIndep V) :
    Module.finrank ℂ ↥(⨆ i : ι, V i) = ∑ i : ι, Module.finrank ℂ (V i) := by
  classical
  let S_sup : Submodule ℂ M := ⨆ i : ι, V i
  let N : ι → Submodule ℂ S_sup := fun i ↦ (V i).comap S_sup.subtype
  have hmap (i : ι) : Submodule.map S_sup.subtype (N i) = V i := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]; exact le_iSup V i
  have hN_top : (⨆ i : ι, N i) = ⊤ := by
    apply Submodule.map_injective_of_injective S_sup.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_iSup]; exact iSup_congr hmap
  have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hV.comap_subtype hN_top
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hInt).finrank_eq,
    Module.finrank_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective S_sup.subtype S_sup.injective_subtype (N i))).trans
    (congrArg (fun W : Submodule ℂ M ↦ Module.finrank ℂ W) (hmap i))

/-- Exhaustion: the irreducible summands `P.spinComponent σ` (`σ ∈ P.W1`) span `P.SpinModule`. -/
theorem iSup_spinComponent_eq_top : (⨆ σ : P.W1, (P.spinComponent σ.1).toSubmodule) = ⊤ := by
  classical
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_iSup_eq_sum_of_iSupIndep _ P.iSupIndep_spinComponent]
  change (∑ σ : P.W1, Module.finrank ℂ (P.spinComponent σ.1)) = _
  rw [Finset.sum_coe_sort P.W1 (fun σ ↦ Module.finrank ℂ (P.spinComponent σ)),
    P.sum_finrank_spinComponent_eq_two_pow, P.finrank_spinModule]

/-- **Kostant's multiplicity-free spin decomposition**:
`P.SpinModule = ⨁_{σ ∈ P.W1} P.spinComponent σ`. -/
theorem isInternal_spinComponent [DecidableEq P.W1] :
    DirectSum.IsInternal fun σ : P.W1 ↦ (P.spinComponent σ.1).toSubmodule :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    P.iSupIndep_spinComponent P.iSup_spinComponent_eq_top
end KostantDecomp
end EqualRankSymmetricPair
end Papers.arxiv_2411_11663

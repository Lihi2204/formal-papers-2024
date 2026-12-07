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

public import PaperLib.Algebra.Lie.CompactRealForm
public import Papers.arxiv_2411_11663.EqualRankHarishChandra
public import Papers.arxiv_2411_11663.WeylOrbitEval

import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Stability
import PaperLib.Algebra.Lie.SymmetricPairCohomology
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.WordFiltration.AssociatedGraded
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Pseudoreflection
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

/-!
# Theorem 1.4 and Section 2 Structure Theorem for Arbitrary Equal-Rank Symmetric Pairs

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
general connected equal-rank compact/reductive symmetric pair theorems of Section 1
(`thm:structure`, Theorem 1.4) and Section 2 (`main.tex:673–756`) of `arXiv:2411.11663v1` for any
`P : EqualRankSymmetricPair 𝔤`:

- **Weyl-orbit evaluation and shifted Weyl ideal** (`equalRankOrbitEvalQuotientAlgEquiv`,
  `ker_equalRankOrbitEval_eq_shiftedWeylIdeal`, `finrank_quotient_equalRankShiftedWeylIdeal`).
- **Commutative `tikzcd` square & Theorem 1.4** (`equalRankAlphaCenterHom`,
  `equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom`, `equalRankStructureAlgEquiv`,
  `equalRankAlphaWeylHom_mem_filtration_two_mul`,
  `equalRankCliffordInvariants_inf_filtration_two_mul_add_one`):
  `(S(P.𝔱In𝔨)^{W_𝔨} ⧸ I_ρ) ≃ₐ[ℂ] Cl(P.𝔭)^P.𝔨`, together with forward degree-doubling
  filtration compatibility and odd-step stabilization `Cl^{≤ 2d+1}(P.𝔭)^P.𝔨 = Cl^{≤ 2d}(P.𝔭)^P.𝔨`.
- **Compact symmetric pair corollary & `(sl₂(ℂ), 𝔱)` witness**
  (`compactRealFormStructureAlgEquiv`, `suTwoPair`, `suTwoPair_W1_card`,
  `finrank_suTwoPair_cliffordInvariants`, `suTwoStructureAlgEquiv`).
-/

public section

namespace Papers.arxiv_2411_11663

open LieAlgebra LieModule Module CliffordAlgebra
open scoped DirectSum TensorProduct

namespace EqualRankSymmetricPair

/-! ### Weyl-Orbit Evaluation and Shifted Weyl Ideal -/

section OrbitEvaluation

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-- Weyl-orbit evaluation homomorphism `ev_ρ : S(P.𝔱In𝔨)^{W_𝔨} →ₐ[ℂ] (P.W1 → ℂ)`. -/
noncomputable def equalRankOrbitEval : P.weylInvariantsIn𝔨 →ₐ[ℂ] (P.W1 → ℂ) :=
  orbitEval P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨

@[simp, grind =] theorem equalRankOrbitEval_apply (p : P.weylInvariantsIn𝔨) (σ : P.W1) :
    P.equalRankOrbitEval p σ = SymmetricAlgebra.lift (P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨) p.1 :=
  orbitEval_apply P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨 p σ

/-- Shifted Weyl ideal `I_ρ` inside `S(P.𝔱In𝔨)^{W_𝔨}`. -/
noncomputable def equalRankShiftedWeylIdeal : Ideal P.weylInvariantsIn𝔨 :=
  shiftedWeylIdeal P.weylGroupIn𝔨 P.weylEmbed.range P.rhoIn𝔨

/-- Positive Weyl ideal `I_+` inside `S(P.𝔱In𝔨)^{W_𝔨}`. -/
noncomputable def equalRankPositiveWeylIdeal : Ideal P.weylInvariantsIn𝔨 :=
  positiveWeylIdeal P.weylGroupIn𝔨 P.weylEmbed.range

theorem equalRankOrbitEval_surjective : Function.Surjective P.equalRankOrbitEval :=
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  orbitEval_surjective P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨
    P.existsUnique_mul_mem_W1 P.injective_weylGroupIn𝔨Dual_rho

private lemma weylGroupIn𝔨_evalEquiv_equivariant
    (w : (IsKilling.rootSystem P.𝔱ss).weylGroup) (t : P.𝔱In𝔨) :
    Module.evalEquiv ℂ P.𝔱In𝔨 (P.weylGroupIn𝔨 w t) =
      P.weylGroupIn𝔨Dual.dual w (Module.evalEquiv ℂ P.𝔱In𝔨 t) := by
  ext μ
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, inv_inv]

private theorem flat_symmetricAlgebraInvariants_of_linearEquiv
    {W V₁ V₂ : Type*} [Group W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ W V₁) (ρ₂ : Representation ℂ W V₂)
    (eV : V₁ ≃ₗ[ℂ] V₂) (heq : ∀ (w : W) (v : V₁), eV (ρ₁ w v) = ρ₂ w (eV v))
    [Module.Flat ρ₂.symmetricAlgebraInvariants (SymmetricAlgebra ℂ V₂)] :
    Module.Flat ρ₁.symmetricAlgebraInvariants (SymmetricAlgebra ℂ V₁) := by
  let eSym : SymmetricAlgebra ℂ V₁ ≃ₐ[ℂ] SymmetricAlgebra ℂ V₂ :=
    SymmetricAlgebra.mapEquiv ℂ eV
  have heSym_act : ∀ (w : W) (p : SymmetricAlgebra ℂ V₁),
      eSym (ρ₁.symmetricAlgebra w p) = ρ₂.symmetricAlgebra w (eSym p) := by
    intro w p
    rw [Representation.symmetricAlgebra_apply, Representation.symmetricAlgebra_apply]
    change (eSym.toAlgHom.comp (SymmetricAlgebra.map ℂ (ρ₁ w))) p =
      ((SymmetricAlgebra.map ℂ (ρ₂ w)).comp eSym.toAlgHom) p
    congr 1
    apply SymmetricAlgebra.hom_ext
    ext v
    change eSym (SymmetricAlgebra.map ℂ (ρ₁ w) (SymmetricAlgebra.ι ℂ V₁ v)) =
      SymmetricAlgebra.map ℂ (ρ₂ w) (eSym (SymmetricAlgebra.ι ℂ V₁ v))
    rw [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.mapEquiv_ι, SymmetricAlgebra.mapEquiv_ι,
      SymmetricAlgebra.map_apply_ι]
    exact congrArg (SymmetricAlgebra.ι ℂ V₂) (heq w v)
  have heSym_inv : ∀ p : SymmetricAlgebra ℂ V₁,
      p ∈ ρ₁.symmetricAlgebraInvariants ↔ eSym p ∈ ρ₂.symmetricAlgebraInvariants := fun p ↦ by
    simp only [Representation.mem_symmetricAlgebraInvariants]
    constructor
    · intro hp w; rw [← heSym_act, hp w]
    · intro hp w; apply eSym.injective; rw [heSym_act, hp w]
  let eInv : ρ₁.symmetricAlgebraInvariants ≃ₐ[ℂ] ρ₂.symmetricAlgebraInvariants :=
    AlgEquiv.ofBijective
      ((eSym.toAlgHom.comp ρ₁.symmetricAlgebraInvariants.val).codRestrict
        ρ₂.symmetricAlgebraInvariants fun p ↦ (heSym_inv p.1).mp p.2)
      ⟨fun p q h ↦ Subtype.ext (eSym.injective (congrArg Subtype.val h)),
       fun q ↦ ⟨⟨eSym.symm q.1, (heSym_inv _).mpr (by simp)⟩,
         Subtype.ext (eSym.apply_symm_apply q.1)⟩⟩
  let A := ρ₁.symmetricAlgebraInvariants
  let A' := ρ₂.symmetricAlgebraInvariants
  let B := SymmetricAlgebra ℂ V₁
  let B' := SymmetricAlgebra ℂ V₂
  let _ : Algebra A A' := RingHom.toAlgebra eInv.toRingHom
  let _ : Algebra A B' := RingHom.toAlgebra ((algebraMap A' B').comp eInv.toRingHom)
  let _ : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Flat A A' := Module.Flat.of_linearEquiv (R := A) (M := A) (N := A')
    { toEquiv := eInv.symm.toEquiv
      map_add' := fun x y ↦ eInv.symm.map_add x y
      map_smul' := fun a x ↦ by
        change eInv.symm ((algebraMap A A' a) * x) = a * eInv.symm x
        change eInv.symm (eInv a * x) = a * eInv.symm x
        simp }
  have _ : Module.Flat A B' := Module.Flat.trans A A' B'
  exact Module.Flat.of_linearEquiv (R := A) (M := B') (N := B)
    { toEquiv := eSym.toEquiv
      map_add' := fun x y ↦ eSym.map_add x y
      map_smul' := fun a x ↦ by
        change eSym (a.1 * x) = eInv a * eSym x
        have heInv_val : (eInv a : B') = eSym a.1 := rfl
        change eSym (a.1 * x) = (eInv a : B') * eSym x
        rw [heInv_val, map_mul] }

private theorem flat_weylGroupIn𝔨 :
    Module.Flat P.weylGroupIn𝔨.symmetricAlgebraInvariants (SymmetricAlgebra ℂ P.𝔱In𝔨) := by
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := Fintype.ofFinite (IsKilling.rootSystem P.𝔱ss).weylGroup
  let _ : Invertible (Fintype.card (IsKilling.rootSystem P.𝔱ss).weylGroup : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have _ : Module.Flat P.weylGroupIn𝔨Dual.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra ℂ (Module.Dual ℂ (Module.Dual ℂ P.𝔱In𝔨))) := by
    have := P.weylGroupIn𝔨Dual
      |>.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top
      P.pseudoreflectionSubgroup_weylGroupIn𝔨Dual_eq_top
    infer_instance
  exact flat_symmetricAlgebraInvariants_of_linearEquiv P.weylGroupIn𝔨 P.weylGroupIn𝔨Dual.dual
    (Module.evalEquiv ℂ P.𝔱In𝔨) P.weylGroupIn𝔨_evalEquiv_equivariant

/-- Orbit-evaluation quotient isomorphism
`(S(P.𝔱In𝔨)^{W_𝔨} ⧸ I_ρ) ≃ₐ[ℂ] (P.W1 → ℂ)`. -/
noncomputable def equalRankOrbitEvalQuotientAlgEquiv :
    (P.weylInvariantsIn𝔨 ⧸ P.equalRankShiftedWeylIdeal) ≃ₐ[ℂ] (P.W1 → ℂ) :=
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := P.flat_weylGroupIn𝔨
  orbitEvalQuotientAlgEquiv P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨
    P.injective_weylGroupIn𝔨 P.existsUnique_mul_mem_W1 P.injective_weylGroupIn𝔨Dual_rho

@[simp, grind =] theorem equalRankOrbitEvalQuotientAlgEquiv_mk (p : P.weylInvariantsIn𝔨) :
    P.equalRankOrbitEvalQuotientAlgEquiv (Ideal.Quotient.mk P.equalRankShiftedWeylIdeal p) =
      P.equalRankOrbitEval p := by
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := P.flat_weylGroupIn𝔨
  exact orbitEvalQuotientAlgEquiv_mk P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨
    P.injective_weylGroupIn𝔨 P.existsUnique_mul_mem_W1 P.injective_weylGroupIn𝔨Dual_rho p

theorem ker_equalRankOrbitEval_eq_shiftedWeylIdeal :
    RingHom.ker P.equalRankOrbitEval.toRingHom = P.equalRankShiftedWeylIdeal := by
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := P.flat_weylGroupIn𝔨
  exact ker_orbitEval_eq_shiftedWeylIdeal P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨
    P.injective_weylGroupIn𝔨 P.existsUnique_mul_mem_W1 P.injective_weylGroupIn𝔨Dual_rho

@[simp] theorem finrank_quotient_equalRankShiftedWeylIdeal :
    Module.finrank ℂ (P.weylInvariantsIn𝔨 ⧸ P.equalRankShiftedWeylIdeal) = P.W1.card := by
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := P.flat_weylGroupIn𝔨
  exact finrank_quotient_shiftedWeylIdeal P.weylGroupIn𝔨 P.weylEmbed.range P.W1 P.rhoIn𝔨
    P.injective_weylGroupIn𝔨 P.existsUnique_mul_mem_W1 P.injective_weylGroupIn𝔨Dual_rho

theorem mem_equalRankPositiveWeylIdeal_iff_exists_shifted {d : ℕ} {p : P.weylInvariantsIn𝔨}
    (hpd : p.1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ P.𝔱In𝔨 d) :
    p ∈ P.equalRankPositiveWeylIdeal ↔
      ∃ q ∈ P.equalRankShiftedWeylIdeal,
        q ∈ invariantsFiltration P.weylGroupIn𝔨 P.weylEmbed.range d ∧
        p - q ∈ invariantsFiltrationPrevious P.weylGroupIn𝔨 P.weylEmbed.range d := by
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱ss)
  let _ := P.flat_weylGroupIn𝔨
  exact mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal P.weylGroupIn𝔨 P.weylEmbed.range P.W1
    P.rhoIn𝔨 P.injective_weylGroupIn𝔨 P.existsUnique_mul_mem_W1
    P.injective_weylGroupIn𝔨Dual_rho hpd

end OrbitEvaluation

/-! ### Commutative Square, Theorem 1.4, and Odd-Step Stabilization -/

section StructureTheorem

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-- Restriction of `P.alphaAlg` to `Z(U(P.𝔨)) →ₐ[ℂ] Cl(P.𝔭)^P.𝔨`. -/
noncomputable def equalRankAlphaCenterHom :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨) →ₐ[ℂ] P.equalRankCliffordInvariants :=
  (P.alphaAlg.comp (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)).val).codRestrict
    P.equalRankCliffordInvariants fun z ↦ by
      rw [P.mem_equalRankCliffordInvariants_iff]
      intro X
      have hcomm : UniversalEnvelopingAlgebra.ι ℂ X * z.1 =
          z.1 * UniversalEnvelopingAlgebra.ι ℂ X :=
        (Subalgebra.mem_center_iff.mp z.2) (UniversalEnvelopingAlgebra.ι ℂ X)
      have hmap := congrArg P.alphaAlg hcomm
      rw [map_mul, map_mul, P.alphaAlg_ι] at hmap
      exact hmap

@[simp, grind =] theorem coe_equalRankAlphaCenterHom_apply
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
    (P.equalRankAlphaCenterHom z : CliffordAlgebra P.𝔭QuadraticForm) = P.alphaAlg z.1 :=
  (rfl)

private lemma symLift_map {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [CommRing C] [Algebra ℂ C] (f : B →ₗ[ℂ] C) (g : A →ₗ[ℂ] B) (x : SymmetricAlgebra ℂ A) :
    SymmetricAlgebra.lift f (SymmetricAlgebra.map ℂ g x) = SymmetricAlgebra.lift (f.comp g) x := by
  change ((SymmetricAlgebra.lift f).comp (SymmetricAlgebra.map ℂ g)) x = _
  rw [show (SymmetricAlgebra.lift f).comp (SymmetricAlgebra.map ℂ g) =
    SymmetricAlgebra.lift (f.comp g) from by ext m; simp]

private noncomputable def spinUEARep :
    UniversalEnvelopingAlgebra ℂ P.𝔨 →ₐ[ℂ] Module.End ℂ P.SpinModule :=
  TauCeti.UniversalEnvelopingAlgebra.representation ℂ P.𝔨 P.SpinModule

private lemma spinUEARep_ι (X : P.𝔨) (s : P.SpinModule) :
    P.spinUEARep (UniversalEnvelopingAlgebra.ι ℂ X) s = ⁅X, s⁆ :=
  TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply ℂ P.𝔨 P.SpinModule X s

private noncomputable def spinCenterUEAMap :
    SymmetricAlgebra ℂ (center ℂ P.𝔨) →ₐ[ℂ] Module.End ℂ P.SpinModule :=
  P.spinUEARep.comp
    ((TauCeti.UniversalEnvelopingAlgebra.map ℂ (center ℂ P.𝔨).incl).comp
      (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ (center ℂ P.𝔨)).toAlgHom)

private lemma adjoin_lift_smul_eq {M W : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Module ℂ W]
    (φ : SymmetricAlgebra ℂ M →ₐ[ℂ] Module.End ℂ W)
    (μ : Module.Dual ℂ M) (v : W)
    (hgen : ∀ m : M, φ (SymmetricAlgebra.ι ℂ M m) v = μ m • v)
    (b : SymmetricAlgebra ℂ M) :
    φ b v = SymmetricAlgebra.lift μ b • v := by
  have hb : b ∈ Algebra.adjoin ℂ (Set.range (SymmetricAlgebra.ι ℂ M)) := by
    rw [SymmetricAlgebra.adjoin_range_ι ℂ M]; exact Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨m, rfl⟩
    rw [SymmetricAlgebra.lift_ι_apply]
    exact hgen m
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, Algebra.algebraMap_self, RingHom.id_apply]
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, hx₁, hx₂, map_add, add_smul]
  | mul x₁ x₂ _ _ hx₁ hx₂ =>
    rw [map_mul, mul_apply_eq_comp, hx₂, map_smul, hx₁, map_mul, smul_smul, mul_comm]

private lemma algHom_map_mul_apply {A W : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] (φ : A →ₐ[ℂ] Module.End ℂ W) (x y : A) (v : W) :
    φ (x * y) v = φ x (φ y v) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma algHom_map_add_apply {A W : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] (φ : A →ₐ[ℂ] Module.End ℂ W) (x y : A) (v : W) :
    φ (x + y) v = φ x v + φ y v := by
  rw [map_add, LinearMap.add_apply]

private lemma spinAction_center_alg (σ : P.W1) (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    P.spinCenterUEAMap b (P.spinHighestWeightVector σ.1) =
      SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b •
        P.spinHighestWeightVector σ.1 := by
  refine adjoin_lift_smul_eq P.spinCenterUEAMap
    ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨)
    (P.spinHighestWeightVector σ.1) (fun c ↦ ?_) b
  have hψc : P.spinCenterUEAMap (SymmetricAlgebra.ι ℂ (center ℂ P.𝔨) c)
      (P.spinHighestWeightVector σ.1) = ⁅(c : P.𝔨), P.spinHighestWeightVector σ.1⁆ := by
    simp only [spinCenterUEAMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_ι,
      TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact P.spinUEARep_ι c.1 (P.spinHighestWeightVector σ.1)
  rw [hψc]
  have hlie := P.lie_𝔱In𝔨_spinHighestWeightVector σ.2 (P.center𝔨To𝔱In𝔨 c)
  have hcoe : (P.center𝔨To𝔱In𝔨 c : P.𝔨) = c.1 := by
    have hc : P.center𝔨To𝔱In𝔨 c = ⟨c.1, P.center𝔨_le_𝔱In𝔨 c.2⟩ := by
      rw [P.center𝔨To𝔱In𝔨_apply]
      apply P.𝔱In𝔨EquivProd.injective; apply Prod.ext
      · refine (congrArg Prod.fst (P.𝔱In𝔨EquivProd.apply_symm_apply (0, c))).trans
          (Subtype.ext ?_)
        exact (LieAlgebra.reductiveProjDerived_of_mem_center (K := ℂ) c.2).symm.trans
          (P.coe_𝔱In𝔨EquivProd_fst ⟨c.1, P.center𝔨_le_𝔱In𝔨 c.2⟩).symm
      · refine (congrArg Prod.snd (P.𝔱In𝔨EquivProd.apply_symm_apply (0, c))).trans ?_
        exact (LieAlgebra.reductiveProjCenter_of_mem_center (K := ℂ) c.2).symm.trans
          (P.coe_𝔱In𝔨EquivProd_snd ⟨c.1, P.center𝔨_le_𝔱In𝔨 c.2⟩).symm
    exact congrArg Subtype.val hc
  have hμ : P.spinHighestWeightIn𝔨 σ.1 (P.center𝔨To𝔱In𝔨 c) =
      ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) c := by
    have h0 : P.proj𝔱In𝔨To𝔱𝔨 (P.center𝔨To𝔱In𝔨 c) = 0 := by
      apply Subtype.ext
      rw [P.coe_proj𝔱In𝔨To𝔱𝔨, P.center𝔨To𝔱In𝔨_apply, ← P.coe_𝔱In𝔨EquivProd_fst,
        P.𝔱In𝔨EquivProd.apply_symm_apply]
    have h0' : P.rho𝔨In𝔨 (P.center𝔨To𝔱In𝔨 c) = 0 := by
      rw [P.rho𝔨In𝔨_def, LinearMap.comp_apply, LieHom.coe_toLinearMap, h0]
      exact LinearMap.map_zero P.rho𝔨
    rw [P.spinHighestWeightIn𝔨_def, LinearMap.sub_apply, h0', sub_zero]
    rfl
  rwa [hcoe, hμ] at hlie

private lemma spinUEARep_comp_𝔨ss_incl :
    P.spinUEARep.comp (TauCeti.UniversalEnvelopingAlgebra.map ℂ P.𝔨ss.incl) =
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ P.𝔨ss P.SpinModule := by
  let _ := LieRing.ofAssociativeRing (A := Module.End ℂ P.SpinModule)
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext; intro u
  apply LinearMap.ext; intro s
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_ι, P.spinUEARep_ι,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
  rfl

private lemma vermaCentralCharacter_spinHighestWeight𝔨 (σ : P.W1)
    (a : TauCeti.linearInvariants P.𝔱𝔨) :
    TauCeti.vermaCentralCharacter P.b𝔨 (P.spinHighestWeight𝔨 σ.1)
        ((TauCeti.harishChandraLinearIso P.b𝔨).symm a) =
      SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.𝔱𝔨To𝔱In𝔨) a.1 := by
  have h1 := TauCeti.lift_add_weylVector_hcProjectionLinear P.b𝔨 (P.spinHighestWeight𝔨 σ.1)
    ((TauCeti.harishChandraLinearIso P.b𝔨).symm a)
  rw [TauCeti.hcProjectionLinear_harishChandraLinearIso_symm_apply] at h1
  refine h1.symm.trans (congrArg (fun f : Module.Dual ℂ P.𝔱𝔨 ↦ SymmetricAlgebra.lift f a.1) ?_)
  ext t
  have hl : (P.spinHighestWeight𝔨 σ.1 + TauCeti.weylVector (IsKilling.rootSystem P.𝔱𝔨) P.b𝔨) t =
      (σ.1 • P.rho𝔤) (P.𝔱𝔨To𝔱ss t) := by
    rw [LinearMap.add_apply, P.spinHighestWeight𝔨_def, LinearMap.sub_apply,
      ← P.rho𝔨_def, sub_add_cancel]
    rfl
  have hfw : P.𝔱In𝔨EquivProd (P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss t)) = (t, 0) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [P.coe_𝔱In𝔨EquivProd_fst, ← P.coe_proj𝔱In𝔨To𝔱𝔨,
        P.proj𝔱In𝔨To𝔱𝔨_𝔱ssTo𝔱In𝔨, P.proj𝔱ssTo𝔱𝔨_𝔱𝔨To𝔱ss]
    · rw [P.coe_𝔱In𝔨EquivProd_snd]
      apply Subtype.ext
      have hpc := congrArg
        (fun x : P.𝔨 ↦ (LieAlgebra.reductiveProjCenter ℂ P.𝔨 x : P.𝔨))
        (P.coe_𝔱ssTo𝔱In𝔨_𝔱𝔨To𝔱ss t)
      exact hpc.trans (congrArg Subtype.val
        (LieAlgebra.reductiveProjCenter_of_mem_derivedSeries t.1.2))
  have hcoe : P.𝔱In𝔨EquivProd.symm (t, 0) = P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss t) :=
    (congrArg P.𝔱In𝔨EquivProd.symm hfw).symm.trans (P.𝔱In𝔨EquivProd.symm_apply_apply _)
  have hr : ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.𝔱𝔨To𝔱In𝔨) t =
      (σ.1 • P.rho𝔤) (P.𝔱𝔨To𝔱ss t) := by
    have hdual : P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨 =
        (σ.1 • P.rho𝔤).comp P.proj𝔱In𝔨To𝔱ss.toLinearMap :=
      (congrArg (P.weylGroupIn𝔨Dual σ.1) P.rhoIn𝔨_def).trans
        (P.weylGroupIn𝔨Dual_apply_comp σ.1 P.rho𝔤)
    have h1 := congrArg (fun f : Module.Dual ℂ P.𝔱In𝔨 ↦ f (P.𝔱𝔨To𝔱In𝔨 t)) hdual
    change ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.𝔱𝔨To𝔱In𝔨) t =
        (σ.1 • P.rho𝔤) (P.proj𝔱In𝔨To𝔱ss (P.𝔱𝔨To𝔱In𝔨 t)) at h1
    refine h1.trans (congrArg (σ.1 • P.rho𝔤) ?_)
    rw [P.𝔱𝔨To𝔱In𝔨_apply, hcoe, P.proj𝔱In𝔨To𝔱ss_𝔱ssTo𝔱In𝔨]
  exact hl.trans hr.symm

private lemma equalRankOrbitEval_symProd_tmul (σ : P.W1)
    (a : TauCeti.linearInvariants P.𝔱𝔨) (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.𝔱𝔨To𝔱In𝔨) a.1 *
        SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b =
      P.equalRankOrbitEval (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) σ := by
  have h1 : (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)).1 =
      SymmetricAlgebra.map ℂ P.𝔱𝔨To𝔱In𝔨 a.1 * SymmetricAlgebra.map ℂ P.center𝔨To𝔱In𝔨 b := by
    rw [P.coe_symProdInvariantsEquiv_apply]
    change P.symProdEquivSym (a.1 ⊗ₜ[ℂ] b) = _
    exact P.symProdEquivSym_tmul a.1 b
  rw [P.equalRankOrbitEval_apply, h1,
    _root_.map_mul (SymmetricAlgebra.lift (P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨))]
  exact congrArg₂ (· * ·)
    (symLift_map (P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨) P.𝔱𝔨To𝔱In𝔨 a.1).symm
    (symLift_map (P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨) P.center𝔨To𝔱In𝔨 b).symm

private lemma spinAction_harishChandra_symProd_tmul (σ : P.W1)
    (a : TauCeti.linearInvariants P.𝔱𝔨) (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    P.spinUEARep ((P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
        UniversalEnvelopingAlgebra ℂ P.𝔨) (P.spinHighestWeightVector σ.1) =
      P.equalRankOrbitEval (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) σ •
        P.spinHighestWeightVector σ.1 := by
  let u₁ : UniversalEnvelopingAlgebra ℂ P.𝔨 :=
    TauCeti.UniversalEnvelopingAlgebra.map ℂ P.𝔨ss.incl
      ((TauCeti.harishChandraLinearIso P.b𝔨).symm a).1
  have h0 : P.spinUEARep ((P.equalRankHarishChandra.symm
        (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
        UniversalEnvelopingAlgebra ℂ P.𝔨) (P.spinHighestWeightVector σ.1) =
      P.spinUEARep u₁ (P.spinCenterUEAMap b (P.spinHighestWeightVector σ.1)) :=
    (congrArg (fun u : UniversalEnvelopingAlgebra ℂ P.𝔨 ↦
        P.spinUEARep u (P.spinHighestWeightVector σ.1))
      (P.coe_equalRankHarishChandra_symm_symProd_tmul a b)).trans
      (algHom_map_mul_apply P.spinUEARep _ _ (P.spinHighestWeightVector σ.1))
  have h2 : P.spinUEARep u₁ (P.spinCenterUEAMap b (P.spinHighestWeightVector σ.1)) =
      P.spinUEARep u₁
        (SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b •
          P.spinHighestWeightVector σ.1) :=
    congrArg (P.spinUEARep u₁) (P.spinAction_center_alg σ b)
  have h3 : P.spinUEARep u₁
        (SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b •
          P.spinHighestWeightVector σ.1) =
      SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b •
        P.spinUEARep u₁ (P.spinHighestWeightVector σ.1) :=
    map_smul (P.spinUEARep u₁) _ _
  let c₁ : ℂ := TauCeti.vermaCentralCharacter P.b𝔨 (P.spinHighestWeight𝔨 σ.1)
    ((TauCeti.harishChandraLinearIso P.b𝔨).symm a)
  let c₂ : ℂ :=
    SymmetricAlgebra.lift ((P.weylGroupIn𝔨Dual σ.1 P.rhoIn𝔨).comp P.center𝔨To𝔱In𝔨) b
  have hrep : (TauCeti.UniversalEnvelopingAlgebra.representation ℂ P.𝔨ss P.SpinModule)
        ((TauCeti.harishChandraLinearIso P.b𝔨).symm a).1 (P.spinHighestWeightVector σ.1) =
      c₁ • P.spinHighestWeightVector σ.1 :=
    TauCeti.IsHighestWeightVector.representation_eq_vermaCentralCharacter_smul
      (P.isHighestWeightVector_spinHighestWeightVector σ.2)
      ((TauCeti.harishChandraLinearIso P.b𝔨).symm a)
  have hcomp : P.spinUEARep u₁ (P.spinHighestWeightVector σ.1) =
      (TauCeti.UniversalEnvelopingAlgebra.representation ℂ P.𝔨ss P.SpinModule)
        ((TauCeti.harishChandraLinearIso P.b𝔨).symm a).1 (P.spinHighestWeightVector σ.1) :=
    congrArg
      (fun (φ : UniversalEnvelopingAlgebra ℂ P.𝔨ss →ₐ[ℂ] Module.End ℂ P.SpinModule) ↦
        φ ((TauCeti.harishChandraLinearIso P.b𝔨).symm a).1 (P.spinHighestWeightVector σ.1))
      P.spinUEARep_comp_𝔨ss_incl
  have h4 : c₂ • P.spinUEARep u₁ (P.spinHighestWeightVector σ.1) =
      c₂ • (c₁ • P.spinHighestWeightVector σ.1) :=
    congrArg (c₂ • ·) (hcomp.trans hrep)
  have hs : c₁ * c₂ = P.equalRankOrbitEval (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) σ :=
    (congrArg (· * c₂) (P.vermaCentralCharacter_spinHighestWeight𝔨 σ a)).trans
      (P.equalRankOrbitEval_symProd_tmul σ a b)
  have h5 : c₂ • (c₁ • P.spinHighestWeightVector σ.1) =
      P.equalRankOrbitEval (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) σ •
        P.spinHighestWeightVector σ.1 :=
    (mul_smul c₂ c₁ (P.spinHighestWeightVector σ.1)).symm.trans
      (congrArg (· • P.spinHighestWeightVector σ.1) ((mul_comm c₂ c₁).trans hs))
  exact h0.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Commutative `tikzcd` square** (`main.tex:750–756`): transporting `equalRankAlphaCenterHom`
along Schur's isomorphism equals `equalRankOrbitEval ∘ equalRankHarishChandra`. -/
theorem equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
    P.equalRankCliffordInvariantsEquivPi (P.equalRankAlphaCenterHom z) =
      P.equalRankOrbitEval (P.equalRankHarishChandra z) := by
  have := P.instHasCentralRadical𝔨
  have hact_eq : P.cliffordEquivEndSpin.toAlgHom.comp P.alphaAlg = P.spinUEARep := by
    let _ := LieRing.ofAssociativeRing (A := Module.End ℂ P.SpinModule)
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext; intro X
    apply LinearMap.ext; intro s
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, P.alphaAlg_ι]
    rw [P.spinUEARep_ι]
    exact (P.lie_equalRankSpinModule_def X s).symm
  have hmain : ∀ (x : TauCeti.linearInvariants P.𝔱𝔨 ⊗[ℂ] SymmetricAlgebra ℂ (center ℂ P.𝔨))
      (σ : P.W1),
      P.spinUEARep ((P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv x) :
          Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
          UniversalEnvelopingAlgebra ℂ P.𝔨) (P.spinHighestWeightVector σ.1) =
        P.equalRankOrbitEval (P.symProdInvariantsEquiv x) σ •
          P.spinHighestWeightVector σ.1 := by
    intro x σ
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact P.spinAction_harishChandra_symProd_tmul σ a b
    | add x₁ x₂ hx₁ hx₂ =>
      have hL1 : (P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv (x₁ + x₂)) :
          UniversalEnvelopingAlgebra ℂ P.𝔨) =
          (P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv x₁) :
            UniversalEnvelopingAlgebra ℂ P.𝔨) +
          (P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv x₂) :
            UniversalEnvelopingAlgebra ℂ P.𝔨) := by
        have h1 := P.symProdInvariantsEquiv.map_add x₁ x₂
        have h2 := P.equalRankHarishChandra.symm.map_add
          (P.symProdInvariantsEquiv x₁) (P.symProdInvariantsEquiv x₂)
        exact congrArg Subtype.val ((congrArg P.equalRankHarishChandra.symm h1).trans h2)
      have hL2 := congrArg (fun u : UniversalEnvelopingAlgebra ℂ P.𝔨 ↦
          P.spinUEARep u (P.spinHighestWeightVector σ.1)) hL1
      have hL3 := algHom_map_add_apply P.spinUEARep
        (P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv x₁) :
          UniversalEnvelopingAlgebra ℂ P.𝔨)
        (P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv x₂) :
          UniversalEnvelopingAlgebra ℂ P.𝔨)
        (P.spinHighestWeightVector σ.1)
      have hR1 : P.equalRankOrbitEval (P.symProdInvariantsEquiv (x₁ + x₂)) σ =
          P.equalRankOrbitEval (P.symProdInvariantsEquiv x₁) σ +
            P.equalRankOrbitEval (P.symProdInvariantsEquiv x₂) σ := by
        have ha := P.symProdInvariantsEquiv.map_add x₁ x₂
        exact congrFun ((congrArg P.equalRankOrbitEval ha).trans
          (P.equalRankOrbitEval.map_add _ _)) σ
      exact hL2.trans (hL3.trans ((congrArg₂ (· + ·) hx₁ hx₂).trans
        ((add_smul _ _ _).symm.trans (congrArg (· • P.spinHighestWeightVector σ.1) hR1.symm))))
  ext σ
  have h1 := hmain (P.symProdInvariantsEquiv.symm (P.equalRankHarishChandra z)) σ
  have h1a := P.symProdInvariantsEquiv.apply_symm_apply (P.equalRankHarishChandra z)
  have h1b := P.equalRankHarishChandra.symm_apply_apply z
  have h1' : P.spinUEARep z.1 (P.spinHighestWeightVector σ.1) =
      P.equalRankOrbitEval (P.equalRankHarishChandra z) σ • P.spinHighestWeightVector σ.1 := by
    have hlhs := congrArg (fun w : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨) ↦
      P.spinUEARep w.1 (P.spinHighestWeightVector σ.1))
      ((congrArg P.equalRankHarishChandra.symm h1a).trans h1b)
    have hrhs := congrArg (fun p ↦ P.equalRankOrbitEval p σ • P.spinHighestWeightVector σ.1) h1a
    exact hlhs.symm.trans (h1.trans hrhs)
  have h2 : P.spinUEARep z.1 (P.spinHighestWeightVector σ.1) =
      P.equalRankCliffordInvariantsEquivPi (P.equalRankAlphaCenterHom z) σ •
        P.spinHighestWeightVector σ.1 := by
    have hcoe := P.coe_equalRankCliffordInvariantsEquivPi_smul_of_mem
      (P.equalRankAlphaCenterHom z) σ (P.spinHighestWeightVector_mem_spinComponent σ.1)
    rw [P.coe_equalRankAlphaCenterHom_apply] at hcoe
    have hact := congrArg
      (fun (φ : UniversalEnvelopingAlgebra ℂ P.𝔨 →ₐ[ℂ] Module.End ℂ P.SpinModule) ↦
        φ z.1 (P.spinHighestWeightVector σ.1)) hact_eq
    exact hact.symm.trans hcoe
  exact smul_left_injective ℂ (P.spinHighestWeightVector_ne_zero σ.1) (h2.symm.trans h1')

theorem equalRankAlphaCenterHom_surjective :
    Function.Surjective P.equalRankAlphaCenterHom := by
  intro c
  obtain ⟨p, hp⟩ := P.equalRankOrbitEval_surjective (P.equalRankCliffordInvariantsEquivPi c)
  refine ⟨P.equalRankHarishChandra.symm p, P.equalRankCliffordInvariantsEquivPi.injective ?_⟩
  have hsq := P.equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom
    (P.equalRankHarishChandra.symm p)
  have hinv := P.equalRankHarishChandra.apply_symm_apply p
  exact hsq.trans ((congrArg P.equalRankOrbitEval hinv).trans hp)

theorem map_ker_equalRankAlphaCenterHom_eq_shiftedWeylIdeal :
    (RingHom.ker P.equalRankAlphaCenterHom.toRingHom).map P.equalRankHarishChandra.toRingHom =
      P.equalRankShiftedWeylIdeal := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective P.equalRankHarishChandra.toRingHom
    P.equalRankHarishChandra.surjective]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : P.equalRankAlphaCenterHom z = 0 := hz
    rw [← P.ker_equalRankOrbitEval_eq_shiftedWeylIdeal, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hsq := P.equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom z
    exact hsq.symm.trans ((congrArg P.equalRankCliffordInvariantsEquivPi hz0).trans
      (map_zero P.equalRankCliffordInvariantsEquivPi))
  · intro hp
    refine ⟨P.equalRankHarishChandra.symm p, ?_, P.equalRankHarishChandra.apply_symm_apply p⟩
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    apply P.equalRankCliffordInvariantsEquivPi.injective
    have hsq := P.equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom
      (P.equalRankHarishChandra.symm p)
    have hinv := P.equalRankHarishChandra.apply_symm_apply p
    rw [← P.ker_equalRankOrbitEval_eq_shiftedWeylIdeal] at hp
    exact hsq.trans ((congrArg P.equalRankOrbitEval hinv).trans (hp.trans (map_zero _).symm))

/-- Composite homomorphism `S(P.𝔱In𝔨)^{W_𝔨} →ₐ[ℂ] Cl(P.𝔭)^P.𝔨`. -/
noncomputable def equalRankAlphaWeylHom :
    P.weylInvariantsIn𝔨 →ₐ[ℂ] P.equalRankCliffordInvariants :=
  P.equalRankAlphaCenterHom.comp P.equalRankHarishChandra.symm.toAlgHom

@[simp, grind =] theorem equalRankAlphaWeylHom_apply (p : P.weylInvariantsIn𝔨) :
    P.equalRankAlphaWeylHom p = P.equalRankAlphaCenterHom (P.equalRankHarishChandra.symm p) :=
  (rfl)

theorem equalRankCliffordInvariantsEquivPi_equalRankAlphaWeylHom (p : P.weylInvariantsIn𝔨) :
    P.equalRankCliffordInvariantsEquivPi (P.equalRankAlphaWeylHom p) = P.equalRankOrbitEval p := by
  have hsq := P.equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom
    (P.equalRankHarishChandra.symm p)
  have hinv := P.equalRankHarishChandra.apply_symm_apply p
  exact hsq.trans (congrArg P.equalRankOrbitEval hinv)

/-- **Theorem 1.4 (`thm:structure`) for arbitrary equal-rank symmetric pairs**:
`S(P.𝔱In𝔨)^{W_𝔨} ⧸ I_ρ ≃ₐ[ℂ] Cl(P.𝔭)^{P.𝔨}`. -/
noncomputable def equalRankStructureAlgEquiv :
    (P.weylInvariantsIn𝔨 ⧸ P.equalRankShiftedWeylIdeal) ≃ₐ[ℂ] P.equalRankCliffordInvariants :=
  P.equalRankOrbitEvalQuotientAlgEquiv.trans P.equalRankCliffordInvariantsEquivPi.symm

@[simp, grind =] theorem equalRankStructureAlgEquiv_mk (p : P.weylInvariantsIn𝔨) :
    P.equalRankStructureAlgEquiv (Ideal.Quotient.mk P.equalRankShiftedWeylIdeal p) =
      P.equalRankAlphaWeylHom p := by
  apply P.equalRankCliffordInvariantsEquivPi.injective
  have h1 := P.equalRankCliffordInvariantsEquivPi.apply_symm_apply
    (P.equalRankOrbitEvalQuotientAlgEquiv (Ideal.Quotient.mk P.equalRankShiftedWeylIdeal p))
  have h2 := P.equalRankOrbitEvalQuotientAlgEquiv_mk p
  have h3 := P.equalRankCliffordInvariantsEquivPi_equalRankAlphaWeylHom p
  exact h1.trans (h2.trans h3.symm)

/-- Forward degree-doubling filtration inclusion for `equalRankAlphaWeylHom`. -/
theorem equalRankAlphaWeylHom_mem_filtration_two_mul {d : ℕ} {p : P.weylInvariantsIn𝔨}
    (hp : p.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ P.𝔱In𝔨) d) :
    (P.equalRankAlphaWeylHom p : CliffordAlgebra P.𝔭QuadraticForm) ∈
      CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d) := by
  rw [equalRankAlphaWeylHom_apply, coe_equalRankAlphaCenterHom_apply]
  exact P.alphaAlg_mem_filtration_two_mul (P.equalRankHarishChandra_symm_mem_pbwFiltration hp)

private lemma 𝔭Ad_𝔱ss_minusVec' (t : P.𝔱ss) (j : P.noncompactPosRoots) :
    (P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭) (P.minusVec j).1 =
      (-j.1.1 t) • (P.minusVec j).1 := by
  apply Subtype.ext
  rw [P.coe_𝔭Ad_apply, SetLike.val_smul]
  have hm := IsKilling.lie_eq_smul_of_mem_rootSpace
    (P.isSl2System_sl2System.mem_rootSpace (-j.1.1)) t
  have hcoe := congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) hm
  change ⁅((P.𝔱ssTo𝔱In𝔨 t : P.𝔨) : 𝔤), ((P.minusVec j : P.𝔭) : 𝔤)⁆ =
    (-j.1.1 t) • ((P.minusVec j : P.𝔭) : 𝔤)
  rw [P.coe_𝔱ssTo𝔱In𝔨, P.coe_minusVec]
  exact hcoe

private lemma 𝔭Ad_𝔱ss_plusDualVec' (t : P.𝔱ss) (j : P.noncompactPosRoots) :
    (P.𝔭Ad (P.𝔱ssTo𝔱In𝔨 t) : Module.End ℂ P.𝔭) (P.plusDualVec j).1 =
      (j.1.1 t) • (P.plusDualVec j).1 := by
  apply Subtype.ext
  rw [P.coe_𝔭Ad_apply, SetLike.val_smul]
  have hp := IsKilling.lie_eq_smul_of_mem_rootSpace
    (P.isSl2System_sl2System.mem_rootSpace j.1.1) t
  have hcoe := congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) hp
  change ⁅((P.𝔱ssTo𝔱In𝔨 t : P.𝔨) : 𝔤), ((P.plusDualVec j : P.𝔭) : 𝔤)⁆ =
    (j.1.1 t) • ((P.plusDualVec j : P.𝔭) : 𝔤)
  rw [P.coe_plusDualVec, lie_smul, smul_comm, P.coe_𝔱ssTo𝔱In𝔨]
  congr 1

section CliffordBracket

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def adAlphaTheta :
    Module.End ℂ (CliffordAlgebra P.𝔭QuadraticForm) where
  toFun z := ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), z⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

private lemma adAlphaTheta_apply (z : CliffordAlgebra P.𝔭QuadraticForm) :
    P.adAlphaTheta z = ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), z⁆ := rfl

private lemma ad_alphaLie_tTheta_mem_filtration {k : ℕ}
    {x : CliffordAlgebra P.𝔭QuadraticForm}
    (hx : x ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm k) :
    ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), x⁆ ∈
      CliffordAlgebra.filtration P.𝔭QuadraticForm k := by
  change x ∈ (CliffordAlgebra.filtration P.𝔭QuadraticForm k).comap P.adAlphaTheta
  refine ((CliffordAlgebra.filtration_le_iff P.𝔭QuadraticForm).mpr ?_) hx
  intro l hl
  rw [Submodule.mem_comap, P.adAlphaTheta_apply]
  have hword : ∀ (w : List P.𝔭),
      ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨),
          (w.map (ι P.𝔭QuadraticForm)).prod⁆ ∈
        CliffordAlgebra.filtration P.𝔭QuadraticForm w.length := by
    intro w
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, LieRing.of_associative_ring_bracket, mul_one, one_mul,
        sub_self]
      exact Submodule.zero_mem _
    | cons v vs ih =>
      rw [List.map_cons, List.prod_cons, LieRing.of_associative_ring_bracket]
      have hleib :
          P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨) *
              (ι P.𝔭QuadraticForm v * (vs.map (ι P.𝔭QuadraticForm)).prod) -
            (ι P.𝔭QuadraticForm v * (vs.map (ι P.𝔭QuadraticForm)).prod) *
              P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨) =
          ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), ι P.𝔭QuadraticForm v⁆ *
              (vs.map (ι P.𝔭QuadraticForm)).prod +
            ι P.𝔭QuadraticForm v *
              ⁅P.alphaLie (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), (vs.map (ι P.𝔭QuadraticForm)).prod⁆ := by
        simp only [LieRing.of_associative_ring_bracket]; noncomm_ring
      rw [hleib, P.alphaLie_lie_ι]
      refine Submodule.add_mem _ ?_ ?_
      · simpa [Nat.add_comm] using CliffordAlgebra.mul_mem_filtration P.𝔭QuadraticForm
          (CliffordAlgebra.ι_mem_filtration_one P.𝔭QuadraticForm _)
          (CliffordAlgebra.prod_map_ι_mem_filtration P.𝔭QuadraticForm (k := vs.length) le_rfl)
      · simpa [Nat.add_comm] using CliffordAlgebra.mul_mem_filtration P.𝔭QuadraticForm
          (CliffordAlgebra.ι_mem_filtration_one P.𝔭QuadraticForm v) ih
  exact CliffordAlgebra.filtration_mono P.𝔭QuadraticForm hl (hword l)

private lemma ker_inter_biSup_eigenspace_eq {ι W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) (S₀ : Submodule ℂ W) (hS₀ : ∀ w ∈ S₀, T w = 0)
    (N : ι → Submodule ℂ W) (eig : ι → ℂ) :
    ∀ (t : Finset ι), (∀ j ∈ t, eig j ≠ 0) → (∀ j ∈ t, ∀ w ∈ N j, T w = eig j • w) →
      ∀ c ∈ S₀ ⊔ ⨆ j ∈ t, N j, T c = 0 → c ∈ S₀ := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => intro _ _ c hc _; simpa using hc
  | insert j₀ t' hj₀ ih =>
    intro hne heig c hc hTc
    rw [Finset.iSup_insert, ← sup_assoc, sup_comm S₀ (N j₀), sup_assoc] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hc
    have hT_keep : ∀ z ∈ S₀ ⊔ ⨆ j ∈ t', N j, T z ∈ S₀ ⊔ ⨆ j ∈ t', N j := by
      have hle : S₀ ⊔ (⨆ j ∈ t', N j) ≤ (S₀ ⊔ ⨆ j ∈ t', N j).comap T := by
        refine sup_le (fun w hw ↦ ?_) (iSup₂_le fun j hj w hw ↦ ?_)
        · rw [Submodule.mem_comap, hS₀ w hw]; exact Submodule.zero_mem _
        · rw [Submodule.mem_comap, heig j (Finset.mem_insert_of_mem hj) w hw]
          exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (Submodule.smul_mem _ _ hw)))
      exact fun z hz ↦ hle hz
    have hTx : T x = eig j₀ • x := heig j₀ (Finset.mem_insert_self _ _) x hx
    have hdiff_eq : T y - eig j₀ • y = -(eig j₀ • (x + y)) := by
      have hTy : T y = -T x := eq_neg_of_add_eq_zero_right (by rwa [← map_add])
      rw [hTy, hTx, smul_add]; abel
    have hmem' : -(eig j₀ • (x + y)) ∈ S₀ ⊔ ⨆ j ∈ t', N j := by
      rw [← hdiff_eq]
      exact sub_mem (hT_keep y hy) (Submodule.smul_mem _ _ hy)
    have hT_zero' : T (-(eig j₀ • (x + y))) = 0 := by
      rw [map_neg, map_smul, hTc, smul_zero, neg_zero]
    have hinS₀ := ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ heig j (Finset.mem_insert_of_mem hj)) _ hmem' hT_zero'
    have hnz : -eig j₀ ≠ 0 := neg_ne_zero.mpr (hne j₀ (Finset.mem_insert_self _ _))
    have hscale : (-eig j₀)⁻¹ • (-(eig j₀ • (x + y))) = x + y := by
      rw [← neg_smul, inv_smul_smul₀ hnz]
    exact hscale ▸ S₀.smul_mem _ hinS₀

private lemma sum_map_le_length_mul {ι : Type*} (m : ι → ℤ) (M₀ : ℕ)
    (hM₀ : ∀ i, -(M₀ : ℤ) ≤ m i ∧ m i ≤ (M₀ : ℤ)) (w : List ι) :
    -(w.length : ℤ) * (M₀ : ℤ) ≤ (w.map m).sum ∧
      (w.map m).sum ≤ (w.length : ℤ) * (M₀ : ℤ) := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    obtain ⟨h1, h2⟩ := hM₀ a
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    constructor <;> nlinarith

private lemma odd_sum_map_of_odd {ι : Type*} (m : ι → ℤ) (hm : ∀ i, Odd (m i))
    (w : List ι) : Even (w.map m).sum ↔ Even w.length := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Int.even_add, Nat.even_add_one, ← ih]
    have hna : ¬ Even (m a) := Int.not_even_iff_odd.mpr (hm a)
    tauto

/-- **Odd-step stabilization**: for every `d : ℕ`, `Cl^{≤ 2d + 1}(P.𝔭)^P.𝔨 ≤ Cl^{≤ 2d}(P.𝔭)`.
Proof: `ad (α(t_θ))` acts semisimply with odd integer eigenvalues on every word of length `2d + 1`
in the root-vector basis `P.𝔭RootBasis`, hence has trivial kernel on `GradedPiece (ι Q) (2d + 1)`.
-/
theorem equalRankCliffordInvariants_inf_filtration_two_mul_add_one (d : ℕ) :
    CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d + 1) ⊓
        P.equalRankCliffordInvariants.toSubmodule ≤
      CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d) := by
  classical
  rintro c ⟨hcF, hcInv⟩
  let m : P.noncompactPosRoots ⊕ P.noncompactPosRoots → ℤ
    | Sum.inl j => -(P.exists_int_root_tTheta j.1).choose
    | Sum.inr j => (P.exists_int_root_tTheta j.1).choose
  have hm_odd : ∀ i, Odd (m i) := by
    rintro (j | j)
    · exact ((P.exists_int_root_tTheta j.1).choose_spec.2.2.mpr
        (P.mem_noncompactPosRoots.mp j.2).2).neg
    · exact (P.exists_int_root_tTheta j.1).choose_spec.2.2.mpr
        (P.mem_noncompactPosRoots.mp j.2).2
  have hD_basis : ∀ i,
      P.adAlphaTheta (ι P.𝔭QuadraticForm (P.𝔭RootBasis i)) =
        (m i : ℂ) • ι P.𝔭QuadraticForm (P.𝔭RootBasis i) := by
    rintro (j | j)
    · rw [P.adAlphaTheta_apply, P.alphaLie_lie_ι, P.𝔭RootBasis_inl, P.𝔭Ad_𝔱ss_minusVec',
        map_smul, (P.exists_int_root_tTheta j.1).choose_spec.1]
      simp [m]
    · rw [P.adAlphaTheta_apply, P.alphaLie_lie_ι, P.𝔭RootBasis_inr, P.𝔭Ad_𝔱ss_plusDualVec',
        map_smul, (P.exists_int_root_tTheta j.1).choose_spec.1]
  have hD_word : ∀ l : List (P.noncompactPosRoots ⊕ P.noncompactPosRoots),
      P.adAlphaTheta ((l.map fun i ↦ ι P.𝔭QuadraticForm (P.𝔭RootBasis i)).prod) =
        ((l.map m).sum : ℂ) •
          (l.map fun i ↦ ι P.𝔭QuadraticForm (P.𝔭RootBasis i)).prod := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Int.cast_zero, zero_smul,
        P.adAlphaTheta_apply, LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Int.cast_add]
      have hleib : P.adAlphaTheta (ι P.𝔭QuadraticForm (P.𝔭RootBasis i) *
            (l.map fun k ↦ ι P.𝔭QuadraticForm (P.𝔭RootBasis k)).prod) =
          P.adAlphaTheta (ι P.𝔭QuadraticForm (P.𝔭RootBasis i)) *
              (l.map fun k ↦ ι P.𝔭QuadraticForm (P.𝔭RootBasis k)).prod +
            ι P.𝔭QuadraticForm (P.𝔭RootBasis i) *
              P.adAlphaTheta ((l.map fun k ↦ ι P.𝔭QuadraticForm (P.𝔭RootBasis k)).prod) := by
        simp only [P.adAlphaTheta_apply, LieRing.of_associative_ring_bracket]
        noncomm_ring
      rw [hleib, hD_basis i, ih, smul_mul_assoc, mul_smul_comm, add_smul]
  have hD_keep : ∀ (k : ℕ) {z : CliffordAlgebra P.𝔭QuadraticForm},
      z ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm k →
        P.adAlphaTheta z ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm k :=
    fun _ _ hz ↦ P.ad_alphaLie_tTheta_mem_filtration hz
  let D_prev : TauCeti.Algebra.wordFiltration (ι P.𝔭QuadraticForm) (2 * d + 1) →ₗ[ℂ]
      TauCeti.Algebra.wordFiltration (ι P.𝔭QuadraticForm) (2 * d + 1) :=
    P.adAlphaTheta.restrict (fun _ hx ↦ hD_keep (2 * d + 1) hx)
  let T : Module.End ℂ (TauCeti.Algebra.wordFiltration.GradedPiece (ι P.𝔭QuadraticForm)
      (2 * d + 1)) :=
    (TauCeti.Algebra.wordFiltration.previousRestricted (ι P.𝔭QuadraticForm) (2 * d + 1)).mapQ
      (TauCeti.Algebra.wordFiltration.previousRestricted (ι P.𝔭QuadraticForm) (2 * d + 1))
      D_prev (fun w hw ↦ by
        rw [Submodule.mem_comap]
        rw [TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff,
          TauCeti.Algebra.wordFiltrationPrevious_succ] at hw ⊢
        exact hD_keep (2 * d) hw)
  let M₀ : ℕ := Finset.univ.sup fun i ↦ (m i).natAbs
  let M : ℤ := ((2 * d + 1 : ℕ) : ℤ) * (M₀ : ℤ)
  let t : Finset ℤ := (Finset.Icc (-M) M).filter Odd
  have hT_mk : ∀ (z : CliffordAlgebra P.𝔭QuadraticForm)
      (hz : z ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d + 1)),
      T (Submodule.Quotient.mk ⟨z, hz⟩) =
        Submodule.Quotient.mk ⟨P.adAlphaTheta z, hD_keep (2 * d + 1) hz⟩ := fun _ _ ↦ rfl
  let x : TauCeti.Algebra.wordFiltration.GradedPiece (ι P.𝔭QuadraticForm) (2 * d + 1) :=
    Submodule.Quotient.mk ⟨c, hcF⟩
  have hx_mem : x ∈ (⊥ : Submodule ℂ _) ⊔ ⨆ n ∈ t, T.eigenspace (n : ℂ) := by
    refine TauCeti.Algebra.wordFiltration.gradedPiece_induction_on_of_span
      (ι P.𝔭QuadraticForm) P.𝔭RootBasis P.𝔭RootBasis.span_eq x ?_
      (Submodule.zero_mem _) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ ha ↦ Submodule.smul_mem _ r ha)
    intro l hl
    have hsum_odd : Odd (l.map m).sum := by
      rw [← Int.not_even_iff_odd, odd_sum_map_of_odd m hm_odd l, hl]
      exact Nat.not_even_iff_odd.mpr ⟨d, rfl⟩
    have hsum_bd : -M ≤ (l.map m).sum ∧ (l.map m).sum ≤ M := by
      have hM₀ : ∀ i, -(M₀ : ℤ) ≤ m i ∧ m i ≤ (M₀ : ℤ) := fun i ↦ by
        have hle : (m i).natAbs ≤ M₀ :=
          Finset.le_sup (f := fun i ↦ (m i).natAbs) (Finset.mem_univ i)
        omega
      have hgl := sum_map_le_length_mul m M₀ hM₀ l
      rw [hl] at hgl
      exact hgl
    have ht_mem : (l.map m).sum ∈ t :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hsum_bd, hsum_odd⟩
    refine Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem (l.map m).sum (Submodule.mem_iSup_of_mem ht_mem ?_))
    rw [Module.End.mem_eigenspace_iff, hT_mk]
    exact (congrArg Submodule.Quotient.mk (Subtype.ext (hD_word l))).trans
      (Submodule.Quotient.mk_smul _ ((l.map m).sum : ℂ) _)
  have hTx : T x = 0 := by
    rw [hT_mk]
    have hDc : P.adAlphaTheta c = 0 := by
      rw [P.adAlphaTheta_apply, LieRing.of_associative_ring_bracket,
        ((P.mem_equalRankCliffordInvariants_iff).mp hcInv) (P.𝔱ssTo𝔱In𝔨 P.tTheta : P.𝔨), sub_self]
    rw [show (⟨P.adAlphaTheta c, hD_keep (2 * d + 1) hcF⟩ :
        TauCeti.Algebra.wordFiltration (ι P.𝔭QuadraticForm) (2 * d + 1)) = 0 from
      Subtype.ext hDc, Submodule.Quotient.mk_zero]
  have hx0 : x ∈ (⊥ : Submodule ℂ _) :=
    ker_inter_biSup_eigenspace_eq T ⊥
      (fun _ hw ↦ by rw [Submodule.mem_bot] at hw; subst hw; exact map_zero T)
      (fun n : ℤ ↦ T.eigenspace (n : ℂ)) (fun n : ℤ ↦ (n : ℂ)) t
      (fun n hn ↦ by
        have hodd : Odd n := (Finset.mem_filter.mp hn).2
        have hnz : n ≠ 0 := fun h0 ↦ by subst h0; simp at hodd
        exact Int.cast_ne_zero.mpr hnz)
      (fun n _ _ hw ↦ Module.End.mem_eigenspace_iff.mp hw) x hx_mem hTx
  rw [Submodule.mem_bot] at hx0
  have hc_prev := (TauCeti.Algebra.wordFiltration.gradedPiece_mk_eq_zero_iff
    (ι P.𝔭QuadraticForm) ⟨c, hcF⟩).mp hx0
  simpa using hc_prev

end CliffordBracket

end StructureTheorem

/-! ### Compact Symmetric Pair Corollary and `(su(2), so(2))` Non-Vacuity Witness -/

section CompactCorollaryAndWitness

/-- **Theorem 1.4 (`thm:structure`) for compact connected symmetric pairs**:
given a finite-dimensional compact real Lie algebra `𝔤₀`, a real Lie involution `θ₀`, and a
complex Cartan subalgebra `𝔱 ≤ 𝔤^θ` of `𝔤 = ℂ ⊗[ℝ] 𝔤₀`, the induced equal-rank pair `P` satisfies
`(S(P.𝔱In𝔨)^{W_𝔨} ⧸ I_ρ) ≃ₐ[ℂ] Cl(P.𝔭)^{P.𝔨}`. -/
noncomputable def compactRealFormStructureAlgEquiv {𝔤₀ : Type*} [LieRing 𝔤₀] [LieAlgebra ℝ 𝔤₀]
    [FiniteDimensional ℝ 𝔤₀] (hcmp : LieAlgebra.IsCompactRealLieAlgebra 𝔤₀)
    (θ₀ : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔤₀) (hθ₀ : θ₀.IsInvolutive)
    (𝔱 : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤₀)) [𝔱.IsCartanSubalgebra]
    (h𝔱_le : 𝔱.toSubmodule ≤ (LieEquiv.baseChange ℂ θ₀).toLieHom.fixedSubalgebra.toSubmodule) :
    let _ := hasCentralRadical_baseChange_of_compact hcmp
    let P := EqualRankSymmetricPair.ofCompactRealForm hcmp θ₀ hθ₀ 𝔱 h𝔱_le
    (P.weylInvariantsIn𝔨 ⧸ P.equalRankShiftedWeylIdeal) ≃ₐ[ℂ] P.equalRankCliffordInvariants :=
  let _ := hasCentralRadical_baseChange_of_compact hcmp
  let P := EqualRankSymmetricPair.ofCompactRealForm hcmp θ₀ hθ₀ 𝔱 h𝔱_le
  P.equalRankStructureAlgEquiv

section SuTwoWitness

open scoped Matrix

private noncomputable def suTwoRealInvolution :
    LieAlgebra.suSl (Fin 2) ≃ₗ⁅ℝ⁆ LieAlgebra.suSl (Fin 2) :=
  let φ := PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have hDH : Dᴴ = D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hmem : ∀ A ∈ LieAlgebra.suSl (Fin 2), φ A ∈ LieAlgebra.suSl (Fin 2) := by
    intro A hA
    rw [LieAlgebra.mem_suSl_iff] at hA ⊢
    rw [PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution_apply_val]
    change (D * A.1 * D)ᴴ = -(D * A.1 * D)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, hA]
    noncomm_ring
  { toFun := fun A ↦ ⟨φ A.1, hmem A.1 A.2⟩
    invFun := fun A ↦ ⟨φ A.1, hmem A.1 A.2⟩
    left_inv := fun A ↦ Subtype.ext
      (PaperLib.Algebra.Lie.SymmetricPairCohomology.isInvolutive_slTwoCartanInvolution A.1)
    right_inv := fun A ↦ Subtype.ext
      (PaperLib.Algebra.Lie.SymmetricPairCohomology.isInvolutive_slTwoCartanInvolution A.1)
    map_add' := fun _ _ ↦ Subtype.ext (φ.map_add _ _)
    map_smul' := fun r A ↦ Subtype.ext <| by
      change φ (algebraMap ℝ ℂ r • A.1) = algebraMap ℝ ℂ r • φ A.1
      exact φ.map_smul (algebraMap ℝ ℂ r) A.1
    map_lie' := fun {A B} ↦ Subtype.ext (φ.map_lie (x := A.1) (y := B.1)) }

private lemma suTwoRealInvolution_involutive : suTwoRealInvolution.IsInvolutive :=
  fun A ↦ Subtype.ext
    (PaperLib.Algebra.Lie.SymmetricPairCohomology.isInvolutive_slTwoCartanInvolution A.1)

private noncomputable def suTwoComplexEquivSl2 :
    ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2) ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  let _ := LieAlgebra.instLieAlgebraRealComplexSl (Fin 2)
  (LieAlgebra.isCompactRealForm_suSl (Fin 2)).isRealForm.lieEquiv

private lemma suTwoComplexEquivSl2_tmul (c : ℂ) (A : LieAlgebra.suSl (Fin 2)) :
    suTwoComplexEquivSl2 (c ⊗ₜ[ℝ] A) =
      c • (A.1 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  let _ := LieAlgebra.instLieAlgebraRealComplexSl (Fin 2)
  exact LieAlgebra.IsRealForm.lieEquiv_tmul _ c A

private lemma suTwoComplexEquivSl2_involution (x : ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) :
    suTwoComplexEquivSl2 (LieEquiv.baseChange ℂ suTwoRealInvolution x) =
      PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution
        (suTwoComplexEquivSl2 x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c A =>
    rw [LieEquiv.baseChange_tmul, suTwoComplexEquivSl2_tmul, suTwoComplexEquivSl2_tmul]
    change c • (PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution A.1) =
      PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution (c • A.1)
    rw [map_smul]
  | add x y hx hy =>
    rw [map_add (LieEquiv.baseChange ℂ suTwoRealInvolution) x y,
      map_add suTwoComplexEquivSl2, hx, hy, map_add suTwoComplexEquivSl2 x y,
      map_add PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution]

/-- Diagonal Cartan subalgebra of `ℂ ⊗[ℝ] su(2) ≃ sl₂(ℂ)`. -/
noncomputable def suTwoCartan : LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) :=
  (TauCeti.slTwoDiagonalCartan ℂ).comap suTwoComplexEquivSl2.toLieHom

instance instIsCartanSubalgebra_suTwoCartan : suTwoCartan.IsCartanSubalgebra := by
  let e : suTwoCartan ≃ₗ⁅ℂ⁆ TauCeti.slTwoDiagonalCartan ℂ :=
    { toFun := fun t ↦ ⟨suTwoComplexEquivSl2 t.1, t.2⟩
      invFun := fun t ↦ ⟨suTwoComplexEquivSl2.symm t.1, by
        rw [suTwoCartan, LieSubalgebra.mem_comap]
        dsimp only [LieEquiv.coe_toLieHom]
        rw [suTwoComplexEquivSl2.apply_symm_apply]; exact t.2⟩
      left_inv := fun _ ↦ Subtype.ext (suTwoComplexEquivSl2.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (suTwoComplexEquivSl2.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_smul _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (suTwoComplexEquivSl2.map_lie _ _) }
  refine
    { nilpotent := by
        have : LieModule.IsNilpotent (TauCeti.slTwoDiagonalCartan ℂ)
            (TauCeti.slTwoDiagonalCartan ℂ) :=
          (TauCeti.slTwoDiagonalCartan_isCartan ℂ).nilpotent
        exact e.injective.lieModuleIsNilpotent (f := e.toLieHom)
          (fun x y ↦ (e.map_lie (x := x) (y := y)).symm)
      self_normalizing := by
        apply le_antisymm _ (LieSubalgebra.le_normalizer _)
        intro y hy
        rw [LieSubalgebra.mem_normalizer_iff] at hy
        have hnorm : suTwoComplexEquivSl2 y ∈ (TauCeti.slTwoDiagonalCartan ℂ).normalizer := by
          rw [LieSubalgebra.mem_normalizer_iff]
          intro x hx
          have hx' := hy (suTwoComplexEquivSl2.symm x) (by
            rw [suTwoCartan, LieSubalgebra.mem_comap]
            dsimp only [LieEquiv.coe_toLieHom]
            rw [suTwoComplexEquivSl2.apply_symm_apply]; exact hx)
          rw [suTwoCartan, LieSubalgebra.mem_comap] at hx'
          dsimp only [LieEquiv.coe_toLieHom] at hx'
          rw [suTwoComplexEquivSl2.map_lie, suTwoComplexEquivSl2.apply_symm_apply] at hx'
          exact hx'
        rwa [(TauCeti.slTwoDiagonalCartan_isCartan ℂ).self_normalizing] at hnorm }

private lemma suTwoCartan_le_fixed :
    suTwoCartan.toSubmodule ≤
      (LieEquiv.baseChange ℂ suTwoRealInvolution).toLieHom.fixedSubalgebra.toSubmodule := by
  intro x hx
  rw [LieSubalgebra.mem_toSubmodule, LieHom.mem_fixedSubalgebra]
  apply suTwoComplexEquivSl2.injective
  rw [LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom, suTwoComplexEquivSl2_involution]
  have hx' : suTwoComplexEquivSl2 x ∈
      LieHom.fixedSubalgebra
        PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution.toLieHom := by
    rw [PaperLib.Algebra.Lie.SymmetricPairCohomology.fixedSubalgebra_slTwoCartanInvolution]
    exact hx
  exact (LieHom.mem_fixedSubalgebra).mp hx'

local instance instHasCentralRadical_suTwo :
    HasCentralRadical ℂ (ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) :=
  hasCentralRadical_baseChange_of_compact
    (LieAlgebra.isCompactRealForm_suSl (Fin 2)).isCompactRealLieAlgebra

/-- Concrete equal-rank compact symmetric pair witness `(SU(2), U(1))` (`(sl₂(ℂ), 𝔥)`). -/
noncomputable def suTwoPair : EqualRankSymmetricPair (ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) :=
  EqualRankSymmetricPair.ofCompactRealForm
    (LieAlgebra.isCompactRealForm_suSl (Fin 2)).isCompactRealLieAlgebra
    suTwoRealInvolution suTwoRealInvolution_involutive suTwoCartan suTwoCartan_le_fixed

private lemma suTwoPair_θ :
    suTwoPair.θ = LieEquiv.baseChange ℂ suTwoRealInvolution :=
  EqualRankSymmetricPair.ofCompactRealForm_θ _ _ _ _ _

private lemma suTwoPair_𝔱 : suTwoPair.𝔱 = suTwoCartan :=
  EqualRankSymmetricPair.ofCompactRealForm_𝔱 _ _ _ _ _

private lemma finrank_slTwoDiagonalCartan :
    Module.finrank ℂ (TauCeti.slTwoDiagonalCartan ℂ) = 1 := by
  have hsp : Submodule.span ℂ {TauCeti.slTwoCartanGenerator ℂ} = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨x.1.1 0 0, (TauCeti.eq_smul_slTwoCartanGenerator x).symm⟩
  have hnz : TauCeti.slTwoCartanGenerator ℂ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun t : TauCeti.slTwoDiagonalCartan ℂ ↦ t.1.1 0 0) h
    simp [TauCeti.coe_slTwoCartanGenerator, LieAlgebra.SpecialLinear.val_singleSubSingle] at h0
  rw [← finrank_top ℂ (TauCeti.slTwoDiagonalCartan ℂ), ← hsp, finrank_span_singleton hnz]

private lemma finrank_suTwoPair_𝔨 : Module.finrank ℂ suTwoPair.𝔨 = 1 := by
  let e : suTwoPair.𝔨 ≃ₗ[ℂ] TauCeti.slTwoDiagonalCartan ℂ :=
    { toFun := fun x ↦ ⟨suTwoComplexEquivSl2 x.1, by
        rw [← PaperLib.Algebra.Lie.SymmetricPairCohomology.fixedSubalgebra_slTwoCartanInvolution,
          LieHom.mem_fixedSubalgebra]
        have hx : suTwoPair.θ x.1 = x.1 := suTwoPair.mem_𝔨_iff.mp x.2
        rw [suTwoPair_θ] at hx
        exact (suTwoComplexEquivSl2_involution x.1).symm.trans
          (congrArg suTwoComplexEquivSl2 hx)⟩
      invFun := fun t ↦ ⟨suTwoComplexEquivSl2.symm t.1, by
        rw [suTwoPair.mem_𝔨_iff, suTwoPair_θ]
        apply suTwoComplexEquivSl2.injective
        rw [LieEquiv.coe_toLieHom, suTwoComplexEquivSl2_involution,
          suTwoComplexEquivSl2.apply_symm_apply]
        have ht : t.1 ∈
            LieHom.fixedSubalgebra
              PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution.toLieHom := by
          rw [PaperLib.Algebra.Lie.SymmetricPairCohomology.fixedSubalgebra_slTwoCartanInvolution]
          exact t.2
        exact (LieHom.mem_fixedSubalgebra).mp ht⟩
      left_inv := fun _ ↦ Subtype.ext (suTwoComplexEquivSl2.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (suTwoComplexEquivSl2.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_smul _ _) }
  rw [LinearEquiv.finrank_eq e, finrank_slTwoDiagonalCartan]

private lemma finrank_suTwoPair_𝔱In𝔨 : Module.finrank ℂ suTwoPair.𝔱In𝔨 = 1 := by
  let e : suTwoPair.𝔱In𝔨 ≃ₗ[ℂ] TauCeti.slTwoDiagonalCartan ℂ :=
    { toFun := fun t ↦ ⟨suTwoComplexEquivSl2 (t : suTwoPair.𝔨).1, by
        have ht := suTwoPair.mem_𝔱In𝔨_iff.mp t.2
        rw [suTwoPair_𝔱] at ht
        exact ht⟩
      invFun := fun t ↦
        have ht_cartan : suTwoComplexEquivSl2.symm t.1 ∈ suTwoCartan := by
          rw [suTwoCartan, LieSubalgebra.mem_comap]
          dsimp only [LieEquiv.coe_toLieHom]
          rw [suTwoComplexEquivSl2.apply_symm_apply]
          exact t.2
        ⟨⟨suTwoComplexEquivSl2.symm t.1, by
          rw [suTwoPair.mem_𝔨_iff, suTwoPair_θ]
          exact (LieHom.mem_fixedSubalgebra).mp (suTwoCartan_le_fixed ht_cartan)⟩, by
          rw [suTwoPair.mem_𝔱In𝔨_iff, suTwoPair_𝔱]
          exact ht_cartan⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (suTwoComplexEquivSl2.symm_apply_apply _))
      right_inv := fun _ ↦ Subtype.ext (suTwoComplexEquivSl2.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (suTwoComplexEquivSl2.map_smul _ _) }
  rw [LinearEquiv.finrank_eq e, finrank_slTwoDiagonalCartan]

private lemma finrank_spinComponent_eq_one_of_𝔱In𝔨_eq_top
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)
    (h𝔱_top : P.𝔱In𝔨.toSubmodule = ⊤) {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) :
    Module.finrank ℂ (P.spinComponent σ) = 1 := by
  let L₀ : LieSubmodule ℂ P.𝔨 P.SpinModule :=
    { toSubmodule := Submodule.span ℂ {P.spinHighestWeightVector σ}
      lie_mem := fun {X w} hw ↦ by
        change w ∈ Submodule.span ℂ {P.spinHighestWeightVector σ} at hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨r, rfl⟩ := hw
        have hX : X ∈ P.𝔱In𝔨 := by
          rw [← LieSubalgebra.mem_toSubmodule, h𝔱_top]; trivial
        rw [lie_smul, P.lie_𝔱In𝔨_spinHighestWeightVector hσ ⟨X, hX⟩]
        exact Submodule.smul_mem _ _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) }
  have hle1_lie : P.spinComponent σ ≤ L₀ := by
    rw [P.spinComponent_def, LieSubmodule.lieSpan_le]
    intro _ hw
    rw [Set.mem_singleton_iff] at hw; subst hw
    exact Submodule.subset_span (Set.mem_singleton _)
  have hle1 : (P.spinComponent σ : Submodule ℂ P.SpinModule) ≤
      Submodule.span ℂ {P.spinHighestWeightVector σ} :=
    hle1_lie
  have hle2 : Submodule.span ℂ {P.spinHighestWeightVector σ} ≤
      (P.spinComponent σ : Submodule ℂ P.SpinModule) :=
    Submodule.span_le.mpr fun _ hw ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw
      exact P.spinHighestWeightVector_mem_spinComponent σ
  have heq : (P.spinComponent σ : Submodule ℂ P.SpinModule) =
      Submodule.span ℂ {P.spinHighestWeightVector σ} := le_antisymm hle1 hle2
  change Module.finrank ℂ (P.spinComponent σ : Submodule ℂ P.SpinModule) = 1
  rw [heq, finrank_span_singleton (P.spinHighestWeightVector_ne_zero σ)]

private lemma card_W1_eq_two_pow_of_𝔱In𝔨_eq_top
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)
    (h𝔱_top : P.𝔱In𝔨.toSubmodule = ⊤) :
    P.W1.card = 2 ^ P.noncompactPosRoots.card := by
  have hspin1 : ∀ σ ∈ P.W1, Module.finrank ℂ (P.spinComponent σ) = 1 :=
    fun _ hσ ↦ finrank_spinComponent_eq_one_of_𝔱In𝔨_eq_top P h𝔱_top hσ
  have hsum := P.sum_finrank_spinComponent_eq_two_pow
  rw [Finset.sum_congr rfl hspin1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- `|W^1| = 2` for `suTwoPair`. -/
@[simp] theorem suTwoPair_W1_card : suTwoPair.W1.card = 2 := by
  have hfin_𝔤 : Module.finrank ℂ (ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) = 3 := by
    rw [LinearEquiv.finrank_eq suTwoComplexEquivSl2.toLinearEquiv,
      Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℂ), Fintype.card_fin]
  have hfin_kp : Module.finrank ℂ suTwoPair.𝔨 + Module.finrank ℂ suTwoPair.𝔭 =
      Module.finrank ℂ (ℂ ⊗[ℝ] LieAlgebra.suSl (Fin 2)) :=
    Submodule.finrank_add_eq_of_isCompl suTwoPair.isCompl_𝔨_𝔭
  have hfin_𝔭 : Module.finrank ℂ suTwoPair.𝔭 = 2 := by
    rw [finrank_suTwoPair_𝔨, hfin_𝔤] at hfin_kp; omega
  have hnc : suTwoPair.noncompactPosRoots.card = 1 := by
    have hbasis := Module.finrank_eq_card_basis suTwoPair.𝔭RootBasis
    simp only [Fintype.card_sum, Fintype.card_coe] at hbasis
    omega
  have h𝔱_top : suTwoPair.𝔱In𝔨.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (show Module.finrank ℂ suTwoPair.𝔱In𝔨.toSubmodule = Module.finrank ℂ suTwoPair.𝔨 from
        finrank_suTwoPair_𝔱In𝔨.trans finrank_suTwoPair_𝔨.symm)
  rw [card_W1_eq_two_pow_of_𝔱In𝔨_eq_top suTwoPair h𝔱_top, hnc, pow_one]

/-- `dim_ℂ Cl(𝔭)^𝔨 = 2` for `suTwoPair`. -/
theorem finrank_suTwoPair_cliffordInvariants :
    Module.finrank ℂ suTwoPair.equalRankCliffordInvariants = 2 := by
  rw [suTwoPair.finrank_equalRankCliffordInvariants, suTwoPair_W1_card]

/-- Non-vacuity witness instantiating `compactRealFormStructureAlgEquiv` on `(SU(2), U(1))`. -/
noncomputable def suTwoStructureAlgEquiv :
    (suTwoPair.weylInvariantsIn𝔨 ⧸ suTwoPair.equalRankShiftedWeylIdeal) ≃ₐ[ℂ]
      suTwoPair.equalRankCliffordInvariants :=
  compactRealFormStructureAlgEquiv
    (LieAlgebra.isCompactRealForm_suSl (Fin 2)).isCompactRealLieAlgebra
    suTwoRealInvolution suTwoRealInvolution_involutive suTwoCartan suTwoCartan_le_fixed

end SuTwoWitness

end CompactCorollaryAndWitness

end EqualRankSymmetricPair

end Papers.arxiv_2411_11663

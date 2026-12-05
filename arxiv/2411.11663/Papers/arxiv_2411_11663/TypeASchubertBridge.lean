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

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import Papers.arxiv_2411_11663.WeylOrbitEval
public import Papers.arxiv_2411_11663.TypeAShuffles

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Type A Grassmannian Invariants, Schubert Ring Bridge, and Schur Evaluation Matrix

This module specializes the Weyl-orbit evaluation theory of
`Papers.arxiv_2411_11663.WeylOrbitEval` using the Type A shuffle combinatorics of
`Papers.arxiv_2411_11663.TypeAShuffles`, establishing in Lean with standard axioms:

- the explicit isomorphism `symmetricAlgebraInvariantsEquivWeylInvariants` identifying
  `SymmetricAlgebra K (Module.Dual K (Fin (k + m) → K))^{S_k × S_m}` with `weylInvariants K k m`,
- the positive-degree and shifted Weyl ideals `typeAPositiveIdeal` (`I_+`) and `typeAShiftedIdeal`
  (`I_ρ`), together with the Type A Borel presentation `typeAPositiveQuotientEquivSchubert`
  (`weylInvariants K k m ⧸ typeAPositiveIdeal K k m ≃ₐ[K] MvPolynomial.SchubertRing K k m`),
- the box-Schur subspace `boxSchurSubspace` (`\mathcal{P}_{k × m}`), its basis `boxSchurBasis`,
  and the induced bases `basisQuotientTypeAPositiveIdeal` and `basisQuotientTypeAShiftedIdeal`,
- the polynomial Weyl-orbit evaluation `typeAOrbitEval`, its surjectivity, kernel `I_ρ`, and
  quotient isomorphism `typeAShiftedQuotientAlgEquiv`,
- the Schur evaluation matrix `schurEvalMatrix` and its invertibility `isUnit_schurEvalMatrix`
  for any coordinate-distinct weight `ρ` (in particular `weylVector K (k + m)`).

## Main declarations

- `Papers.arxiv_2411_11663.weylInvariants`,
  `Papers.arxiv_2411_11663.symmetricAlgebraInvariantsEquivWeylInvariants`,
  `Papers.arxiv_2411_11663.typeAPositiveIdeal`,
  `Papers.arxiv_2411_11663.typeAShiftedIdeal`,
  `Papers.arxiv_2411_11663.firstVarsSchur`,
  `Papers.arxiv_2411_11663.boxSchurSubspace`,
  `Papers.arxiv_2411_11663.boxSchurBasis`,
  `Papers.arxiv_2411_11663.typeAPositiveQuotientEquivSchubert`,
  `Papers.arxiv_2411_11663.basisQuotientTypeAPositiveIdeal`,
  `Papers.arxiv_2411_11663.basisQuotientTypeAShiftedIdeal`.
- `Papers.arxiv_2411_11663.typeAOrbitEval`,
  `Papers.arxiv_2411_11663.typeAOrbitEval_surjective`,
  `Papers.arxiv_2411_11663.finrank_quotient_typeAPositiveIdeal`,
  `Papers.arxiv_2411_11663.finrank_quotient_typeAShiftedIdeal`,
  `Papers.arxiv_2411_11663.ker_typeAOrbitEval_eq_typeAShiftedIdeal`,
  `Papers.arxiv_2411_11663.typeAShiftedQuotientAlgEquiv`,
  `Papers.arxiv_2411_11663.schurEvalMatrix`,
  `Papers.arxiv_2411_11663.bijective_mulVecLin_schurEvalMatrix`,
  `Papers.arxiv_2411_11663.isUnit_schurEvalMatrix`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 1 (`\eqref{thmCB}`, `\mathcal{P}_{k \times (n-k)}`), Section 2
  (`\eqref{evrho}`, Lemma 2.2, Lemma 2.3), and Section 3 (Schur evaluation matrix `M`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open scoped TensorProduct

/-! ### Polynomial Invariants, Schubert Ring Bridge, and Schur Evaluation Matrix -/

section TypeAPolynomialBridge

/-- The subalgebra of `S_k × S_m`-invariant polynomials inside `MvPolynomial (Fin (k + m)) K`. -/
def weylInvariants (K : Type*) [CommRing K] (k m : ℕ) :
    Subalgebra K (MvPolynomial (Fin (k + m)) K) where
  carrier := {p | ∀ w ∈ youngSubgroup k m, MvPolynomial.rename w p = p}
  mul_mem' {a b} ha hb w hw := by rw [map_mul, ha w hw, hb w hw]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' c w _ := MvPolynomial.rename_C _ c

/-- Membership characterization for `weylInvariants K k m`. -/
@[simp, grind =] theorem mem_weylInvariants_iff {K : Type*} [CommRing K] {k m : ℕ}
    {p : MvPolynomial (Fin (k + m)) K} :
    p ∈ weylInvariants K k m ↔ ∀ w ∈ youngSubgroup k m, MvPolynomial.rename w p = p := Iff.rfl

/-- Every symmetric polynomial in `Fin (k + m)` variables belongs to `weylInvariants K k m`. -/
theorem symmetricSubalgebra_le_weylInvariants (K : Type*) [CommRing K] (k m : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ≤ weylInvariants K k m := fun p hp w _ ↦
  ((MvPolynomial.mem_symmetricSubalgebra p).mp hp) w

/-- Algebra isomorphism identifying `SymmetricAlgebra K (Dual K (Fin (k + m) → K))^{S_k × S_m}`
with `weylInvariants K k m`. -/
noncomputable def symmetricAlgebraInvariantsEquivWeylInvariants (K : Type*) [Field K] (k m : ℕ) :
    Representation.symmetricAlgebraInvariants
        ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ≃ₐ[K]
      weylInvariants K k m :=
  let e := SymmetricAlgebra.equivMvPolynomial (stdDualBasis K (k + m))
  (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by
    have hcomap :
        Representation.symmetricAlgebraInvariants
            ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) =
          (weylInvariants K k m).comap e.toAlgHom := by
      ext p
      rw [Representation.mem_symmetricAlgebraInvariants, Subalgebra.mem_comap,
        mem_weylInvariants_iff]
      refine ⟨fun hp w hw ↦ ?_, fun hp w ↦ ?_⟩
      · have hw' := congrArg e (hp ⟨w, hw⟩)
        change MvPolynomial.rename w (e p) = e p
        rw [← equivMvPolynomial_symmetricAlgebra_permWeightAction_dual]
        simpa only [Representation.symmetricAlgebra_comp_apply, Subgroup.coe_subtype] using hw'
      · apply e.injective
        rw [Representation.symmetricAlgebra_comp_apply, Subgroup.coe_subtype,
          equivMvPolynomial_symmetricAlgebra_permWeightAction_dual]
        exact hp w.1 w.2
    rw [hcomap]
    exact Subalgebra.map_comap_eq_self_of_surjective e.surjective _))

@[simp, grind =] theorem coe_symmetricAlgebraInvariantsEquivWeylInvariants_apply
    (K : Type*) [Field K] (k m : ℕ)
    (p : Representation.symmetricAlgebraInvariants
      ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype)) :
    (symmetricAlgebraInvariantsEquivWeylInvariants K k m p : MvPolynomial (Fin (k + m)) K) =
      SymmetricAlgebra.equivMvPolynomial (stdDualBasis K (k + m)) p.1 := (rfl)

/-- Algebra isomorphism identifying `S_{k + m}`-invariants with `symmetricSubalgebra`. -/
noncomputable def symmetricAlgebraInvariantsPermEquivFull (K : Type*) [Field K] (n : ℕ) :
    Representation.symmetricAlgebraInvariants (permWeightAction K n).dual ≃ₐ[K]
      MvPolynomial.symmetricSubalgebra (Fin n) K :=
  let e := SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n)
  (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by
    have hcomap :
        Representation.symmetricAlgebraInvariants (permWeightAction K n).dual =
          (MvPolynomial.symmetricSubalgebra (Fin n) K).comap e.toAlgHom := by
      ext p
      rw [Representation.mem_symmetricAlgebraInvariants, Subalgebra.mem_comap,
        MvPolynomial.mem_symmetricSubalgebra]
      refine ⟨fun hp w ↦ ?_, fun hp w ↦ e.injective ?_⟩
      · have hw := congrArg e (hp w)
        change MvPolynomial.rename w (e p) = e p
        rw [← equivMvPolynomial_symmetricAlgebra_permWeightAction_dual]
        exact hw
      · rw [equivMvPolynomial_symmetricAlgebra_permWeightAction_dual]; exact hp w
    rw [hcomap]
    exact Subalgebra.map_comap_eq_self_of_surjective e.surjective _))

/-- Positive-degree Weyl ideal `I_+` in `weylInvariants K k m`, generated by `S_{k+m}`-invariants
with zero constant term. -/
noncomputable def typeAPositiveIdeal (K : Type*) [CommRing K] (k m : ℕ) :
    Ideal (weylInvariants K k m) :=
  Ideal.span {p | p.1 ∈ MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ∧
    MvPolynomial.constantCoeff p.1 = 0}

theorem typeAPositiveIdeal_def (K : Type*) [CommRing K] (k m : ℕ) :
    typeAPositiveIdeal K k m = Ideal.span {p |
      p.1 ∈ MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ∧
      MvPolynomial.constantCoeff p.1 = 0} := (rfl)

/-- Shifted Weyl ideal `I_ρ` in `weylInvariants K k m`, generated by `S_{k+m}`-invariants
vanishing at `ρ`. -/
noncomputable def typeAShiftedIdeal (K : Type*) [CommRing K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    Ideal (weylInvariants K k m) :=
  Ideal.span {p | p.1 ∈ MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ∧
    MvPolynomial.aeval ρ p.1 = 0}

theorem typeAShiftedIdeal_def (K : Type*) [CommRing K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    typeAShiftedIdeal K k m ρ = Ideal.span {p |
      p.1 ∈ MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ∧ MvPolynomial.aeval ρ p.1 = 0} :=
  (rfl)

theorem comap_typeAShiftedIdeal (K : Type*) [Field K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    (typeAShiftedIdeal K k m ρ).comap
        (symmetricAlgebraInvariantsEquivWeylInvariants K k m).toRingHom =
      shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
        (Module.Dual.eval K (Fin (k + m) → K) ρ) := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  change Ideal.comap e.toRingEquiv (typeAShiftedIdeal K k m ρ) = _
  rw [← Ideal.map_symm e.toRingEquiv, typeAShiftedIdeal_def, Ideal.map_span, shiftedWeylIdeal_def]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨hqSym, hq0⟩, rfl⟩
    have hqe : SymmetricAlgebra.equivMvPolynomial (stdDualBasis K (k + m))
        (e.toRingEquiv.symm q).1 = q.1 := by
      have h1 : e (e.toRingEquiv.symm q) = q := e.apply_symm_apply q
      exact (congrArg Subtype.val h1)
    have hpSym : (e.toRingEquiv.symm q).1 ∈
        (permWeightAction K (k + m)).dual.symmetricAlgebraInvariants := by
      rw [Representation.mem_symmetricAlgebraInvariants]; intro w
      apply (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K (k + m))).injective
      rw [equivMvPolynomial_symmetricAlgebra_permWeightAction_dual, hqe]
      exact ((MvPolynomial.mem_symmetricSubalgebra q.1).mp hqSym) w
    refine ⟨hpSym, ?_⟩
    rw [← aeval_equivMvPolynomial_stdDualBasis, hqe]; exact hq0
  · rintro ⟨hpSym, hp0⟩
    refine ⟨e p, ⟨?_, ?_⟩, e.symm_apply_apply p⟩
    · rw [MvPolynomial.mem_symmetricSubalgebra]; intro w
      have hpinv :=
        ((Representation.mem_symmetricAlgebraInvariants (permWeightAction K (k + m)).dual p.1).mp
          hpSym) w
      have hw := congrArg (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K (k + m))) hpinv
      rw [Representation.symmetricAlgebra_apply,
        SymmetricAlgebra.equivMvPolynomial_map (stdDualBasis K (k + m)) (stdDualBasis K (k + m))
          ((permWeightAction K (k + m)).dual w) w
          (permWeightAction_dual_stdDualBasis (K := K) (k + m) w)] at hw
      exact hw
    · rw [coe_symmetricAlgebraInvariantsEquivWeylInvariants_apply,
        aeval_equivMvPolynomial_stdDualBasis]; exact hp0

theorem comap_typeAPositiveIdeal (K : Type*) [Field K] (k m : ℕ) :
    (typeAPositiveIdeal K k m).comap
        (symmetricAlgebraInvariantsEquivWeylInvariants K k m).toRingHom =
      positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m) := by
  have h0 : Module.Dual.eval K (Fin (k + m) → K) 0 = 0 := by ext w; simp
  have heq : typeAPositiveIdeal K k m = typeAShiftedIdeal K k m 0 := by
    rw [typeAPositiveIdeal_def, typeAShiftedIdeal_def]
    congr 1; ext p; simp [MvPolynomial.aeval_zero]
  rw [heq, comap_typeAShiftedIdeal, h0, positiveWeylIdeal_eq_shiftedWeylIdeal_zero]

private theorem typeAShiftedIdeal_eq_map (K : Type*) [Field K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    typeAShiftedIdeal K k m ρ =
      Ideal.map (symmetricAlgebraInvariantsEquivWeylInvariants K k m).toRingHom
        (shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
          (Module.Dual.eval K (Fin (k + m) → K) ρ)) := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  rw [← comap_typeAShiftedIdeal]
  exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm

private theorem typeAPositiveIdeal_eq_map (K : Type*) [Field K] (k m : ℕ) :
    typeAPositiveIdeal K k m =
      Ideal.map (symmetricAlgebraInvariantsEquivWeylInvariants K k m).toRingHom
        (positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  rw [← comap_typeAPositiveIdeal]
  exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm

/-- Embedding of `Λ_k(K)` (symmetric polynomials in the first `k` variables `x_0, …, x_{k-1}`)
into `weylInvariants K k m`. -/
noncomputable def firstVarsAlgHom (K : Type*) [CommRing K] (k m : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin k) K →ₐ[K] weylInvariants K k m where
  toFun p := ⟨MvPolynomial.rename (Fin.castAdd m) p.1, by
    rw [mem_weylInvariants_iff]; intro w hw
    rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
    let w₁ : Equiv.Perm (Fin k) := (youngSubgroupMulEquiv k m).symm ⟨w, hw⟩ |>.1
    have hhw : (⟨w, hw⟩ : youngSubgroup k m) =
        youngSubgroupMulEquiv k m ((youngSubgroupMulEquiv k m).symm ⟨w, hw⟩) :=
      ((youngSubgroupMulEquiv k m).apply_symm_apply _).symm
    have hw_eq : w = finSumFinEquiv.permCongr
        (Equiv.Perm.sumCongr w₁ ((youngSubgroupMulEquiv k m).symm ⟨w, hw⟩).2) := by
      have h' := congrArg Subtype.val hhw
      simpa only [coe_youngSubgroupMulEquiv_apply] using h'
    have hcomp : w ∘ Fin.castAdd m = Fin.castAdd m ∘ w₁ := funext fun i ↦ by
      rw [Function.comp_apply, hw_eq]
      change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr w₁ _) (finSumFinEquiv (.inl i)) = _
      simp [Equiv.permCongr_apply]
    rw [hcomp, ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply,
      ((MvPolynomial.mem_symmetricSubalgebra p.1).mp p.2) w₁]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

@[simp, grind =] theorem coe_firstVarsAlgHom_apply (K : Type*) [CommRing K] (k m : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin k) K) :
    (firstVarsAlgHom K k m p : MvPolynomial (Fin (k + m)) K) =
      MvPolynomial.rename (Fin.castAdd m) p.1 := (rfl)

/-- Schur polynomial `s_μ(x_0, …, x_{k-1})` in the first `k` variables, viewed inside
`weylInvariants K k m`. -/
noncomputable def firstVarsSchur (K : Type*) [CommRing K] (k m : ℕ) (μ : YoungDiagram) :
    weylInvariants K k m :=
  firstVarsAlgHom K k m (MvPolynomial.schurSym K k μ)

@[simp, grind =] theorem coe_firstVarsSchur (K : Type*) [CommRing K] (k m : ℕ)
    (μ : YoungDiagram) :
    (firstVarsSchur K k m μ : MvPolynomial (Fin (k + m)) K) =
      MvPolynomial.rename (Fin.castAdd m) (TauCeti.diagramSchurPoly k K μ) := by
  rw [firstVarsSchur, coe_firstVarsAlgHom_apply, MvPolynomial.coe_schurSym]

/-- The `K`-linear subspace `\mathcal{P}_{k × m}` spanned by `{s_λ(x_0,…,x_{k-1}) | λ ∈ ℬ(k, m)}`
inside `weylInvariants K k m`. -/
noncomputable def boxSchurSubspace (K : Type*) [CommRing K] (k m : ℕ) :
    Submodule K (weylInvariants K k m) :=
  Submodule.span K (Set.range fun lam : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur K k m lam.1)

/-- Second-block evaluation `eval (Fin.natAdd k ∘ (·))`: splits variables `Fin (k + m)` into
`Fin k` and `Fin m`. -/
private noncomputable def lastVarsAlgHom (K : Type*) [CommRing K] (k m : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin m) K →ₐ[K] weylInvariants K k m where
  toFun q := ⟨MvPolynomial.rename (Fin.natAdd k) q.1, by
    rw [mem_weylInvariants_iff]; intro w hw
    rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
    let w₂ : Equiv.Perm (Fin m) := (youngSubgroupMulEquiv k m).symm ⟨w, hw⟩ |>.2
    have hhw : (⟨w, hw⟩ : youngSubgroup k m) =
        youngSubgroupMulEquiv k m ((youngSubgroupMulEquiv k m).symm ⟨w, hw⟩) :=
      ((youngSubgroupMulEquiv k m).apply_symm_apply _).symm
    have hw_eq : w = finSumFinEquiv.permCongr
        (Equiv.Perm.sumCongr ((youngSubgroupMulEquiv k m).symm ⟨w, hw⟩).1 w₂) := by
      have h' := congrArg Subtype.val hhw
      simpa only [coe_youngSubgroupMulEquiv_apply] using h'
    have hcomp : w ∘ Fin.natAdd k = Fin.natAdd k ∘ w₂ := funext fun j ↦ by
      rw [Function.comp_apply, hw_eq]
      change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr _ w₂) (finSumFinEquiv (.inr j)) = _
      simp [Equiv.permCongr_apply]
    rw [hcomp, ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply,
      ((MvPolynomial.mem_symmetricSubalgebra q.1).mp q.2) w₂]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

/-- Canonical `K`-algebra isomorphism `weylInvariants K k m ≃ₐ[K] Λ_k(K) ⊗[K] Λ_m(K)` over any
field `K` of characteristic zero. -/
private noncomputable def weylInvariantsEquivSymmTensor (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) :
    TensorProduct K (MvPolynomial.symmetricSubalgebra (Fin k) K)
        (MvPolynomial.symmetricSubalgebra (Fin m) K) ≃ₐ[K] weylInvariants K k m :=
  let φ : TensorProduct K (MvPolynomial.symmetricSubalgebra (Fin k) K)
        (MvPolynomial.symmetricSubalgebra (Fin m) K) →ₐ[K] weylInvariants K k m :=
    Algebra.TensorProduct.lift (firstVarsAlgHom K k m) (lastVarsAlgHom K k m)
      (fun _ _ ↦ Commute.all _ _)
  AlgEquiv.ofBijective φ <| by
    let eFin : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hval := congrArg Subtype.val hxy
      let R : MvPolynomial (Fin (k + m)) K →ₐ[K]
          MvPolynomial (Fin k) K ⊗[K] MvPolynomial (Fin m) K :=
        MvPolynomial.aeval fun i : Fin (k + m) ↦
          match eFin.symm i with
          | .inl r => MvPolynomial.X r ⊗ₜ 1
          | .inr s => 1 ⊗ₜ MvPolynomial.X s
      have hR_comp : ∀ a : MvPolynomial.symmetricSubalgebra (Fin k) K ⊗[K]
          MvPolynomial.symmetricSubalgebra (Fin m) K,
          R (φ a).1 = TensorProduct.map
            (MvPolynomial.symmetricSubalgebra (Fin k) K).val.toLinearMap
            (MvPolynomial.symmetricSubalgebra (Fin m) K).val.toLinearMap a := fun a ↦ by
        induction a using TensorProduct.inductionOn with
        | tmul p q =>
          simp only [φ, Algebra.TensorProduct.lift_tmul, Subalgebra.coe_mul, TensorProduct.map_tmul,
            AlgHom.toLinearMap_apply, Subalgebra.coe_val]
          change R (MvPolynomial.rename (Fin.castAdd m) p.1 *
            MvPolynomial.rename (Fin.natAdd k) q.1) = _
          rw [map_mul]
          have h1 : R.comp (MvPolynomial.rename (Fin.castAdd m)) =
              Algebra.TensorProduct.includeLeft := MvPolynomial.algHom_ext fun r ↦ by
            have he : eFin.symm (Fin.castAdd m r) = .inl r := by
              change finSumFinEquiv.symm (finSumFinEquiv (.inl r)) = .inl r
              rw [finSumFinEquiv.symm_apply_apply]
            simp [R, he]
          have h2 : R.comp (MvPolynomial.rename (Fin.natAdd k)) =
              Algebra.TensorProduct.includeRight := MvPolynomial.algHom_ext fun s ↦ by
            have he : eFin.symm (Fin.natAdd k s) = .inr s := by
              change finSumFinEquiv.symm (finSumFinEquiv (.inr s)) = .inr s
              rw [finSumFinEquiv.symm_apply_apply]
            simp [R, he]
          have h1' : R (MvPolynomial.rename (Fin.castAdd m) p.1) = p.1 ⊗ₜ[K] 1 :=
            AlgHom.congr_fun h1 p.1
          have h2' : R (MvPolynomial.rename (Fin.natAdd k) q.1) = 1 ⊗ₜ[K] q.1 :=
            AlgHom.congr_fun h2 q.1
          rw [h1', h2', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add a b ha hb => simp [map_add, ha, hb]
      have hmap_eq := (hR_comp x).symm.trans (congrArg R hval |>.trans (hR_comp y))
      let i := (MvPolynomial.symmetricSubalgebra (Fin k) K).val.toLinearMap
      let j := (MvPolynomial.symmetricSubalgebra (Fin m) K).val.toLinearMap
      obtain ⟨f, hf⟩ :=
        i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      obtain ⟨g, hg⟩ :=
        j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hcomp1 : f.comp i = LinearMap.id := LinearMap.ext fun a ↦ by
        simpa using LinearMap.congr_fun hf a
      have hcomp2 : g.comp j = LinearMap.id := LinearMap.ext fun b ↦ by
        simpa using LinearMap.congr_fun hg b
      have hfg := congrArg (TensorProduct.map f g) hmap_eq
      change (TensorProduct.map f g ∘ₗ TensorProduct.map i j) x =
        (TensorProduct.map f g ∘ₗ TensorProduct.map i j) y at hfg
      rwa [← TensorProduct.map_comp, hcomp1, hcomp2, TensorProduct.map_id, LinearMap.id_apply,
        LinearMap.id_apply] at hfg
    refine ⟨hφ_inj, fun p ↦ ?_⟩
    let p' : MvPolynomial (Fin k ⊕ Fin m) K := MvPolynomial.rename eFin.symm p.1
    let q : MvPolynomial (Fin k) (MvPolynomial (Fin m) K) :=
      MvPolynomial.sumAlgEquiv K (Fin k) (Fin m) p'
    have hq_outer : ∀ w : Equiv.Perm (Fin k), MvPolynomial.rename w q = q := fun w ↦ by
      let w' : Equiv.Perm (Fin (k + m)) :=
        (youngSubgroupMulEquiv k m (w, Equiv.refl (Fin m))).1
      have hw'_mem : w' ∈ youngSubgroup k m :=
        (youngSubgroupMulEquiv k m (w, Equiv.refl (Fin m))).2
      have hw'p := p.2 w' hw'_mem
      have hcomp :
          ((MvPolynomial.rename (R := MvPolynomial (Fin m) K) w).toRingHom).comp
              ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toRingHom.comp
                (MvPolynomial.rename eFin.symm).toRingHom) =
            ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toRingHom.comp
              (MvPolynomial.rename eFin.symm).toRingHom).comp
                (MvPolynomial.rename w').toRingHom := by
        refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
        obtain ⟨r | s, rfl⟩ := eFin.surjective i
        · have hew : w' (eFin (.inl r)) = eFin (.inl (w r)) := by
            dsimp only [w', eFin]
            rw [coe_youngSubgroupMulEquiv_apply]
            simp [Equiv.permCongr_apply]
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.rename_X]
          change MvPolynomial.rename w ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (eFin (.inl r))))) =
            (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (w' (eFin (.inl r)))))
          rw [hew, eFin.symm_apply_apply, eFin.symm_apply_apply,
            MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.rename_X]
        · have hew : w' (eFin (.inr s)) = eFin (.inr s) := by
            dsimp only [w', eFin]
            rw [coe_youngSubgroupMulEquiv_apply]
            simp [Equiv.permCongr_apply]
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.rename_X]
          change MvPolynomial.rename w ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (eFin (.inr s))))) =
            (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (w' (eFin (.inr s)))))
          rw [hew, eFin.symm_apply_apply, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.rename_C]
      have h := RingHom.congr_fun hcomp p.1
      simpa [q, p', hw'p] using h
    have hq_coeff : ∀ s : Fin k →₀ ℕ, q.coeff s ∈ MvPolynomial.symmetricSubalgebra (Fin m) K := by
      intro s; rw [MvPolynomial.mem_symmetricSubalgebra]; intro w
      let w' : Equiv.Perm (Fin (k + m)) :=
        (youngSubgroupMulEquiv k m (Equiv.refl (Fin k), w)).1
      have hw'_mem : w' ∈ youngSubgroup k m :=
        (youngSubgroupMulEquiv k m (Equiv.refl (Fin k), w)).2
      have hw'p := p.2 w' hw'_mem
      have hcomp :
          (MvPolynomial.mapAlgHom (MvPolynomial.rename w)).comp
              ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toAlgHom.comp
                (MvPolynomial.rename eFin.symm)) =
            ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toAlgHom.comp
              (MvPolynomial.rename eFin.symm)).comp
                (MvPolynomial.rename w') := MvPolynomial.algHom_ext fun i ↦ by
        obtain ⟨r | s', rfl⟩ := eFin.surjective i
        · have hew : w' (eFin (.inl r)) = eFin (.inl r) := by
            dsimp only [w', eFin]
            rw [coe_youngSubgroupMulEquiv_apply]
            simp [Equiv.permCongr_apply]
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.rename_X]
          change (MvPolynomial.mapAlgHom (MvPolynomial.rename w))
              ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
                (MvPolynomial.X (eFin.symm (eFin (.inl r))))) =
            (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (w' (eFin (.inl r)))))
          rw [hew, eFin.symm_apply_apply, MvPolynomial.sumAlgEquiv_X_inl,
            MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
        · have hew : w' (eFin (.inr s')) = eFin (.inr (w s')) := by
            dsimp only [w', eFin]
            rw [coe_youngSubgroupMulEquiv_apply]
            simp [Equiv.permCongr_apply]
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.rename_X]
          change (MvPolynomial.mapAlgHom (MvPolynomial.rename w))
              ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
                (MvPolynomial.X (eFin.symm (eFin (.inr s'))))) =
            (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m))
              (MvPolynomial.X (eFin.symm (w' (eFin (.inr s')))))
          rw [hew, eFin.symm_apply_apply, eFin.symm_apply_apply,
            MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.sumAlgEquiv_X_inr,
            MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
          change MvPolynomial.C (MvPolynomial.rename w (MvPolynomial.X s')) = _
          rw [MvPolynomial.rename_X]
      have h := AlgHom.congr_fun hcomp p.1
      change MvPolynomial.mapAlgHom (MvPolynomial.rename w) q =
        MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)
          (MvPolynomial.rename eFin.symm (MvPolynomial.rename w' p.1)) at h
      rw [hw'p] at h
      have hc := congrArg (fun f : MvPolynomial (Fin k) (MvPolynomial (Fin m) K) ↦ f.coeff s) h
      simpa [MvPolynomial.coeff_map] using hc
    let orb (s : Fin k →₀ ℕ) : MvPolynomial.symmetricSubalgebra (Fin k) K :=
      ⟨∑ w : Equiv.Perm (Fin k), MvPolynomial.rename w (MvPolynomial.monomial s 1), by
        rw [MvPolynomial.mem_symmetricSubalgebra]; intro u; rw [map_sum]
        refine Finset.sum_equiv (Equiv.mulLeft u) (fun _ ↦ by simp) fun w _ ↦ ?_
        change MvPolynomial.rename u (MvPolynomial.rename w (MvPolynomial.monomial s 1)) =
          MvPolynomial.rename (u * w) (MvPolynomial.monomial s 1)
        rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]; rfl⟩
    let N : K := (Fintype.card (Equiv.Perm (Fin k)) : K)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨N⁻¹ • ∑ s ∈ q.support, orb s ⊗ₜ[K] ⟨q.coeff s, hq_coeff s⟩, Subtype.ext ?_⟩
    apply MvPolynomial.rename_injective eFin.symm eFin.symm.injective
    apply (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).injective
    have hL_inl (a : MvPolynomial (Fin k) K) :
        MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)
            (MvPolynomial.rename eFin.symm (MvPolynomial.rename (Fin.castAdd m) a)) =
          MvPolynomial.mapAlgHom (Algebra.ofId K (MvPolynomial (Fin m) K)) a := by
      have hc : (MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toAlgHom.comp
            ((MvPolynomial.rename eFin.symm).comp (MvPolynomial.rename (Fin.castAdd m))) =
          MvPolynomial.mapAlgHom (Algebra.ofId K (MvPolynomial (Fin m) K)) :=
        MvPolynomial.algHom_ext fun r ↦ by
          have he : eFin.symm (Fin.castAdd m r) = .inl r := by
            change finSumFinEquiv.symm (finSumFinEquiv (.inl r)) = .inl r
            rw [finSumFinEquiv.symm_apply_apply]
          simp [he, MvPolynomial.sumAlgEquiv_X_inl]
      exact AlgHom.congr_fun hc a
    have hL_inr (b : MvPolynomial (Fin m) K) :
        MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)
            (MvPolynomial.rename eFin.symm (MvPolynomial.rename (Fin.natAdd k) b)) =
          MvPolynomial.C b := by
      have hc : ((MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)).toRingHom).comp
            (((MvPolynomial.rename eFin.symm).comp
              (MvPolynomial.rename (Fin.natAdd k))).toRingHom) =
          MvPolynomial.C :=
        MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun s ↦ by
          have he : eFin.symm (Fin.natAdd k s) = .inr s := by
            change finSumFinEquiv.symm (finSumFinEquiv (.inr s)) = .inr s
            rw [finSumFinEquiv.symm_apply_apply]
          simp [he, MvPolynomial.sumAlgEquiv_X_inr])
      exact RingHom.congr_fun hc b
    have hφ_tmul (a : MvPolynomial.symmetricSubalgebra (Fin k) K)
        (b : MvPolynomial.symmetricSubalgebra (Fin m) K) :
        (φ (a ⊗ₜ[K] b) : MvPolynomial (Fin (k + m)) K) =
          MvPolynomial.rename (Fin.castAdd m) a.1 * MvPolynomial.rename (Fin.natAdd k) b.1 := rfl
    rw [map_smul, map_sum, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, map_smul, map_smul,
      map_sum, map_sum]
    have hterm (s : Fin k →₀ ℕ) :
        MvPolynomial.sumAlgEquiv K (Fin k) (Fin m)
            (MvPolynomial.rename eFin.symm (φ (orb s ⊗ₜ[K] ⟨q.coeff s, hq_coeff s⟩)).1) =
          ∑ w : Equiv.Perm (Fin k),
            MvPolynomial.rename w (MvPolynomial.monomial s (q.coeff s)) := by
      rw [hφ_tmul, map_mul, map_mul, hL_inl, hL_inr]
      simp only [orb, map_sum, Finset.sum_mul, MvPolynomial.mapAlgHom_apply,
        MvPolynomial.map_rename, MvPolynomial.map_monomial, map_one]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum_q : ∀ w : Equiv.Perm (Fin k),
        ∑ s ∈ q.support, MvPolynomial.rename w (MvPolynomial.monomial s (q.coeff s)) =
          MvPolynomial.rename w q := fun w ↦ by rw [← map_sum, ← q.as_sum]
    simp_rw [hsum_q, hq_outer, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
    change N⁻¹ • (N • q) = _
    rw [smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- In the Type A Grassmannian setting (`W_g = S_{k+m}`, `W_k = S_k × S_m`), `finrank` of
`weylInvariants K k m ⧸ typeAPositiveIdeal K k m` equals `(k + m).choose k`. -/
theorem finrank_quotient_typeAPositiveIdeal (K : Type*) [Field K] [CharZero K] (k m : ℕ) :
    Module.finrank K (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) = (k + m).choose k := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let qEquiv :
      (Representation.symmetricAlgebraInvariants
          ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
        positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) ≃ₐ[K]
      (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) :=
    Ideal.quotientEquivAlg _ _ e (typeAPositiveIdeal_eq_map K k m)
  rw [← qEquiv.toLinearEquiv.finrank_eq,
    finrank_quotient_positiveWeylIdeal_dual (permWeightAction K (k + m)) (youngSubgroup k m)
      (shuffles k m) (pseudoreflectionSubgroup_permWeightAction K (k + m))
      (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m),
    card_shuffles]

private theorem esymm_castAdd_eq_antidiag (K : Type*) [CommRing K] (k m n : ℕ) :
    MvPolynomial.esymm (Fin (k + m)) K n =
      ∑ p ∈ Finset.antidiagonal n,
        MvPolynomial.rename (Fin.castAdd m) (MvPolynomial.esymm (Fin k) K p.1) *
          MvPolynomial.rename (Fin.natAdd k) (MvPolynomial.esymm (Fin m) K p.2) := by
  have hsum := congrArg (MvPolynomial.rename finSumFinEquiv)
    (TauCeti.esymm_sum_type (σ := Fin k) (τ := Fin m) K n)
  rw [MvPolynomial.rename_esymm, map_sum] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [map_mul, ← AlgHom.comp_apply, MvPolynomial.rename_comp_rename,
    ← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]; rfl

private theorem esymm_lastVars_zero_of_lt (K : Type*) [CommRing K] (m n : ℕ) (hn : m < n) :
    MvPolynomial.esymm (Fin m) K n = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp [hn]), Finset.sum_empty]

private theorem firstVars_hsymm_mem_typeAPositiveIdeal_of_lt (K : Type*) [CommRing K]
    (k m d : ℕ) (hd : m < d) :
    firstVarsAlgHom K k m (MvPolynomial.hsymmSym K k (d : ℤ)) ∈ typeAPositiveIdeal K k m := by
  let S : ℕ → weylInvariants K k m := fun r ↦
    ⟨MvPolynomial.esymm (Fin (k + m)) K r, symmetricSubalgebra_le_weylInvariants K k m
      ((MvPolynomial.mem_symmetricSubalgebra _).mpr
        (MvPolynomial.esymm_isSymmetric (Fin (k + m)) K r))⟩
  have hS_mem (r : ℕ) (hr : 0 < r) : S r ∈ typeAPositiveIdeal K k m :=
    Ideal.subset_span ⟨(MvPolynomial.mem_symmetricSubalgebra _).mpr
      (MvPolynomial.esymm_isSymmetric _ _ _), by
      change (MvPolynomial.esymm (Fin (k + m)) K r).coeff 0 = 0
      exact (MvPolynomial.isHomogeneous_esymm _).coeff_eq_zero (by simpa using hr.ne)⟩
  let ek (i : ℕ) : weylInvariants K k m :=
    firstVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin k) K i,
      (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _)⟩
  let f (i : ℕ) : weylInvariants K k m :=
    firstVarsAlgHom K k m (MvPolynomial.hsymmSym K k (i : ℤ))
  let g (j : ℕ) : weylInvariants K k m :=
    lastVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin m) K j,
      (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric (Fin m) K j)⟩
  have hS_split (n : ℕ) : S n = ∑ q ∈ Finset.antidiagonal n, ek q.1 * g q.2 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change MvPolynomial.esymm (Fin (k + m)) K n = _
    rw [esymm_castAdd_eq_antidiag]; rfl
  have hconv (r : ℕ) :
      ∑ p ∈ Finset.antidiagonal r, (-1 : K) ^ p.1 • f p.1 * S p.2 =
        ∑ p ∈ Finset.antidiagonal r, (-1 : K) ^ p.1 • (f p.1 *
          ∑ q ∈ Finset.antidiagonal p.2, ek q.1 * g q.2) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hS_split p.2, smul_mul_assoc]
  have hconv_id : ∀ r : ℕ,
      ∑ p ∈ Finset.antidiagonal r, (-1 : K) ^ p.1 • f p.1 * S p.2 = g r := by
    intro r
    have heq : ∑ p ∈ Finset.antidiagonal r,
        (-1 : K) ^ p.1 • (f p.1 * ∑ q ∈ Finset.antidiagonal p.2, ek q.1 * g q.2) =
        ∑ q ∈ Finset.range (r + 1), g q *
          (((-1 : K) ^ (r - q)) •
            ∑ a ∈ Finset.antidiagonal (r - q),
              (-1 : K) ^ a.2 • (f a.1 * ek a.2)) := by
      have hin : ∀ x ∈ (Finset.antidiagonal r).sigma (fun p ↦ Finset.antidiagonal p.2),
          (-1 : K) ^ x.1.1 • (f x.1.1 * (ek x.2.1 * g x.2.2)) =
          g x.2.2 * ((-1 : K) ^ (r - x.2.2) • ((-1 : K) ^ x.2.1 • (f x.1.1 * ek x.2.1))) := by
        rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmem
        have hpow : (-1 : K) ^ i = (-1 : K) ^ (r - b) * (-1 : K) ^ a := by
          have : i + a = r - b := by omega
          rw [← this, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
        dsimp only
        rw [hpow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
      have hs1 : ∑ x ∈ (Finset.antidiagonal r).sigma (fun p ↦ Finset.antidiagonal p.2),
          (-1 : K) ^ x.1.1 • (f x.1.1 * (ek x.2.1 * g x.2.2)) =
          ∑ p ∈ Finset.antidiagonal r, (-1 : K) ^ p.1 • (f p.1 *
            ∑ q ∈ Finset.antidiagonal p.2, ek q.1 * g q.2) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Finset.mul_sum, Finset.smul_sum]
      have hs2 : ∑ y ∈ (Finset.range (r + 1)).sigma (fun q ↦ Finset.antidiagonal (r - q)),
          g y.1 * ((-1 : K) ^ (r - y.1) • ((-1 : K) ^ y.2.2 • (f y.2.1 * ek y.2.2))) =
          ∑ q ∈ Finset.range (r + 1), g q *
            (((-1 : K) ^ (r - q)) •
              ∑ a ∈ Finset.antidiagonal (r - q),
                (-1 : K) ^ a.2 • (f a.1 * ek a.2)) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Finset.smul_sum, Finset.mul_sum]
      rw [← hs1, ← hs2]
      refine Finset.sum_bij
        (fun x _ ↦ (⟨x.2.2, (x.1.1, x.2.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
          exact ⟨Finset.mem_range.mpr (by omega), by omega⟩)
        (fun ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq ↦ by
          have h12 : b₁ = b₂ ∧ i₁ = i₂ ∧ a₁ = a₂ := by
            have := Sigma.ext_iff.mp heq
            rcases this with ⟨hb, hheq⟩
            subst hb
            exact ⟨rfl, Prod.ext_iff.mp (eq_of_heq hheq)⟩
          rcases h12 with ⟨rfl, rfl, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h₁ h₂
          have hj : j₁ = j₂ := by omega
          subst hj; rfl)
        (fun x hx ↦ by
          rcases x with ⟨b, ⟨i, a⟩⟩
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
          refine ⟨⟨(i, a + b), (a, b)⟩, ?_, rfl⟩
          rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
          dsimp only
          exact ⟨by omega, rfl⟩)
        (fun x hx ↦ hin x hx)
    rw [hconv, heq]
    have hzero_inner (s : ℕ) :
        ∑ a ∈ Finset.antidiagonal s, (-1 : K) ^ a.2 • (f a.1 * ek a.2) =
          if s = 0 then 1 else 0 := by
      have hid := TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin k) K s
      have hid_mem : ∑ a ∈ Finset.antidiagonal s,
          MvPolynomial.hsymm (Fin k) K a.1 *
            ((-1 : MvPolynomial (Fin k) K) ^ a.2 * MvPolynomial.esymm (Fin k) K a.2) ∈
          MvPolynomial.symmetricSubalgebra (Fin k) K := by
        rw [hid]; split_ifs <;> simp
      have hid' : firstVarsAlgHom K k m ⟨∑ a ∈ Finset.antidiagonal s,
          MvPolynomial.hsymm (Fin k) K a.1 *
            ((-1 : MvPolynomial (Fin k) K) ^ a.2 * MvPolynomial.esymm (Fin k) K a.2),
          hid_mem⟩ = if s = 0 then 1 else 0 := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.castAdd m) (∑ a ∈ Finset.antidiagonal s,
            MvPolynomial.hsymm (Fin k) K a.1 *
              ((-1 : MvPolynomial (Fin k) K) ^ a.2 * MvPolynomial.esymm (Fin k) K a.2)) = _
        rw [hid]
        split_ifs
        · simp
        · simp
      rw [← hid']; apply Subtype.ext
      simp only [map_sum, map_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        Subalgebra.coe_mul, coe_firstVarsAlgHom_apply, f, ek]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [MvPolynomial.coe_hsymmSym, TauCeti.hsymmInt_natCast, Algebra.smul_def,
        MvPolynomial.algebraMap_eq]
      simp only [map_pow, map_neg, map_one]
      have hnegpow : (-1 : MvPolynomial (Fin (k + m)) K) ^ a.2 =
          MvPolynomial.rename (Fin.castAdd m) ((-1 : MvPolynomial (Fin k) K) ^ a.2) := by
        rw [map_pow, map_neg, map_one]
      rw [hnegpow]; ring
    simp_rw [hzero_inner]
    rw [Finset.sum_eq_single r]
    · simp
    · intro q hq hne; have : r - q ≠ 0 := by have := Finset.mem_range.mp hq; omega
      simp [this]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  have hstep : f d =
      (-1 : K) ^ d • (g d -
        ∑ p ∈ (Finset.antidiagonal d).erase (d, 0), (-1 : K) ^ p.1 • f p.1 * S p.2) := by
    have hsplit := Finset.add_sum_erase (Finset.antidiagonal d)
      (fun p : ℕ × ℕ ↦ (-1 : K) ^ p.1 • f p.1 * S p.2)
      (Finset.mem_antidiagonal.mpr (show (d, 0).1 + (d, 0).2 = d from add_zero d))
    have h0 : (-1 : K) ^ d • f d * S 0 = (-1 : K) ^ d • f d := by
      have hS0 : S 0 = 1 := Subtype.ext (by
        change MvPolynomial.esymm (Fin (k + m)) K 0 = 1
        exact MvPolynomial.esymm_zero _ _)
      rw [hS0, mul_one]
    have hbal : (-1 : K) ^ d • f d = g d -
        ∑ p ∈ (Finset.antidiagonal d).erase (d, 0), (-1 : K) ^ p.1 • f p.1 * S p.2 := by
      rw [← hconv_id d, ← hsplit, h0, add_sub_cancel_right]
    have hmul : (-1 : K) ^ d * (-1 : K) ^ d = (1 : K) := by
      rw [← mul_pow]; norm_num
    have hinv := congrArg ((-1 : K) ^ d • ·) hbal
    rw [smul_smul, hmul, one_smul] at hinv
    exact hinv
  have hg_zero : g d = 0 := Subtype.ext (by
    change MvPolynomial.rename (Fin.natAdd k) (MvPolynomial.esymm (Fin m) K d) = 0
    rw [esymm_lastVars_zero_of_lt K m d hd, map_zero])
  change f d ∈ typeAPositiveIdeal K k m
  rw [hstep, hg_zero, zero_sub, smul_neg]
  refine Submodule.neg_mem _ (Ideal.mul_mem_left _
    (algebraMap K (weylInvariants K k m) ((-1 : K) ^ d)) (Ideal.sum_mem _ fun p hp ↦ ?_)) |>
    fun h ↦ by rwa [← Algebra.smul_def] at h
  have hp_pos : 0 < p.2 := by
    have h1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    have h2 := (Finset.mem_erase.mp hp).1
    by_contra! hle
    have hp2 : p.2 = 0 := Nat.le_zero.mp hle
    exact h2 (Prod.ext (by omega) hp2)
  exact Ideal.mul_mem_left _ _ (hS_mem p.2 hp_pos)

/-- Explicit `K`-basis `{firstVarsSchur K k m λ | λ ∈ ℬ(k, m)}` of `boxSchurSubspace K k m`. -/
noncomputable def boxSchurBasis (K : Type*) [CommRing K] (k m : ℕ) :
    Module.Basis (YoungDiagram.BoxDiagram k m) K (boxSchurSubspace K k m) :=
  let li_raw : LinearIndependent K
      (fun lam : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur K k m lam.1) := by
    have h0 : (fun lam : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur K k m lam.1) =
        (firstVarsAlgHom K k m).toLinearMap ∘
          (fun lam : YoungDiagram.BoxDiagram k m ↦ MvPolynomial.schurSym K k lam.1) := rfl
    have hli_schur : LinearIndependent K
        (fun lam : YoungDiagram.BoxDiagram k m ↦ MvPolynomial.schurSym K k lam.1) := by
      have hcomp := (MvPolynomial.schurSymBasis K k).linearIndependent.comp
        (fun lam : YoungDiagram.BoxDiagram k m ↦ (⟨lam.1, lam.colLen_zero_le⟩ :
          { μ : YoungDiagram // μ.colLen 0 ≤ k }))
        (fun a b h ↦ Subtype.ext
          (congrArg (fun u : { μ : YoungDiagram // μ.colLen 0 ≤ k } ↦ u.1) h))
      rw [linearIndependent_iff'] at hcomp ⊢
      intro s c hc i hi
      refine hcomp s c ?_ i hi
      simpa [MvPolynomial.schurSymBasis_apply] using hc
    rw [h0]
    exact hli_schur.map' (firstVarsAlgHom K k m).toLinearMap
      (LinearMap.ker_eq_bot.mpr fun a b hab ↦ by
        apply Subtype.ext
        exact (MvPolynomial.rename_injective _ (Fin.castAdd_injective k m))
          (congrArg Subtype.val hab))
  Module.Basis.span li_raw

@[simp, grind =] theorem coe_boxSchurBasis_apply (K : Type*) [CommRing K] (k m : ℕ)
    (lam : YoungDiagram.BoxDiagram k m) :
    (boxSchurBasis K k m lam : weylInvariants K k m) = firstVarsSchur K k m lam.1 := by
  dsimp only [boxSchurBasis]
  exact Module.Basis.coe_span_apply _ lam

private noncomputable def quotBundleLift (K : Type*) [Field K] (k m : ℕ) :
    TensorProduct K (MvPolynomial.symmetricSubalgebra (Fin k) K)
        (MvPolynomial.symmetricSubalgebra (Fin m) K) →ₐ[K]
      MvPolynomial.SchubertRing K k m :=
  Algebra.TensorProduct.lift
    (Ideal.Quotient.mkₐ K (MvPolynomial.schubertIdeal K k m))
    ((MvPolynomial.aeval fun j : Fin m ↦
        (-1 : MvPolynomial.SchubertRing K k m) ^ ((j : ℕ) + 1) *
          MvPolynomial.specialSchubertClass K k m (((j : ℕ) + 1 : ℕ) : ℤ)).comp
      (MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm.toAlgHom)
    (fun _ _ ↦ Commute.all _ _)

private theorem quotBundleLift_tmul (K : Type*) [Field K] (k m : ℕ)
    (a : MvPolynomial.symmetricSubalgebra (Fin k) K)
    (b : MvPolynomial.symmetricSubalgebra (Fin m) K) :
    quotBundleLift K k m (a ⊗ₜ[K] b) =
      Ideal.Quotient.mkₐ K (MvPolynomial.schubertIdeal K k m) a *
        ((MvPolynomial.aeval fun j : Fin m ↦
            (-1 : MvPolynomial.SchubertRing K k m) ^ ((j : ℕ) + 1) *
              MvPolynomial.specialSchubertClass K k m (((j : ℕ) + 1 : ℕ) : ℤ)).comp
          (MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm.toAlgHom) b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

private noncomputable def quotBundleHom (K : Type*) [Field K] [CharZero K] (k m : ℕ) :
    weylInvariants K k m →ₐ[K] MvPolynomial.SchubertRing K k m :=
  (quotBundleLift K k m).comp (weylInvariantsEquivSymmTensor K k m).symm.toAlgHom

private theorem quotBundleHom_firstVarsAlgHom (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin k) K) :
    quotBundleHom K k m (firstVarsAlgHom K k m p) =
      Ideal.Quotient.mk (MvPolynomial.schubertIdeal K k m) p := by
  let e := weylInvariantsEquivSymmTensor K k m
  have hp_eq : e.symm (firstVarsAlgHom K k m p) = p ⊗ₜ[K] 1 :=
    e.symm_apply_eq.mpr <| by
      change firstVarsAlgHom K k m p = firstVarsAlgHom K k m p * lastVarsAlgHom K k m 1
      rw [map_one, mul_one]
  change quotBundleLift K k m (e.symm (firstVarsAlgHom K k m p)) = _
  rw [hp_eq, quotBundleLift_tmul, map_one, mul_one]; rfl

private theorem quotBundleHom_typeAPositiveIdeal_eq_zero (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) :
    typeAPositiveIdeal K k m ≤ RingHom.ker (quotBundleHom K k m).toRingHom := by
  classical
  let π : MvPolynomial.symmetricSubalgebra (Fin k) K →ₐ[K] MvPolynomial.SchubertRing K k m :=
    Ideal.Quotient.mkₐ K (MvPolynomial.schubertIdeal K k m)
  let χm : MvPolynomial.symmetricSubalgebra (Fin m) K →ₐ[K] MvPolynomial.SchubertRing K k m :=
    (MvPolynomial.aeval fun j : Fin m ↦
        (-1 : MvPolynomial.SchubertRing K k m) ^ ((j : ℕ) + 1) *
          MvPolynomial.specialSchubertClass K k m (((j : ℕ) + 1 : ℕ) : ℤ)).comp
      (MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm.toAlgHom
  have hχm_esymm (b : ℕ) :
      χm ⟨MvPolynomial.esymm (Fin m) K b,
          (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _)⟩ =
        if b ≤ m then (-1 : MvPolynomial.SchubertRing K k m) ^ b *
          MvPolynomial.specialSchubertClass K k m (b : ℤ) else 0 := by
    rcases le_or_gt b m with hb | hb
    · rw [ite_eq_left hb]
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · have h1 : (⟨MvPolynomial.esymm (Fin m) K 0,
            (MvPolynomial.mem_symmetricSubalgebra _).mpr
              (MvPolynomial.esymm_isSymmetric _ _ _)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) K) = 1 :=
          Subtype.ext (MvPolynomial.esymm_zero (Fin m) K)
        rw [h1, map_one, pow_zero, one_mul, Nat.cast_zero, MvPolynomial.specialSchubertClass_zero]
      · let j : Fin m := ⟨b - 1, by omega⟩
        have hX : (MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)) (MvPolynomial.X j) =
            ⟨MvPolynomial.esymm (Fin m) K b, (MvPolynomial.mem_symmetricSubalgebra _).mpr
              (MvPolynomial.esymm_isSymmetric _ _ _)⟩ := Subtype.ext <| by
          rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply,
            MvPolynomial.aeval_X]
          simp [j, show b - 1 + 1 = b by omega]
        rw [← hX]
        change (MvPolynomial.aeval fun j : Fin m ↦
            (-1 : MvPolynomial.SchubertRing K k m) ^ ((j : ℕ) + 1) *
              MvPolynomial.specialSchubertClass K k m (((j : ℕ) + 1 : ℕ) : ℤ))
            ((MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
              ((MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)) (MvPolynomial.X j))) = _
        rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
        simp [j, show b - 1 + 1 = b by omega]
    · rw [ite_eq_right (not_le.mpr hb)]
      have h0 : (⟨MvPolynomial.esymm (Fin m) K b,
          (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _)⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) K) = 0 :=
        Subtype.ext (esymm_lastVars_zero_of_lt K m b hb)
      rw [h0, map_zero]
  have hesymm_kill (r : ℕ) (hr : 0 < r) :
      quotBundleHom K k m ⟨MvPolynomial.esymm (Fin (k + m)) K r,
        symmetricSubalgebra_le_weylInvariants K k m
          ((MvPolynomial.mem_symmetricSubalgebra _).mpr
            (MvPolynomial.esymm_isSymmetric _ _ _))⟩ = 0 := by
    have heq : (⟨MvPolynomial.esymm (Fin (k + m)) K r,
        symmetricSubalgebra_le_weylInvariants K k m
          ((MvPolynomial.mem_symmetricSubalgebra _).mpr
            (MvPolynomial.esymm_isSymmetric _ _ _))⟩ :
        weylInvariants K k m) =
        ∑ p ∈ Finset.antidiagonal r,
          firstVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin k) K p.1,
            (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _)⟩ *
          lastVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin m) K p.2,
            (MvPolynomial.mem_symmetricSubalgebra _).mpr
              (MvPolynomial.esymm_isSymmetric _ _ _)⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
      exact esymm_castAdd_eq_antidiag K k m r
    rw [heq, map_sum]
    have hprod_term (p : ℕ × ℕ) :
        quotBundleHom K k m
            (firstVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin k) K p.1,
                (MvPolynomial.mem_symmetricSubalgebra _).mpr
                  (MvPolynomial.esymm_isSymmetric _ _ _)⟩ *
              lastVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin m) K p.2,
                (MvPolynomial.mem_symmetricSubalgebra _).mpr
                  (MvPolynomial.esymm_isSymmetric _ _ _)⟩) =
          π ⟨MvPolynomial.esymm (Fin k) K p.1,
              (MvPolynomial.mem_symmetricSubalgebra _).mpr
                (MvPolynomial.esymm_isSymmetric _ _ _)⟩ *
            (-1 : MvPolynomial.SchubertRing K k m) ^ p.2 *
            MvPolynomial.specialSchubertClass K k m (p.2 : ℤ) := by
      rw [map_mul, quotBundleHom_firstVarsAlgHom]
      have hlast : quotBundleHom K k m (lastVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin m) K p.2,
          (MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _)⟩) =
          χm ⟨MvPolynomial.esymm (Fin m) K p.2,
            (MvPolynomial.mem_symmetricSubalgebra _).mpr
              (MvPolynomial.esymm_isSymmetric _ _ _)⟩ := by
        let e := weylInvariantsEquivSymmTensor K k m
        have hten : e.symm (lastVarsAlgHom K k m ⟨MvPolynomial.esymm (Fin m) K p.2,
              (MvPolynomial.mem_symmetricSubalgebra _).mpr
                (MvPolynomial.esymm_isSymmetric _ _ _)⟩) =
            (1 : MvPolynomial.symmetricSubalgebra (Fin k) K) ⊗ₜ[K]
              ⟨MvPolynomial.esymm (Fin m) K p.2,
                (MvPolynomial.mem_symmetricSubalgebra _).mpr
                  (MvPolynomial.esymm_isSymmetric _ _ _)⟩ :=
          e.symm_apply_eq.mpr <| by
            change lastVarsAlgHom K k m _ = firstVarsAlgHom K k m 1 * lastVarsAlgHom K k m _
            rw [map_one, one_mul]
        change quotBundleLift K k m (e.symm _) = _
        rw [hten, quotBundleLift_tmul, map_one, one_mul]
      rw [hlast, hχm_esymm]; split_ifs with hp2
      · change π _ * _ = _; ring
      · rw [mul_zero, MvPolynomial.specialSchubertClass_of_gt (by omega : (m : ℤ) < (p.2 : ℤ)),
          mul_zero]
    simp_rw [hprod_term]
    have hneg_sym (d : ℕ) : ((-1 : MvPolynomial (Fin k) K) ^ d).IsSymmetric := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        exact ih.mul (MvPolynomial.IsSymmetric.neg MvPolynomial.IsSymmetric.one)
    have hsum_sym : ∑ p ∈ Finset.antidiagonal r,
        MvPolynomial.hsymm (Fin k) K p.2 *
          ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1) ∈
          MvPolynomial.symmetricSubalgebra (Fin k) K :=
      (MvPolynomial.symmetricSubalgebra (Fin k) K).sum_mem fun p _ ↦
        (MvPolynomial.mem_symmetricSubalgebra _).mpr <|
          (MvPolynomial.hsymm_isSymmetric _ _ _).mul
            ((hneg_sym p.1).mul (MvPolynomial.esymm_isSymmetric _ _ _))
    have hsign : (-1 : MvPolynomial.SchubertRing K k m) ^ r *
        (∑ p ∈ Finset.antidiagonal r,
          π ⟨MvPolynomial.esymm (Fin k) K p.1,
              (MvPolynomial.mem_symmetricSubalgebra _).mpr
                (MvPolynomial.esymm_isSymmetric _ _ _)⟩ *
            (-1 : MvPolynomial.SchubertRing K k m) ^ p.2 *
            MvPolynomial.specialSchubertClass K k m (p.2 : ℤ)) =
        π ⟨∑ p ∈ Finset.antidiagonal r,
            MvPolynomial.hsymm (Fin k) K p.2 *
              ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1),
            hsum_sym⟩ := by
      rw [Finset.mul_sum]
      have hsum_eq :
          (⟨∑ p ∈ Finset.antidiagonal r,
              MvPolynomial.hsymm (Fin k) K p.2 *
                ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1),
              hsum_sym⟩ : MvPolynomial.symmetricSubalgebra (Fin k) K) =
            ∑ p ∈ Finset.antidiagonal r,
              MvPolynomial.hsymmSym K k (p.2 : ℤ) *
                (⟨(-1 : MvPolynomial (Fin k) K) ^ p.1,
                    (MvPolynomial.mem_symmetricSubalgebra _).mpr (hneg_sym p.1)⟩ *
                  ⟨MvPolynomial.esymm (Fin k) K p.1,
                    (MvPolynomial.mem_symmetricSubalgebra _).mpr
                      (MvPolynomial.esymm_isSymmetric _ _ _)⟩) := by
        apply Subtype.ext; dsimp only; rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change MvPolynomial.hsymm (Fin k) K p.2 *
            ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1) =
          (MvPolynomial.hsymmSym K k (p.2 : ℤ)).1 *
            ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1)
        rw [MvPolynomial.coe_hsymmSym, TauCeti.hsymmInt_natCast]
      rw [hsum_eq, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpr := Finset.mem_antidiagonal.mp hp
      have hpow : (-1 : MvPolynomial.SchubertRing K k m) ^ r *
          (-1 : MvPolynomial.SchubertRing K k m) ^ p.2 =
          (-1 : MvPolynomial.SchubertRing K k m) ^ p.1 := by
        rw [← pow_add, show r + p.2 = p.1 + 2 * p.2 by omega, pow_add, pow_mul]; norm_num
      have hs : MvPolynomial.specialSchubertClass K k m (p.2 : ℤ) =
          π (MvPolynomial.hsymmSym K k (p.2 : ℤ)) :=
        MvPolynomial.specialSchubertClass_def K k m (p.2 : ℤ)
      rw [hs]
      have hneg_elem : π ⟨(-1 : MvPolynomial (Fin k) K) ^ p.1,
          (MvPolynomial.mem_symmetricSubalgebra _).mpr (hneg_sym p.1)⟩ =
          (-1 : MvPolynomial.SchubertRing K k m) ^ p.1 := by
        have : (⟨(-1 : MvPolynomial (Fin k) K) ^ p.1,
            (MvPolynomial.mem_symmetricSubalgebra _).mpr (hneg_sym p.1)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin k) K) = (-1) ^ p.1 := by
          apply Subtype.ext; simp
        rw [this, map_pow, map_neg, map_one]
      calc
        (-1 : MvPolynomial.SchubertRing K k m) ^ r *
            (π ⟨MvPolynomial.esymm (Fin k) K p.1, _⟩ * (-1) ^ p.2 *
              π (MvPolynomial.hsymmSym K k ↑p.2)) =
            ((-1) ^ r * (-1) ^ p.2) *
              (π (MvPolynomial.hsymmSym K k ↑p.2) * π ⟨MvPolynomial.esymm (Fin k) K p.1, _⟩) := by
          ring
        _ = π (MvPolynomial.hsymmSym K k ↑p.2 *
              (⟨(-1 : MvPolynomial (Fin k) K) ^ p.1, _⟩ *
                ⟨MvPolynomial.esymm (Fin k) K p.1, _⟩)) := by
          rw [hpow, map_mul, map_mul, hneg_elem]
          ring
    have hvan : ∑ p ∈ Finset.antidiagonal r,
        MvPolynomial.hsymm (Fin k) K p.2 *
          ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1) = 0 := by
      have hswap : (∑ p ∈ Finset.antidiagonal r,
          MvPolynomial.hsymm (Fin k) K p.2 *
            ((-1 : MvPolynomial (Fin k) K) ^ p.1 * MvPolynomial.esymm (Fin k) K p.1)) =
          ∑ p ∈ Finset.antidiagonal r,
            MvPolynomial.hsymm (Fin k) K p.1 *
              ((-1 : MvPolynomial (Fin k) K) ^ p.2 * MvPolynomial.esymm (Fin k) K p.2) :=
        Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ by
            simp only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢; omega)
          (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
          (fun p hp ↦ ⟨p.swap, by
            simp only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢; omega,
            Prod.swap_swap p⟩)
          (fun _ _ ↦ rfl)
      rw [hswap, TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin k) K r,
        ite_eq_right hr.ne']
    have hzero_prod : (-1 : MvPolynomial.SchubertRing K k m) ^ r *
        (∑ p ∈ Finset.antidiagonal r,
          π ⟨MvPolynomial.esymm (Fin k) K p.1,
              (MvPolynomial.mem_symmetricSubalgebra _).mpr
                (MvPolynomial.esymm_isSymmetric _ _ _)⟩ *
            (-1 : MvPolynomial.SchubertRing K k m) ^ p.2 *
            MvPolynomial.specialSchubertClass K k m (p.2 : ℤ)) = 0 := by
      rw [hsign]; convert map_zero π using 2; exact Subtype.ext hvan
    have hmul := congrArg ((-1 : MvPolynomial.SchubertRing K k m) ^ r * ·) hzero_prod
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hmul
    norm_num at hmul
    exact hmul
  rw [typeAPositiveIdeal_def, Ideal.span_le]
  rintro q ⟨hqSym, hq0⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let qSym : MvPolynomial.symmetricSubalgebra (Fin (k + m)) K := ⟨q.1, hqSym⟩
  let Q : MvPolynomial (Fin (k + m)) K :=
    (MvPolynomial.esymmAlgEquiv (Fin (k + m)) K (Fintype.card_fin (k + m))).symm qSym
  have hq_eq : qSym = MvPolynomial.esymmAlgEquiv (Fin (k + m)) K (Fintype.card_fin (k + m)) Q :=
    ((MvPolynomial.esymmAlgEquiv (Fin (k + m)) K (Fintype.card_fin (k + m))).apply_symm_apply
      qSym).symm
  have hQ0 : MvPolynomial.constantCoeff Q = 0 := by
    have hc := congrArg (fun u : MvPolynomial.symmetricSubalgebra (Fin (k + m)) K ↦
      MvPolynomial.constantCoeff u.1) hq_eq
    change MvPolynomial.constantCoeff qSym.1 =
      MvPolynomial.constantCoeff (MvPolynomial.esymmAlgHom (Fin (k + m)) K (k + m) Q).1 at hc
    have hconst : MvPolynomial.constantCoeff
        (MvPolynomial.esymmAlgHom (Fin (k + m)) K (k + m) Q).1 = MvPolynomial.constantCoeff Q := by
      rw [MvPolynomial.esymmAlgHom_apply]
      have hae : (MvPolynomial.aeval (0 : Fin (k + m) → K))
          ((MvPolynomial.aeval fun i : Fin (k + m) ↦
            MvPolynomial.esymm (Fin (k + m)) K (i + 1)) Q) =
          MvPolynomial.constantCoeff
            ((MvPolynomial.aeval fun i : Fin (k + m) ↦
              MvPolynomial.esymm (Fin (k + m)) K (i + 1)) Q) := by
        rw [MvPolynomial.aeval_zero]; rfl
      rw [← hae, MvPolynomial.comp_aeval_apply]
      have h0 : (fun i : Fin (k + m) ↦ MvPolynomial.aeval (0 : Fin (k + m) → K)
          (MvPolynomial.esymm (Fin (k + m)) K (i + 1))) = 0 := funext fun i ↦ by
        rw [MvPolynomial.aeval_zero]
        change (algebraMap K K) ((MvPolynomial.esymm (Fin (k + m)) K (i + 1)).coeff 0) = 0
        rw [(MvPolynomial.isHomogeneous_esymm _).coeff_eq_zero (by simp), map_zero]
      change MvPolynomial.aeval (fun i : Fin (k + m) ↦ MvPolynomial.aeval (0 : Fin (k + m) → K)
        (MvPolynomial.esymm (Fin (k + m)) K (i + 1))) Q = _
      rw [h0, MvPolynomial.aeval_zero]; rfl
    rw [← hconst, ← hc]; exact hq0
  let eVals : Fin (k + m) → weylInvariants K k m := fun i ↦
    ⟨MvPolynomial.esymm (Fin (k + m)) K (i + 1), symmetricSubalgebra_le_weylInvariants K k m
      ((MvPolynomial.mem_symmetricSubalgebra _).mpr (MvPolynomial.esymm_isSymmetric _ _ _))⟩
  have hq_aeval : q = MvPolynomial.aeval eVals Q := Subtype.ext <| by
    have hc := congrArg Subtype.val hq_eq
    change q.1 = (MvPolynomial.esymmAlgHom (Fin (k + m)) K (k + m) Q).1 at hc
    rw [hc, MvPolynomial.esymmAlgHom_apply]
    have hcomp : (weylInvariants K k m).val.comp (MvPolynomial.aeval eVals) =
        MvPolynomial.aeval (fun i : Fin (k + m) ↦ MvPolynomial.esymm (Fin (k + m)) K (i + 1)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [eVals]
    exact (AlgHom.congr_fun hcomp Q).symm
  rw [hq_aeval]
  have hcomp : (quotBundleHom K k m).comp (MvPolynomial.aeval eVals) =
      MvPolynomial.aeval (fun i : Fin (k + m) ↦ quotBundleHom K k m (eVals i)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  change ((quotBundleHom K k m).comp (MvPolynomial.aeval eVals)) Q = 0
  rw [hcomp]
  rw [Q.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : d ≠ 0 := fun h0 ↦ by subst h0; exact (MvPolynomial.mem_support_iff.mp hd) hQ0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd, Finsupp.prod,
    ← Finset.mul_prod_erase _ _ hi, map_pow, hr, pow_succ', MvPolynomial.aeval_X]
  have he : quotBundleHom K k m (eVals i) = 0 := hesymm_kill (i + 1) (Nat.succ_pos _)
  rw [he, zero_mul, zero_mul, mul_zero]

private theorem typeAPositiveIdeal_lift_bijective (K : Type*) [Field K] [CharZero K] (k m : ℕ) :
    Function.Bijective
      (Ideal.Quotient.liftₐ (MvPolynomial.schubertIdeal K k m)
        ((Ideal.Quotient.mkₐ K (typeAPositiveIdeal K k m)).comp (firstVarsAlgHom K k m)) <| by
        intro p hp
        change p ∈ RingHom.ker ((Ideal.Quotient.mkₐ K (typeAPositiveIdeal K k m)).comp
          (firstVarsAlgHom K k m)).toRingHom
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
          Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [MvPolynomial.schubertIdeal_def] at hp
        refine Submodule.span_induction (fun _ ⟨d, hd, hxeq⟩ ↦ ?_) (Ideal.zero_mem _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
          (fun a _ _ hb ↦ by
            change firstVarsAlgHom K k m (a * _) ∈ typeAPositiveIdeal K k m
            rw [map_mul]; exact Ideal.mul_mem_left _ (firstVarsAlgHom K k m a) hb)
          hp
        subst hxeq
        exact firstVars_hsymm_mem_typeAPositiveIdeal_of_lt K k m d hd) := by
  let ψ := Ideal.Quotient.liftₐ (MvPolynomial.schubertIdeal K k m)
    ((Ideal.Quotient.mkₐ K (typeAPositiveIdeal K k m)).comp (firstVarsAlgHom K k m)) (by
      intro p hp
      change p ∈ RingHom.ker ((Ideal.Quotient.mkₐ K (typeAPositiveIdeal K k m)).comp
        (firstVarsAlgHom K k m)).toRingHom
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
        Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [MvPolynomial.schubertIdeal_def] at hp
      refine Submodule.span_induction (fun _ ⟨d, hd, hxeq⟩ ↦ ?_) (Ideal.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun a _ _ hb ↦ by
          change firstVarsAlgHom K k m (a * _) ∈ typeAPositiveIdeal K k m
          rw [map_mul]; exact Ideal.mul_mem_left _ (firstVarsAlgHom K k m a) hb)
        hp
      subst hxeq
      exact firstVars_hsymm_mem_typeAPositiveIdeal_of_lt K k m d hd)
  let φ : (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) →ₐ[K] MvPolynomial.SchubertRing K k m :=
    Ideal.Quotient.liftₐ (typeAPositiveIdeal K k m) (quotBundleHom K k m)
      (fun _ hx ↦ quotBundleHom_typeAPositiveIdeal_eq_zero K k m hx)
  have hleft : ∀ x, φ (ψ x) = x := fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change quotBundleHom K k m (firstVarsAlgHom K k m p) = _
    exact quotBundleHom_firstVarsAlgHom K k m p
  have hψ_inj : Function.Injective ψ.toLinearMap :=
    Function.LeftInverse.injective (g := φ) hleft
  have : Module.Finite K (MvPolynomial.SchubertRing K k m) :=
    Module.Finite.of_basis (MvPolynomial.schubertBasis K k m)
  have : Module.Finite K (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) := by
    let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
    let qEquiv :
        (Representation.symmetricAlgebraInvariants
            ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
          positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) ≃ₐ[K]
        (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) :=
      Ideal.quotientEquivAlg _ _ e (typeAPositiveIdeal_eq_map K k m)
    have : Invertible (Fintype.card (Equiv.Perm (Fin (k + m))) : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    let _ := (permWeightAction K (k + m))
      |>.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top
      (pseudoreflectionSubgroup_permWeightAction K (k + m))
    have hfin_pos : Module.Finite K
        (Representation.symmetricAlgebraInvariants
            ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
          positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) :=
      finite_quotient_positiveWeylIdeal_dual (permWeightAction K (k + m)) (youngSubgroup k m)
        (shuffles k m) (pseudoreflectionSubgroup_permWeightAction K (k + m))
        (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
    exact Module.Finite.equiv qEquiv.toLinearEquiv
  have hfinrank : Module.finrank K (MvPolynomial.SchubertRing K k m) =
      Module.finrank K (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) := by
    rw [Module.finrank_eq_card_basis (MvPolynomial.schubertBasis K k m),
      YoungDiagram.BoxDiagram.card_boxDiagram, finrank_quotient_typeAPositiveIdeal]
  exact ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hψ_inj⟩

/-- **Borel / Cartan–Borel presentation in Type A**:
`weylInvariants K k m ⧸ typeAPositiveIdeal K k m ≃ₐ[K] MvPolynomial.SchubertRing K k m`,
mapping `[firstVarsSchur K k m μ]` to `MvPolynomial.schubertClass K k m μ`. -/
noncomputable def typeAPositiveQuotientEquivSchubert (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) :
    (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) ≃ₐ[K] MvPolynomial.SchubertRing K k m :=
  (AlgEquiv.ofBijective _ (typeAPositiveIdeal_lift_bijective K k m)).symm

/-- Evaluates `(typeAPositiveQuotientEquivSchubert K k m).symm` on `schubertClass`. -/
@[simp, grind =] theorem typeAPositiveQuotientEquivSchubert_symm_schubertClass
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) (μ : YoungDiagram) :
    (typeAPositiveQuotientEquivSchubert K k m).symm (MvPolynomial.schubertClass K k m μ) =
      Ideal.Quotient.mk (typeAPositiveIdeal K k m) (firstVarsSchur K k m μ) := by
  rw [typeAPositiveQuotientEquivSchubert, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply,
    MvPolynomial.schubertClass_def]
  change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.liftₐ_apply]; rfl

/-- Evaluates `typeAPositiveQuotientEquivSchubert K k m` on `[firstVarsSchur K k m μ]`. -/
@[simp, grind =] theorem typeAPositiveQuotientEquivSchubert_mk_firstVarsSchur
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) (μ : YoungDiagram) :
    typeAPositiveQuotientEquivSchubert K k m
        (Ideal.Quotient.mk (typeAPositiveIdeal K k m) (firstVarsSchur K k m μ)) =
      MvPolynomial.schubertClass K k m μ := by
  rw [← typeAPositiveQuotientEquivSchubert_symm_schubertClass, AlgEquiv.apply_symm_apply]

/-- The elements `{firstVarsSchur K k m lam | lam ∈ ℬ(k, m)}` form a homogeneous `K`-basis of
`weylInvariants K k m ⧸ typeAPositiveIdeal K k m` (and hence of `weylInvariants K k m ⧸
typeAShiftedIdeal K k m ρ`). -/
noncomputable def basisQuotientTypeAPositiveIdeal (K : Type*) [Field K] [CharZero K] (k m : ℕ) :
    Module.Basis (YoungDiagram.BoxDiagram k m) K
      (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) :=
  (MvPolynomial.schubertBasis K k m).map
    (typeAPositiveQuotientEquivSchubert K k m).symm.toLinearEquiv

/-- Evaluates `basisQuotientTypeAPositiveIdeal` at `lam`. -/
@[simp, grind =] theorem basisQuotientTypeAPositiveIdeal_apply (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) (lam : YoungDiagram.BoxDiagram k m) :
    basisQuotientTypeAPositiveIdeal K k m lam =
      Ideal.Quotient.mk (typeAPositiveIdeal K k m) (firstVarsSchur K k m lam.1) := by
  simp [basisQuotientTypeAPositiveIdeal]

/-- When `ρ` has pairwise distinct coordinates, the classes `[firstVarsSchur K k m lam]` for
`lam ∈ ℬ(k, m)` form a `K`-basis of `weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ`. -/
noncomputable def basisQuotientTypeAShiftedIdeal (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    Module.Basis (YoungDiagram.BoxDiagram k m) K
      (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let qPos :
      (Representation.symmetricAlgebraInvariants
          ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
        positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) ≃ₐ[K]
      (weylInvariants K k m ⧸ typeAPositiveIdeal K k m) :=
    Ideal.quotientEquivAlg _ _ e (typeAPositiveIdeal_eq_map K k m)
  let qShift :
      (Representation.symmetricAlgebraInvariants
          ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
        shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
          (Module.Dual.eval K (Fin (k + m) → K) ρ)) ≃ₐ[K]
      (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) :=
    Ideal.quotientEquivAlg _ _ e (typeAShiftedIdeal_eq_map K k m ρ)
  let b := fun lam : YoungDiagram.BoxDiagram k m ↦ e.symm (firstVarsSchur K k m lam.1)
  have hb_hom : ∀ lam : YoungDiagram.BoxDiagram k m,
      (b lam).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (Module.Dual K (Fin (k + m) → K)) lam.1.card := fun lam ↦ by
    rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
      (b := stdDualBasis K (k + m))]
    change (e (b lam)).1.IsHomogeneous lam.1.card
    simp only [b, e.apply_symm_apply, coe_firstVarsSchur]
    exact (TauCeti.isHomogeneous_diagramSchurPoly).rename_isHomogeneous
  let vPos := (basisQuotientTypeAPositiveIdeal K k m).map qPos.symm.toLinearEquiv
  have hbv : ∀ lam, Ideal.Quotient.mk
      (positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)) (b lam) =
      vPos lam := fun lam ↦ by
    dsimp only [vPos]; rw [Module.Basis.map_apply, basisQuotientTypeAPositiveIdeal_apply]
    apply qPos.injective
    change qPos (Ideal.Quotient.mk _ (b lam)) =
      qPos (qPos.symm (Ideal.Quotient.mk _ (firstVarsSchur K k m lam.1)))
    rw [qPos.apply_symm_apply]
    change Ideal.Quotient.mk (typeAPositiveIdeal K k m)
      (e (e.symm (firstVarsSchur K k m lam.1))) = _
    rw [e.apply_symm_apply]
  let vShift := basisQuotientShiftedWeylIdealOfHomogeneous_dual
    (permWeightAction K (k + m)) (youngSubgroup k m) (shuffles k m)
    (Module.Dual.eval K (Fin (k + m) → K) ρ)
    (pseudoreflectionSubgroup_permWeightAction K (k + m))
    (permWeightAction_injective K (k + m))
    (existsUnique_youngSubgroup_mul_shuffle k m) (injective_dual_dual_eval hρ)
    b (fun lam ↦ lam.1.card) hb_hom vPos hbv
  exact vShift.map qShift.toLinearEquiv

/-- Evaluates `basisQuotientTypeAShiftedIdeal` at `lam`. -/
@[simp, grind =] theorem basisQuotientTypeAShiftedIdeal_apply (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (lam : YoungDiagram.BoxDiagram k m) :
    basisQuotientTypeAShiftedIdeal K k m hρ lam =
      Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) (firstVarsSchur K k m lam.1) := by
  dsimp only [basisQuotientTypeAShiftedIdeal]
  rw [Module.Basis.map_apply, basisQuotientShiftedWeylIdealOfHomogeneous_dual_apply]
  change Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ)
      (symmetricAlgebraInvariantsEquivWeylInvariants K k m
        ((symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
          (firstVarsSchur K k m lam.1))) = _
  rw [AlgEquiv.apply_symm_apply]

/-- Polynomial Weyl-orbit evaluation `ev_ρ : weylInvariants K k m →ₐ[K] (shuffles k m → K)`,
mapping `p ↦ (σ ↦ aeval (permWeightAction K (k + m) σ.1 ρ) p.1)`. -/
noncomputable def typeAOrbitEval (K : Type*) [CommRing K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    weylInvariants K k m →ₐ[K] (shuffles k m → K) where
  toFun p σ := MvPolynomial.aeval (permWeightAction K (k + m) σ.1 ρ) p.1
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ by simp
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ by simp
  commutes' _ := funext fun _ ↦ MvPolynomial.aeval_C _ _

/-- Pointwise evaluation of `typeAOrbitEval`. -/
@[simp, grind =] theorem typeAOrbitEval_apply (K : Type*) [CommRing K] (k m : ℕ)
    (ρ : Fin (k + m) → K) (p : weylInvariants K k m) (σ : shuffles k m) :
    typeAOrbitEval K k m ρ p σ =
      MvPolynomial.aeval (permWeightAction K (k + m) σ.1 ρ) p.1 := (rfl)

private theorem typeAOrbitEval_comp_symmInvariants (K : Type*) [Field K] (k m : ℕ)
    (ρ : Fin (k + m) → K) :
    (typeAOrbitEval K k m ρ).comp (symmetricAlgebraInvariantsEquivWeylInvariants K k m).toAlgHom =
      orbitEval (permWeightAction K (k + m)).dual (youngSubgroup k m) (shuffles k m)
        (Module.Dual.eval K (Fin (k + m) → K) ρ) := by
  ext p σ
  change (typeAOrbitEval K k m ρ) (symmetricAlgebraInvariantsEquivWeylInvariants K k m p) σ = _
  rw [typeAOrbitEval_apply, coe_symmetricAlgebraInvariantsEquivWeylInvariants_apply,
    orbitEval_apply, permWeightAction_dual_dual_eval, aeval_equivMvPolynomial_stdDualBasis]

/-- Surjectivity of `typeAOrbitEval K k m ρ` when `ρ` has pairwise distinct coordinates. -/
theorem typeAOrbitEval_surjective (K : Type*) [Field K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    Function.Surjective (typeAOrbitEval K k m ρ) := by
  have hcomp := AlgHom.congr_fun (typeAOrbitEval_comp_symmInvariants K k m ρ)
  intro y
  obtain ⟨p, hp⟩ := orbitEval_surjective (permWeightAction K (k + m)).dual (youngSubgroup k m)
    (shuffles k m) (Module.Dual.eval K (Fin (k + m) → K) ρ)
    (existsUnique_youngSubgroup_mul_shuffle k m) (injective_dual_dual_eval hρ) y
  exact ⟨symmetricAlgebraInvariantsEquivWeylInvariants K k m p, (hcomp p).trans hp⟩

/-- Codimension of `typeAShiftedIdeal K k m ρ` equals `(k + m).choose k`. -/
theorem finrank_quotient_typeAShiftedIdeal (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    Module.finrank K (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) = (k + m).choose k := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  have qEquiv :
      (Representation.symmetricAlgebraInvariants
          ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
        shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
          (Module.Dual.eval K (Fin (k + m) → K) ρ)) ≃ₐ[K]
      (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) :=
    Ideal.quotientEquivAlg _ _ e (typeAShiftedIdeal_eq_map K k m ρ)
  rw [← qEquiv.toLinearEquiv.finrank_eq,
    finrank_quotient_shiftedWeylIdeal_dual (permWeightAction K (k + m)) (youngSubgroup k m)
      (shuffles k m) (Module.Dual.eval K (Fin (k + m) → K) ρ)
      (pseudoreflectionSubgroup_permWeightAction K (k + m))
      (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
      (injective_dual_dual_eval hρ),
    card_shuffles]

/-- Quotient isomorphism
`(weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) ≃ₐ[K] (shuffles k m → K)`. -/
noncomputable def typeAShiftedQuotientAlgEquiv (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) ≃ₐ[K] (shuffles k m → K) :=
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let qEquiv :
      (weylInvariants K k m ⧸ typeAShiftedIdeal K k m ρ) ≃ₐ[K]
      (Representation.symmetricAlgebraInvariants
          ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) ⧸
        shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
          (Module.Dual.eval K (Fin (k + m) → K) ρ)) :=
    (Ideal.quotientEquivAlg _ _ e (typeAShiftedIdeal_eq_map K k m ρ)).symm
  qEquiv.trans <| orbitEvalQuotientAlgEquiv_dual (permWeightAction K (k + m)) (youngSubgroup k m)
    (shuffles k m) (Module.Dual.eval K (Fin (k + m) → K) ρ)
    (pseudoreflectionSubgroup_permWeightAction K (k + m))
    (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
    (injective_dual_dual_eval hρ)

@[simp, grind =] theorem typeAShiftedQuotientAlgEquiv_mk (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) (p : weylInvariants K k m) :
    typeAShiftedQuotientAlgEquiv K k m hρ (Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) p) =
      typeAOrbitEval K k m ρ p := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  dsimp only [typeAShiftedQuotientAlgEquiv]
  rw [AlgEquiv.trans_apply]
  have hmk : (Ideal.quotientEquivAlg _ _ e (typeAShiftedIdeal_eq_map K k m ρ)).symm
      (Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) p) =
      Ideal.Quotient.mk _ (e.symm p) := by
    apply (Ideal.quotientEquivAlg _ _ e (typeAShiftedIdeal_eq_map K k m ρ)).injective
    rw [AlgEquiv.apply_symm_apply]
    change Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) p =
      Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) (e (e.symm p))
    rw [e.apply_symm_apply]
  rw [hmk]
  change (orbitEvalQuotientAlgEquiv_dual (permWeightAction K (k + m)) (youngSubgroup k m)
    (shuffles k m) (Module.Dual.eval K (Fin (k + m) → K) ρ)
    (pseudoreflectionSubgroup_permWeightAction K (k + m))
    (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
    (injective_dual_dual_eval hρ)) (Ideal.Quotient.mk _ (e.symm p)) = _
  rw [orbitEvalQuotientAlgEquiv_dual_mk, ← typeAOrbitEval_comp_symmInvariants]
  change typeAOrbitEval K k m ρ (e (e.symm p)) = _
  rw [e.apply_symm_apply]

/-- Kernel of `typeAOrbitEval K k m ρ` equals `typeAShiftedIdeal K k m ρ`. -/
theorem ker_typeAOrbitEval_eq_typeAShiftedIdeal (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    RingHom.ker (typeAOrbitEval K k m ρ).toRingHom = typeAShiftedIdeal K k m ρ := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  have hker_comp :
      RingHom.ker ((typeAOrbitEval K k m ρ).comp e.toAlgHom).toRingHom =
        shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
          (Module.Dual.eval K (Fin (k + m) → K) ρ) := by
    rw [typeAOrbitEval_comp_symmInvariants]
    exact ker_orbitEval_dual_eq_shiftedWeylIdeal (permWeightAction K (k + m)) (youngSubgroup k m)
      (shuffles k m) (Module.Dual.eval K (Fin (k + m) → K) ρ)
      (pseudoreflectionSubgroup_permWeightAction K (k + m))
      (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
      (injective_dual_dual_eval hρ)
  rw [typeAShiftedIdeal_eq_map, ← hker_comp]
  ext p
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  refine ⟨?_, ?_⟩
  · intro hp
    rw [RingHom.mem_ker] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rw [RingHom.mem_ker]
    change (typeAOrbitEval K k m ρ) (e (e.symm p)) = 0
    rw [e.apply_symm_apply]; exact hp
  · rintro ⟨q, hq, hqe⟩
    rw [RingHom.mem_ker] at hq ⊢
    have hqe' : e q = p := hqe
    rw [← hqe']
    exact hq

/-- Schur evaluation matrix `M_{σ, λ} = s_λ(σ • ρ)` (`shuffles k m × BoxDiagram k m` over `K`). -/
noncomputable def schurEvalMatrix (K : Type*) [CommRing K] (k m : ℕ) (ρ : Fin (k + m) → K) :
    Matrix (shuffles k m) (YoungDiagram.BoxDiagram k m) K :=
  Matrix.of fun σ lam ↦ typeAOrbitEval K k m ρ (firstVarsSchur K k m lam.1) σ

@[simp, grind =] theorem schurEvalMatrix_apply (K : Type*) [CommRing K] (k m : ℕ)
    (ρ : Fin (k + m) → K) (σ : shuffles k m) (lam : YoungDiagram.BoxDiagram k m) :
    schurEvalMatrix K k m ρ σ lam =
      MvPolynomial.aeval (permWeightAction K (k + m) σ.1 ρ) (firstVarsSchur K k m lam.1).1 :=
  typeAOrbitEval_apply K k m ρ (firstVarsSchur K k m lam.1) σ

/-- **Invertibility of the Schur evaluation matrix `M`**: for any field `K` of characteristic zero
and any coordinate-distinct `ρ : Fin (k + m) → K` (such as `weylVector K (k + m)`),
`Matrix.mulVecLin (schurEvalMatrix K k m ρ)` is bijective (equivalently, `M` reindexed along
`boxDiagramEquivShuffle k m` is an invertible matrix), because its columns correspond under
`typeAShiftedQuotientAlgEquiv` to the basis `{[s_λ] | λ ∈ ℬ(k, m)}` of `weylInvariants ⧸ I_ρ`. -/
theorem bijective_mulVecLin_schurEvalMatrix (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    Function.Bijective (Matrix.mulVecLin (schurEvalMatrix K k m ρ)) := by
  let bShift := basisQuotientTypeAShiftedIdeal K k m hρ
  let eqv := (typeAShiftedQuotientAlgEquiv K k m hρ).toLinearEquiv
  let eqv' : (YoungDiagram.BoxDiagram k m → K) ≃ₗ[K] (shuffles k m → K) :=
    bShift.equivFun.symm.trans eqv
  have hlin : Matrix.mulVecLin (schurEvalMatrix K k m ρ) = eqv'.toLinearMap := by
    refine (Pi.basisFun K (YoungDiagram.BoxDiagram k m)).ext fun lam ↦ ?_
    ext σ
    rw [Matrix.mulVecLin_apply, Pi.basisFun_apply]
    change (schurEvalMatrix K k m ρ).mulVec (Pi.single lam 1) σ = _
    rw [Matrix.mulVec_single_one]
    change schurEvalMatrix K k m ρ σ lam = eqv (bShift.equivFun.symm (Pi.single lam 1)) σ
    have hlam : bShift.equivFun.symm (Pi.single lam (1 : K)) = bShift lam := by
      apply bShift.equivFun.injective; simp [bShift.equivFun_apply]
    rw [hlam, basisQuotientTypeAShiftedIdeal_apply]
    change typeAOrbitEval K k m ρ (firstVarsSchur K k m lam.1) σ =
      typeAShiftedQuotientAlgEquiv K k m hρ
        (Ideal.Quotient.mk (typeAShiftedIdeal K k m ρ) (firstVarsSchur K k m lam.1)) σ
    rw [typeAShiftedQuotientAlgEquiv_mk]
  rw [hlin]; exact eqv'.bijective

/-- **Invertibility of the Schur evaluation matrix `M`**: reindexed along `boxDiagramEquivShuffle`,
`schurEvalMatrix K k m ρ` is a unit in `Matrix (shuffles k m) (shuffles k m) K`. -/
theorem isUnit_schurEvalMatrix (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    IsUnit ((schurEvalMatrix K k m ρ).submatrix id (boxDiagramEquivShuffle k m).symm) := by
  let M : Matrix (shuffles k m) (shuffles k m) K :=
    (schurEvalMatrix K k m ρ).submatrix id (boxDiagramEquivShuffle k m).symm
  let L : (shuffles k m → K) ≃ₗ[K] (YoungDiagram.BoxDiagram k m → K) :=
    LinearEquiv.funCongrLeft K K (boxDiagramEquivShuffle k m)
  have hcomp :
      Matrix.mulVecLin M = (Matrix.mulVecLin (schurEvalMatrix K k m ρ)).comp L.toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun σ ↦ ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    change ∑ x : shuffles k m,
        schurEvalMatrix K k m ρ σ ((boxDiagramEquivShuffle k m).symm x) * v x =
      ∑ lam : YoungDiagram.BoxDiagram k m,
        schurEvalMatrix K k m ρ σ lam * v (boxDiagramEquivShuffle k m lam)
    refine (Equiv.sum_comp (boxDiagramEquivShuffle k m)
      (fun x ↦ schurEvalMatrix K k m ρ σ ((boxDiagramEquivShuffle k m).symm x) * v x)).symm.trans ?_
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [(boxDiagramEquivShuffle k m).symm_apply_apply]
  have hbij : Function.Bijective (Matrix.mulVecLin M) := by
    rw [hcomp]; exact (bijective_mulVecLin_schurEvalMatrix K k m hρ).comp L.bijective
  exact Matrix.mulVec_injective_iff_isUnit.mp hbij.1

end TypeAPolynomialBridge

end Papers.arxiv_2411_11663

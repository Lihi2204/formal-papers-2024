module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_07224.ShahGradients

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Potential Characterizations, Kimura's Maximum Principle, and Gradient Examples

This module formalizes the differential and Riemannian characterizations of potential games
(`App-RD.tex:252-339`, `Body/Decomposition.tex:73-106`), Kimura's maximum principle and its
arbitrary-metric generalization (`prop:potential-iff-gradient`), and the concrete counterexamples
showing why Euclidean Helmholtz decomposition fails and why full potentiality is strictly stronger
than exact potentiality.

## Main declarations

- `Papers.arxiv_2405_07224.IsExactEffPayoffField`,
  `Papers.arxiv_2405_07224.effPayoffField_isExact_iff_exists_isExactPotential`,
  `Papers.arxiv_2405_07224.exists_isExactPotential_iff_playerwise_gradient`,
  `Papers.arxiv_2405_07224.exists_isExactPotential_iff_riemannian_gradient`,
  `Papers.arxiv_2405_07224.kimuraMaximumPrinciple`:
  `lemma:potential-iff-effective-payfield-exact`, `prop:potential-iff-gradient`, and Kimura's
  maximum principle.
- `Papers.arxiv_2405_07224.ex12_not_euclideanGradient`,
  `Papers.arxiv_2405_07224.ex22_effRepField_eq`,
  `Papers.arxiv_2405_07224.IsFullPotentialGame.exists_isExactPotential`,
  `Papers.arxiv_2405_07224.pd22_not_isFullPotentialGame`: Section 4.1 1-player counterexample,
  Example C.2 (`ex:RD-22-logistic`), Prisoner's Dilemma / rescaled Matching Pennies, and full
  vs. effective potential game counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace

section PotentialGradientCharacterizations

open Bundle TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Derivative of `effFun a₀ (multilinearExt φ)` along coordinate basis vector
`effBasisVec a₀ i μ` equals the effective payoff field of `(fun _ ↦ φ)` (`App-RD.tex:258`). -/
theorem fderiv_effFun_multilinearExt_basis (a₀ : ∀ i, A i) (φ : (∀ j, A j) → ℝ)
    (xe : EffWeights A a₀) (i : ι) (μ : EffAction A a₀ i) :
    fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ) =
      effPayoffField (fun _ ↦ φ) a₀ xe i μ := by
  have hfd_ext := hasFDerivAt_multilinearExt φ (iotaZero a₀ xe)
  have hfd_eff : HasFDerivAt (effFun a₀ (multilinearExt φ))
      ((fderiv ℝ (multilinearExt φ) (iotaZero a₀ xe)).comp (iotaZeroCLM a₀)) xe := by
    simpa only [hfd_ext.fderiv] using hasFDerivAt_effFun_of_hasFDerivAt a₀ hfd_ext
  rw [hfd_eff.fderiv]
  simp only [ContinuousLinearMap.comp_apply, iotaZeroCLM_apply,
    fderiv_multilinearExt_apply, effPayoffField_apply]
  rw [Finset.sum_eq_single i]
  · rw [sum_eq_base_add_sum_eff a₀ i]
    simp only [iotaZeroLinear_apply_base, iotaZeroLinear_apply_eff, effBasisVec_apply,
      Pi.single_eq_same, Pi.single_apply, mul_ite, mul_one, mul_zero, mul_neg]
    have hsum_eff : (∑ ν : EffAction A a₀ i,
          if ν = μ then payoffField (fun _ ↦ φ) (iotaZero a₀ xe) i ν.1 else 0) =
        payoffField (fun _ ↦ φ) (iotaZero a₀ xe) i μ.1 := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hνμ; simp [hνμ]
      · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
    have hsum_mu : (∑ ν : EffAction A a₀ i, if ν = μ then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hνμ; simp [hνμ]
      · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
    rw [hsum_eff, hsum_mu]
    ring
  · intro j _ hji
    rw [sum_eq_base_add_sum_eff a₀ j]
    simp only [iotaZeroLinear_apply_base, iotaZeroLinear_apply_eff, effBasisVec_apply,
      Pi.single_eq_of_ne hji, Pi.zero_apply, Finset.sum_const_zero, neg_zero, mul_zero, add_zero]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- Total Fréchet derivative of `effFun a₀ (multilinearExt φ)` at `xe` in terms of
`effPayoffField`. -/
theorem hasFDerivAt_effFun_multilinearExt (a₀ : ∀ i, A i) (φ : (∀ j, A j) → ℝ)
    (xe : EffWeights A a₀) :
    HasFDerivAt (effFun a₀ (multilinearExt φ))
      (∑ i : ι, ∑ μ : EffAction A a₀ i, effPayoffField (fun _ ↦ φ) a₀ xe i μ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ EffAction A a₀ j → ℝ) i)))
      xe := by
  have hcd : ContDiff ℝ 1 (effFun a₀ (multilinearExt φ)) :=
    (contDiff_multilinearExt φ).comp (contDiff_iotaZero a₀)
  have hfd := (hcd.differentiable one_ne_zero xe).hasFDerivAt
  refine hfd.congr_fderiv ?_
  ext v
  conv_lhs => rw [effWeights_eq_sum_smul_effBasisVec a₀ v]
  simp only [map_sum, map_smul, smul_eq_mul, fderiv_effFun_multilinearExt_basis,
    sum_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

/-- Effective payoff field exactness (`App-RD.tex:257-259`): $\tilde{v}$ is the effective
individual differential of some pure-profile function $\phi : \mathcal{A} \to \mathbb{R}$ on
the corner of cube $\mathcal{C}$. -/
def IsExactEffPayoffField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) : Prop :=
  ∃ φ : (∀ j, A j) → ℝ, ∀ xe ∈ cornerOfCube a₀, ∀ i μ,
    effPayoffField u a₀ xe i μ = fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ)

theorem isExactEffPayoffField_iff (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsExactEffPayoffField u a₀ ↔
      ∃ φ : (∀ j, A j) → ℝ, ∀ xe ∈ cornerOfCube a₀, ∀ i μ,
        effPayoffField u a₀ xe i μ =
          fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ) :=
  Iff.rfl

/-- **Lemma `lemma:potential-iff-effective-payfield-exact`** (`App-RD.tex:271-278`):
a finite game is exact-potential with potential `φ` iff its effective payoff field equals the
effective individual differential of `φ` on `cornerOfCube a₀` (or `openCornerOfCube a₀`). -/
theorem isExactPotential_iff_effPayoffField_eq_fderiv (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (φ : (∀ j, A j) → ℝ) :
    GameTheory.IsExactPotential u φ ↔
      ∀ xe ∈ cornerOfCube a₀, ∀ i μ,
        effPayoffField u a₀ xe i μ =
          fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ) := by
  have hpot_iff : GameTheory.IsExactPotential u φ ↔ IsStrategicallyEquivalent u (fun _ ↦ φ) := by
    simp only [GameTheory.isExactPotential_iff, isStrategicallyEquivalent_iff]
    exact ⟨fun h i a b ↦ (h a i b).symm, fun h a i b ↦ (h i a b).symm⟩
  rw [hpot_iff, isStrategicallyEquivalent_iff_effPayoffField_eq u (fun _ ↦ φ) a₀]
  constructor
  · intro heq xe _ i μ
    rw [heq, fderiv_effFun_multilinearExt_basis]
  · intro heq
    have hsub : IsNonStrategic (fun i a ↦ (fun _ ↦ φ) i a - u i a) := by
      rw [isNonStrategic_iff_effPayoffField_eq_zero_on_cornerOfCube _ a₀]
      intro xe hxe
      rw [effPayoffField_sub]
      ext i μ
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      rw [heq xe hxe i μ, fderiv_effFun_multilinearExt_basis]
    exact (isStrategicallyEquivalent_iff_effPayoffField_eq u (fun _ ↦ φ) a₀).mp
      ((isStrategicallyEquivalent_iff_sub_isNonStrategic u (fun _ ↦ φ)).mpr hsub)

theorem isExactPotential_iff_effPayoffField_eq_fderiv_open (u : ι → (∀ j, A j) → ℝ)
    (a₀ : ∀ i, A i) (φ : (∀ j, A j) → ℝ) :
    GameTheory.IsExactPotential u φ ↔
      ∀ xe ∈ openCornerOfCube a₀, ∀ i μ,
        effPayoffField u a₀ xe i μ =
          fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ) := by
  have hpot_iff : GameTheory.IsExactPotential u φ ↔ IsStrategicallyEquivalent u (fun _ ↦ φ) := by
    simp only [GameTheory.isExactPotential_iff, isStrategicallyEquivalent_iff]
    exact ⟨fun h i a b ↦ (h a i b).symm, fun h a i b ↦ (h i a b).symm⟩
  rw [hpot_iff,
    isStrategicallyEquivalent_iff_effPayoffField_eqOn_openCornerOfCube u (fun _ ↦ φ) a₀]
  refine forall₂_congr fun xe _ ↦ ?_
  simp_rw [fderiv_effFun_multilinearExt_basis, funext_iff]

theorem effPayoffField_isExact_iff_exists_isExactPotential (u : ι → (∀ j, A j) → ℝ)
    (a₀ : ∀ i, A i) :
    IsExactEffPayoffField u a₀ ↔ ∃ φ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential u φ := by
  simp only [isExactEffPayoffField_iff, ← isExactPotential_iff_effPayoffField_eq_fderiv u a₀]

/-- **Proposition `prop:potential-iff-gradient` (matrix/playerwise metric form)**
(`App-RD.tex:283-301`): for any family of invertible playerwise metrics `G xe i` (represented by
inverses `Ginv xe i`), a finite game is exact-potential iff its effective individual gradient field
`(G_i⁻¹ \tilde{v}_i)_i` equals the `G`-gradient of some potential function `φ`. -/
theorem exists_isExactPotential_iff_playerwise_gradient (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (G Ginv : EffWeights A a₀ → ∀ i, Matrix (EffAction A a₀ i) (EffAction A a₀ i) ℝ)
    (hGinv : ∀ xe ∈ openCornerOfCube a₀, ∀ i, G xe i * Ginv xe i = 1) :
    (∃ φ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential u φ) ↔
      ∃ φ : (∀ j, A j) → ℝ, ∀ xe ∈ openCornerOfCube a₀, ∀ i,
        Ginv xe i *ᵥ effPayoffField u a₀ xe i =
          Ginv xe i *ᵥ fun μ ↦ fderiv ℝ (effFun a₀ (multilinearExt φ)) xe (effBasisVec a₀ i μ) := by
  refine exists_congr fun φ ↦ ?_
  rw [isExactPotential_iff_effPayoffField_eq_fderiv_open u a₀ φ]
  refine forall₂_congr fun xe hxe ↦ ?_
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h
    congr 1
    ext μ
    exact h μ
  · intro h μ
    have hmul := congrArg (G xe i *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGinv xe hxe i, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    exact congrFun hmul μ

/-- Differential covector induced by `effPayoffField u a₀` on `TauCeti.WithMetric g`. -/
noncomputable def effPayoffCovector (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EffWeights A a₀) ⊤ (EffWeights A a₀)
      (fun xe : openCornerWeights a₀ ↦ TangentSpace 𝓘(ℝ, EffWeights A a₀) xe)}
    (z : TauCeti.WithMetric g) :
    TangentSpace 𝓘(ℝ, EffWeights A a₀) z →L[ℝ] ℝ :=
  (∑ i : ι, ∑ μ : EffAction A a₀ i, effPayoffField u a₀ z.ofWithMetric.1 i μ •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ EffAction A a₀ j → ℝ) i))).comp
    (((tangentSpaceOpenEquiv z.ofWithMetric).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (z.ofWithMetric : EffWeights A a₀))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric z))

/-- **Proposition `prop:potential-iff-gradient` (Riemannian manifold / `TauCeti.WithMetric` form)**:
given ANY smooth Riemannian metric `g` on `openCornerWeights a₀`, a finite game is an exact
potential game iff the `g`-Riesz dual field of `effPayoffField u a₀` equals `mgradient` of the
effective multilinear extension of some potential `φ`. -/
theorem exists_isExactPotential_iff_riemannian_gradient (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EffWeights A a₀) ⊤ (EffWeights A a₀)
      (fun xe : openCornerWeights a₀ ↦ TangentSpace 𝓘(ℝ, EffWeights A a₀) xe)) :
    (∃ φ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential u φ) ↔
      ∃ φ : (∀ j, A j) → ℝ, ∀ z : TauCeti.WithMetric g,
        Riemannian.Tensor.rieszDual z (effPayoffCovector u a₀ z) =
          mgradient 𝓘(ℝ, EffWeights A a₀)
            (fun w : TauCeti.WithMetric g ↦ effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z := by
  refine exists_congr fun φ ↦ ?_
  rw [isExactPotential_iff_effPayoffField_eq_fderiv_open u a₀ φ]
  have heq_cov : ∀ z : TauCeti.WithMetric g,
      (∀ i μ, effPayoffField u a₀ z.ofWithMetric.1 i μ =
        fderiv ℝ (effFun a₀ (multilinearExt φ)) z.ofWithMetric.1 (effBasisVec a₀ i μ)) ↔
      effPayoffCovector u a₀ z =
        mvfderiv 𝓘(ℝ, EffWeights A a₀)
          (fun w : TauCeti.WithMetric g ↦ effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z := by
    intro z
    let e : TangentSpace 𝓘(ℝ, EffWeights A a₀) z.ofWithMetric ≃L[ℝ] EffWeights A a₀ :=
      (tangentSpaceOpenEquiv z.ofWithMetric).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : EffWeights A a₀))
    have hfd := hasFDerivAt_effFun_multilinearExt a₀ φ z.ofWithMetric.1
    have hsub : MDifferentiableAt 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
        (Subtype.val : openCornerWeights a₀ → EffWeights A a₀) z.ofWithMetric :=
      contMDiff_subtype_val.mdifferentiable one_ne_zero z.ofWithMetric
    have hmvf :
        mvfderiv 𝓘(ℝ, EffWeights A a₀)
          (fun w : TauCeti.WithMetric g ↦ effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z =
        (fderiv ℝ (effFun a₀ (multilinearExt φ)) z.ofWithMetric.1).comp
          (e.toContinuousLinearMap.comp
            (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
              TauCeti.WithMetric.ofWithMetric z)) := by
      ext v
      have hfcomp :
          (fun w : TauCeti.WithMetric g ↦ effFun a₀ (multilinearExt φ) w.ofWithMetric.1) =
            (effFun a₀ (multilinearExt φ) ∘ Subtype.val) ∘ TauCeti.WithMetric.ofWithMetric := rfl
      rw [hfcomp, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply z.ofWithMetric
        hfd.differentiableAt.mdifferentiableAt hsub _, mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply]
      rfl
    constructor
    · intro h
      rw [hmvf]
      ext v
      simp only [effPayoffCovector, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hl : (fderiv ℝ (effFun a₀ (multilinearExt φ)) z.ofWithMetric.1)
          (e (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
            TauCeti.WithMetric.ofWithMetric z v)) =
          ∑ i : ι, ∑ μ : EffAction A a₀ i,
            fderiv ℝ (effFun a₀ (multilinearExt φ)) z.ofWithMetric.1 (effBasisVec a₀ i μ) *
              (e (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
                TauCeti.WithMetric.ofWithMetric z v)) i μ := by
        simp_rw [fderiv_effFun_multilinearExt_basis]
        rw [hfd.fderiv]
        simp only [sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [hl]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [h i μ]
    · intro h i μ
      have hw : ∀ w : TangentSpace 𝓘(ℝ, EffWeights A a₀) z,
          effPayoffCovector u a₀ z w =
            mvfderiv 𝓘(ℝ, EffWeights A a₀)
              (fun y : TauCeti.WithMetric g ↦ effFun a₀ (multilinearExt φ) y.ofWithMetric.1)
              z w :=
        fun w ↦ congrArg (fun L ↦ L w) h
      let w₀ : TangentSpace 𝓘(ℝ, EffWeights A a₀) z.ofWithMetric := e.symm (effBasisVec a₀ i μ)
      let w : TangentSpace 𝓘(ℝ, EffWeights A a₀) z :=
        mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric.toWithMetric g)
          z.ofWithMetric w₀
      have hpush : mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
          TauCeti.WithMetric.ofWithMetric z w = w₀ := by
        have hz : z = TauCeti.WithMetric.toWithMetric g z.ofWithMetric := rfl
        rw [hz]
        exact TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric z.ofWithMetric w₀
      have hwb := hw w
      rw [hmvf, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hpush,
        effPayoffCovector, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hpush]
        at hwb
      change (∑ j : ι, ∑ ν : EffAction A a₀ j, effPayoffField u a₀ z.ofWithMetric.1 j ν •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ j ↦ ℝ) ν).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) j)))
          (e w₀) =
        fderiv ℝ (effFun a₀ (multilinearExt φ)) z.ofWithMetric.1 (e w₀) at hwb
      have hew₀ : e w₀ = effBasisVec a₀ i μ := e.apply_symm_apply _
      rw [hew₀] at hwb
      rw [← hwb]
      simp only [sum_apply, smul_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, effBasisVec_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hνμ; simp [Pi.single_eq_of_ne hνμ]
        · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
      · intro j _ hji; exact Finset.sum_eq_zero fun ν _ ↦ by simp [Pi.single_eq_of_ne hji]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  constructor
  · intro h z
    rw [mgradient_def, ← (heq_cov z).mp (h z.ofWithMetric.1 z.ofWithMetric.2)]
  · intro h xe hxe
    have hz := h (TauCeti.WithMetric.toWithMetric g ⟨xe, hxe⟩)
    rw [mgradient_def] at hz
    exact (heq_cov (TauCeti.WithMetric.toWithMetric g ⟨xe, hxe⟩)).mpr <|
      (Riemannian.Tensor.rieszDual _).injective hz

/-- **Kimura's maximum principle** (`Body/Decomposition.tex:260-263`, `App-RD.tex:303`):
in `TauCeti.WithMetric (effProdShahMetric a₀)`, a game is an exact potential game with potential
`φ` iff its effective replicator vector field `effRepField u a₀` equals the Riemannian Shahshahani
gradient of the effective potential `effFun a₀ (multilinearExt φ)`. -/
theorem kimuraMaximumPrinciple (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (φ : (∀ j, A j) → ℝ) :
    GameTheory.IsExactPotential u φ ↔
      ∀ z : TauCeti.WithMetric (effProdShahMetric a₀), ∀ i μ,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : EffWeights A a₀)
          (tangentSpaceOpenEquiv z.ofWithMetric
            (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric z
              (mgradient 𝓘(ℝ, EffWeights A a₀)
                (fun w : TauCeti.WithMetric (effProdShahMetric a₀) ↦
                  effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z)))) i μ =
          effRepField u a₀ z.ofWithMetric.1 i μ := by
  have hgrad : ∀ z : TauCeti.WithMetric (effProdShahMetric a₀), ∀ i μ,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : EffWeights A a₀)
        (tangentSpaceOpenEquiv z.ofWithMetric
          (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric z
            (mgradient 𝓘(ℝ, EffWeights A a₀)
              (fun w : TauCeti.WithMetric (effProdShahMetric a₀) ↦
                effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z)))) i μ =
        effRepField (fun _ ↦ φ) a₀ z.ofWithMetric.1 i μ := by
    intro z i μ
    have hx_ne : ∀ j ν, z.ofWithMetric.1 j ν ≠ 0 :=
      fun j ν ↦ ((mem_openCornerOfCube_iff a₀).mp z.ofWithMetric.2 j).1 ν |>.ne'
    have hx0 : ∀ j, 1 - ∑ ρ, z.ofWithMetric.1 j ρ ≠ 0 :=
      fun j ↦ (sub_pos.mpr ((mem_openCornerOfCube_iff a₀).mp z.ofWithMetric.2 j).2).ne'
    have hfd : HasFDerivAt (effFun a₀ (multilinearExt φ))
        (∑ j : ι, ∑ ν : EffAction A a₀ j, effPayoffField (fun _ ↦ φ) a₀ z.ofWithMetric.1 j ν •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ j ↦ ℝ) ν).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) j)))
        z.ofWithMetric.1 :=
      hasFDerivAt_effFun_multilinearExt a₀ φ z.ofWithMetric.1
    rw [coord_mgradient_effWeights_eq_inv_mulVec a₀ z
      (effProdShahMetric_inner_eq_blockMatrix a₀ z.ofWithMetric)
      (effProdShahInvMatrix_mul a₀ hx_ne hx0) hfd i μ]
    exact effProdShahInvMatrix_mulVec_effPayoffField (fun _ ↦ φ) a₀ z.ofWithMetric.1 i μ
  constructor
  · intro hpot z i μ
    rw [hgrad z i μ]
    have hseq : IsStrategicallyEquivalent (fun _ ↦ φ) u :=
      fun j a b ↦ hpot a j b
    exact congrFun (congrFun (congrFun (effRepField_eq_of_isStrategicallyEquivalent hseq a₀)
      z.ofWithMetric.1) i) μ
  · intro h
    rw [isExactPotential_iff_effPayoffField_eq_fderiv_open u a₀ φ]
    intro xe hxe i μ
    rw [fderiv_effFun_multilinearExt_basis]
    let z := TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩
    have h_eq : ∀ j ν, effRepField (fun _ ↦ φ) a₀ xe j ν = effRepField u a₀ xe j ν := by
      intro j ν
      rw [← hgrad z j ν, h z j ν]
    have hx_ne : ∀ j ν, xe j ν ≠ 0 := fun j ν ↦ ((mem_openCornerOfCube_iff a₀).mp hxe j).1 ν |>.ne'
    have hx0 : ∀ j, 1 - ∑ ρ, xe j ρ ≠ 0 :=
      fun j ↦ (sub_pos.mpr ((mem_openCornerOfCube_iff a₀).mp hxe j).2).ne'
    have hfun : (effProdShahInvMatrix a₀ xe *ᵥ fun p : Σ j, EffAction A a₀ j ↦
          effPayoffField (fun _ ↦ φ) a₀ xe p.1 p.2) =
        (effProdShahInvMatrix a₀ xe *ᵥ fun p : Σ j, EffAction A a₀ j ↦
          effPayoffField u a₀ xe p.1 p.2) := by
      ext p
      rw [effProdShahInvMatrix_mulVec_effPayoffField (fun _ ↦ φ) a₀ xe p.1 p.2,
        effProdShahInvMatrix_mulVec_effPayoffField u a₀ xe p.1 p.2]
      exact h_eq p.1 p.2
    have hmul := congrArg (effProdShahMatrix a₀ xe *ᵥ ·) hfun
    simp only [Matrix.mulVec_mulVec, effProdShahMatrix_mul_inv a₀ hx_ne hx0, Matrix.one_mulVec]
      at hmul
    exact (congrFun hmul ⟨i, μ⟩).symm

end PotentialGradientCharacterizations

section ExamplesAndCounterexamples

/-- Section 4.1 1-player counterexample (`Body/Decomposition.tex:73-103`): payoffs `u(0) = 0`,
`u(1) = 1`. -/
def ex12Payoff : Fin 1 → (∀ _ : Fin 1, Fin 2) → ℝ :=
  fun _ a ↦ if a 0 = 1 then 1 else 0

theorem ex12_isExactPotential :
    GameTheory.IsExactPotential ex12Payoff (ex12Payoff 0) := by
  intro a i b
  fin_cases i
  rfl

private theorem ex12_payoffField_zero (x : Weights (Fin 1) (fun _ ↦ Fin 2)) :
    payoffField ex12Payoff x 0 0 = 0 := by
  rw [payoffField_eq_sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  simp [(Finset.mem_filter.mp hb).2, ex12Payoff]

private theorem ex12_payoffField_one (x : Weights (Fin 1) (fun _ ↦ Fin 2)) :
    payoffField ex12Payoff x 0 1 = 1 := by
  rw [payoffField_eq_sum, Finset.sum_eq_single (fun _ ↦ (1 : Fin 2))]
  · simp [ex12Payoff]
  · intro b hb hne
    exfalso; apply hne; ext k
    rw [Fin.eq_zero k]
    exact congrArg Fin.val (Finset.mem_filter.mp hb).2
  · intro hmem
    exfalso; apply hmem
    simp

theorem ex12_repField_zero (x : Weights (Fin 1) (fun _ ↦ Fin 2)) :
    repField ex12Payoff x 0 0 = - x 0 0 * x 0 1 := by
  rw [repField_apply, Fin.sum_univ_two, ex12_payoffField_zero, ex12_payoffField_one]
  ring

theorem ex12_repField_one (x : Weights (Fin 1) (fun _ ↦ Fin 2)) :
    repField ex12Payoff x 0 1 = x 0 1 - (x 0 1) ^ 2 := by
  rw [repField_apply, Fin.sum_univ_two, ex12_payoffField_zero, ex12_payoffField_one]
  ring

/-- `repField ex12Payoff` has $\partial_{x_1} \mathrm{RD}_0 = -x_0 \ne 0 = \partial_{x_0}
\mathrm{RD}_1$, hence cannot be a Euclidean gradient of any differentiable function on any open set
containing a point with $x_0 \ne 0$ (`Body/Decomposition.tex:92-103`). -/
theorem ex12_not_euclideanGradient {U : Set (Weights (Fin 1) (fun _ ↦ Fin 2))} (hU : IsOpen U)
    {x : Weights (Fin 1) (fun _ ↦ Fin 2)} (hxU : x ∈ U) (hx0 : x 0 0 ≠ 0) :
    ¬ ∃ φ : Weights (Fin 1) (fun _ ↦ Fin 2) → ℝ, DifferentiableOn ℝ φ U ∧
      ∀ y ∈ U, ∀ a : Fin 2,
        fderiv ℝ φ y (Pi.single 0 (Pi.single a 1)) = repField ex12Payoff y 0 a := by
  rintro ⟨φ, hφ_diff, hφ⟩
  let e0 : Weights (Fin 1) (fun _ ↦ Fin 2) := Pi.single 0 (Pi.single 0 1)
  let e1 : Weights (Fin 1) (fun _ ↦ Fin 2) := Pi.single 0 (Pi.single 1 1)
  let p0 : Weights (Fin 1) (fun _ ↦ Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) 0)
  let p1 : Weights (Fin 1) (fun _ ↦ Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) 0)
  let L : Weights (Fin 1) (fun _ ↦ Fin 2) → (Weights (Fin 1) (fun _ ↦ Fin 2) →L[ℝ] ℝ) :=
    fun y ↦ repField ex12Payoff y 0 0 • p0 + repField ex12Payoff y 0 1 • p1
  have hL_eq : ∀ y ∈ U, fderivWithin ℝ φ U y = L y := by
    intro y hy
    rw [(hφ_diff.differentiableAt (hU.mem_nhds hy)).fderivWithin (hU.uniqueDiffWithinAt hy)]
    ext v
    have hv : v = v 0 0 • e0 + v 0 1 • e1 := by
      ext i a
      fin_cases i; fin_cases a <;> simp [e0, e1]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, L, add_apply, smul_apply, p0, p1,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply]
    dsimp only [e0, e1]
    rw [hφ y hy 0, hφ y hy 1]
    ring
  have hL_cd : ContDiff ℝ 1 L := by
    have h0 : ContDiff ℝ 1 (fun y ↦ repField ex12Payoff y 0 0) :=
      (p0.contDiff).comp (contDiff_repField ex12Payoff)
    have h1 : ContDiff ℝ 1 (fun y ↦ repField ex12Payoff y 0 1) :=
      (p1.contDiff).comp (contDiff_repField ex12Payoff)
    exact (h0.smul contDiff_const).add (h1.smul contDiff_const)
  have hφ_cdOn : ContDiffOn ℝ 2 φ U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    exact ⟨hφ_diff, fun h ↦ False.elim (by simp at h), (hL_cd.contDiffOn (s := U)).congr hL_eq⟩
  have hφ_cdAt : ContDiffAt ℝ 2 φ x := hφ_cdOn.contDiffAt (hU.mem_nhds hxU)
  have hsymm := hφ_cdAt.isSymmSndFDerivAt (le_of_eq (by simp)) e0 e1
  have hcoord (a : Fin 2) : ∀ᶠ y in nhds x,
      repField ex12Payoff y 0 a = fderiv ℝ φ y (Pi.single 0 (Pi.single a 1)) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ (hφ y hy a).symm
  have hφd1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := by
    have hfw : ContDiffAt ℝ 1 (fderivWithin ℝ φ U) x :=
      ((hL_cd.contDiffOn (s := U)).congr hL_eq).contDiffAt (hU.mem_nhds hxU)
    refine hfw.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact ((hφ_diff.differentiableAt (hU.mem_nhds hy)).fderivWithin
      (hU.uniqueDiffWithinAt hy)).symm
  have hd0 : HasFDerivAt (fun y ↦ repField ex12Payoff y 0 0)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y e0) x) x := by
    have hf0 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y e0) x :=
      (((ContinuousLinearMap.apply ℝ ℝ e0).contDiff.contDiffAt).comp x hφd1).differentiableAt
        one_ne_zero
    exact hf0.hasFDerivAt.congr_of_eventuallyEq (hcoord 0)
  have hd1 : HasFDerivAt (fun y ↦ repField ex12Payoff y 0 1)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y e1) x) x := by
    have hf1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y e1) x :=
      (((ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt).comp x hφd1).differentiableAt
        one_ne_zero
    exact hf1.hasFDerivAt.congr_of_eventuallyEq (hcoord 1)
  have heq0 : (fun y ↦ repField ex12Payoff y 0 0) = fun y ↦ - y 0 0 * y 0 1 :=
    funext ex12_repField_zero
  have heq1 : (fun y ↦ repField ex12Payoff y 0 1) = fun y ↦ y 0 1 * (1 - y 0 1) := by
    ext y; rw [ex12_repField_one]; ring
  have hp0 : HasFDerivAt (fun y : Weights (Fin 1) (fun _ ↦ Fin 2) ↦ -y 0 0 * y 0 1)
      (((-x 0 1) • p0) + ((-x 0 0) • p1)) x := by
    exact ((p0.hasFDerivAt (x := x)).neg.mul (p1.hasFDerivAt (x := x))).congr_fderiv (by
      ext v; simp [p0, p1, smul_eq_mul]; ring)
  have hp1 : HasFDerivAt (fun y : Weights (Fin 1) (fun _ ↦ Fin 2) ↦ y 0 1 * (1 - y 0 1))
      ((1 - 2 * x 0 1) • p1) x := by
    exact ((p1.hasFDerivAt (x := x)).mul
      (hasFDerivAt_const 1 x |>.sub (p1.hasFDerivAt (x := x)))).congr_fderiv (by
      ext v; simp [p1, smul_eq_mul]; ring)
  rw [heq0] at hd0
  rw [heq1] at hd1
  have h10 : fderiv ℝ (fderiv ℝ φ) x e1 e0 = -x 0 0 := by
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ φ y e0) x e1 = fderiv ℝ (fderiv ℝ φ) x e1 e0 := by
      rw [fderiv_clm_apply (hφd1.differentiableAt one_ne_zero) (differentiableAt_const e0)]
      simp
    have he := congrArg (fun M : Weights (Fin 1) (fun _ ↦ Fin 2) →L[ℝ] ℝ ↦ M e1) (hd0.unique hp0)
    rw [hclm] at he
    simpa [e1, p0, p1, smul_eq_mul] using he
  have h01 : fderiv ℝ (fderiv ℝ φ) x e0 e1 = 0 := by
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ φ y e1) x e0 = fderiv ℝ (fderiv ℝ φ) x e0 e1 := by
      rw [fderiv_clm_apply (hφd1.differentiableAt one_ne_zero) (differentiableAt_const e1)]
      simp
    have he := congrArg (fun M : Weights (Fin 1) (fun _ ↦ Fin 2) →L[ℝ] ℝ ↦ M e0) (hd1.unique hp1)
    rw [hclm] at he
    simpa [e0, p1, smul_eq_mul] using he
  exact hx0 (by linarith [hsymm])

/-- Effective inverse Shahshahani metric in a $2 \times 2$ game (`ex:RD-22-logistic`,
`eq:functional-inverse-sha-2-2`). -/
theorem ex22_effShahInvMatrix_eq
    (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) (i : Fin 2) :
    effShahInvMatrix (0 : Fin 2) (xe i) ⟨1, by decide⟩ ⟨1, by decide⟩ =
      xe i ⟨1, by simp⟩ * (1 - xe i ⟨1, by simp⟩) := by
  rw [effShahInvMatrix_apply]
  simp only [ite_true]
  ring

/-- Effective replicator vector field in a $2 \times 2$ game (`ex:RD-22-logistic`,
`eq:logistic-system`). -/
theorem ex22_effRepField_eq (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ)
    (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) (i : Fin 2) :
    effRepField u (fun _ ↦ 0) xe i ⟨1, by simp⟩ =
      xe i ⟨1, by simp⟩ * (1 - xe i ⟨1, by simp⟩) *
        effPayoffField u (fun _ ↦ 0) xe i ⟨1, by simp⟩ := by
  rw [effRepField_apply]
  have hsum : (∑ ν : EffAction (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (0 : Fin 2)) i,
      xe i ν * effPayoffField u (fun _ ↦ 0) xe i ν) =
      xe i ⟨1, by simp⟩ * effPayoffField u (fun _ ↦ 0) xe i ⟨1, by simp⟩ := by
    refine Finset.sum_eq_single (⟨1, by simp⟩ :
      EffAction (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (0 : Fin 2)) i) ?_ ?_
    · rintro ⟨m, hm⟩ _ hne
      fin_cases m
      · exact (by simp at hm : False).elim
      · exact (hne rfl).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsum]
  ring

/-- Prisoner's Dilemma payoffs from `fig:RD-contours` and `App-RD.tex:308-318`. -/
def pd22Payoff : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ
  | 0, a => match a 0, a 1 with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => 1
  | 1, a => match a 0, a 1 with | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 0 | 1, 1 => 1

/-- Potential function for `pd22Payoff`: $\phi = (-1, 0; 0, 1)$ (`App-RD.tex:204,315`). -/
def pd22Potential : (∀ _ : Fin 2, Fin 2) → ℝ
  | a => match a 0, a 1 with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

private theorem fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | k, hk⟩
  · left; rfl
  · right; rfl
  · omega

theorem pd22_isExactPotential : GameTheory.IsExactPotential pd22Payoff pd22Potential := by
  intro a i b
  fin_cases i
  all_goals
    obtain h0 | h0 := fin2_eq (a 0) <;> obtain h1 | h1 := fin2_eq (a 1) <;> fin_cases b
    all_goals simp [pd22Payoff, pd22Potential, h0, h1]
  all_goals norm_num

theorem pd22_effPayoffField_eq (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) (i : Fin 2) :
    effPayoffField pd22Payoff (fun _ ↦ 0) xe i ⟨1, by simp⟩ = 1 := by
  obtain rfl | rfl := fin2_eq i
  · rw [ex22_effPayoffField_eq_zero]
    simp [pd22Payoff]
    norm_num
  · rw [ex22_effPayoffField_eq_one]
    simp [pd22Payoff]
    norm_num

theorem pd22_effPotential_eq (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) :
    effFun (fun _ ↦ (0 : Fin 2)) (multilinearExt pd22Potential) xe =
      xe 0 ⟨1, by decide⟩ + xe 1 ⟨1, by decide⟩ - 1 := by
  have hmult : multilinearExt pd22Potential =
      GameTheory.multilinearPayoff (fun _ : Fin 2 ↦ pd22Potential) 0 :=
    funext fun w ↦ (multilinearPayoff_eq_multilinearExt (fun _ ↦ pd22Potential) 0 w).symm
  rw [hmult, ex22_effPayoff_eq, ex22EffPayoff_def]
  simp only [pd22Potential, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Rescaled Matching Pennies payoffs from `fig:RD-contours` (`App-RD.tex:204`). -/
def mp22Payoff : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ
  | 0, a => match a 0, a 1 with | 0, 0 => 3 | 0, 1 => -3 | 1, 0 => -3 | 1, 1 => 3
  | 1, a => match a 0, a 1 with | 0, 0 => -3 | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => -3

theorem mp22_isHarmonicGame : IsHarmonicGame mp22Payoff := by
  intro a
  obtain h0 | h0 := fin2_eq (a 0) <;> obtain h1 | h1 := fin2_eq (a 1) <;>
  · simp [Fin.sum_univ_two, mp22Payoff, h0, h1]

/-- Full potential game (`App-RD.tex:305`, following Sandholm Ch. 3.1): the full payoff field
`payoffField u` is the Euclidean gradient of some differentiable function `φ : Weights ι A → ℝ`. -/
def IsFullPotentialGame {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∃ φ : Weights ι A → ℝ, Differentiable ℝ φ ∧
    ∀ x : Weights ι A, ∀ i a, fderiv ℝ φ x (Pi.single i (Pi.single a 1)) = payoffField u x i a

theorem isFullPotentialGame_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsFullPotentialGame u ↔
      ∃ φ : Weights ι A → ℝ, Differentiable ℝ φ ∧
        ∀ x : Weights ι A, ∀ i a,
          fderiv ℝ φ x (Pi.single i (Pi.single a 1)) = payoffField u x i a :=
  Iff.rfl

/-- Every full potential game is an exact potential game (`App-RD.tex:305`). -/
theorem IsFullPotentialGame.exists_isExactPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} (h : IsFullPotentialGame u) :
    ∃ ψ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential u ψ := by
  obtain ⟨φ, hφ_diff, hφ⟩ := h
  refine ⟨fun a ↦ φ (fun j ↦ Pi.single (a j) 1), fun a i b ↦ ?_⟩
  let x₀ : Weights ι A := fun j ↦ Pi.single (a j) 1
  let v : Weights ι A := Pi.single i (Pi.single b 1) - Pi.single i (Pi.single (a i) 1)
  let γ : ℝ → Weights ι A := fun t ↦ x₀ + t • v
  have hγ1 : γ 1 = fun j ↦ Pi.single (Function.update a i b j) 1 := by
    ext j c
    by_cases hji : j = i
    · subst hji; simp [γ, x₀, v]
    · simp [γ, x₀, v, hji]
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ φ (γ s)) (u i (Function.update a i b) - u i a) t := by
    intro t
    have hpath := ((hasDerivAt_id t).smul_const v).const_add x₀
    rw [one_smul] at hpath
    have hφd := (hφ_diff (γ t)).hasFDerivAt.comp_hasDerivAt t hpath
    refine hφd.congr_deriv ?_
    simp only [v, map_sub, hφ (γ t) i b, hφ (γ t) i (a i)]
    have hpure (d : A i) : payoffField u (γ t) i d = u i (Function.update a i d) := by
      have hupd : Function.update (γ t) i (Pi.single d 1) =
          fun j ↦ Pi.single (Function.update a i d j) 1 := by
        ext j c
        by_cases hji : j = i
        · subst hji; simp
        · simp [γ, x₀, v, hji]
      rw [payoffField_apply, hupd, GameTheory.multilinearPayoff_pi_single]
    rw [hpure b, hpure (a i), Function.update_eq_self]
  let g : ℝ → ℝ := fun s ↦ φ (γ s) - (φ (γ 0) + s * (u i (Function.update a i b) - u i a))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin := ((hasDerivAt_id s).mul_const (u i (Function.update a i b) - u i a)).const_add
      (φ (γ 0))
    simpa only [g, id_eq, one_mul, sub_self] using (hderiv s).fun_sub hlin
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) 1 0
  have heq : φ (γ 1) - φ (γ 0) = u i (Function.update a i b) - u i a := by
    dsimp only [g] at hconst
    linarith
  have h1 : φ (fun j ↦ Pi.single (Function.update a i b j) 1) = φ (γ 1) := congrArg φ hγ1.symm
  have h0 : φ (fun j ↦ Pi.single (a j) 1) = φ (γ 0) := congrArg φ hγ0.symm
  dsimp only
  rw [h1, h0]
  exact heq.symm

private theorem pd22_payoffField_0_1 (y : Weights (Fin 2) (fun _ ↦ Fin 2)) :
    payoffField pd22Payoff y 0 1 = 3 * y 1 0 + y 1 1 := by
  rw [payoffField_eq_sum]
  have hsum : (∑ b : ∀ _ : Fin 2, Fin 2 with b 0 = 1,
      pd22Payoff 0 b * ∏ j ∈ Finset.univ.erase 0, y j (b j)) =
      pd22Payoff 0 ![1, 0] * y 1 0 + pd22Payoff 0 ![1, 1] * y 1 1 := by
    have heq : (Finset.univ.filter fun b : ∀ _ : Fin 2, Fin 2 ↦ b 0 = 1) =
        {![1, 0], ![1, 1]} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hb0
        obtain h1 | h1 := fin2_eq (b 1)
        · left; ext k; fin_cases k <;> simp [hb0, h1]
        · right; ext k; fin_cases k <;> simp [hb0, h1]
      · rintro (rfl | rfl) <;> rfl
    rw [heq, Finset.sum_pair (by decide)]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp [herase]
  rw [hsum]
  simp only [pd22Payoff, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem pd22_payoffField_1_0 (y : Weights (Fin 2) (fun _ ↦ Fin 2)) :
    payoffField pd22Payoff y 1 0 = 2 * y 0 0 := by
  rw [payoffField_eq_sum]
  have hsum : (∑ b : ∀ _ : Fin 2, Fin 2 with b 1 = 0,
      pd22Payoff 1 b * ∏ j ∈ Finset.univ.erase 1, y j (b j)) =
      pd22Payoff 1 ![0, 0] * y 0 0 + pd22Payoff 1 ![1, 0] * y 0 1 := by
    have heq : (Finset.univ.filter fun b : ∀ _ : Fin 2, Fin 2 ↦ b 1 = 0) =
        {![0, 0], ![1, 0]} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hb1
        obtain h0 | h0 := fin2_eq (b 0)
        · left; ext k; fin_cases k <;> simp [hb1, h0]
        · right; ext k; fin_cases k <;> simp [hb1, h0]
      · rintro (rfl | rfl) <;> rfl
    rw [heq, Finset.sum_pair (by decide)]
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp [herase]
  rw [hsum]
  simp only [pd22Payoff, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Local non-exactness of the full Prisoner's Dilemma payoff field (`App-RD.tex:330-334`):
$\partial_{y_0} v_{x_1} = 3 \ne 0 = \partial_{x_1} v_{y_0}$ rules out any Euclidean potential on
any nonempty open subset `U` of `Weights`. -/
theorem pd22_not_euclideanGradient_on_open
    {U : Set (Weights (Fin 2) (fun _ ↦ Fin 2))} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ∃ φ : Weights (Fin 2) (fun _ ↦ Fin 2) → ℝ, DifferentiableOn ℝ φ U ∧
      ∀ y ∈ U, ∀ i a,
        fderiv ℝ φ y (Pi.single i (Pi.single a 1)) = payoffField pd22Payoff y i a := by
  rintro ⟨φ, hφ_diff, hφ⟩
  obtain ⟨x, hxU⟩ := hne
  let e01 : Weights (Fin 2) (fun _ ↦ Fin 2) := Pi.single 0 (Pi.single 1 1)
  let e10 : Weights (Fin 2) (fun _ ↦ Fin 2) := Pi.single 1 (Pi.single 0 1)
  let p (i a : Fin 2) : Weights (Fin 2) (fun _ ↦ Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)
  let L : Weights (Fin 2) (fun _ ↦ Fin 2) → (Weights (Fin 2) (fun _ ↦ Fin 2) →L[ℝ] ℝ) :=
    fun y ↦ ∑ i : Fin 2, ∑ a : Fin 2, payoffField pd22Payoff y i a • p i a
  have hL_eq : ∀ y ∈ U, fderivWithin ℝ φ U y = L y := by
    intro y hy
    rw [(hφ_diff.differentiableAt (hU.mem_nhds hy)).fderivWithin (hU.uniqueDiffWithinAt hy)]
    ext v
    have hv : v = ∑ i : Fin 2, ∑ a : Fin 2, v i a • Pi.single i (Pi.single a (1 : ℝ)) := by
      ext j b
      fin_cases j <;> fin_cases b <;> simp [Fin.sum_univ_two]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, hφ y hy, L, sum_apply,
      smul_apply, p, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hL_cd : ContDiff ℝ 1 L := by
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun a _ ↦ ?_
    have hcomp : ContDiff ℝ 1 (fun y ↦ payoffField pd22Payoff y i a) :=
      (p i a).contDiff.comp (contDiff_payoffField pd22Payoff)
    exact hcomp.smul contDiff_const
  have hφ_cdOn : ContDiffOn ℝ 2 φ U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    exact ⟨hφ_diff, fun h ↦ False.elim (by simp at h), (hL_cd.contDiffOn (s := U)).congr hL_eq⟩
  have hsymm := (hφ_cdOn.contDiffAt (hU.mem_nhds hxU)).isSymmSndFDerivAt (le_of_eq (by simp))
    e01 e10
  have hφd1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := by
    have hfw : ContDiffAt ℝ 1 (fderivWithin ℝ φ U) x :=
      ((hL_cd.contDiffOn (s := U)).congr hL_eq).contDiffAt (hU.mem_nhds hxU)
    refine hfw.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact ((hφ_diff.differentiableAt (hU.mem_nhds hy)).fderivWithin
      (hU.uniqueDiffWithinAt hy)).symm
  have hd01 : HasFDerivAt (fun y ↦ payoffField pd22Payoff y 0 1)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y e01) x) x := by
    have hf01 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y e01) x :=
      (((ContinuousLinearMap.apply ℝ ℝ e01).contDiff.contDiffAt).comp x hφd1).differentiableAt
        one_ne_zero
    exact hf01.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ (hφ y hy 0 1).symm)
  have hd10 : HasFDerivAt (fun y ↦ payoffField pd22Payoff y 1 0)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y e10) x) x := by
    have hf10 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y e10) x :=
      (((ContinuousLinearMap.apply ℝ ℝ e10).contDiff.contDiffAt).comp x hφd1).differentiableAt
        one_ne_zero
    exact hf10.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ (hφ y hy 1 0).symm)
  have hp01 : HasFDerivAt (fun y ↦ payoffField pd22Payoff y 0 1)
      ((3 : ℝ) • p 1 0 + p 1 1) x := by
    rw [show (fun y ↦ payoffField pd22Payoff y 0 1) = fun y ↦ 3 * y 1 0 + y 1 1 from
      funext pd22_payoffField_0_1]
    exact (((p 1 0).hasFDerivAt (x := x)).const_mul 3).add (p 1 1).hasFDerivAt |>.congr_fderiv (by
      ext v; simp [p, smul_eq_mul])
  have hp10 : HasFDerivAt (fun y ↦ payoffField pd22Payoff y 1 0) ((2 : ℝ) • p 0 0) x := by
    rw [show (fun y ↦ payoffField pd22Payoff y 1 0) = fun y ↦ 2 * y 0 0 from
      funext pd22_payoffField_1_0]
    exact (((p 0 0).hasFDerivAt (x := x)).const_mul 2).congr_fderiv (by
      ext v; simp [p, smul_eq_mul])
  have h_dy0_vx1 : fderiv ℝ (fderiv ℝ φ) x e10 e01 = 3 := by
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ φ y e01) x e10 = fderiv ℝ (fderiv ℝ φ) x e10 e01 := by
      rw [fderiv_clm_apply (hφd1.differentiableAt one_ne_zero) (differentiableAt_const e01)]
      simp
    have he := congrArg (fun M : Weights (Fin 2) (fun _ ↦ Fin 2) →L[ℝ] ℝ ↦ M e10)
      (hd01.unique hp01)
    rw [hclm] at he
    simpa [e10, p, smul_eq_mul] using he
  have h_dx1_vy0 : fderiv ℝ (fderiv ℝ φ) x e01 e10 = 0 := by
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ φ y e10) x e01 = fderiv ℝ (fderiv ℝ φ) x e01 e10 := by
      rw [fderiv_clm_apply (hφd1.differentiableAt one_ne_zero) (differentiableAt_const e10)]
      simp
    have he := congrArg (fun M : Weights (Fin 2) (fun _ ↦ Fin 2) →L[ℝ] ℝ ↦ M e01)
      (hd10.unique hp10)
    rw [hclm] at he
    simpa [e01, p, smul_eq_mul] using he
  linarith [hsymm]

/-- Prisoner's Dilemma (`pd22Payoff`) is an exact potential game (`pd22_isExactPotential`)
whose effective payoff field is constant `(1, 1)`, yet it is NOT a full potential game
(`App-RD.tex:306-339`). -/
theorem pd22_not_isFullPotentialGame : ¬ IsFullPotentialGame pd22Payoff := by
  rintro ⟨φ, hφ_diff, hφ⟩
  exact pd22_not_euclideanGradient_on_open isOpen_univ Set.univ_nonempty
    ⟨φ, hφ_diff.differentiableOn, fun y _ ↦ hφ y⟩

end ExamplesAndCounterexamples

end Papers.arxiv_2405_07224

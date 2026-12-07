module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v3), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2410_11678.SpatialCalculus

/-!
# General $\mathrm{SO}(d)$-Covariant Gauss Laws and Cokernel Criterion

This module formalizes Section 2 (`eqs. (4)–(16)`, Proposition 1, and the
classification into non-fractonic, fractonic, and hyper-fractonic Gauss laws) of Erica Bertolini and
Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v3`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_11678.GaussKernel`, `IsSymmetricKernel`, `IsSOEquivariantGaussLaw`,
  `gaussLawOp`, `chargeMoment`, `rawChargeMoment`, `gaussLawMomentFluxField`: general
  $\mathrm{SO}(d)$-covariant Gauss law, multipole charge moments, and local boundary-flux vector
  field, together with `maxwellKernel` and `isSOEquivariantGaussLaw_maxwell`.
* `Papers.arxiv_2410_11678.symKroneckerDelta`, `symProdTensor`, `contractionMapZ`,
  `AnnihilatesImageZ`: representation-theoretic branching map
  $Z : R \otimes \square^{\odot(l-k)} \to S \otimes \square^{\odot l}$.
* `Papers.arxiv_2410_11678.chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux`,
  `prop_type_B_criterion_lt_domain`, `prop_type_B_criterion_ge_domain`,
  `prop_type_B_criterion_of_annihilatesImageZ_domain`, `prop_type_B_criterion_domain_iff`,
  `prop_type_B_criterion_lt`, `prop_type_B_criterion_ge`,
  `prop_type_B_criterion_of_annihilatesImageZ`, `prop_type_B_criterion_iff`: Proposition 1,
  both as local surface-flux conservation on bounded Lipschitz domains
  $U \subseteq \mathbb{R}^d$ (`eqs. (8)–(9)`) and on compactly supported $C^k$ fields, including
  necessity (`↔`) of `AnnihilatesImageZ Y P`.
* `Papers.arxiv_2410_11678.IsConservedMomentProjector`, `IsLocallyConservedMomentProjector`,
  `isLocallyConservedMomentProjector_iff_isConservedMomentProjector`, `IsNonFractonic`,
  `IsFractonic`, `IsHyperFractonic`, `gaussLaw_classification_trichotomy`: mutually exclusive and
  exhaustive threefold classification of Gauss laws.

## Source correspondence

* Section 2 (`forme-frattoniche2.tex`, lines 100–189): `eqs. (4), (6)–(16)`, Proposition 1, and the
  non-fractonic / fractonic / hyper-fractonic classification.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. General $\mathrm{SO}(d)$-covariant Gauss laws and multipole moments -/

/-- A rank-$k$ differential operator kernel $Y^{i_1 \dots i_k a}_A$ mapping an $n_R$-component
electric field $E^A$ to an $n_S$-component charge density $\rho^a$. -/
abbrev GaussKernel (d k nR nS : ℕ) : Type :=
  (Fin k → Fin d) → Fin nS → Fin nR → ℝ

/-- Symmetry of the differential kernel $Y^{i_1 \dots i_k a}_A$ under permutations of the
spatial derivative indices $(i_1, \dots, i_k)$. -/
def IsSymmetricKernel {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d) (a : Fin nS) (A : Fin nR),
    Y (idx ∘ σ) a A = Y idx a A

theorem isSymmetricKernel_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS} :
    IsSymmetricKernel Y ↔
      ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d) (a : Fin nS) (A : Fin nR),
        Y (idx ∘ σ) a A = Y idx a A := by
  unfold IsSymmetricKernel; rfl

/-- Action of the general Gauss law operator
$(D_Y E)^a(x) = Y^{i_1 \dots i_k a}_A \partial_{i_1} \dots \partial_{i_k} E^A(x)$. -/
noncomputable def gaussLawOp {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (E : Space d → Fin nR → ℝ) (x : Space d) (a : Fin nS) : ℝ :=
  ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
    Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x

theorem gaussLawOp_def {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (E : Space d → Fin nR → ℝ) :
    gaussLawOp Y E = fun x a ↦
      ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x := by
  unfold gaussLawOp; rfl

@[simp]
theorem gaussLawOp_apply {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (E : Space d → Fin nR → ℝ) (x : Space d) (a : Fin nS) :
    gaussLawOp Y E x a =
      ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x := by
  unfold gaussLawOp; rfl

/-- $\mathrm{SO}(d)$-equivariance of a Gauss law operator $Y : \square^{\odot k} \otimes R \to S$
on $C^k$ electric fields. -/
def IsSOEquivariantGaussLaw {d k nR nS : ℕ}
    (ρR : Representation ℝ (SO d) (Fin nR → ℝ))
    (ρS : Representation ℝ (SO d) (Fin nS → ℝ))
    (Y : GaussKernel d k nR nS) : Prop :=
  ∀ (g : SO d) (E : Space d → Fin nR → ℝ),
    (∀ A : Fin nR, ContDiff ℝ k (fun y ↦ E y A)) →
    ∀ (x : Space d) (a : Fin nS),
      gaussLawOp Y
        (fun y ↦ ρR g (E (((star g.1 : unitary (Space d →L[ℝ] Space d)).1) y))) x a =
      ρS g
        (fun b ↦ gaussLawOp Y E (((star g.1 : unitary (Space d →L[ℝ] Space d)).1) x) b) a

theorem isSOEquivariantGaussLaw_iff {d k nR nS : ℕ}
    {ρR : Representation ℝ (SO d) (Fin nR → ℝ)}
    {ρS : Representation ℝ (SO d) (Fin nS → ℝ)}
    {Y : GaussKernel d k nR nS} :
    IsSOEquivariantGaussLaw ρR ρS Y ↔
      ∀ (g : SO d) (E : Space d → Fin nR → ℝ),
        (∀ A : Fin nR, ContDiff ℝ k (fun y ↦ E y A)) →
        ∀ (x : Space d) (a : Fin nS),
          gaussLawOp Y
            (fun y ↦ ρR g (E (((star g.1 : unitary (Space d →L[ℝ] Space d)).1) y))) x a =
          ρS g
            (fun b ↦ gaussLawOp Y E (((star g.1 : unitary (Space d →L[ℝ] Space d)).1) x) b) a := by
  unfold IsSOEquivariantGaussLaw; rfl

/-- Coordinate model of the defining $\mathrm{SO}(d)$-representation on `Fin d → ℝ`, transported
from `definingRep d` via `WithLp.linearEquiv 2 ℝ (Fin d → ℝ)`. -/
noncomputable def coordDefiningRep (d : ℕ) : Representation ℝ (SO d) (Fin d → ℝ) where
  toFun g :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
      ((definingRep d g).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap)
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [definingRep_apply]

@[simp]
theorem coordDefiningRep_apply (d : ℕ) (g : SO d) (v : Fin d → ℝ) (i : Fin d) :
    coordDefiningRep d g v i = ((g.1 : Space d →L[ℝ] Space d) (WithLp.toLp 2 v)).ofLp i := by
  unfold coordDefiningRep
  rfl

/-- Ordinary Maxwell divergence kernel $Y^i_A = \delta^i_A$ mapping a vector electric field to a
scalar charge density via $\partial_i E^i = \rho$. -/
def maxwellKernel (d : ℕ) : GaussKernel d 1 d 1 :=
  fun idx _ A ↦ if idx 0 = A then 1 else 0

@[simp]
theorem maxwellKernel_apply (d : ℕ) (idx : Fin 1 → Fin d) (a : Fin 1) (A : Fin d) :
    maxwellKernel d idx a A = if idx 0 = A then 1 else 0 := by
  unfold maxwellKernel; rfl

/-- The Maxwell Gauss law $\partial_i E^i = \rho$ (`maxwellKernel d`) is
$\mathrm{SO}(d)$-equivariant from the defining vector representation $\square$ to the trivial
singlet representation $\mathbf{1}$. -/
theorem isSOEquivariantGaussLaw_maxwell (d : ℕ) :
    IsSOEquivariantGaussLaw (coordDefiningRep d)
      (Representation.trivial ℝ (SO d) (Fin 1 → ℝ)) (maxwellKernel d) := by
  rw [isSOEquivariantGaussLaw_iff]
  intro g E hE x a
  let U : Space d →L[ℝ] Space d := (g.1 : Space d →L[ℝ] Space d)
  let Uinv : Space d →L[ℝ] Space d := (star g.1 : unitary (Space d →L[ℝ] Space d)).1
  have hofLp_inner : ∀ (w : Space d) (i : Fin d),
      w.ofLp i = @inner ℝ (Space d) _ (EuclideanSpace.single i 1) w := by
    intro w i
    simp [EuclideanSpace.inner_single_left]
  have htoLp_sum : ∀ v : Fin d → ℝ,
      WithLp.toLp 2 v = ∑ B : Fin d, v B • EuclideanSpace.single B (1 : ℝ) := by
    intro v
    ext k
    suffices v k = ∑ B : Fin d, v B * (Pi.single B (1 : ℝ) : Fin d → ℝ) k by
      simpa [EuclideanSpace.single]
    rw [Fintype.sum_eq_single k (fun B hB ↦ by rw [Pi.single_eq_of_ne hB.symm, mul_zero])]
    simp
  have hrot_comp : ∀ (A : Fin d) (y : Space d),
      coordDefiningRep d g (E (Uinv y)) A =
        ∑ B : Fin d,
          @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) *
            E (Uinv y) B := by
    intro A y
    rw [coordDefiningRep_apply, hofLp_inner, htoLp_sum (E (Uinv y)), map_sum, inner_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, inner_smul_right, mul_comm]
  simp only [gaussLawOp_apply, maxwellKernel_apply, Representation.trivial_apply]
  have hidx_sum : ∀ (A : Fin d) (f : Space d → ℝ) (z : Space d),
      (∑ idx : Fin 1 → Fin d,
          (if idx 0 = A then (1 : ℝ) else 0) * iteratedPartial d idx f z) =
        partialDeriv d A f z := by
    intro A f z
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ A)]
    · simp [iteratedPartial_succ, iteratedPartial_zero]
    · intro idx _ hne
      have h0 : idx 0 ≠ A := fun h ↦ hne (funext fun r ↦ by fin_cases r; exact h)
      simp [h0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hidx_sum]
  have hderiv_A : ∀ A : Fin d,
      partialDeriv d A (fun y ↦ coordDefiningRep d g (E (Uinv y)) A) x =
        ∑ B : Fin d,
          @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) *
            (fderiv ℝ (fun z ↦ E z B) (Uinv x)) (Uinv (EuclideanSpace.single A 1)) := by
    intro A
    have hfun : (fun y ↦ coordDefiningRep d g (E (Uinv y)) A) =
        fun y : Space d ↦ ∑ B : Fin d,
          @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) *
            E (Uinv y) B := by
      ext y; simp [hrot_comp]
    rw [partialDeriv_apply, hfun]
    have hdiff_B : ∀ B : Fin d,
        DifferentiableAt ℝ
          (fun y : Space d ↦
            @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) *
              E (Uinv y) B) x := by
      intro B
      have hcomp_diff : DifferentiableAt ℝ (fun y : Space d ↦ E (Uinv y) B) x :=
        ((hE B).differentiable one_ne_zero (Uinv x)).comp x Uinv.differentiableAt
      exact hcomp_diff.const_mul _
    rw [fderiv_fun_sum fun B _ ↦ hdiff_B B, sum_apply]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hcomp_diff : DifferentiableAt ℝ (fun y : Space d ↦ E (Uinv y) B) x :=
      ((hE B).differentiable one_ne_zero (Uinv x)).comp x Uinv.differentiableAt
    rw [fderiv_const_mul hcomp_diff, smul_apply, smul_eq_mul]
    congr 1
    have hchain :
        fderiv ℝ ((fun z : Space d ↦ E z B) ∘ Uinv) x =
          (fderiv ℝ (fun z ↦ E z B) (Uinv x)).comp (fderiv ℝ Uinv x) :=
      fderiv_comp x ((hE B).differentiable one_ne_zero (Uinv x)) Uinv.differentiableAt
    change (fderiv ℝ ((fun z : Space d ↦ E z B) ∘ Uinv) x) (EuclideanSpace.single A 1) = _
    rw [hchain, ContinuousLinearMap.comp_apply, Uinv.fderiv]
  change (∑ A : Fin d, partialDeriv d A (fun y ↦ coordDefiningRep d g (E (Uinv y)) A) x) =
    ∑ A : Fin d, partialDeriv d A (fun y ↦ E y A) (Uinv x)
  simp_rw [hderiv_A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hlin :
      (∑ A : Fin d,
        @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) *
          (fderiv ℝ (fun z ↦ E z B) (Uinv x)) (Uinv (EuclideanSpace.single A 1))) =
      (fderiv ℝ (fun z ↦ E z B) (Uinv x))
        (Uinv (∑ A : Fin d,
          @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) •
            EuclideanSpace.single A (1 : ℝ))) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hlin]
  have hparseval :
      (∑ A : Fin d,
        @inner ℝ (Space d) _ (EuclideanSpace.single A 1) (U (EuclideanSpace.single B 1)) •
          EuclideanSpace.single A (1 : ℝ)) =
      U (EuclideanSpace.single B 1) := by
    simp_rw [← hofLp_inner]
    exact (htoLp_sum (U (EuclideanSpace.single B 1)).ofLp).symm
  have hUinvU_B : Uinv (U (EuclideanSpace.single B 1)) = EuclideanSpace.single B 1 := by
    have h1 := ContinuousLinearMap.ext_iff.1
      (show Uinv.comp U = ContinuousLinearMap.id ℝ (Space d) from
        Subtype.ext_iff.1 (Unitary.star_mul_self g.1)) (EuclideanSpace.single B 1)
    simpa using h1
  rw [hparseval, hUinvU_B, partialDeriv_apply]

/-- Multipole charge moment on a spatial domain $U \subseteq \mathbb{R}^d$ contracted with a
tensor projector $P^\alpha_{j_1 \dots j_l a}$:
$$Q^\alpha = P^\alpha_{j_1 \dots j_l a} \int_U d^d x \, x^{j_1} \dots x^{j_l} \rho^a(x).$$ -/
noncomputable def chargeMoment {d l nS : ℕ} (U : Set (Space d))
    (P : (Fin l → Fin d) → Fin nS → ℝ) (ρ : Space d → Fin nS → ℝ) : ℝ :=
  ∑ a : Fin nS, ∑ j : Fin l → Fin d,
    P j a * ∫ x in U, coordMonomial j x * ρ x a

@[simp]
theorem chargeMoment_apply {d l nS : ℕ} (U : Set (Space d))
    (P : (Fin l → Fin d) → Fin nS → ℝ) (ρ : Space d → Fin nS → ℝ) :
    chargeMoment U P ρ =
      ∑ a : Fin nS, ∑ j : Fin l → Fin d,
        P j a * ∫ x in U, coordMonomial j x * ρ x a := by
  unfold chargeMoment; rfl

/-- Unprojected degree-$l$ coordinate moment $\int_U d^d x \, x^{j_1} \dots x^{j_l} \rho^a(x)$. -/
noncomputable def rawChargeMoment {d l nS : ℕ} (U : Set (Space d))
    (ρ : Space d → Fin nS → ℝ) (j : Fin l → Fin d) (a : Fin nS) : ℝ :=
  ∫ x in U, coordMonomial j x * ρ x a

@[simp]
theorem rawChargeMoment_apply {d l nS : ℕ} (U : Set (Space d))
    (ρ : Space d → Fin nS → ℝ) (j : Fin l → Fin d) (a : Fin nS) :
    rawChargeMoment U ρ j a = ∫ x in U, coordMonomial j x * ρ x a := by
  unfold rawChargeMoment; rfl

/-- Local boundary-flux vector field $\Phi_{Y,P}(E) : \mathbb{R}^d \to \mathbb{R}^d$ for a
projected degree-$l$ multipole moment under Gauss-law kernel $Y$. -/
noncomputable def gaussLawMomentFluxField {d k l nR nS : ℕ}
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ) (x : Space d) : Space d :=
  ∑ a : Fin nS, ∑ j : Fin l → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
    (P j a * Y idx a A) •
      ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A) x

@[simp]
theorem gaussLawMomentFluxField_apply {d k l nR nS : ℕ}
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ) (x : Space d) :
    gaussLawMomentFluxField Y P E x =
      ∑ a : Fin nS, ∑ j : Fin l → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        (P j a * Y idx a A) •
          ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A) x := by
  unfold gaussLawMomentFluxField; rfl

/-! ### 2. Branching map $Z$ and Proposition 1 -/

/-- Totally symmetric Kronecker delta $\delta^{(j_1}_{(i_1} \dots \delta^{j_k)}_{i_k)}$. -/
noncomputable def symKroneckerDelta (d k : ℕ) (idx j : Fin k → Fin d) : ℝ :=
  ((Nat.factorial k : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, if idx r = j (σ r) then (1 : ℝ) else 0

@[simp]
theorem symKroneckerDelta_apply (d k : ℕ) (idx j : Fin k → Fin d) :
    symKroneckerDelta d k idx j =
      ((Nat.factorial k : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, if idx r = j (σ r) then (1 : ℝ) else 0 := by
  unfold symKroneckerDelta; rfl

/-- Total symmetrization product $\square^{\odot k} \otimes \square^{\odot m} \to
\square^{\odot(k+m)}$. -/
noncomputable def symProdTensor {d k m : ℕ} (T₁ : Tensor d k) (T₂ : Tensor d m) :
    Tensor d (k + m) :=
  symmetrize (fun idx : Fin (k + m) → Fin d ↦
    T₁ (fun r : Fin k ↦ idx (Fin.castAdd m r)) *
      T₂ (fun s : Fin m ↦ idx (Fin.natAdd k s)))

@[simp]
theorem symProdTensor_apply {d k m : ℕ} (T₁ : Tensor d k) (T₂ : Tensor d m)
    (j : Fin (k + m) → Fin d) :
    symProdTensor T₁ T₂ j =
      ((Nat.factorial (k + m) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (k + m)),
          T₁ (fun r : Fin k ↦ (j ∘ σ) (Fin.castAdd m r)) *
            T₂ (fun s : Fin m ↦ (j ∘ σ) (Fin.natAdd k s)) := by
  unfold symProdTensor
  rw [symmetrize_apply]

/-- Permuting the second tensor argument of `symProdTensor` leaves the symmetrized product
unchanged. -/
theorem symProdTensor_comp_right {d k m : ℕ} (T₁ : Tensor d k) (T₂ : Tensor d m)
    (τ : Equiv.Perm (Fin m)) :
    symProdTensor T₁ (fun u ↦ T₂ (u ∘ τ)) = symProdTensor T₁ T₂ := by
  ext j
  simp only [symProdTensor_apply, Function.comp_apply]
  congr 1
  let τ' : Equiv.Perm (Fin (k + m)) :=
    Equiv.permCongr finSumFinEquiv ((Equiv.refl (Fin k)).sumCongr τ)
  refine Fintype.sum_equiv (Equiv.mulRight τ') _ _ fun σ ↦ ?_
  have hc : ∀ r : Fin k, (σ * τ') (Fin.castAdd m r) = σ (Fin.castAdd m r) := by
    intro r
    change σ (τ' (Fin.castAdd m r)) = _
    congr 1
    simp [τ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have hn : ∀ s : Fin m, (σ * τ') (Fin.natAdd k s) = σ (Fin.natAdd k (τ s)) := by
    intro s
    change σ (τ' (Fin.natAdd k s)) = _
    congr 1
    simp [τ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  change (T₁ fun r ↦ j (σ (Fin.castAdd m r))) * T₂ (fun s ↦ j (σ (Fin.natAdd k (τ s)))) =
    (T₁ fun r ↦ j ((σ * τ') (Fin.castAdd m r))) * T₂ (fun s ↦ j ((σ * τ') (Fin.natAdd k s)))
  simp only [hc, hn]

/-- Representation-theoretic branching map
$$Z : R \otimes \square^{\odot(l - k)} \to S \otimes \square^{\odot l}$$
for $l = k + m \ge k$, sending $(v_A, W_{j_{k+1}\dots j_l})$ to
$Y^{i_1 \dots i_k a}_A \delta^{(j_1}_{(i_1}\dots\delta^{j_k)}_{i_k)} W^{j_{k+1}\dots j_l)}$. -/
noncomputable def contractionMapZ {d k m nR nS : ℕ} (Y : GaussKernel d k nR nS) :
    ((Fin nR → ℝ) × Tensor d m) → (Fin nS × (Fin (k + m) → Fin d) → ℝ) :=
  fun ⟨v, W⟩ ⟨a, j⟩ ↦
    ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
      Y idx a A * v A *
        symProdTensor (symKroneckerDelta d k idx) W j

@[simp]
theorem contractionMapZ_apply {d k m nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (v : Fin nR → ℝ) (W : Tensor d m) (a : Fin nS) (j : Fin (k + m) → Fin d) :
    contractionMapZ Y (v, W) (a, j) =
      ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        Y idx a A * v A * symProdTensor (symKroneckerDelta d k idx) W j := by
  unfold contractionMapZ; rfl

/-- A projector $P : S \otimes \square^{\odot l} \to \mathbb{R}$ annihilates the image of $Z$
(i.e. factors through $\mathrm{coker}(Z)$). -/
def AnnihilatesImageZ {d k m nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ) : Prop :=
  ∀ (v : Fin nR → ℝ) (W : Tensor d m),
    (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
      P j a * contractionMapZ Y (v, W) (a, j)) = 0

theorem annihilatesImageZ_iff {d k m nR nS : ℕ} {Y : GaussKernel d k nR nS}
    {P : (Fin (k + m) → Fin d) → Fin nS → ℝ} :
    AnnihilatesImageZ Y P ↔
      ∀ (v : Fin nR → ℝ) (W : Tensor d m),
        (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
          P j a * contractionMapZ Y (v, W) (a, j)) = 0 := by
  unfold AnnihilatesImageZ; rfl

private lemma pderiv_prod_finset_poly {d ι : Type*} [DecidableEq ι]
    (i : d) (s : Finset ι) (f : ι → MvPolynomial d ℝ) :
    MvPolynomial.pderiv i (∏ r ∈ s, f r) =
      ∑ r ∈ s, (∏ x ∈ s.erase r, f x) * MvPolynomial.pderiv i (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : a ≠ r := (ne_of_mem_of_not_mem hr ha).symm
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring

private lemma pderiv_prod_X {d m : ℕ} (a : Fin d) (f : Fin (m + 1) → Fin d) :
    MvPolynomial.pderiv a (∏ s : Fin (m + 1), MvPolynomial.X (R := ℝ) (f s)) =
      ∑ u : Fin (m + 1),
        (if a = f u then (1 : MvPolynomial (Fin d) ℝ) else 0) *
          ∏ s' : Fin m, MvPolynomial.X (R := ℝ) (f (u.succAbove s')) := by
  rw [pderiv_prod_finset_poly]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hprod_eq :
      ∏ x ∈ Finset.univ.erase u, MvPolynomial.X (R := ℝ) (f x) =
        ∏ s' : Fin m, MvPolynomial.X (R := ℝ) (f (u.succAbove s')) := by
    have hmul :=
      Finset.mul_prod_erase Finset.univ (fun x : Fin (m + 1) ↦ MvPolynomial.X (R := ℝ) (f x))
        (Finset.mem_univ u)
    rw [Fin.prod_univ_succAbove _ u] at hmul
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (f u)) hmul
  rw [hprod_eq, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : a = f u
  · simp [h]
  · simp [h, Ne.symm h]

private noncomputable def unitSumFinEquiv {m : ℕ} (u : Fin (m + 1)) : Unit ⊕ Fin m ≃ Fin (m + 1) :=
  Equiv.ofBijective
    (Sum.elim (fun _ ↦ u) u.succAbove)
    ⟨fun a b hab ↦ by
      rcases a with ⟨⟩ | sa <;> rcases b with ⟨⟩ | sb
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne u sb)
      · exact absurd hab (Fin.succAbove_ne u sa)
      · exact congrArg Sum.inr (Fin.succAbove_right_injective hab),
     fun x ↦ by
      by_cases hx : x = u
      · exact ⟨Sum.inl (), hx.symm⟩
      · rcases Fin.exists_succAbove_eq hx with ⟨s, rfl⟩
        exact ⟨Sum.inr s, rfl⟩⟩

private noncomputable def insertIndexEquiv (k m : ℕ) (u : Fin (m + 1)) :
    Fin ((k + 1) + m) ≃ Fin (k + (m + 1)) :=
  (finSumFinEquiv (m := k + 1) (n := m)).symm.trans <|
    (((finCongr (Nat.add_comm k 1)).trans (finSumFinEquiv (m := 1) (n := k)).symm).sumCongr
      (Equiv.refl (Fin m))).trans <|
      ((finOneEquiv.sumCongr (Equiv.refl (Fin k))).sumCongr (Equiv.refl (Fin m))).trans <|
        ((Equiv.sumComm Unit (Fin k)).sumCongr (Equiv.refl (Fin m))).trans <|
          (Equiv.sumAssoc (Fin k) Unit (Fin m)).trans <|
            ((Equiv.refl (Fin k)).sumCongr (unitSumFinEquiv u)).trans
              (finSumFinEquiv (m := k) (n := m + 1))

private lemma insertIndexEquiv_castAdd_zero (k m : ℕ) (u : Fin (m + 1)) :
    insertIndexEquiv k m u (Fin.castAdd m 0) = Fin.natAdd k u := by
  dsimp [insertIndexEquiv, unitSumFinEquiv]
  rw [finSumFinEquiv_symm_apply_castAdd]
  have h0 : finCongr (Nat.add_comm k 1) 0 = Fin.castAdd k (0 : Fin 1) := by
    ext; rfl
  simp [h0, finSumFinEquiv_symm_apply_castAdd]
  rfl

private lemma insertIndexEquiv_castAdd_succ (k m : ℕ) (u : Fin (m + 1)) (r : Fin k) :
    insertIndexEquiv k m u (Fin.castAdd m r.succ) = Fin.castAdd (m + 1) r := by
  dsimp [insertIndexEquiv]
  rw [finSumFinEquiv_symm_apply_castAdd]
  have hr : finCongr (Nat.add_comm k 1) r.succ = Fin.natAdd 1 r := by
    ext; simp [Nat.add_comm]
  simp [hr, finSumFinEquiv_symm_apply_natAdd]

private lemma insertIndexEquiv_natAdd (k m : ℕ) (u : Fin (m + 1)) (s : Fin m) :
    insertIndexEquiv k m u (Fin.natAdd (k + 1) s) = Fin.natAdd k (u.succAbove s) := by
  dsimp [insertIndexEquiv, unitSumFinEquiv]
  rw [finSumFinEquiv_symm_apply_natAdd]
  exact rfl

private theorem foldr_pderiv_prod_X_eq_perm_sum {d m : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (j : Fin (k + m) → Fin d),
      (List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
          (∏ r : Fin (k + m), MvPolynomial.X (R := ℝ) (j r)) =
        MvPolynomial.C (((Nat.factorial m : ℝ))⁻¹) *
          ∑ σ : Equiv.Perm (Fin (k + m)),
            MvPolynomial.C
              (∏ r : Fin k, if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
              (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd k s))))
  | 0, _, j => by
    simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty,
      map_one, one_mul]
    let e0 : Fin m ≃ Fin (0 + m) := finCongr (Nat.zero_add m).symm
    have hterm : ∀ σ : Equiv.Perm (Fin (0 + m)),
        (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd 0 s)))) =
          ∏ w : Fin (0 + m), MvPolynomial.X (R := ℝ) (j w) := by
      intro σ
      have heq1 :
          (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd 0 s)))) =
            ∏ w : Fin (0 + m), MvPolynomial.X (R := ℝ) (j (σ w)) :=
        Fintype.prod_equiv e0 _ _ fun s ↦ by
          congr 2; ext; simp [e0]
      exact heq1.trans (Fintype.prod_equiv σ _ _ fun _ ↦ rfl)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, Nat.zero_add]
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    rw [← MvPolynomial.C_eq_natCast, ← mul_assoc, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ hfac, MvPolynomial.C_1, one_mul]
  | k + 1, idx, j => by
    let e : Fin (k + (m + 1)) ≃ Fin ((k + 1) + m) := finCongr (by omega)
    let j' : Fin (k + (m + 1)) → Fin d := j ∘ e
    have hprod_eq :
        (∏ r : Fin ((k + 1) + m), MvPolynomial.X (R := ℝ) (j r)) =
          ∏ r : Fin (k + (m + 1)), MvPolynomial.X (R := ℝ) (j' r) :=
      (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
    rw [List.ofFn_succ, List.foldr_cons, hprod_eq,
      foldr_pderiv_prod_X_eq_perm_sum (fun r : Fin k ↦ idx r.succ) j',
      MvPolynomial.pderiv_C_mul, map_sum]
    have hterm_τ : ∀ τ : Equiv.Perm (Fin (k + (m + 1))),
        MvPolynomial.pderiv (idx 0)
            (MvPolynomial.C
                (∏ r : Fin k,
                  if idx r.succ = j' (τ (Fin.castAdd (m + 1) r)) then (1 : ℝ) else 0) *
              ∏ s : Fin (m + 1), MvPolynomial.X (R := ℝ) (j' (τ (Fin.natAdd k s)))) =
          ∑ u : Fin (m + 1),
            MvPolynomial.C
                (∏ r : Fin k,
                  if idx r.succ = j' (τ (Fin.castAdd (m + 1) r)) then (1 : ℝ) else 0) *
              ((if idx 0 = j' (τ (Fin.natAdd k u)) then (1 : MvPolynomial (Fin d) ℝ) else 0) *
                ∏ s' : Fin m,
                  MvPolynomial.X (R := ℝ) (j' (τ (Fin.natAdd k (u.succAbove s'))))) := by
      intro τ
      rw [MvPolynomial.pderiv_C_mul, pderiv_prod_X, Finset.mul_sum]
    simp_rw [hterm_τ]
    rw [Finset.sum_comm]
    have hu_sum : ∀ u : Fin (m + 1),
        (∑ τ : Equiv.Perm (Fin (k + (m + 1))),
          MvPolynomial.C
              (∏ r : Fin k, if idx r.succ = j' (τ (Fin.castAdd (m + 1) r)) then (1 : ℝ) else 0) *
            ((if idx 0 = j' (τ (Fin.natAdd k u)) then (1 : MvPolynomial (Fin d) ℝ) else 0) *
              ∏ s' : Fin m, MvPolynomial.X (R := ℝ) (j' (τ (Fin.natAdd k (u.succAbove s')))))) =
        ∑ σ : Equiv.Perm (Fin ((k + 1) + m)),
          MvPolynomial.C
              (∏ r : Fin (k + 1), if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
            (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd (k + 1) s)))) := by
      intro u
      let conjU : Equiv.Perm (Fin (k + (m + 1))) ≃ Equiv.Perm (Fin ((k + 1) + m)) :=
        { toFun := fun τ ↦ (insertIndexEquiv k m u).trans (τ.trans e)
          invFun := fun σ ↦ (insertIndexEquiv k m u).symm.trans (σ.trans e.symm)
          left_inv := fun τ ↦ by ext x; simp
          right_inv := fun σ ↦ by ext x; simp }
      refine Fintype.sum_equiv conjU _ _ fun τ ↦ ?_
      rw [Fin.prod_univ_succ (n := k), map_mul]
      simp only [conjU, j', Equiv.coe_fn_mk, Equiv.trans_apply, Function.comp_apply,
        insertIndexEquiv_castAdd_zero, insertIndexEquiv_castAdd_succ, insertIndexEquiv_natAdd]
      by_cases h0 : idx 0 = j (e (τ (Fin.natAdd k u)))
      · simp [h0]
      · simp [h0]
    simp_rw [hu_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← MvPolynomial.C_eq_natCast, Nat.factorial_succ, Nat.cast_mul, mul_inv, MvPolynomial.C_mul]
    rw [← mul_assoc, mul_comm (MvPolynomial.C (((m + 1 : ℕ) : ℝ))⁻¹),
      mul_assoc (MvPolynomial.C (((Nat.factorial m : ℝ))⁻¹)),
      ← MvPolynomial.C_mul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0),
      MvPolynomial.C_1, mul_one]

/-- Permutation-sum formula for iterated derivatives of coordinate monomials:
$$\partial_{i_1}\dots\partial_{i_k}(x^{j_1}\dots x^{j_{k+m}})
  = \frac{1}{m!} \sum_{\sigma \in S_{k+m}}
      \left(\prod_{r=0}^{k-1} \delta_{i_r, j_{\sigma(r)}}\right)
      \prod_{s=0}^{m-1} x^{j_{\sigma(k+s)}}.$$ -/
theorem iteratedPartial_coordMonomial_eq_perm_sum {d m k : ℕ}
    (idx : Fin k → Fin d) (j : Fin (k + m) → Fin d) (x : Space d) :
    iteratedPartial d idx (coordMonomial j) x =
      ((Nat.factorial m : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (k + m)),
          (∏ r : Fin k, if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
            (∏ s : Fin m, x.ofLp (j (σ (Fin.natAdd k s)))) := by
  rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField,
    foldr_pderiv_prod_X_eq_perm_sum]
  simp [polyToField_apply, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma sum_mul_comp_perm {d n : ℕ} {P : Tensor d n} (hP : P ∈ symTensor d n)
    (F : Tensor d n) (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n → Fin d, P j * F (j ∘ σ)) = ∑ j : Fin n → Fin d, P j * F j := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
  exact congrArg (· * F (j ∘ σ)) (hP σ j).symm

/-- Contracting a symmetric projector $P \in \square^{\odot(k+m)}$ against `symProdTensor` of
`symKroneckerDelta` and $x^{\otimes m}$ equals $\frac{m!}{(k+m)!}$ times the contraction of $P$
with $\partial_{i_1}\dots\partial_{i_k}(x^{j_1}\dots x^{j_{k+m}})$. -/
theorem sum_symProdTensor_symKroneckerDelta_coordMonomial {d k m : ℕ}
    (P : Tensor d (k + m)) (hP : P ∈ symTensor d (k + m))
    (idx : Fin k → Fin d) (x : Space d) :
    (∑ j : Fin (k + m) → Fin d,
      P j *
        symProdTensor (symKroneckerDelta d k idx)
          (fun u : Fin m → Fin d ↦ coordMonomial u x) j) =
    ((Nat.factorial m : ℝ) / (Nat.factorial (k + m) : ℝ)) *
      ∑ j : Fin (k + m) → Fin d, P j * iteratedPartial d idx (coordMonomial j) x := by
  let F : Tensor d (k + m) := fun j ↦
    symKroneckerDelta d k idx (fun r : Fin k ↦ j (Fin.castAdd m r)) *
      coordMonomial (fun s : Fin m ↦ j (Fin.natAdd k s)) x
  let G : Tensor d (k + m) := fun j ↦
    (∏ r : Fin k, if idx r = j (Fin.castAdd m r) then (1 : ℝ) else 0) *
      (∏ s : Fin m, x.ofLp (j (Fin.natAdd k s)))
  have hfac_km : (Nat.factorial (k + m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + m))
  have hfac_k : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hfac_m : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hsym_drop :
      (∑ j : Fin (k + m) → Fin d,
        P j * symProdTensor (symKroneckerDelta d k idx)
          (fun u : Fin m → Fin d ↦ coordMonomial u x) j) =
      ∑ j : Fin (k + m) → Fin d, P j * F j := by
    simp only [symProdTensor_apply]
    change (∑ j : Fin (k + m) → Fin d,
        P j * (((Nat.factorial (k + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (k + m)), F (j ∘ σ))) = _
    have h1 : ∀ j : Fin (k + m) → Fin d,
        P j * (((Nat.factorial (k + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (k + m)), F (j ∘ σ)) =
          ((Nat.factorial (k + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (k + m)), P j * F (j ∘ σ) :=
      fun j ↦ by rw [← mul_assoc, mul_comm (P j), mul_assoc, Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hσ_each : ∀ σ : Equiv.Perm (Fin (k + m)),
        (∑ j : Fin (k + m) → Fin d, P j * F (j ∘ σ)) = ∑ j : Fin (k + m) → Fin d, P j * F j :=
      fun σ ↦ sum_mul_comp_perm hP F σ
    simp_rw [hσ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_km, one_mul]
  have hρ_drop : (∑ j : Fin (k + m) → Fin d, P j * F j) = ∑ j, P j * G j := by
    have h2 : ∀ j : Fin (k + m) → Fin d,
        P j * F j = ((Nat.factorial k : ℝ))⁻¹ * ∑ ρ : Equiv.Perm (Fin k),
          P j * G (j ∘ Equiv.permCongr finSumFinEquiv (ρ.sumCongr (Equiv.refl (Fin m)))) := by
      intro j
      simp only [F, G, symKroneckerDelta_apply, coordMonomial_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hρ_each : ∀ ρ : Equiv.Perm (Fin k),
        (∑ j : Fin (k + m) → Fin d,
          P j * G (j ∘ Equiv.permCongr finSumFinEquiv (ρ.sumCongr (Equiv.refl (Fin m))))) =
        ∑ j : Fin (k + m) → Fin d, P j * G j := fun ρ ↦ sum_mul_comp_perm hP G _
    simp_rw [hρ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_k, one_mul]
  have hσ_avg :
      (∑ j : Fin (k + m) → Fin d, P j * G j) =
      ((Nat.factorial (k + m) : ℝ))⁻¹ *
        ∑ j : Fin (k + m) → Fin d, P j * ∑ σ : Equiv.Perm (Fin (k + m)), G (j ∘ σ) := by
    symm
    have hPσ : ∀ j : Fin (k + m) → Fin d,
        P j * ∑ σ : Equiv.Perm (Fin (k + m)), G (j ∘ σ) =
          ∑ σ : Equiv.Perm (Fin (k + m)), P j * G (j ∘ σ) := fun j ↦ Finset.mul_sum ..
    simp_rw [hPσ]
    rw [Finset.sum_comm]
    have hσ_each : ∀ σ : Equiv.Perm (Fin (k + m)),
        (∑ j : Fin (k + m) → Fin d, P j * G (j ∘ σ)) = ∑ j : Fin (k + m) → Fin d, P j * G j :=
      fun σ ↦ sum_mul_comp_perm hP G σ
    simp_rw [hσ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_km, one_mul]
  rw [hsym_drop, hρ_drop, hσ_avg]
  simp_rw [iteratedPartial_coordMonomial_eq_perm_sum idx _ x, G, Function.comp_apply,
    ← mul_assoc, mul_comm (P _) (((Nat.factorial m : ℝ))⁻¹), mul_assoc, ← Finset.mul_sum]
  field_simp [hfac_m, hfac_km]

/-- Pointwise identity relating the $k$-th derivatives of degree-$(k+m)$ coordinate monomials
contracted with $(P, Y)$ to `contractionMapZ` evaluated on $x^{\otimes m}$. -/
theorem sum_contractionMapZ_coordMonomial_eq {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (v : Fin nR → ℝ) (x : Space d) :
    (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
      P j a * contractionMapZ Y (v, fun u : Fin m → Fin d ↦ coordMonomial u x) (a, j)) =
    ((Nat.factorial m : ℝ) / (Nat.factorial (k + m) : ℝ)) *
      ∑ A : Fin nR, v A *
        (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
          P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) := by
  simp only [contractionMapZ_apply]
  have hreord :
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx)
              (fun u : Fin m → Fin d ↦ coordMonomial u x) j) =
      ∑ A : Fin nR, v A * ∑ idx : Fin k → Fin d, ∑ a : Fin nS,
        Y idx a A * ∑ j : Fin (k + m) → Fin d,
          P j a * symProdTensor (symKroneckerDelta d k idx)
            (fun u : Fin m → Fin d ↦ coordMonomial u x) j := by
    simp_rw [Finset.mul_sum]
    calc
      (∑ a, ∑ j, ∑ A, ∑ idx, P j a * (Y idx a A * v A *
          symProdTensor (symKroneckerDelta d k idx) (fun u ↦ coordMonomial u x) j))
        = ∑ a, ∑ A, ∑ idx, ∑ j, P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (fun u ↦ coordMonomial u x) j) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ A, ∑ idx, ∑ a, ∑ j, v A * (Y idx a A * (P j a *
            symProdTensor (symKroneckerDelta d k idx) (fun u ↦ coordMonomial u x) j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hreord]
  simp_rw [sum_symProdTensor_symKroneckerDelta_coordMonomial _ (hP_sym _) _ x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (v A), mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If a projector $P$ symmetric in its spatial indices annihilates the image of $Z$
(`AnnihilatesImageZ Y P`), then it annihilates the $k$-th derivatives of all $(k+m)$-monomials
contracted with $Y$. -/
theorem annihilatesImageZ_imp_deriv_vanish {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (hZ : AnnihilatesImageZ Y P)
    (A : Fin nR) (x : Space d) :
    (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
      P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) = 0 := by
  classical
  have h1 := hZ (Pi.single A 1) (fun u : Fin m → Fin d ↦ coordMonomial u x)
  rw [sum_contractionMapZ_coordMonomial_eq Y P hP_sym (Pi.single A 1) x] at h1
  have hsingle :
      (∑ A' : Fin nR, (Pi.single A (1 : ℝ) : Fin nR → ℝ) A' *
        (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
          P j a * Y idx a A' * iteratedPartial d idx (coordMonomial j) x)) =
      ∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x := by
    rw [Finset.sum_eq_single A]
    · simp
    · intro A' _ hA'; simp [hA']
    · intro hm; exact absurd (Finset.mem_univ A) hm
  rw [hsingle] at h1
  have hcoeff_ne : ((Nat.factorial m : ℝ) / (Nat.factorial (k + m) : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + m)))
  exact (mul_eq_zero.1 h1).resolve_left hcoeff_ne

private lemma iteratedPartial_zero_fn {d k : ℕ} (idx : Fin k → Fin d) :
    iteratedPartial d idx (0 : Space d → ℝ) = 0 := by
  induction k with
  | zero => simp [iteratedPartial_zero]
  | succ n ih =>
    rw [iteratedPartial_succ, ih (fun s ↦ idx s.succ)]
    ext z
    simp [partialDeriv_apply]

/-- Converse algebraic step: if the $k$-th derivatives of all $(k+m)$-monomials contracted with
$(P, Y)$ vanish at every point $x \in \mathbb{R}^d$, then `AnnihilatesImageZ Y P` holds. -/
theorem annihilatesImageZ_of_deriv_vanish {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (hPZ : ∀ (A : Fin nR) (x : Space d),
      (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) = 0) :
    AnnihilatesImageZ Y P := by
  classical
  rw [annihilatesImageZ_iff]
  intro v W
  let basisW : (Fin m → Fin d) → Tensor d m := fun u u' ↦ if u' = u then 1 else 0
  let C : Tensor d m := fun u ↦
    ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, P j a * contractionMapZ Y (v, basisW u) (a, j)
  have hlin : ∀ W' : Tensor d m,
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * contractionMapZ Y (v, W') (a, j)) =
      ∑ u : Fin m → Fin d, C u * W' u := by
    intro W'
    have hW_expand : ∀ (idx : Fin k → Fin d) (j : Fin (k + m) → Fin d),
        symProdTensor (symKroneckerDelta d k idx) W' j =
          ∑ u : Fin m → Fin d,
            W' u * symProdTensor (symKroneckerDelta d k idx) (basisW u) j := by
      intro idx j
      simp only [symProdTensor_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single (fun s : Fin m ↦ (j ∘ σ) (Fin.natAdd k s))]
      · simp [basisW]; ring
      · intro u _ hu
        have hu' : ¬ ((fun s : Fin m ↦ j (σ (Fin.natAdd k s))) = u) := fun h ↦ hu h.symm
        simp [basisW, hu']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [C, contractionMapZ_apply]
    simp_rw [hW_expand, Finset.mul_sum, Finset.sum_mul]
    have hs1 : ∀ a j A,
        (∑ idx : Fin k → Fin d, ∑ u : Fin m → Fin d,
          P j a * (Y idx a A * v A *
            (W' u * symProdTensor (symKroneckerDelta d k idx) (basisW u) j))) =
        ∑ u : Fin m → Fin d, ∑ idx : Fin k → Fin d,
          (P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u :=
      fun _ _ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hs1]
    have hs2 : ∀ a j,
        (∑ A : Fin nR, ∑ u : Fin m → Fin d, ∑ idx : Fin k → Fin d,
          (P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u) =
        ∑ u : Fin m → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          (P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u :=
      fun _ _ ↦ Finset.sum_comm
    have hs3 : ∀ a,
        (∑ j : Fin (k + m) → Fin d, ∑ u : Fin m → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          (P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u) =
        ∑ u : Fin m → Fin d, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          (P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hs2, hs3]
    exact Finset.sum_comm
  have hC_sym : C ∈ symTensor d m := by
    intro τ u
    dsimp only [C]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [contractionMapZ_apply]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    congr 1
    have hbasis_perm : basisW (u ∘ τ) = fun u' ↦ basisW u (u' ∘ τ.symm) := by
      ext u'
      simp only [basisW]
      have heq : (u' = u ∘ τ) ↔ (u' ∘ τ.symm = u) :=
        ⟨fun h ↦ by subst h; ext s; simp, fun h ↦ by subst h; ext s; simp⟩
      simp [heq]
    rw [hbasis_perm, symProdTensor_comp_right]
  have hpoly_zero : polyToField (tensorToPoly C) = 0 := by
    ext x
    have heval : polyToField (tensorToPoly C) x =
        ∑ u : Fin m → Fin d, C u * coordMonomial u x := by
      simp [tensorToPoly_apply, polyToField_apply, coordMonomial_apply]
    rw [heval, ← hlin (fun u ↦ coordMonomial u x),
      sum_contractionMapZ_coordMonomial_eq Y P hP_sym v x]
    simp [hPZ]
  have hC_zero : ∀ u : Fin m → Fin d, C u = 0 := by
    intro u
    have h0 := congrFun (congrArg (iteratedPartial d u) hpoly_zero) 0
    rw [iteratedPartial_polyToField, foldr_pderiv_tensorToPoly hC_sym u,
      iteratedPartial_zero_fn u] at h0
    simp only [polyToField_apply, MvPolynomial.eval_C, Pi.zero_apply] at h0
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    exact (mul_eq_zero.1 h0).resolve_left hfac
  rw [hlin W]
  simp [hC_zero]

/-- For a Gauss law of derivative order $k$ and any compactly supported $C^k$ electric field $E$,
every unprojected multipole moment of order $l < k$ vanishes identically. -/
theorem prop_type_B_criterion_lt {d k l nR nS : ℕ} (hlk : l < k)
    (Y : GaussKernel d k nR nS) (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A))
    (j : Fin l → Fin d) (a : Fin nS) :
    rawChargeMoment Set.univ (gaussLawOp Y E) j a = 0 := by
  simp only [rawChargeMoment_apply, MeasureTheory.Measure.restrict_univ, gaussLawOp_apply]
  have hterm : ∀ x : Space d,
      coordMonomial j x *
          (∑ A : Fin nR, ∑ idx : Fin k → Fin d,
            Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x) =
        ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          Y idx a A * (coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x) := by
    intro x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  simp_rw [hterm]
  have hint_term : ∀ (A : Fin nR) (idx : Fin k → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦
          Y idx a A * (coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x)) := by
    intro A idx
    have hE_cont := (contDiff_iteratedPartial (r := 0) idx (by simpa using hE_smooth A)).continuous
    have hE_supp_i := hasCompactSupport_iteratedPartial idx (hE_supp A)
    have hmon_cont : Continuous (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]
      exact (differentiable_polyToField _).continuous
    exact ((continuous_const.mul (hmon_cont.mul hE_cont)).integrable_of_hasCompactSupport
      ((hE_supp_i.mul_left).comp_left (mul_zero _)))
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun A _ ↦
    MeasureTheory.integrable_finsetSum (s := Finset.univ) fun idx _ ↦ hint_term A idx]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_term A idx]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  have hmon_cd : ContDiff ℝ (k + 1) (coordMonomial j) := by
    rw [coordMonomial_eq_polyToField]
    exact (contDiff_polyToField _).of_le le_top
  rw [integral_mul_iteratedPartial_eq idx hmon_cd (hE_smooth A) (hE_supp A),
    iteratedPartial_monomial_eq_zero_of_lt hlk idx j]
  simp

/-- **Bounded-domain integration-by-parts identity (`Section 2`, `eq. (9)`)**:
for any bounded Lipschitz domain $U \subseteq \mathbb{R}^d$ and any $C^k$ electric field $E$
(without compact support), `chargeMoment U P (gaussLawOp Y E)` equals the $(-1)^k$ bulk
integral plus the boundary surface-flux integral
`domainBoundaryFlux U (gaussLawMomentFluxField Y P E)`. -/
theorem chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux {d k l nR nS : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ) (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) :
    chargeMoment U P (gaussLawOp Y E) =
      (-1 : ℝ) ^ k * (∑ A : Fin nR, ∫ x in U,
        (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin l → Fin d,
          P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) +
      domainBoundaryFlux U (gaussLawMomentFluxField Y P E) := by
  have hU_bdd : Bornology.IsBounded U := (MeasureTheory.isBoundedLipschitzDomain_iff.1 hU).1
  have hmon_cd : ∀ j : Fin l → Fin d, ContDiff ℝ (k + 1) (coordMonomial j) := fun j ↦ by
    rw [coordMonomial_eq_polyToField]; exact (contDiff_polyToField _).of_le le_top
  have hflux_cd : ∀ (j : Fin l → Fin d) (A : Fin nR) (idx : Fin k → Fin d),
      ContDiff ℝ 1 (ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A)) :=
    fun j A idx ↦ (contDiff_ibpFluxVectorField_and_trace idx (hmon_cd j) (hE_smooth A)).1
  have hint_term : ∀ (a : Fin nS) (j : Fin l → Fin d) (A : Fin nR) (idx : Fin k → Fin d),
      MeasureTheory.IntegrableOn
        (fun x ↦ coordMonomial j x * (Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x)) U :=
    fun a j A idx ↦ integrableOn_of_continuous_isBounded hU_bdd <| (hmon_cd j).continuous.mul
      (continuous_const.mul
        (contDiff_iteratedPartial (r := 0) idx (by simpa using hE_smooth A)).continuous)
  have hint_prod : ∀ (A : Fin nR) (idx : Fin k → Fin d) (j : Fin l → Fin d) (c : ℝ),
      MeasureTheory.IntegrableOn
        (fun x ↦ c * iteratedPartial d idx (coordMonomial j) x * E x A) U :=
    fun A idx j c ↦ integrableOn_of_continuous_isBounded hU_bdd <|
      (continuous_const.mul (contDiff_iteratedPartial (r := 0) idx
        ((hmon_cd j).of_le (by exact_mod_cast (show (k + 0 : ℕ) ≤ k + 1 by omega)))).continuous
      ).mul (hE_smooth A).continuous
  have h1 : ∀ (a : Fin nS) (j : Fin l → Fin d),
      P j a * ∫ x in U, coordMonomial j x * gaussLawOp Y E x a =
        ((-1 : ℝ) ^ k * ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          ∫ x in U, (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) +
        (∑ A : Fin nR, ∑ idx : Fin k → Fin d, (P j a * Y idx a A) *
          domainBoundaryFlux U (ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A))) := by
    intro a j
    simp only [gaussLawOp_apply, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun A _ ↦
        MeasureTheory.integrable_finsetSum _ fun idx _ ↦ hint_term a j A idx, Finset.mul_sum]
    have hA : ∀ A : Fin nR,
        P j a * ∫ x in U, ∑ idx : Fin k → Fin d,
            coordMonomial j x * (Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x) =
          ((-1 : ℝ) ^ k * ∑ idx : Fin k → Fin d,
            ∫ x in U, (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) +
          (∑ idx : Fin k → Fin d, (P j a * Y idx a A) *
            domainBoundaryFlux U (ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A))) := by
      intro A
      rw [MeasureTheory.integral_finsetSum _ fun idx _ ↦ hint_term a j A idx, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpull : (∫ x in U, coordMonomial j x *
            (Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x)) =
          Y idx a A * ∫ x in U, coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [hpull, setIntegral_domain_mul_iteratedPartial_eq hU idx (hmon_cd j) (hE_smooth A)]
      have hc : (∫ x in U, (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) *
          E x A) = (P j a * Y idx a A) *
          ∫ x in U, iteratedPartial d idx (coordMonomial j) x * E x A := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [hc]; ring
    simp_rw [hA, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [chargeMoment_apply]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    have hinner : ∀ a,
        (∑ j, ∑ A, ∑ idx,
          ∫ x in U, (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) =
        ∑ A, ∑ idx, ∑ j,
          ∫ x in U, (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A :=
      fun a ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun idx _ ↦ MeasureTheory.integrable_finsetSum _
        fun a _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
          hint_prod A idx j (P j a * Y idx a A)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ MeasureTheory.integrable_finsetSum _
        fun j _ ↦ hint_prod A idx j (P j a * Y idx a A)]
    exact Finset.sum_congr rfl fun a _ ↦
      (MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_prod A idx j (P j a * Y idx a A)).symm
  · have hV_cd : ∀ a j A idx,
        ContDiff ℝ 1 (fun x ↦
          (P j a * Y idx a A) • ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A) x) :=
      fun a j A idx ↦ (contDiff_const (c := P j a * Y idx a A)).smul (hflux_cd j A idx)
    rw [show gaussLawMomentFluxField Y P E = fun x ↦
        ∑ a : Fin nS, ∑ j : Fin l → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          (P j a * Y idx a A) • ibpFluxVectorField d idx (coordMonomial j) (fun y ↦ E y A) x
      from rfl]
    rw [domainBoundaryFlux_finset_sum Finset.univ hU _ fun a _ ↦
        ContDiff.sum fun j _ ↦ ContDiff.sum fun A _ ↦ ContDiff.sum fun idx _ ↦ hV_cd a j A idx]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [domainBoundaryFlux_finset_sum Finset.univ hU _ fun j _ ↦
        ContDiff.sum fun A _ ↦ ContDiff.sum fun idx _ ↦ hV_cd a j A idx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [domainBoundaryFlux_finset_sum Finset.univ hU _ fun A _ ↦
        ContDiff.sum fun idx _ ↦ hV_cd a j A idx]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [domainBoundaryFlux_finset_sum Finset.univ hU _ fun idx _ ↦ hV_cd a j A idx]
    exact Finset.sum_congr rfl fun idx _ ↦ (domainBoundaryFlux_const_smul _ U _).symm

/-- **Local conservation for $l < k$ on bounded domains (`Section 2`, `eqs. (8)–(9)`)**: for any
bounded Lipschitz domain $U \subseteq \mathbb{R}^d$ and any $C^k$ electric field $E$, every
multipole moment of order $l < k$ equals a boundary surface-flux integral over $\partial U$. -/
theorem prop_type_B_criterion_lt_domain {d k l nR nS : ℕ} (hlk : l < k)
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ) (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) :
    chargeMoment U P (gaussLawOp Y E) = domainBoundaryFlux U (gaussLawMomentFluxField Y P E) := by
  rw [chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux hU Y P E hE_smooth]
  simp [iteratedPartial_monomial_eq_zero_of_lt hlk]

/-- **Local conservation for $l = k + m \ge k$ on bounded domains (`Section 2`, `eqs. (8)–(9)`)**:
whenever $P$ satisfies the integrated-by-parts vanishing condition, `chargeMoment U P`
equals the boundary surface-flux integral over $\partial U$ for all $C^k$ fields $E$. -/
theorem prop_type_B_criterion_ge_domain {d k m nR nS : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (Y : GaussKernel d k nR nS) (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hPZ : ∀ (A : Fin nR) (x : Space d),
      (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) = 0)
    (E : Space d → Fin nR → ℝ) (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) :
    chargeMoment U P (gaussLawOp Y E) = domainBoundaryFlux U (gaussLawMomentFluxField Y P E) := by
  rw [chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux hU Y P E hE_smooth]
  simp [hPZ]

/-- **Local conservation from `AnnihilatesImageZ Y P` on bounded domains (`Proposition 1`)**: for
any bounded Lipschitz domain $U \subseteq \mathbb{R}^d$ and any $C^k$ field $E$, every symmetric
cokernel projector satisfies `chargeMoment U P (gaussLawOp Y E) = domainBoundaryFlux U ...`. -/
theorem prop_type_B_criterion_of_annihilatesImageZ_domain {d k m nR nS : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (Y : GaussKernel d k nR nS) (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (hZ : AnnihilatesImageZ Y P)
    (E : Space d → Fin nR → ℝ) (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) :
    chargeMoment U P (gaussLawOp Y E) = domainBoundaryFlux U (gaussLawMomentFluxField Y P E) :=
  prop_type_B_criterion_ge_domain hU Y P (annihilatesImageZ_imp_deriv_vanish Y P hP_sym hZ) E
    hE_smooth

private lemma domainBoundaryFlux_gaussLawMomentFluxField_eq_zero_of_ball {d k l nR nS : ℕ}
    {R : ℝ} (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ)
    (hsupp : ∀ A : Fin nR, tsupport (fun x ↦ E x A) ⊆ Metric.ball (0 : Space d) R) :
    domainBoundaryFlux (Metric.ball (0 : Space d) R) (gaussLawMomentFluxField Y P E) = 0 := by
  refine domainBoundaryFlux_eq_zero_of_eqOn_frontier fun y hy ↦ ?_
  have hy_not : y ∉ Metric.ball (0 : Space d) R :=
    fun hm ↦ hy.2 ((Metric.isOpen_ball (x := (0 : Space d)) (ε := R)).interior_eq.symm ▸ hm)
  simp only [gaussLawMomentFluxField_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun A _ ↦
    Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [ibpFluxVectorField_eq_zero_of_notMem_tsupport idx _ fun hm ↦ hy_not (hsupp A hm), smul_zero]

private lemma chargeMoment_ball_eq_univ_of_tsupport {d k l nR nS : ℕ} {R : ℝ}
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ)
    (hsupp : ∀ A : Fin nR, tsupport (fun x ↦ E x A) ⊆ Metric.ball (0 : Space d) R) :
    chargeMoment (Metric.ball (0 : Space d) R) P (gaussLawOp Y E) =
      chargeMoment Set.univ P (gaussLawOp Y E) := by
  simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
  congr 1; ext x
  by_cases hx : x ∈ Metric.ball (0 : Space d) R
  · simp [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hg0 : gaussLawOp Y E x a = 0 := by
      rw [gaussLawOp_apply]
      refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [iteratedPartial_eq_zero_of_notMem_tsupport idx (fun hm ↦ hx (hsupp A hm)), mul_zero]
    rw [hg0, mul_zero]

/-- Integration-by-parts identity expressing `chargeMoment Set.univ P (gaussLawOp Y E)` for
$l = k + m \ge k$ as $(-1)^k \sum_A \int Q_A(x) E^A(x)\,dx$. -/
theorem chargeMoment_gaussLawOp_eq_ibp {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) :
    chargeMoment Set.univ P (gaussLawOp Y E) =
      (-1 : ℝ) ^ k * ∑ A : Fin nR,
        ∫ x : Space d,
          (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
            P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases k with
    | succ _ => simp [chargeMoment_apply, gaussLawOp_apply]
    | zero =>
      cases m with
      | succ m' =>
        have : IsEmpty (Fin (0 + (m' + 1)) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, by omega⟩)⟩
        simp [chargeMoment_apply]
      | zero =>
        have hsum0 : ∀ (f : (Fin 0 → Fin 0) → ℝ), (∑ j, f j) = f Fin.elim0 := fun f ↦
          Finset.sum_eq_single Fin.elim0
            (fun g _ hg ↦ False.elim (hg (funext fun r ↦ Fin.elim0 r)))
            (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
        have hcm0 : ∀ x : Space 0, coordMonomial (Fin.elim0 : Fin (0 + 0) → Fin 0) x = 1 :=
          fun x ↦ by simp [coordMonomial_apply]
        simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ, gaussLawOp_apply,
          iteratedPartial_zero, pow_zero, one_mul, hsum0, hcm0, mul_one]
        have hint : ∀ (c : ℝ) (A : Fin nR),
            MeasureTheory.Integrable (fun x : Space 0 ↦ c * E x A) := fun c A ↦
          ((hE_smooth A).continuous.integrable_of_hasCompactSupport (hE_supp A)).const_mul c
        have hL : ∀ a, P Fin.elim0 a * ∫ x, ∑ A, Y Fin.elim0 a A * E x A =
            ∑ A, ∫ x, (P Fin.elim0 a * Y Fin.elim0 a A) * E x A := fun a ↦ by
          rw [MeasureTheory.integral_finsetSum Finset.univ fun A _ ↦ hint (Y Fin.elim0 a A) A,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [← MeasureTheory.integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
        simp_rw [hL]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp_rw [Finset.sum_mul]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
          hint (P Fin.elim0 a * Y Fin.elim0 a A) A).symm
  · obtain ⟨R, hR_pos, hsupp⟩ := exists_ball_superset_tsupport E hE_supp
    have hU := MeasureTheory.isBoundedLipschitzDomain_ball hd (0 : Space d) hR_pos
    have hibp := chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux hU Y P E hE_smooth
    rw [chargeMoment_ball_eq_univ_of_tsupport Y P E hsupp,
      domainBoundaryFlux_gaussLawMomentFluxField_eq_zero_of_ball Y P E hsupp, add_zero] at hibp
    rw [hibp]; congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (0 : Space d) R
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hEx : E x A = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ E y A) fun hm ↦ hx (hsupp A hm)
      simp [hEx]

/-- For $l = k + m \ge k$, whenever a projector $P$ satisfies the integrated-by-parts vanishing
condition
$\sum_{i_1\dots i_k, a, j} P_{ja} Y^{i_1 \dots i_k a}_A \partial_{i_1}\dots\partial_{i_k}
  (x^{j_1}\dots x^{j_{k+m}}) = 0$,
the projected multipole moment $Q^\alpha$ vanishes on all compactly supported $C^k$ fields. -/
theorem prop_type_B_criterion_ge {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hPZ : ∀ (A : Fin nR) (x : Space d),
      (∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
        P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) = 0)
    (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) :
    chargeMoment Set.univ P (gaussLawOp Y E) = 0 := by
  rw [chargeMoment_gaussLawOp_eq_ibp Y P E hE_smooth hE_supp]; simp [hPZ]

/-- For $l = k + m \ge k$, any projector $P$ symmetric in its spatial indices that annihilates the
image of the branching map $Z : R \otimes \square^{\odot m} \to S \otimes \square^{\odot(k + m)}$
(`AnnihilatesImageZ Y P`) defines a conserved multipole moment on all compactly supported $C^k$
fields. -/
theorem prop_type_B_criterion_of_annihilatesImageZ {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (hZ : AnnihilatesImageZ Y P)
    (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) :
    chargeMoment Set.univ P (gaussLawOp Y E) = 0 :=
  prop_type_B_criterion_ge Y P (annihilatesImageZ_imp_deriv_vanish Y P hP_sym hZ) E
    hE_smooth hE_supp

private lemma eq_zero_of_integral_mul_smooth_compact_eq_zero {d : ℕ}
    {Q : Space d → ℝ} (hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q)
    (hint0 : ∀ (F : Space d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → (∫ x : Space d, Q x * F x) = 0) :
    ∀ x₀ : Space d, Q x₀ = 0 := by
  intro x₀; by_contra hne
  let χ : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : Space d → ℝ := fun x ↦ χ x * Q x
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := χ.contDiff.mul hQ_cd
  have hF_supp : HasCompactSupport F := χ.hasCompactSupport.mul_right
  have hzero := hint0 F hF_cd hF_supp
  let g : Space d → ℝ := fun x ↦ Q x * F x
  have hg_nonneg : 0 ≤ g := fun x ↦ by
    dsimp only [g, F]; rw [show Q x * (χ x * Q x) = χ x * (Q x) ^ 2 by ring]
    exact mul_nonneg χ.nonneg (sq_nonneg _)
  have hg_cont : Continuous g := hQ_cd.continuous.mul hF_cd.continuous
  have hx₀_supp : x₀ ∈ Function.support g := by
    rw [Function.mem_support]; dsimp only [g, F]
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul]
    exact mul_self_ne_zero.2 hne
  exact ((MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg
    (hg_cont.integrable_of_hasCompactSupport hF_supp.mul_left)).2
    (hg_cont.isOpen_support.measure_pos MeasureTheory.volume ⟨x₀, hx₀_supp⟩)).ne' hzero

/-- Exact cokernel characterization of conserved multipole moments of order $l = k + m \ge k$: a
projector $P \in S \otimes \square^{\odot(k+m)}$ defines a conserved charge moment on all compactly
supported $C^k$ electric fields if and only if $P$ annihilates the image of the branching map $Z$
(`AnnihilatesImageZ Y P`, i.e. $P$ factors through $\mathrm{coker}(Z)$). -/
theorem prop_type_B_criterion_iff {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m)) :
    (∀ (E : Space d → Fin nR → ℝ),
      (∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) →
      (∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) →
      chargeMoment Set.univ P (gaussLawOp Y E) = 0) ↔
    AnnihilatesImageZ Y P := by
  refine ⟨fun hcons ↦ ?_, fun hZ E hEs hEc ↦
    prop_type_B_criterion_of_annihilatesImageZ Y P hP_sym hZ E hEs hEc⟩
  classical
  refine annihilatesImageZ_of_deriv_vanish Y P hP_sym fun A₀ x₀ ↦ ?_
  let Q : Space d → ℝ := fun x ↦
    ∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
      P j a * Y idx a A₀ * iteratedPartial d idx (coordMonomial j) x
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    refine ContDiff.sum fun idx _ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hmon : iteratedPartial d idx (coordMonomial j) = polyToField
        ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
          (∏ r : Fin (k + m), MvPolynomial.X (R := ℝ) (j r))) := by
      rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField]
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (P j a * Y idx a A₀) * iteratedPartial d idx (coordMonomial j) x)
    simp_rw [hmon]; exact contDiff_const.mul ((contDiff_polyToField _).of_le le_top)
  refine eq_zero_of_integral_mul_smooth_compact_eq_zero hQ_cd (fun F hF_cd hF_supp ↦ ?_) x₀
  let E : Space d → Fin nR → ℝ := fun x A ↦ if A = A₀ then F x else 0
  have hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A) := fun A ↦ by
    by_cases hA : A = A₀
    · subst hA; simpa [E] using hF_cd.of_le (by simp)
    · simpa [E, hA] using (contDiff_const : ContDiff ℝ k (fun _ : Space d ↦ (0 : ℝ)))
  have hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A) := fun A ↦ by
    by_cases hA : A = A₀
    · subst hA; simpa [E] using hF_supp
    · rw [show (fun x : Space d ↦ E x A) = 0 from by ext x; simp [E, hA]]
      exact HasCompactSupport.zero
  have h0 := hcons E hE_smooth hE_supp
  rw [chargeMoment_gaussLawOp_eq_ibp Y P E hE_smooth hE_supp] at h0
  have hsum0 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero k (by norm_num))
  rw [Finset.sum_eq_single A₀] at hsum0
  · simpa [E, Q] using hsum0
  · intro A _ hA; simp [E, hA]
  · intro hm; exact absurd (Finset.mem_univ A₀) hm

/-- **Exact bounded-domain cokernel characterization (`Section 2`, Proposition 1)**: in positive
spatial dimension $d > 0$, a symmetric projector $P \in S \otimes \square^{\odot(k+m)}$ satisfies
local surface-flux conservation on every bounded Lipschitz domain $U \subseteq \mathbb{R}^d$ and
every $C^k$ electric field $E$ if and only if $P$ annihilates the image of $Z$
(`AnnihilatesImageZ Y P`). -/
theorem prop_type_B_criterion_domain_iff {d k m nR nS : ℕ} (hd : 0 < d)
    (Y : GaussKernel d k nR nS) (P : (Fin (k + m) → Fin d) → Fin nS → ℝ)
    (hP_sym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m)) :
    (∀ (U : Set (Space d)), MeasureTheory.IsBoundedLipschitzDomain U →
      ∀ (E : Space d → Fin nR → ℝ),
        (∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A)) →
        chargeMoment U P (gaussLawOp Y E) =
          domainBoundaryFlux U (gaussLawMomentFluxField Y P E)) ↔
    AnnihilatesImageZ Y P := by
  refine ⟨fun hloc ↦ (prop_type_B_criterion_iff Y P hP_sym).1 fun E hEs hEc ↦ ?_,
    fun hZ _ hU E hEs ↦ prop_type_B_criterion_of_annihilatesImageZ_domain hU Y P hP_sym hZ E hEs⟩
  obtain ⟨R, hR_pos, hsupp⟩ := exists_ball_superset_tsupport E hEc
  have hball := MeasureTheory.isBoundedLipschitzDomain_ball hd (0 : Space d) hR_pos
  have h1 := hloc (Metric.ball (0 : Space d) R) hball E hEs
  rwa [chargeMoment_ball_eq_univ_of_tsupport Y P E hsupp,
    domainBoundaryFlux_gaussLawMomentFluxField_eq_zero_of_ball Y P E hsupp] at h1

/-! ### 3. Classification of Gauss laws: non-fractonic, fractonic, and hyper-fractonic -/

/-- A nontrivial symmetric conserved moment projector $P \in S \otimes \square^{\odot l}$ of degree
$l$ for a Gauss law kernel $Y$. Requiring $P(\cdot, a) \in \square^{\odot l}$ ensures that $P \neq
0$ represents a genuinely nonzero polynomial multipole moment rather than a skew-symmetric tensor
that contracts to zero against $x^{j_1}\dots x^{j_l}$. -/
def IsConservedMomentProjector {d k l nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (P : (Fin l → Fin d) → Fin nS → ℝ) : Prop :=
  (∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d l) ∧
    (∃ j a, P j a ≠ 0) ∧
    (∀ (E : Space d → Fin nR → ℝ),
      (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
      (∀ A, HasCompactSupport (fun x ↦ E x A)) →
      chargeMoment Set.univ P (gaussLawOp Y E) = 0)

theorem isConservedMomentProjector_iff {d k l nR nS : ℕ} {Y : GaussKernel d k nR nS}
    {P : (Fin l → Fin d) → Fin nS → ℝ} :
    IsConservedMomentProjector Y P ↔
      (∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d l) ∧
        (∃ j a, P j a ≠ 0) ∧
        (∀ (E : Space d → Fin nR → ℝ),
          (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
          (∀ A, HasCompactSupport (fun x ↦ E x A)) →
          chargeMoment Set.univ P (gaussLawOp Y E) = 0) := by
  unfold IsConservedMomentProjector; rfl

/-- For degree $l = k + m \ge k$, `IsConservedMomentProjector Y P` is equivalent to symmetry,
nontriviality, and `AnnihilatesImageZ Y P`. -/
theorem isConservedMomentProjector_add_iff_annihilatesImageZ {d k m nR nS : ℕ}
    (Y : GaussKernel d k nR nS)
    (P : (Fin (k + m) → Fin d) → Fin nS → ℝ) :
    IsConservedMomentProjector Y P ↔
      (∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d (k + m)) ∧
        (∃ j a, P j a ≠ 0) ∧
        AnnihilatesImageZ Y P := by
  rw [isConservedMomentProjector_iff]
  refine ⟨fun ⟨hsym, hne, hcons⟩ ↦ ⟨hsym, hne, (prop_type_B_criterion_iff Y P hsym).1 hcons⟩,
    fun ⟨hsym, hne, hZ⟩ ↦ ⟨hsym, hne, (prop_type_B_criterion_iff Y P hsym).2 hZ⟩⟩

/-- A nontrivial symmetric projector $P \in S \otimes \square^{\odot l}$ satisfying local multipole
conservation: on every bounded Lipschitz domain $U \subseteq \mathbb{R}^d$ and every $C^k$
electric field $E$ (without compact support), the regional charge moment equals the boundary
surface-flux integral `domainBoundaryFlux U (gaussLawMomentFluxField Y P E)`. -/
def IsLocallyConservedMomentProjector {d k l nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (P : (Fin l → Fin d) → Fin nS → ℝ) : Prop :=
  (∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d l) ∧
    (∃ j a, P j a ≠ 0) ∧
    (∀ (U : Set (Space d)), MeasureTheory.IsBoundedLipschitzDomain U →
      ∀ (E : Space d → Fin nR → ℝ),
        (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
        chargeMoment U P (gaussLawOp Y E) =
          domainBoundaryFlux U (gaussLawMomentFluxField Y P E))

theorem isLocallyConservedMomentProjector_iff {d k l nR nS : ℕ} {Y : GaussKernel d k nR nS}
    {P : (Fin l → Fin d) → Fin nS → ℝ} :
    IsLocallyConservedMomentProjector Y P ↔
      (∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d l) ∧
        (∃ j a, P j a ≠ 0) ∧
        (∀ (U : Set (Space d)), MeasureTheory.IsBoundedLipschitzDomain U →
          ∀ (E : Space d → Fin nR → ℝ),
            (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
            chargeMoment U P (gaussLawOp Y E) =
              domainBoundaryFlux U (gaussLawMomentFluxField Y P E)) := by
  unfold IsLocallyConservedMomentProjector; rfl

/-- In positive spatial dimension $d > 0$, local multipole conservation on arbitrary bounded
Lipschitz domains (`IsLocallyConservedMomentProjector`) is equivalent to global multipole
conservation on compactly supported fields (`IsConservedMomentProjector`). -/
theorem isLocallyConservedMomentProjector_iff_isConservedMomentProjector {d k l nR nS : ℕ}
    (hd : 0 < d) (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ) :
    IsLocallyConservedMomentProjector Y P ↔ IsConservedMomentProjector Y P := by
  by_cases hlk : l < k
  · rw [isLocallyConservedMomentProjector_iff, isConservedMomentProjector_iff]
    refine ⟨fun ⟨hsym, hne, hloc⟩ ↦ ⟨hsym, hne, fun E hEs hEc ↦ ?_⟩,
      fun ⟨hsym, hne, _⟩ ↦
        ⟨hsym, hne, fun _ hU E hEs ↦ prop_type_B_criterion_lt_domain hlk hU Y P E hEs⟩⟩
    obtain ⟨R, hR_pos, hsupp⟩ := exists_ball_superset_tsupport E hEc
    have hball := MeasureTheory.isBoundedLipschitzDomain_ball hd (0 : Space d) hR_pos
    have h1 := hloc (Metric.ball (0 : Space d) R) hball E hEs
    rwa [chargeMoment_ball_eq_univ_of_tsupport Y P E hsupp,
      domainBoundaryFlux_gaussLawMomentFluxField_eq_zero_of_ball Y P E hsupp] at h1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlk)
    subst hm
    rw [isLocallyConservedMomentProjector_iff, isConservedMomentProjector_add_iff_annihilatesImageZ]
    refine ⟨fun ⟨hsym, hne, hloc⟩ ↦ ⟨hsym, hne,
        (prop_type_B_criterion_domain_iff hd Y P hsym).1 hloc⟩,
      fun ⟨hsym, hne, hZ⟩ ↦ ⟨hsym, hne, (prop_type_B_criterion_domain_iff hd Y P hsym).2 hZ⟩⟩

/-- A Gauss law is **non-fractonic** if no multipole moment of degree $l \ge 1$ is conserved. -/
def IsNonFractonic {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P

theorem isNonFractonic_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS} :
    IsNonFractonic Y ↔
      ∀ l : ℕ, 1 ≤ l → ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P := by
  unfold IsNonFractonic; rfl

/-- A Gauss law is **fractonic** if there exists at least one nontrivial conserved moment of
degree $l \ge 1$, and there is an upper bound $L$ on the degrees of conserved moments. -/
def IsFractonic {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  (∃ l ≥ 1, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P) ∧
    (∃ L : ℕ, ∀ l > L, ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P)

theorem isFractonic_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS} :
    IsFractonic Y ↔
      (∃ l ≥ 1, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P) ∧
        (∃ L : ℕ, ∀ l > L, ∀ P : (Fin l → Fin d) → Fin nS → ℝ,
          ¬ IsConservedMomentProjector Y P) := by
  unfold IsFractonic; rfl

/-- A Gauss law is **hyper-fractonic** if it admits nontrivial conserved multipole moments of
arbitrarily high degree $l$. -/
def IsHyperFractonic {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  ∀ L : ℕ, ∃ l ≥ L, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P

theorem isHyperFractonic_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS} :
    IsHyperFractonic Y ↔
      ∀ L : ℕ, ∃ l ≥ L, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P := by
  unfold IsHyperFractonic; rfl

/-- Non-fractonic and fractonic behaviours are mutually exclusive. -/
theorem not_isFractonic_of_isNonFractonic {d k nR nS : ℕ} {Y : GaussKernel d k nR nS}
    (h : IsNonFractonic Y) : ¬ IsFractonic Y := by
  rintro ⟨⟨l, hl, P, hP⟩, _⟩
  exact h l hl P hP

/-- Non-fractonic and hyper-fractonic behaviours are mutually exclusive. -/
theorem not_isHyperFractonic_of_isNonFractonic {d k nR nS : ℕ} {Y : GaussKernel d k nR nS}
    (h : IsNonFractonic Y) : ¬ IsHyperFractonic Y := by
  intro hh
  obtain ⟨l, hl, P, hP⟩ := hh 1
  exact h l hl P hP

/-- Fractonic and hyper-fractonic behaviours are mutually exclusive. -/
theorem not_isHyperFractonic_of_isFractonic {d k nR nS : ℕ} {Y : GaussKernel d k nR nS}
    (h : IsFractonic Y) : ¬ IsHyperFractonic Y := by
  rcases h with ⟨_, ⟨L, hL⟩⟩
  intro hh
  obtain ⟨l, hl, P, hP⟩ := hh (L + 1)
  exact hL l (by omega) P hP

/-- Exhaustive trichotomy: every Gauss law kernel is either non-fractonic, fractonic, or
hyper-fractonic. -/
theorem gaussLaw_classification_trichotomy {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) :
    IsNonFractonic Y ∨ IsFractonic Y ∨ IsHyperFractonic Y := by
  by_cases h1 : ∃ l ≥ 1, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P
  · right
    by_cases h2 :
        ∃ L : ℕ, ∀ l > L, ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P
    · exact Or.inl ⟨h1, h2⟩
    · right; rw [isHyperFractonic_iff]; intro L; push Not at h2
      obtain ⟨l, hl, P, hP⟩ := h2 L; exact ⟨l, by omega, P, hP⟩
  · left; rw [isNonFractonic_iff]; push Not at h1; exact h1

/-- For any $C^{k+r}$ electric field $E$, every component of `gaussLawOp Y E` is $C^r$. -/
theorem contDiff_gaussLawOp {d k r nR nS : ℕ} (Y : GaussKernel d k nR nS)
    {E : Space d → Fin nR → ℝ} (hE : ∀ A, ContDiff ℝ (k + r) (fun x ↦ E x A)) (a : Fin nS) :
    ContDiff ℝ r (fun x ↦ gaussLawOp Y E x a) := by
  simp only [gaussLawOp_apply]
  exact ContDiff.sum fun A _ ↦ ContDiff.sum fun idx _ ↦
    contDiff_const.mul (contDiff_iteratedPartial (r := r) idx (hE A))

/-- For any $C^k$ electric field $E$, every component of `gaussLawOp Y E` is continuous. -/
theorem continuous_gaussLawOp {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    {E : Space d → Fin nR → ℝ} (hE : ∀ A, ContDiff ℝ k (fun x ↦ E x A)) (a : Fin nS) :
    Continuous (fun x ↦ gaussLawOp Y E x a) :=
  (contDiff_gaussLawOp (r := 0) Y (fun A ↦ by simpa using hE A) a).continuous

/-- For any compactly supported electric field $E$, every component of `gaussLawOp Y E` has
compact support. -/
theorem hasCompactSupport_gaussLawOp {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    {E : Space d → Fin nR → ℝ} (hE : ∀ A, HasCompactSupport (fun x ↦ E x A)) (a : Fin nS) :
    HasCompactSupport (fun x ↦ gaussLawOp Y E x a) := by
  rw [show (fun x ↦ gaussLawOp Y E x a) =
      ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        fun x ↦ Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x from by
    ext x; simp [gaussLawOp_apply]]
  exact HasCompactSupport.finset_sum fun A _ ↦ HasCompactSupport.finset_sum fun idx _ ↦
    (hasCompactSupport_iteratedPartial idx (hE A)).comp_left (mul_zero _)

/-- A moment projector concentrated on a single charge component $a_0 \in \mathrm{Fin}\,n_S$
evaluates `chargeMoment Set.univ` as
$\int_{\mathbb{R}^d} (\mathrm{tensorToPoly}\,P)(x) \rho^{a_0}(x)\,dx$. -/
theorem chargeMoment_single_eq_integral_tensorToPoly {d l nS : ℕ}
    (P : Tensor d l) (a₀ : Fin nS) (ρ : Space d → Fin nS → ℝ)
    (hρ_cont : Continuous (fun x ↦ ρ x a₀))
    (hρ_supp : HasCompactSupport (fun x ↦ ρ x a₀)) :
    chargeMoment Set.univ (fun j a ↦ if a = a₀ then P j else 0) ρ =
      ∫ x : Space d, polyToField (tensorToPoly P) x * ρ x a₀ := by
  simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by simp [ha])
    (fun hm ↦ absurd (Finset.mem_univ a₀) hm)]
  simp only [↓reduceIte]
  have hint : ∀ j : Fin l → Fin d,
      MeasureTheory.Integrable (fun x : Space d ↦ P j * (coordMonomial j x * ρ x a₀)) := by
    intro j
    have hmc : Continuous (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]; exact (differentiable_polyToField _).continuous
    exact (continuous_const.mul (hmc.mul hρ_cont)).integrable_of_hasCompactSupport
      ((hρ_supp.mul_left).comp_left (mul_zero _))
  have hpull : ∀ j : Fin l → Fin d,
      P j * (∫ x : Space d, coordMonomial j x * ρ x a₀) =
        ∫ x : Space d, P j * (coordMonomial j x * ρ x a₀) :=
    fun j ↦ (MeasureTheory.integral_const_mul (P j) _).symm
  simp_rw [hpull]
  rw [← MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint j]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [tensorToPoly_apply, polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, Finset.sum_mul, coordMonomial_apply, map_prod, MvPolynomial.eval_X]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2410_11678

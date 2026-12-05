module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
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

This module formalizes Section 2 (`eqs. (3)–(14)`, Proposition 1 / `prop:type_B_criterion`, and the
classification into non-fractonic, fractonic, and hyper-fractonic Gauss laws) of Erica Bertolini and
Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_11678.GaussKernel`, `IsSymmetricKernel`, `IsSOEquivariantGaussLaw`,
  `gaussLawOp`, `chargeMoment`, `rawChargeMoment`: general $\mathrm{SO}(d)$-covariant Gauss law and
  multipole charge moments, together with `maxwellKernel` and `isSOEquivariantGaussLaw_maxwell`.
* `Papers.arxiv_2410_11678.symKroneckerDelta`, `symProdTensor`, `contractionMapZ`,
  `AnnihilatesImageZ`: representation-theoretic branching map
  $Z : R \otimes \square^{\odot(l-k)} \to S \otimes \square^{\odot l}$.
* `Papers.arxiv_2410_11678.prop_type_B_criterion_lt`, `prop_type_B_criterion_ge`,
  `prop_type_B_criterion_of_annihilatesImageZ`, `prop_type_B_criterion_iff`: Proposition 1
  (`prop:type_B_criterion`), including both sufficiency and necessity (`↔`) of the cokernel
  condition `AnnihilatesImageZ Y P` for symmetric moment projectors of order $l \ge k$.
* `Papers.arxiv_2410_11678.IsConservedMomentProjector`, `IsNonFractonic`, `IsFractonic`,
  `IsHyperFractonic`, `gaussLaw_classification_trichotomy`: mutually exclusive and exhaustive
  threefold classification of Gauss laws.

## Source correspondence

* Section 2 (`forme-frattoniche2.tex`, lines 100–189): `eq:gauss_law_ansatz`, `eq:Y-definition`,
  `eq:moment_general_form`, `eq:conservation_derivation`, `eq:expression_that_should_vanish`,
  `prop:type_B_criterion` (`conserved_mom_1`, `eq:projection-ansatz`, `eq:Z-definition`), and the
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

@[simp]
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

@[simp]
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

/-! ### 2. Branching map $Z$ and Proposition 1 (`prop:type_B_criterion`) -/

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

@[simp]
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
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel :
        (MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ))⁻¹) *
          (MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ))) = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hm1, MvPolynomial.C_1]
    have hassoc :
        MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ))⁻¹ *
            MvPolynomial.C (σ := Fin d) (((Nat.factorial m : ℝ))⁻¹) *
            (MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ)) *
              ∑ σ : Equiv.Perm (Fin ((k + 1) + m)),
                MvPolynomial.C
                    (∏ r : Fin (k + 1), if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
                  (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd (k + 1) s))))) =
          MvPolynomial.C (σ := Fin d) (((Nat.factorial m : ℝ))⁻¹) *
            (MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ))⁻¹ *
              MvPolynomial.C (σ := Fin d) (((m + 1 : ℕ) : ℝ))) *
            ∑ σ : Equiv.Perm (Fin ((k + 1) + m)),
              MvPolynomial.C
                  (∏ r : Fin (k + 1), if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
                (∏ s : Fin m, MvPolynomial.X (R := ℝ) (j (σ (Fin.natAdd (k + 1) s)))) := by
      ring
    rw [hassoc, hcancel, mul_one]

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
  have hsym_drop :
      (∑ j : Fin (k + m) → Fin d,
        P j *
          symProdTensor (symKroneckerDelta d k idx)
            (fun u : Fin m → Fin d ↦ coordMonomial u x) j) =
      ∑ j : Fin (k + m) → Fin d, P j * F j := by
    simp only [symProdTensor_apply]
    change
      (∑ j : Fin (k + m) → Fin d,
        P j * (((Nat.factorial (k + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (k + m)), F (j ∘ σ))) = _
    have hpull1 : ∀ j : Fin (k + m) → Fin d,
        P j * (((Nat.factorial (k + m) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (k + m)), F (j ∘ σ)) =
          ((Nat.factorial (k + m) : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin (k + m)), P j * F (j ∘ σ) := by
      intro j
      rw [← mul_assoc, mul_comm (P j), mul_assoc, Finset.mul_sum]
    simp only [hpull1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hσ : ∀ σ : Equiv.Perm (Fin (k + m)),
        (∑ j : Fin (k + m) → Fin d, P j * F (j ∘ σ)) =
          ∑ j : Fin (k + m) → Fin d, P j * F j := by
      intro σ
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
      have harg : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) j = j ∘ σ := by ext r; rfl
      rw [harg, hP σ j]
    simp_rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial (k + m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + m))
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [hsym_drop]
  have hρ_drop :
      (∑ j : Fin (k + m) → Fin d, P j * F j) =
      ∑ j : Fin (k + m) → Fin d,
        P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m r) then (1 : ℝ) else 0) *
          (∏ s : Fin m, x.ofLp (j (Fin.natAdd k s)))) := by
    simp only [F, symKroneckerDelta_apply, coordMonomial_apply]
    have hpull : ∀ j : Fin (k + m) → Fin d,
        P j *
            ((((Nat.factorial k : ℝ))⁻¹ *
              ∑ ρ : Equiv.Perm (Fin k),
                ∏ r : Fin k, if idx r = j (Fin.castAdd m (ρ r)) then (1 : ℝ) else 0) *
              ∏ s : Fin m, x.ofLp (j (Fin.natAdd k s))) =
          ((Nat.factorial k : ℝ))⁻¹ *
            ∑ ρ : Equiv.Perm (Fin k),
              P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m (ρ r)) then (1 : ℝ) else 0) *
                ∏ s : Fin m, x.ofLp (j (Fin.natAdd k s))) := by
      intro j
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hρ_each : ∀ ρ : Equiv.Perm (Fin k),
        (∑ j : Fin (k + m) → Fin d,
          P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m (ρ r)) then (1 : ℝ) else 0) *
            ∏ s : Fin m, x.ofLp (j (Fin.natAdd k s)))) =
        ∑ j : Fin (k + m) → Fin d,
          P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m r) then (1 : ℝ) else 0) *
            ∏ s : Fin m, x.ofLp (j (Fin.natAdd k s))) := by
      intro ρ
      let ρ' : Equiv.Perm (Fin (k + m)) :=
        Equiv.permCongr finSumFinEquiv (ρ.sumCongr (Equiv.refl (Fin m)))
      refine Fintype.sum_equiv (Equiv.arrowCongr ρ'.symm (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
      have harg : (Equiv.arrowCongr ρ'.symm (Equiv.refl (Fin d))) j = j ∘ ρ' := by ext r; rfl
      have hc : ∀ r : Fin k, j (ρ' (Fin.castAdd m r)) = j (Fin.castAdd m (ρ r)) := by
        intro r; simp [ρ', finSumFinEquiv_symm_apply_castAdd]
      have hn : ∀ s : Fin m, j (ρ' (Fin.natAdd k s)) = j (Fin.natAdd k s) := by
        intro s; simp [ρ', finSumFinEquiv_symm_apply_natAdd]
      rw [harg]
      dsimp only [Function.comp_apply]
      rw [hP ρ' j]
      simp_rw [hc, hn]
    simp_rw [hρ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [hρ_drop]
  have hσ_avg :
      (∑ j : Fin (k + m) → Fin d,
        P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m r) then (1 : ℝ) else 0) *
          (∏ s : Fin m, x.ofLp (j (Fin.natAdd k s))))) =
      ((Nat.factorial (k + m) : ℝ))⁻¹ *
        ∑ j : Fin (k + m) → Fin d,
          P j * ∑ σ : Equiv.Perm (Fin (k + m)),
            (∏ r : Fin k, if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
              (∏ s : Fin m, x.ofLp (j (σ (Fin.natAdd k s)))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hσ_each : ∀ σ : Equiv.Perm (Fin (k + m)),
        (∑ j : Fin (k + m) → Fin d,
          P j * ((∏ r : Fin k, if idx r = j (σ (Fin.castAdd m r)) then (1 : ℝ) else 0) *
            ∏ s : Fin m, x.ofLp (j (σ (Fin.natAdd k s)))) ) =
        ∑ j : Fin (k + m) → Fin d,
          P j * ((∏ r : Fin k, if idx r = j (Fin.castAdd m r) then (1 : ℝ) else 0) *
            ∏ s : Fin m, x.ofLp (j (Fin.natAdd k s))) := by
      intro σ
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
      have harg : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) j = j ∘ σ := by ext r; rfl
      rw [harg, hP σ j]
      rfl
    simp_rw [← Finset.mul_sum, hσ_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have hfac : (Nat.factorial (k + m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + m))
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [hσ_avg]
  simp_rw [iteratedPartial_coordMonomial_eq_perm_sum idx _ x, ← mul_assoc,
    mul_comm (P _) (((Nat.factorial m : ℝ))⁻¹), mul_assoc, ← Finset.mul_sum]
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hkm_ne : (Nat.factorial (k + m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + m))
  field_simp [hm_ne, hkm_ne]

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
        P j a *
          ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
            Y idx a A * v A *
              symProdTensor (symKroneckerDelta d k idx)
                (fun u : Fin m → Fin d ↦ coordMonomial u x) j) =
      ∑ A : Fin nR, v A *
        ∑ idx : Fin k → Fin d, ∑ a : Fin nS,
          Y idx a A *
            ∑ j : Fin (k + m) → Fin d,
              P j a *
                symProdTensor (symKroneckerDelta d k idx)
                  (fun u : Fin m → Fin d ↦ coordMonomial u x) j := by
    simp_rw [Finset.mul_sum]
    calc
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          P j a * (Y idx a A * v A *
            symProdTensor (symKroneckerDelta d k idx)
              (fun u : Fin m → Fin d ↦ coordMonomial u x) j))
        = ∑ a : Fin nS, ∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ j : Fin (k + m) → Fin d,
            P j a * (Y idx a A * v A *
              symProdTensor (symKroneckerDelta d k idx)
                (fun u : Fin m → Fin d ↦ coordMonomial u x) j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
            v A * (Y idx a A * (P j a *
              symProdTensor (symKroneckerDelta d k idx)
                (fun u : Fin m → Fin d ↦ coordMonomial u x) j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hreord]
  simp_rw [sum_symProdTensor_symKroneckerDelta_coordMonomial _ (hP_sym _) _ x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (v A), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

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
  let basisW : (Fin m → Fin d) → Tensor d m :=
    fun u u' ↦ if u' = u then 1 else 0
  let C : Tensor d m := fun u ↦
    ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
      P j a * contractionMapZ Y (v, basisW u) (a, j)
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
    simp_rw [hW_expand, Finset.mul_sum]
    calc
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          ∑ u : Fin m → Fin d,
            P j a * (Y idx a A * v A *
              (W' u * symProdTensor (symKroneckerDelta d k idx) (basisW u) j)))
        = ∑ u : Fin m → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
            ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
              (P j a * (Y idx a A * v A *
                symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u := by
          have hs1 : ∀ (a : Fin nS) (j : Fin (k + m) → Fin d),
              (∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ u : Fin m → Fin d,
                P j a * (Y idx a A * v A *
                  (W' u * symProdTensor (symKroneckerDelta d k idx) (basisW u) j))) =
              ∑ u : Fin m → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
                (P j a * (Y idx a A * v A *
                  symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u := by
            intro a j
            calc
              _ = ∑ A : Fin nR, ∑ u : Fin m → Fin d, ∑ idx : Fin k → Fin d,
                    P j a * (Y idx a A * v A *
                      (W' u * symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ u : Fin m → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
                    (P j a * (Y idx a A * v A *
                      symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hs1]
          calc
            _ = ∑ a : Fin nS, ∑ u : Fin m → Fin d, ∑ j : Fin (k + m) → Fin d,
                  ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
                    (P j a * (Y idx a A * v A *
                      symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ u : Fin m → Fin d,
            (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
              P j a * (Y idx a A * v A *
                symProdTensor (symKroneckerDelta d k idx) (basisW u) j)) * W' u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp_rw [← Finset.sum_mul]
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
  simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ, gaussLawOp_apply]
  have hterm : ∀ (a : Fin nS) (j : Fin (k + m) → Fin d) (x : Space d),
      coordMonomial j x *
          (∑ A : Fin nR, ∑ idx : Fin k → Fin d,
            Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x) =
        ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          Y idx a A * (coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x) := by
    intro a j x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  have hint_term : ∀ (j : Fin (k + m) → Fin d) (A : Fin nR) (idx : Fin k → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦ coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x) := by
    intro j A idx
    have hE_cont := (contDiff_iteratedPartial (r := 0) idx (by simpa using hE_smooth A)).continuous
    have hE_supp_i := hasCompactSupport_iteratedPartial idx (hE_supp A)
    have hmon_cont : Continuous (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]
      exact (differentiable_polyToField _).continuous
    exact (hmon_cont.mul hE_cont).integrable_of_hasCompactSupport hE_supp_i.mul_left
  have hint_Y : ∀ (a : Fin nS) (j : Fin (k + m) → Fin d) (A : Fin nR) (idx : Fin k → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦
          Y idx a A * (coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x)) :=
    fun a j A idx ↦ (hint_term j A idx).const_mul _
  have hint_prod : ∀ (A : Fin nR) (idx : Fin k → Fin d) (j : Fin (k + m) → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦ iteratedPartial d idx (coordMonomial j) x * E x A) := by
    intro A idx j
    have hmon_cd : ContDiff ℝ k (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]
      exact (contDiff_polyToField _).of_le le_top
    have hd_cont := (contDiff_iteratedPartial (r := 0) idx (by simpa using hmon_cd)).continuous
    exact (hd_cont.mul (hE_smooth A).continuous).integrable_of_hasCompactSupport
      (hE_supp A).mul_left
  simp_rw [hterm]
  have h1 : ∀ (a : Fin nS) (j : Fin (k + m) → Fin d),
      P j a * ∫ x : Space d,
        (∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          Y idx a A * (coordMonomial j x * iteratedPartial d idx (fun y ↦ E y A) x)) =
      (-1 : ℝ) ^ k * ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        ∫ x : Space d,
          (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A := by
    intro a j
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun A _ ↦
      MeasureTheory.integrable_finsetSum (s := Finset.univ) fun idx _ ↦ hint_Y a j A idx,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_Y a j A idx,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hmon_cd : ContDiff ℝ (k + 1) (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]
      exact (contDiff_polyToField _).of_le le_top
    rw [MeasureTheory.integral_const_mul,
      integral_mul_iteratedPartial_eq idx hmon_cd (hE_smooth A) (hE_supp A)]
    have hconst_in :
        (∫ x : Space d,
            (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) =
          (P j a * Y idx a A) *
            ∫ x : Space d, iteratedPartial d idx (coordMonomial j) x * E x A := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hconst_in]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  have hswap1 :
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          ∫ x : Space d,
            (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A) =
        ∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
          ∫ x : Space d,
            (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A := by
    calc
      (∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d, ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
          ∫ x : Space d,
            (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A)
        = ∑ a : Fin nS, ∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ j : Fin (k + m) → Fin d,
            ∫ x : Space d,
              (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ A : Fin nR, ∑ idx : Fin k → Fin d, ∑ a : Fin nS, ∑ j : Fin (k + m) → Fin d,
            ∫ x : Space d,
              (P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x) * E x A := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_comm]
  rw [hswap1]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp_rw [Finset.sum_mul]
  have hint_iaj : ∀ (idx : Fin k → Fin d) (a : Fin nS) (j : Fin (k + m) → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦
          P j a * Y idx a A * iteratedPartial d idx (coordMonomial j) x * E x A) := by
    intro idx a j
    exact ((hint_prod A idx j).const_mul (P j a * Y idx a A)).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  symm
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦
    MeasureTheory.integrable_finsetSum (s := Finset.univ) fun a _ ↦
      MeasureTheory.integrable_finsetSum (s := Finset.univ) fun j _ ↦ hint_iaj idx a j]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun a _ ↦
    MeasureTheory.integrable_finsetSum (s := Finset.univ) fun j _ ↦ hint_iaj idx a j]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint_iaj idx a j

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
  rw [chargeMoment_gaussLawOp_eq_ibp Y P E hE_smooth hE_supp]
  simp [hPZ]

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
  intro x₀
  by_contra hne
  let χ : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : Space d → ℝ := fun x ↦ χ x * Q x
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := χ.contDiff.mul hQ_cd
  have hF_supp : HasCompactSupport F := χ.hasCompactSupport.mul_right
  have hzero := hint0 F hF_cd hF_supp
  let g : Space d → ℝ := fun x ↦ Q x * F x
  have hg_nonneg : 0 ≤ g := fun x ↦ by
    dsimp only [g, F]
    have h1 : Q x * (χ x * Q x) = χ x * (Q x) ^ 2 := by ring
    rw [h1]
    exact mul_nonneg χ.nonneg (sq_nonneg _)
  have hg_cont : Continuous g := hQ_cd.continuous.mul hF_cd.continuous
  have hg_int : MeasureTheory.Integrable g :=
    hg_cont.integrable_of_hasCompactSupport hF_supp.mul_left
  have hx₀_supp : x₀ ∈ Function.support g := by
    rw [Function.mem_support]
    dsimp only [g, F]
    have hχ1 : χ x₀ = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [hχ1, one_mul]
    exact mul_self_ne_zero.2 hne
  have hopen : IsOpen (Function.support g) := hg_cont.isOpen_support
  have hmeas_pos : 0 < MeasureTheory.volume (Function.support g) :=
    hopen.measure_pos MeasureTheory.volume ⟨x₀, hx₀_supp⟩
  have hint_pos : 0 < ∫ x : Space d, g x :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hg_int).2 hmeas_pos
  exact hint_pos.ne' hzero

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
    have hmon :
        iteratedPartial d idx (coordMonomial j) =
          polyToField
            ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
              (∏ r : Fin (k + m), MvPolynomial.X (R := ℝ) (j r))) := by
      rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField]
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (P j a * Y idx a A₀) * iteratedPartial d idx (coordMonomial j) x)
    simp_rw [hmon]
    exact contDiff_const.mul ((contDiff_polyToField _).of_le le_top)
  refine eq_zero_of_integral_mul_smooth_compact_eq_zero hQ_cd (fun F hF_cd hF_supp ↦ ?_) x₀
  let E : Space d → Fin nR → ℝ := fun x A ↦ if A = A₀ then F x else 0
  have hE_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ E x A) := by
    intro A
    by_cases hA : A = A₀
    · subst hA
      have hFk : ContDiff ℝ k F := hF_cd.of_le (by simp)
      simpa [E] using hFk
    · simpa [E, hA] using (contDiff_const : ContDiff ℝ k (fun _ : Space d ↦ (0 : ℝ)))
  have hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A) := by
    intro A
    by_cases hA : A = A₀
    · subst hA; simpa [E] using hF_supp
    · have h0 : (fun x : Space d ↦ E x A) = 0 := by ext x; simp [E, hA]
      rw [h0]
      exact HasCompactSupport.zero
  have h0 := hcons E hE_smooth hE_supp
  rw [chargeMoment_gaussLawOp_eq_ibp Y P E hE_smooth hE_supp] at h0
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hsum0 := (mul_eq_zero.1 h0).resolve_left hsign
  rw [Finset.sum_eq_single A₀] at hsum0
  · simpa [E, Q] using hsum0
  · intro A _ hA; simp [E, hA]
  · intro hm; exact absurd (Finset.mem_univ A₀) hm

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

@[simp]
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

/-- A Gauss law is **non-fractonic** if no multipole moment of degree $l \ge 1$ is conserved. -/
def IsNonFractonic {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P

@[simp]
theorem isNonFractonic_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS} :
    IsNonFractonic Y ↔
      ∀ l : ℕ, 1 ≤ l → ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P := by
  unfold IsNonFractonic; rfl

/-- A Gauss law is **fractonic** if there exists at least one nontrivial conserved moment of
degree $l \ge 1$, and there is an upper bound $L$ on the degrees of conserved moments. -/
def IsFractonic {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) : Prop :=
  (∃ l ≥ 1, ∃ P : (Fin l → Fin d) → Fin nS → ℝ, IsConservedMomentProjector Y P) ∧
    (∃ L : ℕ, ∀ l > L, ∀ P : (Fin l → Fin d) → Fin nS → ℝ, ¬ IsConservedMomentProjector Y P)

@[simp]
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

@[simp]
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
    · right
      rw [isHyperFractonic_iff]
      intro L
      push Not at h2
      obtain ⟨l, hl, P, hP⟩ := h2 L
      exact ⟨l, by omega, P, hP⟩
  · left
    rw [isNonFractonic_iff]
    push Not at h1
    exact h1

/-- For any $C^{k+r}$ electric field $E$, every component of `gaussLawOp Y E` is $C^r$. -/
theorem contDiff_gaussLawOp {d k r nR nS : ℕ} (Y : GaussKernel d k nR nS)
    {E : Space d → Fin nR → ℝ} (hE : ∀ A, ContDiff ℝ (k + r) (fun x ↦ E x A)) (a : Fin nS) :
    ContDiff ℝ r (fun x ↦ gaussLawOp Y E x a) := by
  simp only [gaussLawOp_apply]
  refine ContDiff.sum fun A _ ↦ ContDiff.sum fun idx _ ↦ ?_
  exact contDiff_const.mul (contDiff_iteratedPartial (r := r) idx (hE A))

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
  have hfn : (fun x ↦ gaussLawOp Y E x a) =
      ∑ A : Fin nR, ∑ idx : Fin k → Fin d,
        fun x ↦ Y idx a A * iteratedPartial d idx (fun y ↦ E y A) x := by
    ext x; simp [gaussLawOp_apply]
  rw [hfn]
  refine HasCompactSupport.finset_sum fun A _ ↦ HasCompactSupport.finset_sum fun idx _ ↦ ?_
  exact (hasCompactSupport_iteratedPartial idx (hE A)).comp_left (mul_zero _)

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
  rw [Finset.sum_eq_single a₀
    (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by simp [ha])
    (fun hm ↦ absurd (Finset.mem_univ a₀) hm)]
  simp only [↓reduceIte]
  have hint : ∀ j : Fin l → Fin d,
      MeasureTheory.Integrable (fun x : Space d ↦ P j * (coordMonomial j x * ρ x a₀)) := by
    intro j
    have hmon_cont : Continuous (coordMonomial j) := by
      rw [coordMonomial_eq_polyToField]
      exact (differentiable_polyToField _).continuous
    exact (continuous_const.mul (hmon_cont.mul hρ_cont)).integrable_of_hasCompactSupport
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
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2410_11678

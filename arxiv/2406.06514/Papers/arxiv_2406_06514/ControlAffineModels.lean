module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06514.Defs

/-!
# Control-Affine Modelling Examples, Ridge Regression, and RKHS Realization

Formalization of Section 2 and Section 3.1 of `arXiv:2406.06514v1` (*Random Features Approximation
for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024) under standard Lean axioms:

1. **Control-affineness of compound bases, kernel spans, and dynamical modelling tasks**:
   `isAffineInControl_adpBasis_linear`, `isAffineInControl_adBasis_linear`,
   `isAffineInControl_adpKernel_span`, `isAffineInControl_adKernel_span`,
   `isAffineInControl_discreteCoord`, `hasDerivAt_coord_of_hasDerivAt_rhs`,
   `deriv_coord_of_hasDerivAt_rhs`, `isAffineInControl_derivCoord`,
   `isAffineInControl_finiteDiffCoord`, `isAffineInControl_eulerFiniteDiffCoord`,
   `isAffineInControl_dividedDiffCoord`, `isAffineInControl_dividedDiff_linearCert`,
   `dividedDiff_linearCert_eq_lieDeriv`, `isAffineInControl_residualLinearCertFiniteDiff`,
   `isAffineInControl_residualStateCoord`, `hasDerivAt_comp_certificate`,
   `lieDeriv_eq_inner_augControl`, `isAffineInControl_residualCertDeriv`,
   `isAffineInControl_residualCertFiniteDiff`,
   `syntheticControlAffineBenchmark`, `isAffineInControl_syntheticControlAffineBenchmark`.
2. **Ridge regression optimality and Woodbury kernel trick (Eqs. (2)–(3))**:
   `posDef_gram_add_smul_one`, `isMinOn_ridgeLoss_iff_normalEq`,
   `existsUnique_isMinOn_ridgeLoss`, `rfPosteriorMean_eq_woodbury`,
   `rfPosteriorMean_eq_gpPosteriorMean`, `rfPosteriorVar_eq_gpPosteriorVar`.
3. **Hilbert feature-map RKHS realization and domain inhabitation**:
   `exists_scalar_rkhs_of_inner`, `controlAffineModels_joint_domain_inhabited`.

## Main declarations

* `Papers.arxiv_2406_06514.isAffineInControl_adpBasis_linear`,
  `Papers.arxiv_2406_06514.isAffineInControl_adBasis_linear`,
  `Papers.arxiv_2406_06514.isAffineInControl_adpKernel_span`,
  `Papers.arxiv_2406_06514.isAffineInControl_adKernel_span`.
* `Papers.arxiv_2406_06514.isAffineInControl_discreteCoord`,
  `Papers.arxiv_2406_06514.isAffineInControl_derivCoord`,
  `Papers.arxiv_2406_06514.isAffineInControl_finiteDiffCoord`,
  `Papers.arxiv_2406_06514.isAffineInControl_eulerFiniteDiffCoord`,
  `Papers.arxiv_2406_06514.isAffineInControl_dividedDiffCoord`,
  `Papers.arxiv_2406_06514.isAffineInControl_dividedDiff_linearCert`,
  `Papers.arxiv_2406_06514.dividedDiff_linearCert_eq_lieDeriv`,
  `Papers.arxiv_2406_06514.isAffineInControl_residualLinearCertFiniteDiff`,
  `Papers.arxiv_2406_06514.isAffineInControl_residualCertFiniteDiff`,
  `Papers.arxiv_2406_06514.isAffineInControl_residualStateCoord`,
  `Papers.arxiv_2406_06514.hasDerivAt_comp_certificate`,
  `Papers.arxiv_2406_06514.lieDeriv_eq_inner_augControl`,
  `Papers.arxiv_2406_06514.isAffineInControl_residualCertDeriv`,
  `Papers.arxiv_2406_06514.syntheticControlAffineBenchmark`,
  `Papers.arxiv_2406_06514.isAffineInControl_syntheticControlAffineBenchmark`.
* `Papers.arxiv_2406_06514.posDef_gram_add_smul_one`,
  `Papers.arxiv_2406_06514.isMinOn_ridgeLoss_iff_normalEq`,
  `Papers.arxiv_2406_06514.existsUnique_isMinOn_ridgeLoss`,
  `Papers.arxiv_2406_06514.rfPosteriorMean_eq_woodbury`,
  `Papers.arxiv_2406_06514.rfPosteriorMean_eq_gpPosteriorMean`,
  `Papers.arxiv_2406_06514.rfPosteriorVar_eq_gpPosteriorVar`.
* `Papers.arxiv_2406_06514.exists_scalar_rkhs_of_inner`,
  `Papers.arxiv_2406_06514.controlAffineModels_joint_domain_inhabited`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v1`), Sections 2, 2.1, 3.1, and
  Appendices C, D.1, and E.2 (`def:mainprob`, `eq:dynamics` / Eq. (1),
  `example_01`–`example_04`, `subsec:Bayesian Regression`, `prediction` / Eqs. (2)–(3),
  `lem:rkhs`, `u_analysis` / Eq. (13), `Cdot-expand` / Eq. (14), `sec:ccf_modeling`).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace Matrix

universe u v

/-! ### 1. Control-Affineness and Dynamical Modelling Examples -/

section ControlAffineness

private lemma isAffineInControl_const_mul {X : Type*} {m : ℕ}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsAffineInControl h) (c : ℝ) :
    IsAffineInControl (fun x u ↦ c * h x u) := by
  intro x
  obtain ⟨a, b, hab⟩ := hh x
  refine ⟨c • a, c * b, fun u ↦ ?_⟩
  dsimp only
  rw [hab u, real_inner_smul_left]
  ring

private lemma isAffineInControl_finset_sum {X ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ∀ r ∈ s, IsAffineInControl (f r)) :
    IsAffineInControl (fun x u ↦ ∑ r ∈ s, f r x u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x
    exact ⟨0, 0, fun u ↦ by simp⟩
  | insert r s hrs ih =>
    have hr : IsAffineInControl (f r) := hf r (Finset.mem_insert_self r s)
    have hs : IsAffineInControl (fun x u ↦ ∑ q ∈ s, f q x u) :=
      ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    intro x
    obtain ⟨a₁, b₁, ha₁⟩ := hr x
    obtain ⟨a₂, b₂, ha₂⟩ := hs x
    refine ⟨a₁ + a₂, b₁ + b₂, fun u ↦ ?_⟩
    simp only [Finset.sum_insert hrs, ha₁ u, ha₂ u]
    rw [inner_add_left]
    ring

/-- Every linear predictor `fun x u ↦ ⟪θ, adpBasis ψ x u⟫_ℝ` built from the Affine Dot Product
(ADP) compound basis is affine in the control input `u`. -/
theorem isAffineInControl_adpBasis_linear {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin ((m + 1) * D))) :
    IsAffineInControl (fun x u ↦ ⟪θ, adpBasis ψ x u⟫_ℝ) := by
  rw [isAffineInControl_iff_augControl]
  intro x
  refine ⟨WithLp.toLp 2 (fun i : Fin (m + 1) ↦
    ∑ r : Fin D, θ.ofLp (finProdFinEquiv (i, r)) * (ψ i x).ofLp r), fun u ↦ ?_⟩
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finProdFinEquiv (m := m + 1) (n := D)),
    Fintype.sum_prod_type]
  symm
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, adpBasis_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Every linear predictor `fun x u ↦ ⟪θ, adBasis ψ x u⟫_ℝ` built from the Affine Dense (AD)
compound basis is affine in the control input `u`. -/
theorem isAffineInControl_adBasis_linear {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin D)) :
    IsAffineInControl (fun x u ↦ ⟪θ, adBasis ψ x u⟫_ℝ) := by
  rw [isAffineInControl_iff_augControl]
  intro x
  refine ⟨WithLp.toLp 2 (fun i : Fin (m + 1) ↦ ⟪θ, ψ i x⟫_ℝ), fun u ↦ ?_⟩
  rw [adBasis_def, inner_sum]
  simp_rw [real_inner_smul_right]
  symm
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma isAffineInControl_adpKernel_section {X : Type*} {m : ℕ}
    (k : Fin (m + 1) → X → X → ℝ) (s₀ : X × EuclideanSpace ℝ (Fin m)) :
    IsAffineInControl (fun x u ↦ adpKernel k s₀ (x, u)) := by
  rw [isAffineInControl_iff_augControl]
  intro x
  refine ⟨WithLp.toLp 2 (fun i : Fin (m + 1) ↦ (augControl s₀.2).ofLp i * k i s₀.1 x),
    fun u ↦ ?_⟩
  rw [adpKernel_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Every finite linear combination `fun x u ↦ ∑ r, c r * adpKernel k (s r) (x, u)` of ADP
kernel sections is affine in the control input `u`. -/
theorem isAffineInControl_adpKernel_span {X ι : Type*} [Fintype ι] {m : ℕ}
    (k : Fin (m + 1) → X → X → ℝ) (c : ι → ℝ)
    (s : ι → X × EuclideanSpace ℝ (Fin m)) :
    IsAffineInControl (fun x u ↦ ∑ r : ι, c r * adpKernel k (s r) (x, u)) :=
  isAffineInControl_finset_sum Finset.univ
    (fun r x u ↦ c r * adpKernel k (s r) (x, u))
    fun r _ ↦ isAffineInControl_const_mul (isAffineInControl_adpKernel_section k (s r)) (c r)

private lemma isAffineInControl_adKernel_section {V : Type*} [Sub V] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (s₀ : V × EuclideanSpace ℝ (Fin m)) :
    IsAffineInControl (fun x u ↦ adKernel κ s₀ (x, u)) := by
  rw [isAffineInControl_iff_augControl]
  intro x
  refine ⟨WithLp.toLp 2 (fun j : Fin (m + 1) ↦
    ∑ i : Fin (m + 1), (augControl s₀.2).ofLp i * adKernelMatrix κ s₀.1 x i j), fun u ↦ ?_⟩
  rw [adKernel_apply, Finset.sum_comm]
  symm
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every finite linear combination `fun x u ↦ ∑ r, c r * adKernel κ (s r) (x, u)` of AD
kernel sections is affine in the control input `u`. -/
theorem isAffineInControl_adKernel_span {V ι : Type*} [Sub V] [Fintype ι] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (c : ι → ℝ)
    (s : ι → V × EuclideanSpace ℝ (Fin m)) :
    IsAffineInControl (fun x u ↦ ∑ r : ι, c r * adKernel κ (s r) (x, u)) :=
  isAffineInControl_finset_sum Finset.univ
    (fun r x u ↦ c r * adKernel κ (s r) (x, u))
    fun r _ ↦ isAffineInControl_const_mul (isAffineInControl_adKernel_section κ (s r)) (c r)

/-- Coordinatewise next-state map `fun x u ↦ (dyn.rhs x u).ofLp j` of a discrete-time
control-affine system is affine in control. -/
theorem isAffineInControl_discreteCoord {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (j : Fin n) :
    IsAffineInControl (fun x u ↦ (dyn.rhs x u).ofLp j) := by
  intro x
  refine ⟨WithLp.toLp 2 (fun i : Fin m ↦ dyn.actuation x j i), (dyn.drift x).ofLp j,
    fun u ↦ ?_⟩
  dsimp only
  rw [ControlAffineDynamics.rhs_apply, PiLp.inner_apply, mulVec, dotProduct, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private def coordCLM (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j

/-- Coordinatewise trajectory velocity along a continuous-time control-affine trajectory
`HasDerivAt γ (dyn.rhs (γ t) u) t`. -/
theorem hasDerivAt_coord_of_hasDerivAt_rhs {n m : ℕ} (dyn : ControlAffineDynamics n m)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hγ : HasDerivAt γ (dyn.rhs (γ t) u) t) (j : Fin n) :
    HasDerivAt (fun s ↦ (γ s).ofLp j) ((dyn.rhs (γ t) u).ofLp j) t :=
  (coordCLM n j).hasFDerivAt.comp_hasDerivAt t hγ

/-- Coordinatewise derivative identity `deriv (fun s ↦ (γ s).ofLp j) t = (dyn.rhs (γ t) u).ofLp j`
when `HasDerivAt γ (dyn.rhs (γ t) u) t`. -/
theorem deriv_coord_of_hasDerivAt_rhs {n m : ℕ} (dyn : ControlAffineDynamics n m)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hγ : HasDerivAt γ (dyn.rhs (γ t) u) t) (j : Fin n) :
    deriv (fun s ↦ (γ s).ofLp j) t = (dyn.rhs (γ t) u).ofLp j :=
  (hasDerivAt_coord_of_hasDerivAt_rhs dyn hγ j).deriv

/-- Coordinatewise time derivative `fun x u ↦ deriv (fun s ↦ (γ x u s).ofLp j) t` along
continuous-time control-affine trajectories `γ x u` passing through `x` at time `t` is affine in
control. -/
theorem isAffineInControl_derivCoord {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (hγ : ∀ x u, HasDerivAt (γ x u) (dyn.rhs (γ x u t) u) t)
    (hx : ∀ x u, γ x u t = x) (j : Fin n) :
    IsAffineInControl (fun x u ↦ deriv (fun s ↦ (γ x u s).ofLp j) t) := by
  have heq : (fun x u ↦ deriv (fun s ↦ (γ x u s).ofLp j) t) =
      fun x u ↦ (dyn.rhs x u).ofLp j := by
    ext x u
    rw [deriv_coord_of_hasDerivAt_rhs dyn (hγ x u) j, hx x u]
  rw [heq]
  exact isAffineInControl_discreteCoord dyn j

/-- Coordinatewise state increment `fun x u ↦ ((dyn.rhs x u) - x).ofLp j` is affine in
control. -/
theorem isAffineInControl_finiteDiffCoord {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (j : Fin n) :
    IsAffineInControl (fun x u ↦ ((dyn.rhs x u) - x).ofLp j) := by
  intro x
  obtain ⟨a, b, hab⟩ := isAffineInControl_discreteCoord dyn j x
  refine ⟨a, b - x.ofLp j, fun u ↦ ?_⟩
  have hu := hab u
  dsimp only at hu ⊢
  rw [PiLp.sub_apply, hu]
  ring

/-- Coordinatewise forward Euler step difference `fun x u ↦ ((x + dt • dyn.rhs x u) - x).ofLp j`
is affine in control for any step size `dt : ℝ`. -/
theorem isAffineInControl_eulerFiniteDiffCoord {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (dt : ℝ) (j : Fin n) :
    IsAffineInControl (fun x u ↦ ((x + dt • dyn.rhs x u) - x).ofLp j) := by
  intro x
  obtain ⟨a, b, hab⟩ := isAffineInControl_discreteCoord dyn j x
  refine ⟨dt • a, dt * b, fun u ↦ ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, hab u, real_inner_smul_left]
  ring

/-- Chain rule along a control-affine trajectory: if `C` has gradient `g` at `γ t` and
`HasDerivAt γ (dyn.rhs (γ t) u) t`, then `C ∘ γ` has derivative `lieDeriv C dyn (γ t) u` at
`t`. -/
theorem hasDerivAt_comp_certificate {n m : ℕ} {C : EuclideanSpace ℝ (Fin n) → ℝ}
    {dyn : ControlAffineDynamics n m} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hC : HasGradientAt C g (γ t)) (hγ : HasDerivAt γ (dyn.rhs (γ t) u) t) :
    HasDerivAt (C ∘ γ) (lieDeriv C dyn (γ t) u) t := by
  have hcomp : HasDerivAt (C ∘ γ) ⟪g, dyn.rhs (γ t) u⟫_ℝ t := by
    simpa [InnerProductSpace.toDual_apply_apply] using hC.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [← hC.gradient, ← lieDeriv_def] at hcomp

/-- Homogeneous augmented-control expansion of the certificate Lie derivative:
`lieDeriv C dyn x u = ⟪φ_C(x), augControl u⟫_ℝ`, where
`φ_C(x) = [(dyn.actuation x)ᵀ *ᵥ ∇C(x), ⟪∇C(x), dyn.drift x⟫]ᵀ`. -/
theorem lieDeriv_eq_inner_augControl {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    lieDeriv C dyn x u =
      ⟪WithLp.toLp 2 (@Fin.snoc _ (fun _ ↦ ℝ) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp)
        ⟪gradient C x, dyn.drift x⟫_ℝ), augControl u⟫_ℝ := by
  rw [lieDeriv_eq_inner_add]
  symm
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, augControl_castSucc, augControl_last,
    @Fin.snoc_castSucc _ (fun _ ↦ ℝ), @Fin.snoc_last _ (fun _ ↦ ℝ), one_mul]
  congr 1

/-- Residual certificate time derivative `fun x u ↦ lieDeriv C dyn x u - lieDeriv C nomDyn x u`
between true dynamics `dyn` and nominal dynamics `nomDyn` is affine in control. -/
theorem isAffineInControl_residualCertDeriv {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (dyn nomDyn : ControlAffineDynamics n m) :
    IsAffineInControl (fun x u ↦ lieDeriv C dyn x u - lieDeriv C nomDyn x u) := by
  let resDyn : ControlAffineDynamics n m :=
    { drift := fun x ↦ dyn.drift x - nomDyn.drift x
      actuation := fun x ↦ dyn.actuation x - nomDyn.actuation x }
  have heq : (fun x u ↦ lieDeriv C dyn x u - lieDeriv C nomDyn x u) = lieDeriv C resDyn := by
    ext x u
    simp only [lieDeriv_def, ControlAffineDynamics.rhs_def, resDyn]
    have hrhs : (dyn.drift x - nomDyn.drift x) +
        WithLp.toLp 2 ((dyn.actuation x - nomDyn.actuation x) *ᵥ u.ofLp) =
        (dyn.drift x + WithLp.toLp 2 (dyn.actuation x *ᵥ u.ofLp)) -
          (nomDyn.drift x + WithLp.toLp 2 (nomDyn.actuation x *ᵥ u.ofLp)) := by
      ext i
      simp [sub_mulVec]
      ring
    rw [hrhs, inner_sub_right]
  rw [heq]
  exact isAffineInControl_lieDeriv C resDyn

/-- Divided-difference continuous-time coordinate approximation
`fun x u ↦ ((x + dt • dyn.rhs x u) - x).ofLp j / dt` is affine in control for any step
size `dt : ℝ`. -/
theorem isAffineInControl_dividedDiffCoord {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (dt : ℝ) (j : Fin n) :
    IsAffineInControl (fun x u ↦ ((x + dt • dyn.rhs x u) - x).ofLp j / dt) := by
  have heq : (fun x u ↦ ((x + dt • dyn.rhs x u) - x).ofLp j / dt) =
      fun x u ↦ dt⁻¹ * ((x + dt • dyn.rhs x u) - x).ofLp j := by
    ext x u
    rw [div_eq_inv_mul]
  rw [heq]
  exact isAffineInControl_const_mul (isAffineInControl_eulerFiniteDiffCoord dyn dt j) dt⁻¹

/-- Forward divided-difference approximation
`fun x u ↦ (⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt`
for a linear certificate function `x ↦ ⟪c, x⟫_ℝ` is affine in control. -/
theorem isAffineInControl_dividedDiff_linearCert {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (dyn : ControlAffineDynamics n m) (dt : ℝ) :
    IsAffineInControl (fun x u ↦ (⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt) := by
  intro x
  obtain ⟨a, b, hab⟩ := isAffineInControl_lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) dyn x
  refine ⟨(dt / dt) • a, (dt / dt) * b, fun u ↦ ?_⟩
  dsimp only
  have hlin : ⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ = dt * ⟪c, dyn.rhs x u⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
    ring
  have hlie : ⟪c, dyn.rhs x u⟫_ℝ = ⟪a, u⟫_ℝ + b := by
    have hu := hab u
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ) c x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c).hasFDerivAt
    rwa [lieDeriv_def, hgrad.gradient] at hu
  rw [hlin, hlie, real_inner_smul_left]
  ring

/-- For `dt ≠ 0`, the forward divided-difference approximation
`(⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt` for a linear certificate `y ↦ ⟪c, y⟫_ℝ` equals
its exact Lie derivative `lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) dyn x u`. -/
theorem dividedDiff_linearCert_eq_lieDeriv {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (dyn : ControlAffineDynamics n m) {dt : ℝ} (hdt : dt ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt =
      lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) dyn x u := by
  have hlin : ⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ = dt * ⟪c, dyn.rhs x u⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
    ring
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ) c x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c).hasFDerivAt
  rw [hlin, mul_div_cancel_left₀ _ hdt, lieDeriv_def, hgrad.gradient]

/-- Residual finite-difference certificate regression target
`fun x u ↦ (⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt -`
`lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) nomDyn x u` is affine in control. -/
theorem isAffineInControl_residualLinearCertFiniteDiff {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (dyn nomDyn : ControlAffineDynamics n m) (dt : ℝ) :
    IsAffineInControl (fun x u ↦
      (⟪c, x + dt • dyn.rhs x u⟫_ℝ - ⟪c, x⟫_ℝ) / dt -
        lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) nomDyn x u) := by
  intro x
  obtain ⟨a₁, b₁, h₁⟩ := isAffineInControl_dividedDiff_linearCert c dyn dt x
  obtain ⟨a₂, b₂, h₂⟩ := isAffineInControl_lieDeriv (fun y ↦ ⟪c, y⟫_ℝ) nomDyn x
  refine ⟨a₁ - a₂, b₁ - b₂, fun u ↦ ?_⟩
  have hu₁ := h₁ u
  have hu₂ := h₂ u
  dsimp only at hu₁ hu₂ ⊢
  rw [hu₁, hu₂, inner_sub_left]
  ring

/-- General finite-difference residual certificate regression target
`fun x u ↦ (C (xNext x) - C x) / dt - lieDeriv C nomDyn x u` for any certificate function
`C : EuclideanSpace ℝ (Fin n) → ℝ` and state-only successor map
`xNext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` (so `xNext x` is independent of
`u`, matching a constant-in-`u` transition) is affine in control. -/
theorem isAffineInControl_residualCertFiniteDiff {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (nomDyn : ControlAffineDynamics n m)
    (xNext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (dt : ℝ) :
    IsAffineInControl (fun x u ↦ (C (xNext x) - C x) / dt - lieDeriv C nomDyn x u) := by
  intro x
  obtain ⟨a, b, hab⟩ := isAffineInControl_lieDeriv C nomDyn x
  refine ⟨-a, (C (xNext x) - C x) / dt - b, fun u ↦ ?_⟩
  have hu := hab u
  dsimp only at hu ⊢
  rw [hu, inner_neg_left]
  ring

/-- Fixed-successor finite-difference residual certificate regression target
`fun x u ↦ (C xNext - C x) / dt - lieDeriv C nomDyn x u` (with `xNext` constant in both `x` and
`u`) is affine in control. -/
theorem isAffineInControl_residualCertFiniteDiff_point {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (nomDyn : ControlAffineDynamics n m)
    (xNext : EuclideanSpace ℝ (Fin n)) (dt : ℝ) :
    IsAffineInControl (fun x u ↦ (C xNext - C x) / dt - lieDeriv C nomDyn x u) :=
  isAffineInControl_residualCertFiniteDiff C nomDyn (fun _ ↦ xNext) dt

/-- Coordinatewise residual error dynamics `fun x u ↦ (dyn.rhs x u - nomDyn.rhs x u).ofLp j`
between true dynamics `dyn` and nominal dynamics `nomDyn` is affine in control. -/
theorem isAffineInControl_residualStateCoord {n m : ℕ}
    (dyn nomDyn : ControlAffineDynamics n m) (j : Fin n) :
    IsAffineInControl (fun x u ↦ (dyn.rhs x u - nomDyn.rhs x u).ofLp j) := by
  intro x
  obtain ⟨a₁, b₁, h₁⟩ := isAffineInControl_discreteCoord dyn j x
  obtain ⟨a₂, b₂, h₂⟩ := isAffineInControl_discreteCoord nomDyn j x
  refine ⟨a₁ - a₂, b₁ - b₂, fun u ↦ ?_⟩
  have hu₁ := h₁ u
  have hu₂ := h₂ u
  dsimp only at hu₁ hu₂ ⊢
  rw [PiLp.sub_apply, hu₁, hu₂, inner_sub_left]
  ring

/-- Synthetic control-affine benchmark function `h_m(x, u)`:
`3 sin(2π xᵀ w₁) - 2 sin(4π xᵀ w₂) + ∑ j, (γ_j sin(2π xᵀ w_{j+2})) u_j`. -/
noncomputable def syntheticControlAffineBenchmark {n m : ℕ}
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (wInput : Fin m → EuclideanSpace ℝ (Fin n))
    (γ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  3 * Real.sin (2 * Real.pi * ⟪w₁, x⟫_ℝ) - 2 * Real.sin (4 * Real.pi * ⟪w₂, x⟫_ℝ) +
    ∑ j : Fin m, (γ j * Real.sin (2 * Real.pi * ⟪wInput j, x⟫_ℝ)) * u.ofLp j

/-- The synthetic benchmark function `syntheticControlAffineBenchmark` is affine in the control
input `u`. -/
theorem isAffineInControl_syntheticControlAffineBenchmark {n m : ℕ}
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (wInput : Fin m → EuclideanSpace ℝ (Fin n))
    (γ : Fin m → ℝ) :
    IsAffineInControl (syntheticControlAffineBenchmark w₁ w₂ wInput γ) := by
  intro x
  refine ⟨WithLp.toLp 2 (fun j : Fin m ↦ γ j * Real.sin (2 * Real.pi * ⟪wInput j, x⟫_ℝ)),
    3 * Real.sin (2 * Real.pi * ⟪w₁, x⟫_ℝ) - 2 * Real.sin (4 * Real.pi * ⟪w₂, x⟫_ℝ), fun u ↦ ?_⟩
  dsimp only [syntheticControlAffineBenchmark]
  have hinner :
      ⟪WithLp.toLp 2 (fun j : Fin m ↦ γ j * Real.sin (2 * Real.pi * ⟪wInput j, x⟫_ℝ)), u⟫_ℝ =
        ∑ j : Fin m, (γ j * Real.sin (2 * Real.pi * ⟪wInput j, x⟫_ℝ)) * u.ofLp j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, add_comm]

end ControlAffineness

/-! ### 2. Ridge Regression Optimality, Woodbury Kernel Trick, and RKHS Realization -/

section KernelTrickAndRKHS

/-- Adding a positive scalar multiple of the identity `reg • 1` (`0 < reg`) to a positive
semidefinite real matrix yields a strictly positive definite matrix. -/
theorem posDef_gram_add_smul_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    (K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul hreg)

private lemma posSemidef_transpose_mul_self {N D : ℕ} (Φ : Matrix (Fin N) (Fin D) ℝ) :
    (Φᵀ * Φ).PosSemidef := by
  refine TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun r : Fin D ↦ WithLp.toLp 2 (fun i : Fin N ↦ Φ i r)) fun r s ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma posSemidef_mul_transpose_self {N D : ℕ} (Φ : Matrix (Fin N) (Fin D) ℝ) :
    (Φ * Φᵀ).PosSemidef := by
  refine TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun i : Fin N ↦ WithLp.toLp 2 (fun r : Fin D ↦ Φ i r)) fun i j ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma inv_gram_mul_transpose {N D : ℕ} (Φ : Matrix (Fin N) (Fin D) ℝ)
    {reg : ℝ} (hreg : 0 < reg) :
    (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ * Φᵀ =
      Φᵀ * (Φ * Φᵀ + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
  let A : Matrix (Fin D) (Fin D) ℝ := Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)
  let B : Matrix (Fin N) (Fin N) ℝ := Φ * Φᵀ + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hA : IsUnit A := (posDef_gram_add_smul_one (posSemidef_transpose_mul_self Φ) hreg).isUnit
  have hB : IsUnit B := (posDef_gram_add_smul_one (posSemidef_mul_transpose_self Φ) hreg).isUnit
  have hInvA : Invertible A := hA.invertible
  have hInvB : Invertible B := hB.invertible
  have hAB : A * Φᵀ = Φᵀ * B := by
    simp only [A, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc A⁻¹ * Φᵀ
      = A⁻¹ * (Φᵀ * (B * B⁻¹)) := by rw [Matrix.mul_inv_of_invertible B, Matrix.mul_one]
    _ = A⁻¹ * ((Φᵀ * B) * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * ((A * Φᵀ) * B⁻¹) := by rw [hAB]
    _ = (A⁻¹ * A) * (Φᵀ * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Φᵀ * B⁻¹ := by rw [Matrix.inv_mul_of_invertible A, Matrix.one_mul]

private lemma ridgeLoss_sub_eq {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (wHat w : EuclideanSpace ℝ (Fin D)) :
    let Φ := featureDesignMatrix φ s
    let r := w.ofLp - wHat.ofLp
    let g := (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ wHat.ofLp - Φᵀ *ᵥ z
    ridgeLoss φ s z reg w - ridgeLoss φ s z reg wHat =
      dotProduct (Φ *ᵥ r) (Φ *ᵥ r) + reg * dotProduct r r + 2 * dotProduct g r := by
  intro Φ r g
  have hinner : ∀ i : Fin N, ⟪φ (s i), w⟫_ℝ = (Φ *ᵥ wHat.ofLp) i + (Φ *ᵥ r) i := fun i ↦ by
    rw [PiLp.inner_apply]
    simp only [Φ, r, Matrix.mulVec, dotProduct, featureDesignMatrix_apply, Pi.sub_apply,
      RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hinnerHat : ∀ i : Fin N, ⟪φ (s i), wHat⟫_ℝ = (Φ *ᵥ wHat.ofLp) i := fun i ↦ by
    rw [PiLp.inner_apply]
    simp only [Φ, Matrix.mulVec, dotProduct, featureDesignMatrix_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  have hsum_sq : (∑ i : Fin N, (⟪φ (s i), w⟫_ℝ - z i) ^ 2) -
      (∑ i : Fin N, (⟪φ (s i), wHat⟫_ℝ - z i) ^ 2) =
      dotProduct (Φ *ᵥ r) (Φ *ᵥ r) +
        2 * dotProduct ((Φᵀ * Φ) *ᵥ wHat.ofLp - Φᵀ *ᵥ z) r := by
    rw [← Finset.sum_sub_distrib]
    have hterm : (∑ i : Fin N, ((⟪φ (s i), w⟫_ℝ - z i) ^ 2 - (⟪φ (s i), wHat⟫_ℝ - z i) ^ 2)) =
        dotProduct (Φ *ᵥ r) (Φ *ᵥ r) + 2 * dotProduct (Φ *ᵥ wHat.ofLp - z) (Φ *ᵥ r) := by
      simp only [hinner, hinnerHat, dotProduct, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hterm]
    congr 1
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  have hnorm_sq : reg * ‖w‖ ^ 2 - reg * ‖wHat‖ ^ 2 =
      reg * dotProduct r r + 2 * dotProduct (reg • wHat.ofLp) r := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [ridgeLoss_def, ridgeLoss_def]
  have hg_dot : dotProduct g r =
      dotProduct ((Φᵀ * Φ) *ᵥ wHat.ofLp - Φᵀ *ᵥ z) r + dotProduct (reg • wHat.ofLp) r := by
    have hg_eq : g = ((Φᵀ * Φ) *ᵥ wHat.ofLp - Φᵀ *ᵥ z) + reg • wHat.ofLp := by
      simp only [g, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      abel
    rw [hg_eq, add_dotProduct]
  linarith

/-- Normal-equation characterization for ridge regression: for `0 ≤ reg`, `wHat` minimizes
`ridgeLoss φ s z reg` if and only if `(Φᵀ * Φ + reg • 1) *ᵥ wHat.ofLp = Φᵀ *ᵥ z`. -/
theorem isMinOn_ridgeLoss_iff_normalEq {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 ≤ reg) (wHat : EuclideanSpace ℝ (Fin D)) :
    IsMinOn (ridgeLoss φ s z reg) Set.univ wHat ↔
      let Φ := featureDesignMatrix φ s
      (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ wHat.ofLp = Φᵀ *ᵥ z := by
  dsimp only
  set Φ := featureDesignMatrix φ s
  set g : Fin D → ℝ := (Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ wHat.ofLp - Φᵀ *ᵥ z
  constructor
  · intro hmin
    have hg0 : g = 0 := by
      by_contra hg
      have hgg_pos : 0 < dotProduct g g := by
        have hex : ∃ d : Fin D, g d ≠ 0 := by
          by_contra h
          apply hg
          ext d
          by_contra hd
          exact h ⟨d, hd⟩
        obtain ⟨d₀, hd₀⟩ := hex
        have hpos : 0 < g d₀ * g d₀ := mul_self_pos.mpr hd₀
        have hle : g d₀ * g d₀ ≤ ∑ d : Fin D, g d * g d :=
          Finset.single_le_sum (fun d _ ↦ mul_self_nonneg (g d)) (Finset.mem_univ d₀)
        exact lt_of_lt_of_le hpos hle
      let denom : ℝ := dotProduct (Φ *ᵥ g) (Φ *ᵥ g) + reg * dotProduct g g
      have hdenom_pos : 0 < denom := by
        have h1 : 0 ≤ dotProduct (Φ *ᵥ g) (Φ *ᵥ g) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        rcases hreg.eq_or_lt with hreg0 | hreg_pos
        · have hg_eq : g = Φᵀ *ᵥ (Φ *ᵥ wHat.ofLp - z) := by
            simp only [g, ← hreg0, zero_smul, add_zero, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
          have hdot_eq : dotProduct g g = dotProduct (Φ *ᵥ wHat.ofLp - z) (Φ *ᵥ g) := by
            calc dotProduct g g
                = dotProduct (Φᵀ *ᵥ (Φ *ᵥ wHat.ofLp - z)) g := congrArg (dotProduct · g) hg_eq
              _ = dotProduct ((Φ *ᵥ wHat.ofLp - z) ᵥ* Φ) g := by rw [Matrix.mulVec_transpose]
              _ = dotProduct (Φ *ᵥ wHat.ofLp - z) (Φ *ᵥ g) := (Matrix.dotProduct_mulVec _ _ _).symm
          have hΦg_ne : dotProduct (Φ *ᵥ g) (Φ *ᵥ g) ≠ 0 := by
            intro hzero
            have hcoord : ∀ i : Fin N, (Φ *ᵥ g) i = 0 := fun i ↦ by
              have hsq : (Φ *ᵥ g) i * (Φ *ᵥ g) i = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp
                  hzero i (Finset.mem_univ i)
              exact mul_self_eq_zero.mp hsq
            have hΦg0 : Φ *ᵥ g = 0 := funext hcoord
            rw [hΦg0, dotProduct_zero] at hdot_eq
            linarith
          have h1_pos : 0 < dotProduct (Φ *ᵥ g) (Φ *ᵥ g) := lt_of_le_of_ne h1 hΦg_ne.symm
          have hreg_mul : reg * dotProduct g g = 0 := by simp [← hreg0]
          linarith
        · have h2 : 0 < reg * dotProduct g g := mul_pos hreg_pos hgg_pos
          linarith
      let t : ℝ := -(dotProduct g g) / denom
      let w : EuclideanSpace ℝ (Fin D) := wHat + WithLp.toLp 2 (t • g)
      have hr : w.ofLp - wHat.ofLp = t • g := by
        ext d
        simp [w]
      have hdiff := ridgeLoss_sub_eq φ s z reg wHat w
      change ridgeLoss φ s z reg w - ridgeLoss φ s z reg wHat =
        dotProduct (Φ *ᵥ (w.ofLp - wHat.ofLp)) (Φ *ᵥ (w.ofLp - wHat.ofLp)) +
          reg * dotProduct (w.ofLp - wHat.ofLp) (w.ofLp - wHat.ofLp) +
          2 * dotProduct g (w.ofLp - wHat.ofLp) at hdiff
      simp only [hr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hdiff
      have hquad : t * (t * dotProduct (Φ *ᵥ g) (Φ *ᵥ g)) +
          reg * (t * (t * dotProduct g g)) + 2 * (t * dotProduct g g) =
          -(dotProduct g g ^ 2 / denom) := by
        dsimp only [t, denom]
        field_simp [hdenom_pos.ne']
        ring
      have hneg : ridgeLoss φ s z reg w - ridgeLoss φ s z reg wHat < 0 := by
        rw [hdiff, hquad]
        have hnum : 0 < dotProduct g g ^ 2 := sq_pos_of_pos hgg_pos
        linarith [div_pos hnum hdenom_pos]
      have hle := hmin (Set.mem_univ w)
      change ridgeLoss φ s z reg wHat ≤ ridgeLoss φ s z reg w at hle
      linarith
    exact sub_eq_zero.mp hg0
  · intro hnorm w _
    have hg0 : g = 0 := sub_eq_zero.mpr hnorm
    have hdiff := ridgeLoss_sub_eq φ s z reg wHat w
    change ridgeLoss φ s z reg w - ridgeLoss φ s z reg wHat =
      dotProduct (Φ *ᵥ (w.ofLp - wHat.ofLp)) (Φ *ᵥ (w.ofLp - wHat.ofLp)) +
        reg * dotProduct (w.ofLp - wHat.ofLp) (w.ofLp - wHat.ofLp) +
        2 * dotProduct g (w.ofLp - wHat.ofLp) at hdiff
    rw [hg0, zero_dotProduct, mul_zero, add_zero] at hdiff
    have h1 : 0 ≤ dotProduct (Φ *ᵥ (w.ofLp - wHat.ofLp)) (Φ *ᵥ (w.ofLp - wHat.ofLp)) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ reg * dotProduct (w.ofLp - wHat.ofLp) (w.ofLp - wHat.ofLp) :=
      mul_nonneg hreg (Finset.sum_nonneg fun d _ ↦ mul_self_nonneg _)
    change ridgeLoss φ s z reg wHat ≤ ridgeLoss φ s z reg w
    linarith

/-- Existence, uniqueness, and closed-form prediction identity for ridge regression (`0 < reg`):
there exists a unique `wHat` minimizing `ridgeLoss φ s z reg`, and for every test point `sTest`,
`rfPosteriorMean φ s z reg sTest = ⟪wHat, φ sTest⟫_ℝ`. -/
theorem existsUnique_isMinOn_ridgeLoss {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 < reg) :
    ∃! wHat : EuclideanSpace ℝ (Fin D),
      IsMinOn (ridgeLoss φ s z reg) Set.univ wHat ∧
        ∀ sTest : S, rfPosteriorMean φ s z reg sTest = ⟪wHat, φ sTest⟫_ℝ := by
  set Φ := featureDesignMatrix φ s
  let A : Matrix (Fin D) (Fin D) ℝ := Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hInvA : Invertible A :=
    (posDef_gram_add_smul_one (posSemidef_transpose_mul_self Φ) hreg).isUnit.invertible
  let wHat : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (A⁻¹ *ᵥ (Φᵀ *ᵥ z))
  have hwHat_norm : A *ᵥ wHat.ofLp = Φᵀ *ᵥ z := by
    calc A *ᵥ wHat.ofLp
        = (A * A⁻¹) *ᵥ (Φᵀ *ᵥ z) := Matrix.mulVec_mulVec (Φᵀ *ᵥ z) A A⁻¹
      _ = (1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ (Φᵀ *ᵥ z) := by rw [Matrix.mul_inv_of_invertible A]
      _ = Φᵀ *ᵥ z := Matrix.one_mulVec _
  refine ⟨wHat, ⟨(isMinOn_ridgeLoss_iff_normalEq φ s z hreg.le wHat).mpr hwHat_norm,
    fun sTest ↦ ?_⟩,
    fun w ⟨hw_min, _⟩ ↦ ?_⟩
  · rw [rfPosteriorMean_def, PiLp.inner_apply]
    dsimp only [wHat, Φ, A]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  · have hw_norm := (isMinOn_ridgeLoss_iff_normalEq φ s z hreg.le w).mp hw_min
    have hof : w.ofLp = wHat.ofLp := by
      calc w.ofLp = (A⁻¹ * A) *ᵥ w.ofLp := by
              rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ w.ofLp) := (Matrix.mulVec_mulVec w.ofLp A⁻¹ A).symm
        _ = A⁻¹ *ᵥ (Φᵀ *ᵥ z) := by rw [hw_norm]
        _ = wHat.ofLp := rfl
    exact PiLp.ext (congr_fun hof)

/-- Woodbury push-through identity for ridge regression: for `0 < reg`, the primal ridge
prediction `φ(sTest)ᵀ (Φᵀ Φ + reg • I_D)⁻¹ Φᵀ z` equals the dual prediction
`(Φ φ(sTest))ᵀ (Φ Φᵀ + reg • I_N)⁻¹ z`. -/
theorem rfPosteriorMean_eq_woodbury {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    rfPosteriorMean φ s z reg sTest =
      let Φ := featureDesignMatrix φ s
      dotProduct (Φ *ᵥ (φ sTest).ofLp)
        ((Φ * Φᵀ + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ z) := by
  dsimp only
  rw [rfPosteriorMean_def]
  dsimp only
  set Φ := featureDesignMatrix φ s
  set v := (φ sTest).ofLp
  rw [Matrix.mulVec_mulVec, inv_gram_mul_transpose Φ hreg, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma featureDesignMatrix_mul_transpose {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (k : S → S → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) (s : Fin N → S) :
    featureDesignMatrix φ s * (featureDesignMatrix φ s)ᵀ = kernelGramMatrix k s := by
  ext i j
  rw [Matrix.mul_apply, kernelGramMatrix_apply, ← hk (s i) (s j), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.transpose_apply, featureDesignMatrix_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma featureDesignMatrix_mulVec {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (k : S → S → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) (s : Fin N → S) (sTest : S) :
    featureDesignMatrix φ s *ᵥ (φ sTest).ofLp = kernelEvalVec k s sTest := by
  ext i
  rw [Matrix.mulVec, dotProduct, kernelEvalVec_apply, ← hk (s i) sTest, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [featureDesignMatrix_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Equivalence between random-feature posterior mean and Gaussian-process posterior mean when
`0 < reg` and `k a b = ⟪φ a, φ b⟫_ℝ`. -/
theorem rfPosteriorMean_eq_gpPosteriorMean {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (k : S → S → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → S) (z : Fin N → ℝ) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    rfPosteriorMean φ s z reg sTest = gpPosteriorMean k s z reg sTest := by
  rw [rfPosteriorMean_eq_woodbury φ s z hreg sTest, gpPosteriorMean_def]
  dsimp only
  rw [featureDesignMatrix_mul_transpose φ k hk s, featureDesignMatrix_mulVec φ k hk s sTest]
  set B : Matrix (Fin N) (Fin N) ℝ := kernelGramMatrix k s + reg • 1
  set w : Fin N → ℝ := kernelEvalVec k s sTest
  have hB : B.PosDef := by
    have hB' : (featureDesignMatrix φ s * (featureDesignMatrix φ s)ᵀ + reg • 1).PosDef :=
      posDef_gram_add_smul_one (posSemidef_mul_transpose_self _) hreg
    rwa [featureDesignMatrix_mul_transpose φ k hk s] at hB'
  have hBinv_T : B⁻¹ᵀ = B⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB.inv.isHermitian.eq
  calc dotProduct w (B⁻¹ *ᵥ z)
      = dotProduct (w ᵥ* B⁻¹) z := Matrix.dotProduct_mulVec w B⁻¹ z
    _ = dotProduct (B⁻¹ᵀ *ᵥ w) z := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (B⁻¹ *ᵥ w) z := by rw [hBinv_T]
    _ = dotProduct z (B⁻¹ *ᵥ w) := dotProduct_comm _ z

/-- Equivalence between random-feature posterior variance and Gaussian-process posterior variance
when `0 < reg` and `k a b = ⟪φ a, φ b⟫_ℝ`. -/
theorem rfPosteriorVar_eq_gpPosteriorVar {S : Type*} {N D : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin D)) (k : S → S → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    rfPosteriorVar φ s reg sTest = gpPosteriorVar k s reg sTest := by
  rw [rfPosteriorVar_def, gpPosteriorVar_def]
  dsimp only
  rw [← featureDesignMatrix_mul_transpose φ k hk s, ← featureDesignMatrix_mulVec φ k hk s sTest,
    ← hk sTest sTest]
  set Φ := featureDesignMatrix φ s
  set v := (φ sTest).ofLp
  set A : Matrix (Fin D) (Fin D) ℝ := Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ)
  set B : Matrix (Fin N) (Fin N) ℝ := Φ * Φᵀ + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hA : IsUnit A := (posDef_gram_add_smul_one (posSemidef_transpose_mul_self Φ) hreg).isUnit
  have hInvA : Invertible A := hA.invertible
  have hvv : ⟪φ sTest, φ sTest⟫_ℝ = dotProduct v v := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [v, sq]
  have hmat : Φᵀ * B⁻¹ * Φ = (1 : Matrix (Fin D) (Fin D) ℝ) - reg • A⁻¹ := by
    calc Φᵀ * B⁻¹ * Φ
        = (Φᵀ * B⁻¹) * Φ := rfl
      _ = (A⁻¹ * Φᵀ) * Φ := by rw [inv_gram_mul_transpose Φ hreg]
      _ = A⁻¹ * (Φᵀ * Φ) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ * (A - reg • (1 : Matrix (Fin D) (Fin D) ℝ)) := by
          congr 1; simp [A]
      _ = A⁻¹ * A - A⁻¹ * (reg • (1 : Matrix (Fin D) (Fin D) ℝ)) := by
          rw [Matrix.mul_sub]
      _ = 1 - reg • A⁻¹ := by
          rw [Matrix.inv_mul_of_invertible A, Matrix.mul_smul, Matrix.mul_one]
  have hquad : dotProduct (Φ *ᵥ v) (B⁻¹ *ᵥ (Φ *ᵥ v)) =
      dotProduct v v - reg * dotProduct v (A⁻¹ *ᵥ v) := by
    calc dotProduct (Φ *ᵥ v) (B⁻¹ *ᵥ (Φ *ᵥ v))
        = dotProduct v (Φᵀ *ᵥ (B⁻¹ *ᵥ (Φ *ᵥ v))) := by
          symm
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct v ((Φᵀ * B⁻¹ * Φ) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct v (((1 : Matrix (Fin D) (Fin D) ℝ) - reg • A⁻¹) *ᵥ v) := by
          rw [hmat]
      _ = dotProduct v (v - reg • (A⁻¹ *ᵥ v)) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      _ = dotProduct v v - reg * dotProduct v (A⁻¹ *ᵥ v) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hvv, hquad]
  ring

/-- Any scalar kernel realized by inner products `⟪φ s, φ s'⟫_ℝ = k s s'` in a real
pre-inner-product space `E₀` is positive semidefinite and is the reproducing kernel of a complete
scalar RKHS. -/
theorem exists_scalar_rkhs_of_inner {S : Type u} {E₀ : Type v}
    [SeminormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    (φ : S → E₀) (k : S → S → ℝ) (h : ∀ s s', ⟪φ s, φ s'⟫_ℝ = k s s') :
    Matrix.PosSemidef k ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H S ℝ),
        ∀ s s', RKHS.kernel H s s' 1 = k s s' := by
  have hk : Matrix.PosSemidef k := TauCeti.posSemidef_of_inner_eq h
  exact ⟨hk, ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 4).mp hk⟩

/-- Non-degenerate joint intended-domain inhabitation (`n = 2`, `m = 1`, `N = 2`, `D = 2`,
`reg = 1 > 0`) for trajectory derivative control-affineness, certificate chain rule, unique ridge
regression optimality, and RF-to-GP posterior mean equivalence. -/
theorem controlAffineModels_joint_domain_inhabited :
    let dyn : ControlAffineDynamics 2 1 :=
      { drift := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, -x.ofLp 0]
        actuation := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else 1 }
    let t : ℝ := 0
    let γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ →
        EuclideanSpace ℝ (Fin 2) :=
      fun x u s ↦ x + (s - t) • dyn.rhs x u
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪c, y⟫_ℝ
    let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q.1.ofLp 0 + 1, q.2.ofLp 0]
    let k : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun a b ↦ ⟪φ a, φ b⟫_ℝ
    let s : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      ![(0, WithLp.toLp 2 ![0]), (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1])]
    let z : Fin 2 → ℝ := ![1, 2]
    let sTest : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1])
    s 0 ≠ s 1 ∧
      z ≠ 0 ∧
      c ≠ 0 ∧
      dyn.actuation 0 ≠ 0 ∧
      (∀ j : Fin 2, IsAffineInControl (fun x u ↦ deriv (fun τ ↦ (γ x u τ).ofLp j) t)) ∧
      (∀ x u, HasDerivAt (C ∘ γ x u) (lieDeriv C dyn (γ x u t) u) t) ∧
      (∃! wHat : EuclideanSpace ℝ (Fin 2),
        IsMinOn (ridgeLoss φ s z 1) Set.univ wHat ∧
          ∀ qTest, rfPosteriorMean φ s z 1 qTest = ⟪wHat, φ qTest⟫_ℝ) ∧
      rfPosteriorMean φ s z 1 sTest = gpPosteriorMean k s z 1 sTest := by
  intro dyn t γ c C φ k s z sTest
  have hs_ne : s 0 ≠ s 1 := by
    intro h
    have h0 :=
      congr_arg (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ q.1.ofLp 0) h
    norm_num [s] at h0
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [z] at h0
  have hc_ne : c ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [c] at h0
  have hact_ne : dyn.actuation 0 ≠ 0 := by
    intro h
    have h1 := congr_fun (congr_fun h 1) 0
    norm_num [dyn] at h1
  have hγ_at : ∀ x u, γ x u t = x := fun x u ↦ by
    simp [γ]
  have hγ_deriv : ∀ x u, HasDerivAt (γ x u) (dyn.rhs (γ x u t) u) t := by
    intro x u
    have hid : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
    have hsmul : HasDerivAt (fun τ : ℝ ↦ (τ - t) • dyn.rhs x u) ((1 : ℝ) • dyn.rhs x u) t :=
      hid.smul_const (dyn.rhs x u)
    simpa only [γ, hγ_at x u, one_smul] using hsmul.const_add x
  have hC_grad : ∀ x u, HasGradientAt C c (γ x u t) := by
    intro x u
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) c).hasFDerivAt
  refine ⟨hs_ne, hz_ne, hc_ne, hact_ne, ?_, ?_, ?_, ?_⟩
  · exact fun j ↦ isAffineInControl_derivCoord dyn γ t hγ_deriv hγ_at j
  · exact fun x u ↦ hasDerivAt_comp_certificate (hC_grad x u) (hγ_deriv x u)
  · exact existsUnique_isMinOn_ridgeLoss φ s z (by norm_num)
  · exact rfPosteriorMean_eq_gpPosteriorMean φ k (fun _ _ ↦ rfl) s z (by norm_num) sTest

end KernelTrickAndRKHS

end Papers.arxiv_2406_06514

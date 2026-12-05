module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Buzhardt, Phanindra Tallapragada,
   "Controlled fluid transport by the collective motion of microrotors", arXiv:2409.04468,
   https://arxiv.org/abs/2409.04468. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos

/-!
# Generalized Polynomial Chaos Expansions and Stochastic Galerkin Moment Propagation

This module formalizes Section 3 (`Polynomial chaos expansions`) and the multivariate Gaussian
Hermite polynomial chaos setup of Sections 4 and 6 of Jake Buzhardt and Phanindra Tallapragada,
*Controlled fluid transport by the collective motion of microrotors* (`arXiv:2409.04468v1`):

* Expectation `Dynamics.gpcExpect` (`\langle g \rangle = \mathbb{E}[g(Z)]`) and `L^2(\mu)` pairing
  `Dynamics.gpcInner` (`\langle g, h \rangle = \mathbb{E}[g(Z) h(Z)]`) on `(\Omega, \mu)`.
* Finite orthogonal gPC bases `Dynamics.GPCBasis`, squared norms `Dynamics.GPCBasis.normSq`,
  Kronecker orthogonality `\langle \phi_i, \phi_j \rangle = \gamma_i \delta_{ij}`, and expectations.
* Degree-bounded multi-indices `Dynamics.boundedMultiIndices`, exact binomial and factorial mode
  counts `(boundedMultiIndices d r).card = (r + d).choose d` (planar cubic count `10`, `K = 9`),
  Hermite products `Dynamics.hermiteProdPoly`, and `Dynamics.gaussianHermiteGPCBasis`.
* Orthogonal gPC coefficients `Dynamics.GPCBasis.coeff`, synthesis `Dynamics.GPCBasis.eval`,
  projection `Dynamics.GPCBasis.proj`, residual orthogonality, the exact `L^2(\mu)` Pythagoras
  identity, and unique `L^2(\mu)` best approximation.
* State synthesis `Dynamics.GPCBasis.stateEval`, stochastic Galerkin ODE right-hand side
  `Dynamics.GPCBasis.galerkinRHS`, residual orthogonality equivalence, and linear-state exactness.
* Mean and covariance propagation via `Dynamics.GPCBasis.mean` and `Dynamics.GPCBasis.cov`,
  symmetry, positive semidefiniteness, deterministic variance iff, Cauchy–Schwarz, variance
  truncation shortfall, and exact Gaussian Hermite moments for `\mathcal{N}([1, 1], 0.025 I_2)`.

## Main declarations

* `Dynamics.gpcExpect`, `Dynamics.gpcInner`, `Dynamics.GPCBasis`, `Dynamics.GPCBasis.normSq`,
  `Dynamics.GPCBasis.gpcInner_phi`, `Dynamics.GPCBasis.gpcExpect_phi`
* `Dynamics.boundedMultiIndices`, `Dynamics.card_boundedMultiIndices`,
  `Dynamics.card_boundedMultiIndices_mul_factorial`, `Dynamics.card_boundedMultiIndices_two_three`,
  `Dynamics.BoundedMultiIndex`, `Dynamics.hermiteProdPoly`, `Dynamics.gpcInner_hermiteProdPoly`,
  `Dynamics.gaussianHermiteGPCBasis`, `Dynamics.gaussianHermiteGPCBasis_normSq`
* `Dynamics.GPCBasis.coeff`, `Dynamics.GPCBasis.eval`, `Dynamics.GPCBasis.proj`,
  `Dynamics.GPCBasis.gpcInner_sub_proj_phi`, `Dynamics.GPCBasis.integral_sub_eval_sq`,
  `Dynamics.GPCBasis.integral_sub_proj_sq_le`, `Dynamics.GPCBasis.integral_sub_eval_sq_eq_iff`
* `Dynamics.GPCBasis.stateEval`, `Dynamics.GPCBasis.galerkinRHS`,
  `Dynamics.GPCBasis.hasDerivAt_stateEval`, `Dynamics.GPCBasis.galerkin_residual_ortho_iff`,
  `Dynamics.GPCBasis.galerkin_deriv_residual_ortho_iff`, `Dynamics.GPCBasis.galerkinRHS_linear`
* `Dynamics.GPCBasis.mean`, `Dynamics.GPCBasis.cov`, `Dynamics.GPCBasis.gpcExpect_stateEval`,
  `Dynamics.GPCBasis.integral_centered_stateEval_mul`, `Dynamics.GPCBasis.isSymm_cov`,
  `Dynamics.GPCBasis.posSemidef_cov`, `Dynamics.GPCBasis.cov_self_eq_zero_iff`,
  `Dynamics.GPCBasis.cov_sq_le`, `Dynamics.GPCBasis.cov_coeff_self_le`,
  `Dynamics.isotropicGaussianStateCoeffs`, `Dynamics.planarInitialGaussian_mean_and_cov`

## Source correspondence

- `main.tex`:
  - `\label{sec:gpc}` (lines 300–313): `Dynamics.gpcExpect`, `Dynamics.gpcInner`,
    `Dynamics.GPCBasis`, `Dynamics.GPCBasis.normSq`, `Dynamics.GPCBasis.gpcInner_phi`,
    `Dynamics.boundedMultiIndices`, `Dynamics.card_boundedMultiIndices`,
    `Dynamics.card_boundedMultiIndices_mul_factorial`.
  - `\label{eq:gpcProjSol}` (lines 315–329): `Dynamics.GPCBasis.coeff`, `Dynamics.GPCBasis.eval`,
    `Dynamics.GPCBasis.proj`, `Dynamics.GPCBasis.gpcInner_sub_proj_phi`,
    `Dynamics.GPCBasis.integral_sub_eval_sq`, `Dynamics.GPCBasis.integral_sub_proj_sq_le`,
    `Dynamics.GPCBasis.integral_sub_eval_sq_eq_iff`.
  - `\label{eq:sde}`,
    `\label{eq:gpc_ode_compact}` (lines 296–360): `Dynamics.GPCBasis.stateEval`,
    `Dynamics.GPCBasis.galerkinRHS`, `Dynamics.GPCBasis.hasDerivAt_stateEval`,
    `Dynamics.GPCBasis.galerkin_residual_ortho_iff`,
    `Dynamics.GPCBasis.galerkin_deriv_residual_ortho_iff`, `Dynamics.GPCBasis.galerkinRHS_linear`.
  - `\label{eq:moments}`, `\label{eq:gpc_mean}` (lines 361–370): `Dynamics.GPCBasis.mean`,
    `Dynamics.GPCBasis.cov`, `Dynamics.GPCBasis.gpcExpect_stateEval_eq_sum`,
    `Dynamics.GPCBasis.gpcExpect_stateEval`,
    `Dynamics.GPCBasis.integral_centered_stateEval_mul_eq_gpcInner_sub`,
    `Dynamics.GPCBasis.integral_centered_stateEval_mul_eq_sum_sub`,
    `Dynamics.GPCBasis.integral_centered_stateEval_mul`, `Dynamics.GPCBasis.isSymm_cov`,
    `Dynamics.GPCBasis.posSemidef_cov`, `Dynamics.GPCBasis.cov_self_eq_zero_iff`,
    `Dynamics.GPCBasis.cov_sq_le`, `Dynamics.GPCBasis.cov_coeff_self_le`.
  - `\label{sec:movingrotors}`, `\label{sec:torquecontrol}` (lines 413, 426, 581, 596):
    `Dynamics.BoundedMultiIndex`, `Dynamics.hermiteProdPoly`, `Dynamics.gaussianHermiteGPCBasis`,
    `Dynamics.gaussianHermiteGPCBasis_normSq`, `Dynamics.card_boundedMultiIndices_two_three`,
    `Dynamics.isotropicGaussianStateCoeffs`, `Dynamics.planarInitialGaussian_mean_and_cov`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2409_04468

/-! ### Expectation and `L^2(\mu)` Inner-Product Shorthands -/

section ExpectationAndInner

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_sum_finset {ι : Type*} {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun z ↦ ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_sum_finset {ι : Type*} {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) : MemLp (fun z ↦ ∑ i ∈ s, f i z) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expectation shorthand `\langle g \rangle = \int g(z)\, d\mu(z)` with respect to `μ`. -/
noncomputable def gpcExpect (μ : Measure Ω) (g : Ω → ℝ) : ℝ := ∫ z, g z ∂μ
lemma gpcExpect_def (μ : Measure Ω) (g : Ω → ℝ) : gpcExpect μ g = ∫ z, g z ∂μ := rfl

/-- Pairing shorthand `\langle g, h \rangle = \int g(z) h(z)\, d\mu(z)` with respect to `μ`. -/
noncomputable def gpcInner (μ : Measure Ω) (g h : Ω → ℝ) : ℝ := ∫ z, g z * h z ∂μ
lemma gpcInner_def (μ : Measure Ω) (g h : Ω → ℝ) : gpcInner μ g h = ∫ z, g z * h z ∂μ := rfl

@[simp, grind =] lemma gpcExpect_zero (μ : Measure Ω) : gpcExpect μ (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [gpcExpect_def]

/-- Under a probability measure `μ`, the expectation of a constant function `c` equals `c`. -/
@[simp] theorem gpcExpect_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    gpcExpect μ (fun _ ↦ c) = c := by simp [gpcExpect_def]

/-- Linearity of `gpcExpect` under addition of `μ`-integrable functions. -/
theorem gpcExpect_add {μ : Measure Ω} {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ) :
    gpcExpect μ (fun z ↦ g z + h z) = gpcExpect μ g + gpcExpect μ h := integral_add hg hh

/-- Linearity of `gpcExpect` under subtraction of `μ`-integrable functions. -/
theorem gpcExpect_sub {μ : Measure Ω} {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ) :
    gpcExpect μ (fun z ↦ g z - h z) = gpcExpect μ g - gpcExpect μ h := integral_sub hg hh

/-- Scalar homogeneity of `gpcExpect`. -/
theorem gpcExpect_const_mul (μ : Measure Ω) (c : ℝ) (g : Ω → ℝ) :
    gpcExpect μ (fun z ↦ c * g z) = c * gpcExpect μ g := integral_const_mul c g

/-- Finite-sum linearity of `gpcExpect` for families of `μ`-integrable functions. -/
theorem gpcExpect_sum {ι : Type*} {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    gpcExpect μ (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, gpcExpect μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [gpcExpect_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hsub), ih hsub]

/-- Symmetry `\langle g, h \rangle = \langle h, g \rangle` of the `gpcInner` pairing. -/
theorem gpcInner_comm (μ : Measure Ω) (g h : Ω → ℝ) : gpcInner μ g h = gpcInner μ h g := by
  simp only [gpcInner_def, mul_comm]

/-- Self-pairing `\langle g, g \rangle` equals `\int g(z)^2\, d\mu(z)`. -/
theorem gpcInner_self_eq_integral_sq (μ : Measure Ω) (g : Ω → ℝ) :
    gpcInner μ g g = ∫ z, g z ^ 2 ∂μ := by simp only [gpcInner_def, sq]

/-- Nonnegativity `0 \le \langle g, g \rangle` of the self-pairing. -/
theorem gpcInner_self_nonneg (μ : Measure Ω) (g : Ω → ℝ) : 0 ≤ gpcInner μ g g :=
  integral_nonneg fun z ↦ mul_self_nonneg (g z)

@[simp, grind =] lemma gpcInner_zero_left (μ : Measure Ω) (h : Ω → ℝ) :
    gpcInner μ (fun _ ↦ 0) h = 0 := by simp [gpcInner_def]
@[simp, grind =] lemma gpcInner_zero_right (μ : Measure Ω) (g : Ω → ℝ) :
    gpcInner μ g (fun _ ↦ 0) = 0 := by simp [gpcInner_def]
@[simp, grind =] theorem gpcInner_one_right (μ : Measure Ω) (g : Ω → ℝ) :
    gpcInner μ g (fun _ ↦ 1) = gpcExpect μ g := by simp [gpcInner_def, gpcExpect_def]
@[simp, grind =] theorem gpcInner_one_left (μ : Measure Ω) (h : Ω → ℝ) :
    gpcInner μ (fun _ ↦ 1) h = gpcExpect μ h := by simp [gpcInner_def, gpcExpect_def]

/-- Left scalar homogeneity of `gpcInner`. -/
theorem gpcInner_const_mul_left (μ : Measure Ω) (c : ℝ) (g h : Ω → ℝ) :
    gpcInner μ (fun z ↦ c * g z) h = c * gpcInner μ g h := by
  simp only [gpcInner_def, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `gpcInner`. -/
theorem gpcInner_const_mul_right (μ : Measure Ω) (c : ℝ) (g h : Ω → ℝ) :
    gpcInner μ g (fun z ↦ c * h z) = c * gpcInner μ g h := by
  rw [gpcInner_comm, gpcInner_const_mul_left, gpcInner_comm]

/-- Left additivity of `gpcInner` on `L^2(\mu)`. -/
theorem gpcInner_add_left {μ : Measure Ω} {g₁ g₂ h : Ω → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (hh : MemLp h 2 μ) :
    gpcInner μ (fun z ↦ g₁ z + g₂ z) h = gpcInner μ g₁ h + gpcInner μ g₂ h := by
  simp only [gpcInner_def, add_mul]
  exact integral_add (hg₁.integrable_mul hh) (hg₂.integrable_mul hh)

/-- Right additivity of `gpcInner` on `L^2(\mu)`. -/
theorem gpcInner_add_right {μ : Measure Ω} {g h₁ h₂ : Ω → ℝ}
    (hg : MemLp g 2 μ) (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ) :
    gpcInner μ g (fun z ↦ h₁ z + h₂ z) = gpcInner μ g h₁ + gpcInner μ g h₂ := by
  rw [gpcInner_comm, gpcInner_add_left hh₁ hh₂ hg, gpcInner_comm μ h₁ g, gpcInner_comm μ h₂ g]

/-- Left subtractivity of `gpcInner` on `L^2(\mu)`. -/
theorem gpcInner_sub_left {μ : Measure Ω} {g₁ g₂ h : Ω → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (hh : MemLp h 2 μ) :
    gpcInner μ (fun z ↦ g₁ z - g₂ z) h = gpcInner μ g₁ h - gpcInner μ g₂ h := by
  simp only [gpcInner_def, sub_mul]
  exact integral_sub (hg₁.integrable_mul hh) (hg₂.integrable_mul hh)

/-- Right subtractivity of `gpcInner` on `L^2(\mu)`. -/
theorem gpcInner_sub_right {μ : Measure Ω} {g h₁ h₂ : Ω → ℝ}
    (hg : MemLp g 2 μ) (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ) :
    gpcInner μ g (fun z ↦ h₁ z - h₂ z) = gpcInner μ g h₁ - gpcInner μ g h₂ := by
  rw [gpcInner_comm, gpcInner_sub_left hh₁ hh₂ hg, gpcInner_comm μ h₁ g, gpcInner_comm μ h₂ g]

/-- Finite-sum linearity of `gpcInner` in the left argument on `L^2(\mu)`. -/
theorem gpcInner_sum_left {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} {h : Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hh : MemLp h 2 μ) :
    gpcInner μ (fun z ↦ ∑ i ∈ s, f i z) h = ∑ i ∈ s, gpcInner μ (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : ∀ i ∈ s, MemLp (f i) 2 μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [gpcInner_add_left (hf a (Finset.mem_insert_self a s)) (memLp_sum_finset s hsub) hh,
      ih hsub]

/-- Finite-sum linearity of `gpcInner` in the right argument on `L^2(\mu)`. -/
theorem gpcInner_sum_right {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {g : Ω → ℝ} {f : ι → Ω → ℝ} (hg : MemLp g 2 μ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    gpcInner μ g (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, gpcInner μ g (f i) := by
  rw [gpcInner_comm, gpcInner_sum_left s hf hg]
  exact Finset.sum_congr rfl fun i _ ↦ gpcInner_comm μ (f i) g

end ExpectationAndInner

/-! ### Finite Orthogonal Generalized Polynomial Chaos Basis -/

/-- Finite orthogonal generalized polynomial chaos (gPC) basis `\{\phi_k\}_{k \in \kappa}` on a
measure space `(\Omega, \mu)`, with constant unit mode `\phi_{\mathrm{zeroIdx}} \equiv 1`,
square-integrable modes, pairwise orthogonality, and strictly positive squared norms. -/
@[ext] structure GPCBasis {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (κ : Type*) [Fintype κ] where
  /-- Family of gPC basis functions `k ↦ \phi_k`. -/
  phi : κ → Ω → ℝ
  /-- Index `0 \in \kappa` of the constant unit basis function `\phi_0 \equiv 1`. -/
  zeroIdx : κ
  /-- The `zeroIdx` basis function is identically equal to `1`. -/
  phi_zeroIdx : phi zeroIdx = fun _ ↦ 1
  /-- Every basis function belongs to `L^2(\mu)`. -/
  memLp_phi : ∀ k, MemLp (phi k) 2 μ
  /-- Distinct basis functions are orthogonal with respect to `gpcInner μ`. -/
  inner_eq_zero : ∀ {i j}, i ≠ j → gpcInner μ (phi i) (phi j) = 0
  /-- Every basis function has strictly positive `L^2(\mu)` squared norm. -/
  inner_self_pos : ∀ k, 0 < gpcInner μ (phi k) (phi k)

namespace GPCBasis

section Basic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ]

lemma phi_zeroIdx_apply (B : GPCBasis μ κ) (z : Ω) : B.phi B.zeroIdx z = 1 :=
  congrFun B.phi_zeroIdx z

/-- Squared `L^2(\mu)` norm `\gamma_k = \langle \phi_k, \phi_k \rangle` of the `k`-th gPC mode. -/
noncomputable def normSq (B : GPCBasis μ κ) (k : κ) : ℝ := gpcInner μ (B.phi k) (B.phi k)
lemma normSq_def (B : GPCBasis μ κ) (k : κ) : B.normSq k = gpcInner μ (B.phi k) (B.phi k) := rfl

/-- Every gPC mode has strictly positive squared norm `\gamma_k > 0`. -/
theorem normSq_pos (B : GPCBasis μ κ) (k : κ) : 0 < B.normSq k := B.inner_self_pos k
theorem normSq_ne_zero (B : GPCBasis μ κ) (k : κ) : B.normSq k ≠ 0 := (B.normSq_pos k).ne'
theorem normSq_nonneg (B : GPCBasis μ κ) (k : κ) : 0 ≤ B.normSq k := (B.normSq_pos k).le

/-- Under a probability measure `μ`, the constant mode `zeroIdx` has unit squared norm. -/
@[simp, grind =] theorem normSq_zeroIdx [IsProbabilityMeasure μ] (B : GPCBasis μ κ) :
    B.normSq B.zeroIdx = 1 := by
  rw [normSq_def, B.phi_zeroIdx, gpcInner_one_right, gpcExpect_const]

/-- Kronecker orthogonality `\langle \phi_i, \phi_j \rangle = \gamma_i \delta_{ij}` of `B`. -/
theorem gpcInner_phi [DecidableEq κ] (B : GPCBasis μ κ) (i j : κ) :
    gpcInner μ (B.phi i) (B.phi j) = if i = j then B.normSq i else 0 := by
  split_ifs with hij
  · subst hij; rfl
  · exact B.inner_eq_zero hij

/-- Under a probability measure `μ`, `\langle \phi_k \rangle` equals `1` at `k = zeroIdx` and `0`
on all nonconstant modes `k \neq zeroIdx`. -/
theorem gpcExpect_phi [IsProbabilityMeasure μ] [DecidableEq κ] (B : GPCBasis μ κ) (k : κ) :
    gpcExpect μ (B.phi k) = if k = B.zeroIdx then 1 else 0 := by
  rw [← gpcInner_one_right, ← B.phi_zeroIdx, B.gpcInner_phi]
  split_ifs with hk
  · subst hk; exact B.normSq_zeroIdx
  · rfl

/-- On a finite measure space, every gPC basis mode is `μ`-integrable. -/
theorem integrable_phi [IsFiniteMeasure μ] (B : GPCBasis μ κ) (k : κ) :
    Integrable (B.phi k) μ := (B.memLp_phi k).integrable one_le_two

/-- Every finite linear combination `\sum_{k \in \kappa} c_k \phi_k(z)` belongs to `L^2(\mu)`. -/
theorem memLp_sum_mul_phi (B : GPCBasis μ κ) (c : κ → ℝ) :
    MemLp (fun z ↦ ∑ k, c k * B.phi k z) 2 μ :=
  memLp_sum_finset Finset.univ fun k _ ↦ (B.memLp_phi k).const_mul (c k)

end Basic

end GPCBasis

/-! ### Multivariate Polynomial Chaos Degree Count & Gaussian Hermite Instantiation -/

section GaussianHermite

/-- Finite set of `d`-variate multi-indices `\alpha : \mathrm{Fin}\, d \to \mathbb{N}` of total
degree `\sum_i \alpha_i \le r`, formed as the union of `ProbabilityTheory.multiIndexFiber (Fin d) k`
for `0 \le k \le r`. -/
noncomputable def boundedMultiIndices (d r : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (r + 1)).biUnion (ProbabilityTheory.multiIndexFiber (Fin d))
lemma boundedMultiIndices_def (d r : ℕ) :
    boundedMultiIndices d r =
      (Finset.range (r + 1)).biUnion (ProbabilityTheory.multiIndexFiber (Fin d)) := rfl

@[simp, grind =] theorem mem_boundedMultiIndices_iff {d r : ℕ} {α : Fin d → ℕ} :
    α ∈ boundedMultiIndices d r ↔ ∑ i, α i ≤ r := by
  rw [boundedMultiIndices_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, ProbabilityTheory.mem_multiIndexFiber_iff]
  exact ⟨fun ⟨k, hk, hα⟩ ↦ hα ▸ hk, fun h ↦ ⟨∑ i, α i, h, rfl⟩⟩

/-- The zero multi-index belongs to `boundedMultiIndices d r` for every `d` and `r`. -/
theorem zero_mem_boundedMultiIndices (d r : ℕ) :
    (0 : Fin d → ℕ) ∈ boundedMultiIndices d r := by simp

/-- Monotonicity of `boundedMultiIndices d r` in the degree bound `r`. -/
theorem boundedMultiIndices_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    boundedMultiIndices d r₁ ⊆ boundedMultiIndices d r₂ := fun _ hα ↦
  mem_boundedMultiIndices_iff.mpr ((mem_boundedMultiIndices_iff.mp hα).trans hr)

private lemma sum_range_add_choose (d r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), Nat.choose (j + d) d = Nat.choose (r + (d + 1)) (d + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hcomm : r + (d + 1) = r + d + 1 := by omega
    have hsucc : r + 1 + (d + 1) = (r + 1 + d) + 1 := by omega
    have heq : r + 1 + d = r + d + 1 := by omega
    rw [hcomm, hsucc, Nat.choose_succ_succ' (r + 1 + d) d, heq, add_comm]

private def finConsEmb (d k : ℕ) : (Fin d → ℕ) ↪ (Fin (d + 1) → ℕ) where
  toFun β := @Fin.cons d (fun _ ↦ ℕ) k β
  inj' β₁ β₂ h := funext fun i ↦ by simpa only [Fin.cons_succ] using congrFun h i.succ

@[simp] private lemma finConsEmb_apply (d k : ℕ) (β : Fin d → ℕ) :
    finConsEmb d k β = @Fin.cons d (fun _ ↦ ℕ) k β := rfl

/-- Exact binomial cardinality `|\{\alpha \in \mathbb{N}^d : \sum_i \alpha_i \le r\}| =
\binom{r + d}{d}` of the degree-`r` `d`-variate polynomial chaos index set. -/
theorem card_boundedMultiIndices (d r : ℕ) :
    (boundedMultiIndices d r).card = Nat.choose (r + d) d := by
  induction d generalizing r with
  | zero =>
    have heq : boundedMultiIndices 0 r = {0} := by ext α; simp [Subsingleton.elim α 0]
    rw [heq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | succ d ih =>
    have himg : boundedMultiIndices (d + 1) r =
        (Finset.range (r + 1)).biUnion
          fun k ↦ (boundedMultiIndices d (r - k)).map (finConsEmb d k) := by
      ext α
      simp only [mem_boundedMultiIndices_iff, Finset.mem_biUnion, Finset.mem_range,
        Nat.lt_succ_iff, Finset.mem_map, finConsEmb_apply]
      refine ⟨fun hα ↦ ?_, ?_⟩
      · rw [Fin.sum_univ_succ] at hα
        have htail : ∑ i : Fin d, Fin.tail α i ≤ r - α 0 := by
          change ∑ i : Fin d, α i.succ ≤ r - α 0; omega
        exact ⟨α 0, by omega, Fin.tail α, htail, Fin.cons_self_tail α⟩
      · rintro ⟨k, hk, β, hβ, rfl⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
        (fun k ↦ (boundedMultiIndices d (r - k)).map (finConsEmb d k)) := by
      intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro α h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨β₂, _, hEq⟩
      have h0 := congrFun hEq 0
      simp only [finConsEmb_apply, Fin.cons_zero] at h0; exact hne h0.symm
    rw [himg, Finset.card_biUnion hdisj]
    have hsum : ∑ k ∈ Finset.range (r + 1),
        ((boundedMultiIndices d (r - k)).map (finConsEmb d k)).card =
        ∑ k ∈ Finset.range (r + 1), Nat.choose (r - k + d) d :=
      Finset.sum_congr rfl fun k _ ↦ (Finset.card_map _).trans (ih (r - k))
    have hrefl := Finset.sum_range_reflect (fun j ↦ Nat.choose (j + d) d) (r + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hsum, hrefl, sum_range_add_choose]

/-- Factorial form `|\mathrm{boundedMultiIndices}\, d\, r| \cdot r! \cdot d! = (r + d)!` of the
multivariate polynomial chaos mode count. -/
theorem card_boundedMultiIndices_mul_factorial (d r : ℕ) :
    (boundedMultiIndices d r).card * r.factorial * d.factorial = (r + d).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d r)
  rw [Nat.add_sub_cancel] at h; rw [card_boundedMultiIndices, mul_right_comm, h]

/-- The degree-`r` `d`-variate multi-index set is always nonempty (`0 < K + 1`). -/
theorem card_boundedMultiIndices_pos (d r : ℕ) : 0 < (boundedMultiIndices d r).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_boundedMultiIndices d r⟩

/-- Planar cubic polynomial chaos specialization (`d = 2`, `r = 3`): `10` total modes (`K = 9`). -/
@[simp] theorem card_boundedMultiIndices_two_three : (boundedMultiIndices 2 3).card = 10 := by
  rw [card_boundedMultiIndices]; decide

/-- Finite subtype indexing the `d`-variate polynomial chaos basis of total degree at most `r`. -/
abbrev BoundedMultiIndex (d r : ℕ) : Type := {α : Fin d → ℕ // α ∈ boundedMultiIndices d r}

/-- Zero multi-index `0` in `BoundedMultiIndex d r`, corresponding to the constant mode `k = 0`. -/
instance instZeroBoundedMultiIndex (d r : ℕ) : Zero (BoundedMultiIndex d r) :=
  ⟨⟨0, zero_mem_boundedMultiIndices d r⟩⟩
@[simp] lemma val_zero_boundedMultiIndex (d r : ℕ) :
    ((0 : BoundedMultiIndex d r) : Fin d → ℕ) = 0 := rfl

/-- Exact cardinality `Fintype.card (BoundedMultiIndex d r) = \binom{r + d}{d}`. -/
theorem card_boundedMultiIndex (d r : ℕ) :
    Fintype.card (BoundedMultiIndex d r) = Nat.choose (r + d) d := by
  rw [Fintype.card_coe, card_boundedMultiIndices]

/-- Unnormalized `d`-variate probabilists' Hermite product polynomial
`H_\alpha(z) = \prod_{i=1}^d H_{\alpha_i}(z_i)`. -/
noncomputable def hermiteProdPoly {d : ℕ} (α : Fin d → ℕ) (z : Fin d → ℝ) : ℝ :=
  ∏ i, aeval (z i) (hermite (α i))
lemma hermiteProdPoly_def {d : ℕ} (α : Fin d → ℕ) (z : Fin d → ℝ) :
    hermiteProdPoly α z = ∏ i, aeval (z i) (hermite (α i)) := rfl

@[simp] theorem hermiteProdPoly_zero {d : ℕ} : hermiteProdPoly (0 : Fin d → ℕ) = fun _ ↦ 1 := by
  ext z; simp [hermiteProdPoly_def]

/-- At a degree-`1` coordinate multi-index `Pi.single i 1`, `hermiteProdPoly` extracts `z_i`. -/
theorem hermiteProdPoly_single_one {d : ℕ} (i : Fin d) (z : Fin d → ℝ) :
    hermiteProdPoly (Pi.single i 1) z = z i := by
  rw [hermiteProdPoly_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma hermiteProdPoly_ae_eq_smul_gaussianHermitePiBasis {d : ℕ} (α : Fin d → ℕ) :
    hermiteProdPoly α
      =ᵐ[Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)]
        fun z ↦ (∏ i : Fin d, Real.sqrt (((α i).factorial : ℝ))) *
          (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α : (Fin d → ℝ) → ℝ) z := by
  have hsqrt_ne : (∏ i : Fin d, Real.sqrt (((α i).factorial : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (α i).factorial_pos)
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin d) α] with z hz
  change (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α : (Fin d → ℝ) → ℝ) z =
      ∏ i : Fin d, aeval (z i) (hermite (α i)) / Real.sqrt (((α i).factorial : ℝ)) at hz
  rw [hz, Finset.prod_div_distrib, ← hermiteProdPoly_def, mul_div_cancel₀ _ hsqrt_ne]

/-- Every multivariate Hermite product polynomial belongs to `L^2(\gamma^d)`. -/
theorem memLp_hermiteProdPoly {d : ℕ} (α : Fin d → ℕ) :
    MemLp (hermiteProdPoly α) 2 (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) :=
  ((Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)).const_mul
    (∏ i : Fin d, Real.sqrt (((α i).factorial : ℝ)))).ae_eq
    (hermiteProdPoly_ae_eq_smul_gaussianHermitePiBasis α).symm

/-- Exact orthogonality and factorial squared-norm relation
`\langle H_\alpha, H_\beta \rangle_{\gamma^d} = \delta_{\alpha\beta} \prod_i \alpha_i!` under the
standard product Gaussian measure. -/
theorem gpcInner_hermiteProdPoly {d : ℕ} (α β : Fin d → ℕ) :
    gpcInner (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
      (hermiteProdPoly α) (hermiteProdPoly β) =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  let γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)
  let Ψ := TauCeti.gaussianHermitePiBasis ℝ (Fin d)
  let c : (Fin d → ℕ) → ℝ := fun η ↦ ∏ i : Fin d, Real.sqrt (((η i).factorial : ℝ))
  have hcongr : (fun z ↦ hermiteProdPoly α z * hermiteProdPoly β z) =ᵐ[γd]
      fun z ↦ (c α * c β) * inner ℝ ((Ψ α : (Fin d → ℝ) → ℝ) z) ((Ψ β : (Fin d → ℝ) → ℝ) z) := by
    filter_upwards [hermiteProdPoly_ae_eq_smul_gaussianHermitePiBasis α,
      hermiteProdPoly_ae_eq_smul_gaussianHermitePiBasis β] with z hα hβ
    rw [hα, hβ]; simp only [RCLike.inner_apply, conj_trivial]; ring
  change (∫ z, hermiteProdPoly α z * hermiteProdPoly β z ∂γd) = _
  rw [integral_congr_ae hcongr, integral_const_mul, ← L2.inner_def (Ψ α) (Ψ β),
    orthonormal_iff_ite.mp Ψ.orthonormal α β]
  split_ifs with hαβ
  · subst hαβ; rw [mul_one]
    change (∏ i : Fin d, Real.sqrt (((α i).factorial : ℝ))) *
        (∏ i : Fin d, Real.sqrt (((α i).factorial : ℝ))) = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
  · exact mul_zero _

/-- Concrete degree-`r` `d`-variate Gaussian Hermite gPC basis on
`(\mathbb{R}^d, \mathcal{N}(0, I_d))`, indexed by `BoundedMultiIndex d r`. -/
noncomputable def gaussianHermiteGPCBasis (d r : ℕ) :
    GPCBasis (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
      (BoundedMultiIndex d r) where
  phi α := hermiteProdPoly α.1
  zeroIdx := 0
  phi_zeroIdx := hermiteProdPoly_zero
  memLp_phi α := memLp_hermiteProdPoly α.1
  inner_eq_zero {α β} hne := by
    rw [gpcInner_hermiteProdPoly, ite_eq_right (fun h ↦ hne (Subtype.ext h))]
  inner_self_pos α := by
    rw [gpcInner_hermiteProdPoly, ite_eq_left rfl]
    exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (α.1 i).factorial_pos

@[simp] lemma gaussianHermiteGPCBasis_phi (d r : ℕ) (α : BoundedMultiIndex d r) :
    (gaussianHermiteGPCBasis d r).phi α = hermiteProdPoly α.1 := rfl
@[simp] lemma gaussianHermiteGPCBasis_zeroIdx (d r : ℕ) :
    (gaussianHermiteGPCBasis d r).zeroIdx = 0 := rfl

/-- Squared `L^2(\gamma^d)` norm `\gamma_\alpha = \prod_{i=1}^d \alpha_i!` in
`gaussianHermiteGPCBasis d r`. -/
@[simp, grind =] theorem gaussianHermiteGPCBasis_normSq {d r : ℕ} (α : BoundedMultiIndex d r) :
    (gaussianHermiteGPCBasis d r).normSq α = ∏ i, ((α.1 i).factorial : ℝ) := by
  rw [GPCBasis.normSq_def, gaussianHermiteGPCBasis_phi, gpcInner_hermiteProdPoly, ite_eq_left rfl]

end GaussianHermite

namespace GPCBasis

section Chaos

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ]

/-! ### Orthogonal gPC Projection Coefficients and `L^2(\mu)` Best Approximation -/

/-- Generalized polynomial chaos projection coefficient
`\hat{g}_j = \langle g, \phi_j \rangle / \langle \phi_j^2 \rangle` of `g : Ω → ℝ` onto mode `j`. -/
noncomputable def coeff (B : GPCBasis μ κ) (g : Ω → ℝ) (j : κ) : ℝ :=
  gpcInner μ g (B.phi j) / B.normSq j
lemma coeff_def (B : GPCBasis μ κ) (g : Ω → ℝ) (j : κ) :
    B.coeff g j = gpcInner μ g (B.phi j) / B.normSq j := rfl

/-- Clearing `\gamma_j` in `B.coeff g j` recovers `\langle g, \phi_j \rangle`. -/
theorem coeff_mul_normSq (B : GPCBasis μ κ) (g : Ω → ℝ) (j : κ) :
    B.coeff g j * B.normSq j = gpcInner μ g (B.phi j) :=
  div_mul_cancel₀ (gpcInner μ g (B.phi j)) (B.normSq_ne_zero j)

@[simp, grind =] lemma coeff_zero (B : GPCBasis μ κ) (j : κ) : B.coeff (fun _ ↦ 0) j = 0 := by
  simp [coeff_def]

/-- Under a probability measure `μ`, `\hat{g}_0 = \langle g \rangle`. -/
@[simp, grind =] theorem coeff_zeroIdx [IsProbabilityMeasure μ] (B : GPCBasis μ κ) (g : Ω → ℝ) :
    B.coeff g B.zeroIdx = gpcExpect μ g := by
  rw [coeff_def, B.phi_zeroIdx, gpcInner_one_right, B.normSq_zeroIdx, div_one]

@[simp] theorem coeff_phi [DecidableEq κ] (B : GPCBasis μ κ) (i j : κ) :
    B.coeff (B.phi i) j = if i = j then 1 else 0 := by
  rw [coeff_def, B.gpcInner_phi]
  split_ifs with hij
  · subst hij; exact div_self (B.normSq_ne_zero i)
  · exact zero_div _

/-- Additivity of gPC projection coefficients on `L^2(\mu)`. -/
theorem coeff_add (B : GPCBasis μ κ) {g₁ g₂ : Ω → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (j : κ) :
    B.coeff (fun z ↦ g₁ z + g₂ z) j = B.coeff g₁ j + B.coeff g₂ j := by
  rw [coeff_def, coeff_def, coeff_def, gpcInner_add_left hg₁ hg₂ (B.memLp_phi j), add_div]

/-- Synthesis map evaluating a deterministic gPC coefficient vector `c : κ → ℝ` at `z : Ω` as
`\sum_{j \in \kappa} c_j \phi_j(z)`. -/
def eval (B : GPCBasis μ κ) (c : κ → ℝ) (z : Ω) : ℝ := ∑ j, c j * B.phi j z
lemma eval_def (B : GPCBasis μ κ) (c : κ → ℝ) (z : Ω) : B.eval c z = ∑ j, c j * B.phi j z := rfl
@[simp, grind =] lemma eval_zero (B : GPCBasis μ κ) (z : Ω) : B.eval 0 z = 0 := by simp [eval_def]

/-- Pointwise subtractivity of `GPCBasis.eval` in the coefficient vector. -/
theorem eval_sub (B : GPCBasis μ κ) (c d : κ → ℝ) (z : Ω) :
    B.eval (c - d) z = B.eval c z - B.eval d z := by
  simp only [eval_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Every synthesized gPC expansion `B.eval c` belongs to `L^2(\mu)`. -/
theorem memLp_eval (B : GPCBasis μ κ) (c : κ → ℝ) : MemLp (B.eval c) 2 μ := B.memLp_sum_mul_phi c

/-- Pairing a synthesized expansion `B.eval c` with `\phi_k` yields `c_k \gamma_k`. -/
theorem gpcInner_eval_phi (B : GPCBasis μ κ) (c : κ → ℝ) (k : κ) :
    gpcInner μ (B.eval c) (B.phi k) = c k * B.normSq k := by
  classical
  change gpcInner μ (fun z ↦ ∑ j, c j * B.phi j z) (B.phi k) = _
  rw [gpcInner_sum_left Finset.univ (fun j _ ↦ (B.memLp_phi j).const_mul (c j)) (B.memLp_phi k)]
  have hterm : ∀ j : κ, gpcInner μ (fun z ↦ c j * B.phi j z) (B.phi k) =
      if j = k then c j * B.normSq j else 0 := fun j ↦ by
    rw [gpcInner_const_mul_left, B.gpcInner_phi]; split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; exact ite_eq_right hjk
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Parseval pairing identity `\langle \sum_k c_k \phi_k, \sum_k d_k \phi_k \rangle =
\sum_k c_k d_k \gamma_k` between two gPC expansions. -/
theorem gpcInner_eval_eval (B : GPCBasis μ κ) (c d : κ → ℝ) :
    gpcInner μ (B.eval c) (B.eval d) = ∑ k, c k * d k * B.normSq k := by
  change gpcInner μ (B.eval c) (fun z ↦ ∑ k, d k * B.phi k z) = _
  rw [gpcInner_sum_right Finset.univ (B.memLp_eval c)
    (fun k _ ↦ (B.memLp_phi k).const_mul (d k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gpcInner_const_mul_right, B.gpcInner_eval_phi]; ring

/-- Squared `L^2(\mu)` norm `\int (B.\mathrm{eval}\, c)^2\, d\mu = \sum_k c_k^2 \gamma_k`. -/
theorem integral_eval_sq (B : GPCBasis μ κ) (c : κ → ℝ) :
    ∫ z, (B.eval c z) ^ 2 ∂μ = ∑ k, (c k) ^ 2 * B.normSq k := by
  rw [← gpcInner_self_eq_integral_sq, B.gpcInner_eval_eval]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =] theorem coeff_eval (B : GPCBasis μ κ) (c : κ → ℝ) (j : κ) :
    B.coeff (B.eval c) j = c j := by
  rw [coeff_def, B.gpcInner_eval_phi, mul_div_cancel_right₀ _ (B.normSq_ne_zero j)]

/-- The synthesis map `B.eval : (κ → ℝ) → (Ω → ℝ)` is injective. -/
theorem eval_injective (B : GPCBasis μ κ) : Function.Injective B.eval := fun c d hcd ↦
  funext fun j ↦ by rw [← B.coeff_eval c j, hcd, B.coeff_eval d j]

/-- Orthogonal gPC projection `(\Pi_B g)(z) = \sum_{j \in \kappa} \hat{g}_j \phi_j(z)` onto `B`. -/
noncomputable def proj (B : GPCBasis μ κ) (g : Ω → ℝ) (z : Ω) : ℝ := B.eval (B.coeff g) z
lemma proj_def (B : GPCBasis μ κ) (g : Ω → ℝ) (z : Ω) : B.proj g z = B.eval (B.coeff g) z := rfl

/-- Every gPC projection `B.proj g` belongs to `L^2(\mu)`. -/
theorem memLp_proj (B : GPCBasis μ κ) (g : Ω → ℝ) : MemLp (B.proj g) 2 μ :=
  B.memLp_eval (B.coeff g)

@[simp, grind =] theorem proj_eval (B : GPCBasis μ κ) (c : κ → ℝ) : B.proj (B.eval c) = B.eval c :=
  funext fun z ↦ by rw [proj_def]; congr 1; ext j; exact B.coeff_eval c j
@[simp, grind =] theorem proj_proj (B : GPCBasis μ κ) (g : Ω → ℝ) : B.proj (B.proj g) = B.proj g :=
  B.proj_eval (B.coeff g)
@[simp, grind =] theorem coeff_proj (B : GPCBasis μ κ) (g : Ω → ℝ) (j : κ) :
    B.coeff (B.proj g) j = B.coeff g j := B.coeff_eval (B.coeff g) j

/-- Galerkin orthogonality: for `g \in L^2(\mu)`, `g - B.proj g` is orthogonal to every `\phi_k`. -/
theorem gpcInner_sub_proj_phi (B : GPCBasis μ κ) {g : Ω → ℝ} (hg : MemLp g 2 μ) (k : κ) :
    gpcInner μ (fun z ↦ g z - B.proj g z) (B.phi k) = 0 := by
  rw [gpcInner_sub_left hg (B.memLp_proj g) (B.memLp_phi k)]
  change gpcInner μ g (B.phi k) - gpcInner μ (B.eval (B.coeff g)) (B.phi k) = 0
  rw [B.gpcInner_eval_phi, B.coeff_mul_normSq, sub_self]

/-- For `g \in L^2(\mu)`, `g - B.proj g` is orthogonal to every finite expansion `B.eval d`. -/
theorem gpcInner_sub_proj_eval (B : GPCBasis μ κ) {g : Ω → ℝ} (hg : MemLp g 2 μ) (d : κ → ℝ) :
    gpcInner μ (fun z ↦ g z - B.proj g z) (B.eval d) = 0 := by
  have hres : MemLp (fun z ↦ g z - B.proj g z) 2 μ := hg.sub (B.memLp_proj g)
  change gpcInner μ (fun z ↦ g z - B.proj g z) (fun z ↦ ∑ k, d k * B.phi k z) = 0
  rw [gpcInner_sum_right Finset.univ hres (fun k _ ↦ (B.memLp_phi k).const_mul (d k))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [gpcInner_const_mul_right, B.gpcInner_sub_proj_phi hg k, mul_zero]

/-- Exact `L^2(\mu)` Pythagoras identity: for `g \in L^2(\mu)` and `c : κ → ℝ`,
`\int (g - B.\mathrm{eval}\, c)^2\, d\mu = \int (g - B.\mathrm{proj}\, g)^2\, d\mu +
\sum_j (\hat{g}_j - c_j)^2 \gamma_j`. -/
theorem integral_sub_eval_sq (B : GPCBasis μ κ) {g : Ω → ℝ} (hg : MemLp g 2 μ) (c : κ → ℝ) :
    ∫ z, (g z - B.eval c z) ^ 2 ∂μ =
      ∫ z, (g z - B.proj g z) ^ 2 ∂μ + ∑ j, (B.coeff g j - c j) ^ 2 * B.normSq j := by
  let r : Ω → ℝ := fun z ↦ g z - B.proj g z
  let δ : Ω → ℝ := B.eval (B.coeff g - c)
  have hr : MemLp r 2 μ := hg.sub (B.memLp_proj g)
  have hδ : MemLp δ 2 μ := B.memLp_eval (B.coeff g - c)
  have hdecomp : (fun z ↦ (g z - B.eval c z) ^ 2) =
      fun z ↦ (r z ^ 2 + 2 * (r z * δ z)) + δ z ^ 2 := by
    ext z; have hsub : δ z = B.proj g z - B.eval c z := B.eval_sub (B.coeff g) c z
    dsimp only [r]; rw [hsub]; ring
  have hint_r : Integrable (fun z ↦ r z ^ 2) μ := hr.integrable_sq
  have hint_cross : Integrable (fun z ↦ 2 * (r z * δ z)) μ := (hr.integrable_mul hδ).const_mul 2
  have hsplit1 : (∫ z, (r z ^ 2 + 2 * (r z * δ z)) + δ z ^ 2 ∂μ) =
      (∫ z, r z ^ 2 + 2 * (r z * δ z) ∂μ) + ∫ z, δ z ^ 2 ∂μ :=
    integral_add (hint_r.add hint_cross) hδ.integrable_sq
  have hsplit2 : (∫ z, r z ^ 2 + 2 * (r z * δ z) ∂μ) =
      (∫ z, r z ^ 2 ∂μ) + ∫ z, 2 * (r z * δ z) ∂μ := integral_add hint_r hint_cross
  have hortho : (∫ z, r z * δ z ∂μ) = 0 := B.gpcInner_sub_proj_eval hg (B.coeff g - c)
  rw [hdecomp, hsplit1, hsplit2, integral_const_mul, hortho, mul_zero, add_zero]
  exact congrArg _ (B.integral_eval_sq (B.coeff g - c))

/-- Xiu's `L^2(\mu)` best-approximation inequality: `B.proj g` minimizes mean-square error over the
gPC subspace. -/
theorem integral_sub_proj_sq_le (B : GPCBasis μ κ) {g : Ω → ℝ} (hg : MemLp g 2 μ) (c : κ → ℝ) :
    ∫ z, (g z - B.proj g z) ^ 2 ∂μ ≤ ∫ z, (g z - B.eval c z) ^ 2 ∂μ := by
  rw [B.integral_sub_eval_sq hg c]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (B.normSq_nonneg j))

/-- Uniqueness of the `L^2(\mu)` best gPC approximation: `c` achieves minimal mean-square error if
and only if `c = B.coeff g`. -/
theorem integral_sub_eval_sq_eq_iff (B : GPCBasis μ κ) {g : Ω → ℝ} (hg : MemLp g 2 μ) (c : κ → ℝ) :
    ∫ z, (g z - B.eval c z) ^ 2 ∂μ = ∫ z, (g z - B.proj g z) ^ 2 ∂μ ↔ c = B.coeff g := by
  rw [B.integral_sub_eval_sq hg c, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (sq_nonneg _) (B.normSq_nonneg j))]
  refine ⟨fun hall ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases mul_eq_zero.mp (hall j (Finset.mem_univ j)) with hsq | hnorm
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · exact False.elim (B.normSq_ne_zero j hnorm)

/-! ### Stochastic Galerkin Projection Ordinary Differential Equation -/

/-- Coordinatewise gPC state expansion `x_i(z) = \sum_{j \in \kappa} X_{ij} \phi_j(z)`. -/
def stateEval {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (z : Ω) (i : ι) : ℝ :=
  B.eval (X i) z
lemma stateEval_def {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (z : Ω) (i : ι) :
    B.stateEval X z i = B.eval (X i) z := rfl

/-- Every state coordinate `z ↦ B.stateEval X z i` belongs to `L^2(\mu)`. -/
theorem memLp_stateEval {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) :
    MemLp (fun z ↦ B.stateEval X z i) 2 μ := B.memLp_eval (X i)

@[simp] theorem coeff_stateEval {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) (j : κ) :
    B.coeff (fun z ↦ B.stateEval X z i) j = X i j := B.coeff_eval (X i) j

/-- Deterministic stochastic Galerkin right-hand side
`\mathbf{f}_{ij}(X, u, t) = \langle f_i(\sum_l X_{\cdot l}\phi_l, u, t;
\sum_l \hat{\theta}_{\cdot l}\phi_l), \phi_j \rangle / \langle \phi_j, \phi_j \rangle`. -/
noncomputable def galerkinRHS {ι U Θ : Type*} (B : GPCBasis μ κ)
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) : ℝ :=
  B.coeff (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i) j
lemma galerkinRHS_def {ι U Θ : Type*} (B : GPCBasis μ κ)
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) :
    B.galerkinRHS f θHat X u t i j =
      B.coeff (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i) j := rfl

/-- Explicit inner-product quotient formula `\langle f_i(\dots), \phi_j \rangle / \gamma_j`. -/
theorem galerkinRHS_eq_div {ι U Θ : Type*} (B : GPCBasis μ κ)
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) :
    B.galerkinRHS f θHat X u t i j =
      gpcInner μ (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i) (B.phi j) /
        B.normSq j := rfl

/-- Time differentiation commutes with gPC state synthesis. -/
theorem hasDerivAt_stateEval {ι : Type*} (B : GPCBasis μ κ)
    {X : ℝ → ι → κ → ℝ} {X' : ι → κ → ℝ} {t : ℝ} (i : ι)
    (hX : ∀ j, HasDerivAt (fun s ↦ X s i j) (X' i j) t) (z : Ω) :
    HasDerivAt (fun s ↦ B.stateEval (X s) z i) (B.eval (X' i) z) t :=
  HasDerivAt.fun_sum fun j _ ↦ (hX j).mul_const (B.phi j z)

/-- Galerkin residual orthogonality equivalence: for a square-integrable approximated dynamics
component, the synthesized velocity residual is orthogonal to every `\phi_k` if and only if
`X' i k = B.galerkinRHS f θHat (X t) (u t) t i k` for all `k`. -/
theorem galerkin_residual_ortho_iff {ι U Θ : Type*} (B : GPCBasis μ κ)
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ℝ → ι → κ → ℝ} {X' : ι → κ → ℝ} {u : ℝ → U} {t : ℝ} {i : ι}
    (hf : MemLp (fun z ↦ f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i) 2 μ) :
    (∀ k, gpcInner μ
        (fun z ↦ B.eval (X' i) z - f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i)
        (B.phi k) = 0) ↔
      (∀ k, X' i k = B.galerkinRHS f θHat (X t) (u t) t i k) := by
  refine forall_congr' fun k ↦ ?_
  rw [gpcInner_sub_left (B.memLp_eval (X' i)) hf (B.memLp_phi k), B.gpcInner_eval_phi,
    sub_eq_zero, galerkinRHS_eq_div, eq_div_iff (B.normSq_ne_zero k)]

/-- Combined termwise differentiation and Galerkin `deriv` residual orthogonality equivalence. -/
theorem galerkin_deriv_residual_ortho_iff {ι U Θ : Type*} (B : GPCBasis μ κ)
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ℝ → ι → κ → ℝ} {X' : ι → κ → ℝ} {u : ℝ → U} {t : ℝ} {i : ι}
    (hX : ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t)
    (hf : MemLp (fun z ↦ f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i) 2 μ) :
    (∀ z, HasDerivAt (fun s ↦ B.stateEval (X s) z i) (B.eval (X' i) z) t) ∧
      ((∀ k, gpcInner μ
          (fun z ↦ deriv (fun s ↦ B.stateEval (X s) z i) t -
            f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i)
          (B.phi k) = 0) ↔
        (∀ k, X' i k = B.galerkinRHS f θHat (X t) (u t) t i k)) := by
  have hderiv : ∀ z, HasDerivAt (fun s ↦ B.stateEval (X s) z i) (B.eval (X' i) z) t :=
    B.hasDerivAt_stateEval i (hX i)
  have hfun : (fun z ↦ deriv (fun s ↦ B.stateEval (X s) z i) t -
        f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i) =
      fun z ↦ B.eval (X' i) z - f (B.stateEval (X t) z) (u t) t (B.stateEval θHat z) i := by
    ext z; rw [(hderiv z).deriv]
  exact ⟨hderiv, hfun ▸ B.galerkin_residual_ortho_iff hf⟩

/-- Modewise exactness of `GPCBasis.galerkinRHS` for linear-in-state deterministic-input dynamics
`f(x, u, t, \theta) = A(t) x + D(t) u`. -/
theorem galerkinRHS_linear [DecidableEq κ] {ι ν Θ : Type*} [Fintype ι] [Fintype ν]
    (B : GPCBasis μ κ) (A : ℝ → Matrix ι ι ℝ) (D : ℝ → Matrix ι ν ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) :
    B.galerkinRHS (fun x u s (_ : Θ → ℝ) ↦ A s *ᵥ x + D s *ᵥ u) θHat X u t i j =
      (A t *ᵥ fun m ↦ X m j) i + if j = B.zeroIdx then (D t *ᵥ u) i else 0 := by
  let c : κ → ℝ := fun l ↦ (A t *ᵥ fun m ↦ X m l) i + if l = B.zeroIdx then (D t *ᵥ u) i else 0
  have heq : (fun z ↦ (A t *ᵥ B.stateEval X z + D t *ᵥ u) i) = B.eval c := by
    ext z; simp only [c, eval_def, Pi.add_apply, mulVec, dotProduct, stateEval_def]
    simp_rw [add_mul]; rw [Finset.sum_add_distrib]; congr 1
    · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · rw [Finset.sum_eq_single B.zeroIdx]
      · rw [ite_eq_left rfl, B.phi_zeroIdx_apply, mul_one]
      · intro l _ hl; rw [ite_eq_right hl, zero_mul]
      · intro h0; exact False.elim (h0 (Finset.mem_univ B.zeroIdx))
  rw [galerkinRHS_def, heq, B.coeff_eval]

/-! ### Propagation of First and Second Central Moments -/

/-- Generalized polynomial chaos mean recovery `\mu_i = X_{i, 0}` from `zeroIdx`. -/
def mean {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) : ℝ := X i B.zeroIdx
lemma mean_def {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) :
    B.mean X i = X i B.zeroIdx := rfl

/-- Generalized polynomial chaos covariance matrix
`\sigma_{ij} = \sum_{k \neq \mathrm{zeroIdx}} X_{ik} X_{jk} \gamma_k`. -/
noncomputable def cov {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ by
    classical
    exact ∑ k ∈ Finset.univ.erase B.zeroIdx, X i k * X j k * B.normSq k

/-- Sum-over-erased-`zeroIdx` expression for `B.cov X i j` under any `DecidableEq κ` instance. -/
theorem cov_eq_sum_erase [DecidableEq κ] {ι : Type*} (B : GPCBasis μ κ)
    (X : ι → κ → ℝ) (i j : ι) :
    B.cov X i j = ∑ k ∈ Finset.univ.erase B.zeroIdx, X i k * X j k * B.normSq k := by
  simp only [cov, of_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp [Finset.mem_erase]

/-- Under a probability measure `μ`, `B.cov X i j = \sum_k X_{ik} X_{jk} \gamma_k - \mu_i \mu_j`.
-/
theorem cov_eq_sum_sub_mean [IsProbabilityMeasure μ] {ι : Type*} (B : GPCBasis μ κ)
    (X : ι → κ → ℝ) (i j : ι) :
    B.cov X i j = (∑ k, X i k * X j k * B.normSq k) - B.mean X i * B.mean X j := by
  classical
  rw [B.cov_eq_sum_erase, mean_def, mean_def,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ X i k * X j k * B.normSq k)
      (Finset.mem_univ B.zeroIdx),
    B.normSq_zeroIdx, mul_one, add_sub_cancel_left]

/-- Under a finite measure `μ`, expectation expands termwise over gPC state modes. -/
theorem gpcExpect_stateEval_eq_sum [IsFiniteMeasure μ] {ι : Type*} (B : GPCBasis μ κ)
    (X : ι → κ → ℝ) (i : ι) :
    gpcExpect μ (fun z ↦ B.stateEval X z i) = ∑ k, X i k * gpcExpect μ (B.phi k) := by
  change gpcExpect μ (fun z ↦ ∑ k, X i k * B.phi k z) = _
  rw [gpcExpect_sum Finset.univ fun k _ ↦ (B.integrable_phi k).const_mul (X i k)]
  exact Finset.sum_congr rfl fun k _ ↦ gpcExpect_const_mul μ (X i k) (B.phi k)

/-- Exact first-moment propagation identity `\langle x_i \rangle = B.\mathrm{mean}\, X\, i`. -/
@[simp] theorem gpcExpect_stateEval [IsProbabilityMeasure μ] {ι : Type*} (B : GPCBasis μ κ)
    (X : ι → κ → ℝ) (i : ι) : gpcExpect μ (fun z ↦ B.stateEval X z i) = B.mean X i := by
  classical
  rw [B.gpcExpect_stateEval_eq_sum]; simp_rw [B.gpcExpect_phi]
  rw [Finset.sum_eq_single B.zeroIdx]
  · rw [ite_eq_left rfl, mul_one, mean_def]
  · intro k _ hk; rw [ite_eq_right hk, mul_zero]
  · intro h0; exact False.elim (h0 (Finset.mem_univ B.zeroIdx))

/-- Exact second-central-moment propagation identity
`\int (x_i(z) - \mu_i)(x_j(z) - \mu_j)\, d\mu(z) = B.\mathrm{cov}\, X\, i\, j`. -/
theorem integral_centered_stateEval_mul
    {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i j : ι) :
    ∫ z, (B.stateEval X z i - B.mean X i) * (B.stateEval X z j - B.mean X j) ∂μ =
      B.cov X i j := by
  classical
  let Xtilde : ι → κ → ℝ := fun m k ↦ if k = B.zeroIdx then 0 else X m k
  have hcentered : ∀ (m : ι) (z : Ω), B.stateEval X z m - B.mean X m = B.eval (Xtilde m) z := by
    intro m z
    rw [stateEval_def, eval_def, eval_def, mean_def,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ X m k * B.phi k z) (Finset.mem_univ B.zeroIdx),
      B.phi_zeroIdx_apply, mul_one, add_sub_cancel_left,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ Xtilde m k * B.phi k z)
        (Finset.mem_univ B.zeroIdx)]
    simp only [Xtilde, ite_eq_left rfl, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_right (Finset.mem_erase.mp hk).1]
  simp_rw [hcentered]
  change gpcInner μ (B.eval (Xtilde i)) (B.eval (Xtilde j)) = B.cov X i j
  rw [B.gpcInner_eval_eval, B.cov_eq_sum_erase,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ Xtilde i k * Xtilde j k * B.normSq k)
      (Finset.mem_univ B.zeroIdx)]
  simp only [Xtilde, ite_eq_left rfl, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hne : k ≠ B.zeroIdx := (Finset.mem_erase.mp hk).1; rw [ite_eq_right hne, ite_eq_right hne]

/-- Under a probability measure `μ`, the second central moment equals
`\sum_k X_{ik} X_{jk} \gamma_k - \mu_i \mu_j`. -/
theorem integral_centered_stateEval_mul_eq_sum_sub [IsProbabilityMeasure μ]
    {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i j : ι) :
    ∫ z, (B.stateEval X z i - B.mean X i) * (B.stateEval X z j - B.mean X j) ∂μ =
      (∑ k, X i k * X j k * B.normSq k) - B.mean X i * B.mean X j := by
  rw [B.integral_centered_stateEval_mul, B.cov_eq_sum_sub_mean]

/-- Under a probability measure `μ`, the second central moment equals
`\langle x_i, x_j \rangle - \mu_i \mu_j`. -/
theorem integral_centered_stateEval_mul_eq_gpcInner_sub [IsProbabilityMeasure μ]
    {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i j : ι) :
    ∫ z, (B.stateEval X z i - B.mean X i) * (B.stateEval X z j - B.mean X j) ∂μ =
      gpcInner μ (fun z ↦ B.stateEval X z i) (fun z ↦ B.stateEval X z j) -
        B.mean X i * B.mean X j := by
  rw [B.integral_centered_stateEval_mul_eq_sum_sub, ← B.gpcInner_eval_eval (X i) (X j)]; rfl

/-- Diagonal variance specialization `\int (x_i(z) - \mu_i)^2\, d\mu(z) = B.\mathrm{cov}\, X\, i\,
i`. -/
theorem integral_centered_stateEval_sq
    {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) :
    ∫ z, (B.stateEval X z i - B.mean X i) ^ 2 ∂μ = B.cov X i i := by
  simpa only [sq] using B.integral_centered_stateEval_mul X i i

/-- The gPC covariance matrix `B.cov X` is symmetric. -/
theorem isSymm_cov {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) : (B.cov X).IsSymm := by
  classical
  ext i j; simp only [transpose_apply, B.cov_eq_sum_erase]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every gPC covariance matrix `B.cov X` is positive semidefinite. -/
theorem posSemidef_cov {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) :
    (B.cov X).PosSemidef := by
  classical
  let s : Finset κ := Finset.univ.erase B.zeroIdx
  let M : κ → Matrix ι ι ℝ := fun k ↦ Matrix.of fun i j ↦ X i k * X j k * B.normSq k
  have hsum : B.cov X = ∑ k ∈ s, M k := by
    ext i j; simp [s, M, B.cov_eq_sum_erase, Matrix.sum_apply]
  rw [hsum]
  refine posSemidef_sum s fun k _ ↦
    ⟨by ext i j; simp only [M, conjTranspose_apply, of_apply, star_trivial]; ring, fun v ↦ ?_⟩
  simp only [Finsupp.sum, M, of_apply, star_trivial]
  have hsq : (∑ i ∈ v.support, ∑ j ∈ v.support, v i * (X i k * X j k * B.normSq k) * v j) =
      (∑ i ∈ v.support, v i * X i k) ^ 2 * B.normSq k := by
    rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]; exact mul_nonneg (sq_nonneg _) (B.normSq_nonneg k)

/-- Quadratic-form nonnegativity `0 \le v^T (B.\mathrm{cov}\, X) v` for finite state indices. -/
theorem dotProduct_cov_mulVec_nonneg {ι : Type*} [Fintype ι] (B : GPCBasis μ κ)
    (X : ι → κ → ℝ) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (B.cov X *ᵥ v) := by
  simpa using (B.posSemidef_cov X).dotProduct_mulVec_nonneg v

/-- Nonnegativity `0 \le \sigma_{ii}` of every diagonal gPC variance entry. -/
theorem cov_self_nonneg {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) :
    0 ≤ B.cov X i i := (B.posSemidef_cov X).diag_nonneg

/-- Deterministic mode characterization: `B.cov X i i = 0` iff all `X i k` (`k \neq 0`) vanish. -/
theorem cov_self_eq_zero_iff {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i : ι) :
    B.cov X i i = 0 ↔ ∀ k ≠ B.zeroIdx, X i k = 0 := by
  classical
  rw [B.cov_eq_sum_erase,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (mul_self_nonneg (X i k)) (B.normSq_nonneg k))]
  refine ⟨fun hall k hk ↦ ?_, fun hzero k hk ↦ ?_⟩
  · rcases mul_eq_zero.mp (hall k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)) with hsq | hnorm
    · exact mul_self_eq_zero.mp hsq
    · exact False.elim (B.normSq_ne_zero k hnorm)
  · rw [hzero k (Finset.mem_erase.mp hk).1, zero_mul, zero_mul]

/-- Cauchy–Schwarz inequality `\sigma_{ij}^2 \le \sigma_{ii} \sigma_{jj}` for `B.cov X`. -/
theorem cov_sq_le {ι : Type*} (B : GPCBasis μ κ) (X : ι → κ → ℝ) (i j : ι) :
    (B.cov X i j) ^ 2 ≤ B.cov X i i * B.cov X j j := by
  classical
  let s : Finset κ := Finset.univ.erase B.zeroIdx
  rw [B.cov_eq_sum_erase, B.cov_eq_sum_erase, B.cov_eq_sum_erase]
  have h1 : (∑ k ∈ s, X i k * X j k * B.normSq k) =
      ∑ k ∈ s, (X i k * Real.sqrt (B.normSq k)) * (X j k * Real.sqrt (B.normSq k)) :=
    Finset.sum_congr rfl fun k _ ↦ by nth_rw 1 [← Real.mul_self_sqrt (B.normSq_nonneg k)]; ring
  have hdiag : ∀ m : ι, (∑ k ∈ s, X m k * X m k * B.normSq k) =
      ∑ k ∈ s, (X m k * Real.sqrt (B.normSq k)) ^ 2 := fun m ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (B.normSq_nonneg k), sq]
  rw [h1, hdiag i, hdiag j]
  exact Finset.sum_mul_sq_le_sq_mul_sq s
    (fun k ↦ X i k * Real.sqrt (B.normSq k)) (fun k ↦ X j k * Real.sqrt (B.normSq k))

@[simp] theorem mean_coeff [IsProbabilityMeasure μ] {ι : Type*} (B : GPCBasis μ κ)
    (x : ι → Ω → ℝ) (i : ι) :
    B.mean (fun m ↦ B.coeff (x m)) i = gpcExpect μ (x i) := B.coeff_zeroIdx (x i)

/-- Exact variance decomposition for `x_i \in L^2(\mu)` under a probability measure `μ`. -/
theorem integral_sub_gpcExpect_sq_eq_add_cov_coeff [IsProbabilityMeasure μ]
    {ι : Type*} (B : GPCBasis μ κ) {x : ι → Ω → ℝ} {i : ι} (hx : MemLp (x i) 2 μ) :
    ∫ z, (x i z - gpcExpect μ (x i)) ^ 2 ∂μ =
      ∫ z, (x i z - B.proj (x i) z) ^ 2 ∂μ + B.cov (fun m ↦ B.coeff (x m)) i i := by
  classical
  let c : κ → ℝ := fun k ↦ if k = B.zeroIdx then gpcExpect μ (x i) else 0
  have heval_c : B.eval c = fun _ ↦ gpcExpect μ (x i) := by
    ext z; rw [eval_def, Finset.sum_eq_single B.zeroIdx]
    · simp only [c, ite_eq_left rfl, B.phi_zeroIdx_apply, mul_one]
    · intro k _ hk; simp only [c, ite_eq_right hk, zero_mul]
    · intro h0; exact False.elim (h0 (Finset.mem_univ B.zeroIdx))
  have hpyth := B.integral_sub_eval_sq hx c
  rw [heval_c] at hpyth; rw [hpyth]; congr 1
  rw [B.cov_eq_sum_erase,
    ← Finset.add_sum_erase Finset.univ
      (fun k ↦ (B.coeff (x i) k - c k) ^ 2 * B.normSq k) (Finset.mem_univ B.zeroIdx)]
  have hzero : (B.coeff (x i) B.zeroIdx - c B.zeroIdx) ^ 2 * B.normSq B.zeroIdx = 0 := by simp [c]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [c, ite_eq_right (Finset.mem_erase.mp hk).1, sub_zero, sq]

/-- Bessel variance inequality: `B.cov (fun m ↦ B.coeff (x m)) i i` never exceeds the true
variance of `x_i \in L^2(\mu)`. -/
theorem cov_coeff_self_le [IsProbabilityMeasure μ] {ι : Type*} (B : GPCBasis μ κ)
    {x : ι → Ω → ℝ} {i : ι} (hx : MemLp (x i) 2 μ) :
    B.cov (fun m ↦ B.coeff (x m)) i i ≤ ∫ z, (x i z - gpcExpect μ (x i)) ^ 2 ∂μ := by
  rw [B.integral_sub_gpcExpect_sq_eq_add_cov_coeff hx]
  exact le_add_of_nonneg_left (integral_nonneg fun z ↦ sq_nonneg _)

end Chaos

end GPCBasis

/-! ### Exact Gaussian Hermite gPC Representation of Isotropic Gaussian Initial States -/

section GaussianInitialState

/-- Degree-`1` coordinate multi-index `Pi.single i 1` in `BoundedMultiIndex d r` for `1 \le r`. -/
noncomputable def coordBoundedMultiIndex {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    BoundedMultiIndex d r :=
  ⟨Pi.single i 1, by
    rw [mem_boundedMultiIndices_iff, Finset.sum_eq_single i]
    · simpa using hr
    · intro j _ hji; exact Pi.single_eq_of_ne hji 1
    · intro hi; exact False.elim (hi (Finset.mem_univ i))⟩

@[simp] lemma val_coordBoundedMultiIndex {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    (coordBoundedMultiIndex hr i : Fin d → ℕ) = Pi.single i 1 := rfl

private lemma coordBoundedMultiIndex_ne_zero {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    coordBoundedMultiIndex hr i ≠ 0 := fun h ↦ by
  have hi := congrFun (congrArg Subtype.val h) i; simp at hi

private lemma coordBoundedMultiIndex_injective {d r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (coordBoundedMultiIndex (d := d) hr) := fun i j hij ↦ by
  have hi : (Pi.single i (1 : ℕ) : Fin d → ℕ) i = (Pi.single j (1 : ℕ) : Fin d → ℕ) i :=
    congrFun (congrArg Subtype.val hij) i
  by_contra hne; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi

private lemma normSq_coordBoundedMultiIndex {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    (gaussianHermiteGPCBasis d r).normSq (coordBoundedMultiIndex hr i) = 1 := by
  rw [gaussianHermiteGPCBasis_normSq]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- Exact modal gPC coefficient array in `gaussianHermiteGPCBasis d r` (`1 \le r`) representing an
isotropic affine Gaussian state `x_i(z) = m_i + \sigma z_i \sim \mathcal{N}(m, \sigma^2 I_d)`. -/
noncomputable def isotropicGaussianStateCoeffs {d r : ℕ} (hr : 1 ≤ r) (m : Fin d → ℝ) (σ : ℝ)
    (i : Fin d) (α : BoundedMultiIndex d r) : ℝ :=
  (if α = 0 then m i else 0) + if α = coordBoundedMultiIndex hr i then σ else 0

@[simp] theorem stateEval_isotropicGaussianStateCoeffs {d r : ℕ} (hr : 1 ≤ r)
    (m : Fin d → ℝ) (σ : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    (gaussianHermiteGPCBasis d r).stateEval
      (isotropicGaussianStateCoeffs hr m σ) z i = m i + σ * z i := by
  rw [GPCBasis.stateEval_def, GPCBasis.eval_def]
  simp only [isotropicGaussianStateCoeffs, add_mul, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_eq_single 0]
    · simp [gaussianHermiteGPCBasis_phi]
    · intro α _ hα; rw [ite_eq_right hα, zero_mul]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  · rw [Finset.sum_eq_single (coordBoundedMultiIndex hr i)]
    · simp [gaussianHermiteGPCBasis_phi, hermiteProdPoly_single_one]
    · intro α _ hα; rw [ite_eq_right hα, zero_mul]
    · intro hc; exact False.elim (hc (Finset.mem_univ _))

@[simp] theorem mean_isotropicGaussianStateCoeffs {d r : ℕ} (hr : 1 ≤ r) (m : Fin d → ℝ) (σ : ℝ) :
    (gaussianHermiteGPCBasis d r).mean (isotropicGaussianStateCoeffs hr m σ) = m :=
  funext fun i ↦ by
    rw [GPCBasis.mean_def, gaussianHermiteGPCBasis_zeroIdx, isotropicGaussianStateCoeffs,
      ite_eq_left rfl, ite_eq_right (coordBoundedMultiIndex_ne_zero hr i).symm, add_zero]

@[simp] theorem cov_isotropicGaussianStateCoeffs {d r : ℕ} (hr : 1 ≤ r) (m : Fin d → ℝ) (σ : ℝ) :
    (gaussianHermiteGPCBasis d r).cov (isotropicGaussianStateCoeffs hr m σ) =
      (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [(gaussianHermiteGPCBasis d r).cov_eq_sum_erase, gaussianHermiteGPCBasis_zeroIdx,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hmem_i : coordBoundedMultiIndex hr i ∈ Finset.univ.erase (0 : BoundedMultiIndex d r) :=
    Finset.mem_erase.mpr ⟨coordBoundedMultiIndex_ne_zero hr i, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single (coordBoundedMultiIndex hr i)]
  · have hzero : coordBoundedMultiIndex hr i ≠ 0 := coordBoundedMultiIndex_ne_zero hr i
    rw [normSq_coordBoundedMultiIndex, mul_one]
    by_cases hij : i = j
    · subst hij; simp [isotropicGaussianStateCoeffs, hzero, sq]
    · have hne : coordBoundedMultiIndex hr i ≠ coordBoundedMultiIndex hr j :=
        fun h ↦ hij (coordBoundedMultiIndex_injective hr h)
      simp [isotropicGaussianStateCoeffs, hzero, hne, hij]
  · intro α hα hne; simp [isotropicGaussianStateCoeffs, (Finset.mem_erase.mp hα).1, hne]
  · intro hnot; exact False.elim (hnot hmem_i)

/-- Concrete degree-`3` planar Hermite polynomial chaos benchmark matching the initial fluid
particle distribution `\mathcal{N}([1, 1], 0.025\, I_2)` of Sections 4 and 6: the `10`-mode basis
`gaussianHermiteGPCBasis 2 3` represents `x_0(z) = [1, 1]^T + \sqrt{0.025}\, z` exactly with mean
`![1, 1]` and covariance matrix `0.025 • (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem planarInitialGaussian_mean_and_cov :
    let X₀ := isotropicGaussianStateCoeffs (d := 2) (r := 3) (Nat.le_add_left 1 2)
      ![1, 1] (Real.sqrt (25 / 1000))
    (gaussianHermiteGPCBasis 2 3).mean X₀ = ![1, 1] ∧
      (gaussianHermiteGPCBasis 2 3).cov X₀ =
        ((25 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨mean_isotropicGaussianStateCoeffs _ _ _, by
    rw [cov_isotropicGaussianStateCoeffs, Real.sq_sqrt (by norm_num)]⟩

end GaussianInitialState

end Papers.arxiv_2409_04468

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_08563.GreensKernel
public import Papers.arxiv_2402_08563.PoissonSquareSolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Independence.InfinitePi

/-!
# Green's Function Conditional Distributions and Spectral Variance Bounds

This module formalizes Section 2.3.1 (`thm:greens_distribution`, `thm:dst_u_var`, `eq:dst_u_var`,
`colt2024-sample.tex:149–177`) and Appendices B–C (`colt2024-sample.tex:496–576`) of
`arXiv:2402.08563v2` under standard Lean axioms:

* **Theorem 2 (`thm:greens_distribution`)**: Formalizes the free-space Newtonian conditional law
  `greensPointwiseConditionalLaw` ($\mathcal{N}(u_0(x,y), \sigma_f^2 K(x,y))$), proves explicit
  disproofs of the literal free-space formula for genuine Dirichlet PDE solutions on
  $\partial\Omega$ and at the interior center $(1/2, 1/2)$ under both spectral white-noise forcing
  and spatially constant Gaussian noise, constructs probability-space witnesses satisfying all
  standing hypotheses (including `IsForwardNoisyObservation`), and proves the sharp repair
  using exact $N$-mode classical Dirichlet solutions $u^{(N)}$ with conditional law
  $\mathcal{N}(u_0(x,y), \sigma_f^2 K_D^{(N)}(x,y))$ and variance limit
  $\sigma_f^2 K_D^{(N)}(x,y) \to \sigma_f^2 K_D(x,y)$.
* **Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`)**: Proves the spectral variance bound
  $\mathrm{Var}[\overline{\mathbf{u}}^{(n,m)} \mid f_0] \le \overline{\mathbf{K}}^{(n,m)}
  \sigma_f^2$ for genuine classical Dirichlet PDE solutions under spectral white-noise forcing and
  spatially constant Gaussian noise, the Newtonian-potential DST Fubini identity and
  piecewise-constant white-noise DST variance bound, and the unconditional bound on
  `eigenfunctionNewtonianPotential`.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Real Interval NNReal

/-! ### 1. Finite Gaussian sums and finite-sum PDE/DST linearity helpers -/

private theorem hasLaw_finset_sum_gaussianReal
    {Ω_P ι : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {X : ι → Ω_P → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω)
      (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun i : s ↦ X i) P := hindep.precomp Subtype.val_injective
  have hsublaw : ∀ i : s, HasLaw (X i) (gaussianReal (m i) (v i)) P := fun i ↦ hX i i.2
  have key : ∀ t : Finset s, HasLaw (∑ i ∈ t, X (i : ι))
      (gaussianReal (∑ i ∈ t, m (i : ι)) (∑ i ∈ t, v (i : ι))) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
      have hind := hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hsublaw j).aemeasurable) hi
      have hadd := hind.symm.hasLaw_add (hsublaw i) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hfun : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i : s, X (i : ι) := by
    funext ω; rw [Finset.sum_apply]; exact (Finset.sum_coe_sort s fun i ↦ X i ω).symm
  rw [hfun, ← Finset.sum_coe_sort s m, ← Finset.sum_coe_sort s v]
  exact key Finset.univ

private theorem hasLaw_finset_sum_mul_gaussianReal
    {Ω_P ι : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {X : ι → Ω_P → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (s : Finset ι) (a : ι → ℝ)
    (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (gaussianReal (∑ i ∈ s, a i * m i)
        (∑ i ∈ s, NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P :=
  hasLaw_finset_sum_gaussianReal (hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop) s
    fun i hi ↦ gaussianReal_const_mul (hX i hi) (a i)

theorem hasLaw_const_add_mul_gaussianReal {Ω_P : Type*} [MeasurableSpace Ω_P]
    {P : Measure Ω_P} {Z : Ω_P → ℝ} {m c s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hweq : c ^ 2 * s = w) (hZ : HasLaw Z (gaussianReal 0 ⟨s, hs⟩) P) :
    HasLaw (fun ω ↦ m + c * Z ω) (gaussianReal m ⟨w, hw⟩) P := by
  have hpar : gaussianReal (c * 0 + m) (NNReal.mk (c ^ 2) (sq_nonneg c) * ⟨s, hs⟩) =
      gaussianReal m ⟨w, hw⟩ :=
    congr_arg₂ gaussianReal (by ring) (Subtype.ext hweq)
  exact hpar ▸ gaussianReal_const_add (gaussianReal_const_mul hZ c) m

theorem hasLaw_const_add_doubleSum_mul_gaussianReal {Ω_P : Type*} [MeasurableSpace Ω_P]
    {P : Measure Ω_P} (s t : Finset ℕ) (c : ℝ) (a : ℕ × ℕ → ℝ) (v : ℕ × ℕ → ℝ≥0)
    {ξ : ℕ × ℕ → Ω_P → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ s ×ˢ t, HasLaw (ξ k) (gaussianReal 0 (v k)) P) :
    HasLaw (fun ω ↦ c + ∑ i ∈ s, ∑ j ∈ t, a (i, j) * ξ (i, j) ω)
      (gaussianReal c (∑ i ∈ s, ∑ j ∈ t, NNReal.mk (a (i, j) ^ 2) (sq_nonneg _) * v (i, j)))
      P := by
  have hsum := hasLaw_finset_sum_mul_gaussianReal hindep (s ×ˢ t) a hξ
  have hmean : (∑ k ∈ s ×ˢ t, a k * (0 : ℝ)) = 0 := by simp
  have heq : (fun ω ↦ c + ∑ i ∈ s, ∑ j ∈ t, a (i, j) * ξ (i, j) ω) =
      fun ω ↦ c + ∑ k ∈ s ×ˢ t, a k * ξ k ω := by ext ω; rw [Finset.sum_product]
  have hvar : (∑ k ∈ s ×ˢ t, NNReal.mk (a k ^ 2) (sq_nonneg _) * v k) =
      ∑ i ∈ s, ∑ j ∈ t, NNReal.mk (a (i, j) ^ 2) (sq_nonneg _) * v (i, j) :=
    Finset.sum_product s t (fun k ↦ NNReal.mk (a k ^ 2) (sq_nonneg _) * v k)
  rw [hmean, hvar] at hsum
  simpa [heq, zero_add] using gaussianReal_const_add hsum c

theorem hasLaw_const_add_doubleSum_sq_gaussianReal {Ω_P : Type*} [MeasurableSpace Ω_P]
    {P : Measure Ω_P} (s t : Finset ℕ) (c : ℝ) (a : ℕ × ℕ → ℝ) (σ_f : ℝ)
    {ξ : ℕ × ℕ → Ω_P → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ s ×ˢ t, HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ c + ∑ i ∈ s, ∑ j ∈ t, a (i, j) * ξ (i, j) ω)
      (gaussianReal c ⟨σ_f ^ 2 * ∑ i ∈ s, ∑ j ∈ t, (a (i, j)) ^ 2,
        mul_nonneg (sq_nonneg σ_f) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)⟩) P := by
  let v₀ : ℝ≥0 := ⟨σ_f ^ 2, sq_nonneg _⟩
  have h := hasLaw_const_add_doubleSum_mul_gaussianReal s t c a (fun _ ↦ v₀) hindep hξ
  have hvar : (∑ i ∈ s, ∑ j ∈ t, NNReal.mk (a (i, j) ^ 2) (sq_nonneg _) * v₀) =
      ⟨σ_f ^ 2 * ∑ i ∈ s, ∑ j ∈ t, (a (i, j)) ^ 2,
        mul_nonneg (sq_nonneg σ_f) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change a (i, j) ^ 2 * σ_f ^ 2 = σ_f ^ 2 * a (i, j) ^ 2
    ring
  exact hvar ▸ h

private lemma ne_gaussianReal_of_var_ne {m₁ m₂ v₁ v₂ : ℝ} {hv₁ : 0 ≤ v₁} {hv₂ : 0 ≤ v₂}
    (hne : v₁ ≠ v₂) : gaussianReal m₁ ⟨v₁, hv₁⟩ ≠ gaussianReal m₂ ⟨v₂, hv₂⟩ := fun h ↦
  hne (congrArg NNReal.toReal (gaussianReal_ext_iff.mp h).2)

theorem laplacian2D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (p : ℝ × ℝ) :
    laplacian2D (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, laplacian2D (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [laplacian2D_add (hf a (Finset.mem_insert_self a t)).contDiffAt
        (ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).contDiffAt,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem continuousOn_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) unitSquare) :
    ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) unitSquare := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem dst2D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) unitSquare) (n m : ℕ) :
    dst2D (fun p ↦ ∑ i ∈ s, f i p) n m = ∑ i ∈ s, dst2D (f i) n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [dst2D_add (hf a (Finset.mem_insert_self a t))
        (continuousOn_sum_aux t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem dst2D_doubleSum_eigenfunction2D (s t : Finset ℕ) (c : ℕ × ℕ → ℝ) (n m : ℕ) :
    dst2D (fun p ↦ ∑ n' ∈ s, ∑ m' ∈ t, c (n', m') * eigenfunction2D n' m' p) n m =
      ∑ n' ∈ s, ∑ m' ∈ t, c (n', m') * dst2D (eigenfunction2D n' m') n m := by
  have hterm : ∀ n' m', ContinuousOn (fun p ↦ c (n', m') * eigenfunction2D n' m' p) unitSquare :=
    fun n' m' ↦ continuousOn_const.mul (contDiff_eigenfunction2D n' m').continuous.continuousOn
  rw [dst2D_finset_sum s (fun n' p ↦ ∑ m' ∈ t, c (n', m') * eigenfunction2D n' m' p)
    (fun n' _ ↦ continuousOn_sum_aux t (fun m' p ↦ c (n', m') * eigenfunction2D n' m' p)
      fun m' _ ↦ hterm n' m')]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [dst2D_finset_sum t (fun m' p ↦ c (n', m') * eigenfunction2D n' m' p)
    (fun m' _ ↦ hterm n' m')]
  exact Finset.sum_congr rfl fun m' _ ↦ dst2D_const_mul (c (n', m')) (eigenfunction2D n' m') n m

private theorem hasLaw_gaussianReal_variance_eq {Ω_P : Type*} [MeasurableSpace Ω_P]
    {P : Measure Ω_P} {X : Ω_P → ℝ} {m x : ℝ} {hx : 0 ≤ x}
    (hX : HasLaw X (gaussianReal m ⟨x, hx⟩) P) : variance X P = x :=
  (variance_id_map hX.aemeasurable).symm.trans
    ((congrArg (variance id) hX.map_eq).trans variance_id_gaussianReal)

/-! ### 2. Theorem 2: Newtonian law, Dirichlet PDE disproofs, witness, and sharp repair -/

/-- The free-space Newtonian conditional Gaussian law
$\mathcal{N}(u_0(x, y), \sigma_f^2 K(x, y))$ appearing in Theorem 2 (`thm:greens_distribution`).
As established below, $\sigma_f^2 K(x, y)$ is the exact variance of the free-space Newtonian
potential $N[z_f](x, y)$ without the boundary single-layer correction, and differs from the
variance of true Dirichlet PDE solutions both on $\partial\Omega$ and at the center $(1/2, 1/2)$. -/
noncomputable def greensPointwiseConditionalLaw (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    Measure ℝ :=
  gaussianReal (u₀ p)
    ⟨σ_f ^ 2 * greensVarianceKernel p,
      mul_nonneg (sq_nonneg σ_f) (greensVarianceKernel_nonneg p)⟩

theorem greensPointwiseConditionalLaw_def (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    greensPointwiseConditionalLaw u₀ σ_f p = gaussianReal (u₀ p)
      ⟨σ_f ^ 2 * greensVarianceKernel p,
        mul_nonneg (sq_nonneg σ_f) (greensVarianceKernel_nonneg p)⟩ := by rfl

/-- Pushing forward $\mathcal{N}(0, \sigma_f^2 K(x, y))$ of the free-space Newtonian potential
$N[z_f](x, y)$ by adding $u_0(x, y)$ gives `greensPointwiseConditionalLaw u₀ σ_f p`. -/
theorem thm_greens_distribution_map (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    (gaussianReal 0
      ⟨σ_f ^ 2 * greensVarianceKernel p,
        mul_nonneg (sq_nonneg σ_f) (greensVarianceKernel_nonneg p)⟩).map (u₀ p + ·) =
      greensPointwiseConditionalLaw u₀ σ_f p := by
  have h := gaussianReal_map_const_add (μ := 0)
    (v := ⟨σ_f ^ 2 * greensVarianceKernel p,
      mul_nonneg (sq_nonneg σ_f) (greensVarianceKernel_nonneg p)⟩) (u₀ p)
  simpa [greensPointwiseConditionalLaw_def, zero_add] using h

/-- Newtonian-potential random-variable law: if the free-space Newtonian potential $N[z_f](p)$
(without the boundary single-layer correction) has law $\mathcal{N}(0, \sigma_f^2 K(p))$, then
$u_0(p) + N[z_f](p)$ has law `greensPointwiseConditionalLaw u₀ σ_f p`. -/
theorem thm_greens_distribution_newtonian_hasLaw
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) {N_z : Ω_P → ℝ}
    (hN : HasLaw N_z
      (gaussianReal 0
        ⟨σ_f ^ 2 * greensVarianceKernel p,
          mul_nonneg (sq_nonneg σ_f) (greensVarianceKernel_nonneg p)⟩) P) :
    HasLaw (fun ω ↦ u₀ p + N_z ω) (greensPointwiseConditionalLaw u₀ σ_f p) P := by
  simpa [greensPointwiseConditionalLaw_def, zero_add] using gaussianReal_const_add hN (u₀ p)

@[simp]
theorem thm_greens_distribution_mean (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    (∫ w, w ∂(greensPointwiseConditionalLaw u₀ σ_f p)) = u₀ p :=
  integral_id_gaussianReal

@[simp]
theorem thm_greens_distribution_variance (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    variance id (greensPointwiseConditionalLaw u₀ σ_f p) =
      σ_f ^ 2 * greensVarianceKernel p :=
  variance_id_gaussianReal

/-- Limiting Dirichlet Green's variance kernel at the center $(1/2, 1/2)$ is strictly less than
the free-space variance kernel: $K_D(1/2, 1/2) \le 1/60 < 13/640 \le K(1/2, 1/2)$. -/
theorem dirichletGreensVarianceKernelInf_center_lt_greensVarianceKernel :
    dirichletGreensVarianceKernelInf (1 / 2, 1 / 2) < greensVarianceKernel (1 / 2, 1 / 2) :=
  (le_of_tendsto (tendsto_dirichletGreensVarianceKernel (1 / 2, 1 / 2))
      (Eventually.of_forall fun N ↦ (dirichletGreensVarianceKernel_center_lt N).le)).trans_lt
    (lt_of_lt_of_le (by norm_num) le_greensVarianceKernel_center)

/-- Truncated $N$-mode spectral white-noise forcing
$z_f^{(N)}(x, y) = \sum_{n=1}^N \sum_{m=1}^N \xi_{n,m} (2 u_{n,m}(x, y))$
in the $L^2(\Omega)$-orthonormal Dirichlet basis $e_{n,m} = 2 u_{n,m}$. -/
noncomputable def dirichletSpectralNoise (N : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ξ (n, m) * (2 * eigenfunction2D n m p)

theorem dirichletSpectralNoise_def (N : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    dirichletSpectralNoise N ξ p = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      ξ (n, m) * (2 * eigenfunction2D n m p) := by rfl

/-- Exact classical $C^2$ Dirichlet solution
$u_z^{(N)}(x, y) = \sum_{n=1}^N \sum_{m=1}^N \frac{2}{\lambda_{n,m}} \xi_{n,m} u_{n,m}(x, y)$
solving $\Delta u_z^{(N)} = z_f^{(N)}$ with $u_z^{(N)} = 0$ on $\partial\Omega$. -/
noncomputable def dirichletSpectralSol (N : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
    (2 / eigenvalue2D n m) * ξ (n, m) * eigenfunction2D n m p

theorem dirichletSpectralSol_def (N : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    dirichletSpectralSol N ξ p = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      (2 / eigenvalue2D n m) * ξ (n, m) * eigenfunction2D n m p := by rfl

theorem contDiff_dirichletSpectralSol (N : ℕ) (ξ : ℕ × ℕ → ℝ) :
    ContDiff ℝ ⊤ (dirichletSpectralSol N ξ) := by
  rw [show dirichletSpectralSol N ξ = _ from funext (dirichletSpectralSol_def N ξ)]
  exact ContDiff.sum fun n _ ↦ ContDiff.sum fun m _ ↦
    contDiff_const.mul (contDiff_eigenfunction2D n m)

theorem dirichletSpectralSol_isDirichletZero (N : ℕ) (ξ : ℕ × ℕ → ℝ) :
    IsDirichletZero (dirichletSpectralSol N ξ) := isDirichletZero_iff.mpr fun p hp ↦ by
  rw [dirichletSpectralSol_def]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [isDirichletZero_iff.mp (eigenfunction2D_isDirichletZero n m) p hp, mul_zero]

theorem laplacian2D_dirichletSpectralSol (N : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (dirichletSpectralSol N ξ) p = dirichletSpectralNoise N ξ p := by
  rw [show dirichletSpectralSol N ξ = _ from funext (dirichletSpectralSol_def N ξ),
    laplacian2D_finset_sum _ _ (fun n _ ↦ ContDiff.sum fun m _ ↦
      contDiff_const.mul ((contDiff_eigenfunction2D n m).of_le le_top)) p,
        dirichletSpectralNoise_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [laplacian2D_finset_sum _ _ (fun m _ ↦
    contDiff_const.mul ((contDiff_eigenfunction2D n m).of_le le_top)) p]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hne : eigenvalue2D n m ≠ 0 := eigenvalue2D_ne_zero (Or.inl (Finset.mem_Icc.mp hn).1)
  rw [laplacian2D_const_mul, laplacian2D_eigenfunction2D]; field_simp [hne]

theorem isPoissonSolution_dirichletSpectralSol (N : ℕ) (ξ : ℕ × ℕ → ℝ) :
    IsPoissonSolution (dirichletSpectralSol N ξ) (dirichletSpectralNoise N ξ) :=
  isPoissonSolution_of_contDiffOn ((contDiff_dirichletSpectralSol N ξ).of_le le_top).contDiffOn
    (dirichletSpectralSol_isDirichletZero N ξ) fun p _ ↦ laplacian2D_dirichletSpectralSol N ξ p

theorem isForwardNoisyObservation_dirichletSpectralSol {u₀ f₀ : ℝ × ℝ → ℝ}
    (hu₀ : IsPoissonSolution u₀ f₀) (hf₀ : ContinuousOn f₀ unitSquare)
    (N : ℕ) (ξ : ℕ × ℕ → ℝ) :
    IsForwardNoisyObservation u₀ (dirichletSpectralNoise N ξ)
      (fun p ↦ f₀ p + dirichletSpectralNoise N ξ p) := by
  have h := isPoissonSolution_iff.mp hu₀
  have hnoise_cont : ContinuousOn (dirichletSpectralNoise N ξ) unitSquare := by
    rw [show dirichletSpectralNoise N ξ = _ from funext (dirichletSpectralNoise_def N ξ)]
    exact continuousOn_sum_aux _ _ fun n _ ↦ continuousOn_sum_aux _ _ fun m _ ↦
      continuousOn_const.mul
        (continuousOn_const.mul (contDiff_eigenfunction2D n m).continuous.continuousOn)
  exact isForwardNoisyObservation_iff.mpr
    ⟨h.1, h.2.1, h.2.2.1, hf₀.add hnoise_cont, fun p hp ↦ by rw [h.2.2.2 p hp]⟩

theorem isPoissonSolution_add_dirichletSpectralSol {u₀ f₀ : ℝ × ℝ → ℝ}
    (hu₀ : IsPoissonSolution u₀ f₀) (N : ℕ) (ξ : ℕ × ℕ → ℝ) :
    IsPoissonSolution (fun p ↦ u₀ p + dirichletSpectralSol N ξ p)
      (fun p ↦ f₀ p + dirichletSpectralNoise N ξ p) := by
  have h₀ := isPoissonSolution_iff.mp hu₀
  have hsol := isPoissonSolution_iff.mp (isPoissonSolution_dirichletSpectralSol N ξ)
  refine isPoissonSolution_iff.mpr
    ⟨h₀.1.add hsol.1, h₀.2.1.add hsol.2.1, h₀.2.2.1.add hsol.2.2.1, fun p hp ↦ ?_⟩
  rw [laplacian2D_add (h₀.2.1.contDiffAt (isOpen_unitSquareInterior.mem_nhds hp))
    ((contDiff_dirichletSpectralSol N ξ).of_le le_top).contDiffAt, h₀.2.2.2 p hp, hsol.2.2.2 p hp]

/-- Sharp repair of Theorem 2: the exact $N$-mode classical Dirichlet spectral solution
$u^{(N)} = u_0 + u_z^{(N)}$ has conditional law
$\mathcal{N}(u_0(x, y), \sigma_f^2 K_D^{(N)}(x, y))$ at every $p = (x, y) \in \mathbb{R}^2$. -/
noncomputable def dirichletPointwiseConditionalLaw (N : ℕ) (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ)
    (p : ℝ × ℝ) : Measure ℝ :=
  gaussianReal (u₀ p)
    ⟨σ_f ^ 2 * dirichletGreensVarianceKernel N p,
      mul_nonneg (sq_nonneg σ_f) (dirichletGreensVarianceKernel_nonneg N p)⟩

theorem dirichletPointwiseConditionalLaw_def (N : ℕ) (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    dirichletPointwiseConditionalLaw N u₀ σ_f p = gaussianReal (u₀ p)
      ⟨σ_f ^ 2 * dirichletGreensVarianceKernel N p,
        mul_nonneg (sq_nonneg σ_f) (dirichletGreensVarianceKernel_nonneg N p)⟩ := by rfl

theorem thm_greens_distribution_dirichlet_spectral_hasLaw
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (N : ℕ) (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p)
      (dirichletPointwiseConditionalLaw N u₀ σ_f p) P := by
  let a : ℕ × ℕ → ℝ := fun k ↦ (2 / eigenvalue2D k.1 k.2) * eigenfunction2D k.1 k.2 p
  have hlaw := hasLaw_const_add_doubleSum_sq_gaussianReal
    (Finset.Icc 1 N) (Finset.Icc 1 N) (u₀ p) a σ_f hindep hξ
  have hsol_eq : (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) =
      fun ω ↦ u₀ p + ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, a (n, m) * ξ (n, m) ω := by
    ext ω; rw [dirichletSpectralSol_def]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by dsimp only [a]; ring
  have hker_eq : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (a (n, m)) ^ 2) =
      dirichletGreensVarianceKernel N p := by
    rw [dirichletGreensVarianceKernel_def]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by dsimp only [a]; ring
  have hmeas_eq : gaussianReal (u₀ p)
        ⟨σ_f ^ 2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (a (n, m)) ^ 2,
          mul_nonneg (sq_nonneg σ_f) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            sq_nonneg _)⟩ =
      dirichletPointwiseConditionalLaw N u₀ σ_f p := by
    rw [dirichletPointwiseConditionalLaw_def]
    congr 1; exact NNReal.eq (congrArg (σ_f ^ 2 * ·) hker_eq)
  exact hmeas_eq ▸ (hsol_eq ▸ hlaw)

theorem thm_greens_distribution_dirichlet_variance_tendsto
    (u₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun N ↦ variance id (dirichletPointwiseConditionalLaw N u₀ σ_f p)) atTop
      (𝓝 (σ_f ^ 2 * dirichletGreensVarianceKernelInf p)) := by
  have hfun : (fun N ↦ variance id (dirichletPointwiseConditionalLaw N u₀ σ_f p)) =
      fun N ↦ σ_f ^ 2 * dirichletGreensVarianceKernel N p :=
    funext fun _ ↦ variance_id_gaussianReal
  rw [hfun]
  exact (tendsto_dirichletGreensVarianceKernel p).const_mul (σ_f ^ 2)

/-- Boundary disproof of Theorem 2 (`thm:greens_distribution`): at any $p \in \partial\Omega$, every
Dirichlet PDE solution $u = u_0 + u_z$ satisfying `IsPoissonSolution` equals $u_0(p)$
deterministically (variance $0$), whereas the free-space variance $\sigma_f^2 K(p)$ is strictly
positive whenever $\sigma_f \ne 0$. -/
theorem thm_greens_distribution_false_on_boundary
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P} [IsProbabilityMeasure P]
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {p : ℝ × ℝ} (hp : p ∈ unitSquareBoundary)
    {u_z f : Ω_P → ℝ × ℝ → ℝ}
    (hu : ∀ ω, IsPoissonSolution (fun q ↦ u₀ q + u_z ω q) (f ω)) :
    variance (fun ω ↦ u₀ p + u_z ω p) P = 0 ∧
      variance (fun ω ↦ u₀ p + u_z ω p) P ≠ σ_f ^ 2 * greensVarianceKernel p ∧
      P.map (fun ω ↦ u₀ p + u_z ω p) ≠ greensPointwiseConditionalLaw u₀ σ_f p ∧
      greensPointwiseConditionalLaw u₀ σ_f p ≠ Measure.dirac (u₀ p) := by
  have hlaw : HasLaw (fun ω ↦ u₀ p + u_z ω p) (gaussianReal (u₀ p) ⟨0, le_rfl⟩) P := by
    change HasLaw (fun ω ↦ u₀ p + u_z ω p) (gaussianReal (u₀ p) 0) P
    rw [gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      have htot := (isDirichletZero_iff.mp (isPoissonSolution_iff.mp (hu ω)).2.2.1) p hp
      have hu0_bd := (isDirichletZero_iff.mp (isPoissonSolution_iff.mp hu₀).2.2.1) p hp
      exact htot.trans hu0_bd.symm)
  have hvar0 : variance (fun ω ↦ u₀ p + u_z ω p) P = 0 := hasLaw_gaussianReal_variance_eq hlaw
  have hpos : 0 < σ_f ^ 2 * greensVarianceKernel p := mul_pos (sq_pos_of_ne_zero hσ)
    (greensVarianceKernel_pos_of_mem_unitSquare (mem_unitSquareBoundary_iff.mp hp).1)
  refine ⟨hvar0, ne_of_eq_of_ne hvar0 hpos.ne, ?_, ?_⟩
  · rw [hlaw.map_eq, greensPointwiseConditionalLaw_def]; exact ne_gaussianReal_of_var_ne hpos.ne
  · rw [greensPointwiseConditionalLaw_def, ← gaussianReal_zero_var (u₀ p)]
    exact ne_gaussianReal_of_var_ne hpos.ne'

/-- Boundary disproof of Theorem 2 (`thm:greens_distribution`) under $N$-mode spectral white-noise
forcing: at any $p \in \partial\Omega$, the exact classical $C^2$ Dirichlet solution
$u^{(N)} = u_0 + u_z^{(N)}$ satisfies `IsForwardNoisyObservation` and `IsPoissonSolution`, has
variance $0$ at $p$, and its conditional law differs from `greensPointwiseConditionalLaw u₀ σ_f p`,
which is non-degenerate whenever $\sigma_f \ne 0$. -/
theorem thm_greens_distribution_false_on_boundary_spectral
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (N : ℕ) {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    (hf₀ : ContinuousOn f₀ unitSquare)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {p : ℝ × ℝ} (hp : p ∈ unitSquareBoundary)
    {ξ : ℕ × ℕ → Ω_P → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    (∀ ω, IsForwardNoisyObservation u₀ (dirichletSpectralNoise N (fun k ↦ ξ k ω))
        (fun q ↦ f₀ q + dirichletSpectralNoise N (fun k ↦ ξ k ω) q)) ∧
      (∀ ω, IsPoissonSolution (fun q ↦ u₀ q + dirichletSpectralSol N (fun k ↦ ξ k ω) q)
        (fun q ↦ f₀ q + dirichletSpectralNoise N (fun k ↦ ξ k ω) q)) ∧
      variance (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) P = 0 ∧
      variance (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) P ≠
        σ_f ^ 2 * greensVarianceKernel p ∧
      P.map (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) ≠
        greensPointwiseConditionalLaw u₀ σ_f p ∧
      greensPointwiseConditionalLaw u₀ σ_f p ≠ Measure.dirac (u₀ p) := by
  have hlaw := thm_greens_distribution_dirichlet_spectral_hasLaw N u₀ σ_f p hindep hξ
  have hlaw' : HasLaw (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p)
      (gaussianReal (u₀ p) ⟨0, le_rfl⟩) P := by
    have hzero : dirichletPointwiseConditionalLaw N u₀ σ_f p = gaussianReal (u₀ p) ⟨0, le_rfl⟩ := by
      rw [dirichletPointwiseConditionalLaw_def]
      congr 1
      apply NNReal.eq
      simp [dirichletGreensVarianceKernel_eq_zero_on_boundary N hp]
    exact hzero ▸ hlaw
  have hvar0 : variance (fun ω ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) P = 0 :=
    hasLaw_gaussianReal_variance_eq hlaw'
  have hpos : 0 < σ_f ^ 2 * greensVarianceKernel p := mul_pos (sq_pos_of_ne_zero hσ)
    (greensVarianceKernel_pos_of_mem_unitSquare (mem_unitSquareBoundary_iff.mp hp).1)
  refine ⟨fun ω ↦ isForwardNoisyObservation_dirichletSpectralSol hu₀ hf₀ N (fun k ↦ ξ k ω),
    fun ω ↦ isPoissonSolution_add_dirichletSpectralSol hu₀ N (fun k ↦ ξ k ω),
    hvar0, ne_of_eq_of_ne hvar0 hpos.ne, ?_, ?_⟩
  · rw [hlaw'.map_eq, greensPointwiseConditionalLaw_def]
    exact ne_gaussianReal_of_var_ne hpos.ne
  · rw [greensPointwiseConditionalLaw_def, ← gaussianReal_zero_var (u₀ p)]
    exact ne_gaussianReal_of_var_ne hpos.ne'

/-- Interior center disproof of Theorem 2 (`thm:greens_distribution`) under $N$-mode spectral
white-noise forcing: for every $N \in \mathbb{N}$ and $\sigma_f \ne 0$, the exact classical $C^2$
Dirichlet solution $u^{(N)} = u_0 + u_z^{(N)}$ satisfying `IsForwardNoisyObservation` and
`IsPoissonSolution` has strictly smaller variance at $(1/2, 1/2)$ than $\sigma_f^2 K(1/2, 1/2)$,
and its conditional law differs from `greensPointwiseConditionalLaw u₀ σ_f (1 / 2, 1 / 2)`. -/
theorem thm_greens_distribution_false_at_center_spectral
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (N : ℕ) {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    (hf₀ : ContinuousOn f₀ unitSquare)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    (∀ ω, IsForwardNoisyObservation u₀ (dirichletSpectralNoise N (fun k ↦ ξ k ω))
        (fun p ↦ f₀ p + dirichletSpectralNoise N (fun k ↦ ξ k ω) p)) ∧
      (∀ ω, IsPoissonSolution (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p)
        (fun p ↦ f₀ p + dirichletSpectralNoise N (fun k ↦ ξ k ω) p)) ∧
      variance (fun ω ↦ u₀ (1 / 2, 1 / 2) + dirichletSpectralSol N (fun k ↦ ξ k ω) (1 / 2, 1 / 2))
          P < σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) ∧
        P.map (fun ω ↦ u₀ (1 / 2, 1 / 2) + dirichletSpectralSol N (fun k ↦ ξ k ω) (1 / 2, 1 / 2)) ≠
          greensPointwiseConditionalLaw u₀ σ_f (1 / 2, 1 / 2) := by
  have hlaw := thm_greens_distribution_dirichlet_spectral_hasLaw N u₀ σ_f (1 / 2, 1 / 2) hindep hξ
  have hlaw' : HasLaw
      (fun ω ↦ u₀ (1 / 2, 1 / 2) + dirichletSpectralSol N (fun k ↦ ξ k ω) (1 / 2, 1 / 2))
      (gaussianReal (u₀ (1 / 2, 1 / 2))
        ⟨σ_f ^ 2 * dirichletGreensVarianceKernel N (1 / 2, 1 / 2),
          mul_nonneg (sq_nonneg σ_f) (dirichletGreensVarianceKernel_nonneg N (1 / 2, 1 / 2))⟩) P :=
    dirichletPointwiseConditionalLaw_def N u₀ σ_f (1 / 2, 1 / 2) ▸ hlaw
  have hvar : variance (fun ω ↦ u₀ (1 / 2, 1 / 2) +
      dirichletSpectralSol N (fun k ↦ ξ k ω) (1 / 2, 1 / 2)) P =
      σ_f ^ 2 * dirichletGreensVarianceKernel N (1 / 2, 1 / 2) :=
    hasLaw_gaussianReal_variance_eq hlaw'
  have hlt : σ_f ^ 2 * dirichletGreensVarianceKernel N (1 / 2, 1 / 2) <
      σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) :=
    mul_lt_mul_of_pos_left (dirichletGreensVarianceKernel_center_lt_greensVarianceKernel N)
      (sq_pos_of_ne_zero hσ)
  refine ⟨fun ω ↦ isForwardNoisyObservation_dirichletSpectralSol hu₀ hf₀ N (fun k ↦ ξ k ω),
    fun ω ↦ isPoissonSolution_add_dirichletSpectralSol hu₀ N (fun k ↦ ξ k ω),
    hvar.symm ▸ hlt, ?_⟩
  rw [hlaw.map_eq, dirichletPointwiseConditionalLaw_def, greensPointwiseConditionalLaw_def]
  exact ne_gaussianReal_of_var_ne hlt.ne

private theorem isPoissonSolution_add_const_mul_of_one {u₀ f₀ v : ℝ × ℝ → ℝ}
    (hu₀ : IsPoissonSolution u₀ f₀) (hv : IsPoissonSolution v (fun _ ↦ 1)) (c : ℝ) :
    IsPoissonSolution (fun p ↦ u₀ p + c * v p) (fun p ↦ f₀ p + c) := by
  have h₀ := isPoissonSolution_iff.mp hu₀
  have hv' := isPoissonSolution_iff.mp hv
  refine isPoissonSolution_iff.mpr ⟨h₀.1.add (continuousOn_const.mul hv'.1),
    h₀.2.1.add (contDiffOn_const.mul hv'.2.1), h₀.2.2.1.add (hv'.2.2.1.const_mul c), fun p hp ↦ ?_⟩
  rw [laplacian2D_add (h₀.2.1.contDiffAt (isOpen_unitSquareInterior.mem_nhds hp))
    (contDiffAt_const.mul (hv'.2.1.contDiffAt (isOpen_unitSquareInterior.mem_nhds hp))),
    laplacian2D_const_mul, h₀.2.2.2 p hp, hv'.2.2.2 p hp, mul_one]

/-- Interior center disproof of Theorem 2 (`thm:greens_distribution`) under spatially constant
Gaussian noise $z_f(\omega) \equiv Z(\omega) \sim \mathcal{N}(0, \sigma_f^2)$: for any classical
$C^2$ Dirichlet solution $v$ to $\Delta v = 1, v|_{\partial\Omega} = 0$, the weak maximum principle
gives $|v(1/2, 1/2)| \le 1/8$, hence
$\mathrm{Var}[u(1/2, 1/2)] = \sigma_f^2 v(1/2, 1/2)^2 \le \sigma_f^2 / 64 < \sigma_f^2 (13/640) \le
\sigma_f^2 K(1/2, 1/2)$. -/
theorem thm_greens_distribution_false_at_center_const_noise
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ v : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀) (hf₀ : ContinuousOn f₀ unitSquare)
    (hv : IsPoissonSolution v (fun _ ↦ 1))
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {Z : Ω_P → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    (∀ ω, IsForwardNoisyObservation u₀ (fun _ ↦ Z ω) (fun p ↦ f₀ p + Z ω)) ∧
      (∀ ω, IsPoissonSolution (fun p ↦ u₀ p + Z ω * v p) (fun p ↦ f₀ p + Z ω)) ∧
      variance (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * v (1 / 2, 1 / 2)) P <
        σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) ∧
      P.map (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * v (1 / 2, 1 / 2)) ≠
        greensPointwiseConditionalLaw u₀ σ_f (1 / 2, 1 / 2) := by
  let c : ℝ := v (1 / 2, 1 / 2)
  have hlaw : HasLaw (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * c) (gaussianReal (u₀ (1 / 2, 1 / 2))
      ⟨σ_f ^ 2 * c ^ 2, mul_nonneg (sq_nonneg σ_f) (sq_nonneg c)⟩) P := by
    simpa [mul_comm] using hasLaw_const_add_mul_gaussianReal (sq_nonneg σ_f)
      (mul_nonneg (sq_nonneg σ_f) (sq_nonneg c)) (mul_comm _ _) hZ
  have hvar : variance (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * c) P = σ_f ^ 2 * c ^ 2 :=
    hasLaw_gaussianReal_variance_eq hlaw
  have hbounds := bounds_of_isPoissonSolution_one hv (1 / 2, 1 / 2) center_mem_unitSquare
  have hlt : σ_f ^ 2 * c ^ 2 < σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) :=
    mul_lt_mul_of_pos_left ((by nlinarith [hbounds.1, hbounds.2] : c ^ 2 ≤ 1 / 64).trans_lt
      (lt_of_lt_of_le (by norm_num) le_greensVarianceKernel_center)) (sq_pos_of_ne_zero hσ)
  have h₀ := isPoissonSolution_iff.mp hu₀
  refine ⟨fun ω ↦ isForwardNoisyObservation_iff.mpr
      ⟨h₀.1, h₀.2.1, h₀.2.2.1, hf₀.add continuousOn_const, fun p hp ↦ by rw [h₀.2.2.2 p hp]⟩,
    fun ω ↦ isPoissonSolution_add_const_mul_of_one hu₀ hv (Z ω),
    hvar.symm ▸ hlt, ?_⟩
  rw [hlaw.map_eq, greensPointwiseConditionalLaw_def]
  exact ne_gaussianReal_of_var_ne hlt.ne

/-- Standing-hypothesis non-vacuity witness for Theorem 2 (`thm:greens_distribution`): constructs a
concrete probability space via `Measure.infinitePi`, a smooth Dirichlet Poisson pair `(u₀, f₀)`, and
exact $1$-mode spectral white-noise forcing satisfying `IsForwardNoisyObservation`,
`IsPoissonSolution`, `HasLaw`, and the strict variance separation at $(1/2, 1/2)$. -/
theorem thm_greens_distribution_standing_nonvacuity :
    ∃ (Ω_P : Type) (_ : MeasurableSpace Ω_P) (P : Measure Ω_P) (_ : IsProbabilityMeasure P)
      (u₀ f₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (ξ : ℕ × ℕ → Ω_P → ℝ),
      σ_f ≠ 0 ∧ (1 / 2, 1 / 2) ∈ unitSquareInterior ∧ IsPoissonSolution u₀ f₀ ∧
      (∀ ω, IsForwardNoisyObservation u₀ (dirichletSpectralNoise 1 (fun k ↦ ξ k ω))
        (fun p ↦ f₀ p + dirichletSpectralNoise 1 (fun k ↦ ξ k ω) p)) ∧
      (∀ ω, IsPoissonSolution (fun p ↦ u₀ p + dirichletSpectralSol 1 (fun k ↦ ξ k ω) p)
        (fun p ↦ f₀ p + dirichletSpectralNoise 1 (fun k ↦ ξ k ω) p)) ∧
      iIndepFun ξ P ∧
      (∀ k, HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) ∧
      HasLaw (fun ω ↦ u₀ (1 / 2, 1 / 2) + dirichletSpectralSol 1 (fun k ↦ ξ k ω) (1 / 2, 1 / 2))
        (dirichletPointwiseConditionalLaw 1 u₀ σ_f (1 / 2, 1 / 2)) P ∧
      variance (fun ω ↦ u₀ (1 / 2, 1 / 2) + dirichletSpectralSol 1 (fun k ↦ ξ k ω) (1 / 2, 1 / 2))
        P < σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) := by
  let P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal (0 : ℝ) 1
  let u₀ := eigenfunction2D 1 1
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ eigenvalue2D 1 1 * eigenfunction2D 1 1 p
  let ξ : ℕ × ℕ → (ℕ × ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hu₀ : IsPoissonSolution u₀ f₀ := isPoissonSolution_eigenfunction2D 1 1
  have hf₀ : ContinuousOn f₀ unitSquare :=
    continuousOn_const.mul (contDiff_eigenfunction2D 1 1).continuous.continuousOn
  have hindep : iIndepFun ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have h1_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩) P := fun k ↦ h1_eq ▸
    ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ gaussianReal (0 : ℝ) 1) k⟩
  have hfalse := thm_greens_distribution_false_at_center_spectral 1 hu₀ hf₀ one_ne_zero hindep
    (fun k _ ↦ hξ k)
  exact ⟨ℕ × ℕ → ℝ, inferInstance, P, inferInstance, u₀, f₀, 1, ξ, one_ne_zero,
    center_mem_unitSquareInterior, hu₀, hfalse.1, hfalse.2.1, hindep, hξ,
    thm_greens_distribution_dirichlet_spectral_hasLaw 1 u₀ 1 (1 / 2, 1 / 2) hindep (fun k _ ↦ hξ k),
    hfalse.2.2.1⟩

/-- Non-vacuity witness for `thm_greens_distribution_false_on_boundary_spectral` at the boundary
point $(0, 0) \in \partial\Omega$ with $N = 1$, $\sigma_f = 1$, and product Gaussian measure
`Measure.infinitePi`. -/
theorem thm_greens_distribution_boundary_nonvacuity :
    ∃ (Ω_P : Type) (_ : MeasurableSpace Ω_P) (P : Measure Ω_P) (_ : IsProbabilityMeasure P)
      (u₀ f₀ : ℝ × ℝ → ℝ) (σ_f : ℝ) (p : ℝ × ℝ) (ξ : ℕ × ℕ → Ω_P → ℝ),
      σ_f ≠ 0 ∧ p ∈ unitSquareBoundary ∧ IsPoissonSolution u₀ f₀ ∧
      ContinuousOn f₀ unitSquare ∧
      (∀ ω, IsForwardNoisyObservation u₀ (dirichletSpectralNoise 1 (fun k ↦ ξ k ω))
        (fun q ↦ f₀ q + dirichletSpectralNoise 1 (fun k ↦ ξ k ω) q)) ∧
      (∀ ω, IsPoissonSolution (fun q ↦ u₀ q + dirichletSpectralSol 1 (fun k ↦ ξ k ω) q)
        (fun q ↦ f₀ q + dirichletSpectralNoise 1 (fun k ↦ ξ k ω) q)) ∧
      iIndepFun ξ P ∧
      (∀ k, HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) ∧
      variance (fun ω ↦ u₀ p + dirichletSpectralSol 1 (fun k ↦ ξ k ω) p) P = 0 ∧
      variance (fun ω ↦ u₀ p + dirichletSpectralSol 1 (fun k ↦ ξ k ω) p) P ≠
        σ_f ^ 2 * greensVarianceKernel p ∧
      P.map (fun ω ↦ u₀ p + dirichletSpectralSol 1 (fun k ↦ ξ k ω) p) ≠
        greensPointwiseConditionalLaw u₀ σ_f p ∧
      greensPointwiseConditionalLaw u₀ σ_f p ≠ Measure.dirac (u₀ p) := by
  let P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal (0 : ℝ) 1
  let u₀ := eigenfunction2D 1 1
  let f₀ : ℝ × ℝ → ℝ := fun q ↦ eigenvalue2D 1 1 * eigenfunction2D 1 1 q
  let ξ : ℕ × ℕ → (ℕ × ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hu₀ : IsPoissonSolution u₀ f₀ := isPoissonSolution_eigenfunction2D 1 1
  have hf₀ : ContinuousOn f₀ unitSquare :=
    continuousOn_const.mul (contDiff_eigenfunction2D 1 1).continuous.continuousOn
  have hindep : iIndepFun ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have h1_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩) P := fun k ↦ h1_eq ▸
    ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ gaussianReal (0 : ℝ) 1) k⟩
  have hfalse := thm_greens_distribution_false_on_boundary_spectral 1 hu₀ hf₀ one_ne_zero
    zero_zero_mem_unitSquareBoundary hindep (fun k _ ↦ hξ k)
  exact ⟨ℕ × ℕ → ℝ, inferInstance, P, inferInstance, u₀, f₀, 1, ((0 : ℝ), (0 : ℝ)), ξ,
    one_ne_zero, zero_zero_mem_unitSquareBoundary, hu₀, hf₀, hfalse.1, hfalse.2.1, hindep, hξ,
    hfalse.2.2.1, hfalse.2.2.2.1, hfalse.2.2.2.2.1, hfalse.2.2.2.2.2⟩

private theorem hasLaw_id_gaussianReal_one :
    HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩) (gaussianReal (0 : ℝ) 1) := by
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [h1]; exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Non-vacuity witness for `thm_greens_distribution_false_at_center_const_noise` instantiating
`v := unitForcingPoissonSol` ($\Delta v = 1$, $v|_{\partial\Omega} = 0$) and $Z = \mathrm{id}$ on
`gaussianReal 0 1`. -/
theorem thm_greens_distribution_const_noise_nonvacuity :
    ∃ (Ω_P : Type) (_ : MeasurableSpace Ω_P) (P : Measure Ω_P) (_ : IsProbabilityMeasure P)
      (u₀ f₀ v : ℝ × ℝ → ℝ) (σ_f : ℝ) (Z : Ω_P → ℝ),
      σ_f ≠ 0 ∧ (1 / 2, 1 / 2) ∈ unitSquareInterior ∧
      IsPoissonSolution u₀ f₀ ∧ IsPoissonSolution v (fun _ ↦ 1) ∧
      (∀ ω, IsForwardNoisyObservation u₀ (fun _ ↦ Z ω) (fun p ↦ f₀ p + Z ω)) ∧
      (∀ ω, IsPoissonSolution (fun p ↦ u₀ p + Z ω * v p) (fun p ↦ f₀ p + Z ω)) ∧
      HasLaw Z (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P ∧
      variance (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * v (1 / 2, 1 / 2)) P <
        σ_f ^ 2 * greensVarianceKernel (1 / 2, 1 / 2) ∧
      P.map (fun ω ↦ u₀ (1 / 2, 1 / 2) + Z ω * v (1 / 2, 1 / 2)) ≠
        greensPointwiseConditionalLaw u₀ σ_f (1 / 2, 1 / 2) := by
  let u₀ := eigenfunction2D 1 1
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ eigenvalue2D 1 1 * eigenfunction2D 1 1 p
  have hu₀ : IsPoissonSolution u₀ f₀ := isPoissonSolution_eigenfunction2D 1 1
  have hf₀ : ContinuousOn f₀ unitSquare :=
    continuousOn_const.mul (contDiff_eigenfunction2D 1 1).continuous.continuousOn
  have hf := thm_greens_distribution_false_at_center_const_noise hu₀ hf₀
    isPoissonSolution_unitForcingPoissonSol one_ne_zero hasLaw_id_gaussianReal_one
  exact ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, u₀, f₀, unitForcingPoissonSol, 1, id,
    one_ne_zero, center_mem_unitSquareInterior, hu₀, isPoissonSolution_unitForcingPoissonSol,
    hf.1, hf.2.1, hasLaw_id_gaussianReal_one, hf.2.2.1, hf.2.2.2⟩

/-! ### 3. Theorem 3: Genuine PDE DST variance bounds -/

/-- Exact DST coefficient of `dirichletSpectralSol N ξ` on mode $(n, m)$ with $1 \le n, m \le N$:
$\overline{u_z^{(N)}}^{(n,m)} = \frac{1}{2 \lambda_{n,m}} \xi_{n,m}$. -/
theorem dst2D_dirichletSpectralSol {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (ξ : ℕ × ℕ → ℝ) :
    dst2D (dirichletSpectralSol N ξ) n m = (1 / (2 * eigenvalue2D n m)) * ξ (n, m) := by
  have hfun : dirichletSpectralSol N ξ = fun p ↦ ∑ n' ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
      (fun k : ℕ × ℕ ↦ (2 / eigenvalue2D k.1 k.2) * ξ k) (n', m') * eigenfunction2D n' m' p :=
    funext (dirichletSpectralSol_def N ξ)
  rw [hfun, dst2D_doubleSum_eigenfunction2D (Finset.Icc 1 N) (Finset.Icc 1 N)
      (fun k ↦ (2 / eigenvalue2D k.1 k.2) * ξ k),
    Finset.sum_eq_single n, Finset.sum_eq_single m, dst2D_eigenfunction2D_self hn1 hm1]
  · dsimp only; ring
  · intro m' _ hm'
    rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hm' (congrArg Prod.snd h)), mul_zero]
  · intro hm_nmem; exact False.elim (hm_nmem (Finset.mem_Icc.mpr ⟨hm1, hmN⟩))
  · intro n' _ hn'; refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hn' (congrArg Prod.fst h)), mul_zero]
  · intro hn_nmem; exact False.elim (hn_nmem (Finset.mem_Icc.mpr ⟨hn1, hnN⟩))

private theorem inv_four_mul_eigenvalue2D_sq_le_dstVarianceCoeff {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    1 / (4 * (eigenvalue2D n m) ^ 2) ≤ dstVarianceCoeff n m := by
  have hsq_pos : 0 < (eigenvalue2D n m) ^ 2 := sq_pos_of_ne_zero (eigenvalue2D_ne_zero h)
  have hlog : 0 ≤ Real.log 2 * ((max n m : ℕ) : ℝ) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have hle1 : 1 / (4 * (eigenvalue2D n m) ^ 2) ≤ 1 / (eigenvalue2D n m) ^ 2 :=
    one_div_le_one_div_of_le hsq_pos (by nlinarith)
  have hle2 : 1 / (eigenvalue2D n m) ^ 2 = (1 / |eigenvalue2D n m|) ^ 2 := by
    rw [div_pow, one_pow, sq_abs]
  have hle4 : (1 / |eigenvalue2D n m|) ^ 2 ≤ dstVarianceCoeff n m := by
    rw [dstVarianceCoeff_def]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hlog) 2
  linarith

/-- Genuine PDE Theorem 3 (`thm:dst_u_var`, spectral white-noise forcing): for any classical $C^2$
Dirichlet solution $u^{(N)} = u_0 + u_z^{(N)}$ to $\Delta u = f_0 + z_f^{(N)}$ and $1 \le n, m \le
N$,
the $(n, m)$-th DST coefficient has exact conditional law
$\mathcal{N}(\overline{u}_0^{(n,m)}, \sigma_f^2 / (4 \lambda_{n,m}^2))$. -/
theorem thm_dst_u_var_pde_spectral_hasLaw
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (σ_f : ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hξ : HasLaw (ξ (n, m)) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ dst2D (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) n m)
      (gaussianReal (dst2D u₀ n m)
        ⟨σ_f ^ 2 / (4 * (eigenvalue2D n m) ^ 2), by positivity⟩) P := by
  have heq : (fun ω ↦ dst2D (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) n m) =
      fun ω ↦ dst2D u₀ n m + (1 / (2 * eigenvalue2D n m)) * ξ (n, m) ω := by
    ext ω
    rw [dst2D_add (isPoissonSolution_iff.mp hu₀).1
      (contDiff_dirichletSpectralSol N _).continuous.continuousOn,
      dst2D_dirichletSpectralSol hn1 hnN hm1 hmN]
  exact heq ▸ hasLaw_const_add_mul_gaussianReal (sq_nonneg σ_f) (by positivity) (by ring) hξ

/-- Genuine PDE Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`, spectral white-noise forcing):
$\mathrm{Var}[\overline{\mathbf{u}}^{(n,m)} \mid f_0] = \frac{\sigma_f^2}{4\lambda_{n,m}^2} \le
\overline{\mathbf{K}}^{(n,m)} \sigma_f^2$. -/
theorem thm_dst_u_var_pde_spectral
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (σ_f : ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hξ : HasLaw (ξ (n, m)) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    variance (fun ω ↦ dst2D (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) n m) P ≤
      dstVarianceCoeff n m * σ_f ^ 2 := by
  rw [hasLaw_gaussianReal_variance_eq
    (thm_dst_u_var_pde_spectral_hasLaw hu₀ hn1 hnN hm1 hmN σ_f hξ),
    show σ_f ^ 2 / (4 * (eigenvalue2D n m) ^ 2) = (1 / (4 * (eigenvalue2D n m) ^ 2)) * σ_f ^ 2 by
      ring]
  exact mul_le_mul_of_nonneg_right
    (inv_four_mul_eigenvalue2D_sq_le_dstVarianceCoeff (Or.inl hn1)) (sq_nonneg σ_f)

private theorem dst2D_dirichletSpectralSol_of_not_mem {N n m : ℕ}
    (h : ¬(1 ≤ n ∧ n ≤ N ∧ 1 ≤ m ∧ m ≤ N)) (ξ : ℕ × ℕ → ℝ) :
    dst2D (dirichletSpectralSol N ξ) n m = 0 := by
  have hfun : dirichletSpectralSol N ξ = fun p ↦ ∑ n' ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
      (fun k : ℕ × ℕ ↦ (2 / eigenvalue2D k.1 k.2) * ξ k) (n', m') * eigenfunction2D n' m' p :=
    funext (dirichletSpectralSol_def N ξ)
  rw [hfun, dst2D_doubleSum_eigenfunction2D (Finset.Icc 1 N) (Finset.Icc 1 N)
    (fun k ↦ (2 / eigenvalue2D k.1 k.2) * ξ k)]
  refine Finset.sum_eq_zero fun n' hn' ↦ Finset.sum_eq_zero fun m' hm' ↦ ?_
  have hne : (n', m') ≠ (n, m) := by
    rintro ⟨rfl, rfl⟩
    exact h ⟨(Finset.mem_Icc.mp hn').1, (Finset.mem_Icc.mp hn').2,
      (Finset.mem_Icc.mp hm').1, (Finset.mem_Icc.mp hm').2⟩
  rw [dst2D_eigenfunction2D_of_ne hne, mul_zero]

/-- All-mode extension of `thm_dst_u_var_pde_spectral`: for every $(n, m) \in \mathbb{N}^2$,
either $1 \le n, m \le N$ and the mode variance is bounded by
`dstVarianceCoeff n m * σ_f ^ 2`, or the $(n, m)$-th DST coefficient of `dirichletSpectralSol N`
vanishes so the stochastic coefficient is deterministically `dst2D u₀ n m` with variance $0$. -/
theorem thm_dst_u_var_pde_spectral_all_modes
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀) {N n m : ℕ}
    (σ_f : ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hξ : HasLaw (ξ (n, m)) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    variance (fun ω ↦ dst2D (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) n m) P ≤
      dstVarianceCoeff n m * σ_f ^ 2 := by
  by_cases hmode : 1 ≤ n ∧ n ≤ N ∧ 1 ≤ m ∧ m ≤ N
  · exact thm_dst_u_var_pde_spectral hu₀ hmode.1 hmode.2.1 hmode.2.2.1 hmode.2.2.2 σ_f hξ
  · have : IsProbabilityMeasure (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
    have heq : (fun ω ↦ dst2D (fun p ↦ u₀ p + dirichletSpectralSol N (fun k ↦ ξ k ω) p) n m) =
        fun _ ↦ dst2D u₀ n m := funext fun ω ↦ by
      rw [dst2D_add (isPoissonSolution_iff.mp hu₀).1
        (contDiff_dirichletSpectralSol N _).continuous.continuousOn,
        dst2D_dirichletSpectralSol_of_not_mem hmode, add_zero]
    have hlaw : HasLaw (fun _ : Ω_P ↦ dst2D u₀ n m)
        (gaussianReal (dst2D u₀ n m) ⟨0, le_rfl⟩) P := by
      change HasLaw (fun _ : Ω_P ↦ dst2D u₀ n m) (gaussianReal (dst2D u₀ n m) 0) P
      rw [gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [heq, hasLaw_gaussianReal_variance_eq hlaw]
    exact mul_nonneg (dstVarianceCoeff_nonneg n m) (sq_nonneg σ_f)

private theorem abs_dst2D_one_le_one (n m : ℕ) : |dst2D (fun _ ↦ 1) n m| ≤ 1 := by
  rw [dst2D_def]
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..1, (1 : ℝ) * eigenfunction2D n m (x, y)
  have hcont_xy : Continuous (fun p : ℝ × ℝ ↦ (1 : ℝ) * eigenfunction2D n m p) :=
    continuous_const.mul (contDiff_eigenfunction2D n m).continuous
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_xy 0 1
  have hinner : ∀ x : ℝ, |F x| ≤ 1 := fun x ↦ by
    have hcy : Continuous (fun y : ℝ ↦ (1 : ℝ) * eigenfunction2D n m (x, y)) :=
      hcont_xy.comp (continuous_const.prodMk (continuous_id : Continuous fun y : ℝ ↦ y))
    calc |F x| ≤ ∫ y in (0 : ℝ)..1, |(1 : ℝ) * eigenfunction2D n m (x, y)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
            (hcy.abs.intervalIntegrable 0 1) intervalIntegrable_const fun y _ ↦ by
              simpa [one_mul] using abs_eigenfunction2D_le_one n m (x, y)
      _ = 1 := by simp
  calc |∫ x in (0 : ℝ)..1, F x| ≤ ∫ x in (0 : ℝ)..1, |F x| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hF_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun x _ ↦ hinner x
    _ = 1 := by simp

/-- Genuine PDE Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`, spatially constant Gaussian noise):
for any classical $C^2$ Dirichlet solution pair $(u_0, f_0)$ and any $v$ solving
$\Delta v = 1, v|_{\partial\Omega} = 0$, the stochastic solution $u(\omega, p) = u_0(p) + Z(\omega)
v(p)$
with $Z \sim \mathcal{N}(0, \sigma_f^2)$ satisfies
$\mathrm{Var}[\overline{\mathbf{u}}^{(n,m)} \mid f_0] = (\overline{v}^{(n,m)})^2 \sigma_f^2 \le
\overline{\mathbf{K}}^{(n,m)} \sigma_f^2$. -/
theorem thm_dst_u_var_pde_const_noise
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ v : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    (hv : IsPoissonSolution v (fun _ ↦ 1))
    {n m : ℕ} (h : 0 < n ∨ 0 < m) (σ_f : ℝ) {Z : Ω_P → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    variance (fun ω ↦ dst2D (fun p ↦ u₀ p + Z ω * v p) n m) P ≤
      dstVarianceCoeff n m * σ_f ^ 2 := by
  have heq : (fun ω ↦ dst2D (fun p ↦ u₀ p + Z ω * v p) n m) =
      fun ω ↦ dst2D u₀ n m + dst2D v n m * Z ω := funext fun ω ↦ by
    have hmul : ContinuousOn (fun q ↦ Z ω * v q) unitSquare :=
      continuousOn_const.mul (isPoissonSolution_iff.mp hv).1
    rw [dst2D_add (isPoissonSolution_iff.mp hu₀).1 hmul, dst2D_const_mul (Z ω) v n m,
      mul_comm (Z ω)]
  have h2 := hasLaw_const_add_mul_gaussianReal (sq_nonneg σ_f)
    (mul_nonneg (sq_nonneg _) (sq_nonneg σ_f)) rfl hZ (m := dst2D u₀ n m) (c := dst2D v n m)
  have hvar : variance (fun ω ↦ dst2D u₀ n m + dst2D v n m * Z ω) P =
      (dst2D v n m) ^ 2 * σ_f ^ 2 := hasLaw_gaussianReal_variance_eq h2
  have hv_abs : |dst2D v n m| ≤ dstVarianceFactor n m := by
    rw [dst2D_eq_of_isPoissonSolution_one hv h, abs_div]
    have hdiv := div_le_div_of_nonneg_right (abs_dst2D_one_le_one n m)
      (abs_nonneg (eigenvalue2D n m))
    have hlog : 0 ≤ Real.log 2 * ((max n m : ℕ) : ℝ) :=
      mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
    rw [dstVarianceFactor_def, ← abs_eigenvalue2D n m]; linarith
  have hv_sq : (dst2D v n m) ^ 2 ≤ dstVarianceCoeff n m := by
    rw [dstVarianceCoeff_eq_sq_dstVarianceFactor, ← sq_abs (dst2D v n m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
  rw [heq, hvar]
  exact mul_le_mul_of_nonneg_right hv_sq (sq_nonneg σ_f)

/-- Non-vacuity witness for `thm_dst_u_var_pde_const_noise` instantiating
`v := unitForcingPoissonSol` ($\Delta v = 1$, $v|_{\partial\Omega} = 0$) and $Z = \mathrm{id}$ on
`gaussianReal 0 1`. -/
theorem thm_dst_u_var_const_noise_nonvacuity :
    ∃ (Ω_P : Type) (_ : MeasurableSpace Ω_P) (P : Measure Ω_P) (_ : IsProbabilityMeasure P)
      (u₀ f₀ v : ℝ × ℝ → ℝ) (σ_f : ℝ) (Z : Ω_P → ℝ),
      σ_f ≠ 0 ∧ IsPoissonSolution u₀ f₀ ∧ IsPoissonSolution v (fun _ ↦ 1) ∧
      (∀ ω, IsForwardNoisyObservation u₀ (fun _ ↦ Z ω) (fun p ↦ f₀ p + Z ω)) ∧
      (∀ ω, IsPoissonSolution (fun p ↦ u₀ p + Z ω * v p) (fun p ↦ f₀ p + Z ω)) ∧
      HasLaw Z (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P ∧
      ∀ n m : ℕ, 0 < n ∨ 0 < m →
        variance (fun ω ↦ dst2D (fun p ↦ u₀ p + Z ω * v p) n m) P ≤
          dstVarianceCoeff n m * σ_f ^ 2 := by
  let u₀ := eigenfunction2D 1 1
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ eigenvalue2D 1 1 * eigenfunction2D 1 1 p
  have hu₀ : IsPoissonSolution u₀ f₀ := isPoissonSolution_eigenfunction2D 1 1
  have h₀ := isPoissonSolution_iff.mp hu₀
  have hf₀ : ContinuousOn f₀ unitSquare :=
    continuousOn_const.mul (contDiff_eigenfunction2D 1 1).continuous.continuousOn
  exact ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, u₀, f₀, unitForcingPoissonSol, 1, id,
    one_ne_zero, hu₀, isPoissonSolution_unitForcingPoissonSol,
    fun _ ↦ isForwardNoisyObservation_iff.mpr
      ⟨h₀.1, h₀.2.1, h₀.2.2.1, hf₀.add continuousOn_const, fun p hp ↦ by rw [h₀.2.2.2 p hp]⟩,
    fun ω ↦ isPoissonSolution_add_const_mul_of_one hu₀ isPoissonSolution_unitForcingPoissonSol
      (id ω), hasLaw_id_gaussianReal_one,
    fun _ _ h ↦ thm_dst_u_var_pde_const_noise hu₀ isPoissonSolution_unitForcingPoissonSol h 1
      hasLaw_id_gaussianReal_one⟩

end Papers.arxiv_2402_08563

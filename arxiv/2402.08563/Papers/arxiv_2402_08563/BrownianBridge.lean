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
public import Papers.arxiv_2402_08563.GreensDistribution

/-!
# Double Sinusoidal Brownian Bridge Expansion on $[0, 1]^2$

This module formalizes Section 2.3.2 (`sec:condition_dist_inverse`, `eq:w_mn`,
`colt2024-sample.tex:188–204`) of `arXiv:2402.08563v2` under standard Lean axioms:

* `Papers.arxiv_2402_08563.brownianBridgeSeries`: the truncated double sinusoidal expansion
  $z_u(x, y) = \sum_{n=0}^{N} \sum_{m=0}^{N} w_{n,m} \sin(n\pi x)\sin(m\pi y)$ (`eq:w_mn`).
* `Papers.arxiv_2402_08563.contDiff_brownianBridgeSeries`,
  `brownianBridgeSeries_isDirichletZero`, `laplacian2D_brownianBridgeSeries`,
  `dst2D_brownianBridgeSeries`, `isInverseNoisyObservation_brownianBridgeSeries`: $C^\infty$
  smoothness, homogeneous Dirichlet boundary vanishing, Laplacian action, exact DST projection
  $\overline{z_u}^{(n,m)} = \frac{1}{4} w_{n,m}$, and inverse noisy observation membership.
* `Papers.arxiv_2402_08563.brownianBridgePointwiseVar`,
  `brownianBridgePointwiseLaw`, `brownianBridgePointwiseLaw_eq_dirac_zero_on_boundary`:
  pointwise variance $\sum_{n,m=0}^N \sigma_{n,m}^2 \sin(n\pi x)^2 \sin(m\pi y)^2$, Gaussian law,
  and boundary Dirac collapse on $\partial\Omega$.
* `Papers.arxiv_2402_08563.brownianBridgeTerm_hasLaw`, `brownianBridgeSeries_hasLaw`: full
  double-sum Gaussian law derived from mutually independent Gaussian Fourier coefficients
  $w_{n,m} \sim \mathcal{N}(0, \sigma_{n,m}^2)$.
-/

public section

namespace Papers.arxiv_2402_08563

open MeasureTheory ProbabilityTheory
open scoped Real NNReal

/-! ### Section 2.3.2 (`eq:w_mn`): Brownian bridge double sinusoidal expansion -/

/-- Double sinusoidal series expansion of the Brownian bridge noise $z_u$ on $\Omega = [0, 1]^2$:
$z_u(x, y) = \sum_{n=0}^{N} \sum_{m=0}^{N} w_{n,m} \sin(n\pi x)\sin(m\pi y)$. -/
noncomputable def brownianBridgeSeries (N : ℕ) (w : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), w (n, m) * eigenfunction2D n m p

theorem brownianBridgeSeries_def (N : ℕ) (w : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    brownianBridgeSeries N w p = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
      w (n, m) * eigenfunction2D n m p := by rfl

theorem contDiff_brownianBridgeSeries (N : ℕ) (w : ℕ × ℕ → ℝ) :
    ContDiff ℝ ⊤ (brownianBridgeSeries N w) := by
  rw [show brownianBridgeSeries N w = _ from funext (brownianBridgeSeries_def N w)]
  exact ContDiff.sum fun n _ ↦ ContDiff.sum fun m _ ↦
    contDiff_const.mul (contDiff_eigenfunction2D n m)

theorem brownianBridgeSeries_isDirichletZero (N : ℕ) (w : ℕ × ℕ → ℝ) :
    IsDirichletZero (brownianBridgeSeries N w) := isDirichletZero_iff.mpr fun p hp ↦ by
  rw [brownianBridgeSeries_def]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [isDirichletZero_iff.mp (eigenfunction2D_isDirichletZero n m) p hp, mul_zero]

theorem laplacian2D_brownianBridgeSeries (N : ℕ) (w : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (brownianBridgeSeries N w) p =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        w (n, m) * eigenvalue2D n m * eigenfunction2D n m p := by
  rw [show brownianBridgeSeries N w = _ from funext (brownianBridgeSeries_def N w),
    laplacian2D_finset_sum _ _ (fun n _ ↦ ContDiff.sum fun m _ ↦
      contDiff_const.mul ((contDiff_eigenfunction2D n m).of_le le_top)) p]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [laplacian2D_finset_sum _ _ (fun m _ ↦
    contDiff_const.mul ((contDiff_eigenfunction2D n m).of_le le_top)) p]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [laplacian2D_const_mul, laplacian2D_eigenfunction2D]
  ring

theorem dst2D_brownianBridgeSeries {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (w : ℕ × ℕ → ℝ) :
    dst2D (brownianBridgeSeries N w) n m = (1 / 4 : ℝ) * w (n, m) := by
  rw [show brownianBridgeSeries N w = _ from funext (brownianBridgeSeries_def N w),
    dst2D_doubleSum_eigenfunction2D, Finset.sum_eq_single n, Finset.sum_eq_single m,
    dst2D_eigenfunction2D_self hn1 hm1]
  · ring
  · intro m' _ hm'; rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hm' (congrArg Prod.snd h)), mul_zero]
  · intro hm_nm; exact False.elim (hm_nm (Finset.mem_range.mpr (by omega)))
  · intro n' _ hn'; refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hn' (congrArg Prod.fst h)), mul_zero]
  · intro hn_nm; exact False.elim (hn_nm (Finset.mem_range.mpr (by omega)))

theorem isInverseNoisyObservation_brownianBridgeSeries {u₀ f₀ : ℝ × ℝ → ℝ}
    (hu₀ : IsPoissonSolution u₀ f₀) (N : ℕ) (w : ℕ × ℕ → ℝ) :
    IsInverseNoisyObservation u₀ f₀ (brownianBridgeSeries N w)
      (fun p ↦ u₀ p + brownianBridgeSeries N w p) :=
  isInverseNoisyObservation_iff.mpr ⟨hu₀, brownianBridgeSeries_isDirichletZero N w, fun _ _ ↦ rfl⟩

/-- Pointwise variance of the Brownian bridge noise $z_u(x, y)$ at $p = (x, y)$:
$\mathrm{Var}[z_u(x, y)] =
  \sum_{n=0}^{N} \sum_{m=0}^{N} \sigma_{n,m}^2 \sin(n\pi x)^2 \sin(m\pi y)^2$. -/
noncomputable def brownianBridgePointwiseVar (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
    (σ n m) ^ 2 * (Real.sin ((n : ℝ) * Real.pi * p.1)) ^ 2 *
      (Real.sin ((m : ℝ) * Real.pi * p.2)) ^ 2

theorem brownianBridgePointwiseVar_def (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    brownianBridgePointwiseVar N σ p =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (σ n m) ^ 2 * (Real.sin ((n : ℝ) * Real.pi * p.1)) ^ 2 *
          (Real.sin ((m : ℝ) * Real.pi * p.2)) ^ 2 := by rfl

theorem brownianBridgePointwiseVar_eq_sum_eigenfunction2D_sq (N : ℕ) (σ : ℕ → ℕ → ℝ)
    (p : ℝ × ℝ) :
    brownianBridgePointwiseVar N σ p =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (σ n m) ^ 2 * (eigenfunction2D n m p) ^ 2 := by
  rw [brownianBridgePointwiseVar_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eigenfunction2D_def]; ring

theorem brownianBridgePointwiseVar_nonneg (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    0 ≤ brownianBridgePointwiseVar N σ p := by
  rw [brownianBridgePointwiseVar_eq_sum_eigenfunction2D_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

theorem brownianBridgePointwiseVar_eq_zero_on_boundary (N : ℕ) (σ : ℕ → ℕ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquareBoundary) : brownianBridgePointwiseVar N σ p = 0 := by
  rw [brownianBridgePointwiseVar_eq_sum_eigenfunction2D_sq]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [isDirichletZero_iff.mp (eigenfunction2D_isDirichletZero n m) p hp]; ring

/-- Pointwise Gaussian distribution of the Brownian bridge noise $z_u(x, y)$ at $p = (x, y)$. -/
noncomputable def brownianBridgePointwiseLaw (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) : Measure ℝ :=
  gaussianReal 0 ⟨brownianBridgePointwiseVar N σ p, brownianBridgePointwiseVar_nonneg N σ p⟩

theorem brownianBridgePointwiseLaw_def (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    brownianBridgePointwiseLaw N σ p = gaussianReal 0
      ⟨brownianBridgePointwiseVar N σ p, brownianBridgePointwiseVar_nonneg N σ p⟩ := by rfl

theorem brownianBridgePointwiseLaw_eq_dirac_zero_on_boundary (N : ℕ) (σ : ℕ → ℕ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquareBoundary) : brownianBridgePointwiseLaw N σ p = Measure.dirac 0 := by
  let v : ℝ≥0 := ⟨brownianBridgePointwiseVar N σ p, brownianBridgePointwiseVar_nonneg N σ p⟩
  change gaussianReal 0 v = Measure.dirac 0
  rw [show v = 0 from Subtype.ext (brownianBridgePointwiseVar_eq_zero_on_boundary N σ hp),
    gaussianReal_zero_var]

@[simp]
theorem brownianBridgePointwiseLaw_mean (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    (∫ z, z ∂(brownianBridgePointwiseLaw N σ p)) = 0 := integral_id_gaussianReal

@[simp]
theorem brownianBridgePointwiseLaw_variance (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    variance id (brownianBridgePointwiseLaw N σ p) = brownianBridgePointwiseVar N σ p :=
  variance_id_gaussianReal

theorem brownianBridgeTerm_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (n m : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) {w_nm : Ω_P → ℝ}
    (hw : HasLaw w_nm (gaussianReal 0 ⟨(σ n m) ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ w_nm ω * eigenfunction2D n m p)
      (gaussianReal 0
        ⟨(σ n m) ^ 2 * (Real.sin ((n : ℝ) * Real.pi * p.1)) ^ 2 *
          (Real.sin ((m : ℝ) * Real.pi * p.2)) ^ 2, by positivity⟩) P := by
  simpa [mul_comm _ (eigenfunction2D n m p), zero_add] using hasLaw_const_add_mul_gaussianReal
    (sq_nonneg _) (by positivity) (by rw [eigenfunction2D_def]; ring) hw (m := 0)
    (c := eigenfunction2D n m p)

/-- Full double-sum Gaussian law (`eq:w_mn`, `colt2024-sample.tex:191–197`): for mutually
independent Gaussian coefficients $w_{n,m} \sim \mathcal{N}(0, \sigma_{n,m}^2)$, the truncated
double sum $z_u(x, y) = \sum_{n=0}^N \sum_{m=0}^N w_{n,m} \sin(n\pi x)\sin(m\pi y)$ has law
`brownianBridgePointwiseLaw N σ p`. -/
theorem brownianBridgeSeries_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    (N : ℕ) (σ : ℕ → ℕ → ℝ) (p : ℝ × ℝ) {w : ℕ × ℕ → Ω_P → ℝ}
    (hindep : iIndepFun w P)
    (hw : ∀ k, HasLaw (w k) (gaussianReal 0 ⟨(σ k.1 k.2) ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ brownianBridgeSeries N (fun k ↦ w k ω) p)
      (brownianBridgePointwiseLaw N σ p) P := by
  let a : ℕ × ℕ → ℝ := fun k ↦ eigenfunction2D k.1 k.2 p
  have hlaw := hasLaw_const_add_doubleSum_mul_gaussianReal
    (Finset.range (N + 1)) (Finset.range (N + 1)) 0 a
    (fun k ↦ ⟨(σ k.1 k.2) ^ 2, sq_nonneg _⟩) hindep fun k _ ↦ hw k
  have hseries_eq : (fun ω ↦ brownianBridgeSeries N (fun k ↦ w k ω) p) =
      fun ω ↦ 0 + ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        a (n, m) * w (n, m) ω := by
    ext ω; rw [zero_add, brownianBridgeSeries_def]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [a]; ring
  have hvar_eq : (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        NNReal.mk (a (n, m) ^ 2) (sq_nonneg _) * ⟨(σ n m) ^ 2, sq_nonneg _⟩) =
      ⟨brownianBridgePointwiseVar N σ p, brownianBridgePointwiseVar_nonneg N σ p⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, brownianBridgePointwiseVar_eq_sum_eigenfunction2D_sq]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    change a (n, m) ^ 2 * (σ n m) ^ 2 = _
    dsimp only [a]; ring
  convert (hseries_eq ▸ hlaw) using 2
  rw [brownianBridgePointwiseLaw_def, hvar_eq]

end Papers.arxiv_2402_08563

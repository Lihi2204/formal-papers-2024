module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.OUStatisticsAndStationarity

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2409_12102.BirkhoffAndMartingaleSLLN
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Ornstein–Uhlenbeck Lead Process and Strong Law of Large Numbers (Theorem 3.7)

This module formalizes Chapter 3, Section 3.2, Theorem 3.7 (`\label{thm: Lead Process Law of Large
Numbers Identity}`) of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process*
(`arXiv:2409.12102v1`):

1. **Itô cross-integral and OU lead process**: defines the Itô stochastic integral
   `multiItoProcessIntegral` of an integrand against a multi-Brownian Itô process, the matrix
   cross-integral `ouCrossIntegral` representing $\int_0^t \mathbf{x}(s)\,d\mathbf{x}^\top(s)$,
   the skew-symmetric matrix-valued lead process `ouLeadProcess` representing
   $\mathbf{A}(t) = \frac{1}{2}\int_0^t (\mathbf{x}(s)\,d\mathbf{x}^\top(s) -
   d\mathbf{x}(s)\,\mathbf{x}^\top(s))$ (eqs. (3.17)–(3.18)), and the stochastic martingale term
   `ouMartingaleTerm` representing $\mathbf{R}(t) = \int_0^t \mathbf{x}(s)\,d\mathbf{w}^\top(s)$.
2. **Itô isometry and martingale SLLN**: establishes `BrownianIntegrable` regularity of each
   coordinate of the stationary OU process (`brownianIntegrable_ouExplicitProcess_coord`), proves
   the exact Itô-isometry variance formulas $\mathbb{E}[R_{n,m}(t)^2] = t S_{n,n}$
   (`integral_sq_ouMartingaleTerm`) and $\mathbb{E}[(R_{n,m}(t) - R_{n,m}(s))^2] = (t - s) S_{n,n}$
   (`integral_sq_ouMartingaleTerm_sub`), and applies `ae_tendsto_inv_mul_continuous_martingale_zero`
   to prove $\mathbf{R}(t)/t \to 0$ almost surely (`ae_tendsto_inv_mul_ouMartingaleTerm_zero`).
3. **Theorem 3.7 (`ouLeadProcess_slln`, `ouLeadProcess_slln_apply`,
   `ouLeadProcess_slln_of_isSDESolution`)**: combines the Birkhoff ergodic limit for the drift
   term (`ouExplicitProcess_birkhoff_outer`) with the martingale SLLN to prove
   $\lim_{t \to \infty} t^{-1} \mathbf{A}(t) = \frac{1}{2}(\mathbf{B}\mathbf{S} -
   \mathbf{S}\mathbf{B}^\top) = \mathbf{Q}$ almost surely for `ouExplicitProcess` and for every
   strong $L^2$ solution of the stationary OU SDE.

## Main declarations

- **Lead process definitions**: `multiItoProcessIntegral`, `multiItoProcessIntegral_def`,
  `multiItoProcessIntegral_apply`, `ouCrossIntegral`, `ouCrossIntegral_def`,
  `ouCrossIntegral_apply`, `ouLeadProcess`, `ouLeadProcess_def`, `ouLeadProcess_apply`,
  `transpose_ouLeadProcess`, `ouLeadProcess_diag`, `ouMartingaleTerm`, `ouMartingaleTerm_def`,
  `ouMartingaleTerm_apply`.
- **Martingale variance and SLLN**: `brownianIntegrable_ouExplicitProcess_coord`,
  `integral_sq_ouMartingaleTerm`, `integral_sq_ouMartingaleTerm_sub`,
  `ae_tendsto_inv_mul_ouMartingaleTerm_zero`.
- **Theorem 3.7**: `ouCrossIntegral_ae_decomp`, `ae_tendsto_inv_mul_ouCrossIntegral`,
  `ouLeadProcess_slln`, `ouLeadProcess_slln_apply`, `ouLeadProcess_slln_of_isSDESolution`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.2, eqs. (3.17)–(3.25), and Theorem 3.7
`\label{thm: Lead Process Law of Large Numbers Identity}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. Itô Cross-Integral, OU Lead Process, and Martingale Term -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}

/-- Itô stochastic integral $\int_0^t H(s)\,dY(s) = \int_0^t H(s) a(s)\,ds +
\sum_{r} \int_0^t H(s) b_r(s)\,dW_r(s)$ of a scalar integrand `H` against a multi-Brownian Itô
process with drift `a` and diffusion coefficients `b`. -/
def multiItoProcessIntegral (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (H : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin M → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Set.Ioc 0 t, H s ω * a s ω ∂nnvolume) +
    ∑ r : Fin M, (hW r).itoIntegral (fun s ω' ↦ H s ω' * b r s ω') t ω

/-- Definitional unfolding of `multiItoProcessIntegral`. -/
theorem multiItoProcessIntegral_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (H : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin M → ℝ≥0 → Ω → ℝ) :
    multiItoProcessIntegral ℱ W P hW H a b = fun t ω ↦
      (∫ s in Set.Ioc 0 t, H s ω * a s ω ∂nnvolume) +
        ∑ r : Fin M, (hW r).itoIntegral (fun s ω' ↦ H s ω' * b r s ω') t ω := by rfl

/-- Evaluation of `multiItoProcessIntegral` at `(t, ω)`. -/
@[simp, grind =]
theorem multiItoProcessIntegral_apply (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (H : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin M → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multiItoProcessIntegral ℱ W P hW H a b t ω =
      (∫ s in Set.Ioc 0 t, H s ω * a s ω ∂nnvolume) +
        ∑ r : Fin M, (hW r).itoIntegral (fun s ω' ↦ H s ω' * b r s ω') t ω := by rfl

/-- Matrix-valued Itô cross-integral $\int_0^t \mathbf{x}(s)\,d\mathbf{x}^\top(s)$ for an
Ornstein–Uhlenbeck SDE process `X` with drift `ouDrift B` and volatility `ouVol Σ`. -/
def ouCrossIntegral (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    multiItoProcessIntegral ℱ W P hW (fun s ω' ↦ X s ω' i)
      (fun s ω' ↦ ouDrift B s (X s ω') j) (fun r s ω' ↦ ouVol S s (X s ω') j r) t ω

/-- Definitional unfolding of `ouCrossIntegral`. -/
theorem ouCrossIntegral_def (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) :
    ouCrossIntegral B S ℱ W P hW X = fun t ω ↦ Matrix.of fun i j ↦
      multiItoProcessIntegral ℱ W P hW (fun s ω' ↦ X s ω' i)
        (fun s ω' ↦ ouDrift B s (X s ω') j) (fun r s ω' ↦ ouVol S s (X s ω') j r) t ω := by rfl

/-- Entrywise evaluation of `ouCrossIntegral`. -/
@[simp, grind =]
theorem ouCrossIntegral_apply (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i j : Fin N) :
    ouCrossIntegral B S ℱ W P hW X t ω i j =
      multiItoProcessIntegral ℱ W P hW (fun s ω' ↦ X s ω' i)
        (fun s ω' ↦ ouDrift B s (X s ω') j) (fun r s ω' ↦ ouVol S s (X s ω') j r) t ω := by rfl

/-- Matrix-valued Ornstein–Uhlenbeck lead process
$\mathbf{A}(t) = \frac{1}{2}\int_0^t (\mathbf{x}(s)\,d\mathbf{x}^\top(s) -
d\mathbf{x}(s)\,\mathbf{x}^\top(s))$ (eqs. (3.17)–(3.18) of `arXiv:2409.12102v1`). -/
def ouLeadProcess (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) •
    (ouCrossIntegral B S ℱ W P hW X t ω - (ouCrossIntegral B S ℱ W P hW X t ω)ᵀ)

/-- Definitional unfolding of `ouLeadProcess`. -/
theorem ouLeadProcess_def (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) :
    ouLeadProcess B S ℱ W P hW X = fun t ω ↦
      (1 / 2 : ℝ) •
        (ouCrossIntegral B S ℱ W P hW X t ω - (ouCrossIntegral B S ℱ W P hW X t ω)ᵀ) := by rfl

/-- Entrywise evaluation of `ouLeadProcess`:
$A_{i,j}(t) = \frac{1}{2}\int_0^t (x_i(s)\,dx_j(s) - x_j(s)\,dx_i(s))$. -/
@[simp, grind =]
theorem ouLeadProcess_apply (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i j : Fin N) :
    ouLeadProcess B S ℱ W P hW X t ω i j =
      (1 / 2 : ℝ) * (ouCrossIntegral B S ℱ W P hW X t ω i j -
        ouCrossIntegral B S ℱ W P hW X t ω j i) := by
  simp [ouLeadProcess_def]

/-- The Ornstein–Uhlenbeck lead process is skew-symmetric at every `(t, ω)`. -/
@[simp]
theorem transpose_ouLeadProcess (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    (ouLeadProcess B S ℱ W P hW X t ω)ᵀ = -ouLeadProcess B S ℱ W P hW X t ω := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, ouLeadProcess_apply]
  ring

/-- The diagonal entries of `ouLeadProcess` vanish identically. -/
theorem ouLeadProcess_diag (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    ouLeadProcess B S ℱ W P hW X t ω i i = 0 := by
  simp [ouLeadProcess_apply]

/-- Matrix-valued stochastic martingale process $\mathbf{R}(t) = \int_0^t \mathbf{x}(s)\,
d\mathbf{w}^\top(s)$ for `ouExplicitProcess` (Chapter 3, §3.2). -/
def ouMartingaleTerm (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun n m ↦
    (hW m).itoIntegral (fun s ω' ↦ ouExplicitProcess B S ℱ W P hW X₀ s ω' n) t ω

/-- Definitional unfolding of `ouMartingaleTerm`. -/
theorem ouMartingaleTerm_def (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P) (X₀ : Ω → Fin N → ℝ) :
    ouMartingaleTerm B S ℱ W P hW X₀ = fun t ω ↦ Matrix.of fun n m ↦
      (hW m).itoIntegral (fun s ω' ↦ ouExplicitProcess B S ℱ W P hW X₀ s ω' n) t ω := by rfl

/-- Entrywise evaluation of `ouMartingaleTerm`. -/
@[simp, grind =]
theorem ouMartingaleTerm_apply (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (n : Fin N) (m : Fin M) :
    ouMartingaleTerm B S ℱ W P hW X₀ t ω n m =
      (hW m).itoIntegral (fun s ω' ↦ ouExplicitProcess B S ℱ W P hW X₀ s ω' n) t ω := by rfl

end Definitions

/-! ### 2. Itô Isometry and Strong Law of Large Numbers for `ouMartingaleTerm` -/

section MartingaleTermSLLN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
  {X₀ : Ω → Fin N → ℝ}

/-- Each coordinate of an initial Gaussian vector with law `ouStationaryLaw B Σ` is in `L²(P)`. -/
private lemma memLp_init_coord_of_stationaryLaw
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P) (i : Fin N) :
    MemLp (fun ω ↦ X₀ ω i) 2 P := by
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  exact (hX₀_law'.hasGaussianLaw.map_fun (EuclideanSpace.proj i)).memLp_two

/-- Every coordinate of `ouExplicitProcess` is `BrownianIntegrable` whenever `X₀` is
`ℱ 0`-strongly measurable and square-integrable. -/
theorem brownianIntegrable_ouExplicitProcess_coord [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (n : Fin N) :
    BrownianIntegrable ℱ P (fun s ω ↦ ouExplicitProcess B S ℱ W P hW X₀ s ω n) :=
  ((isSDESolution_ouExplicitProcess (B := B) (S := S) hW hW_cont hX₀).isMultiItoProcess
    n).brownianIntegrable hW_cont

/-- Product-measure integral of `(ouExplicitProcess ... s ω n)²` on `(timeMeasure t).prod P` equals
`t * (ouStationaryCov B Σ) n n` under the stationary initial law. -/
private lemma integral_prod_sq_ouExplicitProcess (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t : ℝ≥0) (n : Fin N) :
    ∫ p : ℝ≥0 × Ω,
        (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ p.1 p.2 n) ^ 2 ∂((timeMeasure t).prod P) =
      (t : ℝ) * ouStationaryCov B S n n := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  have hsol := isSDESolution_ouExplicitProcess (B := B) (S := S) hWc hW_cont
    (fun i ↦ ⟨hX₀_meas i, memLp_init_coord_of_stationaryLaw hX₀_law i⟩)
  have hprod_int : Integrable
      (fun p : ℝ≥0 × Ω ↦ (ouExplicitProcess B S ℱ W P hWc X₀ p.1 p.2 n) ^ 2)
      ((timeMeasure t).prod P) :=
    ((hsol.isMultiItoProcess n).memLp_timeMeasure hW_cont t).integrable_sq
  rw [integral_prod _ hprod_int]
  have hinner (s : ℝ≥0) :
      ∫ ω, (ouExplicitProcess B S ℱ W P hWc X₀ s ω n) ^ 2 ∂P = ouStationaryCov B S n n := by
    simpa only [sq] using ouSecondMoment_self_eq hB hW hW_cont hX₀_law hind s n n
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ, ENNReal.coe_toReal]

/-- Exact Itô-isometry variance formula for the stationary OU martingale term (Chapter 3, §3.2):
$\mathbb{E}[R_{n,m}(t)^2] = t\,S_{n,n}$. -/
theorem integral_sq_ouMartingaleTerm (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t : ℝ≥0) (n : Fin N) (m : Fin M) :
    ∫ ω, (ouMartingaleTerm B S ℱ W P (fun r ↦ hW.coord_isFilteredPreBrownianReal r)
        X₀ t ω n m) ^ 2 ∂P =
      (t : ℝ) * ouStationaryCov B S n n := by
  have := hW.isProbabilityMeasure
  let hWc := fun r : Fin M ↦ hW.coord_isFilteredPreBrownianReal r
  have hbi : BrownianIntegrable ℱ P (fun s ω ↦ ouExplicitProcess B S ℱ W P hWc X₀ s ω n) :=
    brownianIntegrable_ouExplicitProcess_coord hWc hW_cont
      (fun i ↦ ⟨hX₀_meas i, memLp_init_coord_of_stationaryLaw hX₀_law i⟩) n
  have heq : (fun ω ↦ (ouMartingaleTerm B S ℱ W P hWc X₀ t ω n m) ^ 2) =
      fun ω ↦ ((hWc m).itoIntegral
        (fun s ω' ↦ ouExplicitProcess B S ℱ W P hWc X₀ s ω' n) t ω) ^ 2 :=
    funext fun ω ↦ by rw [ouMartingaleTerm_apply]
  change ∫ ω, (ouMartingaleTerm B S ℱ W P hWc X₀ t ω n m) ^ 2 ∂P = _
  rw [heq, (hWc m).integral_sq_itoIntegral (hW_cont m) hbi t]
  exact integral_prod_sq_ouExplicitProcess hB hW hW_cont hX₀_meas hX₀_law hind t n

/-- Exact increment second-moment formula for the stationary OU martingale term (`s ≤ t`):
$\mathbb{E}[(R_{n,m}(t) - R_{n,m}(s))^2] = (t - s)\,S_{n,n}$. -/
theorem integral_sq_ouMartingaleTerm_sub (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) {s t : ℝ≥0} (hst : s ≤ t)
    (n : Fin N) (m : Fin M) :
    ∫ ω, (ouMartingaleTerm B S ℱ W P (fun r ↦ hW.coord_isFilteredPreBrownianReal r) X₀ t ω n m -
        ouMartingaleTerm B S ℱ W P (fun r ↦ hW.coord_isFilteredPreBrownianReal r)
          X₀ s ω n m) ^ 2 ∂P =
      ((t : ℝ) - (s : ℝ)) * ouStationaryCov B S n n := by
  have := hW.isProbabilityMeasure
  let hWc := fun r : Fin M ↦ hW.coord_isFilteredPreBrownianReal r
  have hbi : BrownianIntegrable ℱ P (fun u ω ↦ ouExplicitProcess B S ℱ W P hWc X₀ u ω n) :=
    brownianIntegrable_ouExplicitProcess_coord hWc hW_cont
      (fun i ↦ ⟨hX₀_meas i, memLp_init_coord_of_stationaryLaw hX₀_law i⟩) n
  have heq : (fun ω ↦ (ouMartingaleTerm B S ℱ W P hWc X₀ t ω n m -
        ouMartingaleTerm B S ℱ W P hWc X₀ s ω n m) ^ 2) =
      fun ω ↦ ((hWc m).itoIntegral (fun u ω' ↦ ouExplicitProcess B S ℱ W P hWc X₀ u ω' n) t ω -
        (hWc m).itoIntegral (fun u ω' ↦ ouExplicitProcess B S ℱ W P hWc X₀ u ω' n) s ω) ^ 2 :=
    funext fun ω ↦ by rw [ouMartingaleTerm_apply, ouMartingaleTerm_apply]
  change ∫ ω, (ouMartingaleTerm B S ℱ W P hWc X₀ t ω n m -
      ouMartingaleTerm B S ℱ W P hWc X₀ s ω n m) ^ 2 ∂P = _
  rw [heq, (hWc m).integral_sq_itoIntegral_sub (hW_cont m) hbi hst,
    integral_prod_sq_ouExplicitProcess hB hW hW_cont hX₀_meas hX₀_law hind t n,
    integral_prod_sq_ouExplicitProcess hB hW hW_cont hX₀_meas hX₀_law hind s n]
  ring

/-- Convergence in `Matrix ι κ ℝ` is equivalent to entrywise convergence. -/
private lemma matrix_tendsto_iff {α ι κ : Type*} {l : Filter α}
    {f : α → Matrix ι κ ℝ} {M : Matrix ι κ ℝ} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (M i j)) := by
  constructor
  · intro h i j
    have hcont : Continuous (fun A : Matrix ι κ ℝ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hcont.continuousAt.tendsto.comp h
  · intro h
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j

/-- Strong law of large numbers for the matrix martingale $\mathbf{R}(t) =
\int_0^t \mathbf{x}(s)\,d\mathbf{w}^\top(s)$ (Chapter 3, §3.2, eq. (3.24)):
$t^{-1}\mathbf{R}(t) \to 0$ almost surely as $t \to \infty$. -/
theorem ae_tendsto_inv_mul_ouMartingaleTerm_zero (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ t⁻¹ • ouMartingaleTerm B S ℱ W P
        (fun r ↦ hW.coord_isFilteredPreBrownianReal r) X₀ t.toNNReal ω)
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  let hWc := fun r : Fin M ↦ hW.coord_isFilteredPreBrownianReal r
  have hentry (n : Fin N) (m : Fin M) :
      ∀ᵐ ω ∂P, Tendsto
        (fun t : ℝ ↦ t⁻¹ * ouMartingaleTerm B S ℱ W P hWc X₀ t.toNNReal ω n m)
        atTop (𝓝 0) := by
    have hbi : BrownianIntegrable ℱ P (fun s ω ↦ ouExplicitProcess B S ℱ W P hWc X₀ s ω n) :=
      brownianIntegrable_ouExplicitProcess_coord hWc hW_cont
        (fun i ↦ ⟨hX₀_meas i, memLp_init_coord_of_stationaryLaw hX₀_law i⟩) n
    let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ ouMartingaleTerm B S ℱ W P hWc X₀ t ω n m
    let R₀ : ℝ≥0 → Ω → ℝ := fun t ↦ R t - R 0
    have hR_mart : Martingale R ℱ P := (hWc m).martingale_itoIntegral (hW_cont m) hbi
    have hR_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω) :=
      (hWc m).ae_continuous_itoIntegral (hW_cont m) hbi
    have hR_lp : ∀ t, MemLp (R t) 2 P := (hWc m).memLp_itoIntegral (hW_cont m) hbi
    have hR_zero : R 0 =ᵐ[P] 0 := (hWc m).itoIntegral_zero_ae_eq (hW_cont m) hbi
    have hR₀_mart : Martingale R₀ ℱ P := by
      refine ⟨fun t ↦ (hR_mart.stronglyAdapted t).sub
        ((hR_mart.stronglyAdapted 0).mono (ℱ.mono zero_le)), fun s t hst ↦ ?_⟩
      have hce0 : P[R 0 | ℱ s] = R 0 := condExp_of_stronglyMeasurable (ℱ.le s)
        ((hR_mart.stronglyAdapted 0).mono (ℱ.mono zero_le)) (hR_mart.integrable 0)
      filter_upwards [condExp_sub (hR_mart.integrable t) (hR_mart.integrable 0) (ℱ s),
        hR_mart.condExp_ae_eq hst] with ω hsub hce
      change P[R t - R 0 | ℱ s] ω = R s ω - R 0 ω
      rw [hsub, Pi.sub_apply, hce, hce0]
    have hR₀_zero : R₀ 0 = 0 := funext fun ω ↦ sub_self (R 0 ω)
    have hR₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ R₀ t ω) :=
      hR_cont.mono fun _ hω ↦ hω.sub continuous_const
    have hR₀_lp : ∀ t, MemLp (R₀ t) 2 P := fun t ↦ (hR_lp t).sub (hR_lp 0)
    have hSnn : 0 ≤ ouStationaryCov B S n n := by
      rw [← ouSecondMoment_self_eq hB hW hW_cont hX₀_law hind 0 n n]
      exact integral_nonneg fun ω ↦ mul_self_nonneg _
    have hstep (K : ℕ) :
        ∫ ω, (R₀ ((K + 1 : ℕ) : ℝ≥0) ω - R₀ (K : ℝ≥0) ω) ^ 2 ∂P ≤ ouStationaryCov B S n n := by
      have heq : (fun ω ↦ (R₀ ((K + 1 : ℕ) : ℝ≥0) ω - R₀ (K : ℝ≥0) ω) ^ 2) =
          fun ω ↦ (R ((K + 1 : ℕ) : ℝ≥0) ω - R (K : ℝ≥0) ω) ^ 2 := by
        ext ω; simp only [R₀, Pi.sub_apply]; ring
      rw [heq]
      have hval := integral_sq_ouMartingaleTerm_sub hB hW hW_cont hX₀_meas hX₀_law hind
        (Nat.cast_le.mpr (Nat.le_succ K)) n m
      have hdiff : (((K + 1 : ℕ) : ℝ≥0) : ℝ) - ((K : ℝ≥0) : ℝ) = 1 := by
        push_cast; ring
      rw [hdiff, one_mul] at hval
      exact hval.le
    have hlim := ae_tendsto_inv_mul_continuous_martingale_zero hR₀_mart hR₀_zero hR₀_cont hR₀_lp
      hSnn hstep
    filter_upwards [hlim, hR_zero] with ω hω h0
    have h0' : R 0 ω = 0 := h0
    have heq : (fun t : ℝ ↦ t⁻¹ * R t.toNNReal ω) = fun t : ℝ ↦ t⁻¹ * R₀ t.toNNReal ω := by
      ext t; simp [R₀, h0']
    rwa [heq]
  have hall : ∀ᵐ ω ∂P, ∀ n : Fin N, ∀ m : Fin M,
      Tendsto (fun t : ℝ ↦ t⁻¹ * ouMartingaleTerm B S ℱ W P hWc X₀ t.toNNReal ω n m)
        atTop (𝓝 0) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ hentry n m
  filter_upwards [hall] with ω hω
  exact matrix_tendsto_iff.mpr fun n m ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hω n m

end MartingaleTermSLLN

/-! ### 3. Theorem 3.7: Lead Process Strong Law of Large Numbers Identity -/

section Theorem37

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
  {X₀ : Ω → Fin N → ℝ}

/-- Finite-sum linearity of the Bochner integral for real-valued functions. -/
private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite-sum preservation of real limits. -/
private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Converting a `Set.Ioc 0 t` integral over `nnvolume` into an ordinary real interval integral
on `0..(t : ℝ)`. -/
private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g s ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal := by
  rw [← timeMeasure_eq_nnvolume_restrict, intervalIntegral.integral_of_le t.coe_nonneg,
    ← map_coe_timeMeasure t, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

/-- Almost-sure pathwise decomposition of `ouCrossIntegral` into the empirical outer-product
integral times `-Bᵀ` plus the martingale term times `Σᵀ` (eq. (3.22) of `arXiv:2409.12102v1`). -/
theorem ouCrossIntegral_ae_decomp [IsProbabilityMeasure P]
    (hW : ∀ r : Fin M, IsFilteredPreBrownianReal ℱ (W r) P)
    (hW_cont : ∀ r : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i j : Fin N),
      ouCrossIntegral B S ℱ W P hW (ouExplicitProcess B S ℱ W P hW X₀) t ω i j =
        -(∑ k : Fin N,
            (∫ s in (0 : ℝ)..(t : ℝ),
              ouExplicitProcess B S ℱ W P hW X₀ s.toNNReal ω i *
              ouExplicitProcess B S ℱ W P hW X₀ s.toNNReal ω k) * B j k) +
          ∑ r : Fin M, ouMartingaleTerm B S ℱ W P hW X₀ t ω i r * S j r := by
  let X := ouExplicitProcess B S ℱ W P hW X₀
  have hsol := isSDESolution_ouExplicitProcess (B := B) (S := S) hW hW_cont hX₀
  have hbi (i : Fin N) : BrownianIntegrable ℱ P (fun s ω ↦ X s ω i) :=
    (hsol.isMultiItoProcess i).brownianIntegrable hW_cont
  have hcmul (i j : Fin N) (r : Fin M) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (hW r).itoIntegral (fun s ω' ↦ X s ω' i * S j r) t ω =
          ouMartingaleTerm B S ℱ W P hW X₀ t ω i r * S j r := by
    have heq : (fun s ω' ↦ X s ω' i * S j r) = fun s ω' ↦ S j r * X s ω' i := by
      ext s ω'; ring
    have hind := (hW r).itoIntegral_const_mul_indist (hW_cont r) (hbi i) (S j r)
    filter_upwards [hind] with ω hω t
    rw [heq, hω t, ouMartingaleTerm_apply, mul_comm]
  have hcont_all : ∀ᵐ ω ∂P, ∀ i : Fin N, Continuous (fun s : ℝ≥0 ↦ X s ω i) :=
    ae_all_iff.mpr fun i ↦ hsol.ae_continuous i
  have hcmul_all : ∀ᵐ ω ∂P, ∀ i j : Fin N, ∀ r : Fin M, ∀ t : ℝ≥0,
      (hW r).itoIntegral (fun s ω' ↦ X s ω' i * S j r) t ω =
        ouMartingaleTerm B S ℱ W P hW X₀ t ω i r * S j r :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun r ↦ hcmul i j r
  filter_upwards [hcont_all, hcmul_all] with ω hcont hcm t i j
  rw [ouCrossIntegral_apply, multiItoProcessIntegral_apply]
  have hdrift :
      ∫ s in Set.Ioc 0 t, X s ω i * ouDrift B s (X s ω) j ∂nnvolume =
        -(∑ k : Fin N,
          (∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω i * X s.toNNReal ω k) * B j k) := by
    have hfun : (fun s : ℝ≥0 ↦ X s ω i * ouDrift B s (X s ω) j) =
        fun s ↦ -(∑ k : Fin N, (X s ω i * X s ω k) * B j k) := by
      ext s
      simp only [ouDrift_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun, integral_neg]
    congr 1
    rw [integral_finset_sum_real Finset.univ]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_mul_const, setIntegral_Ioc_nnvolume_eq_intervalIntegral]
    · intro k _
      exact (((hcont i).mul (hcont k)).mul continuous_const).integrableOn_Ioc
  have hstoch :
      ∑ r : Fin M, (hW r).itoIntegral (fun s ω' ↦ X s ω' i * ouVol S s (X s ω') j r) t ω =
        ∑ r : Fin M, ouMartingaleTerm B S ℱ W P hW X₀ t ω i r * S j r :=
    Finset.sum_congr rfl fun r _ ↦ by
      have harg : (fun s ω' ↦ X s ω' i * ouVol S s (X s ω') j r) =
          fun s ω' ↦ X s ω' i * S j r := by
        ext s ω'; rw [ouVol_apply]
      rw [harg]
      exact hcm i j r t
  exact congrArg₂ (· + ·) hdrift hstoch

/-- Almost-sure strong law of large numbers for the cross-integral matrix:
$t^{-1}\int_0^t \mathbf{x}(s)\,d\mathbf{x}^\top(s) \to -\mathbf{S}\mathbf{B}^\top$ almost surely
as $t \to \infty$ (Chapter 3, §3.2, eq. (3.22)). -/
theorem ae_tendsto_inv_mul_ouCrossIntegral (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ t⁻¹ • ouCrossIntegral B S ℱ W P
        (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
        (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀)
        t.toNNReal ω)
      atTop (𝓝 (-(ouStationaryCov B S * Bᵀ))) := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  let X := ouExplicitProcess B S ℱ W P hWc X₀
  have hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P :=
    fun i ↦ ⟨hX₀_meas i, memLp_init_coord_of_stationaryLaw hX₀_law i⟩
  have hdecomp := ouCrossIntegral_ae_decomp (B := B) (S := S) hWc hW_cont hX₀
  have hbirk := ouExplicitProcess_birkhoff_outer hB hW hW_cont hX₀_meas hX₀_law hind
  have hmart := ae_tendsto_inv_mul_ouMartingaleTerm_zero hB hW hW_cont hX₀_meas hX₀_law hind
  filter_upwards [hdecomp, hbirk, hmart] with ω hdec hbi hm
  refine matrix_tendsto_iff.mpr fun i j ↦ ?_
  have hlim_drift :
      Tendsto
        (fun t : ℝ ↦ -(∑ k : Fin N,
          (t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω k) * B j k))
        atTop (𝓝 (-(∑ k : Fin N, ouStationaryCov B S i k * B j k))) :=
    (tendsto_finset_sum_real Finset.univ fun k _ ↦ (hbi i k).mul_const (B j k)).neg
  have hlim_mart :
      Tendsto
        (fun t : ℝ ↦ ∑ r : Fin M,
          (t⁻¹ * ouMartingaleTerm B S ℱ W P hWc X₀ t.toNNReal ω i r) * S j r)
        atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _r : Fin M, (0 : ℝ) * S j _r := by simp
    rw [h0]
    refine tendsto_finset_sum_real Finset.univ fun r _ ↦ ?_
    have hrm : Tendsto
        (fun t : ℝ ↦ t⁻¹ * ouMartingaleTerm B S ℱ W P hWc X₀ t.toNNReal ω i r)
        atTop (𝓝 0) := by
      have hm_ir := matrix_tendsto_iff.mp hm i r
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using hm_ir
    exact hrm.mul_const (S j r)
  have hsum : Tendsto
      (fun t : ℝ ↦
        (-(∑ k : Fin N,
          (t⁻¹ * ∫ s in (0 : ℝ)..t, X s.toNNReal ω i * X s.toNNReal ω k) * B j k)) +
        ∑ r : Fin M,
          (t⁻¹ * ouMartingaleTerm B S ℱ W P hWc X₀ t.toNNReal ω i r) * S j r)
      atTop (𝓝 ((-(ouStationaryCov B S * Bᵀ)) i j)) := by
    have htarget : (-(ouStationaryCov B S * Bᵀ)) i j =
        -(∑ k : Fin N, ouStationaryCov B S i k * B j k) + 0 := by
      simp [Matrix.mul_apply]
    rw [htarget]
    exact hlim_drift.add hlim_mart
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Matrix.smul_apply, smul_eq_mul, hdec t.toNNReal i j, Real.coe_toNNReal t ht]
  rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma tendsto_half_sub_transpose {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {L : Matrix (Fin N) (Fin N) ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun t ↦ (1 / 2 : ℝ) • (f t - (f t)ᵀ)) atTop (𝓝 ((1 / 2 : ℝ) • (L - Lᵀ))) := by
  refine matrix_tendsto_iff.mpr fun i j ↦ ?_
  have hij := matrix_tendsto_iff.mp hf i j
  have hji := matrix_tendsto_iff.mp hf j i
  simpa only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul] using
    (hij.sub hji).const_mul (1 / 2 : ℝ)

private lemma half_sub_transpose_smul {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    (1 / 2 : ℝ) • (c • M - (c • M)ᵀ) = c • ((1 / 2 : ℝ) • (M - Mᵀ)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma half_sub_transpose_neg_mul_transpose {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    (1 / 2 : ℝ) • (-(ouStationaryCov B S * Bᵀ) - (-(ouStationaryCov B S * Bᵀ))ᵀ) =
      ouLeadMatrix B S := by
  have hSsymm : (ouStationaryCov B S)ᵀ = ouStationaryCov B S := isSymm_ouStationaryCov B S
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hSsymm,
    ouLeadMatrix_def, sub_neg_eq_add, neg_add_eq_sub]

/-- **Theorem 3.7 (Lead Process Strong Law of Large Numbers Identity)**: for the stationary
Ornstein–Uhlenbeck process `ouExplicitProcess` with Hurwitz-stable `-B`, the time-averaged lead
process converges almost surely to the lead matrix $\mathbf{Q} = \frac{1}{2}(\mathbf{B}\mathbf{S}
- \mathbf{S}\mathbf{B}^\top)$:
$$\lim_{t \to \infty} \frac{\mathbf{A}(t)}{t} = \frac{\mathbf{B}\mathbf{S} -
\mathbf{S}\mathbf{B}^\top}{2}$$
almost surely (eq. (3.19) of `arXiv:2409.12102v1`). -/
theorem ouLeadProcess_slln (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ t⁻¹ • ouLeadProcess B S ℱ W P
        (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
        (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀)
        t.toNNReal ω)
      atTop (𝓝 (ouLeadMatrix B S)) := by
  have hcross := ae_tendsto_inv_mul_ouCrossIntegral hB hW hW_cont hX₀_meas hX₀_law hind
  rw [← half_sub_transpose_neg_mul_transpose B S]
  filter_upwards [hcross] with ω hω
  exact (tendsto_half_sub_transpose hω).congr fun t ↦ half_sub_transpose_smul t⁻¹ _

/-- Entrywise form of Theorem 3.7 (`ouLeadProcess_slln`). -/
theorem ouLeadProcess_slln_apply (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N, Tendsto
      (fun t : ℝ ↦ t⁻¹ * ouLeadProcess B S ℱ W P
        (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
        (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀)
        t.toNNReal ω i j)
      atTop (𝓝 (ouLeadMatrix B S i j)) := by
  filter_upwards [ouLeadProcess_slln hB hW hW_cont hX₀_meas hX₀_law hind] with ω hω i j
  have hij := matrix_tendsto_iff.mp hω i j
  simpa only [Matrix.smul_apply, smul_eq_mul] using hij

/-- Lifting a `P`-almost-sure event on `Ω` to a `(timeMeasure T).prod P`-almost-sure event. -/
private lemma ae_prod_of_ae_snd [IsProbabilityMeasure P] (T : ℝ≥0) {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂((timeMeasure T).prod P), p q.2 := by
  rw [ae_iff] at hp ⊢
  have hset : {q : ℝ≥0 × Ω | ¬ p q.2} = Set.univ ×ˢ {ω : Ω | ¬ p ω} := by
    ext ⟨s, ω⟩; simp
  rw [hset, Measure.prod_prod, hp, mul_zero]

/-- **Theorem 3.7 for any strong `L²` OU SDE solution**: if `Y` is any strong `L²` solution
(`IsSDESolution`) of $dY_t = -B Y_t\,dt + \Sigma\,dW_t$ initialized from the stationary Gaussian
law `ouStationaryLaw B Σ` independent of `W`, then its lead process satisfies
$\lim_{t \to \infty} t^{-1} \mathbf{A}_Y(t) = \mathbf{Q}$ almost surely. -/
theorem ouLeadProcess_slln_of_isSDESolution (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P)
    {Y : ℝ≥0 → Ω → Fin N → ℝ}
    (hY : IsSDESolution ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
      (ouDrift B) (ouVol S) X₀ Y) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ t⁻¹ • ouLeadProcess B S ℱ W P
        (fun m ↦ hW.coord_isFilteredPreBrownianReal m) Y t.toNNReal ω)
      atTop (𝓝 (ouLeadMatrix B S)) := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  let X := ouExplicitProcess B S ℱ W P hWc X₀
  have hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) :=
    fun i ↦ hY.stronglyMeasurable_init i
  have hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P :=
    fun i ↦ ⟨hX₀_meas i, hY.memLp_init i⟩
  have hindist : ∀ i : Fin N, (fun t ω ↦ Y t ω i) ≡ᵐ[P] fun t ω ↦ X t ω i :=
    ouSDE_solution_unique hW_cont hY
  have hYX_all : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin N), Y t ω i = X t ω i := by
    filter_upwards [ae_all_iff.mpr hindist] with ω hω t i
    exact hω i t
  have hito_eq (i j : Fin N) (r : Fin M) :
      (hWc r).itoIntegral (fun s ω ↦ Y s ω i * ouVol S s (Y s ω) j r) ≡ᵐ[P]
        (hWc r).itoIntegral (fun s ω ↦ X s ω i * ouVol S s (X s ω) j r) := by
    have hbiX : BrownianIntegrable ℱ P (fun s ω ↦ X s ω i * S j r) := by
      have h1 := (brownianIntegrable_ouExplicitProcess_coord (B := B) (S := S) hWc hW_cont hX₀
        i).const_mul (S j r)
      have heq : (fun s ω ↦ S j r * X s ω i) = fun s ω ↦ X s ω i * S j r := by
        ext s ω; ring
      rwa [← heq]
    have hpredY : IsStronglyPredictable ℱ (fun s ω ↦ Y s ω i * S j r) := by
      have heq : (fun s ω ↦ Y s ω i * S j r) = fun s ω ↦ S j r * Y s ω i := by
        ext s ω; ring
      rw [heq]
      exact (hY.isStronglyPredictable i).const_mul (S j r)
    have hYX_mul : ∀ T : ℝ≥0,
        (Function.uncurry fun s ω ↦ X s ω i * S j r) =ᵐ[(timeMeasure T).prod P]
          Function.uncurry fun s ω ↦ Y s ω i * S j r := by
      intro T
      filter_upwards [ae_prod_of_ae_snd T (hindist i)] with p hp
      change X p.1 p.2 i * S j r = Y p.1 p.2 i * S j r
      rw [hp p.1]
    have hargY : (fun s ω ↦ Y s ω i * ouVol S s (Y s ω) j r) = fun s ω ↦ Y s ω i * S j r := by
      ext s ω; rw [ouVol_apply]
    have hargX : (fun s ω ↦ X s ω i * ouVol S s (X s ω) j r) = fun s ω ↦ X s ω i * S j r := by
      ext s ω; rw [ouVol_apply]
    rw [hargY, hargX]
    exact ((hWc r).itoIntegral_congr_indist (hW_cont r) hbiX hpredY hYX_mul).symm
  have hito_all : ∀ᵐ ω ∂P, ∀ i j : Fin N, ∀ r : Fin M, ∀ t : ℝ≥0,
      (hWc r).itoIntegral (fun s ω' ↦ Y s ω' i * ouVol S s (Y s ω') j r) t ω =
        (hWc r).itoIntegral (fun s ω' ↦ X s ω' i * ouVol S s (X s ω') j r) t ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun r ↦ hito_eq i j r
  have hlead_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ouLeadProcess B S ℱ W P hWc Y t ω = ouLeadProcess B S ℱ W P hWc X t ω := by
    filter_upwards [hYX_all, hito_all] with ω hYX hito t
    ext i j
    have hcross (a b : Fin N) :
        ouCrossIntegral B S ℱ W P hWc Y t ω a b = ouCrossIntegral B S ℱ W P hWc X t ω a b := by
      rw [ouCrossIntegral_apply, ouCrossIntegral_apply, multiItoProcessIntegral_apply,
        multiItoProcessIntegral_apply]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hYs : Y s ω = X s ω := funext fun k ↦ hYX s k
        rw [hYs]
      · exact Finset.sum_congr rfl fun r _ ↦ hito a b r t
    simp only [ouLeadProcess_apply, hcross i j, hcross j i]
  filter_upwards [ouLeadProcess_slln hB hW hW_cont hX₀_meas hX₀_law hind, hlead_eq] with ω hω heq
  refine hω.congr fun t ↦ ?_
  rw [heq t.toNNReal]

end Theorem37

end Papers.arxiv_2409_12102

end
end

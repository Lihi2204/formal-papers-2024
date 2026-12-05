module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2411_17336.Models

/-!
# Swarmalator Order Parameters and Collective-State Evaluations

This module formalizes the order parameters introduced in Section III of Anwar, Ghosh, and
O'Keeffe (`arXiv:2411.17336v1`, Eqs. (5)–(6)) on top of the canonical Kuramoto order-parameter
definitions `Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam` from
`PaperLib.Dynamics.PhaseReduction.PeriodicAverage`, together with their exact values on the
collective states analyzed in Sections III and IV:

1. **Rainbow order parameters** $W_\pm = S_\pm e^{\mathrm{i}\psi_\pm}$ and
   $Z_\pm = T_\pm e^{\mathrm{i}\kappa_\pm}$, plus $S = \max\{S_+, S_-\}$:
   `rainbowMeanField2DPlus`, `rainbowMeanField2DMinus`, `rainbowOrderParam2DPlus`,
   `rainbowOrderParam2DMinus`, `rainbowOrderParam2D`, `torusRainbowMeanFieldPlus`,
   `torusRainbowMeanFieldMinus`, `torusRainbowOrderParamPlus`, `torusRainbowOrderParamMinus`.
2. **Spatial and phase coherence order parameters** $R_x, R_y, R_z, R_\theta$:
   `spatialOrderParam`, `phaseOrderParam`.
3. **Mean population velocity** $\langle V \rangle$: `meanSpeedEuclidean`, `meanSpeedPeriodic`.
4. **Collective-state identities (`main-v2.tex:228, 315-317, 474, 478`)**:
   - Boundedness in $[0, 1]$ (`torusRainbowOrderParamPlus_le_one`, `spatialOrderParam_le_one`,
     `phaseOrderParam_le_one`).
   - Pinned state ($x_{j,d} = C_d, \theta_j = 0$): $R_x = R_y = R_\theta = S_\pm = T_\pm = 1$ and
     $\langle V \rangle = 0$.
   - Even split-pinned state (equal clusters at $(C_d, 0)$ and $(C_d + \pi, \pi)$):
     $R_x = R_y = R_\theta = 0 < 1$ and $\langle V \rangle = 0$.
   - Even sync-dots state (equal clusters at $\theta_1 = -\pi/4$ and $\theta_2 = \pi/4$):
     $R_\theta = 1 / \sqrt{2}$.
   - Phase-locked state ($x_{j,d} = C_d$): $R_x = R_y = 1$ and $S_\pm = T_\pm = R_\theta$.

## Main declarations

- `Papers.arxiv_2411_17336.rainbowOrderParam2DPlus`, `rainbowOrderParam2DMinus`,
  `rainbowOrderParam2D`: 2D Euclidean rainbow order parameters $S_+, S_-, S$.
- `Papers.arxiv_2411_17336.torusRainbowOrderParamPlus`, `torusRainbowOrderParamMinus`:
  periodic-BC rainbow order parameters along coordinate $d$.
- `Papers.arxiv_2411_17336.spatialOrderParam`, `phaseOrderParam`: spatial and phase coherence
  order parameters $R_x, R_y, R_z$ and $R_\theta$.
- `Papers.arxiv_2411_17336.meanSpeedEuclidean`, `meanSpeedPeriodic`: mean velocity
  $\langle V \rangle$.
- `Papers.arxiv_2411_17336.syncDots_phaseOrderParam`: exact value $R_\theta = 1/\sqrt{2}$ in
  the equal-cluster sync-dots configuration (`main-v2.tex:317, 474`).

## Source correspondence

- `main-v2.tex` Section III (`2d_model_eq` order parameters, lines 221–228; `2d_torus_model_eq`
  order parameters, lines 304–318) and Section IV.A.4 (`main-v2.tex:474, 478`).

## Formalization Notes

In `main-v2.tex:223` and `306`, the left-hand side writes $W_\pm, Z_\pm$ while the right-hand side
writes only $e^{\mathrm{i}(\theta_j + \phi_j)}$ and $e^{\mathrm{i}(x_j + \theta_j)}$; both signs
$\theta_j \pm \phi_j$ and $x_{j,d} \pm \theta_j$ are defined explicitly below.
-/

public section

namespace Papers.arxiv_2411_17336

open Dynamics

/-! ### 1. Rainbow order parameters (2D Euclidean and periodic coordinates) -/

/-- Complex rainbow mean field $W_+ = N^{-1} \sum_{j=1}^N e^{\mathrm{i}(\theta_j + \phi_j)}$ for 2D
Euclidean positions $\mathbf{x}_j = (x_j, y_j)$ with polar angle
$\phi_j = \arg(x_j + \mathrm{i} y_j)$ (`main-v2.tex:223`). -/
noncomputable def rainbowMeanField2DPlus (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ θ j + Complex.arg ((x j 0 : ℂ) + (x j 1 : ℂ) * Complex.I))

/-- Complex rainbow mean field $W_- = N^{-1} \sum_{j=1}^N e^{\mathrm{i}(\theta_j - \phi_j)}$ for 2D
Euclidean positions (`main-v2.tex:223`). -/
noncomputable def rainbowMeanField2DMinus (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ θ j - Complex.arg ((x j 0 : ℂ) + (x j 1 : ℂ) * Complex.I))

/-- Scalar rainbow order parameter $S_+ = |W_+|$ (`main-v2.tex:223`). -/
noncomputable def rainbowOrderParam2DPlus (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) : ℝ :=
  ‖rainbowMeanField2DPlus N x θ‖

/-- Scalar rainbow order parameter $S_- = |W_-|$ (`main-v2.tex:223`). -/
noncomputable def rainbowOrderParam2DMinus (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) : ℝ :=
  ‖rainbowMeanField2DMinus N x θ‖

/-- Combined rainbow order parameter $S = \max\{S_+, S_-\}$ (`main-v2.tex:239`). -/
noncomputable def rainbowOrderParam2D (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) : ℝ :=
  max (rainbowOrderParam2DPlus N x θ) (rainbowOrderParam2DMinus N x θ)

/-- Complex rainbow mean field $N^{-1} \sum_{j=1}^N e^{\mathrm{i}(x_{j,d} + \theta_j)}$ along
periodic spatial coordinate `d : Fin p` (`main-v2.tex:306`, giving $W_+$ for $d=0$ and $Z_+$ for
$d=1$). -/
noncomputable def torusRainbowMeanFieldPlus (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) : ℂ :=
  kuramotoMeanField N (fun j ↦ x j d + θ j)

/-- Complex rainbow mean field $N^{-1} \sum_{j=1}^N e^{\mathrm{i}(x_{j,d} - \theta_j)}$ along
periodic spatial coordinate `d : Fin p` (`main-v2.tex:306`, giving $W_-$ for $d=0$ and $Z_-$ for
$d=1$). -/
noncomputable def torusRainbowMeanFieldMinus (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) : ℂ :=
  kuramotoMeanField N (fun j ↦ x j d - θ j)

/-- Scalar periodic rainbow order parameter $S_+$ ($d=0$) or $T_+$ ($d=1$) (`main-v2.tex:306`). -/
noncomputable def torusRainbowOrderParamPlus (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) : ℝ :=
  kuramotoOrderParam N (fun j ↦ x j d + θ j)

/-- Scalar periodic rainbow order parameter $S_-$ ($d=0$) or $T_-$ ($d=1$) (`main-v2.tex:306`). -/
noncomputable def torusRainbowOrderParamMinus (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) : ℝ :=
  kuramotoOrderParam N (fun j ↦ x j d - θ j)

/-! ### 2. Spatial coherence, phase coherence, and mean velocity -/

/-- Spatial coherence order parameter $R_{x_d} = |N^{-1} \sum_{j=1}^N e^{\mathrm{i} x_{j,d}}|$
along coordinate `d : Fin p` (`main-v2.tex:307`). -/
noncomputable def spatialOrderParam (N p : ℕ) (x : Fin N → Fin p → ℝ) (d : Fin p) : ℝ :=
  kuramotoOrderParam N (fun j ↦ x j d)

/-- Phase coherence order parameter $R_\theta = |N^{-1} \sum_{j=1}^N e^{\mathrm{i} \theta_j}|$
(`main-v2.tex:224, 307`). -/
noncomputable def phaseOrderParam (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  kuramotoOrderParam N θ

theorem phaseOrderParam_def (N : ℕ) (θ : Fin N → ℝ) :
    phaseOrderParam N θ = kuramotoOrderParam N θ := by
  unfold phaseOrderParam
  rfl

/-- Mean population speed $\langle V \rangle = N^{-1} \sum_{j=1}^N \|\dot{\mathbf{x}}_j\|$ in
Euclidean space (`main-v2.tex:225`). -/
noncomputable def meanSpeedEuclidean {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ j : Fin N, ‖v j‖

/-- Mean population speed
$\langle V \rangle = N^{-1} \sum_{j=1}^N \sqrt{\sum_{d=1}^p \dot{x}_{j,d}^2}$ in $p$-dimensional
periodic coordinates (`main-v2.tex:308`). -/
noncomputable def meanSpeedPeriodic {N p : ℕ} (v : Fin N → Fin p → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sqrt (∑ d : Fin p, v j d ^ 2)

/-! ### 3. Bounds and collective-state order-parameter values -/

theorem rainbowOrderParam2DPlus_nonneg (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    0 ≤ rainbowOrderParam2DPlus N x θ :=
  kuramotoOrderParam_nonneg _ _

theorem rainbowOrderParam2DPlus_le_one (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    rainbowOrderParam2DPlus N x θ ≤ 1 :=
  kuramotoOrderParam_le_one _ _

theorem rainbowOrderParam2DMinus_nonneg (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    0 ≤ rainbowOrderParam2DMinus N x θ :=
  kuramotoOrderParam_nonneg _ _

theorem rainbowOrderParam2DMinus_le_one (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    rainbowOrderParam2DMinus N x θ ≤ 1 :=
  kuramotoOrderParam_le_one _ _

theorem rainbowOrderParam2D_nonneg (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    0 ≤ rainbowOrderParam2D N x θ :=
  le_max_of_le_left (rainbowOrderParam2DPlus_nonneg N x θ)

theorem rainbowOrderParam2D_le_one (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    rainbowOrderParam2D N x θ ≤ 1 :=
  max_le (rainbowOrderParam2DPlus_le_one N x θ) (rainbowOrderParam2DMinus_le_one N x θ)

theorem torusRainbowOrderParamPlus_nonneg (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) :
    0 ≤ torusRainbowOrderParamPlus N p x θ d :=
  kuramotoOrderParam_nonneg _ _

theorem torusRainbowOrderParamPlus_le_one (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) :
    torusRainbowOrderParamPlus N p x θ d ≤ 1 :=
  kuramotoOrderParam_le_one _ _

theorem torusRainbowOrderParamMinus_nonneg (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) :
    0 ≤ torusRainbowOrderParamMinus N p x θ d :=
  kuramotoOrderParam_nonneg _ _

theorem torusRainbowOrderParamMinus_le_one (N p : ℕ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (d : Fin p) :
    torusRainbowOrderParamMinus N p x θ d ≤ 1 :=
  kuramotoOrderParam_le_one _ _

theorem spatialOrderParam_nonneg (N p : ℕ) (x : Fin N → Fin p → ℝ) (d : Fin p) :
    0 ≤ spatialOrderParam N p x d :=
  kuramotoOrderParam_nonneg _ _

theorem spatialOrderParam_le_one (N p : ℕ) (x : Fin N → Fin p → ℝ) (d : Fin p) :
    spatialOrderParam N p x d ≤ 1 :=
  kuramotoOrderParam_le_one _ _

theorem phaseOrderParam_nonneg (N : ℕ) (θ : Fin N → ℝ) :
    0 ≤ phaseOrderParam N θ :=
  kuramotoOrderParam_nonneg _ _

theorem phaseOrderParam_le_one (N : ℕ) (θ : Fin N → ℝ) :
    phaseOrderParam N θ ≤ 1 :=
  kuramotoOrderParam_le_one _ _

/-- In any stationary Euclidean configuration ($\dot{\mathbf{x}}_j = 0$), the mean speed
vanishes (`main-v2.tex:228`). -/
@[simp]
theorem meanSpeedEuclidean_zero (N d : ℕ) :
    meanSpeedEuclidean (fun (_ : Fin N) ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [meanSpeedEuclidean]

/-- In any stationary configuration ($\dot{x}_{j,d} = 0$), the mean speed vanishes
(`main-v2.tex:228, 317`). -/
@[simp]
theorem meanSpeedPeriodic_zero (N p : ℕ) :
    meanSpeedPeriodic (fun (_ : Fin N) (_ : Fin p) ↦ (0 : ℝ)) = 0 := by
  simp [meanSpeedPeriodic]

/-- **Pinned state order parameters (`main-v2.tex:315, 478`)**: when $N > 0$ and all swarmalators
coincide at $(x_{j,d}, \theta_j) = (C_d, 0)$, all spatial, phase, and rainbow order parameters
attain their maximum value $1$. -/
theorem pinned_orderParams {N p : ℕ} (hN : 0 < N) (C : Fin p → ℝ) :
    (∀ d, spatialOrderParam N p (fun _ e ↦ C e) d = 1) ∧
      phaseOrderParam N (fun _ ↦ 0) = 1 ∧
      (∀ d, torusRainbowOrderParamPlus N p (fun _ e ↦ C e) (fun _ ↦ 0) d = 1) ∧
      (∀ d, torusRainbowOrderParamMinus N p (fun _ e ↦ C e) (fun _ ↦ 0) d = 1) := by
  refine ⟨fun d ↦ ?_, ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · simpa [spatialOrderParam] using kuramotoOrderParam_const hN (C d)
  · simpa [phaseOrderParam] using kuramotoOrderParam_const hN 0
  · simpa [torusRainbowOrderParamPlus] using kuramotoOrderParam_const hN (C d + 0)
  · simpa [torusRainbowOrderParamMinus] using kuramotoOrderParam_const hN (C d - 0)

/-- **Phase-locked state order parameters (`main-v2.tex:317`)**: whenever all swarmalators share a
single spatial position $x_{j,d} = C_d$ ($N > 0$), we have $R_{x_d} = 1$ and the rainbow order
parameters coincide with the phase coherence order parameter: $S_\pm = T_\pm = R_\theta$. -/
theorem phaseLocked_orderParams {N p : ℕ} (hN : 0 < N) (C : Fin p → ℝ) (θ : Fin N → ℝ) :
    (∀ d, spatialOrderParam N p (fun _ e ↦ C e) d = 1) ∧
      (∀ d, torusRainbowOrderParamPlus N p (fun _ e ↦ C e) θ d = phaseOrderParam N θ) ∧
      (∀ d, torusRainbowOrderParamMinus N p (fun _ e ↦ C e) θ d = phaseOrderParam N θ) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · simpa [spatialOrderParam] using kuramotoOrderParam_const hN (C d)
  · have hshift : (fun j : Fin N ↦ C d + θ j) = (fun j : Fin N ↦ θ j + C d) := by
      ext j; ring
    rw [torusRainbowOrderParamPlus, hshift, kuramotoOrderParam_add_const, phaseOrderParam]
  · have hneg : kuramotoOrderParam N (fun j : Fin N ↦ -θ j) = kuramotoOrderParam N θ := by
      rw [kuramotoOrderParam_def, kuramotoOrderParam_def, kuramotoMeanField_def,
        kuramotoMeanField_def, norm_mul, norm_mul]
      congr 1
      have hconj :
          (∑ j : Fin N, Complex.exp (Complex.I * ((-θ j : ℝ) : ℂ))) =
            star (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_neg, mul_neg, Complex.star_def, ← Complex.exp_conj]
        simp [mul_comm]
      rw [hconj, norm_star]
    have hshift : (fun j : Fin N ↦ C d - θ j) = (fun j : Fin N ↦ -θ j + C d) := by
      ext j; ring
    rw [torusRainbowOrderParamMinus, hshift, kuramotoOrderParam_add_const, hneg, phaseOrderParam]

/-- **Equal-cluster split-pinned state order parameters (`main-v2.tex:315`)**: for $N = 2m$
with $m$ swarmalators at $(C_d, 0)$ and $m$ at $(C_d + \pi, \pi)$, the spatial and phase coherence
order parameters vanish: $R_{x_d} = R_\theta = 0 < 1$. -/
theorem evenSplitPinned_orderParams {m p : ℕ} (C : Fin p → ℝ) :
    let x : Fin (m + m) → Fin p → ℝ :=
      fun k d ↦ Fin.addCases (fun _ ↦ C d) (fun _ ↦ C d + Real.pi) k
    let θ : Fin (m + m) → ℝ :=
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ Real.pi)
    (∀ d, spatialOrderParam (m + m) p x d = 0) ∧
      phaseOrderParam (m + m) θ = 0 := by
  intro x θ
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have hcancel : ∀ a : ℝ,
      Complex.exp (Complex.I * (a : ℂ)) +
        Complex.exp (Complex.I * ((a + Real.pi : ℝ) : ℂ)) = 0 := by
    intro a
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_pi]
    ring
  refine ⟨fun d ↦ ?_, ?_⟩
  · simp only [spatialOrderParam, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul,
      Fin.sum_univ_add]
    have hsum :
        (∑ i : Fin m, Complex.exp (Complex.I * (x (Fin.castAdd m i) d : ℂ))) +
          ∑ i : Fin m, Complex.exp (Complex.I * (x (Fin.natAdd m i) d : ℂ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [x, Fin.addCases_left, Fin.addCases_right]
      exact hcancel (C d)
    rw [hsum, norm_zero, mul_zero]
  · simp only [phaseOrderParam, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul,
      Fin.sum_univ_add]
    have hsum :
        (∑ i : Fin m, Complex.exp (Complex.I * (θ (Fin.castAdd m i) : ℂ))) +
          ∑ i : Fin m, Complex.exp (Complex.I * (θ (Fin.natAdd m i) : ℂ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [θ, Fin.addCases_left, Fin.addCases_right]
      simpa using hcancel 0
    rw [hsum, norm_zero, mul_zero]

/-- **General split-pinned state order parameters (`main-v2.tex:315`)**: for any nonempty cluster
sizes $m_1, m_2 > 0$ at $(C_d, 0)$ and $(C_d + \pi, \pi)$, the spatial and phase coherence order
parameters satisfy $R_{x_d} = R_\theta = |m_1 - m_2| / (m_1 + m_2) < 1$. -/
theorem splitPinned_orderParams_lt_one {m₁ m₂ p : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (C : Fin p → ℝ) :
    let x : Fin (m₁ + m₂) → Fin p → ℝ :=
      fun k d ↦ Fin.addCases (fun _ ↦ C d) (fun _ ↦ C d + Real.pi) k
    let θ : Fin (m₁ + m₂) → ℝ :=
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ Real.pi)
    (∀ d, spatialOrderParam (m₁ + m₂) p x d = |(m₁ : ℝ) - m₂| / ((m₁ : ℝ) + m₂) ∧
        spatialOrderParam (m₁ + m₂) p x d < 1) ∧
      (phaseOrderParam (m₁ + m₂) θ = |(m₁ : ℝ) - m₂| / ((m₁ : ℝ) + m₂) ∧
        phaseOrderParam (m₁ + m₂) θ < 1) := by
  intro x θ
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hN_pos : (0 : ℝ) < (m₁ + m₂ : ℕ) := by push_cast; linarith
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hnorm_sum : ∀ a : ℝ,
      ‖((m₁ : ℂ) * Complex.exp (Complex.I * (a : ℂ)) +
          (m₂ : ℂ) * Complex.exp (Complex.I * ((a + Real.pi : ℝ) : ℂ)))‖ =
        |(m₁ : ℝ) - m₂| := by
    intro a
    have hfac :
        (m₁ : ℂ) * Complex.exp (Complex.I * (a : ℂ)) +
            (m₂ : ℂ) * Complex.exp (Complex.I * ((a + Real.pi : ℝ) : ℂ)) =
          ((m₁ - m₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (a : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_pi]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I (a : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlt : |(m₁ : ℝ) - m₂| / ((m₁ : ℝ) + m₂) < 1 := by
    rw [div_lt_one (by linarith), abs_sub_lt_iff]
    constructor <;> linarith
  refine ⟨fun d ↦ ?_, ?_⟩
  · have hval : spatialOrderParam (m₁ + m₂) p x d = |(m₁ : ℝ) - m₂| / ((m₁ : ℝ) + m₂) := by
      simp only [spatialOrderParam, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN_pos.le, Fin.sum_univ_add]
      have hsum :
          (∑ i : Fin m₁, Complex.exp (Complex.I * (x (Fin.castAdd m₂ i) d : ℂ))) +
            ∑ i : Fin m₂, Complex.exp (Complex.I * (x (Fin.natAdd m₁ i) d : ℂ)) =
          (m₁ : ℂ) * Complex.exp (Complex.I * (C d : ℂ)) +
            (m₂ : ℂ) * Complex.exp (Complex.I * ((C d + Real.pi : ℝ) : ℂ)) := by
        simp [x]
      rw [hsum, hnorm_sum (C d), Nat.cast_add, inv_mul_eq_div]
    exact ⟨hval, hval.symm ▸ hlt⟩
  · have hval : phaseOrderParam (m₁ + m₂) θ = |(m₁ : ℝ) - m₂| / ((m₁ : ℝ) + m₂) := by
      simp only [phaseOrderParam, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN_pos.le, Fin.sum_univ_add]
      have hsum :
          (∑ i : Fin m₁, Complex.exp (Complex.I * (θ (Fin.castAdd m₂ i) : ℂ))) +
            ∑ i : Fin m₂, Complex.exp (Complex.I * (θ (Fin.natAdd m₁ i) : ℂ)) =
          (m₁ : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) +
            (m₂ : ℂ) * Complex.exp (Complex.I * ((0 + Real.pi : ℝ) : ℂ)) := by
        simp [θ]
      rw [hsum, hnorm_sum 0, Nat.cast_add, inv_mul_eq_div]
    exact ⟨hval, hval.symm ▸ hlt⟩

/-- **Sync-dots phase coherence (`main-v2.tex:317, 474`)**: when $N = 2m$ ($m > 0$) swarmalators
split evenly into two phase clusters at $\theta_1 = -\pi/4$ and $\theta_2 = \pi/4$, the Kuramoto
phase order parameter equals $R_\theta = 1 / \sqrt{2}$. -/
theorem syncDots_phaseOrderParam {m : ℕ} (hm : 0 < m) :
    phaseOrderParam (m + m)
      (Fin.addCases (fun _ : Fin m ↦ -(Real.pi / 4)) (fun _ : Fin m ↦ Real.pi / 4)) =
      1 / Real.sqrt 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < (m + m : ℕ) := by push_cast; linarith
  have hexp_sum :
      Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        (Real.sqrt 2 : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      Real.cos_pi_div_four]
    push_cast
    ring
  simp only [phaseOrderParam, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2m_pos.le, Fin.sum_univ_add]
  have hsum :
      (∑ i : Fin m, Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) +
        ∑ i : Fin m, Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        (m : ℂ) * (Real.sqrt 2 : ℂ) := by
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_sum]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  push_cast
  have h2m_ne : (m : ℝ) + (m : ℝ) ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h2m_ne, hsqrt_ne]
  norm_num [Real.sq_sqrt]

end Papers.arxiv_2411_17336

end

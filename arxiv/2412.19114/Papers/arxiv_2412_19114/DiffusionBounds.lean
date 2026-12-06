module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jathin Korrapati, Tanish Baranwal, Rahul
   Shah, "Discrete vs. Continuous Trade-offs for Generative Models", arXiv:2412.19114 (v1),
   https://arxiv.org/abs/2412.19114v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import Papers.arxiv_2412_19114.DiscreteGirsanov

import PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Total Variation, Wasserstein-2, and Score-Generative Error Bounds

This module formalizes Section 1.2 (`main.tex:129-203`) of
*Discrete vs. Continuous Trade-offs for Generative Models* (`arXiv:2412.19114v1`):

1. **Data Processing Inequality and triangle inequality decomposition for TVD**
   (`main.tex:135-141`): splitting
   `tvDist P_T Q_T ≤ tvDist q_T γ^d + tvDist P_T^{q_T} Q_T^{←}` across initial distributions
   and common Markov transition kernels.
2. **Pinsker's inequality and discrete Girsanov score-estimation bound** (`main.tex:143-177`):
   combining `tvDist ≤ √(2 * (klDiv).toReal)` (in the paper's `TV = (1/2) ‖P - Q‖₁` convention,
   `tvDist / 2 ≤ √((klDiv).toReal / 2)`) with `klDiv_emIterKernel_le_of_step_mse` from
   `DiscreteGirsanov.lean` to obtain `O(√T ε_score)`.
3. **Forward Ornstein–Uhlenbeck stationary law and exponential `W₂` contraction**
   (`main.tex:179-185`): proving from first principles that `stdGaussian` is invariant for
   `ouForwardKernel t` and that `wassersteinEDist 2 (ouForwardLaw q t) (stdGaussian _) ≤`
   `ENNReal.ofReal (Real.exp (-t)) * wassersteinEDist 2 q (stdGaussian _)`.
4. **Talagrand's quadratic transportation-entropy inequality, OU KL contraction, and
   unconditional initialization/SGM TV bounds** (`main.tex:187-203`): combining exponential
   `W₂` contraction with Talagrand's $T_2$ inequality for `stdGaussian`
   (`wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian`) to get
   `W₂(q_T, γ^d) ≤ exp(-T) * √(2 * KL(q ‖ γ^d))`; proving the unconditional OU KL contraction
   `KL(q_T ‖ γ^d) ≤ (exp(-2 T) / (1 - exp(-2 T))) * KL(q ‖ γ^d)` for `0 < T` via joint
   convexity of `klDiv` over couplings and Talagrand's inequality; deducing the unconditional
   TV initialization bound `tvDist q_T γ^d / 2 ≤ exp(-T) * √(KL(q ‖ γ^d))` for all `T ≥ 0`
   (by Pinsker + OU DPI for `T ≤ (1/2) ln 2` and Pinsker + OU KL contraction for
   `T > (1/2) ln 2`); and proving the unconditional combined SGM TV error bound
   `sgm_half_tvDist_bound` (`main.tex:201-203`).

## Main declarations

* `Papers.arxiv_2412_19114.tvDist_comp_triangle_le`: TV triangle + data-processing bound
  `tvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ tvDist μ ν + tvDist (κ ∘ₘ ν) (η ∘ₘ ν)` (`main.tex:136-141`).
* `Papers.arxiv_2412_19114.half_tvDist_emIterKernel_le_of_step_mse`: Pinsker + discrete
  Girsanov bound `tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2 ≤`
  `√((N * h / 8) * ε²)` (`main.tex:145-177`).
* `Papers.arxiv_2412_19114.ouForwardKernel_comp_stdGaussian`: invariance of
  `stdGaussian (EuclideanSpace ℝ (Fin d))` under `ouForwardKernel t` (`main.tex:179`).
* `Papers.arxiv_2412_19114.wassersteinEDist_ouForwardLaw_le`: exponential `W₂` contraction
  `W₂(ouForwardLaw μ t, ouForwardLaw ν t) ≤ exp(-t) W₂(μ, ν)` (`main.tex:182`).
* `Papers.arxiv_2412_19114.wassersteinEDist_ouForwardLaw_stdGaussian_le`: exponential `W₂`
  convergence `W₂(ouForwardLaw q t, γ^d) ≤ exp(-t) W₂(q, γ^d)` (`main.tex:182`).
* `Papers.arxiv_2412_19114.toReal_wassersteinEDist_ouForwardLaw_stdGaussian_le_klDiv`:
  Talagrand + OU bound `W₂(q_T, γ^d) ≤ exp(-T) √(2 KL(q ‖ γ^d))` (`main.tex:187`).
* `Papers.arxiv_2412_19114.klDiv_ouForwardLaw_stdGaussian_le_klDiv`:
  OU KL contraction `KL(q_T ‖ γ^d) ≤ (exp(-2 T) / (1 - exp(-2 T))) * KL(q ‖ γ^d)` (`0 < T`).
* `Papers.arxiv_2412_19114.half_tvDist_ouForwardLaw_stdGaussian_le`:
  unconditional TV initialization bound `tvDist q_T γ^d / 2 ≤ exp(-T) √(KL(q ‖ γ^d))`
  (`main.tex:194`).
* `Papers.arxiv_2412_19114.sgm_half_tvDist_bound`: unconditional combined SGM TV error bound
  (`main.tex:201-203`).

## Source correspondence

* `main.tex:107-122` (Section 1.1.3): TVD and `W₂` distances.
* `main.tex:133-177` (Section 1.2): DPI + Pinsker + Discrete Girsanov score-estimation bound.
* `main.tex:179-203` (Section 1.2): forward OU exponential contraction, Talagrand inequality, and
  overall `TV(P_T, Q_T)` error bound.

## Formalization Notes

* `main.tex:191` writes `TV(q, p_T) ≤ W_2(q, p_T)` without regularity assumptions on `q, p_T`
  (false in general, e.g. for Dirac masses `δ₀` and `δ_{1/2}`; see `Errata.lean`). Nevertheless,
  the initialization TV bound (`main.tex:194`) and overall SGM bound (`main.tex:201-203`) hold
  unconditionally for all `q` with `klDiv q γ^d ≠ ∞` and all `T ≥ 0` via Pinsker's inequality,
  OU data processing (for small `T`), and OU Gaussian-kernel KL convexity + Talagrand's inequality
  (for larger `T`), without needing any `TV ≤ W₂` assumption.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_19114

section TVDecompositionAndPinsker

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **TVD Triangle + Data Processing Inequality Decomposition** (`main.tex:136-141`):
for any two initial probability measures `μ, ν`, a Markov kernel `κ`, and any target kernel
`η`, `tvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ tvDist μ ν + tvDist (κ ∘ₘ ν) (η ∘ₘ ν)`.
In the paper's notation (`μ = γ^d`, `ν = q_T`, `κ = P_T^{·}`, `η = Q_T^{←}`),
`TV(P_T, Q_T) ≤ TV(γ^d, q_T) + TV(P_T^{q_T}, Q_T^{←})`. -/
theorem tvDist_comp_triangle_le (κ η : Kernel α β) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ tvDist μ ν + tvDist (κ ∘ₘ ν) (η ∘ₘ ν) := by
  calc
    tvDist (κ ∘ₘ μ) (η ∘ₘ ν)
        ≤ tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) + tvDist (κ ∘ₘ ν) (η ∘ₘ ν) := tvDist_triangle _ _ _
    _ ≤ tvDist μ ν + tvDist (κ ∘ₘ ν) (η ∘ₘ ν) := by
          gcongr
          exact tvDist_comp_le κ (by simp)

/-- **Pinsker's Inequality in Paper Convention** (`main.tex:145-146`): Mathlib's `tvDist μ ν` is
`‖μ - ν‖_TV = 2 * sup_A |μ(A) - ν(A)|`, so the paper's normalized total variation
`TV(μ, ν) = (1/2) * tvDist μ ν` satisfies `(tvDist μ ν / 2)² ≤ (klDiv μ ν).toReal / 2`. -/
theorem half_tvDist_sq_le_half_toReal_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    (tvDist μ ν / 2) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
  have hpinsk := tvDist_le_sqrt_two_mul_toReal_klDiv (μ := μ) (ν := ν) hfin
  have hsq : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    have hnn : 0 ≤ tvDist μ ν := tvDist_nonneg
    calc
      tvDist μ ν ^ 2 ≤ (Real.sqrt (2 * (klDiv μ ν).toReal)) ^ 2 := by
        exact pow_le_pow_left₀ hnn hpinsk 2
      _ = 2 * (klDiv μ ν).toReal := Real.sq_sqrt (by positivity)
  linarith

variable {d : ℕ}

/-- **Score Estimation Error Bound via Pinsker + Discrete Girsanov** (`main.tex:161-177`):
for two `N`-step Euler–Maruyama drift sequences `b, b'` starting from the same initial
distribution `μ₀`, if the stepwise `L²` drift discrepancy under `emPathLaw μ₀ b h N` is at most
`ε²`, then the normalized total variation distance between the terminal distributions satisfies
`tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2 ≤ √((N * h / 8) * ε²)`. -/
theorem half_tvDist_emIterKernel_le_of_step_mse
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h ε : ℝ} (hh : 0 < h) (N : ℕ)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
      (emPathLaw μ₀ b h N))
    (hmse : ∀ k : Fin N,
      ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) ≤ ε ^ 2) :
    tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2 ≤
      Real.sqrt (((N : ℝ) * h / 8) * ε ^ 2) := by
  have := isMarkovKernel_emIterKernel hb h N
  have := isMarkovKernel_emIterKernel hb' h N
  have hkl := klDiv_emIterKernel_le_of_step_mse hb hb' hh N hint hmse
  have hfin : klDiv (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀)).toReal ≤
      ((N : ℝ) * h / 4) * ε ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hpinsk := half_tvDist_sq_le_half_toReal_klDiv
    (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) hfin
  have hsq : (tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2) ^ 2 ≤
      ((N : ℝ) * h / 8) * ε ^ 2 := by
    linarith
  have hnn : 0 ≤ tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2 :=
    div_nonneg tvDist_nonneg (by norm_num)
  calc
    tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2
        = Real.sqrt ((tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) / 2) ^ 2) :=
          (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (((N : ℝ) * h / 8) * ε ^ 2) := Real.sqrt_le_sqrt hsq

/-- Unnormalized Mathlib `tvDist` form of `half_tvDist_emIterKernel_le_of_step_mse`. -/
theorem tvDist_emIterKernel_le_of_step_mse
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h ε : ℝ} (hh : 0 < h) (N : ℕ)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
      (emPathLaw μ₀ b h N))
    (hmse : ∀ k : Fin N,
      ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) ≤ ε ^ 2) :
    tvDist (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) ≤
      2 * Real.sqrt (((N : ℝ) * h / 8) * ε ^ 2) := by
  linarith [half_tvDist_emIterKernel_le_of_step_mse hb hb' hh N hint hmse]

end TVDecompositionAndPinsker

section OrnsteinUhlenbeckContraction

variable {d : ℕ}

private lemma ouForwardLaw_eq_prod_map {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (t : ℝ) :
    ouForwardLaw ρ t =
      (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2
  have hf : Measurable f := by fun_prop
  rw [ouForwardLaw_def, ouForwardKernel_def, ← Measure.map_comp ρ _ hf]
  have hprod : (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) γ) ∘ₘ ρ = ρ.prod γ := by
    rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  exact congrArg (Measure.map f) hprod

/-- **Stationarity of the Standard Isotropic Gaussian under the Forward OU Process**
(`main.tex:179`): for every `t ≥ 0`, `ouForwardKernel t ∘ₘ stdGaussian = stdGaussian`. -/
theorem ouForwardKernel_comp_stdGaussian {t : ℝ} (ht : 0 ≤ t) :
    ouForwardKernel t ∘ₘ (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnonneg : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.mpr hexp
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let c₁ : ℝ := Real.exp (-t)
  let c₂ : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hlaw : ouForwardKernel t ∘ₘ γ =
      ((γ.map (c₁ • ·)).prod (γ.map (c₂ • ·))).map (fun p ↦ p.1 + p.2) := by
    have hcomp := ouForwardLaw_eq_prod_map γ t
    rw [ouForwardLaw_def] at hcomp
    rw [hcomp, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hlaw]
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul, charFun_map_smul,
    charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hsum : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    dsimp only [c₁, c₂]
    rw [Real.sq_sqrt hnonneg, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (-t) = -2 * t := by ring
    rw [this]
    ring
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
  push_cast
  have hcast : (↑c₁ : ℂ) ^ 2 + (↑c₂ : ℂ) ^ 2 = 1 := by exact_mod_cast hsum
  have hsq₁ : (↑|c₁| : ℂ) ^ 2 = (↑c₁ : ℂ) ^ 2 := by exact_mod_cast sq_abs c₁
  have hsq₂ : (↑|c₂| : ℂ) ^ 2 = (↑c₂ : ℂ) ^ 2 := by exact_mod_cast sq_abs c₂
  calc
    -(↑|c₁| * ↑‖u‖) ^ 2 / 2 + -(↑|c₂| * ↑‖u‖) ^ 2 / 2
        = -(((↑|c₁| : ℂ) ^ 2 + (↑|c₂| : ℂ) ^ 2) * (↑‖u‖ : ℂ) ^ 2) / 2 := by ring
    _ = -(((↑c₁ : ℂ) ^ 2 + (↑c₂ : ℂ) ^ 2) * (↑‖u‖ : ℂ) ^ 2) / 2 := by rw [hsq₁, hsq₂]
    _ = -(↑‖u‖ ^ 2) / 2 := by rw [hcast, one_mul]

/-- **Exponential `W₂` Contraction of the Forward Ornstein–Uhlenbeck Process** (`main.tex:182`):
for any two Borel probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)` and `t : ℝ`,
`TauCeti.wassersteinEDist 2 (ouForwardLaw μ t) (ouForwardLaw ν t) ≤`
`ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 μ ν`. -/
theorem wassersteinEDist_ouForwardLaw_le
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    TauCeti.wassersteinEDist 2 (ouForwardLaw μ t) (ouForwardLaw ν t) ≤
      ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 μ ν := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let σ : ℝ := Real.exp t * Real.sqrt (1 - Real.exp (-2 * t))
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + σ • p.2
  have hg : Measurable g := by fun_prop
  have hscale : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)), [IsProbabilityMeasure ρ] →
      ouForwardLaw ρ t = ((ρ.prod γ).map g).map (fun x ↦ Real.exp (-t) • x) := by
    intro ρ hρ
    rw [ouForwardLaw_eq_prod_map ρ t, Measure.map_map (by fun_prop) hg]
    refine congrArg (fun φ ↦ (ρ.prod γ).map φ) ?_
    funext p
    dsimp only [Function.comp_apply, g, σ]
    rw [smul_add, smul_smul, show Real.exp (-t) * (Real.exp t * Real.sqrt (1 - Real.exp (-2 * t))) =
      (Real.exp (-t) * Real.exp t) * Real.sqrt (1 - Real.exp (-2 * t)) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hscale μ, hscale ν]
  let K : ℝ≥0 := ⟨Real.exp (-t), (Real.exp_pos (-t)).le⟩
  have hlip_scale : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t) • x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [K, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    rfl
  have hlip_g : ∀ z : EuclideanSpace ℝ (Fin d), LipschitzWith 1 (fun x ↦ g (x, z)) := by
    intro z
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp [g, dist_eq_norm]
  have hstep₁ :
      TauCeti.wassersteinEDist 2 (((μ.prod γ).map g).map (fun x ↦ Real.exp (-t) • x))
          (((ν.prod γ).map g).map (fun x ↦ Real.exp (-t) • x)) ≤
        (K : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ((μ.prod γ).map g) ((ν.prod γ).map g) :=
    TauCeti.wassersteinEDist_map_le_mul measurable_edist (by fun_prop) hlip_scale
      ((μ.prod γ).map g) ((ν.prod γ).map g)
  have hstep₂ :
      TauCeti.wassersteinEDist 2 ((μ.prod γ).map g) ((ν.prod γ).map g) ≤
        TauCeti.wassersteinEDist 2 μ ν :=
    TauCeti.wassersteinEDist_map_prod_le measurable_edist measurable_edist hg hlip_g μ ν γ
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
    rw [ENNReal.ofReal]
    congr 1
    exact (Real.toNNReal_of_nonneg (Real.exp_pos (-t)).le).symm
  calc
    TauCeti.wassersteinEDist 2 (((μ.prod γ).map g).map (fun x ↦ Real.exp (-t) • x))
        (((ν.prod γ).map g).map (fun x ↦ Real.exp (-t) • x))
        ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ((μ.prod γ).map g) ((ν.prod γ).map g) := hstep₁
    _ ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ ν := by gcongr
    _ = ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 μ ν := by rw [hK]

/-- **Exponential `W₂` Convergence to the Standard Gaussian** (`main.tex:182`):
`TauCeti.wassersteinEDist 2 (ouForwardLaw q t) (stdGaussian _) ≤`
`ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 q (stdGaussian _)`. -/
theorem wassersteinEDist_ouForwardLaw_stdGaussian_le
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (ouForwardLaw q t) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Real.exp (-t)) *
        TauCeti.wassersteinEDist 2 q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  conv_lhs =>
    rw [← ouForwardKernel_comp_stdGaussian (d := d) ht, ← ouForwardLaw_def]
  exact wassersteinEDist_ouForwardLaw_le q (stdGaussian (EuclideanSpace ℝ (Fin d))) t

/-- **Talagrand + OU Initialization `W₂` Bound** (`main.tex:187`): combining `W₂` exponential
contraction with Talagrand's quadratic transportation-entropy inequality
`W₂(q, γ^d)² ≤ 2 * KL(q ‖ γ^d)` yields
`W₂(q_T, γ^d) ≤ exp(-T) * √(2 * KL(q ‖ γ^d))` (expressed via squares in `ℝ≥0∞` or reals when
`klDiv q (stdGaussian _) ≠ ∞`). -/
theorem wassersteinEDist_ouForwardLaw_stdGaussian_sq_le_klDiv
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {T : ℝ} (hT : 0 ≤ T) :
    TauCeti.wassersteinEDist 2 (ouForwardLaw q T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (-2 * T)) *
        klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcontr := wassersteinEDist_ouForwardLaw_stdGaussian_le q hT
  have htal := wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian q
  have hsq : TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
      (ENNReal.ofReal (Real.exp (-T)) *
        TauCeti.wassersteinEDist 2 q (stdGaussian (EuclideanSpace ℝ (Fin d)))) ^ 2 :=
    pow_le_pow_left' hcontr 2
  calc
    TauCeti.wassersteinEDist 2 (ouForwardLaw q T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2
        ≤ (ENNReal.ofReal (Real.exp (-T))) ^ 2 *
            TauCeti.wassersteinEDist 2 q (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 := by
          simpa [mul_pow] using hsq
    _ ≤ (ENNReal.ofReal (Real.exp (-T))) ^ 2 *
            (2 * klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
          gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-2 * T)) *
            klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos (-T)).le, ← Real.exp_nat_mul,
            show (2 : ℕ) * (-T) = -2 * T by ring, ← mul_assoc]
          congr 1
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Real-valued version of `wassersteinEDist_ouForwardLaw_stdGaussian_sq_le_klDiv` when
`klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞` (`main.tex:187`). -/
theorem toReal_wassersteinEDist_ouForwardLaw_stdGaussian_le_klDiv
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {T : ℝ} (hT : 0 ≤ T) (hkl : klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    (TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ≤
      Real.exp (-T) *
        Real.sqrt (2 * (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal) := by
  have hsq := wassersteinEDist_ouForwardLaw_stdGaussian_sq_le_klDiv q hT
  have hfin_lhs : TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    intro htop
    have hpow_top : (TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2) = ⊤ := by
      rw [htop]
      simp
    rw [hpow_top, top_le_iff] at hsq
    exact absurd hsq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl)
  have hreal_sq : (TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ^ 2 ≤
      (2 * Real.exp (-2 * T)) *
        (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
    have hmono := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl) hsq
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmono
  have hnn : 0 ≤ (TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := ENNReal.toReal_nonneg
  calc
    (TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal
        = Real.sqrt ((TauCeti.wassersteinEDist 2 (ouForwardLaw q T)
            (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((2 * Real.exp (-2 * T)) *
          (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal) :=
        Real.sqrt_le_sqrt hreal_sq
    _ = Real.exp (-T) *
          Real.sqrt (2 * (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal) := by
        have hfac : (2 * Real.exp (-2 * T)) *
            (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal =
            (Real.exp (-T)) ^ 2 *
              (2 * (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal) := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * (-T) = -2 * T := by ring
          rw [this]
          ring
        rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- **One-step Gaussian KL Divergence for the Forward OU Kernel**: for `0 < t`, the KL
divergence between `ouForwardKernel t x` and `ouForwardKernel t y` equals
`ENNReal.ofReal ((exp (-2 * t) / (2 * (1 - exp (-2 * t)))) * ‖x - y‖ ^ 2)`. -/
theorem klDiv_ouForwardKernel {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    klDiv (ouForwardKernel t x) (ouForwardKernel t y) =
      ENNReal.ofReal ((Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) * ‖x - y‖ ^ 2) := by
  rw [ouForwardKernel_apply_eq_multivariateGaussian ht.le x,
    ouForwardKernel_apply_eq_multivariateGaussian ht.le y]
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv : 0 < 1 - Real.exp (-2 * t) := sub_pos.mpr hexp_lt
  have hcov : ((1 - Real.exp (-2 * t)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hv
  rw [klDiv_multivariateGaussian_same_cov _ _ hcov]
  have hinv : ((1 - Real.exp (-2 * t)) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (1 - Real.exp (-2 * t))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have hsm : ((1 - Real.exp (-2 * t)) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((1 - Real.exp (-2 * t))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul, mul_one]
    exact congrFun (congrFun (Matrix.inv_eq_right_inv hsm) i) j
  rw [hinv]
  have hdiff : Real.exp (-t) • y - Real.exp (-t) • x = -(Real.exp (-t) • (x - y)) := by
    rw [smul_sub]
    abel
  have hlin : ∀ w : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin
        ((1 - Real.exp (-2 * t))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) w =
      (1 - Real.exp (-2 * t))⁻¹ • w := by
    intro w
    ext i
    simp
  rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg, hlin, inner_smul_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq]
  have hexp_sq : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]
    ring_nf
  congr 1
  calc
    2⁻¹ * ((1 - Real.exp (-2 * t))⁻¹ * (Real.exp (-t) * (Real.exp (-t) * ‖x - y‖ ^ 2)))
        = (Real.exp (-t) * Real.exp (-t)) / (2 * (1 - Real.exp (-2 * t))) * ‖x - y‖ ^ 2 := by
          field_simp [hv.ne']
    _ = Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t))) * ‖x - y‖ ^ 2 := by
          rw [hexp_sq]

private lemma comp_comap_eq_comp_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel β γ) (f : α → β) (hf : Measurable f) (μ : Measure α) :
    (κ.comap f hf) ∘ₘ μ = κ ∘ₘ (μ.map f) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe κ hs) hf]
  rfl

/-- **OU KL-to-`W₂²` Regularization Bound**: for `0 < t`,
`KL(ouForwardLaw q t ‖ γ^d) ≤ (exp (-2 * t) / (2 * (1 - exp (-2 * t)))) * W₂(q, γ^d)²`. -/
theorem klDiv_ouForwardLaw_stdGaussian_le_wassersteinEDist
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {t : ℝ} (ht : 0 < t) :
    klDiv (ouForwardLaw q t) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
        TauCeti.wassersteinEDist 2 q (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let c : ℝ := Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos (Real.exp_pos _) (mul_pos two_pos (sub_pos.mpr hexp_lt))
  have hc_ne_zero : ENNReal.ofReal c ≠ 0 := by simp [hc_pos]
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle_cost :
      klDiv (ouForwardLaw q t) γ ≤
        TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal c * edist z.1 z.2 ^ (2 : ℝ)) q γ := by
    refine TauCeti.le_transportCost fun ρ hρ ↦ ?_
    have : IsProbabilityMeasure ρ :=
      ⟨by simpa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ] using
        congrArg (· Set.univ) hρ.fst_eq⟩
    let κ : Kernel (E × E) E := (ouForwardKernel t).comap Prod.fst measurable_fst
    let η : Kernel (E × E) E := (ouForwardKernel t).comap Prod.snd measurable_snd
    have hκ : κ ∘ₘ ρ = ouForwardLaw q t := by
      rw [comp_comap_eq_comp_map (ouForwardKernel t) Prod.fst measurable_fst ρ]
      change ouForwardKernel t ∘ₘ ρ.fst = ouForwardLaw q t
      rw [hρ.fst_eq, ouForwardLaw_def]
    have hη : η ∘ₘ ρ = γ := by
      rw [comp_comap_eq_comp_map (ouForwardKernel t) Prod.snd measurable_snd ρ]
      change ouForwardKernel t ∘ₘ ρ.snd = γ
      rw [hρ.snd_eq]
      exact ouForwardKernel_comp_stdGaussian ht.le
    calc
      klDiv (ouForwardLaw q t) γ
          = klDiv (κ ∘ₘ ρ) (η ∘ₘ ρ) := by rw [hκ, hη]
      _ ≤ ∫⁻ z, klDiv (κ z) (η z) ∂ρ := klDiv_comp_same_le_lintegral
      _ = ∫⁻ z, ENNReal.ofReal c * edist z.1 z.2 ^ (2 : ℝ) ∂ρ := by
          refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
          change klDiv (ouForwardKernel t z.1) (ouForwardKernel t z.2) =
            ENNReal.ofReal c * edist z.1 z.2 ^ (2 : ℝ)
          rw [klDiv_ouForwardKernel ht z.1 z.2]
          have hed : edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
            rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [hed, ← ENNReal.ofReal_mul hc_pos.le]
  calc
    klDiv (ouForwardLaw q t) γ
        ≤ TauCeti.transportCost
            (fun z : E × E ↦ ENNReal.ofReal c * edist z.1 z.2 ^ (2 : ℝ)) q γ := hle_cost
    _ = ENNReal.ofReal c *
          TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) q γ :=
        TauCeti.transportCost_const_mul (a := ENNReal.ofReal c)
          (c := fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) (μ := q) (ν := γ) hc_ne_zero hc_ne_top
    _ = ENNReal.ofReal c * TauCeti.wassersteinEDist 2 q γ ^ (2 : ℝ) := by
        have hrpow := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := E) (p := 2)
          measurable_edist (by norm_num) (by norm_num) q γ
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2] at hrpow
        rw [hrpow]
    _ = ENNReal.ofReal c * TauCeti.wassersteinEDist 2 q γ ^ 2 := by
        rw [ENNReal.rpow_two]

/-- **OU Entropy Contraction via Coupling Convexity and Talagrand's Inequality**:
for `0 < t`, `KL(ouForwardLaw q t ‖ γ^d) ≤ (exp (-2 * t) / (1 - exp (-2 * t))) * KL(q ‖ γ^d)`. -/
theorem klDiv_ouForwardLaw_stdGaussian_le_klDiv
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {t : ℝ} (ht : 0 < t) :
    klDiv (ouForwardLaw q t) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) *
        klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h1 := klDiv_ouForwardLaw_stdGaussian_le_wassersteinEDist q ht
  have htal := wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian q
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-2 * t) := sub_pos.mpr hexp_lt
  calc
    klDiv (ouForwardLaw q t) (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
            TauCeti.wassersteinEDist 2 q (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 := h1
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
            (2 * klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by gcongr
    _ = (ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) * ENNReal.ofReal 2) *
            klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [mul_assoc]
          congr 2
          norm_num
    _ = ENNReal.ofReal (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) *
            klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp [hden.ne']

/-- **OU Entropy Data-Processing Contraction**: for `0 ≤ t`,
`KL(ouForwardLaw q t ‖ γ^d) ≤ KL(q ‖ γ^d)`. -/
theorem klDiv_ouForwardLaw_stdGaussian_le_klDiv_dpi
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {t : ℝ} (ht : 0 ≤ t) :
    klDiv (ouForwardLaw q t) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [ouForwardLaw_def]
  conv_lhs =>
    arg 2
    rw [← ouForwardKernel_comp_stdGaussian (d := d) ht]
  have hcomp := klDiv_comp_le_klDiv_add_lintegral (μ := q)
    (ν := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (κ := ouForwardKernel (d := d) t) (η := ouForwardKernel (d := d) t)
  simpa using hcomp

/-- **Unconditional OU Initialization Total Variation Bound** (`main.tex:194`): for any
probability measure `q` with finite `KL(q ‖ γ^d)` and any `T ≥ 0`,
`tvDist (ouForwardLaw q T) (stdGaussian _) / 2 ≤ exp (-T) * √((klDiv q (stdGaussian _)).toReal)`.
For `T ≤ (1 / 2) * log 2` this follows from Pinsker + OU data processing; for `T > (1 / 2) * log 2`
it follows from Pinsker + OU KL contraction (`klDiv_ouForwardLaw_stdGaussian_le_klDiv`). -/
theorem half_tvDist_ouForwardLaw_stdGaussian_le
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {T : ℝ} (hT : 0 ≤ T)
    (hkl : klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    tvDist (ouForwardLaw q T) (stdGaussian (EuclideanSpace ℝ (Fin d))) / 2 ≤
      Real.exp (-T) * Real.sqrt (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  have hnn : 0 ≤ tvDist (ouForwardLaw q T) γ / 2 := div_nonneg tvDist_nonneg (by norm_num)
  have hexp_sq : Real.exp (-2 * T) = Real.exp (-T) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : (tvDist (ouForwardLaw q T) γ / 2) ^ 2 ≤
      Real.exp (-T) ^ 2 * (klDiv q γ).toReal := by
    by_cases hT_small : T ≤ (1 / 2) * Real.log 2
    · have hdpi := klDiv_ouForwardLaw_stdGaussian_le_klDiv_dpi q hT
      have hfin : klDiv (ouForwardLaw q T) γ ≠ ∞ := ne_top_of_le_ne_top hkl hdpi
      have hpinsk := half_tvDist_sq_le_half_toReal_klDiv (ouForwardLaw q T) γ hfin
      have htoReal : (klDiv (ouForwardLaw q T) γ).toReal ≤ (klDiv q γ).toReal :=
        ENNReal.toReal_mono hkl hdpi
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-T) ^ 2 := by
        rw [← hexp_sq]
        calc
          (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos]
            norm_num
          _ ≤ Real.exp (-2 * T) := Real.exp_le_exp.mpr (by linarith)
      calc
        (tvDist (ouForwardLaw q T) γ / 2) ^ 2
            ≤ (klDiv (ouForwardLaw q T) γ).toReal / 2 := hpinsk
        _ ≤ (1 / 2 : ℝ) * (klDiv q γ).toReal := by linarith
        _ ≤ Real.exp (-T) ^ 2 * (klDiv q γ).toReal :=
            mul_le_mul_of_nonneg_right hhalf_le ENNReal.toReal_nonneg
    · have hT_gt : (1 / 2) * Real.log 2 < T := lt_of_not_ge hT_small
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hT_pos : 0 < T := by linarith
      have hkl_ou := klDiv_ouForwardLaw_stdGaussian_le_klDiv q hT_pos
      have hfin : klDiv (ouForwardLaw q T) γ ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl) hkl_ou
      have hpinsk := half_tvDist_sq_le_half_toReal_klDiv (ouForwardLaw q T) γ hfin
      have hexp_lt_half : Real.exp (-2 * T) < 1 / 2 := by
        calc
          Real.exp (-2 * T) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
          _ = 1 / 2 := by
            rw [Real.exp_neg, Real.exp_log two_pos]
            norm_num
      have hden_pos : 0 < 1 - Real.exp (-2 * T) := by linarith
      have hcoef_nonneg : 0 ≤ Real.exp (-2 * T) / (1 - Real.exp (-2 * T)) :=
        div_nonneg (Real.exp_pos _).le hden_pos.le
      have htoReal : (klDiv (ouForwardLaw q T) γ).toReal ≤
          (Real.exp (-2 * T) / (1 - Real.exp (-2 * T))) * (klDiv q γ).toReal := by
        have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl) hkl_ou
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef_nonneg] at hm
      have hfactor_le : Real.exp (-2 * T) / (1 - Real.exp (-2 * T)) / 2 ≤ Real.exp (-T) ^ 2 := by
        rw [← hexp_sq, div_div]
        have hden_ge_one : 1 ≤ (1 - Real.exp (-2 * T)) * 2 := by linarith
        exact div_le_self (Real.exp_pos _).le hden_ge_one
      calc
        (tvDist (ouForwardLaw q T) γ / 2) ^ 2
            ≤ (klDiv (ouForwardLaw q T) γ).toReal / 2 := hpinsk
        _ ≤ ((Real.exp (-2 * T) / (1 - Real.exp (-2 * T))) * (klDiv q γ).toReal) / 2 := by
            linarith
        _ = (Real.exp (-2 * T) / (1 - Real.exp (-2 * T)) / 2) * (klDiv q γ).toReal := by ring
        _ ≤ Real.exp (-T) ^ 2 * (klDiv q γ).toReal :=
            mul_le_mul_of_nonneg_right hfactor_le ENNReal.toReal_nonneg
  calc
    tvDist (ouForwardLaw q T) γ / 2
        = Real.sqrt ((tvDist (ouForwardLaw q T) γ / 2) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (Real.exp (-T) ^ 2 * (klDiv q γ).toReal) := Real.sqrt_le_sqrt hsq
    _ = Real.exp (-T) * Real.sqrt (klDiv q γ).toReal := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

end OrnsteinUhlenbeckContraction

section OverallSGMBound

variable {d : ℕ}

/-- **Overall SGM Total Variation Error Bound** (`main.tex:201-203`): combining the DPI/triangle
decomposition (`tvDist_comp_triangle_le`), Pinsker + Discrete Girsanov score-estimation bound
(`half_tvDist_emIterKernel_le_of_step_mse`), and the unconditional OU initialization bound
(`half_tvDist_ouForwardLaw_stdGaussian_le`), the normalized total variation distance between the
SGM sample law `emIterKernel b_est h N ∘ₘ γ^d` and the true reverse discrete process
`emIterKernel b_true h N ∘ₘ (ouForwardLaw q T)` is bounded unconditionally by
`exp (-T) * √(KL(q ‖ γ^d)) + √((N * h / 8) * ε²)`. -/
theorem sgm_half_tvDist_bound
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q]
    {b_true b_est : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_true : ∀ k, Measurable (b_true k)) (hb_est : ∀ k, Measurable (b_est k))
    {h T ε : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (N : ℕ)
    (hkl : klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦
      ‖b_true k (ω k.castSucc) - b_est k (ω k.castSucc)‖ ^ 2)
      (emPathLaw (ouForwardLaw q T) b_true h N))
    (hmse : ∀ k : Fin N,
      ∫ ω, ‖b_true k (ω k.castSucc) - b_est k (ω k.castSucc)‖ ^ 2
        ∂(emPathLaw (ouForwardLaw q T) b_true h N) ≤ ε ^ 2) :
    tvDist (emIterKernel b_est h N ∘ₘ stdGaussian (EuclideanSpace ℝ (Fin d)))
        (emIterKernel b_true h N ∘ₘ ouForwardLaw q T) / 2 ≤
      Real.exp (-T) * Real.sqrt (klDiv q (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal +
        Real.sqrt (((N : ℝ) * h / 8) * ε ^ 2) := by
  have := isMarkovKernel_emIterKernel hb_est h N
  have := isMarkovKernel_emIterKernel hb_true h N
  have htri := tvDist_comp_triangle_le (emIterKernel b_est h N) (emIterKernel b_true h N)
    (stdGaussian (EuclideanSpace ℝ (Fin d))) (ouForwardLaw q T)
  have hscore := half_tvDist_emIterKernel_le_of_step_mse hb_true hb_est hh N hint hmse
  rw [tvDist_comm (emIterKernel b_true h N ∘ₘ ouForwardLaw q T)] at hscore
  have hinit := half_tvDist_ouForwardLaw_stdGaussian_le q hT hkl
  rw [tvDist_comm] at hinit
  linarith

end OverallSGMBound

end Papers.arxiv_2412_19114

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457, https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.Defs
public import PaperLib.Probability.StochasticDifferentialEquation.OneSidedSDE
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Strong Existence, Pathwise Uniqueness, and $L^p$ Moments for Radial Dunkl SDEs

This module formalizes Section 2.3 (Theorem 1 / `Thm_1`) of Do, Ngo, and Taguchi,
*Strong solution and approximation of time-dependent radial Dunkl processes with multiplicative
noise* (`arXiv:2410.10457`).

## Main Definitions

- `IsTruncatedRadialDunklSolution`: strong solution of the $\varepsilon$-truncated radial Dunkl
  SDE \eqref{SDE_app}.
- `lyapunovFun`: the Lyapunov function
  $f(x) = |R_+| |x|^2 - \sum_{\alpha \in R_+} \log \langle \alpha, x \rangle$.

## Main Results

- `exists_truncatedRadialDunklSolution` and `truncatedRadialDunklSolution_unique`: strong existence
  and pathwise uniqueness of \eqref{SDE_app} for each $\varepsilon > 0$.
- `truncatedRadialDunkl_moment_uniform`: uniform-in-$\varepsilon$ $L^p$ running-supremum moment
  bound \eqref{moment_0}.
- `neg_log_inner_le_lyapunovFun`: lower bound \eqref{Lyapunov_0} relating
  $-\log \langle \beta, x \rangle$ to `lyapunovFun Rpos x`.
- `radialDunkl_unique`: pathwise uniqueness for `IsRadialDunklSolution`.
- `radialDunkl_moment_bound`: $L^p$ running-supremum moment integrability \eqref{moment_1}.
- `theorem_Thm_1`: Theorem 1 (`Thm_1`) of `arXiv:2410.10457` (strong $\mathbb{W}$-valued
  existence, pathwise uniqueness, and finite $L^p$ running-supremum moments).
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory EuclideanRootSystem Filter Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

private lemma clipTime_eq_ite (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    clipTime T σ = fun s x ↦ if s ≤ T then σ s x else 0 := by
  ext s x i j
  by_cases hs : s ≤ T
  · rw [clipTime_of_le hs, ite_eq_left hs]
  · rw [clipTime_of_gt (lt_of_not_ge hs), ite_eq_right hs]

private lemma measurable_clipTime {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (i : Fin d) (j : Fin r) :
    Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ clipTime T σ p.1 p.2 i j) := by
  have heq : (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ clipTime T σ p.1 p.2 i j) =
      fun p ↦ if p.1 ≤ T then σ p.1 p.2 i j else 0 := by
    ext p; rw [clipTime_eq_ite]; by_cases h : p.1 ≤ T <;> simp [h]
  rw [heq]
  exact Measurable.ite ((measurableSet_Iic (a := T)).preimage measurable_fst)
    (hA.sigma_meas i j) measurable_const

private lemma norm_matrixCol_le_frobNorm (A : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    ‖matrixCol A j‖ ≤ frobNorm A := by
  have hsq : ‖matrixCol A j‖ ^ 2 ≤ frobNorm A ^ 2 := by
    rw [← sum_norm_sq_matrixCol]
    exact Finset.single_le_sum (f := fun l : Fin r ↦ ‖matrixCol A l‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] using
    Real.sqrt_le_sqrt hsq

private lemma sum_inner_matrixCol_eq {v : EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin r) ℝ} (j : Fin r) :
    ∑ i : Fin d, v.ofLp i * A i j = ⟪v, matrixCol A j⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [matrixCol_apply, mul_comm]

private lemma oneSidedLipschitz_b_add_fKEps {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ 0, ∀ s ≤ T, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ⟪x - y, (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y)⟫_ℝ ≤ L * ‖x - y‖ ^ 2 ∧
        frobNorm (clipTime T σ s x - clipTime T σ s y) ≤ L * ‖x - y‖ := by
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  refine ⟨max Lb Lσ, le_max_of_le_left hLb_nn, fun s hs x _ y _ ↦ ⟨?_, ?_⟩⟩
  · have hsplit : (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y) =
        (b s x - b s y) + (fKEps Rpos k ε s x - fKEps Rpos k ε s y) := by abel
    rw [hsplit, inner_add_right]
    have h1 : ⟪x - y, b s x - b s y⟫_ℝ ≤ Lb * ‖x - y‖ ^ 2 := by
      calc ⟪x - y, b s x - b s y⟫_ℝ
          ≤ ‖x - y‖ * ‖b s x - b s y‖ := real_inner_le_norm _ _
        _ ≤ ‖x - y‖ * (Lb * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLb s hs x y) (norm_nonneg _)
        _ = Lb * ‖x - y‖ ^ 2 := by ring
    have h2 := inner_sub_fKEps_nonpos hA hε hs x y
    have h3 : Lb * ‖x - y‖ ^ 2 ≤ max Lb Lσ * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  · rw [clipTime_of_le hs, clipTime_of_le hs]
    exact (hLσ s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-! ### Section 1: Truncated Radial Dunkl SDE \eqref{SDE_app} and Uniform $L^p$ Moments -/

/-- Definition of a strong solution of the $\varepsilon$-truncated radial Dunkl SDE \eqref{SDE_app}
on `[0, T]` with deterministic initial condition `ξ`. -/
def IsTruncatedRadialDunklSolution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMultiBrownianSDESolution hB T (fun t x ↦ b t x + fKEps Rpos k ε t x) (clipTime T σ)
    (fun _ ↦ ξ) Xε

/-- Unfolding characterization of `IsTruncatedRadialDunklSolution`. -/
lemma isTruncatedRadialDunklSolution_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε ↔
      IsMultiBrownianSDESolution hB T (fun t x ↦ b t x + fKEps Rpos k ε t x) (clipTime T σ)
        (fun _ ↦ ξ) Xε := by rfl

/-- Strong existence for the $\varepsilon$-truncated radial Dunkl SDE \eqref{SDE_app} for any
$\varepsilon > 0$ under Assumption 1 (`Ass_1`). -/
theorem exists_truncatedRadialDunklSolution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε := by
  have := hB.isProbabilityMeasure
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.b_zero_bdd with ⟨Mb0, hMb0_nn, hMb0⟩
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  let Mf : ℝ := ε⁻¹ * ∑ α ∈ Rpos, kSup T k α * ‖α‖
  let C₀ : ℝ := max (Mb0 + Mf) Mσ
  let L : ℝ := max (Lb + LK Rpos T k * ε ^ (-2 : ℤ)) Lσ
  have hb_meas : Measurable (Function.uncurry fun t x ↦ b t x + fKEps Rpos k ε t x) :=
    hA.b_meas.add (measurable_fKEps hA.k_meas ε)
  have hb0 : ∀ s ≤ T, ‖b s 0 + fKEps Rpos k ε s 0‖ ≤ C₀ := fun s hs ↦
    ((norm_add_le _ _).trans (add_le_add (hMb0 s hs) (norm_fKEps_le hA hε hs 0))).trans
      (le_max_left _ _)
  have hb_lip : ∀ s ≤ T, ∀ x y,
      ‖(b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y)‖ ≤ L * ‖x - y‖ := by
    intro s hs x y
    rw [show (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y) =
        (b s x - b s y) + (fKEps Rpos k ε s x - fKEps Rpos k ε s y) by abel]
    calc ‖(b s x - b s y) + (fKEps Rpos k ε s x - fKEps Rpos k ε s y)‖
        ≤ ‖b s x - b s y‖ + ‖fKEps Rpos k ε s x - fKEps Rpos k ε s y‖ := norm_add_le _ _
      _ ≤ Lb * ‖x - y‖ + LK Rpos T k * ε ^ (-2 : ℤ) * ‖x - y‖ :=
          add_le_add (hLb s hs x y) (norm_fKEps_sub_le hA hε hs x y)
      _ = (Lb + LK Rpos T k * ε ^ (-2 : ℤ)) * ‖x - y‖ := by ring
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  obtain ⟨Xε, hXε, -, -⟩ := exists_isMultiBrownianSDESolution_of_lipschitz_on_Iic hB hc T
    (ξ := fun _ ↦ ξ) stronglyMeasurable_const (memLp_const ξ) hb_meas hA.sigma_meas
    (le_max_of_le_right hMσ_nn) (le_max_of_le_right hLσ_nn) hb0
    (fun s hs ↦ (hMσ s hs 0).trans (le_max_right _ _)) hb_lip
    (fun s hs x y ↦ (hLσ s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (norm_nonneg _)))
  exact ⟨Xε, by simpa only [isTruncatedRadialDunklSolution_iff, clipTime_eq_ite] using hXε⟩

/-- Pathwise uniqueness for the $\varepsilon$-truncated radial Dunkl SDE \eqref{SDE_app}. -/
theorem truncatedRadialDunklSolution_unique {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {ξ : EuclideanSpace ℝ (Fin d)} {Xε Yε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε)
    (hY : IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Yε) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Xε t ω = Yε t ω :=
  eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz hB hc
    (isTruncatedRadialDunklSolution_iff _ _ _ _ _ _ _ _ _ |>.mp hX)
    (isTruncatedRadialDunklSolution_iff _ _ _ _ _ _ _ _ _ |>.mp hY)
    (U := Set.univ) (.of_forall fun _ _ _ ↦ ⟨trivial, trivial⟩)
    (oneSidedLipschitz_b_add_fKEps hA hε)

/-- Uniform-in-$\varepsilon$ $L^p$ running-supremum moment bound \eqref{moment_0} for the
truncated radial Dunkl SDE \eqref{SDE_app}. -/
theorem truncatedRadialDunkl_moment_uniform {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p) :
    ∃ C ≥ 0, ∀ ε > 0, ∀ Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖Xε t ω‖) '' Set.Icc 0 T) ^ p) P ∧
        ∫ ω, sSup ((fun t ↦ ‖Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤ C := by
  rcases hA.b_linear_growth with ⟨Cb, hCb_nn, hCb⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  let K₁ : ℝ := Cb + ∑ α ∈ Rpos, kSup T k α
  obtain ⟨C, hC_nn, hC⟩ := exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth T hp
    (add_nonneg hCb_nn (Finset.sum_nonneg fun α _ ↦ kSup_nonneg T k α)) (by positivity : 0 ≤ 2 * Cb)
    hMσ_nn (norm_nonneg ξ)
  refine ⟨C, hC_nn, fun ε hε Xε hXε ↦ hC hB hc
    ((isTruncatedRadialDunklSolution_iff _ _ _ _ _ _ _ _ _).mp hXε) (fun s hs x ↦ ?_)
    (fun s hs x ↦ by rw [clipTime_of_le hs]; exact hMσ s hs x) (.of_forall fun _ ↦ le_rfl)⟩
  rw [inner_add_right]
  have h1 : ⟪x, b s x⟫_ℝ ≤ Cb + 2 * Cb * ‖x‖ ^ 2 := by
    have hcs : ⟪x, b s x⟫_ℝ ≤ ‖x‖ * ‖b s x‖ := real_inner_le_norm x (b s x)
    have hlin := mul_le_mul_of_nonneg_left (hCb s hs x) (norm_nonneg x)
    nlinarith [sq_nonneg (‖x‖ - 1)]
  linarith [inner_self_fKEps_le hA hε hs x]

/-! ### Section 2: Lyapunov Function, Pathwise Uniqueness, and $L^p$ Moments for \eqref{SDE_1} -/

/-- The Lyapunov function
$f(x) = |R_+| |x|^2 - \sum_{\alpha \in R_+} \log \langle \alpha, x \rangle$
used in the proof of Theorem 1 (`Thm_1`, Section 2.3). -/
noncomputable def lyapunovFun (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Rpos.card : ℝ) * ‖x‖ ^ 2 - ∑ α ∈ Rpos, Real.log ⟪α, x⟫_ℝ

/-- Definitional unfolding of `lyapunovFun`. -/
lemma lyapunovFun_def (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovFun Rpos x = (Rpos.card : ℝ) * ‖x‖ ^ 2 - ∑ α ∈ Rpos, Real.log ⟪α, x⟫_ℝ := by rfl

private lemma log_inner_le_norm_sq_add {α x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < ⟪α, x⟫_ℝ) :
    Real.log ⟪α, x⟫_ℝ ≤ ‖α‖ ^ 2 + ‖x‖ ^ 2 := by
  have h1 : Real.log ⟪α, x⟫_ℝ ≤ ⟪α, x⟫_ℝ - 1 := Real.log_le_sub_one_of_pos hpos
  have h2 : ⟪α, x⟫_ℝ ≤ ‖α‖ * ‖x‖ := real_inner_le_norm α x
  nlinarith [sq_nonneg (‖α‖ - ‖x‖), norm_nonneg α, norm_nonneg x]

/-- Estimate \eqref{Lyapunov_0} from Section 2.3: for any $x \in \mathbb{W}$ and $\beta \in R_+$,
$-\log \langle \beta, x \rangle \le f(x) + \sum_{\alpha \in R_+} |\alpha|^2$. -/
theorem neg_log_inner_le_lyapunovFun {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos)
    {β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ Rpos) :
    -Real.log ⟪β, x⟫_ℝ ≤ lyapunovFun Rpos x + ∑ α ∈ Rpos, ‖α‖ ^ 2 := by
  rw [lyapunovFun_def]
  have hsplit := (Finset.add_sum_erase Rpos (fun α ↦ Real.log ⟪α, x⟫_ℝ) hβ).symm
  have hsum : ∑ α ∈ Rpos.erase β, Real.log ⟪α, x⟫_ℝ ≤
      ∑ α ∈ Rpos.erase β, (‖α‖ ^ 2 + ‖x‖ ^ 2) :=
    Finset.sum_le_sum fun α hα ↦
      log_inner_le_norm_sq_add ((mem_openWeylChamber_iff.mp hx) α (Finset.mem_of_mem_erase hα))
  have hsub1 : ∑ α ∈ Rpos.erase β, ‖α‖ ^ 2 ≤ ∑ α ∈ Rpos, ‖α‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset β Rpos) fun _ _ _ ↦ sq_nonneg _
  have hsub2 : ((Rpos.erase β).card : ℝ) * ‖x‖ ^ 2 ≤ (Rpos.card : ℝ) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset β Rpos))) (sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Nonnegativity of the shifted Lyapunov function
$f(x) + \sum_{\alpha \in R_+} |\alpha|^2 \ge 0$ on $\mathbb{W}$. -/
lemma lyapunovFun_add_sum_norm_sq_nonneg {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    0 ≤ lyapunovFun Rpos x + ∑ α ∈ Rpos, ‖α‖ ^ 2 := by
  rw [lyapunovFun_def]
  have hsum : ∑ α ∈ Rpos, Real.log ⟪α, x⟫_ℝ ≤ ∑ α ∈ Rpos, (‖α‖ ^ 2 + ‖x‖ ^ 2) :=
    Finset.sum_le_sum fun α hα ↦
      log_inner_le_norm_sq_add ((mem_openWeylChamber_iff.mp hx) α hα)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Pathwise uniqueness for strong $\mathbb{W}$-valued solutions of the radial Dunkl SDE
\eqref{SDE_1} under Assumption 1 (`Ass_1`). -/
theorem radialDunkl_unique {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ξ : EuclideanSpace ℝ (Fin d)}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hY : IsRadialDunklSolution hB Rpos T b σ k ξ Y) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  obtain ⟨hXW, hXsde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨hYW, hYsde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ Y).mp hY
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  refine eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz hB hc hXsde hYsde
    (U := openWeylChamber Rpos) ((hXW.and hYW).mono fun _ ⟨h1, h2⟩ s hs ↦ ⟨h1 s hs, h2 s hs⟩)
    ⟨max Lb Lσ, le_max_of_le_left hLb_nn, fun s hs x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rw [show (b s x + fK Rpos k s x) - (b s y + fK Rpos k s y) =
        (b s x - b s y) + (fK Rpos k s x - fK Rpos k s y) by abel, inner_add_right]
    have h1 : ⟪x - y, b s x - b s y⟫_ℝ ≤ Lb * ‖x - y‖ ^ 2 := by
      calc ⟪x - y, b s x - b s y⟫_ℝ
          ≤ ‖x - y‖ * ‖b s x - b s y‖ := real_inner_le_norm _ _
        _ ≤ ‖x - y‖ * (Lb * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLb s hs x y) (norm_nonneg _)
        _ = Lb * ‖x - y‖ ^ 2 := by ring
    have h2 := inner_sub_fK_nonpos (fun α hα ↦ (hA.k_pos s hs α hα).le) hx hy
    have h3 : Lb * ‖x - y‖ ^ 2 ≤ max Lb Lσ * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  · rw [clipTime_of_le hs, clipTime_of_le hs]
    exact (hLσ s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Finite $L^p$ running-supremum moment bound \eqref{moment_1} for any strong $\mathbb{W}$-valued
solution of the radial Dunkl SDE \eqref{SDE_1}. -/
theorem radialDunkl_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty)
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p) P := by
  obtain ⟨_, hXsde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  rcases hA.b_linear_growth with ⟨Cb, hCb_nn, hCb⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  obtain ⟨_, _, hC⟩ := exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth T hp
    (add_nonneg hCb_nn (Finset.sum_nonneg fun α _ ↦ kSup_nonneg T k α)) (by positivity : 0 ≤ 2 * Cb)
    hMσ_nn (norm_nonneg ξ)
  refine (hC hB hc hXsde (fun s hs x ↦ ?_)
    (fun s hs x ↦ by rw [clipTime_of_le hs]; exact hMσ s hs x) (.of_forall fun _ ↦ le_rfl)).1
  rw [inner_add_right]
  have h1 : ⟪x, b s x⟫_ℝ ≤ Cb + 2 * Cb * ‖x‖ ^ 2 := by
    have hcs : ⟪x, b s x⟫_ℝ ≤ ‖x‖ * ‖b s x‖ := real_inner_le_norm x (b s x)
    have hlin := mul_le_mul_of_nonneg_left (hCb s hs x) (norm_nonneg x)
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have h2 : ⟪x, fK Rpos k s x⟫_ℝ ≤ ∑ α ∈ Rpos, kSup T k α := by
    rw [fK_def, inner_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    rw [real_inner_smul_right, real_inner_comm α x]
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · rw [h0, mul_zero]; exact kSup_nonneg T k α
    · rw [div_mul_cancel₀ _ h0]; exact hA.k_le_kSup hs hα
  linarith

/-! ### Section 3: Private Stochastic-Calculus & Localization Helpers for Theorem 1 -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ}

private lemma measurableSet_predictable_Iic_univ (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  rw [show (Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma isStronglyPredictable_clamp {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsStronglyPredictable ℱ X) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun t ω ↦ X (min t T) ω) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun t ω ↦ X (min t T) ω)
  have hdecomp : Function.uncurry (fun t ω ↦ X (min t T) ω) =
      ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry X) +
        fun p : ℝ≥0 × Ω ↦ if T < p.1 then X T p.2 else 0 := by
    ext ⟨t, ω⟩; by_cases ht : t ≤ T
    · simp [Function.uncurry, ht, not_lt.mpr ht]
    · have hgt : T < t := lt_of_not_ge ht; simp [Function.uncurry, ht, hgt, min_eq_right hgt.le]
  rw [hdecomp]
  refine (hX.indicator (measurableSet_predictable_Iic_univ ℱ T)).add
    (Measurable.stronglyMeasurable fun A hA ↦ ?_)
  have hpre : (fun p : ℝ≥0 × Ω ↦ if T < p.1 then X T p.2 else 0) ⁻¹' A =
      (if (0 : EuclideanSpace ℝ (Fin d)) ∈ A then
          ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) else ∅) ∪
        ((Set.Ioi T : Set ℝ≥0) ×ˢ (X T ⁻¹' A)) := by
    ext ⟨t, ω⟩; by_cases ht : T < t
    · have hnot : ¬ t ≤ T := not_le.mpr ht; split_ifs <;> simp [ht, hnot]
    · have hle : t ≤ T := le_of_not_gt ht; split_ifs with h0 <;> simp [ht, hle, h0]
  rw [hpre]
  refine MeasurableSet.union
    (by split_ifs
        · exact measurableSet_predictable_Iic_univ ℱ T
        · exact .empty)
    (measurableSet_predictable_Ioi_prod (i := T) ((hX.stronglyAdapted T).measurable hA))

private lemma brownianIntegrable_clipTime_sigma [IsProbabilityMeasure P]
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_pred : IsStronglyPredictable ℱ X)
    (i : Fin d) (j : Fin r) :
    BrownianIntegrable ℱ P (fun s ω ↦ clipTime T σ s (X s ω) i j) := by
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ clipTime T σ s (X s ω) i j) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((measurable_clipTime hA i j).comp
      (ℱ.measurable_fst_predictable.prodMk hX_pred.measurable)).stronglyMeasurable
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound ((hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable) Mσ
    (.of_forall fun p ↦ ?_)
  change |clipTime T σ p.1 (X p.1 p.2) i j| ≤ Mσ
  by_cases hs : p.1 ≤ T
  · rw [clipTime_of_le hs]
    exact (abs_entry_le_frobNorm (σ p.1 (X p.1 p.2)) i j).trans (hMσ p.1 hs _)
  · rw [clipTime_of_gt (lt_of_not_ge hs), Matrix.zero_apply, abs_zero]; exact hMσ_nn

private lemma isMultiBrownianSDESolution_ambientNullAugmentation
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiBrownianSDESolution hB T b σ ξ X) :
    IsMultiBrownianSDESolution hB.ambientNullAugmentation T b σ ξ X := by
  have hle := ℱ.le_ambientNullAugmentation P
  refine isMultiBrownianSDESolution_iff.mpr
    ⟨hX.isStronglyPredictable.mono (ProbabilityTheory.predictable_mono hle),
      hX.ae_continuous, hX.ae_integrableOn_drift,
      fun i j ↦ locallyBrownianIntegrable_mono hle (hX.locallyBrownianIntegrable_diff i j),
      fun i ↦ ?_⟩
  have haug (j : Fin r) := (hB.coord_isFilteredPreBrownianReal j)
    |>.localItoIntegral_ambientNullAugmentation_indist (hc j)
    (hX.locallyBrownianIntegrable_diff i j)
  filter_upwards [hX.ae_eq_coord i, ae_all_iff.mpr haug] with ω hcoord hloc t ht
  rw [hcoord t ht]; congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hloc j t).symm

private lemma exists_continuous_aug_at_zero {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : EuclideanSpace ℝ (Fin d)} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hX_zero : X 0 =ᵐ[P] fun _ ↦ ξ) :
    ∃ Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      StronglyAdapted (ℱ.ambientNullAugmentation P) Xc ∧
      (∀ ω, Continuous (fun t ↦ Xc t ω)) ∧ (∀ ω, Xc 0 ω = ξ) ∧ Xc ≡ᵐ[P] X := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (hX_cont.and hX_zero)
  refine ⟨fun t ω ↦ if ω ∈ N then ξ else X t ω, fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · exact stronglyMeasurable_const.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      ((hX_pred.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t))
  · by_cases hω : ω ∈ N
    · simpa only [ite_eq_left hω] using continuous_const
    · simpa only [ite_eq_right hω] using (not_not.mp fun hnot ↦ hω (hN_sub hnot)).1
  · by_cases hω : ω ∈ N
    · simp [hω]
    · simp [hω, (not_not.mp fun hnot ↦ hω (hN_sub hnot)).2]
  · exact (show ∀ᵐ ω ∂P, ω ∈ Nᶜ from compl_mem_ae_iff.mpr hN_null).mono fun ω hω t ↦ by
      simp [show ω ∉ N from hω]

private lemma hittingAfter_mem_of_eq_coe {F : ℝ≥0 → Ω → ℝ} {s : Set ℝ} {ω : Ω} {u : ℝ≥0}
    (hcont : Continuous (fun t ↦ F t ω)) (hs : IsClosed s)
    (hu : hittingAfter F s 0 ω = (u : WithTop ℝ≥0)) : F u ω ∈ s := by
  obtain ⟨r, hr, hFr⟩ := (hs.hittingAfter_le_iff hcont).mp hu.le
  have hle : hittingAfter F s 0 ω ≤ (r : WithTop ℝ≥0) :=
    (hs.hittingAfter_le_iff hcont).mpr ⟨r, ⟨zero_le, le_rfl⟩, hFr⟩
  rw [hu, WithTop.coe_le_coe] at hle; rwa [le_antisymm hr.2 hle] at hFr

private lemma hittingAfter_Iic_pos {F : ℝ≥0 → Ω → ℝ} {ε : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ F t ω)) (h0 : ε < F 0 ω) :
    (0 : WithTop ℝ≥0) < hittingAfter F (Set.Iic ε) 0 ω :=
  lt_of_le_of_ne zero_le fun hEq ↦
    not_le.mpr h0 (Set.mem_Iic.mp (hittingAfter_mem_of_eq_coe hcont isClosed_Iic hEq.symm))

private lemma hittingAfter_Iic_lt_gt {F : ℝ≥0 → Ω → ℝ} {ε : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ F t ω)) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < hittingAfter F (Set.Iic ε) 0 ω) : ε < F s ω := by
  by_contra hle
  exact hs.not_ge
    ((isClosed_Iic.hittingAfter_le_iff hcont).mpr ⟨s, ⟨zero_le, le_rfl⟩, not_lt.mp hle⟩)

private lemma hittingAfter_Iic_le_ge {F : ℝ≥0 → Ω → ℝ} {ε : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ F t ω)) (hpos : (0 : WithTop ℝ≥0) < hittingAfter F (Set.Iic ε) 0 ω)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter F (Set.Iic ε) 0 ω) : ε ≤ F u ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
  · exact (hittingAfter_Iic_lt_gt hcont hpos).le
  · let seq (n : ℕ) : ℝ≥0 := u * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hseq_lt (n : ℕ) : seq n < u := by
      dsimp only [seq]; rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hu_pos
    have hseq_tend : Tendsto seq atTop (𝓝 u) := NNReal.tendsto_coe.mp <| by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      simpa only [seq, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
        Nat.cast_one, NNReal.coe_add, NNReal.coe_one, mul_div_assoc, mul_one] using
        (h1.congr fun n ↦ by field_simp; ring).const_mul (u : ℝ)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq_tend) (.of_forall fun n ↦
      (hittingAfter_Iic_lt_gt hcont ((WithTop.coe_lt_coe.mpr (hseq_lt n)).trans_le hu)).le)

private lemma coe_untopA_min_coe (t : ℝ≥0) (x : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) x).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  cases x with | top => simp; rfl | coe a => rw [← WithTop.coe_min]; rfl

private lemma stopped_multiLocalItoIntegral_eq_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H : Fin r → ℝ≥0 → Ω → ℝ} (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (ℱ.ambientNullAugmentation P) σ)
    (hHσ : ∀ j, BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0)) :
    stoppedProcess (multiLocalItoIntegral hB H) σ ≡ᵐ[P]
      indepMultiIto hB.ambientNullAugmentation
        (fun j (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) := by
  let hB' := hB.ambientNullAugmentation
  have hH' (j : Fin r) := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) (hH j)
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_ambientNullAugmentation_indist (hc j) (hH j),
    ae_all_iff.mpr fun j ↦ (hB'.coord_isFilteredPreBrownianReal j)
      |>.stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hc j) (hH' j) hσ (hHσ j)]
    with ω haug hstop t
  simp only [stoppedProcess, multiLocalItoIntegral_apply, indepMultiIto_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (haug j (min (t : WithTop ℝ≥0) (σ ω)).untopA).symm.trans (hstop j t)

private lemma locallyBrownianIntegrable_two_sum_mul
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {dσ : Fin d → Fin r → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hdσ : ∀ i j, LocallyBrownianIntegrable ℱ P (dσ i j)) (j : Fin r) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * ∑ i : Fin d, (X s ω).ofLp i * dσ i j s ω) := by
  have hterm (i : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ (X s ω).ofLp i * dσ i j s ω) := by
    refine (hdσ i j).mul_continuous_predictable ?_
      (hX_cont.mono fun _ hcX ↦ (EuclideanSpace.proj i).continuous.comp hcX)
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hX_pred
  have hsum : ∀ s : Finset (Fin d),
      LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, (X t ω).ofLp i * dσ i j t ω) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_apply] using (hterm a).add ih
  exact (hsum Finset.univ).const_mul 2

end PrivateHelpers

/-- Deterministic pointwise drift cancellation in the Lyapunov Itô expansion (lines 658–700 of
`main.tex`) using Assumption 1(i), (iii), (iv), (v). -/
private lemma lyapunov_drift_pointwise_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε Cb Mσ S : ℝ} {K : ℝ≥0 → ℝ}
    (hε : 0 < ε) (hCb_nn : 0 ≤ Cb)
    (hCb : ∀ s ≤ T, ∀ x, ‖b s x‖ ≤ Cb * (1 + ‖x‖))
    (hMσ : ∀ s ≤ T, ∀ x, frobNorm (σ s x) ≤ Mσ)
    (hK_le : ∀ s ≤ T, ∀ α ∈ Rpos, ∀ x ∈ openWeylChamber Rpos, ⟪α, -b s x⟫_ℝ / ⟪α, x⟫_ℝ ≤ K s)
    {s : ℝ≥0} (hsT : s ≤ T) {x : EuclideanSpace ℝ (Fin d)} (hxS : ‖x‖ ≤ S)
    (hge : ∀ α ∈ Rpos, ε ≤ ⟪α, x⟫_ℝ) :
    (Rpos.card : ℝ) * (2 * ⟪x, b s x + fKEps Rpos k ε s x⟫_ℝ +
        ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s x i j) ^ 2) -
      ∑ α ∈ Rpos, (⟪α, b s x + fKEps Rpos k ε s x⟫_ℝ / ⟪α, x⟫_ℝ -
        (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2) / ⟪α, x⟫_ℝ ^ 2) ≤
      (Rpos.card : ℝ) * K s +
        (Rpos.card : ℝ) * (2 * (∑ α ∈ Rpos, kSup T k α) + 2 * Cb + Mσ ^ 2 + 4 * Cb * S ^ 2) := by
  have hW : x ∈ openWeylChamber Rpos :=
    mem_openWeylChamber_iff.mpr fun α hα ↦ lt_of_lt_of_le hε (hge α hα)
  have hf_eq : fKEps Rpos k ε s x = fK Rpos k s x := fKEps_eq_fK_of_le hge
  rw [hf_eq, inner_add_right, inner_self_fK hW, clipTime_of_le hsT, ← frobNorm_sq]
  have hgn : (Rpos.card : ℝ) * (2 * (⟪x, b s x⟫_ℝ + ∑ α ∈ Rpos, k s α) + frobNorm (σ s x) ^ 2) ≤
      (Rpos.card : ℝ) * (2 * (∑ α ∈ Rpos, kSup T k α) + 2 * Cb + Mσ ^ 2 + 4 * Cb * S ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : 2 * ⟪x, b s x⟫_ℝ ≤ 2 * Cb + 4 * Cb * S ^ 2 := by
      have hcs : ⟪x, b s x⟫_ℝ ≤ ‖x‖ * ‖b s x‖ := real_inner_le_norm _ _
      have hlin := mul_le_mul_of_nonneg_left (hCb s hsT x) (norm_nonneg x)
      have hsqS : ‖x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxS 2
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have h2 : ∑ α ∈ Rpos, k s α ≤ ∑ α ∈ Rpos, kSup T k α :=
      Finset.sum_le_sum fun α hα ↦ hA.k_le_kSup hsT hα
    have h3 : frobNorm (σ s x) ^ 2 ≤ Mσ ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) (hMσ s hsT x) 2
    linarith
  have hgl : -∑ α ∈ Rpos, (⟪α, b s x + fK Rpos k s x⟫_ℝ / ⟪α, x⟫_ℝ -
      (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2) / ⟪α, x⟫_ℝ ^ 2) ≤
      (Rpos.card : ℝ) * K s := by
    have hfk (α : EuclideanSpace ℝ (Fin d)) :
        ⟪α, fK Rpos k s x⟫_ℝ / ⟪α, x⟫_ℝ =
          ∑ β ∈ Rpos, k s β * ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by
      rw [fK_def, inner_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_smul_right]; ring
    have hrew : ∑ α ∈ Rpos, (⟪α, b s x + fK Rpos k s x⟫_ℝ / ⟪α, x⟫_ℝ -
          (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2) / ⟪α, x⟫_ℝ ^ 2) =
        (∑ α ∈ Rpos, ⟪α, b s x⟫_ℝ / ⟪α, x⟫_ℝ) +
        (∑ α ∈ Rpos, k s α * ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2) -
        (∑ α ∈ Rpos, (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2) / ⟪α, x⟫_ℝ ^ 2) := by
      simp_rw [inner_add_right, add_div]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2; rw [hA.weighted_harmonic s hsT x hW]
      exact Finset.sum_congr rfl fun α _ ↦ hfk α
    have hneg_b : -(∑ α ∈ Rpos, ⟪α, b s x⟫_ℝ / ⟪α, x⟫_ℝ) ≤ (Rpos.card : ℝ) * K s := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ α ∈ Rpos, -(⟪α, b s x⟫_ℝ / ⟪α, x⟫_ℝ)
          = ∑ α ∈ Rpos, ⟪α, -b s x⟫_ℝ / ⟪α, x⟫_ℝ :=
            Finset.sum_congr rfl fun α _ ↦ by rw [inner_neg_right, neg_div]
        _ ≤ ∑ _α ∈ Rpos, K s := Finset.sum_le_sum fun α hα ↦ hK_le s hsT α hα x hW
        _ = (Rpos.card : ℝ) * K s := by simp
    have hdiff : ∑ α ∈ Rpos, (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s x) j⟫_ℝ ^ 2) /
          ⟪α, x⟫_ℝ ^ 2 ≤ ∑ α ∈ Rpos, k s α * ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 := by
      refine Finset.sum_le_sum fun α hα ↦ ?_
      have h1 := sum_inner_matrixCol_sq_le_sigmaBar_sq σ s x α
      have h2 := hA.sigmaBar_sq_le s hsT α hα x
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖α‖]) (sq_nonneg _)
    linarith
  linarith

/-- Core Lyapunov Itô expectation bound from Section 2.3 (lines 606–719 of `main.tex`):
there exists a finite constant `C_T ≥ 0` independent of `ε` and the stopping time `τ` such that
whenever `τ ≤ T` is a `𝒢`-stopping time keeping `⟪α, Xεc s ω⟫ ≥ ε` for all `s ≤ τ`,
`∫ ω, (lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + ∑ α ∈ Rpos, ‖α‖^2) ∂P ≤
  lyapunovFun Rpos ξ + ∑ α ∈ Rpos, ‖α‖^2 + C_T`. -/
private lemma lyapunov_ito_expectation_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧
      ∀ {ε : ℝ} (_hε : 0 < ε) {Xε Xεc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
        {τ : Ω → WithTop ℝ≥0},
        IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε →
        StronglyAdapted (ℱ.ambientNullAugmentation P) Xεc →
        (∀ ω, Continuous (fun t ↦ Xεc t ω)) →
        Xεc ≡ᵐ[P] Xε →
        IsStoppingTime (ℱ.ambientNullAugmentation P) τ →
        (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
        (∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ τ ω → ∀ α ∈ Rpos, ε ≤ ⟪α, Xεc s ω⟫_ℝ) →
        Integrable
          (fun ω ↦ lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + ∑ α ∈ Rpos, ‖α‖ ^ 2) P ∧
        ∫ ω, (lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + ∑ α ∈ Rpos, ‖α‖ ^ 2) ∂P ≤
          lyapunovFun Rpos ξ + ∑ α ∈ Rpos, ‖α‖ ^ 2 + C_T := by
  classical
  have := hB.isProbabilityMeasure
  rcases hA.b_linear_growth with ⟨Cb, hCb_nn, hCb⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  rcases hA.drift_chamber with ⟨K, hK_nn, hK_int, hK_le⟩
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := truncatedRadialDunkl_moment_uniform hB hc hA hne ξ zero_lt_two
  let A : ℝ := ∑ α ∈ Rpos, ‖α‖ ^ 2
  let kSum : ℝ := ∑ α ∈ Rpos, kSup T k α
  have hkSum_nn : 0 ≤ kSum := Finset.sum_nonneg fun α _ ↦ kSup_nonneg T k α
  have hIK_nn : 0 ≤ ∫ s in Set.Iic T, K s ∂nnvolume :=
    setIntegral_nonneg measurableSet_Iic fun s hs ↦ hK_nn s hs
  let C_const : ℝ := (Rpos.card : ℝ) * (∫ s in Set.Iic T, K s ∂nnvolume) +
    (Rpos.card : ℝ) * (T : ℝ) * (2 * kSum + 2 * Cb + Mσ ^ 2)
  let C_mul : ℝ := (Rpos.card : ℝ) * (T : ℝ) * (4 * Cb)
  have hC_mul_nn : 0 ≤ C_mul := by positivity
  let C_T : ℝ := C_const + C_mul * C₂
  refine ⟨C_T, by positivity, ?_⟩
  intro ε hε Xε Xεc τ hXε_tr hXεc_sa hXεc_cont hXεc_ind hτ_stop hτ_leT hτ_ge
  have hXε := (isTruncatedRadialDunklSolution_iff _ _ _ _ _ _ _ _ _).mp hXε_tr
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hle_fg := ℱ.le_ambientNullAugmentation P
  have hXε_mom2 := hC₂ ε hε Xε hXε_tr
  let Sε (ω : Ω) : ℝ := sSup ((fun t ↦ ‖Xε t ω‖) '' Set.Icc 0 T)
  have hSε_nn (ω : Ω) : 0 ≤ Sε ω :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hSε_sq_int : Integrable (fun ω ↦ Sε ω ^ 2) P := by
    simpa only [Real.rpow_two] using hXε_mom2.1
  have hSε_sq_le : ∫ ω, Sε ω ^ 2 ∂P ≤ C₂ := by simpa only [Real.rpow_two] using hXε_mom2.2
  have hSε_lp : MemLp Sε 2 P := (memLp_two_iff_integrable_sq <|
    ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).comp_aestronglyMeasurable
      hSε_sq_int.aestronglyMeasurable).congr (.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_natCast (Sε ω) 2, ← Real.rpow_mul (hSε_nn ω)]; norm_num)).mpr hSε_sq_int
  -- Norm-squared stochastic integral integrand
  let Hnorm (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    2 * ∑ i : Fin d, (Xε s ω).ofLp i * clipTime T σ s (Xε s ω) i j
  let Hnorm_st (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ ω then Hnorm j s ω else 0
  have hHnorm_loc (j : Fin r) : LocallyBrownianIntegrable ℱ P (Hnorm j) :=
    locallyBrownianIntegrable_two_sum_mul hXε.isStronglyPredictable hXε.ae_continuous
      (fun i l ↦ hXε.locallyBrownianIntegrable_diff i l) j
  have hHnorm_st_bi (j : Fin r) : BrownianIntegrable 𝒢 P (Hnorm_st j) := by
    have hpred : IsStronglyPredictable 𝒢 (Hnorm_st j) :=
      ((locallyBrownianIntegrable_mono hle_fg (hHnorm_loc j)).isStronglyPredictable).ite_le hτ_stop
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine ((hSε_lp.const_mul (2 * Mσ)).comp_snd (timeMeasure S)).mono
      ((hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXε.ae_continuous]
      with p hcX
    have hbd_nn : 0 ≤ 2 * Mσ * Sε p.2 := mul_nonneg (by positivity) (hSε_nn p.2)
    change |Hnorm_st j p.1 p.2| ≤ |2 * Mσ * Sε p.2|
    rw [abs_of_nonneg hbd_nn]
    dsimp only [Hnorm_st]
    split_ifs with hle
    · have hp1T : p.1 ≤ T := WithTop.coe_le_coe.mp (hle.trans (hτ_leT p.2))
      dsimp only [Hnorm]
      rw [clipTime_of_le hp1T, sum_inner_matrixCol_eq, abs_mul, abs_of_pos two_pos]
      have h1 : |⟪Xε p.1 p.2, matrixCol (σ p.1 (Xε p.1 p.2)) j⟫_ℝ| ≤
          ‖Xε p.1 p.2‖ * frobNorm (σ p.1 (Xε p.1 p.2)) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_matrixCol_le_frobNorm _ j) (norm_nonneg _))
      have hleS : ‖Xε p.1 p.2‖ ≤ Sε p.2 :=
        le_csSup (isCompact_Icc.image hcX.norm).bddAbove ⟨p.1, ⟨zero_le, hp1T⟩, rfl⟩
      have hM : frobNorm (σ p.1 (Xε p.1 p.2)) ≤ Mσ := hMσ p.1 hp1T _
      nlinarith [norm_nonneg (Xε p.1 p.2), frobNorm_nonneg (σ p.1 (Xε p.1 p.2))]
    · rw [abs_zero]; exact hbd_nn
  -- Log stochastic integral integrands for each root `α ∈ Rpos`
  let Hlog (α : EuclideanSpace ℝ (Fin d)) (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T).indicator (fun _ ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then
        (Set.Ioi (0 : ℝ)).indicator (deriv Real.log) ⟪α, Xε s ω⟫_ℝ *
          (∑ i : Fin d, α.ofLp i * clipTime T σ s (Xε s ω) i j)
      else 0) s
  have hHlog_bi (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) (j : Fin r) :
      BrownianIntegrable 𝒢 P (Hlog α j) := by
    have hproj := hXε.inner_sde hc α
    have hpred : IsStronglyPredictable 𝒢 (Hlog α j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      have h1 : IsStronglyPredictable 𝒢 (fun s ω ↦
          (Set.Ioi (0 : ℝ)).indicator (deriv Real.log) ⟪α, Xε s ω⟫_ℝ *
            (∑ i : Fin d, α.ofLp i * clipTime T σ s (Xε s ω) i j)) :=
        (((measurable_deriv Real.log).indicator isOpen_Ioi.measurableSet).comp
          (hproj.1.mono (ProbabilityTheory.predictable_mono hle_fg)).measurable).stronglyMeasurable
          |>.mul (locallyBrownianIntegrable_mono hle_fg (hproj.2.2.2.1 j)).isStronglyPredictable
      change StronglyMeasurable[𝒢.predictable] (Function.uncurry (Hlog α j))
      rw [show Function.uncurry (Hlog α j) =
          ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator
            (Function.uncurry fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
              (Set.Ioi (0 : ℝ)).indicator (deriv Real.log) ⟪α, Xε s ω⟫_ℝ *
                (∑ i : Fin d, α.ofLp i * clipTime T σ s (Xε s ω) i j) else 0) by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Hlog, Function.uncurry, hs]]
      exact (h1.ite_le hτ_stop).indicator (measurableSet_predictable_Iic_univ 𝒢 T)
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound ((hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable)
      (ε⁻¹ * ‖α‖ * Mσ) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXεc_ind] with p hp
    change |Hlog α j p.1 p.2| ≤ ε⁻¹ * ‖α‖ * Mσ
    dsimp only [Hlog]
    by_cases hsT : p.1 ≤ T
    · rw [Set.indicator_of_mem (show p.1 ∈ Set.Iic T from hsT)]
      split_ifs with hsτ
      · have hge : ε ≤ ⟪α, Xε p.1 p.2⟫_ℝ := by rw [← hp p.1]; exact hτ_ge p.2 p.1 hsτ α hα
        have hpos : 0 < ⟪α, Xε p.1 p.2⟫_ℝ := lt_of_lt_of_le hε hge
        rw [Set.indicator_of_mem (show ⟪α, Xε p.1 p.2⟫_ℝ ∈ Set.Ioi 0 from hpos),
          Real.deriv_log, clipTime_of_le hsT, sum_inner_matrixCol_eq, abs_mul,
          abs_of_pos (inv_pos.mpr hpos)]
        have hcs : |⟪α, matrixCol (σ p.1 (Xε p.1 p.2)) j⟫_ℝ| ≤ ‖α‖ * Mσ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((norm_matrixCol_le_frobNorm _ j).trans (hMσ p.1 hsT _)) (norm_nonneg α))
        calc (⟪α, Xε p.1 p.2⟫_ℝ)⁻¹ * |⟪α, matrixCol (σ p.1 (Xε p.1 p.2)) j⟫_ℝ|
            ≤ ε⁻¹ * (‖α‖ * Mσ) :=
              mul_le_mul (inv_anti₀ hε hge) hcs (abs_nonneg _) (inv_nonneg.mpr hε.le)
          _ = ε⁻¹ * ‖α‖ * Mσ := by ring
      · rw [abs_zero]; positivity
    · rw [Set.indicator_of_notMem (show p.1 ∉ Set.Iic T from hsT), abs_zero]; positivity
  -- Stopped log Itô formula for each `α ∈ Rpos`
  have hlog_ito (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
      ∀ᵐ ω ∂P, Real.log ⟪α, stoppedProcess Xε τ T ω⟫_ℝ - Real.log ⟪α, ξ⟫_ℝ =
        indepMultiIto hB' (Hlog α) T ω +
        ∫ s in Set.Iic T, (if (s : WithTop ℝ≥0) ≤ τ ω then
          ⟪α, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ / ⟪α, Xε s ω⟫_ℝ -
          (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
            ⟪α, Xε s ω⟫_ℝ ^ 2 else 0) ∂nnvolume := by
    have hproj := hXε.inner_sde hc α
    have hX_mem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → s ≤ T →
        ⟪α, Xε s ω⟫_ℝ ∈ Set.Ioi (0 : ℝ) :=
      hXεc_ind.mono fun ω hω s hsτ _ ↦ by
        rw [← hω s]; exact lt_of_lt_of_le hε (hτ_ge ω s hsτ α hα)
    have hX_eq' : ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪α, Xε t ω⟫_ℝ = ⟪α, Xε 0 ω⟫_ℝ +
        multiLocalItoIntegral hB'
          (fun j s ω' ↦ ∑ i : Fin d, α.ofLp i * clipTime T σ s (Xε s ω') i j) t ω +
        ∫ s in Set.Iic t, ⟪α, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ ∂nnvolume := by
      have haug (j : Fin r) := (hB.coord_isFilteredPreBrownianReal j)
        |>.localItoIntegral_ambientNullAugmentation_indist (hc j) (hproj.2.2.2.1 j)
      filter_upwards [hproj.2.2.2.2, hXε.zero_ae_eq hc, ae_all_iff.mpr haug] with ω heq h0 hloc t ht
      rw [heq t ht, h0]; congr 2
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun j _ ↦ (hloc j t).symm
    have hito := hB'.ito_formula_contDiffOn_multi_stopped hc isOpen_Ioi
      (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)
      (hproj.1.mono (ProbabilityTheory.predictable_mono hle_fg)) hproj.2.1 hτ_stop hX_mem
      (fun j ↦ locallyBrownianIntegrable_mono hle_fg (hproj.2.2.2.1 j)) hproj.2.2.1 hX_eq'
    filter_upwards [hito, hB'.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hHlog_bi α hα),
      hXε.zero_ae_eq hc, hXεc_ind] with ω h1 h2 h0 hXc
    have hT := h1 T le_rfl
    rw [h0, h2 T] at hT
    change Real.log ⟪α, stoppedProcess Xε τ T ω⟫_ℝ - Real.log ⟪α, ξ⟫_ℝ = _
    rw [show stoppedProcess (fun t ω' ↦ ⟪α, Xε t ω'⟫_ℝ) τ T ω =
      ⟪α, stoppedProcess Xε τ T ω⟫_ℝ from rfl] at hT
    refine hT.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hsT ↦ ?_))
    split_ifs with hsτ
    · have hpos : 0 < ⟪α, Xε s ω⟫_ℝ := by
        rw [← hXc s]; exact lt_of_lt_of_le hε (hτ_ge ω s hsτ α hα)
      have hdd : deriv (deriv Real.log) ⟪α, Xε s ω⟫_ℝ = -(⟪α, Xε s ω⟫_ℝ ^ 2)⁻¹ := by
        rw [show deriv Real.log = fun x : ℝ ↦ x⁻¹ from funext Real.deriv_log]
        exact (hasDerivAt_inv hpos.ne').deriv
      rw [Real.deriv_log, hdd, clipTime_of_le hsT]
      simp_rw [sum_inner_matrixCol_eq]; ring
    · rfl
  -- Martingale and dominating drift terms at time `T`
  let M_tot (ω : Ω) : ℝ := (Rpos.card : ℝ) * indepMultiIto hB' Hnorm_st T ω -
    ∑ α ∈ Rpos, indepMultiIto hB' (Hlog α) T ω
  let D_tot (ω : Ω) : ℝ := C_const + C_mul * Sε ω ^ 2
  have hM_int : Integrable M_tot P :=
    (((hB'.martingale_indepMultiIto hc hHnorm_st_bi).integrable T).const_mul _).sub
      (integrable_finsetSum Rpos fun α hα ↦
        (hB'.martingale_indepMultiIto hc (hHlog_bi α hα)).integrable T)
  have hM_zero : ∫ ω, M_tot ω ∂P = 0 := by
    rw [integral_sub (((hB'.martingale_indepMultiIto hc hHnorm_st_bi).integrable T).const_mul _)
        (integrable_finsetSum Rpos fun α hα ↦
          (hB'.martingale_indepMultiIto hc (hHlog_bi α hα)).integrable T),
      integral_const_mul, hB'.integral_indepMultiIto_eq_zero hc hHnorm_st_bi T, mul_zero,
      integral_finsetSum Rpos fun α hα ↦
        (hB'.martingale_indepMultiIto hc (hHlog_bi α hα)).integrable T,
      Finset.sum_eq_zero fun α hα ↦ hB'.integral_indepMultiIto_eq_zero hc (hHlog_bi α hα) T,
      sub_self]
  have hD_int : Integrable D_tot P := (integrable_const C_const).add (hSε_sq_int.const_mul C_mul)
  have hD_le : ∫ ω, D_tot ω ∂P ≤ C_T := by
    rw [integral_add (integrable_const C_const) (hSε_sq_int.const_mul C_mul),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hSε_sq_le hC_mul_nn]
  have hpw : ∀ᵐ ω ∂P, lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + A ≤
      lyapunovFun Rpos ξ + A + M_tot ω + D_tot ω := by
    have hlog_all : ∀ᵐ ω ∂P, ∀ α : {α // α ∈ Rpos},
        Real.log ⟪α.1, stoppedProcess Xε τ T ω⟫_ℝ - Real.log ⟪α.1, ξ⟫_ℝ =
          indepMultiIto hB' (Hlog α.1) T ω +
          ∫ s in Set.Iic T, (if (s : WithTop ℝ≥0) ≤ τ ω then
            ⟪α.1, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ / ⟪α.1, Xε s ω⟫_ℝ -
            (1 / 2) * (∑ j : Fin r, ⟪α.1, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
              ⟪α.1, Xε s ω⟫_ℝ ^ 2 else 0) ∂nnvolume :=
      ae_all_iff.mpr fun α ↦ hlog_ito α.1 α.2
    filter_upwards [hXε.ito_norm_sq hc,
      (stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hHnorm_loc hτ_stop
        hHnorm_st_bi).ae_eq_eval T,
      hlog_all, hXεc_ind, hXε.ae_continuous,
      ae_all_iff.mpr fun i ↦ hXε.ae_integrableOn_drift i]
      with ω hito_n hMnorm hlogω hXc hcX hb_int
    let u := (min (T : WithTop ℝ≥0) (τ ω)).untopA
    have hu_eq_τ : (u : WithTop ℝ≥0) = τ ω :=
      (coe_untopA_min_coe T (τ ω)).trans (min_eq_right (hτ_leT ω))
    have huT : u ≤ T := WithTop.coe_le_coe.mp (hu_eq_τ.trans_le (hτ_leT ω))
    have hXst_eq : stoppedProcess Xεc τ T ω = Xε u ω := hXc u
    have hito_u := hito_n u huT
    rw [show multiLocalItoIntegral hB Hnorm u ω = indepMultiIto hB' Hnorm_st T ω from by
      simpa only [stoppedProcess, u] using hMnorm] at hito_u
    let g_norm (s : ℝ≥0) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then
      (Rpos.card : ℝ) * (2 * ⟪Xε s ω, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ +
        ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (Xε s ω) i j) ^ 2) else 0
    let g_log (α : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then
      ⟪α, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ / ⟪α, Xε s ω⟫_ℝ -
      (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
        ⟪α, Xε s ω⟫_ℝ ^ 2 else 0
    have hle_iff (s : ℝ≥0) : (s : WithTop ℝ≥0) ≤ τ ω ↔ s ≤ u := by
      rw [← hu_eq_τ, WithTop.coe_le_coe]
    have hgn_ind : g_norm = (Set.Iic u).indicator (fun s ↦
        (Rpos.card : ℝ) * (2 * ⟪Xε s ω, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ +
          ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (Xε s ω) i j) ^ 2)) := by
      ext s; simp only [g_norm, hle_iff, Set.indicator, Set.mem_Iic]
    have hgn_eq : (Rpos.card : ℝ) * ∫ s in Set.Iic u,
        (2 * ⟪Xε s ω, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ +
          ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (Xε s ω) i j) ^ 2) ∂nnvolume =
        ∫ s in Set.Iic T, g_norm s ∂nnvolume := by
      rw [← integral_const_mul, hgn_ind, setIntegral_indicator measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr huT)]
    have hinner_int (v : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (hv : Continuous v) :
        IntegrableOn (fun s ↦ ⟪v s, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ)
          (Set.Iic T) nnvolume := by
      have heq : (fun s ↦ ⟪v s, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ) = fun s ↦
          ∑ i : Fin d, (v s).ofLp i * (b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)).ofLp i := by
        ext s; rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [heq]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hci : Continuous (fun s ↦ (v s).ofLp i) := (EuclideanSpace.proj i).continuous.comp hv
      obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        hci.continuousOn
      exact ((hb_int i).norm.const_mul Cv).mono'
        (hci.aestronglyMeasurable.mul (hb_int i).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hCv s ⟨zero_le, hs⟩) (abs_nonneg _))
    have hgn_int : IntegrableOn g_norm (Set.Iic T) nnvolume := by
      rw [hgn_ind]; refine IntegrableOn.indicator ?_ measurableSet_Iic
      refine (((hinner_int (Xε · ω) hcX).const_mul 2).add ?_).const_mul (Rpos.card : ℝ)
      refine (integrableOn_const (C := Mσ ^ 2)
          (by rw [← Set.Icc_bot, nnvolume_Icc]; exact ENNReal.coe_ne_top)).mono' ?_ ?_
      · exact (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_clipTime hA i j).comp (measurable_id.prodMk hcX.measurable)).pow_const 2)
          |>.aestronglyMeasurable
      · exact (ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (Xε s ω) i j) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg hnn, clipTime_of_le hs, ← frobNorm_sq]
          exact pow_le_pow_left₀ (frobNorm_nonneg _) (hMσ s hs _) 2
    have hgl_int (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
        IntegrableOn (g_log α) (Set.Iic T) nnvolume := by
      have hgl_ind : g_log α = (Set.Iic u).indicator (fun s ↦
          ⟪α, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ / ⟪α, Xε s ω⟫_ℝ -
          (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
            ⟪α, Xε s ω⟫_ℝ ^ 2) := by
        ext s; simp only [g_log, hle_iff, Set.indicator, Set.mem_Iic]
      rw [hgl_ind, IntegrableOn, integrable_indicator_iff measurableSet_Iic,
        IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr huT)]
      have hge_u : ∀ s ∈ Set.Iic u, ε ≤ ⟪α, Xε s ω⟫_ℝ := fun s hs ↦ by
        rw [← hXc s]; exact hτ_ge ω s ((hle_iff s).mpr hs) α hα
      have h1 : IntegrableOn (fun s ↦ ⟪α, b s (Xε s ω) + fKEps Rpos k ε s (Xε s ω)⟫_ℝ /
          ⟪α, Xε s ω⟫_ℝ) (Set.Iic u) nnvolume := by
        have hbα := (hinner_int (fun _ ↦ α) continuous_const).mono_set (Set.Iic_subset_Iic.mpr huT)
        refine (hbα.norm.const_mul ε⁻¹).mono'
          ((hbα.aestronglyMeasurable.aemeasurable.div
            (continuous_const.inner hcX).measurable.aemeasurable).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, abs_div, div_eq_inv_mul,
          abs_of_pos (lt_of_lt_of_le hε (hge_u s hs))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hge_u s hs)) (abs_nonneg _)
      have h2 : IntegrableOn (fun s ↦
          (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
            ⟪α, Xε s ω⟫_ℝ ^ 2) (Set.Iic u) nnvolume := by
        refine (integrableOn_const (C := (1 / 2) * (Mσ ^ 2 * ‖α‖ ^ 2) / ε ^ 2)
          (by rw [← Set.Icc_bot, nnvolume_Icc]; exact ENNReal.coe_ne_top)).mono' ?_ ?_
        · have hm_num :
              Measurable (fun s ↦ ∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) := by
            simp_rw [← sum_inner_matrixCol_eq]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              (Finset.measurable_sum Finset.univ fun i _ ↦
                measurable_const.mul ((hA.sigma_meas i j).comp
                  (measurable_id.prodMk hcX.measurable))).pow_const 2
          exact ((measurable_const.mul hm_num).div
            ((continuous_const.inner hcX).measurable.pow_const 2)).aestronglyMeasurable
        · exact (ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            have hge := hge_u s hs
            have hnn : 0 ≤ (1 / 2) * (∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2) /
                ⟪α, Xε s ω⟫_ℝ ^ 2 := by positivity
            rw [Real.norm_of_nonneg hnn]
            have hnum : ∑ j : Fin r, ⟪α, matrixCol (σ s (Xε s ω)) j⟫_ℝ ^ 2 ≤ Mσ ^ 2 * ‖α‖ ^ 2 :=
              (sum_inner_matrixCol_sq_le_sigmaBar_sq σ s (Xε s ω) α).trans
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (sigmaBar_nonneg _ _ _)
                    ((sigmaBar_le_frobNorm _ _ _).trans (hMσ s (hs.trans huT) _)) 2) (sq_nonneg _))
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum (by positivity)) (sq_pos_of_pos hε)
              (pow_le_pow_left₀ hε.le hge 2)
      exact h1.sub h2
    -- Pointwise domination of the combined drift integrand on `Set.Iic T`
    let g_dom (s : ℝ≥0) : ℝ := (Rpos.card : ℝ) * K s +
      (Rpos.card : ℝ) * (2 * kSum + 2 * Cb + Mσ ^ 2 + 4 * Cb * Sε ω ^ 2)
    have hdom_int : IntegrableOn g_dom (Set.Iic T) nnvolume :=
      (hK_int.const_mul (Rpos.card : ℝ)).add (integrableOn_const
        (by rw [← Set.Icc_bot, nnvolume_Icc]; exact ENNReal.coe_ne_top))
    have hdom_val : ∫ s in Set.Iic T, g_dom s ∂nnvolume = D_tot ω := by
      have hvol : nnvolume.real (Set.Iic T) = (T : ℝ) := by
        rw [Measure.real_def, ← Set.Icc_bot, nnvolume_Icc, bot_eq_zero, tsub_zero,
          ENNReal.coe_toReal]
      rw [integral_add (hK_int.const_mul (Rpos.card : ℝ)) (integrableOn_const
          (by rw [← Set.Icc_bot, nnvolume_Icc]; exact ENNReal.coe_ne_top)),
        integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
      dsimp only [D_tot, C_const, C_mul]; ring
    have hdrift_le : ∫ s in Set.Iic T, (g_norm s - ∑ α ∈ Rpos, g_log α s) ∂nnvolume ≤ D_tot ω := by
      rw [← hdom_val]
      refine setIntegral_mono_on (hgn_int.sub (integrable_finsetSum Rpos hgl_int)) hdom_int
        measurableSet_Iic fun s hsT ↦ ?_
      by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [g_norm, g_log, hsτ, ↓reduceIte]
        exact lyapunov_drift_pointwise_le hA hε hCb_nn hCb hMσ hK_le hsT
          (le_csSup (isCompact_Icc.image hcX.norm).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩)
          (fun α hα ↦ by rw [← hXc s]; exact hτ_ge ω s hsτ α hα)
      · simp only [g_norm, g_log, hsτ, ↓reduceIte, Finset.sum_const_zero, sub_self]
        have hKnn := hK_nn s hsT
        dsimp only [g_dom]; positivity
    have hlyap_eq : lyapunovFun Rpos (stoppedProcess Xεc τ T ω) - lyapunovFun Rpos ξ =
        M_tot ω + ∫ s in Set.Iic T, (g_norm s - ∑ α ∈ Rpos, g_log α s) ∂nnvolume := by
      rw [hXst_eq, lyapunovFun_def, lyapunovFun_def]
      have h1 : (Rpos.card : ℝ) * ‖Xε u ω‖ ^ 2 - (Rpos.card : ℝ) * ‖ξ‖ ^ 2 =
          (Rpos.card : ℝ) * indepMultiIto hB' Hnorm_st T ω +
          ∫ s in Set.Iic T, g_norm s ∂nnvolume := by
        rw [← mul_sub, hito_u, mul_add, hgn_eq]
      have h2 : ∑ α ∈ Rpos, Real.log ⟪α, Xε u ω⟫_ℝ - ∑ α ∈ Rpos, Real.log ⟪α, ξ⟫_ℝ =
          (∑ α ∈ Rpos, indepMultiIto hB' (Hlog α) T ω) +
          ∑ α ∈ Rpos, ∫ s in Set.Iic T, g_log α s ∂nnvolume := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α hα ↦ by simpa only [stoppedProcess, u] using hlogω ⟨α, hα⟩
      rw [integral_sub hgn_int (integrable_finsetSum Rpos hgl_int),
        integral_finsetSum Rpos hgl_int]
      dsimp only [M_tot]; linarith
    linarith
  have hY_meas : Measurable (fun ω ↦ lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + A) := by
    have hst_meas : Measurable (fun ω ↦ stoppedProcess Xεc τ T ω) :=
      ((hXεc_sa.stoppedProcess hXεc_cont hτ_stop T).mono (𝒢.le T)).measurable
    refine (((hst_meas.norm.pow_const 2).const_mul (Rpos.card : ℝ)).sub ?_).add measurable_const
    exact Finset.measurable_sum Rpos fun α _ ↦
      Real.measurable_log.comp ((continuous_const.inner continuous_id).measurable.comp hst_meas)
  have hY_nn (ω : Ω) : 0 ≤ lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + A :=
    lyapunovFun_add_sum_norm_sq_nonneg (mem_openWeylChamber_iff.mpr fun α hα ↦
      lt_of_lt_of_le hε (hτ_ge ω _ ((coe_untopA_min_coe T (τ ω)).trans_le (min_le_right _ _)) α hα))
  have h1_int : Integrable (fun ω ↦ lyapunovFun Rpos ξ + A + M_tot ω) P :=
    (integrable_const (lyapunovFun Rpos ξ + A)).add hM_int
  have hrhs_int : Integrable (fun ω ↦ (lyapunovFun Rpos ξ + A + M_tot ω) + D_tot ω) P :=
    h1_int.add hD_int
  have hY_int : Integrable (fun ω ↦ lyapunovFun Rpos (stoppedProcess Xεc τ T ω) + A) P :=
    hrhs_int.mono' hY_meas.aestronglyMeasurable
      (hpw.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hY_nn ω)]; exact hω)
  refine ⟨hY_int, (integral_mono_ae hY_int hrhs_int hpw).trans ?_⟩
  rw [integral_add h1_int hD_int, integral_add (integrable_const _) hM_int,
    integral_const, smul_eq_mul, probReal_univ, one_mul, hM_zero, add_zero]
  linarith

/-- Stopped equality of multi-channel local Itô integrals when two globally bounded `ℱ`-predictable
diffusion processes agree before a `𝒢`-stopping time `τ ≤ T`. -/
private lemma multiLocalItoIntegral_eq_on_stopped_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {H K : Fin r → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (hK : ∀ j, BrownianIntegrable ℱ P (K j))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (ℱ.ambientNullAugmentation P) τ)
    (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    (heq : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → ∀ j, H j s ω = K j s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω →
      multiLocalItoIntegral hB H t ω = multiLocalItoIntegral hB K t ω := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P
  let Hτ (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then H j s ω else 0
  let Kτ (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then K j s ω else 0
  have mk_bi : ∀ {G : ℝ≥0 → Ω → ℝ}, BrownianIntegrable ℱ P G →
      BrownianIntegrable 𝒢 P (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then G s ω else 0) := by
    intro G hG
    have hGp : IsStronglyPredictable 𝒢 G :=
      hG.isStronglyPredictable.mono (ProbabilityTheory.predictable_mono hle)
    refine ⟨hGp.ite_le hτ, fun S ↦ (hG.2 S).mono
      ((hGp.ite_le hτ).mono 𝒢.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change |if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then G p.1 p.2 else 0| ≤ |G p.1 p.2|
    split_ifs
    · exact le_rfl
    · simp
  have hHτ (j : Fin r) : BrownianIntegrable 𝒢 P (Hτ j) := mk_bi (hH j)
  have hKτ (j : Fin r) : BrownianIntegrable 𝒢 P (Kτ j) := mk_bi (hK j)
  have hcongr (j : Fin r) :
      (hB'.coord_isFilteredPreBrownianReal j).itoIntegral (Hτ j) ≡ᵐ[P]
        (hB'.coord_isFilteredPreBrownianReal j).itoIntegral (Kτ j) := by
    refine (hB'.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j) (hHτ j)
      (hKτ j).isStronglyPredictable fun S ↦ ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually heq] with p hp
    change Hτ j p.1 p.2 = Kτ j p.1 p.2
    dsimp only [Hτ, Kτ]
    split_ifs with hle_p
    · exact hp p.1 (WithTop.coe_le_coe.mp (hle_p.trans (hτT p.2))) hle_p j
    · rfl
  filter_upwards [stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc
      (fun j ↦ (hH j).locallyBrownianIntegrable) hτ hHτ,
    stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc
      (fun j ↦ (hK j).locallyBrownianIntegrable) hτ hKτ,
    ae_all_iff.mpr hcongr] with ω h1 h2 h3 t _ htτ
  have he1 := h1 t; have he2 := h2 t
  rw [stoppedProcess_eq_of_le htτ] at he1 he2
  rw [he1, he2, indepMultiIto_apply, indepMultiIto_apply]
  exact Finset.sum_congr rfl fun j _ ↦ h3 j t

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (t.cons a ha).inf' _ fun i ↦ f i x) =
        fun x ↦ min (f a x) (t.inf' ht fun i ↦ f i x) from funext fun x ↦ Finset.inf'_cons ht _]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_inf' {ι X : Type*} {mX : MeasurableSpace X} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable[mX] (f i)) :
    Measurable[mX] (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]; exact hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (t.cons a ha).inf' _ fun i ↦ f i x) =
        fun x ↦ min (f a x) (t.inf' ht fun i ↦ f i x) from funext fun x ↦ Finset.inf'_cons ht _]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### Section 4: Theorem 1 (`Thm_1`) of `arXiv:2410.10457` -/

/-- **Theorem 1 (`Thm_1`)** of Do, Ngo, and Taguchi (`arXiv:2410.10457`, Section 2.2–2.3):
under Assumption 1 (`Ass_1`) with nonempty positive root set `Rpos` and deterministic initial
condition `ξ ∈ openWeylChamber Rpos`, the radial Dunkl SDE \eqref{SDE_1} admits a unique strong
$\mathbb{W}$-valued solution `X` on `[0, T]`, and for every `p > 0` its running supremum satisfies
$\mathbb{E}[\sup_{t \in [0, T]} |X(t)|^p] < \infty$ (\eqref{moment_1}). -/
theorem theorem_Thm_1 {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsRadialDunklSolution hB Rpos T b σ k ξ X ∧
      (∀ Y, IsRadialDunklSolution hB Rpos T b σ k ξ Y →
        ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = X t ω) ∧
      (∀ p : ℝ, 0 < p →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p) P) := by
  classical
  have := hB.isProbabilityMeasure
  let A : ℝ := ∑ α ∈ Rpos, ‖α‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let δ₀ : ℝ := Finset.inf' Rpos hne fun α ↦ ⟪α, ξ⟫_ℝ
  have hδ₀_pos : 0 < δ₀ :=
    (Finset.lt_inf'_iff hne).mpr fun α hα ↦ (mem_openWeylChamber_iff.mp hξ) α hα
  let ε : ℕ → ℝ := fun n ↦ min (Real.exp (-((n : ℝ) ^ 2) - A)) (δ₀ / 2)
  have hε_pos (n : ℕ) : 0 < ε n := lt_min (Real.exp_pos _) (half_pos hδ₀_pos)
  have hε_lt (n : ℕ) (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) : ε n < ⟪α, ξ⟫_ℝ :=
    ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)).trans_le (Finset.inf'_le _ hα)
  have hε_anti : Antitone ε := fun m n hmn ↦ min_le_min_right _ <|
    Real.exp_le_exp.mpr <| by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; nlinarith
  -- Truncated solutions `Xn n` and everywhere-continuous modifications `Xnc n`
  choose Xn hXn_tr using fun n ↦ exists_truncatedRadialDunklSolution hB hc hA hne (hε_pos n) ξ
  have hXn (n : ℕ) := (isTruncatedRadialDunklSolution_iff _ _ _ _ _ _ _ _ _).mp (hXn_tr n)
  choose Xnc hXnc_sa hXnc_cont hXnc_zero hXnc_ind using fun n ↦
    exists_continuous_aug_at_zero (hXn n).isStronglyPredictable (hXn n).ae_continuous
      ((hXn n).zero_ae_eq hc)
  -- Boundary-hitting stopping times `τ n` (capped at `T`)
  let mMin (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := Finset.inf' Rpos hne fun α ↦ ⟪α, Xnc n t ω⟫_ℝ
  have hmMin_cont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ mMin n t ω) :=
    continuous_finset_inf' hne fun α _ ↦ continuous_const.inner (hXnc_cont n ω)
  have hmMin_ad (n : ℕ) : Adapted (ℱ.ambientNullAugmentation P) (mMin n) := fun t ↦
    measurable_finset_inf' hne fun α _ ↦
      (continuous_const.inner continuous_id).measurable.comp (hXnc_sa n t).measurable
  let τRaw (n : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter (mMin n) (Set.Iic (ε n)) 0
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (τRaw n ω)
  have hτ_stop (n : ℕ) : IsStoppingTime (ℱ.ambientNullAugmentation P) (τ n) :=
    (isStoppingTime_const _ T).min
      ((hmMin_ad n).isStoppingTime_hittingAfter_of_isClosed (hmMin_cont n) isClosed_Iic 0)
  have hτ_leT (n : ℕ) (ω : Ω) : τ n ω ≤ (T : WithTop ℝ≥0) := min_le_left _ _
  have hτRaw_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < τRaw n ω :=
    hittingAfter_Iic_pos (hmMin_cont n ω) <|
      (Finset.lt_inf'_iff hne).mpr fun α hα ↦ by rw [hXnc_zero n ω]; exact hε_lt n α hα
  have hτ_ge (n : ℕ) (ω : Ω) (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ τ n ω)
      (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) : ε n ≤ ⟪α, Xnc n s ω⟫_ℝ :=
    (Finset.le_inf'_iff hne _).mp
      (hittingAfter_Iic_le_ge (hmMin_cont n ω) (hτRaw_pos n ω) (hs.trans (min_le_right _ _))) α hα
  have hτ_lt (n : ℕ) (ω : Ω) (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < τ n ω)
      (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) : ε n < ⟪α, Xnc n s ω⟫_ℝ :=
    (Finset.lt_inf'_iff hne).mp
      (hittingAfter_Iic_lt_gt (hmMin_cont n ω) (lt_of_lt_of_le hs (min_le_right _ _))) α hα
  -- Stopped processes `Yn n` and Lyapunov hitting times `ρ n`
  let Yn (n : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := stoppedProcess (Xnc n) (τ n)
  have hYn_ge (n : ℕ) (t : ℝ≥0) (ω : Ω) (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
      ε n ≤ ⟪α, Yn n t ω⟫_ℝ :=
    hτ_ge n ω _ ((coe_untopA_min_coe t _).trans_le (min_le_right _ _)) α hα
  have hYn_cont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ Yn n t ω) :=
    continuous_stoppedProcess (hXnc_cont n ω) (τ n)
  have hYn_sa (n : ℕ) : StronglyAdapted (ℱ.ambientNullAugmentation P) (Yn n) :=
    (hXnc_sa n).stoppedProcess (hXnc_cont n) (hτ_stop n)
  let Fn (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := lyapunovFun Rpos (Yn n t ω)
  have hFn_cont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ Fn n t ω) := by
    refine ((hYn_cont n ω).norm.pow 2 |>.const_mul (Rpos.card : ℝ)).sub ?_
    have hcsum : ∀ s : Finset (EuclideanSpace ℝ (Fin d)), (∀ α ∈ s, α ∈ Rpos) →
        Continuous (fun t ↦ ∑ α ∈ s, Real.log ⟪α, Yn n t ω⟫_ℝ) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using continuous_const
      | @insert a s ha ih =>
        intro hsub; simp_rw [Finset.sum_insert ha]
        have haR := hsub a (Finset.mem_insert_self a s)
        exact (Continuous.log (continuous_const.inner (hYn_cont n ω)) fun t ↦
          (lt_of_lt_of_le (hε_pos n) (hYn_ge n t ω a haR)).ne').add
          (ih fun α hα ↦ hsub α (Finset.mem_insert_of_mem hα))
    exact hcsum Rpos fun _ h ↦ h
  have hFn_ad (n : ℕ) : Adapted (ℱ.ambientNullAugmentation P) (Fn n) := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ.ambientNullAugmentation P t
    have hm : Measurable (Yn n t) := (hYn_sa n t).measurable
    refine (((hm.norm.pow_const 2).const_mul (Rpos.card : ℝ)).sub ?_)
    exact Finset.measurable_sum Rpos fun α _ ↦
      Real.measurable_log.comp ((continuous_const.inner continuous_id).measurable.comp hm)
  let ρRaw (n : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter (Fn n) (Set.Ici ((n : ℝ) ^ 2)) 0
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (ρRaw n ω)
  have hρ_stop (n : ℕ) : IsStoppingTime (ℱ.ambientNullAugmentation P) (ρ n) :=
    (isStoppingTime_const _ T).min
      ((hFn_ad n).isStoppingTime_hittingAfter_of_isClosed (hFn_cont n) isClosed_Ici 0)
  let σn (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (τ n ω) (ρ n ω)
  have hσn_stop (n : ℕ) : IsStoppingTime (ℱ.ambientNullAugmentation P) (σn n) :=
    (hτ_stop n).min (hρ_stop n)
  have hσn_leT (n : ℕ) (ω : Ω) : σn n ω ≤ (T : WithTop ℝ≥0) := (min_le_left _ _).trans (hτ_leT n ω)
  -- Uniform Lyapunov expectation bound + Markov + Borel–Cantelli
  obtain ⟨C_T, _, hLyap⟩ := lyapunov_ito_expectation_bound hB hc hA hne ξ
  let B₀ : ℝ := max (lyapunovFun Rpos ξ + A + C_T) 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hprob_le (n : ℕ) (hn : 1 ≤ n) :
      P {ω | ρ n ω < (T : WithTop ℝ≥0)} ≤ ENNReal.ofReal (B₀ / (n : ℝ) ^ 2) := by
    obtain ⟨hInt, hExp⟩ := hLyap (hε_pos n) (hXn_tr n) (hXnc_sa n) (hXnc_cont n)
      (hXnc_ind n) (hσn_stop n) (hσn_leT n)
      (fun ω s hs α hα ↦ hτ_ge n ω s (hs.trans (min_le_left _ _)) α hα)
    let G (ω : Ω) : ℝ := lyapunovFun Rpos (stoppedProcess (Xnc n) (σn n) T ω) + A
    have hG_nn (ω : Ω) : 0 ≤ G ω := lyapunovFun_add_sum_norm_sq_nonneg <|
      mem_openWeylChamber_iff.mpr fun α hα ↦ lt_of_lt_of_le (hε_pos n) <| hτ_ge n ω _
        (((coe_untopA_min_coe T _).trans_le (min_le_right _ _)).trans (min_le_left _ _)) α hα
    have hsub : {ω | ρ n ω < (T : WithTop ℝ≥0)} ⊆ {ω | (n : ℝ) ^ 2 ≤ G ω} := by
      intro ω hω
      change min (T : WithTop ℝ≥0) (ρRaw n ω) < (T : WithTop ℝ≥0) at hω
      have hρ_lt_T : ρRaw n ω < (T : WithTop ℝ≥0) := by
        by_contra hge
        rw [min_eq_left (not_lt.mp hge)] at hω; exact lt_irrefl _ hω
      cases hρeq : ρRaw n ω with
      | top => rw [hρeq] at hρ_lt_T; exact absurd hρ_lt_T (not_lt.mpr le_top)
      | coe u =>
        have hFu : (n : ℝ) ^ 2 ≤ Fn n u ω :=
          Set.mem_Ici.mp (hittingAfter_mem_of_eq_coe (hFn_cont n ω) isClosed_Ici hρeq)
        have hst_eq : stoppedProcess (Xnc n) (σn n) T ω = Yn n u ω := by
          change Xnc n (min (T : WithTop ℝ≥0) (σn n ω)).untopA ω =
            Xnc n (min (u : WithTop ℝ≥0) (τ n ω)).untopA ω
          congr 2
          have h1 : min (T : WithTop ℝ≥0) (σn n ω) = σn n ω := min_eq_right (hσn_leT n ω)
          have h2 : ρ n ω = (u : WithTop ℝ≥0) := by
            dsimp only [ρ]; rw [hρeq]; exact min_eq_right (hρeq ▸ hρ_lt_T.le)
          rw [h1]; dsimp only [σn]; rw [h2, min_comm]
        change (n : ℝ) ^ 2 ≤ lyapunovFun Rpos (stoppedProcess (Xnc n) (σn n) T ω) + A
        rw [hst_eq]; dsimp only [Fn] at hFu; linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall hG_nn) hInt ((n : ℝ) ^ 2)
    have htoReal : (P {ω | (n : ℝ) ^ 2 ≤ G ω}).toReal ≤ B₀ / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      exact hmarkov.trans (hExp.trans (le_max_left _ _))
    calc P {ω | ρ n ω < (T : WithTop ℝ≥0)}
        ≤ P {ω | (n : ℝ) ^ 2 ≤ G ω} := measure_mono hsub
      _ = ENNReal.ofReal (P {ω | (n : ℝ) ^ 2 ≤ G ω}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (B₀ / (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal htoReal
  have hsum_ne_top : ∑' n : ℕ, P {ω | ρ n ω < (T : WithTop ℝ≥0)} ≠ ∞ := by
    have hdom_summable : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else B₀ / (n : ℝ) ^ 2) := by
      have hp : Summable (fun n : ℕ ↦ B₀ / (n : ℝ) ^ 2) := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using
          (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left B₀
      exact hp.congr_atTop (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simp [Nat.pos_iff_ne_zero.mp hn]⟩)
    have hle_sum : ∀ n : ℕ, P {ω | ρ n ω < (T : WithTop ℝ≥0)} ≤
        ENNReal.ofReal (if n = 0 then (1 : ℝ) else B₀ / (n : ℝ) ^ 2) := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [prob_le_one]
      · simp only [hn, ↓reduceIte]; exact hprob_le n (Nat.pos_of_ne_zero hn)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_sum)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hdom_summable]
    exact ENNReal.ofReal_ne_top
  have hbc : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ρ n ω = (T : WithTop ℝ≥0) :=
    (ae_eventually_notMem hsum_ne_top).mono fun ω hω ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
      exact ⟨N, fun n hn ↦ le_antisymm (min_le_left _ _) (not_lt.mp (hN n hn))⟩
  -- Deduce `τ n ω = T` whenever `ρ n ω = T`
  have hτ_eq_T_of_ρ (n : ℕ) (ω : Ω) (hρT : ρ n ω = (T : WithTop ℝ≥0)) :
      τ n ω = (T : WithTop ℝ≥0) := by
    refine le_antisymm (hτ_leT n ω) ?_
    by_contra hlt
    have hτ_lt_T : τ n ω < (T : WithTop ℝ≥0) := lt_of_not_ge hlt
    have hτRaw_lt : τRaw n ω < (T : WithTop ℝ≥0) := by
      dsimp only [τ] at hτ_lt_T
      by_contra hge
      rw [min_eq_left (not_lt.mp hge)] at hτ_lt_T; exact lt_irrefl _ hτ_lt_T
    cases hτeq : τRaw n ω with
    | top => rw [hτeq] at hτRaw_lt; exact absurd hτRaw_lt (not_lt.mpr le_top)
    | coe u =>
      have hu_lt_T : u < T := WithTop.coe_lt_coe.mp (hτeq ▸ hτRaw_lt)
      have hm_le : mMin n u ω ≤ ε n :=
        Set.mem_Iic.mp (hittingAfter_mem_of_eq_coe (hmMin_cont n ω) isClosed_Iic hτeq)
      obtain ⟨β, hβ, hβ_le⟩ := (Finset.inf'_le_iff hne).mp hm_le
      have hρRaw_ge : (T : WithTop ℝ≥0) ≤ ρRaw n ω :=
        le_of_eq_of_le hρT.symm (min_le_right _ _)
      have hFu_lt : Fn n u ω < (n : ℝ) ^ 2 := by
        by_contra hge
        have hle := (isClosed_Ici.hittingAfter_le_iff (hFn_cont n ω)).mpr
          ⟨u, ⟨zero_le, le_rfl⟩, Set.mem_Ici.mpr (not_lt.mp hge)⟩
        exact (WithTop.coe_lt_coe.mpr hu_lt_T).not_ge (hρRaw_ge.trans hle)
      have hY_eq : Yn n u ω = Xnc n u ω :=
        stoppedProcess_eq_of_le (le_min (WithTop.coe_le_coe.mpr hu_lt_T.le) hτeq.symm.le)
      have hYW : Yn n u ω ∈ openWeylChamber Rpos := mem_openWeylChamber_iff.mpr fun α hα ↦
        lt_of_lt_of_le (hε_pos n) (hYn_ge n u ω α hα)
      have hneg := neg_log_inner_le_lyapunovFun hYW hβ
      have hexp_lt : Real.exp (-((n : ℝ) ^ 2) - A) < ⟪β, Xnc n u ω⟫_ℝ := by
        have hpos : 0 < ⟪β, Xnc n u ω⟫_ℝ := hY_eq ▸ (mem_openWeylChamber_iff.mp hYW) β hβ
        rw [← Real.log_lt_log_iff (Real.exp_pos _) hpos, Real.log_exp]
        rw [← hY_eq]; dsimp only [Fn, A] at hFu_lt ⊢; linarith
      linarith [show ε n ≤ Real.exp (-((n : ℝ) ^ 2) - A) from min_le_left _ _]
  -- Stopped coincidence `Xn n = Xn m` up to `τ n` for `n ≤ m`
  have hcoinc (n m : ℕ) (hnm : n ≤ m) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω → Xn n t ω = Xn m t ω := by
    refine eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped hB.ambientNullAugmentation hc
      (isMultiBrownianSDESolution_ambientNullAugmentation hc (hXn n))
      (isMultiBrownianSDESolution_ambientNullAugmentation hc (hXn m))
      EventuallyEq.rfl (hτ_stop n) (U := Set.univ) ?_ (oneSidedLipschitz_b_add_fKEps hA (hε_pos m))
    filter_upwards [hXnc_ind n] with ω hω s _ hsτ
    have hge_n : ∀ α ∈ Rpos, ε n ≤ ⟪α, Xn n s ω⟫_ℝ := fun α hα ↦ by
      rw [← hω s]; exact (hτ_lt n ω s hsτ α hα).le
    refine ⟨trivial, trivial, ?_, rfl⟩
    rw [fKEps_eq_fK_of_le hge_n, fKEps_eq_fK_of_le fun α hα ↦ (hε_anti hnm).trans (hge_n α hα)]
  -- Construct `X` as a genuinely `ℱ`-strongly predictable eventual-constancy limit of clamped `Xn`
  let Zn (n : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) := Xn n (min t T) ω
  have hZn_pred (n : ℕ) : IsStronglyPredictable ℱ (Zn n) :=
    isStronglyPredictable_clamp (hXn n).isStronglyPredictable T
  let Sconv : Set (ℝ≥0 × Ω) := {p | ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Zn m p.1 p.2 = Zn N p.1 p.2}
  have hSconv_meas : MeasurableSet[ℱ.predictable] Sconv := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [show Sconv = ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
        {p : ℝ≥0 × Ω | Function.uncurry (Zn m) p = Function.uncurry (Zn N) p} by
      ext p; simp [Sconv, Function.uncurry]]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun (hZn_pred m).measurable (hZn_pred N).measurable
  let X (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    if (t, ω) ∈ Sconv then limUnder atTop (fun n ↦ Zn n t ω) else ξ
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry X)
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n (p : ℝ≥0 × Ω) ↦ if p ∈ Sconv then Zn n p.1 p.2 else ξ)
      (fun n ↦ (hZn_pred n).ite hSconv_meas stronglyMeasurable_const) ?_
    rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p ∈ Sconv
    · obtain ⟨N, hN⟩ := hp
      have hp' : p ∈ Sconv := ⟨N, hN⟩
      have htend : Tendsto (fun m ↦ Zn m p.1 p.2) atTop (𝓝 (Zn N p.1 p.2)) :=
        tendsto_const_nhds.congr' ((Filter.eventually_atTop.mpr ⟨N, hN⟩).mono fun _ h ↦ h.symm)
      have hlim : limUnder atTop (fun m ↦ Zn m p.1 p.2) = Zn N p.1 p.2 := htend.limUnder_eq
      have hpair : (p.1, p.2) ∈ Sconv := hp'
      simpa only [Function.uncurry, X, hp', hpair, ↓reduceIte, hlim] using htend
    · have hpair : (p.1, p.2) ∉ Sconv := hp
      simpa only [Function.uncurry, X, hp, hpair, ↓reduceIte] using tendsto_const_nhds
  -- Full-measure stabilization event
  have hX_stab : ∀ᵐ ω ∂P, ∃ N : ℕ, τ N ω = (T : WithTop ℝ≥0) ∧
      (∀ t : ℝ≥0, X t ω = Zn N t ω) ∧
      (∀ t ≤ T, ∀ α ∈ Rpos, ε N ≤ ⟪α, X t ω⟫_ℝ) ∧
      (∀ n : ℕ, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = Xn n t ω) := by
    filter_upwards [hbc, ae_all_iff.mpr hXnc_ind,
      ae_all_iff.mpr fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦ hcoinc p.1.1 p.1.2 p.2]
      with ω ⟨N, hN⟩ hXc hco
    have hτN : τ N ω = (T : WithTop ℝ≥0) := hτ_eq_T_of_ρ N ω (hN N le_rfl)
    have hX_eq_ZN : ∀ t : ℝ≥0, X t ω = Zn N t ω := fun t ↦ by
      have hm_eq : ∀ m : ℕ, N ≤ m → Zn m t ω = Zn N t ω := fun m hNm ↦
        (hco ⟨(N, m), hNm⟩ (min t T) (min_le_right t T)
          (hτN ▸ WithTop.coe_le_coe.mpr (min_le_right t T))).symm
      have hp : (t, ω) ∈ Sconv := ⟨N, hm_eq⟩
      have htend : Tendsto (fun m ↦ Zn m t ω) atTop (𝓝 (Zn N t ω)) :=
        tendsto_const_nhds.congr' ((Filter.eventually_atTop.mpr ⟨N, hm_eq⟩).mono fun _ h ↦ h.symm)
      simp only [X, hp, ↓reduceIte, htend.limUnder_eq]
    refine ⟨N, hτN, hX_eq_ZN, fun t ht α hα ↦ ?_, fun n t ht htτ ↦ ?_⟩
    · rw [hX_eq_ZN t]; dsimp only [Zn]; rw [min_eq_left ht, ← hXc N t]
      exact hτ_ge N ω t (hτN ▸ WithTop.coe_le_coe.mpr ht) α hα
    · let m := max n N
      have h1 := hco ⟨(n, m), le_max_left n N⟩ t ht htτ
      have h2 := hco ⟨(N, m), le_max_right n N⟩ t ht (hτN ▸ WithTop.coe_le_coe.mpr ht)
      rw [hX_eq_ZN t]; dsimp only [Zn]; rw [min_eq_left ht, h2, ← h1]
  -- Verify `IsRadialDunklSolution hB Rpos T b σ k ξ X`
  have hX_W : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ openWeylChamber Rpos :=
    hX_stab.mono fun ω ⟨N, _, _, hge, _⟩ t ht ↦ mem_openWeylChamber_iff.mpr fun α hα ↦
      lt_of_lt_of_le (hε_pos N) (hge t ht α hα)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hX_stab, ae_all_iff.mpr fun n ↦ (hXn n).ae_continuous]
      with ω ⟨N, _, hEq, _, _⟩ hcN
    rw [show (fun t ↦ X t ω) = fun t ↦ Xn N (min t T) ω from funext hEq]
    exact (hcN N).comp (continuous_id.min continuous_const)
  have hX_drift_int (i : Fin d) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω) + fK Rpos k s (X s ω)).ofLp i)
        (Set.Iic T) nnvolume := by
    filter_upwards [hX_stab, ae_all_iff.mpr fun n ↦ (hXn n).ae_integrableOn_drift i]
      with ω ⟨N, _, hEq, hge, _⟩ hInt
    refine (hInt N).congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    have hsT : s ≤ T := hs
    have hXs : X s ω = Xn N s ω := by rw [hEq s]; dsimp only [Zn]; rw [min_eq_left hsT]
    dsimp only; rw [← hXs, fKEps_eq_fK_of_le (hge s hsT)]
  have hX_diff_bi (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (fun s ω ↦ clipTime T σ s (X s ω) i j) :=
    brownianIntegrable_clipTime_sigma hA hne hX_pred i j
  have hXn_diff_bi (n : ℕ) (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (fun s ω ↦ clipTime T σ s (Xn n s ω) i j) :=
    brownianIntegrable_clipTime_sigma hA hne (hXn n).isStronglyPredictable i j
  have hIto_eq (n : ℕ) (i : Fin d) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω →
        multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (X s ω') i j) t ω =
          multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (Xn n s ω') i j) t ω :=
    multiLocalItoIntegral_eq_on_stopped_ae hB hc (hX_diff_bi i) (hXn_diff_bi n i)
      (hτ_stop n) (hτ_leT n)
      (hX_stab.mono fun ω hω s hs hsτ j ↦ by
        rcases hω with ⟨_, _, _, _, hmatch⟩; rw [hmatch n s hs hsτ])
  have hX_eq_coord (i : Fin d) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = ξ.ofLp i +
        ∫ s in Set.Iic t, (b s (X s ω) + fK Rpos k s (X s ω)).ofLp i ∂nnvolume +
        multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (X s ω') i j) t ω := by
    filter_upwards [hX_stab, ae_all_iff.mpr fun n ↦ (hXn n).ae_eq_coord i,
      ae_all_iff.mpr fun n ↦ hIto_eq n i] with ω ⟨N, hτN, hEq, hge, _⟩ hcoord hito t ht
    have hXt : X t ω = Xn N t ω := by rw [hEq t]; dsimp only [Zn]; rw [min_eq_left ht]
    rw [hXt, hcoord N t ht, hito N t ht (hτN ▸ WithTop.coe_le_coe.mpr ht)]
    congr 2
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hsT : s ≤ T := (show s ≤ t from hs).trans ht
    have hXs : X s ω = Xn N s ω := by rw [hEq s]; dsimp only [Zn]; rw [min_eq_left hsT]
    rw [← hXs, fKEps_eq_fK_of_le (hge s hsT)]
  have hX_sol : IsRadialDunklSolution hB Rpos T b σ k ξ X :=
    (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mpr
      ⟨hX_W, isMultiBrownianSDESolution_iff.mpr
        ⟨hX_pred, hX_cont, hX_drift_int,
          fun i j ↦ (hX_diff_bi i j).locallyBrownianIntegrable, hX_eq_coord⟩⟩
  exact ⟨X, hX_sol, fun Y hY ↦ radialDunkl_unique hB hc hA hY hX_sol,
    fun p hp ↦ radialDunkl_moment_bound hB hc hA hne hX_sol hp⟩

end

end Papers.arxiv_2410_10457

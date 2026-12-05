module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.SteinSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Ornstein--Uhlenbeck Resolvent and Higher-Order Regularity Machinery

Parameterized Ornstein--Uhlenbeck resolvent `barbourGen` on finite-dimensional real inner product
spaces, Gaussian slice integrability under polynomial growth, direct parametric differentiation,
Bismut-type differentiation of bounded derivatives, and inductive $C^{m+1}$ smoothness and
iterated derivative formulas for Thomas A. Courtade and Max Fathi, *Stability of the
Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.ouSigma_le_one`,
  `Papers.arxiv_2405_01441.ou_arg_norm_le`: basic Ornstein--Uhlenbeck coefficient and argument
  norm estimates.
- `Papers.arxiv_2405_01441.finiteDimensional_continuousMultilinearMap`: finite-dimensionality of
  spaces of continuous multilinear endomorphisms $E [\times m]\to_L[\mathbb{R}] E$.
- `Papers.arxiv_2405_01441.barbourGen`, `Papers.arxiv_2405_01441.barbourGen_def`:
  generalized Ornstein--Uhlenbeck resolvent
  $x \mapsto \int_0^\infty e^{-r t} P_t G(x)\,dt$.
- `Papers.arxiv_2405_01441.exists_norm_poly_bound_of_iteratedFDeriv_le`,
  `Papers.arxiv_2405_01441.integrable_gaussian_poly_slice`,
  `Papers.arxiv_2405_01441.integrableOn_barbourGen_of_poly`: polynomial growth and Gaussian
  slice / improper time integrability for `barbourGen`.
- `Papers.arxiv_2405_01441.hasFDerivAt_barbourGen_direct`,
  `Papers.arxiv_2405_01441.hasFDerivAt_and_contDiff_one_barbourGen_of_bounded`,
  `Papers.arxiv_2405_01441.contDiff_succ_and_iteratedFDeriv_barbourGen`: Fréchet
  differentiability, Bismut smoothing, and inductive $C^{m+1}$ iterated derivative formulas.

## Source correspondence

- `main.tex`, Section 3.2 (`lines 474--487`, Lemma 3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

universe u

/-- Upper bound $\sqrt{1 - e^{-2 t}} \le 1$ on the Ornstein--Uhlenbeck noise scale. -/
theorem ouSigma_le_one (t : ℝ) : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 := by
  have h1 : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
  simpa using Real.sqrt_le_sqrt h1

/-- Triangle bound $\|e^{-t} x + \sqrt{1 - e^{-2 t}} z\| \le \|x\| + \|z\|$ for $t \ge 0$. -/
theorem ou_arg_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ}
    (ht : 0 ≤ t) (x z : E) :
    ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z‖ ≤ ‖x‖ + ‖z‖ := by
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsig : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 := ouSigma_le_one t
  calc ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z‖
      ≤ ‖Real.exp (-t) • x‖ + ‖Real.sqrt (1 - Real.exp (-2 * t)) • z‖ := norm_add_le _ _
    _ = Real.exp (-t) * ‖x‖ + Real.sqrt (1 - Real.exp (-2 * t)) * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 1 * ‖x‖ + 1 * ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hexp (norm_nonneg x))
          (mul_le_mul_of_nonneg_right hsig (norm_nonneg z))
    _ = ‖x‖ + ‖z‖ := by ring

section BarbourGenMachinery

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

omit [MeasurableSpace E] in
/-- Finite-dimensionality of $m$-multilinear continuous maps $E [\times m] \to_L[\mathbb{R}] E$.
-/
theorem finiteDimensional_continuousMultilinearMap :
    ∀ (m : ℕ), FiniteDimensional ℝ (E [×m]→L[ℝ] E)
  | 0 => (continuousMultilinearCurryFin0 ℝ E E).symm.toLinearEquiv.finiteDimensional
  | n + 1 => by
      have := finiteDimensional_continuousMultilinearMap n
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) ↦ E) E).symm.toLinearEquiv.finiteDimensional

/-- Generalized Ornstein--Uhlenbeck resolvent
$\int_0^\infty e^{-r t} \int_E G(e^{-t} x + \sqrt{1 - e^{-2 t}} z)\,d\gamma(z)\,dt$. -/
def barbourGen {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) (G : E → W) (x : E) : W :=
  ∫ t in Ioi (0 : ℝ),
    Real.exp (-(r * t)) •
      ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E

/-- Definitional unfolding of `barbourGen`. -/
theorem barbourGen_def {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) (G : E → W) (x : E) :
    barbourGen r G x =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-(r * t)) •
          ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
            ∂stdGaussian E := by
  rfl

section WithBorel

variable [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_poly_bound_of_fderiv_poly_bound {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {G : E → W} (hG_diff : Differentiable ℝ G) {C : ℝ} (hC : 0 ≤ C)
    {p : ℕ} (hdG_poly : ∀ y, ‖fderiv ℝ G y‖ ≤ C * (1 + ‖y‖) ^ p) (y : E) :
    ‖G y‖ ≤ (‖G 0‖ + C) * (1 + ‖y‖) ^ (p + 1) := by
  have hmvt : ‖G y - G 0‖ ≤ (C * (1 + ‖y‖) ^ p) * ‖y - 0‖ := by
    refine (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG_diff z) (fun z hz ↦ ?_) (Metric.mem_closedBall_self (norm_nonneg y))
      (by simp [Metric.mem_closedBall])
    have hz_le : ‖z‖ ≤ ‖y‖ := by simpa [Metric.mem_closedBall] using hz
    exact (hdG_poly z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) p) hC)
  have htri : ‖G y‖ ≤ ‖G 0‖ + ‖G y - G 0‖ := by
    simpa [add_comm] using norm_le_norm_sub_add (G y) (G 0)
  have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (p + 1) := one_le_pow₀ (by linarith [norm_nonneg y])
  have h2 : (C * (1 + ‖y‖) ^ p) * ‖y‖ ≤ C * (1 + ‖y‖) ^ (p + 1) := by
    calc (C * (1 + ‖y‖) ^ p) * ‖y‖
        ≤ (C * (1 + ‖y‖) ^ p) * (1 + ‖y‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C * (1 + ‖y‖) ^ (p + 1) := by ring
  rw [sub_zero] at hmvt
  calc ‖G y‖ ≤ ‖G 0‖ + (C * (1 + ‖y‖) ^ p) * ‖y‖ := htri.trans (add_le_add_right hmvt _)
    _ ≤ ‖G 0‖ * (1 + ‖y‖) ^ (p + 1) + C * (1 + ‖y‖) ^ (p + 1) :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) h1) h2
    _ = (‖G 0‖ + C) * (1 + ‖y‖) ^ (p + 1) := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A $C^m$ map with uniformly bounded $m$-th iterated derivative has at most degree-$m$
polynomial growth. -/
theorem exists_norm_poly_bound_of_iteratedFDeriv_le :
    ∀ {m : ℕ} {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W},
      ContDiff ℝ m G →
      (∃ B, ∀ y, ‖iteratedFDeriv ℝ m G y‖ ≤ B) →
      ∃ C, 0 ≤ C ∧ ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ m
  | 0, _, _, _, G, _, ⟨B, hB⟩ => by
      refine ⟨max B 0, le_max_right B 0, fun y ↦ ?_⟩
      rw [pow_zero, mul_one, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hB y).trans (le_max_left B 0)
  | n + 1, W, _, _, G, hG, ⟨B, hB⟩ => by
      have hG' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := by simpa [Nat.cast_succ] using hG
      have hdG : ContDiff ℝ n (fderiv ℝ G) := (contDiff_succ_iff_fderiv.mp hG').2.2
      have hdiff : Differentiable ℝ G := (contDiff_succ_iff_fderiv.mp hG').1
      obtain ⟨C₁, hC₁, hfd_bd⟩ :=
        exists_norm_poly_bound_of_iteratedFDeriv_le (W := E →L[ℝ] W) hdG
          ⟨B, fun y ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hB y⟩
      exact ⟨‖G 0‖ + C₁, add_nonneg (norm_nonneg _) hC₁,
        norm_poly_bound_of_fderiv_poly_bound hdiff hC₁ hfd_bd⟩

/-- Gaussian slice integrability and norm bound for continuous maps of polynomial growth. -/
theorem integrable_gaussian_poly_slice {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {G : E → W} (hG_cont : Continuous G) {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hG_poly : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ p) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Integrable
        (fun z ↦ G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))
        (stdGaussian E) ∧
      ‖∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E‖ ≤
        C * ∫ z : E, (1 + ‖x‖ + ‖z‖) ^ p ∂stdGaussian E := by
  have hdom : Integrable (fun z : E ↦ C * (1 + ‖x‖ + ‖z‖) ^ p) (stdGaussian E) :=
    (integrable_const_add_norm_pow_stdGaussian p (1 + ‖x‖)).const_mul C
  have hpt (z : E) :
      ‖G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)‖ ≤
        C * (1 + ‖x‖ + ‖z‖) ^ p := by
    refine (hG_poly _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by linarith [ou_arg_norm_le ht x z]) p
  have hint : Integrable
      (fun z ↦ G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))
      (stdGaussian E) :=
    hdom.mono' (hG_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  calc ‖∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E‖
      ≤ ∫ z, ‖G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)‖ ∂stdGaussian E :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (1 + ‖x‖ + ‖z‖) ^ p ∂stdGaussian E :=
        integral_mono hint.norm hdom hpt
    _ = C * ∫ z : E, (1 + ‖x‖ + ‖z‖) ^ p ∂stdGaussian E := integral_const_mul _ _

/-- Integrability on $(0, \infty)$ of the integrand defining `barbourGen r G x` when $r > 0$
and $G$ has polynomial growth. -/
theorem integrableOn_barbourGen_of_poly {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {r : ℝ} (hr : 0 < r) {G : E → W} (hG_cont : Continuous G)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hG_poly : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ p) (x : E) :
    IntegrableOn
      (fun t : ℝ ↦
        Real.exp (-(r * t)) •
          ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E)
      (Ioi 0) volume := by
  let K : ℝ := C * ∫ z : E, (1 + ‖x‖ + ‖z‖) ^ p ∂stdGaussian E
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        Real.exp (-(r * t)) •
          ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E)
      (volume.restrict (Ioi 0)) := by
    have hcont_slice : Continuous fun t : ℝ ↦
        ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E := by
      rw [continuous_iff_continuousAt]
      intro t₀
      let R : ℝ := Real.exp (|t₀| + 1) * ‖x‖ + 1
      have hdom : Integrable (fun z : E ↦ C * (R + ‖z‖) ^ p) (stdGaussian E) :=
        (integrable_const_add_norm_pow_stdGaussian p R).const_mul C
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ C * (R + ‖z‖) ^ p)
        (Eventually.of_forall fun t ↦ (hG_cont.comp (by fun_prop)).aestronglyMeasurable)
        ?_ hdom (ae_of_all _ fun z ↦
          (hG_cont.comp (by fun_prop : Continuous fun t : ℝ ↦
            Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine ae_of_all _ fun z ↦ (hG_poly _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine pow_le_pow_left₀ (by positivity) ?_ p
      have hlt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hneg_t : -t ≤ |t₀| + 1 := by
        linarith [neg_abs_le t₀, abs_sub_comm t t₀, abs_le.mp hlt.le]
      have hexp : Real.exp (-t) ≤ Real.exp (|t₀| + 1) := Real.exp_le_exp.mpr hneg_t
      have hsig : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 := ouSigma_le_one t
      have htri : ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z‖ ≤
          Real.exp (|t₀| + 1) * ‖x‖ + ‖z‖ := by
        calc ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z‖
            ≤ ‖Real.exp (-t) • x‖ + ‖Real.sqrt (1 - Real.exp (-2 * t)) • z‖ := norm_add_le _ _
          _ = Real.exp (-t) * ‖x‖ + Real.sqrt (1 - Real.exp (-2 * t)) * ‖z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ Real.exp (|t₀| + 1) * ‖x‖ + 1 * ‖z‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hexp (norm_nonneg x))
                (mul_le_mul_of_nonneg_right hsig (norm_nonneg z))
          _ = Real.exp (|t₀| + 1) * ‖x‖ + ‖z‖ := by ring
      dsimp [R]
      linarith
    have hexp_cont : Continuous fun t : ℝ ↦ Real.exp (-(r * t)) := by fun_prop
    exact (hexp_cont.smul hcont_slice).aestronglyMeasurable
  refine ((integrableOn_exp_neg_c_Ioi hr).const_mul K).mono' hmeas ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm K]
  exact mul_le_mul_of_nonneg_left
    ((integrable_gaussian_poly_slice hG_cont hC hG_poly (le_of_lt ht) x).2)
    (Real.exp_pos _).le

/-- Direct differentiation under the integral sign for `barbourGen`: for $r > 0$ and
$G \in C^1$ with polynomially bounded derivative,
$D(\mathrm{barbourGen}\;r\;G)(x_0) = \mathrm{barbourGen}\;(r + 1)\;(D G)(x_0)$. -/
theorem hasFDerivAt_barbourGen_direct {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ} (hr : 0 < r) {G : E → W}
    (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hdG_poly : ∀ y, ‖fderiv ℝ G y‖ ≤ C * (1 + ‖y‖) ^ p) (x₀ : E) :
    HasFDerivAt (barbourGen r G) (barbourGen (r + 1) (fderiv ℝ G) x₀) x₀ := by
  have hdG_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hG_diff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hG_poly : ∀ y, ‖G y‖ ≤ (‖G 0‖ + C) * (1 + ‖y‖) ^ (p + 1) :=
    norm_poly_bound_of_fderiv_poly_bound hG_diff hC hdG_poly
  let Gslice (x : E) (t : ℝ) : W :=
    Real.exp (-(r * t)) •
      ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E
  let Gslice' (x : E) (t : ℝ) : E →L[ℝ] W :=
    Real.exp (-((r + 1) * t)) •
      ∫ z, fderiv ℝ G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E
  have hslice_fd {t : ℝ} (ht : 0 ≤ t) (x : E) :
      HasFDerivAt (fun x' ↦ Gslice x' t) (Gslice' x t) x := by
    let α := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Fz (x' : E) (z : E) : W := G (α • x' + σ • z)
    let Fz' (x' : E) (z : E) : E →L[ℝ] W := α • fderiv ℝ G (α • x' + σ • z)
    have hF_int : Integrable (Fz x) (stdGaussian E) :=
      (integrable_gaussian_poly_slice hG.continuous (add_nonneg (norm_nonneg _) hC)
        hG_poly ht x).1
    let bnd : E → ℝ := fun z ↦ C * (1 + (‖x‖ + 1) + ‖z‖) ^ p
    have hbnd_int : Integrable bnd (stdGaussian E) :=
      (integrable_const_add_norm_pow_stdGaussian p (1 + (‖x‖ + 1))).const_mul C
    have hinner : HasFDerivAt (fun x' ↦ ∫ z, Fz x' z ∂stdGaussian E)
        (∫ z, Fz' x z ∂stdGaussian E) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := Fz) (F' := Fz')
        (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun x' ↦ (hG.continuous.comp
          (by fun_prop : Continuous fun z : E ↦ α • x' + σ • z)).aestronglyMeasurable)
        hF_int
        (((hdG_cont.comp
          (by fun_prop : Continuous fun z : E ↦ α • x + σ • z)).const_smul α).aestronglyMeasurable)
        (ae_of_all _ fun z x' hx' ↦ ?_)
        hbnd_int
        (ae_of_all _ fun z x' _ ↦ ?_)
      · dsimp [Fz']
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hα1 : α ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hx'1 : ‖x'‖ ≤ ‖x‖ + 1 := by
          have hd : ‖x' - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
          linarith [norm_le_norm_sub_add x' x]
        calc α * ‖fderiv ℝ G (α • x' + σ • z)‖
            ≤ 1 * (C * (1 + (‖x'‖ + ‖z‖)) ^ p) := by
              refine mul_le_mul hα1 ((hdG_poly _).trans (mul_le_mul_of_nonneg_left ?_ hC))
                (norm_nonneg _) zero_le_one
              exact pow_le_pow_left₀ (by positivity) (by linarith [ou_arg_norm_le ht x' z]) p
          _ ≤ bnd z := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) p) hC
      · have haff : HasFDerivAt (fun x'' : E ↦ α • x'' + σ • z)
            (α • ContinuousLinearMap.id ℝ E) x' := by
          simpa using ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul α).add_const (σ • z)
        refine ((hG_diff (α • x' + σ • z)).hasFDerivAt.comp x' haff).congr_fderiv ?_
        ext v; simp [Fz']
    dsimp [Fz'] at hinner
    rw [integral_smul] at hinner
    refine (hinner.const_smul (Real.exp (-(r * t)))).congr_fderiv ?_
    dsimp [Gslice', α, σ]
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hint_G := integrableOn_barbourGen_of_poly hr hG.continuous
    (add_nonneg (norm_nonneg _) hC) hG_poly x₀
  have hint_dG := integrableOn_barbourGen_of_poly (by linarith : 0 < r + 1) hdG_cont hC
    hdG_poly x₀
  let K : ℝ := C * ∫ z : E, (1 + (‖x₀‖ + 1) + ‖z‖) ^ p ∂stdGaussian E
  have hdom_t : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-((r + 1) * t))) (Ioi 0) volume :=
    (integrableOn_exp_neg_c_Ioi (by linarith : 0 < r + 1)).const_mul K
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := Gslice) (F' := Gslice')
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      (integrableOn_barbourGen_of_poly hr hG.continuous
        (add_nonneg (norm_nonneg _) hC) hG_poly x).aestronglyMeasurable)
    hint_G
    hint_dG.aestronglyMeasurable
    ?_
    hdom_t
    ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x hx
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith [norm_le_norm_sub_add x x₀]
    dsimp [Gslice']
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine ((integrable_gaussian_poly_slice hdG_cont hC hdG_poly (le_of_lt ht) x).2).trans ?_
    refine mul_le_mul_of_nonneg_left (integral_mono
      (integrable_const_add_norm_pow_stdGaussian p (1 + ‖x‖))
      (integrable_const_add_norm_pow_stdGaussian p (1 + (‖x₀‖ + 1))) fun z ↦ ?_) hC
    exact pow_le_pow_left₀ (by positivity) (by linarith) p
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x _
    exact hslice_fd (le_of_lt ht) x

/-- Bismut-type $C^1$ smoothing and Fréchet derivative representation for `barbourGen r H` when
$r \ge 1$ and $H$ is continuous and uniformly bounded. -/
theorem hasFDerivAt_and_contDiff_one_barbourGen_of_bounded {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ} (hr : 1 ≤ r)
    {H : E → W} (hH_cont : Continuous H) {B : ℝ} (hB0 : 0 ≤ B) (hH_bd : ∀ y, ‖H y‖ ≤ B) :
    ContDiff ℝ 1 (barbourGen r H) ∧
      ∀ x : E,
        fderiv ℝ (barbourGen r H) x =
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (-((r + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t))) •
              ∫ z, (innerSL ℝ z).smulRight
                (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))
                ∂stdGaussian E := by
  have hr_pos : 0 < r := by linarith
  have hnorm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_stdGaussian (E := E) 1
  let Mz : ℝ := B * ∫ z : E, ‖z‖ ∂stdGaussian E
  let sliceF (x : E) (t : ℝ) : W :=
    Real.exp (-(r * t)) •
      ∫ z, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E
  let sliceF' (x : E) (t : ℝ) : E →L[ℝ] W :=
    (Real.exp (-((r + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t))) •
      ∫ z, (innerSL ℝ z).smulRight
        (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E
  have hinner_cont {t : ℝ} : Continuous fun x : E ↦
      ∫ z, (innerSL ℝ z).smulRight
        (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hbil := (ContinuousLinearMap.smulRightL ℝ E W).continuous₂
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ B * ‖z‖)
      (Eventually.of_forall fun x ↦
        (hbil.comp ((innerSL ℝ).continuous.prodMk
          (hH_cont.comp (by fun_prop)))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun z ↦ ?_)
      (hnorm1.const_mul B)
      (ae_of_all _ fun z ↦ ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_bd _) (norm_nonneg z)
    · let smulZ : W →L[ℝ] (E →L[ℝ] W) := ContinuousLinearMap.smulRightL ℝ E W (innerSL ℝ z)
      have hc : Continuous fun x : E ↦
          smulZ (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) :=
        smulZ.continuous.comp (hH_cont.comp (by fun_prop))
      exact hc.continuousAt
  have hinner_norm (t : ℝ) (x : E) :
      ‖∫ z, (innerSL ℝ z).smulRight
          (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E‖ ≤ Mz := by
    have hbil := (ContinuousLinearMap.smulRightL ℝ E W).continuous₂
    have hint : Integrable (fun z ↦ (innerSL ℝ z).smulRight
        (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))) (stdGaussian E) := by
      refine (hnorm1.const_mul B).mono'
        (hbil.comp ((innerSL ℝ).continuous.prodMk
          (hH_cont.comp (by fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_bd _) (norm_nonneg z)
    calc ‖∫ z, (innerSL ℝ z).smulRight
            (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E‖
        ≤ ∫ z, ‖(innerSL ℝ z).smulRight
            (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))‖ ∂stdGaussian E :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, B * ‖z‖ ∂stdGaussian E := by
          refine integral_mono hint.norm (hnorm1.const_mul B) fun z ↦ ?_
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_bd _) (norm_nonneg z)
      _ = Mz := integral_const_mul _ _
  have hpref_le {t : ℝ} (ht : 0 < t) :
      Real.exp (-((r + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t)) ≤
        Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) := by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    nlinarith
  have hsliceF'_meas (x : E) :
      AEStronglyMeasurable (sliceF' x) (volume.restrict (Ioi 0)) := by
    have hbil := (ContinuousLinearMap.smulRightL ℝ E W).continuous₂
    have hcont_t : Continuous fun t : ℝ ↦
        ∫ z, (innerSL ℝ z).smulRight
          (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ B * ‖z‖)
        (Eventually.of_forall fun t ↦
          (hbil.comp ((innerSL ℝ).continuous.prodMk
            (hH_cont.comp (by fun_prop)))).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_bd _) (norm_nonneg z))
        (hnorm1.const_mul B)
        (ae_of_all _ fun z ↦ ?_)
      let smulZ : W →L[ℝ] (E →L[ℝ] W) := ContinuousLinearMap.smulRightL ℝ E W (innerSL ℝ z)
      have hc : Continuous fun t : ℝ ↦
          smulZ (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) :=
        smulZ.continuous.comp (hH_cont.comp (by fun_prop))
      exact hc.continuousAt
    have hpref_meas : Measurable fun t : ℝ ↦
        Real.exp (-((r + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t)) := by fun_prop
    exact (hpref_meas.smul hcont_t.measurable).aestronglyMeasurable
  have hfd_all (x₀ : E) :
      HasFDerivAt (barbourGen r H) (∫ t in Ioi (0 : ℝ), sliceF' x₀ t) x₀ := by
    have hH_poly : ∀ y, ‖H y‖ ≤ B * (1 + ‖y‖) ^ 0 := fun y ↦ by simpa using hH_bd y
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := sliceF) (F' := sliceF')
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦
        (integrableOn_barbourGen_of_poly hr_pos hH_cont hB0 hH_poly x).aestronglyMeasurable)
      (integrableOn_barbourGen_of_poly hr_pos hH_cont hB0 hH_poly x₀)
      (hsliceF'_meas x₀)
      ?_
      (integrableOn_bismut_Ioi.const_mul Mz)
      ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x _
      dsimp [sliceF']
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
        mul_comm Mz]
      exact mul_le_mul (hpref_le ht) (hinner_norm t x) (norm_nonneg _)
        (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x _
      have hσ_pos : 0 < Real.sqrt (1 - Real.exp (-2 * t)) := by
        apply Real.sqrt_pos.mpr
        have hlt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.out])
        linarith
      have hconv := hasFDerivAt_gaussian_conv hH_cont hB0 le_rfl
        (fun y ↦ by simpa using hH_bd y) (Real.exp (-t)) hσ_pos x
      refine (hconv.const_smul (Real.exp (-(r * t)))).congr_fderiv ?_
      dsimp [sliceF']
      rw [smul_smul]
      congr 1
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
  have hdiff : Differentiable ℝ (barbourGen r H) := fun x ↦ (hfd_all x).differentiableAt
  have hfderiv_eq (x : E) : fderiv ℝ (barbourGen r H) x = ∫ t in Ioi (0 : ℝ), sliceF' x t :=
    (hfd_all x).fderiv
  have hfderiv_cont : Continuous (fderiv ℝ (barbourGen r H)) := by
    rw [funext hfderiv_eq, continuous_iff_continuousAt]
    intro x₀
    refine tendsto_integral_filter_of_dominated_convergence (F := sliceF')
      (fun t ↦ Mz * (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))))
      (Eventually.of_forall hsliceF'_meas)
      (Eventually.of_forall fun x ↦ ?_)
      (integrableOn_bismut_Ioi.const_mul Mz)
      ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      dsimp [sliceF']
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
        mul_comm Mz]
      exact mul_le_mul (hpref_le ht) (hinner_norm t x) (norm_nonneg _)
        (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t _
      exact ((hinner_cont (t := t)).continuousAt (x := x₀)).const_smul
        (Real.exp (-((r + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t)))
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨hdiff, hfderiv_cont⟩, hfderiv_eq⟩

/-- Inductive $C^{m+1}$ smoothness and iterated derivative identity for `barbourGen r G`. -/
theorem contDiff_succ_and_iteratedFDeriv_barbourGen :
    ∀ (m : ℕ) {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {r : ℝ}, 1 ≤ r → ∀ {G : E → W}, ContDiff ℝ m G →
      (∃ B, ∀ y, ‖iteratedFDeriv ℝ m G y‖ ≤ B) →
      ContDiff ℝ (m + 1) (barbourGen r G) ∧
        ∀ x : E, iteratedFDeriv ℝ m (barbourGen r G) x =
          barbourGen (r + m) (iteratedFDeriv ℝ m G) x
  | 0, W, _, _, _, r, hr, G, hG, ⟨B, hB⟩ => by
      have hG_cont : Continuous G := hG.continuous
      have hG_bd : ∀ y, ‖G y‖ ≤ max B 0 := fun y ↦ by
        rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
        exact (hB y).trans (le_max_left B 0)
      refine ⟨(hasFDerivAt_and_contDiff_one_barbourGen_of_bounded hr hG_cont
        (le_max_right B 0) hG_bd).1, fun x ↦ ?_⟩
      simp only [Nat.cast_zero, add_zero]
      let L₀ : W →L[ℝ] (E [×0]→L[ℝ] W) :=
        (continuousMultilinearCurryFin0 ℝ E W).symm.toLinearIsometry.toContinuousLinearMap
      have hG_poly : ∀ y, ‖G y‖ ≤ max B 0 * (1 + ‖y‖) ^ 0 := fun y ↦ by simpa using hG_bd y
      have hint_t := integrableOn_barbourGen_of_poly (by linarith : 0 < r) hG_cont
        (le_max_right B 0) hG_poly x
      calc iteratedFDeriv ℝ 0 (barbourGen r G) x
          = L₀ (barbourGen r G x) := rfl
        _ = ∫ t in Ioi (0 : ℝ), L₀ (Real.exp (-(r * t)) •
              ∫ z, G (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
                ∂stdGaussian E) := (L₀.integral_comp_comm hint_t).symm
        _ = barbourGen r (iteratedFDeriv ℝ 0 G) x := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            rw [map_smul]
            congr 1
            have hint_z := (integrable_gaussian_poly_slice hG_cont (le_max_right B 0)
              hG_poly (le_of_lt ht) x).1
            exact (L₀.integral_comp_comm hint_z).symm
  | n + 1, W, _, _, _, r, hr, G, hG, ⟨B, hB⟩ => by
      have hG' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := by simpa [Nat.cast_succ] using hG
      have hdG : ContDiff ℝ n (fderiv ℝ G) := (contDiff_succ_iff_fderiv.mp hG').2.2
      have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      obtain ⟨C₁, hC₁, hdG_poly⟩ :=
        exists_norm_poly_bound_of_iteratedFDeriv_le (W := E →L[ℝ] W) hdG
          ⟨B, fun y ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hB y⟩
      have hfd_eq : fderiv ℝ (barbourGen r G) = barbourGen (r + 1) (fderiv ℝ G) :=
        funext fun x ↦ (hasFDerivAt_barbourGen_direct (by linarith) hG1 hC₁ hdG_poly x).fderiv
      have hdiff : Differentiable ℝ (barbourGen r G) :=
        fun x ↦ (hasFDerivAt_barbourGen_direct (by linarith) hG1 hC₁ hdG_poly x).differentiableAt
      obtain ⟨hcd_ih, hiter_ih⟩ := contDiff_succ_and_iteratedFDeriv_barbourGen n
        (W := E →L[ℝ] W) (r := r + 1) (by linarith) hdG
        ⟨B, fun y ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hB y⟩
      have hcd_out : ContDiff ℝ ((n + 1 : WithTop ℕ∞) + 1) (barbourGen r G) := by
        refine contDiff_succ_iff_fderiv.mpr ⟨hdiff, by simp, ?_⟩
        rw [hfd_eq]
        simpa [Nat.cast_succ] using hcd_ih
      refine ⟨by simpa [Nat.cast_succ] using hcd_out, fun x ↦ ?_⟩
      let Lᵣ : (E [×n]→L[ℝ] (E →L[ℝ] W)) →L[ℝ] (E [×(n + 1)]→L[ℝ] W) :=
        (continuousMultilinearCurryRightEquiv' ℝ n E W).symm.toLinearIsometry.toContinuousLinearMap
      obtain ⟨C₂, hC₂, hiter_poly⟩ := exists_norm_poly_bound_of_iteratedFDeriv_le
        (m := 0) (W := E [×n]→L[ℝ] (E →L[ℝ] W)) (G := iteratedFDeriv ℝ n (fderiv ℝ G))
        (contDiff_zero.mpr (hdG.continuous_iteratedFDeriv le_rfl))
        ⟨B, fun y ↦ by
          rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_fderiv]
          exact hB y⟩
      have hint_t := integrableOn_barbourGen_of_poly (by linarith : 0 < r + 1 + n)
        (hdG.continuous_iteratedFDeriv le_rfl) hC₂ hiter_poly x
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd_eq, hiter_ih x]
      change Lᵣ (barbourGen (r + 1 + ↑n) (iteratedFDeriv ℝ n (fderiv ℝ G)) x) = _
      have hr_cast : r + 1 + (n : ℝ) = r + ↑(n + 1) := by push_cast; ring
      rw [hr_cast] at hint_t ⊢
      dsimp only [barbourGen]
      rw [← Lᵣ.integral_comp_comm hint_t]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [map_smul]
      congr 1
      have hint_z := (integrable_gaussian_poly_slice (hdG.continuous_iteratedFDeriv le_rfl)
        hC₂ hiter_poly (le_of_lt ht) x).1
      refine (Lᵣ.integral_comp_comm hint_z).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_right]
      rfl

end WithBorel

end BarbourGenMachinery

end Papers.arxiv_2405_01441

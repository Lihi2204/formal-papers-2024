module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.GeneralTheorem
public import Papers.arxiv_2405_11363.Sobolev
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Recovery of Solutions of the Heat Equation

Formalizes Section 4 ("Recovery of the solution of the heat equation", lines 462–502) of
K. Yu. Osipenko's *Optimal recovery of linear operators from information of random functions*
(`main.tex`).

Starting from the whole-line Sobolev space $W_2^r(\mathbb{R})$ (`r ≥ 1`), the heat semigroup
`Papers.arxiv_2405_11363.heatSol` solves the Cauchy problem $\partial_t u = \partial_x^2 u$ on
$[0, \infty) \times \mathbb{R}$ with $u(0, \cdot) = u_0$ both in $L_2(\mathbb{R})$ and via a
classical smooth-for-$t > 0$ representative. In Fourier space
(`Papers.arxiv_2405_11363.fourierL2`), the evolution at time $T \ge 0$ is multiplication by
$e^{-\lambda^2 T}$, reducing the optimal recovery problem for $u(T, \cdot)$ from noisy Fourier
observations $Y_\delta(Fu_0)$ to the Section 2 multiplier recovery problem with weight
$\nu(t) = (2\pi)^{-1} t^{2r}$ and symbol $\mu(t) = (2\pi)^{-1/2} e^{-t^2 T}$.

## Main declarations

* **Heat semigroup solution and classical Cauchy problem**:
  `Papers.arxiv_2405_11363.heatSol`, `Papers.arxiv_2405_11363.heatSol_def`,
  `Papers.arxiv_2405_11363.heatSol_zero`, `Papers.arxiv_2405_11363.heatSol_ae_eq_convolution`,
  `Papers.arxiv_2405_11363.tendsto_heatSol_nhdsWithin_zero`,
  `Papers.arxiv_2405_11363.exists_classical_heat_solution`.
* **Fourier multiplier representation**:
  `Papers.arxiv_2405_11363.fourierL2_heatSol`, `Papers.arxiv_2405_11363.coeFn_fourierL2_heatSol`.
* **Canonical Section 4 optimal recovery objects**:
  `Papers.arxiv_2405_11363.heatWeightNu`, `Papers.arxiv_2405_11363.heatWeightNu_def`,
  `Papers.arxiv_2405_11363.heatMultiplierMu`, `Papers.arxiv_2405_11363.heatMultiplierMu_def`,
  `Papers.arxiv_2405_11363.heatMethodErrorSq`, `Papers.arxiv_2405_11363.heatMethodErrorSq_def`,
  `Papers.arxiv_2405_11363.heatMethodError`, `Papers.arxiv_2405_11363.heatMethodError_def`,
  `Papers.arxiv_2405_11363.heatMethodError_nonneg`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryErrorSq`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryErrorSq_def`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryError`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryError_def`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryError_nonneg`,
  `Papers.arxiv_2405_11363.heatCutoffObjective`,
  `Papers.arxiv_2405_11363.heatCutoffObjective_def`,
  `Papers.arxiv_2405_11363.heatCutoffObjective_zero`,
  `Papers.arxiv_2405_11363.heatOptimalWeight`, `Papers.arxiv_2405_11363.heatOptimalWeight_def`,
  `Papers.arxiv_2405_11363.heatOptimalWeight_nonneg`,
  `Papers.arxiv_2405_11363.heatOptimalWeight_le_one`,
  `Papers.arxiv_2405_11363.heatOptimalMethod`, `Papers.arxiv_2405_11363.heatOptimalMethod_def`,
  `Papers.arxiv_2405_11363.heatOptimalErrorFormula`,
  `Papers.arxiv_2405_11363.heatOptimalErrorFormula_def`.
* **Parseval reduction and cutoff analysis**:
  `Papers.arxiv_2405_11363.heatMethodErrorSq_eq_methodErrorSq`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryErrorSq_eq`,
  `Papers.arxiv_2405_11363.heatOptimalRecoveryError_eq`,
  `Papers.arxiv_2405_11363.heat_ratio_antitoneOn`,
  `Papers.arxiv_2405_11363.cutoffObjective_heat_eq`,
  `Papers.arxiv_2405_11363.heatCutoffObjective_strictMonoOn`,
  `Papers.arxiv_2405_11363.heatCutoffObjective_tendsto_atTop`,
  `Papers.arxiv_2405_11363.existsUnique_heatCutoffObjective_eq_inv_sq`.
* **Main theorem and joint non-vacuity witness**:
  `Papers.arxiv_2405_11363.heatEquation_optimalRecovery_theorem`,
  `Papers.arxiv_2405_11363.heatEquation_joint_witness`.

## Source correspondence

Read against `main.tex` (Section 4, lines 462–502):

* Cauchy problem for the heat equation on $[0, \infty) \times \mathbb{R}$ (lines 464–468):
  `heatSol`, `tendsto_heatSol_nhdsWithin_zero`, `exists_classical_heat_solution`.
* Admissible Fourier observations and heat recovery errors (lines 470–478):
  `heatMethodErrorSq`, `heatMethodError`, `heatOptimalRecoveryErrorSq`, `heatOptimalRecoveryError`.
* Fourier representation $F(u(t, \cdot))(\lambda) = e^{-\lambda^2 t} F u_0(\lambda)$ (lines
  480–481): `fourierL2_heatSol`, `coeFn_fourierL2_heatSol`.
* Parseval reduction to problem `\eqref{bas}` (lines 482–485): `heatWeightNu`,
  `heatMultiplierMu`, `heatMethodErrorSq_eq_methodErrorSq`, `heatOptimalRecoveryErrorSq_eq`,
  `heatOptimalRecoveryError_eq`.
* Cutoff objective $f(s)$, strict monotonicity, $f(s) \to +\infty$, and unique threshold $t_\delta$
  (lines 486–489): `heatCutoffObjective`, `cutoffObjective_heat_eq`,
  `heatCutoffObjective_strictMonoOn`, `heatCutoffObjective_tendsto_atTop`,
  `existsUnique_heatCutoffObjective_eq_inv_sq`.
* Optimal recovery theorem, optimal error, and optimal method (lines 491–500):
  `heatOptimalWeight`, `heatOptimalMethod`, `heatOptimalErrorFormula`,
  `heatEquation_optimalRecovery_theorem`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace Convolution FourierTransform ContDiff
open scoped SchwartzMap

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

private theorem volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private theorem setIntegral_Icc_even_eq_two_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_even : Function.Even g) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Set.Icc (-s) s, g t = 2 * ∫ t in (0 : ℝ)..s, g t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-s) 0) (hg_cont.intervalIntegrable 0 s)]
  have hleft : ∫ t in (-s)..(0 : ℝ), g t = ∫ t in (0 : ℝ)..s, g t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) g
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact hg_even t
  rw [hleft, two_mul]

private theorem even_eval_abs {α : Type*} {f : ℝ → α} (hf : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, hf t]

private theorem nnreal_mk_ne_zero {t : ℝ} (ht : 0 < t) : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
  intro h
  exact ht.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)

end Helpers

section HeatCauchySolution

/-- Solution `u(t, ·)` in `L²(ℝ; ℂ)` of the heat Cauchy problem at time `t`, given by
`TauCeti.heatSemigroup` for `0 ≤ t` and defaulting to the initial datum `u₀` for `t < 0`. -/
def heatSol (t : ℝ) (u₀ : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  if ht : 0 ≤ t then
    TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      ⟨t, ht⟩ u₀
  else u₀

/-- Definitional unfolding of `heatSol`. -/
theorem heatSol_def (t : ℝ) (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    heatSol t u₀ = if ht : 0 ≤ t then
      TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ⟨t, ht⟩ u₀
    else u₀ := rfl

/-- At `t = 0`, `heatSol 0 u₀` equals the initial datum `u₀`. -/
@[simp] theorem heatSol_zero (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    heatSol 0 u₀ = u₀ := by
  rw [heatSol_def, dite_eq_left le_rfl]
  change TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 0 u₀ = u₀
  rw [TauCeti.heatSemigroup_zero, ContinuousLinearMap.id_apply]

/-- For `0 < t`, `heatSol t u₀` agrees almost everywhere with convolution against the heat kernel
`TauCeti.heatKernel t`. -/
theorem heatSol_ae_eq_convolution {t : ℝ} (ht : 0 < t) (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(heatSol t u₀) : ℝ → ℂ) =ᵐ[volume] TauCeti.heatKernel t ⋆ (u₀ : ℝ → ℂ) := by
  rw [heatSol_def, dite_eq_left ht.le]
  exact TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := ℝ) (F := ℂ) (p := 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (t := ⟨t, ht.le⟩) (nnreal_mk_ne_zero ht) u₀

/-- Strong `L²(ℝ; ℂ)` continuity at the initial time: `heatSol t u₀ → u₀` as `t → 0⁺`. -/
theorem tendsto_heatSol_nhdsWithin_zero (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun t : ℝ ↦ heatSol t u₀) (𝓝[>] 0) (𝓝 u₀) := by
  refine (TauCeti.tendsto_convolutionLp_heatKernel (E := ℝ) (F := ℂ) (p := 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u₀).congr' ?_
  refine eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_
  dsimp only
  rw [heatSol_def, dite_eq_left ht.le]
  change TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (TauCeti.heatKernel t) volume u₀ =
    TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (⟨t, ht.le⟩ : ℝ≥0) u₀
  rw [TauCeti.heatSemigroup_apply (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (nnreal_mk_ne_zero ht)]
  rfl

/-- Classical Cauchy solution of the heat equation for initial data `u₀` in the Sobolev space
`W_2^r(ℝ)` (`1 ≤ r`): there exists `u : ℝ → ℝ → ℂ` representing `heatSol t u₀` almost everywhere
for every `t ≥ 0`, continuous in `t` at `0⁺`, agreeing with `u₀` a.e. at `t = 0`, smooth in `x`
for every `t > 0`, and solving the classical heat equation `∂_t u(t, x) = ∂_x^2 u(t, x)` for all
`t > 0` and `x : ℝ`. -/
theorem exists_classical_heat_solution {r : ℕ} (hr : 1 ≤ r)
    {u₀ : Lp ℂ 2 (volume : Measure ℝ)} (hu₀ : MemSobolevW2 r u₀) :
    ∃ u : ℝ → ℝ → ℂ,
      (∀ t : ℝ, 0 ≤ t → (heatSol t u₀ : ℝ → ℂ) =ᵐ[volume] u t) ∧
      (u 0 : ℝ → ℂ) =ᵐ[volume] u₀ ∧
      (∀ x : ℝ, ContinuousWithinAt (fun t ↦ u t x) (Set.Ici 0) 0) ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (u t)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t) := by
  obtain ⟨g, hu₀g, hg_cont, hg_bd⟩ := exists_continuous_bounded_of_memSobolevW2_one hr hu₀
  have hg_mem : MemLp g 2 volume := (Lp.memLp u₀).ae_eq hu₀g
  have hu₀_eq : u₀ = hg_mem.toLp g := Lp.ext_iff.mpr (hu₀g.trans hg_mem.coeFn_toLp.symm)
  let u : ℝ → ℝ → ℂ := fun t x ↦ if 0 < t then (TauCeti.heatKernel t ⋆ g) x else g x
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hu0 : u 0 = g := by ext x; simp [u]
      rw [heatSol_zero, hu0]
      exact hu₀g
    · have hut : u t = TauCeti.heatKernel t ⋆ g := by ext x; simp [u, ht_pos]
      rw [hut, heatSol_def, dite_eq_left ht_pos.le, hu₀_eq]
      exact TauCeti.heatSemigroup_ae_eq_convolution (E := ℝ) (F := ℂ) (p := 2)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (t := ⟨t, ht_pos.le⟩) (nnreal_mk_ne_zero ht_pos) hg_mem
  · have hu0 : u 0 = g := by ext x; simp [u]
    rw [hu0]
    exact hu₀g.symm
  · intro x
    have hu0x : u 0 x = g x := by simp [u]
    rw [ContinuousWithinAt, hu0x]
    have hIci : (Set.Ici (0 : ℝ)) = insert 0 (Set.Ioi 0) := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    rw [hIci, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_pure_left.mpr fun s hs ↦ ?_
      simpa [hu0x] using mem_of_mem_nhds hs
    · have hconv := (TauCeti.tendsto_heatKernel_convolution hg_cont.aestronglyMeasurable
        (.of_forall hg_bd) hg_cont.continuousAt (x₀ := x)).comp
        (Filter.tendsto_id.prodMk tendsto_const_nhds)
      refine hconv.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
      simp [u, ht]
  · intro t ht
    have hut : u t = TauCeti.heatKernel t ⋆ g := by ext x; simp [u, ht]
    rw [hut]
    exact TauCeti.contDiff_heatKernel_convolution ht (.of_forall hg_bd)
  · intro t ht x
    have hut : u t = TauCeti.heatKernel t ⋆ g := by ext y; simp [u, ht]
    have hd := TauCeti.hasDerivAt_heatKernel_convolution ht (.of_forall hg_bd) x
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, ← hut] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    simp [u, hs]

end HeatCauchySolution

section FourierMultiplier

private theorem norm_exp_neg_sq_mul_le_one {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    ‖Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ))‖ ≤ 1 := by
  have hexp : Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)) =
      ((Real.exp (-(lam ^ 2 * t)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht)

private theorem memLp_heatMultiplier_mul {t : ℝ} (ht : 0 ≤ t)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)) * (v : ℝ → ℂ) lam) 2 volume := by
  have htop : MemLp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ))) (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound (by fun_prop : Continuous
      (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)))).aestronglyMeasurable 1
      (.of_forall (norm_exp_neg_sq_mul_le_one ht))
  exact htop.fun_mul (Lp.memLp v)

private theorem continuous_mulOp_heatMultiplier {t : ℝ} (ht : 0 ≤ t) :
    Continuous
      (mulOp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)))) := by
  let m : ℝ → ℂ := fun lam ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ))
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun v₁ v₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← mulOp_sub (memLp_heatMultiplier_mul ht v₁) (memLp_heatMultiplier_mul ht v₂)]
  have hsq : ‖mulOp m (v₁ - v₂)‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_sq_mulOp (memLp_heatMultiplier_mul ht (v₁ - v₂)), lp_norm_sq_eq_integral_norm_sq]
    have hm_mem := memLp_heatMultiplier_mul ht (v₁ - v₂)
    have hint1 : Integrable (fun lam : ℝ ↦ ‖m lam‖ ^ 2 *
        ‖((v₁ - v₂ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) lam‖ ^ 2) volume := by
      have hm2 := (memLp_two_iff_integrable_sq_norm hm_mem.aestronglyMeasurable).mp hm_mem
      refine hm2.congr (.of_forall fun lam ↦ ?_)
      simp [m, mul_pow]
    have hint2 : Integrable (fun lam : ℝ ↦
        ‖((v₁ - v₂ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) lam‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v₁ - v₂))).mp
        (Lp.memLp (v₁ - v₂))
    refine integral_mono hint1 hint2 fun lam ↦ ?_
    have hm_le : ‖m lam‖ ^ 2 ≤ 1 := by
      have h1 := norm_exp_neg_sq_mul_le_one ht lam
      nlinarith [norm_nonneg (m lam)]
    dsimp only
    simpa [m] using mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
  nlinarith [norm_nonneg (mulOp m (v₁ - v₂)), norm_nonneg (v₁ - v₂)]

private theorem fourierL2_heatSol_schwartz {t : ℝ} (ht : 0 < t) (φ : 𝓢(ℝ, ℂ)) :
    fourierL2 (heatSol t (φ.toLp 2)) =
      mulOp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)))
        (fourierL2 (φ.toLp 2)) := by
  let k : ℝ → ℂ := fun x ↦ (TauCeti.heatKernel t x : ℂ)
  let h : ℝ → ℂ := k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (φ : ℝ → ℂ)
  have hk_int : Integrable k volume :=
    (TauCeti.integrable_heatKernel ht).ofReal
  have hh_int : Integrable h volume := hk_int.integrable_convolution _ φ.integrable
  have hconv_eq : TauCeti.heatKernel t ⋆ (φ : ℝ → ℂ) = h := by
    ext x
    simp only [h, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul, k,
      smul_eq_mul]
  have htoLp : φ.toLp 2 = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  have hsol_ae : (⇑(heatSol t (φ.toLp 2)) : ℝ → ℂ) =ᵐ[volume] h := by
    rw [heatSol_def, dite_eq_left ht.le, htoLp]
    have hconv_ae :
        (⇑(TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (⟨t, ht.le⟩ : ℝ≥0) ((φ.memLp 2 volume).toLp (φ : ℝ → ℂ))) : ℝ → ℂ) =ᵐ[volume]
          TauCeti.heatKernel t ⋆ (φ : ℝ → ℂ) :=
      TauCeti.heatSemigroup_ae_eq_convolution (E := ℝ) (F := ℂ) (p := 2)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (t := ⟨t, ht.le⟩) (nnreal_mk_ne_zero ht)
        (φ.memLp 2 volume)
    exact hconv_ae.trans (.of_forall fun x ↦ congrFun hconv_eq x)
  have hh₂ : MemLp h 2 volume := (Lp.memLp (heatSol t (φ.toLp 2))).ae_eq hsol_ae
  have hsol_eq : heatSol t (φ.toLp 2) = hh₂.toLp h :=
    Lp.ext_iff.mpr (hsol_ae.trans hh₂.coeFn_toLp.symm)
  have hF_sol : (⇑(𝓕 (heatSol t (φ.toLp 2)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 h := by
    rw [hsol_eq]
    exact hh_int.coeFn_fourier_toLp hh₂
  have hF_φ : (⇑(𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (φ : ℝ → ℂ) := by
    rw [htoLp]
    exact φ.integrable.coeFn_fourier_toLp (φ.memLp 2 volume)
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun lam : ℝ ↦ (2 * Real.pi)⁻¹ • lam) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_fourierL2_eq_dilate (heatSol t (φ.toLp 2)),
    coeFn_fourierL2_eq_dilate (φ.toLp 2),
    hqmp.ae_eq_comp hF_sol, hqmp.ae_eq_comp hF_φ,
    coeFn_mulOp (memLp_heatMultiplier_mul ht.le (fourierL2 (φ.toLp 2)))] with
    lam h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply, smul_eq_mul] at h3 h4
  rw [h1, h3, h5, h2, h4]
  have hconv_f := Real.fourier_smul_convolution_eq hk_int φ.integrable ((2 * Real.pi)⁻¹ * lam)
  change 𝓕 h ((2 * Real.pi)⁻¹ * lam) = 𝓕 k ((2 * Real.pi)⁻¹ * lam) •
    𝓕 (φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * lam) at hconv_f
  rw [hconv_f, smul_eq_mul]
  congr 1
  rw [TauCeti.fourier_heatKernel ht ((2 * Real.pi)⁻¹ * lam)]
  have hexp_eq : 4 * Real.pi ^ 2 * t * ‖(2 * Real.pi)⁻¹ * lam‖ ^ 2 = lam ^ 2 * t := by
    rw [Real.norm_eq_abs, sq_abs]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  rw [hexp_eq, Complex.ofReal_exp]
  push_cast
  rfl

/-- Fourier-space multiplier representation of the heat semigroup (`main.tex` line 481):
for every `t ≥ 0` and `u₀ ∈ L²(ℝ; ℂ)`,
`fourierL2 (heatSol t u₀) = mulOp (fun lam ↦ exp (-lam^2 * t)) (fourierL2 u₀)`. -/
theorem fourierL2_heatSol {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2 (heatSol t u₀) =
      mulOp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ))) (fourierL2 u₀) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hm : mulOp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * (0 : ℝ) : ℝ) : ℂ))) (fourierL2 u₀) =
        fourierL2 u₀ := by
      apply Lp.ext_iff.mpr
      filter_upwards [coeFn_mulOp (memLp_heatMultiplier_mul le_rfl (fourierL2 u₀))] with lam hlam
      simpa using hlam
    rw [heatSol_zero, hm]
  · let P : Lp ℂ 2 (volume : Measure ℝ) → Prop := fun u ↦
      fourierL2 (heatSol t u) =
        mulOp (fun lam : ℝ ↦ Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ))) (fourierL2 u)
    have hcont_heat : Continuous (fun u : Lp ℂ 2 (volume : Measure ℝ) ↦ heatSol t u) := by
      have heq : (fun u : Lp ℂ 2 (volume : Measure ℝ) ↦ heatSol t u) =
          TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            ⟨t, ht⟩ := by
        ext u; simp [heatSol_def, ht]
      rw [heq]
      exact (TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 2)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ⟨t, ht⟩).continuous
    refine DenseRange.induction_on (p := P)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u₀ ?_ ?_
    · exact isClosed_eq (fourierL2.continuous.comp hcont_heat)
        ((continuous_mulOp_heatMultiplier ht).comp fourierL2.continuous)
    · intro φ
      simpa [P] using fourierL2_heatSol_schwartz ht_pos φ

/-- Almost-everywhere pointwise Fourier formula for the heat semigroup (`main.tex` line 481):
`(fourierL2 (heatSol t u₀)) lam = exp (-lam^2 * t) * (fourierL2 u₀) lam` almost everywhere. -/
theorem coeFn_fourierL2_heatSol {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(fourierL2 (heatSol t u₀)) : ℝ → ℂ) =ᵐ[volume]
      fun lam : ℝ ↦
        Complex.exp (-((lam ^ 2 * t : ℝ) : ℂ)) * (fourierL2 u₀ : ℝ → ℂ) lam := by
  rw [fourierL2_heatSol ht u₀]
  exact coeFn_mulOp (memLp_heatMultiplier_mul ht (fourierL2 u₀))

end FourierMultiplier

section CanonicalObjects

/-- Spectral weight $\nu(t) = (2\pi)^{-1} t^{2r}$ arising from the Parseval identity for
$W_2^r(\mathbb{R})$. -/
def heatWeightNu (r : ℕ) (t : ℝ) : ℝ := (2 * Real.pi)⁻¹ * t ^ (2 * r)

/-- Definitional unfolding of `heatWeightNu`. -/
theorem heatWeightNu_def (r : ℕ) (t : ℝ) :
    heatWeightNu r t = (2 * Real.pi)⁻¹ * t ^ (2 * r) := rfl

/-- Fourier multiplier symbol $\mu(t) = (2\pi)^{-1/2} e^{-t^2 T}$ for heat evolution at time
`T`. -/
def heatMultiplierMu (T t : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (-((t ^ 2 * T : ℝ) : ℂ))

/-- Definitional unfolding of `heatMultiplierMu`. -/
theorem heatMultiplierMu_def (T t : ℝ) :
    heatMultiplierMu T t =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) := rfl

/-- Squared worst-case recovery error `e^2(T, W_2^r(ℝ), δ, φ)` in `ℝ≥0∞` for recovering the heat
solution `heatSol T u₀` from admissible Fourier observations `y ∈ Y_δ(F u₀)`. -/
def heatMethodErrorSq (T : ℝ) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ⨆ (u₀ : sobolevBallW2 r) (y : admissibleRandomL2Funs (fourierL2 u₀.1) δ),
    ∫⁻ w, ‖heatSol T u₀.1 - φ (y.1.toLp w)‖ₑ ^ 2 ∂y.1.prob

/-- Definitional unfolding of `heatMethodErrorSq`. -/
theorem heatMethodErrorSq_def (T : ℝ) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    heatMethodErrorSq T r δ φ =
      ⨆ (u₀ : sobolevBallW2 r) (y : admissibleRandomL2Funs (fourierL2 u₀.1) δ),
        ∫⁻ w, ‖heatSol T u₀.1 - φ (y.1.toLp w)‖ₑ ^ 2 ∂y.1.prob := rfl

/-- Recovery error `e(T, W_2^r(ℝ), δ, φ)` for the heat equation. -/
def heatMethodError (T : ℝ) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (heatMethodErrorSq T r δ φ).toReal

/-- Definitional unfolding of `heatMethodError`. -/
theorem heatMethodError_def (T : ℝ) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    heatMethodError T r δ φ = Real.sqrt (heatMethodErrorSq T r δ φ).toReal := rfl

/-- Non-negativity of `heatMethodError`. -/
@[simp] theorem heatMethodError_nonneg (T : ℝ) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ heatMethodError T r δ φ := Real.sqrt_nonneg _

/-- Squared optimal recovery error `E^2(T, W_2^r(ℝ), δ)` in `ℝ≥0∞`. -/
def heatOptimalRecoveryErrorSq (T : ℝ) (r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ), heatMethodErrorSq T r δ φ

/-- Definitional unfolding of `heatOptimalRecoveryErrorSq`. -/
theorem heatOptimalRecoveryErrorSq_def (T : ℝ) (r : ℕ) (δ : ℝ) :
    heatOptimalRecoveryErrorSq T r δ =
      ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
        heatMethodErrorSq T r δ φ := rfl

/-- Optimal recovery error `E(T, W_2^r(ℝ), δ)` for the heat equation. -/
def heatOptimalRecoveryError (T : ℝ) (r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (heatOptimalRecoveryErrorSq T r δ).toReal

/-- Definitional unfolding of `heatOptimalRecoveryError`. -/
theorem heatOptimalRecoveryError_def (T : ℝ) (r : ℕ) (δ : ℝ) :
    heatOptimalRecoveryError T r δ = Real.sqrt (heatOptimalRecoveryErrorSq T r δ).toReal := rfl

/-- Non-negativity of `heatOptimalRecoveryError`. -/
@[simp] theorem heatOptimalRecoveryError_nonneg (T : ℝ) (r : ℕ) (δ : ℝ) :
    0 ≤ heatOptimalRecoveryError T r δ := Real.sqrt_nonneg _

/-- Corrected Section 4 cutoff objective `f(s)`:
`π⁻¹ * (s^r * exp(s^2 * T) * (∫ t in 0..s, t^r * exp(-t^2 * T)) - s^(2r+1) / (2r+1))`. -/
def heatCutoffObjective (r : ℕ) (T s : ℝ) : ℝ :=
  Real.pi⁻¹ *
    (s ^ r * Real.exp (s ^ 2 * T) * (∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T))) -
      s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `heatCutoffObjective`. -/
theorem heatCutoffObjective_def (r : ℕ) (T s : ℝ) :
    heatCutoffObjective r T s =
      Real.pi⁻¹ *
        (s ^ r * Real.exp (s ^ 2 * T) * (∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T))) -
          s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ)) := rfl

/-- `heatCutoffObjective r T` vanishes at `s = 0`. -/
@[simp] theorem heatCutoffObjective_zero (r : ℕ) (T : ℝ) :
    heatCutoffObjective r T 0 = 0 := by
  rw [heatCutoffObjective_def]
  simp

/-- Corrected Section 4 optimal cutoff weight:
`\alpha(t) = (1 - |t|^r * exp(t^2 * T) / (t_δ^r * exp(t_δ^2 * T)))_+`. -/
def heatOptimalWeight (r : ℕ) (T t_δ t : ℝ) : ℝ :=
  max (1 - |t| ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T))) 0

/-- Definitional unfolding of `heatOptimalWeight`. -/
theorem heatOptimalWeight_def (r : ℕ) (T t_δ t : ℝ) :
    heatOptimalWeight r T t_δ t =
      max (1 - |t| ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T))) 0 := rfl

/-- Non-negativity of `heatOptimalWeight`. -/
@[simp] theorem heatOptimalWeight_nonneg (r : ℕ) (T t_δ t : ℝ) :
    0 ≤ heatOptimalWeight r T t_δ t := le_max_right _ _

/-- Upper bound `heatOptimalWeight r T t_δ t ≤ 1` when `0 ≤ t_δ`. -/
theorem heatOptimalWeight_le_one {r : ℕ} {T t_δ : ℝ} (ht_δ : 0 ≤ t_δ) (t : ℝ) :
    heatOptimalWeight r T t_δ t ≤ 1 := by
  rw [heatOptimalWeight_def]
  have hnn : 0 ≤ |t| ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T)) :=
    div_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _))
      (mul_nonneg (pow_nonneg ht_δ _) (Real.exp_nonneg _))
  exact max_le (by linarith) zero_le_one

/-- Optimal recovery method for the heat equation at cutoff `t_δ`:
`\varphi(y) = F^{-1}(t ↦ exp(-t^2 * T) * α(t) * y(t))`. -/
def heatOptimalMethod (r : ℕ) (T t_δ : ℝ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  fourierL2.symm
    (mulOp (fun t ↦ Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) * (heatOptimalWeight r T t_δ t : ℂ)) y)

/-- Definitional unfolding of `heatOptimalMethod`. -/
theorem heatOptimalMethod_def (r : ℕ) (T t_δ : ℝ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    heatOptimalMethod r T t_δ y =
      fourierL2.symm
        (mulOp (fun t ↦ Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) * (heatOptimalWeight r T t_δ t : ℂ))
          y) := rfl

/-- Exact optimal recovery error formula for the heat equation:
`\delta * \sqrt{(2\pi)^{-1} \int_{-t_\delta}^{t_\delta} e^{-2 t^2 T} \alpha(t)\,dt}`. -/
def heatOptimalErrorFormula (r : ℕ) (T δ t_δ : ℝ) : ℝ :=
  δ * Real.sqrt
    ((2 * Real.pi)⁻¹ *
      ∫ t in Set.Icc (-t_δ) t_δ, Real.exp (-(2 * t ^ 2 * T)) * heatOptimalWeight r T t_δ t)

/-- Definitional unfolding of `heatOptimalErrorFormula`. -/
theorem heatOptimalErrorFormula_def (r : ℕ) (T δ t_δ : ℝ) :
    heatOptimalErrorFormula r T δ t_δ =
      δ * Real.sqrt
        ((2 * Real.pi)⁻¹ *
          ∫ t in Set.Icc (-t_δ) t_δ,
            Real.exp (-(2 * t ^ 2 * T)) * heatOptimalWeight r T t_δ t) := rfl

end CanonicalObjects

section HeatSymbolAndWeightProperties

private theorem heatWeightNu_continuous (r : ℕ) : Continuous (heatWeightNu r) := by
  have heq : heatWeightNu r = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r) :=
    funext (heatWeightNu_def r)
  rw [heq]
  fun_prop

private theorem heatWeightNu_even (r : ℕ) : Function.Even (heatWeightNu r) := by
  intro t
  rw [heatWeightNu_def, heatWeightNu_def, neg_pow]
  have h1 : (-1 : ℝ) ^ (2 * r) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  rw [h1, one_mul]

private theorem heatWeightNu_ae_pos (r : ℕ) : ∀ᵐ t ∂volume, 0 < heatWeightNu r t := by
  filter_upwards [ae_ne_zero] with t ht
  rw [heatWeightNu_def]
  have hpos : 0 < t ^ (2 * r) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_iff.mpr ht) r
  positivity

private theorem sqrt_heatWeightNu (r : ℕ) (t : ℝ) :
    Real.sqrt (heatWeightNu r t) = (Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r := by
  rw [heatWeightNu_def]
  have hpow : (|t| ^ r) ^ 2 = t ^ (2 * r) := by
    rw [← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]
  have hsq : (2 * Real.pi)⁻¹ * t ^ (2 * r) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hpow]
  rw [hsq, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (pow_nonneg (abs_nonneg _) _))]

private theorem heatMultiplierMu_continuous (T : ℝ) : Continuous (heatMultiplierMu T) := by
  have heq : heatMultiplierMu T = fun t : ℝ ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) :=
    funext (heatMultiplierMu_def T)
  rw [heq]
  fun_prop

private theorem norm_heatMultiplierMu (T t : ℝ) :
    ‖heatMultiplierMu T t‖ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 * T)) := by
  rw [heatMultiplierMu_def]
  have hexp : Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) =
      ((Real.exp (-(t ^ 2 * T)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hexp, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]

private theorem norm_sq_heatMultiplierMu (T t : ℝ) :
    ‖heatMultiplierMu T t‖ ^ 2 = (2 * Real.pi)⁻¹ * Real.exp (-(2 * t ^ 2 * T)) := by
  rw [norm_heatMultiplierMu, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem heatMultiplierMu_ae_pos (T : ℝ) : ∀ᵐ t ∂volume, 0 < ‖heatMultiplierMu T t‖ :=
  .of_forall fun t ↦ by rw [norm_heatMultiplierMu]; positivity

private theorem norm_heatMultiplierMu_even (T : ℝ) :
    Function.Even (fun t ↦ ‖heatMultiplierMu T t‖) := by
  intro t
  simp only [norm_heatMultiplierMu, neg_sq]

private theorem inv_ratio_heat_eq (r : ℕ) (T t : ℝ) :
    Real.sqrt (heatWeightNu r t) / ‖heatMultiplierMu T t‖ = |t| ^ r * Real.exp (t ^ 2 * T) := by
  rw [sqrt_heatWeightNu, norm_heatMultiplierMu]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_mul_left _ _ hsqrt, div_eq_mul_inv, ← Real.exp_neg, neg_neg]

private theorem ratio_heat_eq (r : ℕ) (T t : ℝ) :
    ‖heatMultiplierMu T t‖ / Real.sqrt (heatWeightNu r t) = Real.exp (-(t ^ 2 * T)) / |t| ^ r := by
  rw [sqrt_heatWeightNu, norm_heatMultiplierMu]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_div_mul_left _ _ hsqrt

private theorem optimalMultiplierWeight_heat_eq (r : ℕ) (T : ℝ) {t_δ : ℝ} (ht_δ : 0 ≤ t_δ)
    (t : ℝ) :
    optimalMultiplierWeight (heatMultiplierMu T) (heatWeightNu r) t_δ t =
      heatOptimalWeight r T t_δ t := by
  rw [optimalMultiplierWeight_def, heatOptimalWeight_def, inv_ratio_heat_eq, ratio_heat_eq,
    abs_of_nonneg ht_δ, Real.exp_neg]
  congr 2
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end HeatSymbolAndWeightProperties

section ParsevalReduction

private theorem mulOp_heatMultiplierMu_eq {T : ℝ} (hT : 0 ≤ T)
    (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    mulOp (heatMultiplierMu T) (fourierL2 u₀) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (heatSol T u₀) := by
  let c : ℂ := (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  have hm_top : MemLp (fun t : ℝ ↦ c * Complex.exp (-((t ^ 2 * T : ℝ) : ℂ))) (⊤ : ℝ≥0∞)
      volume :=
    memLp_top_of_bound (by fun_prop : Continuous
      (fun t : ℝ ↦ c * Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)))).aestronglyMeasurable
      (Real.sqrt (2 * Real.pi))⁻¹ (.of_forall fun t ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (norm_exp_neg_sq_mul_le_one hT t))
  have hm_mem : MemLp (fun t : ℝ ↦ heatMultiplierMu T t * (fourierL2 u₀ : ℝ → ℂ) t) 2 volume := by
    refine (hm_top.fun_mul (Lp.memLp (fourierL2 u₀))).ae_eq (.of_forall fun t ↦ ?_)
    dsimp only
    rw [heatMultiplierMu_def]
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_mulOp hm_mem, Lp.coeFn_smul c (fourierL2 (heatSol T u₀)),
    coeFn_fourierL2_heatSol hT u₀] with t ht1 ht2 ht3
  rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, ht3, heatMultiplierMu_def]
  ring

private theorem norm_inv_sqrt_two_pi_smul_fourierL2 (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 g‖ = ‖g‖ := by
  have hsq : ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt (by positivity), norm_sq_fourierL2]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have h1 : 0 ≤ ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 g‖ := norm_nonneg _
  have h2 : 0 ≤ ‖g‖ := norm_nonneg _
  nlinarith

private theorem mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid_heat (r : ℕ)
    (u₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    u₀ ∈ sobolevBallW2 r ↔ fourierL2 u₀ ∈ weightedL2Ellipsoid (heatWeightNu r) := by
  have hnu : heatWeightNu r = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r) :=
    funext (heatWeightNu_def r)
  rw [hnu]
  exact mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid r u₀

/-- Parseval equivalence between the Section 4 heat method error and the Section 2 multiplier
method error for `T ≥ 0`. -/
theorem heatMethodErrorSq_eq_methodErrorSq {T : ℝ} (hT : 0 ≤ T) (r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    heatMethodErrorSq T r δ φ =
      methodErrorSq (heatMultiplierMu T) (weightedL2Ellipsoid (heatWeightNu r)) δ
        (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (φ z)) := by
  let c : ℂ := (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  let e : sobolevBallW2 r ≃ weightedL2Ellipsoid (heatWeightNu r) :=
    { toFun := fun u₀ ↦
        ⟨fourierL2 u₀.1, (mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid_heat r u₀.1).mp u₀.2⟩
      invFun := fun x ↦
        ⟨fourierL2.symm x.1, by
          rw [mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid_heat, fourierL2.apply_symm_apply]
          exact x.2⟩
      left_inv := fun u₀ ↦ Subtype.ext (fourierL2.symm_apply_apply u₀.1)
      right_inv := fun x ↦ Subtype.ext (fourierL2.apply_symm_apply x.1) }
  rw [heatMethodErrorSq_def, methodErrorSq_def]
  refine Equiv.iSup_congr e fun u₀ ↦ ?_
  refine iSup_congr fun y ↦ ?_
  refine lintegral_congr_ae (.of_forall fun w ↦ ?_)
  have hsub : c • fourierL2 (heatSol T u₀.1 - φ (y.1.toLp w)) =
      mulOp (heatMultiplierMu T) (fourierL2 u₀.1) - c • fourierL2 (φ (y.1.toLp w)) := by
    rw [map_sub, smul_sub, mulOp_heatMultiplierMu_eq hT u₀.1]
  have henorm : ‖mulOp (heatMultiplierMu T) (fourierL2 u₀.1) - c • fourierL2 (φ (y.1.toLp w))‖ₑ =
      ‖heatSol T u₀.1 - φ (y.1.toLp w)‖ₑ := by
    rw [← hsub, ← ofReal_norm, ← ofReal_norm,
      norm_inv_sqrt_two_pi_smul_fourierL2 (heatSol T u₀.1 - φ (y.1.toLp w))]
  change ‖mulOp (heatMultiplierMu T) (fourierL2 u₀.1) - c • fourierL2 (φ (y.1.toLp w))‖ₑ ^ 2 =
    ‖heatSol T u₀.1 - φ (y.1.toLp w)‖ₑ ^ 2
  rw [henorm]

/-- Parseval equivalence between the squared optimal recovery error of the heat equation and that
of the Section 2 multiplier problem for `T ≥ 0`. -/
theorem heatOptimalRecoveryErrorSq_eq {T : ℝ} (hT : 0 ≤ T) (r : ℕ) (δ : ℝ) :
    heatOptimalRecoveryErrorSq T r δ =
      optimalRecoveryErrorSq (heatMultiplierMu T) (weightedL2Ellipsoid (heatWeightNu r)) δ := by
  let c : ℂ := (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  let c_inv : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc1 : c * c_inv = 1 := by
    dsimp [c, c_inv]; rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt, Complex.ofReal_one]
  have hc2 : c_inv * c = 1 := by
    dsimp [c, c_inv]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt, Complex.ofReal_one]
  let E : (Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) ≃
      (Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :=
    { toFun := fun φ z ↦ c • fourierL2 (φ z)
      invFun := fun ψ z ↦ fourierL2.symm (c_inv • ψ z)
      left_inv := fun φ ↦ funext fun z ↦ by
        dsimp only
        rw [smul_smul, hc2, one_smul, fourierL2.symm_apply_apply]
      right_inv := fun ψ ↦ funext fun z ↦ by
        dsimp only
        rw [fourierL2.apply_symm_apply, smul_smul, hc1, one_smul] }
  rw [heatOptimalRecoveryErrorSq_def, optimalRecoveryErrorSq_def]
  refine Equiv.iInf_congr E fun φ ↦ ?_
  exact (heatMethodErrorSq_eq_methodErrorSq hT r δ φ).symm

/-- Parseval equivalence between `heatOptimalRecoveryError` and `optimalRecoveryError` for
`T ≥ 0`. -/
theorem heatOptimalRecoveryError_eq {T : ℝ} (hT : 0 ≤ T) (r : ℕ) (δ : ℝ) :
    heatOptimalRecoveryError T r δ =
      optimalRecoveryError (heatMultiplierMu T) (weightedL2Ellipsoid (heatWeightNu r)) δ := by
  rw [heatOptimalRecoveryError_def, optimalRecoveryError_def, heatOptimalRecoveryErrorSq_eq hT r δ]

end ParsevalReduction

section CutoffAnalysis

private theorem heat_ratio_strictAntiOn {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    StrictAntiOn (fun t ↦ ‖heatMultiplierMu T t‖ / Real.sqrt (heatWeightNu r t)) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [ratio_heat_eq, ratio_heat_eq, abs_of_pos ha, abs_of_pos hb]
  have hpow : a ^ r < b ^ r := pow_lt_pow_left₀ hab ha.out.le (by omega)
  have hexp : Real.exp (-(b ^ 2 * T)) ≤ Real.exp (-(a ^ 2 * T)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [ha.out, hb.out]) hab.le) hT
  have hdiv1 : Real.exp (-(b ^ 2 * T)) / b ^ r ≤ Real.exp (-(a ^ 2 * T)) / b ^ r :=
    div_le_div_of_nonneg_right hexp (pow_pos hb.out r).le
  have hdiv2 : Real.exp (-(a ^ 2 * T)) / b ^ r < Real.exp (-(a ^ 2 * T)) / a ^ r :=
    div_lt_div_of_pos_left (Real.exp_pos _) (pow_pos ha.out r) hpow
  exact hdiv1.trans_lt hdiv2

/-- Ratio monotonicity on `(0, +∞)` for `(heatMultiplierMu T, heatWeightNu r)` when `1 ≤ r` and
`0 ≤ T`. -/
theorem heat_ratio_antitoneOn {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    AntitoneOn (fun t ↦ ‖heatMultiplierMu T t‖ / Real.sqrt (heatWeightNu r t)) (Set.Ioi 0) :=
  (heat_ratio_strictAntiOn hr hT).antitoneOn

/-- Closed-form identification of the Section 2 `cutoffObjective` with `heatCutoffObjective`
for all `0 ≤ s` (`Erratum 4(c)`). -/
theorem cutoffObjective_heat_eq (r : ℕ) (T : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    cutoffObjective (heatMultiplierMu T) (heatWeightNu r) s = heatCutoffObjective r T s := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [cutoffObjective_zero, heatCutoffObjective_zero]
  have hν_ae := heatWeightNu_ae_pos r
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ Real.sqrt (heatWeightNu r s) / ‖heatMultiplierMu T s‖ *
        (‖heatMultiplierMu T t‖ * Real.sqrt (heatWeightNu r t))) (Set.Icc (-s) s) volume :=
    (continuous_const.mul ((continuous_norm.comp (heatMultiplierMu_continuous T)).mul
      (heatWeightNu_continuous r).sqrt)).integrableOn_Icc
  have hint2 : IntegrableOn (heatWeightNu r) (Set.Icc (-s) s) volume :=
    (heatWeightNu_continuous r).integrableOn_Icc
  rw [cutoffObjective_def, integral_congr_ae (cutoffIntegrand_ae_eq hν_ae s).restrict,
    integral_sub hint1 hint2, integral_const_mul, inv_ratio_heat_eq, abs_of_nonneg hs]
  have hterm1 : ∫ t in Set.Icc (-s) s, ‖heatMultiplierMu T t‖ * Real.sqrt (heatWeightNu r t) =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T)) := by
    have hrewrite : (fun t : ℝ ↦ ‖heatMultiplierMu T t‖ * Real.sqrt (heatWeightNu r t)) =
        fun t : ℝ ↦ (2 * Real.pi)⁻¹ * (|t| ^ r * Real.exp (-(t ^ 2 * T))) := by
      ext t
      rw [norm_heatMultiplierMu, sqrt_heatWeightNu]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
          (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 * T)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r)
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (|t| ^ r * Real.exp (-(t ^ 2 * T))) := by ring
        _ = (2 * Real.pi)⁻¹ * (|t| ^ r * Real.exp (-(t ^ 2 * T))) := by rw [hsq]
    rw [hrewrite, integral_const_mul]
    have hg1_cont : Continuous (fun t : ℝ ↦ |t| ^ r * Real.exp (-(t ^ 2 * T))) := by fun_prop
    have hg1_even : Function.Even (fun t : ℝ ↦ |t| ^ r * Real.exp (-(t ^ 2 * T))) := by
      intro t; simp
    rw [setIntegral_Icc_even_eq_two_mul hg1_cont hg1_even hs]
    have hcongr : ∫ t in (0 : ℝ)..s, |t| ^ r * Real.exp (-(t ^ 2 * T)) =
        ∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hs] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr, ← mul_assoc]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hterm2 : ∫ t in Set.Icc (-s) s, heatWeightNu r t =
      Real.pi⁻¹ * (s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ)) := by
    have hrewrite : heatWeightNu r = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r) :=
      funext (heatWeightNu_def r)
    rw [hrewrite, integral_const_mul,
      setIntegral_Icc_even_eq_two_mul (by fun_prop) (fun t ↦ by
        rw [neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]) hs,
      integral_pow, zero_pow (Nat.succ_ne_zero (2 * r)), sub_zero, ← mul_assoc]
    congr 1
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    · push_cast; rfl
  rw [hterm1, hterm2, heatCutoffObjective_def]
  ring

/-- Strict monotonicity of `heatCutoffObjective r T` on `Set.Ioi 0` for `1 ≤ r` and `0 ≤ T`. -/
theorem heatCutoffObjective_strictMonoOn {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    StrictMonoOn (heatCutoffObjective r T) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hs₁_pos : 0 < s₁ := hs₁
  have hs₂_pos : 0 < s₂ := hs₂
  rw [← cutoffObjective_heat_eq r T hs₁_pos.le, ← cutoffObjective_heat_eq r T hs₂_pos.le]
  let μ := heatMultiplierMu T
  let ν := heatWeightNu r
  have hν_cont := heatWeightNu_continuous r
  have hν_ae := heatWeightNu_ae_pos r
  have hμ_cont := heatMultiplierMu_continuous T
  have hint1 : IntegrableOn (cutoffIntegrand μ ν s₁) (Set.Icc (-s₁) s₁) volume :=
    integrableOn_cutoffIntegrand hν_cont hν_ae hμ_cont s₁ (-s₁) s₁
  have hint2_sub : IntegrableOn (cutoffIntegrand μ ν s₂) (Set.Icc (-s₁) s₁) volume :=
    integrableOn_cutoffIntegrand hν_cont hν_ae hμ_cont s₂ (-s₁) s₁
  have hint2 : IntegrableOn (cutoffIntegrand μ ν s₂) (Set.Icc (-s₂) s₂) volume :=
    integrableOn_cutoffIntegrand hν_cont hν_ae hμ_cont s₂ (-s₂) s₂
  have hR_lt : Real.sqrt (ν s₁) / ‖μ s₁‖ < Real.sqrt (ν s₂) / ‖μ s₂‖ := by
    dsimp [μ, ν]
    rw [inv_ratio_heat_eq, inv_ratio_heat_eq, abs_of_pos hs₁_pos, abs_of_pos hs₂_pos]
    have hpow : s₁ ^ r < s₂ ^ r := pow_lt_pow_left₀ hs₁₂ hs₁_pos.le (by omega)
    have hexp : Real.exp (s₁ ^ 2 * T) ≤ Real.exp (s₂ ^ 2 * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith) hs₁₂.le) hT)
    calc
      s₁ ^ r * Real.exp (s₁ ^ 2 * T)
        < s₂ ^ r * Real.exp (s₁ ^ 2 * T) := mul_lt_mul_of_pos_right hpow (Real.exp_pos _)
      _ ≤ s₂ ^ r * Real.exp (s₂ ^ 2 * T) :=
          mul_le_mul_of_nonneg_left hexp (pow_pos hs₂_pos r).le
  let c₀ : ℝ := (Real.sqrt (ν s₂) / ‖μ s₂‖ - Real.sqrt (ν s₁) / ‖μ s₁‖) *
    ((2 * Real.pi)⁻¹ * (s₁ / 2) ^ r * Real.exp (-(s₁ ^ 2 * T)))
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < Real.sqrt (ν s₂) / ‖μ s₂‖ - Real.sqrt (ν s₁) / ‖μ s₁‖ := sub_pos.mpr hR_lt
    have h2 : 0 < (s₁ / 2) ^ r := pow_pos (half_pos hs₁_pos) r
    have h3 : 0 < Real.exp (-(s₁ ^ 2 * T)) := Real.exp_pos _
    dsimp [c₀]
    positivity
  have hdiff_global :
      (fun t : ℝ ↦ cutoffIntegrand μ ν s₂ t - cutoffIntegrand μ ν s₁ t) =ᵐ[volume]
        fun t : ℝ ↦ (Real.sqrt (ν s₂) / ‖μ s₂‖ - Real.sqrt (ν s₁) / ‖μ s₁‖) *
          (‖μ t‖ * Real.sqrt (ν t)) := by
    filter_upwards [cutoffIntegrand_ae_eq hν_ae s₂, cutoffIntegrand_ae_eq hν_ae s₁] with t ht2 ht1
    rw [ht2, ht1]
    ring
  have hdiff_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (-s₁) s₁),
      0 ≤ cutoffIntegrand μ ν s₂ t - cutoffIntegrand μ ν s₁ t := by
    filter_upwards [hdiff_global.restrict] with t ht
    rw [ht]
    exact mul_nonneg (sub_pos.mpr hR_lt).le (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hsub_Icc : Set.Icc (s₁ / 2) s₁ ⊆ Set.Icc (-s₁) s₁ :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  have hconst_le : ∫ _ in Set.Icc (s₁ / 2) s₁, c₀ ≤
      ∫ t in Set.Icc (s₁ / 2) s₁, cutoffIntegrand μ ν s₂ t - cutoffIntegrand μ ν s₁ t := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := volume_Icc_ne_top _ _))
      ((hint2_sub.sub hint1).mono_set hsub_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hdiff_global.restrict] with t ht ht_diff
    rw [ht_diff]
    have hprod_ge : (2 * Real.pi)⁻¹ * (s₁ / 2) ^ r * Real.exp (-(s₁ ^ 2 * T)) ≤
        ‖μ t‖ * Real.sqrt (ν t) := by
      dsimp [μ, ν]
      rw [norm_heatMultiplierMu, sqrt_heatWeightNu]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
          (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hmul_eq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 * T)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * |t| ^ r) =
          (2 * Real.pi)⁻¹ * |t| ^ r * Real.exp (-(t ^ 2 * T)) := by
        rw [← hsq]; ring
      rw [hmul_eq, abs_of_nonneg (by linarith [ht.1])]
      have hpow_le : (s₁ / 2) ^ r ≤ t ^ r := pow_le_pow_left₀ (half_pos hs₁_pos).le ht.1 r
      have hexp_le : Real.exp (-(s₁ ^ 2 * T)) ≤ Real.exp (-(t ^ 2 * T)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [ht.1]) ht.2) hT))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hexp_le
        (Real.exp_pos _).le (mul_nonneg (by positivity) (pow_nonneg (by linarith [ht.1]) r))
    exact mul_le_mul_of_nonneg_left hprod_ge (sub_pos.mpr hR_lt).le
  have hpos_int : 0 < ∫ t in Set.Icc (-s₁) s₁,
      cutoffIntegrand μ ν s₂ t - cutoffIntegrand μ ν s₁ t := by
    have hvol : ∫ _ in Set.Icc (s₁ / 2) s₁, c₀ = (s₁ / 2) * c₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have h0 : 0 < (s₁ / 2) * c₀ := mul_pos (half_pos hs₁_pos) hc₀_pos
    exact h0.trans_le (hvol.symm.trans_le (hconst_le.trans
      (setIntegral_mono_set (hint2_sub.sub hint1) hdiff_nonneg (.of_forall hsub_Icc))))
  have hlt1 : ∫ t in Set.Icc (-s₁) s₁, cutoffIntegrand μ ν s₁ t <
      ∫ t in Set.Icc (-s₁) s₁, cutoffIntegrand μ ν s₂ t := by
    rw [integral_sub hint2_sub hint1] at hpos_int
    linarith
  have hnonneg2 : ∀ᵐ t ∂volume.restrict (Set.Icc (-s₂) s₂), 0 ≤ cutoffIntegrand μ ν s₂ t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ae_ne_zero] with t ht ht0
    have hratio := heat_ratio_antitoneOn hr hT (abs_pos.mpr ht0) hs₂ (abs_le.mpr ht)
    dsimp only at hratio
    rw [even_eval_abs (heatWeightNu_even r) t, even_eval_abs (norm_heatMultiplierMu_even T) t]
      at hratio
    have hν₂ : 0 < ν s₂ := by
      dsimp [ν]; rw [heatWeightNu_def]; exact mul_pos (by positivity) (pow_pos hs₂_pos (2 * r))
    have hμ₂ : 0 < ‖μ s₂‖ := by dsimp [μ]; rw [norm_heatMultiplierMu]; positivity
    have hνt : 0 < ν t := by
      dsimp [ν]; rw [heatWeightNu_def, pow_mul]
      exact mul_pos (by positivity) (pow_pos (sq_pos_iff.mpr ht0) r)
    have hprod_ge : 1 ≤ Real.sqrt (ν s₂) / ‖μ s₂‖ * (‖μ t‖ / Real.sqrt (ν t)) := by
      calc
        (1 : ℝ) = Real.sqrt (ν s₂) / ‖μ s₂‖ * (‖μ s₂‖ / Real.sqrt (ν s₂)) := by
          field_simp [(Real.sqrt_pos.mpr hν₂).ne', hμ₂.ne']
        _ ≤ Real.sqrt (ν s₂) / ‖μ s₂‖ * (‖μ t‖ / Real.sqrt (ν t)) :=
          mul_le_mul_of_nonneg_left hratio (div_pos (Real.sqrt_pos.mpr hν₂) hμ₂).le
    rw [cutoffIntegrand_def]
    exact mul_nonneg (sub_nonneg.mpr hprod_ge) hνt.le
  have hle2 : ∫ t in Set.Icc (-s₁) s₁, cutoffIntegrand μ ν s₂ t ≤
      ∫ t in Set.Icc (-s₂) s₂, cutoffIntegrand μ ν s₂ t :=
    setIntegral_mono_set hint2 hnonneg2 (.of_forall (Set.Icc_subset_Icc (by linarith) hs₁₂.le))
  rw [cutoffObjective_def, cutoffObjective_def]
  exact hlt1.trans_le hle2

/-- Asymptotic growth `heatCutoffObjective r T s → +∞` as `s → +∞` for `1 ≤ r` and `0 ≤ T`,
proved by comparing the integrand against the `k = 0` Sobolev cutoff using
`exp((s^2 - t^2) * T) ≥ 1`. -/
theorem heatCutoffObjective_tendsto_atTop {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (heatCutoffObjective r T) atTop atTop := by
  let c : ℝ := Real.pi⁻¹ * ((r : ℝ) / (((r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)))
  have hc_pos : 0 < c := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    dsimp [c]
    positivity
  have hbound : ∀ᶠ s in atTop, c * s ^ (2 * r + 1) ≤ heatCutoffObjective r T s := by
    refine eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩
    have hint_le : ∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(s ^ 2 * T)) ≤
        ∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T)) := by
      refine intervalIntegral.integral_mono_on hs
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ r * Real.exp (-(s ^ 2 * T))).intervalIntegrable
          0 s)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ r * Real.exp (-(t ^ 2 * T))).intervalIntegrable
          0 s)
        fun t ht ↦ ?_
      have hexp : Real.exp (-(s ^ 2 * T)) ≤ Real.exp (-(t ^ 2 * T)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [ht.1]) ht.2) hT))
      exact mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.1 r)
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero r),
      sub_zero] at hint_le
    have hmul : s ^ r * Real.exp (s ^ 2 * T) *
        (s ^ (r + 1) / ((r : ℝ) + 1) * Real.exp (-(s ^ 2 * T))) ≤
        s ^ r * Real.exp (s ^ 2 * T) * ∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T)) :=
      mul_le_mul_of_nonneg_left hint_le
        (mul_nonneg (pow_nonneg hs r) (Real.exp_nonneg (s ^ 2 * T)))
    have hleft_eq : s ^ r * Real.exp (s ^ 2 * T) *
        (s ^ (r + 1) / ((r : ℝ) + 1) * Real.exp (-(s ^ 2 * T))) =
        s ^ (2 * r + 1) / ((r + 1 : ℕ) : ℝ) := by
      have hexp1 : Real.exp (s ^ 2 * T) * Real.exp (-(s ^ 2 * T)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpow_add : s ^ (r + 1) * s ^ r = s ^ (2 * r + 1) := by
        rw [← pow_add]; congr 1; omega
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      calc
        s ^ r * Real.exp (s ^ 2 * T) *
            (s ^ (r + 1) / ((r : ℝ) + 1) * Real.exp (-(s ^ 2 * T)))
          = (s ^ (r + 1) * s ^ r) / ((r : ℝ) + 1) *
              (Real.exp (s ^ 2 * T) * Real.exp (-(s ^ 2 * T))) := by ring
        _ = s ^ (2 * r + 1) / ((r + 1 : ℕ) : ℝ) := by rw [hpow_add, hexp1, mul_one, hcast]
    rw [hleft_eq] at hmul
    have hsub : s ^ (2 * r + 1) / ((r + 1 : ℕ) : ℝ) - s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ) =
        ((r : ℝ) / (((r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ))) * s ^ (2 * r + 1) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hr2 : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hr1, hr2]
      ring
    rw [heatCutoffObjective_def]
    calc
      c * s ^ (2 * r + 1)
        = Real.pi⁻¹ * (s ^ (2 * r + 1) / ((r + 1 : ℕ) : ℝ) -
            s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ)) := by
          dsimp [c]; rw [hsub]; ring
      _ ≤ Real.pi⁻¹ * (s ^ r * Real.exp (s ^ 2 * T) *
            (∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T))) -
            s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ)) := by
          gcongr
  exact tendsto_atTop_mono' atTop hbound
    ((tendsto_pow_atTop (by omega : 2 * r + 1 ≠ 0)).const_mul_atTop hc_pos)

/-- Existence and uniqueness of the positive cutoff threshold `t_δ > 0` solving
`heatCutoffObjective r T t_δ = (δ^2)⁻¹` for `1 ≤ r`, `0 ≤ T`, and `0 < δ`. -/
theorem existsUnique_heatCutoffObjective_eq_inv_sq {r : ℕ} (hr : 1 ≤ r) {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃! t_δ : ℝ, 0 < t_δ ∧ heatCutoffObjective r T t_δ = (δ ^ 2)⁻¹ := by
  have htend : Tendsto (cutoffObjective (heatMultiplierMu T) (heatWeightNu r)) atTop atTop := by
    refine (heatCutoffObjective_tendsto_atTop hr hT).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (cutoffObjective_heat_eq r T hs).symm
  obtain ⟨t_δ, ht_δ_pos, ht_δ_eq⟩ := exists_cutoffObjective_eq_inv_sq
    (heatWeightNu_continuous r) (heatWeightNu_ae_pos r) (heatWeightNu_even r)
    (heatMultiplierMu_continuous T) (heatMultiplierMu_ae_pos T) (norm_heatMultiplierMu_even T)
    (heat_ratio_antitoneOn hr hT) htend hδ
  rw [cutoffObjective_heat_eq r T ht_δ_pos.le] at ht_δ_eq
  refine ⟨t_δ, ⟨ht_δ_pos, ht_δ_eq⟩, fun s ⟨hs_pos, hs_eq⟩ ↦ ?_⟩
  exact (heatCutoffObjective_strictMonoOn hr hT).injOn hs_pos ht_δ_pos
    (hs_eq.trans ht_δ_eq.symm)

end CutoffAnalysis

section MainTheoremAndWitness

private theorem heatOptimalMethod_eq_rescaled_optimalMultiplierMethod {r : ℕ} (hr : 1 ≤ r)
    {T t_δ : ℝ} (hT : 0 ≤ T) (ht_δ : 0 < t_δ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • fourierL2 (heatOptimalMethod r T t_δ y) =
      optimalMultiplierMethod (heatMultiplierMu T) (heatWeightNu r) t_δ y := by
  let σ : ℝ → ℂ := fun t ↦
    Complex.exp (-((t ^ 2 * T : ℝ) : ℂ)) * (heatOptimalWeight r T t_δ t : ℂ)
  have hσ_top : MemLp σ (⊤ : ℝ≥0∞) volume := by
    have hm_meas : AEStronglyMeasurable σ volume := by
      have hm_w : Measurable (heatOptimalWeight r T t_δ) := by
        have heq : heatOptimalWeight r T t_δ = fun t ↦
            max (1 - |t| ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T))) 0 :=
          funext (heatOptimalWeight_def r T t_δ)
        rw [heq]
        fun_prop
      exact (((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-((t ^ 2 * T : ℝ) : ℂ))).measurable).mul
        (Complex.continuous_ofReal.measurable.comp hm_w)).aestronglyMeasurable
    refine memLp_top_of_bound hm_meas 1 (.of_forall fun t ↦ ?_)
    dsimp [σ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatOptimalWeight_nonneg r T t_δ t)]
    calc
      ‖Complex.exp (-((t ^ 2 * T : ℝ) : ℂ))‖ * heatOptimalWeight r T t_δ t
        ≤ 1 * 1 := mul_le_mul (norm_exp_neg_sq_mul_le_one hT t)
            (heatOptimalWeight_le_one ht_δ.le t) (heatOptimalWeight_nonneg r T t_δ t) zero_le_one
      _ = 1 := one_mul 1
  have hσ_mem : MemLp (fun t ↦ σ t * (y : ℝ → ℂ) t) 2 volume := hσ_top.fun_mul (Lp.memLp y)
  have hmethod_coe := coeFn_optimalMultiplierMethod
    (heatWeightNu_continuous r) (heatWeightNu_ae_pos r) (heatWeightNu_even r)
    (heatMultiplierMu_continuous T) (heatMultiplierMu_ae_pos T) (norm_heatMultiplierMu_even T)
    (heat_ratio_antitoneOn hr hT) ht_δ y
  rw [heatOptimalMethod_def, fourierL2.apply_symm_apply]
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) (mulOp σ y),
    coeFn_mulOp hσ_mem, hmethod_coe] with t ht1 ht2 ht3
  rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, ht3,
    optimalMultiplierWeight_heat_eq r T ht_δ.le t, heatMultiplierMu_def]
  dsimp [σ]
  ring

/-- **Main Theorem: Optimal recovery of the solution of the heat equation** (Section 4 of
`main.tex`, lines 491–500): for `1 ≤ r`, `0 ≤ T`, and `0 < δ`, there exists a unique threshold
`t_δ > 0` solving `heatCutoffObjective r T t_δ = (δ ^ 2)⁻¹`, the optimal recovery error equals
`heatOptimalErrorFormula r T δ t_δ`, and `heatOptimalMethod r T t_δ` attains this optimal error. -/
theorem heatEquation_optimalRecovery_theorem {r : ℕ} (hr : 1 ≤ r) {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃! t_δ, 0 < t_δ ∧ heatCutoffObjective r T t_δ = (δ ^ 2)⁻¹ ∧
      heatOptimalRecoveryError T r δ = heatOptimalErrorFormula r T δ t_δ ∧
      heatMethodError T r δ (heatOptimalMethod r T t_δ) = heatOptimalRecoveryError T r δ := by
  obtain ⟨t_δ, ⟨ht_δ_pos, ht_δ_eq⟩, huniq⟩ :=
    existsUnique_heatCutoffObjective_eq_inv_sq hr hT hδ
  have ht_eq : cutoffObjective (heatMultiplierMu T) (heatWeightNu r) t_δ = (δ ^ 2)⁻¹ :=
    (cutoffObjective_heat_eq r T ht_δ_pos.le).trans ht_δ_eq
  have hE_sec2 := optimalRecoveryError_eq_of_cutoff
    (heatWeightNu_continuous r) (heatWeightNu_ae_pos r) (heatWeightNu_even r)
    (heatMultiplierMu_continuous T) (heatMultiplierMu_ae_pos T) (norm_heatMultiplierMu_even T)
    (heat_ratio_antitoneOn hr hT) hδ ht_δ_pos ht_eq
  have hE : heatOptimalRecoveryError T r δ = heatOptimalErrorFormula r T δ t_δ := by
    rw [heatOptimalRecoveryError_eq hT r δ, hE_sec2, heatOptimalErrorFormula_def]
    congr 2
    have hcongr : ∫ t in Set.Icc (-t_δ) t_δ,
        ‖heatMultiplierMu T t‖ ^ 2 *
          optimalMultiplierWeight (heatMultiplierMu T) (heatWeightNu r) t_δ t =
        ∫ t in Set.Icc (-t_δ) t_δ,
          (2 * Real.pi)⁻¹ * (Real.exp (-(2 * t ^ 2 * T)) * heatOptimalWeight r T t_δ t) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_sq_heatMultiplierMu, optimalMultiplierWeight_heat_eq r T ht_δ_pos.le t, mul_assoc]
    rw [hcongr, integral_const_mul]
  have hm_sec2 := methodError_eq_optimalRecoveryError_of_cutoff
    (heatWeightNu_continuous r) (heatWeightNu_ae_pos r) (heatWeightNu_even r)
    (heatMultiplierMu_continuous T) (heatMultiplierMu_ae_pos T) (norm_heatMultiplierMu_even T)
    (heat_ratio_antitoneOn hr hT) hδ ht_δ_pos ht_eq
  have hm_err : heatMethodError T r δ (heatOptimalMethod r T t_δ) =
      heatOptimalRecoveryError T r δ := by
    rw [heatMethodError_def, heatMethodErrorSq_eq_methodErrorSq hT r δ (heatOptimalMethod r T t_δ)]
    have heq_method :
        (fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) •
            fourierL2 (heatOptimalMethod r T t_δ z)) =
          optimalMultiplierMethod (heatMultiplierMu T) (heatWeightNu r) t_δ :=
      funext (heatOptimalMethod_eq_rescaled_optimalMultiplierMethod hr hT ht_δ_pos)
    rw [heq_method, ← methodError_def, hm_sec2, heatOptimalRecoveryError_eq hT r δ]
  exact ⟨t_δ, ⟨ht_δ_pos, ht_δ_eq, hE, hm_err⟩, fun s ⟨hs_pos, hs_eq, _, _⟩ ↦
    huniq s ⟨hs_pos, hs_eq⟩⟩

/-- Joint intended-domain non-vacuity witness for
`Papers.arxiv_2405_11363.heatEquation_optimalRecovery_theorem` and
`Papers.arxiv_2405_11363.exists_classical_heat_solution`: for `r = 1`, `T = 1`, `δ = 1`, a nonzero
scaled Gaussian `u₀ ∈ sobolevBallW2 1` (`u₀ ≠ 0`) admits a classical heat solution `u` satisfying
`∂_t u = ∂_x^2 u` at `(t = 1, x = 0)`, an admissible Fourier-side observation
`rademacherShiftRandomL2Fun (fourierL2 u₀) 1 ∈ admissibleRandomL2Funs (fourierL2 u₀) 1` with
strictly positive variance on `[-1, 1]`, and the full conclusion of
`heatEquation_optimalRecovery_theorem`. -/
theorem heatEquation_joint_witness :
    let r : ℕ := 1
    let T : ℝ := 1
    let δ : ℝ := 1
    (∃ u₀ : Lp ℂ 2 (volume : Measure ℝ), u₀ ∈ sobolevBallW2 r ∧ u₀ ≠ 0 ∧
      (∃ u : ℝ → ℝ → ℂ,
        (∀ t : ℝ, 0 ≤ t → (heatSol t u₀ : ℝ → ℂ) =ᵐ[volume] u t) ∧
        (u 0 : ℝ → ℂ) =ᵐ[volume] u₀ ∧
        (∀ x : ℝ, ContinuousWithinAt (fun t ↦ u t x) (Set.Ici 0) 0) ∧
        (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (u t)) ∧
        HasDerivAt (fun s ↦ u s 0) (iteratedDeriv 2 (u 1) 0) 1) ∧
      rademacherShiftRandomL2Fun (fourierL2 u₀) δ ∈
        admissibleRandomL2Funs (fourierL2 u₀) δ ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (0 : ℝ≥0∞) < ∫⁻ w,
          ‖(rademacherShiftRandomL2Fun (fourierL2 u₀) δ).eval w t -
            (fourierL2 u₀ : ℝ → ℂ) t‖ₑ ^ 2
            ∂(rademacherShiftRandomL2Fun (fourierL2 u₀) δ).prob) ∧
    (∃! t_δ, 0 < t_δ ∧ heatCutoffObjective r T t_δ = (δ ^ 2)⁻¹ ∧
      heatOptimalRecoveryError T r δ = heatOptimalErrorFormula r T δ t_δ ∧
      heatMethodError T r δ (heatOptimalMethod r T t_δ) = heatOptimalRecoveryError T r δ) := by
  dsimp only
  let f₀ : ℝ → ℂ := fun x ↦ (Real.exp (-(x ^ 2) / 2) : ℝ)
  have hf₀_cont : Continuous f₀ := by dsimp [f₀]; fun_prop
  have hf₀_mem : MemLp f₀ 2 volume := by
    have hsq : Integrable (fun x : ℝ ↦ ‖f₀ x‖ ^ 2) volume := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      refine h1.congr (.of_forall fun x ↦ ?_)
      dsimp only [f₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 1
      ring
    exact (memLp_two_iff_integrable_sq_norm hf₀_cont.aestronglyMeasurable).mpr hsq
  let g₀ : Lp ℂ 2 (volume : Measure ℝ) := hf₀_mem.toLp f₀
  have hg₀_ne : g₀ ≠ 0 := by
    intro hzero
    have hg₀_zero : (g₀ : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [hzero]
      exact Lp.coeFn_zero ℂ 2 _
    have hae : f₀ =ᵐ[volume] (0 : ℝ → ℂ) := hf₀_mem.coeFn_toLp.symm.trans hg₀_zero
    have hEq : f₀ = 0 := Measure.eq_of_ae_eq hae hf₀_cont continuous_const
    have hf₀_0 : f₀ 0 = 0 := congrFun hEq 0
    simp [f₀] at hf₀_0
  let df₀ : ℝ → ℂ := fun x ↦ ((-x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)
  have hdf₀_cont : Continuous df₀ := by dsimp [df₀]; fun_prop
  have hdf₀_mem : MemLp df₀ 2 volume := by
    have hsq : Integrable (fun x : ℝ ↦ ‖df₀ x‖ ^ 2) volume := by
      have hdom : Integrable (fun x : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul 2
      refine hdom.mono' (hdf₀_cont.aestronglyMeasurable.norm.pow 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [df₀]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, ← Real.exp_nat_mul]
      have hpoly : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp (x ^ 2 / 2)
      have hx2 : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by linarith
      calc
        x ^ 2 * Real.exp ((2 : ℕ) * (-(x ^ 2) / 2))
          ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp ((2 : ℕ) * (-(x ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg _)
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
    exact (memLp_two_iff_integrable_sq_norm hdf₀_cont.aestronglyMeasurable).mpr hsq
  let g₀' : Lp ℂ 2 (volume : Measure ℝ) := hdf₀_mem.toLp df₀
  have hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤ f₀ df₀ 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf₀_cont.locallyIntegrable.locallyIntegrableOn _)
      (hdf₀_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd_real : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2) / 2))
        (-x * Real.exp (-(x ^ 2) / 2)) x := by
      have hinner : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-x) x := by
        have hsq := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
        refine hsq.congr_deriv ?_
        norm_num
        ring
      simpa [mul_comm] using hinner.exp
    have hd : HasDerivAt f₀ (df₀ x) x := hd_real.ofReal_comp
    simpa using hd.hasFDerivAt.hasLineDerivAt 1
  have hweak_g : TauCeti.HasWeakLineDerivOn volume ⊤ (g₀ : ℝ → ℂ) (g₀' : ℝ → ℂ) 1 := by
    have hg_top : (f₀ : ℝ → ℂ) =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens ℝ)]
        (g₀ : ℝ → ℂ) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        hf₀_mem.coeFn_toLp.symm
    have hg'_top : (df₀ : ℝ → ℂ) =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens ℝ)]
        (g₀' : ℝ → ℂ) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        hdf₀_mem.coeFn_toLp.symm
    exact (hweak_f.congr_ae hg_top).congr_ae_deriv hg'_top
  have hg₀_sob : MemSobolevW2 1 g₀ :=
    (memSobolevW2_succ 0 g₀).mpr ⟨g₀', hweak_g, memSobolevW2_zero g₀'⟩
  let c : ℝ := (‖sobolevDerivLp 1 g₀‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := (c : ℂ) • g₀
  have hu₀_sob : MemSobolevW2 1 u₀ := hg₀_sob.smul (c : ℂ)
  have hu₀_ball : u₀ ∈ sobolevBallW2 1 := by
    rw [mem_sobolevBallW2_iff]
    refine ⟨hu₀_sob, ?_⟩
    rw [show sobolevDerivLp 1 u₀ = (c : ℂ) • sobolevDerivLp 1 g₀ from
      sobolevDerivLp_smul (c : ℂ) hg₀_sob, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    dsimp [c]
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have hu₀_ne : u₀ ≠ 0 := by
    intro hzero
    have hcz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    exact hg₀_ne ((smul_eq_zero.mp hzero).resolve_left hcz)
  obtain ⟨u, hu_ae, hu0, hu_cont, hu_cd, hu_pde⟩ :=
    exists_classical_heat_solution le_rfl hu₀_sob
  refine ⟨⟨u₀, hu₀_ball, hu₀_ne,
    ⟨u, hu_ae, hu0, hu_cont, hu_cd, hu_pde 1 zero_lt_one 0⟩,
    rademacherShiftRandomL2Fun_mem_admissible (fourierL2 u₀) 1, fun t ht ↦ ?_⟩,
    heatEquation_optimalRecovery_theorem le_rfl zero_le_one zero_lt_one⟩
  rw [rademacherShiftRandomL2Fun_var_on_Icc (fourierL2 u₀) 1 ht]
  norm_num

end MainTheoremAndWitness

end Papers.arxiv_2405_11363

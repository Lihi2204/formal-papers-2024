module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.Compact

/-!
# Multiscale Hierarchical Decomposition for Blind Deconvolution: Variational Model and Residuals

This module formalizes the variational framework and residual convergence analysis (Sections 1 and
2) of Wolf, Kindermann, Resmerita, and Vese, *Applications of multiscale hierarchical decomposition
to blind deconvolution* (`arXiv:2409.08734`), under standard Lean axioms.

## Main declarations

* `Plane`, `ImageL2`, `ComplexImageL2`: $\mathbb{R}^2$, $L^2(\mathbb{R}^2)$, and
  $L^2(\mathbb{R}^2, \mathbb{C})$.
* `convL2`: $L^2(\mathbb{R}^2)$ convolution $k * u : \mathbb{R}^2 \to \mathbb{R}$, with
  Cauchy–Schwarz existence everywhere, bound $|(k * u)(x)| \le \|k\|_{L^2}\|u\|_{L^2}$,
  continuity, commutativity, bilinearity, scaling symmetry $(m k) * (m^{-1} u) = k * u$, and
  non-additivity on pairs.
* `indicatorPenalty`, `l2ResidualSq`, `dataFidelity`, `unconstrainedFidelity`:
  $\mathbb{R}_{\ge 0}^\infty$ indicator penalties and $L^2$ data fidelities, plus
  $\overline{\mathbb{R}}$ bridges.
* `mhdmInitialObj`, `mhdmStepObj`, `mhdmSubstObj`, `IsMHDMSequence`: initial, incremental, and
  substituted MHDM variational problems and their equivalence under $U_{n+1} = u_{n+1} + U_n$,
  $K_{n+1} = k_{n+1} + K_n$.
* `mhdm_residual_antitone_noiseFree`, `mhdm_residual_le_noiseFree`,
  `mhdm_residual_antitone_noisy`, `mhdm_residual_le_noisy`: noise-free and noisy residual
  monotonicity and $O((n+1)^{-1})$ rate estimates.
* `discrepancyIndex`, `discrepancyIndex_eq_max_add_one`,
  `mhdm_discrepancy_residual_tendsto_zero`, `mhdm_discrepancy_trueResidual_tendsto_zero`: Morozov
  discrepancy stopping index, its $\max\{n : \Phi > \tau\delta^2\} + 1$ characterization, and
  residual convergence as $\delta \to 0^+$.

## Source correspondence

* Section 1, eqs. `(1.2)`–`(1.7)`: `convL2_scale_inv`, `exists_convL2_add_ne`, `blurredNoisyObs`,
  `indicatorPenalty`, `dataFidelity`, `mhdmInitialObj`, `mhdmStepObj`, `mhdmSubstObj`,
  `isMHDMStepMin_iff_isMHDMSubstMin`, `IsMHDMSequence`. Note: `ex_article.tex` writes
  $\Phi(K, U, f^\delta)$ in eqs. `(1.4)`–`(1.7)`, eq. `(2.2)`, and Theorem 2.2, and swaps to
  $\Phi(U_n, K_n, f)$ in Theorem 2.1; we consistently use `(K U : ImageL2) (f : Plane → ℝ)`.
* Section 2, Theorem 2.1 (`thm:Convergence_Residual`): `mhdm_residual_antitone_noiseFree`,
  `mhdm_residual_le_noiseFree`, `mhdm_residual_toReal_le_noiseFree`,
  `mhdm_residual_tendsto_zero_noiseFree`, `mhdm_dataFidelity_le_noiseFree`.
* Section 2, eq. `(2.2)` & Theorem 2.2 (`thm:noisy_residual`): `discrepancyIndex`,
  `discrepancySublevel_nonempty_of_noisy`, `discrepancyIndex_eq_max_add_one`,
  `mhdm_residual_antitone_noisy`, `mhdm_residual_le_noisy`, `mhdm_residual_toReal_le_noisy`,
  `mhdm_discrepancy_residual_tendsto_zero`, `mhdm_residual_tendsto_zero_of_tendsto_atTop`,
  `mhdm_discrepancy_trueResidual_tendsto_zero`.

## Formalization Notes

None in Sections 1 and 2. Note that residual convergence at the Morozov stopping index
$n^*(\delta)$ in Theorem 2.2 holds unconditionally without assuming $n^*(\delta)$ is unbounded as
$\delta \to 0^+$, since $\Phi(K_{n^*(\delta)}, U_{n^*(\delta)}, f^\delta) \le \tau\delta^2 \to 0$
directly; both this unconditional theorem and the rate-based theorem for $n(\delta) \to \infty$ are
proved below.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2409_08734

/-! ### Spatial domain, $L^2(\mathbb{R}^2)$, and $L^2 * L^2$ convolution -/

/-- The two-dimensional Euclidean spatial domain $\mathbb{R}^2$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Real-valued square-integrable functions $L^2(\mathbb{R}^2)$ with respect to Lebesgue measure. -/
abbrev ImageL2 : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure Plane)

/-- Complex-valued square-integrable functions $L^2(\mathbb{R}^2, \mathbb{C})$. -/
abbrev ComplexImageL2 : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure Plane)

/-- Convolution $(k * u)(x) = \int_{\mathbb{R}^2} k(t) u(x - t)\,dt$ on $L^2(\mathbb{R}^2)$. -/
def convL2 (k u : ImageL2) : Plane → ℝ :=
  MeasureTheory.convolution (k : Plane → ℝ) (u : Plane → ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume

theorem convL2_def (k u : ImageL2) : convL2 k u = MeasureTheory.convolution (k : Plane → ℝ)
    (u : Plane → ℝ) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume := by rfl

@[simp, grind =] theorem convL2_apply (k u : ImageL2) (x : Plane) :
    convL2 k u x = ∫ t : Plane, (k : Plane → ℝ) t * (u : Plane → ℝ) (x - t) := by rfl

private def subLeftLp (x : Plane) : ImageL2 →ₗᵢ[ℝ] ImageL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun t : Plane ↦ x - t)
    (Measure.measurePreserving_sub_left MeasureTheory.volume x)

private theorem convL2_eq_inner (k u : ImageL2) (x : Plane) :
    convL2 k u x = inner ℝ k (subLeftLp x u) := by
  rw [convL2_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    (Measure.measurePreserving_sub_left MeasureTheory.volume x)] with t ht
  have h1 : (subLeftLp x u : Plane → ℝ) t = (u : Plane → ℝ) (x - t) := ht
  rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]

/-- For $k, u \in L^2(\mathbb{R}^2)$, the convolution $k * u$ exists everywhere. -/
theorem convL2_exists (k u : ImageL2) :
    MeasureTheory.ConvolutionExists (k : Plane → ℝ) (u : Plane → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume :=
  ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ) (Lp.memLp k) (Lp.memLp u)

/-- Symmetric integral representation $(k * u)(x) = \int_{\mathbb{R}^2} k(x - t) u(t)\,dt$. -/
theorem convL2_apply_swap (k u : ImageL2) (x : Plane) :
    convL2 k u x = ∫ t : Plane, (k : Plane → ℝ) (x - t) * (u : Plane → ℝ) t := by
  rw [convL2_def]; exact convolution_mul_swap

/-- Pointwise Cauchy–Schwarz bound $|(k * u)(x)| \le \|k\|_{L^2} \|u\|_{L^2}$. -/
theorem abs_convL2_le (k u : ImageL2) (x : Plane) : |convL2 k u x| ≤ ‖k‖ * ‖u‖ := by
  rw [convL2_eq_inner]
  exact (abs_real_inner_le_norm k (subLeftLp x u)).trans_eq (by rw [(subLeftLp x).norm_map])

/-- Commutativity of $L^2$ convolution: $k * u = u * k$. -/
theorem convL2_comm (k u : ImageL2) : convL2 k u = convL2 u k := by
  rw [convL2_def, convL2_def]
  exact convolution_symm (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a)

@[simp] theorem convL2_zero_left (u : ImageL2) : convL2 0 u = 0 := by
  ext x; rw [Pi.zero_apply, convL2_eq_inner, inner_zero_left]
@[simp] theorem convL2_zero_right (k : ImageL2) : convL2 k 0 = 0 := by
  rw [convL2_comm, convL2_zero_left]
theorem convL2_add_left (k₁ k₂ u : ImageL2) : convL2 (k₁ + k₂) u = convL2 k₁ u + convL2 k₂ u := by
  ext x; rw [Pi.add_apply, convL2_eq_inner, convL2_eq_inner, convL2_eq_inner, inner_add_left]
theorem convL2_add_right (k u₁ u₂ : ImageL2) : convL2 k (u₁ + u₂) = convL2 k u₁ + convL2 k u₂ := by
  simp_rw [convL2_comm k]; exact convL2_add_left u₁ u₂ k
theorem convL2_smul_left (c : ℝ) (k u : ImageL2) : convL2 (c • k) u = c • convL2 k u := by
  ext x; rw [Pi.smul_apply, convL2_eq_inner, convL2_eq_inner, real_inner_smul_left, smul_eq_mul]
theorem convL2_smul_right (c : ℝ) (k u : ImageL2) : convL2 k (c • u) = c • convL2 k u := by
  simp_rw [convL2_comm k]; exact convL2_smul_left c u k
@[simp] theorem convL2_neg_left (k u : ImageL2) : convL2 (-k) u = -convL2 k u := by
  ext x; rw [Pi.neg_apply, convL2_eq_inner, convL2_eq_inner, inner_neg_left]
@[simp] theorem convL2_neg_right (k u : ImageL2) : convL2 k (-u) = -convL2 k u := by
  simp_rw [convL2_comm k]; exact convL2_neg_left u k
theorem convL2_sub_left (k₁ k₂ u : ImageL2) : convL2 (k₁ - k₂) u = convL2 k₁ u - convL2 k₂ u := by
  ext x; rw [Pi.sub_apply, convL2_eq_inner, convL2_eq_inner, convL2_eq_inner, inner_sub_left]
theorem convL2_sub_right (k u₁ u₂ : ImageL2) : convL2 k (u₁ - u₂) = convL2 k u₁ - convL2 k u₂ := by
  simp_rw [convL2_comm k]; exact convL2_sub_left u₁ u₂ k

theorem convL2_sum_left {ι : Type*} (s : Finset ι) (k : ι → ImageL2) (u : ImageL2) :
    convL2 (∑ i ∈ s, k i) u = ∑ i ∈ s, convL2 (k i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, convL2_add_left, ih]

theorem convL2_sum_right {ι : Type*} (k : ImageL2) (s : Finset ι) (u : ι → ImageL2) :
    convL2 k (∑ i ∈ s, u i) = ∑ i ∈ s, convL2 k (u i) := by
  simp_rw [convL2_comm k]; exact convL2_sum_left s u k

/-- Convolution of any two $L^2(\mathbb{R}^2)$ functions is continuous on $\mathbb{R}^2$. -/
@[fun_prop] theorem continuous_convL2 (k u : ImageL2) : Continuous (convL2 k u) := by
  have hconv : convL2 k u = fun x ↦ inner ℝ k (Lp.compMeasurePreserving
      ((ContinuousMap.mk (fun p : Plane × Plane ↦ p.1 - p.2) continuous_sub).curry x)
      (Measure.measurePreserving_sub_left MeasureTheory.volume x) u) := by
    ext x; exact convL2_eq_inner k u x
  rw [hconv]
  exact continuous_const.inner <| continuous_const.compMeasurePreservingLp
    (ContinuousMap.mk (fun p : Plane × Plane ↦ p.1 - p.2) continuous_sub).curry.continuous
    (fun x ↦ Measure.measurePreserving_sub_left MeasureTheory.volume x) (by norm_num)

/-- The convolution $k * u$ is almost everywhere strongly measurable on $\mathbb{R}^2$. -/
theorem aestronglyMeasurable_convL2 (k u : ImageL2) :
    MeasureTheory.AEStronglyMeasurable (convL2 k u) MeasureTheory.volume :=
  (continuous_convL2 k u).aestronglyMeasurable

/-- Blind deconvolution scaling symmetry: $(m k) * (m^{-1} u) = k * u$ for every $m \ne 0$. -/
theorem convL2_scale_inv (k u : ImageL2) {m : ℝ} (hm : m ≠ 0) :
    convL2 (m • k) (m⁻¹ • u) = convL2 k u := by
  rw [convL2_smul_left, convL2_smul_right, smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- Indicator in $L^2(\mathbb{R}^2)$ of the open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
def unitBallIndicatorL2 : ImageL2 :=
  MeasureTheory.indicatorConstLp 2 Metric.isOpen_ball.measurableSet
    (MeasureTheory.measure_ball_lt_top (x := (0 : Plane)) (r := 1)).ne (1 : ℝ)

theorem norm_unitBallIndicatorL2_pos : 0 < ‖unitBallIndicatorL2‖ := by
  rw [norm_pos_iff]; intro hzero
  have hmeas_pos : 0 < MeasureTheory.volume (Metric.ball (0 : Plane) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hnorm := MeasureTheory.norm_indicatorConstLp (p := 2)
    (μ := MeasureTheory.volume) (hs := Metric.isOpen_ball.measurableSet)
    (hμs := (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
      (x := (0 : Plane)) (r := 1)).ne) (c := (1 : ℝ)) (by norm_num) (by norm_num)
  change indicatorConstLp 2 _ _ (1 : ℝ) = 0 at hzero
  rw [hzero, norm_zero, norm_one, one_mul, MeasureTheory.measureReal_def] at hnorm
  have hrpow_pos : 0 < (MeasureTheory.volume (Metric.ball (0 : Plane) 1)).toReal ^
      (1 / ENNReal.toReal 2) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hmeas_pos.ne'
      (MeasureTheory.measure_ball_lt_top (x := (0 : Plane)) (r := 1)).ne) _
  linarith

theorem unitBallIndicatorL2_ne_zero : unitBallIndicatorL2 ≠ 0 :=
  norm_pos_iff.mp norm_unitBallIndicatorL2_pos

theorem convL2_unitBallIndicatorL2_zero_pos :
    0 < convL2 unitBallIndicatorL2 unitBallIndicatorL2 0 := by
  rw [convL2_eq_inner]
  have hsymm : subLeftLp 0 unitBallIndicatorL2 = unitBallIndicatorL2 := by
    change Lp.compMeasurePreserving (fun t : Plane ↦ (0 : Plane) - t)
      (Measure.measurePreserving_sub_left MeasureTheory.volume 0) unitBallIndicatorL2 =
      unitBallIndicatorL2
    unfold unitBallIndicatorL2; rw [Lp.indicatorConstLp_compMeasurePreserving]; congr 1; ext t; simp
  rw [hsymm, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos norm_unitBallIndicatorL2_pos

theorem convL2_unitBallIndicatorL2_ne_zero :
    convL2 unitBallIndicatorL2 unitBallIndicatorL2 ≠ 0 := fun h ↦ by
  have h0 : convL2 unitBallIndicatorL2 unitBallIndicatorL2 0 = 0 := congrFun h 0
  linarith [convL2_unitBallIndicatorL2_zero_pos]

/-- Non-additivity of convolution under simultaneous decomposition of kernel and image. -/
theorem exists_convL2_add_ne :
    ∃ k₀ k₁ u₀ u₁ : ImageL2, convL2 (k₀ + k₁) (u₀ + u₁) ≠ convL2 k₀ u₀ + convL2 k₁ u₁ := by
  refine ⟨unitBallIndicatorL2, unitBallIndicatorL2, unitBallIndicatorL2, unitBallIndicatorL2, ?_⟩
  intro h; have h0 := congrFun h 0
  simp only [convL2_add_left, convL2_add_right, Pi.add_apply] at h0
  linarith [convL2_unitBallIndicatorL2_zero_pos]

/-- Multiscale non-additivity for $(n + 1)$-term decompositions ($n \ge 1$). -/
theorem exists_convL2_sum_ne {n : ℕ} (hn : 1 ≤ n) :
    ∃ k u : ℕ → ImageL2,
      convL2 (∑ i ∈ Finset.range (n + 1), k i) (∑ i ∈ Finset.range (n + 1), u i) ≠
        ∑ i ∈ Finset.range (n + 1), convL2 (k i) (u i) := by
  refine ⟨fun _ ↦ unitBallIndicatorL2, fun _ ↦ unitBallIndicatorL2, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp only [Finset.sum_const, Finset.card_range, Finset.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    convL2_smul_left, convL2_smul_right, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
    Nat.cast_one] at h0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpos : 0 < ((n : ℝ) + 1) * convL2 unitBallIndicatorL2 unitBallIndicatorL2 0 :=
    mul_pos (by positivity) convL2_unitBallIndicatorL2_zero_pos
  nlinarith

/-- Forward additive blur-and-noise model $f^\delta = K^\dagger * U^\dagger + n^\delta$. -/
def blurredNoisyObs (K_dag U_dag : ImageL2) (n_noise : Plane → ℝ) : Plane → ℝ :=
  fun x ↦ convL2 K_dag U_dag x + n_noise x
theorem blurredNoisyObs_def (K_dag U_dag : ImageL2) (n_noise : Plane → ℝ) :
    blurredNoisyObs K_dag U_dag n_noise = fun x ↦ convL2 K_dag U_dag x + n_noise x := by rfl
@[simp, grind =] theorem blurredNoisyObs_apply (K_dag U_dag : ImageL2)
    (n_noise : Plane → ℝ) (x : Plane) :
    blurredNoisyObs K_dag U_dag n_noise x = convL2 K_dag U_dag x + n_noise x := by rfl
@[simp] theorem blurredNoisyObs_zero (K_dag U_dag : ImageL2) :
    blurredNoisyObs K_dag U_dag 0 = convL2 K_dag U_dag := by ext x; simp

/-! ### Extended-real regularizers, indicator penalties, and $L^2$ data fidelities -/

/-- Effective domain $\mathrm{dom}\,J = \{v \in L^2(\mathbb{R}^2) \mid J(v) < \infty\}$. -/
def effectiveDom (J : ImageL2 → ℝ≥0∞) : Set ImageL2 := {v : ImageL2 | J v < ⊤}
theorem effectiveDom_def (J : ImageL2 → ℝ≥0∞) : effectiveDom J = {v : ImageL2 | J v < ⊤} := by rfl
@[simp, grind =] theorem mem_effectiveDom (J : ImageL2 → ℝ≥0∞) (v : ImageL2) :
    v ∈ effectiveDom J ↔ J v < ⊤ := by rfl

/-- Properness of $J : L^2(\mathbb{R}^2) \to \mathbb{R}_{\ge 0}^\infty$. -/
def IsProperFunctional (J : ImageL2 → ℝ≥0∞) : Prop := (effectiveDom J).Nonempty
theorem isProperFunctional_iff (J : ImageL2 → ℝ≥0∞) :
    IsProperFunctional J ↔ ∃ v : ImageL2, J v < ⊤ := by rfl

/-- Minimality of a functional $J : L^2(\mathbb{R}^2) \to \mathbb{R}_{\ge 0}^\infty$ at $0$. -/
def IsMinimalAtZero (J : ImageL2 → ℝ≥0∞) : Prop := ∀ v : ImageL2, J 0 ≤ J v
theorem isMinimalAtZero_iff (J : ImageL2 → ℝ≥0∞) :
    IsMinimalAtZero J ↔ ∀ v : ImageL2, J 0 ≤ J v := by rfl

/-- Difference quasi-subadditivity $J(v_1 - v_2) \le C (J(v_1) + J(v_2))$ on $L^2(\mathbb{R}^2)$. -/
def HasDiffQuasiSubadd (J : ImageL2 → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ v₁ v₂ : ImageL2, J (v₁ - v₂) ≤ ENNReal.ofReal C * (J v₁ + J v₂)
theorem hasDiffQuasiSubadd_iff (J : ImageL2 → ℝ≥0∞) (C : ℝ) :
    HasDiffQuasiSubadd J C ↔
      ∀ v₁ v₂ : ImageL2, J (v₁ - v₂) ≤ ENNReal.ofReal C * (J v₁ + J v₂) := by rfl

/-- Conversion from an $\overline{\mathbb{R}}$-valued functional to $\mathbb{R}_{\ge 0}^\infty$. -/
def erealToENNRealFunctional (J : ImageL2 → EReal) : ImageL2 → ℝ≥0∞ := fun v ↦ (J v).toENNReal
/-- Embedding of an $\mathbb{R}_{\ge 0}^\infty$-valued functional into $\overline{\mathbb{R}}$. -/
def ennrealToERealFunctional (J : ImageL2 → ℝ≥0∞) : ImageL2 → EReal := fun v ↦ (J v).toEReal
@[simp, grind =] theorem erealToENNRealFunctional_apply (J : ImageL2 → EReal) (v : ImageL2) :
    erealToENNRealFunctional J v = (J v).toENNReal := by rfl
@[simp, grind =] theorem ennrealToERealFunctional_apply (J : ImageL2 → ℝ≥0∞) (v : ImageL2) :
    ennrealToERealFunctional J v = (J v).toEReal := by rfl
@[simp] theorem erealToENNReal_ennrealToERealFunctional (J : ImageL2 → ℝ≥0∞) :
    erealToENNRealFunctional (ennrealToERealFunctional J) = J := by ext v; simp
theorem ennrealToEReal_erealToENNRealFunctional {J : ImageL2 → EReal} (hJ : ∀ v, 0 ≤ J v) :
    ennrealToERealFunctional (erealToENNRealFunctional J) = J := by
  ext v; exact EReal.coe_toENNReal (hJ v)

/-- Characteristic convex indicator penalty $\delta_S(z) \in \{0, \infty\}$ of a constraint set. -/
def indicatorPenalty (S : Set ImageL2) (z : ImageL2) : ℝ≥0∞ := by
  classical exact if z ∈ S then 0 else ⊤
theorem indicatorPenalty_def (S : Set ImageL2) (z : ImageL2) :
    indicatorPenalty S z = @ite _ (z ∈ S) (Classical.propDecidable _) 0 ⊤ := by rfl
@[simp, grind =] theorem indicatorPenalty_of_mem {S : Set ImageL2} {z : ImageL2} (hz : z ∈ S) :
    indicatorPenalty S z = 0 := by
  classical rw [indicatorPenalty_def, ite_eq_left_iff]; exact fun h ↦ absurd hz h
@[simp, grind =] theorem indicatorPenalty_of_notMem {S : Set ImageL2} {z : ImageL2} (hz : z ∉ S) :
    indicatorPenalty S z = ⊤ := by
  classical rw [indicatorPenalty_def, ite_eq_right_iff]; exact fun h ↦ absurd h hz
@[grind =] theorem indicatorPenalty_univ (z : ImageL2) : indicatorPenalty Set.univ z = 0 :=
  indicatorPenalty_of_mem (Set.mem_univ z)
@[simp] theorem indicatorPenalty_lt_top_iff {S : Set ImageL2} {z : ImageL2} :
    indicatorPenalty S z < ⊤ ↔ z ∈ S := by by_cases hz : z ∈ S <;> simp [hz]
@[simp] theorem indicatorPenalty_eq_zero_iff {S : Set ImageL2} {z : ImageL2} :
    indicatorPenalty S z = 0 ↔ z ∈ S := by by_cases hz : z ∈ S <;> simp [hz]

/-- If $S \subseteq L^2(\mathbb{R}^2)$ is closed, its indicator penalty is lower semicontinuous. -/
theorem lowerSemicontinuous_indicatorPenalty {S : Set ImageL2} (hS : IsClosed S) :
    LowerSemicontinuous (indicatorPenalty S) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  by_cases hy : y = ⊤
  · subst hy; simp [isClosed_univ]
  · suffices indicatorPenalty S ⁻¹' Set.Iic y = S by rwa [this]
    ext z; by_cases hz : z ∈ S <;> simp [hz, hy]

/-- Convexity inequality in $\mathbb{R}_{\ge 0}^\infty$ for the indicator of a convex set. -/
theorem indicatorPenalty_convex_le {S : Set ImageL2} (hS : Convex ℝ S)
    (x y : ImageL2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    indicatorPenalty S (a • x + b • y) ≤
      ENNReal.ofReal a * indicatorPenalty S x + ENNReal.ofReal b * indicatorPenalty S y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simp
    · by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · rw [indicatorPenalty_of_mem (hS hx hy ha hb hab)]; exact zero_le
        · simp [indicatorPenalty_of_notMem hy, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne']
      · simp [indicatorPenalty_of_notMem hx, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']

/-- Squared $L^2(\mathbb{R}^2)$ residual $\|f - K * U\|_{L^2}^2 \in \mathbb{R}_{\ge 0}^\infty$. -/
def l2ResidualSq (K U : ImageL2) (f : Plane → ℝ) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (fun x ↦ f x - convL2 K U x) 2 MeasureTheory.volume ^ 2
theorem l2ResidualSq_def (K U : ImageL2) (f : Plane → ℝ) : l2ResidualSq K U f =
    MeasureTheory.eLpNorm (fun x ↦ f x - convL2 K U x) 2 MeasureTheory.volume ^ 2 := by rfl
@[simp, grind =] theorem l2ResidualSq_apply (K U : ImageL2) (f : Plane → ℝ) : l2ResidualSq K U f =
    MeasureTheory.eLpNorm (fun x ↦ f x - convL2 K U x) 2 MeasureTheory.volume ^ 2 := by rfl
theorem l2ResidualSq_comm (K U : ImageL2) (f : Plane → ℝ) :
    l2ResidualSq K U f = l2ResidualSq U K f := by simp only [l2ResidualSq_def, convL2_comm K U]
theorem l2ResidualSq_scale_inv (K U : ImageL2) (f : Plane → ℝ) {m : ℝ} (hm : m ≠ 0) :
    l2ResidualSq (m • K) (m⁻¹ • U) f = l2ResidualSq K U f := by
  simp only [l2ResidualSq_def, convL2_scale_inv K U hm]
theorem l2ResidualSq_self (K U : ImageL2) : l2ResidualSq K U (convL2 K U) = 0 := by simp
theorem l2ResidualSq_congr_ae {K U : ImageL2} {f₁ f₂ : Plane → ℝ}
    (hf : f₁ =ᵐ[MeasureTheory.volume] f₂) : l2ResidualSq K U f₁ = l2ResidualSq K U f₂ := by
  rw [l2ResidualSq_def, l2ResidualSq_def]; congr 1
  refine eLpNorm_congr_ae ?_; filter_upwards [hf] with x hx; rw [hx]

/-- Lebesgue-integral characterization of `l2ResidualSq` for a.e. strongly measurable signals. -/
theorem l2ResidualSq_eq_lintegral (K U : ImageL2) {f : Plane → ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) :
    l2ResidualSq K U f =
      ∫⁻ x : Plane, ENNReal.ofReal ((f x - convL2 K U x) ^ 2) ∂MeasureTheory.volume := by
  have hmeas := hf.sub (aestronglyMeasurable_convL2 K U)
  rw [l2ResidualSq_def]
  change MeasureTheory.eLpNorm (f - convL2 K U) 2 MeasureTheory.volume ^ 2 = _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul]; norm_num
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- When $f - K * U \in L^2(\mathbb{R}^2)$, `l2ResidualSq` equals the squared `Lp` norm. -/
theorem l2ResidualSq_eq_ofReal_norm_sq (K U : ImageL2) {f : Plane → ℝ}
    (h : MeasureTheory.MemLp (fun x ↦ f x - convL2 K U x) 2 MeasureTheory.volume) :
    l2ResidualSq K U f = ENNReal.ofReal (‖h.toLp (fun x ↦ f x - convL2 K U x)‖ ^ 2) := by
  rw [l2ResidualSq_def, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h.eLpNorm_lt_top.ne]

/-- When $f - K * U \notin L^2(\mathbb{R}^2)$, `l2ResidualSq K U f = ⊤`. -/
theorem l2ResidualSq_eq_top_of_not_memLp (K U : ImageL2) {f : Plane → ℝ}
    (h : ¬MeasureTheory.MemLp (fun x ↦ f x - convL2 K U x) 2 MeasureTheory.volume) :
    l2ResidualSq K U f = ⊤ := by
  rw [l2ResidualSq_def, top_unique (not_lt.mp (mt memLp_iff.mpr h))]; simp

/-- When $f \in L^2(\mathbb{R}^2)$ and $K * U \in L^2(\mathbb{R}^2)$, `l2ResidualSq` coincides with
the squared norm $\|f - K * U\|_{L^2}^2$ in `ImageL2`. -/
theorem l2ResidualSq_coe_imageL2 (K U f : ImageL2)
    (hconv : MeasureTheory.MemLp (convL2 K U) 2 MeasureTheory.volume) :
    l2ResidualSq K U (f : Plane → ℝ) = ENNReal.ofReal (‖f - hconv.toLp (convL2 K U)‖ ^ 2) := by
  have hsub := (Lp.memLp f).sub hconv
  rw [l2ResidualSq_eq_ofReal_norm_sq K U hsub]; congr 2
  have heq : hsub.toLp _ = f - hconv.toLp (convL2 K U) := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp hsub).trans <| Filter.EventuallyEq.symm <|
      (Lp.coeFn_sub f (hconv.toLp (convL2 K U))).trans ?_
    filter_upwards [MemLp.coeFn_toLp hconv] with x hx; simp [hx]
  exact congrArg (‖·‖) heq

theorem l2ResidualSq_blurredNoisyObs (K_dag U_dag : ImageL2) (n_noise : Plane → ℝ) :
    l2ResidualSq K_dag U_dag (blurredNoisyObs K_dag U_dag n_noise) =
      MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ^ 2 := by simp

theorem l2ResidualSq_le_of_ae_eq_add_noise {K_dag U_dag : ImageL2} {f_obs n_noise : Plane → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : f_obs =ᵐ[MeasureTheory.volume] fun x ↦ convL2 K_dag U_dag x + n_noise x)
    (hn : MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) :
    l2ResidualSq K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2) := by
  rw [l2ResidualSq_congr_ae hf, ← blurredNoisyObs_def, l2ResidualSq_blurredNoisyObs,
    ENNReal.ofReal_pow hδ]
  exact pow_le_pow_left' hn 2

/-- Constrained $L^2$ data-fidelity functional
$\Phi(K, U, f^\delta) = \|f^\delta - K * U\|_{L^2}^2 + \delta_{S_1}(U) + \delta_{S_2}(K)$. -/
def dataFidelity (S₁ S₂ : Set ImageL2) (K U : ImageL2) (f : Plane → ℝ) : ℝ≥0∞ :=
  l2ResidualSq K U f + indicatorPenalty S₁ U + indicatorPenalty S₂ K
theorem dataFidelity_def (S₁ S₂ : Set ImageL2) (K U : ImageL2) (f : Plane → ℝ) :
    dataFidelity S₁ S₂ K U f =
      l2ResidualSq K U f + indicatorPenalty S₁ U + indicatorPenalty S₂ K := by rfl
@[simp, grind =] theorem dataFidelity_apply (S₁ S₂ : Set ImageL2) (K U : ImageL2) (f : Plane → ℝ) :
    dataFidelity S₁ S₂ K U f =
      l2ResidualSq K U f + indicatorPenalty S₁ U + indicatorPenalty S₂ K := by rfl

/-- Unconstrained $L^2$ data-fidelity functional $\Phi(K, U, f) = \|f - K * U\|_{L^2}^2$. -/
def unconstrainedFidelity (K U : ImageL2) (f : Plane → ℝ) : ℝ≥0∞ := l2ResidualSq K U f
theorem unconstrainedFidelity_def (K U : ImageL2) (f : Plane → ℝ) :
    unconstrainedFidelity K U f = l2ResidualSq K U f := by rfl
@[simp, grind =] theorem unconstrainedFidelity_apply (K U : ImageL2) (f : Plane → ℝ) :
    unconstrainedFidelity K U f = l2ResidualSq K U f := by rfl
theorem dataFidelity_univ (K U : ImageL2) (f : Plane → ℝ) :
    dataFidelity Set.univ Set.univ K U f = unconstrainedFidelity K U f := by simp
theorem dataFidelity_of_mem {S₁ S₂ : Set ImageL2} {K U : ImageL2}
    (hU : U ∈ S₁) (hK : K ∈ S₂) (f : Plane → ℝ) :
    dataFidelity S₁ S₂ K U f = l2ResidualSq K U f := by simp [hU, hK]
theorem dataFidelity_self_of_mem {S₁ S₂ : Set ImageL2} {K U : ImageL2}
    (hU : U ∈ S₁) (hK : K ∈ S₂) : dataFidelity S₁ S₂ K U (convL2 K U) = 0 := by
  rw [dataFidelity_of_mem hU hK, l2ResidualSq_self]
theorem dataFidelity_lt_top_iff {S₁ S₂ : Set ImageL2} {K U : ImageL2} {f : Plane → ℝ} :
    dataFidelity S₁ S₂ K U f < ⊤ ↔ l2ResidualSq K U f < ⊤ ∧ U ∈ S₁ ∧ K ∈ S₂ := by
  simp [dataFidelity_apply, ENNReal.add_lt_top, and_assoc]
theorem dataFidelity_le_of_ae_eq_add_noise {S₁ S₂ : Set ImageL2} {K_dag U_dag : ImageL2}
    {f_obs n_noise : Plane → ℝ} {δ : ℝ} (hU : U_dag ∈ S₁) (hK : K_dag ∈ S₂) (hδ : 0 ≤ δ)
    (hf : f_obs =ᵐ[MeasureTheory.volume] fun x ↦ convL2 K_dag U_dag x + n_noise x)
    (hn : MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) :
    dataFidelity S₁ S₂ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2) := by
  rw [dataFidelity_of_mem hU hK]; exact l2ResidualSq_le_of_ae_eq_add_noise hδ hf hn

/-! ### Multiscale hierarchical decomposition variational problems -/

section MHDMProblems

variable (Φ : ImageL2 → ImageL2 → (Plane → ℝ) → ℝ≥0∞) (J₁ J₂ : ImageL2 → ℝ≥0∞)

/-- Initial MHDM objective $\Phi(k, u, f) + \lambda_0 J_1(u) + \mu_0 J_2(k)$. -/
def mhdmInitialObj (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u k : ImageL2) : ℝ≥0∞ :=
  Φ k u f + ENNReal.ofReal lam₀ * J₁ u + ENNReal.ofReal mu₀ * J₂ k
theorem mhdmInitialObj_def (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u k : ImageL2) :
    mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u k =
      Φ k u f + ENNReal.ofReal lam₀ * J₁ u + ENNReal.ofReal mu₀ * J₂ k := by rfl
@[simp, grind =] theorem mhdmInitialObj_apply (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u k : ImageL2) :
    mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u k =
      Φ k u f + ENNReal.ofReal lam₀ * J₁ u + ENNReal.ofReal mu₀ * J₂ k := by rfl

/-- Step MHDM objective $\Phi(k + K_n, u + U_n, f) + \lambda_{n+1} J_1(u) + \mu_{n+1} J_2(k)$. -/
def mhdmStepObj (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) : ℝ≥0∞ :=
  Φ (k + Kₙ) (u + Uₙ) f + ENNReal.ofReal lamₙ * J₁ u + ENNReal.ofReal muₙ * J₂ k
theorem mhdmStepObj_def (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) :
    mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k =
      Φ (k + Kₙ) (u + Uₙ) f + ENNReal.ofReal lamₙ * J₁ u + ENNReal.ofReal muₙ * J₂ k := by rfl
@[simp, grind =] theorem mhdmStepObj_apply (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) :
    mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k =
      Φ (k + Kₙ) (u + Uₙ) f + ENNReal.ofReal lamₙ * J₁ u + ENNReal.ofReal muₙ * J₂ k := by rfl
theorem mhdmStepObj_zero (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u k : ImageL2) :
    mhdmStepObj Φ J₁ J₂ lam₀ mu₀ f 0 0 u k = mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u k := by simp

/-- Substituted MHDM objective $\Phi(K, U, f) + \lambda_{n+1} J_1(U - U_n) +
\mu_{n+1} J_2(K - K_n)$. -/
def mhdmSubstObj (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ U K : ImageL2) : ℝ≥0∞ :=
  Φ K U f + ENNReal.ofReal lamₙ * J₁ (U - Uₙ) + ENNReal.ofReal muₙ * J₂ (K - Kₙ)
theorem mhdmSubstObj_def (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ U K : ImageL2) :
    mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U K =
      Φ K U f + ENNReal.ofReal lamₙ * J₁ (U - Uₙ) + ENNReal.ofReal muₙ * J₂ (K - Kₙ) := by rfl
@[simp, grind =] theorem mhdmSubstObj_apply (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ U K : ImageL2) :
    mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U K =
      Φ K U f + ENNReal.ofReal lamₙ * J₁ (U - Uₙ) + ENNReal.ofReal muₙ * J₂ (K - Kₙ) := by rfl
theorem mhdmSubstObj_add_right (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) :
    mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ (u + Uₙ) (k + Kₙ) =
      mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k := by simp

/-- Global minimizer predicate for the initial MHDM variational problem. -/
def IsMHDMInitialMin (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u₀ k₀ : ImageL2) : Prop :=
  ∀ u' k' : ImageL2,
    mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u₀ k₀ ≤ mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u' k'
theorem isMHDMInitialMin_iff (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u₀ k₀ : ImageL2) :
    IsMHDMInitialMin Φ J₁ J₂ lam₀ mu₀ f u₀ k₀ ↔ ∀ u' k' : ImageL2,
      mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u₀ k₀ ≤ mhdmInitialObj Φ J₁ J₂ lam₀ mu₀ f u' k' := by rfl

/-- Global minimizer predicate for the incremental MHDM step problem. -/
def IsMHDMStepMin (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) : Prop :=
  ∀ u' k' : ImageL2,
    mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k ≤ mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u' k'
theorem isMHDMStepMin_iff (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) :
    IsMHDMStepMin Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k ↔ ∀ u' k' : ImageL2,
      mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k ≤ mhdmStepObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u' k' := by
  rfl
@[simp] theorem isMHDMStepMin_zero_iff (lam₀ mu₀ : ℝ) (f : Plane → ℝ) (u₀ k₀ : ImageL2) :
    IsMHDMStepMin Φ J₁ J₂ lam₀ mu₀ f 0 0 u₀ k₀ ↔ IsMHDMInitialMin Φ J₁ J₂ lam₀ mu₀ f u₀ k₀ := by
  simp [isMHDMStepMin_iff, isMHDMInitialMin_iff]

/-- Global minimizer predicate for the cumulative-variable substituted MHDM problem. -/
def IsMHDMSubstMin (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ U K : ImageL2) : Prop :=
  ∀ U' K' : ImageL2,
    mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U K ≤ mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U' K'
theorem isMHDMSubstMin_iff (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ U K : ImageL2) :
    IsMHDMSubstMin Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U K ↔ ∀ U' K' : ImageL2,
      mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U K ≤
        mhdmSubstObj Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ U' K' := by rfl

/-- Equivalence between incremental and substituted cumulative MHDM minimizers. -/
theorem isMHDMStepMin_iff_isMHDMSubstMin (lamₙ muₙ : ℝ) (f : Plane → ℝ) (Uₙ Kₙ u k : ImageL2) :
    IsMHDMStepMin Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ u k ↔
      IsMHDMSubstMin Φ J₁ J₂ lamₙ muₙ f Uₙ Kₙ (u + Uₙ) (k + Kₙ) := by
  rw [isMHDMStepMin_iff, isMHDMSubstMin_iff]
  exact ⟨fun h U' K' ↦ by simpa [sub_add_cancel] using h (U' - Uₙ) (K' - Kₙ),
    fun h u' k' ↦ by simpa [add_sub_cancel_right] using h (u' + Uₙ) (k' + Kₙ)⟩

/-- Predicate characterizing an MHDM iterate sequence $(u_n, k_n, U_n, K_n)$. -/
def IsMHDMSequence (lam mu : ℕ → ℝ) (f : Plane → ℝ) (u k U K : ℕ → ImageL2) : Prop :=
  (∀ n : ℕ, U n = ∑ i ∈ Finset.range (n + 1), u i) ∧
  (∀ n : ℕ, K n = ∑ i ∈ Finset.range (n + 1), k i) ∧
  IsMHDMInitialMin Φ J₁ J₂ (lam 0) (mu 0) f (u 0) (k 0) ∧
  (∀ n : ℕ, IsMHDMStepMin Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f (U n) (K n) (u (n + 1)) (k (n + 1)))
theorem isMHDMSequence_iff (lam mu : ℕ → ℝ) (f : Plane → ℝ) (u k U K : ℕ → ImageL2) :
    IsMHDMSequence Φ J₁ J₂ lam mu f u k U K ↔
      (∀ n : ℕ, U n = ∑ i ∈ Finset.range (n + 1), u i) ∧
      (∀ n : ℕ, K n = ∑ i ∈ Finset.range (n + 1), k i) ∧
      IsMHDMInitialMin Φ J₁ J₂ (lam 0) (mu 0) f (u 0) (k 0) ∧
      (∀ n : ℕ, IsMHDMStepMin Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f
        (U n) (K n) (u (n + 1)) (k (n + 1))) := by rfl

end MHDMProblems

namespace IsMHDMSequence

variable {Φ : ImageL2 → ImageL2 → (Plane → ℝ) → ℝ≥0∞}
  {J₁ J₂ : ImageL2 → ℝ≥0∞} {lam mu : ℕ → ℝ} {f : Plane → ℝ} {u k U K : ℕ → ImageL2}

theorem U_eq_sum (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    U n = ∑ i ∈ Finset.range (n + 1), u i := h.1 n
theorem K_eq_sum (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    K n = ∑ i ∈ Finset.range (n + 1), k i := h.2.1 n
theorem initialMin (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) :
    IsMHDMInitialMin Φ J₁ J₂ (lam 0) (mu 0) f (u 0) (k 0) := h.2.2.1
theorem stepMin (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    IsMHDMStepMin Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f (U n) (K n) (u (n + 1)) (k (n + 1)) :=
  h.2.2.2 n
theorem U_zero (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) : U 0 = u 0 := by simp [h.U_eq_sum 0]
theorem K_zero (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) : K 0 = k 0 := by simp [h.K_eq_sum 0]
theorem U_succ (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    U (n + 1) = u (n + 1) + U n := by
  rw [h.U_eq_sum (n + 1), Finset.sum_range_succ, ← h.U_eq_sum n, add_comm]
theorem K_succ (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    K (n + 1) = k (n + 1) + K n := by
  rw [h.K_eq_sum (n + 1), Finset.sum_range_succ, ← h.K_eq_sum n, add_comm]
theorem substMin_succ (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    IsMHDMSubstMin Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f (U n) (K n) (U (n + 1)) (K (n + 1)) := by
  rw [h.U_succ n, h.K_succ n, ← isMHDMStepMin_iff_isMHDMSubstMin]; exact h.stepMin n
theorem convL2_eq (h : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K) (n : ℕ) :
    convL2 (K n) (U n) =
      convL2 (∑ i ∈ Finset.range (n + 1), k i) (∑ i ∈ Finset.range (n + 1), u i) := by
  rw [h.K_eq_sum n, h.U_eq_sum n]

/-- Constructor for `IsMHDMSequence` from recursive cumulative relations. -/
theorem of_rec (hU₀ : U 0 = u 0) (hK₀ : K 0 = k 0)
    (hU_succ : ∀ n, U (n + 1) = u (n + 1) + U n) (hK_succ : ∀ n, K (n + 1) = k (n + 1) + K n)
    (hInit : IsMHDMInitialMin Φ J₁ J₂ (lam 0) (mu 0) f (u 0) (k 0))
    (hStep : ∀ n, IsMHDMStepMin Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f
      (U n) (K n) (u (n + 1)) (k (n + 1))) :
    IsMHDMSequence Φ J₁ J₂ lam mu f u k U K := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, hInit, hStep⟩
  · induction n with
    | zero => simpa using hU₀
    | succ n ih => rw [Finset.sum_range_succ (n := n + 1), ← ih, add_comm (U n), ← hU_succ n]
  · induction n with
    | zero => simpa using hK₀
    | succ n ih => rw [Finset.sum_range_succ (n := n + 1), ← ih, add_comm (K n), ← hK_succ n]

end IsMHDMSequence

/-! ### Residual monotonicity and convergence rates -/

/-- Indexing equivalence between $\forall n \ge 1,\; 2 C \lambda_n \le \lambda_{n-1}$ and
$\forall n \in \mathbb{N},\; 2 C \lambda_{n+1} \le \lambda_n$. -/
theorem param_decay_iff_one_le (C : ℝ) (lam : ℕ → ℝ) :
    (∀ n : ℕ, 1 ≤ n → 2 * C * lam n ≤ lam (n - 1)) ↔
      (∀ n : ℕ, 2 * C * lam (n + 1) ≤ lam n) :=
  ⟨fun h n ↦ by simpa using h (n + 1) (Nat.le_add_left 1 n),
   fun h n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using h m⟩

/-- Any nonnegative sequence with $2 C \lambda_{n+1} \le \lambda_n$ ($C \ge 1$) is antitone. -/
theorem antitone_of_param_decay {C : ℝ} {lam : ℕ → ℝ}
    (hC : 1 ≤ C) (hlam_nonneg : ∀ n, 0 ≤ lam n) (hlam_step : ∀ n, 2 * C * lam (n + 1) ≤ lam n) :
    Antitone lam :=
  antitone_nat_of_succ_le fun n ↦
    (by nlinarith [hlam_nonneg (n + 1)] : lam (n + 1) ≤ 2 * C * lam (n + 1)).trans (hlam_step n)

section ResidualEstimates

variable {Φ : ImageL2 → ImageL2 → (Plane → ℝ) → ℝ≥0∞} {J₁ J₂ : ImageL2 → ℝ≥0∞}
  {lam mu : ℕ → ℝ} {C₁ C₂ τ δ : ℝ} {f f_obs n_noise : Plane → ℝ}
  {u k U K : ℕ → ImageL2} {U_dag K_dag : ImageL2} {S₁ S₂ : Set ImageL2}

private theorem diff_penalty_step_bound {J : ImageL2 → ℝ≥0∞} {C_i C w : ℝ} {d p inc : ImageL2}
    (hCi : 1 ≤ C_i) (hCle : C_i ≤ C)
    (hsub : ∀ v₁ v₂, J (v₁ - v₂) ≤ ENNReal.ofReal C_i * (J v₁ + J v₂))
    (hd_lt : ENNReal.ofReal w * J (d - p) < ⊤) (ha_lt : ENNReal.ofReal w * J inc < ⊤) :
    ENNReal.ofReal w * J (d - (inc + p)) < ⊤ ∧
      (ENNReal.ofReal w * J (d - (inc + p))).toReal ≤
        C * ((ENNReal.ofReal w * J (d - p)).toReal + (ENNReal.ofReal w * J inc).toReal) := by
  have hle : ENNReal.ofReal w * J (d - (inc + p)) ≤
      ENNReal.ofReal C_i * (ENNReal.ofReal w * J (d - p) + ENNReal.ofReal w * J inc) := by
    rw [show d - (inc + p) = (d - p) - inc by abel]
    exact (mul_le_mul_of_nonneg_left (hsub _ _) zero_le).trans_eq
      (by rw [← mul_assoc, mul_comm (ENNReal.ofReal w), mul_assoc, mul_add])
  have hrhs := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C_i))
    (ENNReal.add_lt_top.mpr ⟨hd_lt, ha_lt⟩)
  refine ⟨lt_of_le_of_lt hle hrhs, ?_⟩
  have h := ENNReal.toReal_mono hrhs.ne hle
  rw [ENNReal.toReal_mul (a := ENNReal.ofReal C_i),
    ENNReal.toReal_ofReal (r := C_i) (zero_le_one.trans hCi),
    ENNReal.toReal_add hd_lt.ne ha_lt.ne] at h
  exact h.trans (mul_le_mul_of_nonneg_right hCle (by positivity))

private theorem decay_mul_toReal_le {C : ℝ} {w_next w_curr : ℝ} {val : ℝ≥0∞}
    (hC : 0 ≤ C) (hstep : 2 * C * w_next ≤ w_curr) (hfin : ENNReal.ofReal w_curr * val < ⊤) :
    2 * C * (ENNReal.ofReal w_next * val).toReal ≤ (ENNReal.ofReal w_curr * val).toReal := by
  have hE :
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal w_next * val) ≤ ENNReal.ofReal w_curr * val := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hstep) zero_le
  have hR := ENNReal.toReal_mono hfin.ne hE
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hR

private theorem mhdm_step_telescope_aux {lam_c mu_c : ℝ} {U_prev K_prev u_c k_c : ImageL2}
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2))
    (hd₁_lt : ENNReal.ofReal lam_c * J₁ (U_dag - U_prev) < ⊤)
    (hd₂_lt : ENNReal.ofReal mu_c * J₂ (K_dag - K_prev) < ⊤)
    (hMin : IsMHDMStepMin Φ J₁ J₂ lam_c mu_c f_obs U_prev K_prev u_c k_c) :
    Φ (k_c + K_prev) (u_c + U_prev) f_obs < ⊤ ∧
    ENNReal.ofReal lam_c * J₁ (U_dag - (u_c + U_prev)) < ⊤ ∧
    ENNReal.ofReal mu_c * J₂ (K_dag - (k_c + K_prev)) < ⊤ ∧
    (ENNReal.ofReal (δ ^ 2) ≤ Φ (k_c + K_prev) (u_c + U_prev) f_obs →
      (Φ (k_c + K_prev) (u_c + U_prev) f_obs).toReal +
        (ENNReal.ofReal lam_c * J₁ (U_dag - (u_c + U_prev))).toReal +
        (ENNReal.ofReal mu_c * J₂ (K_dag - (k_c + K_prev))).toReal ≤
      δ ^ 2 + 2 * max C₁ C₂ * ((ENNReal.ofReal lam_c * J₁ (U_dag - U_prev)).toReal +
        (ENNReal.ofReal mu_c * J₂ (K_dag - K_prev)).toReal)) := by
  let C := max C₁ C₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left C₁ C₂)
  have hCmp := (isMHDMStepMin_iff Φ J₁ J₂ lam_c mu_c f_obs U_prev K_prev u_c k_c).mp
    hMin (U_dag - U_prev) (K_dag - K_prev)
  simp only [mhdmStepObj_apply, sub_add_cancel] at hCmp
  have hBound : Φ (k_c + K_prev) (u_c + U_prev) f_obs + ENNReal.ofReal lam_c * J₁ u_c +
      ENNReal.ofReal mu_c * J₂ k_c ≤ ENNReal.ofReal (δ ^ 2) +
        ENNReal.ofReal lam_c * J₁ (U_dag - U_prev) +
        ENNReal.ofReal mu_c * J₂ (K_dag - K_prev) := hCmp.trans (by gcongr)
  have hRHS_lt : ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal lam_c * J₁ (U_dag - U_prev) +
      ENNReal.ofReal mu_c * J₂ (K_dag - K_prev) < ⊤ := by simp [ENNReal.add_lt_top, hd₁_lt, hd₂_lt]
  obtain ⟨⟨hΦ_lt, ha_lt⟩, hb_lt⟩ := by
    simpa only [ENNReal.add_lt_top] using lt_of_le_of_lt hBound hRHS_lt
  obtain ⟨hA_lt, hA_r⟩ := diff_penalty_step_bound hC₁ (le_max_left C₁ C₂) hJ₁_sub hd₁_lt ha_lt
  obtain ⟨hB_lt, hB_r⟩ := diff_penalty_step_bound hC₂ (le_max_right C₁ C₂) hJ₂_sub hd₂_lt hb_lt
  refine ⟨hΦ_lt, hA_lt, hB_lt, fun hΦ_ge ↦ ?_⟩
  have hBound_r := ENNReal.toReal_mono hRHS_lt.ne hBound
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hΦ_lt, ha_lt⟩).ne hb_lt.ne,
    ENNReal.toReal_add hΦ_lt.ne ha_lt.ne,
    ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hd₁_lt⟩).ne hd₂_lt.ne,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hd₁_lt.ne, ENNReal.toReal_ofReal (sq_nonneg δ)]
    at hBound_r
  have hΦ_ge_r : δ ^ 2 ≤ (Φ (k_c + K_prev) (u_c + U_prev) f_obs).toReal := by
    simpa [ENNReal.toReal_ofReal (sq_nonneg δ)] using ENNReal.toReal_mono hΦ_lt.ne hΦ_ge
  have hab_le : (ENNReal.ofReal lam_c * J₁ u_c).toReal + (ENNReal.ofReal mu_c * J₂ k_c).toReal ≤
      (ENNReal.ofReal lam_c * J₁ (U_dag - U_prev)).toReal +
        (ENNReal.ofReal mu_c * J₂ (K_dag - K_prev)).toReal := by linarith
  have hC_mul := mul_le_mul_of_nonneg_left hab_le (by linarith : 0 ≤ C - 1)
  linarith

/-- Monotonicity of the noisy residual sequence $n \mapsto \Phi(K_n, U_n, f^\delta)$. -/
theorem mhdm_residual_antitone_noisy (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h)
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂) :
    Antitone (fun n ↦ Φ (K n) (U n) f_obs) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let c : ℝ≥0∞ := ENNReal.ofReal (lam (n + 1)) * J₁ 0 + ENNReal.ofReal (mu (n + 1)) * J₂ 0
  have hc : c ≠ ⊤ := (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (hJ₁_min U_dag) hU_dom),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (hJ₂_min K_dag) hK_dom)⟩).ne
  rw [← ENNReal.add_le_add_iff_right hc]
  calc
    Φ (K (n + 1)) (U (n + 1)) f_obs + c
      ≤ Φ (K (n + 1)) (U (n + 1)) f_obs +
          (ENNReal.ofReal (lam (n + 1)) * J₁ (u (n + 1)) +
           ENNReal.ofReal (mu (n + 1)) * J₂ (k (n + 1))) := by
        dsimp [c]; gcongr; exacts [hJ₁_min _, hJ₂_min _]
    _ = mhdmStepObj Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f_obs
          (U n) (K n) (u (n + 1)) (k (n + 1)) := by
        rw [hSeq.K_succ n, hSeq.U_succ n, mhdmStepObj_apply, add_assoc]
    _ ≤ mhdmStepObj Φ J₁ J₂ (lam (n + 1)) (mu (n + 1)) f_obs (U n) (K n) 0 0 :=
        (isMHDMStepMin_iff _ _ _ _ _ _ _ _ _ _).mp (hSeq.stepMin n) 0 0
    _ = Φ (K n) (U n) f_obs + c := by simp [mhdmStepObj_apply, c, add_assoc]

private theorem mhdm_finiteness_noisy_aux (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hmu_nonneg : ∀ n, 0 ≤ mu n)
    (hlam_step : ∀ n, 2 * max C₁ C₂ * lam (n + 1) ≤ lam n)
    (hmu_step : ∀ n, 2 * max C₁ C₂ * mu (n + 1) ≤ mu n)
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2)) (n : ℕ) :
    Φ (K n) (U n) f_obs < ⊤ ∧ ENNReal.ofReal (lam n) * J₁ (U_dag - U n) < ⊤ ∧
      ENNReal.ofReal (mu n) * J₂ (K_dag - K n) < ⊤ := by
  have hC : 1 ≤ max C₁ C₂ := hC₁.trans (le_max_left C₁ C₂)
  have hlam_anti := antitone_of_param_decay hC hlam_nonneg hlam_step
  have hmu_anti := antitone_of_param_decay hC hmu_nonneg hmu_step
  induction n with
  | zero =>
    obtain ⟨hΦ0, hA0, hB0, -⟩ := mhdm_step_telescope_aux hC₁ hC₂ hJ₁_sub hJ₂_sub hΦ_dag
      (by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_dom)
      (by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_dom)
      ((isMHDMStepMin_zero_iff Φ J₁ J₂ (lam 0) (mu 0) f_obs (u 0) (k 0)).mpr hSeq.initialMin)
    simp only [add_zero] at hΦ0 hA0 hB0; rw [hSeq.K_zero, hSeq.U_zero]; exact ⟨hΦ0, hA0, hB0⟩
  | succ j ih =>
    obtain ⟨-, hAj, hBj⟩ := ih
    obtain ⟨hΦj1, hAj1, hBj1, -⟩ := mhdm_step_telescope_aux hC₁ hC₂ hJ₁_sub hJ₂_sub hΦ_dag
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hlam_anti (Nat.le_succ j))) zero_le) hAj)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hmu_anti (Nat.le_succ j))) zero_le) hBj) (hSeq.stepMin j)
    rw [← hSeq.K_succ j, ← hSeq.U_succ j] at hΦj1
    rw [← hSeq.U_succ j] at hAj1; rw [← hSeq.K_succ j] at hBj1
    exact ⟨hΦj1, hAj1, hBj1⟩

/-- Every noisy MHDM residual $\Phi(K_n, U_n, f^\delta)$ is strictly finite ($< \infty$). -/
theorem mhdm_residual_lt_top_noisy (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hmu_nonneg : ∀ n, 0 ≤ mu n)
    (hlam_step : ∀ n, 2 * max C₁ C₂ * lam (n + 1) ≤ lam n)
    (hmu_step : ∀ n, 2 * max C₁ C₂ * mu (n + 1) ≤ mu n)
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2)) (n : ℕ) :
    Φ (K n) (U n) f_obs < ⊤ :=
  (mhdm_finiteness_noisy_aux hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag n).1

/-- Real-valued noisy MHDM residual rate estimate. -/
theorem mhdm_residual_toReal_le_noisy (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2)) (n : ℕ) :
    (Φ (K n) (U n) f_obs).toReal ≤
      2 * max C₁ C₂ * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal) / (n + 1 : ℝ) +
        δ ^ 2 := by
  let C := max C₁ C₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left C₁ C₂)
  have hAnti := mhdm_residual_antitone_noisy hSeq hJ₁_min hJ₂_min hU_dom hK_dom
  have hFin := mhdm_finiteness_noisy_aux hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag
  have hdiv_nn :
      0 ≤ 2 * C * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal) / (n + 1 : ℝ) := by
    have := hlam_nonneg 0; have := hmu_nonneg 0; positivity
  by_cases hlt : Φ (K n) (U n) f_obs < ENNReal.ofReal (δ ^ 2)
  · have hle_δ : (Φ (K n) (U n) f_obs).toReal ≤ δ ^ 2 := by
      simpa [ENNReal.toReal_ofReal (sq_nonneg δ)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    linarith
  · have hge_n : ENNReal.ofReal (δ ^ 2) ≤ Φ (K n) (U n) f_obs := not_lt.mp hlt
    have hTel : ∀ m ≤ n,
        (∑ j ∈ Finset.range (m + 1), (Φ (K j) (U j) f_obs).toReal) +
          (ENNReal.ofReal (lam m) * J₁ (U_dag - U m)).toReal +
          (ENNReal.ofReal (mu m) * J₂ (K_dag - K m)).toReal ≤
        (m + 1 : ℝ) * δ ^ 2 +
          2 * C * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal) := by
      intro m hm
      induction m with
      | zero =>
        obtain ⟨-, -, -, hStep0⟩ := mhdm_step_telescope_aux hC₁ hC₂ hJ₁_sub hJ₂_sub hΦ_dag
          (by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_dom)
          (by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_dom)
          ((isMHDMStepMin_zero_iff Φ J₁ J₂ (lam 0) (mu 0) f_obs (u 0) (k 0)).mpr hSeq.initialMin)
        have h0 := hStep0 (by simpa [hSeq.K_zero, hSeq.U_zero] using hge_n.trans (hAnti n.zero_le))
        simp only [add_zero, sub_zero, ← hSeq.K_zero, ← hSeq.U_zero] at h0
        simpa [C, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam_nonneg 0),
          ENNReal.toReal_ofReal (hmu_nonneg 0)] using h0
      | succ j ih =>
        have hlam_anti := antitone_of_param_decay hC hlam_nonneg hlam_step
        have hmu_anti := antitone_of_param_decay hC hmu_nonneg hmu_step
        obtain ⟨-, -, -, hStepJ⟩ := mhdm_step_telescope_aux hC₁ hC₂ hJ₁_sub hJ₂_sub hΦ_dag
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (hlam_anti (Nat.le_succ j))) zero_le) (hFin j).2.1)
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (hmu_anti (Nat.le_succ j))) zero_le) (hFin j).2.2)
          (hSeq.stepMin j)
        have hj1 := hStepJ (by
          rw [← hSeq.K_succ j, ← hSeq.U_succ j]; exact hge_n.trans (hAnti hm))
        rw [← hSeq.K_succ j, ← hSeq.U_succ j] at hj1
        have hD1 := decay_mul_toReal_le (zero_le_one.trans hC) (hlam_step j) (hFin j).2.1
        have hD2 := decay_mul_toReal_le (zero_le_one.trans hC) (hmu_step j) (hFin j).2.2
        have ih_j := ih (Nat.le_of_succ_le hm)
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith
    have hTel_n := hTel n le_rfl
    have hSum_ge : (n + 1 : ℝ) * (Φ (K n) (U n) f_obs).toReal ≤
        ∑ j ∈ Finset.range (n + 1), (Φ (K j) (U j) f_obs).toReal := by
      have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (n + 1)) ↦
        ENNReal.toReal_mono (hFin j).1.ne (hAnti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hAn_nn : 0 ≤ (ENNReal.ofReal (lam n) * J₁ (U_dag - U n)).toReal := ENNReal.toReal_nonneg
    have hBn_nn : 0 ≤ (ENNReal.ofReal (mu n) * J₂ (K_dag - K n)).toReal := ENNReal.toReal_nonneg
    rw [← sub_le_iff_le_add, le_div_iff₀' (by positivity : (0 : ℝ) < (n + 1 : ℝ))]; linarith

/-- Extended-nonnegative-real noisy MHDM residual rate estimate:
$\Phi(K_n, U_n, f^\delta) \le
\frac{2 C (\lambda_0 J_1(U^\dagger) + \mu_0 J_2(K^\dagger))}{n + 1} + \delta^2$. -/
theorem mhdm_residual_le_noisy (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2)) (n : ℕ) :
    Φ (K n) (U n) f_obs ≤ (2 * ENNReal.ofReal (max C₁ C₂) *
      (ENNReal.ofReal (lam 0) * J₁ U_dag + ENNReal.ofReal (mu 0) * J₂ K_dag)) /
      (n + 1 : ℝ≥0∞) + ENNReal.ofReal (δ ^ 2) := by
  have hlt := mhdm_residual_lt_top_noisy hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag n
  have hreal := mhdm_residual_toReal_le_noisy hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub
    hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag n
  have hC_nn : 0 ≤ max C₁ C₂ := zero_le_one.trans (hC₁.trans (le_max_left C₁ C₂))
  have hnum_nn : 0 ≤ 2 * max C₁ C₂ *
      (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal) := by
    have := hlam_nonneg 0; have := hmu_nonneg 0; positivity
  rw [← ENNReal.ofReal_toReal hlt.ne]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (sq_nonneg δ), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (mul_nonneg (hlam_nonneg 0) ENNReal.toReal_nonneg)
      (mul_nonneg (hmu_nonneg 0) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (hlam_nonneg 0), ENNReal.ofReal_mul (hmu_nonneg 0),
    ENNReal.ofReal_toReal hU_dom.ne, ENNReal.ofReal_toReal hK_dom.ne]

/-- Specialization of the noisy residual rate estimate to `dataFidelity S₁ S₂`. -/
theorem mhdm_dataFidelity_le_noisy
    (hSeq : IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hU_mem : U_dag ∈ S₁) (hK_mem : K_dag ∈ S₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (hδ : 0 ≤ δ)
    (hf_obs : f_obs =ᵐ[MeasureTheory.volume] fun x ↦ convL2 K_dag U_dag x + n_noise x)
    (hn : MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) (n : ℕ) :
    dataFidelity S₁ S₂ (K n) (U n) f_obs ≤ (2 * ENNReal.ofReal (max C₁ C₂) *
      (ENNReal.ofReal (lam 0) * J₁ U_dag + ENNReal.ofReal (mu 0) * J₂ K_dag)) /
      (n + 1 : ℝ≥0∞) + ENNReal.ofReal (δ ^ 2) :=
  mhdm_residual_le_noisy hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step
    (dataFidelity_le_of_ae_eq_add_noise hU_mem hK_mem hδ hf_obs hn) n

/-- Every cumulative iterate $(U_n, K_n)$ of the constrained MHDM lies in $S_1 \times S_2$. -/
theorem mhdm_dataFidelity_mem_constraints_noisy
    (hSeq : IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu f_obs u k U K)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hU_mem : U_dag ∈ S₁) (hK_mem : K_dag ∈ S₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (hδ : 0 ≤ δ)
    (hf_obs : f_obs =ᵐ[MeasureTheory.volume] fun x ↦ convL2 K_dag U_dag x + n_noise x)
    (hn : MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) (n : ℕ) :
    U n ∈ S₁ ∧ K n ∈ S₂ :=
  (dataFidelity_lt_top_iff.mp <| mhdm_residual_lt_top_noisy hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub
    hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step
    (dataFidelity_le_of_ae_eq_add_noise hU_mem hK_mem hδ hf_obs hn) n).2

/-- Monotonicity of the noise-free MHDM residual sequence $n \mapsto \Phi(K_n, U_n, f)$. -/
theorem mhdm_residual_antitone_noiseFree (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h)
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂) :
    Antitone (fun n ↦ Φ (K n) (U n) f) :=
  mhdm_residual_antitone_noisy hSeq hJ₁_min hJ₂_min hU_dom hK_dom

/-- Noise-free MHDM residual rate estimate:
$\Phi(K_n, U_n, f) \le \frac{2 C (\lambda_0 J_1(U^\dagger) + \mu_0 J_2(K^\dagger))}{n + 1}$. -/
theorem mhdm_residual_le_noiseFree (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (hΦ_zero : Φ K_dag U_dag f = 0) (n : ℕ) :
    Φ (K n) (U n) f ≤ (2 * ENNReal.ofReal (max C₁ C₂) *
      (ENNReal.ofReal (lam 0) * J₁ U_dag + ENNReal.ofReal (mu 0) * J₂ K_dag)) / (n + 1 : ℝ≥0∞) := by
  simpa using mhdm_residual_le_noisy (δ := 0) hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub
    hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step (by simp [hΦ_zero]) n

/-- Real-valued noise-free MHDM residual rate estimate. -/
theorem mhdm_residual_toReal_le_noiseFree (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (hΦ_zero : Φ K_dag U_dag f = 0) (n : ℕ) :
    (Φ (K n) (U n) f).toReal ≤
      2 * max C₁ C₂ * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal) / (n + 1 : ℝ) := by
  simpa using mhdm_residual_toReal_le_noisy (δ := 0) hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub
    hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step (by simp [hΦ_zero]) n

/-- Convergence $\Phi(K_n, U_n, f) \to 0$ as $n \to \infty$ in the noise-free setting. -/
theorem mhdm_residual_tendsto_zero_noiseFree (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (hΦ_zero : Φ K_dag U_dag f = 0) :
    Tendsto (fun n ↦ Φ (K n) (U n) f) atTop (𝓝 0) := by
  let M : ℝ := 2 * max C₁ C₂ * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal)
  have hreal_lim : Tendsto (fun n : ℕ ↦ M / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have henn_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hreal_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn_lim
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hlt := mhdm_residual_lt_top_noisy (δ := 0) hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step (by simp [hΦ_zero]) n
  rw [← ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.ofReal_le_ofReal (mhdm_residual_toReal_le_noiseFree hSeq hJ₁_min hJ₂_min
    hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_zero n)

/-- Specialization of the noise-free residual bound to `dataFidelity S₁ S₂`. -/
theorem mhdm_dataFidelity_le_noiseFree
    (hSeq : IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu (convL2 K_dag U_dag) u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hU_mem : U_dag ∈ S₁) (hK_mem : K_dag ∈ S₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m) (n : ℕ) :
    dataFidelity S₁ S₂ (K n) (U n) (convL2 K_dag U_dag) ≤ (2 * ENNReal.ofReal (max C₁ C₂) *
      (ENNReal.ofReal (lam 0) * J₁ U_dag + ENNReal.ofReal (mu 0) * J₂ K_dag)) / (n + 1 : ℝ≥0∞) :=
  mhdm_residual_le_noiseFree hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step (dataFidelity_self_of_mem hU_mem hK_mem) n

end ResidualEstimates

/-! ### Morozov discrepancy principle and convergence as $\delta \to 0^+$ -/

/-- Morozov discrepancy stopping index $n^*(\delta) = \inf\{n \in \mathbb{N} \mid
\Phi_n \le \tau \delta^2\}$. -/
def discrepancyIndex (Φ_seq : ℕ → ℝ≥0∞) (τ δ : ℝ) : ℕ :=
  sInf {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)}
theorem discrepancyIndex_def (Φ_seq : ℕ → ℝ≥0∞) (τ δ : ℝ) :
    discrepancyIndex Φ_seq τ δ = sInf {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)} := by rfl

/-- Whenever $\{n \mid \Phi_n \le \tau \delta^2\}$ is nonempty, $\Phi_{n^*} \le \tau \delta^2$. -/
theorem discrepancyIndex_spec_le {Φ_seq : ℕ → ℝ≥0∞} {τ δ : ℝ}
    (hne : {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)}.Nonempty) :
    Φ_seq (discrepancyIndex Φ_seq τ δ) ≤ ENNReal.ofReal (τ * δ ^ 2) := by
  rw [discrepancyIndex_def]; exact Nat.sInf_mem hne

/-- Every iterate strictly before `discrepancyIndex` exceeds $\tau \delta^2$. -/
theorem lt_of_lt_discrepancyIndex {Φ_seq : ℕ → ℝ≥0∞} {τ δ : ℝ} {m : ℕ}
    (hm : m < discrepancyIndex Φ_seq τ δ) : ENNReal.ofReal (τ * δ ^ 2) < Φ_seq m := by
  rw [discrepancyIndex_def] at hm
  by_contra hle; exact not_le_of_gt hm (Nat.sInf_le (not_lt.mp hle))

/-- If $\Phi$ is antitone and reaches $\le \tau \delta^2$, the exceeding set is finite. -/
theorem exceedingDiscrepancy_finite {Φ_seq : ℕ → ℝ≥0∞} {τ δ : ℝ}
    (hAnti : Antitone Φ_seq) (hne : {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)}.Nonempty) :
    {n : ℕ | ENNReal.ofReal (τ * δ ^ 2) < Φ_seq n}.Finite := by
  obtain ⟨N, hN⟩ := hne
  exact (Set.finite_lt_nat N).subset fun m hm ↦ by
    by_contra hge; exact not_le_of_gt hm ((hAnti (not_lt.mp hge)).trans hN)

/-- When $\Phi_0 > \tau \delta^2$, `discrepancyIndex` equals $\max\{n \mid \Phi_n > \tau\delta^2\} +
1$. -/
theorem discrepancyIndex_eq_max_add_one {Φ_seq : ℕ → ℝ≥0∞} {τ δ : ℝ}
    (hAnti : Antitone Φ_seq) (hne : {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)}.Nonempty)
    (h0 : ENNReal.ofReal (τ * δ ^ 2) < Φ_seq 0) :
    discrepancyIndex Φ_seq τ δ = (exceedingDiscrepancy_finite hAnti hne).toFinset.max'
      ⟨0, (exceedingDiscrepancy_finite hAnti hne).mem_toFinset.mpr h0⟩ + 1 := by
  let hFin := exceedingDiscrepancy_finite hAnti hne
  let hNeFin : hFin.toFinset.Nonempty := ⟨0, hFin.mem_toFinset.mpr h0⟩
  let M := hFin.toFinset.max' hNeFin
  have hM_mem : ENNReal.ofReal (τ * δ ^ 2) < Φ_seq M :=
    hFin.mem_toFinset.mp (Finset.max'_mem hFin.toFinset hNeFin)
  have hM1_le : Φ_seq (M + 1) ≤ ENNReal.ofReal (τ * δ ^ 2) :=
    not_lt.mp <| hFin.mem_toFinset.not.mp fun hmem ↦
      Nat.not_succ_le_self M (Finset.le_max' hFin.toFinset (M + 1) hmem)
  rw [discrepancyIndex_def]
  refine le_antisymm (Nat.sInf_le hM1_le) (le_csInf hne fun k hk ↦ ?_)
  by_contra hlt
  exact not_lt_of_ge hk (hM_mem.trans_le (hAnti (Nat.lt_succ_iff.mp (not_le.mp hlt))))

/-- Equivalent `sSup` formulation when $\Phi_0 > \tau \delta^2$. -/
theorem discrepancyIndex_eq_sSup_add_one {Φ_seq : ℕ → ℝ≥0∞} {τ δ : ℝ}
    (hAnti : Antitone Φ_seq) (hne : {n : ℕ | Φ_seq n ≤ ENNReal.ofReal (τ * δ ^ 2)}.Nonempty)
    (h0 : ENNReal.ofReal (τ * δ ^ 2) < Φ_seq 0) :
    discrepancyIndex Φ_seq τ δ = sSup {n : ℕ | ENNReal.ofReal (τ * δ ^ 2) < Φ_seq n} + 1 := by
  rw [discrepancyIndex_eq_max_add_one hAnti hne h0]; congr 1
  let hFin := exceedingDiscrepancy_finite hAnti hne
  exact le_antisymm
    (Finset.max'_le hFin.toFinset _ _ fun k hk ↦ le_csSup hFin.bddAbove (hFin.mem_toFinset.mp hk))
    (csSup_le ⟨0, h0⟩ fun k hk ↦ Finset.le_max' hFin.toFinset k (hFin.mem_toFinset.mpr hk))

section DiscrepancyConvergence

variable {Φ : ImageL2 → ImageL2 → (Plane → ℝ) → ℝ≥0∞} {J₁ J₂ : ImageL2 → ℝ≥0∞}
  {lam mu : ℕ → ℝ} {C₁ C₂ τ δ : ℝ} {U_dag K_dag : ImageL2} {S₁ S₂ : Set ImageL2}

/-- Existence of a stopping iterate satisfying $\Phi(K_n, U_n, f^\delta) \le \tau \delta^2$ when
$\tau > 1$ and $\delta > 0$. -/
theorem discrepancySublevel_nonempty_of_noisy {f_obs : Plane → ℝ} {u k U K : ℕ → ImageL2}
    (hSeq : IsMHDMSequence Φ J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hΦ_dag : Φ K_dag U_dag f_obs ≤ ENNReal.ofReal (δ ^ 2)) (hτ : 1 < τ) (hδ : 0 < δ) :
    {n : ℕ | Φ (K n) (U n) f_obs ≤ ENNReal.ofReal (τ * δ ^ 2)}.Nonempty := by
  let M : ℝ := 2 * max C₁ C₂ * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal)
  have hε : 0 < (τ - 1) * δ ^ 2 := mul_pos (sub_pos.mpr hτ) (sq_pos_of_pos hδ)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ((τ - 1) * δ ^ 2))
  refine ⟨n, ?_⟩; change Φ (K n) (U n) f_obs ≤ ENNReal.ofReal (τ * δ ^ 2)
  have hlt_top := mhdm_residual_lt_top_noisy hSeq hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag n
  have hreal := mhdm_residual_toReal_le_noisy hSeq hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub
    hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step hΦ_dag n
  rw [← ENNReal.ofReal_toReal hlt_top.ne]
  refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
  have hn1 : M / ((τ - 1) * δ ^ 2) < (n + 1 : ℝ) := by linarith
  have hdiv : M / (n + 1 : ℝ) < (τ - 1) * δ ^ 2 :=
    (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hn1 |>.trans_eq (mul_comm _ _))
  linarith

/-- Unconditional convergence $\Phi(K_{n^*(\delta)}, U_{n^*(\delta)}, f^\delta) \to 0$ as
$\delta \to 0^+$ at the Morozov discrepancy stopping index $n^*(\delta)$. -/
theorem mhdm_discrepancy_residual_tendsto_zero
    {f_obs : ℝ → Plane → ℝ} {u k U K : ℝ → ℕ → ImageL2}
    (hSeq : ∀ δ > 0, IsMHDMSequence Φ J₁ J₂ lam mu (f_obs δ) (u δ) (k δ) (U δ) (K δ))
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hΦ_dag : ∀ δ > 0, Φ K_dag U_dag (f_obs δ) ≤ ENNReal.ofReal (δ ^ 2)) (hτ : 1 < τ) :
    Tendsto (fun δ : ℝ ↦
      let nStar := discrepancyIndex (fun n ↦ Φ (K δ n) (U δ n) (f_obs δ)) τ δ
      Φ (K δ nStar) (U δ nStar) (f_obs δ)) (𝓝[>] 0) (𝓝 0) := by
  have hUpper : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (τ * δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ ENNReal.ofReal (τ * δ ^ 2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_pow 2))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact discrepancyIndex_spec_le (discrepancySublevel_nonempty_of_noisy (hSeq δ hδ)
    hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom hlam_nonneg hmu_nonneg
    hlam_step hmu_step (hΦ_dag δ hδ) hτ hδ)

/-- Rate-based convergence $\Phi(K_{n(\delta)}, U_{n(\delta)}, f^\delta) \to 0$ as $\delta \to 0^+$
for any stopping rule satisfying $n(\delta) \to \infty$. -/
theorem mhdm_residual_tendsto_zero_of_tendsto_atTop
    {f_obs : ℝ → Plane → ℝ} {u k U K : ℝ → ℕ → ImageL2} {idx : ℝ → ℕ}
    (hSeq : ∀ δ > 0, IsMHDMSequence Φ J₁ J₂ lam mu (f_obs δ) (u δ) (k δ) (U δ) (K δ))
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hΦ_dag : ∀ δ > 0, Φ K_dag U_dag (f_obs δ) ≤ ENNReal.ofReal (δ ^ 2))
    (hIdx : Tendsto idx (𝓝[>] 0) atTop) :
    Tendsto (fun δ : ℝ ↦ Φ (K δ (idx δ)) (U δ (idx δ)) (f_obs δ)) (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ := 2 * max C₁ C₂ * (lam 0 * (J₁ U_dag).toReal + mu 0 * (J₂ K_dag).toReal)
  have h1 : Tendsto (fun δ : ℝ ↦ M / ((idx δ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hIdx).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hUpper : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (M / ((idx δ : ℝ) + 1) + δ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
        (by simpa using h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hlt := mhdm_residual_lt_top_noisy (hSeq δ hδ) hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom
    hlam_nonneg hmu_nonneg hlam_step hmu_step (hΦ_dag δ hδ) (idx δ)
  rw [← ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.ofReal_le_ofReal (mhdm_residual_toReal_le_noisy (hSeq δ hδ)
    hJ₁_min hJ₂_min hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom hlam_nonneg hmu_nonneg
    hlam_step hmu_step (hΦ_dag δ hδ) (idx δ))

/-- Quantitative $L^2$ error bound $\|K_{n^*(\delta)} * U_{n^*(\delta)} -
K^\dagger * U^\dagger\|_{L^2} \le (\sqrt{\tau} + 1)\,\delta$ at the Morozov stopping index. -/
theorem mhdm_discrepancy_trueResidual_eLpNorm_le {f_obs n_noise : Plane → ℝ}
    {u k U K : ℕ → ImageL2}
    (hSeq : IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu f_obs u k U K)
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hU_mem : U_dag ∈ S₁) (hK_mem : K_dag ∈ S₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hf_obs : f_obs =ᵐ[MeasureTheory.volume] fun x ↦ convL2 K_dag U_dag x + n_noise x)
    (hn : MeasureTheory.eLpNorm n_noise 2 MeasureTheory.volume ≤ ENNReal.ofReal δ)
    (hτ : 1 < τ) (hδ : 0 < δ) :
    let nStar := discrepancyIndex (fun n ↦ dataFidelity S₁ S₂ (K n) (U n) f_obs) τ δ
    MeasureTheory.eLpNorm
      (fun x ↦ convL2 (K nStar) (U nStar) x - convL2 K_dag U_dag x) 2 MeasureTheory.volume ≤
      ENNReal.ofReal ((Real.sqrt τ + 1) * δ) := by
  intro nStar
  have hΦ_dag := dataFidelity_le_of_ae_eq_add_noise hU_mem hK_mem hδ.le hf_obs hn
  have hStop : dataFidelity S₁ S₂ (K nStar) (U nStar) f_obs ≤ ENNReal.ofReal (τ * δ ^ 2) :=
    discrepancyIndex_spec_le (discrepancySublevel_nonempty_of_noisy hSeq hJ₁_min hJ₂_min
      hC₁ hC₂ hJ₁_sub hJ₂_sub hU_dom hK_dom hlam_nonneg hmu_nonneg hlam_step hmu_step
      hΦ_dag hτ hδ)
  let e := MeasureTheory.eLpNorm
    (fun x ↦ f_obs x - convL2 (K nStar) (U nStar) x) 2 MeasureTheory.volume
  have hRes_sq : e ^ 2 ≤ ENNReal.ofReal (Real.sqrt τ * δ) ^ 2 := by
    calc
      e ^ 2 ≤ dataFidelity S₁ S₂ (K nStar) (U nStar) f_obs := by
          rw [dataFidelity_apply, l2ResidualSq_apply]
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
      _ ≤ ENNReal.ofReal (τ * δ ^ 2) := hStop
      _ = ENNReal.ofReal (Real.sqrt τ * δ) ^ 2 := by
          rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (zero_le_one.trans hτ.le)]
  have hRHS_sq_lt : ENNReal.ofReal (Real.sqrt τ * δ) ^ 2 < ⊤ :=
    ENNReal.pow_lt_top (ENNReal.ofReal_lt_top (r := Real.sqrt τ * δ))
  have he_ne_top : e ≠ ⊤ := fun htop ↦
    not_lt_of_ge hRes_sq (by rw [htop, ENNReal.top_pow (by norm_num)]; exact hRHS_sq_lt)
  have hRes_le : e ≤ ENNReal.ofReal (Real.sqrt τ * δ) := by
    rw [← ENNReal.ofReal_toReal he_ne_top]; refine ENNReal.ofReal_le_ofReal ?_
    have htr := ENNReal.toReal_mono hRHS_sq_lt.ne hRes_sq
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at htr
    nlinarith [ENNReal.toReal_nonneg (a := e), show 0 ≤ Real.sqrt τ * δ by positivity]
  have hae_eq : (fun x ↦ convL2 (K nStar) (U nStar) x - convL2 K_dag U_dag x) =ᵐ[
      MeasureTheory.volume] (n_noise - fun x ↦ f_obs x - convL2 (K nStar) (U nStar) x) := by
    filter_upwards [hf_obs] with x hx; simp only [Pi.sub_apply]; linarith
  rw [eLpNorm_congr_ae hae_eq]
  refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add hn hRes_le).trans_eq ?_)
  rw [← ENNReal.ofReal_add hδ.le (by positivity)]; congr 1; ring

/-- Convergence $\|K_{n^*(\delta)} * U_{n^*(\delta)} - K^\dagger * U^\dagger\|_{L^2} \to 0$ as
$\delta \to 0^+$ at the Morozov discrepancy stopping index. -/
theorem mhdm_discrepancy_trueResidual_tendsto_zero
    {f_obs n_noise : ℝ → Plane → ℝ} {u k U K : ℝ → ℕ → ImageL2}
    (hSeq : ∀ δ > 0, IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu
      (f_obs δ) (u δ) (k δ) (U δ) (K δ))
    (hJ₁_min : ∀ v, J₁ 0 ≤ J₁ v) (hJ₂_min : ∀ h, J₂ 0 ≤ J₂ h) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hJ₁_sub : ∀ v₁ v₂, J₁ (v₁ - v₂) ≤ ENNReal.ofReal C₁ * (J₁ v₁ + J₁ v₂))
    (hJ₂_sub : ∀ h₁ h₂, J₂ (h₁ - h₂) ≤ ENNReal.ofReal C₂ * (J₂ h₁ + J₂ h₂))
    (hU_dom : U_dag ∈ effectiveDom J₁) (hK_dom : K_dag ∈ effectiveDom J₂)
    (hU_mem : U_dag ∈ S₁) (hK_mem : K_dag ∈ S₂)
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 2 * max C₁ C₂ * lam (m + 1) ≤ lam m)
    (hmu_step : ∀ m, 2 * max C₁ C₂ * mu (m + 1) ≤ mu m)
    (hf_obs : ∀ δ > 0, f_obs δ =ᵐ[MeasureTheory.volume]
      fun x ↦ convL2 K_dag U_dag x + n_noise δ x)
    (hn : ∀ δ > 0, MeasureTheory.eLpNorm (n_noise δ) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ)
    (hτ : 1 < τ) :
    Tendsto (fun δ : ℝ ↦
      let nStar := discrepancyIndex
        (fun n ↦ dataFidelity S₁ S₂ (K δ n) (U δ n) (f_obs δ)) τ δ
      MeasureTheory.eLpNorm
        (fun x ↦ convL2 (K δ nStar) (U δ nStar) x - convL2 K_dag U_dag x) 2
        MeasureTheory.volume) (𝓝[>] 0) (𝓝 0) := by
  have hUpper : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((Real.sqrt τ + 1) * δ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ ENNReal.ofReal ((Real.sqrt τ + 1) * δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact mhdm_discrepancy_trueResidual_eLpNorm_le (hSeq δ hδ) hJ₁_min hJ₂_min hC₁ hC₂
    hJ₁_sub hJ₂_sub hU_dom hK_dom hU_mem hK_mem hlam_nonneg hmu_nonneg hlam_step hmu_step
    (hf_obs δ hδ) (hn δ hδ) hτ hδ

end DiscrepancyConvergence

/-! ### Non-degenerate joint satisfiability witness in $L^2(\mathbb{R}^2)$ -/

theorem memLp_convL2_unitBallIndicatorL2 :
    MeasureTheory.MemLp (convL2 unitBallIndicatorL2 unitBallIndicatorL2) 2
      MeasureTheory.volume := by
  have hsupp_ind : HasCompactSupport
      (Set.indicator (Metric.ball (0 : Plane) 1) (1 : Plane → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1)
      fun x hx ↦ Metric.ball_subset_closedBall ?_
    by_contra hxs; exact hx (Set.indicator_of_notMem hxs _)
  have hcs : HasCompactSupport (convL2 unitBallIndicatorL2 unitBallIndicatorL2) := by
    rw [convL2_def]
    dsimp only [unitBallIndicatorL2]
    rw [convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      MeasureTheory.indicatorConstLp_coeFn MeasureTheory.indicatorConstLp_coeFn]
    exact hsupp_ind.convolution (ContinuousLinearMap.mul ℝ ℝ) hsupp_ind
  exact (continuous_convL2 _ _).memLp_of_hasCompactSupport hcs

/-- Joint non-vacuity witness on $L^2(\mathbb{R}^2)$ satisfying all hypotheses of the noise-free
and noisy MHDM residual theorems simultaneously. -/
theorem exists_nontrivial_mhdmSequence_witness :
    ∃ (U_dag K_dag : ImageL2) (S₁ S₂ : Set ImageL2) (J₁ J₂ : ImageL2 → ℝ≥0∞)
      (lam mu : ℕ → ℝ) (u k U K : ℕ → ImageL2),
      U_dag ≠ 0 ∧ K_dag ≠ 0 ∧ convL2 K_dag U_dag ≠ 0 ∧
      Convex ℝ S₁ ∧ Convex ℝ S₂ ∧ U_dag ∈ S₁ ∧ K_dag ∈ S₂ ∧
      (∀ v, J₁ 0 ≤ J₁ v) ∧ (∀ h, J₂ 0 ≤ J₂ h) ∧
      HasDiffQuasiSubadd J₁ 2 ∧ HasDiffQuasiSubadd J₂ 2 ∧
      U_dag ∈ effectiveDom J₁ ∧ K_dag ∈ effectiveDom J₂ ∧
      (∀ n, 0 < lam n) ∧ (∀ n, 0 < mu n) ∧
      (∀ n, 2 * max (2 : ℝ) 2 * lam (n + 1) ≤ lam n) ∧
      (∀ n, 2 * max (2 : ℝ) 2 * mu (n + 1) ≤ mu n) ∧
      IsMHDMSequence (dataFidelity S₁ S₂) J₁ J₂ lam mu (convL2 K_dag U_dag) u k U K := by
  let w₀ : ImageL2 := unitBallIndicatorL2
  let S : Set ImageL2 := (fun t : ℝ ↦ t • w₀) '' Set.Icc 0 1
  let J : ImageL2 → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (‖v‖ ^ 2)
  let lam : ℕ → ℝ := fun n ↦ (4⁻¹ : ℝ) ^ n
  have hS_conv : Convex ℝ S :=
    (convex_Icc (0 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ ImageL2 w₀)
  have hw_mem : w₀ ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ w₀⟩
  have hJ_sub : HasDiffQuasiSubadd J 2 := by
    rw [hasDiffQuasiSubadd_iff]; intro v₁ v₂; dsimp [J]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v₁ v₂) 2
    nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖)]
  let W : ImageL2 := memLp_convL2_unitBallIndicatorL2.toLp (convL2 w₀ w₀)
  have hres_smul : ∀ t s : ℝ, l2ResidualSq (s • w₀) (t • w₀) (convL2 w₀ w₀) =
      ENNReal.ofReal ((1 - s * t) ^ 2 * ‖W‖ ^ 2) := by
    intro t s
    have hdiff : (fun x ↦ convL2 w₀ w₀ x - convL2 (s • w₀) (t • w₀) x) =
        (1 - s * t) • convL2 w₀ w₀ := by
      ext x; rw [convL2_smul_left, convL2_smul_right]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hmem : MeasureTheory.MemLp (fun x ↦ convL2 w₀ w₀ x - convL2 (s • w₀) (t • w₀) x) 2
        MeasureTheory.volume := by
      rw [hdiff]; exact memLp_convL2_unitBallIndicatorL2.const_smul (1 - s * t)
    rw [l2ResidualSq_eq_ofReal_norm_sq (s • w₀) (t • w₀) hmem]
    have htoLp : hmem.toLp _ = (1 - s * t) • W := by
      rw [Lp.ext_iff]
      refine (MemLp.coeFn_toLp hmem).trans <| Filter.EventuallyEq.symm <|
        (Lp.coeFn_smul (1 - s * t) W).trans ?_
      filter_upwards [MemLp.coeFn_toLp memLp_convL2_unitBallIndicatorL2] with x hx
      change (1 - s * t) * W x = convL2 w₀ w₀ x - convL2 (s • w₀) (t • w₀) x
      have hx' : W x = convL2 w₀ w₀ x := hx
      rw [hx']; simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hdiff x).symm
    rw [htoLp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hex_step : ∀ (lam_c : ℝ) (_ : 0 ≤ lam_c) (A B : ℝ),
      ∃ p : ℝ × ℝ, IsMHDMStepMin (dataFidelity S S) J J lam_c lam_c (convL2 w₀ w₀)
        (A • w₀) (B • w₀) ((p.1 - A) • w₀) ((p.2 - B) • w₀) := by
    intro lam_c hlam_c A B
    let g : ℝ × ℝ → ℝ := fun q ↦ (1 - q.2 * q.1) ^ 2 * ‖W‖ ^ 2 +
      lam_c * ((q.1 - A) ^ 2 * ‖w₀‖ ^ 2) + lam_c * ((q.2 - B) ^ 2 * ‖w₀‖ ^ 2)
    obtain ⟨p, hp_mem, hp_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      (by fun_prop : Continuous g).continuousOn
    refine ⟨p, (isMHDMStepMin_iff _ _ _ _ _ _ _ _ _ _).mpr fun u' k' ↦ ?_⟩
    have heval : ∀ q1 q2 : ℝ, q1 ∈ Set.Icc (0 : ℝ) 1 → q2 ∈ Set.Icc (0 : ℝ) 1 →
        mhdmStepObj (dataFidelity S S) J J lam_c lam_c (convL2 w₀ w₀)
          (A • w₀) (B • w₀) ((q1 - A) • w₀) ((q2 - B) • w₀) = ENNReal.ofReal (g (q1, q2)) := by
      intro q1 q2 hq1 hq2
      have h1 : (q1 - A) • w₀ + A • w₀ = q1 • w₀ := by rw [← add_smul, sub_add_cancel]
      have h2 : (q2 - B) • w₀ + B • w₀ = q2 • w₀ := by rw [← add_smul, sub_add_cancel]
      have hq1S : q1 • w₀ ∈ S := ⟨q1, hq1, rfl⟩
      have hq2S : q2 • w₀ ∈ S := ⟨q2, hq2, rfl⟩
      rw [mhdmStepObj_apply, h1, h2, dataFidelity_of_mem hq1S hq2S, hres_smul]; dsimp [J, g]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← ENNReal.ofReal_mul hlam_c]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    by_cases hu' : u' + A • w₀ ∈ S
    · by_cases hk' : k' + B • w₀ ∈ S
      · rcases hu' with ⟨t, ht, htu⟩; rcases hk' with ⟨s, hs, hsk⟩; dsimp at htu hsk
        have hu_eq : u' = (t - A) • w₀ := by rw [sub_smul, htu, add_sub_cancel_right]
        have hk_eq : k' = (s - B) • w₀ := by rw [sub_smul, hsk, add_sub_cancel_right]
        rw [hu_eq, hk_eq, heval p.1 p.2 hp_mem.1 hp_mem.2, heval t s ht hs]
        exact ENNReal.ofReal_le_ofReal (hp_min ⟨ht, hs⟩)
      · simp [mhdmStepObj_apply, dataFidelity_apply, indicatorPenalty_of_notMem hk']
    · simp [mhdmStepObj_apply, dataFidelity_apply, indicatorPenalty_of_notMem hu']
  let ab : ℕ → ℝ × ℝ := fun n ↦
    Nat.recOn n (hex_step (lam 0) (by positivity) 0 0).choose
      fun m prev ↦ (hex_step (lam (m + 1)) (by positivity) prev.1 prev.2).choose
  let U : ℕ → ImageL2 := fun n ↦ (ab n).1 • w₀
  let K : ℕ → ImageL2 := fun n ↦ (ab n).2 • w₀
  let u : ℕ → ImageL2 := fun | 0 => (ab 0).1 • w₀ | m + 1 => ((ab (m + 1)).1 - (ab m).1) • w₀
  let k : ℕ → ImageL2 := fun | 0 => (ab 0).2 • w₀ | m + 1 => ((ab (m + 1)).2 - (ab m).2) • w₀
  refine ⟨w₀, w₀, S, S, J, J, lam, lam, u, k, U, K, unitBallIndicatorL2_ne_zero,
    unitBallIndicatorL2_ne_zero, convL2_unitBallIndicatorL2_ne_zero, hS_conv, hS_conv,
    hw_mem, hw_mem, fun _ ↦ by simp [J], fun _ ↦ by simp [J], hJ_sub, hJ_sub,
    by simp [J], by simp [J], fun _ ↦ by dsimp [lam]; positivity,
    fun _ ↦ by dsimp [lam]; positivity,
    fun n ↦ by dsimp [lam]; rw [max_self, pow_succ']; linarith,
    fun n ↦ by dsimp [lam]; rw [max_self, pow_succ']; linarith, ?_⟩
  refine IsMHDMSequence.of_rec rfl rfl
    (fun n ↦ by dsimp [U, u]; rw [← add_smul, sub_add_cancel])
    (fun n ↦ by dsimp [K, k]; rw [← add_smul, sub_add_cancel]) ?_
    (fun n ↦ (hex_step (lam (n + 1)) (by positivity) (ab n).1 (ab n).2).choose_spec)
  rw [← isMHDMStepMin_zero_iff]
  simpa [u, k, ab] using (hex_step (lam 0) (by positivity) 0 0).choose_spec

end Papers.arxiv_2409_08734
end
end

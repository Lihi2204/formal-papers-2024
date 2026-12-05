module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.InstabilityCounterexamples
public import Papers.arxiv_2405_15532.LocalStability
public import Papers.arxiv_2405_15532.ParabolicDissipation
public import Papers.arxiv_2405_15532.SpectralLinearization

import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Supercritical Endemic Local `L²` Stability and Theorem 3 Dichotomy

This module formalizes Part B of Section 5 (Theorem 3) of `arXiv:2405.15532v1` under standard Lean
axioms:
1. Supercritical nonlinear `(L²(𝒰))⁴` Lyapunov stability and local asymptotic stability of the
   endemic equilibrium `E*` when `1 < basicReproductionNumber r` against non-negative `(H²(𝒰))⁴`
   initial perturbations, proved via the `2 × 2` Bartels–Stewart SPD quadratic Lyapunov matrix
   `(P₁₁, P₁₂; P₁₂, P₂₂)`, polarized parabolic energy identity, 2D trilinear `L² × H¹ × H¹`
   Sobolev estimate, exit-time energy trapping, and sequential damped linear bounds for `(H, R)`.
2. Complete Theorem 3 local stability dichotomy `schr_local_stability_theorem` on smooth bounded
   connected planar domains `𝒰 ⊂ ℝ²`.

## Main declarations

- `Papers.arxiv_2405_15532.isLyapunovStableL2_endemic_of_one_lt`: supercritical `(L²(𝒰))⁴`
  Lyapunov stability of `endemicEquilibrium r` when `1 < basicReproductionNumber r`.
- `Papers.arxiv_2405_15532.isLocallyAsymptoticallyStableL2_endemic_of_one_lt`: supercritical
  `(L²(𝒰))⁴` local asymptotic stability of `endemicEquilibrium r` when
  `1 < basicReproductionNumber r`.
- `Papers.arxiv_2405_15532.schr_local_stability_theorem`: complete Theorem 3 dichotomy on
  `IsSmoothConnectedDomain` domains.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 5 (`\label{S5}`,
  Theorem 3, endemic equilibrium `E*` when `R₀ > 1` and threshold dichotomy).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma w1p_val_sub_const_ae {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private lemma intervalIntegral_three_comb {a b c₁ c₂ c₃ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume a b)
    (hf₃ : IntervalIntegrable f₃ volume a b) :
    ∫ τ in a..b, (c₁ * f₁ τ + c₂ * f₂ τ + c₃ * f₃ τ) =
      c₁ * (∫ τ in a..b, f₁ τ) + c₂ * (∫ τ in a..b, f₂ τ) + c₃ * ∫ τ in a..b, f₃ τ := by
  rw [intervalIntegral.integral_add ((hf₁.const_mul c₁).add (hf₂.const_mul c₂))
      (hf₃.const_mul c₃),
    intervalIntegral.integral_add (hf₁.const_mul c₁) (hf₂.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-! ### `2 × 2` SPD Quadratic Form Coercivity, Constants, and Cubic Remainder Bounds -/

private noncomputable def endemicCMin (r : EpidemicRates) : ℝ :=
  r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1

private noncomputable def endemicCMax (r : EpidemicRates) : ℝ :=
  endemicLyapunovP11 r + |endemicLyapunovP12 r| + endemicLyapunovP22 r

private noncomputable def endemicAlphaDiss (r : EpidemicRates) : ℝ :=
  2 * (r.η₁ + r.β * endemicEquilibrium r 1) * endemicCMin r

private noncomputable def endemicKCub (r : EpidemicRates) (C_tri : ℝ) : ℝ :=
  2 * r.β * C_tri * (|endemicLyapunovP12 r - endemicLyapunovP11 r| +
    |endemicLyapunovP22 r - endemicLyapunovP12 r|)

private noncomputable def endemicGammaDiss (r : EpidemicRates) : ℝ :=
  min (endemicAlphaDiss r) (2 * r.d * endemicCMin r)

private noncomputable def endemicTrapB (r : EpidemicRates) (C_tri : ℝ) : ℝ :=
  endemicCMin r * (endemicGammaDiss r / (4 * (endemicKCub r C_tri + 1))) ^ 2

private noncomputable def endemicKDiss (r : EpidemicRates) : ℝ :=
  endemicGammaDiss r / (2 * endemicCMax r)

private noncomputable def endemicLyapunovQ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : EpidemicRates) (X Y : E) : ℝ :=
  endemicLyapunovP11 r * ‖X‖ ^ 2 + 2 * endemicLyapunovP12 r * ⟪X, Y⟫_ℝ +
    endemicLyapunovP22 r * ‖Y‖ ^ 2

private noncomputable def endemicLyapunovV {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) (u : Fin 4 → ℝ → W1p volume 𝒰 2) (t : ℝ) : ℝ :=
  endemicLyapunovQ r (W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0)))
    (W1p.value (u 1 t - W1p.const (endemicEquilibrium r 1)))

private lemma endemicLyapunov_inner_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r)
    (X Y : E) :
    endemicCMin r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤ endemicLyapunovQ r X Y ∧
    endemicLyapunovQ r X Y ≤ endemicCMax r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have hS := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hC := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hβ := r.β_pos; have hη₁ := r.η₁_pos
  refine ⟨?_, ?_⟩
  · have hsos : endemicLyapunovQ r X Y - endemicCMin r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) =
        ‖(r.β * endemicEquilibrium r 1) • X + (r.η₁ + r.β * endemicEquilibrium r 1) • Y‖ ^ 2 +
          ‖(r.β * endemicEquilibrium r 0) • Y‖ ^ 2 := by
      rw [endemicLyapunovQ, norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, endemicLyapunovP11_def,
        endemicLyapunovP12_def, endemicLyapunovP22_def, endemicCMin]; ring
    linarith [show 0 ≤ ‖(r.β * endemicEquilibrium r 1) • X +
      (r.η₁ + r.β * endemicEquilibrium r 1) • Y‖ ^ 2 +
      ‖(r.β * endemicEquilibrium r 0) • Y‖ ^ 2 by positivity]
  · have h1 : 2 * endemicLyapunovP12 r * ⟪X, Y⟫_ℝ ≤ 2 * |endemicLyapunovP12 r| * (‖X‖ * ‖Y‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (by positivity)
    have h2 : 2 * (‖X‖ * ‖Y‖) ≤ ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
    have hin : 2 * endemicLyapunovP12 r * ⟪X, Y⟫_ℝ ≤
        |endemicLyapunovP12 r| * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
      nlinarith [abs_nonneg (endemicLyapunovP12 r)]
    have hP11_nn : 0 ≤ endemicLyapunovP11 r := by rw [endemicLyapunovP11_def]; positivity
    have hP22_nn : 0 ≤ endemicLyapunovP22 r := by rw [endemicLyapunovP22_def]; positivity
    rw [endemicLyapunovQ, endemicCMax]; nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖Y‖]

private lemma endemic_cubic_term_le {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : EpidemicRates) {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    (c : ℝ) (z w₀ w₁ : W1p volume 𝒰 2)
    (hz : ‖W1p.value z‖ ≤ ‖W1p.value w₀‖ + ‖W1p.value w₁‖) :
    let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
    Integrable (fun x ↦ (2 * r.β * c) * (W1p.value z x * W1p.value w₀ x * W1p.value w₁ x)) μ ∧
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        (2 * r.β * c) * (W1p.value z x * W1p.value w₀ x * W1p.value w₁ x) ≤
      2 * r.β * |c| * C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  intro μ
  have ht := hTri (W1p.value z) w₀ w₁
  have hmeas : AEStronglyMeasurable
      (fun x ↦ W1p.value z x * W1p.value w₀ x * W1p.value w₁ x) μ :=
    ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
  have hint : Integrable (fun x ↦ W1p.value z x * W1p.value w₀ x * W1p.value w₁ x) μ :=
    ht.1.mono hmeas (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hβ := r.β_pos; have h2β : 0 ≤ 2 * r.β := by positivity
  have hbd : (2 * r.β * c) * ∫ x in ↑𝒰, W1p.value z x * W1p.value w₀ x * W1p.value w₁ x ≤
      2 * r.β * |c| * (C_tri * ‖W1p.value z‖ * ‖w₀‖ * ‖w₁‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul (2 * r.β) c, abs_of_nonneg h2β]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ht.2) (by positivity)
  have h01 : ‖w₀‖ * ‖w₁‖ ≤ ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w₀‖ - ‖w₁‖), mul_nonneg (norm_nonneg w₀) (norm_nonneg w₁)]
  have ht' : C_tri * ‖W1p.value z‖ * ‖w₀‖ * ‖w₁‖ ≤
      C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
    rw [mul_assoc (C_tri * ‖W1p.value z‖)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hC_tri.le) h01
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  exact hbd.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ht' (by positivity)) (by ring))

private lemma endemic_cubic_integral_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} (r : EpidemicRates) {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    (w₀ w₁ : W1p volume 𝒰 2) :
    Integrable (fun x ↦ 2 * r.β *
      ((endemicLyapunovP12 r - endemicLyapunovP11 r) * W1p.value w₀ x +
        (endemicLyapunovP22 r - endemicLyapunovP12 r) * W1p.value w₁ x) *
      W1p.value w₀ x * W1p.value w₁ x)
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      2 * r.β * ((endemicLyapunovP12 r - endemicLyapunovP11 r) * W1p.value w₀ x +
        (endemicLyapunovP22 r - endemicLyapunovP12 r) * W1p.value w₁ x) *
        W1p.value w₀ x * W1p.value w₁ x ≤
      endemicKCub r C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  let A := endemicLyapunovP12 r - endemicLyapunovP11 r
  let B := endemicLyapunovP22 r - endemicLyapunovP12 r
  obtain ⟨hint0, hbd0⟩ :=
    endemic_cubic_term_le r hC_tri hTri A w₀ w₀ w₁ (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨hint1, hbd1⟩ :=
    endemic_cubic_term_le r hC_tri hTri B w₁ w₀ w₁ (le_add_of_nonneg_left (norm_nonneg _))
  have hcomb : (fun x ↦ 2 * r.β * (A * W1p.value w₀ x + B * W1p.value w₁ x) *
      W1p.value w₀ x * W1p.value w₁ x) =
      fun x ↦ (2 * r.β * A) * (W1p.value w₀ x * W1p.value w₀ x * W1p.value w₁ x) +
        (2 * r.β * B) * (W1p.value w₁ x * W1p.value w₀ x * W1p.value w₁ x) := funext fun x ↦ by ring
  refine ⟨by rw [hcomb]; exact hint0.add hint1, ?_⟩
  rw [hcomb, integral_add hint0 hint1]
  have hr : endemicKCub r C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) =
      2 * r.β * |A| * C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) +
        2 * r.β * |B| * C_tri * (‖W1p.value w₀‖ + ‖W1p.value w₁‖) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
    rw [endemicKCub]; dsimp only [A, B]; ring
  rw [hr]; exact add_le_add hbd0 hbd1

/-! ### Supercritical `(S, C)` Quadratic Dissipation and Full 4-Compartment Endemic LAS -/

private lemma endemic_constants_pos (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r)
    {C_tri : ℝ} (hC_tri : 0 < C_tri) :
    0 < endemicCMin r ∧ 0 < endemicCMax r ∧ 0 < endemicAlphaDiss r ∧
      0 < endemicGammaDiss r ∧ 0 ≤ endemicKCub r C_tri ∧ 0 < endemicTrapB r C_tri ∧
      0 < endemicKDiss r := by
  have hS := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hC := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hβ := r.β_pos; have hη₁ := r.η₁_pos; have hd := r.d_pos
  have hcmin : 0 < endemicCMin r := by rw [endemicCMin]; positivity
  have hcmax : 0 < endemicCMax r := by
    rw [endemicCMax, endemicLyapunovP11_def, endemicLyapunovP22_def]
    positivity [abs_nonneg (endemicLyapunovP12 r)]
  have hα : 0 < endemicAlphaDiss r := by rw [endemicAlphaDiss]; positivity
  have hγ : 0 < endemicGammaDiss r := by rw [endemicGammaDiss]; exact lt_min hα (by positivity)
  have hK : 0 ≤ endemicKCub r C_tri := by rw [endemicKCub]; positivity
  exact ⟨hcmin, hcmax, hα, hγ, hK, by rw [endemicTrapB]; positivity,
    by rw [endemicKDiss]; positivity⟩

private lemma endemic_reactForm_pointwise_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    {hc_min : 0 < endemicCMin r} {hγ : 0 < endemicGammaDiss r}
    {hK_nn : 0 ≤ endemicKCub r C_tri}
    (u_val : Fin 4 → W1p volume 𝒰 2) (hf0 hf1 : SpatialL2 𝒰)
    (hF0 : (hf0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ schrReaction r (fun j ↦ W1p.value (u_val j) x) 0)
    (hF1 : (hf1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ schrReaction r (fun j ↦ W1p.value (u_val j) x) 1)
    (hV_le : endemicCMin r * (‖W1p.value (u_val 0 - W1p.const (endemicEquilibrium r 0))‖ ^ 2 +
      ‖W1p.value (u_val 1 - W1p.const (endemicEquilibrium r 1))‖ ^ 2) ≤ endemicTrapB r C_tri) :
    let w0 := u_val 0 - W1p.const (endemicEquilibrium r 0)
    let w1 := u_val 1 - W1p.const (endemicEquilibrium r 1)
    2 * endemicLyapunovP11 r * ⟪hf0, W1p.value w0⟫_ℝ +
      2 * endemicLyapunovP12 r * (⟪hf0, W1p.value w1⟫_ℝ + ⟪hf1, W1p.value w0⟫_ℝ) +
      2 * endemicLyapunovP22 r * ⟪hf1, W1p.value w1⟫_ℝ ≤
      -endemicAlphaDiss r * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2) +
        (endemicGammaDiss r / 2) * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 +
          (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2)) := by
  intro w0 w1
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let P11 := endemicLyapunovP11 r; let P12 := endemicLyapunovP12 r; let P22 := endemicLyapunovP22 r
  have hinner : ∀ (f v : SpatialL2 𝒰), ⟪f, v⟫_ℝ = ∫ x in ↑𝒰, f x * v x := fun f v ↦
    (L2.inner_def f v).trans (integral_congr_ae (.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm]))
  have hint : ∀ (f v : SpatialL2 𝒰), Integrable (fun x ↦ f x * v x) μ :=
    fun f v ↦ (Lp.memLp f).integrable_mul (Lp.memLp v)
  have hi00 : Integrable (fun x ↦ 2 * P11 * (hf0 x * W1p.value w0 x)) μ :=
    (hint hf0 _).const_mul _
  have hi01 : Integrable
      (fun x ↦ 2 * P12 * (hf0 x * W1p.value w1 x + hf1 x * W1p.value w0 x)) μ :=
    ((hint hf0 _).add (hint hf1 _)).const_mul _
  have hi001 : Integrable (fun x ↦ 2 * P11 * (hf0 x * W1p.value w0 x) +
      2 * P12 * (hf0 x * W1p.value w1 x + hf1 x * W1p.value w0 x)) μ := hi00.add hi01
  have hi11 : Integrable (fun x ↦ 2 * P22 * (hf1 x * W1p.value w1 x)) μ :=
    (hint hf1 _).const_mul _
  have hsum_eq : 2 * P11 * ⟪hf0, W1p.value w0⟫_ℝ +
      2 * P12 * (⟪hf0, W1p.value w1⟫_ℝ + ⟪hf1, W1p.value w0⟫_ℝ) +
      2 * P22 * ⟪hf1, W1p.value w1⟫_ℝ =
      ∫ x in ↑𝒰,
        (2 * (P11 * W1p.value w0 x + P12 * W1p.value w1 x) *
          schrReaction r (fun j ↦ W1p.value (u_val j) x) 0 +
        2 * (P12 * W1p.value w0 x + P22 * W1p.value w1 x) *
          schrReaction r (fun j ↦ W1p.value (u_val j) x) 1) := by
    have hsum_int : ∫ x in ↑𝒰,
        (2 * P11 * (hf0 x * W1p.value w0 x) +
          2 * P12 * (hf0 x * W1p.value w1 x + hf1 x * W1p.value w0 x) +
          2 * P22 * (hf1 x * W1p.value w1 x)) =
        2 * P11 * ⟪hf0, W1p.value w0⟫_ℝ +
          2 * P12 * (⟪hf0, W1p.value w1⟫_ℝ + ⟪hf1, W1p.value w0⟫_ℝ) +
          2 * P22 * ⟪hf1, W1p.value w1⟫_ℝ := by
      have hi_add := integral_add (hint hf0 (W1p.value w1)) (hint hf1 (W1p.value w0))
      rw [integral_add hi001 hi11, integral_add hi00 hi01, integral_const_mul,
        integral_const_mul, integral_const_mul]
      dsimp only [μ] at hi_add ⊢
      rw [hi_add, hinner, hinner, hinner, hinner]
    rw [← hsum_int]
    refine integral_congr_ae ((hF0.and hF1).mono fun x ⟨hx0, hx1⟩ ↦ by
      dsimp only at hx0 hx1 ⊢; rw [hx0, hx1]; ring)
  have hnl_ae :
      (fun x ↦ 2 * (P11 * W1p.value w0 x + P12 * W1p.value w1 x) *
          schrReaction r (fun j ↦ W1p.value (u_val j) x) 0 +
        2 * (P12 * W1p.value w0 x + P22 * W1p.value w1 x) *
          schrReaction r (fun j ↦ W1p.value (u_val j) x) 1) =ᵐ[μ]
      fun x ↦ -endemicAlphaDiss r * (W1p.value w0 x ^ 2 + W1p.value w1 x ^ 2) +
        2 * r.β * ((P12 - P11) * W1p.value w0 x + (P22 - P12) * W1p.value w1 x) *
          W1p.value w0 x * W1p.value w1 x := by
    filter_upwards [w1p_val_sub_const_ae (u_val 0) (endemicEquilibrium r 0),
      w1p_val_sub_const_ae (u_val 1) (endemicEquilibrium r 1)] with x hw0x hw1x
    have hnl := endemicLyapunov_nonlinear_identity r (fun j ↦ W1p.value (u_val j) x)
    dsimp only [w0, w1, P11, P12, P22]
    rw [hw0x, hw1x, endemicAlphaDiss, endemicCMin]; exact hnl.trans (by ring)
  have hint_quad : Integrable
      (fun x ↦ -endemicAlphaDiss r * (W1p.value w0 x ^ 2 + W1p.value w1 x ^ 2)) μ :=
    (((Lp.memLp _).integrable_sq).add ((Lp.memLp _).integrable_sq)).const_mul _
  obtain ⟨hint_cub, hcub_bd⟩ := endemic_cubic_integral_le r hC_tri hTri w0 w1
  rw [hsum_eq, integral_congr_ae hnl_ae, integral_add hint_quad hint_cub, integral_const_mul,
    integral_add ((Lp.memLp _).integrable_sq) ((Lp.memLp _).integrable_sq),
    W1p.integral_value_sq_eq_norm_value_sq, W1p.integral_value_sq_eq_norm_value_sq]
  have hL2_le : ‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 ≤ endemicTrapB r C_tri / endemicCMin r :=
    (le_div_iff₀' hc_min).mpr hV_le
  have hnorm_le : ∀ z : W1p volume 𝒰 2,
      ‖W1p.value z‖ ^ 2 ≤ endemicTrapB r C_tri / endemicCMin r →
      ‖W1p.value z‖ ≤ Real.sqrt (endemicTrapB r C_tri / endemicCMin r) := fun z hz ↦
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hz)
  have hnorm0_le := hnorm_le w0 ((le_add_of_nonneg_right (sq_nonneg _)).trans hL2_le)
  have hnorm1_le := hnorm_le w1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hL2_le)
  have hcub_small : endemicKCub r C_tri * (Real.sqrt (endemicTrapB r C_tri / endemicCMin r) +
      Real.sqrt (endemicTrapB r C_tri / endemicCMin r)) ≤ endemicGammaDiss r / 2 := by
    rw [show endemicTrapB r C_tri / endemicCMin r =
        (endemicGammaDiss r / (4 * (endemicKCub r C_tri + 1))) ^ 2 by
      rw [endemicTrapB]; field_simp [hc_min.ne'], Real.sqrt_sq (by positivity)]
    have hle : endemicKCub r C_tri / (endemicKCub r C_tri + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc _ = (endemicKCub r C_tri / (endemicKCub r C_tri + 1)) * (endemicGammaDiss r / 2) := by
          field_simp; ring
      _ ≤ 1 * (endemicGammaDiss r / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = endemicGammaDiss r / 2 := one_mul _
  have hH1_id : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 = ‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 +
      (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2) := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring
  have hcub_step : endemicKCub r C_tri * (‖W1p.value w0‖ + ‖W1p.value w1‖) *
      (‖w0‖ ^ 2 + ‖w1‖ ^ 2) ≤ (endemicGammaDiss r / 2) * (‖W1p.value w0‖ ^ 2 +
        ‖W1p.value w1‖ ^ 2 + (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2)) := by
    rw [← hH1_id]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hnorm0_le hnorm1_le) hK_nn) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcub_small (by positivity))
  linarith [hcub_bd]

private lemma endemic_sc_energy_dissipation
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r)
    {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u) :
    (∀ t : ℝ, 0 ≤ t →
      endemicCMin r * (‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖ ^ 2 +
        ‖W1p.value (u 1 t - W1p.const (endemicEquilibrium r 1))‖ ^ 2) ≤ endemicLyapunovV r u t ∧
      endemicLyapunovV r u t ≤ endemicCMax r *
        (‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖ ^ 2 +
          ‖W1p.value (u 1 t - W1p.const (endemicEquilibrium r 1))‖ ^ 2)) ∧
    ContinuousOn (endemicLyapunovV r u) (Ici 0) ∧
    (∀ T : ℝ, 0 < T → (∀ τ ∈ Icc 0 T, endemicLyapunovV r u τ ≤ endemicTrapB r C_tri) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        endemicLyapunovV r u t - endemicLyapunovV r u s ≤
          -(endemicKDiss r) * ∫ τ in s..t, endemicLyapunovV r u τ) := by
  obtain ⟨hc_min_pos, hc_max_pos, _, hγ_diss_pos, hK_cub_nn, _, hk_diss_pos⟩ :=
    endemic_constants_pos r hR0 hC_tri
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (endemicEquilibrium r i)
  have hV_bounds : ∀ t : ℝ, 0 ≤ t →
      endemicCMin r * (‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2) ≤
        endemicLyapunovV r u t ∧
      endemicLyapunovV r u t ≤
        endemicCMax r * (‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2) := fun t _ ↦
    endemicLyapunov_inner_bounds r hR0 (W1p.value (w 0 t)) (W1p.value (w 1 t))
  have hV_cont : ContinuousOn (endemicLyapunovV r u) (Ici 0) := by
    refine continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨t₀, ht₀⟩ ↦ ?_)
    let b : ℝ := t₀ + 1
    have hb : 0 < b := by linarith [mem_Ici.mp ht₀]
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨_, _, _, hsol, _, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
    have hc_val : ∀ i : Fin 4, ContinuousOn (fun t ↦ W1p.value (w i t)) (Icc 0 b) := fun i ↦
      ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).1.sub continuousOn_const)).congr
          fun s _ ↦ (W1p.valueL_apply (w i s)).symm
    have hc_V : ContinuousOn (endemicLyapunovV r u) (Icc 0 b) :=
      ((continuousOn_const.mul ((hc_val 0).norm.pow 2)).add
        (continuousOn_const.mul ((hc_val 0).inner (hc_val 1)))).add
        (continuousOn_const.mul ((hc_val 1).norm.pow 2))
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ici 0] t₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact ⟨mem_Ici.mp hy2, hy1.le⟩
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ ht₀).mp
      ((hc_V.continuousWithinAt ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds)
  refine ⟨hV_bounds, hV_cont, ?_⟩
  intro T _ hV_le s t hs hst _
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let T_rem : ℝ := t - s
  have hT_rem : 0 < T_rem := sub_pos.mpr hst_lt
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (schrReaction r) hu hs hT_rem
      (endemicEquilibrium r)
  have hs_add : s + T_rem = t := by dsimp only [T_rem]; ring
  have hw_cont : ∀ i : Fin 4, ContinuousOn (fun τ ↦ w i (s + τ)) (Icc 0 T_rem) := fun i ↦
    (isLinearNeumannParabolicSolution_iff.mp (hsol_shift i)).1
  have hw_val_cont : ∀ i : Fin 4,
      ContinuousOn (fun τ ↦ W1p.value (w i (s + τ))) (Icc 0 T_rem) := fun i ↦
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (hw_cont i)).congr fun τ _ ↦ (W1p.valueL_apply (w i (s + τ))).symm
  have hw_grad_cont : ∀ i : Fin 4,
      ContinuousOn (fun τ ↦ W1p.gradient (w i (s + τ))) (Icc 0 T_rem) := fun i ↦
    ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      (hw_cont i)).congr fun τ _ ↦ (W1p.gradientL_apply (w i (s + τ))).symm
  have hgrad_int : ∀ i j : Fin 4, IntervalIntegrable
      (fun τ ↦ ⟪W1p.gradient (w i (s + τ)), W1p.gradient (w j (s + τ))⟫_ℝ) volume 0 T_rem :=
    fun i j ↦ ((hw_grad_cont i).inner (hw_grad_cont j)).intervalIntegrable_of_Icc hT_rem.le
  have hfor_int : ∀ i j : Fin 4,
      IntervalIntegrable (fun τ ↦ ⟪h_f i τ, W1p.value (w j (s + τ))⟫_ℝ) volume 0 T_rem :=
    fun i j ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mpr
      ((hh_mem i).integrable_inner ((hw_val_cont j).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2))
  let gradForm : ℝ → ℝ := fun τ ↦
    endemicLyapunovQ r (W1p.gradient (w 0 (s + τ))) (W1p.gradient (w 1 (s + τ)))
  let reactForm : ℝ → ℝ := fun τ ↦
    2 * endemicLyapunovP11 r * ⟪h_f 0 τ, W1p.value (w 0 (s + τ))⟫_ℝ +
      2 * endemicLyapunovP12 r *
        (⟪h_f 0 τ, W1p.value (w 1 (s + τ))⟫_ℝ + ⟪h_f 1 τ, W1p.value (w 0 (s + τ))⟫_ℝ) +
      2 * endemicLyapunovP22 r * ⟪h_f 1 τ, W1p.value (w 1 (s + τ))⟫_ℝ
  have hgi_00 : IntervalIntegrable (fun τ ↦ ‖W1p.gradient (w 0 (s + τ))‖ ^ 2) volume 0 T_rem :=
    (hgrad_int 0 0).congr fun τ _ ↦ real_inner_self_eq_norm_sq _
  have hgi_11 : IntervalIntegrable (fun τ ↦ ‖W1p.gradient (w 1 (s + τ))‖ ^ 2) volume 0 T_rem :=
    (hgrad_int 1 1).congr fun τ _ ↦ real_inner_self_eq_norm_sq _
  have hgradForm_int : IntervalIntegrable gradForm volume 0 T_rem :=
    ((hgi_00.const_mul _).add ((hgrad_int 0 1).const_mul _)).add (hgi_11.const_mul _)
  have hreactForm_int : IntervalIntegrable reactForm volume 0 T_rem :=
    (((hfor_int 0 0).const_mul _).add
      (((hfor_int 0 1).add (hfor_int 1 0)).const_mul _)).add ((hfor_int 1 1).const_mul _)
  have hV_eq_diff : endemicLyapunovV r u t - endemicLyapunovV r u s =
      -2 * r.d * (∫ τ in (0 : ℝ)..T_rem, gradForm τ) + ∫ τ in (0 : ℝ)..T_rem, reactForm τ := by
    have hdiag : ∀ i : Fin 4, ‖W1p.value (w i t)‖ ^ 2 +
          2 * r.d * ∫ τ in (0 : ℝ)..T_rem, ‖W1p.gradient (w i (s + τ))‖ ^ 2 =
        ‖W1p.value (w i s)‖ ^ 2 +
          2 * ∫ τ in (0 : ℝ)..T_rem, ⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ := fun i ↦ by
      have hi := linearNeumannParabolic_polarized_energy_eq hT_rem.le r.d_pos
        (hsol_shift i) (hsol_shift i) ⟨hT_rem.le, le_rfl⟩
      simp only [hs_add, real_inner_self_eq_norm_sq] at hi
      have hsum : ∫ τ in (0 : ℝ)..T_rem, (⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ +
            ⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ) =
          2 * ∫ τ in (0 : ℝ)..T_rem, ⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring
      rwa [hsum] at hi
    have h01 : ⟪W1p.value (w 0 t), W1p.value (w 1 t)⟫_ℝ + 2 * r.d * ∫ τ in (0 : ℝ)..T_rem,
          ⟪W1p.gradient (w 0 (s + τ)), W1p.gradient (w 1 (s + τ))⟫_ℝ =
        ⟪W1p.value (w 0 s), W1p.value (w 1 s)⟫_ℝ + ∫ τ in (0 : ℝ)..T_rem,
          (⟪h_f 0 τ, W1p.value (w 1 (s + τ))⟫_ℝ + ⟪h_f 1 τ, W1p.value (w 0 (s + τ))⟫_ℝ) := by
      simpa only [hs_add] using linearNeumannParabolic_polarized_energy_eq hT_rem.le r.d_pos
        (hsol_shift 0) (hsol_shift 1) ⟨hT_rem.le, le_rfl⟩
    have hg_split := intervalIntegral_three_comb (a := 0) (b := T_rem)
      (c₁ := endemicLyapunovP11 r) (c₂ := 2 * endemicLyapunovP12 r) (c₃ := endemicLyapunovP22 r)
      hgi_00 (hgrad_int 0 1) hgi_11
    have hr_split := intervalIntegral_three_comb (a := 0) (b := T_rem)
      (c₁ := 2 * endemicLyapunovP11 r) (c₂ := 2 * endemicLyapunovP12 r)
      (c₃ := 2 * endemicLyapunovP22 r) (hfor_int 0 0) ((hfor_int 0 1).add (hfor_int 1 0))
      (hfor_int 1 1)
    change ∫ τ in (0 : ℝ)..T_rem, gradForm τ = _ at hg_split
    change ∫ τ in (0 : ℝ)..T_rem, reactForm τ = _ at hr_split
    rw [hg_split, hr_split, endemicLyapunovV, endemicLyapunovV, endemicLyapunovQ, endemicLyapunovQ]
    linear_combination endemicLyapunovP11 r * hdiag 0 + (2 * endemicLyapunovP12 r) * h01 +
      endemicLyapunovP22 r * hdiag 1
  let H1sq : ℝ → ℝ := fun τ ↦ ‖W1p.gradient (w 0 (s + τ))‖ ^ 2 + ‖W1p.gradient (w 1 (s + τ))‖ ^ 2
  let L2sq : ℝ → ℝ := fun τ ↦ ‖W1p.value (w 0 (s + τ))‖ ^ 2 + ‖W1p.value (w 1 (s + τ))‖ ^ 2
  have hH1sq_int : IntervalIntegrable H1sq volume 0 T_rem := hgi_00.add hgi_11
  have hL2sq_int : IntervalIntegrable L2sq volume 0 T_rem :=
    (((hw_val_cont 0).norm.pow 2).add ((hw_val_cont 1).norm.pow 2)).intervalIntegrable_of_Icc
      hT_rem.le
  have hgrad_bd : endemicCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤
      ∫ τ in (0 : ℝ)..T_rem, gradForm τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT_rem.le (hH1sq_int.const_mul _) hgradForm_int
      fun τ _ ↦ (endemicLyapunov_inner_bounds r hR0 _ _).1
  have hreact_int_le : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤
      (-endemicAlphaDiss r + endemicGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) +
        (endemicGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
    have hreact_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 T_rem), reactForm τ ≤
        (-endemicAlphaDiss r + endemicGammaDiss r / 2) * L2sq τ +
          (endemicGammaDiss r / 2) * H1sq τ := by
      filter_upwards [hF_ae 0, hF_ae 1, ae_restrict_mem measurableSet_Ioo] with τ hF0 hF1 hτ_oo
      have hτ_st : s + τ ∈ Icc 0 T := ⟨by linarith [hτ_oo.1], by linarith [hτ_oo.2]⟩
      exact (endemic_reactForm_pointwise_le r hC_tri hTri (hc_min := hc_min_pos)
        (hγ := hγ_diss_pos) (hK_nn := hK_cub_nn) (fun j ↦ u j (s + τ)) (h_f 0 τ) (h_f 1 τ)
        hF0 hF1 ((hV_bounds (s + τ) hτ_st.1).1.trans (hV_le (s + τ) hτ_st))).trans_eq (by
        dsimp only [L2sq, H1sq]; ring)
    have hle : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤ ∫ τ in (0 : ℝ)..T_rem,
        ((-endemicAlphaDiss r + endemicGammaDiss r / 2) * L2sq τ +
          (endemicGammaDiss r / 2) * H1sq τ) := by
      rw [intervalIntegral.integral_of_le hT_rem.le, intervalIntegral.integral_of_le hT_rem.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp hreactForm_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp
          ((hL2sq_int.const_mul _).add (hH1sq_int.const_mul _))) hreact_ae
    rwa [intervalIntegral.integral_add (hL2sq_int.const_mul _) (hH1sq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have hcomb_diss : endemicLyapunovV r u t - endemicLyapunovV r u s ≤
      -(endemicGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hd := r.d_pos
    have hg1 : -2 * r.d * (∫ τ in (0 : ℝ)..T_rem, gradForm τ) ≤
        -2 * r.d * endemicCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
      have hm := mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ 2 * r.d); linarith
    have hH1_term : (-2 * r.d * endemicCMin r + endemicGammaDiss r / 2) *
        ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [show endemicGammaDiss r ≤ 2 * r.d * endemicCMin r from
          (by rw [endemicGammaDiss]; exact min_le_right _ _)])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [H1sq]; positivity)
    have hL2_term : (-endemicAlphaDiss r + endemicGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ ≤
        -(endemicGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ :=
      mul_le_mul_of_nonneg_right
        (by linarith [show endemicGammaDiss r ≤ endemicAlphaDiss r from
          (by rw [endemicGammaDiss]; exact min_le_left _ _)])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [L2sq]; positivity)
    linarith [hV_eq_diff, hg1, hreact_int_le, hH1_term, hL2_term]
  have hV_int_le : ∫ τ in s..t, endemicLyapunovV r u τ ≤
      endemicCMax r * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hshift : ∫ τ in s..t, endemicLyapunovV r u τ =
        ∫ τ in (0 : ℝ)..T_rem, endemicLyapunovV r u (s + τ) := by
      have := intervalIntegral.integral_comp_add_left (endemicLyapunovV r u) s (a := 0) (b := T_rem)
      simpa only [add_zero, hs_add] using this.symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    have hV_shift_int : IntervalIntegrable (fun τ ↦ endemicLyapunovV r u (s + τ)) volume 0 T_rem :=
      (hV_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ s + τ; linarith [hτ.1])).intervalIntegrable_of_Icc hT_rem.le
    exact intervalIntegral.integral_mono_on hT_rem.le hV_shift_int (hL2sq_int.const_mul _)
      fun τ hτ ↦ (hV_bounds (s + τ) (by linarith [hτ.1])).2
  have hm := mul_le_mul_of_nonneg_left hV_int_le hk_diss_pos.le
  have hkc : endemicKDiss r * endemicCMax r = endemicGammaDiss r / 2 := by
    rw [endemicKDiss]; field_simp [hc_max_pos.ne']
  rw [← mul_assoc, hkc] at hm; linarith

private lemma endemic_damped_bound {α M δ : ℝ} (hδ : 0 ≤ δ) {w₀_norm wt_norm : ℝ}
    (hw₀_nn : 0 ≤ w₀_norm) (hw₀ : w₀_norm < δ)
    (hbd : wt_norm ^ 2 ≤ w₀_norm ^ 2 + α⁻¹ ^ 2 * (M * δ) ^ 2) (hwnn : 0 ≤ wt_norm) :
    wt_norm ≤ Real.sqrt (1 + α⁻¹ ^ 2 * M ^ 2) * δ := by
  have h2 : w₀_norm ^ 2 + α⁻¹ ^ 2 * (M * δ) ^ 2 ≤
      (Real.sqrt (1 + α⁻¹ ^ 2 * M ^ 2) * δ) ^ 2 := by
    calc w₀_norm ^ 2 + α⁻¹ ^ 2 * (M * δ) ^ 2
        ≤ δ ^ 2 + α⁻¹ ^ 2 * (M * δ) ^ 2 := add_le_add_left (pow_le_pow_left₀ hw₀_nn hw₀.le 2) _
      _ = (1 + α⁻¹ ^ 2 * M ^ 2) * δ ^ 2 := by ring
      _ = (Real.sqrt (1 + α⁻¹ ^ 2 * M ^ 2) * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← Real.sqrt_sq hwnn]
  exact (Real.sqrt_le_sqrt (hbd.trans h2)).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ))

private lemma endemic_l2_bound_and_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    ∃ (δ₀ C_unif : ℝ), 0 < δ₀ ∧ 0 < C_unif ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2) (u : Fin 4 → ℝ → W1p volume 𝒰 2),
          (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
          h2EquilibriumDist 𝒰 h𝒰.isBounded 4 ψ₀ (endemicEquilibrium r) < δ →
          IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
            (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
          (∀ t : ℝ, 0 ≤ t →
            l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t))
              (endemicEquilibrium r) ≤ C_unif * δ) ∧
          Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
            (fun i ↦ W1p.value (u i t)) (endemicEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨C_H2, hCH2_pos, hSob⟩ := exists_ae_abs_le_of_wkp_two_dim2 h𝒰
  obtain ⟨C_tri, hC_tri, hTri⟩ := exists_trilinear_l2_w1p_dim2 h𝒰
  obtain ⟨hc_min_pos, hc_max_pos, _, _, _, _, hk_diss_pos⟩ := endemic_constants_pos r hR0 hC_tri
  let C_sc : ℝ := Real.sqrt (2 * endemicCMax r / endemicCMin r)
  have hC_sc_pos : 0 < C_sc := Real.sqrt_pos.mpr (by positivity)
  let C₂ : ℝ := Real.sqrt (1 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * (r.σ * C_sc) ^ 2)
  let C₃ : ℝ := Real.sqrt (1 + r.η₄⁻¹ ^ 2 * (r.γ₁ * C_sc + r.γ₂ * C₂) ^ 2)
  let C_unif : ℝ := Real.sqrt (C_sc ^ 2 + C₂ ^ 2 + C₃ ^ 2)
  let δ₀ : ℝ := Real.sqrt (endemicTrapB r C_tri / (2 * endemicCMax r))
  refine ⟨δ₀, C_unif, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    fun {δ} hδ_pos hδ_le ψ₀ u _ hdist hu ↦ ?_⟩
  obtain ⟨_, hl2_init, _⟩ := initial_linfty_and_l2_of_h2EquilibriumDist_lt h𝒰 hCH2_pos hSob hdist
  obtain ⟨hV_bounds, hV_cont, hdiss_below⟩ :=
    endemic_sc_energy_dissipation h𝒰 r hR0 hC_tri hTri hu
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (endemicEquilibrium r i)
  let w0 : Fin 4 → W1p volume 𝒰 2 :=
    fun i ↦ Wkp.firstOrder 1 (ψ₀ i) - W1p.const (endemicEquilibrium r i)
  have hu0_init : ∀ i : Fin 4, u i 0 = Wkp.firstOrder 1 (ψ₀ i) := fun i ↦ by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hw0_norm : ∀ i, ‖W1p.value (w0 i)‖ < δ := fun i ↦ hl2_init i
  have hV0_le : endemicLyapunovV r u 0 < 2 * endemicCMax r * δ ^ 2 := by
    have hsq : ∀ i : Fin 4, ‖W1p.value (w i 0)‖ ^ 2 < δ ^ 2 := fun i ↦ by
      have hw_eq0 : w i 0 = w0 i := by dsimp only [w, w0]; rw [hu0_init i]
      rw [hw_eq0]
      exact pow_lt_pow_left₀ (hw0_norm i) (norm_nonneg _) two_ne_zero
    calc endemicLyapunovV r u 0
        ≤ endemicCMax r * (‖W1p.value (w 0 0)‖ ^ 2 + ‖W1p.value (w 1 0)‖ ^ 2) :=
          (hV_bounds 0 le_rfl).2
      _ < endemicCMax r * (δ ^ 2 + δ ^ 2) :=
          mul_lt_mul_of_pos_left (add_lt_add (hsq 0) (hsq 1)) hc_max_pos
      _ = 2 * endemicCMax r * δ ^ 2 := by ring
  have hV0_lt_B : endemicLyapunovV r u 0 < endemicTrapB r C_tri := by
    have hδ_sq : δ ^ 2 ≤ endemicTrapB r C_tri / (2 * endemicCMax r) := by
      have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le 2; rwa [Real.sq_sqrt (by positivity)] at h1
    linarith [(le_div_iff₀' (by positivity : 0 < 2 * endemicCMax r)).mp hδ_sq]
  obtain ⟨_, hV_le_V0, hV_tend⟩ := forall_lt_of_dissipative_below hk_diss_pos hV0_lt_B
    (fun t ht ↦ le_trans (mul_nonneg hc_min_pos.le (by positivity)) (hV_bounds t ht).1)
    hV_cont hdiss_below
  have hsc_unif : ∀ t : ℝ, 0 ≤ t →
      ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 ≤ C_sc ^ 2 * δ ^ 2 := fun t ht ↦ by
    have hCsc_sq : C_sc ^ 2 = 2 * endemicCMax r / endemicCMin r := Real.sq_sqrt (by positivity)
    have hdiv := (le_div_iff₀' hc_min_pos).mpr
      ((hV_bounds t ht).1.trans ((hV_le_V0 t ht).trans hV0_le.le))
    exact hdiv.trans_eq (by rw [hCsc_sq]; ring)
  have hu1_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (w 1 t)‖ ≤ C_sc * δ := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC_sc_pos.le hδ_pos.le)]
    exact Real.sqrt_le_sqrt (by linarith [hsc_unif t ht, sq_nonneg ‖W1p.value (w 0 t)‖])
  have hsc_sq_tend : Tendsto (fun t ↦ ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hV_tend.const_mul (endemicCMin r)⁻¹)
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have h1 := (hV_bounds t ht).1; rwa [← le_div_iff₀' hc_min_pos, div_eq_inv_mul] at h1)
  have hu1_tend : Tendsto (fun t ↦ ‖W1p.value (w 1 t)‖) atTop (𝓝 0) := by
    have hsq1 : Tendsto (fun t ↦ ‖W1p.value (w 1 t)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsc_sq_tend
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hsq1).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  let g₂ : ℝ → SpatialL2 𝒰 := fun s ↦ r.σ • W1p.value (w 1 s)
  have hg₂_bd : ∀ s : ℝ, 0 ≤ s → ‖g₂ s‖ ≤ r.σ * C_sc * δ := fun s hs ↦ by
    rw [show ‖g₂ s‖ = r.σ * ‖W1p.value (w 1 s)‖ by
      rw [norm_smul, Real.norm_of_nonneg r.σ_pos.le], mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu1_unif s hs) r.σ_pos.le
  have hg₂_tend : Tendsto (fun t ↦ ‖g₂ t‖) atTop (𝓝 0) := by
    simpa only [g₂, norm_smul, Real.norm_of_nonneg r.σ_pos.le, mul_zero] using
      hu1_tend.const_mul r.σ
  have h32_pos : 0 < r.η₃ + r.γ₂ := by linarith [r.η₃_pos, r.γ₂_pos]
  have hsol₂_pair : ∀ b : ℝ, 0 < b → MemLp g₂ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 2)
        (fun s ↦ r.d⁻¹ • (-((r.η₃ + r.γ₂) • W1p.value (w 2 s)) + g₂ s)) (w 2) w' :=
    fun b hb ↦ damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 2 (endemicEquilibrium r 2)
      (r.η₃ + r.γ₂) g₂ hb (by
        filter_upwards with s
        filter_upwards [Lp.coeFn_smul r.σ (W1p.value (w 1 s)),
          w1p_val_sub_const_ae (u 1 s) (endemicEquilibrium r 1)] with x hsm hw1x
        change (g₂ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul, hw1x, schrReaction_two, endemicEquilibrium_two,
          endemicEquilibrium_one]
        have h32 : r.η₃ + r.γ₂ ≠ 0 := h32_pos.ne'; field_simp; ring)
  obtain ⟨hw2_bd, hw2_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos h32_pos
    (mul_nonneg (mul_nonneg r.σ_pos.le hC_sc_pos.le) hδ_pos.le)
    (fun b hb ↦ (hsol₂_pair b hb).2) (fun b hb ↦ (hsol₂_pair b hb).1) hg₂_bd hg₂_tend
  have hu2_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (w 2 t)‖ ≤ C₂ * δ := fun t ht ↦
    endemic_damped_bound hδ_pos.le (norm_nonneg _) (hw0_norm 2) (hw2_bd t ht) (norm_nonneg _)
  let g₃ : ℝ → SpatialL2 𝒰 := fun s ↦ r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 2 s)
  have hg₃_bd : ∀ s : ℝ, 0 ≤ s → ‖g₃ s‖ ≤ (r.γ₁ * C_sc + r.γ₂ * C₂) * δ := fun s hs ↦
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg r.γ₁_pos.le, Real.norm_of_nonneg r.γ₂_pos.le]
      nlinarith [hu1_unif s hs, hu2_unif s hs, r.γ₁_pos.le, r.γ₂_pos.le])
  have hg₃_tend : Tendsto (fun t ↦ ‖g₃ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hu1_tend.const_mul r.γ₁).add (hw2_tend.const_mul r.γ₂))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg r.γ₁_pos.le,
          Real.norm_of_nonneg r.γ₂_pos.le]))
  have hsol₃_pair : ∀ b : ℝ, 0 < b → MemLp g₃ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 3)
        (fun s ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (w 3 s)) + g₃ s)) (w 3) w' := fun b hb ↦
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 3 (endemicEquilibrium r 3) r.η₄ g₃ hb (by
      filter_upwards with s
      filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s)) (r.γ₂ • W1p.value (w 2 s)),
        Lp.coeFn_smul r.γ₁ (W1p.value (w 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 2 s)),
        w1p_val_sub_const_ae (u 1 s) (endemicEquilibrium r 1),
        w1p_val_sub_const_ae (u 2 s) (endemicEquilibrium r 2)] with x ha3 hsm1 hsm2 hw1x hw2x
      change (g₃ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at ha3
      rw [ha3, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hw1x, hw2x, schrReaction_three, endemicEquilibrium_three, endemicEquilibrium_two,
        endemicEquilibrium_one]
      have hη₄ : r.η₄ ≠ 0 := r.η₄_pos.ne'; have h32 : r.η₃ + r.γ₂ ≠ 0 := h32_pos.ne'
      field_simp; ring)
  have hC3_nn : 0 ≤ r.γ₁ * C_sc + r.γ₂ * C₂ := by
    have hγ₁ := r.γ₁_pos.le; have hγ₂ := r.γ₂_pos.le; have hC2' : 0 ≤ C₂ := Real.sqrt_nonneg _
    positivity
  obtain ⟨hw3_bd, hw3_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₄_pos
    (mul_nonneg hC3_nn hδ_pos.le)
    (fun b hb ↦ (hsol₃_pair b hb).2) (fun b hb ↦ (hsol₃_pair b hb).1) hg₃_bd hg₃_tend
  have hdist_eq : ∀ t : ℝ,
      l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t)) (endemicEquilibrium r) =
        Real.sqrt (∑ i : Fin 4, ‖W1p.value (w i t)‖ ^ 2) := fun t ↦ by
    rw [l2EquilibriumDist_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]; rw [w1p_value_sub_const_eq]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hdist_eq t, Fin.sum_univ_four]
    have h01 := hsc_unif t ht
    have h2 : ‖W1p.value (w 2 t)‖ ^ 2 ≤ C₂ ^ 2 * δ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hu2_unif t ht) 2).trans_eq (by ring)
    have h3 : ‖W1p.value (w 3 t)‖ ^ 2 ≤ C₃ ^ 2 * δ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (endemic_damped_bound hδ_pos.le (norm_nonneg _)
        (hw0_norm 3) (hw3_bd t ht) (norm_nonneg _)) 2).trans_eq (by ring)
    have hCunif_sq : C_unif ^ 2 = C_sc ^ 2 + C₂ ^ 2 + C₃ ^ 2 := Real.sq_sqrt (by positivity)
    have hsum_le : ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 +
        ‖W1p.value (w 2 t)‖ ^ 2 + ‖W1p.value (w 3 t)‖ ^ 2 ≤ (C_unif * δ) ^ 2 := by
      calc _ ≤ (C_sc ^ 2 + C₂ ^ 2 + C₃ ^ 2) * δ ^ 2 := by linarith
        _ = (C_unif * δ) ^ 2 := by rw [← hCunif_sq]; ring
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le))
  · simp_rw [hdist_eq, Fin.sum_univ_four]
    have hsum_tend : Tendsto (fun t ↦ ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 +
        ‖W1p.value (w 2 t)‖ ^ 2 + ‖W1p.value (w 3 t)‖ ^ 2) atTop (𝓝 0) := by
      rw [← show ((0 : ℝ) + 0 ^ 2 + 0 ^ 2 : ℝ) = 0 by norm_num]
      simpa only [add_assoc] using (hsc_sq_tend.add (hw2_tend.pow 2)).add (hw3_tend.pow 2)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_tend

/-- Supercritical `(L²(𝒰))⁴` Lyapunov stability of the endemic equilibrium `E*` when `1 < R₀`. -/
theorem isLyapunovStableL2_endemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (endemicEquilibrium r) := by
  obtain ⟨δ₀, C_unif, hδ₀, hC, hspec⟩ := endemic_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLyapunovStableL2_iff]
  intro ε hε
  let δ : ℝ := min δ₀ (ε / (2 * C_unif))
  refine ⟨δ, lt_min hδ₀ (div_pos hε (by positivity)), fun ψ₀ u hψ₀ hdist hu t ht ↦ ?_⟩
  have h1 := (hspec (lt_min hδ₀ (div_pos hε (by positivity))) (min_le_left _ _)
    ψ₀ u hψ₀ hdist hu).1 t ht
  have h2 : C_unif * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
    (by field_simp [hC.ne'])
  linarith

/-- Supercritical `(L²(𝒰))⁴` local asymptotic stability of the endemic equilibrium `E*` when
`1 < R₀`. -/
theorem isLocallyAsymptoticallyStableL2_endemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (endemicEquilibrium r) := by
  obtain ⟨δ₀, _, hδ₀, _, hspec⟩ := endemic_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLocallyAsymptoticallyStableL2_iff]
  exact ⟨isLyapunovStableL2_endemic_of_one_lt h𝒰 r hR0, δ₀, hδ₀,
    fun ψ₀ u hψ₀ hdist hu ↦ (hspec hδ₀ le_rfl ψ₀ u hψ₀ hdist hu).2⟩

/-- **Theorem 3 (Local stability dichotomy in `(L²(𝒰))⁴`)**: on any smooth bounded connected planar
domain `𝒰 ⊂ ℝ²`:
- If `R₀ < 1`, the drug-free equilibrium `E_f` is locally asymptotically stable in `(L²(𝒰))⁴`.
- If `1 < R₀`, `E_f` is neither Lyapunov nor locally asymptotically stable in `(L²(𝒰))⁴`, while the
  endemic equilibrium `E*` is locally asymptotically stable in `(L²(𝒰))⁴`. -/
theorem schr_local_stability_theorem
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) :
    (basicReproductionNumber r < 1 →
      IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r)) ∧
    (1 < basicReproductionNumber r →
      ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (drugFreeEquilibrium r) ∧
      ¬ IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r) ∧
      IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (endemicEquilibrium r)) :=
  ⟨fun hR0 ↦ isLocallyAsymptoticallyStableL2_drugFree_of_lt_one h𝒰.isSmoothBoundedDomain r hR0,
    fun hR0 ↦ ⟨not_isLyapunovStableL2_drugFree_of_one_lt h𝒰 r hR0,
      not_isLocallyAsymptoticallyStableL2_drugFree_of_one_lt h𝒰 r hR0,
      isLocallyAsymptoticallyStableL2_endemic_of_one_lt h𝒰.isSmoothBoundedDomain r hR0⟩⟩

end Papers.arxiv_2405_15532

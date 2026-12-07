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

public import Papers.arxiv_2405_15532.ParabolicDissipation
public import Papers.arxiv_2405_15532.SpectralLinearization
public import Papers.arxiv_2405_15532.WellPosedness

import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subcritical Local `L²` Stability of the Drug-Free Equilibrium (Theorem 3, Part A)

This module formalizes Part A of Section 5 (Theorem 3) of `arXiv:2405.15532v1` under standard Lean
axioms: whenever `basicReproductionNumber r < 1` on a smooth bounded planar domain `𝒰 ⊂ ℝ²`,
the drug-free equilibrium `E_f = (Λ / η₁, 0, 0, 0)` is Lyapunov stable and locally asymptotically
stable in `(L²(𝒰))⁴` with respect to `(L²(𝒰))⁴` perturbations of non-negative `(H²(𝒰))⁴` initial
data.

## Main declarations

- `Papers.arxiv_2405_15532.isLyapunovStableL2_drugFree_of_lt_one`: subcritical `(L²(𝒰))⁴`
  Lyapunov stability of `drugFreeEquilibrium r` when `basicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.isLocallyAsymptoticallyStableL2_drugFree_of_lt_one`: subcritical
  `(L²(𝒰))⁴` local asymptotic stability of `drugFreeEquilibrium r` when
  `basicReproductionNumber r < 1`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 5 (Theorem 3, drug-free equilibrium `E_f` when
  `R₀ < 1`).

## Formalization notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Part A: Subcritical Stability of `E_f` (`R₀ < 1`) -/

private lemma df_w1p_val_sub_const_ae {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private noncomputable def dfSWeight (r : EpidemicRates) : ℝ :=
  r.η₁ * ((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)) /
    (r.β * (r.Λ / r.η₁)) ^ 2

private noncomputable def dfAlphaC (r : EpidemicRates) : ℝ :=
  (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)

private noncomputable def dfAlphaDiss (r : EpidemicRates) : ℝ :=
  min (dfSWeight r * r.η₁) (dfAlphaC r)

private noncomputable def dfCMin (r : EpidemicRates) : ℝ := min (dfSWeight r) 1
private noncomputable def dfCMax (r : EpidemicRates) : ℝ := max (dfSWeight r) 1

private noncomputable def dfGammaDiss (r : EpidemicRates) : ℝ :=
  min (dfAlphaDiss r) (2 * r.d * dfCMin r)

private noncomputable def dfTrapB (r : EpidemicRates) (C_tri : ℝ) : ℝ :=
  dfCMin r * (dfGammaDiss r / (2 * (2 * r.β * C_tri + 1))) ^ 2

private noncomputable def dfKDiss (r : EpidemicRates) : ℝ :=
  dfGammaDiss r / (2 * dfCMax r)

private noncomputable def dfLyapunovV {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) (u : Fin 4 → ℝ → W1p volume 𝒰 2) (t : ℝ) : ℝ :=
  dfSWeight r * ‖W1p.value (u 0 t - W1p.const (r.Λ / r.η₁))‖ ^ 2 + ‖W1p.value (u 1 t)‖ ^ 2

private lemma df_constants_pos (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    0 < dfSWeight r ∧ 0 < dfAlphaC r ∧ 0 < dfAlphaDiss r ∧
      0 < dfCMin r ∧ 0 < dfCMax r ∧ 0 < dfGammaDiss r := by
  have ha : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have h1R0 : 0 < 1 - basicReproductionNumber r := sub_pos.mpr hR0
  have hS : 0 < dfSWeight r := by
    dsimp only [dfSWeight]
    have hη₁ := r.η₁_pos; have hβ := r.β_pos; have hΛ := r.Λ_pos
    positivity
  have hαC : 0 < dfAlphaC r := mul_pos ha h1R0
  have hαd : 0 < dfAlphaDiss r := lt_min (mul_pos hS r.η₁_pos) hαC
  have hcmin : 0 < dfCMin r := lt_min hS zero_lt_one
  have hcmax : 0 < dfCMax r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hγ : 0 < dfGammaDiss r := lt_min hαd (by positivity [r.d_pos])
  exact ⟨hS, hαC, hαd, hcmin, hcmax, hγ⟩

private lemma df_pointwise_reaction_ineq (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1)
    (y : Fin 4 → ℝ) (hy1 : 0 ≤ y 1) :
    let s := y 0 - r.Λ / r.η₁
    let c := y 1
    2 * dfSWeight r * s * schrReaction r y 0 + 2 * c * schrReaction r y 1 ≤
      -dfAlphaDiss r * (s ^ 2 + c ^ 2) + 2 * r.β * s * c * c := by
  intro s c
  have hS := (df_constants_pos r hR0).1
  have hη₁ := r.η₁_pos; have hβ := r.β_pos; have hΛ := r.Λ_pos
  have ha : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  let bS : ℝ := r.β * (r.Λ / r.η₁)
  have halphaC_eq : r.η₂ + r.σ + r.γ₁ - bS = dfAlphaC r := by
    rw [dfAlphaC, basicReproductionNumber_def]; dsimp only [bS]
    field_simp [hη₁.ne', ha.ne']
  have hweight_sq : dfSWeight r * bS ^ 2 = r.η₁ * dfAlphaC r := by
    rw [dfSWeight, dfAlphaC]; dsimp only [bS]
    have hbS_ne : (r.β * (r.Λ / r.η₁)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    field_simp [hbS_ne]
  have hid : 2 * dfSWeight r * s * schrReaction r y 0 + 2 * c * schrReaction r y 1 =
      -(dfSWeight r * r.η₁) * s ^ 2 - dfAlphaC r * c ^ 2 -
        dfSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 -
        2 * dfSWeight r * r.β * s ^ 2 * c + 2 * r.β * s * c * c := by
    have hs_eq : y 0 = r.Λ / r.η₁ + s := by dsimp only [s]; ring
    have hc_eq : y 1 = c := rfl
    rw [schrReaction_zero, schrReaction_one, hs_eq, hc_eq]
    have hstep1 : r.Λ - r.β * (r.Λ / r.η₁ + s) * c - r.η₁ * (r.Λ / r.η₁ + s) =
        -r.η₁ * s - bS * c - r.β * s * c := by
      dsimp only [bS]; field_simp [hη₁.ne']; ring
    have hstep2 : r.β * (r.Λ / r.η₁ + s) * c - (r.η₂ + r.σ + r.γ₁) * c =
        -dfAlphaC r * c + r.β * s * c := by
      rw [← halphaC_eq]; dsimp only [bS]; ring
    rw [hstep1, hstep2]
    have hquad : dfSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 =
        dfSWeight r * r.η₁ * s ^ 2 + 2 * dfSWeight r * bS * s * c +
          r.η₁⁻¹ * (dfSWeight r * bS ^ 2) * c ^ 2 := by
      field_simp [hη₁.ne']; ring
    have hcancel_eta : r.η₁⁻¹ * (r.η₁ * dfAlphaC r) = dfAlphaC r := by
      field_simp [hη₁.ne']
    rw [hquad, hweight_sq, hcancel_eta]
    ring
  have hsq1 : 0 ≤ dfSWeight r * r.η₁ * (s + (bS / r.η₁) * c) ^ 2 := by positivity
  have hcub_nn : 0 ≤ 2 * dfSWeight r * r.β * s ^ 2 * c := by
    exact mul_nonneg (by positivity) hy1
  have hmin1 : dfAlphaDiss r ≤ dfSWeight r * r.η₁ := min_le_left _ _
  have hmin2 : dfAlphaDiss r ≤ dfAlphaC r := min_le_right _ _
  nlinarith [sq_nonneg s, sq_nonneg c]

private lemma df_reactForm_pointwise_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1)
    {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    (u_val : Fin 4 → W1p volume 𝒰 2) (hf0 hf1 : SpatialL2 𝒰)
    (hnn1 : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (W1p.value (u_val 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hF0 : (hf0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ schrReaction r (fun j ↦ W1p.value (u_val j) x) 0)
    (hF1 : (hf1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ schrReaction r (fun j ↦ W1p.value (u_val j) x) 1)
    (hV_le : dfCMin r * (‖W1p.value (u_val 0 - W1p.const (r.Λ / r.η₁))‖ ^ 2 +
      ‖W1p.value (u_val 1)‖ ^ 2) ≤ dfTrapB r C_tri) :
    let w0 := u_val 0 - W1p.const (r.Λ / r.η₁)
    let w1 := u_val 1
    2 * dfSWeight r * ⟪hf0, W1p.value w0⟫_ℝ + 2 * ⟪hf1, W1p.value w1⟫_ℝ ≤
      -dfAlphaDiss r * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2) +
        (dfGammaDiss r / 2) * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 +
          (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2)) := by
  intro w0 w1
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨hS, _, _, hcmin, _, hγ⟩ := df_constants_pos r hR0
  have hinner : ∀ (f v : SpatialL2 𝒰), ⟪f, v⟫_ℝ = ∫ x in ↑𝒰, f x * v x := fun f v ↦
    (L2.inner_def f v).trans (integral_congr_ae (.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm]))
  have hint : ∀ (f v : SpatialL2 𝒰), Integrable (fun x ↦ f x * v x) μ :=
    fun f v ↦ (Lp.memLp f).integrable_mul (Lp.memLp v)
  have hsum_eq : 2 * dfSWeight r * ⟪hf0, W1p.value w0⟫_ℝ + 2 * ⟪hf1, W1p.value w1⟫_ℝ =
      ∫ x in ↑𝒰, (2 * dfSWeight r * W1p.value w0 x * schrReaction r
          (fun j ↦ W1p.value (u_val j) x) 0 +
        2 * W1p.value w1 x * schrReaction r (fun j ↦ W1p.value (u_val j) x) 1) := by
    have hi0 := ((hint hf0 (W1p.value w0)).const_mul (2 * dfSWeight r))
    have hi1 := ((hint hf1 (W1p.value w1)).const_mul 2)
    have hsplit : ∫ x in ↑𝒰, (2 * dfSWeight r * (hf0 x * W1p.value w0 x) +
        2 * (hf1 x * W1p.value w1 x)) =
        2 * dfSWeight r * ⟪hf0, W1p.value w0⟫_ℝ + 2 * ⟪hf1, W1p.value w1⟫_ℝ := by
      rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul]
      dsimp only [μ]; rw [hinner, hinner]
    rw [← hsplit]
    exact integral_congr_ae ((hF0.and hF1).mono fun x ⟨hx0, hx1⟩ ↦ by
      dsimp only at hx0 hx1 ⊢; rw [hx0, hx1]; ring)
  have hnl_ae :
      (fun x ↦ 2 * dfSWeight r * W1p.value w0 x * schrReaction r
          (fun j ↦ W1p.value (u_val j) x) 0 +
        2 * W1p.value w1 x * schrReaction r (fun j ↦ W1p.value (u_val j) x) 1) ≤ᵐ[μ]
      fun x ↦ -dfAlphaDiss r * (W1p.value w0 x ^ 2 + W1p.value w1 x ^ 2) +
        2 * r.β * (W1p.value w0 x * W1p.value w1 x * W1p.value w1 x) := by
    filter_upwards [df_w1p_val_sub_const_ae (u_val 0) (r.Λ / r.η₁), hnn1] with x hw0x hx1
    have hpt := df_pointwise_reaction_ineq r hR0 (fun j ↦ W1p.value (u_val j) x) hx1
    dsimp only at hpt
    rw [← hw0x] at hpt
    exact hpt.trans_eq (by ring)
  obtain ⟨habs_int, htri_bd⟩ := hTri (W1p.value w0) w1 w1
  have hβ := r.β_pos
  have hprod_int : Integrable
      (fun x ↦ W1p.value w0 x * W1p.value w1 x * W1p.value w1 x) μ :=
    (habs_int.mono' (((Lp.memLp (W1p.value w0)).aestronglyMeasurable.mul
      (Lp.memLp (W1p.value w1)).aestronglyMeasurable).mul
      (Lp.memLp (W1p.value w1)).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, le_refl])).congr
      (.of_forall fun x ↦ by simp only [Pi.mul_apply])
  have hcub_int : Integrable
      (fun x ↦ 2 * r.β * (W1p.value w0 x * W1p.value w1 x * W1p.value w1 x)) μ :=
    hprod_int.const_mul (2 * r.β)
  have hquad_int : Integrable
      (fun x ↦ -dfAlphaDiss r * (W1p.value w0 x ^ 2 + W1p.value w1 x ^ 2)) μ :=
    (((Lp.memLp (W1p.value w0)).integrable_sq).add
      ((Lp.memLp (W1p.value w1)).integrable_sq)).const_mul _
  have hreact_int : Integrable
      (fun x ↦ 2 * dfSWeight r * W1p.value w0 x * schrReaction r
          (fun j ↦ W1p.value (u_val j) x) 0 +
        2 * W1p.value w1 x * schrReaction r (fun j ↦ W1p.value (u_val j) x) 1) μ := by
    have hf0_i := (hint hf0 (W1p.value w0)).const_mul (2 * dfSWeight r)
    have hf1_i := (hint hf1 (W1p.value w1)).const_mul 2
    exact (hf0_i.add hf1_i).congr ((hF0.and hF1).mono fun x ⟨hx0, hx1⟩ ↦ by
      dsimp only [Pi.add_apply] at hx0 hx1 ⊢; rw [hx0, hx1]; ring)
  have hint_le : 2 * dfSWeight r * ⟪hf0, W1p.value w0⟫_ℝ + 2 * ⟪hf1, W1p.value w1⟫_ℝ ≤
      -dfAlphaDiss r * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2) +
        2 * r.β * C_tri * ‖W1p.value w0‖ * ‖w1‖ ^ 2 := by
    rw [hsum_eq]
    refine (integral_mono_ae hreact_int (hquad_int.add hcub_int) hnl_ae).trans ?_
    simp_rw [Pi.add_apply]
    rw [integral_add hquad_int hcub_int, integral_const_mul,
      integral_add ((Lp.memLp _).integrable_sq) ((Lp.memLp _).integrable_sq),
      W1p.integral_value_sq_eq_norm_value_sq, W1p.integral_value_sq_eq_norm_value_sq]
    have hcub_step : ∫ x in ↑𝒰, 2 * r.β * (W1p.value w0 x * W1p.value w1 x * W1p.value w1 x) ≤
        2 * r.β * C_tri * ‖W1p.value w0‖ * ‖w1‖ ^ 2 := by
      rw [integral_const_mul]
      calc 2 * r.β * ∫ x in ↑𝒰, W1p.value w0 x * W1p.value w1 x * W1p.value w1 x
          ≤ 2 * r.β * ∫ x in ↑𝒰, |W1p.value w0 x * W1p.value w1 x * W1p.value w1 x| :=
            mul_le_mul_of_nonneg_left
              (integral_mono hprod_int habs_int fun _ ↦ le_abs_self _)
              (by positivity)
        _ ≤ 2 * r.β * (C_tri * ‖W1p.value w0‖ * ‖w1‖ * ‖w1‖) :=
            mul_le_mul_of_nonneg_left htri_bd (by positivity)
        _ = 2 * r.β * C_tri * ‖W1p.value w0‖ * ‖w1‖ ^ 2 := by ring
    linarith
  have hnorm0_sq : ‖W1p.value w0‖ ^ 2 ≤ dfTrapB r C_tri / dfCMin r := by
    have hdiv := (le_div_iff₀' hcmin).mpr hV_le
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hdiv
  have hnorm0_le : ‖W1p.value w0‖ ≤ dfGammaDiss r / (2 * (2 * r.β * C_tri + 1)) := by
    have hsq_eq : dfTrapB r C_tri / dfCMin r =
        (dfGammaDiss r / (2 * (2 * r.β * C_tri + 1))) ^ 2 := by
      rw [dfTrapB]; field_simp [hcmin.ne']
    rw [hsq_eq] at hnorm0_sq
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hnorm0_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hsmall : 2 * r.β * C_tri * ‖W1p.value w0‖ ≤ dfGammaDiss r / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm0_le (by positivity : 0 ≤ 2 * r.β * C_tri)
    have hle1 : (2 * r.β * C_tri) / (2 * r.β * C_tri + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc 2 * r.β * C_tri * ‖W1p.value w0‖
        ≤ 2 * r.β * C_tri * (dfGammaDiss r / (2 * (2 * r.β * C_tri + 1))) := hmul
      _ = ((2 * r.β * C_tri) / (2 * r.β * C_tri + 1)) * (dfGammaDiss r / 2) := by
        field_simp [(by positivity : 2 * r.β * C_tri + 1 ≠ 0)]
      _ ≤ 1 * (dfGammaDiss r / 2) :=
        mul_le_mul_of_nonneg_right hle1 (div_nonneg hγ.le zero_le_two)
      _ = dfGammaDiss r / 2 := one_mul _
  have hcub_le : 2 * r.β * C_tri * ‖W1p.value w0‖ * ‖w1‖ ^ 2 ≤
      (dfGammaDiss r / 2) * (‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 +
        (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2)) := by
    have h1 : ‖w1‖ ^ 2 ≤ ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hH1 : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 = ‖W1p.value w0‖ ^ 2 + ‖W1p.value w1‖ ^ 2 +
        (‖W1p.gradient w0‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2) := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring
    rw [← hH1]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsmall (by positivity))
  linarith

private lemma df_energy_dissipation
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1)
    {C_tri : ℝ} (hC_tri : 0 < C_tri)
    (hTri : ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
      Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
        (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |u x * W1p.value v x * W1p.value w x|) ≤ C_tri * ‖u‖ * ‖v‖ * ‖w‖)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (hnn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    (∀ t : ℝ, 0 ≤ t →
      dfCMin r * (‖W1p.value (u 0 t - W1p.const (r.Λ / r.η₁))‖ ^ 2 +
        ‖W1p.value (u 1 t)‖ ^ 2) ≤ dfLyapunovV r u t ∧
      dfLyapunovV r u t ≤ dfCMax r *
        (‖W1p.value (u 0 t - W1p.const (r.Λ / r.η₁))‖ ^ 2 + ‖W1p.value (u 1 t)‖ ^ 2)) ∧
    ContinuousOn (dfLyapunovV r u) (Ici 0) ∧
    (∀ T : ℝ, 0 < T → (∀ τ ∈ Icc 0 T, dfLyapunovV r u τ ≤ dfTrapB r C_tri) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        dfLyapunovV r u t - dfLyapunovV r u s ≤ -(dfKDiss r) * ∫ τ in s..t, dfLyapunovV r u τ) := by
  obtain ⟨hS, _, _, hcmin, hcmax, hγ⟩ := df_constants_pos r hR0
  have hk_diss : 0 < dfKDiss r := div_pos hγ (by positivity)
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (drugFreeEquilibrium r i)
  have hw0_eq : ∀ t : ℝ, w 0 t = u 0 t - W1p.const (r.Λ / r.η₁) := fun t ↦ by
    dsimp only [w]; rw [drugFreeEquilibrium_zero]
  have hw1_eq : ∀ t : ℝ, w 1 t = u 1 t := fun t ↦ by
    dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
  have hcmin0 : dfCMin r ≤ dfSWeight r := min_le_left _ _
  have hcmin1 : dfCMin r ≤ 1 := min_le_right _ _
  have hcmax0 : dfSWeight r ≤ dfCMax r := le_max_left _ _
  have hcmax1 : 1 ≤ dfCMax r := le_max_right _ _
  have hV_bounds : ∀ t : ℝ, 0 ≤ t →
      dfCMin r * (‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2) ≤ dfLyapunovV r u t ∧
      dfLyapunovV r u t ≤ dfCMax r * (‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2) :=
    fun t _ ↦ by
      rw [dfLyapunovV, ← hw0_eq t, ← hw1_eq t]
      exact ⟨by nlinarith [hcmin0, hcmin1,
          sq_nonneg ‖W1p.value (w 0 t)‖, sq_nonneg ‖W1p.value (w 1 t)‖],
        by nlinarith [hcmax0, hcmax1,
          sq_nonneg ‖W1p.value (w 0 t)‖, sq_nonneg ‖W1p.value (w 1 t)‖]⟩
  have hV_cont : ContinuousOn (dfLyapunovV r u) (Ici 0) := by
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
    have hc_V : ContinuousOn (dfLyapunovV r u) (Icc 0 b) := by
      have h01 : ContinuousOn (fun t ↦ dfSWeight r * ‖W1p.value (w 0 t)‖ ^ 2 +
          ‖W1p.value (w 1 t)‖ ^ 2) (Icc 0 b) :=
        (continuousOn_const.mul ((hc_val 0).norm.pow 2)).add ((hc_val 1).norm.pow 2)
      exact h01.congr fun t _ ↦ by rw [dfLyapunovV, ← hw0_eq t, ← hw1_eq t]
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ici 0] t₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact ⟨mem_Ici.mp hy2, hy1.le⟩
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ ht₀).mp
      ((hc_V.continuousWithinAt ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds)
  refine ⟨fun t ht ↦ by simpa only [hw0_eq t, hw1_eq t] using hV_bounds t ht, hV_cont, ?_⟩
  intro T _ hV_le s t hs hst _
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let T_rem : ℝ := t - s
  have hT_rem : 0 < T_rem := sub_pos.mpr hst_lt
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (schrReaction r) hu hs hT_rem
      (drugFreeEquilibrium r)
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
  have hgi : ∀ i : Fin 4, IntervalIntegrable
      (fun τ ↦ ‖W1p.gradient (w i (s + τ))‖ ^ 2) volume 0 T_rem := fun i ↦
    ((hw_grad_cont i).norm.pow 2).intervalIntegrable_of_Icc hT_rem.le
  have hfi : ∀ i : Fin 4, IntervalIntegrable
      (fun τ ↦ ⟪h_f i τ, W1p.value (w i (s + τ))⟫_ℝ) volume 0 T_rem := fun i ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mpr
      ((hh_mem i).integrable_inner ((hw_val_cont i).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2))
  let gradForm : ℝ → ℝ := fun τ ↦
    dfSWeight r * ‖W1p.gradient (w 0 (s + τ))‖ ^ 2 + ‖W1p.gradient (w 1 (s + τ))‖ ^ 2
  let reactForm : ℝ → ℝ := fun τ ↦
    2 * dfSWeight r * ⟪h_f 0 τ, W1p.value (w 0 (s + τ))⟫_ℝ +
      2 * ⟪h_f 1 τ, W1p.value (w 1 (s + τ))⟫_ℝ
  have hgradForm_int : IntervalIntegrable gradForm volume 0 T_rem :=
    ((hgi 0).const_mul _).add (hgi 1)
  have hreactForm_int : IntervalIntegrable reactForm volume 0 T_rem :=
    ((hfi 0).const_mul _).add ((hfi 1).const_mul _)
  have hV_eq_diff : dfLyapunovV r u t - dfLyapunovV r u s =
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
    have hg_split : ∫ τ in (0 : ℝ)..T_rem, gradForm τ =
        dfSWeight r * (∫ τ in (0 : ℝ)..T_rem, ‖W1p.gradient (w 0 (s + τ))‖ ^ 2) +
          ∫ τ in (0 : ℝ)..T_rem, ‖W1p.gradient (w 1 (s + τ))‖ ^ 2 := by
      rw [intervalIntegral.integral_add ((hgi 0).const_mul _) (hgi 1),
        intervalIntegral.integral_const_mul]
    have hr_split : ∫ τ in (0 : ℝ)..T_rem, reactForm τ =
        2 * dfSWeight r * (∫ τ in (0 : ℝ)..T_rem, ⟪h_f 0 τ, W1p.value (w 0 (s + τ))⟫_ℝ) +
          2 * ∫ τ in (0 : ℝ)..T_rem, ⟪h_f 1 τ, W1p.value (w 1 (s + τ))⟫_ℝ := by
      rw [intervalIntegral.integral_add ((hfi 0).const_mul _) ((hfi 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hg_split, hr_split, dfLyapunovV, dfLyapunovV, ← hw0_eq t, ← hw1_eq t,
      ← hw0_eq s, ← hw1_eq s]
    linear_combination dfSWeight r * hdiag 0 + hdiag 1
  let H1sq : ℝ → ℝ := fun τ ↦ ‖W1p.gradient (w 0 (s + τ))‖ ^ 2 + ‖W1p.gradient (w 1 (s + τ))‖ ^ 2
  let L2sq : ℝ → ℝ := fun τ ↦ ‖W1p.value (w 0 (s + τ))‖ ^ 2 + ‖W1p.value (w 1 (s + τ))‖ ^ 2
  have hH1sq_int : IntervalIntegrable H1sq volume 0 T_rem := (hgi 0).add (hgi 1)
  have hL2sq_int : IntervalIntegrable L2sq volume 0 T_rem :=
    (((hw_val_cont 0).norm.pow 2).add ((hw_val_cont 1).norm.pow 2)).intervalIntegrable_of_Icc
      hT_rem.le
  have hgrad_bd : dfCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤
      ∫ τ in (0 : ℝ)..T_rem, gradForm τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT_rem.le (hH1sq_int.const_mul _) hgradForm_int
      fun τ _ ↦ by
        dsimp only [H1sq, gradForm]
        nlinarith [hcmin0, hcmin1,
          sq_nonneg ‖W1p.gradient (w 0 (s + τ))‖, sq_nonneg ‖W1p.gradient (w 1 (s + τ))‖]
  have hreact_int_le : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤
      (-dfAlphaDiss r + dfGammaDiss r / 2) * (∫ τ in (0 : ℝ)..T_rem, L2sq τ) +
        (dfGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
    have hreact_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 T_rem), reactForm τ ≤
        (-dfAlphaDiss r + dfGammaDiss r / 2) * L2sq τ + (dfGammaDiss r / 2) * H1sq τ := by
      filter_upwards [hF_ae 0, hF_ae 1, ae_restrict_mem measurableSet_Ioo] with τ hF0 hF1 hτ_oo
      have hτ_st : s + τ ∈ Icc 0 T := ⟨by linarith [hτ_oo.1], by linarith [hτ_oo.2]⟩
      have hV_τ : dfCMin r * (‖W1p.value (u 0 (s + τ) - W1p.const (r.Λ / r.η₁))‖ ^ 2 +
          ‖W1p.value (u 1 (s + τ))‖ ^ 2) ≤ dfTrapB r C_tri := by
        rw [← hw0_eq (s + τ), ← hw1_eq (s + τ)]
        exact (hV_bounds (s + τ) hτ_st.1).1.trans (hV_le (s + τ) hτ_st)
      have hpt := df_reactForm_pointwise_le r hR0 hC_tri hTri (fun j ↦ u j (s + τ)) (h_f 0 τ)
        (h_f 1 τ) (hnn (s + τ) hτ_st.1 1) hF0 hF1 hV_τ
      dsimp only [reactForm, L2sq, H1sq]
      rw [hw0_eq (s + τ), hw1_eq (s + τ)]
      linarith [hpt]
    have hle : ∫ τ in (0 : ℝ)..T_rem, reactForm τ ≤ ∫ τ in (0 : ℝ)..T_rem,
        ((-dfAlphaDiss r + dfGammaDiss r / 2) * L2sq τ + (dfGammaDiss r / 2) * H1sq τ) := by
      rw [intervalIntegral.integral_of_le hT_rem.le, intervalIntegral.integral_of_le hT_rem.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp hreactForm_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_rem.le).mp
          ((hL2sq_int.const_mul _).add (hH1sq_int.const_mul _))) hreact_ae
    rwa [intervalIntegral.integral_add (hL2sq_int.const_mul _) (hH1sq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have hcomb_diss : dfLyapunovV r u t - dfLyapunovV r u s ≤
      -(dfGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hd := r.d_pos
    have hg1 : -2 * r.d * (∫ τ in (0 : ℝ)..T_rem, gradForm τ) ≤
        -2 * r.d * dfCMin r * ∫ τ in (0 : ℝ)..T_rem, H1sq τ := by
      have hm := mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ 2 * r.d); linarith
    have hH1_term : (-2 * r.d * dfCMin r + dfGammaDiss r / 2) *
        ∫ τ in (0 : ℝ)..T_rem, H1sq τ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [show dfGammaDiss r ≤ 2 * r.d * dfCMin r from min_le_right _ _])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [H1sq]; positivity)
    have hL2_term : (-dfAlphaDiss r + dfGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ ≤
        -(dfGammaDiss r / 2) * ∫ τ in (0 : ℝ)..T_rem, L2sq τ :=
      mul_le_mul_of_nonneg_right
        (by linarith [show dfGammaDiss r ≤ dfAlphaDiss r from min_le_left _ _])
        (intervalIntegral.integral_nonneg hT_rem.le fun τ _ ↦ by dsimp only [L2sq]; positivity)
    linarith [hV_eq_diff, hg1, hreact_int_le, hH1_term, hL2_term]
  have hV_int_le : ∫ τ in s..t, dfLyapunovV r u τ ≤
      dfCMax r * ∫ τ in (0 : ℝ)..T_rem, L2sq τ := by
    have hshift : ∫ τ in s..t, dfLyapunovV r u τ =
        ∫ τ in (0 : ℝ)..T_rem, dfLyapunovV r u (s + τ) := by
      have := intervalIntegral.integral_comp_add_left (dfLyapunovV r u) s (a := 0) (b := T_rem)
      simpa only [add_zero, hs_add] using this.symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    have hV_shift_int : IntervalIntegrable (fun τ ↦ dfLyapunovV r u (s + τ)) volume 0 T_rem :=
      (hV_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ s + τ; linarith [hτ.1])).intervalIntegrable_of_Icc hT_rem.le
    exact intervalIntegral.integral_mono_on hT_rem.le hV_shift_int (hL2sq_int.const_mul _)
      fun τ hτ ↦ (hV_bounds (s + τ) (by linarith [hτ.1])).2
  have hm := mul_le_mul_of_nonneg_left hV_int_le hk_diss.le
  have hkc : dfKDiss r * dfCMax r = dfGammaDiss r / 2 := by
    rw [dfKDiss]; field_simp [hcmax.ne']
  rw [← mul_assoc, hkc] at hm; linarith

private lemma df_damped_bound {α M δ : ℝ} (hδ : 0 ≤ δ) {w₀_norm wt_norm : ℝ}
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

private lemma drugFree_l2_bound_and_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    ∃ (δ₀ C_unif : ℝ), 0 < δ₀ ∧ 0 < C_unif ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2) (u : Fin 4 → ℝ → W1p volume 𝒰 2),
          (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
          l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ Wkp.value 2 (ψ₀ i))
            (drugFreeEquilibrium r) < δ →
          IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
            (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
          (∀ t : ℝ, 0 ≤ t →
            l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t))
              (drugFreeEquilibrium r) ≤ C_unif * δ) ∧
          Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
            (fun i ↦ W1p.value (u i t)) (drugFreeEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨C_tri, hC_tri, hTri⟩ := exists_trilinear_l2_w1p_dim2 h𝒰
  obtain ⟨_, _, _, hcmin, hcmax, hγ⟩ := df_constants_pos r hR0
  have hk_diss : 0 < dfKDiss r := div_pos hγ (by positivity)
  let C_sc : ℝ := Real.sqrt (2 * dfCMax r / dfCMin r)
  have hC_sc_pos : 0 < C_sc := Real.sqrt_pos.mpr (by positivity)
  let C₂ : ℝ := Real.sqrt (1 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * (r.σ * C_sc) ^ 2)
  let C₃ : ℝ := Real.sqrt (1 + r.η₄⁻¹ ^ 2 * (r.γ₁ * C_sc + r.γ₂ * C₂) ^ 2)
  let C_unif : ℝ := Real.sqrt (C_sc ^ 2 + C₂ ^ 2 + C₃ ^ 2)
  let δ₀ : ℝ := Real.sqrt (dfTrapB r C_tri / (2 * dfCMax r))
  have htrap_pos : 0 < dfTrapB r C_tri :=
    mul_pos hcmin (pow_pos (div_pos hγ (by have hβ := r.β_pos; positivity)) 2)
  refine ⟨δ₀, C_unif, Real.sqrt_pos.mpr (div_pos htrap_pos (by positivity)),
    Real.sqrt_pos.mpr (by positivity), fun {δ} hδ_pos hδ_le ψ₀ u hψ₀ hdist hu ↦ ?_⟩
  have hl2_init := initial_l2_of_l2EquilibriumDist_lt h𝒰 hdist
  obtain ⟨_, _, hM_inv⟩ := exists_sum_bound_of_isGlobalStrongSCHRSolution r h𝒰 hψ₀
    (isGlobalStrongSCHRSolution_iff.mpr hu)
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun t ht ↦ (hM_inv t ht).1
  obtain ⟨hV_bounds, hV_cont, hdiss_below⟩ :=
    df_energy_dissipation h𝒰 r hR0 hC_tri hTri hu hnn
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (drugFreeEquilibrium r i)
  let w0 : Fin 4 → W1p volume 𝒰 2 :=
    fun i ↦ Wkp.firstOrder 1 (ψ₀ i) - W1p.const (drugFreeEquilibrium r i)
  have hw0_eq : ∀ t : ℝ, w 0 t = u 0 t - W1p.const (r.Λ / r.η₁) := fun t ↦ by
    dsimp only [w]; rw [drugFreeEquilibrium_zero]
  have hw1_eq : ∀ t : ℝ, w 1 t = u 1 t := fun t ↦ by
    dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
  have hu0_init : ∀ i : Fin 4, u i 0 = Wkp.firstOrder 1 (ψ₀ i) := fun i ↦ by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hw0_norm : ∀ i, ‖W1p.value (w0 i)‖ < δ := fun i ↦ hl2_init i
  have hV0_le : dfLyapunovV r u 0 < 2 * dfCMax r * δ ^ 2 := by
    have hsq : ∀ i : Fin 4, ‖W1p.value (w i 0)‖ ^ 2 < δ ^ 2 := fun i ↦ by
      have hw_eq0 : w i 0 = w0 i := by dsimp only [w, w0]; rw [hu0_init i]
      rw [hw_eq0]
      exact pow_lt_pow_left₀ (hw0_norm i) (norm_nonneg _) two_ne_zero
    calc dfLyapunovV r u 0
        ≤ dfCMax r * (‖W1p.value (w 0 0)‖ ^ 2 + ‖W1p.value (w 1 0)‖ ^ 2) := by
          rw [hw0_eq 0, hw1_eq 0]; exact (hV_bounds 0 le_rfl).2
      _ < dfCMax r * (δ ^ 2 + δ ^ 2) := mul_lt_mul_of_pos_left (add_lt_add (hsq 0) (hsq 1)) hcmax
      _ = 2 * dfCMax r * δ ^ 2 := by ring
  have hV0_lt_B : dfLyapunovV r u 0 < dfTrapB r C_tri := by
    have hδ_sq : δ ^ 2 ≤ dfTrapB r C_tri / (2 * dfCMax r) := by
      have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
      rwa [Real.sq_sqrt (div_pos htrap_pos (by positivity)).le] at h1
    linarith [(le_div_iff₀' (by positivity : 0 < 2 * dfCMax r)).mp hδ_sq]
  obtain ⟨_, hV_le_V0, hV_tend⟩ := forall_lt_of_dissipative_below hk_diss hV0_lt_B
    (fun t ht ↦ le_trans (mul_nonneg hcmin.le (by positivity)) (hV_bounds t ht).1)
    hV_cont hdiss_below
  have hsc_unif : ∀ t : ℝ, 0 ≤ t →
      ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 ≤ C_sc ^ 2 * δ ^ 2 := fun t ht ↦ by
    have hCsc_sq : C_sc ^ 2 = 2 * dfCMax r / dfCMin r := Real.sq_sqrt (by positivity)
    rw [hw0_eq t, hw1_eq t]
    have hdiv := (le_div_iff₀' hcmin).mpr
      ((hV_bounds t ht).1.trans ((hV_le_V0 t ht).trans hV0_le.le))
    exact hdiv.trans_eq (by rw [hCsc_sq]; ring)
  have hu1_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (w 1 t)‖ ≤ C_sc * δ := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC_sc_pos.le hδ_pos.le)]
    exact Real.sqrt_le_sqrt (by linarith [hsc_unif t ht, sq_nonneg ‖W1p.value (w 0 t)‖])
  have hsc_sq_tend : Tendsto (fun t ↦ ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hV_tend.const_mul (dfCMin r)⁻¹)
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have h1 := (hV_bounds t ht).1
        rw [← hw0_eq t, ← hw1_eq t] at h1
        rwa [← le_div_iff₀' hcmin, div_eq_inv_mul] at h1)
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
    fun b hb ↦ damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 2 (drugFreeEquilibrium r 2)
      (r.η₃ + r.γ₂) g₂ hb (by
        filter_upwards with s
        have hw1 : w 1 s = u 1 s := by
          dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
        filter_upwards [Lp.coeFn_smul r.σ (W1p.value (w 1 s))] with x hsm
        change (g₂ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul, hw1, schrReaction_two, drugFreeEquilibrium_two]
        ring)
  obtain ⟨hw2_bd, hw2_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos h32_pos
    (mul_nonneg (mul_nonneg r.σ_pos.le hC_sc_pos.le) hδ_pos.le)
    (fun b hb ↦ (hsol₂_pair b hb).2) (fun b hb ↦ (hsol₂_pair b hb).1) hg₂_bd hg₂_tend
  have hu2_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (w 2 t)‖ ≤ C₂ * δ := fun t ht ↦
    df_damped_bound hδ_pos.le (norm_nonneg _) (hw0_norm 2) (hw2_bd t ht) (norm_nonneg _)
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
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 3 (drugFreeEquilibrium r 3) r.η₄ g₃ hb (by
      filter_upwards with s
      have hw1 : w 1 s = u 1 s := by
        dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
      have hw2 : w 2 s = u 2 s := by
        dsimp only [w]; rw [drugFreeEquilibrium_two, w1p_const_zero_eq, sub_zero]
      filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s)) (r.γ₂ • W1p.value (w 2 s)),
        Lp.coeFn_smul r.γ₁ (W1p.value (w 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 2 s))]
        with x ha3 hsm1 hsm2
      change (g₃ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at ha3
      rw [ha3, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hw1, hw2, schrReaction_three, drugFreeEquilibrium_three]
      ring)
  have hC3_nn : 0 ≤ r.γ₁ * C_sc + r.γ₂ * C₂ := by
    have hγ₁ := r.γ₁_pos.le; have hγ₂ := r.γ₂_pos.le; have hC2' : 0 ≤ C₂ := Real.sqrt_nonneg _
    positivity
  obtain ⟨hw3_bd, hw3_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₄_pos
    (mul_nonneg hC3_nn hδ_pos.le)
    (fun b hb ↦ (hsol₃_pair b hb).2) (fun b hb ↦ (hsol₃_pair b hb).1) hg₃_bd hg₃_tend
  have hdist_eq : ∀ t : ℝ,
      l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t)) (drugFreeEquilibrium r) =
        Real.sqrt (∑ i : Fin 4, ‖W1p.value (w i t)‖ ^ 2) := fun t ↦ by
    rw [l2EquilibriumDist_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]; rw [w1p_value_sub_const_eq]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hdist_eq t, Fin.sum_univ_four]
    have h01 := hsc_unif t ht
    have h2 : ‖W1p.value (w 2 t)‖ ^ 2 ≤ C₂ ^ 2 * δ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hu2_unif t ht) 2).trans_eq (by ring)
    have h3 : ‖W1p.value (w 3 t)‖ ^ 2 ≤ C₃ ^ 2 * δ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (df_damped_bound hδ_pos.le (norm_nonneg _)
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

/-- Subcritical `(L²(𝒰))⁴` Lyapunov stability of the drug-free equilibrium `E_f` when `R₀ < 1`. -/
theorem isLyapunovStableL2_drugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (drugFreeEquilibrium r) := by
  obtain ⟨δ₀, C_unif, hδ₀, hC, hspec⟩ := drugFree_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLyapunovStableL2_iff]
  intro ε hε
  let δ : ℝ := min δ₀ (ε / (2 * C_unif))
  have hδ_pos : 0 < δ := lt_min hδ₀ (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun ψ₀ u hψ₀ hdist hu t ht ↦ ?_⟩
  have h1 := (hspec hδ_pos (min_le_left _ _) ψ₀ u hψ₀ hdist hu).1 t ht
  have h2 : C_unif * δ ≤ ε / 2 := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right δ₀ (ε / (2 * C_unif))) hC.le
    calc C_unif * δ ≤ C_unif * (ε / (2 * C_unif)) := hm
      _ = ε / 2 := by field_simp [hC.ne']
  linarith

/-- Subcritical `(L²(𝒰))⁴` local asymptotic stability of the drug-free equilibrium `E_f` when
`R₀ < 1`. -/
theorem isLocallyAsymptoticallyStableL2_drugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (drugFreeEquilibrium r) := by
  obtain ⟨δ₀, _, hδ₀, _, hspec⟩ := drugFree_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLocallyAsymptoticallyStableL2_iff]
  exact ⟨isLyapunovStableL2_drugFree_of_lt_one h𝒰 r hR0, δ₀, hδ₀,
    fun ψ₀ u hψ₀ hdist hu ↦ (hspec hδ₀ le_rfl ψ₀ u hψ₀ hdist hu).2⟩

end Papers.arxiv_2405_15532

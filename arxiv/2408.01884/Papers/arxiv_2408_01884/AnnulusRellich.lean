module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01884.SphericalParseval

import PaperLib.Analysis.Harmonic.Polyharmonic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Power-Weighted Rellich Inequalities on Multi-Dimensional Annuli and Limits

This module formalizes the power-weighted Rellich inequality on multi-dimensional annuli
(Theorem 4.5, `\lb{t4.5}`, eqs. `\lb{4.15}`--`\lb{4.16}`) and its limiting punctured-ball and
punctured-space cases (Remark 4.6, `\lb{r4.6}`) from Section 4 of Fritz Gesztesy and
Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type Inequalities on Finite
Intervals and Annuli* (`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».rellichBetaTilde`,
  `Papers.«arxiv-2408.01884».exists_eq_rellichBetaTilde`:
  the minimal spectral constant `min_j (rellichGamma n α + j (j + n - 2))^2` (eq. `\lb{4.16}`).
* `Papers.«arxiv-2408.01884».annulusRellichConst`,
  `Papers.«arxiv-2408.01884».annulusRellichConst_pos`:
  the annulus Rellich constant `D_{n,r₁,r₂}(γ)` (eqs. `\lb{4.15}` and `\lb{4.19}`).
* `Papers.«arxiv-2408.01884».annulusRellich_ineq_smooth`,
  `Papers.«arxiv-2408.01884».annulusRellich_ineq_smooth_rclike`:
  power-weighted Rellich inequality on `annulusSet n r₁ r₂` (`2 ≤ n`, `0 < r₁ < r₂`) for
  compactly supported `C²` functions (Theorem `\lb{t4.5}`).
* `Papers.«arxiv-2408.01884».tendsto_annulusRellichConst_atTop_right`,
  `Papers.«arxiv-2408.01884».tendsto_annulusRellichConst_nhdsGT_left`,
  `Papers.«arxiv-2408.01884».tendsto_annulusRellichConst_nhdsGT_atTop`,
  `Papers.«arxiv-2408.01884».puncturedBallRellich_ineq_smooth`,
  `Papers.«arxiv-2408.01884».spaceRellich_ineq_smooth`,
  `Papers.«arxiv-2408.01884».spaceRellich_ineq_smooth_rclike`:
  asymptotic limits as `r₁ → 0⁺` and `r₂ → ∞` and optimal Rellich inequalities on punctured balls
  `B_R(0) \ {0}` and `ℝ^n \ {0}` (Remark `\lb{r4.6}`).

## Source correspondence

Formalizes lines 1042--1092 of `main.tex` (`arXiv:2408.01884`):
* Theorem 4.5 (`\lb{t4.5}`, eqs. `\lb{4.15}`--`\lb{4.16}`): `rellichBetaTilde`,
  `annulusRellichConst`, `annulusRellich_ineq_smooth`, `annulusRellich_ineq_smooth_rclike`.
* Remark 4.6 (`\lb{r4.6}`): `tendsto_annulusRellichConst_atTop_right`,
  `tendsto_annulusRellichConst_nhdsGT_left`, `tendsto_annulusRellichConst_nhdsGT_atTop`,
  `puncturedBallRellich_ineq_smooth`, `spaceRellich_ineq_smooth`,
  `spaceRellich_ineq_smooth_rclike`.
  Note: in the displayed proof lines 1066 and 1068 of `main.tex`, `λ_j^2` is a typographical
  slip for `λ_j`; the theorem statement `\lb{4.15}`--`\lb{4.16}` and our proof use `λ_j` from
  Lemmas 4.2 and 4.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

/-! ### Minimal spectral constant `rellichBetaTilde` and annulus constant `annulusRellichConst` -/

/-- Minimal squared spectral shift `inf_j (rellichGamma n α + j (j + n - 2))^2` (eq. `\lb{4.16}`).
Attained as a minimum over `j : ℕ` (see `exists_eq_rellichBetaTilde`). -/
noncomputable def rellichBetaTilde (n : ℕ) (α : ℝ) : ℝ :=
  ⨅ j : ℕ, (rellichGamma n α + sphereLaplacePosEig n j) ^ 2

/-- Definitional unfolding of `rellichBetaTilde`. -/
theorem rellichBetaTilde_def (n : ℕ) (α : ℝ) :
    rellichBetaTilde n α = ⨅ j : ℕ, (rellichGamma n α + sphereLaplacePosEig n j) ^ 2 := by
  rw [rellichBetaTilde]

/-- `rellichBetaTilde n α` is always nonnegative. -/
theorem rellichBetaTilde_nonneg (n : ℕ) (α : ℝ) : 0 ≤ rellichBetaTilde n α := by
  rw [rellichBetaTilde_def]
  exact Real.iInf_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `rellichBetaTilde n α ≤ (rellichGamma n α + sphereLaplacePosEig n j)^2` for
every degree `j : ℕ`. -/
theorem rellichBetaTilde_le (n : ℕ) (α : ℝ) (j : ℕ) :
    rellichBetaTilde n α ≤ (rellichGamma n α + sphereLaplacePosEig n j) ^ 2 := by
  rw [rellichBetaTilde_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ j

/-- The infimum defining `rellichBetaTilde n α` is attained at some degree `j₀ : ℕ`. -/
theorem exists_eq_rellichBetaTilde (n : ℕ) (α : ℝ) :
    ∃ j₀ : ℕ, rellichBetaTilde n α = (rellichGamma n α + sphereLaplacePosEig n j₀) ^ 2 := by
  let f : ℕ → ℝ := fun j ↦ (rellichGamma n α + sphereLaplacePosEig n j) ^ 2
  let N : ℕ := Nat.ceil (2 * |rellichGamma n α| + 3)
  obtain ⟨j₀, -, hj₀_min⟩ :=
    (Finset.range (N + 1)).exists_min_image f ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have htail : ∀ j : ℕ, N < j → f 0 ≤ f j := fun j hj ↦ by
    have hjN : (2 * |rellichGamma n α| + 3 : ℝ) ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hj.le)
    have hj3 : (3 : ℝ) ≤ (j : ℝ) := by linarith [abs_nonneg (rellichGamma n α)]
    have hfac : (1 : ℝ) ≤ (j : ℝ) + (n : ℝ) - 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hlam : 2 * |rellichGamma n α| ≤ sphereLaplacePosEig n j := by
      rw [sphereLaplacePosEig_def]
      calc 2 * |rellichGamma n α| ≤ (j : ℝ) := by linarith
        _ = (j : ℝ) * 1 := (mul_one _).symm
        _ ≤ (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
    have hge : |rellichGamma n α| ≤ rellichGamma n α + sphereLaplacePosEig n j := by
      linarith [neg_abs_le (rellichGamma n α)]
    have hsq : |rellichGamma n α| ^ 2 ≤ (rellichGamma n α + sphereLaplacePosEig n j) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hge 2
    simpa [f, sq_abs] using hsq
  have hmin : ∀ j : ℕ, f j₀ ≤ f j := fun j ↦ by
    by_cases hj : j ∈ Finset.range (N + 1)
    · exact hj₀_min j hj
    · rw [Finset.mem_range, not_lt] at hj
      exact (hj₀_min 0 (Finset.mem_range.mpr (Nat.succ_pos N))).trans (htail j hj)
  refine ⟨j₀, le_antisymm (rellichBetaTilde_le n α j₀) ?_⟩
  rw [rellichBetaTilde_def]
  exact le_ciInf hmin

/-- The power-weighted annulus Rellich constant `D_{n,r₁,r₂}(γ)` (eqs. `\lb{4.15}` and
`\lb{4.19}`). -/
noncomputable def annulusRellichConst (n : ℕ) (γ r₁ r₂ : ℝ) : ℝ :=
  rellichBetaTilde n γ +
    (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * (Real.pi / Real.log (r₂ / r₁)) ^ 2 +
    (Real.pi / Real.log (r₂ / r₁)) ^ 4

/-- Definitional unfolding of `annulusRellichConst`. -/
theorem annulusRellichConst_def (n : ℕ) (γ r₁ r₂ : ℝ) :
    annulusRellichConst n γ r₁ r₂ =
      rellichBetaTilde n γ +
        (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * (Real.pi / Real.log (r₂ / r₁)) ^ 2 +
        (Real.pi / Real.log (r₂ / r₁)) ^ 4 := by
  rw [annulusRellichConst]

/-- `annulusRellichConst n γ r₁ r₂` is nonnegative for all parameters. -/
theorem annulusRellichConst_nonneg (n : ℕ) (γ r₁ r₂ : ℝ) :
    0 ≤ annulusRellichConst n γ r₁ r₂ := by
  rw [annulusRellichConst_def]
  have hβ := rellichBetaTilde_nonneg n γ
  positivity

/-- For `0 < r₁ < r₂`, `annulusRellichConst n γ r₁ r₂` is strictly positive. -/
theorem annulusRellichConst_pos {n : ℕ} {γ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    0 < annulusRellichConst n γ r₁ r₂ := by
  rw [annulusRellichConst_def]
  have hlog : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hpow4 : 0 < (Real.pi / Real.log (r₂ / r₁)) ^ 4 :=
    pow_pos (div_pos Real.pi_pos hlog) 4
  have hβ := rellichBetaTilde_nonneg n γ
  have hmid : 0 ≤ (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * (Real.pi / Real.log (r₂ / r₁)) ^ 2 :=
    by positivity
  linarith

/-! ### Theorem 4.5: Power-weighted Rellich inequality on multi-dimensional annuli -/

/-- Power-weighted Rellich inequality on `annulusSet n r₁ r₂` (`2 ≤ n`, `0 < r₁ < r₂`) for
compactly supported real-valued `C²` functions (Theorem `\lb{t4.5}`, eq. `\lb{4.15}`). -/
theorem annulusRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (_hsupp : HasCompactSupport f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    annulusRellichConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * (f x) ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ((-Δ f) x) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have h0 : 0 ∉ tsupport f := zero_notMem_tsupport_of_annulus hr₁.le hts
  have hL_parseval :=
    setIntegral_annulus_rpow_mul_sq_eq_tsum hr₁ hr₁₂ (α - 4) hf.continuous.continuousOn
  have hR_parseval :=
    setIntegral_annulus_rpow_mul_sq_eq_tsum hr₁ hr₁₂ α hf.continuous_laplacian.neg.continuousOn
  let L : ℝ := Real.pi / Real.log (r₂ / r₁)
  have hterm : ∀ p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j),
      annulusRellichConst n α r₁ r₂ *
          ∫ r in Set.Ioo r₁ r₂, r ^ (α - 4 + (n : ℝ) - 1) * (sphericalMode f p.1 p.2 r) ^ 2 ≤
        ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * (sphericalMode (-Δ f) p.1 p.2 r) ^ 2 := by
    intro p
    have hmode_cd : ContDiff ℝ 2 (sphericalMode f p.1 p.2) :=
      contDiff_sphericalMode hf h0 p.1 p.2
    have hmode_supp : HasCompactSupport (sphericalMode f p.1 p.2) :=
      hasCompactSupport_sphericalMode_of_annulus hts p.1 p.2
    have hmode_ts : tsupport (sphericalMode f p.1 p.2) ⊆ Set.Ioo r₁ r₂ :=
      tsupport_sphericalMode_subset_Ioo hts p.1 p.2
    have hrad := radialBesselOp_weighted_sq_ge hr₁ hr₁₂ α n (sphereLaplacePosEig_nonneg hn p.1)
      hmode_cd hmode_supp hmode_ts
    have hrhs_eq :
        ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) *
            (radialBesselOp n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2) r) ^ 2 =
          ∫ r in Set.Ioo r₁ r₂,
            r ^ (α + (n : ℝ) - 1) * (sphericalMode (-Δ f) p.1 p.2 r) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [sphericalMode_neg_laplacian_eq_radialBesselOp hf p.1 p.2 (hr₁.trans hr.1)]
    have hlhs_eq :
        ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 5) * (sphericalMode f p.1 p.2 r) ^ 2 =
          ∫ r in Set.Ioo r₁ r₂,
            r ^ (α - 4 + (n : ℝ) - 1) * (sphericalMode f p.1 p.2 r) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      congr 2; ring
    have hI0_nonneg :
        0 ≤ ∫ r in Set.Ioo r₁ r₂,
          r ^ (α - 4 + (n : ℝ) - 1) * (sphericalMode f p.1 p.2 r) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (hr₁.trans hr.1).le _) (sq_nonneg _)
    have hconst_le : annulusRellichConst n α r₁ r₂ ≤
        (rellichGamma n α + sphereLaplacePosEig n p.1) ^ 2 + L ^ 4 +
          (((α - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2 + 2 * sphereLaplacePosEig n p.1) * L ^ 2 := by
      have hβ := rellichBetaTilde_le n α p.1
      have hlamL : 0 ≤ 2 * sphereLaplacePosEig n p.1 * L ^ 2 :=
        mul_nonneg (mul_nonneg two_pos.le (sphereLaplacePosEig_nonneg hn p.1)) (sq_nonneg L)
      rw [annulusRellichConst_def]
      change rellichBetaTilde n α + (((α - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * L ^ 2 + L ^ 4 ≤ _
      linarith
    rw [hrhs_eq, hlhs_eq] at hrad
    exact (mul_le_mul_of_nonneg_right hconst_le hI0_nonneg).trans hrad
  have hsL : Summable (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
      annulusRellichConst n α r₁ r₂ *
        ∫ r in Set.Ioo r₁ r₂, r ^ (α - 4 + (n : ℝ) - 1) * (sphericalMode f p.1 p.2 r) ^ 2) :=
    (summable_setIntegral_Ioo_rpow_mul_sphericalMode_sq hr₁ hr₁₂ (α - 4)
      hf.continuous.continuousOn).mul_left _
  have hsR : Summable (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
      ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * (sphericalMode (-Δ f) p.1 p.2 r) ^ 2) :=
    summable_setIntegral_Ioo_rpow_mul_sphericalMode_sq hr₁ hr₁₂ α
      hf.continuous_laplacian.neg.continuousOn
  rw [hL_parseval, hR_parseval, ← tsum_mul_left]
  exact hsL.tsum_le_tsum hterm hsR

/-- Power-weighted Rellich inequality on `annulusSet n r₁ r₂` (`2 ≤ n`, `0 < r₁ < r₂`) for
compactly supported `C²` functions taking values in `[RCLike 𝕜]` (Theorem `\lb{t4.5}`). -/
theorem annulusRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    annulusRellichConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
  let fre : EuclideanSpace ℝ (Fin n) → ℝ := RCLike.reCLM (K := 𝕜) ∘ f
  let fim : EuclideanSpace ℝ (Fin n) → ℝ := RCLike.imCLM (K := 𝕜) ∘ f
  have hfre : ContDiff ℝ 2 fre := RCLike.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 2 fim := RCLike.imCLM.contDiff.comp hf
  have h1 := annulusRellich_ineq_smooth (α := α) hn hr₁ hr₁₂ hfre
    (hsupp.comp_left (map_zero RCLike.reCLM))
    ((tsupport_comp_subset (map_zero RCLike.reCLM) f).trans hts)
  have h2 := annulusRellich_ineq_smooth (α := α) hn hr₁ hr₁₂ hfim
    (hsupp.comp_left (map_zero RCLike.imCLM))
    ((tsupport_comp_subset (map_zero RCLike.imCLM) f).trans hts)
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁
  have hint_ann : ∀ (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous g →
      IntegrableOn (fun x ↦ ‖x‖ ^ β * (g x) ^ 2) (annulusSet n r₁ r₂) volume := by
    intro β g hg
    have hsub_S : annulusSet n r₁ r₂ ⊆ S := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := mem_annulusSet.mp hx
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact h1.le⟩
    have hrpow : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ β) S :=
      continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (hr₁.trans_le (by
        have h := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at h)).ne'
    exact ((hrpow.mul (hg.continuousOn.pow 2)).integrableOn_compact
      ((isCompact_closedBall 0 r₂).diff Metric.isOpen_ball)).mono_set hsub_S
  have hlap_re : ∀ x, RCLike.re ((-Δ f) x) = (-Δ fre) x := fun x ↦ by
    have h := (InnerProductSpace.iteratedLaplacian_comp_CLM_nhds (m := 1) RCLike.reCLM
      (hf.contDiffAt (x := x))).self_of_nhds
    simp only [InnerProductSpace.iteratedLaplacian_one, Function.comp_apply,
      RCLike.reCLM_apply] at h
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, ← h]
    rfl
  have hlap_im : ∀ x, RCLike.im ((-Δ f) x) = (-Δ fim) x := fun x ↦ by
    have h := (InnerProductSpace.iteratedLaplacian_comp_CLM_nhds (m := 1) RCLike.imCLM
      (hf.contDiffAt (x := x))).self_of_nhds
    simp only [InnerProductSpace.iteratedLaplacian_one, Function.comp_apply,
      RCLike.imCLM_apply] at h
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, ← h]
    rfl
  have hsplit_L :
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 =
        (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * (fre x) ^ 2) +
          ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * (fim x) ^ 2 := by
    rw [← integral_add (hint_ann (α - 4) hfre.continuous) (hint_ann (α - 4) hfim.continuous)]
    refine setIntegral_congr_fun (isOpen_annulusSet n r₁ r₂).measurableSet fun x _ ↦ ?_
    simp only [fre, fim, Function.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]
    rw [RCLike.norm_sq_eq_def, sq, sq, mul_add]
  have hsplit_R :
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 =
        (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ((-Δ fre) x) ^ 2) +
          ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ((-Δ fim) x) ^ 2 := by
    rw [← integral_add (hint_ann α hfre.continuous_laplacian.neg)
      (hint_ann α hfim.continuous_laplacian.neg)]
    refine setIntegral_congr_fun (isOpen_annulusSet n r₁ r₂).measurableSet fun x _ ↦ ?_
    rw [← hlap_re x, ← hlap_im x, RCLike.norm_sq_eq_def, sq, sq, mul_add]
  rw [hsplit_L, hsplit_R, mul_add]
  exact add_le_add h1 h2

/-! ### Remark 4.6: Limits `r₁ → 0⁺`, `r₂ → ∞` and punctured-ball / punctured-space Rellich -/

private lemma tendsto_annulusRellichConst_of_log_atTop {ι : Type*} {l : Filter ι}
    {r₁ r₂ : ι → ℝ} (n : ℕ) (γ : ℝ)
    (hlog : Filter.Tendsto (fun i ↦ Real.log (r₂ i / r₁ i)) l Filter.atTop) :
    Filter.Tendsto (fun i ↦ annulusRellichConst n γ (r₁ i) (r₂ i)) l
      (nhds (rellichBetaTilde n γ)) := by
  have hquot : Filter.Tendsto (fun i ↦ Real.pi / Real.log (r₂ i / r₁ i)) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hsq : Filter.Tendsto (fun i ↦ (Real.pi / Real.log (r₂ i / r₁ i)) ^ 2) l (nhds 0) := by
    simpa using hquot.pow 2
  have h4 : Filter.Tendsto (fun i ↦ (Real.pi / Real.log (r₂ i / r₁ i)) ^ 4) l (nhds 0) := by
    simpa using hquot.pow 4
  have hsum : Filter.Tendsto
      (fun i ↦ rellichBetaTilde n γ +
        (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * (Real.pi / Real.log (r₂ i / r₁ i)) ^ 2 +
        (Real.pi / Real.log (r₂ i / r₁ i)) ^ 4) l
      (nhds (rellichBetaTilde n γ +
        (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2) * 0 + 0)) :=
    (tendsto_const_nhds.add (hsq.const_mul (((γ - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2))).add h4
  simpa only [annulusRellichConst, mul_zero, add_zero] using hsum

/-- For fixed `r₁ > 0`, as `r₂ → ∞`, `annulusRellichConst n γ r₁ r₂ → rellichBetaTilde n γ`. -/
theorem tendsto_annulusRellichConst_atTop_right {n : ℕ} (γ : ℝ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    Filter.Tendsto (fun r₂ ↦ annulusRellichConst n γ r₁ r₂) Filter.atTop
      (nhds (rellichBetaTilde n γ)) :=
  tendsto_annulusRellichConst_of_log_atTop n γ
    (Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const hr₁ tendsto_id))

/-- For fixed `r₂ > 0`, as `r₁ → 0⁺`, `annulusRellichConst n γ r₁ r₂ → rellichBetaTilde n γ`. -/
theorem tendsto_annulusRellichConst_nhdsGT_left {n : ℕ} (γ : ℝ) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    Filter.Tendsto (fun r₁ ↦ annulusRellichConst n γ r₁ r₂) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (rellichBetaTilde n γ)) :=
  tendsto_annulusRellichConst_of_log_atTop n γ (Real.tendsto_log_atTop.comp (by
    convert Filter.Tendsto.const_mul_atTop hr₂ tendsto_inv_nhdsGT_zero using 1
    ext x
    exact div_eq_mul_inv r₂ x))

/-- Joint limit `annulusRellichConst n γ r₁ r₂ → rellichBetaTilde n γ` as `r₁ → 0⁺` and
`r₂ → ∞` (Remark `\lb{r4.6}`, eq. `\lb{4.23}`). -/
theorem tendsto_annulusRellichConst_nhdsGT_atTop (n : ℕ) (γ : ℝ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ annulusRellichConst n γ p.1 p.2)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) (nhds (rellichBetaTilde n γ)) := by
  refine tendsto_annulusRellichConst_of_log_atTop n γ (Real.tendsto_log_atTop.comp ?_)
  have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p.1)⁻¹)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_fst
  have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop := tendsto_snd
  simpa only [div_eq_mul_inv] using h2.atTop_mul_atTop₀ h1

/-- Power-weighted Rellich inequality on the punctured ball `B_R(0) \ {0}` (`2 ≤ n`, `0 < R`) for
compactly supported `C²` functions (`Remark \lb{r4.6}`). -/
theorem puncturedBallRellich_ineq_smooth {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f)
    (hts : tsupport f ⊆ Metric.ball 0 R) :
    rellichBetaTilde n α * ∫ x in Metric.ball 0 R, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 ≤
      ∫ x in Metric.ball 0 R, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r₁₀, _, hr₁₀_pos, _, hts₀⟩ := exists_tsupport_subset_annulusSet hsupp h0
  have hts_Δ : tsupport (-Δ f) ⊆ tsupport f := by
    rw [tsupport_neg]; exact TauCeti.tsupport_laplacian_subset f
  have hineq : ∀ᶠ r₁ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      annulusRellichConst n α r₁ R *
          ∫ x in Metric.ball 0 R, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 ≤
        ∫ x in Metric.ball 0 R, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁₀_pos hR)] with r₁ hr₁
    have hr₁_pos : 0 < r₁ := hr₁.1
    have hr₁R : r₁ < R := hr₁.2.trans_le (min_le_right _ _)
    have hr₁_r₁₀ : r₁ < r₁₀ := hr₁.2.trans_le (min_le_left _ _)
    have hts_ann : tsupport f ⊆ annulusSet n r₁ R := fun x hx ↦
      mem_annulusSet.mpr ⟨hr₁_r₁₀.trans (mem_annulusSet.mp (hts₀ hx)).1,
        by simpa [Metric.mem_ball, dist_zero_right] using hts hx⟩
    have hann := annulusRellich_ineq_smooth_rclike (α := α) hn hr₁_pos hr₁R hf hsupp hts_ann
    have heqL : ∫ x in annulusSet n r₁ R, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 =
        ∫ x in Metric.ball 0 R, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ R).measurableSet,
        ← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ R
      · have hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_ball, dist_zero_right]; exact (mem_annulusSet.mp hx).2
        simp [hx, hxb]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann h)
        by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R <;>
          simp [hx, hxb, hfx]
    have heqR : ∫ x in annulusSet n r₁ R, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 =
        ∫ x in Metric.ball 0 R, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ R).measurableSet,
        ← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ R
      · have hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_ball, dist_zero_right]; exact (mem_annulusSet.mp hx).2
        simp [hx, hxb]
      · have hΔfx : Δ f x = 0 :=
          neg_eq_zero.mp
            (image_eq_zero_of_notMem_tsupport (f := -Δ f) fun h ↦ hx (hts_ann (hts_Δ h)))
        by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R <;>
          simp [hx, hxb, hΔfx]
    rwa [heqL, heqR] at hann
  exact le_of_tendsto ((tendsto_annulusRellichConst_nhdsGT_left α hR).mul tendsto_const_nhds) hineq

/-- Power-weighted Rellich inequality on punctured space `ℝ^n \ {0}` (`2 ≤ n`) for compactly
supported `C²` functions (`Remark \lb{r4.6}`, eq. `\lb{4.20}` at `m = 1`). -/
theorem spaceRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    rellichBetaTilde n α * ∫ x, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
  obtain ⟨r₁₀, r₂₀, hr₁₀, hr₁₂₀, hts₀⟩ := exists_tsupport_subset_annulusSet hsupp h0
  have hts_Δ : tsupport (-Δ f) ⊆ tsupport f := by
    rw [tsupport_neg]; exact TauCeti.tsupport_laplacian_subset f
  have hR_lt : ∀ k : ℕ, (r₁₀ / ((k : ℝ) + 1)) < r₂₀ + (k : ℝ) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : r₁₀ / ((k : ℝ) + 1) ≤ r₁₀ := div_le_self hr₁₀.le hk1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hineq : ∀ k : ℕ,
      annulusRellichConst n α (r₁₀ / ((k : ℝ) + 1)) (r₂₀ + (k : ℝ)) *
          ∫ x, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 ≤
        ∫ x, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := fun k ↦ by
    let r₁ := r₁₀ / ((k : ℝ) + 1)
    let r₂ := r₂₀ + (k : ℝ)
    have hr₁_pos : 0 < r₁ := div_pos hr₁₀ (by positivity)
    have hr₁₂ : r₁ < r₂ := hR_lt k
    have hts_ann : tsupport f ⊆ annulusSet n r₁ r₂ := (hts₀.trans fun x hx ↦ by
      have h1 : r₁ ≤ r₁₀ := div_le_self hr₁₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : r₂₀ ≤ r₂ := by dsimp [r₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mem_annulusSet.mpr ⟨h1.trans_lt (mem_annulusSet.mp hx).1,
        (mem_annulusSet.mp hx).2.trans_le h2⟩)
    have hann := annulusRellich_ineq_smooth_rclike (α := α) hn hr₁_pos hr₁₂ hf hsupp hts_ann
    have heqL : ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 =
        ∫ x, ‖x‖ ^ (α - 4) * ‖f x‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ r₂
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann h)]
    have heqR : ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 =
        ∫ x, ‖x‖ ^ α * ‖(-Δ f) x‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ r₂
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann (hts_Δ h))]
    rwa [heqL, heqR] at hann
  have htend_pair : Filter.Tendsto (fun k : ℕ ↦ (r₁₀ / ((k : ℝ) + 1), r₂₀ + (k : ℝ)))
      Filter.atTop ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) := by
    refine Filter.Tendsto.prodMk ?_ ?_
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_pos hr₁₀ (by positivity)⟩
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Filter.Tendsto.add_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop
  have htend_const := (tendsto_annulusRellichConst_nhdsGT_atTop n α).comp htend_pair
  exact le_of_tendsto (htend_const.mul tendsto_const_nhds) (Filter.Eventually.of_forall hineq)

/-- Real-valued power-weighted Rellich inequality on `ℝ^n \ {0}` (`2 ≤ n`) for compactly
supported `C²` functions (`Remark \lb{r4.6}`). -/
theorem spaceRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (h0 : 0 ∉ tsupport f) :
    rellichBetaTilde n α * ∫ x, ‖x‖ ^ (α - 4) * (f x) ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ((-Δ f) x) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    spaceRellich_ineq_smooth_rclike (𝕜 := ℝ) hn α hf hsupp h0

end Papers.arxiv_2408_01884

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2411_07951.CoupledAnsatzIntegrals
public import Papers.arxiv_2411_07951.NonlinearTheory

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Reduced Energy Expansion, Non-Degenerate Minimum, and Proof of Theorem `T.mainResult2eq`

Defines the Euler–Lagrange energy functional `\mathcal{J}_\beta` and reduced energy `F_\beta`, and
proves Lemma `\ref{L.firstExpansionEnergy}`, Proposition `\ref{P.expansion2}`, Remark
`\ref{R.tstar}`, and Theorem `\ref{T.mainResult2eq}` (existence of multi-bubble blowing-up
solutions to the 2-component critical competitive system in `ℝ³`) for Fernández–Medina–Pistoia
(*Blowing-up solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.Jbeta`, `Fbeta`, `Jbeta_eq_integral`, `hasFDerivAt_Jbeta`:
  variational energy `\mathcal{J}_\beta`, reduced energy `F_\beta`, and Fréchet derivative on
  `\dot{H}^1(ℝ³) × \dot{H}^1(ℝ³)`.
* `lemma_firstExpansionEnergy`, `prop_expansion2`:
  Lemma `\ref{L.firstExpansionEnergy}` (`O(δ_β² (1 + |β|)²)`) and Proposition `\ref{P.expansion2}`
  (`O(δ_β / |log δ_β|)` asymptotic expansion of `F_\beta`).
* `c1Const_pos`, `c2Const_pos`, `tStar_pos`, `remark_tstar`:
  strict positivity of `\mathtt{c}_1, \mathtt{c}_2, t_\star` and Remark `\ref{R.tstar}` (strict
  global non-degenerate minimum of `g` at `t_\star`).
* `thm_mainResult2eq`:
  Theorem `\ref{T.mainResult2eq}` (`arXiv:2411.07951`, L614–627).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.Fbeta}`, Lemma `\ref{L.firstExpansionEnergy}` (L1230–1279):
    `Jbeta`, `Fbeta`, `lemma_firstExpansionEnergy`.
  * Proposition `\ref{P.expansion2}` (L1281–1339): `prop_expansion2`.
  * Remark `\ref{R.tstar}` & `\eqref{E.tstar}` (L1341–1352): `remark_tstar`.
  * Theorem `\ref{T.mainResult2eq}` & Section `\ref{S.proofTh21}` (L614–627, L1355–1411):
    `thm_mainResult2eq`.

## Formalization Notes

None in this module (uses the repaired projection `P_{X_k}(Z_{k,t})` from
`SymmetryAndProjections.lean`, which agrees with `Z_{k,t}` against `(d/dt)(V + ψ) ∈ X_k`; see
`README.md` (`## Formalization Notes`)).
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Variational Energy `\mathcal{J}_\beta` and `L.firstExpansionEnergy` -/

/-- Euler–Lagrange energy functional `\mathcal{J}_\beta(u, v)` on `\dot{H}^1(ℝ³) × \dot{H}^1(ℝ³)`
(`\eqref{E.Fbeta}`, L1235). -/
def Jbeta (β : ℝ) (p : DotH1 × DotH1) : ℝ :=
  (1 / 2 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) -
    (1 / 6 : ℝ) * (posPartCubeIntegral p.1 p.1 + posPartCubeIntegral p.2 p.2) -
    (β / 3) * posPartCubeIntegral p.1 p.2

/-- Unfolding lemma for `Jbeta`. -/
theorem Jbeta_def (β : ℝ) (p : DotH1 × DotH1) :
    Jbeta β p =
      (1 / 2 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) -
        (1 / 6 : ℝ) * (posPartCubeIntegral p.1 p.1 + posPartCubeIntegral p.2 p.2) -
        (β / 3) * posPartCubeIntegral p.1 p.2 := by rfl

/-- Explicit integral formula for `Jbeta β (u, v)` matching `\eqref{E.Fbeta}` (L1235). -/
theorem Jbeta_eq_integral (β : ℝ) (u v : DotH1) :
    Jbeta β (u, v) =
      (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) -
        (1 / 6 : ℝ) * ((∫ x, max (embVal u x) 0 ^ 6) + ∫ x, max (embVal v x) 0 ^ 6) -
        (β / 3) * ∫ x, max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 3 := by
  rw [Jbeta_def, posPartCubeIntegral_self, posPartCubeIntegral_self, posPartCubeIntegral_def]

/-- Reduced energy functional `F_\beta(t) = \mathcal{J}_\beta(U + φ[t], V[t] + ψ[t])`
(`\eqref{E.Fbeta}`, L1231). -/
def Fbeta (k : ℕ) (β : ℝ) (φSol ψSol : ℝ → ℝ → DotH1) (t : ℝ) : ℝ :=
  Jbeta β (U_D1p0 + φSol β t, VD1p0 k t β + ψSol β t)

/-- Unfolding lemma for `Fbeta`. -/
theorem Fbeta_def (k : ℕ) (β : ℝ) (φSol ψSol : ℝ → ℝ → DotH1) (t : ℝ) :
    Fbeta k β φSol ψSol t = Jbeta β (U_D1p0 + φSol β t, VD1p0 k t β + ψSol β t) := by rfl

/-- First partial gradient `∂₁ \mathcal{J}_\beta(u, v) = u - (-Δ)⁻¹(u₊⁵) - β (-Δ)⁻¹(u₊² v₊³)`
in `\dot{H}^1(ℝ³)`. -/
def JbetaGrad1 (β : ℝ) (u v : DotH1) : DotH1 :=
  u - posPartBilinRiesz u u - β • posPartBilinRiesz u v

/-- Second partial gradient `∂₂ \mathcal{J}_\beta(u, v) = v - (-Δ)⁻¹(v₊⁵) - β (-Δ)⁻¹(v₊² u₊³)`
in `\dot{H}^1(ℝ³)`. -/
def JbetaGrad2 (β : ℝ) (u v : DotH1) : DotH1 :=
  v - posPartBilinRiesz v v - β • posPartBilinRiesz v u

/-- Fréchet derivative of `Jbeta β` at `p = (u, v)`. -/
def JbetaDeriv (β : ℝ) (p : DotH1 × DotH1) : (DotH1 × DotH1) →L[ℝ] ℝ :=
  (innerSL ℝ (JbetaGrad1 β p.1 p.2)).comp (ContinuousLinearMap.fst ℝ DotH1 DotH1) +
    (innerSL ℝ (JbetaGrad2 β p.1 p.2)).comp (ContinuousLinearMap.snd ℝ DotH1 DotH1)

/-- Evaluation formula for `JbetaDeriv`. -/
@[simp]
theorem JbetaDeriv_apply (β : ℝ) (p q : DotH1 × DotH1) :
    JbetaDeriv β p q =
      ⟪JbetaGrad1 β p.1 p.2, q.1⟫_ℝ + ⟪JbetaGrad2 β p.1 p.2, q.2⟫_ℝ := by
  simp [JbetaDeriv]

private lemma JbetaDeriv_expand (β : ℝ) (p q : DotH1 × DotH1) :
    JbetaDeriv β p q =
      (⟪p.1, q.1⟫_ℝ - ⟪posPartBilinRiesz p.1 p.1, q.1⟫_ℝ -
        β * ⟪posPartBilinRiesz p.1 p.2, q.1⟫_ℝ) +
      (⟪p.2, q.2⟫_ℝ - ⟪posPartBilinRiesz p.2 p.2, q.2⟫_ℝ -
        β * ⟪posPartBilinRiesz p.2 p.1, q.2⟫_ℝ) := by
  rw [JbetaDeriv_apply, JbetaGrad1, JbetaGrad2,
    inner_sub_left (p.1 - posPartBilinRiesz p.1 p.1), inner_sub_left p.1,
    inner_sub_left (p.2 - posPartBilinRiesz p.2 p.2), inner_sub_left p.2,
    real_inner_smul_left, real_inner_smul_left]

/-- `HasFDerivAt` for `Jbeta β` everywhere on `DotH1 × DotH1`. -/
theorem hasFDerivAt_Jbeta (β : ℝ) (p : DotH1 × DotH1) :
    HasFDerivAt (Jbeta β) (JbetaDeriv β p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h_norm : (fun q : DotH1 × DotH1 ↦
      (1 / 2 : ℝ) * (‖(p + q).1‖ ^ 2 + ‖(p + q).2‖ ^ 2) -
        (1 / 2 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) -
        (⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ)) =o[𝓝 0] fun q ↦ q := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : DotH1 × DotH1) hε) fun q hq ↦ ?_
    have hq_lt : ‖q‖ < ε := by simpa only [mem_ball_zero_iff] using hq
    have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have hq2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have h_id : (1 / 2 : ℝ) * (‖p.1 + q.1‖ ^ 2 + ‖p.2 + q.2‖ ^ 2) -
        (1 / 2 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - (⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ) =
        (1 / 2 : ℝ) * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
      rw [norm_add_sq_real p.1 q.1, norm_add_sq_real p.2 q.2]; ring
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [h_id, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg q, norm_nonneg q.1, norm_nonneg q.2]
  have h_mix : (fun q : DotH1 × DotH1 ↦
      posPartCubeIntegral (p + q).1 (p + q).2 - posPartCubeIntegral p.1 p.2 -
        posPartCubeIntegralDeriv p q) =o[𝓝 0] fun q ↦ q :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_posPartCubeIntegral p)
  have h_d1 : (fun q : DotH1 × DotH1 ↦
      posPartCubeIntegral (p + q).1 (p + q).1 - posPartCubeIntegral p.1 p.1 -
        posPartCubeIntegralDeriv (p.1, p.1) (q.1, q.1)) =o[𝓝 0] fun q ↦ q := by
    have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_posPartCubeIntegral (p.1, p.1))
    have ht : Tendsto (fun q : DotH1 × DotH1 ↦ (q.1, q.1)) (𝓝 0) (𝓝 0) :=
      (continuous_fst.prodMk continuous_fst).tendsto' 0 0 rfl
    have hb : (fun q : DotH1 × DotH1 ↦ (q.1, q.1)) =O[𝓝 0] fun q ↦ q :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun q ↦ by
        rw [one_mul, Prod.norm_def, max_self]; exact norm_fst_le q)
    exact (h0.comp_tendsto ht).trans_isBigO hb
  have h_d2 : (fun q : DotH1 × DotH1 ↦
      posPartCubeIntegral (p + q).2 (p + q).2 - posPartCubeIntegral p.2 p.2 -
        posPartCubeIntegralDeriv (p.2, p.2) (q.2, q.2)) =o[𝓝 0] fun q ↦ q := by
    have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_posPartCubeIntegral (p.2, p.2))
    have ht : Tendsto (fun q : DotH1 × DotH1 ↦ (q.2, q.2)) (𝓝 0) (𝓝 0) :=
      (continuous_snd.prodMk continuous_snd).tendsto' 0 0 rfl
    have hb : (fun q : DotH1 × DotH1 ↦ (q.2, q.2)) =O[𝓝 0] fun q ↦ q :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun q ↦ by
        rw [one_mul, Prod.norm_def, max_self]; exact norm_snd_le q)
    exact (h0.comp_tendsto ht).trans_isBigO hb
  have h_comb := (h_norm.sub ((h_d1.add h_d2).const_mul_left (1 / 6 : ℝ))).sub
    (h_mix.const_mul_left (β / 3))
  refine h_comb.congr' (Filter.Eventually.of_forall fun q ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Pi.sub_apply, Pi.add_apply, Jbeta]
  rw [posPartCubeIntegralDeriv_apply (p.1, p.1) (q.1, q.1),
    posPartCubeIntegralDeriv_apply (p.2, p.2) (q.2, q.2),
    posPartCubeIntegralDeriv_apply p q, JbetaDeriv_expand β p q]
  dsimp only
  ring

private lemma hasDerivAt_Jbeta_line (β : ℝ) (u₀ v₀ φ ψ : DotH1) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Jbeta β (u₀ + τ • φ, v₀ + τ • ψ))
      (JbetaDeriv β (u₀ + s • φ, v₀ + s • ψ) (φ, ψ)) s := by
  let γ : ℝ → DotH1 × DotH1 := fun τ ↦ (u₀ + τ • φ, v₀ + τ • ψ)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_Jbeta β (γ s))
  have ht_smul : Tendsto (fun δ : ℝ ↦ δ • ((φ, ψ) : DotH1 × DotH1)) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul (continuous_const (y := ((φ, ψ) : DotH1 × DotH1)))).tendsto' 0 0
      (zero_smul ℝ ((φ, ψ) : DotH1 × DotH1))
  have hb : (fun δ : ℝ ↦ δ • ((φ, ψ) : DotH1 × DotH1)) =O[𝓝 0] fun δ : ℝ ↦ δ :=
    Asymptotics.IsBigO.of_bound ‖((φ, ψ) : DotH1 × DotH1)‖
      (Filter.Eventually.of_forall fun δ ↦ by rw [norm_smul, mul_comm])
  have hc := (h0.comp_tendsto ht_smul).trans_isBigO hb
  refine hc.congr' (Filter.Eventually.of_forall fun δ ↦ ?_) Filter.EventuallyEq.rfl
  have hγ_add : γ (s + δ) = γ s + δ • (φ, ψ) :=
    Prod.ext (by dsimp only [γ]; rw [add_smul, ← add_assoc]; rfl)
      (by dsimp only [γ]; rw [add_smul, ← add_assoc]; rfl)
  dsimp only [Function.comp_apply]
  rw [← hγ_add, JbetaDeriv_apply β (γ s) (δ • (φ, ψ)), JbetaDeriv_apply β (γ s) (φ, ψ),
    show (δ • ((φ, ψ) : DotH1 × DotH1)).1 = δ • φ from rfl,
    show (δ • ((φ, ψ) : DotH1 × DotH1)).2 = δ • ψ from rfl,
    real_inner_smul_right, real_inner_smul_right, smul_eq_mul]
  ring

private lemma prod_add_ge_ee {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    a₁ * b₁ + a₂ * b₂ ≤ (a₁ + a₂) * (b₁ + b₂) := by nlinarith

/-- Uniform quadratic energy perturbation bound (`\ref{L.firstExpansionEnergy}`) for any pair
`(φ, ψ)` in the `D δ_β (1 + |β|)` ball. -/
theorem abs_Jbeta_add_sub_le (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ ψ : DotH1}, ‖φ‖ + ‖ψ‖ ≤ D * deltaBeta β * (1 + |β|) →
        |Jbeta β (U_D1p0 + φ, VD1p0 k t β + ψ) - Jbeta β (U_D1p0, VD1p0 k t β)| ≤
          C * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
  obtain ⟨C_E, hCE, hE⟩ := prop_error_star k hk ha hab
  obtain ⟨C_N, hCN, hN⟩ := norm_N1Star_N2Star_sub_le k hk hD ha hab
  let K_op : ℝ := (6 + (1 + 5 * (k : ℝ) ^ 4) + C_N) * D + C_E
  refine ⟨K_op * D + 1, by dsimp only [K_op]; positivity, fun {β} hβ {t} ht {φ ψ} hbd ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  let γ : ℝ → DotH1 × DotH1 := fun s ↦ (U_D1p0 + s • φ, VD1p0 k t β + s • ψ)
  have hγ_d : ∀ s : ℝ, HasDerivAt (fun τ ↦ Jbeta β (γ τ))
      (JbetaDeriv β (γ s) (φ, ψ)) s := hasDerivAt_Jbeta_line β U_D1p0 (VD1p0 k t β) φ ψ
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ Jbeta β (γ τ))
    (fun τ ↦ JbetaDeriv β (γ τ) (φ, ψ)) zero_lt_one
    (fun τ _ ↦ (hγ_d τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hγ_d τ)
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : s ≤ 1 := hs.2.le
  have h_eq_slope : Jbeta β (U_D1p0 + φ, VD1p0 k t β + ψ) - Jbeta β (U_D1p0, VD1p0 k t β) =
      JbetaDeriv β (γ s) (φ, ψ) := by
    have hγ1 : γ 1 = (U_D1p0 + φ, VD1p0 k t β + ψ) := by
      dsimp only [γ]; rw [one_smul, one_smul]
    have hγ0 : γ 0 = (U_D1p0, VD1p0 k t β) := by
      dsimp only [γ]; rw [zero_smul, zero_smul, add_zero, add_zero]
    rw [hγ1, hγ0, sub_zero, div_one] at hslope
    exact hslope.symm
  rw [h_eq_slope, JbetaDeriv_apply]
  have hs_bd : ‖s • φ‖ + ‖s • ψ‖ ≤ D * deltaBeta β * (1 + |β|) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, ← mul_add]
    exact (mul_le_mul hs1 hbd (add_nonneg (norm_nonneg _) (norm_nonneg _))
      zero_le_one).trans_eq (one_mul _)
  have h0_bd : ‖(0 : DotH1)‖ + ‖(0 : DotH1)‖ ≤ D * deltaBeta β * (1 + |β|) := by
    simp only [norm_zero, add_zero]
    exact mul_nonneg (mul_nonneg hD.le hδ0.le) (by linarith only [abs_nonneg β])
  have hN_s : ‖N1Star k t β (s • φ) (s • ψ)‖ + ‖N2Star k t β (s • φ) (s • ψ)‖ ≤
      C_N * (D * deltaBeta β * (1 + |β|)) := by
    have h1 := hN hβ ht hs_bd h0_bd
    simp only [N1Star_zero, N2Star_zero, sub_zero] at h1
    refine h1.trans ?_
    have hdiv : C_N / |Real.log (deltaBeta β)| ≤ C_N :=
      div_le_self hCN.le (by linarith only [hlog2])
    exact mul_le_mul hdiv hs_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) hCN.le
  have hg_sum : ‖JbetaGrad1 β (γ s).1 (γ s).2‖ + ‖JbetaGrad2 β (γ s).1 (γ s).2‖ ≤
      K_op * (deltaBeta β * (1 + |β|)) := by
    dsimp only [γ]
    rw [JbetaGrad1, JbetaGrad2,
      ← L1StarDotH1_sub_E1Star_sub_N1Star k ht0 hβ (s • φ) (s • ψ),
      ← L2StarDotH1_sub_E2Star_sub_N2Star k ht0 hβ (s • φ) (s • ψ)]
    have htri1 : ‖L1StarDotH1 (s • φ) - E1Star k t β - N1Star k t β (s • φ) (s • ψ)‖ ≤
        ‖L1StarDotH1 (s • φ)‖ + ‖E1Star k t β‖ + ‖N1Star k t β (s • φ) (s • ψ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have htri2 : ‖L2StarDotH1 k t β (s • ψ) - E2Star k t β - N2Star k t β (s • φ) (s • ψ)‖ ≤
        ‖L2StarDotH1 k t β (s • ψ)‖ + ‖E2Star k t β‖ + ‖N2Star k t β (s • φ) (s • ψ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hL1 := (norm_L1StarDotH1_le (s • φ)).trans
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (norm_nonneg (s • ψ))).trans hs_bd) (by norm_num))
    have hL2 := (norm_L2StarDotH1_le k ht0 hβ (s • ψ)).trans
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (norm_nonneg (s • φ))).trans hs_bd)
        (add_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg k) 4))))
    have hE_s := hE hβ ht
    dsimp only [K_op]
    linarith only [htri1, htri2, hL1, hL2, hE_s, hN_s]
  have hcs1 := abs_real_inner_le_norm (JbetaGrad1 β (γ s).1 (γ s).2) φ
  have hcs2 := abs_real_inner_le_norm (JbetaGrad2 β (γ s).1 (γ s).2) ψ
  have h_prod := prod_add_ge_ee (norm_nonneg (JbetaGrad1 β (γ s).1 (γ s).2))
    (norm_nonneg (JbetaGrad2 β (γ s).1 (γ s).2)) (norm_nonneg φ) (norm_nonneg ψ)
  have h_step1 : |⟪JbetaGrad1 β (γ s).1 (γ s).2, φ⟫_ℝ + ⟪JbetaGrad2 β (γ s).1 (γ s).2, ψ⟫_ℝ| ≤
      ‖JbetaGrad1 β (γ s).1 (γ s).2‖ * ‖φ‖ + ‖JbetaGrad2 β (γ s).1 (γ s).2‖ * ‖ψ‖ :=
    (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
  have hK_nn : 0 ≤ K_op * (deltaBeta β * (1 + |β|)) :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hg_sum
  have h_step2 : (‖JbetaGrad1 β (γ s).1 (γ s).2‖ + ‖JbetaGrad2 β (γ s).1 (γ s).2‖) *
      (‖φ‖ + ‖ψ‖) ≤ (K_op * (deltaBeta β * (1 + |β|))) * (D * deltaBeta β * (1 + |β|)) :=
    mul_le_mul hg_sum hbd (add_nonneg (norm_nonneg _) (norm_nonneg _)) hK_nn
  have h_step3 : (K_op * (deltaBeta β * (1 + |β|))) * (D * deltaBeta β * (1 + |β|)) ≤
      (K_op * D + 1) * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
    nlinarith only [sq_nonneg (deltaBeta β * (1 + |β|))]
  exact (h_step1.trans (h_prod.trans h_step2)).trans h_step3

/-- Lemma `\ref{L.firstExpansionEnergy}` (`arXiv:2411.07951`, L1240–1249): for fixed `k ≥ 2` and
`0 < a < b`, the reduced energy `F_\beta(t) = \mathcal{J}_\beta(U + φ[t], V[t] + ψ[t])` of the
Lyapunov–Schmidt solution satisfies `F_\beta(t) = \mathcal{J}_\beta(U, V) + \theta_{1,\beta}(t)`
with `|\theta_{1,\beta}(t)| ≤ C δ_β² (1 + |β|)²` on `[a, b]`. -/
theorem lemma_firstExpansionEnergy (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol : ℝ → ℝ → ℝ) (θ1 : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ Xk k ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) = E1Star k t β + N1Star k t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - E2Star k t β -
              N2Star k t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            Fbeta k β φSol ψSol t = Jbeta β (U_D1p0, VD1p0 k t β) + θ1 β t ∧
            |θ1 β t| ≤ C * deltaBeta β ^ 2 * (1 + |β|) ^ 2) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  obtain ⟨βstar, hβstar, C_nl, hCnl, φSol, ψSol, cSol, h_nl⟩ := prop_nonlinear k hk ha hab
  obtain ⟨C_e, hCe, h_e⟩ := abs_Jbeta_add_sub_le k hk hCnl ha hab
  let C : ℝ := max C_nl C_e
  let θ1 (β t : ℝ) : ℝ := Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)
  refine ⟨βstar, hβstar, C, lt_max_of_lt_left hCnl, φSol, ψSol, cSol, θ1, fun {β} hβ_le ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβstar
  obtain ⟨hsol, _, hcd1, hcd2⟩ := h_nl hβ_le
  refine ⟨fun t ht ↦ ?_, hcd1, hcd2⟩
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hsol t ht
  have h_th := h_e hβ ht h3
  have hC1 : C_nl ≤ C := le_max_left _ _
  have hC2 : C_e ≤ C := le_max_right _ _
  have hδ_pos := deltaBeta_pos hβ
  refine ⟨h1, h2, h3.trans (by gcongr), h4, h5, by dsimp only [θ1]; ring, ?_⟩
  dsimp only [θ1, Fbeta]
  exact h_th.trans (by gcongr)

/-! ### 2. Exact Decomposition of `\mathcal{J}_\beta(U, V)` and Proposition `\ref{P.expansion2}` -/

/-- Exact identity `‖U‖_6^6 = ∫_{ℝ³} U(x)^6 dx = ‖U_D1p0‖²`. -/
theorem eLpNorm_U_six_pow_six_eq :
    (eLpNorm U 6 volume).toReal ^ 6 = ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ (6 : ℝ) := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  rw [eLpNorm_six_U_toReal, integral_U_pow_six,
    ← Real.rpow_natCast (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) 6,
    ← Real.rpow_mul hS.le]
  norm_num

/-- Strict positivity `0 < ‖U_D1p0‖`. -/
theorem norm_U_D1p0_pos : 0 < ‖U_D1p0‖ := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hsq : 0 < ‖U_D1p0‖ ^ 2 := by
    rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
    exact Real.rpow_pos_of_pos hS _
  exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq

private lemma sum_univ_eq_add_erase {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (j : α) (f : α → M) :
    (∑ i : α, f i) = f j + ∑ i ∈ Finset.univ.erase j, f i :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm

private lemma norm_sq_VD1p0_eq (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    ‖VD1p0 k t β‖ ^ 2 =
      (k : ℝ) * (∫ x, U x ^ (6 : ℝ)) +
        ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x := by
  classical
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have h_diag : ∀ j : Fin k, ⟪UtjD1p0 k t β j, UtjD1p0 k t β j⟫_ℝ = ∫ x, U x ^ (6 : ℝ) :=
    fun j ↦ by
      rw [real_inner_self_eq_norm_sq, UtjD1p0_def, norm_bubbleD1p0 htd,
        integral_U_pow_six_eq_norm_sq]
  have h_off : ∀ j i : Fin k, ⟪UtjD1p0 k t β j, UtjD1p0 k t β i⟫_ℝ =
      ∫ x, Utj k t β j x ^ 5 * Utj k t β i x := fun j i ↦ by
    rw [UtjD1p0_def, UtjD1p0_def, inner_bubbleD1p0 htd]
    refine integral_congr_ae ((embVal_bubbleD1p0_ae htd (xi k t β i)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Utj_def, Utj_def]
  rw [← real_inner_self_eq_norm_sq, VD1p0_def, sum_inner]
  have h_each : ∀ j : Fin k, ⟪UtjD1p0 k t β j, ∑ i : Fin k, UtjD1p0 k t β i⟫_ℝ =
      (∫ x, U x ^ (6 : ℝ)) +
        ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x := fun j ↦ by
    rw [inner_sum, sum_univ_eq_add_erase j, h_diag j]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ h_off j i
  simp_rw [h_each, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Lower bound `‖U_D1p0‖ ≤ ‖VD1p0 k t β‖` for `1 ≤ k`, `t > 0`, `β < -√2`. -/
theorem norm_U_D1p0_le_norm_VD1p0 {k : ℕ} (hk : 1 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) : ‖U_D1p0‖ ≤ ‖VD1p0 k t β‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_VD1p0_eq k ht hβ,
    ← integral_U_pow_six_eq_norm_sq]
  have hU6_nn : 0 ≤ ∫ x, U x ^ (6 : ℝ) := by
    rw [integral_U_pow_six_eq_norm_sq]; exact sq_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hoff_nn : 0 ≤ ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j,
      ∫ x, Utj k t β j x ^ 5 * Utj k t β i x :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun x ↦
        mul_nonneg (pow_nonneg (Utj_nonneg ht.le hβ j x) 5) (Utj_nonneg ht.le hβ i x)
  nlinarith

private lemma Jbeta_ansatz_decomp (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    Jbeta β (U_D1p0, VD1p0 k t β) =
      ((k : ℝ) + 1) / 3 * (eLpNorm U 6 volume).toReal ^ 6 -
        (1 / 2 : ℝ) *
          (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x) -
        (1 / 6 : ℝ) *
          (∫ x, (V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
            6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j,
              Utj k t β j x ^ 5 * Utj k t β i x)) -
        (β / 3) * ∫ x, U x ^ 3 * V k t β x ^ 3 := by
  classical
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have h_u6 : posPartCubeIntegral U_D1p0 U_D1p0 = ∫ x, U x ^ (6 : ℝ) := by
    rw [posPartCubeIntegral_self]
    refine integral_congr_ae (embVal_U_D1p0_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, max_eq_left (U_nonneg x), Real.rpow_ofNat]
  have h_v6 : posPartCubeIntegral (VD1p0 k t β) (VD1p0 k t β) = ∫ x, V k t β x ^ 6 := by
    rw [posPartCubeIntegral_self]
    refine integral_congr_ae ((embVal_VD1p0_ae (k := k) ht hβ).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, max_eq_left (V_nonneg ht.le hβ x)]
  have h_uv3 : posPartCubeIntegral U_D1p0 (VD1p0 k t β) = ∫ x, U x ^ 3 * V k t β x ^ 3 := by
    rw [posPartCubeIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [embVal_U_D1p0_ae, embVal_VD1p0_ae (k := k) ht hβ] with x hux hvx
    rw [hux, hvx, max_eq_left (U_nonneg x), max_eq_left (V_nonneg ht.le hβ x)]
  have h_mem6_Utj : ∀ j : Fin k, MemLp (Utj k t β j) 6 volume := fun j ↦ by
    have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) := funext (Utj_def k t β j)
    rw [this]; exact memLp_bubble htd _
  have h_mem6_V : MemLp (V k t β) 6 volume := memLp_V ht hβ
  have hi_V6 : Integrable (fun x ↦ V k t β x ^ 6) volume :=
    (integrable_six_L6 h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_V).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hi_U6_j : ∀ j : Fin k, Integrable (fun x ↦ Utj k t β j x ^ 6) volume := fun j ↦
    (integrable_six_L6 (h_mem6_Utj j) (h_mem6_Utj j) (h_mem6_Utj j)
      (h_mem6_Utj j) (h_mem6_Utj j) (h_mem6_Utj j)).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hi_U6_sum : Integrable (fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 6) volume :=
    integrable_finset_sum_fn _ fun j _ ↦ hi_U6_j j
  have hi_off_ji : ∀ j i : Fin k, Integrable (fun x ↦ Utj k t β j x ^ 5 * Utj k t β i x) volume :=
    fun j i ↦ (integrable_six_L6 (h_mem6_Utj j) (h_mem6_Utj j) (h_mem6_Utj j)
      (h_mem6_Utj j) (h_mem6_Utj j) (h_mem6_Utj i)).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hi_off_sum : Integrable
      (fun x ↦ ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x)
      volume :=
    integrable_finset_sum_fn _ fun j _ ↦ integrable_finset_sum_fn _ fun i _ ↦ hi_off_ji j i
  have h_Utj6_val : ∀ j : Fin k, (∫ x, Utj k t β j x ^ 6) = ∫ x, U x ^ (6 : ℝ) := fun j ↦ by
    have h1 : (∫ x, Utj k t β j x ^ 6) = ⟪UtjD1p0 k t β j, UtjD1p0 k t β j⟫_ℝ := by
      rw [UtjD1p0_def, inner_bubbleD1p0 htd]
      refine integral_congr_ae ((embVal_bubbleD1p0_ae htd (xi k t β j)).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, ← Utj_def]; ring
    rw [h1, real_inner_self_eq_norm_sq, UtjD1p0_def, norm_bubbleD1p0 htd,
      integral_U_pow_six_eq_norm_sq]
  have h_int_rem : (∫ x, (V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
        6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x)) =
      (∫ x, V k t β x ^ 6) - (k : ℝ) * (∫ x, U x ^ (6 : ℝ)) -
        6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x := by
    have hi_V6_sub : Integrable
        (fun x ↦ V k t β x ^ 6 - ∑ j : Fin k, Utj k t β j x ^ 6) volume :=
      hi_V6.sub hi_U6_sum
    rw [integral_sub hi_V6_sub (hi_off_sum.const_mul 6),
      integral_sub hi_V6 hi_U6_sum, integral_const_mul,
      integral_finset_sum_fn _ fun j _ ↦ hi_U6_j j,
      integral_finset_sum_fn _ fun j _ ↦ integrable_finset_sum_fn _ fun i _ ↦ hi_off_ji j i]
    simp_rw [h_Utj6_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_finset_sum_fn _ fun i _ ↦ hi_off_ji j i
  rw [Jbeta_def, ← integral_U_pow_six_eq_norm_sq, norm_sq_VD1p0_eq k ht hβ,
    h_u6, h_v6, h_uv3, eLpNorm_U_six_pow_six_eq, h_int_rem]
  ring

private lemma deltaBeta_sq_le_div_abs_log {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β ^ 2 ≤ deltaBeta β / |Real.log (deltaBeta β)| := by
  have hδ := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
  rw [le_div_iff₀ hlog_pos, sq, mul_assoc]
  refine mul_le_of_le_one_right hδ.le ?_
  have hlt := deltaBeta_lt_exp_neg_two hβ
  rw [abs_log_deltaBeta_eq_neg_log hβ, show -Real.log (deltaBeta β) = Real.log (deltaBeta β)⁻¹ by
    rw [Real.log_inv]]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
  nlinarith [mul_inv_cancel₀ hδ.ne']

private lemma deltaBeta_sq_mul_one_add_abs_sq_le {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β ^ 2 * (1 + |β|) ^ 2 ≤ 2 * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  have hδ := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
  have h1β : 1 < |β| := by
    have hrt : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [abs_of_neg (by linarith)]; linarith
  have h_1b : (1 + |β|) ^ 2 ≤ 4 * |β| ^ 2 := by nlinarith
  have h_bal : deltaBeta β ^ 2 * |β| ^ 2 = deltaBeta β / |Real.log (deltaBeta β)| ^ 2 := by
    have h1 := deltaBeta_mul_abs_eq hβ
    calc deltaBeta β ^ 2 * |β| ^ 2 = (deltaBeta β * |β|) ^ 2 := by ring
      _ = (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) ^ 2 := by rw [h1]
      _ = deltaBeta β / |Real.log (deltaBeta β)| ^ 2 := by
          rw [div_pow, Real.sq_sqrt hδ.le]
  calc deltaBeta β ^ 2 * (1 + |β|) ^ 2
      ≤ deltaBeta β ^ 2 * (4 * |β| ^ 2) :=
        mul_le_mul_of_nonneg_left h_1b (sq_nonneg _)
    _ = 4 * (deltaBeta β ^ 2 * |β| ^ 2) := by ring
    _ = 4 * (deltaBeta β / |Real.log (deltaBeta β)| ^ 2) := by rw [h_bal]
    _ = (4 / |Real.log (deltaBeta β)|) * (deltaBeta β / |Real.log (deltaBeta β)|) := by ring
    _ ≤ 2 * (deltaBeta β / |Real.log (deltaBeta β)|) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hlog_pos]; linarith

/-- Reusable expansion of `Fbeta k β φSol ψSol` for any pair `(φSol, ψSol)` satisfying the
`D δ_β (1 + |β|)` norm bound on `[a, b]` (core of Proposition `\ref{P.expansion2}`). -/
theorem abs_Fbeta_sub_main_le (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a < b) (φSol ψSol : ℝ → ℝ → DotH1)
    {β₁ : ℝ} (hβ₁ : β₁ < -Real.sqrt 2)
    (h_bd : ∀ {β : ℝ}, β ≤ β₁ → ∀ t ∈ Icc a b,
      ‖φSol β t‖ + ‖ψSol β t‖ ≤ D * deltaBeta β * (1 + |β|)) :
    ∃ βstar ≤ β₁, ∃ C > 0, ∀ {β : ℝ}, β ≤ βstar → ∀ t ∈ Icc a b,
      |Fbeta k β φSol ψSol t -
          (((k : ℝ) + 1) / 3 * (eLpNorm U 6 volume).toReal ^ 6 +
            deltaBeta β * (-c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ)))| ≤
        C * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  obtain ⟨C₁, hC₁, h_e1⟩ := abs_Jbeta_add_sub_le k hk hD ha hab
  obtain ⟨β₂, hβ₂, C₂, hC₂, h_off⟩ := half_sum_offDiag_Utj_five_mul_Utj_sub_le k hk ha hab
  obtain ⟨β₃, hβ₃, C₃, hC₃, h_rem⟩ := integral_V_pow_six_rem_le k hk ha hab
  obtain ⟨β₄, hβ₄, C₄, hC₄, h_uv⟩ :=
    neg_beta_div_three_integral_U_cubed_V_cubed_sub_le k hk ha hab
  let βstar : ℝ := min (min β₁ β₂) (min β₃ β₄)
  have hβstar_le1 : βstar ≤ β₁ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨βstar, hβstar_le1, 2 * C₁ + C₂ + C₃ / 6 + C₄ + 1, by positivity,
    fun {β} hβ_le t ht ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ_le.trans hβstar_le1) hβ₁
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hb1 : |Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)| ≤
      2 * C₁ * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    have h0 := h_e1 hβ ht (h_bd (hβ_le.trans hβstar_le1) t ht)
    have h2 := deltaBeta_sq_mul_one_add_abs_sq_le hβ
    calc |Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)|
        ≤ C₁ * (deltaBeta β ^ 2 * (1 + |β|) ^ 2) := by rw [Fbeta_def]; linarith
      _ ≤ C₁ * (2 * (deltaBeta β / |Real.log (deltaBeta β)|)) :=
          mul_le_mul_of_nonneg_left h2 hC₁.le
      _ = 2 * C₁ * (deltaBeta β / |Real.log (deltaBeta β)|) := by ring
  have hb2 : |(1 / 2 : ℝ) *
        (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x) -
      c1Const k * t * deltaBeta β| ≤
      C₂ * (deltaBeta β / |Real.log (deltaBeta β)|) :=
    (h_off (hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) ht).trans
      (mul_le_mul_of_nonneg_left (deltaBeta_sq_le_div_abs_log hβ) hC₂.le)
  have hb3 : |(1 / 6 : ℝ) *
      (∫ x, (V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
        6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x))| ≤
      (C₃ / 6) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have h0 := (h_rem (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht).trans
      (mul_le_mul_of_nonneg_left (deltaBeta_sq_le_div_abs_log hβ) hC₃.le)
    linarith
  have hb4 := h_uv (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))) ht
  have h_decomp := Jbeta_ansatz_decomp k ht0 hβ
  let A_main := ((k : ℝ) + 1) / 3 * (eLpNorm U 6 volume).toReal ^ 6
  let S_off := (1 / 2 : ℝ) *
    ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x
  let R_rem := (1 / 6 : ℝ) *
    ∫ x, (V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
      6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x)
  let I_uv := -(β / 3) * ∫ x, U x ^ 3 * V k t β x ^ 3
  have h_alg : Fbeta k β φSol ψSol t -
      (A_main + deltaBeta β * (-c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ))) =
      (Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)) -
        (S_off - c1Const k * t * deltaBeta β) - R_rem +
        (I_uv - c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ)) := by
    dsimp only [A_main, S_off, R_rem, I_uv]
    rw [h_decomp]; ring
  change |Fbeta k β φSol ψSol t -
      (A_main + deltaBeta β * (-c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ)))| ≤ _
  rw [h_alg]
  have htri : |(Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)) -
        (S_off - c1Const k * t * deltaBeta β) - R_rem +
        (I_uv - c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ))| ≤
      |Fbeta k β φSol ψSol t - Jbeta β (U_D1p0, VD1p0 k t β)| +
        |S_off - c1Const k * t * deltaBeta β| + |R_rem| +
        |I_uv - c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ)| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    exact abs_sub _ _
  refine htri.trans ?_
  have h_pos_ratio : 0 ≤ deltaBeta β / |Real.log (deltaBeta β)| := by positivity
  linarith

/-- Proposition `\ref{P.expansion2}` (`arXiv:2411.07951`, L1281–1289): asymptotic expansion
`F_\beta(t) = ((k + 1) / 3) ‖U‖_6^6 + δ_β (-c₁ t + c₂ t^{3/2}) + θ_{2,β}(t)` with
`|θ_{2,β}(t)| ≤ C δ_β / |log δ_β|` uniformly on `[a, b]`. -/
theorem prop_expansion2 (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol : ℝ → ℝ → ℝ) (θ2 : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ Xk k ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) = E1Star k t β + N1Star k t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - E2Star k t β -
              N2Star k t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            Fbeta k β φSol ψSol t =
              ((k : ℝ) + 1) / 3 * (eLpNorm U 6 volume).toReal ^ 6 +
                deltaBeta β * (-c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ)) + θ2 β t ∧
            |θ2 β t| ≤ C * (deltaBeta β / |Real.log (deltaBeta β)|)) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  obtain ⟨β₁, hβ₁, C_nl, hCnl, φSol, ψSol, cSol, h_nl⟩ := prop_nonlinear k hk ha hab
  obtain ⟨βstar, hβ_le1, C_exp, hCexp, h_exp⟩ :=
    abs_Fbeta_sub_main_le k hk hCnl ha hab φSol ψSol hβ₁
      (fun hβ t ht ↦ ((h_nl hβ).1 t ht).2.2.1)
  let C : ℝ := max C_nl C_exp
  let θ2 (β t : ℝ) : ℝ := Fbeta k β φSol ψSol t -
    (((k : ℝ) + 1) / 3 * (eLpNorm U 6 volume).toReal ^ 6 +
      deltaBeta β * (-c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ)))
  refine ⟨βstar, lt_of_le_of_lt hβ_le1 hβ₁, C, lt_max_of_lt_left hCnl,
    φSol, ψSol, cSol, θ2, fun {β} hβ_le ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ_le.trans hβ_le1) hβ₁
  obtain ⟨hsol, _, hcd1, hcd2⟩ := h_nl (hβ_le.trans hβ_le1)
  refine ⟨fun t ht ↦ ?_, hcd1, hcd2⟩
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hsol t ht
  have h_th := h_exp hβ_le t ht
  have hC1 : C_nl ≤ C := le_max_left _ _
  have hC2 : C_exp ≤ C := le_max_right _ _
  have hδ := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  refine ⟨h1, h2, h3.trans (by gcongr), h4, h5, by dsimp only [θ2]; ring, ?_⟩
  exact h_th.trans (by gcongr)

/-! ### 3. Remark `\ref{R.tstar}`: Non-Degenerate Global Minimum of `g` at `t_\star` -/

/-- Exact quadratic-cubic factorization of `gProfile k t - gProfile k (tStar k)` for `t ≥ 0`. -/
theorem gProfile_sub_tStar_eq {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    let s := Real.sqrt t
    let s₀ := Real.sqrt (tStar k)
    gProfile k t - gProfile k (tStar k) =
      (c2Const k / 2) * (s - s₀) ^ 2 * (2 * s + s₀) := by
  have hc1 := c1Const_pos hk
  have hc2 := c2Const_pos hk
  let s := Real.sqrt t
  let s₀ := Real.sqrt (tStar k)
  have hs₀_eq : s₀ = 2 * c1Const k / (3 * c2Const k) := by
    dsimp only [s₀]
    rw [tStar_def, Real.sqrt_sq (by positivity)]
  have hc1_eq : c1Const k = (3 / 2 : ℝ) * c2Const k * s₀ := by
    rw [hs₀_eq]; field_simp [hc2.ne']
  have ht_sq : t = s ^ 2 := (Real.sq_sqrt ht).symm
  have ht0_sq : tStar k = s₀ ^ 2 := (Real.sq_sqrt (tStar_pos hk).le).symm
  have hrpow : ∀ {u : ℝ}, 0 ≤ u → (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3 := fun {u} hu ↦ by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change gProfile k t - gProfile k (tStar k) = (c2Const k / 2) * (s - s₀) ^ 2 * (2 * s + s₀)
  rw [gProfile_def, gProfile_def, ht_sq, ht0_sq, hrpow (Real.sqrt_nonneg t),
    hrpow (Real.sqrt_nonneg (tStar k)), hc1_eq]
  ring

/-- Remark `\ref{R.tstar}` (`arXiv:2411.07951`, L1341–1352): for every `k ≥ 2`, `gProfile k`
attains its strict global minimum on its natural domain `[0, ∞)` at
`tStar k = (2 c₁ / (3 c₂))² > 0`, with `deriv (gProfile k) (tStar k) = 0` and
`0 < deriv (deriv (gProfile k)) (tStar k)` (hence non-degenerate and isolated). (The source
text writes `g : ℝ → ℝ` as a minor domain typo for `[0, ∞)`.) -/
theorem remark_tstar (k : ℕ) (hk : 2 ≤ k) :
    0 < tStar k ∧
    IsMinOn (gProfile k) (Set.Ici 0) (tStar k) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), t ≠ tStar k → gProfile k (tStar k) < gProfile k t) ∧
    deriv (gProfile k) (tStar k) = 0 ∧
    0 < deriv (deriv (gProfile k)) (tStar k) := by
  have hc1 := c1Const_pos hk
  have hc2 := c2Const_pos hk
  have ht0 := tStar_pos hk
  let s₀ := Real.sqrt (tStar k)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr ht0
  have hs₀_eq : s₀ = 2 * c1Const k / (3 * c2Const k) := by
    dsimp only [s₀]; rw [tStar_def, Real.sqrt_sq (by positivity)]
  have h_strict : ∀ t ∈ Set.Ici (0 : ℝ), t ≠ tStar k → gProfile k (tStar k) < gProfile k t :=
    fun t ht_nn hne ↦ by
      have hsub := gProfile_sub_tStar_eq hk ht_nn
      have hs_ne : Real.sqrt t ≠ s₀ := fun heq ↦
        hne (by rw [← Real.sq_sqrt ht_nn, ← Real.sq_sqrt ht0.le, heq])
      have hsq_pos : 0 < (Real.sqrt t - s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne)
      have hsum_pos : 0 < 2 * Real.sqrt t + s₀ := by positivity
      have hdiff_pos : 0 < gProfile k t - gProfile k (tStar k) := by
        rw [hsub]; positivity
      linarith
  have h_min : IsMinOn (gProfile k) (Set.Ici 0) (tStar k) := fun t ht_nn ↦ by
    rcases eq_or_ne t (tStar k) with rfl | hne
    · exact le_rfl
    · exact (h_strict t ht_nn hne).le
  have h_d1_on : ∀ t > 0,
      HasDerivAt (gProfile k) (-c1Const k + (3 / 2 : ℝ) * c2Const k * t ^ (1 / 2 : ℝ)) t :=
    fun t ht ↦ by
      have h1 := ((hasDerivAt_id t).const_mul (-c1Const k)).congr_deriv (mul_one (-c1Const k))
      have h2 := (Real.hasDerivAt_rpow_const (x := t) (p := (3 / 2 : ℝ))
        (Or.inl ht.ne')).const_mul (c2Const k)
      have h_fn : (fun y ↦ -c1Const k * id y) + (fun y ↦ c2Const k * y ^ (3 / 2 : ℝ)) =
          gProfile k := funext fun y ↦ by dsimp only [Pi.add_apply, id_eq]; rw [gProfile_def]
      have h_dv : -c1Const k + c2Const k * ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1)) =
          -c1Const k + (3 / 2 : ℝ) * c2Const k * t ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
      exact ((h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (congrFun h_fn.symm))).congr_deriv h_dv
  have hd1_zero : deriv (gProfile k) (tStar k) = 0 := by
    rw [(h_d1_on (tStar k) ht0).deriv]
    have h12 : (tStar k) ^ (1 / 2 : ℝ) = s₀ := (Real.sqrt_eq_rpow (tStar k)).symm
    rw [h12, hs₀_eq]
    field_simp [hc2.ne']; ring
  have hd2_pos : 0 < deriv (deriv (gProfile k)) (tStar k) := by
    have h_ev : deriv (gProfile k) =ᶠ[𝓝 (tStar k)]
        fun t ↦ -c1Const k + (3 / 2 : ℝ) * c2Const k * t ^ (1 / 2 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht0) fun t ht ↦ (h_d1_on t ht).deriv
    have hd_rhs := (((hasDerivAt_const (tStar k) (-c1Const k)).add
        ((Real.hasDerivAt_rpow_const (x := tStar k) (p := (1 / 2 : ℝ))
          (Or.inl ht0.ne')).const_mul ((3 / 2 : ℝ) * c2Const k))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)
    rw [(hd_rhs.congr_of_eventuallyEq h_ev).deriv]
    have hr_pos : 0 < (tStar k) ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos ht0 _
    positivity
  exact ⟨ht0, h_min, h_strict, hd1_zero, hd2_pos⟩

/-! ### 4. Proof of Theorem `\ref{T.mainResult2eq}` -/

/-- Asymptotic helper: if `f β / g β → c > 0` as `β → -∞`, then `f =Θ[atBot] g`. -/
theorem isTheta_atBot_of_tendsto_div_pos {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun β ↦ f β / g β) atBot (𝓝 c))
    (hg_ne : ∀ᶠ β in atBot, g β ≠ 0) :
    IsTheta atBot f g := by
  have hev := (Metric.tendsto_nhds.mp hlim) (c / 2) (by positivity)
  refine ⟨Asymptotics.IsBigO.of_bound (3 * c / 2) ?_, Asymptotics.IsBigO.of_bound (2 / c) ?_⟩
  · filter_upwards [hev, hg_ne] with β hβ hne
    rw [Real.dist_eq] at hβ
    have h_upper : |f β / g β| ≤ 3 * c / 2 := by
      have := (abs_lt.mp hβ).2; exact abs_le.mpr ⟨by linarith [ (abs_lt.mp hβ).1 ], by linarith⟩
    rw [abs_div] at h_upper
    have hg_pos : 0 < |g β| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (div_le_iff₀ hg_pos).mp h_upper
  · filter_upwards [hev, hg_ne] with β hβ hne
    rw [Real.dist_eq] at hβ
    have h_lower : c / 2 ≤ f β / g β := by linarith [(abs_lt.mp hβ).1]
    have h_abs : c / 2 ≤ |f β| / |g β| := by
      rw [← abs_div]; exact h_lower.trans (le_abs_self _)
    have hg_pos : 0 < |g β| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := (le_div_iff₀ hg_pos).mp h_abs
    calc |g β| = (2 / c) * (c / 2 * |g β|) := by field_simp [hc.ne']
      _ ≤ 2 / c * |f β| := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Asymptotic scaling helper for `\tilde{\delta}_\beta = t_\beta \delta_\beta` when
`t_\beta → t_\star > 0` as `β → -∞`. -/
theorem tendsto_tildeDelta_scaling_atBot {tFn : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht_lim : Tendsto tFn atBot (𝓝 t₀)) :
    let tildeDelta := fun β ↦ tFn β * deltaBeta β
    (∀ᶠ β in atBot, tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2)) ∧
    Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
      atBot (𝓝 (Real.sqrt t₀)) ∧
    IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
      (fun β ↦ -1 / β) := by
  let tildeDelta := fun β ↦ tFn β * deltaBeta β
  have ht_near := (Metric.tendsto_nhds.mp ht_lim) (t₀ / 2) (by positivity)
  have hδ_small := (Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot)
    (1 / ((2 * t₀ + 1) * Real.exp 1 ^ 2)) (by positivity)
  have hβ_neg_ev : ∀ᶠ β : ℝ in atBot, β < -Real.sqrt 2 :=
    eventually_lt_atBot (-Real.sqrt 2)
  have h_mem : ∀ᶠ β in atBot, tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) := by
    filter_upwards [ht_near, hδ_small, hβ_neg_ev] with β htβ hδβ hβ
    rw [Real.dist_eq] at htβ hδβ
    have ht_lo : t₀ / 2 < tFn β := by linarith [(abs_lt.mp htβ).1]
    have ht_hi : tFn β < 3 * t₀ / 2 := by linarith [(abs_lt.mp htβ).2]
    have hδ_pos := deltaBeta_pos hβ
    have hδ_hi : deltaBeta β < 1 / ((2 * t₀ + 1) * Real.exp 1 ^ 2) := by
      simpa only [sub_zero, abs_of_pos hδ_pos] using hδβ
    refine ⟨mul_pos (by linarith) hδ_pos, ?_⟩
    calc tFn β * deltaBeta β
        < (2 * t₀ + 1) * (1 / ((2 * t₀ + 1) * Real.exp 1 ^ 2)) :=
          mul_lt_mul'' (by linarith) hδ_hi (by linarith) hδ_pos.le
      _ = 1 / Real.exp 1 ^ 2 := by
          field_simp [(by positivity : 0 < 2 * t₀ + 1), (Real.exp_pos 1).ne']
  have h_ratio_eq :
      (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β)) =ᶠ[atBot]
        fun β ↦ Real.sqrt (tFn β) * (1 - Real.log (tFn β) / |Real.log (deltaBeta β)|) := by
    filter_upwards [h_mem, hβ_neg_ev] with β htd hβ
    have hδ_pos := deltaBeta_pos hβ
    have ht_pos : 0 < tFn β := pos_of_mul_pos_left htd.1 hδ_pos.le
    have htd_lt1 : tildeDelta β < 1 := by
      have he1 : 1 < Real.exp 1 ^ 2 := by
        have := Real.one_lt_exp_iff.mpr one_pos; nlinarith
      exact htd.2.trans (div_lt_one (by positivity) |>.mpr he1)
    have hlog_td : |Real.log (tildeDelta β)| =
        -Real.log (tFn β) + |Real.log (deltaBeta β)| := by
      rw [abs_of_neg (Real.log_neg htd.1 htd_lt1),
        Real.log_mul ht_pos.ne' hδ_pos.ne', abs_log_deltaBeta_eq_neg_log hβ]
      ring
    have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
    have hbal := sqrt_deltaBeta_mul_abs_log hβ
    have hβ_ne : -1 / β ≠ 0 := div_ne_zero (by norm_num) (by linarith [Real.sqrt_pos.mpr two_pos])
    dsimp only [tildeDelta] at hlog_td ⊢
    rw [Real.sqrt_mul ht_pos.le, hlog_td, ← hbal]
    have hbal_ne : Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| ≠ 0 := by
      rw [hbal]; exact hβ_ne
    field_simp [hbal_ne, hlog_pos.ne']
    ring
  have h_log_lim : Tendsto (fun β ↦ Real.log (tFn β) / |Real.log (deltaBeta β)|) atBot (𝓝 0) := by
    have h1 : Tendsto (fun β ↦ Real.log (tFn β)) atBot (𝓝 (Real.log t₀)) :=
      (Real.continuousAt_log ht₀.ne').tendsto.comp ht_lim
    have h2 : Tendsto (fun β ↦ |Real.log (deltaBeta β)|⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot
    simpa only [div_eq_mul_inv, mul_zero] using h1.mul h2
  have h_rhs_lim : Tendsto
      (fun β ↦ Real.sqrt (tFn β) * (1 - Real.log (tFn β) / |Real.log (deltaBeta β)|))
      atBot (𝓝 (Real.sqrt t₀)) := by
    have h_sq_t : Tendsto (fun β ↦ Real.sqrt (tFn β)) atBot (𝓝 (Real.sqrt t₀)) := by
      simpa only [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_lim
    have h_one_sub : Tendsto (fun β ↦ 1 - Real.log (tFn β) / |Real.log (deltaBeta β)|)
        atBot (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_log_lim
    simpa only [mul_one] using h_sq_t.mul h_one_sub
  have h_lim := h_rhs_lim.congr' h_ratio_eq.symm
  have hg_ne : ∀ᶠ β : ℝ in atBot, -1 / β ≠ 0 :=
    hβ_neg_ev.mono fun β hβ ↦ div_ne_zero (by norm_num) (by linarith [Real.sqrt_pos.mpr two_pos])
  exact ⟨h_mem, h_lim, isTheta_atBot_of_tendsto_div_pos (Real.sqrt_pos.mpr ht₀) h_lim hg_ne⟩

private lemma quadratic_lb_gProfile {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Icc (tStar k / 2) (3 * tStar k / 2)) :
    let s₀ := Real.sqrt (tStar k)
    (c2Const k / (18 * s₀)) * (t - tStar k) ^ 2 ≤ gProfile k t - gProfile k (tStar k) := by
  have hc2 := c2Const_pos hk
  have ht0 := tStar_pos hk
  let s := Real.sqrt t
  let s₀ := Real.sqrt (tStar k)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr ht0
  have ht_nn : 0 ≤ t := by linarith [ht.1]
  have hs_le : s ≤ 2 * s₀ := by
    dsimp only [s, s₀]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [ht.2])
  have h_diff_t : t - tStar k = (s - s₀) * (s + s₀) := by
    dsimp only [s, s₀]
    conv_lhs => rw [← Real.sq_sqrt ht_nn, ← Real.sq_sqrt ht0.le]
    ring
  have h_sq_t : (t - tStar k) ^ 2 ≤ 9 * s₀ ^ 2 * (s - s₀) ^ 2 := by
    rw [h_diff_t, mul_pow]
    have hsum : (s + s₀) ^ 2 ≤ 9 * s₀ ^ 2 := by
      have hs0_nn : 0 ≤ s := Real.sqrt_nonneg t
      nlinarith
    nlinarith [sq_nonneg (s - s₀)]
  have h_2s : s₀ ≤ 2 * s + s₀ := by linarith [Real.sqrt_nonneg t]
  rw [gProfile_sub_tStar_eq hk ht_nn]
  calc (c2Const k / (18 * s₀)) * (t - tStar k) ^ 2
      ≤ (c2Const k / (18 * s₀)) * (9 * s₀ ^ 2 * (s - s₀) ^ 2) :=
        mul_le_mul_of_nonneg_left h_sq_t (by positivity)
    _ = (c2Const k / 2) * (s - s₀) ^ 2 * s₀ := by field_simp [hs₀.ne']; ring
    _ ≤ (c2Const k / 2) * (s - s₀) ^ 2 * (2 * s + s₀) :=
        mul_le_mul_of_nonneg_left h_2s (by positivity)

private lemma isWeakSys2_of_isLocalMin_Fbeta {k : ℕ} (hk : 2 ≤ k) {a b β t₀ C_nl C_V C_dZ : ℝ}
    (ha : 0 < a) (hb_pos : 0 < b) (hCdZ : 0 < C_dZ) (hβ : β < -Real.sqrt 2)
    (hbδ_quarter : b * deltaBeta β < 1 / 4) (ht₀_Ioo : t₀ ∈ Ioo a b)
    {φSol ψSol : ℝ → ℝ → DotH1} {cSol : ℝ → ℝ → ℝ}
    (ht_min : IsMinOn (Fbeta k β φSol ψSol) (Icc a b) t₀)
    (hsol_X : ∀ s ∈ Icc a b, ψSol β s ∈ KktPerp k s β)
    (hφ_Xk : φSol β t₀ ∈ Xk k) (hψ_K : ψSol β t₀ ∈ KktPerp k t₀ β)
    (h_bd_t₀ : ‖φSol β t₀‖ + ‖ψSol β t₀‖ ≤ C_nl * deltaBeta β * (1 + |β|))
    (h_eq1_t₀ : L1StarDotH1 (φSol β t₀) = E1Star k t₀ β + N1Star k t₀ β (φSol β t₀) (ψSol β t₀))
    (h_eq2_t₀ : L2StarDotH1 k t₀ β (ψSol β t₀) - E2Star k t₀ β -
      N2Star k t₀ β (φSol β t₀) (ψSol β t₀) =
      cSol β t₀ • (Xk k).starProjection (ZktD1p0 k t₀ β))
    (hcd_t₀ : ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t₀)
    (h_inV_t₀ : |⟪ZktD1p0 k t₀ β, dVD1p0_dt k t₀ β⟫_ℝ -
      (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * t₀))| ≤ C_V * deltaBeta β)
    (h_dZ_t₀ : ‖dZktD1p0_dt k t₀ β‖ ≤ C_dZ)
    (h_rem_lt : C_V * deltaBeta β + C_dZ * (C_nl * deltaBeta β * (1 + |β|)) <
      (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * b)) / 2)
    (h_u_lt : C_nl * deltaBeta β * (1 + |β|) < ‖U_D1p0‖ / 2) :
    φSol β t₀ ∈ Xk k ∧ ψSol β t₀ ∈ Xk k ∧
      IsWeakSys2 β (U_D1p0 + φSol β t₀)
        ((∑ j : Fin k, bubbleD1p0 (t₀ * deltaBeta β) (xi k t₀ β j)) + ψSol β t₀) := by
  have hδ := deltaBeta_pos hβ
  have ht_Icc : t₀ ∈ Icc a b := ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
  have ht₀_pos : 0 < t₀ := ha.trans ht₀_Ioo.1
  have ht₀δ_half : t₀ * deltaBeta β < 1 / 2 :=
    ((mul_le_mul_of_nonneg_right ht_Icc.2 hδ.le).trans_lt hbδ_quarter).trans (by norm_num)
  have hcd_pair := hcd_t₀.differentiableAt one_ne_zero
  have hdφ := hcd_pair.fst.hasDerivAt
  have hdψ := hcd_pair.snd.hasDerivAt
  let dφ := deriv (φSol β) t₀
  let dψ := deriv (ψSol β) t₀
  have hdV := hasDerivAt_VD1p0 k ht₀_pos hβ ht₀δ_half
  have hd_F : HasDerivAt (Fbeta k β φSol ψSol)
      (JbetaDeriv β (U_D1p0 + φSol β t₀, VD1p0 k t₀ β + ψSol β t₀)
        (dφ, dVD1p0_dt k t₀ β + dψ)) t₀ :=
    (hasFDerivAt_Jbeta β _).comp_hasDerivAt t₀
      ((hdφ.const_add U_D1p0).prodMk (hdV.add hdψ))
  have hF_zero : JbetaDeriv β (U_D1p0 + φSol β t₀, VD1p0 k t₀ β + ψSol β t₀)
      (dφ, dVD1p0_dt k t₀ β + dψ) = 0 :=
    (ht_min.isLocalMin (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)).hasDerivAt_eq_zero hd_F
  have hg1_zero : JbetaGrad1 β (U_D1p0 + φSol β t₀) (VD1p0 k t₀ β + ψSol β t₀) = 0 := by
    rw [JbetaGrad1, ← L1StarDotH1_sub_E1Star_sub_N1Star k ht₀_pos hβ, h_eq1_t₀]
    abel
  have hg2_c : JbetaGrad2 β (U_D1p0 + φSol β t₀) (VD1p0 k t₀ β + ψSol β t₀) =
      cSol β t₀ • (Xk k).starProjection (ZktD1p0 k t₀ β) := by
    rw [JbetaGrad2, ← L2StarDotH1_sub_E2Star_sub_N2Star k ht₀_pos hβ, h_eq2_t₀]
  have hw'_Xk : dVD1p0_dt k t₀ β + dψ ∈ Xk k := by
    have h_ev_X : (fun s ↦ (Xk k).starProjection (VD1p0 k s β + ψSol β s)) =ᶠ[𝓝 t₀]
        ((fun t ↦ VD1p0 k t β) + fun x ↦ (φSol β x, ψSol β x).2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo] with s hs
      have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
      have hs_pos : 0 < s := ha.trans hs.1
      have hsδ : s * deltaBeta β ≤ 1 :=
        ((mul_le_mul_of_nonneg_right hs_Icc.2 hδ.le).trans hbδ_quarter.le).trans (by norm_num)
      have hV_X := VD1p0_mem_Xk hk hs_pos hβ hsδ
      have hψ_X := KktPerp_le_Xk k s β (hsol_X s hs_Icc)
      exact Submodule.starProjection_eq_self_iff.mpr ((Xk k).add_mem hV_X hψ_X)
    have hd_lhs : HasDerivAt (fun s ↦ (Xk k).starProjection (VD1p0 k s β + ψSol β s))
        ((Xk k).starProjection (dVD1p0_dt k t₀ β + dψ)) t₀ :=
      (Xk k).starProjection.hasFDerivAt.comp_hasDerivAt t₀ (hdV.add hdψ)
    have h_eq := hd_lhs.unique ((hdV.add hdψ).congr_of_eventuallyEq h_ev_X)
    exact Submodule.starProjection_eq_self_iff.mp h_eq
  have h_orth_proj : ⟪(Xk k).starProjection (ZktD1p0 k t₀ β), dVD1p0_dt k t₀ β + dψ⟫_ℝ =
      ⟪ZktD1p0 k t₀ β, dVD1p0_dt k t₀ β + dψ⟫_ℝ := by
    have h0 := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t₀ β)
      (dVD1p0_dt k t₀ β + dψ) hw'_Xk
    rw [inner_sub_left] at h0; linarith only [h0]
  have h_Z_dψ : ⟪ZktD1p0 k t₀ β, dψ⟫_ℝ = -⟪dZktD1p0_dt k t₀ β, ψSol β t₀⟫_ℝ := by
    have h_ev_orth : (fun s ↦ ⟪ZktD1p0 k s β, (φSol β s, ψSol β s).2⟫_ℝ) =ᶠ[𝓝 t₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo] with s hs
      have hK := hsol_X s ⟨hs.1.le, hs.2.le⟩
      rw [real_inner_comm]; exact (mem_KktPerp_iff.mp hK).2
    have hd_in := (hasDerivAt_ZktD1p0 k ht₀_pos hβ ht₀δ_half).inner ℝ hdψ
    have h_sum0 := hd_in.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h_ev_orth)
    linarith only [h_sum0]
  have h_in_pos : 0 < ⟪ZktD1p0 k t₀ β, dVD1p0_dt k t₀ β + dψ⟫_ℝ := by
    let c_main : ℝ := (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * b))
    have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
    have hc_le : c_main ≤ (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * t₀)) := by
      dsimp only [c_main]; gcongr; exact ht_Icc.2
    have h_V_lo : c_main - C_V * deltaBeta β ≤ ⟪ZktD1p0 k t₀ β, dVD1p0_dt k t₀ β⟫_ℝ := by
      have h1 := (abs_le.mp h_inV_t₀).1
      linarith only [h1, hc_le]
    have h_dZ_bd : |⟪ZktD1p0 k t₀ β, dψ⟫_ℝ| ≤ C_dZ * (C_nl * deltaBeta β * (1 + |β|)) := by
      rw [h_Z_dψ, abs_neg]
      calc |⟪dZktD1p0_dt k t₀ β, ψSol β t₀⟫_ℝ|
          ≤ ‖dZktD1p0_dt k t₀ β‖ * ‖ψSol β t₀‖ := abs_real_inner_le_norm _ _
        _ ≤ C_dZ * (C_nl * deltaBeta β * (1 + |β|)) :=
            mul_le_mul h_dZ_t₀ ((le_add_of_nonneg_left (norm_nonneg (φSol β t₀))).trans h_bd_t₀)
              (norm_nonneg _) hCdZ.le
    rw [inner_add_right]
    have hdZ_lo := (abs_le.mp h_dZ_bd).1
    dsimp only [c_main] at hc_main_pos h_V_lo
    linarith only [hc_main_pos, h_V_lo, hdZ_lo, h_rem_lt]
  have hc_zero : cSol β t₀ = 0 := by
    rw [JbetaDeriv_apply, hg1_zero, inner_zero_left, zero_add, hg2_c,
      real_inner_smul_left, h_orth_proj] at hF_zero
    exact (mul_eq_zero.mp hF_zero).resolve_right h_in_pos.ne'
  have hg2_zero : JbetaGrad2 β (U_D1p0 + φSol β t₀) (VD1p0 k t₀ β + ψSol β t₀) = 0 := by
    rw [hg2_c, hc_zero, zero_smul]
  have h_pos_sys : IsWeakSys2PosPart β (U_D1p0 + φSol β t₀) (VD1p0 k t₀ β + ψSol β t₀) := by
    let u := U_D1p0 + φSol β t₀
    let v := VD1p0 k t₀ β + ψSol β t₀
    have hu6 := memLp_posPart_six (memLp_embVal u)
    have hv6 := memLp_posPart_six (memLp_embVal v)
    have h_u5 : MemLp (fun x ↦ max (embVal u x) 0 ^ 5) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hu6 hu6 hu6 hu6 hu6).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have h_v5 : MemLp (fun x ↦ max (embVal v x) 0 ^ 5) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hv6 hv6 hv6 hv6 hv6).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have h_u2v3 : MemLp (fun x ↦ max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hu6 hu6 hv6 hv6 hv6).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have h_v2u3 : MemLp (fun x ↦ max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hv6 hv6 hu6 hu6 hu6).ae_eq (ae_of_all _ fun _ ↦ by ring)
    rw [isWeakSys2PosPart_def]
    constructor <;> intro w
    · have h0 : ⟪JbetaGrad1 β u v, w⟫_ℝ = 0 := by rw [hg1_zero, inner_zero_left]
      rw [JbetaGrad1, inner_sub_left, inner_sub_left, real_inner_smul_left,
        inner_posPartBilinRiesz_self, inner_posPartBilinRiesz,
        ← integral_const_mul, sub_sub, ← integral_add (integrable_mul_embVal h_u5 w)
          ((integrable_mul_embVal h_u2v3 w).const_mul β), sub_eq_zero] at h0
      rw [h0]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    · have h0 : ⟪JbetaGrad2 β u v, w⟫_ℝ = 0 := by rw [hg2_zero, inner_zero_left]
      rw [JbetaGrad2, inner_sub_left, inner_sub_left, real_inner_smul_left,
        inner_posPartBilinRiesz_self, inner_posPartBilinRiesz,
        ← integral_const_mul, sub_sub, ← integral_add (integrable_mul_embVal h_v5 w)
          ((integrable_mul_embVal h_v2u3 w).const_mul β), sub_eq_zero] at h0
      rw [h0]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hU_norm_pos := norm_U_D1p0_pos
  have hu_ne : U_D1p0 + φSol β t₀ ≠ 0 := by
    intro h0
    have hn : ‖U_D1p0‖ = ‖φSol β t₀‖ := by
      have : U_D1p0 = -φSol β t₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hle : ‖φSol β t₀‖ ≤ C_nl * deltaBeta β * (1 + |β|) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h_bd_t₀
    linarith only [hn, hle, h_u_lt, hU_norm_pos]
  have hv_ne : VD1p0 k t₀ β + ψSol β t₀ ≠ 0 := by
    intro h0
    have hn : ‖VD1p0 k t₀ β‖ = ‖ψSol β t₀‖ := by
      have : VD1p0 k t₀ β = -ψSol β t₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hv_ge := norm_U_D1p0_le_norm_VD1p0 (by omega : 1 ≤ k) ht₀_pos hβ
    have hle : ‖ψSol β t₀‖ ≤ C_nl * deltaBeta β * (1 + |β|) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h_bd_t₀
    linarith only [hn, hv_ge, hle, h_u_lt, hU_norm_pos]
  have hV_sum : VD1p0 k t₀ β = ∑ j : Fin k, bubbleD1p0 (t₀ * deltaBeta β) (xi k t₀ β j) := by
    rw [VD1p0_def]; exact Finset.sum_congr rfl fun j _ ↦ UtjD1p0_def k t₀ β j
  rw [← hV_sum]
  exact ⟨hφ_Xk, KktPerp_le_Xk k t₀ β hψ_K, isWeakSys2_of_posPart h_pos_sys hu_ne hv_ne⟩

/-- Theorem `\ref{T.mainResult2eq}` (`arXiv:2411.07951`, L614–627): for any fixed integer `k ≥ 2`,
there exists `βstar < -√2` such that for every `β ≤ βstar`, the 2-component critical competitive
system `\eqref{E.system2eq}` admits a finite-energy weak solution `(u_β, v_β)` of the form
`u_β = U + φ_β`, `v_β = ∑_{j=1}^k U_{\tilde{δ}_β, ξ_{β,j}} + ψ_β` with `‖φ_β‖ + ‖ψ_β‖ → 0`,
`ξ_{β,j} → eDir k j`, and `\tilde{δ}_β ∈ (0, 1/e²)` satisfying
`\tilde{δ}_β^{1/2} |log \tilde{δ}_β| ~ -1 / β` as `β → -∞`. -/
theorem thm_mainResult2eq (k : ℕ) (hk : 2 ≤ k) :
    ∃ βstar < -Real.sqrt 2,
      ∃ (φBeta ψBeta : ℝ → DotH1) (tildeDelta : ℝ → ℝ)
        (xiBeta : ℝ → Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ {β : ℝ}, β ≤ βstar →
          tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
          φBeta β ∈ Xk k ∧
          ψBeta β ∈ Xk k ∧
          IsWeakSys2 β (U_D1p0 + φBeta β)
            ((∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β)) ∧
        Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) ∧
        (∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j))) ∧
        IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
          (fun β ↦ -1 / β) ∧
        Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
          atBot (𝓝 (Real.sqrt (tStar k))) := by
  classical
  have ht0_pos := tStar_pos hk
  let a : ℝ := tStar k / 2
  let b : ℝ := 3 * tStar k / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb_pos : 0 < b := ha.trans hab
  obtain ⟨β₁, hβ₁, C_nl, hCnl, φSol, ψSol, cSol, h_nl⟩ := prop_nonlinear k hk ha hab
  obtain ⟨β₂, hβ₂_le, C_exp, hCexp, h_exp⟩ :=
    abs_Fbeta_sub_main_le k hk hCnl ha hab φSol ψSol hβ₁
      (fun hβ t ht ↦ ((h_nl hβ).1 t ht).2.2.1)
  obtain ⟨C_V, hCV, h_inV⟩ := inner_ZktD1p0_dVD1p0_dt_sub_le hk ha hab.le
  obtain ⟨C_dZ, hCdZ, h_dZ⟩ := norm_dZktD1p0_dt_le hk ha hab.le
  obtain ⟨B_bδ, hB_bδ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (4 * b)) (by positivity))
  let β_cont : ℝ := min β₂ B_bδ
  have hβ_cont_lt : β_cont < -Real.sqrt 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans hβ₂_le) hβ₁
  have hF_cont : ∀ {β : ℝ}, β ≤ β_cont → ContinuousOn (Fbeta k β φSol ψSol) (Icc a b) :=
    fun {β} hβ_le ↦ by
      have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cont_lt
      have hδ_lt : deltaBeta β < 1 / (4 * b) := by
        have h0 := hB_bδ β (hβ_le.trans (min_le_right _ _))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ)] at h0
      have hb_dom : b < 1 / (2 * deltaBeta β) := by
        rw [lt_div_iff₀ (by have := deltaBeta_pos hβ; positivity)]
        have : b * (2 * deltaBeta β) < b * (2 * (1 / (4 * b))) :=
          mul_lt_mul_of_pos_left (by linarith) hb_pos
        have h_eq : b * (2 * (1 / (4 * b))) = 1 / 2 := by field_simp [hb_pos.ne']; ring
        linarith
      have hV_c : ContinuousOn (fun s ↦ VD1p0 k s β) (Icc a b) :=
        (contDiffOn_VD1p0 k hβ).continuousOn.mono fun s hs ↦
          ⟨ha.trans_le hs.1, hs.2.trans_lt hb_dom⟩
      have hφψ_c := ((h_nl ((hβ_le.trans (min_le_left _ _)).trans hβ₂_le)).2.2.1).continuousOn
      have hJ_c : Continuous (Jbeta β) :=
        continuous_iff_continuousAt.mpr fun p ↦ (hasFDerivAt_Jbeta β p).continuousAt
      exact hJ_c.comp_continuousOn
        ((continuousOn_const.add hφψ_c.fst).prodMk (hV_c.add hφψ_c.snd))
  have h_min_ex : ∀ {β : ℝ} (hβ_le : β ≤ β_cont),
      ∃ t₀ ∈ Icc a b, IsMinOn (Fbeta k β φSol ψSol) (Icc a b) t₀ := fun hβ_le ↦
    isCompact_Icc.exists_isMinOn ⟨tStar k, by dsimp only [a, b]; constructor <;> linarith⟩
      (hF_cont hβ_le)
  let tMin (β : ℝ) : ℝ :=
    if h : β ≤ β_cont then (h_min_ex h).choose else tStar k
  have htMin_spec : ∀ {β : ℝ} (hβ_le : β ≤ β_cont),
      tMin β ∈ Icc a b ∧ IsMinOn (Fbeta k β φSol ψSol) (Icc a b) (tMin β) := fun hβ_le ↦ by
    dsimp only [tMin]; rw [dite_eq_left hβ_le]; exact (h_min_ex hβ_le).choose_spec
  let s₀ := Real.sqrt (tStar k)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr ht0_pos
  let κ : ℝ := c2Const k / (18 * s₀)
  have hκ_pos : 0 < κ := by
    have := c2Const_pos hk; dsimp only [κ]; positivity
  have htMin_sq : ∀ {β : ℝ}, β ≤ β_cont →
      (tMin β - tStar k) ^ 2 ≤ (2 * C_exp / κ) / |Real.log (deltaBeta β)| := fun {β} hβ_le ↦ by
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cont_lt
    have hδ_pos := deltaBeta_pos hβ
    obtain ⟨ht_mem, ht_min⟩ := htMin_spec hβ_le
    have ht0_mem : tStar k ∈ Icc a b := by dsimp only [a, b]; constructor <;> linarith
    have hle_F : Fbeta k β φSol ψSol (tMin β) ≤ Fbeta k β φSol ψSol (tStar k) := ht_min ht0_mem
    have he_min := h_exp (hβ_le.trans (min_le_left _ _)) (tMin β) ht_mem
    have he_0 := h_exp (hβ_le.trans (min_le_left _ _)) (tStar k) ht0_mem
    simp_rw [← gProfile_def] at he_min he_0
    have h_diff_g : deltaBeta β * (gProfile k (tMin β) - gProfile k (tStar k)) ≤
        2 * C_exp * (deltaBeta β / |Real.log (deltaBeta β)|) := by
      have h1 := (abs_le.mp he_min).1
      have h2 := (abs_le.mp he_0).2
      linarith
    have h_g_le : gProfile k (tMin β) - gProfile k (tStar k) ≤
        2 * C_exp / |Real.log (deltaBeta β)| := by
      have h_mul : deltaBeta β * (gProfile k (tMin β) - gProfile k (tStar k)) ≤
          deltaBeta β * (2 * C_exp / |Real.log (deltaBeta β)|) := h_diff_g.trans_eq (by ring)
      exact le_of_mul_le_mul_left h_mul hδ_pos
    have h_quad : κ * (tMin β - tStar k) ^ 2 ≤ gProfile k (tMin β) - gProfile k (tStar k) :=
      quadratic_lb_gProfile hk ht_mem
    have h_comb : κ * (tMin β - tStar k) ^ 2 ≤ 2 * C_exp / |Real.log (deltaBeta β)| :=
      h_quad.trans h_g_le
    calc (tMin β - tStar k) ^ 2
        = κ⁻¹ * (κ * (tMin β - tStar k) ^ 2) := by field_simp [hκ_pos.ne']
      _ ≤ κ⁻¹ * (2 * C_exp / |Real.log (deltaBeta β)|) :=
          mul_le_mul_of_nonneg_left h_comb (by positivity)
      _ = (2 * C_exp / κ) / |Real.log (deltaBeta β)| := by ring
  have htMin_lim : Tendsto tMin atBot (𝓝 (tStar k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_inv_lim : Tendsto (fun β ↦ (2 * C_exp / κ) / |Real.log (deltaBeta β)|) atBot (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot)
    filter_upwards [eventually_le_atBot β_cont,
      (Metric.tendsto_nhds.mp h_inv_lim) (ε ^ 2) (sq_pos_of_pos hε)] with β hβ_le hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cont_lt
      have : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
      positivity)] at hlt
    have hsq := (htMin_sq hβ_le).trans_lt hlt
    rw [Real.dist_eq]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
  let tildeDelta (β : ℝ) : ℝ := tMin β * deltaBeta β
  let xiBeta (β : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) := xi k (tMin β) β j
  let φBeta (β : ℝ) : DotH1 := if β ≤ β_cont then φSol β (tMin β) else 0
  let ψBeta (β : ℝ) : DotH1 := if β ≤ β_cont then ψSol β (tMin β) else 0
  obtain ⟨h_td_mem_ev, h_td_lim, h_td_theta⟩ := tendsto_tildeDelta_scaling_atBot ht0_pos htMin_lim
  let c_main : ℝ := (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * b))
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  have h_rem_zero : Tendsto
      (fun β ↦ C_V * deltaBeta β + (C_dZ + C_nl) * (deltaBeta β * (1 + |β|))) atBot (𝓝 0) := by
    have h_db_abs : Tendsto (fun β ↦ deltaBeta β * (1 + |β|)) atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have h1 : Tendsto (fun β ↦ 2 * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|))
          atBot (𝓝 0) := by
        have hs : Tendsto (fun β ↦ Real.sqrt (deltaBeta β)) atBot (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_deltaBeta_atBot
        have hl : Tendsto (fun β ↦ |Real.log (deltaBeta β)|⁻¹) atBot (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (hs.mul hl)
      filter_upwards [eventually_lt_atBot (-Real.sqrt 2),
        (Metric.tendsto_nhds.mp h1) ε hε] with β hβ hlt
      have hδ := deltaBeta_pos hβ
      have h1β : 1 < |β| := by
        have hrt : 1 < Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [abs_of_neg (by linarith)]; linarith
      have hle : deltaBeta β * (1 + |β|) ≤
          2 * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
        calc deltaBeta β * (1 + |β|) ≤ deltaBeta β * (2 * |β|) := by gcongr; linarith
          _ = 2 * (deltaBeta β * |β|) := by ring
          _ = 2 * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
              rw [deltaBeta_mul_abs_eq hβ]
      rw [Real.dist_eq, sub_zero, abs_of_pos (by
        have : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
        positivity)] at hlt
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hle.trans_lt hlt
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul tendsto_deltaBeta_atBot).add (tendsto_const_nhds.mul h_db_abs)
  have hU_norm_pos := norm_U_D1p0_pos
  have h_ev_all : ∀ᶠ β in atBot,
      β ≤ β_cont ∧
      tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
      |tMin β - tStar k| < tStar k / 4 ∧
      C_V * deltaBeta β + C_dZ * (C_nl * deltaBeta β * (1 + |β|)) < c_main / 2 ∧
      C_nl * deltaBeta β * (1 + |β|) < ‖U_D1p0‖ / 2 := by
    have h_t_ev := (Metric.tendsto_nhds.mp htMin_lim) (tStar k / 4) (by positivity)
    have h_small1 := (Metric.tendsto_nhds.mp h_rem_zero)
      (min (c_main / (2 * (1 + C_nl))) (‖U_D1p0‖ / 2)) (by positivity)
    filter_upwards [eventually_le_atBot β_cont, h_td_mem_ev, h_t_ev, h_small1] with
      β hβ_le htd ht_dist hsm
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cont_lt
    have hδ := deltaBeta_pos hβ
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hsm
    have hsm1 := hsm.trans_le (min_le_left _ _)
    have hsm2 := hsm.trans_le (min_le_right _ _)
    refine ⟨hβ_le, htd, by simpa only [Real.dist_eq] using ht_dist, ?_, ?_⟩
    · have hd1b : 0 ≤ deltaBeta β * (1 + |β|) := by positivity
      have h1 : C_V * deltaBeta β + C_dZ * (C_nl * deltaBeta β * (1 + |β|)) ≤
          (1 + C_nl) * (C_V * deltaBeta β + (C_dZ + C_nl) * (deltaBeta β * (1 + |β|))) := by
        have h_a : C_V * deltaBeta β ≤ (1 + C_nl) * (C_V * deltaBeta β) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        have h_b : (C_dZ * C_nl) * (deltaBeta β * (1 + |β|)) ≤
            ((1 + C_nl) * (C_dZ + C_nl)) * (deltaBeta β * (1 + |β|)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C_nl]) hd1b
        linarith
      have h2 : (1 + C_nl) * (c_main / (2 * (1 + C_nl))) = c_main / 2 := by
        field_simp [(by positivity : 0 < 1 + C_nl)]
      linarith [mul_lt_mul_of_pos_left hsm1 (by positivity : 0 < 1 + C_nl)]
    · nlinarith [mul_pos hCV hδ, mul_pos hCdZ hδ]
  obtain ⟨B_all, hB_all⟩ := Filter.eventually_atBot.mp h_ev_all
  let βstar : ℝ := min β_cont B_all
  have hβstar_lt : βstar < -Real.sqrt 2 := lt_of_le_of_lt (min_le_left _ _) hβ_cont_lt
  have h_norm_lim : Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_le_atBot β_cont,
      (Metric.tendsto_nhds.mp h_rem_zero) ε hε] with β hβ_le hlt
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cont_lt
    have hδ := deltaBeta_pos hβ
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    obtain ⟨ht_mem, _⟩ := htMin_spec hβ_le
    have hbd := ((h_nl ((hβ_le.trans (min_le_left _ _)).trans hβ₂_le)).1 (tMin β) ht_mem).2.2.1
    dsimp only [φBeta, ψBeta]
    rw [ite_eq_left hβ_le, ite_eq_left hβ_le, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle : C_nl * deltaBeta β * (1 + |β|) ≤
        C_V * deltaBeta β + (C_dZ + C_nl) * (deltaBeta β * (1 + |β|)) := by
      nlinarith [mul_pos hCV hδ, mul_pos hCdZ hδ, abs_nonneg β]
    exact hbd.trans_lt (hle.trans_lt hlt)
  have h_xi_lim : ∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j)) := fun j ↦ by
    have hr_lim : Tendsto (fun β ↦ rScale (tMin β) β) atBot (𝓝 1) := by
      have hsq : Tendsto (fun β ↦ 1 - tMin β ^ 2 * deltaBeta β ^ 2) atBot (𝓝 1) := by
        simpa only [pow_two, mul_zero, sub_zero] using tendsto_const_nhds.sub
          ((htMin_lim.mul htMin_lim).mul (tendsto_deltaBeta_atBot.mul tendsto_deltaBeta_atBot))
      simpa only [Function.comp_def, rScale_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have h_eq : (fun β ↦ xiBeta β j) = fun β ↦ rScale (tMin β) β • eDir k j :=
      funext fun β ↦ xi_eq_rScale_smul_eDir k (tMin β) β j
    rw [h_eq]
    simpa only [one_smul] using hr_lim.smul_const (eDir k j)
  refine ⟨βstar, hβstar_lt, φBeta, ψBeta, tildeDelta, xiBeta, fun {β} hβ_le ↦ ?_,
    h_norm_lim, h_xi_lim, h_td_theta, h_td_lim⟩
  obtain ⟨hβ_c, htd_mem, ht_near, h_rem_lt, h_u_lt⟩ := hB_all β (hβ_le.trans (min_le_right _ _))
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_c hβ_cont_lt
  have hδ := deltaBeta_pos hβ
  have hβ_nl : β ≤ β₁ := (hβ_c.trans (min_le_left _ _)).trans hβ₂_le
  obtain ⟨hsol_all, hcd_at, _, _⟩ := h_nl hβ_nl
  obtain ⟨ht_Icc, ht_min⟩ := htMin_spec hβ_c
  let t₀ := tMin β
  have ht₀_Ioo : t₀ ∈ Ioo a b := by
    have h1 := (abs_lt.mp ht_near).1; have h2 := (abs_lt.mp ht_near).2
    dsimp only [a, b, t₀] at h1 h2 ⊢
    constructor <;> linarith
  have hbδ_quarter : b * deltaBeta β < 1 / 4 := by
    have h0 := hB_bδ β (hβ_c.trans (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at h0
    calc b * deltaBeta β < b * (1 / (4 * b)) := mul_lt_mul_of_pos_left h0 hb_pos
      _ = 1 / 4 := by field_simp [hb_pos.ne']
  obtain ⟨hφ_Xk, hψ_K, h_bd_t₀, h_eq1_t₀, h_eq2_t₀, _, _⟩ := hsol_all t₀ ht_Icc
  obtain ⟨hφ_mem, hψ_mem, h_weak⟩ := isWeakSys2_of_isLocalMin_Fbeta hk ha hb_pos hCdZ hβ
    hbδ_quarter ht₀_Ioo ht_min (fun s hs ↦ (hsol_all s hs).2.1) hφ_Xk hψ_K h_bd_t₀ h_eq1_t₀
    h_eq2_t₀ (hcd_at t₀ ht_Icc).1 (h_inV hβ (hbδ_quarter.le.trans (by norm_num)) t₀ ht_Icc)
    (h_dZ hβ (hbδ_quarter.le.trans (by norm_num)) t₀ ht_Icc) h_rem_lt h_u_lt
  dsimp only [φBeta, ψBeta, tildeDelta, xiBeta]
  rw [ite_eq_left hβ_c, ite_eq_left hβ_c]
  exact ⟨htd_mem, hφ_mem, hψ_mem, h_weak⟩

end Papers.arxiv_2411_07951

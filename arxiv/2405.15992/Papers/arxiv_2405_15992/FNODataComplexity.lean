module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2405_15992.CompactEmbedding
public import Papers.arxiv_2405_15992.FNOEmpiricalRisk

/-!
# FNO Data Complexity Estimates (`arXiv:2405.15992v1`)

This module completes the formalization of Section 3.0.3–3.0.4 and Section 3.0.5 of Kovachki,
Lanthaler, and Mhaskar (`paper.tex`, lines 608–645, 711–825, and 1688–1706), building on
`FNOEmpiricalRisk.lean`, `FNOArchitecture.lean`, and `CompactEmbedding.lean`:

* **ERM Error Bound** (`prop_erm`, Proposition 3.8): deterministic sample points
  $u_1, \dots, u_n \in \mathrm{supp}(\mu)$ achieving uniform population risk $\le 145\varepsilon$
  over $\mathcal{U}(\mathcal{A}^\gamma)$ whenever
  $n \ge \varepsilon^{-1} \log(2 \mathcal{N}^{\mathrm{ext}}(\Sigma_m, \varepsilon)^2)$.
* **FNO Data-Complexity Theorem** (`thm_fno`, Theorem 3.3): combining `prop_erm` and
  `cor_sigmam_covering`, establishes the sharp squared $L^2_\mu$ rate
  $C n^{-1/(1 + 8/\gamma)}$, the unsquared $L^2_\mu$ rate $\sqrt{C} n^{-1/(2(1 + 8/\gamma))}$,
  and the printed squared bound $C n^{-1/(2(1 + 8/\gamma))}$ for all $n \ge 1$ with constant $C$
  independent of $\mu$.
* **Scalar Functional Corollary & Width Bounds** (`spatialAvgFunctional`, `supportToLp`,
  `functionalLpEval`, `cor_fno_functional`, Corollary 3.6): projects vector-valued FNOs to scalar
  functionals via inner product with `constSpatialL2 d 1`, proves injective compact factorization
  `C(supp μ, ℝ) →L[ℝ] Lp ℝ 2 μ`, and deduces both the ERM functional rate and the width chain
  `contNonlinearWidth K n ≤ samplingNonlinearWidth K eval n ≤ C' n^{-(1/(2(1+8/γ)))}`
  unconditionally for every probability measure `μ`.
* **Joint Intended-Domain Non-Vacuity** (`nondegCompact`, `nondegMeasure`, `witnessFunctional`,
  `witnessOperator`, `nonvacuity_witness_fno_and_functional`): instantiates `thm_fno` and
  `cor_fno_functional` jointly on `d = din = dout = 1`, ReLU activation, an infinite-dimensional
  compact input set, a full-support probability measure, and a non-zero non-constant ReLU FNO.

## Main declarations

* `Papers.«arxiv-2405.15992».prop_erm`
* `Papers.«arxiv-2405.15992».thm_fno`
* `Papers.«arxiv-2405.15992».spatialAvgFunctional`, `Papers.«arxiv-2405.15992».supportToLp`,
  `Papers.«arxiv-2405.15992».functionalLpEval`, `Papers.«arxiv-2405.15992».cor_fno_functional`
* `Papers.«arxiv-2405.15992».nonvacuity_witness_fno_and_functional`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 3.0.3 (lines 711–726, 1688–1706): Proposition 3.8 (`prop:erm`).
  - Section 3.0.4 (lines 608–618, 755–825): Theorem 3.3 (`thm:fno`).
  - Section 3.0.4 (lines 633–645): Corollary 3.6 (`cor:fno-functional`).

## Formalization notes

* In `thm:fno` (Theorem 3.3, `paper.tex` lines 615 and 816–822), the proof derives the squared bound
  $\lesssim n^{-1/(1+8\gamma^{-1})}$ (line 816) and unsquared bound
  $\lesssim n^{-1/(2(1+\lambda))}$ (line 822), whereas line 615 displays the squared norm with
  the half-exponent $-1/(2(1+\lambda))$. `thm_fno` establishes all three inequalities for $n \ge 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

/-! ### 1. Proposition 3.8: Uniform ERM Population-Risk Bound (`prop_erm`) -/

section ERMProposition

/-- For $\gamma > 0$, $\varepsilon \in (0, 1]$,
$m \ge \max(1, d_{\mathrm{in}}, d_{\mathrm{out}}, (2/\varepsilon)^{1/\gamma})$, and
$n \ge \varepsilon^{-1} \log(2 \mathcal{N}^{\mathrm{ext}}(\Sigma_m, \varepsilon)^2)$, there exist
deterministic sample points $u_1, \dots, u_n \in \mathrm{supp}(\mu)$ such that every empirical risk
minimizer $\Psi_{\mathcal{G}} \in \Sigma_m'$ satisfies
$\mathcal{L}(\Psi_{\mathcal{G}}; \mathcal{G}) \le 145 \varepsilon$ uniformly for
$\mathcal{G} \in \mathcal{U}(\mathcal{A}^\gamma)$. -/
theorem prop_erm {d din dout : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦]
    [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m)
    (hm_eps : (2 / ε) ^ (1 / γ) ≤ (m : ℝ))
    {N : ℕ} (hN : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (N : ℕ∞))
    (hn_log : ε⁻¹ * Real.log (2 * (N : ℝ) ^ 2) ≤ (n : ℝ)) :
    ∃ u : Fin n → 𝒦, (∀ j : Fin n, u j ∈ μ.support) ∧
      ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
      ∀ Ψ_G ∈ fnoSigmaPrime (dout := dout) σ hσ hσ0 𝒦 m,
      (∀ Ψ ∈ fnoSigmaPrime (dout := dout) σ hσ hσ0 𝒦 m,
        empiricalRisk u Ψ_G G ≤ empiricalRisk u Ψ G) →
      populationRisk μ Ψ_G G ≤ 145 * ε := by
  have hN_pos : 1 ≤ N := by
    have hcov_pos : 0 < Metric.externalCoveringNumber (Real.toNNReal ε)
        (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
      Metric.externalCoveringNumber_pos_iff.mpr ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout⟩
    exact_mod_cast hcov_pos.trans_le hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hlog_pos : 0 < Real.log (2 * (N : ℝ) ^ 2) := by
    have h2N2 : 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
    exact (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two h2N2)
  have hn : 1 ≤ n := by
    by_contra! hn_lt
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Nat.cast_zero] at hn_log
    linarith [mul_pos (inv_pos.mpr hε0) hlog_pos]
  have hn_log' : ε⁻¹ * Real.log ((1 / 2 : ℝ)⁻¹ * (N : ℝ) ^ 2) ≤ (n : ℝ) := by
    simpa only [one_div, inv_inv] using hn_log
  have hprob := cor_estprob hd hσ hσ0 μ hγ (δ := 1 / 2) (by norm_num) hε0 hm hdin hdout hn
    hm_eps hN hn_log'
  set P : Measure (Fin n → 𝒦) := Measure.pi fun _ : Fin n ↦ μ
  set G_ev : Set (Fin n → 𝒦) := {u : Fin n → 𝒦 |
    ∀ Ψ ∈ fnoSigmaPrime (dout := dout) σ hσ hσ0 𝒦 m,
    ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
      populationRisk μ Ψ G ≤ 2 * empiricalRisk u Ψ G + 144 * ε}
  set S_supp : Set (Fin n → 𝒦) := {u : Fin n → 𝒦 | ∀ j : Fin n, u j ∈ μ.support}
  have hsupp_ae : ∀ᵐ u ∂P, ∀ j : Fin n, u j ∈ μ.support :=
    ae_all_iff.mpr fun j ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving.ae
        Measure.support_mem_ae
  have hS_compl : P S_suppᶜ = 0 := by
    rw [ae_iff] at hsupp_ae
    exact hsupp_ae
  have hex : ∃ u : Fin n → 𝒦, u ∈ G_ev ∩ S_supp := by
    by_contra! hemp
    have hsub : G_ev ⊆ S_suppᶜ := fun u hu hmem ↦ hemp u ⟨hu, hmem⟩
    have hle0 : P.real G_ev ≤ 0 := by
      have hm := measureReal_mono hsub (measure_ne_top P S_suppᶜ)
      simpa [Measure.real_def, hS_compl] using hm
    linarith
  rcases hex with ⟨u, hu_ev, hu_supp⟩
  refine ⟨u, hu_supp, fun G hG Ψ_G hΨ_G hmin ↦ ?_⟩
  have hL_le := hu_ev Ψ_G hΨ_G G hG
  have hS_comp : IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigmaPrime hd σ hσ hσ0 m
  have hS_ne : (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigmaPrime σ hσ hσ0 𝒦 hm hdin hdout⟩
  obtain ⟨Ψ', hΨ'_mem, hΨ'_dist⟩ := bestApproxDist_attained hS_comp hS_ne G
  have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 :=
    fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall hG
  let mPlus : ℕ+ := ⟨m, hm⟩
  have hbest_le : bestApproxDist (fnoSigmaPrime σ hσ hσ0 𝒦 m) G ≤ (m : ℝ) ^ (-γ) :=
    (sInf_dist_fnoSigmaPrime_le hd hγ (m := mPlus) hdin hdout hG).trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg m) _) hsemi_le1)
  have hm_pow : (m : ℝ) ^ (-γ) ≤ ε / 2 := by
    have h1 : (m : ℝ) ^ (-γ) ≤ ((2 / ε) ^ (1 / γ)) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hm_eps (by linarith)
    have h2 : ((2 / ε) ^ (1 / γ)) ^ (-γ) = ε / 2 := by
      rw [← Real.rpow_mul (by positivity), show (1 / γ) * -γ = -1 by field_simp [hγ.ne'],
        Real.rpow_neg_one, inv_div]
    exact h1.trans_eq h2
  have hdist_le : dist Ψ' G ≤ ε / 2 := by
    rw [dist_comm]
    exact hΨ'_dist.symm ▸ (hbest_le.trans hm_pow)
  have hemp_Ψ' : empiricalRisk u Ψ' G ≤ ε ^ 2 / 4 := by
    refine (empiricalRisk_le_dist_sq u Ψ' G).trans ?_
    calc dist Ψ' G ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist_le 2
      _ = ε ^ 2 / 4 := by ring
  have hemp_ΨG : empiricalRisk u Ψ_G G ≤ ε ^ 2 / 4 :=
    (hmin Ψ' hΨ'_mem).trans hemp_Ψ'
  have hsq_le : ε ^ 2 ≤ ε := by nlinarith
  linarith

end ERMProposition

/-! ### 2. Theorem 3.3: FNO Data-Complexity Rate (`thm_fno`) -/

section FNODataComplexityTheorem

private lemma real_log_le_inv_mul_rpow {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log x ≤ q⁻¹ * x ^ q := by
  have h1 : q * Real.log x = Real.log (x ^ q) := (Real.log_rpow hx q).symm
  have h2 : Real.log (x ^ q) ≤ x ^ q - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx q)
  have h3 : q * Real.log x ≤ x ^ q := by linarith
  calc Real.log x = q⁻¹ * (q * Real.log x) := by field_simp [hq.ne']
    _ ≤ q⁻¹ * x ^ q := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hq).le

/-- For $d \ge 1$, $\gamma > 0$, and compact nonempty
$\mathcal{K} \subset L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{in}}})$, there exists a constant
$C = C(d, \mathcal{K}, \gamma) > 0$ independent of the probability measure $\mu$ and sample count
$n \ge 1$ such that a deterministic ERM decoder on sample points
$u_1, \dots, u_n \in \mathrm{supp}(\mu)$ achieves the squared rate $C n^{-1/(1+8/\gamma)}$, the
unsquared $L^2_\mu$ rate $\sqrt{C} n^{-1/(2(1+8/\gamma))}$, and the relaxed squared bound
$C n^{-1/(2(1+8/\gamma))}$ uniformly over $\mathcal{G} \in \mathcal{U}(\mathcal{A}^\gamma)$. -/
theorem thm_fno {d din dout : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty)
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] {γ : ℝ} (hγ : 0 < γ) :
    have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure 𝒦) [IsProbabilityMeasure μ] {n : ℕ}, 1 ≤ n →
      ∃ (m : ℕ) (u : Fin n → 𝒦)
        (D : (Fin n → SpatialL2 d dout) → C(𝒦, SpatialL2 d dout)),
        1 ≤ m ∧ (∀ j : Fin n, u j ∈ μ.support) ∧
        (∀ y : Fin n → SpatialL2 d dout,
          D y ∈ fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ∧
        ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
          populationRisk μ (D (fun j ↦ G (u j))) G ≤ C * (n : ℝ) ^ (-(1 / (1 + 8 / γ))) ∧
          Real.sqrt (populationRisk μ (D (fun j ↦ G (u j))) G) ≤
            Real.sqrt C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) ∧
          populationRisk μ (D (fun j ↦ G (u j))) G ≤
            C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  obtain ⟨C_cov, hC_cov, hcov⟩ := cor_sigmam_covering (dout := dout) hd σ hσ hσ0 h𝒦 h𝒦_ne
  set M0 : ℝ := max 1 (max (din : ℝ) (dout : ℝ))
  set Km : ℝ := max 2 M0 * (2 : ℝ) ^ (1 / γ)
  set C_tot : ℝ := (1 + 2 * C_cov) * Km ^ 7 * (γ + 1) * (3 + Km) ^ (1 / (γ + 1))
  set p : ℝ := 1 / (1 + 8 / γ)
  set C : ℝ := 145 * C_tot ^ p
  have hM0_ge1 : 1 ≤ M0 := le_max_left 1 _
  have hKm_pos : 0 < Km := by positivity
  have hCtot_pos : 0 < C_tot := by positivity
  have hp_pos : 0 < p := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun μ _ n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_three : ∀ (m : ℕ) (u : Fin n → 𝒦)
      (D : (Fin n → SpatialL2 d dout) → C(𝒦, SpatialL2 d dout)),
      1 ≤ m → (∀ j : Fin n, u j ∈ μ.support) →
      (∀ y : Fin n → SpatialL2 d dout,
        D y ∈ fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) →
      (∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
        populationRisk μ (D (fun j ↦ G (u j))) G ≤ C * (n : ℝ) ^ (-p)) →
      ∃ (m' : ℕ) (u' : Fin n → 𝒦)
        (D' : (Fin n → SpatialL2 d dout) → C(𝒦, SpatialL2 d dout)),
        1 ≤ m' ∧ (∀ j : Fin n, u' j ∈ μ.support) ∧
        (∀ y : Fin n → SpatialL2 d dout,
          D' y ∈ fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m') ∧
        ∀ G ∈ fnoApproxUnitBall (dout := dout) σ hσ hσ0 𝒦 γ,
          populationRisk μ (D' (fun j ↦ G (u' j))) G ≤ C * (n : ℝ) ^ (-(1 / (1 + 8 / γ))) ∧
          Real.sqrt (populationRisk μ (D' (fun j ↦ G (u' j))) G) ≤
            Real.sqrt C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) ∧
          populationRisk μ (D' (fun j ↦ G (u' j))) G ≤
            C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
    intro m u D hm hu_supp hD_mem hbound
    refine ⟨m, u, D, hm, hu_supp, hD_mem, fun G hG ↦ ?_⟩
    have hR := hbound G hG
    have hexp_half : -(1 / (2 * (1 + 8 / γ))) = -p / 2 := by
      dsimp [p]; field_simp [hγ.ne']
    have hsqrt : Real.sqrt (populationRisk μ (D (fun j ↦ G (u j))) G) ≤
        Real.sqrt C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
      calc Real.sqrt (populationRisk μ (D (fun j ↦ G (u j))) G)
          ≤ Real.sqrt (C * (n : ℝ) ^ (-p)) := Real.sqrt_le_sqrt hR
        _ = Real.sqrt C * Real.sqrt ((n : ℝ) ^ (-p)) := Real.sqrt_mul hC_pos.le _
        _ = Real.sqrt C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
            rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (-p)), ← Real.rpow_mul hn_pos.le, hexp_half,
              mul_one_div]
    have hweak : populationRisk μ (D (fun j ↦ G (u j))) G ≤
        C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
      have hp_mono : (n : ℝ) ^ (-p) ≤ (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp [p]; linarith)
      exact hR.trans (mul_le_mul_of_nonneg_left hp_mono hC_pos.le)
    exact ⟨hR, hsqrt, hweak⟩
  by_cases hn_small : (n : ℝ) ≤ C_tot
  · set m : ℕ := max 1 (max din dout)
    have hm : 1 ≤ m := le_max_left 1 _
    have hdin : din ≤ m := (le_max_left din dout).trans (le_max_right 1 _)
    have hdout : dout ≤ m := (le_max_right din dout).trans (le_max_right 1 _)
    obtain ⟨u₀, hu₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
    let u : Fin n → 𝒦 := fun _ ↦ u₀
    let D : (Fin n → SpatialL2 d dout) → C(𝒦, SpatialL2 d dout) :=
      ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u
    refine h_three m u D hm (fun _ ↦ hu₀)
      (fun y ↦ ermDecoder_mem_fnoSigma hd σ hσ hσ0 𝒦 hm hdin hdout u y) fun G hG ↦ ?_
    have h9 : populationRisk μ (D (fun j ↦ G (u j))) G ≤ 9 :=
      populationRisk_le_nine μ (ermDecoder_norm_le hd σ hσ hσ0 𝒦 hm hdin hdout u _)
        (norm_le_of_mem_fnoApproxUnitBall hG)
    have hCtot_inv : C_tot ^ (-p) ≤ (n : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hn_small (by linarith)
    have h1_le : 1 ≤ C_tot ^ p * (n : ℝ) ^ (-p) := by
      calc (1 : ℝ) = C_tot ^ p * C_tot ^ (-p) := by
            rw [← Real.rpow_add hCtot_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ C_tot ^ p * (n : ℝ) ^ (-p) :=
            mul_le_mul_of_nonneg_left hCtot_inv (Real.rpow_nonneg hCtot_pos.le _)
    calc populationRisk μ (D (fun j ↦ G (u j))) G
        ≤ 9 := h9
      _ ≤ 145 * 1 := by norm_num
      _ ≤ 145 * (C_tot ^ p * (n : ℝ) ^ (-p)) := by linarith
      _ = C * (n : ℝ) ^ (-p) := by dsimp [C]; ring
  · push Not at hn_small
    set ε : ℝ := ((n : ℝ) / C_tot) ^ (-p)
    have hratio_ge1 : 1 ≤ (n : ℝ) / C_tot := (one_le_div hCtot_pos).mpr hn_small.le
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hratio_ge1 (by linarith)
    have hε_inv_ge1 : 1 ≤ ε⁻¹ := by
      rw [← one_div, le_div_iff₀ hε0]
      linarith
    set m : ℕ := max (Nat.ceil ((2 / ε) ^ (1 / γ))) (max 1 (max din dout))
    have hm : 1 ≤ m := (le_max_left 1 _).trans (le_max_right _ _)
    have hdin : din ≤ m :=
      ((le_max_left din dout).trans (le_max_right 1 _)).trans (le_max_right _ _)
    have hdout : dout ≤ m :=
      ((le_max_right din dout).trans (le_max_right 1 _)).trans (le_max_right _ _)
    have hm_eps : (2 / ε) ^ (1 / γ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    have h2eps_ge1 : 1 ≤ (2 / ε) ^ (1 / γ) := by
      refine Real.one_le_rpow ?_ (by positivity)
      rw [le_div_iff₀ hε0]; linarith
    have h2eps_eq : (2 / ε) ^ (1 / γ) = (2 : ℝ) ^ (1 / γ) * ε ^ (-(1 / γ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_pos.mpr hε0).le,
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]
    have hm_upper : (m : ℝ) ≤ Km * ε ^ (-(1 / γ)) := by
      have hceil_le : (Nat.ceil ((2 / ε) ^ (1 / γ)) : ℝ) ≤ 2 * (2 / ε) ^ (1 / γ) := by
        linarith [Nat.ceil_lt_add_one (zero_le_one.trans h2eps_ge1)]
      have hmax0_le : (max 1 (max din dout) : ℝ) ≤ M0 * (2 / ε) ^ (1 / γ) := by
        have hcast : (max 1 (max din dout) : ℝ) ≤ M0 := le_rfl
        exact hcast.trans (le_mul_of_one_le_right (by positivity) h2eps_ge1)
      calc (m : ℝ)
          = max (Nat.ceil ((2 / ε) ^ (1 / γ)) : ℝ) (max 1 (max din dout) : ℝ) := by
            simp only [m, Nat.cast_max, Nat.cast_one]
        _ ≤ max (2 * (2 / ε) ^ (1 / γ)) (M0 * (2 / ε) ^ (1 / γ)) := max_le_max hceil_le hmax0_le
        _ = max 2 M0 * (2 / ε) ^ (1 / γ) := by
            rw [← max_mul_of_nonneg _ _ (zero_le_one.trans h2eps_ge1)]
        _ = Km * ε ^ (-(1 / γ)) := by rw [h2eps_eq]; dsimp [Km]; ring
    obtain ⟨N, -, hN_cov, hN_log⟩ := hcov hm hε0
    have hmax1_eq : max 1 ε⁻¹ = ε⁻¹ := max_eq_right hε_inv_ge1
    rw [hmax1_eq] at hN_log
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hA_gt_e : Real.exp 1 < Real.exp 1 + (m : ℝ) * ε⁻¹ := by
      linarith [mul_pos (by positivity : (0 : ℝ) < (m : ℝ)) (inv_pos.mpr hε0)]
    have hlogA_ge1 : 1 ≤ Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hA_gt_e.le
    have hlog2N2 : Real.log (2 * (N : ℝ) ^ 2) ≤
        (1 + 2 * C_cov) * (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) := by
      have hN_pos : 1 ≤ N := by
        have hcov_pos : 0 < Metric.externalCoveringNumber (Real.toNNReal ε)
            (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
          Metric.externalCoveringNumber_pos_iff.mpr ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout⟩
        exact_mod_cast hcov_pos.trans_le hN_cov
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hlog_eq : Real.log (2 * (N : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (N : ℝ) := by
        rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hN_posR.ne'), Real.log_pow]
        push_cast; ring
      have hm7_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 7 := one_le_pow₀ hm_ge1
      have hlog2_le : Real.log 2 ≤ (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) :=
        (Real.log_le_sub_one_of_pos zero_lt_two).trans
          (by nlinarith [mul_le_mul hm7_ge1 hlogA_ge1 zero_le_one (by positivity)])
      rw [hlog_eq]
      calc Real.log 2 + 2 * Real.log (N : ℝ)
          ≤ (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) +
              2 * (C_cov * (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹)) :=
            add_le_add hlog2_le (mul_le_mul_of_nonneg_left hN_log zero_le_two)
        _ = (1 + 2 * C_cov) * (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) := by ring
    have hlogA_bound : Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹) ≤
        (γ + 1) * (3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ)) := by
      have hA_le : Real.exp 1 + (m : ℝ) * ε⁻¹ ≤ (3 + Km) * ε ^ (-(1 + 1 / γ)) := by
        have h_pow_ge1 : 1 ≤ ε ^ (-(1 + 1 / γ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (neg_nonpos.mpr (by positivity))
        have h_exp3 : Real.exp 1 ≤ 3 * ε ^ (-(1 + 1 / γ)) := by
          have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          nlinarith
        have hm_eps_mul : (m : ℝ) * ε⁻¹ ≤ Km * ε ^ (-(1 + 1 / γ)) := by
          calc (m : ℝ) * ε⁻¹ ≤ (Km * ε ^ (-(1 / γ))) * ε⁻¹ :=
                mul_le_mul_of_nonneg_right hm_upper (inv_pos.mpr hε0).le
            _ = Km * (ε ^ (-(1 / γ)) * ε ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
            _ = Km * ε ^ (-(1 + 1 / γ)) := by
                rw [← Real.rpow_add hε0]; congr 2; ring
        linarith
      have hq_pos : (0 : ℝ) < 1 / (γ + 1) := by positivity
      have h1 := real_log_le_inv_mul_rpow (by positivity : 0 < Real.exp 1 + (m : ℝ) * ε⁻¹) hq_pos
      have h2 : (Real.exp 1 + (m : ℝ) * ε⁻¹) ^ (1 / (γ + 1)) ≤
          ((3 + Km) * ε ^ (-(1 + 1 / γ))) ^ (1 / (γ + 1)) :=
        Real.rpow_le_rpow (by positivity) hA_le hq_pos.le
      have h3 : ((3 + Km) * ε ^ (-(1 + 1 / γ))) ^ (1 / (γ + 1)) =
          (3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε0.le _),
          ← Real.rpow_mul hε0.le]
        congr 2
        have hg1 : γ + 1 ≠ 0 := by linarith
        field_simp [hγ.ne', hg1]
      calc Real.log (Real.exp 1 + (m : ℝ) * ε⁻¹)
          ≤ (1 / (γ + 1))⁻¹ * (Real.exp 1 + (m : ℝ) * ε⁻¹) ^ (1 / (γ + 1)) := h1
        _ = (γ + 1) * (Real.exp 1 + (m : ℝ) * ε⁻¹) ^ (1 / (γ + 1)) := by rw [one_div, inv_inv]
        _ ≤ (γ + 1) * ((3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ))) :=
            mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
        _ = (γ + 1) * (3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ)) := by ring
    have hn_log : ε⁻¹ * Real.log (2 * (N : ℝ) ^ 2) ≤ (n : ℝ) := by
      have hm7_le : (m : ℝ) ^ 7 ≤ Km ^ 7 * ε ^ (-(7 / γ)) := by
        calc (m : ℝ) ^ 7 ≤ (Km * ε ^ (-(1 / γ))) ^ 7 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hm_upper 7
          _ = Km ^ 7 * (ε ^ (-(1 / γ))) ^ (7 : ℕ) := by ring
          _ = Km ^ 7 * ε ^ (-(7 / γ)) := by
              rw [← Real.rpow_natCast (ε ^ (-(1 / γ))) 7, ← Real.rpow_mul hε0.le]
              congr 2; push_cast; ring
      have hCtot_eq : ε⁻¹ * Real.log (2 * (N : ℝ) ^ 2) ≤ C_tot * ε ^ (-(1 + 8 / γ)) := by
        have hstep1 : ε⁻¹ * Real.log (2 * (N : ℝ) ^ 2) ≤
            (1 + 2 * C_cov) * ε ^ (-1 : ℝ) * (Km ^ 7 * ε ^ (-(7 / γ))) *
              ((γ + 1) * (3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ))) := by
          have hmul := mul_le_mul hm7_le hlogA_bound
            (Real.log_nonneg (by linarith [Real.exp_one_gt_d9])) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 + 2 * C_cov)
          have hmul3 := mul_le_mul_of_nonneg_left
            ((hlog2N2.trans_eq (mul_assoc _ _ _)).trans hmul2) (inv_pos.mpr hε0).le
          refine hmul3.trans_eq ?_
          rw [Real.rpow_neg_one]; ring
        refine hstep1.trans_eq ?_
        have hrpow_prod : ε ^ (-1 : ℝ) * ε ^ (-(7 / γ)) * ε ^ (-(1 / γ)) =
            ε ^ (-(1 + 8 / γ)) := by
          rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
          congr 1; ring
        calc (1 + 2 * C_cov) * ε ^ (-1 : ℝ) * (Km ^ 7 * ε ^ (-(7 / γ))) *
              ((γ + 1) * (3 + Km) ^ (1 / (γ + 1)) * ε ^ (-(1 / γ)))
            = C_tot * (ε ^ (-1 : ℝ) * ε ^ (-(7 / γ)) * ε ^ (-(1 / γ))) := by
              dsimp [C_tot]; ring
          _ = C_tot * ε ^ (-(1 + 8 / γ)) := by rw [hrpow_prod]
      have hε_pow : C_tot * ε ^ (-(1 + 8 / γ)) = (n : ℝ) := by
        have h1p : (-p) * -(1 + 8 / γ) = 1 := by
          have hg0 : 1 + 8 / γ ≠ 0 := by positivity
          dsimp [p]; field_simp [hg0]
        rw [show ε = ((n : ℝ) / C_tot) ^ (-p) from rfl, ← Real.rpow_mul (by positivity), h1p,
          Real.rpow_one, mul_div_cancel₀ _ hCtot_pos.ne']
      exact hCtot_eq.trans_eq hε_pow
    obtain ⟨u, hu_supp, hu_erm⟩ :=
      prop_erm hd hσ hσ0 μ hγ hε0 hε1 hm hdin hdout hm_eps hN_cov hn_log
    let D : (Fin n → SpatialL2 d dout) → C(𝒦, SpatialL2 d dout) :=
      ermDecoder hd σ hσ hσ0 𝒦 hm hdin hdout u
    refine h_three m u D hm hu_supp
      (fun y ↦ ermDecoder_mem_fnoSigma hd σ hσ hσ0 𝒦 hm hdin hdout u y) fun G hG ↦ ?_
    have hG_erm := hu_erm G hG (D (fun j ↦ G (u j)))
      (ermDecoder_mem_fnoSigmaPrime hd σ hσ hσ0 𝒦 hm hdin hdout u _)
      (fun Ψ hΨ ↦ empiricalRisk_ermDecoder_le hd σ hσ hσ0 𝒦 hm hdin hdout u G hΨ)
    have hε_eq : 145 * ε = C * (n : ℝ) ^ (-p) := by
      have hr : ((n : ℝ) / C_tot) ^ (-p) = C_tot ^ p * (n : ℝ) ^ (-p) := by
        rw [Real.div_rpow hn_pos.le hCtot_pos.le, div_eq_mul_inv,
          Real.rpow_neg hCtot_pos.le, inv_inv, mul_comm]
      dsimp [C, ε]; rw [hr]; ring
    exact hG_erm.trans_eq hε_eq

end FNODataComplexityTheorem

/-! ### 3. Corollary 3.6: Scalar Functional Learning and Width Comparison (`cor_fno_functional`) -/

section FunctionalCorollary

/-- Continuous scalar functional obtained by projecting a constant-output-dimension-1 FNO
$\Psi : C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}))$ onto constant spatial functions via inner
product with `constSpatialL2 d 1`. -/
@[expose] def spatialAvgFunctional (d : ℕ) {din : ℕ} (𝒦 : Set (SpatialL2 d din))
    (Ψ : C(𝒦, SpatialL2 d 1)) : C(𝒦, ℝ) where
  toFun u := ⟪constSpatialL2 d 1, Ψ u⟫_ℝ
  continuous_toFun := continuous_const.inner Ψ.continuous

@[simp]
theorem spatialAvgFunctional_apply (d : ℕ) {din : ℕ} (𝒦 : Set (SpatialL2 d din))
    (Ψ : C(𝒦, SpatialL2 d 1)) (u : 𝒦) :
    spatialAvgFunctional d 𝒦 Ψ u = ⟪constSpatialL2 d 1, Ψ u⟫_ℝ := rfl

theorem constSpatialL2_smul (d : ℕ) (y : ℝ) :
    constSpatialL2 d y = y • constSpatialL2 d 1 := by
  rw [constSpatialL2_def, constSpatialL2_def]
  change MeasureTheory.Lp.constₗ 2 (cubeMeasure d) ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) =
    y • MeasureTheory.Lp.constₗ 2 (cubeMeasure d) ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  rw [← map_smul]
  congr 1
  ext i
  simp

theorem inner_constSpatialL2_one (d : ℕ) (y : ℝ) :
    ⟪constSpatialL2 d 1, constSpatialL2 d y⟫_ℝ = y := by
  rw [constSpatialL2_smul d y, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_constSpatialL2]
  norm_num

@[simp]
theorem spatialAvgFunctional_functionalToOperator (d : ℕ) {din : ℕ} (𝒦 : Set (SpatialL2 d din))
    (g : C(𝒦, ℝ)) :
    spatialAvgFunctional d 𝒦 (functionalToOperator 𝒦 g) = g := by
  ext u
  simp [inner_constSpatialL2_one]

theorem abs_spatialAvgFunctional_sub_le (d : ℕ) {din : ℕ} (𝒦 : Set (SpatialL2 d din))
    (Ψ : C(𝒦, SpatialL2 d 1)) (g : C(𝒦, ℝ)) (u : 𝒦) :
    |spatialAvgFunctional d 𝒦 Ψ u - g u| ≤ ‖Ψ u - functionalToOperator 𝒦 g u‖ := by
  have hdiff : spatialAvgFunctional d 𝒦 Ψ u - g u =
      ⟪constSpatialL2 d 1, Ψ u - functionalToOperator 𝒦 g u⟫_ℝ := by
    rw [spatialAvgFunctional_apply, functionalToOperator_apply, inner_sub_right,
      inner_constSpatialL2_one]
  rw [hdiff]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_constSpatialL2]; simp)

theorem dist_spatialAvgFunctional_le (d : ℕ) {din : ℕ} (𝒦 : Set (SpatialL2 d din))
    [CompactSpace 𝒦] (Ψ₁ Ψ₂ : C(𝒦, SpatialL2 d 1)) :
    dist (spatialAvgFunctional d 𝒦 Ψ₁) (spatialAvgFunctional d 𝒦 Ψ₂) ≤ dist Ψ₁ Ψ₂ := by
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦ ?_
  rw [Real.dist_eq, spatialAvgFunctional_apply, spatialAvgFunctional_apply, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_constSpatialL2, abs_one, one_mul, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist u

theorem norm_sq_toLp_continuousMap {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : C(α, ℝ)) :
    ‖ContinuousMap.toLp (p := 2) μ ℝ f‖ ^ 2 = ∫ u : α, (f u) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [sq]

theorem norm_toLp_spatialAvgFunctional_sub_le (d : ℕ) {din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦)
    [IsProbabilityMeasure μ] (Ψ : C(𝒦, SpatialL2 d 1)) (g : C(𝒦, ℝ)) :
    ‖ContinuousMap.toLp (p := 2) μ ℝ (spatialAvgFunctional d 𝒦 Ψ) -
        ContinuousMap.toLp (p := 2) μ ℝ g‖ ≤
      Real.sqrt (populationRisk μ Ψ (functionalToOperator 𝒦 g)) := by
  rw [← map_sub, ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_toLp_continuousMap, populationRisk_def]
  have h1 : Integrable (fun u : 𝒦 ↦ ((spatialAvgFunctional d 𝒦 Ψ - g) u) ^ 2) μ :=
    (((spatialAvgFunctional d 𝒦 Ψ - g).continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono h1 (integrable_sq_norm_sub μ Ψ (functionalToOperator 𝒦 g)) fun u ↦ ?_
  have habs := abs_spatialAvgFunctional_sub_le d 𝒦 Ψ g u
  rw [ContinuousMap.coe_sub, Pi.sub_apply, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private def supportExtFun {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [MeasurableSpace 𝒦]
    (μ : Measure 𝒦) (f : C(μ.support, ℝ)) : 𝒦 → ℝ :=
  fun u ↦ @dite ℝ (u ∈ μ.support) (Classical.propDecidable _) (fun hu ↦ f ⟨u, hu⟩) (fun _ ↦ 0)

private lemma supportExtFun_of_mem {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [MeasurableSpace 𝒦]
    (μ : Measure 𝒦) (f : C(μ.support, ℝ)) {u : 𝒦} (hu : u ∈ μ.support) :
    supportExtFun μ f u = f ⟨u, hu⟩ := by
  dsimp [supportExtFun]
  split_ifs
  rfl

private lemma supportExtFun_of_notMem {d din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    [MeasurableSpace 𝒦] (μ : Measure 𝒦) (f : C(μ.support, ℝ)) {u : 𝒦}
    (hu : u ∉ μ.support) :
    supportExtFun μ f u = 0 := by
  dsimp [supportExtFun]
  split_ifs
  rfl

private lemma measurable_supportExtFun {d din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦)
    (f : C(μ.support, ℝ)) :
    Measurable (supportExtFun μ f) := by
  classical
  have _ : CompactSpace μ.support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  refine measurable_of_isClosed fun s hs ↦ ?_
  have hpre : supportExtFun μ f ⁻¹' s =
      (Subtype.val '' (f ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (μ.support)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ μ.support
    · rw [Set.mem_preimage, supportExtFun_of_mem μ f hu, Set.mem_union]
      constructor
      · intro hfu; exact Or.inl ⟨⟨u, hu⟩, hfu, rfl⟩
      · rintro (⟨⟨v, hv⟩, hfv, hvu⟩ | h0)
        · have hsub : (⟨u, hu⟩ : μ.support) = ⟨v, hv⟩ := Subtype.ext hvu.symm
          rwa [hsub]
        · split_ifs at h0 with hs0
          · exact False.elim (h0 hu)
          · exact False.elim h0
    · rw [Set.mem_preimage, supportExtFun_of_notMem μ f hu, Set.mem_union]
      by_cases h0 : (0 : ℝ) ∈ s
      · have hmem : u ∈ (if (0 : ℝ) ∈ s then (μ.support)ᶜ else ∅) := by
          split_ifs
          exact hu
        exact ⟨fun _ ↦ Or.inr hmem, fun _ ↦ h0⟩
      · have hnotmem : u ∉ (if (0 : ℝ) ∈ s then (μ.support)ᶜ else ∅) := by
          split_ifs
          exact Set.notMem_empty u
        refine ⟨fun hs0 ↦ False.elim (h0 hs0), ?_⟩
        rintro (⟨⟨v, hv⟩, -, hvu⟩ | hbad)
        · exact False.elim (hu (hvu ▸ hv))
        · exact False.elim (hnotmem hbad)
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · have hcomp_s : IsCompact (f ⁻¹' s) := (hs.preimage f.continuous).isCompact
    exact (hcomp_s.image continuous_subtype_val).isClosed.measurableSet
  · split_ifs
    · exact Measure.isClosed_support.isOpen_compl.measurableSet
    · exact MeasurableSet.empty

private lemma memLp_supportExtFun {d din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦)
    [IsProbabilityMeasure μ] [CompactSpace μ.support] (f : C(μ.support, ℝ)) :
    MemLp (supportExtFun μ f) 2 μ := by
  refine MemLp.of_bound (measurable_supportExtFun μ f).aestronglyMeasurable ‖f‖ ?_
  refine Eventually.of_forall fun u ↦ ?_
  by_cases hu : u ∈ μ.support
  · rw [supportExtFun_of_mem μ f hu]
    exact ContinuousMap.norm_coe_le_norm f ⟨u, hu⟩
  · rw [supportExtFun_of_notMem μ f hu, norm_zero]
    exact norm_nonneg f

private lemma norm_toLp_supportExtFun_le {d din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    [CompactSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦)
    [IsProbabilityMeasure μ] [CompactSpace μ.support] (f : C(μ.support, ℝ)) :
    ‖(memLp_supportExtFun μ f).toLp (supportExtFun μ f)‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
  refine (eLpNorm_le_of_ae_bound (C := ‖f‖)
    (measurable_supportExtFun μ f).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)).trans ?_
  · by_cases hu : u ∈ μ.support
    · rw [supportExtFun_of_mem μ f hu]
      exact ContinuousMap.norm_coe_le_norm f ⟨u, hu⟩
    · rw [supportExtFun_of_notMem μ f hu, norm_zero]
      exact norm_nonneg f
  · simp [measure_univ]

/-- Canonical bounded linear embedding `C(supp μ, ℝ) →L[ℝ] Lp ℝ 2 μ` extending each continuous
function on `μ.support` by zero outside `μ.support`. Always injective for every probability
measure `μ` on a compact subset `𝒦`. -/
def supportToLp {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    [CompactSpace μ.support] :
    C(μ.support, ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ({ toFun := fun f ↦ (memLp_supportExtFun μ f).toLp (supportExtFun μ f)
     map_add' := fun f g ↦ by
       have heq : supportExtFun μ (f + g) = supportExtFun μ f + supportExtFun μ g := by
         ext u
         by_cases hu : u ∈ μ.support
         · simp [supportExtFun_of_mem, hu]
         · simp [supportExtFun_of_notMem, hu]
       rw [← MemLp.toLp_add (memLp_supportExtFun μ f) (memLp_supportExtFun μ g)]
       exact Lp.ext ((MemLp.coeFn_toLp (memLp_supportExtFun μ (f + g))).trans
         (EventuallyEq.of_eq heq) |>.trans
         (MemLp.coeFn_toLp ((memLp_supportExtFun μ f).add (memLp_supportExtFun μ g))).symm)
     map_smul' := fun c f ↦ by
       have heq : supportExtFun μ (c • f) = c • supportExtFun μ f := by
         ext u
         by_cases hu : u ∈ μ.support
         · simp [supportExtFun_of_mem, hu]
         · simp [supportExtFun_of_notMem, hu]
       rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_supportExtFun μ f)]
       exact Lp.ext ((MemLp.coeFn_toLp (memLp_supportExtFun μ (c • f))).trans
         (EventuallyEq.of_eq heq) |>.trans
         (MemLp.coeFn_toLp ((memLp_supportExtFun μ f).const_smul c)).symm) } :
      C(μ.support, ℝ) →ₗ[ℝ] Lp ℝ 2 μ).mkContinuous
    1 (fun f ↦ (norm_toLp_supportExtFun_le μ f).trans_eq (one_mul _).symm)

private lemma supportToLp_apply {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    [CompactSpace μ.support] (f : C(μ.support, ℝ)) :
    supportToLp μ f = (memLp_supportExtFun μ f).toLp (supportExtFun μ f) := rfl

theorem injective_supportToLp {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    [CompactSpace μ.support] :
    Function.Injective (supportToLp μ) := by
  intro f₁ f₂ hfeq
  have hae : supportExtFun μ f₁ =ᵐ[μ] supportExtFun μ f₂ := by
    have h1 : (supportToLp μ f₁ : 𝒦 → ℝ) =ᵐ[μ] supportExtFun μ f₁ := by
      rw [supportToLp_apply]; exact MemLp.coeFn_toLp (memLp_supportExtFun μ f₁)
    have h2 : (supportToLp μ f₂ : 𝒦 → ℝ) =ᵐ[μ] supportExtFun μ f₂ := by
      rw [supportToLp_apply]; exact MemLp.coeFn_toLp (memLp_supportExtFun μ f₂)
    exact h1.symm.trans (EventuallyEq.trans (by rw [hfeq]) h2)
  by_contra hne
  have hex : ∃ x : μ.support, f₁ x ≠ f₂ x := by
    by_contra! hall; exact hne (ContinuousMap.ext hall)
  rcases hex with ⟨x, hx⟩
  set W : Set μ.support := {y : μ.support | f₁ y ≠ f₂ y}
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun y : μ.support ↦ f₁ y - f₂ y) := f₁.continuous.sub f₂.continuous
    have heq : W = (fun y : μ.support ↦ f₁ y - f₂ y) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext y; simp [W, sub_eq_zero]
    rw [heq]
    exact isOpen_compl_singleton.preimage hcont
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hW_open
  have hxU : x.1 ∈ U := by
    change x ∈ Subtype.val ⁻¹' U
    rw [hU_eq]; exact hx
  have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall x.1).mp x.2 U (hU_open.mem_nhds hxU)
  have hμ_compl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  have hU_inter_pos : 0 < μ (U ∩ μ.support) := by
    by_contra! hle
    have h0 : μ (U ∩ μ.support) = 0 := le_antisymm hle bot_le
    have hsub : U ⊆ (U ∩ μ.support) ∪ μ.supportᶜ := fun u hu ↦ by
      by_cases hus : u ∈ μ.support
      · exact Or.inl ⟨hu, hus⟩
      · exact Or.inr hus
    have hμU0 : μ U ≤ 0 := (measure_mono hsub).trans
      ((measure_union_le _ _).trans (by rw [h0, hμ_compl, add_zero]))
    exact hμU_pos.not_ge hμU0
  have hsub_diff : U ∩ μ.support ⊆ {u : 𝒦 | supportExtFun μ f₁ u ≠ supportExtFun μ f₂ u} := by
    rintro u ⟨huU, hus⟩
    have huW : (⟨u, hus⟩ : μ.support) ∈ W := by
      rw [← hU_eq]; exact huU
    change f₁ ⟨u, hus⟩ ≠ f₂ ⟨u, hus⟩ at huW
    change supportExtFun μ f₁ u ≠ supportExtFun μ f₂ u
    rwa [supportExtFun_of_mem μ f₁ hus, supportExtFun_of_mem μ f₂ hus]
  rw [EventuallyEq, ae_iff] at hae
  have hpos_diff : 0 < μ {u : 𝒦 | supportExtFun μ f₁ u ≠ supportExtFun μ f₂ u} :=
    hU_inter_pos.trans_le (measure_mono hsub_diff)
  exact hpos_diff.ne' hae

theorem supportToLp_restrict_eq {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    [CompactSpace μ.support] (g : C(𝒦, ℝ)) :
    supportToLp μ (g.comp ⟨Subtype.val, continuous_subtype_val⟩) =
      ContinuousMap.toLp (p := 2) μ ℝ g := by
  refine Lp.ext ?_
  have h1 : (supportToLp μ (g.comp ⟨Subtype.val, continuous_subtype_val⟩) : 𝒦 → ℝ) =ᵐ[μ]
      supportExtFun μ (g.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
    rw [supportToLp_apply]
    exact MemLp.coeFn_toLp (memLp_supportExtFun μ _)
  have h2 : (ContinuousMap.toLp (p := 2) μ ℝ g : 𝒦 → ℝ) =ᵐ[μ] g :=
    ContinuousMap.coeFn_toLp (p := 2) μ g
  have h3 : supportExtFun μ (g.comp ⟨Subtype.val, continuous_subtype_val⟩) =ᵐ[μ] g := by
    filter_upwards [Measure.support_mem_ae] with u hu
    rw [supportExtFun_of_mem μ _ hu]
    rfl
  exact h1.trans (h3.trans h2.symm)

private lemma totallyBounded_fnoApproxUnitBall {d din dout : ℕ} (hd : 1 ≤ d)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ} (hγ : 0 < γ) :
    TotallyBounded (fnoApproxUnitBall (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 γ) := by
  rw [Metric.totallyBounded_iff]
  intro r hr
  set ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  set m : ℕ := max (Nat.ceil (ε ^ (-(1 / γ)))) (max 1 (max din dout))
  have hm : 1 ≤ m := (le_max_left 1 _).trans (le_max_right _ _)
  have hdin : din ≤ m := ((le_max_left din dout).trans (le_max_right 1 _)).trans (le_max_right _ _)
  have hdout : dout ≤ m :=
    ((le_max_right din dout).trans (le_max_right 1 _)).trans (le_max_right _ _)
  have hm_eps : ε ^ (-(1 / γ)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hm_rpow : (m : ℝ) ^ (-γ) ≤ ε := by
    have h1 : (m : ℝ) ^ (-γ) ≤ (ε ^ (-(1 / γ))) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) hm_eps (by linarith)
    have h2 : (ε ^ (-(1 / γ))) ^ (-γ) = ε := by
      rw [← Real.rpow_mul hε.le, show -(1 / γ) * -γ = 1 by field_simp [hγ.ne'], Real.rpow_one]
    exact h1.trans_eq h2
  have h𝒦 : IsCompact 𝒦 := isCompact_iff_compactSpace.mpr inferInstance
  have hS_comp : IsCompact (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigma hd σ hσ hσ0 h𝒦 m
  have hS_ne : (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout⟩
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    (Metric.totallyBounded_iff.mp hS_comp.totallyBounded) (r / 4) (by positivity)
  refine ⟨t, ht_fin, fun G hG ↦ ?_⟩
  obtain ⟨Ψ, hΨ_mem, hΨ_dist⟩ := bestApproxDist_attained hS_comp hS_ne G
  have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 :=
    fnoApproxSemiNorm_le_of_mem_fnoApproxUnitBall hG
  let mPlus : ℕ+ := ⟨m, hm⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_nat : (mPlus : ℕ) = m := rfl
  have hmul :=
    mul_rpow_bestApproxDist_le_fnoApproxSemiNorm (mem_fnoApproxUnitBall_iff.mp hG).1 mPlus
  have hdist_GΨ : dist G Ψ ≤ ε := by
    have hbest_le : bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ (m : ℝ) ^ (-γ) := by
      calc bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G
          = (m : ℝ) ^ (-γ) *
              ((mPlus : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 mPlus) G) := by
            rw [hm_nat, ← mul_assoc, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero,
              one_mul]
        _ ≤ (m : ℝ) ^ (-γ) * fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G :=
            mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hm_pos.le _)
        _ ≤ (m : ℝ) ^ (-γ) * 1 := mul_le_mul_of_nonneg_left hsemi_le1 (Real.rpow_nonneg hm_pos.le _)
        _ = (m : ℝ) ^ (-γ) := mul_one _
    exact hΨ_dist.symm ▸ (hbest_le.trans hm_rpow)
  have hΨ_cov : Ψ ∈ ⋃ c ∈ t, Metric.ball c (r / 4) := ht_cov hΨ_mem
  rcases Set.mem_iUnion₂.mp hΨ_cov with ⟨c, hc_mem, hc_ball⟩
  refine Set.mem_iUnion₂.mpr ⟨c, hc_mem, ?_⟩
  rw [Metric.mem_ball] at hc_ball ⊢
  calc dist G c ≤ dist G Ψ + dist Ψ c := dist_triangle G Ψ c
    _ < ε + r / 4 := add_lt_add_of_le_of_lt hdist_GΨ hc_ball
    _ < r := by dsimp [ε]; linarith

private lemma isCompact_closure_restrict_fnoFunctionalUnitBall {d din : ℕ} (hd : 1 ≤ d)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] [MeasurableSpace 𝒦]
    (μ : Measure 𝒦) [CompactSpace μ.support] {γ : ℝ} (hγ : 0 < γ) :
    IsCompact (closure ((fun g : C(𝒦, ℝ) ↦
      g.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(μ.support, 𝒦))) ''
      fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ)) := by
  have htb_U := totallyBounded_fnoApproxUnitBall (dout := 1) hd hσ hσ0 (𝒦 := 𝒦) hγ
  have hlip_avg : LipschitzWith 1 (spatialAvgFunctional d 𝒦) :=
    LipschitzWith.of_dist_le_mul fun Ψ₁ Ψ₂ ↦ by
      rw [NNReal.coe_one, one_mul]; exact dist_spatialAvgFunctional_le d 𝒦 Ψ₁ Ψ₂
  have htb_avg : TotallyBounded ((spatialAvgFunctional d 𝒦) ''
      fnoApproxUnitBall (dout := 1) σ hσ hσ0 𝒦 γ) :=
    htb_U.image hlip_avg.uniformContinuous
  have hsub_func : fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ ⊆
      (spatialAvgFunctional d 𝒦) '' fnoApproxUnitBall (dout := 1) σ hσ hσ0 𝒦 γ := fun g hg ↦
    ⟨functionalToOperator 𝒦 g, mem_fnoFunctionalUnitBall_iff.mp hg,
      spatialAvgFunctional_functionalToOperator d 𝒦 g⟩
  have htb_func : TotallyBounded (fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ) :=
    htb_avg.subset hsub_func
  let res : C(𝒦, ℝ) → C(μ.support, ℝ) := fun g ↦ g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hlip_res : LipschitzWith 1 res :=
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      refine (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦ ?_
      exact ContinuousMap.dist_apply_le_dist u.1
  have htb_res : TotallyBounded (res '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ) :=
    htb_func.image hlip_res.uniformContinuous
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_res.closure, isClosed_closure.isComplete⟩

/-- Point evaluation map on $L^2_\mu$ induced by inverting the injective compact-factorization
embedding `supportToLp μ : C(supp μ, ℝ) →L[ℝ] Lp ℝ 2 μ` on the closure of the restricted
functional unit ball `fnoFunctionalUnitBall`. -/
def functionalLpEval {d din : ℕ} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] (μ : Measure 𝒦) [IsProbabilityMeasure μ]
    (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0) (γ : ℝ) :
    Lp ℝ 2 μ → μ.support → ℝ :=
  have _ : CompactSpace μ.support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  fun h u ↦ (Function.invFunOn (supportToLp μ)
    (closure ((fun g : C(𝒦, ℝ) ↦
      g.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(μ.support, 𝒦))) ''
      fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ)) h) u

/-- For $d \ge 1$, $\gamma > 0$, and compact nonempty
$\mathcal{K} \subset L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{in}}})$, there exists a constant
$C = C(d, \mathcal{K}, \gamma) > 0$ independent of $\mu$ and $n \ge 1$ such that the projected
scalar ERM decoder achieves $L^2_\mu$ error $\le C n^{-1/(2(1 + 8/\gamma))}$ on
$\mathcal{U}(\mathcal{A}^\gamma_0)$, and the continuous and sampling nonlinear $n$-widths of
$K = \mathcal{U}(\mathcal{A}^\gamma_0) \subset L^2_\mu$ satisfy
$d_n(K)_{L^2_\mu} \le s_n(K)_{L^2_\mu} \le C n^{-1/(2(1 + 8/\gamma))}$. -/
theorem cor_fno_functional {d din : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty)
    [MeasurableSpace 𝒦] [BorelSpace 𝒦] {γ : ℝ} (hγ : 0 < γ) :
    have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure 𝒦) [IsProbabilityMeasure μ] {n : ℕ}, 1 ≤ n →
      let K : Set (Lp ℝ 2 μ) :=
        (ContinuousMap.toLp (p := 2) μ ℝ) '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ
      let eval := functionalLpEval μ σ hσ hσ0 γ
      ∃ (m : ℕ) (u : Fin n → μ.support) (D : (Fin n → ℝ) → C(𝒦, ℝ)),
        1 ≤ m ∧
        (∀ y : Fin n → ℝ, ∃ Ψ ∈ fnoSigma (d := d) (din := din) (dout := 1) σ hσ hσ0 𝒦 m,
          D y = spatialAvgFunctional d 𝒦 Ψ) ∧
        (∀ g ∈ fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ,
          ‖ContinuousMap.toLp (p := 2) μ ℝ g -
              ContinuousMap.toLp (p := 2) μ ℝ (D (fun j ↦ g (u j).1))‖ ≤
            C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ))))) ∧
        (∀ g ∈ fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ, ∀ z : μ.support,
          eval (ContinuousMap.toLp (p := 2) μ ℝ g) z = g z.1) ∧
        contNonlinearWidth K n ≤ samplingNonlinearWidth K eval n ∧
        samplingNonlinearWidth K eval n ≤ C * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  obtain ⟨C₀, hC₀_pos, hthm⟩ :=
    thm_fno (d := d) (din := din) (dout := 1) hd hσ hσ0 h𝒦 h𝒦_ne hγ
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun μ _ n hn ↦ ?_⟩
  have _ : CompactSpace μ.support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  have _ : Nonempty μ.support :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)).to_subtype
  obtain ⟨m, u, D_op, hm, hu_supp, hD_mem, hrate⟩ := hthm μ hn
  let u_supp : Fin n → μ.support := fun j ↦ ⟨u j, hu_supp j⟩
  let D : (Fin n → ℝ) → C(𝒦, ℝ) :=
    fun y ↦ spatialAvgFunctional d 𝒦 (D_op (fun j ↦ constSpatialL2 d (y j)))
  have hD_avg : ∀ y : Fin n → ℝ,
      ∃ Ψ ∈ fnoSigma (d := d) (din := din) (dout := 1) σ hσ hσ0 𝒦 m,
        D y = spatialAvgFunctional d 𝒦 Ψ :=
    fun y ↦ ⟨D_op (fun j ↦ constSpatialL2 d (y j)), hD_mem _, rfl⟩
  have hg_err : ∀ g ∈ fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ,
      ‖ContinuousMap.toLp (p := 2) μ ℝ g -
          ContinuousMap.toLp (p := 2) μ ℝ (D (fun j ↦ g (u_supp j).1))‖ ≤
        Real.sqrt C₀ * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
    intro g hg
    have hG_ball : functionalToOperator 𝒦 g ∈ fnoApproxUnitBall (dout := 1) σ hσ hσ0 𝒦 γ :=
      mem_fnoFunctionalUnitBall_iff.mp hg
    have hsqrt := (hrate (functionalToOperator 𝒦 g) hG_ball).2.1
    have hproj := norm_toLp_spatialAvgFunctional_sub_le d μ
      (D_op (fun j ↦ functionalToOperator 𝒦 g (u j))) g
    rw [norm_sub_rev]
    simpa only [D, u_supp, functionalToOperator_apply] using hproj.trans hsqrt
  let res : C(𝒦, ℝ) → C(μ.support, ℝ) := fun g ↦ g.comp ⟨Subtype.val, continuous_subtype_val⟩
  let K_Z : Set C(μ.support, ℝ) := res '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ
  have hK_Z_comp : IsCompact (closure K_Z) :=
    isCompact_closure_restrict_fnoFunctionalUnitBall hd hσ hσ0 μ hγ
  have hK_eq : (ContinuousMap.toLp (p := 2) μ ℝ) '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ =
      supportToLp μ '' K_Z := by
    ext h
    simp only [Set.mem_image, K_Z, res]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.comp ⟨Subtype.val, continuous_subtype_val⟩, ⟨g, hg, rfl⟩,
        supportToLp_restrict_eq μ g⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, (supportToLp_restrict_eq μ g).symm⟩
  let evalZ : C(μ.support, ℝ) → μ.support → ℝ := fun f z ↦ f z
  have hevalZ_cont : ∀ z : μ.support, ContinuousOn (fun f : C(μ.support, ℝ) ↦ evalZ f z)
      (closure K_Z) := fun z ↦
    (Metric.continuous_iff.mpr fun _ ε hε ↦
      ⟨ε, hε, fun {_} h ↦ (ContinuousMap.dist_apply_le_dist z).trans_lt h⟩).continuousOn
  have hbridge := contNonlinearWidth_le_samplingNonlinearWidth_of_compact_factorization
    (supportToLp μ) (injective_supportToLp μ) hK_Z_comp evalZ hevalZ_cont n
  have heval_eq : functionalLpEval μ σ hσ hσ0 γ =
      fun x ω ↦ evalZ (Function.invFunOn (supportToLp μ) (closure K_Z) x) ω := rfl
  have heval_pt : ∀ g ∈ fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ, ∀ z : μ.support,
      functionalLpEval μ σ hσ hσ0 γ (ContinuousMap.toLp (p := 2) μ ℝ g) z = g z.1 := by
    intro g hg z
    rw [heval_eq, ← supportToLp_restrict_eq μ g]
    exact hbridge.1 (res g) (subset_closure ⟨g, hg, rfl⟩) z
  let dec : EuclideanSpace ℝ (Fin n) → Lp ℝ 2 μ :=
    fun y ↦ ContinuousMap.toLp (p := 2) μ ℝ (D y)
  have hrate_nonneg : 0 ≤ Real.sqrt C₀ * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by positivity
  have hs_le : samplingNonlinearWidth
      ((ContinuousMap.toLp (p := 2) μ ℝ) '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ)
      (functionalLpEval μ σ hσ hσ0 γ) n ≤
      Real.sqrt C₀ * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / γ)))) := by
    refine samplingNonlinearWidth_le_of_forall_dist_le u_supp dec hrate_nonneg ?_
    rintro h ⟨g, hg, rfl⟩
    have hvec : sampleEvalVec (functionalLpEval μ σ hσ hσ0 γ) u_supp
        (ContinuousMap.toLp (p := 2) μ ℝ g) =
        WithLp.toLp 2 (fun j : Fin n ↦ g (u_supp j).1) := by
      ext j
      rw [sampleEvalVec_apply, heval_pt g hg (u_supp j)]
    rw [hvec, dist_eq_norm]
    exact hg_err g hg
  have hd_le_s : contNonlinearWidth
      ((ContinuousMap.toLp (p := 2) μ ℝ) '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ) n ≤
      samplingNonlinearWidth
        ((ContinuousMap.toLp (p := 2) μ ℝ) '' fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ)
        (functionalLpEval μ σ hσ hσ0 γ) n := by
    rw [hK_eq, heval_eq]
    exact hbridge.2
  exact ⟨m, u_supp, D, hm, hD_avg, hg_err, heval_pt, hd_le_s, hs_le⟩

end FunctionalCorollary

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Sequence $u_k = 2^{-k} e_k \in L^2((0, 1); \mathbb{R})$ of scaled orthonormal Fourier modes
used to build an infinite-dimensional compact input set. -/
def nondegSeq (k : ℕ) : SpatialL2 1 1 :=
  ((1 / 2 : ℝ) ^ k) • trigModeVecLp 1 1 (fun _ ↦ k) 0

theorem norm_nondegSeq (k : ℕ) : ‖nondegSeq k‖ = (1 / 2 : ℝ) ^ k := by
  have he : ‖trigModeVecLp 1 1 (fun _ : Fin 1 ↦ (k : ℤ)) 0‖ = 1 :=
    (orthonormal_trigModeVec 1 1).1 ((fun _ ↦ (k : ℤ)), (0 : Fin 1))
  rw [nondegSeq, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem tendsto_nondegSeq : Tendsto nondegSeq atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_nondegSeq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Infinite-dimensional compact subset $\mathcal{K}_{\mathrm{nd}} = \{0\} \cup \{2^{-k} e_k\}$
of $L^2((0, 1); \mathbb{R})$. -/
def nondegCompact : Set (SpatialL2 1 1) :=
  insert 0 (Set.range nondegSeq)

theorem zero_mem_nondegCompact : (0 : SpatialL2 1 1) ∈ nondegCompact :=
  Set.mem_insert 0 _

theorem nondegSeq_mem_nondegCompact (k : ℕ) : nondegSeq k ∈ nondegCompact :=
  Set.mem_insert_of_mem _ ⟨k, rfl⟩

theorem isCompact_nondegCompact : IsCompact nondegCompact :=
  tendsto_nondegSeq.isCompact_insert_range

theorem nonempty_nondegCompact : nondegCompact.Nonempty :=
  ⟨0, zero_mem_nondegCompact⟩

theorem linearIndependent_nondegSeq : LinearIndependent ℝ nondegSeq := by
  have horth : Orthonormal ℝ (fun k : ℕ ↦ trigModeVecLp 1 1 (fun _ : Fin 1 ↦ (k : ℤ)) 0) := by
    refine (orthonormal_trigModeVec 1 1).comp (fun k : ℕ ↦ ((fun _ : Fin 1 ↦ (k : ℤ)), 0)) ?_
    intro a b hab
    have h0 := congrArg (fun p : (Fin 1 → ℤ) × Fin 1 ↦ p.1 0) hab
    exact Nat.cast_injective h0
  have hli := horth.linearIndependent
  refine LinearIndependent.units_smul hli fun k ↦
    Units.mk0 ((1 / 2 : ℝ) ^ k) (pow_ne_zero k (by norm_num))

/-- Scoped Borel measurable space structure on `SpatialL2 1 1` for the non-vacuity measure. -/
scoped instance instMeasurableSpaceSpatialL2 : MeasurableSpace (SpatialL2 1 1) :=
  borel (SpatialL2 1 1)

/-- Scoped `BorelSpace` witness matching `instMeasurableSpaceSpatialL2`. -/
scoped instance instBorelSpaceSpatialL2 : BorelSpace (SpatialL2 1 1) := ⟨rfl⟩

private lemma nondegWeight_tsum : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = 1 := by
  rw [show (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = fun k ↦ (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k by
    ext k; rw [pow_succ']]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Full-support infinite discrete probability measure
$\mu_{\mathrm{nd}} = \sum_{k=0}^\infty 2^{-(k+1)} \delta_{u_k}$ on `nondegCompact`. -/
def nondegMeasure : Measure nondegCompact :=
  Measure.sum fun k : ℕ ↦
    (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac ⟨nondegSeq k, nondegSeq_mem_nondegCompact k⟩

theorem isProbabilityMeasure_nondegMeasure : IsProbabilityMeasure nondegMeasure := by
  refine ⟨?_⟩
  rw [nondegMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact nondegWeight_tsum

scoped instance instIsProbabilityMeasureNondegMeasure : IsProbabilityMeasure nondegMeasure :=
  isProbabilityMeasure_nondegMeasure

theorem support_nondegMeasure_eq_univ : nondegMeasure.support = Set.univ := by
  have hpt_pos : ∀ (k : ℕ) {U : Set nondegCompact}, U ∈ 𝓝
      (⟨nondegSeq k, nondegSeq_mem_nondegCompact k⟩ : nondegCompact) → 0 < nondegMeasure U := by
    intro k U hU
    obtain ⟨V, hVU, hV_open, hkV⟩ := _root_.mem_nhds_iff.mp hU
    let pt : nondegCompact := ⟨nondegSeq k, nondegSeq_mem_nondegCompact k⟩
    have hterm : ((2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac pt) V ≤ nondegMeasure V := by
      rw [nondegMeasure]
      refine (le_tsum (fun i : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (i + 1) •
        Measure.dirac (⟨nondegSeq i, nondegSeq_mem_nondegCompact i⟩ : nondegCompact)) V) k).trans
        (Measure.le_sum_apply _ V)
    have hdir : ((2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac pt) V = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' pt hV_open.measurableSet,
        Set.indicator_of_mem hkV, Pi.one_apply, mul_one]
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    exact hpos.trans_le ((hdir ▸ hterm).trans (measure_mono hVU))
  ext x
  simp only [Set.mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  rcases x with ⟨xval, hxval⟩
  rcases hxval with rfl | ⟨k, rfl⟩
  · obtain ⟨V, hVU, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hU
    have htend : Tendsto (fun k : ℕ ↦
        (⟨nondegSeq k, nondegSeq_mem_nondegCompact k⟩ : nondegCompact))
        atTop (𝓝 ⟨0, zero_mem_nondegCompact⟩) :=
      tendsto_subtype_rng.mpr tendsto_nondegSeq
    obtain ⟨k, hk⟩ := (htend.eventually (hV_open.mem_nhds h0V)).exists
    exact (hpt_pos k (hV_open.mem_nhds hk)).trans_le (measure_mono hVU)
  · exact hpt_pos k hU

/-- Concrete non-zero, non-constant ReLU FNO scalar functional
$g_1(u) = \max(0, \mathrm{Re}\,\hat{u}(0)_0)$ on `nondegCompact`. -/
def witnessFunctional : C(nondegCompact, ℝ) where
  toFun u := max 0 (complexFourierCoeff u.1 0 0).re
  continuous_toFun := by
    have hfc : Continuous (fun u : nondegCompact ↦ (complexFourierCoeff u.1 0 0).re) := by
      simp_rw [complexFourierCoeff_zero_eq_inner_constSpatialL2]
      exact continuous_const.inner continuous_subtype_val
    exact continuous_const.max hfc

/-- Constant-output lift of `witnessFunctional` to `C(nondegCompact, SpatialL2 1 1)`. -/
def witnessOperator : C(nondegCompact, SpatialL2 1 1) :=
  functionalToOperator nondegCompact witnessFunctional

private abbrev witnessFNOArch : FNOArch := ⟨1, 1, 1, 1, 1, 1⟩

private def witnessFNOParams : FNOParams witnessFNOArch where
  lift _ _ := 1
  layers _ :=
    { W := 0
      Phat := fun _ _ _ ↦ 1
      bhat := 0
      Phat_neg := fun _ _ _ ↦ by simp
      bhat_neg := fun _ _ ↦ by simp }
  proj _ _ := 1

private lemma norm_witnessFNOParams_le : ‖witnessFNOParams‖ ≤ 1 := by
  have h1 : ∀ c : ℝ, ‖fun _ _ : Fin 1 ↦ c‖₊ = ‖c‖₊ := fun c ↦ by
    have ha : ‖fun _ : Fin 1 ↦ c‖₊ = ‖c‖₊ := by
      rw [Pi.nnNorm_def, Finset.sup_const (Finset.univ_nonempty (α := Fin 1))]
    rw [Pi.nnNorm_def]; simp_rw [ha, Finset.sup_const (Finset.univ_nonempty (α := Fin 1))]
  have h1C : ‖fun _ _ : Fin 1 ↦ (1 : ℂ)‖₊ = 1 := by
    have ha : ‖fun _ : Fin 1 ↦ (1 : ℂ)‖₊ = 1 := by
      rw [Pi.nnNorm_def, Finset.sup_const (Finset.univ_nonempty (α := Fin 1)), nnNorm_one]
    rw [Pi.nnNorm_def]; simp_rw [ha, Finset.sup_const (Finset.univ_nonempty (α := Fin 1))]
  have hlift : ‖witnessFNOParams.lift‖ ≤ 1 := by
    change ((‖fun _ _ : Fin 1 ↦ (1 : ℝ)‖₊ : ℝ≥0) : ℝ) ≤ 1
    rw [h1 1, nnNorm_one, NNReal.coe_one]
  have hproj : ‖witnessFNOParams.proj‖ ≤ 1 := by
    change ((‖fun _ _ : Fin 1 ↦ (1 : ℝ)‖₊ : ℝ≥0) : ℝ) ≤ 1
    rw [h1 1, nnNorm_one, NNReal.coe_one]
  have hlayer0 : ‖witnessFNOParams.layers (0 : Fin 1)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_layerParams_eq]
    have hW : ‖(witnessFNOParams.layers (0 : Fin 1)).W‖ = 0 := by simp [witnessFNOParams]
    have hb : ‖(witnessFNOParams.layers (0 : Fin 1)).bhat‖ = 0 := by simp [witnessFNOParams]
    have hP : ‖(witnessFNOParams.layers (0 : Fin 1)).Phat‖ ≤ 1 := by
      change ((‖fun _ : FourierModeIdx 1 1 ↦ fun _ _ : Fin 1 ↦ (1 : ℂ)‖₊ : ℝ≥0) : ℝ) ≤ 1
      rw [Pi.nnNorm_def]
      refine le_trans (by
        have hs : (Finset.univ : Finset (FourierModeIdx 1 1)).sup
            (fun _ ↦ ‖fun _ _ : Fin 1 ↦ (1 : ℂ)‖₊) ≤ 1 :=
          Finset.sup_le fun _ _ ↦ by rw [h1C]
        exact_mod_cast hs) le_rfl
    rw [hW, hb]
    exact max_le (by norm_num) (max_le hP (by norm_num))
  have hlayers : ‖witnessFNOParams.layers‖ ≤ 1 := by
    change ((‖witnessFNOParams.layers‖₊ : ℝ≥0) : ℝ) ≤ 1
    rw [Pi.nnNorm_def]
    have hs : (Finset.univ : Finset (Fin 1)).sup (fun i ↦ ‖witnessFNOParams.layers i‖₊) ≤ 1 :=
      Finset.sup_le fun i _ ↦ by fin_cases i; exact hlayer0
    exact_mod_cast hs
  rw [norm_fnoParams_eq]
  exact max_le hlift (max_le hlayers hproj)

private lemma pointwiseMat_one_1D (v : SpatialL2 1 1) :
    pointwiseMat (fun _ _ : Fin 1 ↦ (1 : ℝ)) v = v := by
  ext1
  filter_upwards [pointwiseMat_coeFn (fun _ _ : Fin 1 ↦ (1 : ℝ)) v] with x hx
  rw [hx]
  ext i
  fin_cases i
  simp

private lemma evalFNO_witnessFNOParams (u : SpatialL2 1 1) :
    evalFNO (arch := witnessFNOArch) (fun t : ℝ ↦ max 0 t) lipschitzWith_relu
      witnessFNOParams u = constSpatialL2 1 (max 0 (complexFourierCoeff u 0 0).re) := by
  rw [evalFNO_def, evalPrefix_one_of_pos (arch := witnessFNOArch) (by decide),
    show witnessFNOParams.lift = (fun _ _ : Fin 1 ↦ (1 : ℝ)) from rfl,
    pointwiseMat_one_1D, evalLayer_def,
    show (witnessFNOParams.layers ⟨0, by decide⟩).W = 0 from rfl,
    show (witnessFNOParams.layers ⟨0, by decide⟩).bhat = 0 from rfl,
    pointwiseMat_zero_mat, spectralBias_zero, zero_add, add_zero]
  have hconv : spectralConv (witnessFNOParams.layers ⟨0, by decide⟩).Phat u =
      constSpatialL2 1 (complexFourierCoeff u 0 0).re := by
    rw [spectralConv_eq, complexExpandReal_singleton_zero]
    simp only [spectralConvCoeff_def, witnessFNOParams, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul]
  rw [hconv, pointwiseAct_constSpatialL2 1 (fun t : ℝ ↦ max 0 t) lipschitzWith_relu]
  exact pointwiseMat_one_1D _

theorem witnessOperator_mem_fnoApproxUnitBall :
    have _ : CompactSpace nondegCompact := isCompact_iff_compactSpace.mp isCompact_nondegCompact
    witnessOperator ∈ fnoApproxUnitBall (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
      nondegCompact 1 := by
  have _ : CompactSpace nondegCompact := isCompact_iff_compactSpace.mp isCompact_nondegCompact
  have hsigma1 : witnessOperator ∈ fnoSigma (d := 1) (din := 1) (dout := 1)
      (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0) nondegCompact 1 := by
    rw [mem_fnoSigma_iff]
    refine ⟨1, 1, 1, le_rfl, by simp, le_rfl, le_rfl, le_rfl, ?_⟩
    rw [mem_fnoClass_iff]
    refine ⟨le_rfl, le_rfl, le_rfl, witnessFNOParams,
      norm_witnessFNOParams_le.trans (Real.one_le_exp (by norm_num)), ?_⟩
    ext1 u
    rw [evalFNOContinuousMap_apply, witnessOperator, functionalToOperator_apply]
    exact (evalFNO_witnessFNOParams u.1).symm
  have hsigma_all : ∀ m : ℕ+, witnessOperator ∈ fnoSigma (d := 1) (din := 1) (dout := 1)
      (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0) nondegCompact m := by
    intro m
    rw [mem_fnoSigma_iff] at hsigma1 ⊢
    rcases hsigma1 with ⟨κ, dc, L, hκ, hκp, hdc_le, hL, hL_le, hclass⟩
    have hm1 : (1 : ℕ) ≤ (m : ℕ) := m.2
    refine ⟨κ, dc, L, hκ, hκp.trans hm1, hdc_le.trans hm1, hL, hL_le.trans hm1, ?_⟩
    rw [mem_fnoClass_iff] at hclass ⊢
    rcases hclass with ⟨hdc, hdin, hdout, θ, hθ, hΨ⟩
    have hexp : Real.exp ((1 : ℕ) : ℝ) ≤ Real.exp ((m : ℕ) : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast hm1)
    exact ⟨hdc, hdin, hdout, θ, hθ.trans hexp, hΨ⟩
  have hdist0 : ∀ m : ℕ+, bestApproxDist (fnoSigma (d := 1) (din := 1) (dout := 1)
      (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0) nondegCompact m)
      witnessOperator = 0 := by
    intro m
    exact le_antisymm ((bestApproxDist_le_dist (hsigma_all m)).trans_eq (dist_self _))
      (bestApproxDist_nonneg _ _)
  have hmem : MemFnoApproxSpace (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
      nondegCompact 1 witnessOperator := by
    rw [memFnoApproxSpace_iff]
    refine ⟨0, le_rfl, fun m ↦ ?_⟩
    rw [hdist0 m, zero_mul]
  have hsemi : fnoApproxSemiNorm (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
      nondegCompact 1 witnessOperator ≤ 0 := by
    refine fnoApproxSemiNorm_le_of_mem le_rfl fun m ↦ ?_
    rw [hdist0 m, zero_mul]
  have hnorm_op : ‖witnessOperator‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun u ↦ ?_
    rw [witnessOperator, functionalToOperator_apply, norm_constSpatialL2]
    have hu_norm : ‖u.1‖ ≤ 1 := by
      have hu_mem : u.1 = 0 ∨ u.1 ∈ Set.range nondegSeq := u.2
      rcases hu_mem with h0 | ⟨k, hk⟩
      · rw [h0, norm_zero]; norm_num
      · rw [← hk, norm_nondegSeq]
        exact pow_le_one₀ (by norm_num) (by norm_num)
    have hfc_abs : |(complexFourierCoeff u.1 0 0).re| ≤ 1 := by
      rw [complexFourierCoeff_zero_eq_inner_constSpatialL2]
      have h1 : ‖constSpatialL2 1 1‖ = 1 := by rw [norm_constSpatialL2, abs_one]
      calc |⟪constSpatialL2 1 1, u.1⟫_ℝ|
          ≤ ‖constSpatialL2 1 1‖ * ‖u.1‖ := abs_real_inner_le_norm _ _
        _ = ‖u.1‖ := by rw [h1, one_mul]
        _ ≤ 1 := hu_norm
    rw [witnessFunctional]
    simp only [ContinuousMap.coe_mk]
    exact abs_le.mpr ⟨by linarith [le_max_left 0 (complexFourierCoeff u.1 0 0).re],
      max_le zero_le_one (abs_le.mp hfc_abs).2⟩
  refine mem_fnoApproxUnitBall_iff.mpr ⟨hmem, ?_⟩
  rw [fnoApproxNorm_eq]
  linarith

/-- Joint intended-domain non-vacuity check instantiating FNO operator and functional sample
complexity bounds simultaneously on $d = d_{\mathrm{in}} = d_{\mathrm{out}} = 1$, ReLU activation,
the infinite-dimensional compact input set `nondegCompact`, the full-support probability measure
`nondegMeasure`, and the non-zero non-constant ReLU FNO functional/operator pair
`(witnessFunctional, witnessOperator)`. -/
theorem nonvacuity_witness_fno_and_functional :
    have _ : CompactSpace nondegCompact := isCompact_iff_compactSpace.mp isCompact_nondegCompact
    LinearIndependent ℝ nondegSeq ∧
      nondegMeasure.support = Set.univ ∧
      witnessFunctional ⟨nondegSeq 0, nondegSeq_mem_nondegCompact 0⟩ = 1 ∧
      witnessFunctional ⟨0, zero_mem_nondegCompact⟩ = 0 ∧
      witnessOperator ∈ fnoApproxUnitBall (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
        nondegCompact 1 ∧
      witnessFunctional ∈ fnoFunctionalUnitBall (fun t : ℝ ↦ max 0 t) lipschitzWith_relu
        (max_self 0) nondegCompact 1 ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {n : ℕ}, 1 ≤ n →
        (∃ (m₁ : ℕ) (u₁ : Fin n → nondegCompact)
            (D₁ : (Fin n → SpatialL2 1 1) → C(nondegCompact, SpatialL2 1 1)),
          1 ≤ m₁ ∧
          (∀ y, D₁ y ∈ fnoSigma (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
            nondegCompact m₁) ∧
          populationRisk nondegMeasure (D₁ (fun j ↦ witnessOperator (u₁ j))) witnessOperator ≤
            C₁ * (n : ℝ) ^ (-(1 / (1 + 8 / (1 : ℝ))))) ∧
        (∃ (m₂ : ℕ) (u₂ : Fin n → nondegMeasure.support)
            (D₂ : (Fin n → ℝ) → C(nondegCompact, ℝ)),
          1 ≤ m₂ ∧
          ‖ContinuousMap.toLp (p := 2) nondegMeasure ℝ witnessFunctional -
              ContinuousMap.toLp (p := 2) nondegMeasure ℝ
                (D₂ (fun j ↦ witnessFunctional (u₂ j).1))‖ ≤
            C₂ * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / (1 : ℝ))))) ∧
          contNonlinearWidth ((ContinuousMap.toLp (p := 2) nondegMeasure ℝ) ''
              fnoFunctionalUnitBall (fun t : ℝ ↦ max 0 t) lipschitzWith_relu (max_self 0)
                nondegCompact 1) n ≤
            C₂ * (n : ℝ) ^ (-(1 / (2 * (1 + 8 / (1 : ℝ)))))) := by
  have _ : CompactSpace nondegCompact := isCompact_iff_compactSpace.mp isCompact_nondegCompact
  have hw0 : witnessFunctional ⟨nondegSeq 0, nondegSeq_mem_nondegCompact 0⟩ = 1 := by
    simp only [witnessFunctional, ContinuousMap.coe_mk, nondegSeq, pow_zero, one_smul,
      complexFourierCoeff_zero_eq_inner_constSpatialL2]
    have he : ‖constSpatialL2 1 1‖ = 1 := by rw [norm_constSpatialL2, abs_one]
    rw [show (fun _ : Fin 1 ↦ ((0 : ℕ) : ℤ)) = (0 : Fin 1 → ℤ) by rfl,
      trigModeVecLp_zero_eq_constSpatialL2 1, real_inner_self_eq_norm_sq, he, one_pow]
    norm_num
  have hwz : witnessFunctional ⟨0, zero_mem_nondegCompact⟩ = 0 := by
    simp [witnessFunctional, complexFourierCoeff_zero]
  have hop := witnessOperator_mem_fnoApproxUnitBall
  have hfunc : witnessFunctional ∈ fnoFunctionalUnitBall (fun t : ℝ ↦ max 0 t)
      lipschitzWith_relu (max_self 0) nondegCompact 1 :=
    mem_fnoFunctionalUnitBall_iff.mpr hop
  obtain ⟨C₁, hC₁, hthm⟩ := thm_fno (d := 1) (din := 1) (dout := 1) le_rfl lipschitzWith_relu
    (max_self 0) isCompact_nondegCompact nonempty_nondegCompact zero_lt_one
  obtain ⟨C₂, hC₂, hcor⟩ := cor_fno_functional (d := 1) (din := 1) le_rfl lipschitzWith_relu
    (max_self 0) isCompact_nondegCompact nonempty_nondegCompact zero_lt_one
  refine ⟨linearIndependent_nondegSeq, support_nondegMeasure_eq_univ, hw0, hwz, hop, hfunc,
    C₁, C₂, hC₁, hC₂, fun {n} hn ↦ ?_⟩
  obtain ⟨m₁, u₁, D₁, hm₁, _, hD₁, hrate₁⟩ := hthm nondegMeasure hn
  obtain ⟨m₂, u₂, D₂, hm₂, _, hrate₂, _, hdw, hsw⟩ := hcor nondegMeasure hn
  exact ⟨⟨m₁, u₁, D₁, hm₁, hD₁, (hrate₁ witnessOperator hop).1⟩,
    ⟨m₂, u₂, D₂, hm₂, hrate₂ witnessFunctional hfunc, hdw.trans hsw⟩⟩

end NonVacuity

end Papers.arxiv_2405_15992
end

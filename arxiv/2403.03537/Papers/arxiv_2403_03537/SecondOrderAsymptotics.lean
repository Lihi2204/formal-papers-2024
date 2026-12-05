module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.AsymptoticNull
public import Papers.arxiv_2403_03537.EllipsoidOptimization
public import Papers.arxiv_2403_03537.QuantileBounds

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Second-Order Asymptotics of Divergence Hypothesis Tests

Minimum feasible threshold asymptotics (`Lemma \ref{spectrum}`), main second-order achievability
and converse bounds for general divergence tests (`Theorem \ref{divergence}`), specialization to
invariant and locally invariant divergences as well as $O(n^{-1/2})$ null-rate divergences such as
$\alpha$-divergences, Kullback–Leibler divergence (Hoeffding test), and squared Mahalanobis
distance (`Corollary \ref{inv_divergence}`), and strict suboptimality of the divergence-test
second-order term relative to the Neyman–Pearson test (`Proposition \ref{lem:chi-normal}`).

## Main declarations

* `Papers.«arxiv-2403.03537».feasibleThresholdSet`,
  `Papers.«arxiv-2403.03537».minFeasibleThreshold`,
  `Papers.«arxiv-2403.03537».minFeasibleThreshold_le_of_mem`,
  `Papers.«arxiv-2403.03537».le_divergenceTypeIIError_of_typeI_le`,
  `Papers.«arxiv-2403.03537».minFeasibleThreshold_asymptotic`,
  `Papers.«arxiv-2403.03537».minFeasibleThreshold_isBigO_inv`,
  `Papers.«arxiv-2403.03537».exists_minFeasibleThreshold_theta_inv`.
* `Papers.«arxiv-2403.03537».secondOrderCoeff`,
  `Papers.«arxiv-2403.03537».divergence_test_achievability`,
  `Papers.«arxiv-2403.03537».divergence_test_converse`,
  `Papers.«arxiv-2403.03537».divergence_test_first_order_limit`,
  `Papers.«arxiv-2403.03537».divergence_test_second_order_limit`.
* `Papers.«arxiv-2403.03537».secondOrderCoeff_eq_of_matrix_eq`,
  `Papers.«arxiv-2403.03537».invariant_divergence_test_achievability`,
  `Papers.«arxiv-2403.03537».invariant_divergence_test_converse`,
  `Papers.«arxiv-2403.03537».divergence_test_O_log_of_sqrt_rate`.
* `Papers.«arxiv-2403.03537».neymanPearsonSecondOrderCoeff_lt_secondOrderCoeff`.

## Source correspondence

* `results.tex`: `Theorem \ref{divergence}`, `\eqref{eq:typeepsilon}`–`\eqref{eq:soterm}`,
  `Corollary \ref{inv_divergence}`, `\eqref{eq:achieva}`–`\eqref{eq:achievsmd}`,
  `Proposition \ref{lem:chi-normal}`, `\eqref{eq:qsotgnp}` (lines 25–181).
* `part1proof.tex`: `\eqref{eq:rvalue}`–`\eqref{eq:sqrt_rn}` (lines 1–229).
* `part2proof.tex`: `\eqref{eq:rnset}`–`\eqref{eq:rgeq}`, `Lemma \ref{spectrum}`,
  `\eqref{eq:sec6}`–`\eqref{eq:sec8}` (lines 1–213).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

/-! ### 1. Minimum feasible threshold asymptotics (`Lemma \ref{spectrum}`) -/

section MinimumThreshold

/-- Feasible positive threshold set
$\mathcal{R}_n^\varepsilon = \{ r > 0 : \alpha_n(\mathcal{C}_n^D(r)) \le \varepsilon \}$
(`part2proof.tex:4`, `\eqref{eq:rnset}`). -/
def feasibleThresholdSet {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (ε : ℝ) (n : ℕ) : Set ℝ :=
  { r | 0 < r ∧ divergenceTypeIError hk D P r n ≤ ε }

/-- Definitional expansion of `feasibleThresholdSet`. -/
theorem feasibleThresholdSet_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (ε : ℝ) (n : ℕ) :
    feasibleThresholdSet hk D P ε n = { r | 0 < r ∧ divergenceTypeIError hk D P r n ≤ ε } := by
  rw [feasibleThresholdSet]

@[simp, grind =]
theorem mem_feasibleThresholdSet_iff {k : ℕ} {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    {P : PosPMF k} {ε : ℝ} {n : ℕ} {r : ℝ} :
    r ∈ feasibleThresholdSet hk D P ε n ↔ 0 < r ∧ divergenceTypeIError hk D P r n ≤ ε := by
  rw [feasibleThresholdSet]; rfl

/-- Minimum feasible threshold $r_n^\varepsilon = \inf \mathcal{R}_n^\varepsilon$
(`part2proof.tex:8`, `\eqref{eq:rn}`). -/
def minFeasibleThreshold {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (ε : ℝ) (n : ℕ) : ℝ :=
  sInf (feasibleThresholdSet hk D P ε n)

/-- Definitional expansion of `minFeasibleThreshold`. -/
theorem minFeasibleThreshold_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (ε : ℝ) (n : ℕ) :
    minFeasibleThreshold hk D P ε n = sInf (feasibleThresholdSet hk D P ε n) := by
  rw [minFeasibleThreshold]

/-- The feasible threshold set is bounded below by `0`. -/
theorem bddBelow_feasibleThresholdSet {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (ε : ℝ) (n : ℕ) : BddBelow (feasibleThresholdSet hk D P ε n) :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- Any positive threshold `r` achieving Type-I error at most `ε` upper-bounds
`minFeasibleThreshold`. -/
theorem minFeasibleThreshold_le_of_mem {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (ε : ℝ) (n : ℕ) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : divergenceTypeIError hk D P r n ≤ ε) :
    minFeasibleThreshold hk D P ε n ≤ r :=
  csInf_le (bddBelow_feasibleThresholdSet hk D P ε n) ⟨hr_pos, hr_le⟩

/-- Monotonicity lower bound (`\eqref{eq:rgeq}`): any positive threshold `r` with Type-I error at
most `ε` has Type-II error at least that at `minFeasibleThreshold`. -/
theorem le_divergenceTypeIIError_of_typeI_le {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P Q : PosPMF k) (ε : ℝ) (n : ℕ) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : divergenceTypeIError hk D P r n ≤ ε) :
    divergenceTypeIIError hk D P Q (minFeasibleThreshold hk D P ε n) n ≤
      divergenceTypeIIError hk D P Q r n :=
  monotone_divergenceTypeIIError hk D P Q n
    (minFeasibleThreshold_le_of_mem hk D P ε n hr_pos hr_le)

/-- **Lemma `spectrum`** (`part2proof.tex:23-66`, `\eqref{eq:sec6}`): given a uniform null tail
approximation rate `δ n → 0`, the minimum feasible threshold $r_n^\varepsilon$ is eventually
positive and satisfies
$|r_n^\varepsilon - \mathsf{Q}^{-1}_{\chi^2_{\bm{\lambda}, k-1}}(\varepsilon)/n| \le
C \delta_n/n$. -/
theorem minFeasibleThreshold_asymptotic {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {M₀ : ℝ} (hM₀ : 0 < M₀) {N₀ : ℕ} {δ : ℕ → ℝ}
    (hδ_pos : ∀ n : ℕ, 0 < δ n) (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (h_rate : ∀ n ≥ N₀, ∀ c : ℝ, 0 < c →
      |divergenceTypeIError hk D P (c / (n : ℝ)) n -
        genChiSqTail (nullDivSpectrum hk hD P) c| ≤ M₀ * δ n) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      (feasibleThresholdSet hk D P ε n).Nonempty ∧
      BddBelow (feasibleThresholdSet hk D P ε n) ∧
      0 < minFeasibleThreshold hk D P ε n ∧
      |minFeasibleThreshold hk D P ε n -
        genChiSqInvTail (nullDivSpectrum hk hD P) ε / (n : ℝ)| ≤ C * (δ n / (n : ℝ)) := by
  let w := nullDivSpectrum hk hD P
  have hm : 0 < k - 1 := by omega
  have hw : ∀ i : Fin (k - 1), 0 < w i := nullDivSpectrum_pos hk hD P
  obtain ⟨η₀, hη₀, L, hL, hlip⟩ := exists_lipschitz_genChiSqInvTail hm hw hε
  have hev_small : ∀ᶠ n : ℕ in atTop, 2 * M₀ * δ n < η₀ := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := 2 * M₀)).mul hδ_lim).eventually
      (gt_mem_nhds (show 2 * M₀ * 0 < η₀ by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (max N₀ 1)).and hev_small)
  refine ⟨2 * L * M₀, by positivity, N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, h2Mδ⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMδ_pos : 0 < M₀ * δ n := mul_pos hM₀ (hδ_pos n)
  obtain ⟨hε_lo_mem, hlip_lo⟩ := hlip (ε - M₀ * δ n)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hMδ_pos]; linarith)
  let q_hi := genChiSqInvTail w (ε - M₀ * δ n)
  have hq_hi_pos : 0 < q_hi := genChiSqInvTail_pos hm hw hε_lo_mem
  have hr_hi_mem : q_hi / (n : ℝ) ∈ feasibleThresholdSet hk D P ε n := by
    refine ⟨div_pos hq_hi_pos hn_pos, ?_⟩
    have hb := (abs_sub_le_iff.mp (h_rate n (by omega) q_hi hq_hi_pos)).1
    linarith [genChiSqTail_genChiSqInvTail hm hw hε_lo_mem]
  have hne_set : (feasibleThresholdSet hk D P ε n).Nonempty := ⟨q_hi / (n : ℝ), hr_hi_mem⟩
  obtain ⟨hε_hi_mem, hlip_hi⟩ := hlip (ε + 2 * M₀ * δ n)
    (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; exact h2Mδ)
  let q_lo := genChiSqInvTail w (ε + 2 * M₀ * δ n)
  have hr_lo_le : q_lo / (n : ℝ) ≤ minFeasibleThreshold hk D P ε n := by
    refine le_csInf hne_set fun r hr ↦ ?_
    have hb := (abs_sub_le_iff.mp (h_rate n (by omega) (r * (n : ℝ)) (mul_pos hr.1 hn_pos))).2
    rw [mul_div_cancel_right₀ _ hn_pos.ne'] at hb
    exact (div_le_iff₀ hn_pos).mpr
      ((genChiSqInvTail_le_iff hm hw hε_hi_mem).mpr (by linarith [hr.2]))
  have hr_hi_ge : minFeasibleThreshold hk D P ε n ≤ q_hi / (n : ℝ) :=
    csInf_le (bddBelow_feasibleThresholdSet hk D P ε n) hr_hi_mem
  let q₀ := genChiSqInvTail w ε
  have hdiff_lo : |q_lo - q₀| ≤ 2 * L * M₀ * δ n := by
    rw [show |(ε + 2 * M₀ * δ n) - ε| = 2 * M₀ * δ n by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]] at hlip_hi; nlinarith
  have hdiff_hi : |q_hi - q₀| ≤ 2 * L * M₀ * δ n := by
    rw [show |(ε - M₀ * δ n) - ε| = M₀ * δ n by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hMδ_pos]] at hlip_lo; nlinarith
  refine ⟨hne_set, bddBelow_feasibleThresholdSet hk D P ε n,
    lt_of_lt_of_le (div_pos (genChiSqInvTail_pos hm hw hε_hi_mem) hn_pos) hr_lo_le,
    abs_le.mpr ⟨?_, ?_⟩⟩
  · have h3 := div_le_div_of_nonneg_right (abs_le.mp hdiff_lo).1 hn_pos.le
    rw [sub_div] at h3
    linarith [show -(2 * L * M₀ * (δ n / (n : ℝ))) = -(2 * L * M₀ * δ n) / (n : ℝ) by ring]
  · have h3 := div_le_div_of_nonneg_right (abs_le.mp hdiff_hi).2 hn_pos.le
    rw [sub_div] at h3
    linarith [show 2 * L * M₀ * (δ n / (n : ℝ)) = (2 * L * M₀ * δ n) / (n : ℝ) by ring]

private lemma exists_theta_inv_of_asymp {r δ : ℕ → ℝ} {q₀ C : ℝ} (hq₀ : 0 < q₀)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) {N : ℕ}
    (h_asymp : ∀ n ≥ N, |r n - q₀ / (n : ℝ)| ≤ C * (δ n / (n : ℝ))) :
    ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ≤ r n ∧ r n ≤ c₂ / (n : ℝ) := by
  have hev_Cδ : ∀ᶠ n : ℕ in atTop, C * δ n ≤ q₀ / 2 :=
    (((tendsto_const_nhds (x := C)).mul hδ_lim).eventually
      (gt_mem_nhds (show C * 0 < q₀ / 2 by linarith))).mono fun _ h ↦ h.le
  refine ⟨q₀ / 2, (3 / 2 : ℝ) * q₀, half_pos hq₀, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1), hev_Cδ] with n hn hCδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := abs_le.mp (h_asymp n (by omega))
  have h_scale : C * (δ n / (n : ℝ)) ≤ (q₀ / 2) / (n : ℝ) :=
    (div_le_div_of_nonneg_right hCδ hn_pos.le).trans_eq' (by ring)
  exact ⟨by linarith [hb.1, show (q₀ / 2) / (n : ℝ) = q₀ / (n : ℝ) - (q₀ / 2) / (n : ℝ) by ring],
    by linarith
      [hb.2, show ((3 / 2 : ℝ) * q₀) / (n : ℝ) = q₀ / (n : ℝ) + (q₀ / 2) / (n : ℝ) by ring]⟩

private lemma isBigO_one_div_nat_of_theta_inv {r : ℕ → ℝ}
    (hr : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ≤ r n ∧ r n ≤ c₂ / (n : ℝ)) :
    r =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, _, hev⟩ := hr
  refine IsBigO.of_bound c₂ ?_
  filter_upwards [eventually_ge_atTop 1, hev] with n hn ⟨hlb, hub⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (le_trans (div_nonneg hc₁.le hn_pos.le) hlb),
    Real.norm_of_nonneg (by positivity)]
  exact hub.trans_eq (by ring)

/-- Two-sided $\Theta(1/n)$ envelope for `minFeasibleThreshold hk D P ε n`. -/
theorem exists_minFeasibleThreshold_theta_inv {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ / (n : ℝ) ≤ minFeasibleThreshold hk D P ε n ∧
          minFeasibleThreshold hk D P ε n ≤ c₂ / (n : ℝ) := by
  obtain ⟨M₀, hM₀, N₀, δ, hδ_pos, hδ_lim, h_rate⟩ := exists_uniform_nullDivTail_bound hk hD P
  obtain ⟨C, _, N, h_asymp⟩ := minFeasibleThreshold_asymptotic hk hD P hε hM₀ hδ_pos hδ_lim h_rate
  exact exists_theta_inv_of_asymp
    (genChiSqInvTail_pos (by omega) (nullDivSpectrum_pos hk hD P) hε) hδ_lim
    fun n hn ↦ (h_asymp n hn).2.2.2

/-- Big-O rate $r_n^\varepsilon = O(1/n)$ (`part2proof.tex:68`). -/
theorem minFeasibleThreshold_isBigO_inv {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (fun n : ℕ ↦ minFeasibleThreshold hk D P ε n) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
  isBigO_one_div_nat_of_theta_inv (exists_minFeasibleThreshold_theta_inv hk hD P hε)

end MinimumThreshold

/-! ### 2. Main Second-Order Asymptotic Theorem (`Theorem \ref{divergence}`) -/

section MainTheorem

/-- Second-order asymptotic coefficient magnitude
$\sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}_{D,\mathbf{P}}^{-1} \mathbf{c}}
\sqrt{\mathsf{Q}^{-1}_{\chi^2_{\bm{\lambda}, k-1}}(\varepsilon)}$
(`results.tex:35, 60`, `\eqref{eq:soterm}`). -/
def secondOrderCoeff {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) (ε : ℝ) : ℝ :=
  √⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
    √(genChiSqInvTail (nullDivSpectrum hk hD P) ε)

/-- Definitional expansion of `secondOrderCoeff`. -/
theorem secondOrderCoeff_def {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) (ε : ℝ) :
    secondOrderCoeff hk hD P Q ε =
      √⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
        √(genChiSqInvTail (nullDivSpectrum hk hD P) ε) := by
  rw [secondOrderCoeff]

private lemma abs_sub_eps_eq {ε x : ℝ} (hx : 0 < x) : |(ε - x) - ε| = x := by
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hx]

private lemma tendsto_const_div_nat_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    (tendsto_const_nhds (x := C)).mul tendsto_one_div_atTop_nhds_zero_nat

private lemma tendsto_const_div_sqrt_nat_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / √(n : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

private lemma sqrt_add_sub_sqrt_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    √(a + δ) - √a ≤ δ / (2 * √a) := by
  have hsum : 2 * √a ≤ √(a + δ) + √a := by linarith [Real.sqrt_le_sqrt (show a ≤ a + δ by linarith)]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  calc (√(a + δ) - √a) * (2 * √a)
      ≤ (√(a + δ) - √a) * (√(a + δ) + √a) :=
        mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
    _ = δ := by nlinarith [Real.sq_sqrt (show 0 ≤ a + δ by linarith), Real.sq_sqrt ha.le]

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |√a - √b| ≤ |a - b| / √b := by
  have hsqrt_b : 0 < √b := Real.sqrt_pos.mpr hb
  have hsum : √b ≤ √a + √b := le_add_of_nonneg_left (Real.sqrt_nonneg a)
  refine (le_div_iff₀ hsqrt_b).mpr ?_
  calc |√a - √b| * √b ≤ |√a - √b| * (√a + √b) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |(√a - √b) * (√a + √b)| := by rw [abs_mul, abs_of_pos (hsqrt_b.trans_le hsum)]
    _ = |a - b| := by congr 1; nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

private lemma add_const_le_mul_log {a b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : 3 ≤ n) :
    a * Real.log (n : ℝ) + b ≤ (a + b / Real.log 3) * Real.log (n : ℝ) := by
  have hlog_ge := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ n)
  have h1 : b ≤ (b / Real.log 3) * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
    exact mul_le_mul_of_nonneg_left hlog_ge hb
  linarith

private lemma log_nat_add_one_le_two_log_nat {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := Real.log_le_log (by positivity)
    (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)] :
      (n : ℝ) + 1 ≤ 2 * (n : ℝ))
  have h2 := Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ (n : ℝ))
  rw [Real.log_mul two_ne_zero hn_pos.ne'] at h1; linarith

private lemma sqrt_nat_cube {n : ℕ} : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
  rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma pmfKL_posPMF_eq {k : ℕ} (P Q : PosPMF k) : pmfKL P.toPMF Q.toPMF = klSimplex P Q := by
  rw [pmfKL_eq_sum_of_ne_zero fun i ↦ P.apply_ne_zero i]; rfl

private lemma quadForm_inv_divMatrix_nonneg {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) :
    0 ≤ ⟪logRatioCoord hk P Q,
      (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial, mul_comm] using
    (posDef_divergenceMatrix hD P).inv.posSemidef.dotProduct_mulVec_nonneg
      (logRatioCoord hk P Q).ofLp

private lemma card_filtered_empiricalTypeSet_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (S : Set (PMF (Fin k))) :
    (((finite_empiricalTypeSet (by omega : 1 ≤ k) n).inter_of_left S).toFinset.card : ℝ) ≤
      (n + 1 : ℝ) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hnc : ((finite_empiricalTypeSet hk1 n).inter_of_left S).toFinset.card ≤
      (empiricalTypeSet hk1 n).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun _ hT ↦ ((Set.Finite.mem_toFinset _).mp hT).1)
      (finite_empiricalTypeSet _ _)
  exact_mod_cast hnc.trans (ncard_empiricalTypeSet_le hk1 n)

private lemma exists_rayleigh_bounds {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∃ lam_min lam_max : ℝ, 0 < lam_min ∧ lam_min ≤ lam_max ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lam_min * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ ∧
          ⟪v, A.toEuclideanLin v⟫ ≤ lam_max * ‖v‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
      (show Continuous q from Continuous.inner continuous_id
        A.toEuclideanLin.continuous_of_finiteDimensional).continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hv₀_mem; simp [WithLp.ofLp_injective 2 h] at hnorm
  have hmin_pos : 0 < q v₀ := by
    simpa [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hA.dotProduct_mulVec_pos hv₀_ne
  let A_clm := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
  refine ⟨q v₀, max ‖A_clm‖ (q v₀), hmin_pos, le_max_right _ _, fun v ↦ ⟨?_, ?_⟩⟩
  · by_cases hv : v = 0; · subst hv; simp [q]
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_ge : q v₀ ≤ q ((‖v‖⁻¹) • v) := hv₀_min (by simp [norm_smul, hnv_pos.ne'])
      rw [show q ((‖v‖⁻¹) • v) = (‖v‖ ^ 2)⁻¹ * q v by
        simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hnv_pos.ne']]
        at hu_ge
      exact (mul_le_mul_of_nonneg_right hu_ge (sq_nonneg _)).trans_eq
        (by dsimp [q]; field_simp [hnv_pos.ne'])
  · have h_op : ⟪v, A.toEuclideanLin v⟫ ≤ ‖A_clm‖ * ‖v‖ ^ 2 :=
      (le_abs_self _).trans <| (abs_real_inner_le_norm v (A_clm v)).trans <|
        (mul_le_mul_of_nonneg_left (A_clm.le_opNorm v) (norm_nonneg v)).trans_eq (by ring)
    exact h_op.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

private lemma exists_closedQuadBall_norm_and_chiSq {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k) :
    ∃ C_n C_chi : ℝ, 0 < C_n ∧ 0 < C_chi ∧
      ∀ (T : PosPMF k) (r : ℝ), 0 ≤ r →
        T ∈ closedQuadBall hk (divergenceMatrix hk D P) P r →
        ‖posPMFCoord T - posPMFCoord P‖ ≤ C_n * √r ∧ chiSqSimplex T P ≤ C_chi * r := by
  have : NeZero (k - 1) := ⟨by omega⟩
  obtain ⟨lam_min, _, hlam_min, _, hA⟩ := exists_rayleigh_bounds (posDef_divergenceMatrix hD P)
  obtain ⟨_, lam_max, hlam_F, _, hF⟩ := exists_rayleigh_bounds (posDef_simplexFisherMatrix hk P)
  have hlam_max : 0 < lam_max := by linarith
  refine ⟨1 / √lam_min, lam_max / lam_min, by positivity, by positivity, fun T r hr hT ↦ ?_⟩
  have hsq : ‖posPMFCoord T - posPMFCoord P‖ ^ 2 ≤ r / lam_min :=
    (le_div_iff₀ hlam_min).mpr
      ((mul_comm _ lam_min).trans_le ((hA _).1.trans (mem_closedQuadBall_iff.mp hT)))
  exact ⟨((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans_eq
      (by rw [Real.sqrt_div hr, one_div_mul_eq_div]),
    by rw [chiSqSimplex_eq_quadForm hk T P]
       exact (hF _).2.trans ((mul_le_mul_of_nonneg_left hsq hlam_max.le).trans_eq (by ring))⟩

/-- Type-II error lower bound (and strict positivity) for any threshold sequence `r n = Θ(1/n)`. -/
private lemma exists_typeII_lower_bound_of_theta_inv {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) (hPQ : P ≠ Q)
    (r : ℕ → ℝ)
    (hr_theta : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ≤ r n ∧ r n ≤ c₂ / (n : ℝ)) :
    ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
      0 < divergenceTypeIIError hk D P Q (r n) n ∧
      -Real.log (divergenceTypeIIError hk D P Q (r n) n) ≤
        (n : ℝ) * klSimplex P Q -
          (n : ℝ) * √(r n) *
            √⟪logRatioCoord hk P Q,
              (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ +
          C₁ * Real.log (n : ℝ) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hr_ev⟩ := hr_theta
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁₂
  obtain ⟨M₁', hM₁', N₁', h_ballw⟩ := closedQuadBall_subset_divBall_eventually hk hD P r
    (isBigO_one_div_nat_of_theta_inv ⟨c₁, c₂, hc₁_pos, hc₁₂, hr_ev⟩)
  let r_bar : ℕ → ℝ := fun n ↦ r n - M₁' / ((n : ℝ) * √(n : ℝ))
  have hev_M₁' : ∀ᶠ n : ℕ in atTop, M₁' / √(n : ℝ) ≤ c₁ / 2 :=
    ((tendsto_const_div_sqrt_nat_zero M₁').eventually (gt_mem_nhds (half_pos hc₁_pos))).mono
      fun _ h ↦ h.le
  have hr_bar_theta : ∃ a₁ a₂, 0 < a₁ ∧ a₁ ≤ a₂ ∧
      ∀ᶠ n : ℕ in atTop, a₁ / (n : ℝ) ≤ r_bar n ∧ r_bar n ≤ a₂ / (n : ℝ) := by
    refine ⟨c₁ / 2, c₂, half_pos hc₁_pos, by linarith, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hr_ev, hev_M₁'] with n hn ⟨hlb, hub⟩ hM
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : M₁' / ((n : ℝ) * √(n : ℝ)) ≤ (c₁ / 2) / (n : ℝ) :=
      (div_le_div_of_nonneg_right hM hn_pos.le).trans_eq' (by ring)
    dsimp [r_bar]
    exact ⟨by linarith [show (c₁ / 2) / (n : ℝ) = c₁ / (n : ℝ) - (c₁ / 2) / (n : ℝ) by ring],
      by linarith [show 0 ≤ M₁' / ((n : ℝ) * √(n : ℝ)) by positivity]⟩
  obtain ⟨N_tilde, κ, hκ_pos, h_type⟩ := exists_empiricalType_approx_ellipsoidOpt hk
    (posDef_divergenceMatrix hD P) P Q hPQ r_bar hr_bar_theta
  obtain ⟨C_n, C_chi, hC_n, hC_chi, h_ball_bnd⟩ := exists_closedQuadBall_norm_and_chiSq hk hD P
  obtain ⟨δ_tay, hδ_tay, M₂', hM₂', h_kl_tay⟩ := exists_klSimplex_sub_taylor_le_cube hk P Q
  let K_norm := C_n * √c₂
  have hev_tay : ∀ᶠ n : ℕ in atTop, K_norm / √(n : ℝ) < δ_tay :=
    (tendsto_const_div_sqrt_nat_zero K_norm).eventually (gt_mem_nhds hδ_tay)
  let q := ⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫
  have hq_nonneg : 0 ≤ q := quadForm_inv_divMatrix_nonneg hk hD P Q
  let K_const := κ + (1 / 2 : ℝ) * (C_chi * c₂) + M₂' * K_norm ^ 3 + M₁' * √q / √c₁
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max (max N₁' N_tilde) 3)).and (hr_ev.and (hev_M₁'.and hev_tay)))
  refine ⟨2 * (k : ℝ) + K_const / Real.log 3, by positivity, N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, ⟨hr_lb, hr_ub⟩, hM₁'_n, hδ_n⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r n := lt_of_lt_of_le (div_pos hc₁_pos hn_pos) hr_lb
  obtain ⟨P_star, P_star_pos, h_toPMF, h_in_type, h_in_ball, h_lin_approx⟩ := h_type n (by omega)
  have h_ct_lb : ((n + 1 : ℝ) ^ k)⁻¹ * Real.exp (-(n : ℝ) * klSimplex P_star_pos Q) ≤
      divergenceTypeIIError hk D P Q (r n) n := by
    rw [← pmfKL_posPMF_eq P_star_pos Q, h_toPMF, divergenceTypeIIError_def]
    refine (inv_pow_mul_exp_le_measureReal_pi_pmfTypeClass (by omega) (by omega)
      (fun i ↦ Q.apply_ne_zero i) h_in_type).trans (measureReal_mono fun z hz ↦ ?_)
    rw [mem_divergenceAcceptSet_iff, mem_pmfTypeClass_iff.mp hz, ← h_toPMF,
      divergenceExt_posPMF hD P_star_pos P]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr
      (mem_divBall_iff.mp (h_ballw n (by omega) h_in_ball))
  refine ⟨lt_of_lt_of_le (by positivity) h_ct_lb, ?_⟩
  have hr_bar_le_r : r_bar n ≤ r n := by
    dsimp [r_bar]; linarith [show 0 ≤ M₁' / ((n : ℝ) * √(n : ℝ)) by positivity]
  obtain ⟨h_ball_n, h_ball_chi⟩ := h_ball_bnd P_star_pos (r n) hr_pos.le
    (closedQuadBall_mono hk (divergenceMatrix hk D P) P hr_bar_le_r h_in_ball)
  have h_norm_le : ‖posPMFCoord P_star_pos - posPMFCoord P‖ ≤ K_norm / √(n : ℝ) :=
    (h_ball_n.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr_ub) hC_n.le)).trans_eq
      (by rw [Real.sqrt_div hc₂_pos.le]; dsimp [K_norm]; ring)
  have h_tay_ub := (abs_sub_le_iff.mp (h_kl_tay P_star_pos (lt_of_le_of_lt h_norm_le hδ_n))).1
  have h_chisq_ub : (n : ℝ) * ((1 / 2 : ℝ) * chiSqSimplex P_star_pos P) ≤
      (1 / 2 : ℝ) * (C_chi * c₂) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h_ball_chi.trans (mul_le_mul_of_nonneg_left hr_ub hC_chi.le)) (by norm_num))
      hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have h_cube_ub : (n : ℝ) * (M₂' * ‖posPMFCoord P_star_pos - posPMFCoord P‖ ^ 3) ≤
      M₂' * K_norm ^ 3 := by
    have hpow : ‖posPMFCoord P_star_pos - posPMFCoord P‖ ^ 3 ≤
        K_norm ^ 3 / ((n : ℝ) * √(n : ℝ)) :=
      (pow_le_pow_left₀ (norm_nonneg _) h_norm_le 3).trans_eq (by rw [div_pow, sqrt_nat_cube])
    have hmul_eq : (n : ℝ) * (M₂' * (K_norm ^ 3 / ((n : ℝ) * √(n : ℝ)))) =
        (M₂' * K_norm ^ 3) / √(n : ℝ) := by
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    have h_sqrt_ge_one : (1 : ℝ) ≤ √(n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hM₂'.le) hn_pos.le).trans_eq
      hmul_eq).trans (div_le_self (by positivity) h_sqrt_ge_one)
  have h_lin_ub : (n : ℝ) * klLinearApprox P Q P_star_pos ≤ -(n : ℝ) * √(r_bar n) * √q + κ := by
    have hb := (abs_sub_le_iff.mp h_lin_approx).2
    change (n : ℝ) * klLinearApprox P Q P_star_pos - (n : ℝ) * (-√(r_bar n) * √q) ≤ κ at hb
    linarith [show (n : ℝ) * (-√(r_bar n) * √q) = -(n : ℝ) * √(r_bar n) * √q by ring]
  have h_sqrt_diff : (n : ℝ) * √(r n) * √q - (n : ℝ) * √(r_bar n) * √q ≤ M₁' * √q / √c₁ := by
    have hr_bar_nonneg : 0 ≤ r_bar n := by
      have hsub : M₁' / ((n : ℝ) * √(n : ℝ)) ≤ (c₁ / 2) / (n : ℝ) :=
        (div_le_div_of_nonneg_right hM₁'_n hn_pos.le).trans_eq' (by ring)
      have hhalf : (c₁ / 2) / (n : ℝ) ≤ c₁ / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      dsimp [r_bar]; linarith
    have hdiff := abs_sqrt_sub_sqrt_le hr_bar_nonneg hr_pos
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hr_bar_le_r)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hr_bar_le_r), neg_sub] at hdiff
    have h1 : √(r n) - √(r_bar n) ≤ (M₁' / √c₁) / (n : ℝ) := by
      have h_sub : r n - r_bar n = M₁' / ((n : ℝ) * √(n : ℝ)) := by dsimp [r_bar]; ring
      have h_lb : √c₁ / √(n : ℝ) ≤ √(r n) :=
        (Real.sqrt_div hc₁_pos.le _).symm.trans_le (Real.sqrt_le_sqrt hr_lb)
      refine ((h_sub ▸ hdiff).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h_lb)).trans_eq ?_
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hc₁_pos).ne']
    have hmul_q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hn_pos.le)
      (Real.sqrt_nonneg q)
    have h_rhs_eq : (n : ℝ) * ((M₁' / √c₁) / (n : ℝ)) * √q = M₁' * √q / √c₁ := by
      field_simp [hn_pos.ne']
    have h_lhs_eq : (n : ℝ) * √(r n) * √q - (n : ℝ) * √(r_bar n) * √q =
        (n : ℝ) * (√(r n) - √(r_bar n)) * √q := by ring
    linarith
  have h_nkl_ub : (n : ℝ) * klSimplex P_star_pos Q ≤
      (n : ℝ) * klSimplex P Q - (n : ℝ) * √(r n) * √q + K_const := by
    have hmul := mul_le_mul_of_nonneg_left h_tay_ub hn_pos.le; dsimp [K_const]; linarith
  have h_log_le : -Real.log (divergenceTypeIIError hk D P Q (r n) n) ≤
      (k : ℝ) * Real.log ((n : ℝ) + 1) + (n : ℝ) * klSimplex P_star_pos Q := by
    have hlog := Real.log_le_log (by positivity) h_ct_lb
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_pow,
      Real.log_exp] at hlog; linarith
  have h1 := log_nat_add_one_le_two_log_nat (by omega : 3 ≤ n)
  have h2 := add_const_le_mul_log (a := 2 * (k : ℝ)) (show 0 ≤ K_const by positivity)
    (by omega : 3 ≤ n)
  dsimp [q] at h_nkl_ub; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

/-- Parametrized achievability bound (`part1proof.tex:1-229`) given any uniform null tail
approximation rate `δ n → 0`. -/
private lemma divergence_test_achievability_of_rate {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {M₀ : ℝ} (hM₀ : 0 < M₀) {N₀ : ℕ} {δ : ℕ → ℝ}
    (hδ_pos : ∀ n : ℕ, 0 < δ n) (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (h_rate : ∀ n ≥ N₀, ∀ c : ℝ, 0 < c →
      |divergenceTypeIError hk D P (c / (n : ℝ)) n -
        genChiSqTail (nullDivSpectrum hk hD P) c| ≤ M₀ * δ n) :
    ∃ r : ℕ → ℝ, ∃ C > 0, ∃ N : ℕ,
      ∀ n ≥ N,
        0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε ∧
        0 < divergenceTypeIIError hk D P Q (r n) n ∧
        (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε -
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) ≤
          -Real.log (divergenceTypeIIError hk D P Q (r n) n) := by
  let w := nullDivSpectrum hk hD P
  have hm : 0 < k - 1 := by omega
  have hw : ∀ i : Fin (k - 1), 0 < w i := nullDivSpectrum_pos hk hD P
  obtain ⟨η₁, hη₁, L₁, hL₁, hlip₁⟩ := exists_lipschitz_genChiSqInvTail hm hw hε
  obtain ⟨η₂, hη₂, L₂, hL₂, hlip₂⟩ := exists_lipschitz_sqrt_genChiSqInvTail hm hw hε
  let q₀ := genChiSqInvTail w ε
  have hq₀_pos : 0 < q₀ := genChiSqInvTail_pos hm hw hε
  let r : ℕ → ℝ := fun n ↦ genChiSqInvTail w (ε - M₀ * δ n) / (n : ℝ)
  have hev_Mδ : ∀ᶠ n : ℕ in atTop, M₀ * δ n < min η₁ η₂ ∧ L₁ * (M₀ * δ n) ≤ q₀ / 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ M₀ * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := M₀)).mul hδ_lim
    have h2 : Tendsto (fun n : ℕ ↦ L₁ * (M₀ * δ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := L₁)).mul h1
    exact (h1.eventually (gt_mem_nhds (lt_min hη₁ hη₂))).and
      ((h2.eventually (gt_mem_nhds (half_pos hq₀_pos))).mono fun _ h ↦ h.le)
  have hr_theta : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ≤ r n ∧ r n ≤ c₂ / (n : ℝ) := by
    refine ⟨q₀ / 2, (3 / 2 : ℝ) * q₀, half_pos hq₀_pos, by linarith, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hev_Mδ] with n hn ⟨hMδ_lt, hL₁_le⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdist : |(ε - M₀ * δ n) - ε| < η₁ :=
      (abs_sub_eps_eq (mul_pos hM₀ (hδ_pos n))).trans_lt (lt_of_lt_of_le hMδ_lt (min_le_left _ _))
    have hb := abs_le.mp (hlip₁ _ hdist).2
    rw [abs_sub_eps_eq (mul_pos hM₀ (hδ_pos n))] at hb; dsimp [r]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hb.1]) hn_pos.le,
      div_le_div_of_nonneg_right (by linarith [hb.2]) hn_pos.le⟩
  obtain ⟨_, _, N_pos, h_typeII_pos⟩ :=
    exists_typeII_lower_bound_of_theta_inv hk hD P Q hPQ r hr_theta
  let r_aux : ℕ → ℝ := fun n ↦
    if ε - M₀ * δ n ∈ Ioo 0 1 ∧ 1 ≤ n then r n else q₀ / ((n : ℝ) + 1)
  have hr_pos_all : ∀ n : ℕ, 0 < r_aux n := fun n ↦ by
    dsimp [r_aux]; split_ifs with h
    · exact div_pos (genChiSqInvTail_pos hm hw h.1) (Nat.cast_pos.mpr (by omega))
    · exact div_pos hq₀_pos (by positivity)
  have hr_bigO : r_aux =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine (isBigO_one_div_nat_of_theta_inv hr_theta).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1, hev_Mδ] with n hn ⟨hMδ_lt, _⟩
    have hdist : |(ε - M₀ * δ n) - ε| < η₁ :=
      (abs_sub_eps_eq (mul_pos hM₀ (hδ_pos n))).trans_lt (lt_of_lt_of_le hMδ_lt (min_le_left _ _))
    dsimp [r_aux]
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨(hlip₁ _ hdist).1, by omega⟩).elim).symm
  obtain ⟨M, hM_pos, N₁, h_ball⟩ :=
    divBall_subset_closedQuadBall_eventually hk hD P r_aux hr_pos_all hr_bigO
  obtain ⟨C_diam, hC_diam, r₀, hr₀_pos, h_diam⟩ := exists_norm_sub_posPMFCoord_le_mul_sqrt hD P
  obtain ⟨δ_tay, hδ_tay, M₂, hM₂_pos, h_kl_tay⟩ := exists_klSimplex_sub_taylor_le_cube hk P Q
  obtain ⟨r_bdry, hr_bdry_pos, h_bdry⟩ := exists_pos_le_divergenceExt_of_exists_eq_zero hD P
  let c_ub := (3 / 2 : ℝ) * q₀
  let K_diam := C_diam * √c_ub
  have hev_small_n : ∀ᶠ n : ℕ in atTop,
      c_ub / (n : ℝ) < min r₀ r_bdry ∧ K_diam / √(n : ℝ) < δ_tay :=
    ((tendsto_const_div_nat_zero c_ub).eventually (gt_mem_nhds (lt_min hr₀_pos hr_bdry_pos))).and
      ((tendsto_const_div_sqrt_nat_zero K_diam).eventually (gt_mem_nhds hδ_tay))
  let q := ⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫
  have hq_nonneg : 0 ≤ q := quadForm_inv_divMatrix_nonneg hk hD P Q
  let M₂' := M₂ * K_diam ^ 3
  let K_const := M * √q / (2 * √q₀) + M₂'
  let C_rem := L₂ * M₀ * √q + (2 * (k : ℝ) + K_const / Real.log 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max (max (max N₀ N₁) N_pos) 3)).and (hev_Mδ.and hev_small_n))
  refine ⟨r, C_rem, by positivity, N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, ⟨hMδ_lt, hL₁_le⟩, h_cub_lt, h_diam_lt⟩ := hN n hn
  simp only [Nat.max_le] at hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hMδ_pos : 0 < M₀ * δ n := mul_pos hM₀ (hδ_pos n)
  obtain ⟨hε_mem, hlip₁_n⟩ := hlip₁ (ε - M₀ * δ n)
    ((abs_sub_eps_eq hMδ_pos).trans_lt (lt_of_lt_of_le hMδ_lt (min_le_left _ _)))
  have hlip₂_n := hlip₂ (ε - M₀ * δ n)
    ((abs_sub_eps_eq hMδ_pos).trans_lt (lt_of_lt_of_le hMδ_lt (min_le_right _ _)))
  let x_n := genChiSqInvTail w (ε - M₀ * δ n)
  have hx_n_pos : 0 < x_n := genChiSqInvTail_pos hm hw hε_mem
  have hr_pos : 0 < r n := div_pos hx_n_pos hn_pos
  have hr_ub : r n ≤ c_ub / (n : ℝ) := by
    have hb := (abs_le.mp hlip₁_n).2; rw [abs_sub_eps_eq hMδ_pos] at hb
    dsimp [r, x_n, c_ub]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hr_aux_eq : r_aux n = r n := by
    dsimp [r_aux]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hε_mem, by omega⟩).elim
  have h_typeI : divergenceTypeIError hk D P (r n) n ≤ ε := by
    have hb := (abs_sub_le_iff.mp (h_rate n (by omega) x_n hx_n_pos)).1
    linarith [genChiSqTail_genChiSqInvTail hm hw hε_mem]
  have h_typeII_pos_n : 0 < divergenceTypeIIError hk D P Q (r n) n := (h_typeII_pos n (by omega)).1
  refine ⟨hr_pos, h_typeI, h_typeII_pos_n, ?_⟩
  let r' := r n + M / ((n : ℝ) * √(n : ℝ))
  let F_n := ((finite_empiricalTypeSet (by omega) n).inter_of_left
    { T | ∃ P' : PosPMF k, P'.toPMF = T ∧ D P' P < r n }).toFinset
  have h_typeII_sum : divergenceTypeIIError hk D P Q (r n) n =
      ∑ P_tilde ∈ F_n,
        (Measure.pi fun _ : Fin n ↦ Q.toPMF.toMeasure).real (pmfTypeClass (by omega) n P_tilde) :=
    divergenceTypeIIError_eq_sum_pmfTypeClass hk hD P Q h_bdry
      (hr_ub.trans ((lt_of_lt_of_le h_cub_lt (min_le_right _ _)).le)) n
  have h_term_ub : ∀ P_tilde ∈ F_n,
      (Measure.pi fun _ : Fin n ↦ Q.toPMF.toMeasure).real (pmfTypeClass (by omega) n P_tilde) ≤
        Real.exp (-(n : ℝ) * klSimplex P Q + (n : ℝ) * √r' * √q + M₂' / √(n : ℝ)) := by
    intro P_tilde hP_tilde
    obtain ⟨P', rfl, hDP'⟩ := ((Set.Finite.mem_toFinset _).mp hP_tilde).2
    have hP'_ball : P' ∈ closedQuadBall hk (divergenceMatrix hk D P) P r' := by
      have hsub := h_ball n (by omega); rw [hr_aux_eq] at hsub
      exact hsub (mem_divBall_iff.mpr hDP')
    have hP'_norm : ‖posPMFCoord P' - posPMFCoord P‖ ≤ K_diam / √(n : ℝ) := by
      have hd := h_diam (r n)
        ⟨hr_pos, lt_of_le_of_lt hr_ub (lt_of_lt_of_le h_cub_lt (min_le_left _ _))⟩ P' hDP'
      have hsq : √(r n) ≤ √c_ub / √(n : ℝ) :=
        (Real.sqrt_le_sqrt hr_ub).trans_eq (Real.sqrt_div (by positivity) _)
      exact (hd.trans (mul_le_mul_of_nonneg_left hsq hC_diam.le)).trans_eq (by dsimp [K_diam]; ring)
    have h_tay_lb := (abs_sub_le_iff.mp (h_kl_tay P' (lt_of_le_of_lt hP'_norm h_diam_lt))).2
    have h_lin_lb : -√r' * √q ≤ klLinearApprox P Q P' := le_klLinearApprox_of_mem_closedQuadBall hk
      (posDef_divergenceMatrix hD P) P Q (by positivity) hP'_ball
    have h_cube_lb : M₂ * ‖posPMFCoord P' - posPMFCoord P‖ ^ 3 ≤ M₂' / ((n : ℝ) * √(n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP'_norm 3)
        hM₂_pos.le).trans_eq (by rw [div_pow, sqrt_nat_cube]; dsimp [M₂']; ring)
    have h_kl_lb : klSimplex P Q - √r' * √q - M₂' / ((n : ℝ) * √(n : ℝ)) ≤ klSimplex P' Q := by
      linarith [chiSqSimplex_nonneg P' P]
    refine (measureReal_pi_pmfTypeClass_le_exp (by omega) (by omega)
      (fun i ↦ Q.apply_ne_zero i) P'.toPMF).trans ?_
    rw [pmfKL_posPMF_eq, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left h_kl_lb hn_pos.le
    have hcancel : (n : ℝ) * (M₂' / ((n : ℝ) * √(n : ℝ))) = M₂' / √(n : ℝ) := by
      field_simp [hn_pos.ne', hsqrt_pos.ne']
    linarith
  have h_typeII_ub : divergenceTypeIIError hk D P Q (r n) n ≤
      ((n + 1 : ℝ) ^ k) *
        Real.exp (-(n : ℝ) * klSimplex P Q + (n : ℝ) * √r' * √q + M₂' / √(n : ℝ)) := by
    rw [h_typeII_sum]
    refine (Finset.sum_le_sum h_term_ub).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_filtered_empiricalTypeSet_le hk n _) (Real.exp_nonneg _)
  have h_log_ge : (n : ℝ) * klSimplex P Q - (n : ℝ) * √r' * √q - M₂' / √(n : ℝ) -
      (k : ℝ) * Real.log ((n : ℝ) + 1) ≤ -Real.log (divergenceTypeIIError hk D P Q (r n) n) := by
    have hlog := Real.log_le_log h_typeII_pos_n h_typeII_ub
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at hlog
    linarith
  have h_sqrt_r'_ub : (n : ℝ) * √r' ≤
      √(n : ℝ) * √q₀ + L₂ * M₀ * (δ n * √(n : ℝ)) + M / (2 * √q₀) := by
    have hr'_eq : r' = (x_n + M / √(n : ℝ)) / (n : ℝ) := by
      dsimp [r', r, x_n]; field_simp [hn_pos.ne', hsqrt_pos.ne']
    have h1 : (n : ℝ) * √r' = √(n : ℝ) * √(x_n + M / √(n : ℝ)) := by
      rw [hr'_eq, Real.sqrt_div (by positivity), ← mul_div_assoc, div_eq_iff hsqrt_pos.ne',
        mul_right_comm, Real.mul_self_sqrt hn_pos.le]
    have hq₀_le_xn : q₀ ≤ x_n := by
      rcases eq_or_ne (ε - M₀ * δ n) ε with heq | _
      · simp [x_n, q₀, heq]
      · exact (strictAntiOn_genChiSqInvTail hm hw hε_mem hε (by linarith)).le
    have h_inv_sqrt := div_le_div_of_nonneg_left (show 0 ≤ M / √(n : ℝ) by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq₀_le_xn) zero_le_two)
    have h3 : √x_n ≤ √q₀ + L₂ * M₀ * δ n := by
      have hb := (abs_le.mp hlip₂_n).2; rw [abs_sub_eps_eq hMδ_pos] at hb
      change √x_n - √q₀ ≤ L₂ * (M₀ * δ n) at hb
      linarith [show L₂ * (M₀ * δ n) = L₂ * M₀ * δ n by ring]
    have hmul := mul_le_mul_of_nonneg_left (by
      linarith [sqrt_add_sub_sqrt_le hx_n_pos (show 0 ≤ M / √(n : ℝ) by positivity)] :
      √(x_n + M / √(n : ℝ)) ≤ √q₀ + L₂ * M₀ * δ n + (M / √(n : ℝ)) / (2 * √q₀)) hsqrt_pos.le
    have hcancel : √(n : ℝ) * ((M / √(n : ℝ)) / (2 * √q₀)) = M / (2 * √q₀) := by
      field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr hq₀_pos).ne']
    rw [h1]; linarith
  have h_err_ub : ((n : ℝ) * √r' - √(n : ℝ) * √q₀) * √q + M₂' / √(n : ℝ) +
      (k : ℝ) * Real.log ((n : ℝ) + 1) ≤ C_rem * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := by
    have h_diff_ub : (n : ℝ) * √r' - √(n : ℝ) * √q₀ ≤
        L₂ * M₀ * (δ n * √(n : ℝ)) + M / (2 * √q₀) := by linarith
    have h1 : ((n : ℝ) * √r' - √(n : ℝ) * √q₀) * √q ≤
        (L₂ * M₀ * √q) * (δ n * √(n : ℝ)) + M * √q / (2 * √q₀) :=
      (mul_le_mul_of_nonneg_right h_diff_ub (Real.sqrt_nonneg _)).trans_eq (by ring)
    have h2 : M₂' / √(n : ℝ) ≤ M₂' := div_le_self (by positivity)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
    have h3 : (k : ℝ) * Real.log ((n : ℝ) + 1) ≤ 2 * (k : ℝ) * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (log_nat_add_one_le_two_log_nat (by omega : 3 ≤ n))
        (Nat.cast_nonneg k)).trans_eq (by ring)
    have h_const_log := add_const_le_mul_log (a := 2 * (k : ℝ))
      (show 0 ≤ K_const by positivity) (by omega : 3 ≤ n)
    have h_term1 := mul_le_mul_of_nonneg_left (le_max_left (δ n * √(n : ℝ)) (Real.log (n : ℝ)))
      (show 0 ≤ L₂ * M₀ * √q by positivity)
    have h_term2 := mul_le_mul_of_nonneg_left (le_max_right (δ n * √(n : ℝ)) (Real.log (n : ℝ)))
      (show 0 ≤ 2 * (k : ℝ) + K_const / Real.log 3 by positivity)
    have h_rhs : C_rem * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) =
        (L₂ * M₀ * √q) * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) +
          (2 * (k : ℝ) + K_const / Real.log 3) * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := by
      dsimp [C_rem]; ring
    dsimp [K_const] at h_const_log; linarith
  have h_so_eq : √(n : ℝ) * secondOrderCoeff hk hD P Q ε = (√(n : ℝ) * √q₀) * √q := by
    rw [secondOrderCoeff_def]; dsimp [q, q₀]; ring
  linarith

/-- Parametrized converse bound (`part2proof.tex:1-213`) given any uniform null tail
approximation rate `δ n → 0`. -/
private lemma divergence_test_converse_of_rate {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {M₀ : ℝ} (hM₀ : 0 < M₀) {N₀ : ℕ} {δ : ℕ → ℝ}
    (hδ_pos : ∀ n : ℕ, 0 < δ n) (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (h_rate : ∀ n ≥ N₀, ∀ c : ℝ, 0 < c →
      |divergenceTypeIError hk D P (c / (n : ℝ)) n -
        genChiSqTail (nullDivSpectrum hk hD P) c| ≤ M₀ * δ n) :
    ∃ C > 0, ∃ N : ℕ,
      ∀ n ≥ N, ∀ r : ℝ, 0 < r → divergenceTypeIError hk D P r n ≤ ε →
        0 < divergenceTypeIIError hk D P Q r n ∧
        -Real.log (divergenceTypeIIError hk D P Q r n) ≤
          (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε +
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := by
  let q₀ := genChiSqInvTail (nullDivSpectrum hk hD P) ε
  have hq₀_pos : 0 < q₀ := genChiSqInvTail_pos (by omega) (nullDivSpectrum_pos hk hD P) hε
  obtain ⟨C_th, hC_th, N_th, h_asymp⟩ :=
    minFeasibleThreshold_asymptotic hk hD P hε hM₀ hδ_pos hδ_lim h_rate
  let r_eps : ℕ → ℝ := fun n ↦ minFeasibleThreshold hk D P ε n
  obtain ⟨C₁, hC₁, N_lb, h_typeII_lb⟩ := exists_typeII_lower_bound_of_theta_inv hk hD P Q hPQ r_eps
    (exists_theta_inv_of_asymp hq₀_pos hδ_lim fun n hn ↦ (h_asymp n hn).2.2.2)
  let q := ⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫
  have hq_nonneg : 0 ≤ q := quadForm_inv_divMatrix_nonneg hk hD P Q
  let C_rem := C_th * √q / √q₀ + C₁
  refine ⟨C_rem, by positivity, max (max N_th N_lb) 3, fun n hn r hr_pos hr_le ↦ ?_⟩
  simp only [Nat.max_le] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_r_eps_pos := (h_asymp n (by omega)).2.2.1
  have h_r_eps_asymp := (h_asymp n (by omega)).2.2.2
  obtain ⟨h_beta_eps_pos, h_beta_eps_ub⟩ := h_typeII_lb n (by omega)
  have h_beta_mono := le_divergenceTypeIIError_of_typeI_le hk D P Q ε n hr_pos hr_le
  refine ⟨lt_of_lt_of_le h_beta_eps_pos h_beta_mono, ?_⟩
  have h_log_mono := neg_le_neg (Real.log_le_log h_beta_eps_pos h_beta_mono)
  have h_nr_diff : |(n : ℝ) * r_eps n - q₀| ≤ C_th * δ n := by
    have h1 : |(n : ℝ) * (r_eps n - q₀ / (n : ℝ))| = |(n : ℝ) * r_eps n - q₀| := by
      congr 1; field_simp [hn_pos.ne']
    rw [← h1, abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left h_r_eps_asymp hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have h_sqrt_diff : √q₀ - √((n : ℝ) * r_eps n) ≤ (C_th / √q₀) * δ n := by
    have h1 := (abs_le.mp ((abs_sqrt_sub_sqrt_le (mul_nonneg hn_pos.le h_r_eps_pos.le)
      hq₀_pos).trans (div_le_div_of_nonneg_right h_nr_diff (Real.sqrt_nonneg _)))).1
    linarith [show (C_th * δ n) / √q₀ = (C_th / √q₀) * δ n by ring]
  have h_so_lb : √(n : ℝ) * secondOrderCoeff hk hD P Q ε -
      (C_th * √q / √q₀) * (δ n * √(n : ℝ)) ≤ (n : ℝ) * √(r_eps n) * √q := by
    have h1 : (n : ℝ) * √(r_eps n) = √(n : ℝ) * √((n : ℝ) * r_eps n) := by
      rw [Real.sqrt_mul hn_pos.le, ← mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hmul := mul_le_mul_of_nonneg_left h_sqrt_diff hsqrt_pos.le
    have h2 : √(n : ℝ) * √q₀ - (C_th / √q₀) * (δ n * √(n : ℝ)) ≤
        √(n : ℝ) * √((n : ℝ) * r_eps n) := by
      linarith [show √(n : ℝ) * ((C_th / √q₀) * δ n) = (C_th / √q₀) * (δ n * √(n : ℝ)) by ring]
    have hmul_q := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg q)
    rw [h1, secondOrderCoeff_def]; dsimp [q, q₀] at hmul_q ⊢
    linarith [show √(n : ℝ) * (√q * √q₀) = (√(n : ℝ) * √q₀) * √q by ring,
      show ((C_th / √q₀) * (δ n * √(n : ℝ))) * √q =
        (C_th * √q / √q₀) * (δ n * √(n : ℝ)) by ring]
  have hmax1 : δ n * √(n : ℝ) ≤ max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := le_max_left _ _
  have hmax2 : Real.log (n : ℝ) ≤ max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := le_max_right _ _
  dsimp [C_rem, r_eps] at h_log_mono h_beta_eps_ub h_so_lb ⊢
  nlinarith [show 0 ≤ C_th * √q / √q₀ by positivity]

/-- **Theorem `divergence` (Part 1, achievability)** (`results.tex:29-36`, `\eqref{eq:typeepsilon}`,
`\eqref{eq:achiev}`). -/
theorem divergence_test_achievability {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ → ℝ, ∃ δ : ℕ → ℝ, ∃ C > 0, ∃ N : ℕ,
      (∀ n : ℕ, 0 < δ n) ∧ Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n ≥ N,
        0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε ∧
        0 < divergenceTypeIIError hk D P Q (r n) n ∧
        (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε -
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) ≤
          -Real.log (divergenceTypeIIError hk D P Q (r n) n) := by
  obtain ⟨M₀, hM₀, N₀, δ, hδ_pos, hδ_lim, h_rate⟩ := exists_uniform_nullDivTail_bound hk hD P
  obtain ⟨r, C, hC, N, h_ach⟩ :=
    divergence_test_achievability_of_rate hk hD P Q hPQ hε hM₀ hδ_pos hδ_lim h_rate
  exact ⟨r, δ, C, hC, N, hδ_pos, hδ_lim, h_ach⟩

/-- **Theorem `divergence` (Part 2, converse)** (`results.tex:37-40`, `\eqref{eq:converse}`). -/
theorem divergence_test_converse {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ δ : ℕ → ℝ, ∃ C > 0, ∃ N : ℕ,
      (∀ n : ℕ, 0 < δ n) ∧ Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n ≥ N, ∀ r : ℝ, 0 < r → divergenceTypeIError hk D P r n ≤ ε →
        0 < divergenceTypeIIError hk D P Q r n ∧
        -Real.log (divergenceTypeIIError hk D P Q r n) ≤
          (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε +
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := by
  obtain ⟨M₀, hM₀, N₀, δ, hδ_pos, hδ_lim, h_rate⟩ := exists_uniform_nullDivTail_bound hk hD P
  obtain ⟨C, hC, N, h_conv⟩ :=
    divergence_test_converse_of_rate hk hD P Q hPQ hε hM₀ hδ_pos hδ_lim h_rate
  exact ⟨δ, C, hC, N, hδ_pos, hδ_lim, h_conv⟩

private lemma tendsto_log_nat_div_sqrt_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
  have h_rpow : Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) ^ ((1 / 4 : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (Real.log_natCast_nonneg n) (Real.sqrt_nonneg _)) ?_ h_rpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 / 4 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hsqrt : √(n : ℝ) = (n : ℝ) ^ ((1 / 4 : ℝ)) * (n : ℝ) ^ ((1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  rw [hsqrt]
  refine (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq ?_
  have hp_ne : (n : ℝ) ^ ((1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hp_ne]

private lemma max_rate_bound {d₁ d₂ s l : ℝ} (hd : 0 ≤ d₁) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    max (d₁ * s) l ≤ max d₁ d₂ * s + l :=
  max_le (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) hl)
    (le_add_of_nonneg_of_le (mul_nonneg (hd.trans (le_max_left _ _)) hs) le_rfl)

/-- **Second-order asymptotic limit (`\eqref{eq:third_order}`, `\eqref{eq:soterm}`)**: along the
achievability threshold sequence `r n`,
$(-\ln \beta_n(\mathcal{C}_n^D(r_n)) - n D_{\mathrm{KL}}(P \Vert Q)) / \sqrt{n} \to
-\beta''_{D,\mathrm{mag}}$. -/
theorem divergence_test_second_order_limit {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε) ∧
      Tendsto
        (fun n : ℕ ↦
          (-Real.log (divergenceTypeIIError hk D P Q (r n) n) - (n : ℝ) * klSimplex P Q) /
            √(n : ℝ))
        atTop (𝓝 (-secondOrderCoeff hk hD P Q ε)) := by
  obtain ⟨r, δ₁, C₁, _, N₁, hδ₁_pos, hδ₁_lim, h_ach⟩ :=
    divergence_test_achievability hk hD P Q hPQ hε
  obtain ⟨δ₂, C₂, _, N₂, hδ₂_pos, hδ₂_lim, h_conv⟩ :=
    divergence_test_converse hk hD P Q hPQ hε
  let C := max C₁ C₂
  let rem : ℕ → ℝ := fun n ↦ C * (max (δ₁ n) (δ₂ n) + Real.log (n : ℝ) / √(n : ℝ))
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    have hmax : Tendsto (fun n : ℕ ↦ max (δ₁ n) (δ₂ n)) atTop (𝓝 0) := by
      simpa only [max_self] using hδ₁_lim.max hδ₂_lim
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := C)).mul (hmax.add tendsto_log_nat_div_sqrt_zero)
  refine ⟨r, (eventually_ge_atTop N₁).mono fun n hn ↦ ⟨(h_ach n hn).1, (h_ach n hn).2.1⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := -secondOrderCoeff hk hD P Q ε)).sub hrem_lim)
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := -secondOrderCoeff hk hD P Q ε)).add hrem_lim) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 3)] with n hn
    simp only [Nat.max_le] at hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have ha := (h_ach n (by omega)).2.2.2
    have hmax_le := max_rate_bound (hδ₁_pos n).le hsqrt_pos.le hlog_nn (d₂ := δ₂ n)
    have hrem_mul : rem n * √(n : ℝ) = C * (max (δ₁ n) (δ₂ n) * √(n : ℝ) + Real.log (n : ℝ)) := by
      dsimp [rem]; field_simp [hsqrt_pos.ne']
    rw [le_div_iff₀ hsqrt_pos]
    nlinarith [le_max_left C₁ C₂,
      show (0 : ℝ) ≤ max (δ₁ n * √(n : ℝ)) (Real.log (n : ℝ)) from le_max_of_le_right hlog_nn]
  · filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 3)] with n hn
    simp only [Nat.max_le] at hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    obtain ⟨hr_pos, hr_le, _⟩ := h_ach n (by omega)
    have hc := (h_conv n (by omega) (r n) hr_pos hr_le).2
    have hmax_le : max (δ₂ n * √(n : ℝ)) (Real.log (n : ℝ)) ≤
        max (δ₁ n) (δ₂ n) * √(n : ℝ) + Real.log (n : ℝ) := by
      rw [max_comm (δ₁ n)]; exact max_rate_bound (hδ₂_pos n).le hsqrt_pos.le hlog_nn
    have hrem_mul : rem n * √(n : ℝ) = C * (max (δ₁ n) (δ₂ n) * √(n : ℝ) + Real.log (n : ℝ)) := by
      dsimp [rem]; field_simp [hsqrt_pos.ne']
    rw [div_le_iff₀ hsqrt_pos]
    nlinarith [le_max_right C₁ C₂,
      show (0 : ℝ) ≤ max (δ₂ n * √(n : ℝ)) (Real.log (n : ℝ)) from le_max_of_le_right hlog_nn]

/-- **First-order Stein exponent limit (`results.tex:59`)**: along the achievability threshold
sequence `r n`, $-\ln \beta_n(\mathcal{C}_n^D(r_n)) / n \to D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem divergence_test_first_order_limit {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε) ∧
      Tendsto (fun n : ℕ ↦ -Real.log (divergenceTypeIIError hk D P Q (r n) n) / (n : ℝ))
        atTop (𝓝 (klSimplex P Q)) := by
  obtain ⟨r, hr_feas, h_so⟩ := divergence_test_second_order_limit hk hD P Q hPQ hε
  refine ⟨r, hr_feas, ?_⟩
  have h_lim : Tendsto
      (fun n : ℕ ↦ klSimplex P Q +
        ((-Real.log (divergenceTypeIIError hk D P Q (r n) n) - (n : ℝ) * klSimplex P Q) /
          √(n : ℝ)) * (1 / √(n : ℝ)))
      atTop (𝓝 (klSimplex P Q)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := klSimplex P Q)).add (h_so.mul (tendsto_const_div_sqrt_nat_zero 1))
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  field_simp [hn_pos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hn_pos.le]; ring

end MainTheorem

/-! ### 3. Invariant Divergence Specialization (`Corollary \ref{inv_divergence}`) -/

section InvariantSpecialization

/-- **Second-order coefficient reduction (`\eqref{eq:gentoinv}`, `results.tex:79-90`)**:
whenever $\bm{A}_{D,\mathbf{P}} = \eta \bm{\Sigma}_{\mathbf{P}}$ for $\eta > 0$,
`secondOrderCoeff hk hD P Q ε = √(klVariance P Q) * √(chiSqInvTail (k - 1) ε)`. -/
theorem secondOrderCoeff_eq_of_matrix_eq {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    {η : ℝ} (hη : 0 < η) (hmat : divergenceMatrix hk D P = η • simplexFisherMatrix hk P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    secondOrderCoeff hk hD P Q ε = √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) := by
  have hinv_mat : (divergenceMatrix hk D P)⁻¹ = η⁻¹ • simplexCovMatrix hk P :=
    Matrix.inv_eq_right_inv (by
      rw [hmat, Matrix.smul_mul, Matrix.mul_smul, simplexFisherMatrix_mul_simplexCovMatrix hk P,
        smul_smul, mul_inv_cancel₀ hη.ne', one_smul])
  have hquad : ⟪logRatioCoord hk P Q,
      (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ =
      η⁻¹ * klVariance P Q := by
    rw [hinv_mat, klVariance_eq_quadForm hk P Q]
    simp [Matrix.toEuclideanLin, real_inner_smul_right]
  have hquant : genChiSqInvTail (nullDivSpectrum hk hD P) ε = η * chiSqInvTail (k - 1) ε := by
    rw [nullDivSpectrum_eq_const_of_matrix_eq hk hD P hmat, genChiSqInvTail_const hη.le hε]
  rw [secondOrderCoeff_def, hquad, hquant, Real.sqrt_mul (inv_nonneg.mpr hη.le),
    Real.sqrt_mul hη.le, Real.sqrt_inv]
  field_simp [(Real.sqrt_pos.mpr hη).ne']

/-- **Corollary `inv_divergence` (Part 1, achievability)** (`results.tex:65-71, 93`,
`\eqref{eq:achieva}`). -/
theorem invariant_divergence_test_achievability {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D)
    (P Q : PosPMF k) (hPQ : P ≠ Q) (hinv : IsLocallyInvariantAt hk D P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ → ℝ, ∃ δ : ℕ → ℝ, ∃ C > 0, ∃ N : ℕ,
      (∀ n : ℕ, 0 < δ n) ∧ Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n ≥ N,
        0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε ∧
        0 < divergenceTypeIIError hk D P Q (r n) n ∧
        (n : ℝ) * klSimplex P Q -
            √(n : ℝ) * (√(klVariance P Q) * √(chiSqInvTail (k - 1) ε)) -
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) ≤
          -Real.log (divergenceTypeIIError hk D P Q (r n) n) := by
  obtain ⟨η, hη, hmat⟩ := hinv
  obtain ⟨r, δ, C, hC, N, hδ_pos, hδ_lim, h_ach⟩ := divergence_test_achievability hk hD P Q hPQ hε
  exact ⟨r, δ, C, hC, N, hδ_pos, hδ_lim, fun n hn ↦ by
    simpa only [secondOrderCoeff_eq_of_matrix_eq hk hD P Q hη hmat hε] using h_ach n hn⟩

/-- **Corollary `inv_divergence` (Part 2, converse)** (`results.tex:72-76, 93`,
`\eqref{eq:conversea}`). -/
theorem invariant_divergence_test_converse {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D)
    (P Q : PosPMF k) (hPQ : P ≠ Q) (hinv : IsLocallyInvariantAt hk D P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ δ : ℕ → ℝ, ∃ C > 0, ∃ N : ℕ,
      (∀ n : ℕ, 0 < δ n) ∧ Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n ≥ N, ∀ r : ℝ, 0 < r → divergenceTypeIError hk D P r n ≤ ε →
        0 < divergenceTypeIIError hk D P Q r n ∧
        -Real.log (divergenceTypeIIError hk D P Q r n) ≤
          (n : ℝ) * klSimplex P Q -
            √(n : ℝ) * (√(klVariance P Q) * √(chiSqInvTail (k - 1) ε)) +
            C * max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) := by
  obtain ⟨η, hη, hmat⟩ := hinv
  obtain ⟨δ, C, hC, N, hδ_pos, hδ_lim, h_conv⟩ := divergence_test_converse hk hD P Q hPQ hε
  exact ⟨δ, C, hC, N, hδ_pos, hδ_lim, fun n hn r hr_pos hr_le ↦ by
    simpa only [secondOrderCoeff_eq_of_matrix_eq hk hD P Q hη hmat hε] using
      h_conv n hn r hr_pos hr_le⟩

/-- **$O(\ln n)$ third-order remainder under $O(n^{-1/2})$ null convergence
(`\eqref{eq:achievainb}`, `\eqref{eq:achievsmd}`, `results.tex:100-135`)**. -/
theorem divergence_test_O_log_of_sqrt_rate {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {M₀ : ℝ} (hM₀ : 0 < M₀) {N₀ : ℕ}
    (h_sqrt_rate : ∀ n ≥ N₀, ∀ c : ℝ, 0 < c →
      |divergenceTypeIError hk D P (c / (n : ℝ)) n -
        genChiSqTail (nullDivSpectrum hk hD P) c| ≤ M₀ / √(n : ℝ)) :
    (∃ r : ℕ → ℝ, ∃ C₁ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      0 < r n ∧ divergenceTypeIError hk D P (r n) n ≤ ε ∧
      0 < divergenceTypeIIError hk D P Q (r n) n ∧
      (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε -
          C₁ * Real.log (n : ℝ) ≤
        -Real.log (divergenceTypeIIError hk D P Q (r n) n)) ∧
    (∃ C₂ > 0, ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ r : ℝ, 0 < r →
      divergenceTypeIError hk D P r n ≤ ε →
      0 < divergenceTypeIIError hk D P Q r n ∧
      -Real.log (divergenceTypeIIError hk D P Q r n) ≤
        (n : ℝ) * klSimplex P Q - √(n : ℝ) * secondOrderCoeff hk hD P Q ε +
          C₂ * Real.log (n : ℝ)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / √((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [δ, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
  have h_rate' : ∀ n ≥ max N₀ 1, ∀ c : ℝ, 0 < c →
      |divergenceTypeIError hk D P (c / (n : ℝ)) n -
        genChiSqTail (nullDivSpectrum hk hD P) c| ≤ (2 * M₀) * δ n := by
    intro n hn c hc; simp only [Nat.max_le] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_le : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) :=
      (Real.sqrt_le_sqrt (by linarith : (n : ℝ) + 1 ≤ 4 * (n : ℝ))).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
    have hdiv_le : 1 / √(n : ℝ) ≤ 2 * δ n := by
      dsimp [δ]; rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity)]
      linarith
    exact (h_sqrt_rate n (by omega) c hc).trans
      (by nlinarith [show 0 ≤ M₀ / √(n : ℝ) by positivity,
        show M₀ / √(n : ℝ) = M₀ * (1 / √(n : ℝ)) by ring])
  have hmax_log : ∀ n ≥ 3, max (δ n * √(n : ℝ)) (Real.log (n : ℝ)) ≤
      max (1 / Real.log 3) 1 * Real.log (n : ℝ) := by
    intro n hn; have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hle1 : δ n * √(n : ℝ) ≤ 1 := by
      dsimp [δ]; rw [one_div_mul_eq_div]
      exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    have h1_log : δ n * √(n : ℝ) ≤ (1 / Real.log 3) * Real.log (n : ℝ) := by
      have h := add_const_le_mul_log (a := 0) zero_le_one (by omega : 3 ≤ n); linarith
    exact max_le (h1_log.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn))
      (le_mul_of_one_le_left hlog_nn (le_max_right _ _))
  obtain ⟨r, C₁, hC₁, N₁, h_ach⟩ :=
    divergence_test_achievability_of_rate hk hD P Q hPQ hε (by positivity) hδ_pos hδ_lim h_rate'
  obtain ⟨C₂, hC₂, N₂, h_conv⟩ :=
    divergence_test_converse_of_rate hk hD P Q hPQ hε (by positivity) hδ_pos hδ_lim h_rate'
  let M_log := max (1 / Real.log 3) 1
  refine ⟨⟨r, C₁ * M_log, by positivity, max N₁ 3, fun n hn ↦ ?_⟩,
    ⟨C₂ * M_log, by positivity, max N₂ 3, fun n hn r hr_pos hr_le ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h_ach n (by omega)
    have hm := mul_le_mul_of_nonneg_left (hmax_log n (by omega)) hC₁.le
    dsimp [M_log] at hm ⊢; exact ⟨h1, h2, h3, by linarith⟩
  · obtain ⟨h1, h2⟩ := h_conv n (by omega) r hr_pos hr_le
    have hm := mul_le_mul_of_nonneg_left (hmax_log n (by omega)) hC₂.le
    dsimp [M_log] at hm ⊢; exact ⟨h1, by linarith⟩

end InvariantSpecialization

/-! ### 4. Comparison with the Neyman–Pearson Test (`Proposition \ref{lem:chi-normal}`) -/

section NeymanPearsonComparison

private lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by ext i; simp

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma isHermitian_nonsing_inv {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hdet : H.det ≠ 0) : H⁻¹.IsHermitian := by
  have h := congrArg Matrix.conjTranspose (Matrix.mul_nonsing_inv H hdet.isUnit)
  rw [Matrix.conjTranspose_mul, hH.eq, Matrix.conjTranspose_one] at h
  exact (Matrix.inv_eq_left_inv h).symm

private lemma inner_hermitian_mul_toEuclideanLin {d : ℕ} {H M : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (H * M * H).toEuclideanLin u⟫ =
      ⟪H.toEuclideanLin u, M.toEuclideanLin (H.toEuclideanLin u)⟫ := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  set y := M.toEuclideanLin (H.toEuclideanLin u)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hHij : H j i = H i j := by simpa using congrFun (congrFun hH i) j
  rw [hHij]; ring

private lemma inner_hermitian_self_sq {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHermitian) (c : EuclideanSpace ℝ (Fin d)) :
    ⟪R.toEuclideanLin c, R.toEuclideanLin c⟫ = ⟪c, (R * R).toEuclideanLin c⟫ := by
  have h := inner_hermitian_mul_toEuclideanLin (M := (1 : Matrix (Fin d) (Fin d) ℝ)) hR c
  rw [Matrix.mul_one, toEuclideanLin_one_apply] at h; exact h.symm

/-- **Proposition `lem:chi-normal`** (`results.tex:140-181`, `\eqref{eq:qsotgnp}`): for every
simplex divergence `D` (`2 ≤ k`), distinct `P ≠ Q`, and `ε ∈ (0, 1)`, the second-order term
magnitude of the divergence test strictly exceeds that of the Neyman–Pearson test. -/
theorem neymanPearsonSecondOrderCoeff_lt_secondOrderCoeff {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    √(klVariance P Q) * stdNormalInvTail ε < secondOrderCoeff hk hD P Q ε := by
  let d := k - 1
  have hd_pos : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let S := simplexCovMatrix hk P; let A := divergenceMatrix hk D P
  have hS : S.PosDef := posDef_simplexCovMatrix hk P
  have hA : A.PosDef := posDef_divergenceMatrix hD P
  let R := CFC.sqrt S
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : R.det ≠ 0 := fun h0 ↦ hS.det_pos.ne' (by rw [← hR_sq, Matrix.det_mul, h0, zero_mul])
  have hA_det : A.det ≠ 0 := hA.det_pos.ne'
  let B := R * A * R
  have hB_det : B.det ≠ 0 := by
    dsimp [B]; rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hR_det hA_det) hR_det
  have hB_herm : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S hA.isHermitian
  let w := nullDivSpectrum hk hD P
  have hw_eq : w = hB_herm.eigenvalues := nullDivSpectrum_def hk hD P
  have hw_pos : ∀ i : Fin d, 0 < w i := nullDivSpectrum_pos hk hD P
  obtain ⟨j_max, _, hj_max⟩ :=
    Finset.exists_max_image Finset.univ w ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let lam_max := w j_max; have hlam_pos : 0 < lam_max := hw_pos j_max
  have h_quant := stdNormalInvTail_lt_sqrt_genChiSqInvTail_div_sqrt hw_pos j_max hε
  let c := logRatioCoord hk P Q; let u : EuclideanSpace ℝ (Fin d) := R.toEuclideanLin c
  have hB_inv : B⁻¹ = R⁻¹ * A⁻¹ * R⁻¹ := Matrix.inv_eq_right_inv (by
    calc (R * A * R) * (R⁻¹ * A⁻¹ * R⁻¹)
        = R * (A * ((R * R⁻¹) * (A⁻¹ * R⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = R * ((A * A⁻¹) * R⁻¹) := by
          rw [Matrix.mul_nonsing_inv R hR_det.isUnit, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv A hA_det.isUnit, Matrix.one_mul,
            Matrix.mul_nonsing_inv R hR_det.isUnit])
  have hR_inv_u : R⁻¹.toEuclideanLin u = c := by
    dsimp [u]; rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul R hR_det.isUnit,
      toEuclideanLin_one_apply]
  have hu_norm_sq : ‖u‖ ^ 2 = klVariance P Q := by
    rw [← real_inner_self_eq_norm_sq, klVariance_eq_quadForm hk P Q]
    exact (inner_hermitian_self_sq hR_herm c).trans (by rw [hR_sq])
  have hu_Binv : ⟪u, B⁻¹.toEuclideanLin u⟫ = ⟪c, A⁻¹.toEuclideanLin c⟫ := by
    rw [hB_inv, inner_hermitian_mul_toEuclideanLin (isHermitian_nonsing_inv hR_herm hR_det) u,
      hR_inv_u]
  let U := hB_herm.eigenvectorBasis
  have hBinv_eig : ∀ j : Fin d, B⁻¹.toEuclideanLin (U j) = (w j)⁻¹ • U j := fun j ↦ by
    have h1 : B.toEuclideanLin (U j) = w j • U j := by
      rw [hw_eq]; exact hB_herm.toEuclideanLin_eigenvectorBasis j
    have h2 : B⁻¹.toEuclideanLin (B.toEuclideanLin (U j)) = U j := by
      rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul B hB_det.isUnit,
        toEuclideanLin_one_apply]
    rw [h1, map_smul] at h2
    calc B⁻¹.toEuclideanLin (U j)
        = (w j)⁻¹ • (w j • B⁻¹.toEuclideanLin (U j)) := by
          rw [smul_smul, inv_mul_cancel₀ (hw_pos j).ne', one_smul]
      _ = (w j)⁻¹ • U j := by rw [h2]
  have h_rr_inv : lam_max⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, B⁻¹.toEuclideanLin u⟫ := by
    let α := U.repr u
    have h_inner_exp : ⟪u, B⁻¹.toEuclideanLin u⟫ = ∑ j : Fin d, (w j)⁻¹ * (α j) ^ 2 := by
      conv_lhs => rw [(U.sum_repr u).symm]
      simp only [map_sum, map_smul, hBinv_eig, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, U.orthonormal.1 i]; dsimp [α]; ring
      · intro j _ hji; rw [U.orthonormal.2 hji, mul_zero, mul_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h_norm_exp : ‖u‖ ^ 2 = ∑ j : Fin d, (α j) ^ 2 := by
      rw [← U.repr.norm_map u, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [α, Real.norm_eq_abs, sq_abs]
    rw [h_inner_exp, h_norm_exp, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (inv_anti₀ (hw_pos j) (hj_max j (Finset.mem_univ j))) (sq_nonneg _)
  have h_quad_lb : √(klVariance P Q) / √lam_max ≤ √⟪c, A⁻¹.toEuclideanLin c⟫ :=
    (Real.sqrt_div (klVariance_nonneg P Q) lam_max).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [← hu_norm_sq, ← hu_Binv, div_eq_inv_mul]; exact h_rr_inv))
  have hV_pos : 0 < √(klVariance P Q) := Real.sqrt_pos.mpr ((klVariance_pos_iff hk P Q).mpr hPQ)
  calc √(klVariance P Q) * stdNormalInvTail ε
      < √(klVariance P Q) * (√(genChiSqInvTail w ε) / √lam_max) :=
        mul_lt_mul_of_pos_left h_quant hV_pos
    _ = (√(klVariance P Q) / √lam_max) * √(genChiSqInvTail w ε) := by ring
    _ ≤ √⟪c, A⁻¹.toEuclideanLin c⟫ * √(genChiSqInvTail w ε) :=
        mul_le_mul_of_nonneg_right h_quad_lb (Real.sqrt_nonneg _)
    _ = secondOrderCoeff hk hD P Q ε := (secondOrderCoeff_def hk hD P Q ε).symm

end NeymanPearsonComparison

end Papers.arxiv_2403_03537
end

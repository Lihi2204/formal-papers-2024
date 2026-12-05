module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11081.Defs
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib

import Papers.arxiv_2401_11081.Regularization
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Subsequence Convergence-in-Measure, Orthogonal Bag Block Basis, and Wishart Spectral Floor

This module establishes three foundational analytical pillars used across the asymptotic bias,
variance, and label-DP risk proofs of `arXiv:2401.11081v1`:

1. **Subsequence and uniformly square-integrable averaging in probability**:
   `tendstoInMeasure_const_of_fast_subseq` reduces convergence in probability along a diverging
   dimension schedule $d_r \to \infty$ to fast subsequences satisfying $d_{\varphi(r)} \ge r + 1$,
   and `tendstoInMeasure_avg_of_identDistrib_on_goodEvent` proves convergence in probability of
   empirical averages $\frac{1}{m_r} \sum_{b=1}^{m_r} Y_{r,b}$ whose summands are identically
   distributed and uniformly $L^2$-bounded when restricted to high-probability events $G_r$.
2. **Simultaneous orthogonal block diagonalization of $(S^\top S, E, \Lambda)$**:
   `exists_orthogonal_bagBlockBasis` constructs an orthogonal matrix $Q \in \mathbb{R}^{n \times n}$
   whose first $m$ columns equal $S^\top$ and which simultaneously conjugates $E$, $S^\top S$, and
   $\Lambda$ to `blockWeightDiag`, `blockBagProjDiag`, and `blockLambdaDiag`, paired with left and
   right orthogonal invariance of standard Gaussian design matrices.
3. **Wishart smallest-eigenvalue floor and deterministic operator bounds**:
   `exists_wishart_quadratic_floor` establishes an exponential-tail high-probability event $G_r$ on
   which $X_r^\top X_r \succeq c_0 d_r I_{d_r}$ in the proportional regime $n_r / d_r \to \psi > 1$,
   and `posDef_quadWeight_of_quadFloor`,
   `norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le`, and
   `norm_interpGainMatrix_interpLambdaMatrix_mulVec_sq_le` derive deterministic quadratic and
   Euclidean norm bounds for $X^\top E X$, $M S^\top$, and $M \Lambda$.

## Main declarations

* `Papers.«arxiv-2401.11081».tendstoInMeasure_const_of_fast_subseq`,
  `Papers.«arxiv-2401.11081».tendstoInMeasure_avg_of_identDistrib_on_goodEvent`
* `Papers.«arxiv-2401.11081».blockWeightDiag`,
  `Papers.«arxiv-2401.11081».blockBagProjDiag`,
  `Papers.«arxiv-2401.11081».blockLambdaDiag`,
  `Papers.«arxiv-2401.11081».exists_orthogonal_bagBlockBasis`,
  `Papers.«arxiv-2401.11081».hasLaw_mul_orthogonal_stdGaussianMatrix`,
  `Papers.«arxiv-2401.11081».hasLaw_mul_right_orthogonal_stdGaussianMatrix`
* `Papers.«arxiv-2401.11081».wishartFloorSet`,
  `Papers.«arxiv-2401.11081».exists_wishart_quadratic_floor`,
  `Papers.«arxiv-2401.11081».posDef_quadWeight_of_quadFloor`,
  `Papers.«arxiv-2401.11081».norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le`,
  `Papers.«arxiv-2401.11081».norm_interpGainMatrix_interpLambdaMatrix_mulVec_sq_le`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  lines 521--527, 543--546, 587--591 (`\label{proof:lem:bias}`), and lines 593--632
  (`\label{proof:lem:var}`).
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal

/-! ### 1. Convergence-in-probability subsequence and averaging principles -/

section ConvergenceInProbabilityTools

private lemma abs_le_add_ite_add_sq_div {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) (x : ℝ) :
    |x| ≤ η + (if η ≤ |x| then K else 0) + x ^ 2 / K := by
  have hsq : 0 ≤ x ^ 2 / K := div_nonneg (sq_nonneg x) hK.le
  split_ifs with h
  · rcases le_or_gt |x| K with hxK | hKx
    · linarith
    · have hmul : K * |x| ≤ x ^ 2 := by
        have h1 : K * |x| ≤ |x| * |x| := mul_le_mul_of_nonneg_right hKx.le (abs_nonneg x)
        simpa [sq_abs, sq] using h1
      have hdiv : |x| ≤ x ^ 2 / K := (le_div_iff₀' hK).mpr hmul
      linarith
  · have hlt : |x| < η := not_le.mp h
    linarith

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P) :
    Integrable Z P := by
  refine ((integrable_const (1 : ℝ)).add hZ2).mono' hZ_meas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|Z ω| - 1), sq_abs (Z ω), abs_nonneg (Z ω)]

/-- Fast-subsequence principle for convergence in probability: if $d_r \to \infty$ and
$f_{\varphi(r)} \xrightarrow{P} L$ along every strictly increasing subsequence $\varphi$ with
$d_{\varphi(r)} \ge r + 1$, then $f_r \xrightarrow{P} L$. -/
theorem tendstoInMeasure_const_of_fast_subseq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {f : ℕ → Ω → ℝ} {L : ℝ}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ r, r + 1 ≤ d (φ r)) →
      TendstoInMeasure P (fun r ↦ f (φ r)) atTop (fun _ ↦ L)) :
    TendstoInMeasure P f atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  set a : ℕ → ℝ := fun r ↦ P.real {ω | ε ≤ ‖f r ω - L‖}
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  have hex : ∀ k B : ℕ, ∃ n : ℕ, B ≤ n ∧ k ≤ d n ∧ δ ≤ a n := by
    intro k B
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hd k
    obtain ⟨n, hn_ge, hn_δ⟩ := hbad (max B N₀)
    have han_nn : 0 ≤ a n := measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg han_nn] at hn_δ
    exact ⟨n, (le_max_left B N₀).trans hn_ge, hN₀ n ((le_max_right B N₀).trans hn_ge), hn_δ⟩
  let step : ℕ → ℕ → ℕ := fun r prev ↦ Classical.choose (hex (r + 2) (prev + 1))
  have hstep : ∀ r prev,
      prev + 1 ≤ step r prev ∧ r + 2 ≤ d (step r prev) ∧ δ ≤ a (step r prev) :=
    fun r prev ↦ Classical.choose_spec (hex (r + 2) (prev + 1))
  let φ : ℕ → ℕ := fun r ↦ Nat.rec (Classical.choose (hex 1 0)) step r
  have hφ0 : 1 ≤ d (φ 0) ∧ δ ≤ a (φ 0) := by
    have h0 := Classical.choose_spec (hex 1 0)
    exact ⟨h0.2.1, h0.2.2⟩
  have hφ_succ : ∀ r, φ r < φ (r + 1) ∧ r + 2 ≤ d (φ (r + 1)) ∧ δ ≤ a (φ (r + 1)) := by
    intro r
    exact hstep r (φ r)
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ (hφ_succ r).1
  have hdfast : ∀ r, r + 1 ≤ d (φ r) := by
    rintro (_ | r)
    · exact hφ0.1
    · exact (hφ_succ r).2.1
  have ha_ge : ∀ r, δ ≤ a (φ r) := by
    rintro (_ | r)
    · exact hφ0.2
    · exact (hφ_succ r).2.2
  have hconv := (tendstoInMeasure_iff_measureReal_norm.mp (hsub φ hmono hdfast)) ε hε
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hconv) δ hδ
  have hlt := hR R le_rfl
  have han_nn : 0 ≤ a (φ R) := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg han_nn] at hlt
  linarith [ha_ge R]

/-- Averaging principle on high-probability good events: if $P(G_r^c) \to 0$,
$Y_{r,0} \xrightarrow{P} L$, the truncated summands $\mathbf{1}_{G_r} Y_{r,b}$ are identically
distributed across $b \in \mathrm{Fin}\,m_r$, and $\mathbb{E}[\mathbf{1}_{G_r} Y_{r,0}^2]$ is
eventually bounded, then $\frac{1}{m_r} \sum_{b=0}^{m_r - 1} Y_{r,b} \xrightarrow{P} L$. -/
theorem tendstoInMeasure_avg_of_identDistrib_on_goodEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ} (hm : ∀ r, 0 < m r)
    {G : ℕ → Set Ω} (hG_meas : ∀ r, MeasurableSet (G r))
    (hG_compl : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0))
    {Y : ∀ r, Fin (m r) → Ω → ℝ} (hY_meas : ∀ r b, AEStronglyMeasurable (Y r b) P)
    {L C : ℝ}
    (hY0_conv : TendstoInMeasure P (fun r ω ↦ Y r ⟨0, hm r⟩ ω) atTop (fun _ ↦ L))
    (hident : ∀ r (b : Fin (m r)),
      IdentDistrib (fun ω ↦ (G r).indicator (Y r b) ω)
        (fun ω ↦ (G r).indicator (Y r ⟨0, hm r⟩) ω) P P)
    (hsq : ∀ᶠ r in atTop,
      Integrable (fun ω ↦ ((G r).indicator (Y r ⟨0, hm r⟩) ω) ^ 2) P ∧
        ∫ ω, ((G r).indicator (Y r ⟨0, hm r⟩) ω) ^ 2 ∂P ≤ C) :
    TendstoInMeasure P (fun r ω ↦ (m r : ℝ)⁻¹ * ∑ b : Fin (m r), Y r b ω) atTop (fun _ ↦ L) := by
  let Ym : ∀ r, Fin (m r) → Ω → ℝ := fun r b ↦ (hY_meas r b).aemeasurable.mk (Y r b)
  have hYm_meas : ∀ r b, Measurable (Ym r b) :=
    fun r b ↦ (hY_meas r b).aemeasurable.measurable_mk
  have hYm_ae : ∀ r b, Y r b =ᵐ[P] Ym r b :=
    fun r b ↦ (hY_meas r b).aemeasurable.ae_eq_mk
  have hind_ae : ∀ r b,
      (fun ω ↦ (G r).indicator (Y r b) ω) =ᵐ[P] (fun ω ↦ (G r).indicator (Ym r b) ω) :=
    fun r b ↦ (hYm_ae r b).mono fun ω hω ↦ by
      by_cases hG : ω ∈ G r
      · simp [hG, hω]
      · simp [hG]
  have hG_real : Tendsto (fun r ↦ P.real (G r)ᶜ) atTop (𝓝 0) := by
    simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
      using hG_compl
  set W : ℕ → Ω → ℝ := fun r ω ↦ (G r).indicator (Ym r ⟨0, hm r⟩) ω - L
  have hW_meas : ∀ r, Measurable (W r) :=
    fun r ↦ ((hYm_meas r ⟨0, hm r⟩).indicator (hG_meas r)).sub measurable_const
  have hW_conv : ∀ η : ℝ, 0 < η → Tendsto (fun r ↦ P.real {ω | η ≤ |W r ω|}) atTop (𝓝 0) := by
    intro η hη
    have hY0m_conv : TendstoInMeasure P (fun r ω ↦ Ym r ⟨0, hm r⟩ ω) atTop (fun _ ↦ L) :=
      hY0_conv.congr_left fun r ↦ hYm_ae r ⟨0, hm r⟩
    have h1 := (tendstoInMeasure_iff_measureReal_norm.mp hY0m_conv) η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add hG_real) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
    have hsub_set : {ω | η ≤ |W r ω|} ⊆
        {ω | η ≤ ‖Ym r ⟨0, hm r⟩ ω - L‖} ∪ (G r)ᶜ := by
      intro ω hω
      by_cases hmem : ω ∈ G r
      · left
        simpa [W, Set.indicator_of_mem hmem, Real.norm_eq_abs] using hω
      · exact Or.inr hmem
    exact (measureReal_mono hsub_set).trans (measureReal_union_le _ _)
  set M : ℝ := 2 * max C 0 + 2 * L ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hW_sq : ∀ᶠ r in atTop,
      Integrable (fun ω ↦ (W r ω) ^ 2) P ∧ ∫ ω, (W r ω) ^ 2 ∂P ≤ M := by
    filter_upwards [hsq] with r ⟨hint0, hbd0⟩
    have hind0_sq_ae :
        (fun ω ↦ ((G r).indicator (Y r ⟨0, hm r⟩) ω) ^ 2) =ᵐ[P]
          (fun ω ↦ ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2) :=
      (hind_ae r ⟨0, hm r⟩).mono fun ω hω ↦ congrArg (· ^ 2) hω
    have hint_m : Integrable (fun ω ↦ ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2) P :=
      hint0.congr hind0_sq_ae
    have hbd_m : ∫ ω, ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2 ∂P ≤ max C 0 := by
      rw [← integral_congr_ae hind0_sq_ae]
      exact hbd0.trans (le_max_left C 0)
    have hdom : Integrable (fun ω ↦
        2 * ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2 + 2 * L ^ 2) P :=
      (hint_m.const_mul 2).add (integrable_const (2 * L ^ 2))
    have hpw : ∀ ω, (W r ω) ^ 2 ≤
        2 * ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2 + 2 * L ^ 2 := fun ω ↦ by
      dsimp [W]
      nlinarith [sq_nonneg ((G r).indicator (Ym r ⟨0, hm r⟩) ω + L)]
    have hintW2 : Integrable (fun ω ↦ (W r ω) ^ 2) P :=
      hdom.mono' ((hW_meas r).pow_const 2).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpw ω)
    refine ⟨hintW2, ?_⟩
    calc ∫ ω, (W r ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2 + 2 * L ^ 2) ∂P :=
          integral_mono hintW2 hdom hpw
      _ = 2 * (∫ ω, ((G r).indicator (Ym r ⟨0, hm r⟩) ω) ^ 2 ∂P) + 2 * L ^ 2 := by
          rw [integral_add (hint_m.const_mul 2) (integrable_const _), integral_const_mul]
          simp
      _ ≤ M := by simp only [M]; linarith
  have hW_L1 : Tendsto (fun r ↦ ∫ ω, |W r ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := δ / 3 with hη_def
    have hη_pos : 0 < η := by positivity
    set K : ℝ := 3 * M / δ
    have hK_pos : 0 < K := by positivity
    have hev_prob : ∀ᶠ r in atTop, P.real {ω | η ≤ |W r ω|} < δ / (3 * K) :=
      (hW_conv η hη_pos).eventually (gt_mem_nhds (by positivity))
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hW_sq.and hev_prob)
    refine ⟨R, fun r hr ↦ ?_⟩
    obtain ⟨⟨hintW2, hbdW2⟩, hprob⟩ := hR r hr
    have hint_abs : Integrable (fun ω ↦ |W r ω|) P :=
      (integrable_of_integrable_sq (hW_meas r).aestronglyMeasurable hintW2).abs
    set S_η : Set Ω := {ω | η ≤ |W r ω|}
    have hS_meas : MeasurableSet S_η :=
      measurableSet_Ici.preimage (continuous_abs.measurable.comp (hW_meas r))
    have h1_int : Integrable (fun ω ↦ η + S_η.indicator (fun _ ↦ K) ω) P :=
      (integrable_const η).add ((integrable_const K).indicator hS_meas)
    have h2_int : Integrable (fun ω ↦ (W r ω) ^ 2 / K) P := hintW2.div_const K
    let maj : Ω → ℝ := fun ω ↦ η + S_η.indicator (fun _ ↦ K) ω + (W r ω) ^ 2 / K
    have hmaj_int : Integrable maj P := h1_int.add h2_int
    have hle_maj : ∀ ω, |W r ω| ≤ maj ω := fun ω ↦ by
      simpa [maj, S_η, Set.indicator_apply] using
        abs_le_add_ite_add_sq_div hη_pos.le hK_pos (W r ω)
    have hint_le : ∫ ω, |W r ω| ∂P ≤
        η + K * P.real S_η + (∫ ω, (W r ω) ^ 2 ∂P) / K := by
      calc ∫ ω, |W r ω| ∂P ≤ ∫ ω, maj ω ∂P := integral_mono hint_abs hmaj_int hle_maj
        _ = η + K * P.real S_η + (∫ ω, (W r ω) ^ 2 ∂P) / K := by
            have hP1 : P.real Set.univ = 1 := by simp
            simp only [maj]
            rw [integral_add h1_int h2_int,
              integral_add (integrable_const η) ((integrable_const K).indicator hS_meas),
              integral_const, integral_indicator_const K hS_meas, integral_div K]
            simp only [hP1, smul_eq_mul]
            ring
    have hMK : (∫ ω, (W r ω) ^ 2 ∂P) / K ≤ δ / 3 := by
      calc (∫ ω, (W r ω) ^ 2 ∂P) / K ≤ M / K :=
            div_le_div_of_nonneg_right hbdW2 hK_pos.le
        _ = δ / 3 := by simp only [K]; field_simp [hM_pos.ne', hδ.ne']
    have hKP : K * P.real S_η < δ / 3 := by
      have h1 := mul_lt_mul_of_pos_left hprob hK_pos
      rwa [show K * (δ / (3 * K)) = δ / 3 by field_simp [hK_pos.ne']] at h1
    have hnn : 0 ≤ ∫ ω, |W r ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith [hη_def]
  set avgG : ℕ → Ω → ℝ := fun r ω ↦ (m r : ℝ)⁻¹ * ∑ b : Fin (m r), (G r).indicator (Ym r b) ω
  have havgG_meas : ∀ r, Measurable (avgG r) := fun r ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ ↦
      (hYm_meas r b).indicator (hG_meas r))
  have havgG_conv : TendstoInMeasure P avgG atTop (fun _ ↦ L) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hmarkov : ∀ᶠ r in atTop,
        P.real {ω | ε ≤ ‖avgG r ω - L‖} ≤ ε⁻¹ * ∫ ω, |W r ω| ∂P := by
      filter_upwards [hW_sq] with r ⟨hintW2, _⟩
      have hintW_abs : Integrable (fun ω ↦ |W r ω|) P :=
        (integrable_of_integrable_sq (hW_meas r).aestronglyMeasurable hintW2).abs
      have hident_m : ∀ b : Fin (m r),
          IdentDistrib (fun ω ↦ (G r).indicator (Ym r b) ω)
            (fun ω ↦ (G r).indicator (Ym r ⟨0, hm r⟩) ω) P P :=
        fun b ↦ (IdentDistrib.of_ae_eq
            (((hYm_meas r b).indicator (hG_meas r)).aemeasurable)
            (hind_ae r b).symm).trans
          ((hident r b).trans
            (IdentDistrib.of_ae_eq (hident r b).aemeasurable_snd (hind_ae r ⟨0, hm r⟩)))
      have hg_meas : Measurable (fun x : ℝ ↦ |x - L|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      have hWb_int : ∀ b : Fin (m r),
          Integrable (fun ω ↦ |(G r).indicator (Ym r b) ω - L|) P :=
        fun b ↦ ((hident_m b).comp hg_meas).integrable_iff.mpr hintW_abs
      have hWb_eq : ∀ b : Fin (m r),
          ∫ ω, |(G r).indicator (Ym r b) ω - L| ∂P = ∫ ω, |W r ω| ∂P :=
        fun b ↦ ((hident_m b).comp hg_meas).integral_eq
      have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr (hm r)
      have havg_pw : ∀ ω, ‖avgG r ω - L‖ ≤
          (m r : ℝ)⁻¹ * ∑ b : Fin (m r), |(G r).indicator (Ym r b) ω - L| := fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hrew : avgG r ω - L =
            (m r : ℝ)⁻¹ * ∑ b : Fin (m r), ((G r).indicator (Ym r b) ω - L) := by
          simp only [avgG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hm_pos).le
      set S_ε : Set Ω := {ω | ε ≤ ‖avgG r ω - L‖}
      have hS_meas : MeasurableSet S_ε :=
        measurableSet_Ici.preimage
          (continuous_norm.measurable.comp ((havgG_meas r).sub measurable_const))
      have hdom_avg : Integrable (fun ω ↦
          (m r : ℝ)⁻¹ * ∑ b : Fin (m r), |(G r).indicator (Ym r b) ω - L|) P :=
        (integrable_finsetSum Finset.univ fun b _ ↦ hWb_int b).const_mul _
      have hind_le : ∫ ω, S_ε.indicator (fun _ ↦ ε) ω ∂P ≤ ∫ ω, |W r ω| ∂P := by
        calc ∫ ω, S_ε.indicator (fun _ ↦ ε) ω ∂P
            ≤ ∫ ω, (m r : ℝ)⁻¹ * ∑ b : Fin (m r), |(G r).indicator (Ym r b) ω - L| ∂P := by
              refine integral_mono ((integrable_const ε).indicator hS_meas) hdom_avg fun ω ↦ ?_
              by_cases hω : ω ∈ S_ε
              · rw [Set.indicator_of_mem hω]
                have hω' : ε ≤ ‖avgG r ω - L‖ := hω
                exact hω'.trans (havg_pw ω)
              · rw [Set.indicator_of_notMem hω]
                exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
                  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ = (m r : ℝ)⁻¹ * ∑ b : Fin (m r), ∫ ω, |(G r).indicator (Ym r b) ω - L| ∂P := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hWb_int b]
          _ = ∫ ω, |W r ω| ∂P := by
              simp only [hWb_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              field_simp [hm_pos.ne']
      rw [integral_indicator_const ε hS_meas, smul_eq_mul] at hind_le
      exact (le_inv_mul_iff₀' hε).mpr hind_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hW_L1.const_mul ε⁻¹)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hmarkov
  have havgYm_conv :
      TendstoInMeasure P (fun r ω ↦ (m r : ℝ)⁻¹ * ∑ b : Fin (m r), Ym r b ω)
        atTop (fun _ ↦ L) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_measureReal_norm.mp havgG_conv) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add hG_real) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
    have hsub : {ω | ε ≤ ‖(m r : ℝ)⁻¹ * (∑ b : Fin (m r), Ym r b ω) - L‖} ⊆
        {ω | ε ≤ ‖avgG r ω - L‖} ∪ (G r)ᶜ := by
      intro ω hω
      by_cases hmem : ω ∈ G r
      · left
        simpa [avgG, Set.indicator_of_mem hmem] using hω
      · exact Or.inr hmem
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  refine havgYm_conv.congr_left fun r ↦ ?_
  have hall : ∀ᵐ ω ∂P, ∀ b : Fin (m r), Ym r b ω = Y r b ω :=
    ae_all_iff.mpr fun b ↦ (hYm_ae r b).symm
  exact hall.mono fun ω hω ↦ by simp [hω]

end ConvergenceInProbabilityTools

/-! ### 2. Orthogonal block basis diagonalizing $(S^\top S, E, \Lambda)$ -/

section OrthogonalBlockBasis

/-- Diagonal matrix on $\mathrm{Fin}\,n$ with first $m$ diagonal entries equal to $1$ and remaining
$n - m$ entries equal to $\rho$, representing $Q^\top E Q$. -/
def blockWeightDiag (m n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j : Fin n ↦ if j.val < m then 1 else ρ

lemma blockWeightDiag_def (m n : ℕ) (ρ : ℝ) :
    blockWeightDiag m n ρ = Matrix.diagonal fun j : Fin n ↦ if j.val < m then 1 else ρ := by rfl

@[simp, grind =]
lemma blockWeightDiag_apply (m n : ℕ) (ρ : ℝ) (i j : Fin n) :
    blockWeightDiag m n ρ i j =
      if i = j then (if i.val < m then 1 else ρ) else 0 := by
  simp [blockWeightDiag, Matrix.diagonal_apply]

/-- Diagonal projection matrix on $\mathrm{Fin}\,n$ onto the first $m$ coordinates, representing
$Q^\top S^\top S Q$. -/
def blockBagProjDiag (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j : Fin n ↦ if j.val < m then 1 else 0

lemma blockBagProjDiag_def (m n : ℕ) :
    blockBagProjDiag m n = Matrix.diagonal fun j : Fin n ↦ if j.val < m then 1 else 0 := by rfl

@[simp, grind =]
lemma blockBagProjDiag_apply (m n : ℕ) (i j : Fin n) :
    blockBagProjDiag m n i j =
      if i = j then (if i.val < m then 1 else 0) else 0 := by
  simp [blockBagProjDiag, Matrix.diagonal_apply]

/-- Diagonal matrix on $\mathrm{Fin}\,n$ with first $m$ diagonal entries equal to $0$ and remaining
$n - m$ entries equal to $\rho$, representing $Q^\top \Lambda Q$. -/
def blockLambdaDiag (m n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j : Fin n ↦ if j.val < m then 0 else ρ

lemma blockLambdaDiag_def (m n : ℕ) (ρ : ℝ) :
    blockLambdaDiag m n ρ = Matrix.diagonal fun j : Fin n ↦ if j.val < m then 0 else ρ := by rfl

@[simp, grind =]
lemma blockLambdaDiag_apply (m n : ℕ) (ρ : ℝ) (i j : Fin n) :
    blockLambdaDiag m n ρ i j =
      if i = j then (if i.val < m then 0 else ρ) else 0 := by
  simp [blockLambdaDiag, Matrix.diagonal_apply]

/-- Under a uniform bag partition with positive bag size $k > 0$, the number of bags $m$ is at most
the number of samples $n$. -/
lemma IsBagPartition.bags_le_samples {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) : m ≤ n := by
  rw [hB.sample_eq_mul]
  exact Nat.le_mul_of_pos_right m hk

/-- Existence of an $n \times n$ orthogonal matrix $Q$ whose first $m$ columns equal $S^\top$ and
which simultaneously diagonalizes $E$, $S^\top S$, and $\Lambda$ (`ICLR.tex`, lines 521--527 and
615--622). -/
theorem exists_orthogonal_bagBlockBasis {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 ∧
      (∀ (j : Fin m) (i : Fin n),
        Q i ⟨j.val, j.isLt.trans_le (hB.bags_le_samples hk)⟩ = (baggingMatrix B k)ᵀ i j) ∧
      (∀ ρ : ℝ, Qᵀ * interpWeightMatrix B k ρ * Q = blockWeightDiag m n ρ) ∧
      Qᵀ * ((baggingMatrix B k)ᵀ * baggingMatrix B k) * Q = blockBagProjDiag m n ∧
      (∀ ρ : ℝ, Qᵀ * interpLambdaMatrix B k ρ * Q = blockLambdaDiag m n ρ) := by
  have hSSt := baggingMatrix_mul_transpose hB hk
  set s : Set (Fin n) := {j : Fin n | j.val < m}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j.val < m then
      WithLp.toLp 2 (fun i : Fin n ↦ (baggingMatrix B k)ᵀ i ⟨j.val, hj⟩)
    else 0
  have hv_eq : ∀ (j : Fin n) (hj : j.val < m),
      v j = WithLp.toLp 2 (fun i : Fin n ↦ (baggingMatrix B k)ᵀ i ⟨j.val, hj⟩) := by
    intro j hj
    dsimp only [v]
    split_ifs
    rfl
  have hv_inner : ∀ (j₁ j₂ : Fin n) (h₁ : j₁.val < m) (h₂ : j₂.val < m),
      ⟪v j₁, v j₂⟫_ℝ =
        (1 : Matrix (Fin m) (Fin m) ℝ) ⟨j₁.val, h₁⟩ ⟨j₂.val, h₂⟩ := by
    intro j₁ j₂ h₁ h₂
    rw [hv_eq j₁ h₁, hv_eq j₂ h₂]
    simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, ← hSSt,
      Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have horth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    simp only [Set.domRestrict_apply, hv_inner j₁ j₂ h₁ h₂, Matrix.one_apply, Subtype.mk.injEq,
      Fin.ext_iff]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hQtQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hob := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    simpa [Q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm] using hob
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hcol : ∀ (j : Fin m) (i : Fin n),
      Q i ⟨j.val, j.isLt.trans_le (hB.bags_le_samples hk)⟩ = (baggingMatrix B k)ᵀ i j := by
    intro j i
    set jn : Fin n := ⟨j.val, j.isLt.trans_le (hB.bags_le_samples hk)⟩
    have hmem : jn ∈ s := j.isLt
    have hbj := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp i) (hb jn hmem)
    rw [hv_eq jn j.isLt] at hbj
    simpa [Q] using hbj
  have hSQ : ∀ (a : Fin m) (j : Fin n),
      (baggingMatrix B k * Q) a j = if a.val = j.val then 1 else 0 := by
    intro a j
    set an : Fin n := ⟨a.val, a.isLt.trans_le (hB.bags_le_samples hk)⟩
    calc (baggingMatrix B k * Q) a j
        = ∑ i : Fin n, Q i an * Q i j := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcol a i, Matrix.transpose_apply]
      _ = (Qᵀ * Q) an j := by simp [Matrix.mul_apply]
      _ = if a.val = j.val then 1 else 0 := by
          rw [hQtQ, Matrix.one_apply]
          simp [an, Fin.ext_iff]
  have hproj : Qᵀ * ((baggingMatrix B k)ᵀ * baggingMatrix B k) * Q = blockBagProjDiag m n := by
    have hassoc : Qᵀ * ((baggingMatrix B k)ᵀ * baggingMatrix B k) * Q =
        (baggingMatrix B k * Q)ᵀ * (baggingMatrix B k * Q) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc]
    ext j₁ j₂
    rw [Matrix.mul_apply, blockBagProjDiag_apply]
    simp only [Matrix.transpose_apply, hSQ]
    by_cases hj : j₁ = j₂
    · subst hj
      have hdiag : (∑ a : Fin m,
          (if a.val = j₁.val then (1 : ℝ) else 0) *
            (if a.val = j₁.val then (1 : ℝ) else 0)) =
          ∑ a : Fin m, if a.val = j₁.val then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases h : a.val = j₁.val <;> simp [h]
      rw [hdiag]
      by_cases hlt : j₁.val < m
      · simp only [↓reduceIte, hlt]
        have huniq : (∑ a : Fin m, if a.val = j₁.val then (1 : ℝ) else 0) =
            ∑ a : Fin m, if a = ⟨j₁.val, hlt⟩ then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by simp [Fin.ext_iff]
        rw [huniq, Finset.sum_ite_eq']
        simp
      · simp only [↓reduceIte, hlt]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a.val ≠ j₁.val := Nat.ne_of_lt (lt_of_lt_of_le a.isLt (not_lt.mp hlt))
        simp [hne]
    · simp only [hj, ↓reduceIte]
      have hj_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hj
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha1 : a.val = j₁.val
      · simp [ha1, hj_val]
      · simp [ha1]
  have hweight : ∀ ρ : ℝ, Qᵀ * interpWeightMatrix B k ρ * Q = blockWeightDiag m n ρ := by
    intro ρ
    rw [interpWeightMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQtQ, Matrix.mul_smul, Matrix.smul_mul, hproj]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, blockBagProjDiag_apply,
      blockWeightDiag_apply, smul_eq_mul]
    split_ifs <;> ring
  have hlambda : ∀ ρ : ℝ, Qᵀ * interpLambdaMatrix B k ρ * Q = blockLambdaDiag m n ρ := by
    intro ρ
    rw [interpLambdaMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQtQ, hproj]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, blockBagProjDiag_apply,
      blockLambdaDiag_apply, smul_eq_mul]
    split_ifs <;> ring
  exact ⟨Q, hQtQ, hQQt, hcol, hweight, hproj, hlambda⟩

/-- Left isometric invariance of `stdGaussianMatrix`: if $X$ has law `stdGaussianMatrix n d` and
$Q^\top Q = I_k$, then $Q^\top X$ has law `stdGaussianMatrix k d`. -/
theorem hasLaw_mul_orthogonal_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin k) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P) (hQ : Qᵀ * Q = 1) :
    HasLaw (fun ω ↦ Qᵀ * X ω) (TauCeti.Probability.stdGaussianMatrix k d) P :=
  (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix hQ).fun_comp_hasLaw hX

/-- Right isometric invariance of `stdGaussianMatrix`: if $X$ has law `stdGaussianMatrix n d` and
$R^\top R = I_k$, then $X R$ has law `stdGaussianMatrix n k`. -/
theorem hasLaw_mul_right_orthogonal_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d k : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin k) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P) (hR : Rᵀ * R = 1) :
    HasLaw (fun ω ↦ X ω * R) (TauCeti.Probability.stdGaussianMatrix n k) P :=
  (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hR).fun_comp_hasLaw hX

end OrthogonalBlockBasis

/-! ### 3. Wishart smallest-eigenvalue floor and deterministic operator bounds -/

section WishartAndOperatorBounds

/-- Matrix-space spectral floor set $\{M \in \mathbb{R}^{n \times d} \mid M^\top M \succ 0 \wedge
\forall v,\; c d \|v\|_2^2 \le v^\top M^\top M v\}$. -/
def wishartFloorSet (n d : ℕ) (c : ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {M | (Mᵀ * M).PosDef ∧ ∀ v : Fin d → ℝ, c * (d : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v)}

lemma wishartFloorSet_def (n d : ℕ) (c : ℝ) :
    wishartFloorSet n d c =
      {M | (Mᵀ * M).PosDef ∧ ∀ v : Fin d → ℝ, c * (d : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v)} := by
  rfl

@[simp, grind =]
lemma mem_wishartFloorSet_iff {n d : ℕ} {c : ℝ} {M : Matrix (Fin n) (Fin d) ℝ} :
    M ∈ wishartFloorSet n d c ↔
      (Mᵀ * M).PosDef ∧ ∀ v : Fin d → ℝ, c * (d : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rfl

/-- Left orthogonal multiplication preserves `wishartFloorSet`. -/
lemma mul_left_mem_wishartFloorSet_iff {n d : ℕ} {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix (Fin n) (Fin d) ℝ) :
    Q * M ∈ wishartFloorSet n d c ↔ M ∈ wishartFloorSet n d c := by
  have hgram : (Q * M)ᵀ * (Q * M) = Mᵀ * M := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ Qᵀ Q, hQ, Matrix.mul_one]
  simp only [mem_wishartFloorSet_iff, hgram]

/-- Right orthogonal multiplication preserves `wishartFloorSet`. -/
lemma mul_right_mem_wishartFloorSet_iff {n d : ℕ} {c : ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ * R = 1) (M : Matrix (Fin n) (Fin d) ℝ) :
    M * R ∈ wishartFloorSet n d c ↔ M ∈ wishartFloorSet n d c := by
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  suffices hdir : ∀ {A : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ},
      Uᵀ * U = 1 → U * Uᵀ = 1 → A ∈ wishartFloorSet n d c → A * U ∈ wishartFloorSet n d c by
    refine ⟨fun h ↦ ?_, hdir hR hRRt⟩
    have h1 := hdir (U := Rᵀ) (by simpa using hRRt) (by simpa using hR) h
    rwa [Matrix.mul_assoc, hRRt, Matrix.mul_one] at h1
  intro A U hUtU hUUt ⟨hpos, hfl⟩
  have hgram : (A * U)ᵀ * (A * U) = Uᵀ * (Aᵀ * A) * U := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hinj : Function.Injective U.mulVec := by
    intro x y hxy
    have h := congrArg Uᵀ.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hUtU] using h
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hgram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.conjTranspose_mul_mul_same hinj
  · rw [hgram]
    have hvv : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
        Matrix.one_mulVec]
    have hqv : v ⬝ᵥ ((Uᵀ * (Aᵀ * A) * U) *ᵥ v) = (U *ᵥ v) ⬝ᵥ ((Aᵀ * A) *ᵥ (U *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    rw [hqv, ← hvv]
    exact hfl (U *ᵥ v)

private lemma coe_wishartGram_featureRow {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    (TauCeti.Probability.wishartGram (featureRow M) : Matrix (Fin d) (Fin d) ℝ) = Mᵀ * M := by
  ext j l
  simp [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply]

private lemma measurePreserving_wishartGram_featureRow (n d : ℕ) :
    MeasurePreserving (fun M : Matrix (Fin n) (Fin d) ℝ ↦
        TauCeti.Probability.wishartGram (featureRow M))
      (TauCeti.Probability.stdGaussianMatrix n d)
      (TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n d
  let e : (i : Fin n) × Fin d ≃ Fin n × Fin d := Equiv.sigmaEquivProd (Fin n) (Fin d)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) e).symm
      (Measure.pi fun _ : Fin n × Fin d ↦ γ)
      (Measure.pi fun _ : (i : Fin n) × Fin d ↦ γ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ γ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) e)
  have h3 : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin d) ↦ ℝ)
      (Measure.pi fun _ : (i : Fin n) × Fin d ↦ γ)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ γ) :=
    TauCeti.measurePreserving_piCurry fun (_ : Fin n) (_ : Fin d) ↦ γ
  have hrow : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi fun _ : Fin d ↦ γ)
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian.trans multivariateGaussian_zero_one.symm⟩
  have h4 : MeasurePreserving (fun (x : Fin n → Fin d → ℝ) (i : Fin n) ↦ WithLp.toLp 2 (x i))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ γ)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    measurePreserving_pi _ _ fun _ ↦ hrow
  have h5 : MeasurePreserving
      (TauCeti.Probability.wishartGram (ι := Fin n) (p := d))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
      (TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    ⟨TauCeti.Probability.measurable_wishartGram,
      (TauCeti.Probability.wishartGramMeasure_eq_map_pi n 1).symm⟩
  have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have hfeat_meas : Measurable (featureRow (n := n) (d := d)) := by
    have hfn : (featureRow (n := n) (d := d)) =
        fun M i ↦ WithLp.toLp 2 (M i) := funext featureRow_def
    rw [hfn]
    exact measurable_pi_iff.mpr fun i ↦
      (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply)
  refine hcomp.congr (TauCeti.Probability.measurable_wishartGram.comp hfeat_meas)
    (ae_of_all _ fun M ↦ ?_)
  congr 1
  ext i j
  simp [e, MeasurableEquiv.coe_piCurry, Sigma.curry,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

private lemma le_wishartMinEigenvalue_iff_of_pos {d : ℕ} (hd : 0 < d)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (c : ℝ) :
    c ≤ TauCeti.Probability.wishartMinEigenvalue W ↔
      ∀ v : Fin d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((W : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) := by
  cases d with
  | zero => omega
  | succ m => exact TauCeti.Probability.le_wishartMinEigenvalue_iff W c

/-- `wishartFloorSet n d c` is a Borel-measurable subset of $\mathbb{R}^{n \times d}$. -/
theorem measurableSet_wishartFloorSet (n d : ℕ) (c : ℝ) :
    MeasurableSet (wishartFloorSet n d c) := by
  cases d with
  | zero =>
    have huniv : wishartFloorSet n 0 c = Set.univ := by
      ext M
      simp only [mem_wishartFloorSet_iff, Set.mem_univ, iff_true]
      refine ⟨?_, fun v ↦ ?_⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Matrix.IsHermitian.ext fun i ↦ Fin.elim0 i, fun x hx ↦ ?_⟩
        exact (hx (Subsingleton.elim x 0)).elim
      · simp [Subsingleton.elim v 0]
    rw [huniv]
    exact MeasurableSet.univ
  | succ m =>
    have hrew : wishartFloorSet n (m + 1) c =
        (fun M : Matrix (Fin n) (Fin (m + 1)) ℝ ↦
          TauCeti.Probability.wishartGram (featureRow M)) ⁻¹'
          {W | (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ∧
            c * ((m + 1 : ℕ) : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W} := by
      ext M
      simp only [mem_wishartFloorSet_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        TauCeti.Probability.le_wishartMinEigenvalue_iff, coe_wishartGram_featureRow]
    rw [hrew]
    have hm_gram : Measurable (fun M : Matrix (Fin n) (Fin (m + 1)) ℝ ↦
        TauCeti.Probability.wishartGram (featureRow M)) :=
      (measurePreserving_wishartGram_featureRow n (m + 1)).measurable
    have hm_set : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) |
          (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ∧
            c * ((m + 1 : ℕ) : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W} :=
      (TauCeti.isOpen_posDefMatrix (m + 1)).measurableSet.inter
        (measurableSet_Ici.preimage (TauCeti.Probability.measurable_wishartMinEigenvalue (m + 1)))
    exact hm_set.preimage hm_gram

/-- Wishart smallest-eigenvalue floor in the proportional high-dimensional regime $n_r / d_r \to
\psi > 1$: there exist $c_0 > 0$ and measurable events $G_r$ with exponentially decaying complement
probability $P(G_r^c) \le 2^{-(n_r - d_r + 1)}$ eventually, on which $X_r^\top X_r$ is positive
definite and satisfies $X_r^\top X_r \succeq c_0 d_r I_{d_r}$. -/
theorem exists_wishart_quadratic_floor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ → ℕ} {ψ : ℝ}
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hψ : 1 < ψ)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    ∃ (c₀ : ℝ) (G : ℕ → Set Ω),
      0 < c₀ ∧
      (∀ r, MeasurableSet (G r)) ∧
      Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, (P (G r)ᶜ).toReal ≤ (2 : ℝ) ^ (-((n r - d r + 1 : ℕ) : ℝ))) ∧
      (∀ r, ∀ ω ∈ G r, ((X r ω)ᵀ * X r ω).PosDef ∧
        ∀ v : Fin (d r) → ℝ, c₀ * (d r : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((X r ω)ᵀ * X r ω) *ᵥ v)) ∧
      (∀ r, ∀ᵐ ω ∂P, ω ∈ G r ↔ X r ω ∈ wishartFloorSet (n r) (d r) c₀) := by
  set c₀ : ℝ := (ψ - 1) ^ 2 / (64 * Real.exp 1 ^ 2 * ψ)
  have hψ_sub : 0 < ψ - 1 := sub_pos.mpr hψ
  have hψ_pos : 0 < ψ := zero_lt_one.trans hψ
  have hc₀ : 0 < c₀ := by positivity
  let Xm : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ :=
    fun r ↦ (hX r).aemeasurable.mk (X r)
  have hXm_meas : ∀ r, Measurable (Xm r) := fun r ↦ (hX r).aemeasurable.measurable_mk
  have hXm_ae : ∀ r, X r =ᵐ[P] Xm r := fun r ↦ (hX r).aemeasurable.ae_eq_mk
  let N : ℕ → Set Ω := fun r ↦ toMeasurable P {ω | X r ω ≠ Xm r ω}
  have hN_meas : ∀ r, MeasurableSet (N r) := fun r ↦ measurableSet_toMeasurable P _
  have hN_null : ∀ r, P (N r) = 0 := by
    intro r
    rw [measure_toMeasurable]
    exact ae_iff.mp (hXm_ae r)
  let G : ℕ → Set Ω := fun r ↦ (Xm r ⁻¹' wishartFloorSet (n r) (d r) c₀) \ N r
  have hG_meas : ∀ r, MeasurableSet (G r) := fun r ↦
    ((measurableSet_wishartFloorSet (n r) (d r) c₀).preimage (hXm_meas r)).diff (hN_meas r)
  have hG_on : ∀ r, ∀ ω ∈ G r, ((X r ω)ᵀ * X r ω).PosDef ∧
      ∀ v : Fin (d r) → ℝ, c₀ * (d r : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((X r ω)ᵀ * X r ω) *ᵥ v) := by
    intro r ω ⟨hmem, hnotN⟩
    have heq : X r ω = Xm r ω := by
      by_contra hne
      exact hnotN (subset_toMeasurable P _ hne)
    rwa [heq]
  have hG_ae : ∀ r, ∀ᵐ ω ∂P, ω ∈ G r ↔ X r ω ∈ wishartFloorSet (n r) (d r) c₀ := by
    intro r
    have hnotN : ∀ᵐ ω ∂P, ω ∉ N r := ae_iff.mpr (by simpa using hN_null r)
    filter_upwards [hXm_ae r, hnotN] with ω heq hnN
    simp [G, heq, hnN]
  have hev_lo : ∀ᶠ r in atTop, 1 + (ψ - 1) / 2 < (n r : ℝ) / (d r : ℝ) :=
    hrat.eventually (lt_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ r in atTop, (n r : ℝ) / (d r : ℝ) < 4 * ψ :=
    hrat.eventually (gt_mem_nhds (by linarith))
  have hG_exp : ∀ᶠ r in atTop, (P (G r)ᶜ).toReal ≤ (2 : ℝ) ^ (-((n r - d r + 1 : ℕ) : ℝ)) := by
    filter_upwards [hev_lo, hev_hi] with r hlo hhi
    have hdr_pos : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
    have hnr_gt : (d r : ℝ) + ((ψ - 1) / 2) * (d r : ℝ) < (n r : ℝ) := by
      have h1 := (lt_div_iff₀ hdr_pos).mp hlo
      linarith
    have hnr_lt : (n r : ℝ) < 4 * ψ * (d r : ℝ) := (div_lt_iff₀ hdr_pos).mp hhi
    have hdn_nat : d r ≤ n r := by
      have : (d r : ℝ) < (n r : ℝ) := by nlinarith
      exact_mod_cast this.le
    set p : ℕ := n r - d r
    have hdp_eq : d r + p = n r := Nat.add_sub_of_le hdn_nat
    have hdp_cast : (d r : ℝ) + (p : ℝ) = (n r : ℝ) := by exact_mod_cast hdp_eq
    have hp1_ge : ((ψ - 1) / 2) * (d r : ℝ) ≤ (p : ℝ) + 1 := by linarith
    have hnr_pos : (0 : ℝ) < n r := by linarith
    set thresh : ℝ := (((p : ℝ) + 1) / (2 * Real.exp 1 * Real.sqrt ((d r : ℝ) + p))) ^ 2
    have hc_le_thresh : c₀ * (d r : ℝ) ≤ thresh := by
      have hnum : ((ψ - 1) ^ 2 / 4) * (d r : ℝ) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 := by
        have h1 : (((ψ - 1) / 2) * (d r : ℝ)) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 :=
          sq_le_sq' (by nlinarith) hp1_ge
        linarith
      have hden_eq : (2 * Real.exp 1 * Real.sqrt ((d r : ℝ) + p)) ^ 2 =
          4 * Real.exp 1 ^ 2 * (n r : ℝ) := by
        rw [hdp_cast, mul_pow, mul_pow, Real.sq_sqrt hnr_pos.le]
        ring
      have hden_le : (2 * Real.exp 1 * Real.sqrt ((d r : ℝ) + p)) ^ 2 ≤
          16 * Real.exp 1 ^ 2 * ψ * (d r : ℝ) := by
        rw [hden_eq]
        nlinarith [sq_pos_of_pos (Real.exp_pos 1)]
      have hden_pos : 0 < (2 * Real.exp 1 * Real.sqrt ((d r : ℝ) + p)) ^ 2 := by
        rw [hden_eq]; positivity
      calc c₀ * (d r : ℝ)
          = (((ψ - 1) ^ 2 / 4) * (d r : ℝ) ^ 2) /
              (16 * Real.exp 1 ^ 2 * ψ * (d r : ℝ)) := by
              simp only [c₀]
              field_simp [(Real.exp_pos 1).ne', hψ_pos.ne', hdr_pos.ne']
              ring
        _ ≤ ((p : ℝ) + 1) ^ 2 / (2 * Real.exp 1 * Real.sqrt ((d r : ℝ) + p)) ^ 2 :=
              div_le_div₀ (by positivity) hnum hden_pos hden_le
        _ = thresh := (div_pow _ _ 2).symm
    have hXm_law : HasLaw (Xm r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P :=
      (hX r).congr (hXm_ae r).symm
    have hW_law : HasLaw (fun ω ↦ TauCeti.Probability.wishartGram (featureRow (Xm r ω)))
        (TauCeti.Probability.nonsingularWishartMeasure ((d r : ℝ) + p)
          (1 : Matrix (Fin (d r)) (Fin (d r)) ℝ)) P := by
      have h1 := (measurePreserving_wishartGram_featureRow (n r) (d r)).fun_comp_hasLaw hXm_law
      rwa [TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure
        Matrix.PosDef.one hdn_nat, ← hdp_cast] at h1
    have hcompl_sub : (G r)ᶜ ⊆
        (Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) ∪ N r := by
      intro ω hω
      by_cases hN : ω ∈ N r
      · exact Or.inr hN
      · exact Or.inl fun hmem ↦ hω ⟨hmem, hN⟩
    have hP_le : P (G r)ᶜ ≤ P (Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) := by
      calc P (G r)ᶜ ≤ P ((Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) ∪ N r) :=
            measure_mono hcompl_sub
        _ ≤ P (Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) + P (N r) := measure_union_le _ _
        _ = P (Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) := by rw [hN_null r, add_zero]
    set μW := TauCeti.Probability.nonsingularWishartMeasure ((d r : ℝ) + p)
      (1 : Matrix (Fin (d r)) (Fin (d r)) ℝ)
    have hpre_eq : Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ =
        {ω | ¬ ((TauCeti.Probability.wishartGram (featureRow (Xm r ω)) :
            Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          c₀ * (d r : ℝ) ≤
            TauCeti.Probability.wishartMinEigenvalue
              (TauCeti.Probability.wishartGram (featureRow (Xm r ω))))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_wishartFloorSet_iff, Set.mem_ofPred_eq,
        le_wishartMinEigenvalue_iff_of_pos (hd_pos r), coe_wishartGram_featureRow]
    have hbadW_meas : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (d r)) (Fin (d r)) ℝ) |
          ¬ ((W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
            c₀ * (d r : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W)} :=
      ((TauCeti.isOpen_posDefMatrix (d r)).measurableSet.inter
        (measurableSet_Ici.preimage
          (TauCeti.Probability.measurable_wishartMinEigenvalue (d r)))).compl
    have hPW_eq : P (Xm r ⁻¹' (wishartFloorSet (n r) (d r) c₀)ᶜ) =
        μW {W | ¬ ((W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          c₀ * (d r : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W)} := by
      rw [hpre_eq]
      exact hW_law.measure_eq hbadW_meas
    have hW_sub :
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (d r)) (Fin (d r)) ℝ) |
          ¬ ((W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
            c₀ * (d r : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W)} ⊆
        {W | ¬ (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef} ∪
        {W | (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < thresh} := by
      intro W hW
      by_cases hpd : (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef
      · right
        have hlt : TauCeti.Probability.wishartMinEigenvalue W < c₀ * (d r : ℝ) :=
          not_le.mp fun hle ↦ hW ⟨hpd, hle⟩
        exact ⟨hpd, hlt.trans_le hc_le_thresh⟩
      · exact Or.inl hpd
    have hnot_pd_zero : μW {W | ¬ (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef} = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ _)
    have hμW_prob : IsProbabilityMeasure μW :=
      hW_law.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hW_law.aemeasurable).mpr inferInstance
    have hμW_le : μW {W | ¬ ((W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          c₀ * (d r : ℝ) ≤ TauCeti.Probability.wishartMinEigenvalue W)} ≤
        μW {W | (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < thresh} := by
      calc _ ≤ μW ({W | ¬ (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef} ∪
              {W | (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
                TauCeti.Probability.wishartMinEigenvalue W < thresh}) := measure_mono hW_sub
        _ ≤ μW {W | ¬ (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef} +
              μW {W | (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
                TauCeti.Probability.wishartMinEigenvalue W < thresh} := measure_union_le _ _
        _ = _ := by rw [hnot_pd_zero, zero_add]
    have hreal_le : (P (G r)ᶜ).toReal ≤
        μW.real {W | (W : Matrix (Fin (d r)) (Fin (d r)) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < thresh} := by
      rw [measureReal_def]
      exact (ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top μW _)).mpr
        (hP_le.trans (hPW_eq.le.trans hμW_le))
    have hcd := TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure
      (k := d r) (p := p) (hd_pos r) two_pos
    refine hreal_le.trans (hcd.trans_eq ?_)
    congr 1
    simp [p]
  have hG_tendsto : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) := by
    rw [← ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
    have hexp_lim : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (-((n r - d r + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hexp_atBot : Tendsto (fun r : ℕ ↦ -((n r - d r + 1 : ℕ) : ℝ)) atTop atBot := by
        rw [Filter.tendsto_atBot]
        intro B
        have hd_big : ∀ᶠ r in atTop,
            ((-B + 1) / ((ψ - 1) / 2)) ≤ (d r : ℝ) := by
          obtain ⟨M, hM⟩ := exists_nat_ge ((-B + 1) / ((ψ - 1) / 2))
          filter_upwards [hd_top.eventually (eventually_ge_atTop M)] with r hr
          exact hM.trans (Nat.cast_le.mpr hr)
        filter_upwards [hev_lo, hd_big] with r hlo hdb
        have hdr_pos : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
        have hnr_gt : (d r : ℝ) + ((ψ - 1) / 2) * (d r : ℝ) < (n r : ℝ) := by
          have h1 := (lt_div_iff₀ hdr_pos).mp hlo
          linarith
        have hdn_nat : d r ≤ n r := by
          have : (d r : ℝ) < (n r : ℝ) := by nlinarith
          exact_mod_cast this.le
        have hcast : ((n r - d r + 1 : ℕ) : ℝ) = (n r : ℝ) - (d r : ℝ) + 1 := by
          push_cast [Nat.cast_sub hdn_nat]
          ring
        have hmul : -B + 1 ≤ ((ψ - 1) / 2) * (d r : ℝ) :=
          (div_le_iff₀' (by positivity)).mp hdb
        linarith
      exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp hexp_atBot
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hG_exp
  exact ⟨c₀, G, hc₀, hG_meas, hG_tendsto, hG_exp, hG_on, hG_ae⟩

/-- `interpWeightMatrix B k ρ` is symmetric for every bag family $B$, size $k$, and $\rho \in
\mathbb{R}$. -/
lemma transpose_interpWeightMatrix {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    (interpWeightMatrix B k ρ)ᵀ = interpWeightMatrix B k ρ := by
  simp [interpWeightMatrix_def]

/-- `interpLambdaMatrix B k ρ` is symmetric for every bag family $B$, size $k$, and $\rho \in
\mathbb{R}$. -/
lemma transpose_interpLambdaMatrix {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    (interpLambdaMatrix B k ρ)ᵀ = interpLambdaMatrix B k ρ := by
  simp [interpLambdaMatrix_def]

private lemma dotProduct_interpWeightMatrix_mulVec_ge {m n : ℕ} (B : Fin m → Finset (Fin n))
    (k : ℕ) {ρ : ℝ} (hρ1 : ρ ≤ 1) (w : Fin n → ℝ) :
    ρ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ w) := by
  rw [interpWeightMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  have hsq : 0 ≤ (baggingMatrix B k *ᵥ w) ⬝ᵥ (baggingMatrix B k *ᵥ w) :=
    Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  nlinarith

/-- Deterministic positive definiteness and spectral floor of $X^\top E X$ when $X^\top X \succeq
\mu I_d$ ($\mu > 0$) and $0 < \rho \le 1$. -/
theorem posDef_quadWeight_of_quadFloor {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    {ρ μ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (_hB : IsBagPartition B k) (_hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μ)
    (hfloor : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * X) *ᵥ v)) :
    (Xᵀ * interpWeightMatrix B k ρ * X).PosDef ∧
      ∀ v : Fin d → ℝ,
        (ρ * μ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ v) := by
  have hquad : ∀ v : Fin d → ℝ,
      (ρ * μ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ v) := by
    intro v
    have h1 : v ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ v) =
        (X *ᵥ v) ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ (X *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    calc (ρ * μ) * (v ⬝ᵥ v) = ρ * (μ * (v ⬝ᵥ v)) := by ring
      _ ≤ ρ * (v ⬝ᵥ ((Xᵀ * X) *ᵥ v)) := mul_le_mul_of_nonneg_left (hfloor v) hρ0.le
      _ = ρ * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) := by rw [h2]
      _ ≤ (X *ᵥ v) ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ (X *ᵥ v)) :=
          dotProduct_interpWeightMatrix_mulVec_ge B k hρ1 (X *ᵥ v)
  refine ⟨?_, hquad⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    change (Xᵀ * interpWeightMatrix B k ρ * X)ᵀ = Xᵀ * interpWeightMatrix B k ρ * X
    simp [Matrix.transpose_mul, transpose_interpWeightMatrix, Matrix.mul_assoc]
  · simp only [star_trivial]
    have hv_pos : 0 < v ⬝ᵥ v := by
      by_contra hle
      have h0 : v ⬝ᵥ v = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      exact hv (dotProduct_self_eq_zero.mp h0)
    have hρμ : 0 < ρ * μ := mul_pos hρ0 hμ
    exact lt_of_lt_of_le (mul_pos hρμ hv_pos) (hquad v)

private lemma real_norm_toLp_sq {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private lemma quadWeight_mul_gain_mulVec {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    {ρ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef) (w : Fin n → ℝ) :
    (Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (interpGainMatrix B k ρ X *ᵥ w) = Xᵀ *ᵥ w := by
  have hdet : IsUnit (Xᵀ * interpWeightMatrix B k ρ * X).det :=
    isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hA).ne'
  rw [interpGainMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma quad_gain_le_weight_quad {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    {ρ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hA : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef)
    (y : Fin n → ℝ) :
    let z := interpGainMatrix B k ρ X *ᵥ (interpWeightMatrix B k ρ *ᵥ y)
    z ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ z) ≤
      y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
  intro z
  set E := interpWeightMatrix B k ρ
  set A := Xᵀ * E * X
  have hAz : A *ᵥ z = Xᵀ *ᵥ (E *ᵥ y) := quadWeight_mul_gain_mulVec hA (E *ᵥ y)
  have hEt : Eᵀ = E := transpose_interpWeightMatrix B k ρ
  have hnn : 0 ≤ (X *ᵥ z - y) ⬝ᵥ (E *ᵥ (X *ᵥ z - y)) :=
    (mul_nonneg hρ0.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)).trans
      (dotProduct_interpWeightMatrix_mulVec_ge B k hρ1 (X *ᵥ z - y))
  have hexp : (X *ᵥ z - y) ⬝ᵥ (E *ᵥ (X *ᵥ z - y)) =
      y ⬝ᵥ (E *ᵥ y) - z ⬝ᵥ (A *ᵥ z) := by
    have hXz_adj : ∀ u : Fin n → ℝ, (X *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (Xᵀ *ᵥ u) := fun u ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hXz : (X *ᵥ z) ⬝ᵥ (E *ᵥ (X *ᵥ z)) = z ⬝ᵥ (A *ᵥ z) := by
      rw [hXz_adj]
      simp [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcross1 : (X *ᵥ z) ⬝ᵥ (E *ᵥ y) = z ⬝ᵥ (A *ᵥ z) := by
      rw [hXz_adj, hAz]
    have hcross2 : y ⬝ᵥ (E *ᵥ (X *ᵥ z)) = z ⬝ᵥ (A *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hEt, dotProduct_comm, hcross1]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hXz, hcross1, hcross2]
    ring
  linarith

/-- Deterministic Euclidean norm bound on $(M S^\top) u$: if $X^\top X \succeq \mu I_d$ ($\mu > 0$)
and $0 < \rho \le 1$, then $\|(M S^\top) u\|_2^2 \le (\rho \mu)^{-1} \|u\|_2^2$. -/
theorem norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le
    {m n d k : ℕ} {B : Fin m → Finset (Fin n)} {ρ μ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μ)
    (hfloor : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * X) *ᵥ v))
    (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 ((interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ) *ᵥ u)‖ ^ 2 ≤
      (ρ * μ)⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2 := by
  obtain ⟨hA, hA_fl⟩ := posDef_quadWeight_of_quadFloor hB hk hρ0 hρ1 hμ hfloor
  have hSSt := baggingMatrix_mul_transpose hB hk
  have hESt : interpWeightMatrix B k ρ * (baggingMatrix B k)ᵀ = (baggingMatrix B k)ᵀ := by
    rw [interpWeightMatrix_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_assoc, hSSt, Matrix.mul_one, ← add_smul]
    simp
  set y : Fin n → ℝ := (baggingMatrix B k)ᵀ *ᵥ u
  have hy_eq : interpWeightMatrix B k ρ *ᵥ y = y := by
    simp [y, Matrix.mulVec_mulVec, hESt]
  set z : Fin d → ℝ := (interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ) *ᵥ u
  have hz_eq : z = interpGainMatrix B k ρ X *ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
    rw [hy_eq]
    simp [z, y, Matrix.mulVec_mulVec]
  have hyy : y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) = u ⬝ᵥ u := by
    rw [hy_eq]
    simp only [y]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hSSt, Matrix.one_mulVec]
  have hle : (ρ * μ) * (z ⬝ᵥ z) ≤ u ⬝ᵥ u := by
    calc (ρ * μ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ z) := hA_fl z
      _ ≤ y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
          rw [hz_eq]
          exact quad_gain_le_weight_quad hρ0 hρ1 hA y
      _ = u ⬝ᵥ u := hyy
  rw [real_norm_toLp_sq, real_norm_toLp_sq]
  have hρμ : 0 < ρ * μ := mul_pos hρ0 hμ
  exact (le_inv_mul_iff₀ hρμ).mpr hle

/-- Deterministic Euclidean norm bound on $(M \Lambda) c$: if $X^\top X \succeq \mu I_d$
($\mu > 0$) and $0 < \rho \le 1$, then $\|(M \Lambda) c\|_2^2 \le \mu^{-1} \|c\|_2^2$. -/
theorem norm_interpGainMatrix_interpLambdaMatrix_mulVec_sq_le
    {m n d k : ℕ} {B : Fin m → Finset (Fin n)} {ρ μ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hB : IsBagPartition B k) (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μ)
    (hfloor : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * X) *ᵥ v))
    (c : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((interpGainMatrix B k ρ X * interpLambdaMatrix B k ρ) *ᵥ c)‖ ^ 2 ≤
      μ⁻¹ * ‖WithLp.toLp 2 c‖ ^ 2 := by
  obtain ⟨hA, hA_fl⟩ := posDef_quadWeight_of_quadFloor hB hk hρ0 hρ1 hμ hfloor
  have hSSt := baggingMatrix_mul_transpose hB hk
  set Pperp : Matrix (Fin n) (Fin n) ℝ := 1 - (baggingMatrix B k)ᵀ * baggingMatrix B k
  have hEP : interpWeightMatrix B k ρ * Pperp = interpLambdaMatrix B k ρ := by
    have hSP : (baggingMatrix B k)ᵀ * baggingMatrix B k * Pperp = 0 := by
      simp only [Pperp, Matrix.mul_sub, Matrix.mul_one]
      rw [Matrix.mul_assoc ((baggingMatrix B k)ᵀ) (baggingMatrix B k),
        ← Matrix.mul_assoc (baggingMatrix B k), hSSt, Matrix.one_mul, sub_self]
    rw [interpWeightMatrix_def, interpLambdaMatrix_def, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, hSP, smul_zero, add_zero]
  set y : Fin n → ℝ := Pperp *ᵥ c
  set z : Fin d → ℝ := (interpGainMatrix B k ρ X * interpLambdaMatrix B k ρ) *ᵥ c
  have hz_eq : z = interpGainMatrix B k ρ X *ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
    simp only [z, y, Matrix.mulVec_mulVec, hEP]
  have hyE : y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) ≤ ρ * (c ⬝ᵥ c) := by
    have hEy : interpWeightMatrix B k ρ *ᵥ y = ρ • y := by
      simp only [y, Pperp, Matrix.mulVec_mulVec, hEP, interpLambdaMatrix_def, Matrix.smul_mulVec]
    have hP2 : Pperp * Pperp = Pperp := by
      simp only [Pperp, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_assoc ((baggingMatrix B k)ᵀ) (baggingMatrix B k),
        ← Matrix.mul_assoc (baggingMatrix B k), hSSt, Matrix.one_mul]
      abel
    have hPt : Pperpᵀ = Pperp := by simp [Pperp]
    have hyy_le : y ⬝ᵥ y ≤ c ⬝ᵥ c := by
      have hdiff : c ⬝ᵥ c - y ⬝ᵥ y =
          (baggingMatrix B k *ᵥ c) ⬝ᵥ (baggingMatrix B k *ᵥ c) := by
        have hyy_eq : y ⬝ᵥ y = c ⬝ᵥ (Pperp *ᵥ c) := by
          simp only [y]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, Matrix.mulVec_mulVec, hP2,
            dotProduct_comm]
        have hSc : (baggingMatrix B k *ᵥ c) ⬝ᵥ (baggingMatrix B k *ᵥ c) =
            c ⬝ᵥ (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ c) := by
          symm
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hyy_eq, hSc]
        simp only [Pperp, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        ring
      have hSc_nn : 0 ≤ (baggingMatrix B k *ᵥ c) ⬝ᵥ (baggingMatrix B k *ᵥ c) :=
        Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
      linarith
    rw [hEy, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hyy_le hρ0.le
  have hle_ρ : (ρ * μ) * (z ⬝ᵥ z) ≤ ρ * (c ⬝ᵥ c) := by
    calc (ρ * μ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ z) := hA_fl z
      _ ≤ y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
          rw [hz_eq]
          exact quad_gain_le_weight_quad hρ0 hρ1 hA y
      _ ≤ ρ * (c ⬝ᵥ c) := hyE
  have hle : μ * (z ⬝ᵥ z) ≤ c ⬝ᵥ c :=
    le_of_mul_le_mul_left (by simpa [mul_assoc] using hle_ρ) hρ0
  rw [real_norm_toLp_sq, real_norm_toLp_sq]
  exact (le_inv_mul_iff₀ hμ).mpr hle

end WishartAndOperatorBounds

end Papers.arxiv_2401_11081

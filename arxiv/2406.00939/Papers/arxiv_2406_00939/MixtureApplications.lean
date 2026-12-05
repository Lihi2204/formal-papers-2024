module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.GaussianApplications

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Section IV.B: Mixture Family Applications

Formalization of Section IV.B (linear convex combinations `(1 - λ) Q + λ P`) of Yu–Wei–Zhang
(`arXiv:2406.00939v1`), built on `Papers/arxiv-2406.00939/NeighborhoodBounds.lean` and
`Papers/arxiv-2406.00939/GaussianApplications.lean` and verified under standard Lean axioms:

* **Mixture measure & density ratio**: `mixMeasure`, `mixMeasure_def`, `mixMeasure_apply`,
  `isProbabilityMeasure_mixMeasure`, `mixMeasure_absolutelyContinuous`, `rnDeriv_mixMeasure_ae`,
  and `toReal_rnDeriv_mixMeasure_ae`.
* **Exact divergence scalings & local Taylor asymptotics**: `chiSqDiv_mixMeasure_ne_top`,
  `chiSqDivReal_mixMeasure_eq`, `probTvDist_mixMeasure_eq`,
  `tendsto_fDiv_mixMeasure_taylor_of_quad`, and `tendsto_fDiv_mixMeasure_taylor_of_bdd`.
* **Exceedance thresholds, Markov tail bound & reverse Pinsker inequality**:
  `rnDeriv_mixMeasure_threshold_ae`, `measureReal_mixMeasure_tail_le`,
  `exists_isInGenQuasiEps_mixMeasure`, and `mixMeasure_chiSq_le_reverse_pinsker`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 1381–1420): Section IV.B.

## Discrepancies and repairs

* Line 1384: missing `λ ^ 2` factor in `(1 / 2) * g''(1) * λ ^ 2 * χ²(P ‖ Q) + o(λ ^ 2)`, plus
  quadratic-growth or bounded likelihood-ratio control for dominated convergence.
* Line 1414: `λ ^ 2 * χ²(P ‖ Q) / χ²((1 - λ) Q + λ P ‖ Q) = 1`, which violates `cTilde < 1`;
  any fixed `cTilde ∈ (0, 1)` suffices for sufficiently small `λ > 0`.
* Line 1418: the reverse-Pinsker lower bound carries `deltaCoeff` (`√Δ` after taking square roots)
  in the denominator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Section IV.B: Mixture Family `(1 - λ) Q + λ P` -/

section MixtureFamily

/-- Canonical mixture measure `(1 - lam) Q + lam P`. -/
noncomputable def mixMeasure {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ)
    (P Q : Measure Ω) : Measure Ω :=
  ENNReal.ofReal (1 - lam) • Q + ENNReal.ofReal lam • P

/-- Definitional unfolding of `mixMeasure`. -/
theorem mixMeasure_def {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (P Q : Measure Ω) :
    mixMeasure lam P Q = ENNReal.ofReal (1 - lam) • Q + ENNReal.ofReal lam • P := rfl

/-- Evaluation of `mixMeasure lam P Q` on any set `s`. -/
@[simp, grind =]
theorem mixMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (P Q : Measure Ω)
    (s : Set Ω) :
    mixMeasure lam P Q s = ENNReal.ofReal (1 - lam) * Q s + ENNReal.ofReal lam * P s := by
  simp [mixMeasure_def]

/-- When `P` and `Q` are probability measures and `lam ∈ [0, 1]`, `mixMeasure lam P Q` is a
probability measure. -/
theorem isProbabilityMeasure_mixMeasure {Ω : Type*} [MeasurableSpace Ω]
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mixMeasure lam P Q) := ⟨by
  rw [mixMeasure_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hlam1) hlam0, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- When `P ≪ Q`, `mixMeasure lam P Q ≪ Q`. -/
theorem mixMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ)
    {P Q : Measure Ω} (hPQ : P ≪ Q) : mixMeasure lam P Q ≪ Q := by
  rw [mixMeasure_def]
  exact (Measure.AbsolutelyContinuous.rfl.smul_left _).add_left (hPQ.smul_left _)

/-- Exact Radon–Nikodym derivative of `mixMeasure lam P Q` with respect to `Q`. -/
theorem rnDeriv_mixMeasure_ae {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    {P Q : Measure Ω} [SigmaFinite P] [SigmaFinite Q] :
    (mixMeasure lam P Q).rnDeriv Q =ᵐ[Q]
      fun x ↦ ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam * P.rnDeriv Q x := by
  let c₁ : ℝ≥0 := Real.toNNReal (1 - lam)
  let c₂ : ℝ≥0 := Real.toNNReal lam
  have h1 : ENNReal.ofReal (1 - lam) • Q = c₁ • Q := by rw [← Measure.coe_nnreal_smul]; rfl
  have h2 : ENNReal.ofReal lam • P = c₂ • P := by rw [← Measure.coe_nnreal_smul]; rfl
  rw [mixMeasure_def, h1, h2]
  filter_upwards [Measure.rnDeriv_add' (c₁ • Q) (c₂ • P) Q,
    Measure.rnDeriv_smul_left' Q Q c₁, Measure.rnDeriv_smul_left' P Q c₂, Q.rnDeriv_self]
    with x hadd hQ hP hself
  simp only [Pi.add_apply] at hadd
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hQ hP
  rw [Measure.coe_nnreal_smul] at hQ hP
  rw [hadd, hQ, hP, hself, mul_one]; rfl

/-- Real-valued Radon–Nikodym derivative of `mixMeasure lam P Q` with respect to `Q` `Q`-a.e. -/
theorem toReal_rnDeriv_mixMeasure_ae {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂Q, ((mixMeasure lam P Q).rnDeriv Q x).toReal =
      1 - lam + lam * (P.rnDeriv Q x).toReal := by
  filter_upwards [rnDeriv_mixMeasure_ae (lam := lam) (P := P) (Q := Q),
    P.rnDeriv_ne_top Q] with x hx htop
  rw [hx, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hlam1), ENNReal.toReal_ofReal hlam0]

private lemma mixMeasure_rnDeriv_pos_ae {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂Q, 0 < ((mixMeasure lam P Q).rnDeriv Q x).toReal := by
  filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam0
    (hlam1.trans (by norm_num))] with x hx
  rw [hx]; linarith [mul_nonneg hlam0 (ENNReal.toReal_nonneg (a := P.rnDeriv Q x))]

/-- Finiteness of `chiSqDiv (mixMeasure lam P Q) Q` whenever `chiSqDiv P Q ≠ ⊤` and
`lam ∈ [0, 1]`. -/
theorem chiSqDiv_mixMeasure_ne_top {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) :
    InformationTheory.chiSqDiv (mixMeasure lam P Q) Q ≠ ⊤ := by
  obtain ⟨hPQ, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi
  rw [InformationTheory.chiSqDiv_of_ac (mixMeasure_absolutelyContinuous lam hPQ)]
  have hae : (fun x : Ω ↦ ENNReal.ofReal
        ((((mixMeasure lam P Q).rnDeriv Q x).toReal - 1) ^ 2)) =ᵐ[Q]
      fun x ↦ ENNReal.ofReal (lam ^ 2 * ((P.rnDeriv Q x).toReal - 1) ^ 2) := by
    filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam0 hlam1] with x hx
    rw [hx]; congr 1; ring
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (lam ^ 2))
      (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_ne_top

/-- Exact mixture scaling identity:
`chiSqDivReal (mixMeasure lam P Q) Q = lam ^ 2 * chiSqDivReal P Q`. -/
theorem chiSqDivReal_mixMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) :
    chiSqDivReal (mixMeasure lam P Q) Q = lam ^ 2 * chiSqDivReal P Q := by
  rw [chiSqDivReal_eq_integral_of_ac (chiSqDiv_mixMeasure_ne_top hlam0 hlam1 hchi),
    chiSqDivReal_eq_integral_of_ac hchi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam0 hlam1] with x hx
  rw [hx]; ring

/-- Total variation scaling identity for mixtures:
`probTvDist (mixMeasure lam P Q) Q = lam * probTvDist P Q` for `lam ∈ [0, 1]` and `P ≪ Q`. -/
theorem probTvDist_mixMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ProbabilityTheory.probTvDist (mixMeasure lam P Q) Q =
      lam * ProbabilityTheory.probTvDist P Q := by
  let _ := isProbabilityMeasure_mixMeasure hlam0 hlam1 (P := P) (Q := Q)
  rw [ProbabilityTheory.probTvDist_def, ProbabilityTheory.probTvDist_def,
    MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac (mixMeasure_absolutelyContinuous lam hPQ),
    MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hPQ]
  conv_rhs => rw [mul_left_comm, ← integral_const_mul]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam0 hlam1] with x hx
  rw [hx, show (1 : ℝ) - (1 - lam + lam * (P.rnDeriv Q x).toReal) =
    lam * (1 - (P.rnDeriv Q x).toReal) by ring, abs_mul, abs_of_nonneg hlam0]

private lemma tendsto_fDiv_mixMeasure_taylor_aux {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤)
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂Q, ∀ lam ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |g (1 + lam * ((P.rnDeriv Q x).toReal - 1)) -
        deriv g 1 * (lam * ((P.rnDeriv Q x).toReal - 1))| ≤
        C * (lam * ((P.rnDeriv Q x).toReal - 1)) ^ 2) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) (1 / 2),
        InformationTheory.fDiv g (mixMeasure lam P Q) Q ≠ ⊤) ∧
      Tendsto
        (fun lam : ℝ ↦
          ((InformationTheory.fDiv g (mixMeasure lam P Q) Q).toReal -
            (1 / 2) * iteratedDeriv 2 g 1 * lam ^ 2 * chiSqDivReal P Q) / lam ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hdom_ae⟩ := hdom
  obtain ⟨hPQ, hint_sq⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi
  have hfin_fun : ∀ lam ∈ Set.Ioc (0 : ℝ) (1 / 2),
      InformationTheory.fDiv g (mixMeasure lam P Q) Q ≠ ⊤ := by
    intro lam hlam
    have hlam1 : lam ≤ 1 := hlam.2.trans (by norm_num)
    let _ := isProbabilityMeasure_mixMeasure hlam.1.le hlam1 (P := P) (Q := Q)
    rw [fDiv_eq_lintegral_ofReal_sub_deriv hg (mixMeasure_absolutelyContinuous lam hPQ)
      (Or.inr (mixMeasure_rnDeriv_pos_ae hlam.1.le hlam.2))]
    have hae : (fun x : Ω ↦ ENNReal.ofReal (g ((mixMeasure lam P Q).rnDeriv Q x).toReal -
          deriv g 1 * (((mixMeasure lam P Q).rnDeriv Q x).toReal - 1))) ≤ᵐ[Q]
        fun x ↦ ENNReal.ofReal (C * lam ^ 2 * ((P.rnDeriv Q x).toReal - 1) ^ 2) := by
      filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam.1.le hlam1, hdom_ae]
        with x hx hdx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hx, show 1 - lam + lam * (P.rnDeriv Q x).toReal =
        1 + lam * ((P.rnDeriv Q x).toReal - 1) by ring, add_sub_cancel_left]
      linarith only [(le_abs_self _).trans (hdx lam hlam),
        show C * (lam * ((P.rnDeriv Q x).toReal - 1)) ^ 2 =
          C * lam ^ 2 * ((P.rnDeriv Q x).toReal - 1) ^ 2 by ring]
    refine ((lintegral_mono_ae hae).trans_lt ?_).ne
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul (C * lam ^ 2))
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfin_fun, ?_⟩
  obtain ⟨K0, _, hK_bd⟩ := taylor_cubic_bound_on_Icc hg.contDiff (a := (1 / 2 : ℝ))
    (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  let rem : ℝ → ℝ := fun u ↦
    g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2
  let F : ℝ → Ω → ℝ := fun lam x ↦ rem (1 + lam * ((P.rnDeriv Q x).toReal - 1)) / lam ^ 2
  let bound : Ω → ℝ := fun x ↦
    (C + (1 / 2) * |iteratedDeriv 2 g 1|) * ((P.rnDeriv Q x).toReal - 1) ^ 2
  have hF_meas : ∀ᶠ lam in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F lam) Q := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    have hlam1 : lam ≤ 1 := hlam.2.trans (by norm_num)
    let _ := isProbabilityMeasure_mixMeasure hlam.1.le hlam1 (P := P) (Q := Q)
    have hpos := mixMeasure_rnDeriv_pos_ae hlam.1.le hlam.2 (P := P) (Q := Q)
    have hphi := integrable_sub_deriv_of_fDiv_ne_top hg (hfin_fun lam hlam)
      (mixMeasure_absolutelyContinuous lam hPQ) (Or.inr hpos)
    have hrem_int : Integrable (fun x ↦ rem (1 + lam * ((P.rnDeriv Q x).toReal - 1))) Q := by
      refine (hphi.sub (hint_sq.const_mul ((1 / 2) * iteratedDeriv 2 g 1 * lam ^ 2))).congr ?_
      filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam.1.le hlam1] with x hx
      simp only [Pi.sub_apply, rem]
      rw [hx, hg.one, show 1 - lam + lam * (P.rnDeriv Q x).toReal =
        1 + lam * ((P.rnDeriv Q x).toReal - 1) by ring]; ring
    exact (hrem_int.div_const (lam ^ 2)).aestronglyMeasurable
  have h_bound : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂Q, ‖F lam x‖ ≤ bound x := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    filter_upwards [hdom_ae] with x hdx
    rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hlam.1.ne')]
    have h1 := hdx lam hlam
    have h2 : |rem (1 + lam * ((P.rnDeriv Q x).toReal - 1))| ≤
        (C + (1 / 2) * |iteratedDeriv 2 g 1|) * (lam * ((P.rnDeriv Q x).toReal - 1)) ^ 2 := by
      dsimp only [rem]; rw [hg.one, sub_zero, add_sub_cancel_left]
      have htri := abs_sub (g (1 + lam * ((P.rnDeriv Q x).toReal - 1)) -
          deriv g 1 * (lam * ((P.rnDeriv Q x).toReal - 1)))
        ((1 / 2) * iteratedDeriv 2 g 1 * (lam * ((P.rnDeriv Q x).toReal - 1)) ^ 2)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (lam * ((P.rnDeriv Q x).toReal - 1)))] at htri
      linarith only [h1, htri]
    exact (div_le_div_of_nonneg_right h2 (sq_pos_of_ne_zero hlam.1.ne').le).trans_eq
      (by dsimp only [bound]; field_simp [hlam.1.ne'])
  have h_lim : ∀ᵐ x ∂Q, Tendsto (fun lam : ℝ ↦ F lam x) (𝓝[>] 0) (𝓝 0) := by
    refine ae_of_all Q fun x ↦ ?_
    set y : ℝ := (P.rnDeriv Q x).toReal - 1
    rcases eq_or_ne y 0 with hy | hy
    · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun lam ↦ by
        symm; simp [F, rem, show (P.rnDeriv Q x).toReal - 1 = 0 from hy, hg.one])
    · have h0_lim :
          Tendsto (fun lam : ℝ ↦ (1 / 6) * K0 * |y| ^ 3 * lam) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hid := ((continuous_id : Continuous (fun t : ℝ ↦ t)).continuousAt (x := 0)).tendsto
        simpa using (tendsto_const_nhds (x := (1 / 6) * K0 * |y| ^ 3)).mul
          (hid.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ h0_lim
      filter_upwards [Ioc_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (inv_pos.mpr (mul_pos two_pos (abs_pos.mpr hy))))] with lam hlam
      have hlamy : |lam * y| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hlam.1]
        have hle := hlam.2.trans (min_le_right _ _)
        rw [inv_eq_one_div, le_div_iff₀ (mul_pos two_pos (abs_pos.mpr hy))] at hle; linarith
      have hmem : 1 + lam * y ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
        obtain ⟨hlo, hhi⟩ := abs_le.mp hlamy; exact ⟨by linarith, by linarith⟩
      have hrem_y := hK_bd (1 + lam * y) hmem
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam.1] at hrem_y
      dsimp only [F, rem]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero hlam.1.ne'),
        add_sub_cancel_left]
      have heq :
          (1 / 6 : ℝ) * K0 * (lam * |y|) ^ 3 / lam ^ 2 = (1 / 6) * K0 * |y| ^ 3 * lam := by
        field_simp [hlam.1.ne']
      exact (div_le_div_of_nonneg_right hrem_y (sq_nonneg lam)).trans_eq heq
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    (hint_sq.const_mul _) h_lim
  simp only [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
  have hlam1 : lam ≤ 1 := hlam.2.trans (by norm_num)
  let _ := isProbabilityMeasure_mixMeasure hlam.1.le hlam1 (P := P) (Q := Q)
  have hpos := mixMeasure_rnDeriv_pos_ae hlam.1.le hlam.2 (P := P) (Q := Q)
  have htot := fDiv_toReal_eq_integral_sub_deriv hg (hfin_fun lam hlam)
    (mixMeasure_absolutelyContinuous lam hPQ) (Or.inr hpos)
  have hphi := integrable_sub_deriv_of_fDiv_ne_top hg (hfin_fun lam hlam)
    (mixMeasure_absolutelyContinuous lam hPQ) (Or.inr hpos)
  rw [htot, chiSqDivReal_eq_integral_of_ac hchi,
    show (1 / 2 : ℝ) * iteratedDeriv 2 g 1 * lam ^ 2 * ∫ x, ((P.rnDeriv Q x).toReal - 1) ^ 2 ∂Q =
      ∫ x, ((1 / 2) * iteratedDeriv 2 g 1 * lam ^ 2 * ((P.rnDeriv Q x).toReal - 1) ^ 2) ∂Q by
        rw [integral_const_mul],
    ← integral_sub hphi (hint_sq.const_mul _), ← integral_div]
  refine (integral_congr_ae ?_).symm
  filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam.1.le hlam1] with x hx
  simp only [F, rem]
  rw [hx, hg.one, show 1 - lam + lam * (P.rnDeriv Q x).toReal =
    1 + lam * ((P.rnDeriv Q x).toReal - 1) by ring]; ring

/-- Quadratic Taylor expansion for mixtures under quadratic growth on `[1/2, ∞)`:
`fDiv g (mixMeasure lam P Q) Q ≠ ⊤` on `(0, 1/2]` and equals
`(1 / 2) * g''(1) * lam ^ 2 * chiSqDivReal P Q + o(lam ^ 2)`. -/
theorem tendsto_fDiv_mixMeasure_taylor_of_quad {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g)
    (hg_quad : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ≥ 1 / 2, |g u - deriv g 1 * (u - 1)| ≤ C * (u - 1) ^ 2)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) (1 / 2), InformationTheory.fDiv g (mixMeasure lam P Q) Q ≠ ⊤) ∧
      Tendsto (fun lam : ℝ ↦ ((InformationTheory.fDiv g (mixMeasure lam P Q) Q).toReal -
          (1 / 2) * iteratedDeriv 2 g 1 * lam ^ 2 * chiSqDivReal P Q) / lam ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := hg_quad
  refine tendsto_fDiv_mixMeasure_taylor_aux hg hchi ⟨C, hC, ae_of_all Q fun x lam hlam ↦ ?_⟩
  have hu : 1 / 2 ≤ 1 + lam * ((P.rnDeriv Q x).toReal - 1) := by
    linarith [mul_nonneg hlam.1.le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)), hlam.2]
  simpa only [add_sub_cancel_left] using hbd _ hu

/-- Quadratic Taylor expansion for mixtures for arbitrary `IsD2Generator g` when `P.rnDeriv Q` is
`Q`-a.e. bounded: `fDiv g (mixMeasure lam P Q) Q ≠ ⊤` on `(0, 1/2]` and equals
`(1 / 2) * g''(1) * lam ^ 2 * chiSqDivReal P Q + o(lam ^ 2)`. -/
theorem tendsto_fDiv_mixMeasure_taylor_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ B) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) (1 / 2), InformationTheory.fDiv g (mixMeasure lam P Q) Q ≠ ⊤) ∧
      Tendsto (fun lam : ℝ ↦ ((InformationTheory.fDiv g (mixMeasure lam P Q) Q).toReal -
          (1 / 2) * iteratedDeriv 2 g 1 * lam ^ 2 * chiSqDivReal P Q) / lam ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbdd
  let U : ℝ := max 1 (1 + (B + 1) / 2)
  have hU_sub : Set.Icc (1 / 2 : ℝ) U ⊆ Set.Ioi 0 := fun _ hu ↦ lt_of_lt_of_le (by norm_num) hu.1
  have hcont2 : ContinuousOn (iteratedDeriv 2 g) (Set.Icc (1 / 2 : ℝ) U) :=
    ((hg.contDiff.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioi.uniqueDiffOn).mono
      hU_sub).congr fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi (hU_sub hu)).symm
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hcont2.abs
  set K0 : ℝ := max K 0
  have hK0 : 0 ≤ K0 := le_max_right K 0
  refine tendsto_fDiv_mixMeasure_taylor_aux hg hchi ⟨(1 / 2) * K0, by positivity, ?_⟩
  filter_upwards [hB] with x hx lam hlam
  have hlo : (1 / 2 : ℝ) ≤ 1 + lam * ((P.rnDeriv Q x).toReal - 1) := by
    linarith [mul_nonneg hlam.1.le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)), hlam.2]
  have hhi : 1 + lam * ((P.rnDeriv Q x).toReal - 1) ≤ U := by
    have h1 : lam * ((P.rnDeriv Q x).toReal - 1) ≤ (1 / 2) * (B + 1) := by
      rcases le_total 0 ((P.rnDeriv Q x).toReal - 1) with hpos | hneg
      · have h_le : (P.rnDeriv Q x).toReal - 1 ≤ B + 1 := by linarith
        exact (mul_le_mul hlam.2 h_le hpos (by norm_num)).trans_eq (by ring)
      · exact (mul_nonpos_of_nonneg_of_nonpos hlam.1.le hneg).trans (by
          have : 0 ≤ B + 1 := by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv Q x)]
          positivity)
    exact (by linarith : 1 + lam * ((P.rnDeriv Q x).toReal - 1) ≤ 1 + (B + 1) / 2).trans
      (le_max_right _ _)
  set u : ℝ := 1 + lam * ((P.rnDeriv Q x).toReal - 1)
  have hu_mem : u ∈ Set.Icc (1 / 2 : ℝ) U := ⟨hlo, hhi⟩
  rcases eq_or_ne u 1 with hu1 | hu1
  · have hmul0 : lam * ((P.rnDeriv Q x).toReal - 1) = 0 := by dsimp only [u] at hu1; linarith
    rw [hu1, hg.one, hmul0]; simp
  · have hu_sub : uIcc 1 u ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset zero_lt_one (hU_sub hu_mem)
    obtain ⟨θ, hθ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hu1.symm
      ((hg.contDiff.of_le (by norm_num)).mono hu_sub)
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at hrem
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul,
      iteratedDerivWithin_one] at hrem
    have hθ_Icc : θ ∈ Set.Icc (1 / 2 : ℝ) U :=
      (convex_Icc (1 / 2 : ℝ) U).ordConnected.uIcc_subset ⟨by norm_num, le_max_left _ _⟩ hu_mem
        (Set.uIoo_subset_uIcc_self hθ_mem)
    have hθ_abs : |iteratedDeriv 2 g θ| ≤ K0 := (hK ⟨θ, hθ_Icc, rfl⟩).trans (le_max_left K 0)
    have hd1 : derivWithin g (uIcc 1 u) 1 = deriv g 1 :=
      (hg.differentiableAt zero_lt_one).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hu1.symm 1 left_mem_uIcc)
    rw [hd1, hg.one, show ((Nat.factorial (1 + 1)) : ℝ) = 2 by norm_num [Nat.factorial]] at hrem
    have hu_eq : u - 1 = lam * ((P.rnDeriv Q x).toReal - 1) := by dsimp only [u]; ring
    have hreq : g u - deriv g 1 * (lam * ((P.rnDeriv Q x).toReal - 1)) =
        (iteratedDeriv 2 g θ / 2) * (lam * ((P.rnDeriv Q x).toReal - 1)) ^ 2 := by
      rw [← hu_eq]; linarith [hrem]
    rw [hreq, abs_mul, abs_div, abs_two,
      abs_of_nonneg (sq_nonneg (lam * ((P.rnDeriv Q x).toReal - 1)))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Exact density-ratio threshold equivalences for `mixMeasure lam P Q` `Q`-a.e. when
`0 < lam ≤ 1`. -/
theorem rnDeriv_mixMeasure_threshold_ae {Ω : Type*} [MeasurableSpace Ω] {lam m M ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂Q,
      ((((mixMeasure lam P Q).rnDeriv Q x).toReal - 1 > M * ε ↔
          (P.rnDeriv Q x).toReal > 1 + M * ε / lam) ∧
        (((mixMeasure lam P Q).rnDeriv Q x).toReal - 1 < -m * ε ↔
          (P.rnDeriv Q x).toReal < 1 - m * ε / lam)) := by
  filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam0.le hlam1] with x hx
  rw [hx, show 1 - lam + lam * (P.rnDeriv Q x).toReal - 1 = lam * ((P.rnDeriv Q x).toReal - 1) by
    ring]
  have hd1 : M * ε / lam < (P.rnDeriv Q x).toReal - 1 ↔
      M * ε < lam * ((P.rnDeriv Q x).toReal - 1) := by rw [div_lt_iff₀ hlam0, mul_comm _ lam]
  have hd2 : (P.rnDeriv Q x).toReal - 1 < -(m * ε / lam) ↔
      lam * ((P.rnDeriv Q x).toReal - 1) < -m * ε := by
    rw [show -(m * ε / lam) = (-m * ε) / lam by ring, lt_div_iff₀ hlam0, mul_comm _ lam]
  exact ⟨⟨fun h ↦ by linarith [hd1.mpr h], fun h ↦ hd1.mp (by linarith)⟩,
    ⟨fun h ↦ by linarith [hd2.mpr h], fun h ↦ hd2.mp (by linarith)⟩⟩

/-- Markov tail bound for the mixture exceedance set. -/
theorem measureReal_mixMeasure_tail_le {Ω : Type*} [MeasurableSpace Ω] {lam γ' ε : ℝ}
    (hlam : 0 < lam) (hγ' : 0 < γ') (hε : 0 < ε)
    {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) :
    Q.real {x : Ω | γ' * ε / lam < |(P.rnDeriv Q x).toReal - 1|} ≤
      lam ^ 2 * chiSqDivReal P Q / (γ' ^ 2 * ε ^ 2) := by
  obtain ⟨_, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi
  let c : ℝ := γ' * ε / lam
  have hc : 0 < c := by positivity
  have hsub : {x : Ω | c < |(P.rnDeriv Q x).toReal - 1|} ⊆
      {x : Ω | c ^ 2 ≤ ((P.rnDeriv Q x).toReal - 1) ^ 2} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs ((P.rnDeriv Q x).toReal - 1)]
    exact pow_le_pow_left₀ hc.le hx.le 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all Q fun _ ↦ sq_nonneg _) hint (c ^ 2)
  rw [← chiSqDivReal_eq_integral_of_ac hchi] at hmarkov
  refine ((measureReal_mono hsub (μ := Q)).trans
    ((le_div_iff₀' (sq_pos_of_pos hc)).mpr hmarkov)).trans_eq ?_
  dsimp only [c]; field_simp [hlam.ne', hγ'.ne', hε.ne']

/-- Generalized quasi-$\varepsilon_{(M,m)}$-neighborhood witness for mixtures `(1 - lam) Q + lam P`
against `Q` for any fixed `cTilde ∈ (0, 1)` and sufficiently small `lam > 0`. -/
theorem exists_isInGenQuasiEps_mixMeasure {Ω : Type*} [MeasurableSpace Ω] {ε m M cTilde : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hcT0 : 0 < cTilde) (hcT1 : cTilde < 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) (hchi_pos : 0 < chiSqDivReal P Q) :
    ∃ lam₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioo 0 lam₀,
      IsInGenQuasiEps ε m M cTilde (mixMeasure lam P Q) Q
        {x : Ω | -m * ε ≤ lam * ((P.rnDeriv Q x).toReal - 1) ∧
          lam * ((P.rnDeriv Q x).toReal - 1) ≤ M * ε} := by
  obtain ⟨hPQ, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi
  have hr : Measurable (fun x : Ω ↦ (P.rnDeriv Q x).toReal) :=
    (P.measurable_rnDeriv Q).ennreal_toReal
  let S : ℝ → Set Ω := fun lam ↦ {x : Ω | -m * ε ≤ lam * ((P.rnDeriv Q x).toReal - 1) ∧
    lam * ((P.rnDeriv Q x).toReal - 1) ≤ M * ε}
  have hS_meas (lam : ℝ) : MeasurableSet (S lam) :=
    (measurableSet_le measurable_const (measurable_const.mul (hr.sub measurable_const))).inter
      (measurableSet_le (measurable_const.mul (hr.sub measurable_const)) measurable_const)
  let tailInt : ℝ → ℝ := fun lam ↦ ∫ x in (S lam)ᶜ, ((P.rnDeriv Q x).toReal - 1) ^ 2 ∂Q
  have htend : Tendsto tailInt (𝓝[>] 0) (𝓝 0) := by
    let G : ℝ → Ω → ℝ := fun lam x ↦
      (S lam)ᶜ.indicator (fun x ↦ ((P.rnDeriv Q x).toReal - 1) ^ 2) x
    have hmeas : ∀ᶠ lam in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G lam) Q :=
      Filter.Eventually.of_forall fun lam ↦ (((hr.sub measurable_const).pow_const 2).indicator
        (hS_meas lam).compl).aestronglyMeasurable
    have hbd : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂Q, ‖G lam x‖ ≤ ((P.rnDeriv Q x).toReal - 1) ^ 2 :=
      Filter.Eventually.of_forall fun lam ↦ ae_of_all Q fun x ↦ by
        by_cases hx : x ∈ S lam
        · simp [G, hx, sq_nonneg]
        · simp [G, hx, Real.norm_of_nonneg (sq_nonneg _)]
    have hlim : ∀ᵐ x ∂Q, Tendsto (fun lam : ℝ ↦ G lam x) (𝓝[>] 0) (𝓝 0) := by
      refine ae_of_all Q fun x ↦ ?_
      set y : ℝ := (P.rnDeriv Q x).toReal - 1
      let thr : ℝ := min (m * ε) (M * ε) / (|y| + 1)
      have hthr : 0 < thr := div_pos (lt_min (mul_pos hm hε) (mul_pos hM hε)) (by positivity)
      have hev : (fun lam : ℝ ↦ G lam x) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hthr] with lam ⟨hlam0, hlam_lt⟩
        have h1 : lam * (|y| + 1) < min (m * ε) (M * ε) :=
          (lt_div_iff₀ (by positivity)).mp hlam_lt
        have habs : |lam * y| ≤ min (m * ε) (M * ε) := by
          rw [abs_mul, abs_of_pos hlam0]; nlinarith only [hlam0, h1]
        obtain ⟨hlo, hhi⟩ := abs_le.mp habs
        have hmem : x ∈ S lam := ⟨by linarith [min_le_left (m * ε) (M * ε)],
          by linarith [min_le_right (m * ε) (M * ε)]⟩
        simp [G, hmem]
      exact tendsto_const_nhds.congr' hev.symm
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ((P.rnDeriv Q x).toReal - 1) ^ 2) hmeas hbd hint hlim
    simp only [integral_zero] at hdct
    refine hdct.congr' (Filter.Eventually.of_forall fun lam ↦ ?_)
    dsimp only [G, tailInt]; rw [integral_indicator (hS_meas lam).compl]
  have hev_lt : ∀ᶠ lam in 𝓝[>] (0 : ℝ), tailInt lam < cTilde * chiSqDivReal P Q :=
    htend.eventually (gt_mem_nhds (mul_pos hcT0 hchi_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt
  obtain ⟨δ, hδ, hδ_prop⟩ := hev_lt
  refine ⟨min (1 / 2) δ, ⟨lt_min (by norm_num) hδ, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro lam ⟨hlam_pos, hlam_lt⟩
  have hlam1 : lam ≤ 1 := hlam_lt.le.trans ((min_le_left _ _).trans (by norm_num))
  have htail_val := hδ_prop (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact hlam_lt.trans_le (min_le_right _ _))
    hlam_pos
  let _ := isProbabilityMeasure_mixMeasure hlam_pos.le hlam1 (P := P) (Q := Q)
  have hae_bd : ∀ᵐ x ∂Q.restrict (S lam),
      -m ≤ relPerturb ε (mixMeasure lam P Q) Q x ∧ relPerturb ε (mixMeasure lam P Q) Q x ≤ M := by
    rw [ae_restrict_iff' (hS_meas lam)]
    filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam_pos.le hlam1]
      with x hx hmem
    rw [relPerturb_def, hx, show 1 - lam + lam * (P.rnDeriv Q x).toReal - 1 =
      lam * ((P.rnDeriv Q x).toReal - 1) by ring, ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hε).mpr (by linarith [hmem.1]),
      (div_le_iff₀ hε).mpr (by linarith [hmem.2])⟩
  have htail_compl :
      ∫ x in (S lam)ᶜ, (((mixMeasure lam P Q).rnDeriv Q x).toReal - 1) ^ 2 ∂Q <
        cTilde * chiSqDivReal (mixMeasure lam P Q) Q := by
    have hcongr :
        ∫ x in (S lam)ᶜ, (((mixMeasure lam P Q).rnDeriv Q x).toReal - 1) ^ 2 ∂Q =
          lam ^ 2 * tailInt lam := by
      dsimp only [tailInt]; rw [← integral_const_mul]
      refine setIntegral_congr_ae (hS_meas lam).compl ?_
      filter_upwards [toReal_rnDeriv_mixMeasure_ae (P := P) (Q := Q) hlam_pos.le hlam1]
        with x hx _; rw [hx]; ring
    rw [hcongr, chiSqDivReal_mixMeasure_eq hlam_pos.le hlam1 hchi,
      show cTilde * (lam ^ 2 * chiSqDivReal P Q) = lam ^ 2 * (cTilde * chiSqDivReal P Q) by ring]
    exact mul_lt_mul_of_pos_left htail_val (sq_pos_of_ne_zero hlam_pos.ne')
  exact ⟨hε, hm, hM, hcT1, mixMeasure_absolutelyContinuous lam hPQ,
    chiSqDiv_mixMeasure_ne_top hlam_pos.le hlam1 hchi, hS_meas lam, hae_bd, htail_compl⟩

/-- Reverse Pinsker upper bounds on `χ²` for `(mixMeasure lam P Q, Q)` over any generalized
quasi-$\varepsilon_{(M,m)}$-neighborhood, retaining `deltaCoeff` in the lower-bound denominator. -/
theorem mixMeasure_chiSq_le_reverse_pinsker {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde (mixMeasure lam P Q) Q S) :
    Real.sqrt (chiSqDivReal (mixMeasure lam P Q) Q / deltaCoeff ε (mixMeasure lam P Q) Q) ≤
        2 * max m M * ProbabilityTheory.probTvDist (mixMeasure lam P Q) Q /
          ((1 - cTilde) * deltaCoeff ε (mixMeasure lam P Q) Q) ∧
      Real.sqrt (chiSqDivReal (mixMeasure lam P Q) Q) ≤
        2 * max m M * ProbabilityTheory.probTvDist (mixMeasure lam P Q) Q /
          ((1 - cTilde) * Real.sqrt (deltaCoeff ε (mixMeasure lam P Q) Q)) := by
  let _ := isProbabilityMeasure_mixMeasure hlam0 hlam1 (P := P) (Q := Q)
  exact theorem_one_chiSq_of_isInGenQuasiEps hnb

end MixtureFamily

end Papers.arxiv_2406_00939

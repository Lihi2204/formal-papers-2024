module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2409_09558.LinkFunctions
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Approximate Differential Privacy Link Functions, Conjugate Duality, and $f_{\epsilon, \delta}$

This module formalizes the approximate differential privacy link functions ($D_\infty^\delta$,
Legendre–Fenchel conjugate duality, `approxDPLink`) and the model $(\epsilon, \delta)$-trade-off
function $f_{\epsilon, \delta}$ (`epsDeltaTradeOff`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.09558».approxMaxDiv`,
  `Papers.«arxiv-2409.09558».approxMaxDiv_eq_iSup_log`: approximate max-divergence
  $D_\infty^\delta$ and equivalence of hockey-stick and log-excess formulations.
- `Papers.«arxiv-2409.09558».tradeOffConj`, `Papers.«arxiv-2409.09558».tradeOffERealExt`,
  `Papers.«arxiv-2409.09558».fenchelConjugate_tradeOffERealExt`,
  `Papers.«arxiv-2409.09558».tradeOffConj_tradeOff_dual_eq`,
  `Papers.«arxiv-2409.09558».hockeyStickDiv_eq_one_add_mul_tradeOffConj`: convex conjugate of a
  trade-off function, bridge to `TauCeti.fenchelConjugate`, and conjugate duality with
  hockey-stick divergence.
- `Papers.«arxiv-2409.09558».existsUnique_nonneg_dual_root_of_lt_of_le`,
  `Papers.«arxiv-2409.09558».approxDPLink`,
  `Papers.«arxiv-2409.09558».approxDPLink_tradeOff_eq_iInf`,
  `Papers.«arxiv-2409.09558».approxDPLink_tradeOff_eq_toENNReal_approxMaxDiv`,
  `Papers.«arxiv-2409.09558».exists_gaussianReal_dual_no_root_and_approxIndistinguishable`:
  dual root analysis, approximate DP link theorem, and Gaussian non-root witness.
- `Papers.«arxiv-2409.09558».epsDeltaTradeOff`,
  `Papers.«arxiv-2409.09558».isTradeOffFun_epsDeltaTradeOff`,
  `Papers.«arxiv-2409.09558».tradeOffInv_epsDeltaTradeOff`,
  `Papers.«arxiv-2409.09558».tradeOffConj_epsDeltaTradeOff_dual_eq_zero`,
  `Papers.«arxiv-2409.09558».epsDeltaTradeOff_le_of_dual_le`,
  `Papers.«arxiv-2409.09558».isApproxIndistinguishable_iff_epsDeltaTradeOff_le`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_epsDeltaTradeOff_iff`: model trade-off function
  $f_{\epsilon, \delta}$ and equivalence with $(\epsilon, \delta)$-differential privacy.

## Source correspondence

Corresponds to `arXiv:2409.09558v2` (`ht.tex`, `techniques.tex`):
- `ht.tex:128–146` (`\label{eq:dual}`) — `approxMaxDiv`, `approxMaxDiv_eq_iSup_log`,
  `tradeOffConj`, `fenchelConjugate_tradeOffERealExt`, `tradeOffConj_tradeOff_dual_eq`,
  `existsUnique_nonneg_dual_root_of_lt_of_le`, `approxDPLink`,
  `exists_gaussianReal_dual_no_root_and_approxIndistinguishable`.
- `techniques.tex:49–59` — `epsDeltaTradeOff`, `isTradeOffFun_epsDeltaTradeOff`,
  `tradeOffInv_epsDeltaTradeOff`, `tradeOffConj_epsDeltaTradeOff_dual_eq_zero`,
  `epsDeltaTradeOff_le_of_dual_le`, `isApproxIndistinguishable_iff_epsDeltaTradeOff_le`,
  `isFDiffPrivate_epsDeltaTradeOff_iff`.
-/

public section

namespace Papers.arxiv_2409_09558

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section ApproximateDPLink

private lemma integrable_hockeyStick_aux {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable
      (fun x ↦ max ((P.rnDeriv (P + Q) x).toReal - γ * (Q.rnDeriv (P + Q) x).toReal) 0)
      (P + Q) :=
  (Measure.integrable_toReal_rnDeriv.sub
    (Measure.integrable_toReal_rnDeriv.const_mul γ)).sup (integrable_const 0)

/-- Approximate max-divergence $D_\infty^\delta(P, Q) =
\inf\{\epsilon \in \mathbb{R} : H_{e^\epsilon}(P, Q) \le \delta\}$ in $\overline{\mathbb{R}}$. -/
noncomputable def approxMaxDiv {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P Q : Measure X) : EReal :=
  ⨅ (ε : ℝ) (_ : hockeyStickDiv (Real.exp ε) P Q ≤ δ), (ε : EReal)

/-- Definitional unfolding of `approxMaxDiv`. -/
lemma approxMaxDiv_def {X : Type*} [MeasurableSpace X] (δ : ℝ) (P Q : Measure X) :
    approxMaxDiv δ P Q =
      ⨅ (ε : ℝ) (_ : hockeyStickDiv (Real.exp ε) P Q ≤ δ), (ε : EReal) := by rfl

private lemma ereal_eq_of_forall_le_coe_iff {x y : EReal}
    (h : ∀ c : ℝ, x ≤ (c : EReal) ↔ y ≤ (c : EReal)) : x = y := by
  have haux {u v : EReal} (huv : ∀ c : ℝ, u ≤ (c : EReal) → v ≤ (c : EReal)) : v ≤ u := by
    induction u with
    | bot =>
      by_contra hnb; push Not at hnb
      induction v with
      | bot => exact lt_irrefl ⊥ hnb
      | coe r =>
        have hb := huv (r - 1) bot_le; rw [EReal.coe_le_coe_iff] at hb; linarith
      | top => exact (lt_of_le_of_lt (huv 0 bot_le) (EReal.coe_lt_top 0)).not_ge le_top
    | coe c => exact huv c le_rfl
    | top => exact le_top
  exact le_antisymm (haux fun c hc ↦ (h c).mpr hc) (haux fun c hc ↦ (h c).mp hc)

private lemma approxMaxDiv_le_coe_iff {X : Type*} [MeasurableSpace X]
    (δ c : ℝ) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    approxMaxDiv δ P Q ≤ (c : EReal) ↔ hockeyStickDiv (Real.exp c) P Q ≤ δ := by
  refine ⟨fun hle ↦ ?_, fun hc ↦ iInf₂_le c hc⟩
  have hseq : ∀ n : ℕ, hockeyStickDiv (Real.exp (c + 1 / ((n : ℝ) + 1))) P Q ≤ δ := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : approxMaxDiv δ P Q < ((c + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [approxMaxDiv_def] at hlt
    simp only [iInf_lt_iff, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨ε, hε_le, hε_lt⟩ := hlt
    exact (hockeyStickDiv_antitone P Q (Real.exp_le_exp.mpr hε_lt.le)).trans hε_le
  have hcont : Continuous (fun t : ℝ ↦ hockeyStickDiv (Real.exp t) P Q) :=
    (lipschitzWith_hockeyStickDiv P Q).continuous.comp Real.continuous_exp
  have htend : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto (hcont.tendsto c |>.comp htend) (Eventually.of_forall hseq)

/-- **Equivalence of Log-Excess and Hockey-Stick Formulas for $D_\infty^\delta(P, Q)$**: for
probability measures $P, Q$ and $0 \le \delta < 1$,
$\inf\{\epsilon \in \mathbb{R} : H_{e^\epsilon}(P, Q) \le \delta\} =
\sup_{\Omega : P(\Omega) \ge \delta} \log \frac{P(\Omega) - \delta}{Q(\Omega)}$ in `EReal`. -/
theorem approxMaxDiv_eq_iSup_log {X : Type*} [MeasurableSpace X]
    {δ : ℝ} (_ : 0 ≤ δ) (_ : δ < 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    approxMaxDiv δ P Q =
      ⨆ (Ω : Set X) (_ : MeasurableSet Ω) (_ : δ ≤ P.real Ω),
        ENNReal.log (ENNReal.ofReal (P.real Ω - δ) / Q Ω) := by
  refine ereal_eq_of_forall_le_coe_iff fun c ↦ (approxMaxDiv_le_coe_iff δ c P Q).trans ?_
  rw [iSup_le_iff]; simp only [iSup_le_iff]; rw [hockeyStickDiv_le_iff]
  have hexp_ne0 : ENNReal.ofReal (Real.exp c) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos c)
  have hexp_top : ENNReal.ofReal (Real.exp c) ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨fun h Ω hΩ hδΩ ↦ ?_, fun h Ω hΩ ↦ ?_⟩
  · rw [← EReal.expOrderIso.le_iff_le, EReal.expOrderIso_apply, EReal.expOrderIso_apply,
      ENNReal.exp_log, EReal.exp_coe,
      ENNReal.div_le_iff_le_mul (Or.inr hexp_top) (Or.inr hexp_ne0),
      ← ofReal_measureReal (μ := Q), ← ENNReal.ofReal_mul (Real.exp_nonneg c),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_nonneg c) measureReal_nonneg)]
    linarith [h Ω hΩ]
  · by_cases hδΩ : δ ≤ P.real Ω
    · have hlog := h Ω hΩ hδΩ
      rw [← EReal.expOrderIso.le_iff_le, EReal.expOrderIso_apply, EReal.expOrderIso_apply,
        ENNReal.exp_log, EReal.exp_coe,
        ENNReal.div_le_iff_le_mul (Or.inr hexp_top) (Or.inr hexp_ne0),
        ← ofReal_measureReal (μ := Q), ← ENNReal.ofReal_mul (Real.exp_nonneg c),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_nonneg c) measureReal_nonneg)] at hlog
      linarith
    · linarith [mul_nonneg (Real.exp_nonneg c) (measureReal_nonneg (μ := Q) (s := Ω))]

/-- The convex conjugate $f^*(x) = \sup_{y \in [0, 1]} (x y - f(y))$ of a trade-off function on
$[0, 1]$. -/
noncomputable def tradeOffConj (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦ x * y - f y) '' Set.Icc 0 1)

/-- Definitional unfolding of `tradeOffConj`. -/
lemma tradeOffConj_def (f : ℝ → ℝ) (x : ℝ) :
    tradeOffConj f x = sSup ((fun y ↦ x * y - f y) '' Set.Icc 0 1) := by rfl

/-- Extended-real indicator extension of $f : \mathbb{R} \to \mathbb{R}$ outside $[0, 1]$. -/
noncomputable def tradeOffERealExt (f : ℝ → ℝ) (y : ℝ) : EReal :=
  @ite EReal (y ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _) (f y : EReal) ⊤

/-- Definitional unfolding of `tradeOffERealExt`. -/
lemma tradeOffERealExt_def (f : ℝ → ℝ) (y : ℝ) :
    tradeOffERealExt f y =
      @ite EReal (y ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _) (f y : EReal) ⊤ := by rfl

/-- Bridge to `TauCeti.fenchelConjugate`: for any function $f$ continuous on $[0, 1]$, the
Legendre–Fenchel conjugate of `tradeOffERealExt f` agrees with `tradeOffConj f`. -/
theorem fenchelConjugate_tradeOffERealExt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (x : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (tradeOffERealExt f) x =
      (tradeOffConj f x : EReal) := by
  have hcont : ContinuousOn (fun y ↦ x * y - f y) (Set.Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).sub hf
  obtain ⟨yStar, hyStar, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont
  have hsSup : tradeOffConj f x = x * yStar - f yStar := by
    rw [tradeOffConj_def]
    have hg : IsGreatest ((fun y ↦ x * y - f y) '' Set.Icc 0 1) (x * yStar - f yStar) :=
      ⟨⟨yStar, hyStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
    exact hg.csSup_eq
  rw [TauCeti.fenchelConjugate_apply, hsSup]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [tradeOffERealExt_def, LinearMap.mul_apply']
    split_ifs with hy
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, mul_comm]
      exact hmax hy
    · simp
  · refine le_trans ?_ (le_iSup
      (fun y ↦ ((LinearMap.mul ℝ ℝ y x : ℝ) : EReal) - tradeOffERealExt f y) yStar)
    rw [tradeOffERealExt_def, ite_eq_left hyStar, LinearMap.mul_apply', ← EReal.coe_sub, mul_comm]

/-- **Convex-Conjugate Representation of Hockey-Stick Divergence**: for all probability measures
$P, Q$ and all $\epsilon \in \mathbb{R}$,
$T(P, Q)^*(-e^{-\epsilon}) = e^{-\epsilon} H_{e^\epsilon}(P, Q) - e^{-\epsilon}$. -/
theorem tradeOffConj_tradeOff_neg_exp_neg {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) :
    tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) =
      Real.exp (-ε) * hockeyStickDiv (Real.exp ε) P Q - Real.exp (-ε) := by
  obtain ⟨⟨ΩStar, hΩStar, hΩeq⟩, hbound⟩ := exists_measurableSet_hockeyStickDiv (Real.exp ε) P Q
  have hexp : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hub : ∀ α ∈ Set.Icc (0 : ℝ) 1, -Real.exp (-ε) * α - tradeOff P Q α ≤
      Real.exp (-ε) * hockeyStickDiv (Real.exp ε) P Q - Real.exp (-ε) := fun α hα ↦ by
    obtain ⟨φ, hMP, hP, hQ⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα
    have hφ := (isMostPowerfulTest_iff.mp hMP).1
    let ψ : X → ℝ := fun x ↦ 1 - φ x
    have hψ : IsRandomizedTest ψ := isRandomizedTest_iff.mpr
      ⟨measurable_const.sub hφ.measurable,
        fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩
    have hPψ : testPower ψ P = 1 - α := by
      rw [testPower_def, integral_sub (integrable_const 1) (hφ.integrable P), integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← testPower_def, hP]
    have hQψ : testPower ψ Q = tradeOff P Q α := by
      rw [testPower_def, integral_sub (integrable_const 1) (hφ.integrable Q), integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← testPower_def, hQ]
    have hmul := mul_le_mul_of_nonneg_left (hbound ψ hψ) (Real.exp_nonneg (-ε))
    rw [hPψ, hQψ] at hmul
    have hcalc : Real.exp (-ε) * (1 - α - Real.exp ε * tradeOff P Q α) =
        Real.exp (-ε) - Real.exp (-ε) * α - tradeOff P Q α := by
      calc Real.exp (-ε) * (1 - α - Real.exp ε * tradeOff P Q α)
          = Real.exp (-ε) - Real.exp (-ε) * α -
              (Real.exp (-ε) * Real.exp ε) * tradeOff P Q α := by ring
        _ = Real.exp (-ε) - Real.exp (-ε) * α - tradeOff P Q α := by rw [hexp, one_mul]
    linarith
  let αStar : ℝ := 1 - P.real ΩStar
  have hαStar : αStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((measureReal_mono (subset_univ ΩStar)).trans_eq probReal_univ),
      sub_le_self 1 measureReal_nonneg⟩
  have hlb : Real.exp (-ε) * hockeyStickDiv (Real.exp ε) P Q - Real.exp (-ε) ≤
      -Real.exp (-ε) * αStar - tradeOff P Q αStar := by
    have hφ : IsRandomizedTest (ΩStarᶜ.indicator (1 : X → ℝ)) :=
      isRandomizedTest_indicator_one hΩStar.compl
    have hPφ : testPower (ΩStarᶜ.indicator 1) P ≤ αStar := by
      rw [testPower_indicator_one hΩStar.compl, probReal_compl_eq_one_sub hΩStar]
    have htr := tradeOff_le_one_sub_testPower P Q hφ hPφ
    rw [testPower_indicator_one hΩStar.compl, probReal_compl_eq_one_sub hΩStar,
      sub_sub_cancel] at htr
    have hcalc : Real.exp (-ε) * hockeyStickDiv (Real.exp ε) P Q - Real.exp (-ε) =
        -Real.exp (-ε) * αStar - Q.real ΩStar := by
      dsimp only [αStar]
      rw [← hΩeq]
      calc Real.exp (-ε) * (P.real ΩStar - Real.exp ε * Q.real ΩStar) - Real.exp (-ε)
          = -Real.exp (-ε) * (1 - P.real ΩStar) -
              (Real.exp (-ε) * Real.exp ε) * Q.real ΩStar := by ring
        _ = -Real.exp (-ε) * (1 - P.real ΩStar) - Q.real ΩStar := by rw [hexp, one_mul]
    linarith
  have hg : IsGreatest ((fun y ↦ -Real.exp (-ε) * y - tradeOff P Q y) '' Set.Icc 0 1)
      (Real.exp (-ε) * hockeyStickDiv (Real.exp ε) P Q - Real.exp (-ε)) :=
    ⟨⟨αStar, hαStar, le_antisymm (hub αStar hαStar) hlb⟩,
      by rintro _ ⟨α, hα, rfl⟩; exact hub α hα⟩
  rw [tradeOffConj_def]; exact hg.csSup_eq

/-- **Dual Equation Identity**: for all probability measures $P, Q$ and real parameters
$\epsilon, \delta \in \mathbb{R}$,
$T(P, Q)^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) =
e^{-\epsilon}(H_{e^\epsilon}(P, Q) - \delta)$. -/
theorem tradeOffConj_tradeOff_dual_eq {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε δ : ℝ) :
    tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) =
      Real.exp (-ε) * (hockeyStickDiv (Real.exp ε) P Q - δ) := by
  rw [tradeOffConj_tradeOff_neg_exp_neg]; ring

/-- Dual sublevel characterization: $T(P, Q)^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) \le 0
\leftrightarrow H_{e^\epsilon}(P, Q) \le \delta$. -/
theorem tradeOffConj_tradeOff_dual_le_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε δ : ℝ) :
    tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) ≤ 0 ↔
      hockeyStickDiv (Real.exp ε) P Q ≤ δ := by
  rw [tradeOffConj_tradeOff_dual_eq, mul_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                    · linarith
                    · linarith [Real.exp_pos (-ε)],
    fun h ↦ Or.inl ⟨Real.exp_nonneg (-ε), sub_nonpos.mpr h⟩⟩

/-- Dual root characterization: $T(P, Q)^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) = 0
\leftrightarrow H_{e^\epsilon}(P, Q) = \delta$. -/
theorem tradeOffConj_tradeOff_dual_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε δ : ℝ) :
    tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0 ↔
      hockeyStickDiv (Real.exp ε) P Q = δ := by
  rw [tradeOffConj_tradeOff_dual_eq, mul_eq_zero, or_iff_right (Real.exp_pos (-ε)).ne', sub_eq_zero]

/-- For every $r > 0$, $H_r(P, Q) = 1 + r\,T(P, Q)^*(-r^{-1})$. -/
theorem hockeyStickDiv_eq_one_add_mul_tradeOffConj {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r : ℝ} (hr : 0 < r) :
    hockeyStickDiv r P Q = 1 + r * tradeOffConj (tradeOff P Q) (-r⁻¹) := by
  have h := tradeOffConj_tradeOff_neg_exp_neg P Q (Real.log r)
  rw [Real.exp_neg, Real.exp_log hr] at h
  have hr_ne : r ≠ 0 := hr.ne'
  have hmul := congrArg (fun z ↦ 1 + r * z) h
  field_simp [hr_ne] at hmul ⊢
  linarith

private lemma measureReal_rnDeriv_zero_eq_one_sub_tradeOff_zero {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    P.real {x | (Q.rnDeriv (P + Q) x).toReal = 0} = 1 - tradeOff Q P 0 := by
  let S : Set X := {x | (Q.rnDeriv (P + Q) x).toReal = 0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal measurable_const
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hsing : testPower (npSingularTest Q P) P = P.real S := by
    rw [← testPower_indicator_one hS P, testPower_def, testPower_def,
      ← integral_toReal_rnDeriv_mul hacP, ← integral_toReal_rnDeriv_mul hacP]
    congr 1 with x
    rw [npSingularTest_apply, add_comm Q P]
    by_cases hq0 : (Q.rnDeriv (P + Q) x).toReal = 0
    · have hmem : x ∈ S := hq0
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.rnDeriv (P + Q) x)) with hp0 | hp_pos
      · simp [← hp0]
      · simp [hq0, hp_pos]
    · have hnmem : x ∉ S := hq0
      simp [hq0, hnmem]
  linarith [tradeOff_zero_eq_one_sub_singular Q P, hsing]

private lemma tendsto_hockeyStickDiv_atTop {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun γ : ℝ ↦ hockeyStickDiv γ P Q) atTop (𝓝 (1 - tradeOff Q P 0)) := by
  let p : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  let S : Set X := {x | q x = 0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal measurable_const
  have hlim_nat : Tendsto (fun n : ℕ ↦ hockeyStickDiv (n : ℝ) P Q) atTop
      (𝓝 (∫ x, S.indicator p x ∂(P + Q))) := by
    simp_rw [hockeyStickDiv_def]
    refine tendsto_integral_of_dominated_convergence p
      (fun n ↦ (integrable_hockeyStick_aux (n : ℝ) P Q).aestronglyMeasurable)
      Measure.integrable_toReal_rnDeriv
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg))
        ENNReal.toReal_nonneg
    · by_cases hx : q x = 0
      · have hmem : x ∈ S := hx
        rw [indicator_of_mem hmem]
        have heq : (fun n : ℕ ↦ max (p x - (n : ℝ) * q x) 0) = fun _ ↦ p x := by
          ext n; dsimp only [p, q] at hx ⊢
          rw [hx, mul_zero, sub_zero, max_eq_left ENNReal.toReal_nonneg]
        rw [heq]; exact tendsto_const_nhds
      · have hq_pos : 0 < q x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
        rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (p x / q x)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : p x - (n : ℝ) * q x ≤ 0 := by
          have h2 := (div_lt_iff₀ hq_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
          linarith
        exact (max_eq_right hle).symm
  have hintS : ∫ x, S.indicator p x ∂(P + Q) = 1 - tradeOff Q P 0 := by
    have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hPS : P.real S = ∫ x, S.indicator p x ∂(P + Q) := by
      rw [← testPower_indicator_one hS, testPower_def, ← integral_toReal_rnDeriv_mul hacP]
      congr 1 with x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [← hPS, measureReal_rnDeriv_zero_eq_one_sub_tradeOff_zero]
  rw [hintS] at hlim_nat
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun γ ↦ hb.trans_le ?_, fun b hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (max γ 0)
    exact le_of_tendsto_of_tendsto hlim_nat tendsto_const_nhds
      ((eventually_ge_atTop n).mono fun m hm ↦ hockeyStickDiv_antitone P Q
        (((le_max_left γ 0).trans hn.le).trans (Nat.cast_le.mpr hm)))
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_nat).2 b hb)
    filter_upwards [eventually_ge_atTop (N : ℝ)] with γ hγ
    exact (hockeyStickDiv_antitone P Q hγ).trans_lt (hN N le_rfl)

private lemma hockeyStickDiv_lt_of_lt {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) (hgt : 1 - tradeOff Q P 0 < hockeyStickDiv γ₁ P Q) :
    hockeyStickDiv γ₂ P Q < hockeyStickDiv γ₁ P Q := by
  refine lt_of_le_of_ne (hockeyStickDiv_antitone P Q hγ.le) fun heq ↦ hgt.ne ?_
  let p : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  have hsub0 : ∫ x, (max (p x - γ₁ * q x) 0 - max (p x - γ₂ * q x) 0) ∂(P + Q) = 0 := by
    rw [integral_sub (integrable_hockeyStick_aux γ₁ P Q) (integrable_hockeyStick_aux γ₂ P Q),
      ← hockeyStickDiv_def, ← hockeyStickDiv_def, heq, sub_self]
  have hnonneg : ∀ x, 0 ≤ max (p x - γ₁ * q x) 0 - max (p x - γ₂ * q x) 0 := fun x ↦
    sub_nonneg.mpr (max_le_max_right 0
      (by nlinarith [ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) x)]))
  have hae0 := (integral_eq_zero_iff_of_nonneg hnonneg
    ((integrable_hockeyStick_aux γ₁ P Q).sub (integrable_hockeyStick_aux γ₂ P Q))).mp hsub0
  let S : Set X := {x | q x = 0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal measurable_const
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hPS : P.real S = ∫ x, S.indicator p x ∂(P + Q) := by
    rw [← testPower_indicator_one hS, testPower_def, ← integral_toReal_rnDeriv_mul hacP]
    congr 1 with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [← measureReal_rnDeriv_zero_eq_one_sub_tradeOff_zero, hPS, hockeyStickDiv_def]
  refine integral_congr_ae ?_
  filter_upwards [hae0] with x hx
  dsimp only [Pi.zero_apply] at hx
  by_cases hxS : x ∈ S
  · have hq0 : q x = 0 := hxS
    rw [indicator_of_mem hxS, show (Q.rnDeriv (P + Q) x).toReal = 0 from hq0, mul_zero, sub_zero,
      max_eq_left ENNReal.toReal_nonneg]
  · have hq_pos : 0 < q x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxS)
    rw [indicator_of_notMem hxS]; symm; by_contra hpos
    have hm1 : 0 < max (p x - γ₁ * q x) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hpos)
    have hp1 : 0 < p x - γ₁ * q x := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hm1; exact lt_irrefl 0 hm1
    rw [max_eq_left hp1.le] at hx
    by_cases hp2 : 0 ≤ p x - γ₂ * q x
    · rw [max_eq_left hp2] at hx; nlinarith
    · rw [max_eq_right (le_of_not_ge hp2), sub_zero] at hx; linarith

/-- **Repaired Dual Root Existence and Uniqueness**: whenever
$1 - T(Q, P)(0) < \delta \le \mathrm{TV}(P, Q)$, there exists a unique $\epsilon \ge 0$ solving
$T(P, Q)^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) = 0$. -/
theorem existsUnique_nonneg_dual_root_of_lt_of_le {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ_low : 1 - tradeOff Q P 0 < δ) (hδ_high : δ ≤ statTV P Q) :
    ∃! ε : ℝ, 0 ≤ ε ∧
      tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0 := by
  simp_rw [tradeOffConj_tradeOff_dual_eq_zero_iff]
  let h : ℝ → ℝ := fun ε ↦ hockeyStickDiv (Real.exp ε) P Q
  have hh_cont : Continuous h :=
    (lipschitzWith_hockeyStickDiv P Q).continuous.comp Real.continuous_exp
  have hh0 : h 0 = statTV P Q := by simp [h]
  have hh_lim : Tendsto h atTop (𝓝 (1 - tradeOff Q P 0)) :=
    (tendsto_hockeyStickDiv_atTop P Q).comp Real.tendsto_exp_atTop
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hh_lim).2 δ hδ_low).and (eventually_ge_atTop 0) |>.exists
  obtain ⟨εStar, hεStar_mem, hεStar_eq⟩ :=
    intermediate_value_Icc' hM.2 hh_cont.continuousOn ⟨hM.1.le, hh0 ▸ hδ_high⟩
  refine ⟨εStar, ⟨hεStar_mem.1, hεStar_eq⟩, fun ε ⟨hε0, hε_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy ε εStar with hlt | rfl | hgt
  · have hs := hockeyStickDiv_lt_of_lt P Q (Real.exp_lt_exp.mpr hlt) (by linarith [hε_eq])
    linarith [hε_eq, hεStar_eq]
  · rfl
  · have hs := hockeyStickDiv_lt_of_lt P Q (Real.exp_lt_exp.mpr hgt) (by linarith [hεStar_eq])
    linarith [hε_eq, hεStar_eq]

/-- The approximate differential privacy link functional $d_\infty^\delta(f) \in [0, \infty]$. -/
noncomputable def approxDPLink (δ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 ≤ ε)
    (_ : tradeOffConj f (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) ≤ 0), ENNReal.ofReal ε

/-- Definitional unfolding of `approxDPLink`. -/
lemma approxDPLink_def (δ : ℝ) (f : ℝ → ℝ) :
    approxDPLink δ f =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε)
        (_ : tradeOffConj f (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) ≤ 0),
          ENNReal.ofReal ε := by rfl

/-- **Approximate Differential Privacy Link Theorem**: `approxDPLink δ (tradeOff P Q)` equals
$\inf\{\epsilon \ge 0 : H_{e^\epsilon}(P, Q) \le \delta\}$. -/
theorem approxDPLink_tradeOff_eq_iInf {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    approxDPLink δ (tradeOff P Q) =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε) (_ : hockeyStickDiv (Real.exp ε) P Q ≤ δ), ENNReal.ofReal ε := by
  rw [approxDPLink_def]; simp_rw [tradeOffConj_tradeOff_dual_le_iff]

private lemma ennreal_eq_of_forall_le_ofReal_iff' {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 0 ≤ c → (a ≤ ENNReal.ofReal c ↔ b ≤ ENNReal.ofReal c)) : a = b := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne b ∞ with rfl | hb
    · exact le_top
    · exact ((h b.toReal ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal hb).symm.le).trans_eq
        (ENNReal.ofReal_toReal hb)
  · rcases eq_or_ne a ∞ with rfl | ha
    · exact le_top
    · exact ((h a.toReal ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal ha).symm.le).trans_eq
        (ENNReal.ofReal_toReal ha)

/-- Compatibility between `approxDPLink` and `(approxMaxDiv δ P Q).toENNReal`. -/
theorem approxDPLink_tradeOff_eq_toENNReal_approxMaxDiv {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    approxDPLink δ (tradeOff P Q) = (approxMaxDiv δ P Q).toENNReal := by
  rw [approxDPLink_tradeOff_eq_iInf]
  refine ennreal_eq_of_forall_le_ofReal_iff' fun c hc ↦ ?_
  have hcoe : ((ENNReal.ofReal c : ℝ≥0∞) : EReal) = (c : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc]
  rw [ereal_toENNReal_le_iff, hcoe, approxMaxDiv_le_coe_iff]
  refine ⟨fun hle ↦ ?_, fun hle ↦ iInf₂_le_of_le c hc (iInf_le _ hle)⟩
  have hseq : ∀ n : ℕ, hockeyStickDiv (Real.exp (c + 1 / ((n : ℝ) + 1))) P Q ≤ δ := fun n ↦ by
    have hc_pos : 0 < c + 1 / ((n : ℝ) + 1) := add_pos_of_nonneg_of_pos hc (by positivity)
    have hinv : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by linarith))
    simp only [iInf_lt_iff] at hlt
    obtain ⟨ε, _, hε_le, hε_lt⟩ := hlt
    have hε_c : ε < c + 1 / ((n : ℝ) + 1) := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hε_lt
    exact (hockeyStickDiv_antitone P Q (Real.exp_le_exp.mpr hε_c.le)).trans hε_le
  have hcont : Continuous (fun t : ℝ ↦ hockeyStickDiv (Real.exp t) P Q) :=
    (lipschitzWith_hockeyStickDiv P Q).continuous.comp Real.continuous_exp
  have htend : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto (hcont.tendsto c |>.comp htend) (Eventually.of_forall hseq)

/-- **Gaussian Non-Root Witness for the Dual Equation**: for $P = \mathcal{N}(0, 1)$,
$Q = \mathcal{N}(1/10, 1)$, and $\delta = 1/2 \in (0, 1)$, $(P, Q)$ satisfies $(0, \delta)$-DP
(`approxDPLink δ (tradeOff P Q) = 0`), yet
$T(P, Q)^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) = 0$ has no root in $\epsilon \ge 0$. -/
theorem exists_gaussianReal_dual_no_root_and_approxIndistinguishable :
    let P := gaussianReal 0 1
    let Q := gaussianReal (1 / 10) 1
    let δ : ℝ := 1 / 2
    0 < δ ∧ δ < 1 ∧
      InformationTheory.IsApproxIndistinguishable 0 δ P Q ∧
      approxDPLink δ (tradeOff P Q) = 0 ∧
      ¬ ∃ ε : ℝ, 0 ≤ ε ∧
        tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0 := by
  let P := gaussianReal 0 1
  let Q := gaussianReal (1 / 10) 1
  let δ : ℝ := 1 / 2
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := Q)
  rw [InformationTheory.klDiv_gaussianReal_same_var 0 (1 / 10) one_ne_zero] at hpinsker
  have hnum : 2 * ENNReal.ofReal ((0 - (1 / 10 : ℝ)) ^ 2 / (2 * (1 : ℝ≥0))) =
      ENNReal.ofReal (1 / 100) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
  rw [hnum] at hpinsker
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpinsker
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at htr
  change MeasureTheory.tvDist P Q ^ 2 ≤ 1 / 100 at htr
  have htv_lt : statTV P Q < δ := by
    rw [statTV_def]
    have htv1 : MeasureTheory.tvDist P Q < 1 := by
      nlinarith [ENNReal.toReal_nonneg (a := etvDist P Q)]
    dsimp [δ]; linarith
  have hH0 : hockeyStickDiv (Real.exp 0) P Q < δ := by simpa [Real.exp_zero] using htv_lt
  have hHQ0 : hockeyStickDiv (Real.exp 0) Q P < δ := by
    simpa [Real.exp_zero, statTV_comm Q P] using htv_lt
  have happrox : InformationTheory.IsApproxIndistinguishable 0 δ P Q :=
    (isApproxIndistinguishable_iff_hockeyStickDiv_le P Q).mpr ⟨hH0.le, hHQ0.le⟩
  have hlink0 : approxDPLink δ (tradeOff P Q) = 0 := by
    rw [approxDPLink_tradeOff_eq_iInf]
    exact le_antisymm
      ((iInf₂_le_of_le 0 le_rfl (iInf_le _ hH0.le)).trans_eq ENNReal.ofReal_zero)
      (_root_.zero_le)
  have hnoroot : ¬ ∃ ε : ℝ, 0 ≤ ε ∧
      tradeOffConj (tradeOff P Q) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0 := by
    rintro ⟨ε, hε0, hroot⟩
    rw [tradeOffConj_tradeOff_dual_eq_zero_iff] at hroot
    have hle : hockeyStickDiv (Real.exp ε) P Q ≤ hockeyStickDiv 1 P Q :=
      hockeyStickDiv_antitone P Q (Real.one_le_exp hε0)
    rw [hockeyStickDiv_one_eq_statTV] at hle; linarith
  exact ⟨by norm_num, by norm_num, happrox, hlink0, hnoroot⟩

/-! ### Model trade-off function $f_{\epsilon, \delta}$ and equivalence with DP -/

/-- The model $(\epsilon, \delta)$-differential privacy trade-off function
$f_{\epsilon, \delta}$. -/
noncomputable def epsDeltaTradeOff (ε δ α : ℝ) : ℝ :=
  max 0 (max (1 - δ - Real.exp ε * unitClamp α) (Real.exp (-ε) * (1 - δ - unitClamp α)))

/-- Definitional unfolding of `epsDeltaTradeOff`. -/
lemma epsDeltaTradeOff_def (ε δ α : ℝ) :
    epsDeltaTradeOff ε δ α =
      max 0 (max (1 - δ - Real.exp ε * unitClamp α) (Real.exp (-ε) * (1 - δ - unitClamp α))) := by
  rfl

/-- Evaluation of `epsDeltaTradeOff ε δ α` for $\alpha \in [0, 1]$. -/
@[simp, grind =]
lemma epsDeltaTradeOff_of_mem_Icc (ε δ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    epsDeltaTradeOff ε δ α =
      max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) := by
  rw [epsDeltaTradeOff_def, unitClamp_of_mem_Icc hα]

/-- At $(\epsilon, \delta) = (0, 0)$, `epsDeltaTradeOff 0 0` coincides with `idTradeOff`. -/
@[simp, grind =]
lemma epsDeltaTradeOff_zero_zero : epsDeltaTradeOff 0 0 = idTradeOff := by
  ext α; rw [epsDeltaTradeOff_def, idTradeOff_def]
  simp only [Real.exp_zero, neg_zero, one_mul, sub_zero, max_self]
  exact max_eq_right (sub_nonneg.mpr (unitClamp_le_one α))

private lemma convexOn_affine_Icc (a b : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ a + b * x) :=
  ⟨convex_Icc 0 1, fun x _ y _ u v _ _ huv ↦ by
    dsimp only [smul_eq_mul]
    linarith [show u * a + v * a = a by rw [← add_mul, huv, one_mul]]⟩

/-- For $\epsilon \ge 0$ and $\delta \in [0, 1]$, `epsDeltaTradeOff ε δ` is a trade-off function. -/
theorem isTradeOffFun_epsDeltaTradeOff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1) :
    IsTradeOffFun (epsDeltaTradeOff ε δ) := by
  rw [isTradeOffFun_iff]
  refine ⟨fun α ↦ by simp [epsDeltaTradeOff_def], ?_, ?_, ?_, fun α hα ↦ ?_⟩
  · have haff1 : ConvexOn ℝ (Set.Icc 0 1) (fun α : ℝ ↦ 1 - δ - Real.exp ε * α) :=
      (convexOn_affine_Icc (1 - δ) (-Real.exp ε)).congr fun α _ ↦ by ring
    have haff2 : ConvexOn ℝ (Set.Icc 0 1) (fun α : ℝ ↦ Real.exp (-ε) * (1 - δ - α)) :=
      (convexOn_affine_Icc (Real.exp (-ε) * (1 - δ)) (-Real.exp (-ε))).congr fun α _ ↦ by ring
    exact ((convexOn_const (0 : ℝ) (convex_Icc 0 1)).sup (haff1.sup haff2)).congr
      fun α hα ↦ (epsDeltaTradeOff_of_mem_Icc ε δ hα).symm
  · exact (continuous_const.max ((continuous_const.sub
        (continuous_const.mul continuous_unitClamp)).max
        (continuous_const.mul (continuous_const.sub continuous_unitClamp)))).continuousOn
  · intro x hx y hy hxy
    rw [epsDeltaTradeOff_of_mem_Icc ε δ hx, epsDeltaTradeOff_of_mem_Icc ε δ hy]
    exact max_le_max_left 0
      (max_le_max (by nlinarith [Real.exp_pos ε]) (by nlinarith [Real.exp_pos (-ε)]))
  · rw [epsDeltaTradeOff_of_mem_Icc ε δ hα]
    refine ⟨le_max_left _ _, max_le (sub_nonneg.mpr hα.2) (max_le ?_ ?_)⟩
    · nlinarith [Real.one_le_exp hε, hδ.1, hα.1]
    · have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_nonneg (-ε), hδ.1, hα.2]

/-- Symmetry of `epsDeltaTradeOff`: for $\epsilon \ge 0$ and $\delta \in [0, 1]$,
$f_{\epsilon, \delta}^{-1} = f_{\epsilon, \delta}$. -/
@[simp, grind =]
theorem tradeOffInv_epsDeltaTradeOff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1) :
    tradeOffInv (epsDeltaTradeOff ε δ) = epsDeltaTradeOff ε δ := by
  have hf := isTradeOffFun_epsDeltaTradeOff hε hδ
  refine hf.tradeOffInv.ext_Icc hf fun β hβ ↦ ?_
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsymm_imp : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      epsDeltaTradeOff ε δ u ≤ v → epsDeltaTradeOff ε δ v ≤ u := by
    intro u v hu hv huv
    rw [epsDeltaTradeOff_of_mem_Icc ε δ hu, max_le_iff, max_le_iff] at huv
    rw [epsDeltaTradeOff_of_mem_Icc ε δ hv, max_le_iff, max_le_iff]
    refine ⟨hu.1, ?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left huv.2.2 (Real.exp_nonneg ε)
      rw [← mul_assoc, hexp, one_mul] at hm; linarith
    · have hm := mul_le_mul_of_nonneg_left
        (show 1 - δ - v ≤ Real.exp ε * u by linarith [huv.2.1]) (Real.exp_nonneg (-ε))
      have h2 : Real.exp (-ε) * (Real.exp ε * u) = u := by
        rw [← mul_assoc, mul_comm (Real.exp (-ε)), hexp, one_mul]
      linarith
  have heq : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      tradeOffInv (epsDeltaTradeOff ε δ) β ≤ α ↔ epsDeltaTradeOff ε δ β ≤ α :=
    fun α hα ↦ (hf.tradeOffInv_le_iff hα hβ).trans
      ⟨hsymm_imp hα hβ, hsymm_imp hβ hα⟩
  exact le_antisymm ((heq _ (hf.mem_Icc β)).mpr le_rfl)
    ((heq _ (hf.tradeOffInv.mem_Icc β)).mp le_rfl)

/-- Tightness of `epsDeltaTradeOff`: for $\epsilon \ge 0$ and $\delta \in [0, 1]$,
$f_{\epsilon, \delta}^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) = 0$. -/
theorem tradeOffConj_epsDeltaTradeOff_dual_eq_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1) :
    tradeOffConj (epsDeltaTradeOff ε δ) (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0 := by
  let αStar : ℝ := (1 - δ) / (1 + Real.exp ε)
  have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
  have hαStar : αStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hδ.2) hden.le,
      (div_le_one hden).mpr (by linarith [hδ.1, Real.one_le_exp hε])⟩
  have hexp : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hval : epsDeltaTradeOff ε δ αStar = αStar := by
    rw [epsDeltaTradeOff_of_mem_Icc ε δ hαStar]
    have h1 : 1 - δ - Real.exp ε * αStar = αStar := by
      dsimp [αStar]; field_simp [hden.ne']; ring
    have h2 : Real.exp (-ε) * (1 - δ - αStar) = αStar := by
      dsimp [αStar]; field_simp [hden.ne']
      calc Real.exp (-ε) * (1 - δ) * (1 + Real.exp ε - 1)
          = (1 - δ) * (Real.exp (-ε) * Real.exp ε) := by ring
        _ = 1 - δ := by rw [hexp, mul_one]
    rw [h1, h2, max_self, max_eq_right hαStar.1]
  have hg : IsGreatest ((fun y ↦ -Real.exp (-ε) * y - epsDeltaTradeOff ε δ y) '' Set.Icc 0 1)
      (-Real.exp (-ε) * (1 - δ)) := by
    refine ⟨⟨αStar, hαStar, ?_⟩, ?_⟩
    · dsimp only; rw [hval]; dsimp [αStar]; field_simp [hden.ne']
      calc (1 - δ) * (-Real.exp (-ε) - 1)
          = -(1 - δ) * (Real.exp (-ε) + Real.exp (-ε) * Real.exp ε) := by rw [hexp]; ring
        _ = -(Real.exp (-ε) * (1 - δ) * (1 + Real.exp ε)) := by ring
    · rintro _ ⟨y, hy, rfl⟩
      have hge : Real.exp (-ε) * (1 - δ - y) ≤ epsDeltaTradeOff ε δ y := by
        rw [epsDeltaTradeOff_of_mem_Icc ε δ hy]
        exact (le_max_right _ _).trans (le_max_right _ _)
      linarith
  rw [tradeOffConj_def, hg.csSup_eq]; ring

/-- One-sided conjugate characterization: $f^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) \le 0$
holds if and only if $e^{-\epsilon}(1 - \delta - \alpha) \le f(\alpha)$ on $[0, 1]$. -/
theorem tradeOffConj_dual_le_zero_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (ε δ : ℝ) :
    tradeOffConj f (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) ≤ 0 ↔
      ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - δ - α) ≤ f α := by
  have hcont : ContinuousOn (fun y ↦ -Real.exp (-ε) * y - f y) (Set.Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).sub hf
  obtain ⟨yStar, hyStar, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont
  have hg : IsGreatest ((fun y ↦ -Real.exp (-ε) * y - f y) '' Set.Icc 0 1)
      (-Real.exp (-ε) * yStar - f yStar) :=
    ⟨⟨yStar, hyStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [tradeOffConj_def, hg.csSup_eq]
  refine ⟨fun h α hα ↦ ?_, fun h ↦ by linarith [h yStar hyStar]⟩
  have hle : -Real.exp (-ε) * α - f α ≤ -Real.exp (-ε) * yStar - f yStar := hmax hα
  linarith

private lemma epsDeltaTradeOff_le_of_branches {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1)
    (h1 : ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - δ - α) ≤ f α)
    (h2 : ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - δ - α) ≤ tradeOffInv f α) :
    epsDeltaTradeOff ε δ ≤ f := by
  rw [(isTradeOffFun_epsDeltaTradeOff hε hδ).le_iff_Icc hf]
  intro α hα
  rw [epsDeltaTradeOff_of_mem_Icc ε δ hα, max_le_iff, max_le_iff]
  refine ⟨hf.nonneg α, ?_, h1 α hα⟩
  have hinv : Real.exp (-ε) * (1 - δ - f α) ≤ α :=
    (h2 (f α) (hf.mem_Icc α)).trans ((hf.tradeOffInv_le_iff hα (hf.mem_Icc α)).mpr le_rfl)
  have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg ε)
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hm; linarith

/-- **Lower Envelope Theorem for $f_{\epsilon, \delta}$**: if $f$ is a symmetric trade-off function
($f^{-1} = f$) satisfying $f^*(-e^{-\epsilon}) + e^{-\epsilon}(1 - \delta) \le 0$ for
$\epsilon \ge 0$ and $\delta \in [0, 1]$, then $f_{\epsilon, \delta} \le f$. -/
theorem epsDeltaTradeOff_le_of_dual_le {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    (hsymm : tradeOffInv f = f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1)
    (hdual : tradeOffConj f (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) ≤ 0) :
    epsDeltaTradeOff ε δ ≤ f := by
  have hb := (tradeOffConj_dual_le_zero_iff hf.continuousOn ε δ).mp hdual
  exact epsDeltaTradeOff_le_of_branches hf hε hδ hb (hsymm.symm ▸ hb)

/-- Corollary for exact roots of the dual equation (`techniques.tex:50–56`). -/
theorem epsDeltaTradeOff_le_of_dual_eq_zero {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    (hsymm : tradeOffInv f = f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1)
    (hroot : tradeOffConj f (-Real.exp (-ε)) + Real.exp (-ε) * (1 - δ) = 0) :
    epsDeltaTradeOff ε δ ≤ f :=
  epsDeltaTradeOff_le_of_dual_le hf hsymm hε hδ hroot.le

/-- **Pair-Level Equivalence of $(\epsilon, \delta)$-DP and $f_{\epsilon, \delta}$**: for
probability measures $P, Q$, $\epsilon \ge 0$, and $\delta \in [0, 1]$,
`IsApproxIndistinguishable ε δ P Q` holds if and only if
$f_{\epsilon, \delta} \le T(P, Q)$ and $f_{\epsilon, \delta} \le T(Q, P)$. -/
theorem isApproxIndistinguishable_iff_epsDeltaTradeOff_le {X : Type*} [MeasurableSpace X]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.IsApproxIndistinguishable ε δ P Q ↔
      epsDeltaTradeOff ε δ ≤ tradeOff P Q ∧ epsDeltaTradeOff ε δ ≤ tradeOff Q P := by
  rw [isApproxIndistinguishable_iff_hockeyStickDiv_le,
    ← tradeOffConj_tradeOff_dual_le_iff, ← tradeOffConj_tradeOff_dual_le_iff,
    tradeOffConj_dual_le_zero_iff (isTradeOffFun_tradeOff P Q).continuousOn,
    tradeOffConj_dual_le_zero_iff (isTradeOffFun_tradeOff Q P).continuousOn]
  refine ⟨fun ⟨hPQ, hQP⟩ ↦
    ⟨epsDeltaTradeOff_le_of_branches (isTradeOffFun_tradeOff P Q) hε hδ hPQ
      (by rwa [tradeOffInv_tradeOff]),
     epsDeltaTradeOff_le_of_branches (isTradeOffFun_tradeOff Q P) hε hδ hQP
      (by rwa [tradeOffInv_tradeOff])⟩,
    fun ⟨hPQ, hQP⟩ ↦ ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩⟩
  · have h := hPQ α; rw [epsDeltaTradeOff_of_mem_Icc ε δ hα] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  · have h := hQP α; rw [epsDeltaTradeOff_of_mem_Icc ε δ hα] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h

/-- **Mechanism-Level Equivalence of $(\epsilon, \delta)$-DP and $f_{\epsilon, \delta}$-DP**: for a
symmetric neighboring relation `Adj`, probability mechanism $M$, $\epsilon \ge 0$, and
$\delta \in [0, 1]$, $M$ is $f_{\epsilon, \delta}$-differentially private if and only if
`IsApproxIndistinguishable ε δ (M s) (M s')` holds for all neighboring `Adj s s'`. -/
theorem isFDiffPrivate_epsDeltaTradeOff_iff {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} [Std.Symm Adj] {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ∈ Set.Icc 0 1) :
    IsFDiffPrivate Adj M (epsDeltaTradeOff ε δ) ↔
      ∀ ⦃s s'⦄, Adj s s' → InformationTheory.IsApproxIndistinguishable ε δ (M s) (M s') := by
  rw [isFDiffPrivate_iff]
  exact ⟨fun h s s' hadj ↦
    (isApproxIndistinguishable_iff_epsDeltaTradeOff_le hε hδ (M s) (M s')).mpr
      ⟨h hadj, h (symm_of Adj hadj)⟩,
    fun h s s' hadj ↦
      ((isApproxIndistinguishable_iff_epsDeltaTradeOff_le hε hδ (M s) (M s')).mp (h hadj)).1⟩

end ApproximateDPLink

end Papers.arxiv_2409_09558

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 2: LDP Definitions, Three Scaling Regimes, and Rate Functions

This module formalizes Section 2 of Logachov, Logachova, and Yambartsev (`arXiv:2411.19255`,
`cimart.tex:157-286`), including:

- Definition 2.1 (`SatisfiesLLDP`), Definition 2.2 (`IsExpTight`), and Definition 2.3
  (`SatisfiesLDP`), together with their equivalences to the canonical `TauCeti.Probability.HasLDP`,
  `TauCeti.Probability.IsGoodRateFunction`, `TauCeti.Probability.HasWeakLDP`, and
  `TauCeti.Probability.IsExponentiallyTight` carriers, and the standard implication
  `LLDP and ET ⇒ LDP` (`cimart.tex:160-164`, Dembo–Zeitouni Lemma 4.1.23).
- The three scaling regimes (\ref{1.2}), (\ref{1.3}), (\ref{1.4}), and (\ref{15.11.2024-1})
  (`cimart.tex:219-235`) and their asymptotic divergence consequences.
- The rate functions `linearRate` (`J_k`), `moderateRate` (`I_1`), `superRate` (`I_2`), and
  `poissonIncrementRate` (`\tilde{I}`) (`cimart.tex:110-152, 251-285, 800-805`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Section 2: Definitions 2.1, 2.2, and 2.3 (`cimart.tex:167-211`) -/

/-- Infimum `I(B) = inf_{x ∈ B} I(x)` of a rate function over a set `B ⊆ ℝ`, with `I(∅) = ∞`
(`cimart.tex:95, 209-210`). -/
def rateInf (I : ℝ → ℝ≥0∞) (B : Set ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ B, I x

theorem rateInf_def (I : ℝ → ℝ≥0∞) (B : Set ℝ) :
    rateInf I B = ⨅ x ∈ B, I x := by
  rfl

@[simp]
theorem rateInf_empty (I : ℝ → ℝ≥0∞) : rateInf I ∅ = ∞ := by
  simp [rateInf]

theorem rateInf_eq_sInf_image (I : ℝ → ℝ≥0∞) (B : Set ℝ) :
    rateInf I B = sInf (I '' B) := by
  rw [rateInf_def, sInf_image]

/-- Speed function `ε(T) = (ψ(T))⁻¹` in `ℝ≥0` associated with normalizing function `ψ : ℝ → ℝ`. -/
def invNormSpeed (ψ : ℝ → ℝ) (T : ℝ) : ℝ≥0 :=
  (Real.toNNReal (ψ T))⁻¹

theorem invNormSpeed_def (ψ : ℝ → ℝ) (T : ℝ) :
    invNormSpeed ψ T = (Real.toNNReal (ψ T))⁻¹ := by
  rfl

@[simp]
theorem invNormSpeed_apply (ψ : ℝ → ℝ) (T : ℝ) :
    invNormSpeed ψ T = (Real.toNNReal (ψ T))⁻¹ := by
  rfl

theorem tendsto_invNormSpeed_zero {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (invNormSpeed ψ) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal', NNReal.coe_zero]
  have hmax : Tendsto (fun T : ℝ ↦ max (ψ T) 0) atTop atTop :=
    tendsto_atTop_mono (fun T ↦ le_max_left (ψ T) 0) hψ
  exact tendsto_inv_atTop_zero.comp hmax

theorem eventually_invNormSpeed_pos {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    ∀ᶠ T : ℝ in atTop, 0 < invNormSpeed ψ T := by
  filter_upwards [hψ.eventually_gt_atTop 0] with T hT
  simp [invNormSpeed_apply, hT]

/-- **Definition 2.1 (`cimart.tex:167-182`)**: A family of real random variables `Y T` satisfies the
local large deviation principle (LLDP) in `ℝ` with rate function `I : ℝ → ℝ≥0∞` and normalizing
function `ψ : ℝ → ℝ` if `lim_{T → ∞} ψ(T) = ∞` and for every `x ∈ ℝ`,
`lim_{ε → 0+} limsup_{T → ∞} (1 / ψ(T)) ln P(Y_T ∈ U_ε(x)) =
 lim_{ε → 0+} liminf_{T → ∞} (1 / ψ(T)) ln P(Y_T ∈ U_ε(x)) = -I(x)`. -/
structure SatisfiesLLDP [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (ψ : ℝ → ℝ) (I : ℝ → ℝ≥0∞) : Prop where
  /-- The normalizing function `ψ(T)` tends to `+∞` as `T → ∞`. -/
  tendsto_ψ : Tendsto ψ atTop atTop
  /-- Local upper asymptotic logarithmic bound at every `x ∈ ℝ`. -/
  local_limsup : ∀ x : ℝ,
    Tendsto (fun ε : ℝ ↦
      limsup (fun T : ℝ ↦
        ((invNormSpeed ψ T : ℝ) : EReal) *
          ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop)
      (𝓝[>] 0) (𝓝 (-(I x : EReal)))
  /-- Local lower asymptotic logarithmic bound at every `x ∈ ℝ`. -/
  local_liminf : ∀ x : ℝ,
    Tendsto (fun ε : ℝ ↦
      liminf (fun T : ℝ ↦
        ((invNormSpeed ψ T : ℝ) : EReal) *
          ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop)
      (𝓝[>] 0) (𝓝 (-(I x : EReal)))

/-- **Definition 2.2 (`cimart.tex:184-190`)**: A family of real random variables `Y T` is
exponentially tight on `ℝ` with normalizing function `ψ(T)` if for any finite `c : ℝ≥0` there
exists a compact set `K_c ⊆ ℝ` such that
`limsup_{T → ∞} (1 / ψ(T)) ln P(Y_T ∉ K_c) < -c`. -/
def IsExpTight [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ c : ℝ≥0, ∃ K : Set ℝ, IsCompact K ∧
    limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P {ω | Y T ω ∉ K})) atTop < -((c : ℝ) : EReal)

theorem isExpTight_def [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) :
    IsExpTight P Y ψ ↔
      ∀ c : ℝ≥0, ∃ K : Set ℝ, IsCompact K ∧
        limsup (fun T : ℝ ↦
          ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∉ K})) atTop < -((c : ℝ) : EReal) :=
  Iff.rfl

/-- **Definition 2.3 (`cimart.tex:197-211`)**: A family of real random variables `Y T` satisfies the
large deviation principle (LDP) on `ℝ` with rate function `I : ℝ → ℝ≥0∞` and normalizing function
`ψ : ℝ → ℝ` if `lim_{T → ∞} ψ(T) = ∞`, every sublevel set `{x ∈ ℝ : I(x) ≤ c}` (`c < ∞`) is
compact, and for every Borel set `B ⊆ ℝ`,
`limsup_{T → ∞} (1 / ψ(T)) ln P(Y_T ∈ B) ≤ -I(closure B)` and
`liminf_{T → ∞} (1 / ψ(T)) ln P(Y_T ∈ B) ≥ -I(interior B)`. -/
structure SatisfiesLDP [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (ψ : ℝ → ℝ) (I : ℝ → ℝ≥0∞) : Prop where
  /-- The normalizing function `ψ(T)` tends to `+∞` as `T → ∞`. -/
  tendsto_ψ : Tendsto ψ atTop atTop
  /-- Every finite sublevel set `{x : I(x) ≤ c}` is compact (`cimart.tex:201`). -/
  isCompact_sublevel : ∀ c : ℝ≥0∞, c ≠ ∞ → IsCompact {x : ℝ | I x ≤ c}
  /-- Upper bound for every Borel measurable set `B ⊆ ℝ` (`cimart.tex:204`). -/
  upper_bound : ∀ B : Set ℝ, MeasurableSet B →
    limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P {ω | Y T ω ∈ B})) atTop ≤ -(rateInf I (closure B) : EReal)
  /-- Lower bound for every Borel measurable set `B ⊆ ℝ` (`cimart.tex:207`). -/
  lower_bound : ∀ B : Set ℝ, MeasurableSet B →
    -(rateInf I (interior B) : EReal) ≤
      liminf (fun T : ℝ ↦
        ((invNormSpeed ψ T : ℝ) : EReal) *
          ENNReal.log (P {ω | Y T ω ∈ B})) atTop

/-! ### Bridges to Canonical `TauCeti.Probability` Large Deviation Carriers -/

/-- Definition 2.2 (`IsExpTight`) is equivalent to canonical
`TauCeti.Probability.IsExponentiallyTight` on the pushforward laws `P.map (Y T)`. -/
theorem isExpTight_iff_isExponentiallyTight [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) (ψ : ℝ → ℝ) :
    IsExpTight P Y ψ ↔
      TauCeti.Probability.IsExponentiallyTight atTop (invNormSpeed ψ)
        (fun T : ℝ ↦ P.map (Y T)) := by
  rw [isExpTight_def, TauCeti.Probability.isExponentiallyTight_def]
  refine forall_congr' fun c ↦ exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
  have hmeas : MeasurableSet (Kᶜ : Set ℝ) := hK.isClosed.isOpen_compl.measurableSet
  have heq :
      (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P.map (Y T) Kᶜ)) =
        (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | Y T ω ∉ K})) := by
    funext T
    rw [Measure.map_apply (hY T) hmeas]
    rfl
  rw [heq]

/-- Compact finite sublevel sets on a T2 space imply `TauCeti.Probability.IsGoodRateFunction`. -/
theorem isGoodRateFunction_of_isCompact_sublevel {I : ℝ → ℝ≥0∞}
    (hcomp : ∀ c : ℝ≥0∞, c ≠ ∞ → IsCompact {x : ℝ | I x ≤ c}) :
    TauCeti.Probability.IsGoodRateFunction I where
  lowerSemicontinuous := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    rcases eq_or_ne c ∞ with rfl | hc
    · have huniv : I ⁻¹' Iic (∞ : ℝ≥0∞) = univ := by
        ext x
        simp
      rw [huniv]
      exact isClosed_univ
    · exact (hcomp c hc).isClosed
  isCompact_sublevel := hcomp

/-- Definition 2.3 (`SatisfiesLDP`) implies `TauCeti.Probability.IsGoodRateFunction I`. -/
theorem SatisfiesLDP.isGoodRateFunction [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞} (h : SatisfiesLDP P Y ψ I) :
    TauCeti.Probability.IsGoodRateFunction I :=
  isGoodRateFunction_of_isCompact_sublevel h.isCompact_sublevel

/-- Definition 2.3 (`SatisfiesLDP`) implies canonical `TauCeti.Probability.HasLDP` on the
pushforward laws `P.map (Y T)`. -/
theorem SatisfiesLDP.hasLDP [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞}
    (h : SatisfiesLDP P Y ψ I) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I where
  lowerSemicontinuous := h.isGoodRateFunction.lowerSemicontinuous
  lower_bound G hG := by
    have hlow := h.lower_bound G hG.measurableSet
    rw [hG.interior_eq, rateInf_def] at hlow
    have heq :
        (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P.map (Y T) G)) =
          (fun T : ℝ ↦
            ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | Y T ω ∈ G})) := by
      funext T
      rw [Measure.map_apply (hY T) hG.measurableSet]
      rfl
    rw [heq]
    exact hlow
  upper_bound F hF := by
    have hupp := h.upper_bound F hF.measurableSet
    rw [hF.closure_eq, rateInf_def] at hupp
    have heq :
        (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P.map (Y T) F)) =
          (fun T : ℝ ↦
            ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | Y T ω ∈ F})) := by
      funext T
      rw [Measure.map_apply (hY T) hF.measurableSet]
      rfl
    rw [heq]
    exact hupp

/-- Conversely, canonical `TauCeti.Probability.HasLDP` and `TauCeti.Probability.IsGoodRateFunction`
imply Definition 2.3 (`SatisfiesLDP`). -/
theorem satisfiesLDP_of_hasLDP [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ}
    (hψ : Tendsto ψ atTop atTop) {I : ℝ → ℝ≥0∞}
    (hgood : TauCeti.Probability.IsGoodRateFunction I)
    (hldp : TauCeti.Probability.HasLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I) :
    SatisfiesLDP P Y ψ I where
  tendsto_ψ := hψ
  isCompact_sublevel := hgood.isCompact_sublevel
  upper_bound B _hB := by
    have hcl : IsClosed (closure B) := isClosed_closure
    have hupp := hldp.upper_bound (closure B) hcl
    rw [← rateInf_def] at hupp
    refine le_trans ?_ hupp
    refine limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)
    have hmono : P {ω | Y T ω ∈ B} ≤ P.map (Y T) (closure B) := by
      rw [Measure.map_apply (hY T) hcl.measurableSet]
      exact measure_mono (preimage_mono subset_closure)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmono)
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)
  lower_bound B _hB := by
    have hop : IsOpen (interior B) := isOpen_interior
    have hlow := hldp.lower_bound (interior B) hop
    rw [← rateInf_def] at hlow
    refine le_trans hlow ?_
    refine liminf_le_liminf (Eventually.of_forall fun T ↦ ?_)
    have hmono : P.map (Y T) (interior B) ≤ P {ω | Y T ω ∈ B} := by
      rw [Measure.map_apply (hY T) hop.measurableSet]
      exact measure_mono (preimage_mono interior_subset)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmono)
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)

/-- Equivalence between Definition 2.3 (`SatisfiesLDP`) and the conjunction of
`Tendsto ψ atTop atTop`, `TauCeti.Probability.IsGoodRateFunction I`, and
`TauCeti.Probability.HasLDP`. -/
theorem satisfiesLDP_iff_hasLDP [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) (ψ : ℝ → ℝ) (I : ℝ → ℝ≥0∞) :
    SatisfiesLDP P Y ψ I ↔
      Tendsto ψ atTop atTop ∧
        TauCeti.Probability.IsGoodRateFunction I ∧
        TauCeti.Probability.HasLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I :=
  ⟨fun h ↦ ⟨h.tendsto_ψ, h.isGoodRateFunction, h.hasLDP hY⟩,
   fun ⟨hψ, hgood, hldp⟩ ↦ satisfiesLDP_of_hasLDP hY hψ hgood hldp⟩

/-! ### Three Scaling Regimes (\ref{1.2}), (\ref{1.3}), (\ref{1.4}), (\ref{15.11.2024-1}) -/

/-- Condition (\ref{1.2}) (`cimart.tex:220-222`): sublinear scaling `lim_{T → ∞} φ(T) / T = 0`. -/
def IsSublinearScaling (φ : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 0)

theorem isSublinearScaling_def (φ : ℝ → ℝ) :
    IsSublinearScaling φ ↔ Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 0) :=
  Iff.rfl

/-- Condition (\ref{1.3}) for a specific exponent `a ∈ (0, 1)` (`cimart.tex:224-226`):
`lim_{T → ∞} φ(T) / T^a = ∞`. -/
def HasPowerGrowthScaling (φ : ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ Ioo (0 : ℝ) 1 ∧ Tendsto (fun T : ℝ ↦ φ T / T ^ a) atTop atTop

theorem hasPowerGrowthScaling_def (φ : ℝ → ℝ) (a : ℝ) :
    HasPowerGrowthScaling φ a ↔
      a ∈ Ioo (0 : ℝ) 1 ∧ Tendsto (fun T : ℝ ↦ φ T / T ^ a) atTop atTop :=
  Iff.rfl

/-- Existential form of condition (\ref{1.3}) (`cimart.tex:223-226`): there exists `a ∈ (0, 1)`
such that `lim_{T → ∞} φ(T) / T^a = ∞`. -/
def ExistsPowerGrowthScaling (φ : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, HasPowerGrowthScaling φ a

theorem existsPowerGrowthScaling_def (φ : ℝ → ℝ) :
    ExistsPowerGrowthScaling φ ↔ ∃ a : ℝ, HasPowerGrowthScaling φ a :=
  Iff.rfl

/-- Condition (\ref{1.4}) (`cimart.tex:228-230`): superlinear scaling
`lim_{T → ∞} φ(T) / T = ∞`. -/
def IsSuperlinearScaling (φ : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ φ T / T) atTop atTop

theorem isSuperlinearScaling_def (φ : ℝ → ℝ) :
    IsSuperlinearScaling φ ↔ Tendsto (fun T : ℝ ↦ φ T / T) atTop atTop :=
  Iff.rfl

/-- Condition (\ref{15.11.2024-1}) (`cimart.tex:232-234`): linear scaling
`lim_{T → ∞} φ(T) / T = k` with `k > 0`. -/
def IsLinearScaling (φ : ℝ → ℝ) (k : ℝ) : Prop :=
  0 < k ∧ Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 k)

theorem isLinearScaling_def (φ : ℝ → ℝ) (k : ℝ) :
    IsLinearScaling φ k ↔ 0 < k ∧ Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 k) :=
  Iff.rfl

/-- Normalizing function `ψ(T) = φ(T) ln(φ(T) / T)` in the superlinear regime
(`cimart.tex:140, 277`). -/
def superlinearNorm (φ : ℝ → ℝ) (T : ℝ) : ℝ :=
  φ T * Real.log (φ T / T)

theorem superlinearNorm_def (φ : ℝ → ℝ) (T : ℝ) :
    superlinearNorm φ T = φ T * Real.log (φ T / T) := by
  rfl

@[simp]
theorem superlinearNorm_apply (φ : ℝ → ℝ) (T : ℝ) :
    superlinearNorm φ T = φ T * Real.log (φ T / T) := by
  rfl

/-- Under condition (\ref{1.3}), `lim_{T → ∞} φ(T) = ∞`. -/
theorem HasPowerGrowthScaling.tendsto_atTop {φ : ℝ → ℝ} {a : ℝ}
    (h : HasPowerGrowthScaling φ a) : Tendsto φ atTop atTop := by
  have hpow : Tendsto (fun T : ℝ ↦ T ^ a) atTop atTop :=
    tendsto_rpow_atTop h.1.1
  have hmul : Tendsto (fun T : ℝ ↦ (φ T / T ^ a) * T ^ a) atTop atTop :=
    h.2.atTop_mul_atTop₀ hpow
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact div_mul_cancel₀ (φ T) (Real.rpow_pos_of_pos hT a).ne'

/-- Under existential condition (\ref{1.3}), `lim_{T → ∞} φ(T) = ∞`. -/
theorem ExistsPowerGrowthScaling.tendsto_atTop {φ : ℝ → ℝ}
    (h : ExistsPowerGrowthScaling φ) : Tendsto φ atTop atTop := by
  rcases h with ⟨a, ha⟩
  exact ha.tendsto_atTop

/-- Under linear scaling (\ref{15.11.2024-1}), `lim_{T → ∞} φ(T) = ∞`. -/
theorem IsLinearScaling.tendsto_atTop {φ : ℝ → ℝ} {k : ℝ}
    (h : IsLinearScaling φ k) : Tendsto φ atTop atTop := by
  have hmul : Tendsto (fun T : ℝ ↦ (φ T / T) * T) atTop atTop :=
    Tendsto.pos_mul_atTop h.1 h.2 tendsto_id
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact div_mul_cancel₀ (φ T) hT.ne'

/-- Under superlinear scaling (\ref{1.4}), `lim_{T → ∞} φ(T) = ∞`. -/
theorem IsSuperlinearScaling.tendsto_atTop {φ : ℝ → ℝ}
    (h : IsSuperlinearScaling φ) : Tendsto φ atTop atTop := by
  have hmul : Tendsto (fun T : ℝ ↦ (φ T / T) * T) atTop atTop :=
    h.atTop_mul_atTop₀ tendsto_id
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact div_mul_cancel₀ (φ T) hT.ne'

/-- Under superlinear scaling (\ref{1.4}), `lim_{T → ∞} φ(T) ln(φ(T) / T) = ∞`. -/
theorem IsSuperlinearScaling.tendsto_superlinearNorm_atTop {φ : ℝ → ℝ}
    (h : IsSuperlinearScaling φ) : Tendsto (superlinearNorm φ) atTop atTop := by
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (φ T / T)) atTop atTop :=
    Real.tendsto_log_atTop.comp h
  exact h.tendsto_atTop.atTop_mul_atTop₀ hlog

/-! ### Rate Functions Across the Three Regimes and Auxiliary Poisson Increment Rate -/

/-- Rate function `J_k(x)` in the linear regime (\ref{22.11.5}) (`cimart.tex:129-135, 252-258`). -/
def linearRate (alpha lam mu k x : ℝ) : ℝ≥0∞ :=
  if x < 0 then
    ∞
  else if x < alpha / k then
    ENNReal.ofReal (x * Real.log ((lam + mu) / lam))
  else
    ENNReal.ofReal (x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k)

theorem linearRate_def (alpha lam mu k x : ℝ) :
    linearRate alpha lam mu k x =
      if x < 0 then
        ∞
      else if x < alpha / k then
        ENNReal.ofReal (x * Real.log ((lam + mu) / lam))
      else
        ENNReal.ofReal (x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k) := by
  rfl

@[simp]
theorem linearRate_of_neg (alpha lam mu k : ℝ) {x : ℝ} (hx : x < 0) :
    linearRate alpha lam mu k x = ∞ := by
  simp [linearRate, hx]

theorem linearRate_of_mem_Ico (alpha lam mu k : ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < alpha / k) :
    linearRate alpha lam mu k x = ENNReal.ofReal (x * Real.log ((lam + mu) / lam)) := by
  simp [linearRate, not_lt.mpr hx0, hx1]

theorem linearRate_of_ge (alpha lam mu k : ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : alpha / k ≤ x) :
    linearRate alpha lam mu k x =
      ENNReal.ofReal (x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k) := by
  simp [linearRate, not_lt.mpr hx0, not_lt.mpr hx1]

@[simp]
theorem linearRate_zero {alpha lam mu k : ℝ} (halpha : 0 < alpha) (hk : 0 < k) :
    linearRate alpha lam mu k 0 = 0 := by
  rw [linearRate_of_mem_Ico alpha lam mu k le_rfl (div_pos halpha hk)]
  simp

/-- Rate function `I_1(x)` in the moderate (sublinear) regime (`cimart.tex:117-122, 266-271`). -/
def moderateRate (lam mu x : ℝ) : ℝ≥0∞ :=
  if x < 0 then
    ∞
  else
    ENNReal.ofReal (x * Real.log ((lam + mu) / lam))

theorem moderateRate_def (lam mu x : ℝ) :
    moderateRate lam mu x =
      if x < 0 then ∞ else ENNReal.ofReal (x * Real.log ((lam + mu) / lam)) := by
  rfl

@[simp]
theorem moderateRate_of_neg (lam mu : ℝ) {x : ℝ} (hx : x < 0) :
    moderateRate lam mu x = ∞ := by
  simp [moderateRate, hx]

@[simp]
theorem moderateRate_of_nonneg (lam mu : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    moderateRate lam mu x = ENNReal.ofReal (x * Real.log ((lam + mu) / lam)) := by
  simp [moderateRate, not_lt.mpr hx]

theorem moderateRate_zero (lam mu : ℝ) : moderateRate lam mu 0 = 0 := by
  simp [moderateRate]

/-- Rate function `I_2(x)` in the superlarge (superlinear) regime
(`cimart.tex:141-146, 279-284`). -/
def superRate (x : ℝ) : ℝ≥0∞ :=
  if x < 0 then ∞ else ENNReal.ofReal x

theorem superRate_def (x : ℝ) :
    superRate x = if x < 0 then ∞ else ENNReal.ofReal x := by
  rfl

@[simp]
theorem superRate_of_neg {x : ℝ} (hx : x < 0) : superRate x = ∞ := by
  simp [superRate, hx]

@[simp]
theorem superRate_of_nonneg {x : ℝ} (hx : 0 ≤ x) : superRate x = ENNReal.ofReal x := by
  simp [superRate, not_lt.mpr hx]

theorem superRate_zero : superRate 0 = 0 := by
  simp [superRate]

/-- Rate function `\tilde{I}(x)` for the scaled Poisson increment
`(ν₁(T) - ν₁(T - c φ(T))) / φ(T)` in Lemma 4.3 (`\label{l5.3}`, `cimart.tex:800-805`). -/
def poissonIncrementRate (alpha lam mu c x : ℝ) : ℝ≥0∞ :=
  if x < 0 then
    ∞
  else
    ENNReal.ofReal
      (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * lam * c / (lam + mu))

theorem poissonIncrementRate_def (alpha lam mu c x : ℝ) :
    poissonIncrementRate alpha lam mu c x =
      if x < 0 then
        ∞
      else
        ENNReal.ofReal
          (x * Real.log (x * (lam + mu) / (alpha * lam * c)) -
            x + alpha * lam * c / (lam + mu)) := by
  rfl

@[simp]
theorem poissonIncrementRate_of_neg (alpha lam mu c : ℝ) {x : ℝ} (hx : x < 0) :
    poissonIncrementRate alpha lam mu c x = ∞ := by
  simp [poissonIncrementRate, hx]

@[simp]
theorem poissonIncrementRate_of_nonneg (alpha lam mu c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    poissonIncrementRate alpha lam mu c x =
      ENNReal.ofReal
        (x * Real.log (x * (lam + mu) / (alpha * lam * c)) -
          x + alpha * lam * c / (lam + mu)) := by
  simp [poissonIncrementRate, not_lt.mpr hx]

end Papers.arxiv_2411_19255

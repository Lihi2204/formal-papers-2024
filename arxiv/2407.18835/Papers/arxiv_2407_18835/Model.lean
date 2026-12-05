module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v1),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.Discrepancy
public import PaperLib.Probability.Distributions.BivariateGaussian
public import PaperLib.Statistics.Robust.Contamination
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Quantile

/-!
# Polychoric Correlation Model, Partial Misspecification, and Population Fisher Consistency

Formalizes the bivariate polychoric correlation model (`PolychoricParamIdx`, `PolychoricParam`,
`polychoricParamSet`), extended thresholds (`extendedThresh`), latent discretization
(`ordinalDiscretize`, `bivariateDiscretize`), cell probabilities (`polychoricProb`) with global
identifiability and `2 × 2` tetrachoric saturation, empirical frequencies, multinomial
log-likelihood, minimum-discrepancy loss (`polychoricLoss`), two-step quantile threshold
estimators (`twoStepRowThresh`, `twoStepColThresh`), Huber partial misspecification
(`contaminatedLatentMeasure`, `contaminatedCellProbGen`, `contaminatedCellProb`), distributional
misspecification (`latentDistCorr`), and population Fisher consistency.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v1`) under standard
Lean axioms: Section 3.1 (`\label{sec:polycor}`, `(eq:polycormodel)` lines 254–275,
`(eq:latentnormality)` lines 278–300, `(eq:pxy)` lines 301–315, line 316 / Footnote 1),
Section 3.2 (`(eq:MLE)` lines 329–336, `(eq:BTheta)` lines 339–345, `(eq:twostep)` lines 349–353),
Section 4.1 (`(eq:contaminationmodel)` lines 366–370), Section 4.2 (`(eq:feps)` lines 389–395,
Footnote 3 line 395, line 410), Sections 4.3 & 8 (lines 416, 902), Section 5.1 (lines 453, 456,
463, 488), Section 5.2.1 (lines 504–531), and Section 6.3 (line 760).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

/-! ### 1. Parameter index, Euclidean parameter space, and admissible domain -/

/-- Coordinate index for the `(K_X + K_Y - 1)`-dimensional polychoric parameter vector. -/
inductive PolychoricParamIdx (K_X K_Y : ℕ) : Type
  | corr : PolychoricParamIdx K_X K_Y
  | rowThresh : Fin (K_X - 1) → PolychoricParamIdx K_X K_Y
  | colThresh : Fin (K_Y - 1) → PolychoricParamIdx K_X K_Y
  deriving DecidableEq

/-- Equivalence between `PolychoricParamIdx K_X K_Y` and
`Unit ⊕ Fin (K_X - 1) ⊕ Fin (K_Y - 1)`. -/
def polychoricParamIdxEquiv (K_X K_Y : ℕ) :
    PolychoricParamIdx K_X K_Y ≃ Unit ⊕ Fin (K_X - 1) ⊕ Fin (K_Y - 1) where
  toFun | .corr => .inl () | .rowThresh i => .inr (.inl i) | .colThresh j => .inr (.inr j)
  invFun | .inl () => .corr | .inr (.inl i) => .rowThresh i | .inr (.inr j) => .colThresh j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | (i | j) <;> rfl

instance instFintypePolychoricParamIdx (K_X K_Y : ℕ) : Fintype (PolychoricParamIdx K_X K_Y) :=
  Fintype.ofEquiv _ (polychoricParamIdxEquiv K_X K_Y).symm

@[simp] theorem card_polychoricParamIdx {K_X K_Y : ℕ} (hX : 1 ≤ K_X) (hY : 1 ≤ K_Y) :
    Fintype.card (PolychoricParamIdx K_X K_Y) = K_X + K_Y - 1 := by
  rw [Fintype.card_congr (polychoricParamIdxEquiv K_X K_Y)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

theorem sum_polychoricParamIdx {α : Type*} [AddCommMonoid α] {K_X K_Y : ℕ}
    (f : PolychoricParamIdx K_X K_Y → α) : ∑ idx : PolychoricParamIdx K_X K_Y, f idx =
      f .corr + (∑ i : Fin (K_X - 1), f (.rowThresh i)) +
        ∑ j : Fin (K_Y - 1), f (.colThresh j) := by
  rw [← Equiv.sum_comp (polychoricParamIdxEquiv K_X K_Y).symm]
  simp [polychoricParamIdxEquiv, add_assoc]

/-- Euclidean parameter space `ℝ^{K_X + K_Y - 1}` for the bivariate polychoric model. -/
abbrev PolychoricParam (K_X K_Y : ℕ) : Type := EuclideanSpace ℝ (PolychoricParamIdx K_X K_Y)

/-- Construct a polychoric parameter vector from `ρ` and threshold vectors `a`, `b`. -/
noncomputable def mkPolychoricParam {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) : PolychoricParam K_X K_Y :=
  WithLp.toLp 2 fun | .corr => ρ | .rowThresh i => a i | .colThresh j => b j
theorem mkPolychoricParam_def {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) : mkPolychoricParam ρ a b =
      WithLp.toLp 2 fun | .corr => ρ | .rowThresh i => a i | .colThresh j => b j := by rfl
@[simp] theorem mkPolychoricParam_corr {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) : mkPolychoricParam ρ a b .corr = ρ := by rfl
@[simp] theorem mkPolychoricParam_rowThresh {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) (i : Fin (K_X - 1)) :
    mkPolychoricParam ρ a b (.rowThresh i) = a i := by rfl
@[simp] theorem mkPolychoricParam_colThresh {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) (j : Fin (K_Y - 1)) :
    mkPolychoricParam ρ a b (.colThresh j) = b j := by rfl

/-- Row threshold vector extracted from `θ`. -/
def rowThreshVec {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) : Fin (K_X - 1) → ℝ :=
  fun i ↦ θ (.rowThresh i)
theorem rowThreshVec_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    rowThreshVec θ = fun i ↦ θ (.rowThresh i) := by rfl
@[simp] theorem rowThreshVec_apply {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (i : Fin (K_X - 1)) : rowThreshVec θ i = θ (.rowThresh i) := by rfl
@[simp] theorem rowThreshVec_mkPolychoricParam {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) : rowThreshVec (mkPolychoricParam ρ a b) = a := by rfl

/-- Column threshold vector extracted from `θ`. -/
def colThreshVec {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) : Fin (K_Y - 1) → ℝ :=
  fun j ↦ θ (.colThresh j)
theorem colThreshVec_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    colThreshVec θ = fun j ↦ θ (.colThresh j) := by rfl
@[simp] theorem colThreshVec_apply {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (j : Fin (K_Y - 1)) : colThreshVec θ j = θ (.colThresh j) := by rfl
@[simp] theorem colThreshVec_mkPolychoricParam {K_X K_Y : ℕ} (ρ : ℝ) (a : Fin (K_X - 1) → ℝ)
    (b : Fin (K_Y - 1) → ℝ) : colThreshVec (mkPolychoricParam ρ a b) = b := by rfl
@[simp] theorem mkPolychoricParam_eta {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    mkPolychoricParam (θ .corr) (rowThreshVec θ) (colThreshVec θ) = θ := by
  ext idx; cases idx <;> rfl

/-- Admissible parameter domain `Θ` with `ρ ∈ (-1, 1)` and strictly increasing thresholds. -/
def polychoricParamSet (K_X K_Y : ℕ) : Set (PolychoricParam K_X K_Y) :=
  {θ | θ .corr ∈ Ioo (-1 : ℝ) 1 ∧ StrictMono (fun i : Fin (K_X - 1) ↦ θ (.rowThresh i)) ∧
    StrictMono (fun j : Fin (K_Y - 1) ↦ θ (.colThresh j))}
theorem polychoricParamSet_def (K_X K_Y : ℕ) : polychoricParamSet K_X K_Y =
    {θ | θ .corr ∈ Ioo (-1 : ℝ) 1 ∧ StrictMono (fun i : Fin (K_X - 1) ↦ θ (.rowThresh i)) ∧
      StrictMono (fun j : Fin (K_Y - 1) ↦ θ (.colThresh j))} := by rfl
@[simp] theorem mem_polychoricParamSet_iff {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y} :
    θ ∈ polychoricParamSet K_X K_Y ↔ θ .corr ∈ Ioo (-1 : ℝ) 1 ∧
      StrictMono (fun i : Fin (K_X - 1) ↦ θ (.rowThresh i)) ∧
      StrictMono (fun j : Fin (K_Y - 1) ↦ θ (.colThresh j)) := by rfl

private lemma isOpen_strictMono_proj {α : Type*} [TopologicalSpace α] {m : ℕ} {f : Fin m → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : IsOpen {x : α | StrictMono fun i ↦ f i x} :=
  (show {x : α | StrictMono fun i ↦ f i x} = ⋂ i : Fin m, ⋂ j : {j : Fin m // i < j},
      {x | f i x < f j.1 x} by ext x; simp [StrictMono]) ▸
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_lt (hf i) (hf j.1)

theorem isOpen_polychoricParamSet (K_X K_Y : ℕ) : IsOpen (polychoricParamSet K_X K_Y) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).inter
    ((isOpen_strictMono_proj fun i ↦
        PiLp.continuous_apply 2 _ (PolychoricParamIdx.rowThresh i)).inter
      (isOpen_strictMono_proj fun j ↦
        PiLp.continuous_apply 2 _ (PolychoricParamIdx.colThresh j)))

private lemma strictMono_convex_comb {m : ℕ} {f g : Fin m → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    StrictMono fun i ↦ a * f i + b * g i := fun _ _ hij ↦ by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp [hg hij]
  · linarith [mul_lt_mul_of_pos_left (hf hij) ha_pos, mul_le_mul_of_nonneg_left (hg hij).le hb]

theorem convex_polychoricParamSet (K_X K_Y : ℕ) : Convex ℝ (polychoricParamSet K_X K_Y) :=
  fun _ ⟨hc₁, hr₁, hcl₁⟩ _ ⟨hc₂, hr₂, hcl₂⟩ _ _ ha hb hab ↦
    ⟨convex_Ioo (-1 : ℝ) 1 hc₁ hc₂ ha hb hab, strictMono_convex_comb hr₁ hr₂ ha hb hab,
      strictMono_convex_comb hcl₁ hcl₂ ha hb hab⟩

theorem polychoricParamSet_nonempty (K_X K_Y : ℕ) : (polychoricParamSet K_X K_Y).Nonempty :=
  ⟨mkPolychoricParam 0 (fun i ↦ (i.val : ℝ)) (fun j ↦ (j.val : ℝ)),
    ⟨by norm_num, fun _ _ h ↦ Nat.cast_lt.mpr h, fun _ _ h ↦ Nat.cast_lt.mpr h⟩⟩

/-! ### 2. Extended thresholds and latent discretization -/

/-- Extended threshold sequence `a₀ = -∞, a₁, …, a_{K - 1}, a_K = +∞` in `EReal`. -/
noncomputable def extendedThresh {K : ℕ} (a : Fin (K - 1) → ℝ) (k : Fin (K + 1)) : EReal :=
  if hk0 : k.val = 0 then ⊥ else if hkK : k.val < K then (a ⟨k.val - 1, by omega⟩ : EReal) else ⊤
theorem extendedThresh_def {K : ℕ} (a : Fin (K - 1) → ℝ) (k : Fin (K + 1)) :
    extendedThresh a k = if hk0 : k.val = 0 then ⊥
      else if hkK : k.val < K then (a ⟨k.val - 1, by omega⟩ : EReal) else ⊤ := by rfl
@[simp] theorem extendedThresh_zero {K : ℕ} (a : Fin (K - 1) → ℝ) :
    extendedThresh a 0 = ⊥ := by simp [extendedThresh]
@[simp] theorem extendedThresh_last {K : ℕ} (hK : 1 ≤ K) (a : Fin (K - 1) → ℝ) :
    extendedThresh a (Fin.last K) = ⊤ := by simp [extendedThresh, Fin.last, show K ≠ 0 by omega]
theorem extendedThresh_coe_of_pos_lt {K : ℕ} (a : Fin (K - 1) → ℝ) {k : Fin (K + 1)}
    (hk0 : 0 < k.val) (hkK : k.val < K) :
    extendedThresh a k = (a ⟨k.val - 1, by omega⟩ : EReal) := by
  simp [extendedThresh, Nat.ne_of_gt hk0, hkK]
theorem extendedThresh_succ_cast {K : ℕ} (a : Fin (K - 1) → ℝ) (i : Fin (K - 1)) :
    extendedThresh a ⟨i.val + 1, by omega⟩ = (a i : EReal) := by
  rw [extendedThresh_coe_of_pos_lt a (by dsimp; omega) (by dsimp; omega)]; simp

theorem strictMono_extendedThresh {K : ℕ} (hK : 1 ≤ K) {a : Fin (K - 1) → ℝ}
    (ha : StrictMono a) : StrictMono (extendedThresh a) := fun i j hij ↦ by
  have hij_val : i.val < j.val := hij
  by_cases hi0 : i.val = 0
  · rw [show i = 0 from Fin.ext hi0, extendedThresh_zero]
    by_cases hjK : j.val < K
    · rw [extendedThresh_coe_of_pos_lt a (by omega) hjK]; exact EReal.bot_lt_coe _
    · rw [show j = Fin.last K from Fin.ext (by simp [Fin.last]; omega), extendedThresh_last hK]
      exact bot_lt_top
  · have hi_pos : 0 < i.val := by omega
    have hiK : i.val < K := by omega
    rw [extendedThresh_coe_of_pos_lt a hi_pos hiK]
    by_cases hjK : j.val < K
    · rw [extendedThresh_coe_of_pos_lt a (by omega) hjK, EReal.coe_lt_coe_iff]
      exact ha (by simp only [Fin.lt_def]; omega)
    · rw [show j = Fin.last K from Fin.ext (by simp [Fin.last]; omega), extendedThresh_last hK]
      exact EReal.coe_lt_top _

theorem monotone_extendedThresh {K : ℕ} (hK : 1 ≤ K) {a : Fin (K - 1) → ℝ}
    (ha : Monotone a) : Monotone (extendedThresh a) := fun i j hij ↦ by
  rcases hij.eq_or_lt with rfl | hlt; · exact le_rfl
  have hij_val : i.val < j.val := hlt
  by_cases hi0 : i.val = 0
  · rw [show i = 0 from Fin.ext hi0, extendedThresh_zero]; exact bot_le
  · have hi_pos : 0 < i.val := by omega
    have hiK : i.val < K := by omega
    rw [extendedThresh_coe_of_pos_lt a hi_pos hiK]
    by_cases hjK : j.val < K
    · rw [extendedThresh_coe_of_pos_lt a (by omega) hjK, EReal.coe_le_coe_iff]
      exact ha (by simp only [Fin.le_def]; omega)
    · rw [show j = Fin.last K from Fin.ext (by simp [Fin.last]; omega), extendedThresh_last hK]
      exact le_top

/-- Univariate ordinal discretization mapping `ξ : ℝ` to `Fin K` by counting `{i | a i ≤ ξ}`. -/
noncomputable def ordinalDiscretize {K : ℕ} [NeZero K] (a : Fin (K - 1) → ℝ) (ξ : ℝ) : Fin K := by
  classical exact ⟨(Finset.univ.filter fun i : Fin (K - 1) ↦ a i ≤ ξ).card, by
    have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin (K - 1) ↦ a i ≤ ξ)
    have hpos := NeZero.pos K; simp only [Fintype.card_fin] at hle; omega⟩
theorem ordinalDiscretize_val {K : ℕ} [NeZero K] (a : Fin (K - 1) → ℝ) (ξ : ℝ) :
    (ordinalDiscretize a ξ).val =
      by classical exact (Finset.univ.filter fun i : Fin (K - 1) ↦ a i ≤ ξ).card := by rfl

/-- Bivariate ordinal discretization mapping a latent pair `(ξ, η)` to `Fin K_X × Fin K_Y`. -/
noncomputable def bivariateDiscretize {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ) (p : ℝ × ℝ) : Fin K_X × Fin K_Y :=
  (ordinalDiscretize a p.1, ordinalDiscretize b p.2)
theorem bivariateDiscretize_def {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ) (p : ℝ × ℝ) :
    bivariateDiscretize a b p = (ordinalDiscretize a p.1, ordinalDiscretize b p.2) := by rfl
@[simp] theorem bivariateDiscretize_fst {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ) (p : ℝ × ℝ) :
    (bivariateDiscretize a b p).1 = ordinalDiscretize a p.1 := by rfl
@[simp] theorem bivariateDiscretize_snd {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ) (p : ℝ × ℝ) :
    (bivariateDiscretize a b p).2 = ordinalDiscretize b p.2 := by rfl

@[fun_prop] theorem measurable_ordinalDiscretize {K : ℕ} [NeZero K] (a : Fin (K - 1) → ℝ) :
    Measurable (ordinalDiscretize a) := by
  classical
  let count : ℝ → ℕ := fun ξ ↦ ∑ i : Fin (K - 1), (Ici (a i)).indicator (fun _ ↦ 1) ξ
  have hcount : Measurable count :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator measurableSet_Ici
  let toFin : ℕ → Fin K := fun n ↦ if hn : n < K then ⟨n, hn⟩ else ⟨0, NeZero.pos K⟩
  suffices ordinalDiscretize a = toFin ∘ count from this ▸ (measurable_of_countable _).comp hcount
  ext ξ; dsimp only [Function.comp_apply, toFin, count]
  have hcard : count ξ = (Finset.univ.filter fun i : Fin (K - 1) ↦ a i ≤ ξ).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : a i ≤ ξ <;> simp [h]
  have hlt := (ordinalDiscretize a ξ).isLt
  rw [show (∑ i : Fin (K - 1), (Ici (a i)).indicator (fun _ ↦ 1) ξ) = _ from hcard]
  split_ifs with hn; · exact ordinalDiscretize_val a ξ
  · exact absurd hlt hn

@[fun_prop] theorem measurable_bivariateDiscretize {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ) : Measurable (bivariateDiscretize a b) :=
  ((measurable_ordinalDiscretize a).comp measurable_fst).prodMk
    ((measurable_ordinalDiscretize b).comp measurable_snd)

private lemma le_iff_lt_ordinalDiscretize_of_monotone {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : Monotone a) (ξ : ℝ) (i : Fin (K - 1)) :
    a i ≤ ξ ↔ i.val < (ordinalDiscretize a ξ).val := by
  classical
  let S := Finset.univ.filter fun j : Fin (K - 1) ↦ a j ≤ ξ
  let T := Finset.univ.filter fun j : Fin (K - 1) ↦ j.val < S.card
  have hcard : T.card = S.card := by
    have hm : S.card ≤ K - 1 := S.card_le_univ.trans_eq (Fintype.card_fin _)
    conv_rhs => rw [← Fintype.card_fin S.card, ← Finset.card_univ]
    exact Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin S.card))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  have hST : S = T := by
    by_cases hall : ∀ j ∈ S, j ∈ T
    · exact Finset.eq_of_subset_of_card_le hall hcard.le
    · push Not at hall; obtain ⟨j, hjS, hjT⟩ := hall
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS hjT
      refine (Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) hcard.ge).symm
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (ha (by simp only [Fin.le_def]; omega)).trans hjS
  simpa [S, T, ordinalDiscretize_val] using (show i ∈ S ↔ i ∈ T by rw [hST])

theorem ordinalDiscretize_eq_iff_of_monotone {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : Monotone a) (ξ : ℝ) (x : Fin K) : ordinalDiscretize a ξ = x ↔
      (ξ : EReal) ∈ Ico (extendedThresh a x.castSucc) (extendedThresh a x.succ) := by
  have hlow : extendedThresh a x.castSucc ≤ (ξ : EReal) ↔
      x.val ≤ (ordinalDiscretize a ξ).val := by
    by_cases hx0 : x.val = 0
    · rw [show x.castSucc = 0 from Fin.ext hx0, extendedThresh_zero]; simp [hx0]
    · rw [extendedThresh_coe_of_pos_lt a (by change 0 < x.val; omega) x.isLt,
        EReal.coe_le_coe_iff, le_iff_lt_ordinalDiscretize_of_monotone ha]
      simp only [Fin.val_castSucc]; omega
  have hhigh : (ξ : EReal) < extendedThresh a x.succ ↔ (ordinalDiscretize a ξ).val ≤ x.val := by
    by_cases hxK : x.val + 1 < K
    · rw [extendedThresh_coe_of_pos_lt a (by simp) (by simpa using hxK), EReal.coe_lt_coe_iff,
        ← not_le, le_iff_lt_ordinalDiscretize_of_monotone ha]; simp
    · rw [show x.succ = Fin.last K from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last (NeZero.pos K)]; simp only [EReal.coe_lt_top, true_iff]; omega
  rw [mem_Ico, hlow, hhigh, Fin.ext_iff]; omega

theorem ordinalDiscretize_eq_iff {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : StrictMono a) (ξ : ℝ) (x : Fin K) : ordinalDiscretize a ξ = x ↔
      (ξ : EReal) ∈ Ico (extendedThresh a x.castSucc) (extendedThresh a x.succ) :=
  ordinalDiscretize_eq_iff_of_monotone ha.monotone ξ x

theorem ordinalDiscretize_preimage_singleton_of_monotone {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : Monotone a) (x : Fin K) : ordinalDiscretize a ⁻¹' {x} =
      Real.toEReal ⁻¹' Ico (extendedThresh a x.castSucc) (extendedThresh a x.succ) :=
  Set.ext fun ξ ↦ ordinalDiscretize_eq_iff_of_monotone ha ξ x

theorem ordinalDiscretize_preimage_singleton {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : StrictMono a) (x : Fin K) : ordinalDiscretize a ⁻¹' {x} =
      Real.toEReal ⁻¹' Ico (extendedThresh a x.castSucc) (extendedThresh a x.succ) :=
  ordinalDiscretize_preimage_singleton_of_monotone ha.monotone x

private noncomputable def cellRect {K_X K_Y : ℕ} (a : Fin (K_X - 1) → ℝ) (b : Fin (K_Y - 1) → ℝ)
    (cell : Fin K_X × Fin K_Y) : Set (ℝ × ℝ) :=
  (Real.toEReal ⁻¹' Ico (extendedThresh a cell.1.castSucc) (extendedThresh a cell.1.succ)) ×ˢ
    (Real.toEReal ⁻¹' Ico (extendedThresh b cell.2.castSucc) (extendedThresh b cell.2.succ))

theorem bivariateDiscretize_preimage_singleton_of_monotone {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {a : Fin (K_X - 1) → ℝ} {b : Fin (K_Y - 1) → ℝ} (ha : Monotone a) (hb : Monotone b)
    (cell : Fin K_X × Fin K_Y) : bivariateDiscretize a b ⁻¹' {cell} =
      (Real.toEReal ⁻¹' Ico (extendedThresh a cell.1.castSucc) (extendedThresh a cell.1.succ)) ×ˢ
        (Real.toEReal ⁻¹' Ico (extendedThresh b cell.2.castSucc)
          (extendedThresh b cell.2.succ)) := by
  ext ⟨ξ, η⟩; simp [bivariateDiscretize_def, Prod.ext_iff,
    ordinalDiscretize_eq_iff_of_monotone ha, ordinalDiscretize_eq_iff_of_monotone hb]

theorem bivariateDiscretize_preimage_singleton {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {a : Fin (K_X - 1) → ℝ} {b : Fin (K_Y - 1) → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (cell : Fin K_X × Fin K_Y) : bivariateDiscretize a b ⁻¹' {cell} =
      (Real.toEReal ⁻¹' Ico (extendedThresh a cell.1.castSucc) (extendedThresh a cell.1.succ)) ×ˢ
        (Real.toEReal ⁻¹' Ico (extendedThresh b cell.2.castSucc)
          (extendedThresh b cell.2.succ)) :=
  bivariateDiscretize_preimage_singleton_of_monotone ha.monotone hb.monotone cell

/-! ### 3. Polychoric cell probabilities, identifiability, and tetrachoric saturation -/

/-- Theoretical probability `p_{xy}(θ)` of observing ordinal `cell` under the polychoric model. -/
noncomputable def polychoricProb {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : ℝ :=
  let a := extendedThresh (rowThreshVec θ); let b := extendedThresh (colThreshVec θ)
  bivariateStdGaussianCdfEReal (θ .corr) (a cell.1.succ) (b cell.2.succ) -
    bivariateStdGaussianCdfEReal (θ .corr) (a cell.1.succ) (b cell.2.castSucc) -
    bivariateStdGaussianCdfEReal (θ .corr) (a cell.1.castSucc) (b cell.2.succ) +
    bivariateStdGaussianCdfEReal (θ .corr) (a cell.1.castSucc) (b cell.2.castSucc)

theorem polychoricProb_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProb θ cell =
      bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.succ) -
        bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) -
        bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.succ) +
        bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) := by rfl

theorem polychoricProb_eq_measureReal_Ico {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    polychoricProb θ cell = (bivariateStdGaussian (θ .corr)).real
      ((Real.toEReal ⁻¹' Ico (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (rowThreshVec θ) cell.1.succ)) ×ˢ
        (Real.toEReal ⁻¹' Ico (extendedThresh (colThreshVec θ) cell.2.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.succ))) :=
  (measureReal_preimage_Ico_prod_bivariateStdGaussian (Ioo_subset_Icc_self hθ.1)
    ((strictMono_extendedThresh (by have := cell.1.isLt; omega) hθ.2.1).monotone
      (Fin.castSucc_le_succ cell.1))
    ((strictMono_extendedThresh (by have := cell.2.isLt; omega) hθ.2.2).monotone
      (Fin.castSucc_le_succ cell.2))).symm

theorem measureReal_bivariateDiscretize_eq_polychoricProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ η : Ω → ℝ} {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (hXY : HasLaw (fun ω ↦ (ξ ω, η ω)) (bivariateStdGaussian (θ .corr)) P) :
    pearsonCorr ξ η P = θ .corr ∧ ∀ cell : Fin K_X × Fin K_Y,
      P.real {ω | bivariateDiscretize (rowThreshVec θ) (colThreshVec θ) (ξ ω, η ω) = cell} =
        polychoricProb θ cell := by
  refine ⟨hXY.pearsonCorr_of_bivariateStdGaussian (Ioo_subset_Icc_self hθ.1), fun cell ↦ ?_⟩
  let R := bivariateDiscretize (rowThreshVec θ) (colThreshVec θ) ⁻¹' {cell}
  rw [show {ω | bivariateDiscretize (rowThreshVec θ) (colThreshVec θ) (ξ ω, η ω) = cell} =
      (fun ω ↦ (ξ ω, η ω)) ⁻¹' R from rfl, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hXY.aemeasurable
      ((measurable_bivariateDiscretize _ _) (measurableSet_singleton cell)),
    hXY.map_eq, ← measureReal_def]
  dsimp only [R]; rw [bivariateDiscretize_preimage_singleton (a := rowThreshVec θ)
    (b := colThreshVec θ) hθ.2.1 hθ.2.2, ← polychoricProb_eq_measureReal_Ico hθ]

theorem polychoricProb_eq_double_integral {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    polychoricProb θ cell =
      ∫ t in Real.toEReal ⁻¹' Ico (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (rowThreshVec θ) cell.1.succ),
        ∫ s in Real.toEReal ⁻¹' Ico (extendedThresh (colThreshVec θ) cell.2.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.succ),
          bivariateStdGaussianPDFReal (θ .corr) t s := by
  let A := Real.toEReal ⁻¹' Ico (extendedThresh (rowThreshVec θ) cell.1.castSucc)
    (extendedThresh (rowThreshVec θ) cell.1.succ)
  let B := Real.toEReal ⁻¹' Ico (extendedThresh (colThreshVec θ) cell.2.castSucc)
    (extendedThresh (colThreshVec θ) cell.2.succ)
  have hA : MeasurableSet A := measurableSet_Ico.preimage measurable_coe_real_ereal
  have hB : MeasurableSet B := measurableSet_Ico.preimage measurable_coe_real_ereal
  have hm : Measurable fun p : ℝ × ℝ ↦ bivariateStdGaussianPDFReal (θ .corr) p.1 p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDFReal (θ .corr) p.1 p.2) = fun p ↦
        gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1
          ((p.2 - θ .corr * p.1) / Real.sqrt (1 - θ .corr ^ 2)) / Real.sqrt (1 - θ .corr ^ 2) from
      funext fun p ↦ bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hθ.1 p.1 p.2]
    exact (((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDFReal 0 1).comp
        ((measurable_snd.sub (measurable_fst.const_mul _)).div_const _))).div_const _
  have hint : Integrable (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDFReal (θ .corr) p.1 p.2) volume :=
    integrable_of_eq_withDensity (bivariateStdGaussian_eq_withDensity_of_mem_Ioo hθ.1)
      hm.aemeasurable (ae_of_all _ fun p ↦ bivariateStdGaussianPDFReal_nonneg _ p.1 p.2)
  have hmass : (bivariateStdGaussian (θ .corr)).real (A ×ˢ B) =
      ∫ p in A ×ˢ B, bivariateStdGaussianPDFReal (θ .corr) p.1 p.2 := by
    rw [bivariateStdGaussian_eq_withDensity_of_mem_Ioo hθ.1]
    exact measureReal_withDensity_ofReal
      (ae_of_all _ fun p ↦ bivariateStdGaussianPDFReal_nonneg _ p.1 p.2) (hA.prod hB)
      hm.aemeasurable.restrict
  rw [Measure.volume_eq_prod] at hint
  rw [polychoricProb_eq_measureReal_Ico hθ, hmass, Measure.volume_eq_prod,
    setIntegral_prod _ hint.integrableOn]

theorem polychoricProb_pos {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    0 < polychoricProb θ cell := by
  rw [polychoricProb_eq_measureReal_Ico hθ]
  exact bivariateStdGaussian_preimage_Ico_pos hθ.1
    (strictMono_extendedThresh (by have := cell.1.isLt; omega) hθ.2.1 Fin.castSucc_lt_succ)
    (strictMono_extendedThresh (by have := cell.2.isLt; omega) hθ.2.2 Fin.castSucc_lt_succ)

private lemma sum_fin_succ_sub_castSucc :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℝ), ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, _ => by simp [Fin.last]
  | n + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_succ_sub_castSucc n (fun i ↦ g i.castSucc)
      simp_rw [show ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
      rw [ih, show (0 : Fin (n + 1)).castSucc = 0 from Fin.ext rfl,
        show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]; ring

private lemma sum_filter_le_fin {n : ℕ} (m : ℕ) (hm : m < n) (f : Fin n → ℝ) :
    (∑ k : Fin n with k.val ≤ m, f k) = ∑ j : Fin (m + 1), f ⟨j.val, by omega⟩ :=
  (Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ (⟨j.val, by omega⟩ : Fin n))
    (fun _ _ ↦ by simp; omega) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.val, by simp at hk; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

theorem sum_col_polychoricProb {K_X K_Y : ℕ} [NeZero K_Y] (θ : PolychoricParam K_X K_Y)
    (x : Fin K_X) : ∑ y : Fin K_Y, polychoricProb θ (x, y) =
      bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) x.succ) ⊤ -
        bivariateStdGaussianCdfEReal (θ .corr)
          (extendedThresh (rowThreshVec θ) x.castSucc) ⊤ := by
  let g (q : Fin (K_Y + 1)) : ℝ :=
    bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) x.succ)
        (extendedThresh (colThreshVec θ) q) -
      bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) x.castSucc)
        (extendedThresh (colThreshVec θ) q)
  simp_rw [show ∀ y : Fin K_Y, polychoricProb θ (x, y) = g y.succ - g y.castSucc from
    fun _ ↦ by dsimp only [g]; rw [polychoricProb_def]; ring, sum_fin_succ_sub_castSucc K_Y g]
  dsimp only [g]; rw [extendedThresh_last (NeZero.pos K_Y), extendedThresh_zero,
    bivariateStdGaussianCdfEReal_bot_right, bivariateStdGaussianCdfEReal_bot_right]; ring

theorem sum_row_polychoricProb {K_X K_Y : ℕ} [NeZero K_X] (θ : PolychoricParam K_X K_Y)
    (y : Fin K_Y) : ∑ x : Fin K_X, polychoricProb θ (x, y) =
      bivariateStdGaussianCdfEReal (θ .corr) ⊤ (extendedThresh (colThreshVec θ) y.succ) -
        bivariateStdGaussianCdfEReal (θ .corr) ⊤
          (extendedThresh (colThreshVec θ) y.castSucc) := by
  let g (p : Fin (K_X + 1)) : ℝ :=
    bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) p)
        (extendedThresh (colThreshVec θ) y.succ) -
      bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) p)
        (extendedThresh (colThreshVec θ) y.castSucc)
  simp_rw [show ∀ x : Fin K_X, polychoricProb θ (x, y) = g x.succ - g x.castSucc from
    fun _ ↦ by dsimp only [g]; rw [polychoricProb_def]; ring, sum_fin_succ_sub_castSucc K_X g]
  dsimp only [g]; rw [extendedThresh_last (NeZero.pos K_X), extendedThresh_zero,
    bivariateStdGaussianCdfEReal_bot_left, bivariateStdGaussianCdfEReal_bot_left]; ring

@[simp] theorem sum_polychoricProb {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (θ : PolychoricParam K_X K_Y) : ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_col_polychoricProb θ]
  rw [sum_fin_succ_sub_castSucc K_X
    (fun p ↦ bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) p) ⊤),
    extendedThresh_last (NeZero.pos K_X), extendedThresh_zero,
    bivariateStdGaussianCdfEReal_top_top, bivariateStdGaussianCdfEReal_bot_left, sub_zero]

theorem sum_le_row_polychoricProb {K_X K_Y : ℕ} [NeZero K_Y] (θ : PolychoricParam K_X K_Y)
    (x : Fin (K_X - 1)) :
    (∑ k : Fin K_X with k.val ≤ x.val, ∑ y : Fin K_Y, polychoricProb θ (k, y)) =
      cdf (gaussianReal 0 1) (θ (.rowThresh x)) := by
  simp_rw [sum_col_polychoricProb θ]; rw [sum_filter_le_fin x.val (by omega)]
  let g (p : Fin (x.val + 2)) : ℝ :=
    bivariateStdGaussianCdfEReal (θ .corr) (extendedThresh (rowThreshVec θ) ⟨p.val, by omega⟩) ⊤
  change (∑ j : Fin (x.val + 1), (g j.succ - g j.castSucc)) = _
  rw [sum_fin_succ_sub_castSucc (x.val + 1) g]; dsimp only [g, Fin.last]
  rw [show (⟨(0 : Fin (x.val + 2)).val, by omega⟩ : Fin (K_X + 1)) = 0 from Fin.ext (by simp),
    extendedThresh_zero, bivariateStdGaussianCdfEReal_bot_left, sub_zero,
    extendedThresh_succ_cast, bivariateStdGaussianCdfEReal_coe_top, rowThreshVec_apply]

theorem sum_le_col_polychoricProb {K_X K_Y : ℕ} [NeZero K_X] {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Icc (-1 : ℝ) 1) (y : Fin (K_Y - 1)) :
    (∑ k : Fin K_Y with k.val ≤ y.val, ∑ x : Fin K_X, polychoricProb θ (x, k)) =
      cdf (gaussianReal 0 1) (θ (.colThresh y)) := by
  simp_rw [sum_row_polychoricProb θ]; rw [sum_filter_le_fin y.val (by omega)]
  let g (q : Fin (y.val + 2)) : ℝ :=
    bivariateStdGaussianCdfEReal (θ .corr) ⊤ (extendedThresh (colThreshVec θ) ⟨q.val, by omega⟩)
  change (∑ j : Fin (y.val + 1), (g j.succ - g j.castSucc)) = _
  rw [sum_fin_succ_sub_castSucc (y.val + 1) g]; dsimp only [g, Fin.last]
  rw [show (⟨(0 : Fin (y.val + 2)).val, by omega⟩ : Fin (K_Y + 1)) = 0 from Fin.ext (by simp),
    extendedThresh_zero, bivariateStdGaussianCdfEReal_bot_right, sub_zero,
    extendedThresh_succ_cast, bivariateStdGaussianCdfEReal_top_coe hρ, colThreshVec_apply]

theorem polychoricProb_le_one {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    polychoricProb θ cell ≤ 1 := by
  have : NeZero K_X := ⟨by have := cell.1.isLt; omega⟩
  have : NeZero K_Y := ⟨by have := cell.2.isLt; omega⟩
  exact sum_polychoricProb θ ▸ Finset.single_le_sum (fun c _ ↦ (polychoricProb_pos hθ c).le)
    (Finset.mem_univ cell)

theorem polychoricProb_lt_one {K_X K_Y : ℕ} (hK : 2 ≤ K_X ∨ 2 ≤ K_Y)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProb θ cell < 1 := by
  have : NeZero K_X := ⟨by have := cell.1.isLt; omega⟩
  have : NeZero K_Y := ⟨by have := cell.2.isLt; omega⟩
  have : Nontrivial (Fin K_X × Fin K_Y) := Fintype.one_lt_card_iff_nontrivial.mp <| by
    have := cell.1.isLt; have := cell.2.isLt
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rcases hK with h | h <;> nlinarith
  obtain ⟨cell', hne⟩ := exists_ne cell
  have hpair : polychoricProb θ cell + polychoricProb θ cell' ≤ 1 := by
    rw [← sum_polychoricProb θ, ← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun c _ _ ↦ (polychoricProb_pos hθ c).le
  linarith [polychoricProb_pos hθ cell']

theorem continuousOn_polychoricProb {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦ polychoricProb θ cell)
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
  have hX : 1 ≤ K_X := by have := cell.1.isLt; omega
  have hY : 1 ≤ K_Y := by have := cell.2.isLt; omega
  have hcorner (p : Fin (K_X + 1)) (q : Fin (K_Y + 1)) : ContinuousOn
      (fun θ : PolychoricParam K_X K_Y ↦ bivariateStdGaussianCdfEReal (θ .corr)
        (extendedThresh (rowThreshVec θ) p) (extendedThresh (colThreshVec θ) q))
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
    by_cases hp0 : p.val = 0
    · simp_rw [show p = 0 from Fin.ext hp0, extendedThresh_zero,
        bivariateStdGaussianCdfEReal_bot_left]; exact continuousOn_const
    by_cases hq0 : q.val = 0
    · simp_rw [show q = 0 from Fin.ext hq0, extendedThresh_zero,
        bivariateStdGaussianCdfEReal_bot_right]; exact continuousOn_const
    by_cases hpK : p.val < K_X
    · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK]
      by_cases hqK : q.val < K_Y
      · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK,
          bivariateStdGaussianCdfEReal_coe_coe]
        let coords : PolychoricParam K_X K_Y → ℝ × ℝ × ℝ := fun θ ↦
          (θ .corr, rowThreshVec θ ⟨p.val - 1, by omega⟩, colThreshVec θ ⟨q.val - 1, by omega⟩)
        have hcoords : Continuous coords :=
          (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr).prodMk
            ((PiLp.continuous_apply 2 _ (PolychoricParamIdx.rowThresh _)).prodMk
              (PiLp.continuous_apply 2 _ (PolychoricParamIdx.colThresh _)))
        exact ContinuousOn.comp contDiffOn_bivariateStdGaussianCdf.continuousOn
          hcoords.continuousOn fun _ h ↦ h
      · simp_rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
          extendedThresh_last hY, bivariateStdGaussianCdfEReal_coe_top]
        exact ((contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous.comp
          (PiLp.continuous_apply 2 _ (PolychoricParamIdx.rowThresh _))).continuousOn
    · simp_rw [show p = Fin.last K_X from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last hX]
      by_cases hqK : q.val < K_Y
      · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK]
        exact (((contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous.comp
          (PiLp.continuous_apply 2 _
            (PolychoricParamIdx.colThresh _))).continuousOn).congr fun _ hθ ↦
            bivariateStdGaussianCdfEReal_top_coe (Ioo_subset_Icc_self hθ) _
      · simp_rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
          extendedThresh_last hY, bivariateStdGaussianCdfEReal_top_top]; exact continuousOn_const
  simp_rw [polychoricProb_def]
  exact (((hcorner _ _).sub (hcorner _ _)).sub (hcorner _ _)).add (hcorner _ _)

theorem polychoricProb_zero_zero {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    (θ : PolychoricParam K_X K_Y) : polychoricProb θ (⟨0, by omega⟩, ⟨0, by omega⟩) =
      bivariateStdGaussianCdf (θ .corr) (θ (.rowThresh ⟨0, by omega⟩))
        (θ (.colThresh ⟨0, by omega⟩)) := by
  rw [polychoricProb_def, show (⟨0, by omega⟩ : Fin K_X).castSucc = 0 from rfl,
    show (⟨0, by omega⟩ : Fin K_Y).castSucc = 0 from rfl,
    show (⟨0, by omega⟩ : Fin K_X).succ = ⟨(⟨0, by omega⟩ : Fin (K_X - 1)).val + 1, by omega⟩
      from rfl,
    show (⟨0, by omega⟩ : Fin K_Y).succ = ⟨(⟨0, by omega⟩ : Fin (K_Y - 1)).val + 1, by omega⟩
      from rfl,
    extendedThresh_zero, extendedThresh_zero, extendedThresh_succ_cast, extendedThresh_succ_cast]
  simp

theorem polychoricProb_injective {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y) :
    InjOn (polychoricProb (K_X := K_X) (K_Y := K_Y)) (polychoricParamSet K_X K_Y) := by
  have : NeZero K_X := ⟨by omega⟩; have : NeZero K_Y := ⟨by omega⟩
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hrow (i : Fin (K_X - 1)) : θ₁ (.rowThresh i) = θ₂ (.rowThresh i) :=
    (strictMono_cdf_gaussianReal 0 one_ne_zero).injective <| by
      rw [← sum_le_row_polychoricProb θ₁ i, ← sum_le_row_polychoricProb θ₂ i, heq]
  have hcol (j : Fin (K_Y - 1)) : θ₁ (.colThresh j) = θ₂ (.colThresh j) :=
    (strictMono_cdf_gaussianReal 0 one_ne_zero).injective <| by
      rw [← sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ₁.1) j,
        ← sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ₂.1) j, heq]
  have h00 := congrFun heq (⟨0, by omega⟩, ⟨0, by omega⟩)
  rw [polychoricProb_zero_zero hX hY, polychoricProb_zero_zero hX hY, hrow _, hcol _] at h00
  ext idx; cases idx with
  | corr => exact (strictMonoOn_bivariateStdGaussianCdf_corr _ _).injOn hθ₁.1 hθ₂.1 h00
  | rowThresh i => exact hrow i | colThresh j => exact hcol j

theorem existsUnique_tetrachoric_of_pos_sum_eq_one {q : Fin 2 × Fin 2 → ℝ}
    (hq_pos : ∀ cell, 0 < q cell) (hq_sum : ∑ cell : Fin 2 × Fin 2, q cell = 1) :
    ∃! θ : PolychoricParam 2 2, θ ∈ polychoricParamSet 2 2 ∧ polychoricProb θ = q := by
  have hsum4 : q (0, 0) + q (0, 1) + q (1, 0) + q (1, 1) = 1 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hq_sum
  let pX := q (0, 0) + q (0, 1); let pY := q (0, 0) + q (1, 0)
  have hpX : pX ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [pX]; linarith [hq_pos (0, 0), hq_pos (0, 1)],
    by dsimp [pX]; linarith [hq_pos (1, 0), hq_pos (1, 1)]⟩
  have hpY : pY ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [pY]; linarith [hq_pos (0, 0), hq_pos (1, 0)],
    by dsimp [pY]; linarith [hq_pos (0, 1), hq_pos (1, 1)]⟩
  have hcont := (contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
  let a₀ := (gaussianReal 0 1).quantile pX; let b₀ := (gaussianReal 0 1).quantile pY
  have ha₀ : cdf (gaussianReal 0 1) a₀ = pX := Measure.cdf_quantile _ hcont hpX.1 hpX.2
  have hb₀ : cdf (gaussianReal 0 1) b₀ = pY := Measure.cdf_quantile _ hcont hpY.1 hpY.2
  obtain ⟨ρ, hρ, hρ_eq⟩ := intermediate_value_Ioo (a := (-1 : ℝ)) (b := 1) (by norm_num)
    (continuousOn_bivariateStdGaussianCdf_corr a₀ b₀)
    ⟨by rw [bivariateStdGaussianCdf_neg_one, ha₀, hb₀]
        exact max_lt (hq_pos (0, 0)) (by dsimp [pX, pY]; linarith [hq_pos (1, 1)]),
     by rw [bivariateStdGaussianCdf_one, ha₀, hb₀]
        exact lt_min (by dsimp [pX]; linarith [hq_pos (0, 1)])
          (by dsimp [pY]; linarith [hq_pos (1, 0)])⟩
  let θ₀ : PolychoricParam 2 2 := mkPolychoricParam ρ (fun _ ↦ a₀) (fun _ ↦ b₀)
  have hθ₀_mem : θ₀ ∈ polychoricParamSet 2 2 :=
    ⟨hρ, fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega)⟩
  have hθ₀_prob : polychoricProb θ₀ = q := by
    have h00 : polychoricProb θ₀ (0, 0) = q (0, 0) := by
      simpa [θ₀] using (polychoricProb_zero_zero (by norm_num) (by norm_num) θ₀).trans hρ_eq
    have hr0 : polychoricProb θ₀ (0, 0) + polychoricProb θ₀ (0, 1) = pX := by
      have h := (sum_le_row_polychoricProb θ₀ 0).trans ha₀
      rw [Finset.sum_filter, Fin.sum_univ_two] at h; simpa [Fin.sum_univ_two] using h
    have hc0 : polychoricProb θ₀ (0, 0) + polychoricProb θ₀ (1, 0) = pY := by
      have h := (sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ₀_mem.1) 0).trans hb₀
      rw [Finset.sum_filter, Fin.sum_univ_two] at h; simpa [Fin.sum_univ_two] using h
    have htot : polychoricProb θ₀ (0, 0) + polychoricProb θ₀ (0, 1) +
        polychoricProb θ₀ (1, 0) + polychoricProb θ₀ (1, 1) = 1 := by
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using sum_polychoricProb θ₀
    ext ⟨x, y⟩; dsimp [pX, pY] at hr0 hc0
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> linarith
  exact ⟨θ₀, ⟨hθ₀_mem, hθ₀_prob⟩, fun θ' ⟨hθ'_mem, hθ'_prob⟩ ↦
    polychoricProb_injective (by norm_num) (by norm_num) hθ'_mem hθ₀_mem
      (hθ'_prob.trans hθ₀_prob.symm)⟩

/-! ### 4. Empirical frequencies, maximum likelihood, and two-step estimators -/

/-- Observed count `N_{xy}` of sample observations falling in `cell = (x, y)`. -/
def empiricalCellCount {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ sample i = cell).card
theorem empiricalCellCount_def {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : empiricalCellCount sample cell =
      (Finset.univ.filter fun i : Fin N ↦ sample i = cell).card := by rfl
@[simp] theorem sum_empiricalCellCount {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y) :
    ∑ cell : Fin K_X × Fin K_Y, empiricalCellCount sample cell = N := by
  simp_rw [empiricalCellCount_def]; simpa using (Finset.card_eq_sum_card_fiberwise (f := sample)
    (s := (Finset.univ : Finset (Fin N))) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Observed empirical relative frequency `f̂(x, y) = N_{xy} / N` of `cell = (x, y)`. -/
noncomputable def empiricalFreq {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : ℝ := (empiricalCellCount sample cell : ℝ) / (N : ℝ)
theorem empiricalFreq_def {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) :
    empiricalFreq sample cell = (empiricalCellCount sample cell : ℝ) / (N : ℝ) := by rfl
theorem empiricalFreq_nonneg {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : 0 ≤ empiricalFreq sample cell := by
  rw [empiricalFreq_def]; positivity
theorem empiricalFreq_le_one {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : empiricalFreq sample cell ≤ 1 := by
  rw [empiricalFreq_def]; rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  exact (div_le_one (Nat.cast_pos.mpr hN)).mpr
    (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
theorem empiricalFreq_eq_inv_mul_sum {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) : empiricalFreq sample cell =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if sample i = cell then (1 : ℝ) else 0 := by
  rw [empiricalFreq_def, div_eq_inv_mul, empiricalCellCount_def, Finset.card_filter]
  push_cast; rfl
theorem sum_empiricalFreq {K_X K_Y N : ℕ} (hN : 1 ≤ N) (sample : Fin N → Fin K_X × Fin K_Y) :
    ∑ cell : Fin K_X × Fin K_Y, empiricalFreq sample cell = 1 := by
  simp_rw [empiricalFreq_def, ← Finset.sum_div]
  rw [show (∑ cell : Fin K_X × Fin K_Y, (empiricalCellCount sample cell : ℝ)) = (N : ℝ) from by
    exact_mod_cast sum_empiricalCellCount sample, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Multinomial log-likelihood `∑_{x,y} N_{xy} log p_{xy}(θ)` of cell counts at `θ`. -/
noncomputable def polychoricLogLikelihood {K_X K_Y : ℕ} (counts : Fin K_X × Fin K_Y → ℕ)
    (θ : PolychoricParam K_X K_Y) : ℝ :=
  ∑ cell : Fin K_X × Fin K_Y, (counts cell : ℝ) * Real.log (polychoricProb θ cell)
theorem polychoricLogLikelihood_def {K_X K_Y : ℕ} (counts : Fin K_X × Fin K_Y → ℕ)
    (θ : PolychoricParam K_X K_Y) : polychoricLogLikelihood counts θ =
      ∑ cell : Fin K_X × Fin K_Y, (counts cell : ℝ) * Real.log (polychoricProb θ cell) := by rfl

/-- Minimum-discrepancy loss `L_c(θ, f) = tableDiscrepancyLoss c (polychoricProb θ) f`. -/
noncomputable def polychoricLoss {K_X K_Y : ℕ} (c : ℝ≥0∞) (θ : PolychoricParam K_X K_Y)
    (f : Fin K_X × Fin K_Y → ℝ) : ℝ := tableDiscrepancyLoss c (polychoricProb θ) f
theorem polychoricLoss_def {K_X K_Y : ℕ} (c : ℝ≥0∞) (θ : PolychoricParam K_X K_Y)
    (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricLoss c θ f = tableDiscrepancyLoss c (polychoricProb θ) f := by rfl

theorem isMinOn_polychoricLoss_top_iff_isMaxOn_polychoricLogLikelihood {K_X K_Y N : ℕ}
    (hN : 1 ≤ N) (sample : Fin N → Fin K_X × Fin K_Y) {S : Set (PolychoricParam K_X K_Y)}
    (hS : S ⊆ polychoricParamSet K_X K_Y) {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ S) :
    IsMinOn (fun θ ↦ polychoricLoss ⊤ θ (empiricalFreq sample)) S θ₀ ↔
      IsMaxOn (polychoricLogLikelihood (empiricalCellCount sample)) S θ₀ := by
  have hfreq : empiricalFreq sample = fun cell ↦ (empiricalCellCount sample cell : ℝ) /
      ∑ c : Fin K_X × Fin K_Y, (empiricalCellCount sample c : ℝ) := by
    ext cell; rw [empiricalFreq_def]; congr 1; exact_mod_cast (sum_empiricalCellCount sample).symm
  have himg := isMinOn_tableDiscrepancyLoss_top_iff_isMaxOn_logLikelihood
    (by rintro _ ⟨θ, hθ, rfl⟩ c; exact polychoricProb_pos (hS hθ) c)
    (mem_image_of_mem polychoricProb hθ₀) (empiricalCellCount sample)
    (by rwa [sum_empiricalCellCount])
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, eventually_principal,
    forall_mem_image] at himg ⊢
  simpa only [polychoricLoss_def, polychoricLogLikelihood_def, hfreq] using himg

/-- First-step sample quantile estimator of the `x`-th row threshold. -/
noncomputable def twoStepRowThresh {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (x : Fin (K_X - 1)) : ℝ := (gaussianReal 0 1).quantile
  (∑ k : Fin K_X with k.val ≤ x.val, ∑ y : Fin K_Y, empiricalFreq sample (k, y))
theorem twoStepRowThresh_def {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (x : Fin (K_X - 1)) : twoStepRowThresh sample x = (gaussianReal 0 1).quantile
      (∑ k : Fin K_X with k.val ≤ x.val, ∑ y : Fin K_Y, empiricalFreq sample (k, y)) := by rfl

/-- First-step sample quantile estimator of the `y`-th column threshold. -/
noncomputable def twoStepColThresh {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (y : Fin (K_Y - 1)) : ℝ := (gaussianReal 0 1).quantile
  (∑ k : Fin K_Y with k.val ≤ y.val, ∑ x : Fin K_X, empiricalFreq sample (x, k))
theorem twoStepColThresh_def {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (y : Fin (K_Y - 1)) : twoStepColThresh sample y = (gaussianReal 0 1).quantile
      (∑ k : Fin K_Y with k.val ≤ y.val, ∑ x : Fin K_X, empiricalFreq sample (x, k)) := by rfl

private lemma quantile_cdf_gaussianReal_zero_one (t : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) t) = t :=
  Measure.quantile_cdf (gaussianReal 0 1)
    ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    ⟨cdf_gaussianReal_pos 0 one_ne_zero t, cdf_gaussianReal_lt_one 0 one_ne_zero t⟩

theorem quantile_sum_le_row_polychoricProb {K_X K_Y : ℕ} [NeZero K_Y]
    (θ_star : PolychoricParam K_X K_Y) (x : Fin (K_X - 1)) : (gaussianReal 0 1).quantile
      (∑ k : Fin K_X with k.val ≤ x.val, ∑ y : Fin K_Y, polychoricProb θ_star (k, y)) =
        θ_star (.rowThresh x) := by
  rw [sum_le_row_polychoricProb, quantile_cdf_gaussianReal_zero_one]

theorem quantile_sum_le_col_polychoricProb {K_X K_Y : ℕ} [NeZero K_X]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    (y : Fin (K_Y - 1)) : (gaussianReal 0 1).quantile
      (∑ k : Fin K_Y with k.val ≤ y.val, ∑ x : Fin K_X, polychoricProb θ_star (x, k)) =
        θ_star (.colThresh y) := by
  rw [sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ.1), quantile_cdf_gaussianReal_zero_one]

/-! ### 5. Huber partial misspecification, distributional misspecification, and Fisher consistency
-/

/-- Huber-contaminated latent measure `(1 - ε) N₂(0, Σ(ρ_star)) + ε H` on `ℝ × ℝ`. -/
noncomputable def contaminatedLatentMeasure (ρ_star ε : ℝ) (H : Measure (ℝ × ℝ)) :
    Measure (ℝ × ℝ) := ENNReal.ofReal (1 - ε) • bivariateStdGaussian ρ_star + ENNReal.ofReal ε • H
theorem contaminatedLatentMeasure_def (ρ_star ε : ℝ) (H : Measure (ℝ × ℝ)) :
    contaminatedLatentMeasure ρ_star ε H =
      ENNReal.ofReal (1 - ε) • bivariateStdGaussian ρ_star + ENNReal.ofReal ε • H := by rfl
@[simp] theorem contaminatedLatentMeasure_zero_eps (ρ_star : ℝ) (H : Measure (ℝ × ℝ)) :
    contaminatedLatentMeasure ρ_star 0 H = bivariateStdGaussian ρ_star := by
  simp [contaminatedLatentMeasure]

theorem isProbabilityMeasure_contaminatedLatentMeasure {ρ_star ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] :
    IsProbabilityMeasure (contaminatedLatentMeasure ρ_star ε H) := ⟨by
  simp only [contaminatedLatentMeasure_def, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1, sub_add_cancel, ENNReal.ofReal_one]⟩

theorem contaminatedLatentMeasure_mem_contaminationNeighborhood {ρ_star ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] :
    contaminatedLatentMeasure ρ_star ε H ∈
      ProbabilityTheory.contaminationNeighborhood ε (bivariateStdGaussian ρ_star) :=
  mem_contaminationNeighborhood_iff.mpr
    ⟨isProbabilityMeasure_contaminatedLatentMeasure hε H, H, inferInstance, rfl⟩

/-- Joint cumulative distribution function `G_ε(u, v)` of `contaminatedLatentMeasure`. -/
noncomputable def contaminatedLatentCdf (ρ_star ε : ℝ) (H : Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  jointCdf (contaminatedLatentMeasure ρ_star ε H) u v
theorem contaminatedLatentCdf_def (ρ_star ε : ℝ) (H : Measure (ℝ × ℝ)) (u v : ℝ) :
    contaminatedLatentCdf ρ_star ε H u v =
      jointCdf (contaminatedLatentMeasure ρ_star ε H) u v := by rfl
theorem contaminatedLatentCdf_eq {ρ_star ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] (u v : ℝ) :
    contaminatedLatentCdf ρ_star ε H u v =
      (1 - ε) * bivariateStdGaussianCdf ρ_star u v + ε * jointCdf H u v := by
  rw [contaminatedLatentCdf_def, jointCdf_def, jointCdf_def, bivariateStdGaussianCdf_def,
    jointCdf_def, Measure.real, contaminatedLatentMeasure_def, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2),
    ENNReal.toReal_ofReal hε.1]; rfl

/-- Contaminated ordinal response probability with general contamination thresholds. -/
noncomputable def contaminatedCellProbGen {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y)
    (ε : ℝ) (H : Measure (ℝ × ℝ)) (a_eps : Fin (K_X - 1) → ℝ) (b_eps : Fin (K_Y - 1) → ℝ)
    (cell : Fin K_X × Fin K_Y) : ℝ :=
  (1 - ε) * polychoricProb θ_star cell + ε * H.real
    ((Real.toEReal ⁻¹' Ico (extendedThresh a_eps cell.1.castSucc)
        (extendedThresh a_eps cell.1.succ)) ×ˢ
      (Real.toEReal ⁻¹' Ico (extendedThresh b_eps cell.2.castSucc)
        (extendedThresh b_eps cell.2.succ)))
theorem contaminatedCellProbGen_def {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y)
    (ε : ℝ) (H : Measure (ℝ × ℝ)) (a_eps : Fin (K_X - 1) → ℝ) (b_eps : Fin (K_Y - 1) → ℝ)
    (cell : Fin K_X × Fin K_Y) : contaminatedCellProbGen θ_star ε H a_eps b_eps cell =
      (1 - ε) * polychoricProb θ_star cell + ε * H.real
        ((Real.toEReal ⁻¹' Ico (extendedThresh a_eps cell.1.castSucc)
            (extendedThresh a_eps cell.1.succ)) ×ˢ
          (Real.toEReal ⁻¹' Ico (extendedThresh b_eps cell.2.castSucc)
            (extendedThresh b_eps cell.2.succ))) := by rfl

/-- Contaminated ordinal response probability `f_ε` under the thresholds of `θ_star`. -/
noncomputable def contaminatedCellProb {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y)
    (ε : ℝ) (H : Measure (ℝ × ℝ)) (cell : Fin K_X × Fin K_Y) : ℝ :=
  contaminatedCellProbGen θ_star ε H (rowThreshVec θ_star) (colThreshVec θ_star) cell
theorem contaminatedCellProb_def {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y) (ε : ℝ)
    (H : Measure (ℝ × ℝ)) (cell : Fin K_X × Fin K_Y) : contaminatedCellProb θ_star ε H cell =
      contaminatedCellProbGen θ_star ε H (rowThreshVec θ_star) (colThreshVec θ_star) cell := by
  rfl
@[simp] theorem contaminatedCellProb_zero_eps {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y)
    (H : Measure (ℝ × ℝ)) : contaminatedCellProb θ_star 0 H = polychoricProb θ_star := by
  ext cell; simp [contaminatedCellProb, contaminatedCellProbGen]
theorem contaminatedCellProb_nonneg {K_X K_Y : ℕ} {θ_star : PolychoricParam K_X K_Y}
    (hθ : θ_star ∈ polychoricParamSet K_X K_Y) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (H : Measure (ℝ × ℝ)) (cell : Fin K_X × Fin K_Y) : 0 ≤ contaminatedCellProb θ_star ε H cell :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (polychoricProb_pos hθ cell).le)
    (mul_nonneg hε.1 measureReal_nonneg)
theorem contaminatedCellProb_pos {K_X K_Y : ℕ} {θ_star : PolychoricParam K_X K_Y}
    (hθ : θ_star ∈ polychoricParamSet K_X K_Y) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1)
    (H : Measure (ℝ × ℝ)) (cell : Fin K_X × Fin K_Y) : 0 < contaminatedCellProb θ_star ε H cell :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hε.2) (polychoricProb_pos hθ cell))
    (mul_nonneg hε.1 measureReal_nonneg)

@[simp] theorem sum_contaminatedCellProb {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    (ε : ℝ) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] :
    ∑ cell : Fin K_X × Fin K_Y, contaminatedCellProb θ_star ε H cell = 1 := by
  let f := bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star)
  have hf : Measurable f := measurable_bivariateDiscretize _ _
  have : IsProbabilityMeasure (H.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hrect (c : Fin K_X × Fin K_Y) :
      H.real (cellRect (rowThreshVec θ_star) (colThreshVec θ_star) c) = (H.map f).real {c} := by
    dsimp only [cellRect]
    rw [← bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
        (b := colThreshVec θ_star) hθ.2.1 hθ.2.2,
      Measure.real, Measure.real, Measure.map_apply hf (measurableSet_singleton c)]
  simp_rw [contaminatedCellProb_def, contaminatedCellProbGen_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_polychoricProb]
  change (1 - ε) * 1 +
    ε * ∑ c, H.real (cellRect (rowThreshVec θ_star) (colThreshVec θ_star) c) = 1
  simp_rw [hrect]
  rw [(measureReal_biUnion_finset (μ := H.map f) (s := Finset.univ) (f := fun c ↦ {c})
    (fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne) (fun c _ ↦ measurableSet_singleton c)).symm,
    show (⋃ c ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y)), ({c} : Set _)) = univ by ext; simp,
    probReal_univ]; ring

theorem measureReal_bivariateDiscretize_contaminatedLatentMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ η : Ω → ℝ} {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    (hXY : HasLaw (fun ω ↦ (ξ ω, η ω)) (contaminatedLatentMeasure (θ_star .corr) ε H) P)
    (cell : Fin K_X × Fin K_Y) : P.real
      {ω | bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ ω, η ω) = cell} =
        contaminatedCellProb θ_star ε H cell := by
  let S := bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) ⁻¹' {cell}
  have hS : MeasurableSet S := (measurable_bivariateDiscretize _ _) (measurableSet_singleton cell)
  rw [show {ω | bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ ω, η ω) =
      cell} = (fun ω ↦ (ξ ω, η ω)) ⁻¹' S from rfl, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hXY.aemeasurable hS, hXY.map_eq,
    contaminatedLatentMeasure_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2),
    ENNReal.toReal_ofReal hε.1, ← measureReal_def, ← measureReal_def]
  dsimp only [S]; rw [bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
    (b := colThreshVec θ_star) hθ.2.1 hθ.2.2, ← polychoricProb_eq_measureReal_Ico hθ,
    contaminatedCellProb_def, contaminatedCellProbGen_def]

private def cellRep {K : ℕ} (a : Fin (K - 1) → ℝ) (x : Fin K) : ℝ :=
  if hK : K ≤ 1 then 0
  else if hx0 : x.val = 0 then a ⟨0, by omega⟩ - 1 else a ⟨x.val - 1, by omega⟩

private lemma ordinalDiscretize_cellRep {K : ℕ} [NeZero K] {a : Fin (K - 1) → ℝ}
    (ha : StrictMono a) (x : Fin K) : ordinalDiscretize a (cellRep a x) = x := by
  have hKpos := NeZero.pos K; rw [ordinalDiscretize_eq_iff ha, mem_Ico]
  by_cases hK : K ≤ 1
  · have hx0 : x.val = 0 := by omega
    rw [show x.castSucc = 0 from Fin.ext hx0, extendedThresh_zero,
      show x.succ = Fin.last K from Fin.ext (by simp [Fin.last]; omega),
      extendedThresh_last hKpos]; exact ⟨bot_le, EReal.coe_lt_top _⟩
  · by_cases hx0 : x.val = 0
    · let i0 : Fin (K - 1) := ⟨0, by omega⟩
      rw [show cellRep a x = a i0 - 1 by simp [cellRep, hK, hx0, i0],
        show x.castSucc = 0 from Fin.ext hx0, extendedThresh_zero,
        show x.succ = ⟨i0.val + 1, by omega⟩ from Fin.ext (by simp [i0, hx0]),
        extendedThresh_succ_cast, EReal.coe_lt_coe_iff]; exact ⟨bot_le, by linarith⟩
    · rw [show cellRep a x = a ⟨x.val - 1, by omega⟩ by simp [cellRep, hK, hx0],
        extendedThresh_coe_of_pos_lt a (by change 0 < x.val; omega) x.isLt]
      refine ⟨le_rfl, ?_⟩; by_cases hx1 : x.val + 1 < K
      · rw [extendedThresh_coe_of_pos_lt a (by simp) (by simpa using hx1), EReal.coe_lt_coe_iff]
        exact ha (by simp only [Fin.lt_def, Fin.val_succ]; omega)
      · rw [show x.succ = Fin.last K from Fin.ext (by simp [Fin.last]; omega),
          extendedThresh_last hKpos]; exact EReal.coe_lt_top _

private def rep2D {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y) (c : Fin K_X × Fin K_Y) :
    ℝ × ℝ := (cellRep (rowThreshVec θ_star) c.1, cellRep (colThreshVec θ_star) c.2)

private lemma bivariateDiscretize_rep2D {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    (c : Fin K_X × Fin K_Y) :
    bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (rep2D θ_star c) = c :=
  Prod.ext (ordinalDiscretize_cellRep hθ.2.1 c.1) (ordinalDiscretize_cellRep hθ.2.2 c.2)

theorem exists_contamination_same_thresholds {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    (H' : Measure (ℝ × ℝ)) [IsProbabilityMeasure H'] {a'_eps : Fin (K_X - 1) → ℝ}
    {b'_eps : Fin (K_Y - 1) → ℝ} (ha' : Monotone a'_eps) (hb' : Monotone b'_eps) :
    ∃ H : Measure (ℝ × ℝ), IsProbabilityMeasure H ∧
      (∀ cell : Fin K_X × Fin K_Y,
        H ((Real.toEReal ⁻¹' Ico (extendedThresh (rowThreshVec θ_star) cell.1.castSucc)
              (extendedThresh (rowThreshVec θ_star) cell.1.succ)) ×ˢ
            (Real.toEReal ⁻¹' Ico (extendedThresh (colThreshVec θ_star) cell.2.castSucc)
              (extendedThresh (colThreshVec θ_star) cell.2.succ))) =
          H' ((Real.toEReal ⁻¹' Ico (extendedThresh a'_eps cell.1.castSucc)
              (extendedThresh a'_eps cell.1.succ)) ×ˢ
            (Real.toEReal ⁻¹' Ico (extendedThresh b'_eps cell.2.castSucc)
              (extendedThresh b'_eps cell.2.succ)))) ∧
      ∀ ε : ℝ, contaminatedCellProbGen θ_star ε H' a'_eps b'_eps =
        contaminatedCellProb θ_star ε H := by
  let g := rep2D θ_star ∘ bivariateDiscretize a'_eps b'_eps
  have hg : Measurable g :=
    (measurable_of_countable (rep2D θ_star)).comp (measurable_bivariateDiscretize a'_eps b'_eps)
  have hcell (cell : Fin K_X × Fin K_Y) :
      (H'.map g) (cellRect (rowThreshVec θ_star) (colThreshVec θ_star) cell) =
        H' (cellRect a'_eps b'_eps cell) := by
    dsimp only [cellRect]
    rw [← bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
        (b := colThreshVec θ_star) hθ.2.1 hθ.2.2,
      ← bivariateDiscretize_preimage_singleton_of_monotone ha' hb',
      Measure.map_apply hg ((measurable_bivariateDiscretize _ _) (measurableSet_singleton cell))]
    congr 1; ext p; simp [g, bivariateDiscretize_rep2D hθ]
  refine ⟨H'.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance,
    hcell, fun ε ↦ funext fun cell ↦ ?_⟩
  simp only [contaminatedCellProb_def, contaminatedCellProbGen_def, measureReal_def]
  exact congrArg _ (congrArg _ (congrArg ENNReal.toReal (hcell cell).symm))

/-- Consequential partial misspecification (`contaminatedCellProb ≠ polychoricProb` for
`ε > 0`). -/
def IsConsequentialContamination {K_X K_Y : ℕ} (θ_star : PolychoricParam K_X K_Y)
    (ε : ℝ) (H : Measure (ℝ × ℝ)) : Prop :=
  0 < ε → contaminatedCellProb θ_star ε H ≠ polychoricProb θ_star
@[simp] theorem isConsequentialContamination_iff {K_X K_Y : ℕ}
    {θ_star : PolychoricParam K_X K_Y} {ε : ℝ} {H : Measure (ℝ × ℝ)} :
    IsConsequentialContamination θ_star ε H ↔
      (0 < ε → contaminatedCellProb θ_star ε H ≠ polychoricProb θ_star) := by rfl

theorem exists_nonconsequential_contamination {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y) :
    ∃ H : Measure (ℝ × ℝ), IsProbabilityMeasure H ∧ H ≠ bivariateStdGaussian (θ_star .corr) ∧
      ∀ ε : ℝ, contaminatedCellProb θ_star ε H = polychoricProb θ_star := by
  let G := bivariateStdGaussian (θ_star .corr)
  let g := rep2D θ_star ∘ bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star)
  have hg : Measurable g :=
    (measurable_of_countable (rep2D θ_star)).comp (measurable_bivariateDiscretize _ _)
  refine ⟨G.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance,
    fun heq ↦ ?_, fun ε ↦ funext fun cell ↦ ?_⟩
  · let S : Set ℝ := range (Prod.fst ∘ rep2D θ_star)
    have hS : S.Finite := finite_range _
    have h1 : (G.map g) (Prod.fst ⁻¹' S) = 1 := by
      rw [Measure.map_apply hg (hS.measurableSet.preimage measurable_fst),
        show g ⁻¹' (Prod.fst ⁻¹' S) = univ by ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, rfl⟩⟩,
        measure_univ]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h0 : G (Prod.fst ⁻¹' S) = 0 := by
      rw [← Measure.map_apply measurable_fst hS.measurableSet, map_fst_bivariateStdGaussian]
      exact hS.measure_zero (gaussianReal 0 1)
    exact zero_ne_one (h0 ▸ heq ▸ h1)
  · rw [contaminatedCellProb_def, contaminatedCellProbGen_def]
    have hrect : (G.map g).real (cellRect (rowThreshVec θ_star) (colThreshVec θ_star) cell) =
        polychoricProb θ_star cell := by
      dsimp only [cellRect]
      rw [polychoricProb_eq_measureReal_Ico hθ,
        ← bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
          (b := colThreshVec θ_star) hθ.2.1 hθ.2.2, Measure.real, Measure.real,
        Measure.map_apply hg
          ((measurable_bivariateDiscretize _ _) (measurableSet_singleton cell))]
      congr 2; ext p; simp [g, bivariateDiscretize_rep2D hθ]
    dsimp only [cellRect] at hrect; rw [hrect]; ring

theorem exists_contaminatedCellProb_ne_polychoricProb {θ_star : PolychoricParam 3 3}
    (hθ_star : θ_star ∈ polychoricParamSet 3 3) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ H : Measure (ℝ × ℝ), IsProbabilityMeasure H ∧
      ∀ θ ∈ polychoricParamSet 3 3, contaminatedCellProb θ_star ε H ≠ polychoricProb θ := by
  classical
  let pair (c₁ c₂ : Fin 3 × Fin 3) : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (rep2D θ_star c₁) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (rep2D θ_star c₂)
  have hprob (c₁ c₂) : IsProbabilityMeasure (pair c₁ c₂) := ⟨by
    simp only [pair, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hf (c₁ c₂ c : Fin 3 × Fin 3) :
      contaminatedCellProb θ_star ε (pair c₁ c₂) c = (1 - ε) * polychoricProb θ_star c +
        ε * ((if c₁ = c then (1 / 2 : ℝ) else 0) + if c₂ = c then 1 / 2 else 0) := by
    let R := bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) ⁻¹' {c}
    have hR : MeasurableSet R := (measurable_bivariateDiscretize _ _) (measurableSet_singleton c)
    have hdir (d : Fin 3 × Fin 3) :
        (ENNReal.ofReal (1 / 2) • Measure.dirac (rep2D θ_star d)) R =
          ENNReal.ofReal (if d = c then (1 / 2 : ℝ) else 0) := by
      rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hR, indicator_apply,
        Pi.one_apply,
        show (rep2D θ_star d ∈ R) ↔ d = c by simp [R, bivariateDiscretize_rep2D hθ_star]]
      split_ifs <;> simp
    rw [contaminatedCellProb_def, contaminatedCellProbGen_def,
      ← bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
        (b := colThreshVec θ_star) hθ_star.2.1 hθ_star.2.2]
    change _ + ε * (pair c₁ c₂).real R = _
    rw [measureReal_def, _root_.add_apply, hdir c₁, hdir c₂,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_ofReal (by positivity)]
  by_contra! h
  obtain ⟨θ₁, hθ₁, heq₁⟩ := h _ (hprob (0, 0) (1, 1))
  obtain ⟨θ₂, hθ₂, heq₂⟩ := h _ (hprob (0, 1) (1, 0))
  have hrow (i : Fin 2) : θ₁ (.rowThresh i) = θ₂ (.rowThresh i) := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).injective
    rw [← sum_le_row_polychoricProb θ₁ i, ← sum_le_row_polychoricProb θ₂ i, ← heq₁, ← heq₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [hf]; fin_cases k <;> simp only [Fin.sum_univ_three] <;> norm_num <;> ring
  have hcol (j : Fin 2) : θ₁ (.colThresh j) = θ₂ (.colThresh j) := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).injective
    rw [← sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ₁.1) j,
      ← sum_le_col_polychoricProb (Ioo_subset_Icc_self hθ₂.1) j, ← heq₁, ← heq₂]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hf]; fin_cases l <;> simp only [Fin.sum_univ_three] <;> norm_num <;> ring
  have hexpand (θ' : PolychoricParam 3 3) :
      polychoricProb θ' (0, 2) = cdf (gaussianReal 0 1) (θ' (.rowThresh 0)) -
        bivariateStdGaussianCdf (θ' .corr) (θ' (.rowThresh 0)) (θ' (.colThresh 1)) := by
    rw [polychoricProb_def, show (0 : Fin 3).castSucc = 0 from rfl,
      show (0 : Fin 3).succ = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl,
      show (2 : Fin 3).castSucc = ⟨(1 : Fin 2).val + 1, by omega⟩ from rfl,
      show (2 : Fin 3).succ = Fin.last 3 from rfl, extendedThresh_zero, extendedThresh_succ_cast,
      extendedThresh_succ_cast, extendedThresh_last (by norm_num)]; simp
  have h02 : polychoricProb θ₁ (0, 2) = polychoricProb θ₂ (0, 2) := by
    rw [← heq₁, ← heq₂, hf, hf]; norm_num
  rw [hexpand θ₁, hexpand θ₂, hrow 0, hcol 1] at h02
  have hcorr : θ₁ .corr = θ₂ .corr :=
    (strictMonoOn_bivariateStdGaussianCdf_corr _ _).injOn hθ₁.1 hθ₂.1 (by dsimp only; linarith)
  have hθ_eq : θ₁ = θ₂ := by
    ext idx; cases idx with
    | corr => exact hcorr | rowThresh i => exact hrow i | colThresh j => exact hcol j
  have h00 : contaminatedCellProb θ_star ε (pair (0, 0) (1, 1)) (0, 0) =
      contaminatedCellProb θ_star ε (pair (0, 1) (1, 0)) (0, 0) := by
    rw [heq₁, heq₂, hθ_eq]
  rw [hf, hf] at h00; norm_num at h00; linarith [hε.1]

/-- Population latent Pearson correlation `ρ_G = Cor_G(ξ, η)` under a latent distribution `G`. -/
noncomputable def latentDistCorr (G : Measure (ℝ × ℝ)) : ℝ := pearsonCorr Prod.fst Prod.snd G
theorem latentDistCorr_def (G : Measure (ℝ × ℝ)) :
    latentDistCorr G = pearsonCorr Prod.fst Prod.snd G := by rfl
@[simp] theorem latentDistCorr_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    latentDistCorr (bivariateStdGaussian ρ) = ρ := pearsonCorr_fst_snd_bivariateStdGaussian hρ

theorem polychoricLoss_nonneg {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y] (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, 0 ≤ f cell)
    (hf_sum : ∑ cell : Fin K_X × Fin K_Y, f cell = 1) : 0 ≤ polychoricLoss c θ f :=
  tableDiscrepancyLoss_nonneg c (polychoricProb_pos hθ) hf (sum_polychoricProb θ) hf_sum

@[simp] theorem polychoricLoss_self {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) : polychoricLoss c θ (polychoricProb θ) = 0 :=
  tableDiscrepancyLoss_self c (polychoricProb_pos hθ)

theorem polychoricLoss_eq_zero_iff {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y] (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, 0 ≤ f cell)
    (hf_sum : ∑ cell : Fin K_X × Fin K_Y, f cell = 1) :
    polychoricLoss c θ f = 0 ↔ f = polychoricProb θ :=
  tableDiscrepancyLoss_eq_zero_iff c (polychoricProb_pos hθ) hf (sum_polychoricProb θ) hf_sum

theorem polychoricLoss_eq_zero_iff_eq {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y) (c : ℝ≥0∞)
    {θ θ_star : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y) :
    polychoricLoss c θ (polychoricProb θ_star) = 0 ↔ θ = θ_star := by
  have : NeZero K_X := ⟨by omega⟩; have : NeZero K_Y := ⟨by omega⟩
  rw [polychoricLoss_eq_zero_iff c hθ (fun cell ↦ (polychoricProb_pos hθ_star cell).le)
    (sum_polychoricProb θ_star), eq_comm]
  exact (polychoricProb_injective hX hY).eq_iff hθ hθ_star

theorem isMinOn_polychoricLoss_subset_true_iff {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    (c : ℝ≥0∞) {S : Set (PolychoricParam K_X K_Y)} (hS : S ⊆ polychoricParamSet K_X K_Y)
    {θ θ_star : PolychoricParam K_X K_Y} (hθ : θ ∈ S) (hθ_star : θ_star ∈ S) :
    IsMinOn (fun θ' ↦ polychoricLoss c θ' (polychoricProb θ_star)) S θ ↔ θ = θ_star := by
  have : NeZero K_X := ⟨by omega⟩; have : NeZero K_Y := ⟨by omega⟩
  refine ⟨fun hmin ↦ (polychoricLoss_eq_zero_iff_eq hX hY c (hS hθ) (hS hθ_star)).mp <|
    le_antisymm ((hmin hθ_star).trans_eq (polychoricLoss_self c (hS hθ_star)))
      (polychoricLoss_nonneg c (hS hθ) (fun cell ↦ (polychoricProb_pos (hS hθ_star) cell).le)
        (sum_polychoricProb θ_star)), ?_⟩
  rintro rfl θ' hθ'; dsimp only
  exact (polychoricLoss_self c (hS hθ)).symm ▸ polychoricLoss_nonneg c (hS hθ')
    (fun cell ↦ (polychoricProb_pos (hS hθ) cell).le) (sum_polychoricProb θ)

theorem isMinOn_polychoricLoss_true_iff {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y) (c : ℝ≥0∞)
    {θ θ_star : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y) :
    IsMinOn (fun θ' ↦ polychoricLoss c θ' (polychoricProb θ_star))
      (polychoricParamSet K_X K_Y) θ ↔ θ = θ_star :=
  isMinOn_polychoricLoss_subset_true_iff hX hY c Subset.rfl hθ hθ_star

theorem existsUnique_tetrachoric_minimizer {f : Fin 2 × Fin 2 → ℝ}
    (hf_pos : ∀ cell, 0 < f cell) (hf_sum : ∑ cell : Fin 2 × Fin 2, f cell = 1) :
    ∃! θ₀ : PolychoricParam 2 2, θ₀ ∈ polychoricParamSet 2 2 ∧
      ∀ (c : ℝ≥0∞) (θ : PolychoricParam 2 2), θ ∈ polychoricParamSet 2 2 →
        (IsMinOn (fun θ' ↦ polychoricLoss c θ' f) (polychoricParamSet 2 2) θ ↔ θ = θ₀) := by
  obtain ⟨θ₀, ⟨hθ₀_mem, rfl⟩, _⟩ := existsUnique_tetrachoric_of_pos_sum_eq_one hf_pos hf_sum
  refine ⟨θ₀, ⟨hθ₀_mem, fun c θ hθ ↦
    isMinOn_polychoricLoss_true_iff (by norm_num) (by norm_num) c hθ hθ₀_mem⟩,
    fun θ₁ ⟨_, hθ₁_char⟩ ↦ ((hθ₁_char ⊤ θ₀ hθ₀_mem).mp <|
      (isMinOn_polychoricLoss_true_iff (by norm_num) (by norm_num) ⊤ hθ₀_mem hθ₀_mem).mpr
        rfl).symm⟩

end Papers.arxiv_2407_18835

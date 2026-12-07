module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v2),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import Papers.arxiv_2406_06990.ConvexityAndBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Forward–Backward Channel Bijection and Natural-Log Mutual Information

Formalizes the channel inversion, output-alphabet reindexing invariance, and conditional-entropy
decomposition of mutual information from Section 2 (`V2.tex`, Equations (10), (12)–(13), (17)–(19),
lines 257–301) of Zarrabian and Sadeghi (*Privacy-Utility Tradeoff Based on $\alpha$-lift*,
`arXiv:2406.06990v2`):

1. **Forward–backward channel bijection**: reconstruction `forwardChannelOfBackward` of a forward
   mechanism $M(y \mid x) = P_Y(y) P_{X|Y=y}(x) / P_X(x)$ from a backward posterior channel
   $B : \mathcal{Y} \to \mathrm{PMF}\,\mathcal{X}$ and output law $P_Y$ satisfying
   $P_{X|Y} P_Y = P_X$, exact inversion `backwardChannelOfForward`, induced conditionals
   $P_{X|Y=y}$ and $P_{S|Y=y}$, and exact round-trip recovery
   `forwardChannelOfBackward_backwardChannelOfForward`.
2. **Natural-logarithm mutual information**: Shannon grouping decomposition
   $I(X; Y) = H(X) - \sum_{y : P_Y(y) \ne 0} P_Y(y) H(P_{X|Y=y})$ for
   `InformationTheory.channelMutualInfoNat`, invariance under output alphabet equivalences
   (`Equiv`), and real-vector Shannon entropy `entropyVec` with finite-mixture concavity
   (`sum_mul_entropyVec_le_of_isProbDist`).

## Main declarations

- `Papers.arxiv_2406_06990.forwardChannelOfBackward`,
  `Papers.arxiv_2406_06990.backwardChannelOfForward`,
  `Papers.arxiv_2406_06990.forwardChannelOfBackward_backwardChannelOfForward`: forward/backward
  channel correspondence.
- `Papers.arxiv_2406_06990.channelMutualInfoNat_eq_sub_condEntropy`,
  `Papers.arxiv_2406_06990.channelMutualInfoNat_forwardChannelOfBackward`,
  `Papers.arxiv_2406_06990.channelMutualInfoNat_map_equiv`: conditional-entropy representation
  and invariance of natural-log mutual information `InformationTheory.channelMutualInfoNat`.
- `Papers.arxiv_2406_06990.entropyVec`,
  `Papers.arxiv_2406_06990.sum_mul_entropyVec_le_of_isProbDist`: vector Shannon entropy and
  finite-mixture concavity.

## Source correspondence

- `V2.tex`, lines 260–265 (`\label{eq:LIP optim}`–`\label{eq:Py&PXgy cond}`):
  `forwardChannelOfBackward`, `marginalY_forwardChannelOfBackward`,
  `condXGivenY_forwardChannelOfBackward`, `channelMutualInfoNat_forwardChannelOfBackward`.
- `V2.tex`, line 284: `entropyVec`, `continuous_entropyVec`, `entropyVec_toPMF`,
  `sum_mul_entropyVec_le_of_isProbDist`.
- `V2.tex`, lines 294–301 (`\label{step:3}`, `\label{eq:output Y}`–`\label{eq:output Pxgy}`):
  `backwardChannelOfForward`, `channelOutputPMF_backwardChannelOfForward`,
  `forwardChannelOfBackward_backwardChannelOfForward`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Forward and backward channel bijection -/

section ForwardBackwardChannel

variable {S X Y : Type*}

/-- Construct the forward privacy mechanism $M(y \mid x) = P_Y(y) P_{X|Y=y}(x) / P_X(x)$ from a
backward channel `B : DiscreteChannel Y X` and output distribution `P_Y : PMF Y` satisfying
$P_{X|Y} P_Y = P_X$ (`V2.tex`, lines 264, 298–300). -/
def forwardChannelOfBackward [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) : DiscreteChannel X Y :=
  fun x ↦ PMF.ofFintype (fun y ↦ P_Y y * B y x * (marginalX P_SX x)⁻¹) (by
    rw [← Finset.sum_mul]
    have hsum : ∑ y : Y, P_Y y * B y x = marginalX P_SX x := by
      rw [← hPY, channelOutputPMF_apply_fintype]
    rw [hsum, ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x)])

/-- Definitional unfolding of `forwardChannelOfBackward`. -/
lemma forwardChannelOfBackward_def [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) :
    forwardChannelOfBackward P_SX hX P_Y B hPY =
      fun x ↦ PMF.ofFintype (fun y ↦ P_Y y * B y x * (marginalX P_SX x)⁻¹) (by
        rw [← Finset.sum_mul]
        have hsum : ∑ y : Y, P_Y y * B y x = marginalX P_SX x := by
          rw [← hPY, channelOutputPMF_apply_fintype]
        rw [hsum, ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x)]) := rfl

/-- Pointwise transition probability of `forwardChannelOfBackward`. -/
@[simp, grind =]
theorem forwardChannelOfBackward_apply [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) (x : X) (y : Y) :
    forwardChannelOfBackward P_SX hX P_Y B hPY x y =
      P_Y y * B y x * (marginalX P_SX x)⁻¹ := rfl

/-- The output marginal induced by `forwardChannelOfBackward` recovers `P_Y`. -/
@[simp]
theorem marginalY_forwardChannelOfBackward [Finite X] [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) :
    marginalY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) = P_Y := by
  let _ := Fintype.ofFinite X
  ext y
  rw [marginalY_apply]
  have hterm : ∀ x : X,
      marginalX P_SX x * forwardChannelOfBackward P_SX hX P_Y B hPY x y = P_Y y * B y x := by
    intro x
    rw [forwardChannelOfBackward_apply]
    calc
      marginalX P_SX x * (P_Y y * B y x * (marginalX P_SX x)⁻¹)
          = (marginalX P_SX x * (marginalX P_SX x)⁻¹) * (P_Y y * B y x) := by ring
      _ = 1 * (P_Y y * B y x) := by
          rw [ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x)]
      _ = P_Y y * B y x := one_mul _
  have hB : ∑ x : X, B y x = 1 := by
    have ht := (B y).tsum_coe
    rwa [tsum_fintype] at ht
  simp_rw [hterm, ← Finset.mul_sum, hB, mul_one]

/-- The conditional distribution $P_{X|Y=y}$ induced by `forwardChannelOfBackward` recovers `B y`
whenever $P_Y(y) \ne 0$. -/
theorem condXGivenY_forwardChannelOfBackward [Finite X] [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) (y : Y)
    (hy : marginalY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) y ≠ 0) :
    condXGivenY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) y hy = B y := by
  have hyP : P_Y y ≠ 0 := by rwa [marginalY_forwardChannelOfBackward] at hy
  ext x
  rw [condXGivenY_apply, marginalY_forwardChannelOfBackward, forwardChannelOfBackward_apply]
  calc
    marginalX P_SX x * (P_Y y * B y x * (marginalX P_SX x)⁻¹) * (P_Y y)⁻¹
        = (marginalX P_SX x * (marginalX P_SX x)⁻¹) * (P_Y y * (P_Y y)⁻¹) * B y x := by ring
    _ = 1 * 1 * B y x := by
        rw [ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x),
          ENNReal.mul_inv_cancel hyP (P_Y.apply_ne_top y)]
    _ = B y x := by simp

/-- The conditional distribution $P_{S|Y=y}$ induced by `forwardChannelOfBackward` equals
$P_{S|X} B(y)$ whenever $P_Y(y) \ne 0$. -/
theorem condSGivenY_forwardChannelOfBackward [Finite X] [Fintype Y] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y) (B : DiscreteChannel Y X)
    (hPY : channelOutputPMF P_Y B = marginalX P_SX) (y : Y)
    (hy : marginalY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) y ≠ 0) :
    condSGivenY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) y hy =
      channelOutputPMF (B y) (condSGivenX P_SX hX) := by
  rw [condSGivenY_eq_channelOutputPMF P_SX hX,
    condXGivenY_forwardChannelOfBackward P_SX hX P_Y B hPY y hy]

/-- Backward channel extracted from a forward mechanism `M`, using `condXGivenY` on
$\mathrm{supp}(P_Y)$ and a default distribution outside $\mathrm{supp}(P_Y)$. -/
def backwardChannelOfForward (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    DiscreteChannel Y X :=
  by classical exact fun y ↦
    if hy : marginalY P_SX M y ≠ 0 then condXGivenY P_SX M y hy else marginalX P_SX

/-- Definitional unfolding of `backwardChannelOfForward`. -/
lemma backwardChannelOfForward_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    backwardChannelOfForward P_SX M =
      by classical exact fun y ↦
        if hy : marginalY P_SX M y ≠ 0 then condXGivenY P_SX M y hy else marginalX P_SX := rfl

/-- On $\mathrm{supp}(P_Y)$, `backwardChannelOfForward` agrees with `condXGivenY`. -/
lemma backwardChannelOfForward_apply_of_ne_zero (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    {y : Y} (hy : marginalY P_SX M y ≠ 0) :
    backwardChannelOfForward P_SX M y = condXGivenY P_SX M y hy := by
  classical
  rw [backwardChannelOfForward_def]
  exact dite_eq_left hy

/-- Marginal consistency $P_{X|Y} P_Y = P_X$ (`V2.tex`, Equation (13)) for the backward channel
extracted from any forward mechanism `M`. -/
theorem channelOutputPMF_backwardChannelOfForward [Finite X] [Finite Y] (P_SX : PMF (S × X))
    (M : DiscreteChannel X Y) :
    channelOutputPMF (marginalY P_SX M) (backwardChannelOfForward P_SX M) = marginalX P_SX := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  ext x
  rw [channelOutputPMF_apply_fintype]
  have hterm : ∀ y : Y,
      marginalY P_SX M y * backwardChannelOfForward P_SX M y x = marginalX P_SX x * M x y := by
    intro y
    by_cases hy : marginalY P_SX M y = 0
    · have hle : marginalX P_SX x * M x y ≤ marginalY P_SX M y := by
        rw [marginalY_apply]
        exact Finset.single_le_sum (f := fun x' : X ↦ marginalX P_SX x' * M x' y)
          (fun _ _ ↦ zero_le) (Finset.mem_univ x)
      have h0 : marginalX P_SX x * M x y = 0 := le_antisymm (hle.trans_eq hy) zero_le
      simp [hy, h0]
    · rw [backwardChannelOfForward_apply_of_ne_zero P_SX M hy, condXGivenY_apply]
      calc
        marginalY P_SX M y * (marginalX P_SX x * M x y * (marginalY P_SX M y)⁻¹)
            = (marginalY P_SX M y * (marginalY P_SX M y)⁻¹) * (marginalX P_SX x * M x y) := by
              ring
        _ = 1 * (marginalX P_SX x * M x y) := by
            rw [ENNReal.mul_inv_cancel hy ((marginalY P_SX M).apply_ne_top y)]
        _ = marginalX P_SX x * M x y := one_mul _
  have hM : ∑ y : Y, M x y = 1 := by
    have ht := (M x).tsum_coe
    rwa [tsum_fintype] at ht
  simp_rw [hterm, ← Finset.mul_sum, hM, mul_one]

/-- Exact round-trip reconstruction: passing `(marginalY P_SX M, backwardChannelOfForward P_SX M)`
into `forwardChannelOfBackward` recovers `M`. -/
theorem forwardChannelOfBackward_backwardChannelOfForward [Finite X] [Fintype Y]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) (M : DiscreteChannel X Y) :
    forwardChannelOfBackward P_SX hX (marginalY P_SX M) (backwardChannelOfForward P_SX M)
      (channelOutputPMF_backwardChannelOfForward P_SX M) = M := by
  let _ := Fintype.ofFinite X
  ext x y
  rw [forwardChannelOfBackward_apply]
  by_cases hy : marginalY P_SX M y = 0
  · have hle : marginalX P_SX x * M x y ≤ marginalY P_SX M y := by
      rw [marginalY_apply]
      exact Finset.single_le_sum (f := fun x' : X ↦ marginalX P_SX x' * M x' y)
        (fun _ _ ↦ zero_le) (Finset.mem_univ x)
    have hprod0 : marginalX P_SX x * M x y = 0 := le_antisymm (hle.trans_eq hy) zero_le
    have hM0 : M x y = 0 := (mul_eq_zero.mp hprod0).resolve_left (hX x)
    simp [hy, hM0]
  · rw [backwardChannelOfForward_apply_of_ne_zero P_SX M hy, condXGivenY_apply]
    calc
      marginalY P_SX M y * (marginalX P_SX x * M x y * (marginalY P_SX M y)⁻¹) *
          (marginalX P_SX x)⁻¹
          = (marginalY P_SX M y * (marginalY P_SX M y)⁻¹) *
              (marginalX P_SX x * (marginalX P_SX x)⁻¹) * M x y := by ring
      _ = 1 * 1 * M x y := by
          rw [ENNReal.mul_inv_cancel hy ((marginalY P_SX M).apply_ne_top y),
            ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x)]
      _ = M x y := by simp

end ForwardBackwardChannel

/-! ### Natural-log mutual information, conditional entropy, and vector entropy concavity -/

section NatsMutualInfo

variable {S X Y : Type*}

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (e.injective (by simp [h]))
    simp [hne]

/-- Conditional-entropy formula $I(X; Y) = H(X) - \sum_{y : P_Y(y) \ne 0} P_Y(y) H(P_{X|Y=y})$
for `InformationTheory.channelMutualInfoNat` (`V2.tex`, Equation (10), line 260). -/
theorem channelMutualInfoNat_eq_sub_condEntropy [Fintype X] [Fintype Y]
    (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    channelMutualInfoNat (marginalX P_SX) M =
      pmfShannonEntropyReal (marginalX P_SX) -
        ∑ y : Y, if hy : marginalY P_SX M y ≠ 0 then
          (marginalY P_SX M y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M y hy)
        else 0 := by
  let p := marginalX P_SX
  let ρ := channelJointPMF p M
  have hmi : channelMutualInfoNat p M =
      pmfShannonEntropyReal (channelOutputPMF p M) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (M x) :=
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal p M
  have hj : pmfShannonEntropyReal ρ =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * pmfShannonEntropyReal (M x) :=
    pmfShannonEntropyReal_channelJointPMF p M
  have hsnd : ρ.map Prod.snd = marginalY P_SX M := by
    rw [map_snd_channelJointPMF, marginalY_def]
  have hgrp := pmfShannonEntropyReal_grouping ρ Prod.snd
  have hcond_eq : ∀ y : Y,
      (if hy : ρ.map Prod.snd y ≠ 0 then
          (ρ.map Prod.snd y).toReal * pmfShannonEntropyReal (ρ.fiberCond Prod.snd y hy)
        else 0) =
      (if hy : marginalY P_SX M y ≠ 0 then
          (marginalY P_SX M y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M y hy)
        else 0) := fun y ↦ by
    by_cases hy : marginalY P_SX M y = 0
    · have hy' : ρ.map Prod.snd y = 0 := by rwa [hsnd]
      simp [hy, hy']
    · have hy' : ρ.map Prod.snd y ≠ 0 := by rwa [hsnd]
      rw [dite_eq_left hy', dite_eq_left hy, hsnd]
      congr 1
      have hinj : Set.InjOn Prod.fst (ρ.fiberCond Prod.snd y hy').support := by
        rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hxeq : x₁ = x₂)
        rw [PMF.support_fiberCond] at h₁ h₂
        have hy₁ : y₁ = y := h₁.1
        have hy₂ : y₂ = y := h₂.1
        exact Prod.ext hxeq (hy₁.trans hy₂.symm)
      have hmap_eq := (pmfShannonEntropyReal_map_eq_iff (ρ.fiberCond Prod.snd y hy') Prod.fst).2
        hinj
      simpa only [condXGivenY_def, p, ρ] using hmap_eq.symm
  simp_rw [hcond_eq, hsnd] at hgrp
  have hout : channelOutputPMF p M = marginalY P_SX M := rfl
  rw [hout] at hmi
  dsimp only [p] at hmi hj
  linarith

/-- Mutual information of `forwardChannelOfBackward` in terms of the backward channel entropy. -/
theorem channelMutualInfoNat_forwardChannelOfBackward [Fintype X] [Fintype Y]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) (P_Y : PMF Y)
    (B : DiscreteChannel Y X) (hPY : channelOutputPMF P_Y B = marginalX P_SX) :
    channelMutualInfoNat (marginalX P_SX) (forwardChannelOfBackward P_SX hX P_Y B hPY) =
      pmfShannonEntropyReal (marginalX P_SX) -
        ∑ y : Y, (P_Y y).toReal * pmfShannonEntropyReal (B y) := by
  rw [channelMutualInfoNat_eq_sub_condEntropy]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : marginalY P_SX (forwardChannelOfBackward P_SX hX P_Y B hPY) y = 0
  · have hyP : P_Y y = 0 := by rwa [marginalY_forwardChannelOfBackward] at hy
    rw [dite_eq_right (not_not.mpr hy), hyP, ENNReal.toReal_zero, zero_mul]
  · rw [dite_eq_left hy, marginalY_forwardChannelOfBackward,
      condXGivenY_forwardChannelOfBackward P_SX hX P_Y B hPY y hy]

/-- Reindexing the output alphabet of a mechanism along an equivalence `e : Y ≃ Y'` preserves
natural-log mutual information `channelMutualInfoNat`. -/
theorem channelMutualInfoNat_map_equiv [Fintype X] [Fintype Y] {Y' : Type*} [Fintype Y']
    (p : PMF X) (M : DiscreteChannel X Y) (e : Y ≃ Y') :
    channelMutualInfoNat p (fun x ↦ (M x).map e) = channelMutualInfoNat p M := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
  have hout : channelOutputPMF p (fun x ↦ (M x).map e) = (channelOutputPMF p M).map e := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hcond : ∀ x : X, pmfShannonEntropyReal ((M x).map e) = pmfShannonEntropyReal (M x) :=
    fun x ↦ pmfShannonEntropyReal_map_of_injective (M x) e.injective
  rw [hout, pmfShannonEntropyReal_map_of_injective _ e.injective]
  simp_rw [hcond]

/-- Reindexing the output alphabet of a mechanism along an equivalence `e : Y ≃ Y'` preserves
$(\varepsilon, \alpha)$-lift privacy. -/
theorem isAlphaLiftPrivate_map_equiv [Fintype S] (P_SX : PMF (S × X)) (α : ℝ≥0∞) (ε : ℝ)
    (M : DiscreteChannel X Y) {Y' : Type*} (e : Y ≃ Y')
    (hpriv : IsAlphaLiftPrivate P_SX α ε M) :
    IsAlphaLiftPrivate P_SX α ε (fun x ↦ (M x).map e) := by
  let M' : DiscreteChannel X Y' := fun x ↦ (M x).map e
  have hm_eq : marginalY P_SX M' = (marginalY P_SX M).map e := by
    rw [marginalY_def, marginalY_def, channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hm' : ∀ z : Y', marginalY P_SX M' z = marginalY P_SX M (e.symm z) := fun z ↦ by
    rw [hm_eq, pmf_map_equiv_apply]
  have hjoint_eq : jointSY P_SX M' = (jointSY P_SX M).map (Equiv.prodCongr (Equiv.refl S) e) := by
    rw [jointSY_def, jointSY_def, PMF.map_comp, jointSXY_def, jointSXY_def, PMF.map_bind,
      PMF.map_bind]
    congr 1
    ext p
    simp only [Function.comp_def, PMF.map_comp, M']
    rfl
  intro y' hy'
  let y := e.symm y'
  have hy : marginalY P_SX M y ≠ 0 := by rwa [hm' y'] at hy'
  have hcond : condSGivenY P_SX M' y' hy' = condSGivenY P_SX M y hy := by
    ext s
    rw [condSGivenY_apply, condSGivenY_apply, hjoint_eq, pmf_map_equiv_apply, hm' y']
    rfl
  rw [hcond]
  exact hpriv y hy

/-- Conditional `condXGivenY` under reindexing along `e : Y ≃ Y'`. -/
theorem condXGivenY_map_equiv (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) {Y' : Type*}
    (e : Y ≃ Y') (y' : Y') (hy' : marginalY P_SX (fun x ↦ (M x).map e) y' ≠ 0) :
    ∃ (hy : marginalY P_SX M (e.symm y') ≠ 0),
      condXGivenY P_SX (fun x ↦ (M x).map e) y' hy' = condXGivenY P_SX M (e.symm y') hy := by
  let M' : DiscreteChannel X Y' := fun x ↦ (M x).map e
  have hm_eq : marginalY P_SX M' = (marginalY P_SX M).map e := by
    rw [marginalY_def, marginalY_def, channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hm' : ∀ z : Y', marginalY P_SX M' z = marginalY P_SX M (e.symm z) := fun z ↦ by
    rw [hm_eq, pmf_map_equiv_apply]
  have hy : marginalY P_SX M (e.symm y') ≠ 0 := by rwa [hm' y'] at hy'
  refine ⟨hy, ?_⟩
  ext x
  rw [condXGivenY_apply, condXGivenY_apply, hm' y']
  have hmxy : M' x y' = M x (e.symm y') := pmf_map_equiv_apply (M x) e y'
  rw [hmxy]

/-- Real-vector Shannon entropy $h(\mathbf{V}) = -\sum_{x \in \mathcal{X}} V_x \log V_x$
(`V2.tex`, line 284). -/
def entropyVec [Fintype X] (v : X → ℝ) : ℝ :=
  ∑ x : X, Real.negMulLog (v x)

/-- Definitional unfolding of `entropyVec`. -/
lemma entropyVec_def [Fintype X] (v : X → ℝ) :
    entropyVec v = ∑ x : X, Real.negMulLog (v x) := rfl

/-- Continuity of `entropyVec` on `X → ℝ`. -/
theorem continuous_entropyVec [Fintype X] : Continuous (entropyVec (X := X)) := by
  have h : ∀ s : Finset X, Continuous fun v : X → ℝ ↦ ∑ x ∈ s, Real.negMulLog (v x) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (Real.continuous_negMulLog.comp (continuous_apply a)).add ih
  exact h Finset.univ

/-- Agreement of `entropyVec` with `pmfShannonEntropyReal` on probability distributions. -/
theorem entropyVec_toPMF [Fintype X] {v : X → ℝ} (hv : IsProbDist v) :
    entropyVec v = pmfShannonEntropyReal hv.toPMF := by
  rw [entropyVec_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hv.toReal_toPMF_apply]

/-- Evaluation of `entropyVec` on `p.toProbDist` recovers `pmfShannonEntropyReal p`. -/
@[simp]
theorem entropyVec_toProbDist [Fintype X] (p : PMF X) :
    entropyVec p.toProbDist = pmfShannonEntropyReal p := by
  rw [entropyVec_toPMF p.isProbDist_toProbDist, p.toPMF_toProbDist]

/-- Nonnegativity of `entropyVec` on probability distributions. -/
theorem entropyVec_nonneg [Fintype X] {v : X → ℝ} (hv : IsProbDist v) : 0 ≤ entropyVec v := by
  rw [entropyVec_toPMF hv]
  exact pmfShannonEntropyReal_nonneg hv.toPMF

/-- Finite-mixture concavity of `pmfShannonEntropyReal`:
$\sum_i q(i) H(B(i)) \le H(\sum_i q(i) B(i))$, deduced immediately from nonnegativity of
`channelMutualInfoNat`. -/
theorem sum_mul_pmfShannonEntropyReal_le {ι : Type*} [Fintype ι] [Fintype X] (q : PMF ι)
    (B : ι → PMF X) :
    ∑ i : ι, (q i).toReal * pmfShannonEntropyReal (B i) ≤
      pmfShannonEntropyReal (channelOutputPMF q B) := by
  have hmi := channelMutualInfoNat_nonneg q B
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal] at hmi
  linarith

/-- Finite-mixture concavity of `entropyVec` over probability weights `w : ι → ℝ` and
distributions `V : ι → X → ℝ` satisfying `IsProbDist`. -/
theorem sum_mul_entropyVec_le_of_isProbDist {ι : Type*} [Fintype ι] [Fintype X] {w : ι → ℝ}
    (hw : IsProbDist w) {V : ι → X → ℝ} (hV : ∀ i : ι, IsProbDist (V i)) :
    ∑ i : ι, w i * entropyVec (V i) ≤ entropyVec (fun x : X ↦ ∑ i : ι, w i * V i x) := by
  let q := hw.toPMF
  let B : ι → PMF X := fun i ↦ (hV i).toPMF
  have hmix : (channelOutputPMF q B).toProbDist = fun x : X ↦ ∑ i : ι, w i * V i x := by
    ext x
    rw [PMF.toProbDist_apply, toReal_channelOutputPMF_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw.toReal_toPMF_apply, (hV i).toReal_toPMF_apply]
  have hle := sum_mul_pmfShannonEntropyReal_le q B
  rw [← entropyVec_toProbDist (channelOutputPMF q B), hmix] at hle
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hle
  rw [← hw.toReal_toPMF_apply i, ← entropyVec_toPMF (hV i)]

end NatsMutualInfo

end Papers.arxiv_2406_06990

end

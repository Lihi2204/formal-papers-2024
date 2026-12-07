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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Independence.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete System Model for $\alpha$-Lift Privacy ($S - X - Y$)

Formalizes the discrete system model of Section 2 (lines 172–190) of Zarrabian and Sadeghi
(*Privacy-Utility Tradeoff Based on $\alpha$-lift*, `arXiv:2406.06990v2`): marginals $P_S$ and
$P_X$ of a joint source law $P_{SX}$, the conditional channel $P_{S|X}$, the Markov joint law
$P_{SXY}(s, x, y) = P_{SX}(s, x) M(y \mid x)$ (`jointSXY`), the induced $(S, Y)$ and $Y$ laws, the
posteriors $P_{S|Y=y}$ and $P_{X|Y=y}$, conditional independence $S \perp Y \mid X$
(`CondIndepFun` and $I(S; Y \mid X) = 0$), and the Markov-chain matrix relation
$P_{S|Y=y} = P_{S|X} P_{X|Y=y}$.

## Main declarations

- `Papers.arxiv_2406_06990.marginalS`, `marginalX`, `condSGivenX`: source marginals and posterior
  channel $P_{S|X}$.
- `Papers.arxiv_2406_06990.jointSXY`, `jointSY`, `marginalY`, `condSGivenY`, `condXGivenY`:
  privacy-mechanism joint law and induced marginals/posteriors.
- `Papers.arxiv_2406_06990.condSGivenY_eq_channelOutputPMF`: Markov-chain identity
  $P_{S|Y=y} = P_{S|X} P_{X|Y=y}$.
- `Papers.arxiv_2406_06990.condIndepFun_jointSXY`, `condMutualInfoRVReal_jointSXY`:
  conditional independence $S \perp Y \mid X$ and vanishing conditional mutual information
  $I(S; Y \mid X) = 0$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

section SystemModel

variable {S X Y : Type*}

/-- Marginal distribution $P_S$ of the sensitive attribute $S$ from `P_SX : PMF (S × X)`. -/
def marginalS (P_SX : PMF (S × X)) : PMF S := P_SX.map Prod.fst

/-- Definitional unfolding of `marginalS`. -/
lemma marginalS_def (P_SX : PMF (S × X)) : marginalS P_SX = P_SX.map Prod.fst := rfl

/-- Pointwise evaluation of `marginalS P_SX` as a finite sum over `X`. -/
@[simp, grind =]
theorem marginalS_apply [Fintype X] (P_SX : PMF (S × X)) (s : S) :
    marginalS P_SX s = ∑ x : X, P_SX (s, x) :=
  P_SX.map_fst_apply_fintype s

/-- Real-valued pointwise evaluation of `marginalS P_SX`. -/
theorem toReal_marginalS_apply [Fintype X] (P_SX : PMF (S × X)) (s : S) :
    (marginalS P_SX s).toReal = ∑ x : X, (P_SX (s, x)).toReal := by
  rw [marginalS_apply, ENNReal.toReal_sum fun x _ ↦ P_SX.apply_ne_top (s, x)]

/-- Marginal distribution $P_X$ of the useful data $X$ from `P_SX : PMF (S × X)`. -/
def marginalX (P_SX : PMF (S × X)) : PMF X := P_SX.map Prod.snd

/-- Definitional unfolding of `marginalX`. -/
lemma marginalX_def (P_SX : PMF (S × X)) : marginalX P_SX = P_SX.map Prod.snd := rfl

/-- Pointwise evaluation of `marginalX P_SX` as a finite sum over `S`. -/
@[simp, grind =]
theorem marginalX_apply [Fintype S] (P_SX : PMF (S × X)) (x : X) :
    marginalX P_SX x = ∑ s : S, P_SX (s, x) :=
  P_SX.map_snd_apply_fintype x

/-- Real-valued pointwise evaluation of `marginalX P_SX`. -/
theorem toReal_marginalX_apply [Fintype S] (P_SX : PMF (S × X)) (x : X) :
    (marginalX P_SX x).toReal = ∑ s : S, (P_SX (s, x)).toReal := by
  rw [marginalX_apply, ENNReal.toReal_sum fun s _ ↦ P_SX.apply_ne_top (s, x)]

/-- Conditional channel $P_{S|X} : X \to \mathrm{PMF}\,S$ when `P_X` has full support on `X`. -/
def condSGivenX (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) :
    DiscreteChannel X S :=
  fun x ↦ (P_SX.fiberCond Prod.snd x (hX x)).map Prod.fst

/-- Definitional unfolding of `condSGivenX`. -/
lemma condSGivenX_def (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) :
    condSGivenX P_SX hX = fun x ↦ (P_SX.fiberCond Prod.snd x (hX x)).map Prod.fst := rfl

/-- Pointwise evaluation of `condSGivenX P_SX hX x s` equals $P_{SX}(s,x) / P_X(x)$. -/
@[simp, grind =]
theorem condSGivenX_apply (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (x : X) (s : S) :
    condSGivenX P_SX hX x s = P_SX (s, x) * (marginalX P_SX x)⁻¹ := by
  classical
  have hx' : P_SX.map Prod.snd x ≠ 0 := hX x
  rw [condSGivenX_def, PMF.map_apply, tsum_eq_single (s, x)]
  · have hfib : (P_SX.fiberCond Prod.snd x (hX x)) (s, x) =
        P_SX (s, x) * (marginalX P_SX x)⁻¹ := by
      change (P_SX.fiberCond Prod.snd x hx') (s, x) = P_SX (s, x) * (P_SX.map Prod.snd x)⁻¹
      rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp)]
    simp [hfib]
  · rintro ⟨s', x'⟩ hne
    by_cases hs : s = s'
    · subst hs
      have hx : x' ≠ x := fun h ↦ hne (congrArg (s, ·) h)
      have hfib : (P_SX.fiberCond Prod.snd x (hX x)) (s, x') = 0 := by
        change (P_SX.fiberCond Prod.snd x hx') (s, x') = 0
        rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp [hx]), zero_mul]
      simp [hfib]
    · simp [hs]

/-- Real-valued evaluation of `condSGivenX P_SX hX x s`. -/
theorem toReal_condSGivenX_apply (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (x : X) (s : S) :
    (condSGivenX P_SX hX x s).toReal = (P_SX (s, x)).toReal / (marginalX P_SX x).toReal := by
  rw [condSGivenX_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

/-- Every conditional distribution $P_{S|X=x}$ is supported within $\mathrm{supp}(P_S)$. -/
theorem support_condSGivenX_subset [Finite X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (x : X) :
    (condSGivenX P_SX hX x).support ⊆ (marginalS P_SX).support := by
  let _ := Fintype.ofFinite X
  intro s hs
  rw [PMF.mem_support_iff, condSGivenX_apply] at hs
  have hpsx : P_SX (s, x) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  rw [PMF.mem_support_iff, marginalS_apply]
  exact ne_of_gt <| lt_of_lt_of_le (pos_iff_ne_zero.mpr hpsx)
    (Finset.single_le_sum (f := fun x' : X ↦ P_SX (s, x'))
      (fun _ _ ↦ zero_le) (Finset.mem_univ x))

/-- Marginal consistency $P_{S|X} P_X = P_S$. -/
@[simp]
theorem channelOutputPMF_marginalX_condSGivenX [Finite X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) :
    channelOutputPMF (marginalX P_SX) (condSGivenX P_SX hX) = marginalS P_SX := by
  let _ := Fintype.ofFinite X
  ext s
  rw [channelOutputPMF_apply_fintype, marginalS_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [condSGivenX_apply, mul_left_comm,
    ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x), mul_one]

/-- Joint law $P_{SXY}(s, x, y) = P_{SX}(s, x) M(y \mid x)$ forming the Markov chain
$S - X - Y$. -/
def jointSXY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) : PMF (S × X × Y) :=
  P_SX.bind fun p ↦ (M p.2).map fun y ↦ (p.1, p.2, y)

/-- Definitional unfolding of `jointSXY`. -/
lemma jointSXY_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    jointSXY P_SX M = P_SX.bind fun p ↦ (M p.2).map fun y ↦ (p.1, p.2, y) := rfl

/-- Pointwise evaluation of `jointSXY P_SX M (s, x, y)`. -/
@[simp, grind =]
theorem jointSXY_apply (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) (s : S) (x : X) (y : Y) :
    jointSXY P_SX M (s, x, y) = P_SX (s, x) * M x y := by
  classical
  rw [jointSXY_def, PMF.bind_apply, tsum_eq_single (s, x)]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · rintro ⟨s', x'⟩ hne
    have hzero : ∀ y' : Y, (s, x, y) ≠ (s', x', y') := fun y' h ↦ hne (by
      have hs : s = s' := congrArg Prod.fst h
      have hx : x = x' := congrArg (Prod.fst ∘ Prod.snd) h
      exact Prod.ext hs.symm hx.symm)
    dsimp only
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hzero y'], mul_zero]

/-- Joint law $P_{SY}$ obtained by marginalizing $X$ out of `jointSXY P_SX M`. -/
def jointSY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) : PMF (S × Y) :=
  (jointSXY P_SX M).map fun z ↦ (z.1, z.2.2)

/-- Definitional unfolding of `jointSY`. -/
lemma jointSY_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    jointSY P_SX M = (jointSXY P_SX M).map fun z ↦ (z.1, z.2.2) := rfl

/-- Pointwise evaluation of `jointSY P_SX M (s, y)`. -/
@[simp, grind =]
theorem jointSY_apply [Fintype X] (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) (s : S) (y : Y) :
    jointSY P_SX M (s, y) = ∑ x : X, P_SX (s, x) * M x y := by
  classical
  rw [jointSY_def, PMF.map_apply, tsum_prod', tsum_eq_single s]
  · dsimp only
    rw [tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro s' hs'
    exact tsum_eq_zero_iff.mpr fun p ↦ by simp [hs'.symm]

/-- Output marginal $P_Y = P_X M$ of the privacy mechanism `M`. -/
def marginalY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) : PMF Y :=
  channelOutputPMF (marginalX P_SX) M

/-- Definitional unfolding of `marginalY`. -/
lemma marginalY_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    marginalY P_SX M = channelOutputPMF (marginalX P_SX) M := rfl

/-- Pointwise evaluation of `marginalY P_SX M y`. -/
@[simp, grind =]
theorem marginalY_apply [Fintype X] (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) (y : Y) :
    marginalY P_SX M y = ∑ x : X, marginalX P_SX x * M x y :=
  channelOutputPMF_apply_fintype (marginalX P_SX) M y

/-- Real-valued pointwise evaluation of `marginalY P_SX M y`. -/
theorem toReal_marginalY_apply [Fintype X] (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) :
    (marginalY P_SX M y).toReal = ∑ x : X, (marginalX P_SX x).toReal * (M x y).toReal :=
  toReal_channelOutputPMF_apply (marginalX P_SX) M y

/-- First marginal of `jointSY P_SX M` is `marginalS P_SX`. -/
@[simp]
theorem map_fst_jointSY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    (jointSY P_SX M).map Prod.fst = marginalS P_SX := by
  rw [jointSY_def, jointSXY_def, PMF.map_comp, PMF.map_bind, marginalS_def]
  have hrow : (fun p : S × X ↦ ((M p.2).map fun y ↦ (p.1, p.2, y)).map
      (Prod.fst ∘ fun z ↦ (z.1, z.2.2))) = PMF.pure ∘ Prod.fst := funext fun p ↦ by
    rw [PMF.map_comp, show (Prod.fst ∘ fun z : S × X × Y ↦ (z.1, z.2.2)) ∘
      (fun y ↦ (p.1, p.2, y)) = Function.const Y p.1 from rfl, PMF.map_const]
    rfl
  rw [hrow, PMF.bind_pure_comp]

/-- Second marginal of `jointSY P_SX M` is `marginalY P_SX M`. -/
@[simp]
theorem map_snd_jointSY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    (jointSY P_SX M).map Prod.snd = marginalY P_SX M := by
  rw [jointSY_def, jointSXY_def, PMF.map_comp, PMF.map_bind, marginalY_def, channelOutputPMF_def,
    marginalX_def]
  have hrow : (fun p : S × X ↦ ((M p.2).map fun y ↦ (p.1, p.2, y)).map
      (Prod.snd ∘ fun z ↦ (z.1, z.2.2))) = M ∘ Prod.snd := funext fun p ↦ by
    rw [PMF.map_comp, show (Prod.snd ∘ fun z : S × X × Y ↦ (z.1, z.2.2)) ∘
      (fun y ↦ (p.1, p.2, y)) = id from rfl, PMF.map_id]
    rfl
  rw [hrow, ← PMF.bind_map]

/-- Conditional distribution $P_{S|Y=y}$ given an output realization $y$ with $P_Y(y) \ne 0$. -/
def condSGivenY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) : PMF S :=
  ((jointSY P_SX M).fiberCond Prod.snd y (by simpa [map_snd_jointSY] using hy)).map Prod.fst

/-- Definitional unfolding of `condSGivenY`. -/
lemma condSGivenY_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    condSGivenY P_SX M y hy =
      ((jointSY P_SX M).fiberCond Prod.snd y (by simpa [map_snd_jointSY] using hy)).map
        Prod.fst := rfl

/-- Pointwise evaluation of `condSGivenY P_SX M y hy s`. -/
@[simp, grind =]
theorem condSGivenY_apply (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) (s : S) :
    condSGivenY P_SX M y hy s = jointSY P_SX M (s, y) * (marginalY P_SX M y)⁻¹ := by
  classical
  have hfib := PMF.fiberCond_apply (jointSY P_SX M) Prod.snd y
    (by simpa [map_snd_jointSY] using hy)
  rw [condSGivenY_def, PMF.map_apply, tsum_eq_single (s, y)]
  · have h1 := hfib (s, y)
    simp only [Set.indicator_of_mem (by simp : (s, y) ∈ Prod.snd ⁻¹' {y}),
      map_snd_jointSY] at h1
    simp [h1]
  · rintro ⟨s', y'⟩ hne
    by_cases hs : s = s'
    · subst hs
      have hy'' : y' ≠ y := fun h ↦ hne (congrArg (s, ·) h)
      have h0 := hfib (s, y')
      simp only [Set.indicator_of_notMem (by simp [hy''] : (s, y') ∉ Prod.snd ⁻¹' {y}),
        zero_mul] at h0
      simp [h0]
    · simp [hs]

/-- Real-valued evaluation of `condSGivenY P_SX M y hy s`. -/
theorem toReal_condSGivenY_apply (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) (s : S) :
    (condSGivenY P_SX M y hy s).toReal =
      (jointSY P_SX M (s, y)).toReal / (marginalY P_SX M y).toReal := by
  rw [condSGivenY_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

/-- Every $P_{S|Y=y}$ is supported inside $\mathrm{supp}(P_S)$, for any `P_SX` and `M`. -/
theorem support_condSGivenY_subset (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    (condSGivenY P_SX M y hy).support ⊆ (marginalS P_SX).support := by
  classical
  intro s hs
  rw [PMF.mem_support_iff, condSGivenY_apply] at hs
  have hsy : jointSY P_SX M (s, y) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  rw [PMF.mem_support_iff, ← map_fst_jointSY P_SX M, PMF.map_apply]
  have hpos : 0 < jointSY P_SX M (s, y) := pos_iff_ne_zero.mpr hsy
  have hle : jointSY P_SX M (s, y) ≤
      ∑' p : S × Y, if s = p.1 then jointSY P_SX M p else 0 := by
    have h1 := le_tsum (f := fun p : S × Y ↦ if s = p.1 then jointSY P_SX M p else 0) (s, y)
    simpa using h1
  exact (lt_of_lt_of_le hpos hle).ne'

/-- Conditional distribution $P_{X|Y=y}$ given an output realization $y$ with $P_Y(y) \ne 0$. -/
def condXGivenY (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) : PMF X :=
  ((channelJointPMF (marginalX P_SX) M).fiberCond Prod.snd y
    (by simpa [marginalY_def] using hy)).map Prod.fst

/-- Definitional unfolding of `condXGivenY`. -/
lemma condXGivenY_def (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    condXGivenY P_SX M y hy =
      ((channelJointPMF (marginalX P_SX) M).fiberCond Prod.snd y
        (by simpa [marginalY_def] using hy)).map Prod.fst := rfl

/-- Pointwise evaluation of `condXGivenY P_SX M y hy x` equals $P_X(x) M(y|x) / P_Y(y)$. -/
@[simp, grind =]
theorem condXGivenY_apply (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) (x : X) :
    condXGivenY P_SX M y hy x = marginalX P_SX x * M x y * (marginalY P_SX M y)⁻¹ := by
  classical
  have hfib := PMF.fiberCond_apply (channelJointPMF (marginalX P_SX) M) Prod.snd y
    (by simpa [marginalY_def] using hy)
  rw [condXGivenY_def, PMF.map_apply, tsum_eq_single (x, y)]
  · have h1 := hfib (x, y)
    simp only [Set.indicator_of_mem (by simp : (x, y) ∈ Prod.snd ⁻¹' {y}),
      map_snd_channelJointPMF, ← marginalY_def, channelJointPMF_apply] at h1
    simp [h1]
  · rintro ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · subst hx
      have hy'' : y' ≠ y := fun h ↦ hne (congrArg (x, ·) h)
      have h0 := hfib (x, y')
      simp only [Set.indicator_of_notMem (by simp [hy''] : (x, y') ∉ Prod.snd ⁻¹' {y}),
        zero_mul] at h0
      simp [h0]
    · simp [hx]

/-- Real-valued evaluation of `condXGivenY P_SX M y hy x`. -/
theorem toReal_condXGivenY_apply (P_SX : PMF (S × X)) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) (x : X) :
    (condXGivenY P_SX M y hy x).toReal =
      (marginalX P_SX x).toReal * (M x y).toReal / (marginalY P_SX M y).toReal := by
  rw [condXGivenY_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv]

/-- Markov chain equation $P_{S|Y=y} = P_{S|X} P_{X|Y=y}$ (Section 2, line 189). -/
theorem condSGivenY_eq_channelOutputPMF [Finite X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    condSGivenY P_SX M y hy =
      channelOutputPMF (condXGivenY P_SX M y hy) (condSGivenX P_SX hX) := by
  let _ := Fintype.ofFinite X
  ext s
  rw [condSGivenY_apply, jointSY_apply, channelOutputPMF_apply_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [condXGivenY_apply, condSGivenX_apply]
  have h1 : marginalX P_SX x * M x y * (marginalY P_SX M y)⁻¹ *
      (P_SX (s, x) * (marginalX P_SX x)⁻¹) =
      (marginalX P_SX x * (marginalX P_SX x)⁻¹) *
        (P_SX (s, x) * M x y * (marginalY P_SX M y)⁻¹) := by ring
  rw [h1, ENNReal.mul_inv_cancel (hX x) ((marginalX P_SX).apply_ne_top x), one_mul]

/-- Conditional independence $S \perp Y \mid X$ (`CondIndepFun`) for `jointSXY P_SX M`. -/
theorem condIndepFun_jointSXY [Finite S] [Finite X] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    (fun z : S × X × Y ↦ z.1) ⟂ᵢ[(fun z : S × X × Y ↦ z.2.1),
      measurable_fst.comp measurable_snd; (jointSXY P_SX M).toMeasure]
      (fun z : S × X × Y ↦ z.2.2) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let μ : Measure (S × X × Y) := (jointSXY P_SX M).toMeasure
  let fS : S × X × Y → S := fun z ↦ z.1
  let fX : S × X × Y → X := fun z ↦ z.2.1
  let fY : S × X × Y → Y := fun z ↦ z.2.2
  have hfS : Measurable fS := measurable_fst
  have hfX : Measurable fX := measurable_fst.comp measurable_snd
  have hfY : Measurable fY := measurable_snd.comp measurable_snd
  have hmX : MeasurableSpace.comap fX inferInstance ≤
      (inferInstance : MeasurableSpace (S × X × Y)) := hfX.comap_le
  have hg_meas : ∀ g : X → ℝ, Measurable g := fun g U _ ↦ (Set.toFinite (g ⁻¹' U)).measurableSet
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hfS hfY]
  intro A B _ _
  let cS : X → ℝ := fun x ↦
    if marginalX P_SX x = 0 then 0
    else (∑ s ∈ Finset.univ.filter (· ∈ A), (P_SX (s, x)).toReal) / (marginalX P_SX x).toReal
  let cY : X → ℝ := fun x ↦
    if marginalX P_SX x = 0 then 0
    else ∑ y ∈ Finset.univ.filter (· ∈ B), (M x y).toReal
  let cSY : X → ℝ := fun x ↦ cS x * cY x
  have hmeas_comp : ∀ g : X → ℝ,
      StronglyMeasurable[MeasurableSpace.comap fX inferInstance] (fun z ↦ g (fX z)) := fun g ↦
    ((hg_meas g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hcond_eq : ∀ (T : Set (S × X × Y)) (g : X → ℝ),
      (∀ x : X, ∑ s : S, ∑ y : Y, (if (s, x, y) ∈ T then (jointSXY P_SX M (s, x, y)).toReal
        else 0) = g x * (marginalX P_SX x).toReal) →
      μ⟦T | MeasurableSpace.comap fX inferInstance⟧ =ᵐ[μ] fun z ↦ g (fX z) := by
    intro T g hg_fib
    have hT : MeasurableSet T := (Set.toFinite T).measurableSet
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmX
      (Integrable.indicator (integrable_const (1 : ℝ)) hT)
      (fun U _ _ ↦ (Integrable.of_finite).integrableOn) ?_
      (hmeas_comp g).aestronglyMeasurable).symm
    intro U hU _
    obtain ⟨V, _, rfl⟩ := hU
    have hpre : MeasurableSet (fX ⁻¹' V) := hfX (Set.toFinite V).measurableSet
    rw [← MeasureTheory.integral_indicator hpre, ← MeasureTheory.integral_indicator hpre,
      MeasureTheory.integral_fintype, MeasureTheory.integral_fintype]
    · simp only [μ, MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsum_y_x : (∑ s : S, ∑ y : Y, (P_SX (s, x) * M x y).toReal) =
          (marginalX P_SX x).toReal := by
        simp_rw [ENNReal.toReal_mul, ← Finset.mul_sum, (M x).sum_toReal_eq_one, mul_one,
          ← toReal_marginalX_apply]
      by_cases hxV : x ∈ V
      · simp only [Set.mem_preimage, fX, hxV, Set.indicator_of_mem, smul_eq_mul, mul_one,
          Set.indicator_apply, mul_ite, mul_zero, jointSXY_apply]
        simp_rw [← Finset.sum_mul]
        rw [hsum_y_x, mul_comm]
        simpa [jointSXY_apply] using (hg_fib x).symm
      · simp [fX, hxV]
    all_goals exact Integrable.of_finite
  have hS : μ⟦fS ⁻¹' A | MeasurableSpace.comap fX inferInstance⟧ =ᵐ[μ] fun z ↦ cS (fX z) :=
    hcond_eq (fS ⁻¹' A) cS fun x ↦ by
      simp only [Set.mem_preimage, fS, jointSXY_apply, ENNReal.toReal_mul]
      have hsum : (∑ s : S, ∑ y : Y,
          if s ∈ A then (P_SX (s, x)).toReal * (M x y).toReal else 0) =
          ∑ s ∈ Finset.univ.filter (· ∈ A), (P_SX (s, x)).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> simp [← Finset.mul_sum, (M x).sum_toReal_eq_one]
      rw [hsum]
      by_cases hx0 : marginalX P_SX x = 0
      · have hpsx0 : ∀ s : S, (P_SX (s, x)).toReal = 0 := fun s ↦ by
          have hle : P_SX (s, x) ≤ marginalX P_SX x := by
            rw [marginalX_apply]
            exact Finset.single_le_sum (f := fun s' : S ↦ P_SX (s', x))
              (fun _ _ ↦ zero_le) (Finset.mem_univ s)
          simp [le_antisymm (hle.trans_eq hx0) zero_le]
        dsimp only [cS]
        rw [ite_eq_left hx0, Finset.sum_eq_zero (fun s _ ↦ hpsx0 s), zero_mul]
      · have hx_pos : 0 < (marginalX P_SX x).toReal :=
          ENNReal.toReal_pos hx0 ((marginalX P_SX).apply_ne_top x)
        dsimp only [cS]
        rw [ite_eq_right hx0, div_mul_cancel₀ _ hx_pos.ne']
  have hY : μ⟦fY ⁻¹' B | MeasurableSpace.comap fX inferInstance⟧ =ᵐ[μ] fun z ↦ cY (fX z) :=
    hcond_eq (fY ⁻¹' B) cY fun x ↦ by
      simp only [Set.mem_preimage, fY, jointSXY_apply, ENNReal.toReal_mul]
      rw [Finset.sum_comm]
      have hsum : (∑ y : Y, ∑ s : S,
          if y ∈ B then (P_SX (s, x)).toReal * (M x y).toReal else 0) =
          (∑ y ∈ Finset.univ.filter (· ∈ B), (M x y).toReal) * (marginalX P_SX x).toReal := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rw [← Finset.sum_mul, ← toReal_marginalX_apply, mul_comm]
        · simp
      rw [hsum]
      by_cases hx0 : marginalX P_SX x = 0
      · dsimp only [cY]
        rw [ite_eq_left hx0, hx0, ENNReal.toReal_zero, mul_zero, zero_mul]
      · dsimp only [cY]
        rw [ite_eq_right hx0]
  have hSY : μ⟦fS ⁻¹' A ∩ fY ⁻¹' B | MeasurableSpace.comap fX inferInstance⟧ =ᵐ[μ]
      fun z ↦ cSY (fX z) :=
    hcond_eq (fS ⁻¹' A ∩ fY ⁻¹' B) cSY fun x ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, fS, fY, jointSXY_apply, ENNReal.toReal_mul]
      have hsum : (∑ s : S, ∑ y : Y,
          if s ∈ A ∧ y ∈ B then (P_SX (s, x)).toReal * (M x y).toReal else 0) =
          (∑ s ∈ Finset.univ.filter (· ∈ A), (P_SX (s, x)).toReal) *
            (∑ y ∈ Finset.univ.filter (· ∈ B), (M x y).toReal) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hs : s ∈ A <;> by_cases hy : y ∈ B <;> simp [hs, hy]
      rw [hsum]
      by_cases hx0 : marginalX P_SX x = 0
      · have hpsx0 : ∀ s : S, (P_SX (s, x)).toReal = 0 := fun s ↦ by
          have hle : P_SX (s, x) ≤ marginalX P_SX x := by
            rw [marginalX_apply]
            exact Finset.single_le_sum (f := fun s' : S ↦ P_SX (s', x))
              (fun _ _ ↦ zero_le) (Finset.mem_univ s)
          simp [le_antisymm (hle.trans_eq hx0) zero_le]
        dsimp only [cSY, cS]
        rw [ite_eq_left hx0, zero_mul, zero_mul, Finset.sum_eq_zero (fun s _ ↦ hpsx0 s), zero_mul]
      · have hx_pos : 0 < (marginalX P_SX x).toReal :=
          ENNReal.toReal_pos hx0 ((marginalX P_SX).apply_ne_top x)
        simp only [cSY, cS, cY, hx0, ↓reduceIte]
        field_simp [hx_pos.ne']
  exact hSY.trans (hS.mul hY).symm

/-- Conditional mutual information $I(S; Y \mid X) = 0$ for `jointSXY P_SX M`. -/
theorem condMutualInfoRVReal_jointSXY [Fintype S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P_SX : PMF (S × X)) (M : DiscreteChannel X Y) :
    condMutualInfoRVReal (fun z : S × X × Y ↦ z.1) (fun z : S × X × Y ↦ z.2.2)
      (fun z : S × X × Y ↦ z.2.1) (jointSXY P_SX M).toMeasure = 0 := by
  classical
  have hfS : Measurable (fun z : S × X × Y ↦ z.1) := measurable_fst
  have hfY : Measurable (fun z : S × X × Y ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hfX : Measurable (fun z : S × X × Y ↦ z.2.1) := measurable_fst.comp measurable_snd
  rw [condMutualInfoRVReal_eq_zero_iff hfS.aemeasurable hfY.aemeasurable hfX.aemeasurable]
  intro s y x
  let μ : Measure (S × X × Y) := (jointSXY P_SX M).toMeasure
  have hmapX : (jointSXY P_SX M).map (fun z : S × X × Y ↦ z.2.1) = marginalX P_SX := by
    rw [jointSXY_def, PMF.map_bind, marginalX_def]
    have hrow : (fun p : S × X ↦ ((M p.2).map fun y ↦ (p.1, p.2, y)).map
        (fun z : S × X × Y ↦ z.2.1)) = PMF.pure ∘ Prod.snd := funext fun p ↦ by
      rw [PMF.map_comp, show (fun z : S × X × Y ↦ z.2.1) ∘ (fun y ↦ (p.1, p.2, y)) =
        Function.const Y p.2 from rfl, PMF.map_const]
      rfl
    rw [hrow, PMF.bind_pure_comp]
  have hmapSX : (jointSXY P_SX M).map (fun z : S × X × Y ↦ (z.1, z.2.1)) = P_SX := by
    rw [jointSXY_def, PMF.map_bind]
    have hrow : (fun p : S × X ↦ ((M p.2).map fun y ↦ (p.1, p.2, y)).map
        (fun z : S × X × Y ↦ (z.1, z.2.1))) = PMF.pure := funext fun p ↦ by
      rw [PMF.map_comp, show (fun z : S × X × Y ↦ (z.1, z.2.1)) ∘ (fun y ↦ (p.1, p.2, y)) =
        Function.const Y p from rfl, PMF.map_const]
    rw [hrow, PMF.bind_pure]
  have hmapXY : (jointSXY P_SX M).map (fun z : S × X × Y ↦ (z.2.1, z.2.2)) =
      channelJointPMF (marginalX P_SX) M := by
    rw [jointSXY_def, PMF.map_bind, channelJointPMF_def, marginalX_def]
    have hrow : (fun p : S × X ↦ ((M p.2).map fun y ↦ (p.1, p.2, y)).map
        (fun z : S × X × Y ↦ (z.2.1, z.2.2))) =
        (fun x : X ↦ (M x).map (Prod.mk x)) ∘ Prod.snd := funext fun p ↦ by
      rw [PMF.map_comp]; rfl
    rw [hrow, ← PMF.bind_map]
  have hSXY : μ.real ((fun z : S × X × Y ↦ z.1) ⁻¹' {s} ∩
      ((fun z : S × X × Y ↦ z.2.2) ⁻¹' {y} ∩ (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x})) =
      (P_SX (s, x)).toReal * (M x y).toReal := by
    have hset : ((fun z : S × X × Y ↦ z.1) ⁻¹' {s} ∩
        ((fun z : S × X × Y ↦ z.2.2) ⁻¹' {y} ∩ (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x})) =
        {(s, x, y)} := by
      ext ⟨s', x', y'⟩; simp [and_comm]
    rw [hset, MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), jointSXY_apply,
      ENNReal.toReal_mul]
  have hX : μ.real ((fun z : S × X × Y ↦ z.2.1) ⁻¹' {x}) = (marginalX P_SX x).toReal := by
    rw [MeasureTheory.measureReal_def,
      ← Measure.map_apply hfX (measurableSet_singleton x),
      PMF.toMeasure_map _ _ hfX, hmapX,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  have hSX : μ.real ((fun z : S × X × Y ↦ z.1) ⁻¹' {s} ∩
      (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x}) = (P_SX (s, x)).toReal := by
    have hpre : (fun z : S × X × Y ↦ z.1) ⁻¹' {s} ∩ (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x} =
        (fun z : S × X × Y ↦ (z.1, z.2.1)) ⁻¹' {(s, x)} := by
      ext ⟨s', x', y'⟩; simp
    have hm : Measurable (fun z : S × X × Y ↦ (z.1, z.2.1)) := hfS.prodMk hfX
    rw [hpre, MeasureTheory.measureReal_def,
      ← Measure.map_apply hm (measurableSet_singleton (s, x)),
      PMF.toMeasure_map _ _ hm, hmapSX,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (s, x))]
  have hYX : μ.real ((fun z : S × X × Y ↦ z.2.2) ⁻¹' {y} ∩
      (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x}) =
      (marginalX P_SX x).toReal * (M x y).toReal := by
    have hpre : (fun z : S × X × Y ↦ z.2.2) ⁻¹' {y} ∩ (fun z : S × X × Y ↦ z.2.1) ⁻¹' {x} =
        (fun z : S × X × Y ↦ (z.2.1, z.2.2)) ⁻¹' {(x, y)} := by
      ext ⟨s', x', y'⟩; simp [and_comm]
    have hm : Measurable (fun z : S × X × Y ↦ (z.2.1, z.2.2)) := measurable_snd
    rw [hpre, MeasureTheory.measureReal_def,
      ← Measure.map_apply hm (measurableSet_singleton (x, y)),
      PMF.toMeasure_map _ _ hm, hmapXY,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
      channelJointPMF_apply, ENNReal.toReal_mul]
  rw [hSXY, hX, hSX, hYX]; ring

end SystemModel

end Papers.arxiv_2406_06990

end

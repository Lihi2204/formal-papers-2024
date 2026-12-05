module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2402_12967.SystemModel

/-!
# Context-Aware Privacy Metrics, Pointwise Maximal Leakage, and Local Differential Privacy

This module formalizes the context-aware and context-free privacy definitions and the discrete
operational characterization of Pointwise Maximal Leakage from Grosse, Saeidian, Sadeghi,
Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`):

1. **Context-aware privacy metrics**: Local Information Privacy (`IsLIP`) and Asymmetric Local
   Information Privacy (`IsALIP`), multiplicative posterior-to-prior characterizations, parameter
   monotonicity, and self-specialization (`isLIP_iff_isALIP_self`, `IsALIP.isLIP_max`).
2. **Operational and information-density Pointwise Maximal Leakage**: Markov chain $U - X - Y$
   (`marginalU`, `posteriorU`, `jointUXYPMF`, `condMutualInfoRVReal_jointUXY_eq_zero`), single-
   attribute leakage (`singlePML`), operational PML (`pmlOperational`), information-density PML
   (`pmlInfoDensity`), their discrete equivalence (`pmlOperational_eq_pmlInfoDensity`), and
   $\varepsilon$-PML (`IsPML`).
3. **Local Differential Privacy and binary witnesses**: Local Differential Privacy (`IsLDP`), its
   implication from ALIP under full prior support (`IsALIP.isLDP`), and separation witnesses on
   `Fin 2` comparing binary randomized response against `idKernel`.

## Main declarations

- `Papers.arxiv_2402_12967.IsLIP`, `Papers.arxiv_2402_12967.IsALIP`: symmetric and asymmetric
  local information privacy predicates and multiplicative characterizations.
- `Papers.arxiv_2402_12967.marginalU`, `Papers.arxiv_2402_12967.posteriorU`,
  `Papers.arxiv_2402_12967.jointUXYPMF`,
  `Papers.arxiv_2402_12967.condMutualInfoRVReal_jointUXY_eq_zero`,
  `Papers.arxiv_2402_12967.singlePML`, `Papers.arxiv_2402_12967.pmlOperational`,
  `Papers.arxiv_2402_12967.pmlInfoDensity`,
  `Papers.arxiv_2402_12967.pmlOperational_eq_pmlInfoDensity`, `Papers.arxiv_2402_12967.IsPML`:
  operational and information-density pointwise maximal leakage and their discrete equivalence.
- `Papers.arxiv_2402_12967.IsLDP`, `Papers.arxiv_2402_12967.IsALIP.isLDP`: local differential
  privacy and its implication from asymmetric local information privacy.

## Source correspondence

From `sections/asym.tex` (`arXiv:2402.12967v1`):

- Local information privacy (LIP): `IsLIP`, `isLIP_iff_mul`, `IsLIP.mono`.
- Asymmetric local information privacy (ALIP): `IsALIP`, `isALIP_iff_forall`, `isALIP_iff_mul`,
  `IsALIP.mono`, `isLIP_iff_isALIP_self`, `IsALIP.isLIP_max`.
- Pointwise maximal leakage (PML): `marginalU`, `posteriorU`, `jointUXYPMF`,
  `condMutualInfoRVReal_jointUXY_eq_zero`, `singlePML`, `pmlOperational`,
  `pmlOperational_eq_iSup_type`, `pmlInfoDensity`, `pmlOperational_eq_pmlInfoDensity`, `IsPML`,
  `isPML_iff_operational`, `isPML_iff_mul`, `IsPML.nonneg`, `IsPML.mono`, `IsLIP.isPML`,
  `IsALIP.isPML`, `isALIP_upper_iff_isPML`.
- Local differential privacy (LDP): `IsLDP`, `isLDP_iff_pointwise`, `isLDP_iff_div`, `IsLDP.mono`,
  `IsALIP.isLDP`, and `Fin 2` witnesses.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory MeasureTheory

namespace Papers.arxiv_2402_12967

section LIPAndALIP

variable {X Y : Type*}

/-- A mechanism $P_{Y|X}$ satisfies $\varepsilon$-local information privacy ($\varepsilon$-LIP)
with respect to prior $P_X$ if $-\varepsilon \le i(x; y) \le \varepsilon$ for all $x \in X$ and
$y \in Y$ with $P_Y(y) > 0$. -/
def IsLIP [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (ε : ℝ) : Prop :=
  ∀ y : Y, 0 < marginalY P_X P_YgX y →
    ∀ x : X, -(ε : EReal) ≤ infoDensity P_X P_YgX x y ∧ infoDensity P_X P_YgX x y ≤ (ε : EReal)

/-- Definitional unfolding of `IsLIP`. -/
lemma isLIP_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (ε : ℝ) :
    IsLIP P_X P_YgX ε =
      (∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, -(ε : EReal) ≤ infoDensity P_X P_YgX x y ∧
          infoDensity P_X P_YgX x y ≤ (ε : EReal)) := rfl

/-- Characterization of `IsLIP`. -/
@[simp, grind =]
lemma isLIP_iff [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ} :
    IsLIP P_X P_YgX ε ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, -(ε : EReal) ≤ infoDensity P_X P_YgX x y ∧
          infoDensity P_X P_YgX x y ≤ (ε : EReal) := Iff.rfl

/-- Multiplicative posterior-to-prior characterization of $\varepsilon$-LIP under full prior
support. -/
lemma isLIP_iff_mul [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hpos : ∀ x : X, 0 < P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y) :
    IsLIP P_X P_YgX ε ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, Real.exp (-ε) * P_X x ≤ posterior P_X P_YgX y x ∧
          posterior P_X P_YgX y x ≤ Real.exp ε * P_X x := by
  rw [isLIP_iff]
  refine forall₂_congr fun y hy ↦ forall_congr' fun x ↦ ?_
  rw [← EReal.coe_neg, coe_le_infoDensity_iff (hpos x) (hPY x y) hy,
    infoDensity_le_coe_iff (hpos x) (hPY x y) hy]

/-- Monotonicity of `IsLIP` in the privacy parameter $\varepsilon$. -/
lemma IsLIP.mono [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsLIP P_X P_YgX ε₁) (hε : ε₁ ≤ ε₂) : IsLIP P_X P_YgX ε₂ := by
  rw [isLIP_iff] at h ⊢
  have hcoe : (ε₁ : EReal) ≤ (ε₂ : EReal) := EReal.coe_le_coe_iff.mpr hε
  have hneg : -(ε₂ : EReal) ≤ -(ε₁ : EReal) := EReal.neg_le_neg_iff.mpr hcoe
  exact fun y hy x ↦ ⟨hneg.trans (h y hy x).1, (h y hy x).2.trans hcoe⟩

/-- A mechanism $P_{Y|X}$ satisfies $(\varepsilon_l, \varepsilon_u)$-asymmetric local information
privacy ($(\varepsilon_l, \varepsilon_u)$-ALIP) with respect to prior $P_X$ if
$-\varepsilon_l \le \min_{x \in X} i(x; y)$ and $\max_{x \in X} i(x; y) \le \varepsilon_u$
for all $y \in Y$ with $P_Y(y) > 0$. -/
def IsALIP [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ)
    (ε_l ε_u : ℝ) : Prop :=
  ∀ y : Y, 0 < marginalY P_X P_YgX y →
    -(ε_l : EReal) ≤ minInfoDensity P_X P_YgX y ∧ maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)

/-- Definitional unfolding of `IsALIP`. -/
lemma isALIP_def [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (ε_l ε_u : ℝ) :
    IsALIP P_X P_YgX ε_l ε_u =
      (∀ y : Y, 0 < marginalY P_X P_YgX y →
        -(ε_l : EReal) ≤ minInfoDensity P_X P_YgX y ∧
          maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)) := rfl

/-- Characterization of `IsALIP`. -/
@[simp, grind =]
lemma isALIP_iff [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε_l ε_u : ℝ} :
    IsALIP P_X P_YgX ε_l ε_u ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        -(ε_l : EReal) ≤ minInfoDensity P_X P_YgX y ∧
          maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal) := Iff.rfl

/-- Pointwise characterization of $(\varepsilon_l, \varepsilon_u)$-ALIP across all $x \in X$. -/
lemma isALIP_iff_forall [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (ε_l ε_u : ℝ) :
    IsALIP P_X P_YgX ε_l ε_u ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, -(ε_l : EReal) ≤ infoDensity P_X P_YgX x y ∧
          infoDensity P_X P_YgX x y ≤ (ε_u : EReal) := by
  rw [isALIP_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [le_minInfoDensity_iff, maxInfoDensity_le_iff, ← forall_and]

/-- Multiplicative posterior-to-prior characterization of $(\varepsilon_l, \varepsilon_u)$-ALIP
under full prior support. -/
lemma isALIP_iff_mul [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {ε_l ε_u : ℝ} (hpos : ∀ x : X, 0 < P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y) :
    IsALIP P_X P_YgX ε_l ε_u ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, Real.exp (-ε_l) * P_X x ≤ posterior P_X P_YgX y x ∧
          posterior P_X P_YgX y x ≤ Real.exp ε_u * P_X x := by
  rw [isALIP_iff_forall]
  refine forall₂_congr fun y hy ↦ forall_congr' fun x ↦ ?_
  rw [← EReal.coe_neg, coe_le_infoDensity_iff (hpos x) (hPY x y) hy,
    infoDensity_le_coe_iff (hpos x) (hPY x y) hy]

/-- Monotonicity of `IsALIP` in both privacy parameters $\varepsilon_l$ and $\varepsilon_u$. -/
lemma IsALIP.mono [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {ε_l₁ ε_l₂ ε_u₁ ε_u₂ : ℝ} (h : IsALIP P_X P_YgX ε_l₁ ε_u₁)
    (hl : ε_l₁ ≤ ε_l₂) (hu : ε_u₁ ≤ ε_u₂) :
    IsALIP P_X P_YgX ε_l₂ ε_u₂ := by
  rw [isALIP_iff_forall] at h ⊢
  have hcoeu : (ε_u₁ : EReal) ≤ (ε_u₂ : EReal) := EReal.coe_le_coe_iff.mpr hu
  have hnegl : -(ε_l₂ : EReal) ≤ -(ε_l₁ : EReal) :=
    EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hl)
  exact fun y hy x ↦ ⟨hnegl.trans (h y hy x).1, (h y hy x).2.trans hcoeu⟩

/-- Symmetric $\varepsilon$-LIP is equivalent to $(\varepsilon, \varepsilon)$-ALIP. -/
lemma isLIP_iff_isALIP_self [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (ε : ℝ) :
    IsLIP P_X P_YgX ε ↔ IsALIP P_X P_YgX ε ε := by
  rw [isLIP_iff, isALIP_iff_forall]

/-- Any $(\varepsilon_l, \varepsilon_u)$-ALIP mechanism satisfies $\max\{\varepsilon_l,
\varepsilon_u\}$-LIP. -/
lemma IsALIP.isLIP_max [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {ε_l ε_u : ℝ} (h : IsALIP P_X P_YgX ε_l ε_u) :
    IsLIP P_X P_YgX (max ε_l ε_u) :=
  (isLIP_iff_isALIP_self P_X P_YgX (max ε_l ε_u)).mpr
    (h.mono (le_max_left ε_l ε_u) (le_max_right ε_l ε_u))

end LIPAndALIP

section PointwiseMaximalLeakage

variable {U X Y : Type*}

/-- Marginal distribution $P_U(u) = \sum_{x \in X} P_X(x) P_{U|X}(u \mid x)$ of an attribute $U$
induced by prior $P_X$ and Markov kernel $P_{U|X}$. -/
def marginalU [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) (u : U) : ℝ :=
  ∑ x : X, P_X x * P_UgX x u

/-- Definitional unfolding of `marginalU`. -/
lemma marginalU_def [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) :
    marginalU P_X P_UgX = fun u ↦ ∑ x : X, P_X x * P_UgX x u := rfl

/-- Pointwise evaluation of `marginalU`. -/
@[grind =]
lemma marginalU_apply [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) (u : U) :
    marginalU P_X P_UgX u = ∑ x : X, P_X x * P_UgX x u := rfl

/-- Posterior distribution $P_{U|Y=y}(u)$ under the Markov chain $U - X - Y$. -/
def posteriorU [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ)
    (y : Y) (u : U) : ℝ :=
  (∑ x : X, P_X x * P_UgX x u * P_YgX x y) / marginalY P_X P_YgX y

/-- Definitional unfolding of `posteriorU`. -/
lemma posteriorU_def [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ) :
    posteriorU P_X P_UgX P_YgX =
      fun y u ↦ (∑ x : X, P_X x * P_UgX x u * P_YgX x y) / marginalY P_X P_YgX y := rfl

/-- Pointwise evaluation of `posteriorU`. -/
@[grind =]
lemma posteriorU_apply [Fintype X] (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ)
    (y : Y) (u : U) :
    posteriorU P_X P_UgX P_YgX y u =
      (∑ x : X, P_X x * P_UgX x u * P_YgX x y) / marginalY P_X P_YgX y := rfl

/-- Under $U - X - Y$, $P_{U|Y=y}(u) = \sum_{x \in X} P_{X|Y=y}(x) P_{U|X}(u \mid x)$. -/
lemma posteriorU_eq_sum_posterior_mul [Fintype X]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (u : U) :
    posteriorU P_X P_UgX P_YgX y u = ∑ x : X, posterior P_X P_YgX y x * P_UgX x u := by
  rw [posteriorU_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [posterior_apply]
  ring

/-- Joint probability mass function on $U \times X \times Y$ for the Markov chain $U - X - Y$. -/
def jointUXYPMF [Fintype U] [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX)
    (hPY : IsDiscreteMarkovKernel P_YgX) : PMF (U × X × Y) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal (P_X ω.2.1 * P_UgX ω.2.1 ω.1 * P_YgX ω.2.1 ω.2.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
        mul_nonneg (mul_nonneg (hPX.nonneg ω.2.1) (hPU.nonneg ω.2.1 ω.1))
          (hPY.nonneg ω.2.1 ω.2.2))]
      have hsum :
          (∑ ω : U × X × Y, P_X ω.2.1 * P_UgX ω.2.1 ω.1 * P_YgX ω.2.1 ω.2.2) = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        calc ∑ x : X, ∑ u : U, ∑ y : Y, P_X x * P_UgX x u * P_YgX x y
            = ∑ x : X, ∑ u : U, (P_X x * P_UgX x u) * ∑ y : Y, P_YgX x y :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦
                (Finset.mul_sum Finset.univ (P_YgX x) (P_X x * P_UgX x u)).symm
          _ = ∑ x : X, P_X x * ∑ u : U, P_UgX x u :=
              Finset.sum_congr rfl fun x _ ↦ by
                simp_rw [hPY.sum_eq_one x, mul_one, ← Finset.mul_sum]
          _ = 1 := by simp_rw [hPU.sum_eq_one, mul_one, hPX.sum_eq_one]
      rw [hsum, ENNReal.ofReal_one])

/-- Pointwise evaluation of `jointUXYPMF`. -/
@[grind =]
lemma jointUXYPMF_apply [Fintype U] [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX)
    (hPY : IsDiscreteMarkovKernel P_YgX) (u : U) (x : X) (y : Y) :
    jointUXYPMF hPX hPU hPY (u, x, y) =
      ENNReal.ofReal (P_X x * P_UgX x u * P_YgX x y) := rfl

private lemma measureReal_jointUXY_filter [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (p : U × X × Y → Prop) [DecidablePred p] :
    (jointUXYPMF hPX hPU hPY).toMeasure.real {ω : U × X × Y | p ω} =
      ∑ u : U, ∑ x : X, ∑ y : Y,
        if p (u, x, y) then P_X x * P_UgX x u * P_YgX x y else 0 := by
  have hset : ({ω : U × X × Y | p ω} : Set (U × X × Y)) =
      ((Finset.univ.filter p : Finset (U × X × Y)) : Set (U × X × Y)) := by
    ext ω
    simp
  rw [hset, measureReal_finset_eq_sum_singleton]
  have hcongr :
      ∑ ω ∈ Finset.univ.filter p, (jointUXYPMF hPX hPU hPY).toMeasure.real {ω} =
        ∑ ω ∈ Finset.univ.filter p, P_X ω.2.1 * P_UgX ω.2.1 ω.1 * P_YgX ω.2.1 ω.2.2 := by
    refine Finset.sum_congr rfl fun ⟨u, x, y⟩ _ ↦ ?_
    rw [Measure.real, (jointUXYPMF hPX hPU hPY).toMeasure_apply_singleton _
      (measurableSet_singleton _), jointUXYPMF_apply]
    exact ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (hPX.nonneg x) (hPU.nonneg x u)) (hPY.nonneg x y))
  rw [hcongr, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

/-- Markov-chain conditional independence verification: for `jointUXYPMF hPX hPU hPY`, the
conditional mutual information $I(U; Y \mid X)$ vanishes identically. -/
theorem condMutualInfoRVReal_jointUXY_eq_zero
    [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX)
    (hPY : IsDiscreteMarkovKernel P_YgX) :
    InformationTheory.condMutualInfoRVReal
      Prod.fst (Prod.snd ∘ Prod.snd) (Prod.fst ∘ Prod.snd)
      (jointUXYPMF hPX hPU hPY).toMeasure = 0 := by
  classical
  rw [condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable]
  intro u y x
  have hUXY :
      (Prod.fst ⁻¹' ({u} : Set U) ∩
        ((Prod.snd ∘ Prod.snd) ⁻¹' ({y} : Set Y) ∩ (Prod.fst ∘ Prod.snd) ⁻¹' ({x} : Set X))) =
        ({(u, x, y)} : Set (U × X × Y)) := by
    ext ⟨u', x', y'⟩
    simp [eq_comm]
    tauto
  have hpt : (jointUXYPMF hPX hPU hPY).toMeasure.real {(u, x, y)} =
      P_X x * P_UgX x u * P_YgX x y := by
    rw [Measure.real, (jointUXYPMF hPX hPU hPY).toMeasure_apply_singleton _
      (measurableSet_singleton _), jointUXYPMF_apply]
    exact ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (hPX.nonneg x) (hPU.nonneg x u)) (hPY.nonneg x y))
  have hmW :
      (jointUXYPMF hPX hPU hPY).toMeasure.real ((Prod.fst ∘ Prod.snd) ⁻¹' ({x} : Set X)) =
        P_X x := by
    change (jointUXYPMF hPX hPU hPY).toMeasure.real {ω : U × X × Y | ω.2.1 = x} = P_X x
    rw [measureReal_jointUXY_filter]
    have hxsum :
        (∑ u' : U, ∑ x' : X, ∑ y' : Y,
          if x' = x then P_X x' * P_UgX x' u' * P_YgX x' y' else 0) =
          ∑ u' : U, ∑ y' : Y, P_X x * P_UgX x u' * P_YgX x y' :=
      Finset.sum_congr rfl fun u' _ ↦ by
        rw [Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦
          ite_eq_right (fun h ↦ absurd h hx')) (fun h ↦ absurd (Finset.mem_univ x) h)]
        simp
    rw [hxsum]
    calc ∑ u' : U, ∑ y' : Y, P_X x * P_UgX x u' * P_YgX x y'
        = ∑ u' : U, (P_X x * P_UgX x u') * ∑ y' : Y, P_YgX x y' :=
          Finset.sum_congr rfl fun u' _ ↦ (Finset.mul_sum Finset.univ (P_YgX x) _).symm
      _ = P_X x := by
          simp_rw [hPY.sum_eq_one x, mul_one, ← Finset.mul_sum, hPU.sum_eq_one x, mul_one]
  have hmUW :
      (jointUXYPMF hPX hPU hPY).toMeasure.real
        (Prod.fst ⁻¹' ({u} : Set U) ∩ (Prod.fst ∘ Prod.snd) ⁻¹' ({x} : Set X)) =
        P_X x * P_UgX x u := by
    change (jointUXYPMF hPX hPU hPY).toMeasure.real
      {ω : U × X × Y | ω.1 = u ∧ ω.2.1 = x} = P_X x * P_UgX x u
    rw [measureReal_jointUXY_filter, Finset.sum_eq_single u
      (fun u' _ hu' ↦ Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦
        ite_eq_right (fun h ↦ absurd h.1 hu')) (fun h ↦ absurd (Finset.mem_univ u) h),
      Finset.sum_eq_single x
        (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦ ite_eq_right (fun h ↦ absurd h.2 hx'))
        (fun h ↦ absurd (Finset.mem_univ x) h)]
    simp only [↓reduceIte, and_self]
    rw [← Finset.mul_sum, hPY.sum_eq_one x, mul_one]
  have hmVW :
      (jointUXYPMF hPX hPU hPY).toMeasure.real
        ((Prod.snd ∘ Prod.snd) ⁻¹' ({y} : Set Y) ∩ (Prod.fst ∘ Prod.snd) ⁻¹' ({x} : Set X)) =
        P_X x * P_YgX x y := by
    change (jointUXYPMF hPX hPU hPY).toMeasure.real
      {ω : U × X × Y | ω.2.2 = y ∧ ω.2.1 = x} = P_X x * P_YgX x y
    rw [measureReal_jointUXY_filter]
    have hyx :
        (∑ u' : U, ∑ x' : X, ∑ y' : Y,
          if y' = y ∧ x' = x then P_X x' * P_UgX x' u' * P_YgX x' y' else 0) =
          ∑ u' : U, P_X x * P_UgX x u' * P_YgX x y :=
      Finset.sum_congr rfl fun u' _ ↦ by
        rw [Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦
          ite_eq_right (fun h ↦ absurd h.2 hx')) (fun h ↦ absurd (Finset.mem_univ x) h),
          Finset.sum_eq_single y (fun y' _ hy' ↦ ite_eq_right (fun h ↦ absurd h.1 hy'))
            (fun h ↦ absurd (Finset.mem_univ y) h)]
        simp
    rw [hyx, ← Finset.sum_mul, ← Finset.mul_sum, hPU.sum_eq_one x, mul_one]
  rw [hUXY, hpt, hmW, hmUW, hmVW]
  ring

/-- Single-attribute operational leakage
$\log(\max_{u \in U} P_{U|Y=y}(u) / \max_{u \in U} P_U(u))$ along $U - X - Y$. -/
def singlePML [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) : EReal :=
  ENNReal.log
    (ENNReal.ofReal (pMax (posteriorU P_X P_UgX P_YgX y)) /
      ENNReal.ofReal (pMax (marginalU P_X P_UgX)))

/-- Definitional unfolding of `singlePML`. -/
lemma singlePML_def [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) :
    singlePML P_X P_YgX P_UgX y =
      ENNReal.log
        (ENNReal.ofReal (pMax (posteriorU P_X P_UgX P_YgX y)) /
          ENNReal.ofReal (pMax (marginalU P_X P_UgX))) := rfl

/-- Operational Pointwise Maximal Leakage $\ell(X \to y)$ as the supremum of `singlePML`
over all finite nonempty alphabets `Fin n` and discrete Markov kernels $P_{U|X}$. -/
def pmlOperational [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) : EReal :=
  ⨆ (n : ℕ) (_ : NeZero n)
    (P_UgX : {K : X → Fin n → ℝ // InformationTheory.IsDiscreteMarkovKernel K}),
    singlePML P_X P_YgX P_UgX.1 y

/-- Definitional unfolding of `pmlOperational`. -/
lemma pmlOperational_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    pmlOperational P_X P_YgX y =
      ⨆ (n : ℕ) (_ : NeZero n)
        (P_UgX : {K : X → Fin n → ℝ // InformationTheory.IsDiscreteMarkovKernel K}),
        singlePML P_X P_YgX P_UgX.1 y := rfl

private lemma singlePML_le_pmlOperational [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (n : ℕ) [hn : NeZero n]
    (P_UgX : X → Fin n → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX) :
    singlePML P_X P_YgX P_UgX y ≤ pmlOperational P_X P_YgX y := by
  rw [pmlOperational_def]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ⟨P_UgX, hPU⟩ le_rfl))

private lemma pMax_comp_equiv {U V : Type*} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (f : U → ℝ) (e : U ≃ V) : pMax (fun v ↦ f (e.symm v)) = pMax f := by
  apply le_antisymm
  · rw [pMax_le_iff]
    intro v
    exact le_pMax f (e.symm v)
  · rw [pMax_le_iff]
    intro u
    simpa using le_pMax (fun v ↦ f (e.symm v)) (e u)

/-- Equivalence between `pmlOperational` and the supremum over arbitrary finite nonempty types
`U : Type` and discrete Markov kernels $P_{U|X}$. -/
theorem pmlOperational_eq_iSup_type [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    pmlOperational P_X P_YgX y =
      ⨆ (U : Type) (_ : Fintype U) (_ : Nonempty U)
        (P_UgX : {K : X → U → ℝ // InformationTheory.IsDiscreteMarkovKernel K}),
        singlePML P_X P_YgX P_UgX.1 y := by
  apply le_antisymm
  · rw [pmlOperational_def]
    exact iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦
      le_iSup_of_le (Fin n) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup_of_le P_UgX le_rfl)))
  · refine iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦ ?_
    let n := Fintype.card U
    have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
    let e : U ≃ Fin n := Fintype.equivFin U
    let Q : X → Fin n → ℝ := fun x i ↦ P_UgX.1 x (e.symm i)
    have hQ : IsDiscreteMarkovKernel Q := by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      refine ⟨fun x i ↦ P_UgX.2.nonneg x (e.symm i), fun x ↦ ?_⟩
      simpa [Q] using (Equiv.sum_comp e.symm (P_UgX.1 x)).trans (P_UgX.2.sum_eq_one x)
    have hmarg_fun : marginalU P_X Q = fun i ↦ marginalU P_X P_UgX.1 (e.symm i) := by
      ext i
      simp [Q, marginalU_apply]
    have hmarg : pMax (marginalU P_X Q) = pMax (marginalU P_X P_UgX.1) :=
      hmarg_fun ▸ pMax_comp_equiv (marginalU P_X P_UgX.1) e
    have hpost_fun :
        posteriorU P_X Q P_YgX y = fun i ↦ posteriorU P_X P_UgX.1 P_YgX y (e.symm i) := by
      ext i
      simp [Q, posteriorU_apply]
    have hpost : pMax (posteriorU P_X Q P_YgX y) = pMax (posteriorU P_X P_UgX.1 P_YgX y) :=
      hpost_fun ▸ pMax_comp_equiv (posteriorU P_X P_UgX.1 P_YgX y) e
    have hsingle : singlePML P_X P_YgX P_UgX.1 y = singlePML P_X P_YgX Q y := by
      rw [singlePML_def, singlePML_def, hmarg, hpost]
    exact hsingle ▸ singlePML_le_pmlOperational P_X P_YgX y n Q hQ

/-- Information-density formula for Pointwise Maximal Leakage:
$\ell(X \to y) = \max_{x \in \mathrm{supp}(P_X)} i(x; y)$ over $\{x \in X \mid 0 < P_X(x)\}$. -/
def pmlInfoDensity [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X)
    (y : Y) : EReal :=
  let supp := Finset.univ.filter (fun x : X ↦ 0 < P_X x)
  have hsupp : supp.Nonempty := by
    obtain ⟨x, hx⟩ := hPX.exists_pos
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  supp.sup' hsupp fun x ↦ infoDensity P_X P_YgX x y

/-- Definitional unfolding of `pmlInfoDensity`. -/
lemma pmlInfoDensity_def [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X) (y : Y) :
    pmlInfoDensity P_X P_YgX hPX y =
      (Finset.univ.filter (fun x : X ↦ 0 < P_X x)).sup'
        (by
          obtain ⟨x, hx⟩ := hPX.exists_pos
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
        fun x ↦ infoDensity P_X P_YgX x y := rfl

/-- For every $x$ with $0 < P_X(x)$,
`infoDensity P_X P_YgX x y ≤ pmlInfoDensity P_X P_YgX hPX y`. -/
lemma le_pmlInfoDensity [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X)
    {x : X} (hx : 0 < P_X x) (y : Y) :
    infoDensity P_X P_YgX x y ≤ pmlInfoDensity P_X P_YgX hPX y := by
  rw [pmlInfoDensity_def]
  exact Finset.le_sup' (fun x' ↦ infoDensity P_X P_YgX x' y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Upper-bound characterization of `pmlInfoDensity`. -/
lemma pmlInfoDensity_le_iff [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X)
    (y : Y) (c : EReal) :
    pmlInfoDensity P_X P_YgX hPX y ≤ c ↔
      ∀ x : X, 0 < P_X x → infoDensity P_X P_YgX x y ≤ c := by
  refine ⟨fun h x hx ↦ (le_pmlInfoDensity P_X P_YgX hPX hx y).trans h, fun h ↦ ?_⟩
  rw [pmlInfoDensity_def]
  exact Finset.sup'_le _ _ fun x hx ↦ h x (Finset.mem_filter.mp hx).2

/-- Existence of $x \in X$ with $P_X(x) > 0$ attaining
`infoDensity P_X P_YgX x y = pmlInfoDensity P_X P_YgX hPX y`. -/
lemma exists_eq_pmlInfoDensity [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X) (y : Y) :
    ∃ x : X, 0 < P_X x ∧ infoDensity P_X P_YgX x y = pmlInfoDensity P_X P_YgX hPX y := by
  rw [pmlInfoDensity_def]
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup'
    (by
      obtain ⟨x₀, hx₀⟩ := hPX.exists_pos
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩)
    (fun x' ↦ infoDensity P_X P_YgX x' y)
  exact ⟨x, (Finset.mem_filter.mp hx).2, heq.symm⟩

/-- Support supremum `pmlInfoDensity` is bounded above by the global supremum `maxInfoDensity`. -/
lemma pmlInfoDensity_le_maxInfoDensity [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X) (y : Y) :
    pmlInfoDensity P_X P_YgX hPX y ≤ maxInfoDensity P_X P_YgX y :=
  (pmlInfoDensity_le_iff P_X P_YgX hPX y _).mpr fun x _ ↦ le_maxInfoDensity P_X P_YgX y x

/-- Under full prior support $\forall x, 0 < P_X(x)$, `pmlInfoDensity` equals `maxInfoDensity`. -/
lemma pmlInfoDensity_eq_maxInfoDensity_of_pos [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (hPX : ProbabilityTheory.IsProbDist P_X)
    (hpos : ∀ x : X, 0 < P_X x) (y : Y) :
    pmlInfoDensity P_X P_YgX hPX y = maxInfoDensity P_X P_YgX y :=
  le_antisymm (pmlInfoDensity_le_maxInfoDensity P_X P_YgX hPX y)
    ((maxInfoDensity_le_iff P_X P_YgX y _).mpr fun x ↦ le_pmlInfoDensity P_X P_YgX hPX (hpos x) y)

/-- For any prior $P_X$ and nonnegative kernel $P_{Y|X}$, if $P_Y(y) > 0$ then
`0 ≤ pmlInfoDensity P_X P_YgX hPX y`. -/
lemma pmlInfoDensity_nonneg [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ProbabilityTheory.IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    0 ≤ pmlInfoDensity P_X P_YgX hPX y := by
  obtain ⟨x, hxpos, h0⟩ := exists_support_infoDensity_nonneg hPX hPY hy
  exact h0.trans (le_pmlInfoDensity P_X P_YgX hPX hxpos y)

private lemma singlePML_le_pmlInfoDensity [Fintype X] [Fintype U] [Nonempty U]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {P_UgX : X → U → ℝ}
    (hPX : ProbabilityTheory.IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    (hPU : IsDiscreteMarkovKernel P_UgX) {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    singlePML P_X P_YgX P_UgX y ≤ pmlInfoDensity P_X P_YgX hPX y := by
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := exists_eq_pmlInfoDensity P_X P_YgX hPX y
  rw [← hx₀_eq, singlePML_def, infoDensity_def]
  set r : ℝ := posterior P_X P_YgX y x₀ / P_X x₀
  have hr_nonneg : 0 ≤ r :=
    div_nonneg ((isProbDist_posterior hPX.nonneg hPY hy).nonneg x₀) hx₀_pos.le
  have hr_enn :
      ENNReal.ofReal (posterior P_X P_YgX y x₀) / ENNReal.ofReal (P_X x₀) = ENNReal.ofReal r :=
    (ENNReal.ofReal_div_of_pos hx₀_pos).symm
  rw [hr_enn]
  refine ENNReal.log_le_log ?_
  have hpost_le : ∀ x : X, posterior P_X P_YgX y x ≤ r * P_X x := by
    intro x
    rcases eq_or_lt_of_le (hPX.nonneg x) with hx0 | hxpos
    · rw [posterior_eq_zero_of_prior_zero P_X P_YgX y hx0.symm, ← hx0, mul_zero]
    · have hle_id : infoDensity P_X P_YgX x y ≤ infoDensity P_X P_YgX x₀ y :=
        (le_pmlInfoDensity P_X P_YgX hPX hxpos y).trans hx₀_eq.symm.le
      rw [infoDensity_def, infoDensity_def, hr_enn, ENNReal.log_le_log_iff,
        ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hxpos).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul hr_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_nonneg hxpos.le)] at hle_id
      exact hle_id
  have hpostU_le : pMax (posteriorU P_X P_UgX P_YgX y) ≤ r * pMax (marginalU P_X P_UgX) := by
    rw [pMax_le_iff]
    intro u
    rw [posteriorU_eq_sum_posterior_mul]
    calc ∑ x : X, posterior P_X P_YgX y x * P_UgX x u
        ≤ ∑ x : X, (r * P_X x) * P_UgX x u :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hpost_le x) (hPU.nonneg x u)
      _ = r * marginalU P_X P_UgX u := by
          rw [marginalU_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ r * pMax (marginalU P_X P_UgX) :=
          mul_le_mul_of_nonneg_left (le_pMax (marginalU P_X P_UgX) u) hr_nonneg
  have hmargU_pos : 0 < pMax (marginalU P_X P_UgX) :=
    pMax_pos_of_isProbDist (isProbDist_marginalY hPX hPU)
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hmargU_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_nonneg hmargU_pos.le)]
  exact hpostU_le

/-- Discrete Pointwise Maximal Leakage characterization (Saeidian et al.): for any prior $P_X$,
nonnegative kernel $P_{Y|X}$, and outcome $y \in Y$ with $P_Y(y) > 0$,
`pmlOperational P_X P_YgX y = pmlInfoDensity P_X P_YgX hPX y`. -/
theorem pmlOperational_eq_pmlInfoDensity [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ProbabilityTheory.IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    pmlOperational P_X P_YgX y = pmlInfoDensity P_X P_YgX hPX y := by
  classical
  apply le_antisymm
  · rw [pmlOperational_def]
    exact iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦
      singlePML_le_pmlInfoDensity hPX hPY P_UgX.2 hy
  · obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := exists_eq_pmlInfoDensity P_X P_YgX hPX y
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / P_X x₀)
    have hk_pos_real : (0 : ℝ) < k := lt_trans (one_div_pos.mpr hx₀_pos) hk_gt
    let Q : X → Fin (k + 1) → ℝ := fun x u ↦
      if x = x₀ then (if u = 0 then 1 else 0) else (if u = 0 then 0 else 1 / (k : ℝ))
    have hQ : IsDiscreteMarkovKernel Q := by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      refine ⟨fun x u ↦ ?_, fun x ↦ ?_⟩
      · dsimp [Q]
        by_cases hx : x = x₀
        · rw [ite_eq_left hx]
          by_cases hu : u = 0
          · rw [ite_eq_left hu]
            positivity
          · rw [ite_eq_right hu]
        · rw [ite_eq_right hx]
          by_cases hu : u = 0
          · rw [ite_eq_left hu]
          · rw [ite_eq_right hu]
            positivity
      · by_cases hx : x = x₀
        · subst hx
          simp [Q]
        · simp only [Q, hx, ↓reduceIte, Fin.sum_univ_succ, Fin.succ_ne_zero, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, zero_add]
          exact mul_one_div_cancel hk_pos_real.ne'
    have hmarg0 : marginalU P_X Q 0 = P_X x₀ := by simp [marginalU_apply, Q]
    have hmarg_succ : ∀ j : Fin k, marginalU P_X Q j.succ = (1 - P_X x₀) / (k : ℝ) := fun j ↦ by
      have herase : ∑ x ∈ Finset.univ.erase x₀, P_X x = 1 - P_X x₀ := by
        linarith [Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x₀), hPX.sum_eq_one]
      calc marginalU P_X Q j.succ
          = ∑ x : X, if x ≠ x₀ then P_X x * (1 / (k : ℝ)) else 0 := by
            rw [marginalU_apply]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x = x₀
            · simp [Q, hx]
            · simp [Q, hx]
        _ = (∑ x ∈ Finset.univ.erase x₀, P_X x) * (1 / (k : ℝ)) := by
            rw [← Finset.sum_filter, ← Finset.sum_mul]
            refine congrArg (· * _) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
            ext x
            simp [and_comm]
        _ = (1 - P_X x₀) / (k : ℝ) := by rw [herase, mul_one_div]
    have hpMax_marg : pMax (marginalU P_X Q) = P_X x₀ := by
      apply le_antisymm _ (hmarg0 ▸ le_pMax (marginalU P_X Q) 0)
      rw [pMax_le_iff]
      refine Fin.cases (by rw [hmarg0]) fun j ↦ ?_
      rw [hmarg_succ j]
      have h2 : 1 / (k : ℝ) ≤ P_X x₀ := by
        rw [div_le_iff₀ hk_pos_real, mul_comm]
        exact ((div_lt_iff₀ hx₀_pos).mp hk_gt).le
      exact (div_le_div_of_nonneg_right (by linarith [hPX.nonneg x₀]) hk_pos_real.le).trans h2
    have hpost0 : posteriorU P_X Q P_YgX y 0 = posterior P_X P_YgX y x₀ := by
      simp [posteriorU_apply, posterior_apply, Q]
    have hpost_le : posterior P_X P_YgX y x₀ ≤ pMax (posteriorU P_X Q P_YgX y) :=
      hpost0 ▸ le_pMax (posteriorU P_X Q P_YgX y) 0
    have hsingle_ge : pmlInfoDensity P_X P_YgX hPX y ≤ singlePML P_X P_YgX Q y := by
      rw [← hx₀_eq, infoDensity_def, singlePML_def, hpMax_marg]
      exact ENNReal.log_le_log (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hpost_le) _)
    exact hsingle_ge.trans (singlePML_le_pmlOperational P_X P_YgX y (k + 1) Q hQ)

/-- A mechanism $P_{Y|X}$ satisfies $\varepsilon$-pointwise maximal leakage ($\varepsilon$-PML)
with respect to prior $P_X$ if $\mathrm{pmlInfoDensity}(P_X, P_{Y|X}, y) \le \varepsilon$ for all
$y \in Y$ with $P_Y(y) > 0$. -/
def IsPML [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ)
    (hPX : ProbabilityTheory.IsProbDist P_X) (ε : ℝ) : Prop :=
  ∀ y : Y, 0 < marginalY P_X P_YgX y → pmlInfoDensity P_X P_YgX hPX y ≤ (ε : EReal)

/-- Definitional unfolding of `IsPML`. -/
lemma isPML_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ)
    (hPX : ProbabilityTheory.IsProbDist P_X) (ε : ℝ) :
    IsPML P_X P_YgX hPX ε =
      (∀ y : Y, 0 < marginalY P_X P_YgX y → pmlInfoDensity P_X P_YgX hPX y ≤ (ε : EReal)) := rfl

/-- Characterization of `IsPML`. -/
@[simp, grind =]
lemma isPML_iff [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {hPX : ProbabilityTheory.IsProbDist P_X} {ε : ℝ} :
    IsPML P_X P_YgX hPX ε ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y → pmlInfoDensity P_X P_YgX hPX y ≤ (ε : EReal) := Iff.rfl

/-- Operational characterization of $\varepsilon$-PML via `pmlOperational`. -/
lemma isPML_iff_operational [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {hPX : ProbabilityTheory.IsProbDist P_X} (hPY : ∀ x y, 0 ≤ P_YgX x y) {ε : ℝ} :
    IsPML P_X P_YgX hPX ε ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y → pmlOperational P_X P_YgX y ≤ (ε : EReal) := by
  rw [isPML_iff]
  exact forall₂_congr fun y hy ↦ by rw [pmlOperational_eq_pmlInfoDensity hPX hPY hy]

/-- Multiplicative posterior-to-prior characterization of $\varepsilon$-PML. -/
lemma isPML_iff_mul [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {hPX : ProbabilityTheory.IsProbDist P_X} (hPY : ∀ x y, 0 ≤ P_YgX x y) {ε : ℝ} :
    IsPML P_X P_YgX hPX ε ↔
      ∀ y : Y, 0 < marginalY P_X P_YgX y →
        ∀ x : X, posterior P_X P_YgX y x ≤ Real.exp ε * P_X x := by
  rw [isPML_iff]
  refine forall₂_congr fun y hy ↦ ?_
  rw [pmlInfoDensity_le_iff]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ (infoDensity_le_coe_iff hx (hPY x y) hy).mpr (h x)⟩
  rcases eq_or_lt_of_le (hPX.nonneg x) with hx0 | hxpos
  · rw [posterior_eq_zero_of_prior_zero P_X P_YgX y hx0.symm, ← hx0, mul_zero]
  · exact (infoDensity_le_coe_iff hxpos (hPY x y) hy).mp (h x hxpos)

/-- For any discrete Markov kernel $P_{Y|X}$, $\varepsilon$-PML implies $0 \le \varepsilon$. -/
lemma IsPML.nonneg [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {hPX : ProbabilityTheory.IsProbDist P_X} {ε : ℝ}
    (hPY : IsDiscreteMarkovKernel P_YgX) (h : IsPML P_X P_YgX hPX ε) : 0 ≤ ε := by
  obtain ⟨y, hy⟩ := exists_marginalY_pos hPX hPY
  exact EReal.coe_le_coe_iff.mp ((pmlInfoDensity_nonneg hPX hPY.nonneg hy).trans (h y hy))

/-- Monotonicity of `IsPML` in the privacy parameter $\varepsilon$. -/
lemma IsPML.mono [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {hPX : ProbabilityTheory.IsProbDist P_X} {ε₁ ε₂ : ℝ}
    (h : IsPML P_X P_YgX hPX ε₁) (hε : ε₁ ≤ ε₂) : IsPML P_X P_YgX hPX ε₂ := fun y hy ↦
  (h y hy).trans (EReal.coe_le_coe_iff.mpr hε)

/-- Every $\varepsilon$-LIP mechanism satisfies $\varepsilon$-PML. -/
lemma IsLIP.isPML [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (h : IsLIP P_X P_YgX ε) (hPX : ProbabilityTheory.IsProbDist P_X) :
    IsPML P_X P_YgX hPX ε := fun y hy ↦
  (pmlInfoDensity_le_iff P_X P_YgX hPX y ε).mpr fun x _ ↦ (h y hy x).2

/-- Every $(\varepsilon_l, \varepsilon_u)$-ALIP mechanism satisfies $\varepsilon_u$-PML. -/
lemma IsALIP.isPML [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {ε_l ε_u : ℝ} (h : IsALIP P_X P_YgX ε_l ε_u) (hPX : ProbabilityTheory.IsProbDist P_X) :
    IsPML P_X P_YgX hPX ε_u := fun y hy ↦
  (pmlInfoDensity_le_maxInfoDensity P_X P_YgX hPX y).trans (h y hy).2

/-- Under full prior support $\forall x, 0 < P_X(x)$, the upper bound of ALIP is equivalent to
$\varepsilon_u$-PML. -/
lemma isALIP_upper_iff_isPML [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ProbabilityTheory.IsProbDist P_X) (hpos : ∀ x : X, 0 < P_X x) (ε_u : ℝ) :
    (∀ y : Y, 0 < marginalY P_X P_YgX y → maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)) ↔
      IsPML P_X P_YgX hPX ε_u := by
  rw [isPML_iff]
  exact forall₂_congr fun y _ ↦ by rw [pmlInfoDensity_eq_maxInfoDensity_of_pos P_X P_YgX hPX hpos y]

end PointwiseMaximalLeakage

section LocalDifferentialPrivacy

variable {X Y : Type*}

/-- A mechanism $P_{Y|X}$ satisfies $\varepsilon$-local differential privacy ($\varepsilon$-LDP)
if it satisfies $\varepsilon$-pure differential privacy with respect to the complete relation on
$X$. -/
def IsLDP (P_YgX : X → Y → ℝ) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP (fun _ _ : X ↦ True) P_YgX ε

/-- Definitional unfolding of `IsLDP`. -/
lemma isLDP_def (P_YgX : X → Y → ℝ) (ε : ℝ) :
    IsLDP P_YgX ε = InformationTheory.IsPureDP (fun _ _ : X ↦ True) P_YgX ε := rfl

/-- Characterization of `IsLDP`. -/
@[simp, grind =]
lemma isLDP_iff {P_YgX : X → Y → ℝ} {ε : ℝ} :
    IsLDP P_YgX ε ↔ InformationTheory.IsPureDP (fun _ _ : X ↦ True) P_YgX ε := Iff.rfl

/-- Pointwise characterization of $\varepsilon$-LDP. -/
lemma isLDP_iff_pointwise (P_YgX : X → Y → ℝ) (ε : ℝ) :
    IsLDP P_YgX ε ↔ ∀ x x' : X, ∀ y : Y, P_YgX x y ≤ Real.exp ε * P_YgX x' y := by
  rw [isLDP_iff, isPureDP_iff_pointwise]
  simp

/-- Ratio characterization of $\varepsilon$-LDP for strictly positive mechanisms. -/
lemma isLDP_iff_div {P_YgX : X → Y → ℝ} (hpos : ∀ x y, 0 < P_YgX x y) (ε : ℝ) :
    IsLDP P_YgX ε ↔ ∀ x x' : X, ∀ y : Y, P_YgX x' y / P_YgX x y ≤ Real.exp ε := by
  rw [isLDP_iff_pointwise]
  exact ⟨fun h x x' y ↦ (div_le_iff₀ (hpos x y)).mpr (h x' x y),
    fun h x x' y ↦ (div_le_iff₀ (hpos x' y)).mp (h x' x y)⟩

/-- Monotonicity of `IsLDP` in the privacy parameter $\varepsilon$. -/
lemma IsLDP.mono {P_YgX : X → Y → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsLDP P_YgX ε₁) (hε : ε₁ ≤ ε₂) (hnonneg : ∀ x y, 0 ≤ P_YgX x y) :
    IsLDP P_YgX ε₂ :=
  InformationTheory.IsPureDP.mono h hε hnonneg

/-- Under full prior support $\forall x, 0 < P_X(x)$, every $(\varepsilon_l, \varepsilon_u)$-ALIP
nonnegative mechanism satisfies $(\varepsilon_l + \varepsilon_u)$-LDP. -/
theorem IsALIP.isLDP [Fintype X] [Nonempty X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    {ε_l ε_u : ℝ} (h : IsALIP P_X P_YgX ε_l ε_u)
    (hpos : ∀ x : X, 0 < P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y) :
    IsLDP P_YgX (ε_l + ε_u) := by
  rw [isLDP_iff_pointwise]
  rw [isALIP_iff_mul hpos hPY] at h
  intro x x' y
  rcases eq_or_lt_of_le (marginalY_nonneg (fun z ↦ (hpos z).le) hPY y) with hy0 | hypos
  · have hzero : ∀ z : X, P_YgX z y = 0 := fun z ↦ by
      have hterm0 : P_X z * P_YgX z y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
          mul_nonneg (hpos w).le (hPY w y))).mp hy0.symm z (Finset.mem_univ z)
      exact (mul_eq_zero.mp hterm0).resolve_left (hpos z).ne'
    rw [hzero x, hzero x', mul_zero]
  · have hlow := (h y hypos x').1
    have hupp := (h y hypos x).2
    rw [posterior_apply, le_div_iff₀ hypos] at hlow
    rw [posterior_apply, div_le_iff₀ hypos] at hupp
    have hlow' : P_X x' * marginalY P_X P_YgX y ≤ P_X x' * (Real.exp ε_l * P_YgX x' y) := by
      have hmul := mul_le_mul_of_nonneg_right hlow (Real.exp_pos ε_l).le
      have hid : Real.exp (-ε_l) * P_X x' * marginalY P_X P_YgX y * Real.exp ε_l =
          P_X x' * marginalY P_X P_YgX y := by
        calc Real.exp (-ε_l) * P_X x' * marginalY P_X P_YgX y * Real.exp ε_l
            = (Real.exp (-ε_l) * Real.exp ε_l) * (P_X x' * marginalY P_X P_YgX y) := by ring
          _ = P_X x' * marginalY P_X P_YgX y := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have hmarg_le : marginalY P_X P_YgX y ≤ Real.exp ε_l * P_YgX x' y :=
      le_of_mul_le_mul_left hlow' (hpos x')
    have hxy_le : P_YgX x y ≤ Real.exp ε_u * marginalY P_X P_YgX y :=
      le_of_mul_le_mul_left (hupp.trans_eq (by ring)) (hpos x)
    calc P_YgX x y ≤ Real.exp ε_u * marginalY P_X P_YgX y := hxy_le
      _ ≤ Real.exp ε_u * (Real.exp ε_l * P_YgX x' y) :=
        mul_le_mul_of_nonneg_left hmarg_le (Real.exp_pos ε_u).le
      _ = Real.exp (ε_l + ε_u) * P_YgX x' y := by
        rw [Real.exp_add]
        ring

end LocalDifferentialPrivacy

section BinaryWitnesses

private lemma rrFin2_nonneg (x y : Fin 2) : 0 ≤ (if x = y then (2 / 3 : ℝ) else 1 / 3) := by
  by_cases h : x = y
  · rw [ite_eq_left h]
    norm_num
  · rw [ite_eq_right h]
    norm_num

private lemma binaryPrior_half_pos (x : Fin 2) : 0 < binaryPrior (1 / 2) x := by
  fin_cases x
  · norm_num
  · norm_num

private lemma posterior_binaryPrior_rrFin2 (y x : Fin 2) :
    posterior (binaryPrior (1 / 2)) (fun a b : Fin 2 ↦ if a = b then (2 / 3 : ℝ) else 1 / 3)
      y x = if x = y then 2 / 3 else 1 / 3 := by
  rw [posterior_apply, marginalY_apply, Fin.sum_univ_two]
  fin_cases y
  · fin_cases x
    · norm_num
    · norm_num
  · fin_cases x
    · norm_num
    · norm_num

/-- Positive witness on `Fin 2`: under the uniform binary prior, the binary randomized response
kernel satisfies $(\ln(3/2), \ln(4/3))$-ALIP. -/
lemma isALIP_binaryPrior_rrFin2 :
    IsALIP (binaryPrior (1 / 2)) (fun x y : Fin 2 ↦ if x = y then (2 / 3 : ℝ) else 1 / 3)
      (Real.log (3 / 2)) (Real.log (4 / 3)) := by
  rw [isALIP_iff_mul binaryPrior_half_pos rrFin2_nonneg]
  intro y _ x
  rw [Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
    posterior_binaryPrior_rrFin2]
  fin_cases y
  · fin_cases x
    · norm_num
    · norm_num
  · fin_cases x
    · norm_num
    · norm_num

/-- Positive witness on `Fin 2`: under the uniform binary prior, the binary randomized response
kernel satisfies $\ln(4/3)$-PML. -/
lemma isPML_binaryPrior_rrFin2 :
    IsPML (binaryPrior (1 / 2)) (fun x y : Fin 2 ↦ if x = y then (2 / 3 : ℝ) else 1 / 3)
      (isProbDist_binaryPrior (by norm_num) (by norm_num)) (Real.log (4 / 3)) :=
  isALIP_binaryPrior_rrFin2.isPML (isProbDist_binaryPrior (by norm_num) (by norm_num))

/-- Positive witness on `Fin 2`: under the uniform binary prior, the binary randomized response
kernel satisfies $\ln(3/2)$-LIP. -/
lemma isLIP_binaryPrior_rrFin2 :
    IsLIP (binaryPrior (1 / 2)) (fun x y : Fin 2 ↦ if x = y then (2 / 3 : ℝ) else 1 / 3)
      (Real.log (3 / 2)) := by
  have hmax : max (Real.log (3 / 2)) (Real.log (4 / 3)) = Real.log (3 / 2) :=
    max_eq_left (Real.log_le_log (by norm_num) (by norm_num))
  exact hmax ▸ isALIP_binaryPrior_rrFin2.isLIP_max

/-- Positive witness on `Fin 2`: the binary randomized response kernel satisfies $\ln 2$-LDP. -/
lemma isLDP_rrFin2 :
    IsLDP (fun x y : Fin 2 ↦ if x = y then (2 / 3 : ℝ) else 1 / 3) (Real.log 2) := by
  have hsum : Real.log (3 / 2) + Real.log (4 / 3) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  exact hsum ▸ isALIP_binaryPrior_rrFin2.isLDP binaryPrior_half_pos rrFin2_nonneg

/-- Negative witness on `Fin 2`: under the uniform binary prior, `idKernel` fails
$\varepsilon$-LIP for every $\varepsilon \in \mathbb{R}$. -/
lemma not_isLIP_binaryPrior_idKernel (ε : ℝ) :
    ¬ IsLIP (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ) ε := by
  intro hLIP
  have hy : 0 < marginalY (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ) 0 := by
    simp [marginalY_apply, idKernel_apply, Fin.sum_univ_two]
  have hbot : infoDensity (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ) 1 0 = ⊥ :=
    infoDensity_eq_bot_of_zero _ _ 1 0 (idKernel_of_ne (by decide))
  have hle := (hLIP 0 hy 1).1
  rw [hbot] at hle
  simp at hle

/-- Negative witness on `Fin 2`: under the uniform binary prior, `idKernel` fails
$(\varepsilon_l, \varepsilon_u)$-ALIP for every $\varepsilon_l, \varepsilon_u \in \mathbb{R}$. -/
lemma not_isALIP_binaryPrior_idKernel (ε_l ε_u : ℝ) :
    ¬ IsALIP (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ) ε_l ε_u := fun hALIP ↦
  not_isLIP_binaryPrior_idKernel (max ε_l ε_u) hALIP.isLIP_max

/-- Negative witness on `Fin 2`: `idKernel` fails $\varepsilon$-LDP for every
$\varepsilon \in \mathbb{R}$. -/
lemma not_isLDP_idKernel (ε : ℝ) : ¬ IsLDP (idKernel : Fin 2 → Fin 2 → ℝ) ε := by
  rw [isLDP_iff_pointwise]
  intro hLDP
  have h := hLDP 0 1 0
  simp only [idKernel_self, idKernel_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero] at h
  linarith

/-- Separation witness on `Fin 2`: under the uniform binary prior, `idKernel` satisfies
$\ln 2$-PML (matching the high-privacy threshold $\log(1 / (1 - p_{\min})) = \ln 2$). -/
lemma isPML_binaryPrior_idKernel_log_two :
    IsPML (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ)
      (isProbDist_binaryPrior (by norm_num) (by norm_num)) (Real.log 2) := by
  rw [isPML_iff_mul (isDiscreteMarkovKernel_idKernel (Y := Fin 2)).nonneg]
  intro y _ x
  rw [Real.exp_log (by norm_num), posterior_apply, marginalY_apply, Fin.sum_univ_two]
  fin_cases y
  · fin_cases x
    · norm_num [idKernel_apply]
    · norm_num [idKernel_apply]
  · fin_cases x
    · norm_num [idKernel_apply]
    · norm_num [idKernel_apply]

/-- Negative PML witness on `Fin 2`: under the uniform binary prior, `idKernel` fails $0$-PML. -/
lemma not_isPML_binaryPrior_idKernel_zero :
    ¬ IsPML (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ)
      (isProbDist_binaryPrior (by norm_num) (by norm_num)) 0 := by
  rw [isPML_iff_mul (isDiscreteMarkovKernel_idKernel (Y := Fin 2)).nonneg]
  intro hPML
  have hy : 0 < marginalY (binaryPrior (1 / 2)) (idKernel : Fin 2 → Fin 2 → ℝ) 0 := by
    simp [marginalY_apply, idKernel_apply, Fin.sum_univ_two]
  have h := hPML 0 hy 0
  simp [posterior_apply, marginalY_apply, idKernel_apply, Fin.sum_univ_two] at h
  linarith

end BinaryWitnesses

end Papers.arxiv_2402_12967

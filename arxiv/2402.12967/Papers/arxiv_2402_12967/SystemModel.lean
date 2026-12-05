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

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Discrete Privacy System Model, Information Density, and Bound Transformations

This module formalizes the finite-alphabet privacy system model, extended-real information
density, and asymmetric information-density parameter transformations from Grosse, Saeidian,
Sadeghi, Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"*
(`arXiv:2402.12967v1`):

1. **Prior and mechanism infrastructure**: minimum and maximum prior masses (`pMin`, `pMax`),
   high-privacy threshold positivity (`log_inv_one_sub_pMin_pos`), joint distribution (`jointDist`),
   output marginal (`marginalY`), and Bayesian posterior (`posterior`).
2. **Extended-real information density**: `EReal`-valued `infoDensity` via `ENNReal.log` (mapping
   zero-mass pairs to `⊥`), fiber extrema `minInfoDensity` and `maxInfoDensity`, multiplicative
   threshold equivalences, and sign bounds (`maxInfoDensity_nonneg`, `minInfoDensity_nonpos`).
3. **Parameter transformations**: the lower-bound transform `epsL`, its extended-real counterpart
   `epsLExt`, and the upper-bound transform `epsU`, together with positivity, nonnegativity,
   self-comparison (`epsL_le_self`), and binary uniform inversion identities (`epsU_epsL_eq`,
   `epsL_epsU_eq`).

## Main declarations

- `Papers.arxiv_2402_12967.pMin`, `Papers.arxiv_2402_12967.pMax`,
  `Papers.arxiv_2402_12967.jointDist`, `Papers.arxiv_2402_12967.marginalY`,
  `Papers.arxiv_2402_12967.posterior`: finite prior extrema and Bayesian channel calculus.
- `Papers.arxiv_2402_12967.infoDensity`, `Papers.arxiv_2402_12967.minInfoDensity`,
  `Papers.arxiv_2402_12967.maxInfoDensity`: extended-real information density and fiber extrema.
- `Papers.arxiv_2402_12967.epsL`, `Papers.arxiv_2402_12967.epsLExt`,
  `Papers.arxiv_2402_12967.epsU`: real and extended-real privacy parameter transformations.

## Source correspondence

From `sections/asym.tex` and
`sections/bounds.tex` (`arXiv:2402.12967v1`):

- `sections/asym.tex`, System model & Eq. (1): `pMin`, `pMax`, `jointDist`, `marginalY`,
  `posterior`, `infoDensity`, `minInfoDensity`, `maxInfoDensity`, `log_inv_one_sub_pMin_pos`.
- `sections/bounds.tex`, Eq. (10) & Eq. (13): `epsL`, `epsLExt`, `epsU`, and their basic API.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section PriorAndMechanism

variable {X Y : Type*}

/-- Minimum probability mass $\min_{x \in X} P_X(x)$ on a finite nonempty alphabet $X$. -/
def pMin [Fintype X] [Nonempty X] (P_X : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty P_X

/-- Definitional unfolding of `pMin`. -/
lemma pMin_def [Fintype X] [Nonempty X] (P_X : X → ℝ) :
    pMin P_X = Finset.univ.inf' Finset.univ_nonempty P_X := rfl

/-- Maximum probability mass $\max_{x \in X} P_X(x)$ on a finite nonempty alphabet $X$. -/
def pMax [Fintype X] [Nonempty X] (P_X : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty P_X

/-- Definitional unfolding of `pMax`. -/
lemma pMax_def [Fintype X] [Nonempty X] (P_X : X → ℝ) :
    pMax P_X = Finset.univ.sup' Finset.univ_nonempty P_X := rfl

/-- Every coordinate $P_X(x)$ is at least `pMin P_X`. -/
lemma pMin_le [Fintype X] [Nonempty X] (P_X : X → ℝ) (x : X) : pMin P_X ≤ P_X x :=
  Finset.inf'_le P_X (Finset.mem_univ x)

/-- Lower-bound characterization of `pMin`. -/
lemma le_pMin_iff [Fintype X] [Nonempty X] {P_X : X → ℝ} {c : ℝ} :
    c ≤ pMin P_X ↔ ∀ x : X, c ≤ P_X x :=
  ⟨fun h x ↦ h.trans (pMin_le P_X x),
    fun h ↦ Finset.le_inf' Finset.univ_nonempty P_X fun x _ ↦ h x⟩

/-- There exists $x \in X$ attaining `P_X x = pMin P_X`. -/
lemma exists_eq_pMin [Fintype X] [Nonempty X] (P_X : X → ℝ) : ∃ x : X, P_X x = pMin P_X := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P_X
  exact ⟨x, hx.symm⟩

/-- Every coordinate $P_X(x)$ is at most `pMax P_X`. -/
lemma le_pMax [Fintype X] [Nonempty X] (P_X : X → ℝ) (x : X) : P_X x ≤ pMax P_X :=
  Finset.le_sup' P_X (Finset.mem_univ x)

/-- Upper-bound characterization of `pMax`. -/
lemma pMax_le_iff [Fintype X] [Nonempty X] {P_X : X → ℝ} {c : ℝ} :
    pMax P_X ≤ c ↔ ∀ x : X, P_X x ≤ c :=
  ⟨fun h x ↦ (le_pMax P_X x).trans h,
    fun h ↦ Finset.sup'_le Finset.univ_nonempty P_X fun x _ ↦ h x⟩

/-- If $P_X(x) > 0$ for all $x \in X$, then `0 < pMin P_X`. -/
lemma pMin_pos_of_forall_pos [Fintype X] [Nonempty X] {P_X : X → ℝ}
    (hpos : ∀ x : X, 0 < P_X x) : 0 < pMin P_X := by
  obtain ⟨x, hx⟩ := exists_eq_pMin P_X
  exact hx ▸ hpos x

/-- For any probability distribution $P_X$ on a finite nonempty $X$, `0 < pMax P_X`. -/
lemma pMax_pos_of_isProbDist [Fintype X] [Nonempty X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) : 0 < pMax P_X := by
  obtain ⟨x, hx⟩ := hPX.exists_pos
  exact lt_of_lt_of_le hx (le_pMax P_X x)

/-- For any probability distribution $P_X$ on a finite nonempty $X$,
$\mathrm{pMin}(P_X) \le |X|^{-1}$. -/
lemma pMin_le_inv_card [Fintype X] [Nonempty X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) : pMin P_X ≤ (Fintype.card X : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card X : ℝ) * pMin P_X ≤ 1 := by
    calc (Fintype.card X : ℝ) * pMin P_X = ∑ _ : X, pMin P_X := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ x : X, P_X x := Finset.sum_le_sum fun x _ ↦ pMin_le P_X x
      _ = 1 := hPX.sum_eq_one
  rw [inv_eq_one_div, le_div_iff₀ hcard, mul_comm]
  exact hsum

/-- On a finite nontrivial alphabet $X$, every probability distribution satisfies
$\mathrm{pMin}(P_X) \le 1 / 2$. -/
lemma pMin_le_half [Fintype X] [Nontrivial X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) : pMin P_X ≤ 1 / 2 := by
  have hcard2 : (2 : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.one_lt_card
  rw [one_div]
  exact (pMin_le_inv_card hPX).trans (inv_anti₀ (by norm_num) hcard2)

/-- On a finite nontrivial alphabet $X$, every probability distribution satisfies
$0 < 1 - \mathrm{pMin}(P_X)$. -/
lemma one_sub_pMin_pos [Fintype X] [Nontrivial X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) : 0 < 1 - pMin P_X := by
  linarith [pMin_le_half hPX]

/-- On a finite nontrivial alphabet $X$, a full-support probability distribution satisfies
$0 < \log(1 / (1 - \mathrm{pMin}(P_X)))$. -/
lemma log_inv_one_sub_pMin_pos [Fintype X] [Nontrivial X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) (hpos : ∀ x : X, 0 < P_X x) :
    0 < Real.log (1 / (1 - pMin P_X)) :=
  Real.log_pos (one_lt_one_div (one_sub_pMin_pos hPX) (by linarith [pMin_pos_of_forall_pos hpos]))

/-- Joint probability mass function $P_{X, Y}(x, y) = P_X(x) P_{Y|X}(y \mid x)$. -/
def jointDist (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) : ℝ := P_X x * P_YgX x y

/-- Definitional unfolding of `jointDist`. -/
lemma jointDist_def (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    jointDist P_X P_YgX = fun x y ↦ P_X x * P_YgX x y := rfl

/-- Pointwise evaluation of `jointDist`. -/
@[simp, grind =]
lemma jointDist_apply (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) :
    jointDist P_X P_YgX x y = P_X x * P_YgX x y := rfl

/-- Output marginal distribution $P_Y(y) = \sum_{x \in X} P_X(x) P_{Y|X}(y \mid x)$. -/
def marginalY [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, P_X x * P_YgX x y

/-- Definitional unfolding of `marginalY`. -/
lemma marginalY_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    marginalY P_X P_YgX = fun y ↦ ∑ x : X, P_X x * P_YgX x y := rfl

/-- Pointwise evaluation of `marginalY`. -/
@[grind =]
lemma marginalY_apply [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    marginalY P_X P_YgX y = ∑ x : X, P_X x * P_YgX x y := rfl

/-- Bayesian posterior distribution $P_{X|Y=y}(x) = P_X(x) P_{Y|X}(y \mid x) / P_Y(y)$. -/
def posterior [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  P_X x * P_YgX x y / marginalY P_X P_YgX y

/-- Definitional unfolding of `posterior`. -/
lemma posterior_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    posterior P_X P_YgX = fun y x ↦ P_X x * P_YgX x y / marginalY P_X P_YgX y := rfl

/-- Pointwise evaluation of `posterior`. -/
@[grind =]
lemma posterior_apply [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (x : X) :
    posterior P_X P_YgX y x = P_X x * P_YgX x y / marginalY P_X P_YgX y := rfl

private lemma sum_prod_joint_eq_one [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    ∑ x : X, ∑ y : Y, P_X x * P_YgX x y = 1 := by
  calc ∑ x : X, ∑ y : Y, P_X x * P_YgX x y
      = ∑ x : X, P_X x * ∑ y : Y, P_YgX x y :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum Finset.univ (P_YgX x) (P_X x)).symm
    _ = ∑ x : X, P_X x := Finset.sum_congr rfl fun x _ ↦ by rw [hPY.sum_eq_one x, mul_one]
    _ = 1 := hPX.sum_eq_one

/-- Uncurried `jointDist P_X P_YgX` is a finite probability distribution on $X \times Y$. -/
lemma isProbDist_uncurry_jointDist [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    IsProbDist (Function.uncurry (jointDist P_X P_YgX)) := by
  refine isProbDist_iff.mpr ⟨fun ⟨x, y⟩ ↦ mul_nonneg (hPX.nonneg x) (hPY.nonneg x y), ?_⟩
  rw [Fintype.sum_prod_type]
  exact sum_prod_joint_eq_one hPX hPY

/-- Output marginal `marginalY P_X P_YgX` is a finite probability distribution on $Y$. -/
lemma isProbDist_marginalY [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    IsProbDist (marginalY P_X P_YgX) := by
  refine isProbDist_iff.mpr
    ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPX.nonneg x) (hPY.nonneg x y), ?_⟩
  simp_rw [marginalY_apply]
  rw [Finset.sum_comm]
  exact sum_prod_joint_eq_one hPX hPY

/-- Output marginal `marginalY P_X P_YgX y` is nonnegative. -/
lemma marginalY_nonneg [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y) (y : Y) :
    0 ≤ marginalY P_X P_YgX y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPX x) (hPY x y)

/-- There exists an output $y \in Y$ with strictly positive marginal probability $P_Y(y) > 0$. -/
lemma exists_marginalY_pos [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    ∃ y : Y, 0 < marginalY P_X P_YgX y :=
  (isProbDist_marginalY hPX hPY).exists_pos

/-- Bayesian posterior `posterior P_X P_YgX y x` is nonnegative. -/
lemma posterior_nonneg [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y) (y : Y) (x : X) :
    0 ≤ posterior P_X P_YgX y x :=
  div_nonneg (mul_nonneg (hPX x) (hPY x y)) (marginalY_nonneg hPX hPY y)

/-- For any outcome $y \in Y$ with $P_Y(y) > 0$, `posterior P_X P_YgX y` is a probability
distribution on $X$. -/
lemma isProbDist_posterior [Fintype X] {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    IsProbDist (posterior P_X P_YgX y) := by
  refine isProbDist_iff.mpr ⟨posterior_nonneg hPX hPY y, ?_⟩
  simp_rw [posterior_apply, ← Finset.sum_div, ← marginalY_apply]
  exact div_self hy.ne'

/-- If $P_X(x) = 0$, then `posterior P_X P_YgX y x = 0`. -/
lemma posterior_eq_zero_of_prior_zero [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ)
    (y : Y) {x : X} (hx : P_X x = 0) : posterior P_X P_YgX y x = 0 := by
  simp [posterior_apply, hx]

/-- Likelihood-ratio identity: when $P_X(x) > 0$,
$P_{X|Y=y}(x) / P_X(x) = P_{Y|X}(y \mid x) / P_Y(y)$. -/
lemma posterior_div_prior [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ)
    (y : Y) {x : X} (hx : 0 < P_X x) :
    posterior P_X P_YgX y x / P_X x = P_YgX x y / marginalY P_X P_YgX y := by
  rw [posterior_apply]
  have hxne : P_X x ≠ 0 := hx.ne'
  field_simp

end PriorAndMechanism

section InformationDensity

variable {X Y : Type*}

/-- Extended-real information density $i(x; y) = \log(P_{X|Y=y}(x) / P_X(x))$ via `ENNReal.log`. -/
def infoDensity [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) : EReal :=
  ENNReal.log (ENNReal.ofReal (posterior P_X P_YgX y x) / ENNReal.ofReal (P_X x))

/-- Definitional unfolding of `infoDensity`. -/
lemma infoDensity_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) :
    infoDensity P_X P_YgX x y =
      ENNReal.log (ENNReal.ofReal (posterior P_X P_YgX y x) / ENNReal.ofReal (P_X x)) := rfl

/-- Minimum information density $\min_{x \in X} i(x; y)$ on a finite nonempty alphabet $X$. -/
def minInfoDensity [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) : EReal :=
  Finset.univ.inf' Finset.univ_nonempty fun x ↦ infoDensity P_X P_YgX x y

/-- Definitional unfolding of `minInfoDensity`. -/
lemma minInfoDensity_def [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    minInfoDensity P_X P_YgX y =
      Finset.univ.inf' Finset.univ_nonempty fun x ↦ infoDensity P_X P_YgX x y := rfl

/-- Maximum information density $\max_{x \in X} i(x; y)$ on a finite nonempty alphabet $X$. -/
def maxInfoDensity [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) : EReal :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ infoDensity P_X P_YgX x y

/-- Definitional unfolding of `maxInfoDensity`. -/
lemma maxInfoDensity_def [Fintype X] [Nonempty X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    maxInfoDensity P_X P_YgX y =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ infoDensity P_X P_YgX x y := rfl

/-- Every `infoDensity P_X P_YgX x y` is at least `minInfoDensity P_X P_YgX y`. -/
lemma minInfoDensity_le [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (x : X) :
    minInfoDensity P_X P_YgX y ≤ infoDensity P_X P_YgX x y :=
  Finset.inf'_le (fun x' ↦ infoDensity P_X P_YgX x' y) (Finset.mem_univ x)

/-- Every `infoDensity P_X P_YgX x y` is at most `maxInfoDensity P_X P_YgX y`. -/
lemma le_maxInfoDensity [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (x : X) :
    infoDensity P_X P_YgX x y ≤ maxInfoDensity P_X P_YgX y :=
  Finset.le_sup' (fun x' ↦ infoDensity P_X P_YgX x' y) (Finset.mem_univ x)

/-- Channel-to-marginal form of `infoDensity`: when $P_X(x) > 0$, $P_{Y|X}(y \mid x) \ge 0$, and
$P_Y(y) > 0$, $i(x; y) = \log(P_{Y|X}(y \mid x) / P_Y(y))$ in `EReal`. -/
lemma infoDensity_eq_log_channel_div_marginal [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {x : X} {y : Y}
    (hx : 0 < P_X x) (hyx : 0 ≤ P_YgX x y) (hy : 0 < marginalY P_X P_YgX y) :
    infoDensity P_X P_YgX x y =
      ENNReal.log (ENNReal.ofReal (P_YgX x y) / ENNReal.ofReal (marginalY P_X P_YgX y)) := by
  have hpost : posterior P_X P_YgX y x = (P_YgX x y / marginalY P_X P_YgX y) * P_X x := by
    rw [posterior_apply]
    ring
  rw [infoDensity_def, hpost, ENNReal.ofReal_mul (div_nonneg hyx hy.le),
    ENNReal.ofReal_div_of_pos hy,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]

/-- Real-logarithm coercion form of `infoDensity` when $P_X(x) > 0$, $P_{Y|X}(y \mid x) > 0$,
and $P_Y(y) > 0$. -/
lemma infoDensity_eq_coe_real_log [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {x : X} {y : Y}
    (hx : 0 < P_X x) (hyx : 0 < P_YgX x y) (hy : 0 < marginalY P_X P_YgX y) :
    infoDensity P_X P_YgX x y = (Real.log (posterior P_X P_YgX y x / P_X x) : EReal) := by
  have hpost_pos : 0 < posterior P_X P_YgX y x := by
    rw [posterior_apply]
    exact div_pos (mul_pos hx hyx) hy
  rw [infoDensity_def, ← ENNReal.ofReal_div_of_pos hx,
    ENNReal.log_ofReal_of_pos (div_pos hpost_pos hx)]

/-- When $P_{Y|X}(y \mid x) = 0$, `infoDensity P_X P_YgX x y = ⊥`. -/
lemma infoDensity_eq_bot_of_zero [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) (hyx : P_YgX x y = 0) :
    infoDensity P_X P_YgX x y = ⊥ := by
  simp [infoDensity_def, posterior_apply, hyx]

/-- When $P_X(x) = 0$, `infoDensity P_X P_YgX x y = ⊥`. -/
lemma infoDensity_eq_bot_of_prior_zero [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (x : X) (y : Y) (hx : P_X x = 0) :
    infoDensity P_X P_YgX x y = ⊥ := by
  simp [infoDensity_def, posterior_apply, hx]

/-- Upper real threshold equivalence for `infoDensity`:
$i(x; y) \le r \iff P_{X|Y=y}(x) \le e^r P_X(x)$. -/
lemma infoDensity_le_coe_iff [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {x : X} {y : Y} {r : ℝ}
    (hx : 0 < P_X x) (hyx : 0 ≤ P_YgX x y) (hy : 0 < marginalY P_X P_YgX y) :
    infoDensity P_X P_YgX x y ≤ (r : EReal) ↔ posterior P_X P_YgX y x ≤ Real.exp r * P_X x := by
  rw [infoDensity_eq_log_channel_div_marginal hx hyx hy]
  nth_rw 1 [← Real.log_exp r, ← ENNReal.log_ofReal_of_pos (Real.exp_pos r)]
  rw [ENNReal.log_le_log_iff,
    ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hy).ne')
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (Real.exp_pos r).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos r).le hy.le),
    posterior_apply, div_le_iff₀ hy]
  exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hx).mpr h |>.trans_eq (by ring),
    fun h ↦ (mul_le_mul_iff_right₀ hx).mp (h.trans_eq (by ring))⟩

/-- Lower real threshold equivalence for `infoDensity`:
$r \le i(x; y) \iff e^r P_X(x) \le P_{X|Y=y}(x)$. -/
lemma coe_le_infoDensity_iff [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {x : X} {y : Y} {r : ℝ}
    (hx : 0 < P_X x) (hyx : 0 ≤ P_YgX x y) (hy : 0 < marginalY P_X P_YgX y) :
    (r : EReal) ≤ infoDensity P_X P_YgX x y ↔ Real.exp r * P_X x ≤ posterior P_X P_YgX y x := by
  have hpost_nonneg : 0 ≤ posterior P_X P_YgX y x := div_nonneg (mul_nonneg hx.le hyx) hy.le
  rw [infoDensity_def]
  nth_rw 1 [← Real.log_exp r, ← ENNReal.log_ofReal_of_pos (Real.exp_pos r)]
  rw [ENNReal.log_le_log_iff,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hx).ne')
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (Real.exp_pos r).le, ENNReal.ofReal_le_ofReal_iff hpost_nonneg]

/-- Negated upper real threshold equivalence for `infoDensity`:
$-i(x; y) \le r \iff P_X(x) \le e^r P_{X|Y=y}(x)$. -/
lemma neg_infoDensity_le_coe_iff [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {x : X} {y : Y} {r : ℝ}
    (hx : 0 < P_X x) (hyx : 0 ≤ P_YgX x y) (hy : 0 < marginalY P_X P_YgX y) :
    -infoDensity P_X P_YgX x y ≤ (r : EReal) ↔ P_X x ≤ Real.exp r * posterior P_X P_YgX y x := by
  have hneg : -infoDensity P_X P_YgX x y ≤ (r : EReal) ↔
      ((-r : ℝ) : EReal) ≤ infoDensity P_X P_YgX x y := by
    rw [EReal.coe_neg]
    exact EReal.neg_le
  rw [hneg, coe_le_infoDensity_iff hx hyx hy, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos r)]

/-- Lower-bound characterization of `minInfoDensity`. -/
lemma le_minInfoDensity_iff [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (c : EReal) :
    c ≤ minInfoDensity P_X P_YgX y ↔ ∀ x : X, c ≤ infoDensity P_X P_YgX x y :=
  ⟨fun h x ↦ h.trans (minInfoDensity_le P_X P_YgX y x),
    fun h ↦ Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ h x⟩

/-- Upper-bound characterization of `maxInfoDensity`. -/
lemma maxInfoDensity_le_iff [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) (c : EReal) :
    maxInfoDensity P_X P_YgX y ≤ c ↔ ∀ x : X, infoDensity P_X P_YgX x y ≤ c :=
  ⟨fun h x ↦ (le_maxInfoDensity P_X P_YgX y x).trans h,
    fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ h x⟩

/-- On any finite nonempty alphabet $X$, `minInfoDensity P_X P_YgX y ≤ maxInfoDensity P_X P_YgX y`.
-/
lemma minInfoDensity_le_maxInfoDensity [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    minInfoDensity P_X P_YgX y ≤ maxInfoDensity P_X P_YgX y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (minInfoDensity_le P_X P_YgX y x).trans (le_maxInfoDensity P_X P_YgX y x)

/-- Existence of a support element $x \in \mathrm{supp}(P_X)$ with $0 \le i(x; y)$ whenever
$P_Y(y) > 0$. -/
lemma exists_support_infoDensity_nonneg [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    ∃ x : X, 0 < P_X x ∧ 0 ≤ infoDensity P_X P_YgX x y := by
  classical
  let supp : Finset X := Finset.univ.filter fun x ↦ 0 < P_X x
  have hsupp : supp.Nonempty := by
    obtain ⟨x, hx⟩ := hPX.exists_pos
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hzero_off : ∀ x ∉ supp, posterior P_X P_YgX y x = 0 ∧ P_X x = 0 := fun x hx ↦ by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    have hx0 : P_X x = 0 := le_antisymm hx (hPX.nonneg x)
    exact ⟨posterior_eq_zero_of_prior_zero P_X P_YgX y hx0, hx0⟩
  have hsum_post : ∑ x ∈ supp, posterior P_X P_YgX y x = 1 :=
    (Finset.sum_subset (Finset.subset_univ supp) fun x _ hx ↦ (hzero_off x hx).1).trans
      (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one
  have hsum_prior : ∑ x ∈ supp, P_X x = 1 :=
    (Finset.sum_subset (Finset.subset_univ supp) fun x _ hx ↦ (hzero_off x hx).2).trans
      hPX.sum_eq_one
  have hex : ∃ x ∈ supp, P_X x ≤ posterior P_X P_YgX y x := by
    by_contra! hlt
    linarith [Finset.sum_lt_sum_of_nonempty hsupp hlt]
  obtain ⟨x, hxsupp, hle⟩ := hex
  have hxpos : 0 < P_X x := (Finset.mem_filter.mp hxsupp).2
  refine ⟨x, hxpos, ?_⟩
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    coe_le_infoDensity_iff hxpos (hPY x y) hy, Real.exp_zero, one_mul]
  exact hle

/-- For any prior $P_X$ and nonnegative kernel $P_{Y|X}$, if $P_Y(y) > 0$ then
`0 ≤ maxInfoDensity P_X P_YgX y`. -/
lemma maxInfoDensity_nonneg [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    0 ≤ maxInfoDensity P_X P_YgX y := by
  obtain ⟨x, _, h0⟩ := exists_support_infoDensity_nonneg hPX hPY hy
  exact h0.trans (le_maxInfoDensity P_X P_YgX y x)

/-- For a full-support prior $P_X$ and nonnegative kernel $P_{Y|X}$, if $P_Y(y) > 0$ then
`minInfoDensity P_X P_YgX y ≤ 0`. -/
lemma minInfoDensity_nonpos [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hpos : ∀ x : X, 0 < P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    minInfoDensity P_X P_YgX y ≤ 0 := by
  have hex : ∃ x : X, posterior P_X P_YgX y x ≤ P_X x := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
    rw [hPX.sum_eq_one, (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  obtain ⟨x, hle⟩ := hex
  have h0 : infoDensity P_X P_YgX x y ≤ (0 : EReal) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      infoDensity_le_coe_iff (hpos x) (hPY x y) hy, Real.exp_zero, one_mul]
    exact hle
  exact (minInfoDensity_le P_X P_YgX y x).trans h0

end InformationDensity

section ParameterTransformations

variable {X : Type*}

/-- Lower information-density bound transformation
$\varepsilon_l(p_{\min}, \varepsilon_u) =
\log(p_{\min} / (1 - e^{\varepsilon_u}(1 - p_{\min})))$. -/
def epsL (pMin ε_u : ℝ) : ℝ :=
  Real.log (pMin / (1 - Real.exp ε_u * (1 - pMin)))

/-- Definitional unfolding of `epsL`. -/
lemma epsL_def (pMin ε_u : ℝ) :
    epsL pMin ε_u = Real.log (pMin / (1 - Real.exp ε_u * (1 - pMin))) := rfl

/-- Extended-real lower information-density bound transformation via `ENNReal.log`, taking value
`⊤` at the high-privacy boundary $e^{\varepsilon_u}(1 - p_{\min}) = 1$. -/
def epsLExt (pMin ε_u : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal pMin / ENNReal.ofReal (1 - Real.exp ε_u * (1 - pMin)))

/-- Definitional unfolding of `epsLExt`. -/
lemma epsLExt_def (pMin ε_u : ℝ) :
    epsLExt pMin ε_u =
      ENNReal.log (ENNReal.ofReal pMin / ENNReal.ofReal (1 - Real.exp ε_u * (1 - pMin))) := rfl

/-- Upper information-density bound transformation
$\varepsilon_u(p_{\min}, \varepsilon_l) =
\log((1 - e^{-\varepsilon_l}(1 - p_{\min})) / p_{\min})$. -/
def epsU (pMin ε_l : ℝ) : ℝ :=
  Real.log ((1 - Real.exp (-ε_l) * (1 - pMin)) / pMin)

/-- Definitional unfolding of `epsU`. -/
lemma epsU_def (pMin ε_l : ℝ) :
    epsU pMin ε_l = Real.log ((1 - Real.exp (-ε_l) * (1 - pMin)) / pMin) := rfl

/-- High-privacy threshold equivalence: for $p_{\min} < 1$,
$e^{\varepsilon_u}(1 - p_{\min}) < 1 \iff \varepsilon_u < \log(1 / (1 - p_{\min}))$. -/
lemma exp_mul_one_sub_lt_one_iff {pMin ε_u : ℝ} (hp : pMin < 1) :
    Real.exp ε_u * (1 - pMin) < 1 ↔ ε_u < Real.log (1 / (1 - pMin)) := by
  have h1 : 0 < 1 - pMin := sub_pos.mpr hp
  rw [mul_comm, ← lt_div_iff₀' h1, Real.lt_log_iff_exp_lt (one_div_pos.mpr h1)]

/-- Positivity of $1 - e^{\varepsilon_u}(1 - p_{\min})$ for $p_{\min} < 1$ and
$\varepsilon_u < \log(1 / (1 - p_{\min}))$. -/
lemma one_sub_exp_mul_one_sub_pos {pMin ε_u : ℝ} (hp : pMin < 1)
    (hε : ε_u < Real.log (1 / (1 - pMin))) :
    0 < 1 - Real.exp ε_u * (1 - pMin) :=
  sub_pos.mpr ((exp_mul_one_sub_lt_one_iff hp).mpr hε)

/-- Positivity of $1 - e^{\varepsilon_u}(1 - p_{\min}(P_X))$ on a finite nontrivial alphabet $X$
when $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$. -/
lemma one_sub_exp_mul_one_sub_pMin_pos [Fintype X] [Nontrivial X] {P_X : X → ℝ}
    (hPX : IsProbDist P_X) {ε_u : ℝ} (hε : ε_u < Real.log (1 / (1 - pMin P_X))) :
    0 < 1 - Real.exp ε_u * (1 - pMin P_X) :=
  one_sub_exp_mul_one_sub_pos (sub_pos.mp (one_sub_pMin_pos hPX)) hε

/-- Positivity of the logarithm argument in `epsL pMin ε_u` when $p_{\min} > 0$ and
$e^{\varepsilon_u}(1 - p_{\min}) < 1$. -/
lemma epsL_arg_pos {pMin ε_u : ℝ} (hp : 0 < pMin)
    (hden : Real.exp ε_u * (1 - pMin) < 1) :
    0 < pMin / (1 - Real.exp ε_u * (1 - pMin)) :=
  div_pos hp (sub_pos.mpr hden)

/-- Positivity of the logarithm argument in `epsL pMin ε_u` when $0 < p_{\min} < 1$ and
$\varepsilon_u < \log(1 / (1 - p_{\min}))$. -/
lemma epsL_arg_pos_of_lt_log {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin < 1)
    (hε : ε_u < Real.log (1 / (1 - pMin))) :
    0 < pMin / (1 - Real.exp ε_u * (1 - pMin)) :=
  div_pos hp0 (one_sub_exp_mul_one_sub_pos hp1 hε)

/-- Nonnegativity of `epsL pMin ε_u` for $\varepsilon_u \ge 0$, $0 < p_{\min} \le 1$, and
$e^{\varepsilon_u}(1 - p_{\min}) < 1$. -/
lemma epsL_nonneg {pMin ε_u : ℝ} (hε : 0 ≤ ε_u) (hp0 : 0 < pMin) (hp1 : pMin ≤ 1)
    (hden : Real.exp ε_u * (1 - pMin) < 1) :
    0 ≤ epsL pMin ε_u := by
  have hpos : 0 < 1 - Real.exp ε_u * (1 - pMin) := sub_pos.mpr hden
  have harg : 0 < pMin / (1 - Real.exp ε_u * (1 - pMin)) := epsL_arg_pos hp0 hden
  have hexp : 1 ≤ Real.exp ε_u := Real.one_le_exp hε
  have hprod : 0 ≤ (Real.exp ε_u - 1) * (1 - pMin) :=
    mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr hp1)
  have hsub : 1 - Real.exp ε_u * (1 - pMin) ≤ pMin := by linarith
  have hone : 1 ≤ pMin / (1 - Real.exp ε_u * (1 - pMin)) := (one_le_div hpos).mpr hsub
  rw [epsL_def, Real.log_nonneg_iff harg]
  exact hone

/-- Coercion identity `epsLExt pMin ε_u = (epsL pMin ε_u : EReal)` in the strict high-privacy
regime $p_{\min} > 0$ and $e^{\varepsilon_u}(1 - p_{\min}) < 1$. -/
lemma epsLExt_eq_coe {pMin ε_u : ℝ} (hp : 0 < pMin)
    (hden : Real.exp ε_u * (1 - pMin) < 1) :
    epsLExt pMin ε_u = (epsL pMin ε_u : EReal) := by
  have hpos : 0 < 1 - Real.exp ε_u * (1 - pMin) := sub_pos.mpr hden
  rw [epsLExt_def, epsL_def, ← ENNReal.ofReal_div_of_pos hpos,
    ENNReal.log_ofReal_of_pos (div_pos hp hpos)]

/-- Coercion identity `epsLExt pMin ε_u = (epsL pMin ε_u : EReal)` when $0 < p_{\min} < 1$ and
$\varepsilon_u < \log(1 / (1 - p_{\min}))$. -/
lemma epsLExt_eq_coe_of_lt_log {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin < 1)
    (hε : ε_u < Real.log (1 / (1 - pMin))) :
    epsLExt pMin ε_u = (epsL pMin ε_u : EReal) :=
  epsLExt_eq_coe hp0 ((exp_mul_one_sub_lt_one_iff hp1).mpr hε)

/-- At or above the boundary $\log(1 / (1 - p_{\min})) \le \varepsilon_u$ with $0 < p_{\min} < 1$,
`epsLExt pMin ε_u` equals `⊤`. -/
lemma epsLExt_eq_top_of_log_le {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin < 1)
    (hε : Real.log (1 / (1 - pMin)) ≤ ε_u) :
    epsLExt pMin ε_u = ⊤ := by
  have h1 : 0 < 1 - pMin := sub_pos.mpr hp1
  have hexp : 1 / (1 - pMin) ≤ Real.exp ε_u :=
    (Real.log_le_iff_le_exp (one_div_pos.mpr h1)).mp hε
  have hmul : 1 ≤ Real.exp ε_u * (1 - pMin) := by
    rw [mul_comm]
    exact (div_le_iff₀' h1).mp hexp
  have hnonpos : 1 - Real.exp ε_u * (1 - pMin) ≤ 0 := sub_nonpos.mpr hmul
  rw [epsLExt_def, ENNReal.ofReal_of_nonpos hnonpos,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp0).ne', ENNReal.log_top]

/-- At the boundary $\varepsilon_u = \log(1 / (1 - p_{\min}))$ with $0 < p_{\min} < 1$,
`epsLExt pMin ε_u` equals `⊤`. -/
lemma epsLExt_eq_top_of_eq_log {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin < 1)
    (hε : ε_u = Real.log (1 / (1 - pMin))) :
    epsLExt pMin ε_u = ⊤ :=
  epsLExt_eq_top_of_log_le hp0 hp1 hε.ge

/-- Positivity of the logarithm argument in `epsU pMin ε_l` when $0 < p_{\min} \le 1$ and
$\varepsilon_l \ge 0$. -/
lemma epsU_arg_pos {pMin ε_l : ℝ} (hp0 : 0 < pMin) (hp1 : pMin ≤ 1) (hε : 0 ≤ ε_l) :
    0 < (1 - Real.exp (-ε_l) * (1 - pMin)) / pMin := by
  have hexp : Real.exp (-ε_l) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hmul : Real.exp (-ε_l) * (1 - pMin) ≤ 1 - pMin :=
    mul_le_of_le_one_left (sub_nonneg.mpr hp1) hexp
  exact div_pos (by linarith) hp0

/-- Nonnegativity of `epsU pMin ε_l` when $0 < p_{\min} \le 1$ and $\varepsilon_l \ge 0$. -/
lemma epsU_nonneg {pMin ε_l : ℝ} (hp0 : 0 < pMin) (hp1 : pMin ≤ 1) (hε : 0 ≤ ε_l) :
    0 ≤ epsU pMin ε_l := by
  have hexp : Real.exp (-ε_l) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hmul : Real.exp (-ε_l) * (1 - pMin) ≤ 1 - pMin :=
    mul_le_of_le_one_left (sub_nonneg.mpr hp1) hexp
  have hone : 1 ≤ (1 - Real.exp (-ε_l) * (1 - pMin)) / pMin := (one_le_div hp0).mpr (by linarith)
  rw [epsU_def, Real.log_nonneg_iff (epsU_arg_pos hp0 hp1 hε)]
  exact hone

/-- Self-comparison $\varepsilon_u \le \varepsilon_l(p_{\min}, \varepsilon_u)$ for
$0 < p_{\min} \le 1/2$, $\varepsilon_u \ge 0$, and $e^{\varepsilon_u}(1 - p_{\min}) < 1$. -/
lemma epsL_le_self {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin ≤ 1 / 2)
    (hε : 0 ≤ ε_u) (hden : Real.exp ε_u * (1 - pMin) < 1) :
    ε_u ≤ epsL pMin ε_u := by
  have hpos : 0 < 1 - Real.exp ε_u * (1 - pMin) := sub_pos.mpr hden
  have harg : 0 < pMin / (1 - Real.exp ε_u * (1 - pMin)) := epsL_arg_pos hp0 hden
  have hexp : 1 ≤ Real.exp ε_u := Real.one_le_exp hε
  have hp_le : pMin ≤ 1 - pMin := by linarith
  have hfactor : 0 ≤ Real.exp ε_u * (1 - pMin) - pMin := by nlinarith
  have hprod : 0 ≤ (Real.exp ε_u - 1) * (Real.exp ε_u * (1 - pMin) - pMin) :=
    mul_nonneg (sub_nonneg.mpr hexp) hfactor
  have hmul : Real.exp ε_u * (1 - Real.exp ε_u * (1 - pMin)) ≤ pMin := by linarith
  rw [epsL_def, Real.le_log_iff_exp_le harg]
  exact (le_div_iff₀ hpos).mpr hmul

/-- Binary uniform left-inversion identity: for $\varepsilon_u < \ln 2$,
$\varepsilon_u(1/2, \varepsilon_l(1/2, \varepsilon_u)) = \varepsilon_u$. -/
lemma epsU_epsL_eq {ε_u : ℝ} (hε : ε_u < Real.log 2) :
    epsU (1 / 2) (epsL (1 / 2) ε_u) = ε_u := by
  have hexp : Real.exp ε_u < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hε
  have hd : 0 < 1 - Real.exp ε_u * (1 - (1 / 2 : ℝ)) := by linarith
  have harg : 0 < (1 / 2 : ℝ) / (1 - Real.exp ε_u * (1 - (1 / 2 : ℝ))) :=
    div_pos (by norm_num) hd
  rw [epsU_def, epsL_def, Real.exp_neg, Real.exp_log harg]
  have hid :
      (1 - ((1 / 2 : ℝ) / (1 - Real.exp ε_u * (1 - (1 / 2 : ℝ))))⁻¹ * (1 - (1 / 2 : ℝ))) /
        (1 / 2 : ℝ) = Real.exp ε_u := by
    field_simp [hd.ne']
    ring
  rw [hid, Real.log_exp]

/-- Binary uniform right-inversion identity: for $-\ln 2 < \varepsilon_l$,
$\varepsilon_l(1/2, \varepsilon_u(1/2, \varepsilon_l)) = \varepsilon_l$. -/
lemma epsL_epsU_eq_of_neg_log_two_lt {ε_l : ℝ} (hε : -Real.log 2 < ε_l) :
    epsL (1 / 2) (epsU (1 / 2) ε_l) = ε_l := by
  have hneg : -ε_l < Real.log 2 := neg_lt.mpr hε
  have hexp : Real.exp (-ε_l) < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hneg
  have harg : 0 < (1 - Real.exp (-ε_l) * (1 - (1 / 2 : ℝ))) / (1 / 2 : ℝ) := by
    have hnum : 0 < 1 - Real.exp (-ε_l) * (1 - (1 / 2 : ℝ)) := by linarith
    exact div_pos hnum (by norm_num)
  rw [epsL_def, epsU_def, Real.exp_log harg]
  have hsimp :
      1 - ((1 - Real.exp (-ε_l) * (1 - (1 / 2 : ℝ))) / (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) =
        Real.exp (-ε_l) / 2 := by ring
  have hid :
      (1 / 2 : ℝ) / (Real.exp (-ε_l) / 2) = (Real.exp (-ε_l))⁻¹ := by
    rw [div_div_div_cancel_right₀ (by norm_num), one_div]
  rw [hsimp, hid, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- Binary uniform right-inversion identity: for $\varepsilon_l \ge 0$,
$\varepsilon_l(1/2, \varepsilon_u(1/2, \varepsilon_l)) = \varepsilon_l$. -/
lemma epsL_epsU_eq {ε_l : ℝ} (hε : 0 ≤ ε_l) :
    epsL (1 / 2) (epsU (1 / 2) ε_l) = ε_l :=
  epsL_epsU_eq_of_neg_log_two_lt
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])

/-- For $0 < p_{\min} \le 1/2$, $\varepsilon_u \ge 0$, and $e^{\varepsilon_u}(1 - p_{\min}) < 1$,
applying `epsU` after `epsL` lies at or above $\varepsilon_u$, with equality at $p_{\min} = 1/2$. -/
lemma self_le_epsU_epsL {pMin ε_u : ℝ} (hp0 : 0 < pMin) (hp1 : pMin ≤ 1 / 2)
    (hε : 0 ≤ ε_u) (hden : Real.exp ε_u * (1 - pMin) < 1) :
    ε_u ≤ epsU pMin (epsL pMin ε_u) := by
  have hpos : 0 < 1 - Real.exp ε_u * (1 - pMin) := sub_pos.mpr hden
  have harg : 0 < pMin / (1 - Real.exp ε_u * (1 - pMin)) := epsL_arg_pos hp0 hden
  have hεl : 0 ≤ epsL pMin ε_u := epsL_nonneg hε hp0 (by linarith) hden
  have hargU : 0 < (1 - Real.exp (-epsL pMin ε_u) * (1 - pMin)) / pMin :=
    epsU_arg_pos hp0 (by linarith) hεl
  rw [epsU_def, Real.le_log_iff_exp_le hargU, epsL_def, Real.exp_neg, Real.exp_log harg]
  have hexp1 : 1 ≤ Real.exp ε_u := Real.one_le_exp hε
  have hp2 : 2 * pMin ≤ 1 := by linarith
  have hid :
      (1 - (pMin / (1 - Real.exp ε_u * (1 - pMin)))⁻¹ * (1 - pMin)) / pMin - Real.exp ε_u =
        (1 - 2 * pMin) * (Real.exp ε_u - 1) / pMin ^ 2 := by
    have hp_ne : pMin ≠ 0 := hp0.ne'
    have hpos_ne : 1 - Real.exp ε_u * (1 - pMin) ≠ 0 := hpos.ne'
    field_simp [hp_ne, hpos_ne]
    ring
  have hdiff :
      0 ≤ (1 - (pMin / (1 - Real.exp ε_u * (1 - pMin)))⁻¹ * (1 - pMin)) / pMin -
        Real.exp ε_u := by
    rw [hid]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hexp1)) (sq_nonneg pMin)
  linarith

end ParameterTransformations

end Papers.arxiv_2402_12967

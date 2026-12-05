module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Cuzzolin, "Generalising realisability
   in statistical learning theory under epistemic uncertainty", arXiv:2402.14759 (v1),
   https://arxiv.org/abs/2402.14759. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization

/-!
# Statistical Learning Theory Foundations: Risk, ERM, Uniform Convergence, and Hoeffding Bounds

This module formalizes the classical statistical learning theory definitions and finite-class
generalization bounds from Sections 1, 2, 3.1, and 3.2 of Fabio Cuzzolin, *Generalising
realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`).

All definitions and theorems are stated on canonical `MeasureTheory.Measure` and
`ProbabilityTheory` empirical-process carriers:

1. **Expected risk, empirical risk, ERM, and excess risk (Section 1)**:
   the zero-one loss `zeroOneLoss`, expected risk `expectedRisk` (Eq. (1)), expected risk
   minimizers `IsExpectedRiskMinimizer` (Eq. (2)), empirical risk `empiricalRisk` via
   `ProbabilityTheory.empiricalExpectation` (Eq. (3)), empirical risk minimizers
   `IsEmpiricalRiskMinimizer` and canonical finite-class selector `finsetERM` (Eq. (4)), and
   excess risk `excessRisk` (Eq. (5)).
2. **Probably Approximately Correct (PAC) learning and realisability (Sections 2–3.1)**:
   PAC excess-risk probability bounds `IsPACBound` (Definition 1), realisability `IsRealisable`
   (Eq. (6)), the finite union bound `measureReal_biUnion_finset_le` (Eq. (7)), and the reduction
   of ERM excess risk to two-sided uniform convergence
   `excessRisk_le_two_mul_empiricalSupDiscrepancy` and
   `measureReal_excessRisk_ge_le_uniform_convergence` (Eq. (8)).
3. **Concentration inequalities and non-realisable finite-class PAC bounds (Sections 3.1–3.2)**:
   Markov's inequality `measureReal_ge_le_integral_div`, one-sided Hoeffding sample-mean
   concentration `measureReal_mean_ge_mean_integral_add_le_hoeffding` (Eq. (9)), and the finite
   non-realisable PAC bound $\varepsilon = \sqrt{2(\log |\mathcal{H}| + \log (2/\delta))/n}$
   (`measureReal_excessRisk_ge_le_finite_nonrealisable` and
   `measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta`).

## Main declarations

* `Papers.arxiv_2402_14759.zeroOneLoss`, `Papers.arxiv_2402_14759.expectedRisk`,
  `Papers.arxiv_2402_14759.IsExpectedRiskMinimizer`, `Papers.arxiv_2402_14759.empiricalRisk`,
  `Papers.arxiv_2402_14759.IsEmpiricalRiskMinimizer`, `Papers.arxiv_2402_14759.finsetERM`,
  `Papers.arxiv_2402_14759.excessRisk`, `Papers.arxiv_2402_14759.lossClass`
* `Papers.arxiv_2402_14759.IsPACBound`, `Papers.arxiv_2402_14759.IsRealisable`
* `Papers.arxiv_2402_14759.excessRisk_le_two_mul_empiricalSupDiscrepancy`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_ge_le_uniform_convergence`
* `Papers.arxiv_2402_14759.measureReal_ge_le_integral_div`,
  `Papers.arxiv_2402_14759.measureReal_mean_ge_mean_integral_add_le_hoeffding`,
  `Papers.arxiv_2402_14759.finiteNonRealisablePACEpsilon`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_ge_le_finite_nonrealisable`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_ge_finiteNonRealisablePACEpsilon_le`,
  `Papers.arxiv_2402_14759.isPACBound_finite_nonrealisable`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta`,
  `Papers.arxiv_2402_14759.exists_nonrealisable_finite_pac_witness`

## Source correspondence

* `belief2018pac.tex` (`arXiv:2402.14759v1`):
  - Section 1, Eqs. (1)–(5): `zeroOneLoss`, `expectedRisk`, `IsExpectedRiskMinimizer`,
    `empiricalRisk`, `IsEmpiricalRiskMinimizer`, `finsetERM`, `excessRisk`.
  - Section 2, Definition 1: `IsPACBound`.
  - Section 3.1, Eqs. (6)–(9): `IsRealisable`, `measureReal_biUnion_finset_le`,
    `excessRisk_le_two_mul_empiricalSupDiscrepancy`,
    `measureReal_excessRisk_ge_le_uniform_convergence`, `measureReal_ge_le_integral_div`,
    `measureReal_mean_ge_mean_integral_add_le_hoeffding`.
  - Section 3.2: `finiteNonRealisablePACEpsilon`,
    `measureReal_excessRisk_ge_le_finite_nonrealisable`,
    `measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14759

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩

/-! ### 1. Loss Functions, Expected Risk, Empirical Risk, ERM, and Excess Risk -/

section RiskDefinitions

variable {X Y : Type*}

/-- The zero-one classification loss $l((x, y), h) = \mathbb{I}[y \neq h(x)]$, taking value `1`
when `z.2 ≠ h z.1` and `0` when `z.2 = h z.1`. -/
def zeroOneLoss (h : X → Y) (z : X × Y) : ℝ := by
  classical
  exact if z.2 ≠ h z.1 then 1 else 0

/-- Definitional expansion of `zeroOneLoss`. -/
lemma zeroOneLoss_def [DecidableEq Y] (h : X → Y) (z : X × Y) :
    zeroOneLoss h z = if z.2 ≠ h z.1 then 1 else 0 := by
  unfold zeroOneLoss
  congr

/-- At a correctly classified pair `z.2 = h z.1`, `zeroOneLoss` vanishes. -/
@[simp, grind =]
theorem zeroOneLoss_eq_zero_iff {h : X → Y} {z : X × Y} :
    zeroOneLoss h z = 0 ↔ z.2 = h z.1 := by
  classical
  simp [zeroOneLoss]

/-- At a misclassified pair `z.2 ≠ h z.1`, `zeroOneLoss` equals `1`. -/
@[simp, grind =]
theorem zeroOneLoss_eq_one_iff {h : X → Y} {z : X × Y} :
    zeroOneLoss h z = 1 ↔ z.2 ≠ h z.1 := by
  classical
  simp [zeroOneLoss]

/-- `zeroOneLoss` is non-negative at every input-output pair. -/
theorem zeroOneLoss_nonneg (h : X → Y) (z : X × Y) : 0 ≤ zeroOneLoss h z := by
  classical
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- `zeroOneLoss` is bounded above by `1` at every input-output pair. -/
theorem zeroOneLoss_le_one (h : X → Y) (z : X × Y) : zeroOneLoss h z ≤ 1 := by
  classical
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- `zeroOneLoss h z` lies in the unit interval `[0, 1]`. -/
theorem zeroOneLoss_mem_Icc (h : X → Y) (z : X × Y) : zeroOneLoss h z ∈ Icc (0 : ℝ) 1 :=
  ⟨zeroOneLoss_nonneg h z, zeroOneLoss_le_one h z⟩

/-- Pairwise oscillation of `zeroOneLoss h` is at most `1`. -/
theorem abs_zeroOneLoss_sub_le_one (h : X → Y) (z z' : X × Y) :
    |zeroOneLoss h z - zeroOneLoss h z'| ≤ 1 :=
  abs_sub_le_one_of_mem_Icc (zeroOneLoss_mem_Icc h z) (zeroOneLoss_mem_Icc h z')

/-- The loss class $\mathcal{A} = \{z \mapsto l(z, h) : h \in \mathcal{H}\}$ associated with a
loss function `ℓ` and hypothesis class `ℋ`. -/
def lossClass (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) : Set (X × Y → ℝ) :=
  ℓ '' ℋ

/-- Definitional expansion of `lossClass`. -/
lemma lossClass_def (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) :
    lossClass ℓ ℋ = ℓ '' ℋ := rfl

/-- Membership characterization for `lossClass`. -/
@[simp, grind =]
theorem mem_lossClass_iff {ℓ : (X → Y) → X × Y → ℝ} {ℋ : Set (X → Y)} {f : X × Y → ℝ} :
    f ∈ lossClass ℓ ℋ ↔ ∃ h ∈ ℋ, ℓ h = f :=
  Iff.rfl

/-- The empirical risk $\hat{L}_D(h) = \frac{1}{|\kappa|} \sum_{i \in \kappa} l(D_i, h)$ of a
hypothesis `h` over a finite training sample `D : κ → X × Y`, defined via
`ProbabilityTheory.empiricalExpectation`. -/
def empiricalRisk {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (D : κ → X × Y) (h : X → Y) : ℝ :=
  empiricalExpectation D (ℓ h)

/-- Definitional expansion of `empiricalRisk` in terms of `empiricalExpectation`. -/
lemma empiricalRisk_def {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (D : κ → X × Y) (h : X → Y) :
    empiricalRisk ℓ D h = empiricalExpectation D (ℓ h) := rfl

/-- Explicit sample-average expansion of `empiricalRisk`. -/
theorem empiricalRisk_eq_sum {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (D : κ → X × Y) (h : X → Y) :
    empiricalRisk ℓ D h = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ℓ h (D i) :=
  rfl

/-- A hypothesis `hHat` is an empirical risk minimizer (ERM) on a training sample `D` over `ℋ`
if `hHat ∈ ℋ` and `empiricalRisk ℓ D hHat ≤ empiricalRisk ℓ D h` for all `h ∈ ℋ`. -/
def IsEmpiricalRiskMinimizer {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) (D : κ → X × Y) (hHat : X → Y) : Prop :=
  hHat ∈ ℋ ∧ ∀ h ∈ ℋ, empiricalRisk ℓ D hHat ≤ empiricalRisk ℓ D h

/-- Characterization of `IsEmpiricalRiskMinimizer`. -/
@[simp, grind =]
theorem isEmpiricalRiskMinimizer_iff {κ : Type*} [Fintype κ] {ℓ : (X → Y) → X × Y → ℝ}
    {ℋ : Set (X → Y)} {D : κ → X × Y} {hHat : X → Y} :
    IsEmpiricalRiskMinimizer ℓ ℋ D hHat ↔
      hHat ∈ ℋ ∧ ∀ h ∈ ℋ, empiricalRisk ℓ D hHat ≤ empiricalRisk ℓ D h :=
  Iff.rfl

/-- Every nonempty finite hypothesis class `ℋ : Finset (X → Y)` admits an empirical risk minimizer
on any sample `D`. -/
theorem exists_isEmpiricalRiskMinimizer_finset {κ : Type*} [Fintype κ]
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)} (hℋ : ℋ.Nonempty) (D : κ → X × Y) :
    ∃ hHat : X → Y, IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D hHat :=
  Finset.exists_min_image ℋ (fun h ↦ empiricalRisk ℓ D h) hℋ

/-- Canonical empirical risk minimizer selector on a nonempty finite hypothesis class `ℋ`. -/
def finsetERM {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Finset (X → Y)) (hℋ : ℋ.Nonempty) (D : κ → X × Y) : X → Y :=
  (exists_isEmpiricalRiskMinimizer_finset ℓ hℋ D).choose

/-- `finsetERM` always selects a valid empirical risk minimizer in `ℋ`. -/
theorem isEmpiricalRiskMinimizer_finsetERM {κ : Type*} [Fintype κ]
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Finset (X → Y)) (hℋ : ℋ.Nonempty) (D : κ → X × Y) :
    IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D (finsetERM ℓ ℋ hℋ D) :=
  (exists_isEmpiricalRiskMinimizer_finset ℓ hℋ D).choose_spec

/-- `finsetERM` belongs to `ℋ` for every sample `D`. -/
theorem finsetERM_mem {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Finset (X → Y)) (hℋ : ℋ.Nonempty) (D : κ → X × Y) :
    finsetERM ℓ ℋ hℋ D ∈ ℋ :=
  (isEmpiricalRiskMinimizer_finsetERM ℓ ℋ hℋ D).1

/-- `finsetERM` achieves the minimum empirical risk over `ℋ`. -/
theorem empiricalRisk_finsetERM_le {κ : Type*} [Fintype κ] (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Finset (X → Y)) (hℋ : ℋ.Nonempty) (D : κ → X × Y) {h : X → Y} (hh : h ∈ ℋ) :
    empiricalRisk ℓ D (finsetERM ℓ ℋ hℋ D) ≤ empiricalRisk ℓ D h :=
  (isEmpiricalRiskMinimizer_finsetERM ℓ ℋ hℋ D).2 h hh

variable [MeasurableSpace (X × Y)]

/-- The expected risk $L_P(h) = \mathbb{E}_{(x,y)\sim P}[l((x,y), h)] =
\int l(z, h)\,\mathrm{d}P(z)$ of a hypothesis `h` under a distribution `P` on `X × Y`. -/
def expectedRisk (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) : ℝ :=
  ∫ z, ℓ h z ∂P

/-- Definitional expansion of `expectedRisk`. -/
lemma expectedRisk_def (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) :
    expectedRisk P ℓ h = ∫ z, ℓ h z ∂P := rfl

/-- A hypothesis `hStar` is an expected risk minimizer over `ℋ` under `P` and `ℓ` if `hStar ∈ ℋ`
and `L_P(hStar) ≤ L_P(h)` for all `h ∈ ℋ`. -/
def IsExpectedRiskMinimizer (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) (hStar : X → Y) : Prop :=
  hStar ∈ ℋ ∧ ∀ h ∈ ℋ, expectedRisk P ℓ hStar ≤ expectedRisk P ℓ h

/-- Characterization of `IsExpectedRiskMinimizer`. -/
@[simp, grind =]
theorem isExpectedRiskMinimizer_iff {P : Measure (X × Y)} {ℓ : (X → Y) → X × Y → ℝ}
    {ℋ : Set (X → Y)} {hStar : X → Y} :
    IsExpectedRiskMinimizer P ℓ ℋ hStar ↔
      hStar ∈ ℋ ∧ ∀ h ∈ ℋ, expectedRisk P ℓ hStar ≤ expectedRisk P ℓ h :=
  Iff.rfl

/-- The excess risk $L_P(h) - L_P(h^*)$ of a hypothesis `h` relative to a reference hypothesis
`hStar` under `P` and `ℓ`. -/
def excessRisk (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) (h hStar : X → Y) : ℝ :=
  expectedRisk P ℓ h - expectedRisk P ℓ hStar

/-- Definitional expansion of `excessRisk`. -/
lemma excessRisk_def (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) (h hStar : X → Y) :
    excessRisk P ℓ h hStar = expectedRisk P ℓ h - expectedRisk P ℓ hStar := rfl

/-- If `hStar` is an expected risk minimizer over `ℋ` and `h ∈ ℋ`, then `excessRisk P ℓ h hStar`
is non-negative. -/
theorem excessRisk_nonneg_of_isExpectedRiskMinimizer {P : Measure (X × Y)}
    {ℓ : (X → Y) → X × Y → ℝ} {ℋ : Set (X → Y)} {h hStar : X → Y} (hh : h ∈ ℋ)
    (hmin : IsExpectedRiskMinimizer P ℓ ℋ hStar) :
    0 ≤ excessRisk P ℓ h hStar :=
  sub_nonneg.mpr (hmin.2 h hh)

end RiskDefinitions

/-! ### 2. PAC Learning, Realisability, Union Bound, and Uniform Convergence Reduction -/

section PACAndUniformConvergence

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- A learning algorithm `hHat : (Fin n → X × Y) → (X → Y)` satisfies the $(\varepsilon, \delta)$
Probably Approximately Correct (PAC) excess-risk bound relative to a distribution `P`, loss `ℓ`,
and target hypothesis `hStar` if $\mathbb{P}_{D \sim P^{\otimes n}}(L_P(\hat{h}(D)) - L_P(h^*) >
\varepsilon) \le \delta$. -/
def IsPACBound {n : ℕ} (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ)
    (hStar : X → Y) (hHat : (Fin n → X × Y) → (X → Y)) (ε δ : ℝ) : Prop :=
  (Measure.pi fun _ : Fin n ↦ P).real
    {D : Fin n → X × Y | ε < excessRisk P ℓ (hHat D) hStar} ≤ δ

/-- Characterization of `IsPACBound`. -/
@[simp, grind =]
theorem isPACBound_iff {n : ℕ} {P : Measure (X × Y)} {ℓ : (X → Y) → X × Y → ℝ}
    {hStar : X → Y} {hHat : (Fin n → X × Y) → (X → Y)} {ε δ : ℝ} :
    IsPACBound P ℓ hStar hHat ε δ ↔
      (Measure.pi fun _ : Fin n ↦ P).real
        {D : Fin n → X × Y | ε < excessRisk P ℓ (hHat D) hStar} ≤ δ :=
  Iff.rfl

/-- A hypothesis class `ℋ` is realisable under a distribution `P` and loss `ℓ` if there exists a
hypothesis `hStar ∈ ℋ` with zero expected risk $L_P(h^*) = 0$. -/
def IsRealisable (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) : Prop :=
  ∃ hStar ∈ ℋ, expectedRisk P ℓ hStar = 0

/-- Characterization of `IsRealisable`. -/
@[simp, grind =]
theorem isRealisable_iff {P : Measure (X × Y)} {ℓ : (X → Y) → X × Y → ℝ}
    {ℋ : Set (X → Y)} :
    IsRealisable P ℓ ℋ ↔ ∃ hStar ∈ ℋ, expectedRisk P ℓ hStar = 0 :=
  Iff.rfl

/-- When $L_P(h^*) = 0$, the excess risk $L_P(h) - L_P(h^*)$ reduces to $L_P(h)$. -/
@[simp]
theorem excessRisk_eq_expectedRisk_of_eq_zero {P : Measure (X × Y)}
    {ℓ : (X → Y) → X × Y → ℝ} (h : X → Y) {hStar : X → Y}
    (hzero : expectedRisk P ℓ hStar = 0) :
    excessRisk P ℓ h hStar = expectedRisk P ℓ h := by
  rw [excessRisk_def, hzero, sub_zero]

/-- **Finite union bound** (Eq. (7)): for any measure `μ` and finite index set `S`,
$\mu(\bigcup_{k \in S} A_k) \le \sum_{k \in S} \mu(A_k)$ in real-valued measure. -/
theorem measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ k ∈ S, A k) ≤ ∑ k ∈ S, μ.real (A k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le (A a) (⋃ k ∈ s, A k)).trans (add_le_add le_rfl ih)

/-- **Pointwise reduction of ERM excess risk to uniform convergence**: for any empirical risk
minimizer `hHat` over `ℋ` on sample `D` and any reference hypothesis `hStar ∈ ℋ`,
$L_P(\hat{h}) - L_P(h^*) \le 2 \sup_{h \in \mathcal{H}} |L_P(h) - \hat{L}_D(h)|$. -/
theorem excessRisk_le_two_mul_empiricalSupDiscrepancy {κ : Type*} [Fintype κ]
    (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    {D : κ → X × Y} {hHat hStar : X → Y}
    (herm : IsEmpiricalRiskMinimizer ℓ ℋ D hHat) (hStar_mem : hStar ∈ ℋ)
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation D f - ∫ z, f z ∂P|) '' lossClass ℓ ℋ)) :
    excessRisk P ℓ hHat hStar ≤ 2 * empiricalSupDiscrepancy P (lossClass ℓ ℋ) D := by
  have h1 : expectedRisk P ℓ hHat - empiricalRisk ℓ D hHat ≤
      empiricalSupDiscrepancy P (lossClass ℓ ℋ) D := by
    have hmem : ℓ hHat ∈ lossClass ℓ ℋ := ⟨hHat, herm.1, rfl⟩
    have habs := abs_sub_le_empiricalSupDiscrepancy hbdd hmem
    rw [abs_sub_comm] at habs
    exact (le_abs_self (expectedRisk P ℓ hHat - empiricalRisk ℓ D hHat)).trans habs
  have h2 : empiricalRisk ℓ D hStar - expectedRisk P ℓ hStar ≤
      empiricalSupDiscrepancy P (lossClass ℓ ℋ) D := by
    have hmem : ℓ hStar ∈ lossClass ℓ ℋ := ⟨hStar, hStar_mem, rfl⟩
    exact (le_abs_self (empiricalRisk ℓ D hStar - expectedRisk P ℓ hStar)).trans
      (abs_sub_le_empiricalSupDiscrepancy hbdd hmem)
  have hmin : empiricalRisk ℓ D hHat ≤ empiricalRisk ℓ D hStar := herm.2 hStar hStar_mem
  rw [excessRisk_def]
  linarith

/-- **Reduction of PAC excess-risk probability to uniform convergence** (Eq. (8)): for any ERM
selector `hHat` on `ℋ` and any `hStar ∈ ℋ`,
$\mathbb{P}(L_P(\hat{h}(D)) - L_P(h^*) \ge \varepsilon) \le
  \mathbb{P}(\sup_{h \in \mathcal{H}} |L_P(h) - \hat{L}_D(h)| \ge \varepsilon / 2)$. -/
theorem measureReal_excessRisk_ge_le_uniform_convergence {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hint : ∀ h ∈ ℋ, Integrable (ℓ h) P) {B : ℝ}
    (hosc : ∀ h ∈ ℋ, ∀ z z' : X × Y, |ℓ h z - ℓ h z'| ≤ B)
    {hHat : (κ → X × Y) → (X → Y)} (herm : ∀ D, IsEmpiricalRiskMinimizer ℓ ℋ D (hHat D))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) (ε : ℝ) :
    (Measure.pi fun _ : κ ↦ P).real
        {D : κ → X × Y | ε ≤ excessRisk P ℓ (hHat D) hStar} ≤
      (Measure.pi fun _ : κ ↦ P).real
        {D : κ → X × Y | ε / 2 ≤ empiricalSupDiscrepancy P (lossClass ℓ ℋ) D} := by
  refine measureReal_mono fun D hD ↦ ?_
  have hD' : ε ≤ excessRisk P ℓ (hHat D) hStar := by simpa only [mem_ofPred_eq] using hD
  have hbdd : BddAbove ((fun f ↦ |empiricalExpectation D f - ∫ z, f z ∂P|) '' lossClass ℓ ℋ) := by
    refine bddAbove_empiricalSupDiscrepancy_of_osc P ?_ (B := B) ?_ D
    · rintro _ ⟨h, hh, rfl⟩; exact hint h hh
    · rintro _ ⟨h, hh, rfl⟩; exact hosc h hh
  have hstep := excessRisk_le_two_mul_empiricalSupDiscrepancy P ℓ (herm D) hStar_mem hbdd
  change ε / 2 ≤ empiricalSupDiscrepancy P (lossClass ℓ ℋ) D
  linarith

end PACAndUniformConvergence

/-! ### 3. Markov's Inequality, Hoeffding's Inequality, and Finite Non-Realisable PAC Bounds -/

section ConcentrationAndFiniteNonRealisable

/-- **Markov's inequality** (Section 3.1, item 1): for any measure `μ`, almost-everywhere
non-negative integrable random variable `Z`, and threshold `t > 0`,
$\mu(\{ω \mid Z(\omega) \ge t\}) \le \mathbb{E}[Z] / t$. -/
theorem measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Z : Ω → ℝ} (hZ_int : Integrable Z μ)
    (hZ_nn : 0 ≤ᵐ[μ] Z) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ Z ω} ≤ (∫ ω, Z ω ∂μ) / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hZ_nn hZ_int t

/-- **One-sided Hoeffding inequality for independent bounded random variables** (Section 3.1,
item 2, Eq. (9)): if $Z_1, \dots, Z_n$ are independent with $Z_i \in [a_i, b_i]$ a.s., then for
$\hat{\mu}_n = \frac{1}{n} \sum_{i=1}^n Z_i$ and $\varepsilon \ge 0$,
$\mathbb{P}(\hat{\mu}_n \ge \mathbb{E}[\hat{\mu}_n] + \varepsilon) \le
  \exp(-2 n^2 \varepsilon^2 / \sum_{i=1}^n (b_i - a_i)^2)$. -/
theorem measureReal_mean_ge_mean_integral_add_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i)) {a b : Fin n → ℝ}
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Icc (a i) (b i))
    (hsum_pos : 0 < ∑ i, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ) + ε ≤ (n : ℝ)⁻¹ * ∑ i, Z i ω} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 * ε ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  let v : Fin n → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ Z i ω - μ[Z i]) (v i) μ := fun i ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hbdd i)
  have hindep_c : iIndepFun (fun i ω ↦ Z i ω - μ[Z i]) μ :=
    hindep.comp (fun _ (x : ℝ) ↦ x - _) fun _ ↦ measurable_id.sub measurable_const
  let c : ℝ≥0 := ⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
  have hmean_subG : HasSubgaussianMGF
      (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i, Z i ω) - ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ))
      (c * ∑ i, v i) μ := by
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (X := fun i ω ↦ Z i ω - μ[Z i])
      hindep_c (s := Finset.univ) fun i _ ↦ hsubG i
    refine (hsum.const_mul (n : ℝ)⁻¹).congr (ae_of_all μ fun ω ↦ ?_)
    simp only [Finset.sum_sub_distrib]; ring
  have hv_coe : ((c * ∑ i, v i : ℝ≥0) : ℝ) = ((n : ℝ)⁻¹) ^ 2 * (∑ i, (b i - a i) ^ 2) / 4 := by
    have hdiv : ∀ i, ((v i : ℝ≥0) : ℝ) = (b i - a i) ^ 2 / 4 := fun i ↦ by
      dsimp [v]; rw [div_pow, sq_abs]; norm_num
    rw [NNReal.coe_mul, NNReal.coe_sum, show (c : ℝ) = ((n : ℝ)⁻¹) ^ 2 from rfl]
    simp_rw [hdiv, ← Finset.sum_div]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_ne : ∑ i, (b i - a i) ^ 2 ≠ 0 := hsum_pos.ne'
  have hset : {ω | ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ) + ε ≤ (n : ℝ)⁻¹ * ∑ i, Z i ω} =
      {ω | ε ≤ ((n : ℝ)⁻¹ * ∑ i, Z i ω) - ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Z i ω' ∂μ)} := by
    ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (hmean_subG.measure_ge_le hε).trans_eq ?_
  congr 1; rw [hv_coe]; field_simp; ring

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- The finite non-realisable PAC generalization radius
$\varepsilon = \sqrt{\frac{2(\log |\mathcal{H}| + \log(2/\delta))}{n}}$ from Section 3.2. -/
def finiteNonRealisablePACEpsilon (cardH n : ℕ) (δ : ℝ) : ℝ :=
  √(2 * (Real.log (cardH : ℝ) + Real.log (2 / δ)) / (n : ℝ))

/-- Definitional expansion of `finiteNonRealisablePACEpsilon`. -/
lemma finiteNonRealisablePACEpsilon_def (cardH n : ℕ) (δ : ℝ) :
    finiteNonRealisablePACEpsilon cardH n δ =
      √(2 * (Real.log (cardH : ℝ) + Real.log (2 / δ)) / (n : ℝ)) := rfl

/-- **Finite non-realisable PAC uniform-convergence tail bound** (Section 3.2): for a finite
hypothesis class `ℋ : Finset (X → Y)` with $[0, 1]$-valued measurable losses, any ERM selector
`hHat`, any `hStar ∈ ℋ`, and any $\varepsilon \ge 0$,
$\mathbb{P}(L_P(\hat{h}(D)) - L_P(h^*) \ge \varepsilon) \le
  2 |\mathcal{H}| \exp(-n\varepsilon^2/2)$. -/
theorem measureReal_excessRisk_ge_le_finite_nonrealisable
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)}
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ D, IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D (hHat D))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {D : Fin n → X × Y | ε ≤ excessRisk P ℓ (hHat D) hStar} ≤
      2 * (ℋ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  classical
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hne : ℋ.Nonempty := ⟨hStar, hStar_mem⟩
  have hint : ∀ h ∈ (ℋ : Set (X → Y)), Integrable (ℓ h) P := fun h hh ↦
    Integrable.of_bound (hmeas h hh).aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd h hh z).1]; exact (hbdd h hh z).2)
  have hosc : ∀ h ∈ (ℋ : Set (X → Y)), ∀ z z', |ℓ h z - ℓ h z'| ≤ (1 : ℝ) := fun h hh z z' ↦
    abs_sub_le_one_of_mem_Icc (hbdd h hh z) (hbdd h hh z')
  have hunif := measureReal_excessRisk_ge_le_uniform_convergence P ℓ hint hosc herm hStar_mem ε
  have hsub : {D : Fin n → X × Y | ε / 2 ≤ empiricalSupDiscrepancy P (lossClass ℓ ℋ) D} ⊆
      ⋃ h ∈ ℋ, {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|} := by
    intro D hD
    have hD' : ε / 2 ≤ empiricalSupDiscrepancy P (lossClass ℓ ℋ) D := by
      simpa only [mem_ofPred_eq] using hD
    have hne_loss : (ℋ.image ℓ).Nonempty := hne.image ℓ
    have hsup_eq : empiricalSupDiscrepancy P (lossClass ℓ ℋ) D =
        (ℋ.image ℓ).sup' hne_loss (fun f ↦ |empiricalExpectation D f - ∫ z, f z ∂P|) := by
      rw [lossClass_def, ← Finset.coe_image,
        empiricalSupDiscrepancy_coe_finset_eq_sup' P hne_loss D]
    rw [hsup_eq] at hD'
    obtain ⟨f, hf, hle⟩ := Finset.exists_mem_eq_sup' hne_loss
      (fun f ↦ |empiricalExpectation D f - ∫ z, f z ∂P|)
    rw [hle] at hD'
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hf
    exact mem_iUnion₂.mpr ⟨h, hh, hD'⟩
  have hhoef : ∀ h ∈ ℋ,
      Pn.real {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|} ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := fun h hh ↦ by
    have hstep := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
      (P := P) hn (hmeas h hh) zero_lt_one (ae_of_all P (hbdd h hh)) (div_nonneg hε zero_le_two)
    refine hstep.trans_eq ?_
    congr 2; ring
  calc Pn.real {D : Fin n → X × Y | ε ≤ excessRisk P ℓ (hHat D) hStar}
      ≤ Pn.real {D : Fin n → X × Y | ε / 2 ≤ empiricalSupDiscrepancy P (lossClass ℓ ℋ) D} := hunif
    _ ≤ Pn.real (⋃ h ∈ ℋ,
          {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|}) :=
        measureReal_mono hsub (measure_ne_top Pn _)
    _ ≤ ∑ h ∈ ℋ, Pn.real
          {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|} :=
        measureReal_biUnion_finset_le Pn ℋ _
    _ ≤ ∑ _h ∈ ℋ, 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := Finset.sum_le_sum hhoef
    _ = 2 * (ℋ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma two_card_mul_exp_finiteNonRealisable_le {cardH n : ℕ} {δ : ℝ}
    (hcard : 0 < cardH) (hn : 0 < n) (hδ : 0 < δ) :
    2 * (cardH : ℝ) *
      Real.exp (-(n : ℝ) * (finiteNonRealisablePACEpsilon cardH n δ) ^ 2 / 2) ≤ δ := by
  have hcard_pos : 0 < (cardH : ℝ) := Nat.cast_pos.mpr hcard
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let ε := finiteNonRealisablePACEpsilon cardH n δ
  by_cases hδ2 : 2 * (cardH : ℝ) ≤ δ
  · have hexp_le : Real.exp (-(n : ℝ) * ε ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) (sq_nonneg ε)) zero_le_two)
    calc 2 * (cardH : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2)
        ≤ 2 * (cardH : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ δ := by linarith
  · push Not at hδ2
    have hlog_sum_pos : 0 ≤ Real.log (cardH : ℝ) + Real.log (2 / δ) := by
      rw [← Real.log_mul hcard_pos.ne' (div_pos zero_lt_two hδ).ne']
      refine Real.log_nonneg ?_
      rw [mul_div_assoc', le_div_iff₀ hδ]
      linarith
    have hε_sq : ε ^ 2 = 2 * (Real.log (cardH : ℝ) + Real.log (2 / δ)) / (n : ℝ) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_sum_pos) hn_pos.le)
    have hexp_arg : -(n : ℝ) * ε ^ 2 / 2 = -(Real.log (cardH : ℝ) + Real.log (2 / δ)) := by
      rw [hε_sq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]
    rw [show finiteNonRealisablePACEpsilon cardH n δ = ε from rfl,
      hexp_arg, Real.exp_neg, Real.exp_add, Real.exp_log hcard_pos,
      Real.exp_log (div_pos zero_lt_two hδ)]
    have heq : 2 * (cardH : ℝ) * ((cardH : ℝ) * (2 / δ))⁻¹ = δ := by
      field_simp [hcard_pos.ne', hδ.ne']
    exact heq.le

/-- **Tail-probability form of the finite non-realisable PAC bound** (Section 3.2, line 159):
for a finite hypothesis class `ℋ` with $[0, 1]$-valued measurable losses, any ERM selector `hHat`,
any `hStar ∈ ℋ`, and $\delta > 0$,
$\mathbb{P}_{D \sim P^{\otimes n}}\left(L_P(\hat{h}(D)) - L_P(h^*) \ge
  \sqrt{\frac{2(\log |\mathcal{H}| + \log(2/\delta))}{n}}\right) \le \delta$. -/
theorem measureReal_excessRisk_ge_finiteNonRealisablePACEpsilon_le
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)}
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ D, IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D (hHat D))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {D : Fin n → X × Y |
        finiteNonRealisablePACEpsilon ℋ.card n δ ≤ excessRisk P ℓ (hHat D) hStar} ≤ δ := by
  have hcard : 0 < ℋ.card := Finset.card_pos.mpr ⟨hStar, hStar_mem⟩
  exact (measureReal_excessRisk_ge_le_finite_nonrealisable
    P hn ℓ hmeas hbdd herm hStar_mem (Real.sqrt_nonneg _)).trans
    (two_card_mul_exp_finiteNonRealisable_le hcard hn hδ)

/-- **PAC-bound form (Definition 1) for finite non-realisable hypothesis classes** (Section 3.2):
any ERM selector `hHat` satisfies `IsPACBound` at $\varepsilon =
\sqrt{2(\log |\mathcal{H}| + \log(2/\delta))/n}$. -/
theorem isPACBound_finite_nonrealisable
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)}
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ D, IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D (hHat D))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) :
    IsPACBound P ℓ hStar hHat (finiteNonRealisablePACEpsilon ℋ.card n δ) δ := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hsub : {D : Fin n → X × Y |
      finiteNonRealisablePACEpsilon ℋ.card n δ < excessRisk P ℓ (hHat D) hStar} ⊆
      {D : Fin n → X × Y |
        finiteNonRealisablePACEpsilon ℋ.card n δ ≤ excessRisk P ℓ (hHat D) hStar} :=
    fun _ hD ↦ le_of_lt (by simpa only [mem_ofPred_eq] using hD)
  exact (measureReal_mono hsub (measure_ne_top Pn _)).trans
    (measureReal_excessRisk_ge_finiteNonRealisablePACEpsilon_le
      P hn ℓ hmeas hbdd herm hStar_mem hδ)

/-- **Confidence form ($1 - \delta$) of the finite non-realisable PAC bound** (Section 3.2,
line 159): for a finite hypothesis class `ℋ` with $[0, 1]$-valued measurable losses, any ERM
selector `hHat`, any `hStar ∈ ℋ`, and $\delta > 0$, with probability at least $1 - \delta$,
$L_P(\hat{h}(D)) - L_P(h^*) \le \sqrt{\frac{2(\log |\mathcal{H}| + \log(2/\delta))}{n}}$. -/
theorem measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)}
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ D, IsEmpiricalRiskMinimizer ℓ (ℋ : Set (X → Y)) D (hHat D))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {D : Fin n → X × Y |
        excessRisk P ℓ (hHat D) hStar ≤ finiteNonRealisablePACEpsilon ℋ.card n δ} := by
  classical
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcard : 0 < ℋ.card := Finset.card_pos.mpr ⟨hStar, hStar_mem⟩
  let ε := finiteNonRealisablePACEpsilon ℋ.card n δ
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  let E : Set (Fin n → X × Y) :=
    ⋃ h ∈ ℋ, {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|}
  have hmE : MeasurableSet E := ℋ.measurableSet_biUnion fun h hh ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_empiricalExpectation (hmeas h hh)).sub measurable_const))
  have hhoef : ∀ h ∈ ℋ,
      Pn.real {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|} ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := fun h hh ↦ by
    have hstep := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
      (P := P) hn (hmeas h hh) zero_lt_one (ae_of_all P (hbdd h hh)) (div_nonneg hε_nn zero_le_two)
    refine hstep.trans_eq ?_
    congr 2; ring
  have hE_le : Pn.real E ≤ δ := by
    calc Pn.real E
        ≤ ∑ h ∈ ℋ, Pn.real
            {D : Fin n → X × Y | ε / 2 ≤ |empiricalExpectation D (ℓ h) - ∫ z, ℓ h z ∂P|} :=
          measureReal_biUnion_finset_le Pn ℋ _
      _ ≤ ∑ _h ∈ ℋ, 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := Finset.sum_le_sum hhoef
      _ = 2 * (ℋ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ := two_card_mul_exp_finiteNonRealisable_le hcard hn hδ
  have hcompl_sub : Eᶜ ⊆ {D : Fin n → X × Y | excessRisk P ℓ (hHat D) hStar ≤ ε} := by
    intro D hD
    rw [mem_compl_iff, mem_iUnion₂] at hD
    push Not at hD
    have hint : ∀ h ∈ (ℋ : Set (X → Y)), Integrable (ℓ h) P := fun h hh ↦
      Integrable.of_bound (hmeas h hh).aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbdd h hh z).1]; exact (hbdd h hh z).2)
    have hosc : ∀ h ∈ (ℋ : Set (X → Y)), ∀ z z', |ℓ h z - ℓ h z'| ≤ (1 : ℝ) := fun h hh z z' ↦
      abs_sub_le_one_of_mem_Icc (hbdd h hh z) (hbdd h hh z')
    have hbdd_sup : BddAbove
        ((fun f ↦ |empiricalExpectation D f - ∫ z, f z ∂P|) '' lossClass ℓ ℋ) := by
      refine bddAbove_empiricalSupDiscrepancy_of_osc P ?_ (B := 1) ?_ D
      · rintro _ ⟨h, hh, rfl⟩; exact hint h hh
      · rintro _ ⟨h, hh, rfl⟩; exact hosc h hh
    have hsup_le : empiricalSupDiscrepancy P (lossClass ℓ ℋ) D ≤ ε / 2 := by
      rw [empiricalSupDiscrepancy_le_iff (div_nonneg hε_nn zero_le_two) hbdd_sup]
      rintro _ ⟨h, hh, rfl⟩
      exact (not_le.mp (hD h hh)).le
    have hpt := excessRisk_le_two_mul_empiricalSupDiscrepancy P ℓ (herm D) hStar_mem hbdd_sup
    change excessRisk P ℓ (hHat D) hStar ≤ ε
    linarith
  have hcompl_eq : Pn.real Eᶜ = 1 - Pn.real E := probReal_compl_eq_one_sub hmE
  exact (sub_le_sub_left hE_le 1).trans
    (hcompl_eq.symm.trans_le (measureReal_mono hcompl_sub (measure_ne_top Pn _)))

end ConcentrationAndFiniteNonRealisable

/-! ### 4. Concrete Non-Realisable Finite-Class Witness on `Bool × Bool` -/

section NonRealisableWitness

/-- Noisy binary classification distribution on `Bool × Bool`:
$(3/4)\,\delta_{(\mathrm{false}, \mathrm{false})} +
(1/4)\,\delta_{(\mathrm{false}, \mathrm{true})}$,
under which no deterministic classifier achieves zero expected zero-one risk. -/
def noisyBoolMeasure : Measure (Bool × Bool) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (false, false) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (false, true)

/-- `noisyBoolMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureNoisyBoolMeasure :
    IsProbabilityMeasure noisyBoolMeasure := by
  constructor
  simp only [noisyBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- Under `noisyBoolMeasure`, `id : Bool → Bool` has expected risk `1/4` and `Bool.not` has
expected risk `3/4`. -/
theorem expectedRisk_noisyBoolMeasure_id_and_not :
    expectedRisk noisyBoolMeasure zeroOneLoss (id : Bool → Bool) = 1 / 4 ∧
      expectedRisk noisyBoolMeasure zeroOneLoss Bool.not = 3 / 4 := by
  have hcalc : ∀ h : Bool → Bool,
      expectedRisk noisyBoolMeasure zeroOneLoss h =
        (3 / 4 : ℝ) * zeroOneLoss h (false, false) +
          (1 / 4 : ℝ) * zeroOneLoss h (false, true) := fun h ↦ by
    have : IsFiniteMeasure ((3 / 4 : ℝ≥0∞) • Measure.dirac (false, false)) := by
      constructor; simp [ENNReal.div_lt_top]
    have : IsFiniteMeasure ((1 / 4 : ℝ≥0∞) • Measure.dirac (false, true)) := by
      constructor; simp
    have hsmul1 : Integrable (zeroOneLoss h)
        ((3 / 4 : ℝ≥0∞) • Measure.dirac (false, false)) := Integrable.of_finite
    have hsmul2 : Integrable (zeroOneLoss h)
        ((1 / 4 : ℝ≥0∞) • Measure.dirac (false, true)) := Integrable.of_finite
    rw [expectedRisk_def, noisyBoolMeasure, integral_add_measure hsmul1 hsmul2,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ (Measurable.stronglyMeasurable (by measurability)),
      integral_dirac' _ _ (Measurable.stronglyMeasurable (by measurability))]
    norm_num [ENNReal.toReal_div]
  constructor
  · rw [hcalc id]
    have h0 : zeroOneLoss (id : Bool → Bool) (false, false) = 0 :=
      zeroOneLoss_eq_zero_iff.mpr rfl
    have h1 : zeroOneLoss (id : Bool → Bool) (false, true) = 1 :=
      zeroOneLoss_eq_one_iff.mpr (by simp)
    rw [h0, h1]; norm_num
  · rw [hcalc Bool.not]
    have h0 : zeroOneLoss Bool.not (false, false) = 1 :=
      zeroOneLoss_eq_one_iff.mpr (by simp)
    have h1 : zeroOneLoss Bool.not (false, true) = 0 :=
      zeroOneLoss_eq_zero_iff.mpr rfl
    rw [h0, h1]; norm_num

/-- **Intended-domain non-vacuity witness for finite non-realisable PAC learning** (Section 3.2):
on `Bool × Bool` with `noisyBoolMeasure` and `ℋ = {id, Bool.not}`, `ℋ` is genuinely non-realisable
($L_P(h) \ge 1/4 > 0$ for every $h \in \mathcal{H}$), `id` is the expected risk minimizer, and the
canonical finite-class ERM `finsetERM` satisfies both `IsPACBound` and the $1 - \delta$ confidence
bound at $\varepsilon = \sqrt{2(\log 2 + \log(2/\delta))/n}$. -/
theorem exists_nonrealisable_finite_pac_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (ℋ : Finset (Bool → Bool)) (hℋ : ℋ.Nonempty) (hStar : Bool → Bool),
      ℋ.card = 2 ∧
      ¬ IsRealisable P zeroOneLoss (ℋ : Set (Bool → Bool)) ∧
      IsExpectedRiskMinimizer P zeroOneLoss (ℋ : Set (Bool → Bool)) hStar ∧
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        IsPACBound (n := n) P zeroOneLoss hStar (finsetERM (κ := Fin n) zeroOneLoss ℋ hℋ)
          (finiteNonRealisablePACEpsilon ℋ.card n δ) δ ∧
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
          {D : Fin n → Bool × Bool |
            excessRisk P zeroOneLoss (finsetERM zeroOneLoss ℋ hℋ D) hStar ≤
              finiteNonRealisablePACEpsilon ℋ.card n δ} := by
  classical
  let ℋ : Finset (Bool → Bool) := {id, Bool.not}
  have hne : (id : Bool → Bool) ≠ Bool.not := fun h ↦ by
    have := congrFun h true; revert this; decide
  have hℋ_ne : ℋ.Nonempty := ⟨id, by simp [ℋ]⟩
  have hcard : ℋ.card = 2 := Finset.card_pair hne
  have hrisk := expectedRisk_noisyBoolMeasure_id_and_not
  have hnot_real : ¬ IsRealisable noisyBoolMeasure zeroOneLoss (ℋ : Set (Bool → Bool)) := by
    rintro ⟨h, hh, hzero⟩
    have hh' : h = id ∨ h = Bool.not := by simpa [ℋ] using hh
    rcases hh' with rfl | rfl <;> linarith [hrisk.1, hrisk.2]
  have hmin : IsExpectedRiskMinimizer noisyBoolMeasure zeroOneLoss (ℋ : Set (Bool → Bool)) id := by
    refine ⟨by simp [ℋ], fun h hh ↦ ?_⟩
    have hh' : h = id ∨ h = Bool.not := by simpa [ℋ] using hh
    rcases hh' with rfl | rfl
    · exact le_rfl
    · linarith [hrisk.1, hrisk.2]
  refine ⟨noisyBoolMeasure, inferInstance, ℋ, hℋ_ne, id, hcard, hnot_real, hmin,
    fun n hn δ hδ ↦ ⟨
      isPACBound_finite_nonrealisable noisyBoolMeasure hn zeroOneLoss
        (fun _ _ ↦ measurable_of_finite _) (fun h _ z ↦ zeroOneLoss_mem_Icc h z)
        (isEmpiricalRiskMinimizer_finsetERM zeroOneLoss ℋ hℋ_ne) (hStar := id) (by simp [ℋ]) hδ,
      measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta noisyBoolMeasure hn
        zeroOneLoss (fun _ _ ↦ measurable_of_finite _) (fun h _ z ↦ zeroOneLoss_mem_Icc h z)
        (isEmpiricalRiskMinimizer_finsetERM zeroOneLoss ℋ hℋ_ne)
        (hStar := id) (by simp [ℋ]) hδ⟩⟩

end NonRealisableWitness

end Papers.arxiv_2402_14759

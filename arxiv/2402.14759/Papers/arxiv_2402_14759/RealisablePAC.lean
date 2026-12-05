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

public import Papers.arxiv_2402_14759.Basic

/-!
# Generalisation Bounds for Realisable Finite Hypothesis Classes

This module formalizes Section 4 of Fabio Cuzzolin, *Generalising
realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`),
proving the distribution-free PAC generalisation bound for finite realisable hypothesis classes
(`Theorem 1`) together with every intermediate step of its proof:

1. **Zero-one loss expected risk and zero empirical risk events**:
   misclassification and correct-classification events `errorEvent` and `correctEvent`, identity
   $L_P(h) = P(\{(x, y) \mid y \ne h(x)\})$, and the exact product-measure identity
   $\mathbb{P}_{T \sim P^{\otimes n}}(\hat{L}_T(h) = 0) = (1 - L_P(h))^n$ for $n \ge 1$.
2. **Bad hypothesis set $B(\varepsilon)$ and ERM zero-empirical-risk reduction**:
   $B(\varepsilon) = \{h \in \mathcal{H} : L_P(h) > \varepsilon\}$ (`badHypotheses`), the event
   identity $\mathbb{P}(L_P(\hat{h}) > \varepsilon) = \mathbb{P}(\hat{h} \in B(\varepsilon))$
   (Eq. (14)), almost-sure vanishing of the ERM empirical risk
   $\hat{L}_T(\hat{h}(T)) = 0$ under realisability, and the upper bound
   $\mathbb{P}(\hat{h} \in B(\varepsilon)) \le \mathbb{P}(\exists h \in B(\varepsilon),
   \hat{L}_T(h) = 0)$ (Eq. (15)).
3. **Exponential decay, union bound over $B(\varepsilon)$, and main PAC theorem**:
   $(1 - L_P(h))^n \le e^{-\varepsilon n}$ for $h \in B(\varepsilon)$,
   the union bound $\mathbb{P}(\exists h \in B(\varepsilon), \hat{L}_T(h) = 0) \le
   |B(\varepsilon)| e^{-\varepsilon n} \le |\mathcal{H}| e^{-\varepsilon n}$, the confidence bound
   $L_P(\hat{h}(T)) \le (\log |\mathcal{H}| + \log(1/\delta))/n$ with probability at least
   $1 - \delta$ (Eq. (13)), the sample-complexity corollaries
   $n \ge (\log |\mathcal{H}| + \log(1/\delta))/\varepsilon \implies
   \mathbb{P}(L_P(\hat{h}(T)) > \varepsilon) \le \delta$ and
   $\mathbb{P}(L_P(\hat{h}(T)) \le \varepsilon) \ge 1 - \delta$, and an intended-domain binary
   classification witness on `Bool × Bool`.

## Main declarations

* `Papers.arxiv_2402_14759.errorEvent`, `Papers.arxiv_2402_14759.correctEvent`,
  `Papers.arxiv_2402_14759.expectedRisk_zeroOneLoss_eq_measureReal_errorEvent`,
  `Papers.arxiv_2402_14759.measureReal_empiricalRisk_zeroOneLoss_eq_zero`
* `Papers.arxiv_2402_14759.badHypotheses`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_gt_eq_mem_badHypotheses`,
  `Papers.arxiv_2402_14759.measureReal_mem_badHypotheses_le_exists_empiricalRisk_eq_zero`,
  `Papers.arxiv_2402_14759.measureReal_empiricalRisk_eq_zero_le_exp_of_mem_badHypotheses`,
  `Papers.arxiv_2402_14759.measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_gt_le_card_mul_exp`
* `Papers.arxiv_2402_14759.realisablePACEpsilon`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le`,
  `Papers.arxiv_2402_14759.isPACBound_realisable`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_gt_le_of_sample_complexity`,
  `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_le_ge_of_sample_complexity`,
  `Papers.arxiv_2402_14759.exists_realisable_finite_pac_witness`

## Source correspondence

* `belief2018pac.tex` (`arXiv:2402.14759v1`):
  - Section 4, Theorem 1, lines 265–275, Eq. (13): `realisablePACEpsilon`,
    `measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le`, `isPACBound_realisable`,
    `measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge`.
  - Proof of Theorem 1, lines 277–331:
    - Line 278 ($B = \{h \in \mathcal{H} : L(h) > \varepsilon\}$): `badHypotheses`.
    - Eq. (14), line 281: `measureReal_expectedRisk_gt_eq_mem_badHypotheses`.
    - Line 283 ($\hat{L}(\hat{h}) = 0$ since $\hat{L}(h^*) = L(h^*) = 0$):
      `measureReal_empiricalRisk_zeroOneLoss_ne_zero_of_expectedRisk_eq_zero`,
      `empiricalRisk_erm_eq_zero_of_empiricalRisk_eq_zero`.
    - Eq. (15), line 286:
      `measureReal_mem_badHypotheses_le_exists_empiricalRisk_eq_zero`.
    - Line 290 ($P[\hat{L}(h) = 0] = (1 - L(h))^n \le e^{-\varepsilon n}$):
      `measureReal_empiricalRisk_zeroOneLoss_eq_zero`,
      `measureReal_empiricalRisk_eq_zero_le_exp_of_mem_badHypotheses`.
    - Lines 305–312 (union bound over $B$ and $|\mathcal{H}| e^{-\varepsilon n}$):
      `measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le`,
      `measureReal_expectedRisk_erm_gt_le_card_mul_exp`.
    - Lines 323–327 (sample complexity
      $n \ge (\log |\mathcal{H}| + \log(1/\delta))/\varepsilon$):
      `measureReal_expectedRisk_erm_gt_le_of_sample_complexity`,
      `measureReal_expectedRisk_erm_le_ge_of_sample_complexity`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14759

/-! ### 1. Zero-One Loss Events and I.I.D. Zero-Empirical-Risk Probability -/

section ZeroOneLossEvents

variable {X Y : Type*}

/-- The misclassification event $\{(x, y) \in X \times Y \mid y \ne h(x)\}$ of a hypothesis `h`. -/
def errorEvent (h : X → Y) : Set (X × Y) :=
  {z : X × Y | z.2 ≠ h z.1}

/-- The correct-classification event $\{(x, y) \in X \times Y \mid y = h(x)\}$ of a hypothesis
`h`. -/
def correctEvent (h : X → Y) : Set (X × Y) :=
  {z : X × Y | z.2 = h z.1}

/-- Membership in `errorEvent h`. -/
@[simp, grind =]
theorem mem_errorEvent_iff {h : X → Y} {z : X × Y} :
    z ∈ errorEvent h ↔ z.2 ≠ h z.1 :=
  Iff.rfl

/-- Membership in `correctEvent h`. -/
@[simp, grind =]
theorem mem_correctEvent_iff {h : X → Y} {z : X × Y} :
    z ∈ correctEvent h ↔ z.2 = h z.1 :=
  Iff.rfl

/-- `correctEvent h` is the complement of `errorEvent h`. -/
@[simp]
theorem compl_errorEvent (h : X → Y) : (errorEvent h)ᶜ = correctEvent h := by
  ext z; simp [errorEvent, correctEvent]

/-- `errorEvent h` is the complement of `correctEvent h`. -/
@[simp]
theorem compl_correctEvent (h : X → Y) : (correctEvent h)ᶜ = errorEvent h := by
  ext z; simp [errorEvent, correctEvent]

/-- `zeroOneLoss h` is the indicator function of `errorEvent h`. -/
theorem zeroOneLoss_eq_indicator (h : X → Y) :
    zeroOneLoss h = (errorEvent h).indicator 1 := by
  classical
  ext z; simp [zeroOneLoss_def, errorEvent, Set.indicator_apply]

/-- On a nonempty finite sample `T : κ → X × Y`, the zero-one empirical risk $\hat{L}_T(h)$
vanishes if and only if every training example $T_i$ lies in `correctEvent h`. -/
theorem empiricalRisk_zeroOneLoss_eq_zero_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {T : κ → X × Y} {h : X → Y} :
    empiricalRisk zeroOneLoss T h = 0 ↔ ∀ i : κ, T i ∈ correctEvent h := by
  rw [empiricalRisk_eq_sum]
  have hcard : ((Fintype.card κ : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ zeroOneLoss_nonneg h (T i))]
  simp [zeroOneLoss_eq_zero_iff, correctEvent]

/-- The zero-empirical-risk sample event $\{T \mid \hat{L}_T(h) = 0\}$ on a nonempty index type
$\kappa$ is the cylinder product `Set.pi Set.univ (fun _ : κ ↦ correctEvent h)`. -/
theorem setOf_empiricalRisk_zeroOneLoss_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    (h : X → Y) :
    {T : κ → X × Y | empiricalRisk zeroOneLoss T h = 0} =
      Set.pi Set.univ (fun _ : κ ↦ correctEvent h) := by
  ext T
  simp [empiricalRisk_zeroOneLoss_eq_zero_iff]

/-- Pointwise ERM zero-empirical-risk propagation (Section 4, line 283): if `hStar ∈ ℋ` has zero
empirical risk $\hat{L}_T(h^*) = 0$ on sample `T` and `hHat` is an ERM over `ℋ` for the zero-one
loss, then $\hat{L}_T(\hat{h}) = 0$. -/
theorem empiricalRisk_erm_eq_zero_of_empiricalRisk_eq_zero {κ : Type*} [Fintype κ]
    {ℋ : Set (X → Y)} {T : κ → X × Y} {hHat hStar : X → Y}
    (herm : IsEmpiricalRiskMinimizer zeroOneLoss ℋ T hHat) (hStar_mem : hStar ∈ ℋ)
    (hStar_zero : empiricalRisk zeroOneLoss T hStar = 0) :
    empiricalRisk zeroOneLoss T hHat = 0 := by
  have hle : empiricalRisk zeroOneLoss T hHat ≤ 0 :=
    hStar_zero ▸ herm.2 hStar hStar_mem
  have hnn : 0 ≤ empiricalRisk zeroOneLoss T hHat :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ zeroOneLoss_nonneg hHat (T i))
  exact le_antisymm hle hnn

variable [MeasurableSpace (X × Y)]

/-- If `errorEvent h` is measurable, then `zeroOneLoss h` is measurable. -/
theorem measurable_zeroOneLoss {h : X → Y} (hm : MeasurableSet (errorEvent h)) :
    Measurable (zeroOneLoss h) := by
  rw [zeroOneLoss_eq_indicator]
  exact measurable_const.indicator hm

/-- For any measure `P` and hypothesis `h` with measurable `errorEvent h`, the expected
zero-one risk $L_P(h)$ equals $P(\mathrm{errorEvent}\;h)$ in real-valued measure. -/
theorem expectedRisk_zeroOneLoss_eq_measureReal_errorEvent (P : Measure (X × Y))
    {h : X → Y} (hm : MeasurableSet (errorEvent h)) :
    expectedRisk P zeroOneLoss h = P.real (errorEvent h) := by
  rw [expectedRisk_def, zeroOneLoss_eq_indicator, integral_indicator_one hm]

/-- Under any finite measure `P`, the expected zero-one risk $L_P(h)$ is non-negative. -/
theorem expectedRisk_zeroOneLoss_nonneg (P : Measure (X × Y)) (h : X → Y) :
    0 ≤ expectedRisk P zeroOneLoss h :=
  integral_nonneg (zeroOneLoss_nonneg h)

/-- Under a probability measure `P`, the expected zero-one risk $L_P(h)$ is at most `1`. -/
theorem expectedRisk_zeroOneLoss_le_one (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (h : X → Y) :
    expectedRisk P zeroOneLoss h ≤ 1 := by
  have hle : ∫ z, zeroOneLoss h z ∂P ≤ ∫ _z, (1 : ℝ) ∂P := by
    by_cases hint : Integrable (zeroOneLoss h) P
    · exact integral_mono hint (integrable_const 1) (zeroOneLoss_le_one h)
    · rw [integral_undef hint, integral_const, probReal_univ, one_smul]
      exact zero_le_one
  simpa [expectedRisk_def, integral_const, probReal_univ] using hle

/-- Under a probability measure `P` and measurable `errorEvent h`, the probability of a single
training example being correctly classified by `h` is $1 - L_P(h)$. -/
theorem measureReal_correctEvent_eq_one_sub_expectedRisk (P : Measure (X × Y))
    [IsProbabilityMeasure P] {h : X → Y} (hm : MeasurableSet (errorEvent h)) :
    P.real (correctEvent h) = 1 - expectedRisk P zeroOneLoss h := by
  rw [← compl_errorEvent, probReal_compl_eq_one_sub hm,
    expectedRisk_zeroOneLoss_eq_measureReal_errorEvent P hm]

/-- **Exact i.i.d. probability of zero empirical risk** (Section 4, proof of Theorem 1, line 290):
for $n \ge 1$ i.i.d. training examples drawn from a probability measure `P` and a hypothesis `h`
with measurable `errorEvent h`,
$\mathbb{P}_{T \sim P^{\otimes n}}(\hat{L}_T(h) = 0) = (1 - L_P(h))^n$. -/
theorem measureReal_empiricalRisk_zeroOneLoss_eq_zero (P : Measure (X × Y))
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {h : X → Y}
    (hm : MeasurableSet (errorEvent h)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0} =
      (1 - expectedRisk P zeroOneLoss h) ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [setOf_empiricalRisk_zeroOneLoss_eq_zero, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, measureReal_correctEvent_eq_one_sub_expectedRisk P hm,
    Finset.prod_const, Finset.card_fin]

/-- If $L_P(h^*) = 0$ and `errorEvent hStar` is measurable, then $\hat{L}_T(h^*) = 0$ with
$P^{\otimes n}$-probability $1$ (and hence the complementary event $\hat{L}_T(h^*) \ne 0$ has
probability $0$). -/
theorem measureReal_empiricalRisk_zeroOneLoss_ne_zero_of_expectedRisk_eq_zero
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {hStar : X → Y}
    (hm : MeasurableSet (errorEvent hStar)) (hzero : expectedRisk P zeroOneLoss hStar = 0) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} = 0 := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm_zero : MeasurableSet {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar = 0} := by
    rw [setOf_empiricalRisk_zeroOneLoss_eq_zero]
    exact MeasurableSet.univ_pi fun _ ↦ compl_errorEvent hStar ▸ hm.compl
  have hcompl : {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} =
      {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar = 0}ᶜ := by
    ext T; simp
  rw [hcompl, probReal_compl_eq_one_sub hm_zero,
    measureReal_empiricalRisk_zeroOneLoss_eq_zero P hn hm, hzero, sub_zero, one_pow, sub_self]

end ZeroOneLossEvents

/-! ### 2. Bad Hypotheses $B(\varepsilon)$ and the Proof Steps of Theorem 1 -/

section RealisablePACProof

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- The finite set of `ε`-bad hypotheses
$B(\varepsilon) = \{h \in \mathcal{H} : L_P(h) > \varepsilon\}$ from the proof of Theorem 1
(Section 4, line 278). -/
def badHypotheses (P : Measure (X × Y)) (ℋ : Finset (X → Y)) (ε : ℝ) : Finset (X → Y) := by
  classical
  exact ℋ.filter (fun h ↦ ε < expectedRisk P zeroOneLoss h)

/-- Membership characterization for `badHypotheses`. -/
@[simp, grind =]
theorem mem_badHypotheses_iff {P : Measure (X × Y)} {ℋ : Finset (X → Y)} {ε : ℝ}
    {h : X → Y} :
    h ∈ badHypotheses P ℋ ε ↔ h ∈ ℋ ∧ ε < expectedRisk P zeroOneLoss h := by
  classical
  simp [badHypotheses]

/-- `badHypotheses P ℋ ε` is a subset of `ℋ`. -/
theorem badHypotheses_subset (P : Measure (X × Y)) (ℋ : Finset (X → Y)) (ε : ℝ) :
    badHypotheses P ℋ ε ⊆ ℋ := by
  intro h hh
  exact (mem_badHypotheses_iff.mp hh).1

/-- The cardinality of `badHypotheses P ℋ ε` is at most the cardinality of `ℋ`
(Section 4, line 314). -/
theorem card_badHypotheses_le (P : Measure (X × Y)) (ℋ : Finset (X → Y)) (ε : ℝ) :
    (badHypotheses P ℋ ε).card ≤ ℋ.card :=
  Finset.card_le_card (badHypotheses_subset P ℋ ε)

/-- **Bad-hypothesis event equivalence** (Section 4, Eq. (14), line 281):
for any hypothesis selector `hHat` taking values in `ℋ`,
$\mathbb{P}(L_P(\hat{h}(T)) > \varepsilon) = \mathbb{P}(\hat{h}(T) \in B(\varepsilon))$. -/
theorem measureReal_expectedRisk_gt_eq_mem_badHypotheses {κ : Type*} [Fintype κ]
    (P : Measure (X × Y)) (ℋ : Finset (X → Y)) {hHat : (κ → X × Y) → (X → Y)}
    (hmem : ∀ T, hHat T ∈ ℋ) (ε : ℝ) :
    (Measure.pi fun _ : κ ↦ P).real
        {T : κ → X × Y | ε < expectedRisk P zeroOneLoss (hHat T)} =
      (Measure.pi fun _ : κ ↦ P).real
        {T : κ → X × Y | hHat T ∈ badHypotheses P ℋ ε} := by
  congr 1; ext T
  simp [mem_badHypotheses_iff, hmem T]

/-- **Reduction of selecting a bad ERM to existence of a zero-empirical-risk bad hypothesis**
(Section 4, Eq. (15), line 286): under realisability,
$\mathbb{P}(\hat{h}(T) \in B(\varepsilon)) \le
  \mathbb{P}(\exists h \in B(\varepsilon), \hat{L}_T(h) = 0)$. -/
theorem measureReal_mem_badHypotheses_le_exists_empiricalRisk_eq_zero
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | hHat T ∈ badHypotheses P ℋ ε} ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | ∃ h ∈ badHypotheses P ℋ ε,
          empiricalRisk zeroOneLoss T h = 0} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  rcases hreal with ⟨hStar, hStar_mem, hStar_zero⟩
  have hStar_mem' : hStar ∈ ℋ := Finset.mem_coe.mp hStar_mem
  have hsub : {T : Fin n → X × Y | hHat T ∈ badHypotheses P ℋ ε} ⊆
      {T : Fin n → X × Y | ∃ h ∈ badHypotheses P ℋ ε, empiricalRisk zeroOneLoss T h = 0} ∪
      {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} := by
    intro T hT
    by_cases hzero : empiricalRisk zeroOneLoss T hStar = 0
    · exact Or.inl ⟨hHat T, hT,
        empiricalRisk_erm_eq_zero_of_empiricalRisk_eq_zero (herm T) hStar_mem hzero⟩
    · exact Or.inr hzero
  have hnull := measureReal_empiricalRisk_zeroOneLoss_ne_zero_of_expectedRisk_eq_zero
    P hn (hmeas hStar hStar_mem') hStar_zero
  calc Pn.real {T : Fin n → X × Y | hHat T ∈ badHypotheses P ℋ ε}
      ≤ Pn.real ({T : Fin n → X × Y |
          ∃ h ∈ badHypotheses P ℋ ε, empiricalRisk zeroOneLoss T h = 0} ∪
        {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0}) :=
        measureReal_mono hsub (measure_ne_top Pn _)
    _ ≤ Pn.real {T : Fin n → X × Y |
          ∃ h ∈ badHypotheses P ℋ ε, empiricalRisk zeroOneLoss T h = 0} +
        Pn.real {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} :=
        measureReal_union_le _ _
    _ = Pn.real {T : Fin n → X × Y |
          ∃ h ∈ badHypotheses P ℋ ε, empiricalRisk zeroOneLoss T h = 0} := by
        rw [hnull, add_zero]

/-- **Exponential upper bound on zero empirical risk for a bad hypothesis** (Section 4, line 290):
for every $h \in B(\varepsilon)$ and any $\varepsilon \in \mathbb{R}$,
$\mathbb{P}_{T \sim P^{\otimes n}}(\hat{L}_T(h) = 0) = (1 - L_P(h))^n \le e^{-\varepsilon n}$. -/
theorem measureReal_empiricalRisk_eq_zero_le_exp_of_mem_badHypotheses
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} {ε : ℝ} {h : X → Y}
    (hh : h ∈ badHypotheses P ℋ ε) (hm : MeasurableSet (errorEvent h)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0} ≤
      Real.exp (-ε * (n : ℝ)) := by
  have hbad := (mem_badHypotheses_iff.mp hh).2
  have hL_le_one : expectedRisk P zeroOneLoss h ≤ 1 := expectedRisk_zeroOneLoss_le_one P h
  have h1_nn : 0 ≤ 1 - expectedRisk P zeroOneLoss h := sub_nonneg.mpr hL_le_one
  have h1_le : 1 - expectedRisk P zeroOneLoss h ≤ 1 - ε := by linarith
  have hexp_step : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  rw [measureReal_empiricalRisk_zeroOneLoss_eq_zero P hn hm]
  calc (1 - expectedRisk P zeroOneLoss h) ^ n
      ≤ (Real.exp (-ε)) ^ n := pow_le_pow_left₀ h1_nn (h1_le.trans hexp_step) n
    _ = Real.exp (-ε * (n : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]

/-- **Union bound over $B(\varepsilon)$** (Section 4, lines 305–312):
$\mathbb{P}(\exists h \in B(\varepsilon), \hat{L}_T(h) = 0) \le
\sum_{h \in B(\varepsilon)} \mathbb{P}(\hat{L}_T(h) = 0) \le |B(\varepsilon)| e^{-\varepsilon n}
\le |\mathcal{H}| e^{-\varepsilon n}$. -/
theorem measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h)) (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | ∃ h ∈ badHypotheses P ℋ ε,
          empiricalRisk zeroOneLoss T h = 0} ≤
      (ℋ.card : ℝ) * Real.exp (-ε * (n : ℝ)) := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  let B := badHypotheses P ℋ ε
  have hset : {T : Fin n → X × Y | ∃ h ∈ B, empiricalRisk zeroOneLoss T h = 0} =
      ⋃ h ∈ B, {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0} := by
    ext T; simp
  rw [hset]
  calc Pn.real (⋃ h ∈ B, {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0})
      ≤ ∑ h ∈ B, Pn.real {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0} :=
        measureReal_biUnion_finset_le Pn B _
    _ ≤ ∑ _h ∈ B, Real.exp (-ε * (n : ℝ)) := Finset.sum_le_sum fun h hh ↦
        measureReal_empiricalRisk_eq_zero_le_exp_of_mem_badHypotheses
          P hn hh (hmeas h (badHypotheses_subset P ℋ ε hh))
    _ = (B.card : ℝ) * Real.exp (-ε * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℋ.card : ℝ) * Real.exp (-ε * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_badHypotheses_le P ℋ ε)) (Real.exp_nonneg _)

/-- **Distribution-free exponential tail bound for realisable finite hypothesis classes**
(Section 4, line 311): for any finite realisable hypothesis class `ℋ : Finset (X → Y)` and any
ERM selector `hHat`,
$\mathbb{P}_{T \sim P^{\otimes n}}(L_P(\hat{h}(T)) > \varepsilon) \le
  |\mathcal{H}| e^{-\varepsilon n}$. -/
theorem measureReal_expectedRisk_erm_gt_le_card_mul_exp
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | ε < expectedRisk P zeroOneLoss (hHat T)} ≤
      (ℋ.card : ℝ) * Real.exp (-ε * (n : ℝ)) := by
  rw [measureReal_expectedRisk_gt_eq_mem_badHypotheses P ℋ
    (fun T ↦ Finset.mem_coe.mp (herm T).1) ε]
  exact (measureReal_mem_badHypotheses_le_exists_empiricalRisk_eq_zero
    P hn hmeas hreal herm ε).trans
    (measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le P hn hmeas ε)

/-- The finite realisable PAC generalisation threshold
$\varepsilon = \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}$ from Section 4, Eq. (13)
(`\label{eq:th4-1}`, line 270). -/
def realisablePACEpsilon (cardH n : ℕ) (δ : ℝ) : ℝ :=
  (Real.log (cardH : ℝ) + Real.log (1 / δ)) / (n : ℝ)

/-- Definitional expansion of `realisablePACEpsilon`. -/
lemma realisablePACEpsilon_def (cardH n : ℕ) (δ : ℝ) :
    realisablePACEpsilon cardH n δ =
      (Real.log (cardH : ℝ) + Real.log (1 / δ)) / (n : ℝ) := rfl

private lemma card_mul_exp_neg_realisablePACEpsilon_eq {cardH n : ℕ} {δ : ℝ}
    (hcard : 0 < cardH) (hn : 0 < n) (hδ : 0 < δ) :
    (cardH : ℝ) * Real.exp (-realisablePACEpsilon cardH n δ * (n : ℝ)) = δ := by
  have hcard_pos : 0 < (cardH : ℝ) := Nat.cast_pos.mpr hcard
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1δ_pos : 0 < 1 / δ := one_div_pos.mpr hδ
  have harg : -realisablePACEpsilon cardH n δ * (n : ℝ) =
      -(Real.log (cardH : ℝ) + Real.log (1 / δ)) := by
    rw [realisablePACEpsilon_def]
    field_simp [hn_ne]
  rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log hcard_pos, Real.exp_log h1δ_pos]
  field_simp [hcard_pos.ne', hδ.ne']

/-- **Tail-probability form of Theorem 1** (Section 4, lines 265–275):
for any finite realisable hypothesis class `ℋ : Finset (X → Y)`, any ERM selector `hHat`, $n > 0$,
and $\delta > 0$,
$\mathbb{P}_{T \sim P^{\otimes n}}\left(L_P(\hat{h}(T)) >
  \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}\right) \le \delta$. -/
theorem measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y |
          realisablePACEpsilon ℋ.card n δ < expectedRisk P zeroOneLoss (hHat T)} ≤ δ := by
  rcases hreal with ⟨hStar, hStar_mem, hStar_zero⟩
  have hcard : 0 < ℋ.card := Finset.card_pos.mpr ⟨hStar, Finset.mem_coe.mp hStar_mem⟩
  exact (measureReal_expectedRisk_erm_gt_le_card_mul_exp
    P hn hmeas ⟨hStar, hStar_mem, hStar_zero⟩ herm
    (realisablePACEpsilon ℋ.card n δ)).trans_eq
    (card_mul_exp_neg_realisablePACEpsilon_eq hcard hn hδ)

/-- **Confidence form ($1 - \delta$) of Theorem 1** (Section 4, Eq. (13), lines 268–271): for
any finite realisable hypothesis class
`ℋ : Finset (X → Y)`, any ERM selector `hHat`, $n > 0$, and $\delta > 0$, with probability at
least $1 - \delta$,
$L_P(\hat{h}(T)) \le \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}$. -/
theorem measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {T : Fin n → X × Y |
        expectedRisk P zeroOneLoss (hHat T) ≤ realisablePACEpsilon ℋ.card n δ} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases hreal with ⟨hStar, hStar_mem, hStar_zero⟩
  have hStar_mem' : hStar ∈ ℋ := Finset.mem_coe.mp hStar_mem
  have hcard : 0 < ℋ.card := Finset.card_pos.mpr ⟨hStar, hStar_mem'⟩
  let ε := realisablePACEpsilon ℋ.card n δ
  let B := badHypotheses P ℋ ε
  let E_bad : Set (Fin n → X × Y) :=
    ⋃ h ∈ B, {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0}
  let E_star : Set (Fin n → X × Y) :=
    {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0}
  have hm_zero : ∀ h ∈ ℋ,
      MeasurableSet {T : Fin n → X × Y | empiricalRisk zeroOneLoss T h = 0} := fun h hh ↦ by
    rw [setOf_empiricalRisk_zeroOneLoss_eq_zero]
    exact MeasurableSet.univ_pi fun _ ↦ compl_errorEvent h ▸ (hmeas h hh).compl
  have hm_bad : MeasurableSet E_bad :=
    B.measurableSet_biUnion fun h hh ↦ hm_zero h (badHypotheses_subset P ℋ ε hh)
  have hm_star : MeasurableSet E_star := by
    have hcompl : E_star = {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar = 0}ᶜ := by
      ext T; simp [E_star]
    rw [hcompl]
    exact (hm_zero hStar hStar_mem').compl
  have hbad_le : Pn.real E_bad ≤ δ := by
    have hset : E_bad = {T : Fin n → X × Y | ∃ h ∈ B, empiricalRisk zeroOneLoss T h = 0} := by
      ext T; simp [E_bad]
    rw [hset]
    exact (measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le P hn hmeas ε).trans_eq
      (card_mul_exp_neg_realisablePACEpsilon_eq hcard hn hδ)
  have hstar_zero : Pn.real E_star = 0 :=
    measureReal_empiricalRisk_zeroOneLoss_ne_zero_of_expectedRisk_eq_zero
      P hn (hmeas hStar hStar_mem') hStar_zero
  have hunion_le : Pn.real (E_bad ∪ E_star) ≤ δ :=
    (measureReal_union_le E_bad E_star).trans (by rw [hstar_zero, add_zero]; exact hbad_le)
  have hcompl_sub : (E_bad ∪ E_star)ᶜ ⊆
      {T : Fin n → X × Y | expectedRisk P zeroOneLoss (hHat T) ≤ ε} := by
    intro T hT
    rw [mem_compl_iff, mem_union, not_or] at hT
    have hStar_emp : empiricalRisk zeroOneLoss T hStar = 0 := not_not.mp hT.2
    have hHat_emp : empiricalRisk zeroOneLoss T (hHat T) = 0 :=
      empiricalRisk_erm_eq_zero_of_empiricalRisk_eq_zero (herm T) hStar_mem hStar_emp
    have hnot_bad : hHat T ∉ B := fun hmem_B ↦
      hT.1 (mem_iUnion₂.mpr ⟨hHat T, hmem_B, hHat_emp⟩)
    have hHat_in : hHat T ∈ ℋ := Finset.mem_coe.mp (herm T).1
    rw [mem_badHypotheses_iff, not_and, not_lt] at hnot_bad
    exact hnot_bad hHat_in
  have hcompl_eq : Pn.real (E_bad ∪ E_star)ᶜ = 1 - Pn.real (E_bad ∪ E_star) :=
    probReal_compl_eq_one_sub (hm_bad.union hm_star)
  exact (sub_le_sub_left hunion_le 1).trans
    ((hcompl_eq.symm).trans_le (measureReal_mono hcompl_sub (measure_ne_top Pn _)))

/-- **PAC-bound form (Definition 1) of Theorem 1** (Section 4): for any
realising hypothesis $h^* \in \mathcal{H}$ with $L_P(h^*) = 0$, every ERM selector `hHat`
satisfies `IsPACBound` at $\varepsilon = (\log |\mathcal{H}| + \log(1/\delta))/n$. -/
theorem isPACBound_realisable
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) (hStar_zero : expectedRisk P zeroOneLoss hStar = 0)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    IsPACBound P zeroOneLoss hStar hHat (realisablePACEpsilon ℋ.card n δ) δ := by
  rw [isPACBound_iff]
  simpa only [excessRisk_eq_expectedRisk_of_eq_zero _ hStar_zero] using
    measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le
      P hn hmeas ⟨hStar, hStar_mem, hStar_zero⟩ herm hδ

/-- **Sample-complexity tail form of Theorem 1** (Section 4, lines 323–327): if $\varepsilon > 0$,
$\delta > 0$, and $n \ge (\log |\mathcal{H}| + \log(1/\delta)) / \varepsilon$, then
$\mathbb{P}_{T \sim P^{\otimes n}}(L_P(\hat{h}(T)) > \varepsilon) \le \delta$. -/
theorem measureReal_expectedRisk_erm_gt_le_of_sample_complexity
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : (Real.log (ℋ.card : ℝ) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y | ε < expectedRisk P zeroOneLoss (hHat T)} ≤ δ := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle_eps : realisablePACEpsilon ℋ.card n δ ≤ ε := by
    rw [realisablePACEpsilon_def, div_le_iff₀ hn_pos]
    exact (div_le_iff₀ hε).mp hsample |>.trans_eq (mul_comm _ _)
  have hsub : {T : Fin n → X × Y | ε < expectedRisk P zeroOneLoss (hHat T)} ⊆
      {T : Fin n → X × Y |
        realisablePACEpsilon ℋ.card n δ < expectedRisk P zeroOneLoss (hHat T)} :=
    fun _ hT ↦ hle_eps.trans_lt hT
  exact (measureReal_mono hsub (measure_ne_top Pn _)).trans
    (measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le P hn hmeas hreal herm hδ)

/-- **Sample-complexity confidence form ($1 - \delta$) of Theorem 1** (Section 4, lines 323–327):
if $\varepsilon > 0$, $\delta > 0$, and $n \ge (\log |\mathcal{H}| + \log(1/\delta)) / \varepsilon$,
then $\mathbb{P}_{T \sim P^{\otimes n}}(L_P(\hat{h}(T)) \le \varepsilon) \ge 1 - \delta$. -/
theorem measureReal_expectedRisk_erm_le_ge_of_sample_complexity
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable P zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : (Real.log (ℋ.card : ℝ) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {T : Fin n → X × Y | expectedRisk P zeroOneLoss (hHat T) ≤ ε} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle_eps : realisablePACEpsilon ℋ.card n δ ≤ ε := by
    rw [realisablePACEpsilon_def, div_le_iff₀ hn_pos]
    exact (div_le_iff₀ hε).mp hsample |>.trans_eq (mul_comm _ _)
  have hsub : {T : Fin n → X × Y |
      expectedRisk P zeroOneLoss (hHat T) ≤ realisablePACEpsilon ℋ.card n δ} ⊆
      {T : Fin n → X × Y | expectedRisk P zeroOneLoss (hHat T) ≤ ε} :=
    fun _ hT ↦ le_trans hT hle_eps
  exact (measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge
    P hn hmeas hreal herm hδ).trans (measureReal_mono hsub (measure_ne_top Pn _))

end RealisablePACProof

/-! ### 3. Concrete Intended-Domain Binary Classification Witness on `Bool × Bool` -/

section RealisableWitness

/-- Concrete binary classification distribution on `Bool × Bool` supported on the diagonal
$(x, x)$: $(1/2)\,\delta_{(\mathrm{false}, \mathrm{false})} +
(1/2)\,\delta_{(\mathrm{true}, \mathrm{true})}$. -/
def diagonalBoolMeasure : Measure (Bool × Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (false, false) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (true, true)

/-- `diagonalBoolMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureDiagonalBoolMeasure :
    IsProbabilityMeasure diagonalBoolMeasure := by
  constructor
  simp only [diagonalBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Under `diagonalBoolMeasure`, the identity classifier `id : Bool → Bool` achieves zero expected
risk, while the negation classifier `not : Bool → Bool` has expected risk `1`. -/
theorem expectedRisk_diagonalBoolMeasure_id_and_not :
    expectedRisk diagonalBoolMeasure zeroOneLoss (id : Bool → Bool) = 0 ∧
      expectedRisk diagonalBoolMeasure zeroOneLoss Bool.not = 1 := by
  have hm_id : MeasurableSet (errorEvent (id : Bool → Bool)) := MeasurableSet.of_discrete
  have hm_not : MeasurableSet (errorEvent Bool.not) := MeasurableSet.of_discrete
  rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent diagonalBoolMeasure hm_id,
    expectedRisk_zeroOneLoss_eq_measureReal_errorEvent diagonalBoolMeasure hm_not]
  have herr_id : (false, false) ∉ errorEvent (id : Bool → Bool) ∧
      (true, true) ∉ errorEvent (id : Bool → Bool) := by simp [errorEvent]
  have herr_not : (false, false) ∈ errorEvent Bool.not ∧
      (true, true) ∈ errorEvent Bool.not := by simp [errorEvent]
  constructor
  · simp [measureReal_def, diagonalBoolMeasure, Measure.dirac_apply' _ hm_id,
      herr_id.1, herr_id.2]
  · simp only [measureReal_def, diagonalBoolMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ hm_not, Set.indicator_of_mem herr_not.1,
      Set.indicator_of_mem herr_not.2, Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.add_halves, ENNReal.toReal_one]

/-- Intended-domain non-vacuity witness for Theorem 1: on `Bool × Bool` with the 2-element
hypothesis class `ℋ = {id, Bool.not}` and `diagonalBoolMeasure`, `ℋ` is realisable (`id` has risk
`0`), contains a genuinely bad hypothesis (`Bool.not` has risk `1 > 1/2`), and the canonical
finite-class ERM `finsetERM` satisfies the realisable PAC bound of Theorem 1. -/
theorem exists_realisable_finite_pac_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (ℋ : Finset (Bool → Bool)) (hℋ : ℋ.Nonempty),
      ℋ.card = 2 ∧
      IsRealisable P zeroOneLoss (ℋ : Set (Bool → Bool)) ∧
      (badHypotheses P ℋ (1 / 2)).Nonempty ∧
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
          {T : Fin n → Bool × Bool |
            expectedRisk P zeroOneLoss (finsetERM zeroOneLoss ℋ hℋ T) ≤
              realisablePACEpsilon ℋ.card n δ} := by
  classical
  let ℋ : Finset (Bool → Bool) := {id, Bool.not}
  have hne : (id : Bool → Bool) ≠ Bool.not := fun h ↦ by
    have := congrFun h true; revert this; decide
  have hℋ_ne : ℋ.Nonempty := ⟨id, by simp [ℋ]⟩
  have hcard : ℋ.card = 2 := Finset.card_pair hne
  have hrisk := expectedRisk_diagonalBoolMeasure_id_and_not
  have hreal : IsRealisable diagonalBoolMeasure zeroOneLoss (ℋ : Set (Bool → Bool)) :=
    ⟨id, by simp [ℋ], hrisk.1⟩
  have hbad : Bool.not ∈ badHypotheses diagonalBoolMeasure ℋ (1 / 2) := by
    rw [mem_badHypotheses_iff]
    refine ⟨by simp [ℋ], ?_⟩
    rw [hrisk.2]; norm_num
  refine ⟨diagonalBoolMeasure, inferInstance, ℋ, hℋ_ne, hcard, hreal, ⟨Bool.not, hbad⟩,
    fun n hn δ hδ ↦
      measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge diagonalBoolMeasure hn
        (fun _ _ ↦ MeasurableSet.of_discrete) hreal
        (isEmpiricalRiskMinimizer_finsetERM zeroOneLoss ℋ hℋ_ne) hδ⟩

end RealisableWitness

end Papers.arxiv_2402_14759

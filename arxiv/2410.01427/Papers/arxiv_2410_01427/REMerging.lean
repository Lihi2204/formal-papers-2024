module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v2),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01427.Regularizer

/-!
# Sequential Updating Coherence, RE-Merging Functions, and Attaining-Prior Dominance

Sequential multiplicative updating coherence (`regularizedEProcess_mul`), sovereign RE-merging
functions (`IsSovereignMerger`, `IsREMerging`, `WeaklyDominatesMerger`), vacuous impossibility of
universal all-e-variable strict dominance (`not_strictWeaklyDominatesAllEVar`), and attaining-prior
product-merger dominance theorems (`arXiv:2410.01427v2`).

## Main declarations

- `Papers.arxiv_2410_01427.regularizedEProcess_mul`,
  `Papers.arxiv_2410_01427.IsSovereignMerger`, `Papers.arxiv_2410_01427.IsREMerging`,
  `Papers.arxiv_2410_01427.WeaklyDominatesMerger`, `Papers.arxiv_2410_01427.isREMerging_mul`,
  `Papers.arxiv_2410_01427.StrictWeaklyDominatesAllEVar`,
  `Papers.arxiv_2410_01427.StrictWeaklyDominatesUnitEVar`,
  `Papers.arxiv_2410_01427.StrictWeaklyDominatesExistsEVar`,
  `Papers.arxiv_2410_01427.StrictWeaklyDominatesUnitEVarAt`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesAllEVar`.
- `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_measurable_one`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_measurable_uncurry`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_countable`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVar_singleton_of_measurable_uncurry`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVar_singleton_of_countable`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v2`):
- `\label{SS:product}`, `\eqref{eq:sovereign}`, `\eqref{eq:merging}`, `\eqref{eq:dominance}`,
  `\eqref{eq:uuprob.dominance}`, `\label{prop:dominates}`: `regularizedEProcess_mul`,
  `IsSovereignMerger`, `IsREMerging`, `WeaklyDominatesMerger`, `isREMerging_mul`,
  `not_strictWeaklyDominatesAllEVar`, `not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable`,
  `not_strictWeaklyDominatesUnitEVarAt_of_measurable_uncurry`,
  `not_strictWeaklyDominatesUnitEVarAt_of_countable`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`, Proposition 3 /
`\label{prop:dominates}`): vacuous impossibility at `E ≡ 0` (`not_strictWeaklyDominatesAllEVar`),
vacuous-prior product-merger dominance (`not_strictWeaklyDominatesUnitEVar_of_dirac_mem`), and
attaining-prior / precise-prior product-merger dominance repairs via `E ≡ 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 4. Sequential updating coherence, RE-merging functions, and dominance repairs -/

section REMergingDominance

section CoherenceAndPureMergers

/-- **Sequential Multiplicative Updating Coherence for Regularized E-Processes**. -/
theorem regularizedEProcess_mul {Θ S : Type*} (ρ : Θ → ℝ≥0∞) (E₁ E₂ : Θ → ℕ → S → ℝ)
    {n : ℕ} {z : S} {θ : Θ} (hE₂ : 0 ≤ E₂ θ n z) :
    regularizedEProcess ρ (fun θ' n' z' ↦ E₂ θ' n' z' * E₁ θ' n' z') n z θ =
      ENNReal.ofReal (E₂ θ n z) * regularizedEProcess ρ E₁ n z θ := by
  simp only [regularizedEProcess_apply, ENNReal.ofReal_mul hE₂]; ring
/-- **Stopped Sequential Multiplicative Updating Coherence**. -/
theorem stoppedRegEProcess_mul {Θ S : Type*} (ρ : Θ → ℝ≥0∞) (E₁ E₂ : Θ → ℕ → S → ℝ)
    {τ : S → WithTop ℕ} {z : S} {θ : Θ} (hτ : τ z ≠ ⊤) (hE₂ : 0 ≤ stoppedValue (E₂ θ) τ z) :
    stoppedRegEProcess ρ (fun θ' n' z' ↦ E₂ θ' n' z' * E₁ θ' n' z') τ z θ =
      ENNReal.ofReal (stoppedValue (E₂ θ) τ z) * stoppedRegEProcess ρ E₁ τ z θ := by
  simp only [stoppedRegEProcess_apply, Set.indicator_of_mem (show z ∈ {z' | τ z' ≠ ⊤} from hτ)]
  change ρ θ * ENNReal.ofReal (stoppedValue (E₂ θ) τ z * stoppedValue (E₁ θ) τ z) = _
  rw [ENNReal.ofReal_mul hE₂]; ring

/-- **Data-sovereignty condition**: whenever `0 < r < ⊤` and `1 ≤ e`, `r ≤ m r e`. -/
def IsSovereignMerger (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ r e, 0 < r → r < ⊤ → 1 ≤ e → r ≤ m r e
/-- Unfolded propositional definition of `IsSovereignMerger`. -/
theorem isSovereignMerger_def (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :
    IsSovereignMerger m = (∀ r e, 0 < r → r < ⊤ → 1 ≤ e → r ≤ m r e) := by rfl
/-- Equivalence characterization of `IsSovereignMerger`. -/
@[simp, grind =] theorem isSovereignMerger_iff {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    IsSovereignMerger m ↔ ∀ r e, 0 < r → r < ⊤ → 1 ≤ e → r ≤ m r e := by rfl
/-- **Weak dominance of RE-merging functions** on `[1, ∞] × [1, ∞]`. -/
def WeaklyDominatesMerger (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ r e, 1 ≤ r → 1 ≤ e → m' r e ≤ m r e
/-- Unfolded propositional definition of `WeaklyDominatesMerger`. -/
theorem weaklyDominatesMerger_def (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :
    WeaklyDominatesMerger m m' = (∀ r e, 1 ≤ r → 1 ≤ e → m' r e ≤ m r e) := by rfl
/-- Equivalence characterization of `WeaklyDominatesMerger`. -/
@[simp, grind =] theorem weaklyDominatesMerger_iff {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    WeaklyDominatesMerger m m' ↔ ∀ r e, 1 ≤ r → 1 ≤ e → m' r e ≤ m r e := by rfl

end CoherenceAndPureMergers

section MeasurableMergers
variable {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]

/-- **RE-merging function**: data-sovereign merger preserving upper joint expectation `≤ 1`. -/
def IsREMerging (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  IsSovereignMerger m ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
    ⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, m (ρ θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂Q ≤ 1
/-- Unfolded propositional definition of `IsREMerging`. -/
theorem isREMerging_def (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : IsREMerging P 𝒬 ρ m =
      (IsSovereignMerger m ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
        ⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, m (ρ θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂Q ≤ 1) := by rfl
/-- Equivalence characterization of `IsREMerging`. -/
@[simp, grind =] theorem isREMerging_iff {P : Θ → Measure S} {𝒬 : Set (Measure Θ)}
    {ρ : Θ → ℝ≥0∞} {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} : IsREMerging P 𝒬 ρ m ↔
      IsSovereignMerger m ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
        ⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, m (ρ θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂Q ≤ 1 := by rfl
/-- Every `IsREMerging` function satisfies `IsSovereignMerger`. -/
protected lemma IsREMerging.isSovereignMerger {P : Θ → Measure S} {𝒬 : Set (Measure Θ)}
    {ρ : Θ → ℝ≥0∞} {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (h : IsREMerging P 𝒬 ρ m) : IsSovereignMerger m := h.1
/-- Upper joint expectation bound of an `IsREMerging` function. -/
theorem IsREMerging.iSup_lintegral_le_one {P : Θ → Measure S} {𝒬 : Set (Measure Θ)}
    {ρ : Θ → ℝ≥0∞} {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (h : IsREMerging P 𝒬 ρ m)
    {E : Θ → S → ℝ} (hE : ∀ θ, IsEVariable (E θ) (P θ)) :
    ⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, m (ρ θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂Q ≤ 1 := h.2 E hE
/-- When `IsRegularizer 𝒬 ρ`, the product merger `(· * ·)` is an RE-merging function. -/
theorem isREMerging_mul (P : Θ → Measure S) {𝒬 : Set (Measure Θ)} {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) : IsREMerging P 𝒬 ρ (· * ·) := by
  refine ⟨fun r e _ _ he ↦ le_mul_of_one_le_right' he, fun E hE ↦ iSup₂_le fun Q hQ ↦ ?_⟩
  refine (lintegral_mono fun θ ↦ ?_).trans (hρ.lintegral_le_one hQ)
  rcases eq_or_ne (ρ θ) ⊤ with htop | hntop
  · rw [htop]; exact le_top
  · rw [lintegral_const_mul' (ρ θ) _ hntop,
      ← ofReal_integral_eq_lintegral_ofReal (hE θ).integrable (hE θ).ae_nonneg]
    exact (mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hE θ).integral_le_one) _).trans_eq
      (mul_one _)
/-- Along `f = id`, `upperJointLIntegral P id 𝒬 g` equals `⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, g z θ ∂(P θ)) ∂Q`
when every `Q ∈ 𝒬` is a probability measure. -/
theorem upperJointLIntegral_id_eq (P : Θ → Measure S) {𝒬 : Set (Measure Θ)}
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (g : S → Θ → ℝ≥0∞) :
    upperJointLIntegral P id 𝒬 g = ⨆ Q ∈ 𝒬, ∫⁻ θ, (∫⁻ z, g z θ ∂(P θ)) ∂Q := by
  rw [upperJointLIntegral_apply]
  refine iSup_congr fun Q ↦ iSup_congr fun hQ ↦ ?_
  rw [pullbackPriors_id (hQprob Q hQ), iSup_singleton]

/-- **Universal-e-variable strict weak dominance** across all model e-variables. -/
def StrictWeaklyDominatesAllEVar (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  WeaklyDominatesMerger m m' ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
    0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
      m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q
/-- Unfolded propositional definition of `StrictWeaklyDominatesAllEVar`. -/
theorem strictWeaklyDominatesAllEVar_def (P : Θ → Measure S) (𝒬 : Set (Measure Θ))
    (ρ : Θ → ℝ≥0∞) (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : StrictWeaklyDominatesAllEVar P 𝒬 ρ m m' =
      (WeaklyDominatesMerger m m' ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
        0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
          m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q) := by rfl
/-- Equivalence characterization of `StrictWeaklyDominatesAllEVar`. -/
@[simp, grind =] theorem strictWeaklyDominatesAllEVar_iff {P : Θ → Measure S}
    {𝒬 : Set (Measure Θ)} {ρ : Θ → ℝ≥0∞} {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    StrictWeaklyDominatesAllEVar P 𝒬 ρ m m' ↔
      WeaklyDominatesMerger m m' ∧ ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) →
        0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
          m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q := by rfl
/-- **Unit-expectation strict weak dominance** (guarding `∫ E θ ∂(P θ) = 1`). -/
def StrictWeaklyDominatesUnitEVar (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  WeaklyDominatesMerger m m' ∧
    ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
      0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
        m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q
/-- Unfolded propositional definition of `StrictWeaklyDominatesUnitEVar`. -/
theorem strictWeaklyDominatesUnitEVar_def (P : Θ → Measure S) (𝒬 : Set (Measure Θ))
    (ρ : Θ → ℝ≥0∞) (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : StrictWeaklyDominatesUnitEVar P 𝒬 ρ m m' =
      (WeaklyDominatesMerger m m' ∧
        ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
          0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
            m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q) := by rfl
/-- Equivalence characterization of `StrictWeaklyDominatesUnitEVar`. -/
@[simp, grind =] theorem strictWeaklyDominatesUnitEVar_iff {P : Θ → Measure S}
    {𝒬 : Set (Measure Θ)} {ρ : Θ → ℝ≥0∞} {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    StrictWeaklyDominatesUnitEVar P 𝒬 ρ m m' ↔
      WeaklyDominatesMerger m m' ∧
        ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
          0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
            m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q := by rfl
/-- **Existential Vovk–Wang strict weak dominance**. -/
def StrictWeaklyDominatesExistsEVar (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  WeaklyDominatesMerger m m' ∧ ∃ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) ∧
    0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
      m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q
/-- Unfolded propositional definition of `StrictWeaklyDominatesExistsEVar`. -/
theorem strictWeaklyDominatesExistsEVar_def (P : Θ → Measure S) (𝒬 : Set (Measure Θ))
    (ρ : Θ → ℝ≥0∞) (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : StrictWeaklyDominatesExistsEVar P 𝒬 ρ m m' =
      (WeaklyDominatesMerger m m' ∧ ∃ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) ∧
        0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
          m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q) := by rfl
/-- Equivalence characterization of `StrictWeaklyDominatesExistsEVar`. -/
@[simp, grind =] theorem strictWeaklyDominatesExistsEVar_iff {P : Θ → Measure S}
    {𝒬 : Set (Measure Θ)} {ρ : Θ → ℝ≥0∞} {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    StrictWeaklyDominatesExistsEVar P 𝒬 ρ m m' ↔
      WeaklyDominatesMerger m m' ∧ ∃ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ)) ∧
        0 < ⨆ Q ∈ 𝒬, ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
          m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q := by rfl
/-- **`Q_star`-strict weak dominance** (at a fixed attaining prior `Q_star`). -/
def StrictWeaklyDominatesUnitEVarAt (P : Θ → Measure S) (Q_star : Measure Θ) (ρ : Θ → ℝ≥0∞)
    (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  WeaklyDominatesMerger m m' ∧
    ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
      0 < ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
        m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q_star
/-- Unfolded propositional definition of `StrictWeaklyDominatesUnitEVarAt`. -/
theorem strictWeaklyDominatesUnitEVarAt_def (P : Θ → Measure S) (Q_star : Measure Θ)
    (ρ : Θ → ℝ≥0∞) (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : StrictWeaklyDominatesUnitEVarAt P Q_star ρ m m' =
      (WeaklyDominatesMerger m m' ∧
        ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
          0 < ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
            m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q_star) := by rfl
/-- Equivalence characterization of `StrictWeaklyDominatesUnitEVarAt`. -/
@[simp, grind =] theorem strictWeaklyDominatesUnitEVarAt_iff {P : Θ → Measure S}
    {Q_star : Measure Θ} {ρ : Θ → ℝ≥0∞} {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    StrictWeaklyDominatesUnitEVarAt P Q_star ρ m m' ↔
      WeaklyDominatesMerger m m' ∧
        ∀ E : Θ → S → ℝ, (∀ θ, IsEVariable (E θ) (P θ) ∧ ∫ z, E θ z ∂(P θ) = 1) →
          0 < ∫⁻ θ, (P θ) {z | m' (ρ θ) (ENNReal.ofReal (E θ z)) <
            m (ρ θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E θ z} ∂Q_star := by rfl
/-- Over `{Q_star}`, `StrictWeaklyDominatesUnitEVar` coincides with
`StrictWeaklyDominatesUnitEVarAt`. -/
theorem strictWeaklyDominatesUnitEVar_singleton_iff {P : Θ → Measure S} {Q_star : Measure Θ}
    {ρ : Θ → ℝ≥0∞} {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    StrictWeaklyDominatesUnitEVar P {Q_star} ρ m m' ↔
      StrictWeaklyDominatesUnitEVarAt P Q_star ρ m m' := by
  simp [strictWeaklyDominatesUnitEVar_iff, strictWeaklyDominatesUnitEVarAt_iff]
/-- **Vacuous Refutation of Universal-E-Variable Strict Weak Dominance**, witnessed by `E ≡ 0`. -/
theorem not_strictWeaklyDominatesAllEVar (P : Θ → Measure S) (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞)
    (m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : ¬ StrictWeaklyDominatesAllEVar P 𝒬 ρ m m' := by
  rintro ⟨_, hall⟩
  have hpos := hall 0 (fun θ ↦ isEVariable_zero (P θ))
  have hemp : ∀ θ : Θ, {z : S | m' (ρ θ) (ENNReal.ofReal ((0 : Θ → S → ℝ) θ z)) <
      m (ρ θ) (ENNReal.ofReal ((0 : Θ → S → ℝ) θ z)) ∧ 1 ≤ ρ θ ∧
      1 ≤ (0 : Θ → S → ℝ) θ z} = ∅ := fun θ ↦ by ext z; simp
  simp_rw [hemp] at hpos; simp at hpos
/-- When every `P θ` is a probability measure, `StrictWeaklyDominatesUnitEVar` implies
`StrictWeaklyDominatesExistsEVar` via `E ≡ 1`. -/
theorem StrictWeaklyDominatesUnitEVar.strictWeaklyDominatesExistsEVar {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)} {ρ : Θ → ℝ≥0∞}
    {m m' : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (h : StrictWeaklyDominatesUnitEVar P 𝒬 ρ m m') :
    StrictWeaklyDominatesExistsEVar P 𝒬 ρ m m' :=
  ⟨h.1, fun _ _ ↦ 1, fun θ ↦ (hP θ) |> fun _ ↦ isEVariable_one (P θ),
    h.2 (fun _ _ ↦ 1) fun θ ↦ by have := hP θ; exact ⟨isEVariable_one (P θ), by simp⟩⟩

end MeasurableMergers


section AttainingPriorDominance
variable {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]

/-- **Attaining-Prior Product-Merger Dominance (`AEMeasurable` Form)**: if `Q_star ∈ 𝒬` attains
`∫⁻ θ, ρ θ ∂Q_star = 1`, every `P θ` is a probability measure, and `fun θ ↦ m (ρ θ) 1` is
`Q_star`-a.e. measurable, then no RE-merging function `m` can `Q_star`-strictly weakly dominate
`(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)} {Q_star : Measure Θ}
    (hQ : Q_star ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hρ_meas : Measurable ρ) (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1)
    {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hm_re : IsREMerging P 𝒬 ρ m)
    (hm1 : AEMeasurable (fun θ ↦ m (ρ θ) 1) Q_star) :
    ¬ StrictWeaklyDominatesUnitEVarAt P Q_star ρ m (· * ·) := by
  classical
  rintro ⟨hweak, hstrict⟩
  let E_one : Θ → S → ℝ := fun _ _ ↦ 1
  have hE_one : ∀ θ, IsEVariable (E_one θ) (P θ) ∧ ∫ z, E_one θ z ∂(P θ) = 1 := fun θ ↦ by
    have := hP θ; exact ⟨isEVariable_one (P θ), by simp [E_one]⟩
  have hpos_int : 0 < ∫⁻ θ, (P θ) {z | ρ θ * ENNReal.ofReal (E_one θ z) <
      m (ρ θ) (ENNReal.ofReal (E_one θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E_one θ z} ∂Q_star :=
    hstrict E_one hE_one
  let s : Set Θ := {θ | ρ θ < m (ρ θ) 1 ∧ 1 ≤ ρ θ}
  have hevent : ∀ θ : Θ, (P θ) {z | ρ θ * ENNReal.ofReal (E_one θ z) <
      m (ρ θ) (ENNReal.ofReal (E_one θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E_one θ z} =
      s.indicator (1 : Θ → ℝ≥0∞) θ := fun θ ↦ by
    have := hP θ
    by_cases h : θ ∈ s
    · have huniv : {z : S | ρ θ * ENNReal.ofReal (E_one θ z) <
          m (ρ θ) (ENNReal.ofReal (E_one θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E_one θ z} = Set.univ :=
        eq_univ_of_forall fun _ ↦ ⟨by simpa only [E_one, ENNReal.ofReal_one, mul_one] using h.1,
          h.2, le_rfl⟩
      rw [huniv, measure_univ, indicator_of_mem h, Pi.one_apply]
    · have hemp : {z : S | ρ θ * ENNReal.ofReal (E_one θ z) <
          m (ρ θ) (ENNReal.ofReal (E_one θ z)) ∧ 1 ≤ ρ θ ∧ 1 ≤ E_one θ z} = ∅ :=
        eq_empty_of_forall_notMem fun _ hz ↦
          h ⟨by simpa only [E_one, ENNReal.ofReal_one, mul_one] using hz.1, hz.2.1⟩
      rw [hemp, measure_empty, indicator_of_notMem h]
  simp_rw [hevent] at hpos_int
  have hs_ne : Q_star s ≠ 0 := fun hs0 ↦ hpos_int.ne' <| by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ θ, s.indicator (1 : Θ → ℝ≥0∞) θ ∂Q_star
        ≤ ∫⁻ θ, (toMeasurable Q_star s).indicator (1 : Θ → ℝ≥0∞) θ ∂Q_star :=
          lintegral_mono (indicator_le_indicator_of_subset (subset_toMeasurable Q_star s)
            (fun _ ↦ zero_le))
      _ = Q_star (toMeasurable Q_star s) := lintegral_indicator_one (measurableSet_toMeasurable _ _)
      _ = 0 := by rw [measure_toMeasurable, hs0]
  have hQ_top : Q_star {θ | ρ θ = ⊤} = 0 :=
    measure_eq_top_of_lintegral_ne_top hρ_meas.aemeasurable (hQ_int ▸ ENNReal.one_ne_top)
  have hpt_le : ∀ θ : Θ, ρ θ < ⊤ → ρ θ ≤ m (ρ θ) 1 := fun θ htop ↦ by
    by_cases h1 : 1 ≤ ρ θ
    · simpa only [mul_one] using hweak (ρ θ) 1 h1 le_rfl
    · rcases eq_or_ne (ρ θ) 0 with h0 | hpos
      · rw [h0]; exact zero_le
      · exact hm_re.isSovereignMerger (ρ θ) 1 (pos_iff_ne_zero.mpr hpos) htop le_rfl
  have hae_top : ∀ᵐ θ ∂Q_star, ρ θ < ⊤ := by
    rw [ae_iff]; convert hQ_top using 2; ext θ; simp [not_lt]
  have hae_le : ρ ≤ᵐ[Q_star] fun θ ↦ m (ρ θ) 1 := by
    filter_upwards [hae_top] with θ hθ using hpt_le θ hθ
  have hs_lt : ∀ θ ∈ s, ρ θ < m (ρ θ) 1 := fun _ hθ ↦ hθ.1
  have hstrict_int : 1 < ∫⁻ θ, m (ρ θ) 1 ∂Q_star := by
    have hlt := lintegral_strict_mono_of_ae_le_of_ae_lt_on hm1 (hQ_int ▸ ENNReal.one_ne_top)
      hae_le hs_ne (Eventually.of_forall hs_lt)
    rwa [hQ_int] at hlt
  have hinner_eq : ∀ θ : Θ,
      (∫⁻ z, m (ρ θ) (ENNReal.ofReal (E_one θ z)) ∂(P θ)) = m (ρ θ) 1 := fun θ ↦ by
    have := hP θ
    simp [E_one]
  have hle_one : ∫⁻ θ, m (ρ θ) 1 ∂Q_star ≤ 1 := by
    have hsup := hm_re.iSup_lintegral_le_one (fun θ ↦ (hE_one θ).1)
    simp_rw [hinner_eq] at hsup
    exact (le_biSup (fun Q ↦ ∫⁻ θ, m (ρ θ) 1 ∂Q) hQ).trans hsup
  exact not_lt_of_ge hle_one hstrict_int

/-- **Attaining-Prior Product-Merger Dominance (`Measurable (m · 1)` Form)**: if `m · 1` is
measurable and `Q_star ∈ 𝒬` attains `∫⁻ θ, ρ θ ∂Q_star = 1`, then no RE-merging function `m` can
`Q_star`-strictly weakly dominate `(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVarAt_of_measurable_one {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)} {Q_star : Measure Θ}
    (hQ : Q_star ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hρ_meas : Measurable ρ) (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1)
    {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hm1 : Measurable (fun r ↦ m r 1)) (hm_re : IsREMerging P 𝒬 ρ m) :
    ¬ StrictWeaklyDominatesUnitEVarAt P Q_star ρ m (· * ·) :=
  not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable hP hQ hρ_meas hQ_int hm_re
    (hm1.comp hρ_meas).aemeasurable

/-- **Attaining-Prior Product-Merger Dominance (Measurable Merger)**: if `m` is jointly measurable
and `Q_star ∈ 𝒬` attains `∫⁻ θ, ρ θ ∂Q_star = 1`, then `m` cannot `Q_star`-strictly weakly dominate
`(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVarAt_of_measurable_uncurry {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)} {Q_star : Measure Θ}
    (hQ : Q_star ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hρ_meas : Measurable ρ) (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1)
    {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hm_meas : Measurable (Function.uncurry m))
    (hm_re : IsREMerging P 𝒬 ρ m) :
    ¬ StrictWeaklyDominatesUnitEVarAt P Q_star ρ m (· * ·) :=
  not_strictWeaklyDominatesUnitEVarAt_of_measurable_one hP hQ hρ_meas hQ_int
    (hm_meas.comp (measurable_id.prodMk measurable_const)) hm_re

/-- **Attaining-Prior Product-Merger Dominance (Countable Space)**: on any countable
measurable-singleton parameter space `Θ`, no measurability assumptions on `m` or `ρ` are needed. -/
theorem not_strictWeaklyDominatesUnitEVarAt_of_countable [Countable Θ] [MeasurableSingletonClass Θ]
    {P : Θ → Measure S} (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)}
    {Q_star : Measure Θ} (hQ : Q_star ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1)
    {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hm_re : IsREMerging P 𝒬 ρ m) :
    ¬ StrictWeaklyDominatesUnitEVarAt P Q_star ρ m (· * ·) :=
  not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable hP hQ (measurable_of_countable _) hQ_int
    hm_re (measurable_of_countable _).aemeasurable

/-- **Singleton-Credal Product-Merger Dominance (Measurable Merger)**: over `{Q_star}` with
`∫⁻ θ, ρ θ ∂Q_star = 1`, no jointly measurable RE-merging function `m` can strictly weakly
dominate `(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVar_singleton_of_measurable_uncurry {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {Q_star : Measure Θ} {ρ : Θ → ℝ≥0∞}
    (hρ_meas : Measurable ρ) (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1) {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hm_meas : Measurable (Function.uncurry m)) (hm_re : IsREMerging P {Q_star} ρ m) :
    ¬ StrictWeaklyDominatesUnitEVar P {Q_star} ρ m (· * ·) := by
  rw [strictWeaklyDominatesUnitEVar_singleton_iff]
  exact not_strictWeaklyDominatesUnitEVarAt_of_measurable_uncurry hP (mem_singleton Q_star)
    hρ_meas hQ_int hm_meas hm_re

/-- **Singleton-Credal Product-Merger Dominance (Countable Space)**: on countable
measurable-singleton `Θ` over `{Q_star}` with `∫⁻ θ, ρ θ ∂Q_star = 1`, no RE-merging function `m`
can strictly weakly dominate `(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVar_singleton_of_countable [Countable Θ]
    [MeasurableSingletonClass Θ] {P : Θ → Measure S} (hP : ∀ θ, IsProbabilityMeasure (P θ))
    {Q_star : Measure Θ} {ρ : Θ → ℝ≥0∞} (hQ_int : ∫⁻ θ, ρ θ ∂Q_star = 1)
    {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hm_re : IsREMerging P {Q_star} ρ m) :
    ¬ StrictWeaklyDominatesUnitEVar P {Q_star} ρ m (· * ·) := by
  rw [strictWeaklyDominatesUnitEVar_singleton_iff]
  exact not_strictWeaklyDominatesUnitEVarAt_of_countable hP (mem_singleton Q_star) hQ_int hm_re

/-- **Vacuous-Prior Product-Merger Dominance (`imeval.tex` App. D.2)**: when `Θ` is nonempty, every
`P θ` is a probability measure, and `𝒬` contains every point mass `Measure.dirac θ` (`ρ = 1`), no
RE-merging function `m` can `StrictWeaklyDominatesUnitEVar`-dominate `(· * ·)`. -/
theorem not_strictWeaklyDominatesUnitEVar_of_dirac_mem [Nonempty Θ] {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {𝒬 : Set (Measure Θ)}
    (hdirac : ∀ θ : Θ, Measure.dirac θ ∈ 𝒬) {m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hm_re : IsREMerging P 𝒬 1 m) :
    ¬ StrictWeaklyDominatesUnitEVar P 𝒬 1 m (· * ·) := by
  rintro ⟨_, hstrict⟩
  let E_one : Θ → S → ℝ := fun _ _ ↦ 1
  have hE_one : ∀ θ, IsEVariable (E_one θ) (P θ) ∧ ∫ z, E_one θ z ∂(P θ) = 1 := fun θ ↦ by
    have := hP θ; exact ⟨isEVariable_one (P θ), by simp [E_one]⟩
  have hpos := hstrict E_one hE_one
  have hgt1 : 1 < m 1 1 := by
    by_contra hle; push Not at hle
    have hemp : ∀ θ : Θ, {z : S | (1 : Θ → ℝ≥0∞) θ * ENNReal.ofReal (E_one θ z) <
        m ((1 : Θ → ℝ≥0∞) θ) (ENNReal.ofReal (E_one θ z)) ∧ 1 ≤ (1 : Θ → ℝ≥0∞) θ ∧
        1 ≤ E_one θ z} = ∅ := fun θ ↦ by
      ext z; simp [E_one, not_lt_of_ge hle]
    simp_rw [hemp] at hpos; simp at hpos
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hinner : ∀ θ : Θ,
      (∫⁻ z, m ((1 : Θ → ℝ≥0∞) θ) (ENNReal.ofReal (E_one θ z)) ∂(P θ)) = m 1 1 := fun θ ↦ by
    have := hP θ; simp [E_one]
  have hsup := hm_re.iSup_lintegral_le_one (fun θ ↦ (hE_one θ).1)
  simp_rw [hinner] at hsup
  have hm_le : m 1 1 ≤ 1 := by
    have hdir := (le_biSup (fun Q ↦ ∫⁻ _, m 1 1 ∂Q) (hdirac θ₀)).trans hsup
    simpa using hdir
  exact not_lt_of_ge hm_le hgt1

end AttainingPriorDominance

end REMergingDominance

end Papers.arxiv_2410_01427

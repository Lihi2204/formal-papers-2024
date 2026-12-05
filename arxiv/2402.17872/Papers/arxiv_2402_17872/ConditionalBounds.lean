module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Darian Colgrove,
   "Conditional Park--Pham Bounds under Positive Correlation", arXiv:2402.17872v3,
   https://arxiv.org/abs/2402.17872v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17872.Background
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Conditional Park–Pham Bounds under Positive Correlation

Sections 2–4 of Christopherson & Colgrove, *Conditional Park--Pham Bounds under Positive
Correlation*
(`arXiv:2402.17872v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
conditional transfer, Harris's inequality, independent coordinates, and finite-poset Boolean lifts.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_17872

open BooleanFunction MeasureTheory ProbabilityTheory

/-! ### Conditional Transfer under Positive Correlation -/

section PositiveCorrelation

variable {X : Type*} [Fintype X]

/-- Positive correlation of $\mathcal{A}, \mathcal{B} \subseteq 2^X$ at $p$:
$\mu_p(\mathcal{A})\,\mu_p(\mathcal{B}) \le \mu_p(\mathcal{A} \cap \mathcal{B})$. -/
@[expose] def PositivelyCorrelated (p : ℝ) (𝒜 ℬ : Set (Finset X)) : Prop :=
  pBiasedMeasure p 𝒜 * pBiasedMeasure p ℬ ≤ pBiasedMeasure p (𝒜 ∩ ℬ)

/-- Characterization of `PositivelyCorrelated`. -/
@[simp] lemma positivelyCorrelated_def (p : ℝ) (𝒜 ℬ : Set (Finset X)) :
    PositivelyCorrelated p 𝒜 ℬ ↔
      pBiasedMeasure p 𝒜 * pBiasedMeasure p ℬ ≤ pBiasedMeasure p (𝒜 ∩ ℬ) :=
  Iff.rfl

/-- Symmetry of `PositivelyCorrelated`. -/
lemma PositivelyCorrelated.symm {p : ℝ} {𝒜 ℬ : Set (Finset X)}
    (h : PositivelyCorrelated p 𝒜 ℬ) : PositivelyCorrelated p ℬ 𝒜 := by
  simpa only [positivelyCorrelated_def, mul_comm, Set.inter_comm] using h

/-- Equivalence between `PositivelyCorrelated` and the inequality on `pBiasedProbMeasure`. -/
theorem positivelyCorrelated_iff_probMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (𝒜 ℬ : Set (Finset X)) :
    PositivelyCorrelated p 𝒜 ℬ ↔
      (pBiasedProbMeasure p hp 𝒜).toReal * (pBiasedProbMeasure p hp ℬ).toReal ≤
        (pBiasedProbMeasure p hp (𝒜 ∩ ℬ)).toReal := by
  simp only [positivelyCorrelated_def, pBiasedProbMeasure_apply_toReal]

/-- Lower bound $\mu_p(\mathcal{F}) \le \mathbb{P}(X_p \in \mathcal{F} \mid X_p \in B)$. -/
theorem condProb_ge_pBiasedMeasure_of_positivelyCorrelated {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ℱ B : Set (Finset X)} (hBPos : 0 < pBiasedMeasure p B)
    (hCorr : PositivelyCorrelated p ℱ B) :
    pBiasedMeasure p ℱ ≤
      (@ProbabilityTheory.cond (Finset X) ⊤ (pBiasedProbMeasure p hp) B ℱ).toReal := by
  rw [pBiasedProbMeasure_cond_apply_toReal, le_div_iff₀ hBPos]; exact hCorr

/-- Conditional Park–Pham transfer under positive correlation. -/
theorem conditional_park_pham_transfer {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ℱ B : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hBPos : 0 < pBiasedMeasure p B)
    (hCorr : PositivelyCorrelated p ℱ B) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (@ProbabilityTheory.cond (Finset X) ⊤ (pBiasedProbMeasure p hp) B ℱ).toReal :=
  (bell_optimal_eps_bound_measure ℱ hℱ hε hp hpGt).trans_le
    (condProb_ge_pBiasedMeasure_of_positivelyCorrelated hp hBPos hCorr)

/-- Nonempty-event specialization of `conditional_park_pham_transfer` for $p \in (0, 1)$. -/
theorem conditional_park_pham_transfer_nonempty {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ℱ B : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hB : B.Nonempty)
    (hCorr : PositivelyCorrelated p ℱ B) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (@ProbabilityTheory.cond (Finset X) ⊤
      (pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp)) B ℱ).toReal :=
  conditional_park_pham_transfer (Set.Ioo_subset_Icc_self hp) hℱ
    (pBiasedMeasure_pos_of_nonempty hp hB) hCorr hε hpGt

end PositiveCorrelation

/-! ### Sources of Positive Correlation -/

section HarrisInequality

/-- Log-supermodularity identity $w_p(A)\,w_p(B) = w_p(A \cap B)\,w_p(A \cup B)$ for all $p$. -/
lemma pBiasedWeight_mul_eq_inter_mul_union {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (A B : Finset X) :
    pBiasedWeight p A * pBiasedWeight p B =
      pBiasedWeight p (A ∩ B) * pBiasedWeight p (A ∪ B) := by
  have hCard := Finset.card_union_add_card_inter A B
  have hLe : A.card ≤ Fintype.card X ∧ B.card ≤ Fintype.card X ∧
      (A ∩ B).card ≤ Fintype.card X ∧ (A ∪ B).card ≤ Fintype.card X :=
    ⟨Finset.card_le_univ _, Finset.card_le_univ _, Finset.card_le_univ _, Finset.card_le_univ _⟩
  have hSum : A.card + B.card = (A ∩ B).card + (A ∪ B).card := by omega
  have hExp : (Fintype.card X - A.card) + (Fintype.card X - B.card) =
      (Fintype.card X - (A ∩ B).card) + (Fintype.card X - (A ∪ B).card) := by omega
  simp only [pBiasedWeight_def]
  rw [show p ^ A.card * (1 - p) ^ (Fintype.card X - A.card) *
        (p ^ B.card * (1 - p) ^ (Fintype.card X - B.card)) =
      p ^ (A.card + B.card) *
        (1 - p) ^ ((Fintype.card X - A.card) + (Fintype.card X - B.card)) by
      rw [pow_add, pow_add]; ring, hSum, hExp, pow_add, pow_add]
  ring

/-- Harris's inequality: any two upper sets are positively correlated under $\mu_p$. -/
theorem harris_inequality {X : Type*} [Fintype X] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {𝒜 ℬ : Set (Finset X)} (h𝒜 : IsUpperSet 𝒜) (hℬ : IsUpperSet ℬ) :
    PositivelyCorrelated p 𝒜 ℬ := by
  classical
  let f₁ : Finset X → ℝ := fun A ↦ if A ∈ 𝒜 then pBiasedWeight p A else 0
  let f₂ : Finset X → ℝ := fun A ↦ if A ∈ ℬ then pBiasedWeight p A else 0
  let f₃ : Finset X → ℝ := fun A ↦ pBiasedWeight p A
  let f₄ : Finset X → ℝ := fun A ↦ if A ∈ 𝒜 ∩ ℬ then pBiasedWeight p A else 0
  have hf₁ : 0 ≤ f₁ := fun _ ↦ by dsimp [f₁]; split_ifs; exacts [pBiasedWeight_nonneg hp _, le_rfl]
  have hf₂ : 0 ≤ f₂ := fun _ ↦ by dsimp [f₂]; split_ifs; exacts [pBiasedWeight_nonneg hp _, le_rfl]
  have hf₃ : 0 ≤ f₃ := fun A ↦ pBiasedWeight_nonneg hp A
  have hf₄ : 0 ≤ f₄ := fun _ ↦ by dsimp [f₄]; split_ifs; exacts [pBiasedWeight_nonneg hp _, le_rfl]
  have hFour := four_functions_theorem_univ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ fun A B ↦ by
    dsimp only [f₁, f₂, f₃, f₄]
    by_cases hA : A ∈ 𝒜 <;> by_cases hB : B ∈ ℬ
    · have hAB : A ∪ B ∈ 𝒜 ∩ ℬ :=
        ⟨h𝒜 Finset.subset_union_left hA, hℬ Finset.subset_union_right hB⟩
      simp only [hA, hB, hAB, ↓reduceIte]
      exact (pBiasedWeight_mul_eq_inter_mul_union p A B).le
    all_goals
      simp only [hA, hB, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg (pBiasedWeight_nonneg hp _) (hf₄ (A ⊔ B))
  simpa only [positivelyCorrelated_def, pBiasedMeasure_def, f₁, f₂, f₃, f₄,
    sum_pBiasedWeight_eq_one, one_mul] using hFour

/-- Conditioning on an upper set $B$ with $\mu_p(B) > 0$ preserves $\mu_p(\mathcal{F})$. -/
theorem condProb_ge_pBiasedMeasure_of_upper {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℱ B : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) (hB : IsUpperSet B) (hBPos : 0 < pBiasedMeasure p B) :
    pBiasedMeasure p ℱ ≤
      (@ProbabilityTheory.cond (Finset X) ⊤ (pBiasedProbMeasure p hp) B ℱ).toReal :=
  condProb_ge_pBiasedMeasure_of_positivelyCorrelated hp hBPos (harris_inequality hp hℱ hB)

/-- Upper-set conditional Park–Pham bound via Harris's inequality. -/
theorem upper_set_conditional_park_pham {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℱ B : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) (hB : IsUpperSet B) (hBPos : 0 < pBiasedMeasure p B)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (@ProbabilityTheory.cond (Finset X) ⊤ (pBiasedProbMeasure p hp) B ℱ).toReal :=
  conditional_park_pham_transfer hp hℱ hBPos (harris_inequality hp hℱ.isUpperSet hB) hε hpGt

end HarrisInequality

section IndependentCoordinates

/-- Lift a family $\mathcal{G} \subseteq 2^Y$ to $2^{Y \sqcup Z}$ depending only on $Y$. -/
@[expose] def liftLeft {Y Z : Type*} (𝒢 : Set (Finset Y)) : Set (Finset (Y ⊕ Z)) :=
  {S | S.preimage Sum.inl Sum.inl_injective.injOn ∈ 𝒢}

/-- Lift a family $\mathcal{H} \subseteq 2^Z$ to $2^{Y \sqcup Z}$ depending only on $Z$. -/
@[expose] def liftRight {Y Z : Type*} (ℋ : Set (Finset Z)) : Set (Finset (Y ⊕ Z)) :=
  {S | S.preimage Sum.inr Sum.inr_injective.injOn ∈ ℋ}

/-- Membership characterization for `liftLeft`. -/
@[simp] lemma mem_liftLeft_iff {Y Z : Type*} {𝒢 : Set (Finset Y)} {S : Finset (Y ⊕ Z)} :
    S ∈ liftLeft 𝒢 ↔ S.preimage Sum.inl Sum.inl_injective.injOn ∈ 𝒢 := Iff.rfl

/-- Membership characterization for `liftRight`. -/
@[simp] lemma mem_liftRight_iff {Y Z : Type*} {ℋ : Set (Finset Z)} {S : Finset (Y ⊕ Z)} :
    S ∈ liftRight ℋ ↔ S.preimage Sum.inr Sum.inr_injective.injOn ∈ ℋ := Iff.rfl

private lemma preimage_inl_eq_toLeft {Y Z : Type*} (S : Finset (Y ⊕ Z)) :
    S.preimage Sum.inl Sum.inl_injective.injOn = S.toLeft := by ext y; simp

private lemma preimage_inr_eq_toRight {Y Z : Type*} (S : Finset (Y ⊕ Z)) :
    S.preimage Sum.inr Sum.inr_injective.injOn = S.toRight := by ext z; simp

private lemma pBiasedWeight_disjSum {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (A : Finset Y) (B : Finset Z) :
    pBiasedWeight p (A.disjSum B) = pBiasedWeight p A * pBiasedWeight p B := by
  have hLeA := Finset.card_le_univ A
  have hLeB := Finset.card_le_univ B
  have hCard : (A.disjSum B).card = A.card + B.card := Finset.card_disjSum A B
  have hUniv : Fintype.card (Y ⊕ Z) = Fintype.card Y + Fintype.card Z := Fintype.card_sum
  have hSub : Fintype.card (Y ⊕ Z) - (A.card + B.card) =
      (Fintype.card Y - A.card) + (Fintype.card Z - B.card) := by omega
  simp only [pBiasedWeight_def, hCard, hSub, pow_add]; ring

/-- Lifting a nontrivial upper set $\mathcal{G} \subseteq 2^Y$ to $2^{Y \sqcup Z}$ produces a
nontrivial upper set. -/
lemma isNontrivialUpperSet_liftLeft {Y Z : Type*} [Fintype Y] [Fintype Z]
    {𝒢 : Set (Finset Y)} (h𝒢 : IsNontrivialUpperSet 𝒢) :
    IsNontrivialUpperSet (liftLeft (Z := Z) 𝒢) := by
  refine (isNontrivialUpperSet_iff _).mpr ⟨fun S T hST hS ↦ ?_, ?_, ?_⟩
  · rw [mem_liftLeft_iff, preimage_inl_eq_toLeft] at hS ⊢
    exact h𝒢.isUpperSet (Finset.toLeft_subset_toLeft hST) hS
  · rw [mem_liftLeft_iff, Finset.preimage_empty]; exact h𝒢.empty_notMem
  · rw [mem_liftLeft_iff, show (Finset.univ : Finset (Y ⊕ Z)).preimage Sum.inl
      Sum.inl_injective.injOn = Finset.univ by ext y; simp]
    exact h𝒢.univ_mem

/-- Product identity $\mu_p(\mathrm{liftLeft}(\mathcal{G}) \cap \mathrm{liftRight}(\mathcal{H}))
= \mu_p(\mathcal{G})\,\mu_p(\mathcal{H})$ for all $p \in \mathbb{R}$. -/
lemma pBiasedMeasure_liftLeft_inter_liftRight {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (𝒢 : Set (Finset Y)) (ℋ : Set (Finset Z)) :
    pBiasedMeasure p (liftLeft 𝒢 ∩ liftRight ℋ) = pBiasedMeasure p 𝒢 * pBiasedMeasure p ℋ := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def, pBiasedMeasure_def]
  have hSum := Fintype.sum_equiv Finset.sumEquiv.toEquiv
    (fun S : Finset (Y ⊕ Z) ↦ if S ∈ liftLeft 𝒢 ∩ liftRight ℋ then pBiasedWeight p S else 0)
    (fun q : Finset Y × Finset Z ↦
      (if q.1 ∈ 𝒢 then pBiasedWeight p q.1 else 0) *
        (if q.2 ∈ ℋ then pBiasedWeight p q.2 else 0))
    fun S ↦ by
      have hFst : (Finset.sumEquiv.toEquiv S).1 = S.toLeft := rfl
      have hSnd : (Finset.sumEquiv.toEquiv S).2 = S.toRight := rfl
      have hMem : S ∈ liftLeft 𝒢 ∩ liftRight ℋ ↔ S.toLeft ∈ 𝒢 ∧ S.toRight ∈ ℋ := by
        rw [Set.mem_inter_iff, mem_liftLeft_iff, mem_liftRight_iff,
          preimage_inl_eq_toLeft, preimage_inr_eq_toRight]
      have hW : pBiasedWeight p S = pBiasedWeight p S.toLeft * pBiasedWeight p S.toRight := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S)]
        exact pBiasedWeight_disjSum p S.toLeft S.toRight
      rw [hFst, hSnd]
      by_cases hL : S.toLeft ∈ 𝒢 <;> by_cases hR : S.toRight ∈ ℋ <;> simp [hMem, hL, hR, hW]
  rw [hSum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Marginal $p$-biased measure of a left-coordinate lift equals $\mu_p(\mathcal{G})$. -/
lemma pBiasedMeasure_liftLeft {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (𝒢 : Set (Finset Y)) :
    pBiasedMeasure p (liftLeft (Z := Z) 𝒢) = pBiasedMeasure p 𝒢 := by
  have hR : liftRight (Y := Y) (Set.univ : Set (Finset Z)) = Set.univ := by ext S; simp
  simpa only [hR, Set.inter_univ, pBiasedMeasure_univ, mul_one] using
    pBiasedMeasure_liftLeft_inter_liftRight (Y := Y) (Z := Z) p 𝒢 Set.univ

/-- Marginal $p$-biased measure of a right-coordinate lift equals $\mu_p(\mathcal{H})$. -/
lemma pBiasedMeasure_liftRight {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (ℋ : Set (Finset Z)) :
    pBiasedMeasure p (liftRight (Y := Y) ℋ) = pBiasedMeasure p ℋ := by
  have hL : liftLeft (Z := Z) (Set.univ : Set (Finset Y)) = Set.univ := by ext S; simp
  simpa only [hL, Set.univ_inter, pBiasedMeasure_univ, one_mul] using
    pBiasedMeasure_liftLeft_inter_liftRight (Y := Y) (Z := Z) p Set.univ ℋ

/-- Independence factorization in `pBiasedMeasure` for disjoint coordinate lifts. -/
theorem independent_coordinate_measure_eq_mul {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (𝒢 : Set (Finset Y)) (ℋ : Set (Finset Z)) :
    pBiasedMeasure p (liftLeft 𝒢 ∩ liftRight ℋ) =
      pBiasedMeasure p (liftLeft (Z := Z) 𝒢) * pBiasedMeasure p (liftRight (Y := Y) ℋ) := by
  rw [pBiasedMeasure_liftLeft_inter_liftRight, pBiasedMeasure_liftLeft, pBiasedMeasure_liftRight]

/-- Genuine `ProbabilityTheory.IndepSet` independence of `liftLeft 𝒢` and `liftRight ℋ`. -/
theorem independent_coordinate_indepSet {Y Z : Type*} [Fintype Y] [Fintype Z]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (𝒢 : Set (Finset Y)) (ℋ : Set (Finset Z)) :
    @ProbabilityTheory.IndepSet (Finset (Y ⊕ Z)) ⊤ (liftLeft 𝒢) (liftRight ℋ)
      (pBiasedProbMeasure p hp) := by
  let _ : MeasurableSpace (Finset (Y ⊕ Z)) := ⊤
  have _ : @IsProbabilityMeasure (Finset (Y ⊕ Z)) ⊤ (pBiasedProbMeasure p hp) :=
    isProbabilityMeasure_pBiasedProbMeasure p hp
  have hMeasL : MeasurableSet (liftLeft (Z := Z) 𝒢) := trivial
  have hMeasR : MeasurableSet (liftRight (Y := Y) ℋ) := trivial
  refine (ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hMeasL hMeasR _).mpr ?_
  rw [pBiasedProbMeasure_apply, pBiasedProbMeasure_apply, pBiasedProbMeasure_apply,
    ← ENNReal.ofReal_mul (pBiasedMeasure_nonneg hp _), independent_coordinate_measure_eq_mul]

/-- Disjoint coordinate lifts are positively correlated at every $p \in \mathbb{R}$. -/
lemma positivelyCorrelated_independent_coordinate {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : ℝ) (𝒢 : Set (Finset Y)) (ℋ : Set (Finset Z)) :
    PositivelyCorrelated p (liftLeft 𝒢) (liftRight ℋ) := by
  rw [positivelyCorrelated_def, independent_coordinate_measure_eq_mul]

/-- Independent-coordinate conditioning for $X = Y \sqcup Z$ under a nonempty $Z$-event. -/
theorem independent_coordinate_conditioning {Y Z : Type*} [Fintype Y] [Fintype Z]
    {𝒢 : Set (Finset Y)} {ℋ : Set (Finset Z)}
    (h𝒢 : IsNontrivialUpperSet 𝒢) (hℋ : ℋ.Nonempty)
    {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (liftLeft (Z := Z) 𝒢) *
      Real.logb 2 ((maxMinimalCard (liftLeft (Z := Z) 𝒢) : ℝ) / ε) < p) :
    1 - ε < (@ProbabilityTheory.cond (Finset (Y ⊕ Z)) ⊤
      (pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp))
      (liftRight ℋ) (liftLeft 𝒢)).toReal := by
  obtain ⟨B₀, hB₀⟩ := hℋ
  have hRightNe : (liftRight (Y := Y) ℋ).Nonempty := by
    refine ⟨(∅ : Finset Y).disjSum B₀, ?_⟩
    rw [mem_liftRight_iff, preimage_inr_eq_toRight, Finset.toRight_disjSum]; exact hB₀
  exact conditional_park_pham_transfer_nonempty hp (isNontrivialUpperSet_liftLeft h𝒢) hRightNe
    (positivelyCorrelated_independent_coordinate p 𝒢 ℋ) hε hpGt

end IndependentCoordinates

/-! ### Poset-Valued Formulations and Boolean Lifts -/

section PosetExtension

/-- Normalized PMF $\frac{1}{\mu_p(f(P))}(\mu_p \circ f)$ on an embedded poset $P$. -/
@[expose] def inducedPosetPMF {P X : Type*} [Fintype X] (f : P → Finset X)
    (hf : Function.Injective f) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P) :
    PMF P :=
  let _ : Finite P := Finite.of_injective f hf
  let _ : Fintype P := Fintype.ofFinite P
  PMF.ofFintype
    (fun y : P ↦ ENNReal.ofReal (pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f)))
    (by
      have hPos : 0 < pBiasedMeasure p (Set.range f) :=
        pBiasedMeasure_pos_of_nonempty hp ⟨f hP.some, hP.some, rfl⟩
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        div_nonneg (pBiasedWeight_nonneg (Set.Ioo_subset_Icc_self hp) (f y)) hPos.le]
      have hSum : ∑ y : P, pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f) = 1 := by
        rw [← Finset.sum_div, div_eq_one_iff_eq hPos.ne']
        classical
        rw [pBiasedMeasure_def, ← Finset.sum_filter]
        refine Finset.sum_nbij f (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩)
          (fun _ _ _ _ h ↦ hf h) (fun A hA ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨y, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_univ y), rfl⟩
      rw [hSum, ENNReal.ofReal_one])

/-- Evaluation of `inducedPosetPMF` at an element $y \in P$. -/
@[simp] lemma inducedPosetPMF_apply {P X : Type*} [Fintype X] (f : P → Finset X)
    (hf : Function.Injective f) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P)
    (y : P) :
    inducedPosetPMF f hf hp hP y =
      ENNReal.ofReal (pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f)) := rfl

/-- The induced probability measure $\nu_p = \frac{1}{\mu_p(f(P))}(\mu_p \circ f)$ on
$(P, \sigma(f))$. -/
@[expose] def inducedPosetMeasure {P X : Type*} [Fintype X] (f : P → Finset X)
    (hf : Function.Injective f) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P) :
    @Measure P (MeasurableSpace.comap f ⊤) :=
  @PMF.toMeasure P (MeasurableSpace.comap f ⊤) (inducedPosetPMF f hf hp hP)

/-- `inducedPosetMeasure` is a probability measure on $(P, \sigma(f))$. -/
lemma isProbabilityMeasure_inducedPosetMeasure {P X : Type*} [Fintype X] (f : P → Finset X)
    (hf : Function.Injective f) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P) :
    @IsProbabilityMeasure P (MeasurableSpace.comap f ⊤) (inducedPosetMeasure f hf hp hP) :=
  @PMF.toMeasure.isProbabilityMeasure P (MeasurableSpace.comap f ⊤) (inducedPosetPMF f hf hp hP)

/-- Conversion identity $\nu_p(S) = \mathbb{P}(X_p \in f(S) \mid X_p \in f(P))$. -/
theorem rv_conversion {P X : Type*} [Fintype X] (f : P → Finset X) (hf : Function.Injective f)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P) (S : Set P) :
    (inducedPosetMeasure f hf hp hP S).toReal =
      (@ProbabilityTheory.cond (Finset X) ⊤
        (pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp)) (Set.range f) (f '' S)).toReal := by
  classical
  have _ : Finite P := Finite.of_injective f hf
  have _ : Fintype P := Fintype.ofFinite P
  let _ : MeasurableSpace P := MeasurableSpace.comap f ⊤
  have _ : MeasurableSingletonClass P := ⟨fun y ↦ ⟨{f y}, trivial, by ext z; simp [hf.eq_iff]⟩⟩
  have hPos : 0 < pBiasedMeasure p (Set.range f) :=
    pBiasedMeasure_pos_of_nonempty hp ⟨f hP.some, hP.some, rfl⟩
  rw [inducedPosetMeasure, PMF.toMeasure_apply_fintype, pBiasedProbMeasure_cond_apply_toReal,
    Set.inter_eq_left.mpr (Set.image_subset_range f S)]
  have hNonneg : ∀ y : P, 0 ≤ if y ∈ S then
      pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f) else 0 := fun y ↦ by
    split_ifs; exacts [div_nonneg (pBiasedWeight_nonneg (Set.Ioo_subset_Icc_self hp) (f y))
      hPos.le, le_rfl]
  rw [show (∑ y : P, S.indicator (inducedPosetPMF f hf hp hP) y) = ENNReal.ofReal
      (∑ y : P, if y ∈ S then pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f) else 0) by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hNonneg y]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [Set.indicator, hy],
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦ hNonneg y),
    show (∑ y : P, if y ∈ S then pBiasedWeight p (f y) / pBiasedMeasure p (Set.range f) else 0) =
      (∑ y : P, if y ∈ S then pBiasedWeight p (f y) else 0) / pBiasedMeasure p (Set.range f) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]]
  congr 1; rw [pBiasedMeasure_def, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij f
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, (Finset.mem_filter.mp hy).2, rfl⟩)
    (fun _ _ _ _ h ↦ hf h) (fun A hA ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨y, hyS, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩), rfl⟩

/-- Random-variable form of `rv_conversion`. -/
theorem rv_conversion_law {P X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
    {μ : Measure Ω} (f : P → Finset X) (hf : Function.Injective f)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P)
    {Y : Ω → P} (hYm : @Measurable Ω P _ (MeasurableSpace.comap f ⊤) Y)
    (hLaw : @Measure.map Ω P _ (MeasurableSpace.comap f ⊤) Y μ = inducedPosetMeasure f hf hp hP)
    {S : Set P} (hSm : @MeasurableSet P (MeasurableSpace.comap f ⊤) S) :
    (μ (Y ⁻¹' S)).toReal =
      (@ProbabilityTheory.cond (Finset X) ⊤
        (pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp)) (Set.range f) (f '' S)).toReal := by
  let _ : MeasurableSpace P := MeasurableSpace.comap f ⊤
  rw [← Measure.map_apply hYm hSm, hLaw]; exact rv_conversion f hf hp hP S

/-- Boolean lifts of poset upper sets under positive correlation. -/
theorem boolean_lift_theorem {P X : Type*} [Fintype X] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hP : Nonempty P) (f : P → Finset X) (hf : Function.Injective f) (U : Set P)
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hCut : ℱ ∩ Set.range f = f '' U)
    (hCorr : PositivelyCorrelated p ℱ (Set.range f)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (inducedPosetMeasure f hf hp hP U).toReal := by
  rw [rv_conversion f hf hp hP U, pBiasedProbMeasure_cond_apply_toReal,
    Set.inter_eq_left.mpr (Set.image_subset_range f U), ← hCut,
    ← pBiasedProbMeasure_cond_apply_toReal]
  exact conditional_park_pham_transfer_nonempty hp hℱ (@Set.range_nonempty _ _ hP f) hCorr hε hpGt

/-- Random-variable form of `boolean_lift_theorem`. -/
theorem boolean_lift_theorem_rv {P X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : Nonempty P)
    (f : P → Finset X) (hf : Function.Injective f) (U : Set P)
    {Y : Ω → P} (hYm : @Measurable Ω P _ (MeasurableSpace.comap f ⊤) Y)
    (hLaw : @Measure.map Ω P _ (MeasurableSpace.comap f ⊤) Y μ = inducedPosetMeasure f hf hp hP)
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hCut : ℱ ∩ Set.range f = f '' U)
    (hCorr : PositivelyCorrelated p ℱ (Set.range f)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < (μ (Y ⁻¹' U)).toReal := by
  have hUm : @MeasurableSet P (MeasurableSpace.comap f ⊤) U :=
    ⟨f '' U, trivial, Set.preimage_image_eq U hf⟩
  rw [rv_conversion_law f hf hp hP hYm hLaw hUm, ← rv_conversion f hf hp hP U]
  exact boolean_lift_theorem hp hP f hf U hℱ hCut hCorr hε hpGt

/-- Order-embedding intersection identity $\langle f(U) \rangle \cap f(P) = f(U)$. -/
lemma poset_intersection_lemma {P X : Type*} [PartialOrder P]
    (U : UpperSet P) (f : P ↪o Finset X) :
    (upperClosure (f '' (U : Set P)) : Set (Finset X)) ∩ Set.range f = f '' (U : Set P) := by
  ext T
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨S, ⟨x, hxU, rfl⟩, hST⟩, y, rfl⟩; exact ⟨y, U.upper (f.map_rel_iff.mp hST) hxU, rfl⟩
  · rintro ⟨x, hxU, rfl⟩; exact ⟨⟨f x, ⟨x, hxU, rfl⟩, subset_rfl⟩, x, rfl⟩

/-- Conditional Park–Pham bound for order-embedded finite posets under positive correlation. -/
theorem embedded_poset_positive_correlation {P X : Type*} [PartialOrder P] [Fintype X]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (U : UpperSet P) (hU : (U : Set P).Nonempty)
    (f : P ↪o Finset X)
    (hℱ : IsNontrivialUpperSet (upperClosure (f '' (U : Set P)) : Set (Finset X)))
    (hCorr : PositivelyCorrelated p
      (upperClosure (f '' (U : Set P)) : Set (Finset X)) (Set.range f))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (upperClosure (f '' (U : Set P)) : Set (Finset X)) *
      Real.logb 2
        ((maxMinimalCard (upperClosure (f '' (U : Set P)) : Set (Finset X)) : ℝ) / ε) < p) :
    1 - ε < (inducedPosetMeasure f f.injective hp ⟨hU.some⟩ (U : Set P)).toReal :=
  boolean_lift_theorem hp ⟨hU.some⟩ f f.injective (U : Set P) hℱ
    (poset_intersection_lemma U f) hCorr hε hpGt

/-- Random-variable form of `embedded_poset_positive_correlation`. -/
theorem embedded_poset_positive_correlation_rv {P X Ω : Type*} [PartialOrder P] [Fintype X]
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (U : UpperSet P) (hU : (U : Set P).Nonempty) (f : P ↪o Finset X)
    {Y : Ω → P} (hYm : @Measurable Ω P _ (MeasurableSpace.comap f ⊤) Y)
    (hLaw : @Measure.map Ω P _ (MeasurableSpace.comap f ⊤) Y μ =
      inducedPosetMeasure f f.injective hp ⟨hU.some⟩)
    (hℱ : IsNontrivialUpperSet (upperClosure (f '' (U : Set P)) : Set (Finset X)))
    (hCorr : PositivelyCorrelated p
      (upperClosure (f '' (U : Set P)) : Set (Finset X)) (Set.range f))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (upperClosure (f '' (U : Set P)) : Set (Finset X)) *
      Real.logb 2
        ((maxMinimalCard (upperClosure (f '' (U : Set P)) : Set (Finset X)) : ℝ) / ε) < p) :
    1 - ε < (μ (Y ⁻¹' (U : Set P))).toReal :=
  boolean_lift_theorem_rv hp ⟨hU.some⟩ f f.injective (U : Set P) hYm hLaw hℱ
    (poset_intersection_lemma U f) hCorr hε hpGt

/-- Upper-image embedded poset corollary via Harris's inequality. -/
theorem upper_image_poset_corollary {P X : Type*} [PartialOrder P] [Fintype X]
    (U : UpperSet P) (hU : (U : Set P).Nonempty) (f : P ↪o Finset X)
    (hImgUpper : IsUpperSet (Set.range f))
    (hℱ : IsNontrivialUpperSet (upperClosure (f '' (U : Set P)) : Set (Finset X)))
    {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (upperClosure (f '' (U : Set P)) : Set (Finset X)) *
      Real.logb 2
        ((maxMinimalCard (upperClosure (f '' (U : Set P)) : Set (Finset X)) : ℝ) / ε) < p) :
    1 - ε < (inducedPosetMeasure f f.injective hp ⟨hU.some⟩ (U : Set P)).toReal :=
  embedded_poset_positive_correlation hp U hU f hℱ
    (harris_inequality (Set.Ioo_subset_Icc_self hp) hℱ.isUpperSet hImgUpper) hε hpGt

/-- Random-variable form of `upper_image_poset_corollary`. -/
theorem upper_image_poset_corollary_rv {P X Ω : Type*} [PartialOrder P] [Fintype X]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (U : UpperSet P) (hU : (U : Set P).Nonempty) (f : P ↪o Finset X)
    (hImgUpper : IsUpperSet (Set.range f))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {Y : Ω → P} (hYm : @Measurable Ω P _ (MeasurableSpace.comap f ⊤) Y)
    (hLaw : @Measure.map Ω P _ (MeasurableSpace.comap f ⊤) Y μ =
      inducedPosetMeasure f f.injective hp ⟨hU.some⟩)
    (hℱ : IsNontrivialUpperSet (upperClosure (f '' (U : Set P)) : Set (Finset X)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (upperClosure (f '' (U : Set P)) : Set (Finset X)) *
      Real.logb 2
        ((maxMinimalCard (upperClosure (f '' (U : Set P)) : Set (Finset X)) : ℝ) / ε) < p) :
    1 - ε < (μ (Y ⁻¹' (U : Set P))).toReal :=
  embedded_poset_positive_correlation_rv hp U hU f hYm hLaw hℱ
    (harris_inequality (Set.Ioo_subset_Icc_self hp) hℱ.isUpperSet hImgUpper) hε hpGt

end PosetExtension

end Papers.arxiv_2402_17872

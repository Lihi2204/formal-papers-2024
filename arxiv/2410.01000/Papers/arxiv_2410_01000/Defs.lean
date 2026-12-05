module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.CondExpEvent

/-!
# Longitudinal Treatment Events, Adjustment Sub-$\sigma$-Algebras, and Node-Set Bridges

Longitudinal event families (`activePastEvent`, `activeStepEvent`, `fullTrtPrefixEvent`),
adjustment sub-$\sigma$-algebras (`pastTrtSigma`, `adjSigma`, `stepSigma`, `cumulCovSigma`,
`cumulPastTrt`, `IsNestedAdjSet`), and graphical node-set bridges (`IsAdjSetNode`,
`IsNestedCovarDfn1`, `cumulNodeSet`, `covarSigmaOfNodeSet`, `pastTrtOfNodeSet`) formalized under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.01000».activePastEvent`, `Papers.«arxiv-2410.01000».activeStepEvent`,
  `Papers.«arxiv-2410.01000».fullTrtPrefixEvent`
- `Papers.«arxiv-2410.01000».pastTrtSigma`, `Papers.«arxiv-2410.01000».adjSigma`,
  `Papers.«arxiv-2410.01000».stepSigma`, `Papers.«arxiv-2410.01000».cumulCovSigma`,
  `Papers.«arxiv-2410.01000».cumulPastTrt`, `Papers.«arxiv-2410.01000».IsNestedAdjSet`,
  `Papers.«arxiv-2410.01000».isNestedAdjSet_cumulCovSigma`
- `Papers.«arxiv-2410.01000».IsAdjSetNode`, `Papers.«arxiv-2410.01000».IsNestedCovarDfn1`,
  `Papers.«arxiv-2410.01000».cumulNodeSet`, `Papers.«arxiv-2410.01000».covarSigmaOfNodeSet`,
  `Papers.«arxiv-2410.01000».pastTrtOfNodeSet`,
  `Papers.«arxiv-2410.01000».adjSigma_nodeSet_eq_blockSigma`,
  `Papers.«arxiv-2410.01000».stepSigma_nodeSet_eq_blockSigma`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–4:
- Section 2 (`\label{dfn1}`, `\label{eq:id1}`): `cumulCovSigma`, `cumulPastTrt`,
  `isNestedAdjSet_cumulCovSigma`, `IsNestedCovarDfn1`, `cumulNodeSet`.
- Section 3 (`\label{dfn2}`, `\label{eq:id2}`): `activePastEvent`, `activeStepEvent`,
  `IsAdjSetNode`, `covarSigmaOfNodeSet`, `pastTrtOfNodeSet`.
- Section 4: `fullTrtPrefixEvent`, `IsNestedAdjSet`, `adjSigma_nodeSet_eq_blockSigma`,
  `stepSigma_nodeSet_eq_blockSigma`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Longitudinal Treatment Events and Adjustment Sub-$\sigma$-Algebras -/

section LongitudinalEventsAndSigma

variable {Ω : Type*} {p : ℕ} {α : Fin (p + 1) → Type*}

/-- Event on which all past treatments indexed by `j ∈ S k` with `j < k` match `a j`. -/
def activePastEvent (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) : Set Ω :=
  {ω | ∀ j ∈ S k, j < k → A j ω = a j}

lemma activePastEvent_def (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activePastEvent A S a k = {ω | ∀ j ∈ S k, j < k → A j ω = a j} := by rfl

@[simp, grind =]
lemma mem_activePastEvent_iff {A : ∀ k : Fin (p + 1), Ω → α k}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} {a : ∀ k : Fin (p + 1), α k}
    {k : Fin (p + 1)} {ω : Ω} :
    ω ∈ activePastEvent A S a k ↔ ∀ j ∈ S k, j < k → A j ω = a j := by rfl

@[simp]
lemma activePastEvent_zero (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) :
    activePastEvent A S a 0 = Set.univ := by
  ext ω; simp [activePastEvent_def]

lemma activePastEvent_union (A : ∀ k : Fin (p + 1), Ω → α k)
    (S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activePastEvent A (fun j ↦ S₁ j ∪ S₂ j) a k =
      activePastEvent A S₁ a k ∩ activePastEvent A S₂ a k := by
  ext ω; simp only [mem_activePastEvent_iff, Finset.mem_union, Set.mem_inter_iff]; aesop

/-- Event at step `k` on which `A k = a k` and all past treatments in `S k` (`j < k`) match
`a`. -/
def activeStepEvent (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) : Set Ω :=
  {ω | A k ω = a k} ∩ activePastEvent A S a k

lemma activeStepEvent_def (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activeStepEvent A S a k = {ω | A k ω = a k} ∩ activePastEvent A S a k := by rfl

@[simp, grind =]
lemma mem_activeStepEvent_iff {A : ∀ k : Fin (p + 1), Ω → α k}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} {a : ∀ k : Fin (p + 1), α k}
    {k : Fin (p + 1)} {ω : Ω} :
    ω ∈ activeStepEvent A S a k ↔ A k ω = a k ∧ ∀ j ∈ S k, j < k → A j ω = a j := by rfl

lemma activeStepEvent_subset_activePastEvent (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activeStepEvent A S a k ⊆ activePastEvent A S a k := Set.inter_subset_right

lemma activeStepEvent_union (A : ∀ k : Fin (p + 1), Ω → α k)
    (S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activeStepEvent A (fun j ↦ S₁ j ∪ S₂ j) a k =
      activeStepEvent A S₁ a k ∩ activePastEvent A S₂ a k := by
  rw [activeStepEvent_def, activePastEvent_union, ← Set.inter_assoc, ← activeStepEvent_def]

/-- Full treatment-prefix event `{ω | ∀ j < k, A j ω = a j}` up to horizon index `k : ℕ`. -/
def fullTrtPrefixEvent (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k)
    (k : ℕ) : Set Ω :=
  {ω | ∀ j : Fin (p + 1), (j : ℕ) < k → A j ω = a j}

lemma fullTrtPrefixEvent_def (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k)
    (k : ℕ) :
    fullTrtPrefixEvent A a k = {ω | ∀ j : Fin (p + 1), (j : ℕ) < k → A j ω = a j} := by rfl

@[simp, grind =]
lemma mem_fullTrtPrefixEvent_iff {A : ∀ k : Fin (p + 1), Ω → α k} {a : ∀ k : Fin (p + 1), α k}
    {k : ℕ} {ω : Ω} :
    ω ∈ fullTrtPrefixEvent A a k ↔ ∀ j : Fin (p + 1), (j : ℕ) < k → A j ω = a j := by rfl

@[simp]
lemma fullTrtPrefixEvent_zero (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k) :
    fullTrtPrefixEvent A a 0 = Set.univ := by
  ext ω; simp [fullTrtPrefixEvent_def]

lemma fullTrtPrefixEvent_succ (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k)
    {k : ℕ} (hk : k < p + 1) :
    fullTrtPrefixEvent A a (k + 1) =
      fullTrtPrefixEvent A a k ∩ {ω | A ⟨k, hk⟩ ω = a ⟨k, hk⟩} := by
  ext ω
  simp only [mem_fullTrtPrefixEvent_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
    fun ⟨h₁, h₂⟩ j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
  · exact h₁ j hlt
  · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
    exact hj_eq ▸ h₂

lemma fullTrtPrefixEvent_subset_activeStepEvent (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    fullTrtPrefixEvent A a (k.1 + 1) ⊆ activeStepEvent A S a k := by
  intro ω hω
  rw [mem_fullTrtPrefixEvent_iff] at hω
  exact ⟨hω k (Nat.lt_succ_self k.1), fun j _ hjk ↦ hω j (Nat.lt_succ_of_lt (Fin.lt_def.mp hjk))⟩

lemma fullTrtPrefixEvent_subset_activePastEvent (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    fullTrtPrefixEvent A a k.1 ⊆ activePastEvent A S a k :=
  fun _ hω _ _ hjk ↦ hω _ (Fin.lt_def.mp hjk)

section SigmaAndMeasurability

variable [∀ k, MeasurableSpace (α k)]

private lemma blockFiber_atom (A : ∀ k : Fin (p + 1), Ω → α k) (I : Set (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {t : Set Ω} (ht : MeasurableSet[blockSigma A I] t) :
    {ω | ∀ j ∈ I, A j ω = a j} ∩ t = {ω | ∀ j ∈ I, A j ω = a j} ∨
      {ω | ∀ j ∈ I, A j ω = a j} ∩ t = ∅ := by
  rw [blockSigma_eq_comap_restrict] at ht
  rcases ht with ⟨B, _, rfl⟩
  by_cases ha : (fun i : I ↦ a i.1) ∈ B
  · left
    refine Set.inter_eq_left.mpr fun ω hω ↦ ?_
    have heq : (fun i : I ↦ A i.1 ω) = fun i : I ↦ a i.1 := funext fun i ↦ hω i.1 i.2
    simpa [Set.mem_preimage, heq] using ha
  · right
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hω, hmem⟩ ↦ ha ?_
    have heq : (fun i : I ↦ A i.1 ω) = fun i : I ↦ a i.1 := funext fun i ↦ hω i.1 i.2
    simpa [Set.mem_preimage, heq] using hmem

private lemma measurableSet_blockFiber [∀ k, DiscreteMeasurableSpace (α k)]
    (A : ∀ k : Fin (p + 1), Ω → α k) (I : Set (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) :
    MeasurableSet[blockSigma A I] {ω | ∀ j ∈ I, A j ω = a j} := by
  have heq : {ω | ∀ j ∈ I, A j ω = a j} = ⋂ j : I, (A j.1) ⁻¹' {a j.1} := by
    ext ω; simp
  rw [heq]
  exact @MeasurableSet.iInter Ω _ (blockSigma A I) _ _ fun j ↦
    (measurable_blockSigma_of_mem j.2) (measurableSet_singleton _)

/-- Sub-$\sigma$-algebra generated by past treatments `A j` for `j ∈ T` with `j < k`. -/
@[implicit_reducible]
def pastTrtSigma (A : ∀ k : Fin (p + 1), Ω → α k) (T : Finset (Fin (p + 1)))
    (k : Fin (p + 1)) : MeasurableSpace Ω :=
  blockSigma A {j : Fin (p + 1) | j ∈ T ∧ j < k}

lemma pastTrtSigma_def (A : ∀ k : Fin (p + 1), Ω → α k) (T : Finset (Fin (p + 1)))
    (k : Fin (p + 1)) :
    pastTrtSigma A T k = blockSigma A {j : Fin (p + 1) | j ∈ T ∧ j < k} := by rfl

@[simp]
lemma pastTrtSigma_empty (A : ∀ k : Fin (p + 1), Ω → α k) (k : Fin (p + 1)) :
    pastTrtSigma A ∅ k = ⊥ := by
  simp [pastTrtSigma_def]

@[simp]
lemma pastTrtSigma_zero (A : ∀ k : Fin (p + 1), Ω → α k) (T : Finset (Fin (p + 1))) :
    pastTrtSigma A T 0 = ⊥ := by
  simp [pastTrtSigma_def]

lemma pastTrtSigma_union (A : ∀ k : Fin (p + 1), Ω → α k) (T₁ T₂ : Finset (Fin (p + 1)))
    (k : Fin (p + 1)) :
    pastTrtSigma A (T₁ ∪ T₂) k = pastTrtSigma A T₁ k ⊔ pastTrtSigma A T₂ k := by
  have h : {j : Fin (p + 1) | j ∈ T₁ ∪ T₂ ∧ j < k} =
      {j : Fin (p + 1) | j ∈ T₁ ∧ j < k} ∪ {j : Fin (p + 1) | j ∈ T₂ ∧ j < k} := by
    ext j; simp [or_and_right]
  rw [pastTrtSigma_def, h, blockSigma_union, ← pastTrtSigma_def, ← pastTrtSigma_def]

lemma pastTrtSigma_le {mΩ : MeasurableSpace Ω} {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (T : Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    pastTrtSigma A T k ≤ mΩ :=
  blockSigma_le _ fun j _ ↦ hA j

/-- Full step-$k$ adjustment sub-$\sigma$-algebra `mC k ⊔ pastTrtSigma A (S k) k`, generated by
both covariates and included past treatments in `Z_k`. -/
@[implicit_reducible]
def adjSigma (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) : MeasurableSpace Ω :=
  mC k ⊔ pastTrtSigma A (S k) k

lemma adjSigma_def (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    adjSigma A mC S k = mC k ⊔ pastTrtSigma A (S k) k := by rfl

lemma adjSigma_sup_union (A : ∀ k : Fin (p + 1), Ω → α k)
    (m₁ m₂ : Fin (p + 1) → MeasurableSpace Ω)
    (S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    adjSigma A (fun j ↦ m₁ j ⊔ m₂ j) (fun j ↦ S₁ j ∪ S₂ j) k =
      adjSigma A m₁ S₁ k ⊔ adjSigma A m₂ S₂ k := by
  simp only [adjSigma_def, pastTrtSigma_union]; ac_rfl

lemma adjSigma_le {mC : Fin (p + 1) → MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    adjSigma A mC S k ≤ mΩ :=
  sup_le (hmC k) (pastTrtSigma_le hA (S k) k)

/-- Step-$k$ joint `(Z_k, A_k)` sub-$\sigma$-algebra `adjSigma A mC S k ⊔ comap (A k)`. -/
@[implicit_reducible]
def stepSigma (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) : MeasurableSpace Ω :=
  adjSigma A mC S k ⊔ MeasurableSpace.comap (A k) inferInstance

lemma stepSigma_def (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    stepSigma A mC S k = adjSigma A mC S k ⊔ MeasurableSpace.comap (A k) inferInstance := by rfl

lemma stepSigma_le {mC : Fin (p + 1) → MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    stepSigma A mC S k ≤ mΩ :=
  sup_le (adjSigma_le hA hmC S k) (hA k).comap_le

lemma measurableSet_pastTrtSigma_activePastEvent [∀ k, DiscreteMeasurableSpace (α k)]
    (A : ∀ k : Fin (p + 1), Ω → α k) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    MeasurableSet[pastTrtSigma A (S k) k] (activePastEvent A S a k) := by
  have heq : activePastEvent A S a k = {ω | ∀ j ∈ {j : Fin (p + 1) | j ∈ S k ∧ j < k},
      A j ω = a j} := by ext ω; simp [activePastEvent_def]
  rw [pastTrtSigma_def, heq]
  exact measurableSet_blockFiber A _ a

lemma measurableSet_activePastEvent [∀ k, DiscreteMeasurableSpace (α k)]
    {mΩ : MeasurableSpace Ω} {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    MeasurableSet[mΩ] (activePastEvent A S a k) :=
  pastTrtSigma_le hA (S k) k _ (measurableSet_pastTrtSigma_activePastEvent A S a k)

lemma activePastEvent_atom (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    {t : Set Ω} (ht : MeasurableSet[pastTrtSigma A (S k) k] t) :
    activePastEvent A S a k ∩ t = activePastEvent A S a k ∨
      activePastEvent A S a k ∩ t = ∅ := by
  have heq : activePastEvent A S a k = {ω | ∀ j ∈ {j : Fin (p + 1) | j ∈ S k ∧ j < k},
      A j ω = a j} := by ext ω; simp [activePastEvent_def]
  rw [heq]
  exact blockFiber_atom A _ a ht

lemma pastTrtSigma_sup_comap_eq_blockSigma (A : ∀ k : Fin (p + 1), Ω → α k)
    (T : Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    pastTrtSigma A T k ⊔ MeasurableSpace.comap (A k) inferInstance =
      blockSigma A (insert k {j : Fin (p + 1) | j ∈ T ∧ j < k}) := by
  have hsing : blockSigma A {k} = MeasurableSpace.comap (A k) inferInstance := by
    simp [blockSigma_def]
  rw [Set.insert_eq, blockSigma_union, hsing, pastTrtSigma_def, sup_comm]

lemma measurableSet_stepTrt_activeStepEvent [∀ k, DiscreteMeasurableSpace (α k)]
    (A : ∀ k : Fin (p + 1), Ω → α k) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    MeasurableSet[pastTrtSigma A (S k) k ⊔ MeasurableSpace.comap (A k) inferInstance]
      (activeStepEvent A S a k) := by
  have heq : activeStepEvent A S a k =
      {ω | ∀ j ∈ insert k {j : Fin (p + 1) | j ∈ S k ∧ j < k}, A j ω = a j} := by
    ext ω; simp [activeStepEvent_def, activePastEvent_def]
  rw [pastTrtSigma_sup_comap_eq_blockSigma, heq]
  exact measurableSet_blockFiber A _ a

lemma measurableSet_activeStepEvent [∀ k, DiscreteMeasurableSpace (α k)]
    {mΩ : MeasurableSpace Ω} {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    MeasurableSet[mΩ] (activeStepEvent A S a k) :=
  (sup_le (pastTrtSigma_le hA (S k) k) (hA k).comap_le) _
    (measurableSet_stepTrt_activeStepEvent A S a k)

lemma activeStepEvent_atom (A : ∀ k : Fin (p + 1), Ω → α k)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    {t : Set Ω}
    (ht : MeasurableSet[pastTrtSigma A (S k) k ⊔ MeasurableSpace.comap (A k) inferInstance] t) :
    activeStepEvent A S a k ∩ t = activeStepEvent A S a k ∨
      activeStepEvent A S a k ∩ t = ∅ := by
  have heq : activeStepEvent A S a k =
      {ω | ∀ j ∈ insert k {j : Fin (p + 1) | j ∈ S k ∧ j < k}, A j ω = a j} := by
    ext ω; simp [activeStepEvent_def, activePastEvent_def]
  rw [pastTrtSigma_sup_comap_eq_blockSigma] at ht
  rw [heq]
  exact blockFiber_atom A _ a ht

lemma measurableSet_fullTrtPrefixEvent [∀ k, DiscreteMeasurableSpace (α k)]
    {mΩ : MeasurableSpace Ω} {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (a : ∀ k : Fin (p + 1), α k) (k : ℕ) :
    MeasurableSet[mΩ] (fullTrtPrefixEvent A a k) := by
  let I : Set (Fin (p + 1)) := {j : Fin (p + 1) | (j : ℕ) < k}
  have heq : fullTrtPrefixEvent A a k = {ω | ∀ j ∈ I, A j ω = a j} := by rfl
  rw [heq]
  exact blockSigma_le I (fun j _ ↦ hA j) _ (measurableSet_blockFiber A I a)

end SigmaAndMeasurability

/-- Cumulative covariate sub-$\sigma$-algebra $\bigsqcup_{j \le k} m_C(j)$ at step `k`. -/
@[implicit_reducible]
def cumulCovSigma (mC : Fin (p + 1) → MeasurableSpace Ω) (k : Fin (p + 1)) :
    MeasurableSpace Ω :=
  ⨆ (j : Fin (p + 1)) (_ : j ≤ k), mC j

lemma cumulCovSigma_def (mC : Fin (p + 1) → MeasurableSpace Ω) (k : Fin (p + 1)) :
    cumulCovSigma mC k = ⨆ (j : Fin (p + 1)) (_ : j ≤ k), mC j := by rfl

lemma le_cumulCovSigma (mC : Fin (p + 1) → MeasurableSpace Ω) {j k : Fin (p + 1)} (hjk : j ≤ k) :
    mC j ≤ cumulCovSigma mC k :=
  le_iSup₂ (f := fun j (_ : j ≤ k) ↦ mC j) j hjk

lemma cumulCovSigma_mono (mC : Fin (p + 1) → MeasurableSpace Ω) {j k : Fin (p + 1)}
    (hjk : j ≤ k) : cumulCovSigma mC j ≤ cumulCovSigma mC k :=
  iSup₂_le fun _ hij ↦ le_cumulCovSigma mC (hij.trans hjk)

@[simp]
lemma cumulCovSigma_zero (mC : Fin (p + 1) → MeasurableSpace Ω) :
    cumulCovSigma mC 0 = mC 0 := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (le_cumulCovSigma mC le_rfl)
  obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
  exact le_rfl

lemma cumulCovSigma_le {mC : Fin (p + 1) → MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    (hmC : ∀ k, mC k ≤ mΩ) (k : Fin (p + 1)) : cumulCovSigma mC k ≤ mΩ :=
  iSup₂_le fun j _ ↦ hmC j

/-- Cumulative past-treatment index set `{j : Fin (p + 1) | j < k}` at step `k`. -/
def cumulPastTrt (k : Fin (p + 1)) : Finset (Fin (p + 1)) :=
  Finset.univ.filter (· < k)

lemma cumulPastTrt_def (k : Fin (p + 1)) :
    cumulPastTrt k = Finset.univ.filter (· < k) := by rfl

@[simp, grind =]
lemma mem_cumulPastTrt_iff {j k : Fin (p + 1)} :
    j ∈ cumulPastTrt k ↔ j < k := by
  simp [cumulPastTrt_def]

/-- Nestedness condition on a longitudinal adjustment family `(mC, S)`: at each step `k < p`,
`mC k ≤ mC (k + 1)`, `S k ⊆ S (k + 1)`, and `k ∈ S (k + 1)`. -/
def IsNestedAdjSet (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) : Prop :=
  ∀ (k : Fin (p + 1)) (hk : k.1 + 1 ≤ p),
    mC k ≤ mC ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
      S k ⊆ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
      k ∈ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩

lemma isNestedAdjSet_def (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) :
    IsNestedAdjSet mC S = ∀ (k : Fin (p + 1)) (hk : k.1 + 1 ≤ p),
      mC k ≤ mC ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
        S k ⊆ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
        k ∈ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ := by rfl

@[simp, grind =]
lemma isNestedAdjSet_iff {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} :
    IsNestedAdjSet mC S ↔ ∀ (k : Fin (p + 1)) (hk : k.1 + 1 ≤ p),
      mC k ≤ mC ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
        S k ⊆ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ ∧
        k ∈ S ⟨k.1 + 1, Nat.lt_succ_of_le hk⟩ := by rfl

/-- Under `IsNestedAdjSet mC S`, `mC` is monotone in the step index. -/
theorem IsNestedAdjSet.mC_mono {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    {j k : Fin (p + 1)} (hjk : j ≤ k) : mC j ≤ mC k := by
  have hrec : ∀ d : ℕ, (hd' : j.1 + d < p + 1) → mC j ≤ mC ⟨j.1 + d, hd'⟩ := by
    intro d
    induction d with
    | zero => intro hd'; simp
    | succ d ih =>
      intro hd'
      have hlt : j.1 + d < p + 1 := Nat.lt_of_succ_lt hd'
      have hle : (⟨j.1 + d, hlt⟩ : Fin (p + 1)).1 + 1 ≤ p := Nat.le_of_lt_succ hd'
      exact (ih hlt).trans (hnest ⟨j.1 + d, hlt⟩ hle).1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hjk)
  have hkj : k = ⟨j.1 + d, hd ▸ k.2⟩ := Fin.ext hd
  exact hkj ▸ hrec d (hd ▸ k.2)

/-- Under `IsNestedAdjSet mC S`, every past treatment index `j < k` belongs to `S k`. -/
theorem IsNestedAdjSet.mem_of_lt {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    {j k : Fin (p + 1)} (hjk : j < k) : j ∈ S k := by
  have hsub : ∀ d : ℕ, (hd' : j.1 + 1 + d < p + 1) → j ∈ S ⟨j.1 + 1 + d, hd'⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd'
      have hle : j.1 + 1 ≤ p := Nat.le_of_lt_succ hd'
      simpa using (hnest j hle).2.2
    | succ d ih =>
      intro hd'
      have hlt : j.1 + 1 + d < p + 1 := Nat.lt_of_succ_lt hd'
      have hle : (⟨j.1 + 1 + d, hlt⟩ : Fin (p + 1)).1 + 1 ≤ p := Nat.le_of_lt_succ hd'
      exact (hnest ⟨j.1 + 1 + d, hlt⟩ hle).2.1 (ih hlt)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
  have hk_eq : k = ⟨j.1 + 1 + d, hd ▸ k.2⟩ := Fin.ext hd
  exact hk_eq ▸ hsub d (hd ▸ k.2)

/-- Under `IsNestedAdjSet mC S`, `activePastEvent` coincides with `fullTrtPrefixEvent` at `k`. -/
theorem IsNestedAdjSet.activePastEvent_eq {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    activePastEvent A S a k = fullTrtPrefixEvent A a k.1 := by
  ext ω
  simp only [mem_activePastEvent_iff, mem_fullTrtPrefixEvent_iff]
  exact ⟨fun h j hj ↦ h j (hnest.mem_of_lt (Fin.lt_def.mpr hj)) (Fin.lt_def.mpr hj),
    fun h j _ hj ↦ h j (Fin.lt_def.mp hj)⟩

/-- Under `IsNestedAdjSet mC S`, `activeStepEvent` coincides with `fullTrtPrefixEvent` at
`k + 1`. -/
theorem IsNestedAdjSet.activeStepEvent_eq {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    (A : ∀ k : Fin (p + 1), Ω → α k) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    activeStepEvent A S a k = fullTrtPrefixEvent A a (k.1 + 1) := by
  rw [activeStepEvent_def, hnest.activePastEvent_eq, fullTrtPrefixEvent_succ A a k.2,
    Set.inter_comm]

/-- Under `IsNestedAdjSet mC S`, `pastTrtSigma A (S k) k` coincides with
`pastTrtSigma A (cumulPastTrt k) k`. -/
theorem IsNestedAdjSet.pastTrtSigma_eq [∀ k, MeasurableSpace (α k)]
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (A : ∀ k : Fin (p + 1), Ω → α k) (k : Fin (p + 1)) :
    pastTrtSigma A (S k) k = pastTrtSigma A (cumulPastTrt k) k := by
  have heq : {j : Fin (p + 1) | j ∈ S k ∧ j < k} =
      {j : Fin (p + 1) | j ∈ cumulPastTrt k ∧ j < k} := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_cumulPastTrt_iff, and_self]
    exact ⟨fun h ↦ h.2, fun hjk ↦ ⟨hnest.mem_of_lt hjk, hjk⟩⟩
  rw [pastTrtSigma_def, pastTrtSigma_def, heq]

/-- Under `IsNestedAdjSet mC S`, `stepSigma A mC S j ≤ adjSigma A mC S k` whenever `j < k`. -/
theorem IsNestedAdjSet.stepSigma_le_adjSigma [∀ k, MeasurableSpace (α k)]
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (A : ∀ k : Fin (p + 1), Ω → α k) {j k : Fin (p + 1)}
    (hjk : j < k) : stepSigma A mC S j ≤ adjSigma A mC S k := by
  rw [stepSigma_def, adjSigma_def, adjSigma_def, pastTrtSigma_def, pastTrtSigma_def]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (hnest.mC_mono hjk.le).trans le_sup_left
  · have hsub : {i : Fin (p + 1) | i ∈ S j ∧ i < j} ⊆ {i : Fin (p + 1) | i ∈ S k ∧ i < k} :=
      fun _ hi ↦ ⟨hnest.mem_of_lt (hi.2.trans hjk), hi.2.trans hjk⟩
    exact (blockSigma_mono (Z := A) hsub).trans le_sup_right
  · have hmem : j ∈ {i : Fin (p + 1) | i ∈ S k ∧ i < k} := ⟨hnest.mem_of_lt hjk, hjk⟩
    exact (measurable_blockSigma_of_mem (Z := A) hmem).comap_le.trans le_sup_right

/-- Cumulative adjustment families `(cumulCovSigma mC, cumulPastTrt)` are always nested. -/
theorem isNestedAdjSet_cumulCovSigma (mC : Fin (p + 1) → MeasurableSpace Ω) :
    IsNestedAdjSet (cumulCovSigma mC) cumulPastTrt := by
  intro k hk
  refine ⟨cumulCovSigma_mono mC (Fin.le_def.mpr (Nat.le_succ k.1)),
    fun j hj ↦ ?_, ?_⟩
  · rw [mem_cumulPastTrt_iff] at hj ⊢
    exact Fin.lt_def.mpr (Nat.lt_succ_of_lt (Fin.lt_def.mp hj))
  · rw [mem_cumulPastTrt_iff]
    exact Fin.lt_def.mpr (Nat.lt_succ_self k.1)

end LongitudinalEventsAndSigma

/-! ### 2. Node-Set Adjustment Bridges -/

section NodeSetBridge

variable {Ω V : Type*} {p : ℕ} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]

/-- Graphical admissibility of a longitudinal node-set adjustment family `Z`: each `Z k` excludes
the outcome node `outNode` and all current or future treatment nodes `trtNodes j` (`k ≤ j`). -/
def IsAdjSetNode (trtNodes : Fin (p + 1) → V) (outNode : V) (Z : Fin (p + 1) → Set V) : Prop :=
  (∀ k, outNode ∉ Z k) ∧ ∀ k j : Fin (p + 1), k ≤ j → trtNodes j ∉ Z k

lemma isAdjSetNode_def (trtNodes : Fin (p + 1) → V) (outNode : V) (Z : Fin (p + 1) → Set V) :
    IsAdjSetNode trtNodes outNode Z =
      ((∀ k, outNode ∉ Z k) ∧ ∀ k j : Fin (p + 1), k ≤ j → trtNodes j ∉ Z k) := by rfl

@[simp, grind =]
lemma isAdjSetNode_iff {trtNodes : Fin (p + 1) → V} {outNode : V} {Z : Fin (p + 1) → Set V} :
    IsAdjSetNode trtNodes outNode Z ↔
      (∀ k, outNode ∉ Z k) ∧ ∀ k j : Fin (p + 1), k ≤ j → trtNodes j ∉ Z k := by rfl

/-- Disjointness and covariate-purity condition on a time-ordered covariate node-set family
`K : Fin (p + 1) → Set V`: each `K k` avoids `outNode` and `Set.range trtNodes`, and `K` is
pairwise disjoint across steps. -/
def IsNestedCovarDfn1 (trtNodes : Fin (p + 1) → V) (outNode : V)
    (K : Fin (p + 1) → Set V) : Prop :=
  (∀ k, outNode ∉ K k) ∧ (∀ k, Disjoint (K k) (Set.range trtNodes)) ∧
    Pairwise (Function.onFun Disjoint K)

lemma isNestedCovarDfn1_def (trtNodes : Fin (p + 1) → V) (outNode : V)
    (K : Fin (p + 1) → Set V) :
    IsNestedCovarDfn1 trtNodes outNode K =
      ((∀ k, outNode ∉ K k) ∧ (∀ k, Disjoint (K k) (Set.range trtNodes)) ∧
        Pairwise (Function.onFun Disjoint K)) := by rfl

@[simp, grind =]
lemma isNestedCovarDfn1_iff {trtNodes : Fin (p + 1) → V} {outNode : V}
    {K : Fin (p + 1) → Set V} :
    IsNestedCovarDfn1 trtNodes outNode K ↔
      (∀ k, outNode ∉ K k) ∧ (∀ k, Disjoint (K k) (Set.range trtNodes)) ∧
        Pairwise (Function.onFun Disjoint K) := by rfl

/-- Cumulative node-set adjustment family `(⋃_{j ≤ k} K j) ∪ {trtNodes j | j < k}` associated
with a covariate node-set family `K`. -/
def cumulNodeSet (trtNodes : Fin (p + 1) → V) (K : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) : Set V :=
  (⋃ (j : Fin (p + 1)) (_ : j ≤ k), K j) ∪ (trtNodes '' {j : Fin (p + 1) | j < k})

lemma cumulNodeSet_def (trtNodes : Fin (p + 1) → V) (K : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) :
    cumulNodeSet trtNodes K k =
      (⋃ (j : Fin (p + 1)) (_ : j ≤ k), K j) ∪ (trtNodes '' {j : Fin (p + 1) | j < k}) := by rfl

/-- Covariate sub-$\sigma$-algebra of a node-set adjustment family `Z` at step `k`, generated by
all non-treatment vertices in `Z k`. -/
@[implicit_reducible]
def covarSigmaOfNodeSet (X : ∀ v : V, Ω → 𝒳 v) (trtNodes : Fin (p + 1) → V)
    (Z : Fin (p + 1) → Set V) (k : Fin (p + 1)) : MeasurableSpace Ω :=
  blockSigma X (Z k \ Set.range trtNodes)

lemma covarSigmaOfNodeSet_def (X : ∀ v : V, Ω → 𝒳 v) (trtNodes : Fin (p + 1) → V)
    (Z : Fin (p + 1) → Set V) (k : Fin (p + 1)) :
    covarSigmaOfNodeSet X trtNodes Z k = blockSigma X (Z k \ Set.range trtNodes) := by rfl

/-- Past-treatment index set `{j : Fin (p + 1) | j < k ∧ trtNodes j ∈ Z k}` extracted from a
node-set adjustment family `Z` at step `k`. -/
noncomputable def pastTrtOfNodeSet (trtNodes : Fin (p + 1) → V) (Z : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) : Finset (Fin (p + 1)) := by
  classical exact Finset.univ.filter (fun j ↦ j < k ∧ trtNodes j ∈ Z k)

lemma pastTrtOfNodeSet_def (trtNodes : Fin (p + 1) → V) (Z : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) :
    pastTrtOfNodeSet trtNodes Z k =
      (by classical exact Finset.univ.filter (fun j ↦ j < k ∧ trtNodes j ∈ Z k)) := by rfl

@[simp, grind =]
lemma mem_pastTrtOfNodeSet_iff {trtNodes : Fin (p + 1) → V} {Z : Fin (p + 1) → Set V}
    {k j : Fin (p + 1)} :
    j ∈ pastTrtOfNodeSet trtNodes Z k ↔ j < k ∧ trtNodes j ∈ Z k := by
  classical simp [pastTrtOfNodeSet_def]

lemma covarSigmaOfNodeSet_union (X : ∀ v : V, Ω → 𝒳 v) (trtNodes : Fin (p + 1) → V)
    (Z₁ Z₂ : Fin (p + 1) → Set V) (k : Fin (p + 1)) :
    covarSigmaOfNodeSet X trtNodes (fun j ↦ Z₁ j ∪ Z₂ j) k =
      covarSigmaOfNodeSet X trtNodes Z₁ k ⊔ covarSigmaOfNodeSet X trtNodes Z₂ k := by
  rw [covarSigmaOfNodeSet_def, Set.union_sdiff_distrib, blockSigma_union,
    ← covarSigmaOfNodeSet_def, ← covarSigmaOfNodeSet_def]

lemma pastTrtOfNodeSet_union (trtNodes : Fin (p + 1) → V) (Z₁ Z₂ : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) :
    pastTrtOfNodeSet trtNodes (fun j ↦ Z₁ j ∪ Z₂ j) k =
      pastTrtOfNodeSet trtNodes Z₁ k ∪ pastTrtOfNodeSet trtNodes Z₂ k := by
  ext j; simp only [mem_pastTrtOfNodeSet_iff, Finset.mem_union, Set.mem_union]; tauto

/-- If `K` satisfies `IsNestedCovarDfn1`, `trtNodes` is injective, and `outNode` is not a
treatment node, then `cumulNodeSet trtNodes K` satisfies `IsAdjSetNode`. -/
theorem IsNestedCovarDfn1.isAdjSetNode_cumulNodeSet {trtNodes : Fin (p + 1) → V} {outNode : V}
    {K : Fin (p + 1) → Set V} (hK : IsNestedCovarDfn1 trtNodes outNode K)
    (hinj : Function.Injective trtNodes) (hout : outNode ∉ Set.range trtNodes) :
    IsAdjSetNode trtNodes outNode (cumulNodeSet trtNodes K) := by
  refine ⟨fun k hmem ↦ ?_, fun k j hkj hmem ↦ ?_⟩
  · rcases hmem with hcov | ⟨i, _, hi_eq⟩
    · simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨i, _, hiK⟩
      exact hK.1 i hiK
    · exact hout ⟨i, hi_eq⟩
  · rcases hmem with hcov | ⟨i, hi_lt, hi_eq⟩
    · simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨i, _, hiK⟩
      exact Set.disjoint_left.mp (hK.2.1 i) hiK ⟨j, rfl⟩
    · exact not_lt_of_ge hkj (hinj hi_eq ▸ hi_lt)

/-- For covariate-pure `K`, `covarSigmaOfNodeSet` of `cumulNodeSet` recovers `cumulCovSigma`. -/
theorem IsNestedCovarDfn1.covarSigmaOfNodeSet_cumulNodeSet (X : ∀ v : V, Ω → 𝒳 v)
    {trtNodes : Fin (p + 1) → V} {outNode : V} {K : Fin (p + 1) → Set V}
    (hK : IsNestedCovarDfn1 trtNodes outNode K) (k : Fin (p + 1)) :
    covarSigmaOfNodeSet X trtNodes (cumulNodeSet trtNodes K) k =
      cumulCovSigma (fun j ↦ blockSigma X (K j)) k := by
  have hsdiff : cumulNodeSet trtNodes K k \ Set.range trtNodes =
      ⋃ (j : Fin (p + 1)) (_ : j ≤ k), K j := by
    ext v
    simp only [cumulNodeSet_def, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Set.mem_image,
      Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨hor, hnot⟩ ↦ hor.resolve_right fun ⟨j, _, hjv⟩ ↦ hnot ⟨j, hjv⟩,
      fun ⟨j, hjk, hvK⟩ ↦ ⟨.inl ⟨j, hjk, hvK⟩, fun hr ↦ Set.disjoint_left.mp (hK.2.1 j) hvK hr⟩⟩
  rw [covarSigmaOfNodeSet_def, hsdiff, cumulCovSigma_def]
  simp only [blockSigma_def, iSup_iUnion]

/-- `pastTrtOfNodeSet` of `cumulNodeSet trtNodes K` recovers `cumulPastTrt`. -/
theorem pastTrtOfNodeSet_cumulNodeSet (trtNodes : Fin (p + 1) → V) (K : Fin (p + 1) → Set V)
    (k : Fin (p + 1)) :
    pastTrtOfNodeSet trtNodes (cumulNodeSet trtNodes K) k = cumulPastTrt k := by
  ext j
  simp only [mem_pastTrtOfNodeSet_iff, mem_cumulPastTrt_iff, cumulNodeSet_def, Set.mem_union,
    Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun hjk ↦ ⟨hjk, .inr ⟨j, hjk, rfl⟩⟩⟩

/-- For any admissible node-set adjustment family `Z`, `adjSigma` of its induced `(mC, S)` equals
`blockSigma X (Z k)`. -/
theorem adjSigma_nodeSet_eq_blockSigma (X : ∀ v : V, Ω → 𝒳 v) {trtNodes : Fin (p + 1) → V}
    {outNode : V} {Z : Fin (p + 1) → Set V} (hZ : IsAdjSetNode trtNodes outNode Z)
    (k : Fin (p + 1)) :
    adjSigma (fun j ↦ X (trtNodes j)) (covarSigmaOfNodeSet X trtNodes Z)
      (pastTrtOfNodeSet trtNodes Z) k = blockSigma X (Z k) := by
  let J : Set (Fin (p + 1)) := {j : Fin (p + 1) | j ∈ pastTrtOfNodeSet trtNodes Z k ∧ j < k}
  have hpart : Z k = (Z k \ Set.range trtNodes) ∪ (trtNodes '' J) := by
    ext v
    simp only [J, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq,
      mem_pastTrtOfNodeSet_iff]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) fun ⟨j, hj, hjv⟩ ↦ hjv ▸ hj.1.2⟩
    by_cases hr : ∃ j, trtNodes j = v
    · rcases hr with ⟨j, rfl⟩
      have hjk : j < k := lt_of_not_ge fun hge ↦ hZ.2 k j hge hv
      exact .inr ⟨j, ⟨⟨hjk, hv⟩, hjk⟩, rfl⟩
    · exact .inl ⟨hv, hr⟩
  let A : ∀ j : Fin (p + 1), Ω → 𝒳 (trtNodes j) := fun j ↦ X (trtNodes j)
  have himg : blockSigma X (trtNodes '' J) =
      pastTrtSigma A (pastTrtOfNodeSet trtNodes Z k) k := by
    rw [pastTrtSigma_def]
    refine le_antisymm (blockSigma_le_iff.mpr ?_) (blockSigma_le_iff.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact measurable_blockSigma_of_mem (Z := A) hj
    · intro j hj
      exact measurable_blockSigma_of_mem (Z := X) ⟨j, hj, rfl⟩
  rw [hpart, blockSigma_union, ← covarSigmaOfNodeSet_def, himg, adjSigma_def]

/-- For any admissible node-set adjustment family `Z`, `stepSigma` of its induced `(mC, S)` equals
`blockSigma X (insert (trtNodes k) (Z k))`. -/
theorem stepSigma_nodeSet_eq_blockSigma (X : ∀ v : V, Ω → 𝒳 v) {trtNodes : Fin (p + 1) → V}
    {outNode : V} {Z : Fin (p + 1) → Set V} (hZ : IsAdjSetNode trtNodes outNode Z)
    (k : Fin (p + 1)) :
    stepSigma (fun j ↦ X (trtNodes j)) (covarSigmaOfNodeSet X trtNodes Z)
      (pastTrtOfNodeSet trtNodes Z) k = blockSigma X (insert (trtNodes k) (Z k)) := by
  have hsing : blockSigma X {trtNodes k} =
      MeasurableSpace.comap (X (trtNodes k)) inferInstance := by
    simp [blockSigma_def]
  rw [stepSigma_def, adjSigma_nodeSet_eq_blockSigma X hZ k, Set.insert_eq, blockSigma_union,
    hsing, sup_comm]

end NodeSetBridge

end Papers.arxiv_2410_01000

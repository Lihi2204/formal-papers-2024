/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameera Bharadwaja H., Chandra R. Murthy,
   "A Probably Approximately Correct Analysis of Group Testing Algorithms", arXiv:2412.00466
   (v1), https://arxiv.org/abs/2412.00466. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Data.Fintype.Card
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Definitions, Decoders, and PAC Equivalence for Non-Adaptive Group Testing

Core definitions and foundational properties for the PAC-learning formulation of non-adaptive
boolean group testing (`arXiv:2412.00466v1`):

- `orIndicator`: `k`-disjunctive OR-ing hypothesis evaluated on a binary test vector.
- `pacError`: probability of prediction disagreement on an unseen test vector under a test
  distribution `D`.
- `bernoulliTestMatrix`: i.i.d. `Bernoulli(p)` random `m × n` pooling matrix on `Fin m → V → Bool`.
- `testOutcomes`: boolean group test outcome vector `y_i = ⋁_{j ∈ K} A_{ij}`.
- `comaEstimate`, `cbpTestMatrix`, `cbpEstimate`, `ddEstimate`: the Column Matching (CoMa),
  Combinatorial Basis Pursuit (CBP), and Definite Defectives (DD) decoders, together with their
  structural error-type inclusions (`K ⊆ comaEstimate`, `cbpEstimate = comaEstimate`,
  `ddEstimate ⊆ K`) and error counts `hiddenNonDefectives` (`G`) and `unidentifiedDefectives` (`D`).
- `pacError_eq_zero_iff_of_iIndepFun` and `pacError_eq_zero_iff_of_bernoulliProdMeasure`: exact
  recovery equivalence when all entry marginals lie strictly in `(0, 1)` and are independent.

## Main declarations

* `Papers.«arxiv-2412.00466».orIndicator`
* `Papers.«arxiv-2412.00466».pacError`
* `Papers.«arxiv-2412.00466».bernoulliTestMatrix`
* `Papers.«arxiv-2412.00466».testOutcomes`
* `Papers.«arxiv-2412.00466».comaEstimate`, `Papers.«arxiv-2412.00466».subset_comaEstimate`
* `Papers.«arxiv-2412.00466».cbpTestMatrix`, `Papers.«arxiv-2412.00466».cbpEstimate`,
  `Papers.«arxiv-2412.00466».cbpEstimate_eq_comaEstimate`
* `Papers.«arxiv-2412.00466».ddEstimate`, `Papers.«arxiv-2412.00466».ddEstimate_subset`
* `Papers.«arxiv-2412.00466».hiddenNonDefectives`,
  `Papers.«arxiv-2412.00466».unidentifiedDefectives`
* `Papers.«arxiv-2412.00466».pacError_eq_zero_iff_of_iIndepFun`,
  `Papers.«arxiv-2412.00466».pacError_eq_zero_iff_of_bernoulliProdMeasure`

## Source correspondence

* Section I–II (`\label{sec:Function Learning View of Group Testing}`,
  `\label{eq:err_defn_gt}`): `orIndicator`, `pacError`.
* Lemma 1 (`\label{lem:defective_set_learnt_function_equivalence}`, lines 256–259):
  `pacError_eq_zero_iff_of_iIndepFun`, `pacError_eq_zero_iff_of_bernoulliProdMeasure`.
* Section III–IV (`\label{sec:The CoMa Algorithm}`, `\label{sec:The CBP Algorithm}`,
  `\label{sec:The DD Algorithm}`): `comaEstimate`, `cbpTestMatrix`, `cbpEstimate`,
  `ddEstimate`, `hiddenNonDefectives`, `unidentifiedDefectives`.

## Formalization notes

Lemma 1 holds for arbitrary subsets `Khat, K ⊆ V`, generalizing the paper's `|Khat| = |K| = k < n`
restriction.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_00466

/-! ### 1. Disjunctive Hypotheses and PAC Error -/

section PacModel

/-- The disjunctive OR-ing hypothesis `x(a) = ⋁_{j ∈ K} a_j` associated with a defective set
`K : Finset V` evaluated on a binary test row `a : V → Bool`. -/
def orIndicator {V : Type*} (K : Finset V) (a : V → Bool) : Bool :=
  decide (∃ j ∈ K, a j = true)

theorem orIndicator_def {V : Type*} (K : Finset V) (a : V → Bool) :
    orIndicator K a = decide (∃ j ∈ K, a j = true) := by rfl

@[simp]
theorem orIndicator_eq_true_iff {V : Type*} (K : Finset V) (a : V → Bool) :
    orIndicator K a = true ↔ ∃ j ∈ K, a j = true := by
  simp [orIndicator_def]

@[simp]
theorem orIndicator_eq_false_iff {V : Type*} (K : Finset V) (a : V → Bool) :
    orIndicator K a = false ↔ ∀ j ∈ K, a j = false := by
  simp [orIndicator_def]

@[simp]
theorem orIndicator_empty {V : Type*} (a : V → Bool) :
    orIndicator (∅ : Finset V) a = false := by
  simp

@[simp]
theorem orIndicator_singleton {V : Type*} (j : V) (a : V → Bool) :
    orIndicator {j} a = a j := by
  cases h : a j <;> simp [h]

theorem orIndicator_mono {V : Type*} {K₁ K₂ : Finset V} (hK : K₁ ⊆ K₂) (a : V → Bool)
    (ha : orIndicator K₁ a = true) : orIndicator K₂ a = true := by
  rcases (orIndicator_eq_true_iff K₁ a).mp ha with ⟨j, hj, haj⟩
  exact (orIndicator_eq_true_iff K₂ a).mpr ⟨j, hK hj, haj⟩

/-- The PAC prediction error `e(Khat, K) = P_{a ~ D}(x_{Khat}(a) ≠ x_K(a))`. -/
noncomputable def pacError {V : Type*} (D : Measure (V → Bool)) (Khat K : Finset V) : ℝ :=
  D.real {a : V → Bool | orIndicator Khat a ≠ orIndicator K a}

theorem pacError_def {V : Type*} (D : Measure (V → Bool)) (Khat K : Finset V) :
    pacError D Khat K = D.real {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} := by rfl

theorem pacError_nonneg {V : Type*} (D : Measure (V → Bool)) (Khat K : Finset V) :
    0 ≤ pacError D Khat K := by
  rw [pacError_def]
  exact measureReal_nonneg

theorem pacError_le_one {V : Type*} (D : Measure (V → Bool)) [IsProbabilityMeasure D]
    (Khat K : Finset V) :
    pacError D Khat K ≤ 1 := by
  rw [pacError_def]
  exact measureReal_le_one

@[simp]
theorem pacError_self {V : Type*} (D : Measure (V → Bool)) (K : Finset V) :
    pacError D K K = 0 := by
  simp [pacError_def]

theorem pacError_symm {V : Type*} (D : Measure (V → Bool)) (Khat K : Finset V) :
    pacError D Khat K = pacError D K Khat := by
  simp only [pacError_def, ne_comm]

theorem measurableSet_orIndicator_ne {V : Type*} [Finite V] (Khat K : Finset V) :
    MeasurableSet {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} := by
  have hpi : (MeasurableSpace.pi : MeasurableSpace (V → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  rw [hpi]
  trivial

end PacModel

/-! ### 2. Lemma 1: Exact Recovery Equivalence in the PAC Model -/

section ExactEquivalence

private lemma singleton_pos_of_iIndepFun {V : Type*} [Finite V] {D : Measure (V → Bool)}
    [IsProbabilityMeasure D] (hind : iIndepFun (fun j (a : V → Bool) ↦ a j) D)
    (hmarg : ∀ j : V, 0 < D.real {a : V → Bool | a j = true} ∧
      D.real {a : V → Bool | a j = true} < 1)
    (a₀ : V → Bool) :
    0 < D.real {a : V → Bool | a = a₀} := by
  let _ : Fintype V := Fintype.ofFinite V
  have heq : {a : V → Bool | a = a₀} =
      ⋂ j ∈ (Finset.univ : Finset V), (fun a : V → Bool ↦ a j) ⁻¹' {a₀ j} := by
    ext a
    simp [funext_iff]
  have hmeas_j : ∀ j ∈ (Finset.univ : Finset V),
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (fun a : V → Bool ↦ a j)]
        ((fun a : V → Bool ↦ a j) ⁻¹' {a₀ j}) := fun j _ ↦
    ⟨{a₀ j}, measurableSet_singleton (a₀ j), rfl⟩
  have hprod : D {a : V → Bool | a = a₀} =
      ∏ j : V, D ((fun a : V → Bool ↦ a j) ⁻¹' {a₀ j}) := by
    rw [heq]
    exact hind.meas_biInter hmeas_j
  have hreal_prod : D.real {a : V → Bool | a = a₀} =
      ∏ j : V, D.real {a : V → Bool | a j = a₀ j} := by
    rw [measureReal_def, hprod, ENNReal.toReal_prod]
    rfl
  rw [hreal_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  rcases hmarg j with ⟨hpos, hlt⟩
  cases h : a₀ j
  · have hcompl : {a : V → Bool | a j = false} = {a : V → Bool | a j = true}ᶜ := by
      ext a
      simp
    have hmtrue : MeasurableSet {a : V → Bool | a j = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply j)
    rw [hcompl, measureReal_compl hmtrue, probReal_univ]
    linarith
  · exact hpos

/-- **Lemma 1** (`\label{lem:defective_set_learnt_function_equivalence}`): if test row entries
`a_j` are independent under `D` with `P_D(a_j = 1) ∈ (0, 1)` for every `j : V`, then an
estimated defective set `Khat : Finset V` coincides with `K : Finset V` if and only if
`pacError D Khat K = 0`. Stated for arbitrary subsets `Khat, K ⊆ V` (generalizing the
equal-cardinality case `#Khat = #K < #V`). -/
theorem pacError_eq_zero_iff_of_iIndepFun {V : Type*} [Finite V] {D : Measure (V → Bool)}
    [IsProbabilityMeasure D]
    (hind : iIndepFun (fun j (a : V → Bool) ↦ a j) D)
    (hmarg : ∀ j : V, 0 < D.real {a : V → Bool | a j = true} ∧
      D.real {a : V → Bool | a j = true} < 1)
    (Khat K : Finset V) :
    pacError D Khat K = 0 ↔ Khat = K := by
  classical
  constructor
  · intro herr
    by_contra hne
    have hdiff : ∃ a₀ : V → Bool, orIndicator Khat a₀ ≠ orIndicator K a₀ := by
      by_cases h1 : (Khat \ K).Nonempty
      · refine ⟨fun j ↦ decide (j ∈ Khat \ K), ?_⟩
        rcases h1 with ⟨j₀, hj₀⟩
        have htrue : orIndicator Khat (fun j ↦ decide (j ∈ Khat \ K)) = true :=
          (orIndicator_eq_true_iff _ _).mpr ⟨j₀, (Finset.mem_sdiff.mp hj₀).1, by simp [hj₀]⟩
        have hfalse : orIndicator K (fun j ↦ decide (j ∈ Khat \ K)) = false :=
          (orIndicator_eq_false_iff _ _).mpr fun j hj ↦ by
            simp [Finset.mem_sdiff, hj]
        rw [htrue, hfalse]
        decide
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1
        have h2 : (K \ Khat).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hne (Finset.Subset.antisymm h1 hempty)
        refine ⟨fun j ↦ decide (j ∈ K \ Khat), ?_⟩
        rcases h2 with ⟨j₀, hj₀⟩
        have htrue : orIndicator K (fun j ↦ decide (j ∈ K \ Khat)) = true :=
          (orIndicator_eq_true_iff _ _).mpr ⟨j₀, (Finset.mem_sdiff.mp hj₀).1, by simp [hj₀]⟩
        have hfalse : orIndicator Khat (fun j ↦ decide (j ∈ K \ Khat)) = false :=
          (orIndicator_eq_false_iff _ _).mpr fun j hj ↦ by
            simp [Finset.mem_sdiff, hj]
        rw [htrue, hfalse]
        decide
    rcases hdiff with ⟨a₀, ha₀⟩
    have hsub : ({a₀} : Set (V → Bool)) ⊆
        {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} := by
      intro a ha
      rwa [Set.mem_singleton_iff.mp ha]
    have hpos : 0 < D.real {a₀} := singleton_pos_of_iIndepFun hind hmarg a₀
    have hle : D.real {a₀} ≤ pacError D Khat K := by
      rw [pacError_def]
      exact measureReal_mono hsub
    linarith
  · rintro rfl
    exact pacError_self D Khat

/-- Specialization of Lemma 1 to a heterogeneous independent Bernoulli product distribution
`bernoulliProdMeasure p` with `0 < p j < 1` for every `j : V`. -/
theorem pacError_eq_zero_iff_of_bernoulliProdMeasure {V : Type*} [Finite V]
    {p : V → unitInterval} (hp : ∀ j : V, 0 < (p j : ℝ) ∧ (p j : ℝ) < 1)
    (Khat K : Finset V) :
    pacError (bernoulliProdMeasure p) Khat K = 0 ↔ Khat = K := by
  refine pacError_eq_zero_iff_of_iIndepFun (iIndepFun_eval_bernoulliProdMeasure p) ?_ Khat K
  intro j
  rw [bernoulliProdMeasure_real_eval_true]
  exact hp j

/-- Specialization of Lemma 1 to the homogeneous i.i.d. `Bernoulli(p)` distribution
`bernoulliHomMeasure V p` with `p ∈ (0, 1)`. -/
theorem pacError_eq_zero_iff_of_bernoulliHomMeasure {V : Type*} [Finite V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (Khat K : Finset V) :
    pacError (bernoulliHomMeasure V p) Khat K = 0 ↔ Khat = K := by
  rw [bernoulliHomMeasure_def]
  exact pacError_eq_zero_iff_of_bernoulliProdMeasure (fun _ ↦ ⟨hp0, hp1⟩) Khat K

end ExactEquivalence

/-! ### 3. Random Test Matrices and Group Testing Decoders (CoMa, CBP, DD) -/

section Decoders

/-- Measurable equivalence currying `(Fin m × V → Bool)` into `(Fin m → V → Bool)`. -/
def testMatrixCurryEquiv (m : ℕ) (V : Type*) : (Fin m × V → Bool) ≃ᵐ (Fin m → V → Bool) :=
  MeasurableEquiv.curry (Fin m) V Bool

@[simp]
theorem testMatrixCurryEquiv_apply {m : ℕ} {V : Type*} (ω : Fin m × V → Bool)
    (i : Fin m) (j : V) :
    testMatrixCurryEquiv m V ω i j = ω (i, j) := by rfl

@[simp]
theorem testMatrixCurryEquiv_symm_apply {m : ℕ} {V : Type*} (A : Fin m → V → Bool)
    (p : Fin m × V) :
    (testMatrixCurryEquiv m V).symm A p = A p.1 p.2 := by rfl

/-- The distribution of an `m × V` i.i.d. `Bernoulli(p)` test matrix on `Fin m → V → Bool`. -/
noncomputable def bernoulliTestMatrix (m : ℕ) (V : Type*) (p : unitInterval) :
    Measure (Fin m → V → Bool) :=
  (bernoulliHomMeasure (Fin m × V) p).map (testMatrixCurryEquiv m V)

theorem bernoulliTestMatrix_def (m : ℕ) (V : Type*) (p : unitInterval) :
    bernoulliTestMatrix m V p =
      (bernoulliHomMeasure (Fin m × V) p).map (testMatrixCurryEquiv m V) := by rfl

instance instIsProbabilityMeasureBernoulliTestMatrix (m : ℕ) (V : Type*) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliTestMatrix m V p) := by
  rw [bernoulliTestMatrix_def]
  infer_instance

theorem bernoulliTestMatrix_eq_pi (m : ℕ) (V : Type*) (p : unitInterval) :
    bernoulliTestMatrix m V p = Measure.pi (fun _ : Fin m ↦ bernoulliHomMeasure V p) := by
  rw [bernoulliTestMatrix_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    testMatrixCurryEquiv]
  change (Measure.infinitePi fun q : Fin m × V ↦ bernoulliMeasure true false p).map
      (MeasurableEquiv.curry (Fin m) V Bool) =
    Measure.pi (fun _ : Fin m ↦ bernoulliProdMeasure (fun _ : V ↦ p))
  rw [Measure.infinitePi_map_curry (μ := fun (_ : Fin m) (_ : V) ↦ bernoulliMeasure true false p),
    Measure.infinitePi_eq_pi]
  rfl

/-- Group test outcome vector `y_i = ⋁_{j ∈ K} A_{ij}` for test matrix `A : Fin m → V → Bool`
and defective set `K : Finset V`. -/
def testOutcomes {V : Type*} (m : ℕ) (K : Finset V) (A : Fin m → V → Bool) : Fin m → Bool :=
  fun i ↦ orIndicator K (A i)

@[simp]
theorem testOutcomes_apply {V : Type*} (m : ℕ) (K : Finset V) (A : Fin m → V → Bool)
    (i : Fin m) :
    testOutcomes m K A i = orIndicator K (A i) := by rfl

/-- The **Column Matching (CoMa / COMP)** decoder: declares item `j` defective iff for every
negative test (`y i = false`), item `j` does not participate (`A i j = false`). -/
def comaEstimate {m : ℕ} {V : Type*} [Fintype V] (A : Fin m → V → Bool)
    (y : Fin m → Bool) : Finset V :=
  Finset.univ.filter fun j ↦ ∀ i : Fin m, y i = false → A i j = false

@[simp]
theorem mem_comaEstimate_iff {m : ℕ} {V : Type*} [Fintype V] (A : Fin m → V → Bool)
    (y : Fin m → Bool) (j : V) :
    j ∈ comaEstimate A y ↔ ∀ i : Fin m, y i = false → A i j = false := by
  simp [comaEstimate]

/-- CoMa never produces false negatives: every true defective `j ∈ K` belongs to
`comaEstimate A (testOutcomes m K A)`. -/
theorem subset_comaEstimate {m : ℕ} {V : Type*} [Fintype V] (K : Finset V)
    (A : Fin m → V → Bool) :
    K ⊆ comaEstimate A (testOutcomes m K A) := by
  intro j hj
  rw [mem_comaEstimate_iff]
  intro i hy
  rw [testOutcomes_apply, orIndicator_eq_false_iff] at hy
  exact hy j hj

/-- Characterization of non-defective items hidden in CoMa's output. -/
theorem mem_comaEstimate_sdiff_iff {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (A : Fin m → V → Bool) (j : V) :
    j ∈ comaEstimate A (testOutcomes m K A) \ K ↔
      j ∉ K ∧ ∀ i : Fin m, (∃ u ∈ K, A i u = true) ∨ A i j = false := by
  rw [Finset.mem_sdiff, mem_comaEstimate_iff, and_comm]
  simp only [testOutcomes_apply, orIndicator_eq_false_iff]
  constructor
  · rintro ⟨hjK, h⟩
    refine ⟨hjK, fun i ↦ ?_⟩
    by_cases hy : ∀ u ∈ K, A i u = false
    · exact Or.inr (h i hy)
    · push Not at hy
      rcases hy with ⟨u, huK, hau⟩
      exact Or.inl ⟨u, huK, Bool.eq_true_of_not_eq_false hau⟩
  · rintro ⟨hjK, h⟩
    refine ⟨hjK, fun i hy ↦ ?_⟩
    rcases h i with ⟨u, huK, hau⟩ | hA
    · have hfalse := hy u huK
      rw [hau] at hfalse
      cases hfalse
    · exact hA

/-- The binary pooling matrix induced by an `s`-length with-replacement test design
`tau : Fin m → Fin s → V`: entry `(i, j)` is `true` iff item `j` is picked in row `i`. -/
def cbpTestMatrix {m s : ℕ} {V : Type*} [DecidableEq V] (tau : Fin m → Fin s → V) :
    Fin m → V → Bool :=
  fun i j ↦ decide (∃ l : Fin s, tau i l = j)

@[simp]
theorem cbpTestMatrix_apply {m s : ℕ} {V : Type*} [DecidableEq V] (tau : Fin m → Fin s → V)
    (i : Fin m) (j : V) :
    cbpTestMatrix tau i j = decide (∃ l : Fin s, tau i l = j) := by rfl

/-- The **Combinatorial Basis Pursuit (CBP / CoCo)** decoder: eliminates all items appearing in any
negative-outcome test `y i = false` and declares the remaining items defective. -/
noncomputable def cbpEstimate {m s : ℕ} {V : Type*} [Fintype V] (tau : Fin m → Fin s → V)
    (y : Fin m → Bool) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ ∀ i : Fin m, y i = false → ∀ l : Fin s, tau i l ≠ j

@[simp]
theorem mem_cbpEstimate_iff {m s : ℕ} {V : Type*} [Fintype V] (tau : Fin m → Fin s → V)
    (y : Fin m → Bool) (j : V) :
    j ∈ cbpEstimate tau y ↔ ∀ i : Fin m, y i = false → ∀ l : Fin s, tau i l ≠ j := by
  classical
  simp [cbpEstimate]

/-- Equivalence of CBP and CoMa decoders on the `s`-length pooling matrix `cbpTestMatrix tau`. -/
theorem cbpEstimate_eq_comaEstimate {m s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tau : Fin m → Fin s → V) (y : Fin m → Bool) :
    cbpEstimate tau y = comaEstimate (cbpTestMatrix tau) y := by
  ext j
  simp [mem_cbpEstimate_iff, mem_comaEstimate_iff, cbpTestMatrix_apply]

/-- CBP never produces false negatives on true outcomes `testOutcomes m K (cbpTestMatrix tau)`. -/
theorem subset_cbpEstimate {m s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (tau : Fin m → Fin s → V) :
    K ⊆ cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) := by
  rw [cbpEstimate_eq_comaEstimate]
  exact subset_comaEstimate K (cbpTestMatrix tau)

/-- The **Definite Defectives (DD)** decoder: first forms the Probable Defective Set (PDS) via
`comaEstimate A y`, then declares `j ∈ PDS` a definite defective iff `j` is the unique item of
the PDS participating in at least one positive test `y i = true`. -/
noncomputable def ddEstimate {m : ℕ} {V : Type*} [Fintype V] (A : Fin m → V → Bool)
    (y : Fin m → Bool) : Finset V := by
  classical
  let pds := comaEstimate A y
  exact pds.filter fun j ↦
    ∃ i : Fin m, y i = true ∧ A i j = true ∧ ∀ j' ∈ pds, j' ≠ j → A i j' = false

theorem mem_ddEstimate_iff {m : ℕ} {V : Type*} [Fintype V] (A : Fin m → V → Bool)
    (y : Fin m → Bool) (j : V) :
    j ∈ ddEstimate A y ↔
      j ∈ comaEstimate A y ∧
        ∃ i : Fin m, y i = true ∧ A i j = true ∧
          ∀ j' ∈ comaEstimate A y, j' ≠ j → A i j' = false := by
  classical
  simp [ddEstimate]

/-- DD never produces false positives: `ddEstimate A (testOutcomes m K A) ⊆ K`. -/
theorem ddEstimate_subset {m : ℕ} {V : Type*} [Fintype V] (K : Finset V)
    (A : Fin m → V → Bool) :
    ddEstimate A (testOutcomes m K A) ⊆ K := by
  intro j hj
  rw [mem_ddEstimate_iff] at hj
  rcases hj with ⟨_, i, hy, _, huniq⟩
  rw [testOutcomes_apply, orIndicator_eq_true_iff] at hy
  rcases hy with ⟨u, huK, hau⟩
  have hu_pds : u ∈ comaEstimate A (testOutcomes m K A) := subset_comaEstimate K A huK
  by_contra hjK
  have hne : u ≠ j := fun h ↦ hjK (h ▸ huK)
  have hfalse := huniq u hu_pds hne
  rw [hau] at hfalse
  cases hfalse

/-- Number `G` of hidden non-defectives output by CoMa (the Probable Defective Set excess). -/
def hiddenNonDefectives {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V)
    (A : Fin m → V → Bool) : ℕ :=
  (comaEstimate A (testOutcomes m K A) \ K).card

theorem hiddenNonDefectives_def {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V)
    (A : Fin m → V → Bool) :
    hiddenNonDefectives K A = (comaEstimate A (testOutcomes m K A) \ K).card := by rfl

theorem hiddenNonDefectives_le {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V)
    (A : Fin m → V → Bool) :
    hiddenNonDefectives K A ≤ Fintype.card V - K.card := by
  rw [hiddenNonDefectives_def]
  have hsub : comaEstimate A (testOutcomes m K A) \ K ⊆ Finset.univ \ K :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  calc
    (comaEstimate A (testOutcomes m K A) \ K).card
      ≤ (Finset.univ \ K).card := Finset.card_le_card hsub
    _ = Fintype.card V - K.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Number `D` of unidentified defectives missed by DD. -/
noncomputable def unidentifiedDefectives {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (A : Fin m → V → Bool) : ℕ :=
  (K \ ddEstimate A (testOutcomes m K A)).card

theorem unidentifiedDefectives_def {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V)
    (A : Fin m → V → Bool) :
    unidentifiedDefectives K A = (K \ ddEstimate A (testOutcomes m K A)).card := by rfl

theorem unidentifiedDefectives_le {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V)
    (A : Fin m → V → Bool) :
    unidentifiedDefectives K A ≤ K.card := by
  rw [unidentifiedDefectives_def]
  exact Finset.card_le_card Finset.sdiff_subset

end Decoders

end Papers.arxiv_2412_00466

end

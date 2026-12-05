module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ryner, Jan Kronqvist, Johan
   Karlsson, "A cutting plane algorithm for globally solving low dimensional k-means clustering
   problems", arXiv:2402.13595 (v1), https://arxiv.org/abs/2402.13595v1. Original paper
   copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13595.Formulation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Cutting-Plane Algorithm and Global Convergence for k-Means Clustering

This module formalizes the outer-approximation polyhedra, the initial bounding simplex, the linear
programming cutting-plane subproblem, the cutting-plane separation and optimality properties, the
global convergence theorem for smooth concave outer-approximation cutting planes and the global
$k$-means cutting-plane algorithm, and a concrete intended-domain benchmark and sign-convention
counterexample under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13595.outerPolytope`, `Papers.arxiv_2402_13595.onesMat`,
  `Papers.arxiv_2402_13595.simplexLowerBound`, `Papers.arxiv_2402_13595.simplexDiagBound`,
  `Papers.arxiv_2402_13595.boundingSimplex`,
  `Papers.arxiv_2402_13595.card_simplexConstraintIndex`,
  `Papers.arxiv_2402_13595.boundingSimplex_eq_outerPolytope`,
  `Papers.arxiv_2402_13595.projectedFeasibleSet_subset_boundingSimplex`,
  `Papers.arxiv_2402_13595.one_le_countPart_of_mem_boundingSimplex`,
  `Papers.arxiv_2402_13595.isCompact_boundingSimplex`,
  `Papers.arxiv_2402_13595.exists_localGradient_norm_bound_on_boundingSimplex`
- `Papers.arxiv_2402_13595.lpCutVal`, `Papers.arxiv_2402_13595.IsLpCutMinimizer`,
  `Papers.arxiv_2402_13595.exists_binary_isLpCutMinimizer`,
  `Papers.arxiv_2402_13595.SatisfiesGradientCut`,
  `Papers.arxiv_2402_13595.kMeansOptVal_le_of_isLpCutMinimizer`,
  `Papers.arxiv_2402_13595.not_satisfiesGradientCut_of_lt`,
  `Papers.arxiv_2402_13595.isGlobalOpt_of_satisfiesGradientCut_self`,
  `Papers.arxiv_2402_13595.isGlobalOpt_of_mem_projectedFeasibleSet`
- `Papers.arxiv_2402_13595.smoothConcave_step_gap_le`,
  `Papers.arxiv_2402_13595.tendsto_smoothConcave_gap_zero`,
  `Papers.arxiv_2402_13595.IsCuttingPlaneRun`, `Papers.arxiv_2402_13595.algPolytope`,
  `Papers.arxiv_2402_13595.algRelaxedSol`, `Papers.arxiv_2402_13595.algAssignSol`,
  `Papers.arxiv_2402_13595.algLowerBound`, `Papers.arxiv_2402_13595.algUpperBound`,
  `Papers.arxiv_2402_13595.algBestAssign`, `Papers.arxiv_2402_13595.tendsto_algGap_zero`,
  `Papers.arxiv_2402_13595.eventually_algBestAssign_optimal`,
  `Papers.arxiv_2402_13595.exists_algTermination_of_pos`
- `Papers.arxiv_2402_13595.benchmarkData`,
  `Papers.arxiv_2402_13595.benchmarkData_kMeansOptVal_eq_half`,
  `Papers.arxiv_2402_13595.erratum_unnegated_cut_sign_counterexample`

## Source correspondence

Formalizes `k-means.tex` (`arXiv:2402.13595v1`):
- Section 2.2, Eq. (8) and Eq. (9): `outerPolytope`, `onesMat`, `simplexLowerBound`,
  `simplexDiagBound`, `boundingSimplex`, `boundingSimplex_eq_outerPolytope`,
  `projectedFeasibleSet_subset_boundingSimplex`, `one_le_countPart_of_mem_boundingSimplex`,
  `isCompact_boundingSimplex`, `exists_localGradient_norm_bound_on_boundingSimplex`.
- Section 2.2, Eq. (11), summary properties (lines 295–302), and Section 3,
  Eq. (12): `lpCutVal`, `IsLpCutMinimizer`,
  `exists_binary_isLpCutMinimizer`, `SatisfiesGradientCut`,
  `kMeansOptVal_le_of_isLpCutMinimizer`, `not_satisfiesGradientCut_of_lt`,
  `isGlobalOpt_of_satisfiesGradientCut_self`, `isGlobalOpt_of_mem_projectedFeasibleSet`.
- Section 2.2, Algorithm 1, Section 1.4 (line 154), and Section 3,
  Theorem 3.1 (`\label{thm:convergence}`, Eqs. (12)–(14), lines 325–370):
  `smoothConcave_step_gap_le`, `tendsto_smoothConcave_gap_zero`, `IsCuttingPlaneRun`,
  `algPolytope`, `algRelaxedSol`, `algAssignSol`, `algLowerBound`, `algUpperBound`,
  `algBestAssign`, `isCuttingPlaneRun_alg`, `tendsto_algGap_zero`,
  `eventually_algBestAssign_optimal`, `exists_algTermination_of_pos`.

## Formalization Notes

In `arXiv:2402.13595v1`, Section 2.2 sets $A_{N+1} := \mathcal{D}_N$ and
$b_{N+1} := \min_{\Gamma \in \overline{\mathcal{A}}}
  \langle \mathcal{D}_N, \mathcal{X}\Gamma \rangle$
(Eq. (11)) for the half-space template $\langle A_r, Z \rangle \le b_r$ (Eq. (8b)), whereas
Section 3, Eq. (12) states the valid cut $\langle \nabla F_{Z_N}, Z - \hat{Z} \rangle \ge 0$,
which corresponds in $\le$-form to $(-\mathcal{D}_N, -b_{N+1})$. Theorem
`erratum_unnegated_cut_sign_counterexample` demonstrates on the concrete 1D 3-point, 2-cluster
instance `benchmarkData` that the un-negated inequality $\langle \mathcal{D}_0, Z \rangle \le b_1$
fails to cut off $Z_0 \notin \mathcal{F}$ and excludes feasible points of $\mathcal{F}$, whereas
Eq. (12) (`SatisfiesGradientCut`) contains $\mathcal{F}$ and strictly cuts off $Z_0$.
-/

@[expose] public section

namespace Papers.arxiv_2402_13595

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Outer-approximation polyhedra and the initial bounding simplex -/

section BoundingSimplex

/-- Polyhedral outer-approximation region $\{Z \mid \forall r, \langle A_r, Z \rangle \le b_r\}$
in the lifted space `Matrix (Fin (d + 1)) (Fin k) ℝ`. -/
def outerPolytope {d k : ℕ} {ι : Type*} (A : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) (b : ι → ℝ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | ∀ r : ι, frobInner (A r) Z ≤ b r}

lemma outerPolytope_def {d k : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) (b : ι → ℝ) :
    outerPolytope A b = {Z | ∀ r : ι, frobInner (A r) Z ≤ b r} := rfl

@[simp, grind =]
lemma mem_outerPolytope_iff {d k : ℕ} {ι : Type*} {A : ι → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {b : ι → ℝ} {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ outerPolytope A b ↔ ∀ r : ι, frobInner (A r) Z ≤ b r := Iff.rfl

/-- Every `outerPolytope A b` is convex. -/
theorem convex_outerPolytope {d k : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) (b : ι → ℝ) :
    Convex ℝ (outerPolytope A b) := by
  intro Z₁ h₁ Z₂ h₂ u v hu hv huv r
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right]
  calc
    u * frobInner (A r) Z₁ + v * frobInner (A r) Z₂
        ≤ u * b r + v * b r :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁ r) hu) (mul_le_mul_of_nonneg_left (h₂ r) hv)
    _ = b r := by rw [← add_mul, huv, one_mul]

/-- Every `outerPolytope A b` is closed. -/
theorem isClosed_outerPolytope {d k : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin (d + 1)) (Fin k) ℝ) (b : ι → ℝ) :
    IsClosed (outerPolytope A b) := by
  unfold outerPolytope
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun r ↦ isClosed_le (frobInnerCLM (A r)).continuous continuous_const

/-- All-ones matrix $\mathbf{1}_{m \times n} \in \mathbb{R}^{m \times n}$. -/
def onesMat (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma onesMat_def (m n : ℕ) : onesMat m n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
lemma onesMat_apply (m n : ℕ) (i : Fin m) (j : Fin n) : onesMat m n i j = 1 := rfl

/-- The Frobenius inner product with `onesMat m n` equals the sum of all entries. -/
theorem frobInner_onesMat_left {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (onesMat m n) Z = ∑ i : Fin m, ∑ j : Fin n, Z i j := by
  simp [frobInner_def]

/-- Coordinatewise lower bound $\min_{\Gamma \in \overline{\mathcal{A}}} (\mathcal{X}\Gamma)_{s,j}$
defining the coordinate facets of the initial bounding simplex. -/
noncomputable def simplexLowerBound {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ)
    (s : Fin (d + 1)) (j : Fin k) : ℝ :=
  sInf ((fun Γ ↦ (liftedData X * Γ) s j) '' relaxedAssignmentSet n k)

lemma simplexLowerBound_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ)
    (s : Fin (d + 1)) (j : Fin k) :
    simplexLowerBound X k s j =
      sInf ((fun Γ ↦ (liftedData X * Γ) s j) '' relaxedAssignmentSet n k) := rfl

/-- Diagonal hyperplane bound
$\max_{\Gamma \in \overline{\mathcal{A}}}
  \langle \mathbf{1}_{(d+1)\times k}, \mathcal{X}\Gamma \rangle$
defining the upper facet of the initial bounding simplex. -/
noncomputable def simplexDiagBound {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) : ℝ :=
  sSup ((fun Γ ↦ frobInner (onesMat (d + 1) k) (liftedData X * Γ)) '' relaxedAssignmentSet n k)

lemma simplexDiagBound_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    simplexDiagBound X k =
      sSup ((fun Γ ↦ frobInner (onesMat (d + 1) k) (liftedData X * Γ)) ''
        relaxedAssignmentSet n k) := rfl

/-- Initial bounding simplex in `Matrix (Fin (d + 1)) (Fin k) ℝ` cut out by entrywise lower bounds
and a single all-ones diagonal upper hyperplane. -/
def boundingSimplex {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  {Z | (∀ s j, simplexLowerBound X k s j ≤ Z s j) ∧
    frobInner (onesMat (d + 1) k) Z ≤ simplexDiagBound X k}

lemma boundingSimplex_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    boundingSimplex X k =
      {Z | (∀ s j, simplexLowerBound X k s j ≤ Z s j) ∧
        frobInner (onesMat (d + 1) k) Z ≤ simplexDiagBound X k} := rfl

@[simp, grind =]
lemma mem_boundingSimplex_iff {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ boundingSimplex X k ↔
      (∀ s j, simplexLowerBound X k s j ≤ Z s j) ∧
        frobInner (onesMat (d + 1) k) Z ≤ simplexDiagBound X k := Iff.rfl

/-- Normal matrices for the `1 + (d + 1) * k` half-space constraints of `boundingSimplex X k`. -/
def simplexConstraintMat (d k : ℕ) :
    Unit ⊕ (Fin (d + 1) × Fin k) → Matrix (Fin (d + 1)) (Fin k) ℝ
  | Sum.inl () => onesMat (d + 1) k
  | Sum.inr (s, j) => Matrix.of fun s' j' ↦ if s' = s ∧ j' = j then -1 else 0

/-- Right-hand-side scalars for the `1 + (d + 1) * k` half-space constraints of
`boundingSimplex X k`. -/
noncomputable def simplexConstraintRhs {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Unit ⊕ (Fin (d + 1) × Fin k) → ℝ
  | Sum.inl () => simplexDiagBound X k
  | Sum.inr (s, j) => -simplexLowerBound X k s j

/-- The index type `Unit ⊕ (Fin (d + 1) × Fin k)` of the initial simplex constraints has
cardinality `1 + (d + 1) * k`. -/
theorem card_simplexConstraintIndex (d k : ℕ) :
    Fintype.card (Unit ⊕ (Fin (d + 1) × Fin k)) = 1 + (d + 1) * k := by
  simp

private lemma frobInner_simplexConstraintMat_inr {d k : ℕ}
    (s : Fin (d + 1)) (j : Fin k) (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    frobInner (simplexConstraintMat d k (Sum.inr (s, j))) Z = -Z s j := by
  rw [frobInner_def]
  have hrow (s' : Fin (d + 1)) :
      (∑ j' : Fin k, simplexConstraintMat d k (Sum.inr (s, j)) s' j' * Z s' j') =
        if s' = s then -Z s j else 0 := by
    by_cases hs : s' = s
    · subst hs; simp [simplexConstraintMat]
    · simp [simplexConstraintMat, hs]
  simp_rw [hrow]
  simp

/-- `boundingSimplex X k` expressed as an `outerPolytope` over `1 + (d + 1) * k` half-spaces. -/
theorem boundingSimplex_eq_outerPolytope {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    boundingSimplex X k =
      outerPolytope (simplexConstraintMat d k) (simplexConstraintRhs X k) := by
  ext Z
  rw [mem_boundingSimplex_iff, mem_outerPolytope_iff]
  constructor
  · rintro ⟨hlo, hhi⟩ (⟨⟩ | ⟨s, j⟩)
    · exact hhi
    · rw [frobInner_simplexConstraintMat_inr, simplexConstraintRhs, neg_le_neg_iff]
      exact hlo s j
  · intro h
    refine ⟨fun s j ↦ ?_, h (Sum.inl ())⟩
    have hsj := h (Sum.inr (s, j))
    rwa [frobInner_simplexConstraintMat_inr, simplexConstraintRhs, neg_le_neg_iff] at hsj

/-- `boundingSimplex X k` is convex. -/
theorem convex_boundingSimplex {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Convex ℝ (boundingSimplex X k) := by
  rw [boundingSimplex_eq_outerPolytope]
  exact convex_outerPolytope _ _

/-- `boundingSimplex X k` is closed. -/
theorem isClosed_boundingSimplex {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    IsClosed (boundingSimplex X k) := by
  rw [boundingSimplex_eq_outerPolytope]
  exact isClosed_outerPolytope _ _

/-- `projectedFeasibleSet X k` is contained in `boundingSimplex X k`. -/
theorem projectedFeasibleSet_subset_boundingSimplex {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    projectedFeasibleSet X k ⊆ boundingSimplex X k := by
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hcomp := isCompact_relaxedAssignmentSet n k
  refine ⟨fun s j ↦ ?_, ?_⟩
  · have hcont : Continuous (fun Γ' : Matrix (Fin n) (Fin k) ℝ ↦ (liftedData X * Γ') s j) := by
      simp only [Matrix.mul_apply]; fun_prop
    exact csInf_le (hcomp.image hcont).bddBelow ⟨Γ, hΓ, rfl⟩
  · have hcont : Continuous (fun Γ' : Matrix (Fin n) (Fin k) ℝ ↦
        frobInner (onesMat (d + 1) k) (liftedData X * Γ')) := by
      have heq : (fun Γ' : Matrix (Fin n) (Fin k) ℝ ↦
          frobInner (onesMat (d + 1) k) (liftedData X * Γ')) =
          (frobInnerCLM (onesMat (d + 1) k)) ∘ (fun Γ' ↦ liftedData X * Γ') := rfl
      rw [heq]
      exact (frobInnerCLM _).continuous.comp
        (continuous_matrix fun s j ↦ by simp only [Matrix.mul_apply]; fun_prop)
    exact le_csSup (hcomp.image hcont).bddAbove ⟨Γ, hΓ, rfl⟩

/-- When `1 ≤ k` and `k ≤ n`, `boundingSimplex X k` is nonempty. -/
theorem nonempty_boundingSimplex {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) : (boundingSimplex X k).Nonempty :=
  (nonempty_projectedFeasibleSet X hk hkn).mono (projectedFeasibleSet_subset_boundingSimplex X)

/-- When `1 ≤ k` and `k ≤ n`, the count-row lower bound `simplexLowerBound X k (Fin.last d) j` is
at least `1`. -/
theorem one_le_simplexLowerBound_last {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin k) :
    1 ≤ simplexLowerBound X k (Fin.last d) j := by
  refine le_csInf ((nonempty_relaxedAssignmentSet hk hkn).image _) ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  simpa using (mem_relaxedAssignmentSet_iff.mp hΓ).2.2 j

/-- Every point `Z ∈ boundingSimplex X k` (`1 ≤ k ≤ n`) satisfies `1 ≤ countPart Z j` on every
column `j`. -/
theorem one_le_countPart_of_mem_boundingSimplex {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {Z : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : Z ∈ boundingSimplex X k) (j : Fin k) :
    1 ≤ countPart Z j := by
  rw [countPart_apply]
  exact (one_le_simplexLowerBound_last X hk hkn j).trans (hZ.1 (Fin.last d) j)

/-- Every point `Z ∈ boundingSimplex X k` (`1 ≤ k ≤ n`) has strictly positive cluster weights
`0 < countPart Z j`. -/
theorem countPart_pos_of_mem_boundingSimplex {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {Z : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : Z ∈ boundingSimplex X k) (j : Fin k) :
    0 < countPart Z j :=
  zero_lt_one.trans_le (one_le_countPart_of_mem_boundingSimplex hk hkn hZ j)

/-- Explicit entrywise upper bound on `boundingSimplex X k`: since every entry is bounded below by
`simplexLowerBound` and the sum of all entries is at most `simplexDiagBound`, each entry `Z s j` is
bounded above. -/
theorem entry_le_on_boundingSimplex {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ boundingSimplex X k)
    (s : Fin (d + 1)) (j : Fin k) :
    Z s j ≤ simplexDiagBound X k -
      (∑ s' : Fin (d + 1), ∑ j' : Fin k, simplexLowerBound X k s' j') +
        simplexLowerBound X k s j := by
  have hsum_le :
      (∑ s' : Fin (d + 1), ∑ j' : Fin k, simplexLowerBound X k s' j') +
        (Z s j - simplexLowerBound X k s j) ≤
      ∑ s' : Fin (d + 1), ∑ j' : Fin k, Z s' j' := by
    have hdiff_nonneg (p : Fin (d + 1) × Fin k) :
        0 ≤ Z p.1 p.2 - simplexLowerBound X k p.1 p.2 :=
      sub_nonneg.mpr (hZ.1 p.1 p.2)
    have hsingle :
        Z s j - simplexLowerBound X k s j ≤
          ∑ p : Fin (d + 1) × Fin k, (Z p.1 p.2 - simplexLowerBound X k p.1 p.2) :=
      Finset.single_le_sum (f := fun p : Fin (d + 1) × Fin k ↦
        Z p.1 p.2 - simplexLowerBound X k p.1 p.2)
        (fun p _ ↦ hdiff_nonneg p) (Finset.mem_univ (s, j))
    rw [Fintype.sum_prod_type] at hsingle
    simp only [Finset.sum_sub_distrib] at hsingle
    linarith
  have hdiag : ∑ s' : Fin (d + 1), ∑ j' : Fin k, Z s' j' ≤ simplexDiagBound X k := by
    simpa [frobInner_onesMat_left] using hZ.2
  linarith

/-- `boundingSimplex X k` is compact. -/
theorem isCompact_boundingSimplex {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    IsCompact (boundingSimplex X k) := by
  let lo : Fin (d + 1) → Fin k → ℝ := fun s j ↦ simplexLowerBound X k s j
  let hi : Fin (d + 1) → Fin k → ℝ := fun s j ↦
    simplexDiagBound X k -
      (∑ s' : Fin (d + 1), ∑ j' : Fin k, simplexLowerBound X k s' j') +
        simplexLowerBound X k s j
  let boxPi : Set (Fin (d + 1) → Fin k → ℝ) :=
    Set.pi Set.univ fun s ↦ Set.pi Set.univ fun j ↦ Set.Icc (lo s j) (hi s j)
  have hboxPi : IsCompact boxPi :=
    isCompact_univ_pi fun s ↦ isCompact_univ_pi fun j ↦ isCompact_Icc
  have hcont : Continuous
      (Matrix.of : (Fin (d + 1) → Fin k → ℝ) → Matrix (Fin (d + 1)) (Fin k) ℝ) :=
    continuous_matrix fun s j ↦ (continuous_apply j).comp (continuous_apply s)
  refine IsCompact.of_isClosed_subset (hboxPi.image hcont) (isClosed_boundingSimplex X k) ?_
  intro Z hZ
  exact ⟨fun s j ↦ Z s j, fun s _ j _ ↦ ⟨hZ.1 s j, entry_le_on_boundingSimplex hZ s j⟩, rfl⟩

/-- `boundingSimplex X k` is bounded in the Frobenius norm topology. -/
theorem isBounded_boundingSimplex {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Bornology.IsBounded (boundingSimplex X k) :=
  (isCompact_boundingSimplex X k).isBounded

/-- On `boundingSimplex X k` (`1 ≤ k ≤ n`), `frobNorm ∘ localGradient` is continuous, bounded, and
attains its supremum `sSup ((fun Z ↦ frobNorm (localGradient Z)) '' boundingSimplex X k)`. -/
theorem exists_localGradient_norm_bound_on_boundingSimplex {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ Zmax ∈ boundingSimplex X k,
      IsMaxOn (fun Z ↦ frobNorm (localGradient Z)) (boundingSimplex X k) Zmax ∧
      0 ≤ frobNorm (localGradient Zmax) ∧
      frobNorm (localGradient Zmax) =
        sSup ((fun Z ↦ frobNorm (localGradient Z)) '' boundingSimplex X k) ∧
      ∀ Z ∈ boundingSimplex X k,
        frobNorm (localGradient Z) ≤
          sSup ((fun Z ↦ frobNorm (localGradient Z)) '' boundingSimplex X k) := by
  have hcont_norm : ContinuousOn (fun Z : Matrix (Fin (d + 1)) (Fin k) ℝ ↦
      frobNorm (localGradient Z)) (boundingSimplex X k) := by
    have hsub : boundingSimplex X k ⊆ {Z | ∀ j, 0 < countPart Z j} :=
      fun Z hZ j ↦ countPart_pos_of_mem_boundingSimplex hk hkn hZ j
    have hnorm_eq : (fun Z : Matrix (Fin (d + 1)) (Fin k) ℝ ↦ frobNorm (localGradient Z)) =
        fun Z ↦ ‖localGradient Z‖ := by
      ext Z; exact (norm_matrix_eq_frobNorm _).symm
    rw [hnorm_eq]
    exact continuous_norm.comp_continuousOn (continuousOn_localGradient.mono hsub)
  obtain ⟨Zmax, hZmax_mem, hZmax_max⟩ :=
    (isCompact_boundingSimplex X k).exists_isMaxOn (nonempty_boundingSimplex X hk hkn) hcont_norm
  have hsSup : frobNorm (localGradient Zmax) =
      sSup ((fun Z ↦ frobNorm (localGradient Z)) '' boundingSimplex X k) := by
    symm
    refine IsGreatest.csSup_eq ⟨⟨Zmax, hZmax_mem, rfl⟩, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    exact hZmax_max hZ
  exact ⟨Zmax, hZmax_mem, hZmax_max, frobNorm_nonneg _, hsSup,
    fun Z hZ ↦ hsSup ▸ hZmax_max hZ⟩

end BoundingSimplex

/-! ### Linear-programming cutting-plane subproblem and separation/optimality properties -/

section CuttingPlaneSubproblem

/-- Optimal value $\min_{\Gamma \in \overline{\mathcal{A}}} \langle D, \mathcal{X}\Gamma \rangle$
of the linear-programming cutting-plane subproblem for normal matrix `D`. -/
noncomputable def lpCutVal {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) : ℝ :=
  sInf ((fun Γ ↦ frobInner D (liftedData X * Γ)) '' relaxedAssignmentSet n k)

lemma lpCutVal_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    lpCutVal X k D =
      sInf ((fun Γ ↦ frobInner D (liftedData X * Γ)) '' relaxedAssignmentSet n k) := rfl

/-- Predicate stating that `Γ` is a binary assignment matrix minimizing
`Γ' ↦ frobInner D (liftedData X * Γ')` over `relaxedAssignmentSet n k`. -/
def IsLpCutMinimizer {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Γ ∈ assignmentSet n k ∧
    IsMinOn (fun Γ' ↦ frobInner D (liftedData X * Γ')) (relaxedAssignmentSet n k) Γ

lemma isLpCutMinimizer_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ : Matrix (Fin n) (Fin k) ℝ) :
    IsLpCutMinimizer X D Γ =
      (Γ ∈ assignmentSet n k ∧
        IsMinOn (fun Γ' ↦ frobInner D (liftedData X * Γ')) (relaxedAssignmentSet n k) Γ) := rfl

@[simp, grind =]
lemma isLpCutMinimizer_iff {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {D : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    IsLpCutMinimizer X D Γ ↔
      Γ ∈ assignmentSet n k ∧
        IsMinOn (fun Γ' ↦ frobInner D (liftedData X * Γ')) (relaxedAssignmentSet n k) Γ := Iff.rfl

/-- Every `Γ` satisfying `IsLpCutMinimizer X D Γ` achieves the optimal value `lpCutVal X k D`. -/
theorem frobInner_eq_lpCutVal_of_isLpCutMinimizer {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {D : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : IsLpCutMinimizer X D Γ) :
    frobInner D (liftedData X * Γ) = lpCutVal X k D := by
  symm
  refine IsLeast.csInf_eq ⟨⟨Γ, assignmentSet_subset_relaxed hΓ.1, rfl⟩, ?_⟩
  rintro _ ⟨Γ', hΓ', rfl⟩
  exact hΓ.2 hΓ'

/-- When `1 ≤ k` and `k ≤ n`, total unimodularity guarantees a binary LP cut minimizer `Γ`
attaining `lpCutVal X k D`. -/
theorem exists_binary_isLpCutMinimizer {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    ∃ Γ : Matrix (Fin n) (Fin k) ℝ,
      IsLpCutMinimizer X D Γ ∧ frobInner D (liftedData X * Γ) = lpCutVal X k D := by
  obtain ⟨Γ, hΓ_bin, hmin_rel, -⟩ :=
    exists_min_frobInner_assignmentSet hk hkn ((liftedData X)ᵀ * D)
  have hmin_lifted :
      IsMinOn (fun Γ' ↦ frobInner D (liftedData X * Γ')) (relaxedAssignmentSet n k) Γ := by
    intro Γ' hΓ'
    simpa [frobInner_mul_right] using hmin_rel hΓ'
  have hCut : IsLpCutMinimizer X D Γ := ⟨hΓ_bin, hmin_lifted⟩
  exact ⟨Γ, hCut, frobInner_eq_lpCutVal_of_isLpCutMinimizer hCut⟩

/-- Gradient cutting-plane constraint
$\langle \mathcal{D}(Z_N), Z - \mathcal{X}\Gamma_N \rangle \ge 0$ in
`Matrix (Fin (d + 1)) (Fin k) ℝ`. -/
def SatisfiesGradientCut {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) : Prop :=
  0 ≤ frobInner (localGradient Z_N) (Z - liftedData X * Γ_N)

lemma satisfiesGradientCut_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesGradientCut X Z_N Γ_N Z ↔
      0 ≤ frobInner (localGradient Z_N) (Z - liftedData X * Γ_N) := Iff.rfl

private lemma frobInner_neg_left {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobInner (-A) B = -frobInner A B := by
  simpa using frobInner_smul_left (-1 : ℝ) A B

/-- Equivalence between `SatisfiesGradientCut` and the standard $\le$-half-space form
`frobInner (-localGradient Z_N) Z ≤ -frobInner (localGradient Z_N) (liftedData X * Γ_N)`. -/
@[simp, grind =]
theorem satisfiesGradientCut_iff_neg_frobInner_le {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesGradientCut X Z_N Γ_N Z ↔
      frobInner (-localGradient Z_N) Z ≤
        -frobInner (localGradient Z_N) (liftedData X * Γ_N) := by
  rw [satisfiesGradientCut_def, frobInner_sub_right, frobInner_neg_left, sub_nonneg,
    neg_le_neg_iff]

/-- Under `IsLpCutMinimizer X (localGradient Z_N) Γ_N`, `SatisfiesGradientCut` is equivalent to
`lpCutVal X k (localGradient Z_N) ≤ frobInner (localGradient Z_N) Z`. -/
theorem satisfiesGradientCut_iff_lpCutVal_le {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z_N Z : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : IsLpCutMinimizer X (localGradient Z_N) Γ_N) :
    SatisfiesGradientCut X Z_N Γ_N Z ↔
      lpCutVal X k (localGradient Z_N) ≤ frobInner (localGradient Z_N) Z := by
  rw [satisfiesGradientCut_def, frobInner_sub_right, sub_nonneg,
    frobInner_eq_lpCutVal_of_isLpCutMinimizer hΓ]

/-- Every relaxed assignment `Γ ∈ relaxedAssignmentSet n k` satisfies
`0 ≤ frobInner (localGradient Z_N) (liftedData X * Γ - liftedData X * Γ_N)` when `Γ_N` solves the
LP cut subproblem, and `Γ_N` attains equality on `projectedFeasibleSet X k`. -/
theorem satisfiesGradientCut_of_mem_projectedFeasibleSet {d n k : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {Z_N Z : Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hΓ_N : IsLpCutMinimizer X (localGradient Z_N) Γ_N)
    (hZ : Z ∈ projectedFeasibleSet X k) :
    SatisfiesGradientCut X Z_N Γ_N Z := by
  rcases hZ with ⟨Γ, hΓ, rfl⟩
  rw [satisfiesGradientCut_def, frobInner_sub_right, sub_nonneg]
  exact hΓ_N.2 hΓ

/-- The gradient cutting-plane half-space is closed and convex. -/
theorem isClosed_setOf_satisfiesGradientCut {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ) :
    IsClosed {Z | SatisfiesGradientCut X Z_N Γ_N Z} := by
  have heq : {Z | SatisfiesGradientCut X Z_N Γ_N Z} =
      outerPolytope (fun _ : Unit ↦ -localGradient Z_N)
        (fun _ : Unit ↦ -frobInner (localGradient Z_N) (liftedData X * Γ_N)) := by
    ext Z; simp
  rw [heq]
  exact isClosed_outerPolytope _ _

/-- Convexity of the gradient cutting-plane half-space. -/
theorem convex_setOf_satisfiesGradientCut {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ_N : Matrix (Fin n) (Fin k) ℝ) :
    Convex ℝ {Z | SatisfiesGradientCut X Z_N Γ_N Z} := by
  have heq : {Z | SatisfiesGradientCut X Z_N Γ_N Z} =
      outerPolytope (fun _ : Unit ↦ -localGradient Z_N)
        (fun _ : Unit ↦ -frobInner (localGradient Z_N) (liftedData X * Γ_N)) := by
    ext Z; simp
  rw [heq]
  exact convex_outerPolytope _ _

/-- Summary property 1 (upper bound): any `Γ_N` solving the LP cutting-plane subproblem is a binary
assignment matrix whose objective value upper-bounds `kMeansOptVal X k`. -/
theorem kMeansOptVal_le_of_isLpCutMinimizer {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {D : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hΓ_N : IsLpCutMinimizer X D Γ_N) :
    kMeansOptVal X k ≤ concaveAssignObj X Γ_N ∧
      concaveAssignObj X Γ_N = liftedObjective X (liftedData X * Γ_N) := by
  have hcont : ContinuousOn (concaveAssignObj X) (relaxedAssignmentSet n k) := by
    have heq : concaveAssignObj X =
        (liftedObjective X) ∘ (fun Γ : Matrix (Fin n) (Fin k) ℝ ↦ liftedData X * Γ) := by
      ext Γ; exact (liftedObjective_mul_eq X Γ).symm
    rw [heq]
    refine continuousOn_liftedObjective X |>.comp
      (continuous_matrix fun s j ↦ by simp only [Matrix.mul_apply]; fun_prop).continuousOn ?_
    intro Γ hΓ j
    simpa using zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓ).2.2 j)
  have hbdd : BddBelow (concaveAssignObj X '' relaxedAssignmentSet n k) :=
    ((isCompact_relaxedAssignmentSet n k).image_of_continuousOn hcont).bddBelow
  exact ⟨csInf_le hbdd ⟨Γ_N, assignmentSet_subset_relaxed hΓ_N.1, rfl⟩,
    (liftedObjective_mul_eq X Γ_N).symm⟩

/-- Summary property 2 (strict separation): whenever `Z_N` has positive cluster weights and strictly
smaller lifted objective than `liftedData X * Γ_N`, the gradient cut strictly cuts off `Z_N`. -/
theorem not_satisfiesGradientCut_of_lt {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hZ_N : ∀ j : Fin k, 0 < countPart Z_N j)
    (hΓ_N : Γ_N ∈ relaxedAssignmentSet n k)
    (hlt : liftedObjective X Z_N < liftedObjective X (liftedData X * Γ_N)) :
    frobInner (localGradient Z_N) (Z_N - liftedData X * Γ_N) < 0 ∧
      ¬ SatisfiesGradientCut X Z_N Γ_N Z_N := by
  have hZhat_pos : ∀ j : Fin k, 0 < countPart (liftedData X * Γ_N) j := fun j ↦ by
    rw [countPart_liftedData_mul]
    exact zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓ_N).2.2 j)
  have hover := liftedObjective_le_add_frobInner_localGradient X hZ_N hZhat_pos
  have hsub : frobInner (localGradient Z_N) (liftedData X * Γ_N - Z_N) =
      -frobInner (localGradient Z_N) (Z_N - liftedData X * Γ_N) := by
    rw [frobInner_sub_right, frobInner_sub_right]; ring
  have hneg : frobInner (localGradient Z_N) (Z_N - liftedData X * Γ_N) < 0 := by
    linarith
  exact ⟨hneg, fun hcut ↦ hneg.not_ge (satisfiesGradientCut_def X Z_N Γ_N Z_N |>.mp hcut)⟩

/-- If `liftedObjective X Z_N < kMeansOptVal X k` for `Z_N` with positive cluster weights and any
LP cut minimizer `Γ_N`, then `Z_N ∉ projectedFeasibleSet X k` and `Z_N` violates the cut. -/
theorem notMem_projectedFeasibleSet_and_not_cut_of_lt_opt {d n k : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hZ_N : ∀ j : Fin k, 0 < countPart Z_N j)
    (hΓ_N : IsLpCutMinimizer X (localGradient Z_N) Γ_N)
    (hlt : liftedObjective X Z_N < kMeansOptVal X k) :
    Z_N ∉ projectedFeasibleSet X k ∧ ¬ SatisfiesGradientCut X Z_N Γ_N Z_N := by
  obtain ⟨hopt_le, hmul_eq⟩ := kMeansOptVal_le_of_isLpCutMinimizer hΓ_N
  have hlt_hat : liftedObjective X Z_N < liftedObjective X (liftedData X * Γ_N) :=
    hlt.trans_le (hmul_eq ▸ hopt_le)
  have hnot_cut := (not_satisfiesGradientCut_of_lt hZ_N
    (assignmentSet_subset_relaxed hΓ_N.1) hlt_hat).2
  exact ⟨fun hmem ↦ hnot_cut (satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ_N hmem),
    hnot_cut⟩

/-- Summary property 3a (global optimality from cut satisfaction at `Z_N`): if `Z_N` minimizes
`liftedObjective X` over an outer approximation `P ⊇ projectedFeasibleSet X k` on which `countPart`
is positive, and `Z_N` satisfies its own gradient cut with LP minimizer `Γ_N`, then both `Z_N` and
`Γ_N` are globally optimal with `concaveAssignObj X Γ_N = liftedObjective X Z_N = kMeansOptVal X k`.
-/
theorem isGlobalOpt_of_satisfiesGradientCut_self {d n k : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hFP : projectedFeasibleSet X k ⊆ P)
    (hP_pos : ∀ Z ∈ P, ∀ j : Fin k, 0 < countPart Z j)
    (hZ_N : Z_N ∈ P)
    (hZ_min : IsMinOn (liftedObjective X) P Z_N)
    (hΓ_N : IsLpCutMinimizer X (localGradient Z_N) Γ_N)
    (hcut : SatisfiesGradientCut X Z_N Γ_N Z_N) :
    IsMinOn (liftedObjective X) (projectedFeasibleSet X k) Z_N ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γ_N ∧
      concaveAssignObj X Γ_N = liftedObjective X Z_N ∧
      liftedObjective X Z_N = kMeansOptVal X k := by
  have hΓ_rel : Γ_N ∈ relaxedAssignmentSet n k := assignmentSet_subset_relaxed hΓ_N.1
  have hZhat_F : liftedData X * Γ_N ∈ projectedFeasibleSet X k := ⟨Γ_N, hΓ_rel, rfl⟩
  have hle_hat : liftedObjective X Z_N ≤ liftedObjective X (liftedData X * Γ_N) :=
    hZ_min (hFP hZhat_F)
  have hover := liftedObjective_le_add_frobInner_localGradient X (hP_pos Z_N hZ_N)
    (hP_pos _ (hFP hZhat_F))
  have hcut0 : 0 ≤ frobInner (localGradient Z_N) (Z_N - liftedData X * Γ_N) :=
    (satisfiesGradientCut_def X Z_N Γ_N Z_N).mp hcut
  have hanti : frobInner (localGradient Z_N) (liftedData X * Γ_N - Z_N) =
      -frobInner (localGradient Z_N) (Z_N - liftedData X * Γ_N) := by
    rw [frobInner_sub_right, frobInner_sub_right]; ring
  have hhat_le : liftedObjective X (liftedData X * Γ_N) ≤ liftedObjective X Z_N := by
    linarith
  have heq : concaveAssignObj X Γ_N = liftedObjective X Z_N := by
    rw [← liftedObjective_mul_eq X Γ_N]
    exact le_antisymm hhat_le hle_hat
  have hmin_F : IsMinOn (liftedObjective X) (projectedFeasibleSet X k) Z_N :=
    hZ_min.of_subset hFP
  have hmin_Γ : IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γ_N := by
    intro Γ hΓ
    change concaveAssignObj X Γ_N ≤ concaveAssignObj X Γ
    rw [heq, ← liftedObjective_mul_eq X Γ]
    exact hmin_F ⟨Γ, hΓ, rfl⟩
  have hopt : liftedObjective X Z_N = kMeansOptVal X k := by
    rw [← heq]
    symm
    refine IsLeast.csInf_eq ⟨⟨Γ_N, hΓ_rel, rfl⟩, ?_⟩
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hmin_Γ hΓ
  exact ⟨hmin_F, hmin_Γ, heq, hopt⟩

/-- Summary property 3b (global optimality when `Z_N ∈ projectedFeasibleSet X k`): if `Z_N`
minimizes `liftedObjective X` over an outer approximation `P ⊇ projectedFeasibleSet X k` on which
`countPart` is positive, and `Z_N ∈ projectedFeasibleSet X k`, then both `Z_N` and `Γ_N` are
globally optimal. -/
theorem isGlobalOpt_of_mem_projectedFeasibleSet {d n k : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z_N : Matrix (Fin (d + 1)) (Fin k) ℝ} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    (hFP : projectedFeasibleSet X k ⊆ P)
    (hP_pos : ∀ Z ∈ P, ∀ j : Fin k, 0 < countPart Z j)
    (hZ_min : IsMinOn (liftedObjective X) P Z_N)
    (hΓ_N : IsLpCutMinimizer X (localGradient Z_N) Γ_N)
    (hZ_F : Z_N ∈ projectedFeasibleSet X k) :
    IsMinOn (liftedObjective X) (projectedFeasibleSet X k) Z_N ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γ_N ∧
      concaveAssignObj X Γ_N = liftedObjective X Z_N ∧
      liftedObjective X Z_N = kMeansOptVal X k :=
  isGlobalOpt_of_satisfiesGradientCut_self hFP hP_pos (hFP hZ_F) hZ_min hΓ_N
    (satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ_N hZ_F)

end CuttingPlaneSubproblem

/-! ### Smooth concave outer-approximation convergence and the global $k$-means algorithm -/

section Convergence

/-- Step-wise gap inequality for smooth concave outer-approximation cutting planes: if `F` is
upper-bounded by its first-order Taylor expansion at `Z N` evaluated at `Zhat N`, and `Z M`
satisfies the cutting plane `0 ≤ frobInner (G (Z N)) (Z M - Zhat N)`, then the gap
`F (Zhat N) - F (Z N)` is bounded by `frobNorm (G (Z N)) * frobNorm (Z M - Z N)`. -/
theorem smoothConcave_step_gap_le {d k : ℕ}
    {F : Matrix (Fin (d + 1)) (Fin k) ℝ → ℝ}
    {G : Matrix (Fin (d + 1)) (Fin k) ℝ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Z Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ} {N M : ℕ}
    (hOver : F (Zhat N) ≤ F (Z N) + frobInner (G (Z N)) (Zhat N - Z N))
    (hCut : 0 ≤ frobInner (G (Z N)) (Z M - Zhat N)) :
    F (Zhat N) - F (Z N) ≤ frobNorm (G (Z N)) * frobNorm (Z M - Z N) := by
  have hsplit : (Zhat N - Z N) + (Z M - Zhat N) = Z M - Z N := by abel
  have hadd : frobInner (G (Z N)) (Zhat N - Z N) + frobInner (G (Z N)) (Z M - Zhat N) =
      frobInner (G (Z N)) (Z M - Z N) := by
    rw [← frobInner_add_right, hsplit]
  have hcs := frobInner_le_frobNorm_mul (G (Z N)) (Z M - Z N)
  linarith

/-- General smooth concave outer-approximation convergence theorem: on any compact bounding set
`B ⊇ Fset` on which `frobNorm ∘ G` is bounded above and `F` satisfies the first-order concave
overestimator inequality, any sequence of iterates `Z N ∈ B` and feasible points `Zhat N ∈ Fset`
with `F (Z N) ≤ F (Zhat N)` and `0 ≤ frobInner (G (Z N)) (Z M - Zhat N)` for all `N < M` satisfies
`F (Zhat N) - F (Z N) → 0`. -/
theorem tendsto_smoothConcave_gap_zero {d k : ℕ}
    {B Fset : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {F : Matrix (Fin (d + 1)) (Fin k) ℝ → ℝ}
    {G : Matrix (Fin (d + 1)) (Fin k) ℝ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {M : ℝ} {Z Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hB : IsCompact B)
    (hGradBdd : ∀ W ∈ B, frobNorm (G W) ≤ M)
    (hOver : ∀ W ∈ B, ∀ W' ∈ Fset, F W' ≤ F W + frobInner (G W) (W' - W))
    (hZB : ∀ N, Z N ∈ B)
    (hZhatF : ∀ N, Zhat N ∈ Fset)
    (hGapNonneg : ∀ N, F (Z N) ≤ F (Zhat N))
    (hCuts : ∀ N₁ N₂, N₁ < N₂ → 0 ≤ frobInner (G (Z N₁)) (Z N₂ - Zhat N₁)) :
    Filter.Tendsto (fun N ↦ F (Zhat N) - F (Z N)) Filter.atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hfreq' : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ε ≤ F (Zhat N) - F (Z N) := by
    intro N₀
    obtain ⟨N, hN_ge, hdist⟩ := hfreq N₀
    have hnonneg : 0 ≤ F (Zhat N) - F (Z N) := sub_nonneg.mpr (hGapNonneg N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact ⟨N, hN_ge, hdist⟩
  choose next hnext_ge hnext_gap using hfreq'
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (hnext_ge (φ m + 1))
  have hφ_gap : ∀ m : ℕ, ε ≤ F (Zhat (φ m)) - F (Z (φ m)) := fun m ↦ by
    cases m with
    | zero => exact hnext_gap 0
    | succ m => exact hnext_gap (φ m + 1)
  let y : ℕ → EuclideanSpace ℝ (Fin (d + 1) × Fin k) := fun m ↦ toEuclideanMat (Z (φ m))
  have hsep : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → ε ≤ M * dist (y m₂) (y m₁) := by
    intro m₁ m₂ hm
    have hstep := smoothConcave_step_gap_le
      (hOver (Z (φ m₁)) (hZB (φ m₁)) (Zhat (φ m₁)) (hZhatF (φ m₁)))
      (hCuts (φ m₁) (φ m₂) (hφ_strict hm))
    have hgrad_le := hGradBdd (Z (φ m₁)) (hZB (φ m₁))
    have hdist_eq : frobNorm (Z (φ m₂) - Z (φ m₁)) = dist (y m₂) (y m₁) := by
      rw [dist_eq_norm, ← map_sub, norm_toEuclideanMat]
    rw [hdist_eq] at hstep
    exact (hφ_gap m₁).trans (hstep.trans (mul_le_mul_of_nonneg_right hgrad_le dist_nonneg))
  have hM_pos : 0 < M := by
    have h01 := hsep Nat.zero_lt_one
    by_contra hM_le
    push Not at hM_le
    have hprod_nonpos : M * dist (y 1) (y 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM_le dist_nonneg
    linarith
  have hiso : Isometry (toEuclideanMat (m := Fin (d + 1)) (n := Fin k)) :=
    Isometry.of_dist_eq fun A₁ A₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toEuclideanMat, norm_matrix_eq_frobNorm]
  have hBE : IsCompact (toEuclideanMat '' B) := hB.image hiso.continuous
  obtain ⟨ystar, -, ψ, hψ_strict, hψ_conv⟩ :=
    hBE.tendsto_subseq (fun m ↦ ⟨Z (φ m), hZB (φ m), rfl⟩)
  have hδ_pos : 0 < ε / (3 * M) := div_pos hε_pos (by positivity)
  obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp hψ_conv (ε / (3 * M)) hδ_pos
  have hd0 : dist (y (ψ r₀)) ystar < ε / (3 * M) := hr₀ r₀ le_rfl
  have hd1 : dist (y (ψ (r₀ + 1))) ystar < ε / (3 * M) := hr₀ (r₀ + 1) (Nat.le_succ r₀)
  have htri : dist (y (ψ (r₀ + 1))) (y (ψ r₀)) < 2 * ε / (3 * M) :=
    ((dist_triangle_right (y (ψ (r₀ + 1))) (y (ψ r₀))) ystar).trans_lt
      ((add_lt_add hd1 hd0).trans_eq (by ring))
  have hlower := hsep (hψ_strict (Nat.lt_succ_self r₀))
  have hupper : M * dist (y (ψ (r₀ + 1))) (y (ψ r₀)) < 2 * ε / 3 := by
    have hm := mul_lt_mul_of_pos_left htri hM_pos
    have heq : M * (2 * ε / (3 * M)) = 2 * ε / 3 := by field_simp [hM_pos.ne']
    rwa [heq] at hm
  linarith

/-- Predicate characterizing any valid execution `(P, Z, Γ)` of the global $k$-means cutting-plane
algorithm starting from `P 0 = boundingSimplex X k`. -/
def IsCuttingPlaneRun {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) : Prop :=
  P 0 = boundingSimplex X k ∧
    (∀ N, Z N ∈ P N) ∧
    (∀ N, IsMinOn (liftedObjective X) (P N) (Z N)) ∧
    (∀ N, IsLpCutMinimizer X (localGradient (Z N)) (Γ N)) ∧
    (∀ N, P (N + 1) = {W ∈ P N | SatisfiesGradientCut X (Z N) (Γ N) W})

lemma isCuttingPlaneRun_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ))
    (Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) :
    IsCuttingPlaneRun X P Z Γ ↔
      P 0 = boundingSimplex X k ∧
        (∀ N, Z N ∈ P N) ∧
        (∀ N, IsMinOn (liftedObjective X) (P N) (Z N)) ∧
        (∀ N, IsLpCutMinimizer X (localGradient (Z N)) (Γ N)) ∧
        (∀ N, P (N + 1) = {W ∈ P N | SatisfiesGradientCut X (Z N) (Γ N) W}) := Iff.rfl

/-- Lower-bound sequence `L_bound` associated with a relaxed iterate sequence `Z`. -/
noncomputable def runLowerBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ) (N : ℕ) : ℝ :=
  liftedObjective X (Z N)

/-- Incumbent upper-bound sequence `U_bound` associated with an assignment sequence `Γ`. -/
noncomputable def runUpperBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) : ℕ → ℝ
  | 0 => concaveAssignObj X (Γ 0)
  | N + 1 => min (runUpperBound X Γ N) (concaveAssignObj X (Γ (N + 1)))

/-- Incumbent best binary assignment matrix at iteration `N` for an assignment sequence `Γ`. -/
noncomputable def runBestAssign {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) : ℕ → Matrix (Fin n) (Fin k) ℝ
  | 0 => Γ 0
  | N + 1 =>
    @ite _ (concaveAssignObj X (Γ (N + 1)) < concaveAssignObj X (runBestAssign X Γ N))
      (Classical.propDecidable _) (Γ (N + 1)) (runBestAssign X Γ N)

/-- `concaveAssignObj X (runBestAssign X Γ N)` equals `runUpperBound X Γ N` at every step `N`. -/
@[simp, grind =]
theorem concaveAssignObj_runBestAssign {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) (N : ℕ) :
    concaveAssignObj X (runBestAssign X Γ N) = runUpperBound X Γ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [runBestAssign, runUpperBound]
    split_ifs with hlt
    · rw [← ih]; exact (min_eq_right hlt.le).symm
    · push Not at hlt; rw [ih] at hlt ⊢; exact (min_eq_left hlt).symm

/-- Whenever every `Γ N ∈ assignmentSet n k`, every `runBestAssign X Γ N ∈ assignmentSet n k`. -/
theorem runBestAssign_mem_assignmentSet {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hΓ : ∀ N, Γ N ∈ assignmentSet n k) (N : ℕ) :
    runBestAssign X Γ N ∈ assignmentSet n k := by
  induction N with
  | zero => exact hΓ 0
  | succ N ih => simp only [runBestAssign]; split_ifs <;> [exact hΓ (N + 1); exact ih]

/-- `runUpperBound X Γ` is antitone (non-increasing) in the iteration index `N`. -/
theorem antitone_runUpperBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) :
    Antitone (runUpperBound X Γ) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

/-- `runUpperBound X Γ N ≤ concaveAssignObj X (Γ N)` at every step `N`. -/
theorem runUpperBound_le_curr {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : ℕ → Matrix (Fin n) (Fin k) ℝ) (N : ℕ) :
    runUpperBound X Γ N ≤ concaveAssignObj X (Γ N) := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact min_le_right _ _

/-- In any `IsCuttingPlaneRun`, the outer-approximation polytopes satisfy
`projectedFeasibleSet X k ⊆ P N ⊆ boundingSimplex X k` and `P` is antitone. -/
theorem cuttingPlaneRun_polytope_invariants {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hRun : IsCuttingPlaneRun X P Z Γ) :
    Antitone P ∧ (∀ N, projectedFeasibleSet X k ⊆ P N) ∧ (∀ N, P N ⊆ boundingSimplex X k) := by
  obtain ⟨hP0, -, -, hΓ, hstep⟩ := hRun
  have hanti : Antitone P := antitone_nat_of_succ_le fun N W hW ↦ by
    rw [hstep N] at hW; exact hW.1
  have hFP : ∀ N, projectedFeasibleSet X k ⊆ P N := fun N ↦ by
    induction N with
    | zero => rw [hP0]; exact projectedFeasibleSet_subset_boundingSimplex X
    | succ N ih =>
      intro W hW
      rw [hstep N]
      exact ⟨ih hW, satisfiesGradientCut_of_mem_projectedFeasibleSet (hΓ N) hW⟩
  have hPB : ∀ N, P N ⊆ boundingSimplex X k := fun N ↦ hP0 ▸ hanti (Nat.zero_le N)
  exact ⟨hanti, hFP, hPB⟩

/-- For any `IsCuttingPlaneRun` (`1 ≤ k ≤ n`), `runLowerBound X Z` is monotone, bounded above by
`kMeansOptVal X k`, and `runUpperBound X Γ` is bounded below by `kMeansOptVal X k`. -/
theorem cuttingPlaneRun_bounds {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin d) (Fin n) ℝ}
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hRun : IsCuttingPlaneRun X P Z Γ) :
    Monotone (runLowerBound X Z) ∧
      (∀ N, runLowerBound X Z N ≤ kMeansOptVal X k) ∧
      (∀ N, kMeansOptVal X k ≤ runUpperBound X Γ N) := by
  obtain ⟨hanti, hFP, -⟩ := cuttingPlaneRun_polytope_invariants hRun
  obtain ⟨-, hZP, hZmin, hΓ, -⟩ := hRun
  have hmono : Monotone (runLowerBound X Z) := monotone_nat_of_le_succ fun N ↦
    hZmin N (hanti (Nat.le_succ N) (hZP (N + 1)))
  obtain ⟨Γstar, hΓstar, -, -, -, -, -, hopt⟩ := exists_binary_min_kMeans_and_relaxed hk hkn X
  have hLB : ∀ N, runLowerBound X Z N ≤ kMeansOptVal X k := fun N ↦ by
    have hZstar : liftedData X * Γstar ∈ P N :=
      hFP N ⟨Γstar, assignmentSet_subset_relaxed hΓstar, rfl⟩
    calc
      liftedObjective X (Z N) ≤ liftedObjective X (liftedData X * Γstar) := hZmin N hZstar
      _ = kMeansOptVal X k := by rw [liftedObjective_mul_eq, hopt]
  have hUB : ∀ N, kMeansOptVal X k ≤ runUpperBound X Γ N := fun N ↦ by
    induction N with
    | zero => exact (kMeansOptVal_le_of_isLpCutMinimizer (hΓ 0)).1
    | succ N ih =>
      exact le_min ih (kMeansOptVal_le_of_isLpCutMinimizer (hΓ (N + 1))).1
  exact ⟨hmono, hLB, hUB⟩

/-- For any `IsCuttingPlaneRun` (`1 ≤ k ≤ n`), both the per-step gap
`liftedObjective X (liftedData X * Γ N) - liftedObjective X (Z N)` and the incumbent gap
`runUpperBound X Γ N - runLowerBound X Z N` converge to `0`. -/
theorem tendsto_cuttingPlaneRun_gap_zero {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin d) (Fin n) ℝ}
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hRun : IsCuttingPlaneRun X P Z Γ) :
    Filter.Tendsto
        (fun N ↦ liftedObjective X (liftedData X * Γ N) - liftedObjective X (Z N))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N ↦ runUpperBound X Γ N - runLowerBound X Z N)
        Filter.atTop (nhds 0) := by
  obtain ⟨hanti, hFP, hPB⟩ := cuttingPlaneRun_polytope_invariants hRun
  obtain ⟨-, hLB, hUB⟩ := cuttingPlaneRun_bounds hk hkn hRun
  obtain ⟨-, hZP, hZmin, hΓ, hstep⟩ := hRun
  obtain ⟨_, -, -, -, -, hGradBdd⟩ :=
    exists_localGradient_norm_bound_on_boundingSimplex X hk hkn
  have hZB : ∀ N, Z N ∈ boundingSimplex X k := fun N ↦ hPB N (hZP N)
  have hZhatF : ∀ N, liftedData X * Γ N ∈ projectedFeasibleSet X k :=
    fun N ↦ ⟨Γ N, assignmentSet_subset_relaxed (hΓ N).1, rfl⟩
  have hOver : ∀ W ∈ boundingSimplex X k, ∀ W' ∈ projectedFeasibleSet X k,
      liftedObjective X W' ≤ liftedObjective X W + frobInner (localGradient W) (W' - W) :=
    fun W hW W' hW' ↦ liftedObjective_le_add_frobInner_localGradient X
      (countPart_pos_of_mem_boundingSimplex hk hkn hW)
      (countPart_pos_of_mem_boundingSimplex hk hkn
        (projectedFeasibleSet_subset_boundingSimplex X hW'))
  have hGapNonneg : ∀ N, liftedObjective X (Z N) ≤ liftedObjective X (liftedData X * Γ N) :=
    fun N ↦ hZmin N (hFP N (hZhatF N))
  have hCuts : ∀ N₁ N₂, N₁ < N₂ →
      0 ≤ frobInner (localGradient (Z N₁)) (Z N₂ - liftedData X * Γ N₁) := by
    intro N₁ N₂ hlt
    have hmem : Z N₂ ∈ P (N₁ + 1) := hanti (Nat.succ_le_of_lt hlt) (hZP N₂)
    rw [hstep N₁] at hmem
    exact (satisfiesGradientCut_def X (Z N₁) (Γ N₁) (Z N₂)).mp hmem.2
  have hStep : Filter.Tendsto
      (fun N ↦ liftedObjective X (liftedData X * Γ N) - liftedObjective X (Z N))
      Filter.atTop (nhds 0) :=
    tendsto_smoothConcave_gap_zero (isCompact_boundingSimplex X k) hGradBdd hOver hZB hZhatF
      hGapNonneg hCuts
  have hInc : Filter.Tendsto
      (fun N ↦ runUpperBound X Γ N - runLowerBound X Z N) Filter.atTop (nhds 0) :=
    squeeze_zero
      (fun N ↦ sub_nonneg.mpr ((hLB N).trans (hUB N)))
      (fun N ↦ sub_le_sub_right
        ((runUpperBound_le_curr X Γ N).trans_eq (liftedObjective_mul_eq X (Γ N)).symm) _)
      hStep
  exact ⟨hStep, hInc⟩

/-- For any `IsCuttingPlaneRun` (`1 ≤ k ≤ n`), `runLowerBound X Z` and `runUpperBound X Γ` both
converge to `kMeansOptVal X k`, and `runBestAssign X Γ N` is an exact global minimizer for all
sufficiently large `N`. -/
theorem cuttingPlaneRun_converges_and_eventually_optimal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin d) (Fin n) ℝ}
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {Z : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hRun : IsCuttingPlaneRun X P Z Γ) :
    Filter.Tendsto (runLowerBound X Z) Filter.atTop (nhds (kMeansOptVal X k)) ∧
      Filter.Tendsto (runUpperBound X Γ) Filter.atTop (nhds (kMeansOptVal X k)) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        runUpperBound X Γ N = kMeansOptVal X k ∧
        runBestAssign X Γ N ∈ assignmentSet n k ∧
        IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) (runBestAssign X Γ N) := by
  obtain ⟨-, hLB, hUB⟩ := cuttingPlaneRun_bounds hk hkn hRun
  have hGap := (tendsto_cuttingPlaneRun_gap_zero hk hkn hRun).2
  have hLB_diff : Filter.Tendsto (fun N ↦ kMeansOptVal X k - runLowerBound X Z N)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun N ↦ sub_nonneg.mpr (hLB N)) (fun N ↦ sub_le_sub_right (hUB N) _) hGap
  have hLB_conv : Filter.Tendsto (runLowerBound X Z) Filter.atTop (nhds (kMeansOptVal X k)) := by
    simpa using (tendsto_const_nhds (x := kMeansOptVal X k)).sub hLB_diff
  have hUB_diff : Filter.Tendsto (fun N ↦ runUpperBound X Γ N - kMeansOptVal X k)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun N ↦ sub_nonneg.mpr (hUB N)) (fun N ↦ sub_le_sub_left (hLB N) _) hGap
  have hUB_conv : Filter.Tendsto (runUpperBound X Γ) Filter.atTop (nhds (kMeansOptVal X k)) := by
    simpa using (tendsto_const_nhds (x := kMeansOptVal X k)).add hUB_diff
  have hBestBin : ∀ N, runBestAssign X Γ N ∈ assignmentSet n k :=
    runBestAssign_mem_assignmentSet fun N ↦ (hRun.2.2.2.1 N).1
  have hisMin_of_eq : ∀ N, runUpperBound X Γ N = kMeansOptVal X k →
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) (runBestAssign X Γ N) := by
    intro N heq Γ' hΓ'
    change concaveAssignObj X (runBestAssign X Γ N) ≤ concaveAssignObj X Γ'
    rw [concaveAssignObj_runBestAssign, heq]
    have hcont : ContinuousOn (concaveAssignObj X) (relaxedAssignmentSet n k) := by
      have hfn : concaveAssignObj X =
          (liftedObjective X) ∘ (fun M : Matrix (Fin n) (Fin k) ℝ ↦ liftedData X * M) :=
        funext fun M ↦ (liftedObjective_mul_eq X M).symm
      rw [hfn]
      refine (continuousOn_liftedObjective X).comp
        (continuous_matrix fun s j ↦ by simp only [Matrix.mul_apply]; fun_prop).continuousOn ?_
      intro M hM j
      simpa using zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hM).2.2 j)
    exact csInf_le ((isCompact_relaxedAssignmentSet n k).image_of_continuousOn hcont).bddBelow
      ⟨Γ', hΓ', rfl⟩
  refine ⟨hLB_conv, hUB_conv, ?_⟩
  classical
  let Subopt : Finset (Matrix (Fin n) (Fin k) ℝ) :=
    (finite_assignmentSet n k).toFinset.filter (fun M ↦ kMeansOptVal X k < concaveAssignObj X M)
  by_cases hne : Subopt.Nonempty
  · let v_sub : ℝ := Subopt.inf' hne (concaveAssignObj X)
    have hv_gt : kMeansOptVal X k < v_sub :=
      Finset.lt_inf'_iff hne |>.mpr fun M hM ↦ (Finset.mem_filter.mp hM).2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hUB_diff (v_sub - kMeansOptVal X k)
      (sub_pos.mpr hv_gt)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlt_sub : runUpperBound X Γ N < v_sub := by
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hUB N))] at hd
      linarith
    have heq : runUpperBound X Γ N = kMeansOptVal X k := by
      by_contra hneq
      have hgt : kMeansOptVal X k < concaveAssignObj X (runBestAssign X Γ N) := by
        rw [concaveAssignObj_runBestAssign]
        exact lt_of_le_of_ne (hUB N) (Ne.symm hneq)
      have hmem : runBestAssign X Γ N ∈ Subopt :=
        Finset.mem_filter.mpr ⟨(finite_assignmentSet n k).mem_toFinset.mpr (hBestBin N), hgt⟩
      have hle_best : v_sub ≤ runUpperBound X Γ N := by
        rw [← concaveAssignObj_runBestAssign]
        exact Finset.inf'_le _ hmem
      exact hlt_sub.not_ge hle_best
    exact ⟨heq, hBestBin N, hisMin_of_eq N heq⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun N _ ↦ ?_⟩
    have hle_opt : runUpperBound X Γ N ≤ kMeansOptVal X k := by
      by_contra hgt
      push Not at hgt
      rw [← concaveAssignObj_runBestAssign] at hgt
      have hmem : runBestAssign X Γ N ∈ Subopt :=
        Finset.mem_filter.mpr ⟨(finite_assignmentSet n k).mem_toFinset.mpr (hBestBin N), hgt⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
    have heq := le_antisymm hle_opt (hUB N)
    exact ⟨heq, hBestBin N, hisMin_of_eq N heq⟩

/-- Canonical outer-approximation polytope $P_N$ at iteration `N` of the global $k$-means
cutting-plane algorithm (`1 ≤ k ≤ n`). -/
noncomputable def algPolytope {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)
  | 0 => boundingSimplex X k
  | N + 1 =>
    let P := algPolytope X hk hkn N
    let Z := @dite _ (∃ W, W ∈ P ∧ IsMinOn (liftedObjective X) P W)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
    let Γ := Classical.choose (exists_binary_isLpCutMinimizer hk hkn X (localGradient Z))
    {W ∈ P | SatisfiesGradientCut X Z Γ W}

/-- Canonical relaxed minimizer $Z_N \in P_N$ at iteration `N` of the global $k$-means
cutting-plane algorithm (`1 ≤ k ≤ n`). -/
noncomputable def algRelaxedSol {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) : Matrix (Fin (d + 1)) (Fin k) ℝ :=
  let P := algPolytope X hk hkn N
  @dite _ (∃ W, W ∈ P ∧ IsMinOn (liftedObjective X) P W)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Canonical binary LP cut minimizer $\Gamma_N \in \mathcal{A}$ at iteration `N` of the global
$k$-means cutting-plane algorithm (`1 ≤ k ≤ n`). -/
noncomputable def algAssignSol {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Classical.choose
    (exists_binary_isLpCutMinimizer hk hkn X (localGradient (algRelaxedSol X hk hkn N)))

/-- Canonical lower bound `L_bound` at iteration `N` of the global $k$-means algorithm. -/
noncomputable def algLowerBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) : ℝ :=
  runLowerBound X (algRelaxedSol X hk hkn) N

/-- Canonical upper bound `U_bound` at iteration `N` of the global $k$-means algorithm. -/
noncomputable def algUpperBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) : ℝ :=
  runUpperBound X (algAssignSol X hk hkn) N

/-- Canonical incumbent best binary assignment matrix at iteration `N` of the global $k$-means
algorithm. -/
noncomputable def algBestAssign {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  runBestAssign X (algAssignSol X hk hkn) N

/-- Each `algPolytope X hk hkn N` is compact, convex, closed, and satisfies
`projectedFeasibleSet X k ⊆ algPolytope X hk hkn N ⊆ boundingSimplex X k`. -/
theorem isCompact_algPolytope {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) :
    IsCompact (algPolytope X hk hkn N) ∧ Convex ℝ (algPolytope X hk hkn N) ∧
      IsClosed (algPolytope X hk hkn N) ∧
      projectedFeasibleSet X k ⊆ algPolytope X hk hkn N ∧
      algPolytope X hk hkn N ⊆ boundingSimplex X k := by
  induction N with
  | zero =>
    exact ⟨isCompact_boundingSimplex X k, convex_boundingSimplex X k,
      isClosed_boundingSimplex X k, projectedFeasibleSet_subset_boundingSimplex X,
      Set.Subset.rfl⟩
  | succ N ih =>
    obtain ⟨hcomp, hconv, hclosed, hFP, hPB⟩ := ih
    let Z := algRelaxedSol X hk hkn N
    let Γ := algAssignSol X hk hkn N
    have hΓ : IsLpCutMinimizer X (localGradient Z) Γ :=
      (Classical.choose_spec (exists_binary_isLpCutMinimizer hk hkn X (localGradient Z))).1
    change IsCompact {W ∈ algPolytope X hk hkn N | SatisfiesGradientCut X Z Γ W} ∧ _
    exact ⟨hcomp.inter_right (isClosed_setOf_satisfiesGradientCut X Z Γ),
      hconv.inter (convex_setOf_satisfiesGradientCut X Z Γ),
      hclosed.inter (isClosed_setOf_satisfiesGradientCut X Z Γ),
      fun W hW ↦ ⟨hFP hW, satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ hW⟩,
      fun _ hW ↦ hPB hW.1⟩

/-- The canonical trajectory `(algPolytope, algRelaxedSol, algAssignSol)` is always a valid
`IsCuttingPlaneRun` for every dataset `X` whenever `1 ≤ k` and `k ≤ n`. -/
theorem isCuttingPlaneRun_alg {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsCuttingPlaneRun X (algPolytope X hk hkn) (algRelaxedSol X hk hkn)
      (algAssignSol X hk hkn) := by
  have hex (N : ℕ) : ∃ W, W ∈ algPolytope X hk hkn N ∧
      IsMinOn (liftedObjective X) (algPolytope X hk hkn N) W := by
    obtain ⟨hcomp, -, -, hFP, hPB⟩ := isCompact_algPolytope X hk hkn N
    refine hcomp.exists_isMinOn ((nonempty_projectedFeasibleSet X hk hkn).mono hFP) ?_
    exact (continuousOn_liftedObjective X).mono fun W hW j ↦
      countPart_pos_of_mem_boundingSimplex hk hkn (hPB hW) j
  have hZ (N : ℕ) : algRelaxedSol X hk hkn N ∈ algPolytope X hk hkn N ∧
      IsMinOn (liftedObjective X) (algPolytope X hk hkn N) (algRelaxedSol X hk hkn N) := by
    have hN := hex N
    dsimp only [algRelaxedSol]
    rw [dite_eq_left_of_eq_true (eq_true hN)]
    exact Classical.choose_spec hN
  exact ⟨rfl, fun N ↦ (hZ N).1, fun N ↦ (hZ N).2,
    fun N ↦ (Classical.choose_spec (exists_binary_isLpCutMinimizer hk hkn X
      (localGradient (algRelaxedSol X hk hkn N)))).1,
    fun _ ↦ rfl⟩

/-- `algLowerBound X hk hkn` is monotone (non-decreasing) across iterations. -/
theorem monotone_algLowerBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Monotone (algLowerBound X hk hkn) :=
  (cuttingPlaneRun_bounds hk hkn (isCuttingPlaneRun_alg X hk hkn)).1

/-- `algUpperBound X hk hkn` is antitone (non-increasing) across iterations. -/
theorem antitone_algUpperBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Antitone (algUpperBound X hk hkn) :=
  antitone_runUpperBound X (algAssignSol X hk hkn)

/-- `algLowerBound X hk hkn N ≤ kMeansOptVal X k` at every iteration `N`. -/
theorem algLowerBound_le_kMeansOptVal {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) :
    algLowerBound X hk hkn N ≤ kMeansOptVal X k :=
  (cuttingPlaneRun_bounds hk hkn (isCuttingPlaneRun_alg X hk hkn)).2.1 N

/-- `kMeansOptVal X k ≤ algUpperBound X hk hkn N` at every iteration `N`. -/
theorem kMeansOptVal_le_algUpperBound {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) :
    kMeansOptVal X k ≤ algUpperBound X hk hkn N :=
  (cuttingPlaneRun_bounds hk hkn (isCuttingPlaneRun_alg X hk hkn)).2.2 N

/-- Global convergence of the cutting-plane optimality gap (`algUpperBound - algLowerBound → 0`).
-/
theorem tendsto_algGap_zero {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto (fun N ↦ algUpperBound X hk hkn N - algLowerBound X hk hkn N)
      Filter.atTop (nhds 0) :=
  (tendsto_cuttingPlaneRun_gap_zero hk hkn (isCuttingPlaneRun_alg X hk hkn)).2

/-- Convergence to zero of the per-iteration gap
`liftedObjective X (liftedData X * algAssignSol X hk hkn N) - algLowerBound X hk hkn N`. -/
theorem tendsto_algStepGap_zero {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto
      (fun N ↦ liftedObjective X (liftedData X * algAssignSol X hk hkn N) -
        algLowerBound X hk hkn N)
      Filter.atTop (nhds 0) :=
  (tendsto_cuttingPlaneRun_gap_zero hk hkn (isCuttingPlaneRun_alg X hk hkn)).1

/-- `algLowerBound X hk hkn` converges to the global optimum `kMeansOptVal X k`. -/
theorem tendsto_algLowerBound_kMeansOptVal {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto (algLowerBound X hk hkn) Filter.atTop (nhds (kMeansOptVal X k)) :=
  (cuttingPlaneRun_converges_and_eventually_optimal hk hkn (isCuttingPlaneRun_alg X hk hkn)).1

/-- `algUpperBound X hk hkn` converges to the global optimum `kMeansOptVal X k`. -/
theorem tendsto_algUpperBound_kMeansOptVal {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto (algUpperBound X hk hkn) Filter.atTop (nhds (kMeansOptVal X k)) :=
  (cuttingPlaneRun_converges_and_eventually_optimal hk hkn (isCuttingPlaneRun_alg X hk hkn)).2.1

/-- Because `assignmentSet n k` is finite, there exists an iteration `N₀` after which
`algUpperBound X hk hkn N = kMeansOptVal X k` and `algBestAssign X hk hkn N` is an exact binary
global minimizer of `concaveAssignObj X` on `relaxedAssignmentSet n k`. -/
theorem eventually_algBestAssign_optimal {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      algUpperBound X hk hkn N = kMeansOptVal X k ∧
      algBestAssign X hk hkn N ∈ assignmentSet n k ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) (algBestAssign X hk hkn N) :=
  (cuttingPlaneRun_converges_and_eventually_optimal hk hkn (isCuttingPlaneRun_alg X hk hkn)).2.2

/-- Finite termination for any positive tolerance `0 < ε`: there exists an iteration `N` at which
the stopping condition `algUpperBound X hk hkn N - algLowerBound X hk hkn N < ε` holds, certifying
`concaveAssignObj X (algBestAssign X hk hkn N) - kMeansOptVal X k < ε`. -/
theorem exists_algTermination_of_pos {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      algUpperBound X hk hkn N - algLowerBound X hk hkn N < ε ∧
      algBestAssign X hk hkn N ∈ assignmentSet n k ∧
      concaveAssignObj X (algBestAssign X hk hkn N) - kMeansOptVal X k < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_algGap_zero X hk hkn) ε hε
  have hd := hN N le_rfl
  have hgap_nonneg : 0 ≤ algUpperBound X hk hkn N - algLowerBound X hk hkn N :=
    sub_nonneg.mpr ((algLowerBound_le_kMeansOptVal X hk hkn N).trans
      (kMeansOptVal_le_algUpperBound X hk hkn N))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgap_nonneg] at hd
  have hbest_bin : algBestAssign X hk hkn N ∈ assignmentSet n k :=
    runBestAssign_mem_assignmentSet
      (fun M ↦ ((isCuttingPlaneRun_alg X hk hkn).2.2.2.1 M).1) N
  have hcert : concaveAssignObj X (algBestAssign X hk hkn N) - kMeansOptVal X k < ε := by
    have heq : concaveAssignObj X (algBestAssign X hk hkn N) = algUpperBound X hk hkn N :=
      concaveAssignObj_runBestAssign X (algAssignSol X hk hkn) N
    have hlb := algLowerBound_le_kMeansOptVal X hk hkn N
    linarith
  exact ⟨N, hd, hbest_bin, hcert⟩

end Convergence

/-! ### Intended-domain benchmark and cutting-plane sign-convention counterexample -/

section BenchmarkAndErratum

/-- Concrete 1D benchmark dataset with `n = 3` distinct points `0, 1, 3` in `ℝ¹` (`d = 1`). -/
def benchmarkData : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3

lemma benchmarkData_def :
    benchmarkData = Matrix.of fun _ i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 := rfl

private lemma dataNormSqSum_benchmarkData : dataNormSqSum benchmarkData = 10 := by
  rw [dataNormSqSum_eq_sum_sq, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one]
  norm_num [benchmarkData]

private lemma liftedData_benchmarkData_mul_entries (Γ : Matrix (Fin 3) (Fin 2) ℝ) (j : Fin 2) :
    (liftedData benchmarkData * Γ) 0 j = Γ 1 j + 3 * Γ 2 j ∧
      (liftedData benchmarkData * Γ) 1 j = Γ 0 j + Γ 1 j + Γ 2 j := by
  constructor
  · change (liftedData benchmarkData * Γ) (0 : Fin 1).castSucc j = _
    rw [liftedData_mul_castSucc, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [benchmarkData, Matrix.of_apply]; ring
  · change (liftedData benchmarkData * Γ) (Fin.last 1) j = _
    rw [liftedData_mul_last, colSum_def, Fin.sum_univ_three]

private lemma concaveAssignObj_benchmarkData_eq (Γ : Matrix (Fin 3) (Fin 2) ℝ) :
    concaveAssignObj benchmarkData Γ =
      10 - ((Γ 1 0 + 3 * Γ 2 0) ^ 2 / (Γ 0 0 + Γ 1 0 + Γ 2 0) +
        (Γ 1 1 + 3 * Γ 2 1) ^ 2 / (Γ 0 1 + Γ 1 1 + Γ 2 1)) := by
  rw [concaveAssignObj_def, dataNormSqSum_benchmarkData, Fin.sum_univ_two]
  have hcol (j : Fin 2) :
      ‖colWeightedSum benchmarkData Γ j‖ ^ 2 / colSum Γ j =
        (Γ 1 j + 3 * Γ 2 j) ^ 2 / (Γ 0 j + Γ 1 j + Γ 2 j) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, colWeightedSum_ofLp]
    dsimp only
    rw [Matrix.mul_apply, Fin.sum_univ_three, colSum_def, Fin.sum_univ_three]
    simp only [benchmarkData, Matrix.of_apply]; ring
  rw [hcol 0, hcol 1]

private def benchmarkAssignOpt : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0

private def benchmarkAssignA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | _, _ => 0

private def benchmarkAssignB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | 2, 0 => 1 | 0, 1 => 1 | _, _ => 0

private lemma benchmarkAssignOpt_mem : benchmarkAssignOpt ∈ assignmentSet 3 2 := by
  refine mem_assignmentSet_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchmarkAssignOpt]
  · fin_cases i <;> simp [rowSum_def, benchmarkAssignOpt]
  · fin_cases j <;> norm_num [colSum_def, Fin.sum_univ_three, benchmarkAssignOpt]

private lemma benchmarkAssignA_mem : benchmarkAssignA ∈ assignmentSet 3 2 := by
  refine mem_assignmentSet_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchmarkAssignA]
  · fin_cases i <;> simp [rowSum_def, benchmarkAssignA]
  · fin_cases j <;> norm_num [colSum_def, Fin.sum_univ_three, benchmarkAssignA]

private lemma benchmarkAssignB_mem : benchmarkAssignB ∈ assignmentSet 3 2 := by
  refine mem_assignmentSet_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchmarkAssignB]
  · fin_cases i <;> simp [rowSum_def, benchmarkAssignB]
  · fin_cases j <;> norm_num [colSum_def, Fin.sum_univ_three, benchmarkAssignB]

/-- On `benchmarkData` (`0, 1, 3` in `ℝ¹`) with `k = 2` clusters, the global optimal $k$-means
value equals `1 / 2`, attained by partitioning `{0, 1}` and `{3}`. -/
theorem benchmarkData_kMeansOptVal_eq_half : kMeansOptVal benchmarkData 2 = 1 / 2 := by
  rw [← sInf_concaveAssignObj_assignmentSet_eq_kMeansOptVal (by decide) (by decide) benchmarkData]
  refine IsLeast.csInf_eq ⟨⟨benchmarkAssignOpt, benchmarkAssignOpt_mem, ?_⟩, ?_⟩
  · rw [concaveAssignObj_benchmarkData_eq]; norm_num [benchmarkAssignOpt]
  · rintro _ ⟨Γ, hΓ, rfl⟩
    obtain ⟨hbin, hrow, hcol⟩ := mem_assignmentSet_iff.mp hΓ
    have hr0 : Γ 0 0 + Γ 0 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 0
    have hr1 : Γ 1 0 + Γ 1 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 1
    have hr2 : Γ 2 0 + Γ 2 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 2
    have hc0 : 1 ≤ Γ 0 0 + Γ 1 0 + Γ 2 0 := by simpa [colSum_def, Fin.sum_univ_three] using hcol 0
    have hc1 : 1 ≤ Γ 0 1 + Γ 1 1 + Γ 2 1 := by simpa [colSum_def, Fin.sum_univ_three] using hcol 1
    rw [concaveAssignObj_benchmarkData_eq]
    have h01 : Γ 0 1 = 1 - Γ 0 0 := by linarith
    have h11 : Γ 1 1 = 1 - Γ 1 0 := by linarith
    have h21 : Γ 2 1 = 1 - Γ 2 0 := by linarith
    rw [h01, h11, h21] at hc1 ⊢
    rcases hbin 0 0 with h0 | h0 <;> rcases hbin 1 0 with h1 | h1 <;>
      rcases hbin 2 0 with h2 | h2 <;> simp only [h0, h1, h2] at hc0 hc1 ⊢ <;> linarith

private lemma liftedObjective_benchmarkData_eq (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    liftedObjective benchmarkData Z = 10 - (Z 0 0 ^ 2 / Z 1 0 + Z 0 1 ^ 2 / Z 1 1) := by
  rw [liftedObjective_def, dataNormSqSum_benchmarkData, Fin.sum_univ_two, colTerm_eq, colTerm_eq,
    Fin.sum_univ_one, Fin.sum_univ_one]
  change 10 + (-Z 0 0 ^ 2 / Z 1 0 + -Z 0 1 ^ 2 / Z 1 1) = _
  ring

private lemma benchmarkData_simplexBounds :
    (∀ j : Fin 2, simplexLowerBound benchmarkData 2 0 j = 0) ∧
      (∀ j : Fin 2, simplexLowerBound benchmarkData 2 1 j = 1) ∧
      simplexDiagBound benchmarkData 2 = 7 := by
  have hA_rel := assignmentSet_subset_relaxed benchmarkAssignA_mem
  have hB_rel := assignmentSet_subset_relaxed benchmarkAssignB_mem
  have hne : (relaxedAssignmentSet 3 2).Nonempty := ⟨benchmarkAssignA, hA_rel⟩
  have hrow0 (j : Fin 2) : simplexLowerBound benchmarkData 2 0 j = 0 := by
    refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
    · have hcont : Continuous (fun Γ : Matrix (Fin 3) (Fin 2) ℝ ↦
          (liftedData benchmarkData * Γ) 0 j) := by simp only [Matrix.mul_apply]; fun_prop
      have hbdd := ((isCompact_relaxedAssignmentSet 3 2).image hcont).bddBelow
      fin_cases j
      · refine (csInf_le hbdd ⟨benchmarkAssignA, hA_rel, rfl⟩).trans ?_
        change (liftedData benchmarkData * benchmarkAssignA) 0 0 ≤ 0
        rw [(liftedData_benchmarkData_mul_entries benchmarkAssignA 0).1]
        norm_num [benchmarkAssignA]
      · refine (csInf_le hbdd ⟨benchmarkAssignB, hB_rel, rfl⟩).trans ?_
        change (liftedData benchmarkData * benchmarkAssignB) 0 1 ≤ 0
        rw [(liftedData_benchmarkData_mul_entries benchmarkAssignB 1).1]
        norm_num [benchmarkAssignB]
    · rintro _ ⟨Γ, hΓ, rfl⟩
      have hIcc := (mem_relaxedAssignmentSet_iff.mp hΓ).1
      dsimp only
      rw [(liftedData_benchmarkData_mul_entries Γ j).1]
      linarith [(hIcc 1 j).1, (hIcc 2 j).1]
  have hrow1 (j : Fin 2) : simplexLowerBound benchmarkData 2 1 j = 1 := by
    refine le_antisymm ?_ (one_le_simplexLowerBound_last benchmarkData (by decide) (by decide) j)
    have hcont : Continuous (fun Γ : Matrix (Fin 3) (Fin 2) ℝ ↦
        (liftedData benchmarkData * Γ) 1 j) := by simp only [Matrix.mul_apply]; fun_prop
    have hbdd := ((isCompact_relaxedAssignmentSet 3 2).image hcont).bddBelow
    fin_cases j
    · refine (csInf_le hbdd ⟨benchmarkAssignA, hA_rel, rfl⟩).trans ?_
      change (liftedData benchmarkData * benchmarkAssignA) 1 0 ≤ 1
      rw [(liftedData_benchmarkData_mul_entries benchmarkAssignA 0).2]
      norm_num [benchmarkAssignA]
    · refine (csInf_le hbdd ⟨benchmarkAssignB, hB_rel, rfl⟩).trans ?_
      change (liftedData benchmarkData * benchmarkAssignB) 1 1 ≤ 1
      rw [(liftedData_benchmarkData_mul_entries benchmarkAssignB 1).2]
      norm_num [benchmarkAssignB]
  have hdiag : simplexDiagBound benchmarkData 2 = 7 := by
    have himg : (fun Γ ↦ frobInner (onesMat 2 2) (liftedData benchmarkData * Γ)) ''
        relaxedAssignmentSet 3 2 = {7} := by
      refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne.image _, ?_⟩
      rintro _ ⟨Γ, hΓ, rfl⟩
      have hrow := (mem_relaxedAssignmentSet_iff.mp hΓ).2.1
      have hr0 : Γ 0 0 + Γ 0 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 0
      have hr1 : Γ 1 0 + Γ 1 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 1
      have hr2 : Γ 2 0 + Γ 2 1 = 1 := by simpa [rowSum_def, Fin.sum_univ_two] using hrow 2
      dsimp only
      rw [frobInner_onesMat_left, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        (liftedData_benchmarkData_mul_entries Γ 0).1, (liftedData_benchmarkData_mul_entries Γ 1).1,
        (liftedData_benchmarkData_mul_entries Γ 0).2, (liftedData_benchmarkData_mul_entries Γ 1).2]
      linarith
    rw [simplexDiagBound_def, himg, csSup_singleton]
  exact ⟨hrow0, hrow1, hdiag⟩

/-- Concrete sign-convention counterexample on `benchmarkData` (`k = 2`): initial relaxed minimizers
`Z₀` and LP cut minimizers `Γ₀` exist, and for every `Z₀ ∈ boundingSimplex benchmarkData 2`
minimizing `liftedObjective benchmarkData` on `boundingSimplex benchmarkData 2` and every LP cut
minimizer `Γ₀`, `Z₀ ∉ projectedFeasibleSet benchmarkData 2`, the un-negated inequality
`frobInner (localGradient Z₀) Z ≤ lpCutVal benchmarkData 2 (localGradient Z₀)` strictly admits `Z₀`
while strictly excluding a feasible point `Z_feas ∈ projectedFeasibleSet benchmarkData 2`, whereas
`SatisfiesGradientCut benchmarkData Z₀ Γ₀` contains all of `projectedFeasibleSet benchmarkData 2`
and strictly cuts off `Z₀`. -/
theorem erratum_unnegated_cut_sign_counterexample :
    (∃ Z₀ ∈ boundingSimplex benchmarkData 2,
      ∃ Γ₀ : Matrix (Fin 3) (Fin 2) ℝ,
        IsMinOn (liftedObjective benchmarkData) (boundingSimplex benchmarkData 2) Z₀ ∧
        IsLpCutMinimizer benchmarkData (localGradient Z₀) Γ₀) ∧
    ∀ Z₀ ∈ boundingSimplex benchmarkData 2,
      ∀ Γ₀ : Matrix (Fin 3) (Fin 2) ℝ,
        IsMinOn (liftedObjective benchmarkData) (boundingSimplex benchmarkData 2) Z₀ →
        IsLpCutMinimizer benchmarkData (localGradient Z₀) Γ₀ →
          liftedObjective benchmarkData Z₀ < kMeansOptVal benchmarkData 2 ∧
          Z₀ ∉ projectedFeasibleSet benchmarkData 2 ∧
          frobInner (localGradient Z₀) Z₀ < lpCutVal benchmarkData 2 (localGradient Z₀) ∧
          (∃ Z_feas ∈ projectedFeasibleSet benchmarkData 2,
            lpCutVal benchmarkData 2 (localGradient Z₀) <
              frobInner (localGradient Z₀) Z_feas) ∧
          (∀ Z ∈ projectedFeasibleSet benchmarkData 2,
            SatisfiesGradientCut benchmarkData Z₀ Γ₀ Z) ∧
          ¬ SatisfiesGradientCut benchmarkData Z₀ Γ₀ Z₀ := by
  have hRun := isCuttingPlaneRun_alg benchmarkData (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  refine ⟨⟨algRelaxedSol benchmarkData (by decide) (by decide) 0, hRun.1 ▸ hRun.2.1 0,
    algAssignSol benchmarkData (by decide) (by decide) 0, hRun.1 ▸ hRun.2.2.1 0,
    hRun.2.2.2.1 0⟩, fun Z₀ hZ₀ Γ₀ hZ₀_min hΓ₀ ↦ ?_⟩
  obtain ⟨hb0, hb1, hbdiag⟩ := benchmarkData_simplexBounds
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun s j ↦ if s = 0 ∧ j = 0 then 5 else if s = 0 then 0 else 1
  have hW_mem : W ∈ boundingSimplex benchmarkData 2 := by
    refine ⟨fun s j ↦ ?_, ?_⟩
    · fin_cases s <;> fin_cases j <;> simp [hb0, hb1, W]
    · rw [hbdiag, frobInner_onesMat_left, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [W]
  have hZ₀_le : liftedObjective benchmarkData Z₀ ≤ -15 := by
    have hW_obj : liftedObjective benchmarkData W = -15 := by
      rw [liftedObjective_benchmarkData_eq]; norm_num [W]
    exact hW_obj ▸ hZ₀_min hW_mem
  have hZ₀_lt_opt : liftedObjective benchmarkData Z₀ < kMeansOptVal benchmarkData 2 := by
    rw [benchmarkData_kMeansOptVal_eq_half]; linarith
  have hZ₀_pos := countPart_pos_of_mem_boundingSimplex (by decide) (by decide) hZ₀
  obtain ⟨hZ₀_notF, hZ₀_notCut⟩ :=
    notMem_projectedFeasibleSet_and_not_cut_of_lt_opt hZ₀_pos hΓ₀ hZ₀_lt_opt
  obtain ⟨hopt_le, hmul_eq⟩ := kMeansOptVal_le_of_isLpCutMinimizer hΓ₀
  have hsep := (not_satisfiesGradientCut_of_lt hZ₀_pos (assignmentSet_subset_relaxed hΓ₀.1)
    (hZ₀_lt_opt.trans_le (hmul_eq ▸ hopt_le))).1
  have hstrict_unneg :
      frobInner (localGradient Z₀) Z₀ < lpCutVal benchmarkData 2 (localGradient Z₀) := by
    rw [← frobInner_eq_lpCutVal_of_isLpCutMinimizer hΓ₀]
    rw [frobInner_sub_right] at hsep; linarith
  have hex_feas : ∃ Z_feas ∈ projectedFeasibleSet benchmarkData 2,
      lpCutVal benchmarkData 2 (localGradient Z₀) < frobInner (localGradient Z₀) Z_feas := by
    have hz00 : 0 ≤ Z₀ 0 0 := hb0 0 ▸ hZ₀.1 0 0
    have hz01 : 0 ≤ Z₀ 0 1 := hb0 1 ▸ hZ₀.1 0 1
    have hc0 : 1 ≤ Z₀ 1 0 := hb1 0 ▸ hZ₀.1 1 0
    have hc1 : 1 ≤ Z₀ 1 1 := hb1 1 ▸ hZ₀.1 1 1
    have hsum7 : Z₀ 0 0 + Z₀ 0 1 + (Z₀ 1 0 + Z₀ 1 1) ≤ 7 := by
      have hd := hbdiag ▸ hZ₀.2
      rwa [frobInner_onesMat_left, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hd
    let u₀ : ℝ := Z₀ 0 0 / Z₀ 1 0
    let u₁ : ℝ := Z₀ 0 1 / Z₀ 1 1
    have hu_ne : u₀ ≠ u₁ := by
      intro hueq
      have hc0_ne : Z₀ 1 0 ≠ 0 := by linarith
      have hc1_ne : Z₀ 1 1 ≠ 0 := by linarith
      have hz00_eq : Z₀ 0 0 = Z₀ 1 0 * u₀ := by simp [u₀, mul_div_cancel₀ _ hc0_ne]
      have hz01_eq : Z₀ 0 1 = Z₀ 1 1 * u₀ := by rw [hueq]; simp [u₁, mul_div_cancel₀ _ hc1_ne]
      let C : ℝ := Z₀ 1 0 + Z₀ 1 1
      have hC_ge : 2 ≤ C := by dsimp [C]; linarith
      have hCu_le : C * u₀ ≤ 7 - C := by
        have : Z₀ 0 0 + Z₀ 0 1 = C * u₀ := by rw [hz00_eq, hz01_eq]; ring
        linarith
      have hCu_sq : (C * u₀) ^ 2 ≤ (7 - C) ^ 2 :=
        sq_le_sq' (by nlinarith [div_nonneg hz00 (by linarith : 0 ≤ Z₀ 1 0)]) hCu_le
      have hdiv_le : Z₀ 0 0 ^ 2 / Z₀ 1 0 + Z₀ 0 1 ^ 2 / Z₀ 1 1 ≤ 25 / 2 := by
        have hsimpl : Z₀ 0 0 ^ 2 / Z₀ 1 0 + Z₀ 0 1 ^ 2 / Z₀ 1 1 = (C * u₀) ^ 2 / C := by
          rw [hz00_eq, hz01_eq]; dsimp [C]; field_simp [hc0_ne, hc1_ne]
        rw [hsimpl, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      rw [liftedObjective_benchmarkData_eq] at hZ₀_le
      linarith
    let Z_b := liftedData benchmarkData * benchmarkAssignB
    let Z_opt := liftedData benchmarkData * benchmarkAssignOpt
    have hZb_F : Z_b ∈ projectedFeasibleSet benchmarkData 2 :=
      ⟨benchmarkAssignB, assignmentSet_subset_relaxed benchmarkAssignB_mem, rfl⟩
    have hZopt_F : Z_opt ∈ projectedFeasibleSet benchmarkData 2 :=
      ⟨benchmarkAssignOpt, assignmentSet_subset_relaxed benchmarkAssignOpt_mem, rfl⟩
    have hdiff : frobInner (localGradient Z₀) Z_b - frobInner (localGradient Z₀) Z_opt =
        -6 * (u₀ - u₁) := by
      have hg00 : localGradient Z₀ 0 0 = -2 * u₀ := by
        simpa [u₀, neg_div, mul_div_assoc] using localGradient_castSucc Z₀ 0 0
      have hg01 : localGradient Z₀ 0 1 = -2 * u₁ := by
        simpa [u₁, neg_div, mul_div_assoc] using localGradient_castSucc Z₀ 0 1
      have hg10 : localGradient Z₀ 1 0 = u₀ ^ 2 := by
        simpa [u₀, Fin.sum_univ_one, div_pow] using localGradient_last Z₀ 0
      have hg11 : localGradient Z₀ 1 1 = u₁ ^ 2 := by
        simpa [u₁, Fin.sum_univ_one, div_pow] using localGradient_last Z₀ 1
      dsimp only [Z_b, Z_opt]
      rw [frobInner_def, frobInner_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hg00, hg01, hg10, hg11,
        (liftedData_benchmarkData_mul_entries benchmarkAssignB 0).1,
        (liftedData_benchmarkData_mul_entries benchmarkAssignB 1).1,
        (liftedData_benchmarkData_mul_entries benchmarkAssignB 0).2,
        (liftedData_benchmarkData_mul_entries benchmarkAssignB 1).2,
        (liftedData_benchmarkData_mul_entries benchmarkAssignOpt 0).1,
        (liftedData_benchmarkData_mul_entries benchmarkAssignOpt 1).1,
        (liftedData_benchmarkData_mul_entries benchmarkAssignOpt 0).2,
        (liftedData_benchmarkData_mul_entries benchmarkAssignOpt 1).2]
      norm_num [benchmarkAssignB, benchmarkAssignOpt]; ring
    have hval_ne : frobInner (localGradient Z₀) Z_b ≠ frobInner (localGradient Z₀) Z_opt :=
      fun heq ↦ hu_ne (by linarith)
    have hle_b := (satisfiesGradientCut_iff_lpCutVal_le hΓ₀).mp
      (satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ₀ hZb_F)
    have hle_opt := (satisfiesGradientCut_iff_lpCutVal_le hΓ₀).mp
      (satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ₀ hZopt_F)
    by_cases hbe : lpCutVal benchmarkData 2 (localGradient Z₀) = frobInner (localGradient Z₀) Z_b
    · exact ⟨Z_opt, hZopt_F, lt_of_le_of_ne hle_opt (hbe ▸ hval_ne)⟩
    · exact ⟨Z_b, hZb_F, lt_of_le_of_ne hle_b hbe⟩
  exact ⟨hZ₀_lt_opt, hZ₀_notF, hstrict_unneg, hex_feas,
    fun Z hZ ↦ satisfiesGradientCut_of_mem_projectedFeasibleSet hΓ₀ hZ, hZ₀_notCut⟩

end BenchmarkAndErratum

end Papers.arxiv_2402_13595

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, R. Mitchell Hughes,
George Rudolph, Mark A. Abramson, and Daniel Razo, "Branch and Bound to Assess Stability
of Regression Coefficients in Uncertain Models", arXiv:2408.09634 (v1, 2024-08-18),
https://arxiv.org/abs/2408.09634. Original paper copyright (c) 2024 Brian Knaeble,
R. Mitchell Hughes, George Rudolph, Mark A. Abramson, and Daniel Razo, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2408_09634.SensitivityInterval
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Branch-and-Bound Search, Exactness Against Brute Force, and Partial Identification

Formalization of Section 2 Equations (4)--(6) and Algorithm 1 (`\textproc{Bounds}`), Section 1
causal DAG partial identification under back-door admissibility (`Digraph.IsBackDoorSet`), Section 3
Table 3 brute-force counts, Section 4 covariate-interaction counts, and concrete `Fin 4`
non-vacuity witnesses from Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson,
and Daniel Razo, *"Branch and Bound to Assess Stability of Regression Coefficients in Uncertain
Models"* (`arXiv:2408.09634v1`).

## Main declarations

- `Papers.arxiv_2408_09634.updateLower`, `Papers.arxiv_2408_09634.updateUpper`,
  `Papers.arxiv_2408_09634.HasPotential`, `Papers.arxiv_2408_09634.branchScore`,
  `Papers.arxiv_2408_09634.selectBranchCovariate`, `Papers.arxiv_2408_09634.queueMeasure`,
  `Papers.arxiv_2408_09634.boundsQueueLoop`, `Papers.arxiv_2408_09634.bounds`: Equations
  (4)--(6) and the terminating FIFO branch-and-bound algorithm (`\label{alg:bounds}`).
- `Papers.arxiv_2408_09634.bruteForceMin`, `Papers.arxiv_2408_09634.bruteForceMax`,
  `Papers.arxiv_2408_09634.not_hasPotential_after_update_of_isEmpty`,
  `Papers.arxiv_2408_09634.mem_Icc_of_not_hasPotential`,
  `Papers.arxiv_2408_09634.bounds_lower_le_adjSlope`,
  `Papers.arxiv_2408_09634.adjSlope_le_bounds_upper`,
  `Papers.arxiv_2408_09634.exists_adjSlope_eq_bounds_lower`,
  `Papers.arxiv_2408_09634.exists_adjSlope_eq_bounds_upper`,
  `Papers.arxiv_2408_09634.bounds_fst_eq_bruteForceMin`,
  `Papers.arxiv_2408_09634.bounds_snd_eq_bruteForceMax`: pruning soundness, global bound
  soundness, achievability, and exact equivalence with brute-force search over $2^p$ subsets.
- `Papers.arxiv_2408_09634.causal_effect_mem_bounds_of_exists_admissible`: partial identification
  whenever some measured covariate subset satisfies Pearl's back-door criterion
  (`Digraph.IsBackDoorSet`).
- `Papers.arxiv_2408_09634.card_covariate_models_eq_two_pow`,
  `Papers.arxiv_2408_09634.table3_bruteForce_queue_counts`,
  `Papers.arxiv_2408_09634.nhanes2_covariate_count`,
  `Papers.arxiv_2408_09634.branch_and_bound_fin_four_witness`,
  `Papers.arxiv_2408_09634.causal_partial_identification_fin_four_witness`: Section 3 and 4
  combinatorial counts and concrete `Fin 4` regression and causal-DAG non-vacuity witnesses.

## Source correspondence

From `main.tex` (`arXiv:2408.09634v1`):

- `\label{recops}`, `\label{pot}`, `\label{bstar}`, `\label{alg:bounds}` (Section 2,
  Equations (4)--(6) and Algorithm 1, lines 183--260):
  `updateLower`, `updateUpper`, `HasPotential`, `not_hasPotential_after_update_of_isEmpty`,
  `mem_Icc_of_not_hasPotential`, `branchScore`, `selectBranchCovariate`, `boundsQueueLoop`,
  `bounds`, `bounds_lower_le_adjSlope`, `adjSlope_le_bounds_upper`,
  `exists_adjSlope_eq_bounds_lower`, `exists_adjSlope_eq_bounds_upper`,
  `bounds_fst_eq_bruteForceMin`, `bounds_snd_eq_bruteForceMax`.
- `\label{introduction}`, `\label{results}`, `\label{tab3}`, `\label{applications}` (Sections 1, 3,
  and 4, lines 82--93, 264, 323--362):
  `card_covariate_models_eq_two_pow`, `causal_effect_mem_bounds_of_exists_admissible`,
  `table3_bruteForce_queue_counts`, `nhanes2_covariate_count`,
  `branch_and_bound_fin_four_witness`, `causal_partial_identification_fin_four_witness`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_09634

/-! ### Section 2, Equations (4)--(6) and Algorithm 1 (`\label{alg:bounds}`): Branch and Bound -/

section BranchAndBoundAlgorithm

variable {ι κ α γ : Type*} [Fintype ι]

/-- **Section 2, Equation (4), First Update** (`\label{recops}`, Algorithm 1 line 10):
$\mathrm{lower}(\beta_{x, y; \cdot}) \gets \min\{\mathrm{lower}(\beta_{x, y; \cdot}),
\beta_{x - \hat{x}_w, y - \hat{y}_w}\}$. -/
noncomputable def updateLower [Fintype α] [DecidableEq α] (low : ℝ) (x y : ι → ℝ)
    (w : Matrix ι α ℝ) : ℝ :=
  min low (simpleSlope (residualVec w x) (residualVec w y))

lemma updateLower_def [Fintype α] [DecidableEq α] (low : ℝ) (x y : ι → ℝ) (w : Matrix ι α ℝ) :
    updateLower low x y w = min low (simpleSlope (residualVec w x) (residualVec w y)) := by rfl

/-- **Section 2, Equation (4), Second Update** (`\label{recops}`, Algorithm 1 line 11):
$\mathrm{upper}(\beta_{x, y; \cdot}) \gets \max\{\mathrm{upper}(\beta_{x, y; \cdot}),
\beta_{x - \hat{x}_w, y - \hat{y}_w}\}$. -/
noncomputable def updateUpper [Fintype α] [DecidableEq α] (up : ℝ) (x y : ι → ℝ)
    (w : Matrix ι α ℝ) : ℝ :=
  max up (simpleSlope (residualVec w x) (residualVec w y))

lemma updateUpper_def [Fintype α] [DecidableEq α] (up : ℝ) (x y : ι → ℝ) (w : Matrix ι α ℝ) :
    updateUpper up x y w = max up (simpleSlope (residualVec w x) (residualVec w y)) := by rfl

/-- **Section 2, Equation (5)** (`\label{pot}`, Algorithm 1 line 12, Section 5 line 372):
candidate block $z$ has *potential* given $w$ and the current bounds `(low, up)` when
$l(w, z) < \mathrm{low}$ or $u(w, z) > \mathrm{up}$. -/
def HasPotential [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (low up : ℝ) : Prop :=
  lowerBound x y w z < low ∨ up < upperBound x y w z

noncomputable instance instDecidableHasPotential [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ)
    (low up : ℝ) : Decidable (HasPotential x y w z low up) :=
  Classical.propDecidable _

lemma hasPotential_def [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (low up : ℝ) :
    HasPotential x y w z low up = (lowerBound x y w z < low ∨ up < upperBound x y w z) := by rfl

@[simp, grind =]
lemma hasPotential_iff [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (low up : ℝ) :
    HasPotential x y w z low up ↔ lowerBound x y w z < low ∨ up < upperBound x y w z := by rfl

lemma not_hasPotential_iff [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (low up : ℝ) :
    ¬ HasPotential x y w z low up ↔ low ≤ lowerBound x y w z ∧ upperBound x y w z ≤ up := by
  rw [hasPotential_iff, not_or, not_lt, not_lt]

/-- After updating `low` and `up` via Equation (4), an empty candidate matrix `z` (`[IsEmpty γ]`)
never has potential. -/
theorem not_hasPotential_after_update_of_isEmpty [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [IsEmpty γ] {x : ι → ℝ} (y : ι → ℝ)
    {w : Matrix ι α ℝ} (z : Matrix ι γ ℝ) (hrx : residualVec w x ≠ 0) (low up : ℝ) :
    ¬ HasPotential x y w z (updateLower low x y w) (updateUpper up x y w) := by
  rw [not_hasPotential_iff, lowerBound_of_isEmpty y z hrx, upperBound_of_isEmpty y z hrx,
    updateLower_def, updateUpper_def]
  exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Pruning Soundness Theorem**: when $(w, z) = (s[, I_w], s[, I_z])$ lacks potential with
respect to `(low, up)`, every model extension $I_w \cup I_{\tilde{z}}$ with $I_{\tilde{z}} \subseteq
I_z$ has its adjusted slope inside $[\mathrm{low}, \mathrm{up}]$. -/
theorem mem_Icc_of_not_hasPotential [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hdisj : Disjoint I_w I_z) (hsub : I_ztilde ⊆ I_z)
    {x : ι → ℝ} (y : ι → ℝ) {low up : ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det)
    (hnp : ¬ HasPotential x y (submatrixCols s I_w) (submatrixCols s I_z) low up) :
    low ≤ adjSlope x y (submatrixCols s (I_w ∪ I_ztilde)) ∧
      adjSlope x y (submatrixCols s (I_w ∪ I_ztilde)) ≤ up := by
  obtain ⟨hlow, hup⟩ := (not_hasPotential_iff _ _ _ _ _ _).mp hnp
  exact ⟨hlow.trans (lowerBound_le_adjSlope_submatrixCols s hdisj hsub y h),
    (adjSlope_submatrixCols_le_upperBound s hdisj hsub y h).trans hup⟩

/-- **Section 2, Equation (6) Objective** (`\label{bstar}`, Algorithm 1 line 13): absolute product
of residual correlations $|\rho_{z_i - \hat{z_i}_w, x - \hat{x}_w}
\rho_{z_i - \hat{z_i}_w, y - \hat{y}_w}|$ used to prioritize the branching covariate $z_\star \in
I_z$. -/
noncomputable def branchScore [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I_w : Finset κ) (i : κ) : ℝ :=
  |vecCorr (residualVec (submatrixCols s I_w) (fun r ↦ s r i))
      (residualVec (submatrixCols s I_w) x) *
    vecCorr (residualVec (submatrixCols s I_w) (fun r ↦ s r i))
      (residualVec (submatrixCols s I_w) y)|

lemma branchScore_def [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I_w : Finset κ) (i : κ) :
    branchScore x y s I_w i =
      |vecCorr (residualVec (submatrixCols s I_w) (fun r ↦ s r i))
          (residualVec (submatrixCols s I_w) x) *
        vecCorr (residualVec (submatrixCols s I_w) (fun r ↦ s r i))
          (residualVec (submatrixCols s I_w) y)| := by rfl

/-- **Section 2, Equation (6) Selector** (`\label{bstar}`, Algorithm 1 line 13):
$z_\star = \mathrm{argmax}_{z_i \in I_z} |\rho_{z_i - \hat{z_i}_w, x - \hat{x}_w}
\rho_{z_i - \hat{z_i}_w, y - \hat{y}_w}|$. -/
noncomputable def selectBranchCovariate [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I_w I_z : Finset κ) (hIz : I_z.Nonempty) : κ :=
  (I_z.exists_max_image (branchScore x y s I_w) hIz).choose

theorem selectBranchCovariate_mem [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I_w I_z : Finset κ) (hIz : I_z.Nonempty) :
    selectBranchCovariate x y s I_w I_z hIz ∈ I_z :=
  (I_z.exists_max_image (branchScore x y s I_w) hIz).choose_spec.1

theorem branchScore_le_selectBranchCovariate [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I_w I_z : Finset κ) (hIz : I_z.Nonempty) {i : κ} (hi : i ∈ I_z) :
    branchScore x y s I_w i ≤
      branchScore x y s I_w (selectBranchCovariate x y s I_w I_z hIz) :=
  (I_z.exists_max_image (branchScore x y s I_w) hIz).choose_spec.2 i hi

omit [Fintype ι] in
/-- Termination potential $\sum_{(I_w, I_z) \in \mathrm{frontier}} 3^{|I_z|}$ for the FIFO queue
`frontier` in Algorithm 1 (`\label{alg:bounds}`). -/
def queueMeasure (frontier : List (Finset κ × Finset κ)) : ℕ :=
  (frontier.map fun node ↦ 3 ^ node.2.card).sum

omit [Fintype ι] in
@[simp]
lemma queueMeasure_nil : queueMeasure ([] : List (Finset κ × Finset κ)) = 0 := by rfl

omit [Fintype ι] in
@[simp]
lemma queueMeasure_cons (node : Finset κ × Finset κ) (rest : List (Finset κ × Finset κ)) :
    queueMeasure (node :: rest) = 3 ^ node.2.card + queueMeasure rest := by rfl

omit [Fintype ι] in
lemma queueMeasure_append (l₁ l₂ : List (Finset κ × Finset κ)) :
    queueMeasure (l₁ ++ l₂) = queueMeasure l₁ + queueMeasure l₂ := by
  simp [queueMeasure]

omit [Fintype ι] in
private lemma queueMeasure_branch_lt [DecidableEq κ] (I_w I_z : Finset κ)
    (rest : List (Finset κ × Finset κ)) {z_star : κ} (hz : z_star ∈ I_z) :
    queueMeasure (rest ++ [(I_w, I_z.erase z_star), (insert z_star I_w, I_z.erase z_star)]) <
      queueMeasure ((I_w, I_z) :: rest) := by
  have hcard : (I_z.erase z_star).card + 1 = I_z.card := Finset.card_erase_add_one hz
  set k := (I_z.erase z_star).card
  have hk_pos : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hpow : 3 ^ I_z.card = 3 * 3 ^ k := by rw [← hcard, pow_succ']
  rw [queueMeasure_append, queueMeasure_cons]
  simp only [queueMeasure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change (rest.map fun node ↦ 3 ^ node.2.card).sum + (3 ^ k + 3 ^ k) <
    3 ^ I_z.card + (rest.map fun node ↦ 3 ^ node.2.card).sum
  rw [hpow]; omega

omit [Fintype ι] in
private lemma queueMeasure_tail_lt (I_w I_z : Finset κ) (rest : List (Finset κ × Finset κ)) :
    queueMeasure rest < queueMeasure ((I_w, I_z) :: rest) := by
  change queueMeasure rest < 3 ^ I_z.card + queueMeasure rest
  have : 0 < 3 ^ I_z.card := Nat.pos_of_ne_zero (by positivity)
  omega

/-- **Algorithm 1 FIFO Queue Loop** (`\label{alg:bounds}`, lines 244--255): pops `(I_w, I_z)` from
the front of `frontier`, updates `low` and `up` via Equation (4), checks potential via Equation (5),
and when potential holds selects $z_\star \in I_z$ via Equation (6) and pushes
`(I_w, I_z \ {z_star})` and `(I_w ∪ {z_star}, I_z \ {z_star})` to the back of `frontier`. -/
noncomputable def boundsQueueLoop [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (low up : ℝ) (frontier : List (Finset κ × Finset κ)) : ℝ × ℝ :=
  match frontier with
  | [] => (low, up)
  | (I_w, I_z) :: rest =>
    let w := submatrixCols s I_w
    let z := submatrixCols s I_z
    let low' := updateLower low x y w
    let up' := updateUpper up x y w
    if h : HasPotential x y w z low' up' ∧ I_z.Nonempty then
      let z_star := selectBranchCovariate x y s I_w I_z h.2
      boundsQueueLoop x y s low' up'
        (rest ++ [(I_w, I_z.erase z_star), (insert z_star I_w, I_z.erase z_star)])
    else
      boundsQueueLoop x y s low' up' rest
termination_by queueMeasure frontier
decreasing_by
  · exact queueMeasure_branch_lt I_w I_z rest (selectBranchCovariate_mem x y s I_w I_z h.2)
  · exact queueMeasure_tail_lt I_w I_z rest

@[simp]
theorem boundsQueueLoop_nil [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) (low up : ℝ) :
    boundsQueueLoop x y s low up [] = (low, up) := by
  rw [boundsQueueLoop]

/-- **Algorithm 1 (`\textproc{Bounds}(x, y, s)`, `\label{alg:bounds}`)**: initializes
$\mathrm{lower} = \mathrm{upper} = \beta_{x, y; \emptyset}$ and `frontier = [(∅, univ)]`, and runs
the branch-and-bound FIFO queue loop until `frontier` is empty. -/
noncomputable def bounds [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) : ℝ × ℝ :=
  boundsQueueLoop x y s (simpleSlope x y) (simpleSlope x y) [(∅, Finset.univ)]

lemma bounds_def [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) :
    bounds x y s =
      boundsQueueLoop x y s (simpleSlope x y) (simpleSlope x y) [(∅, Finset.univ)] := by rfl

/-- Brute-force minimum adjusted slope coefficient over all $2^p$ covariate subsets `I : Finset κ`
(Section 3, `BF`). -/
noncomputable def bruteForceMin [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset κ)).image fun I ↦ adjSlope x y (submatrixCols s I)).min'
    (by simp)

lemma bruteForceMin_def [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) :
    bruteForceMin x y s =
      ((Finset.univ : Finset (Finset κ)).image fun I ↦ adjSlope x y (submatrixCols s I)).min'
        (by simp) := by rfl

/-- Brute-force maximum adjusted slope coefficient over all $2^p$ covariate subsets `I : Finset κ`
(Section 3, `BF`). -/
noncomputable def bruteForceMax [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset κ)).image fun I ↦ adjSlope x y (submatrixCols s I)).max'
    (by simp)

lemma bruteForceMax_def [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ) :
    bruteForceMax x y s =
      ((Finset.univ : Finset (Finset κ)).image fun I ↦ adjSlope x y (submatrixCols s I)).max'
        (by simp) := by rfl

theorem bruteForceMin_le_adjSlope [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I : Finset κ) :
    bruteForceMin x y s ≤ adjSlope x y (submatrixCols s I) := by
  rw [bruteForceMin_def]
  exact Finset.min'_le _ (adjSlope x y (submatrixCols s I))
    (Finset.mem_image_of_mem (fun J ↦ adjSlope x y (submatrixCols s J)) (Finset.mem_univ I))

theorem adjSlope_le_bruteForceMax [Fintype κ] [DecidableEq κ] (x y : ι → ℝ) (s : Matrix ι κ ℝ)
    (I : Finset κ) :
    adjSlope x y (submatrixCols s I) ≤ bruteForceMax x y s := by
  rw [bruteForceMax_def]
  exact Finset.le_max' _ (adjSlope x y (submatrixCols s I))
    (Finset.mem_image_of_mem (fun J ↦ adjSlope x y (submatrixCols s J)) (Finset.mem_univ I))

/-- Loop invariant for `boundsQueueLoop`. -/
private theorem boundsQueueLoop_invariant [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    ∀ (n : ℕ) (frontier : List (Finset κ × Finset κ)) (low up : ℝ),
      queueMeasure frontier = n →
      (∀ node ∈ frontier, Disjoint node.1 node.2) →
      (∃ I_min : Finset κ, low = adjSlope x y (submatrixCols s I_min)) →
      (∃ I_max : Finset κ, up = adjSlope x y (submatrixCols s I_max)) →
      (∀ I : Finset κ,
        (low ≤ adjSlope x y (submatrixCols s I) ∧ adjSlope x y (submatrixCols s I) ≤ up) ∨
        ∃ node ∈ frontier, node.1 ⊆ I ∧ I ⊆ node.1 ∪ node.2) →
      (∃ I_min : Finset κ,
        (boundsQueueLoop x y s low up frontier).1 = adjSlope x y (submatrixCols s I_min)) ∧
      (∃ I_max : Finset κ,
        (boundsQueueLoop x y s low up frontier).2 = adjSlope x y (submatrixCols s I_max)) ∧
      (∀ I : Finset κ,
        (boundsQueueLoop x y s low up frontier).1 ≤ adjSlope x y (submatrixCols s I) ∧
          adjSlope x y (submatrixCols s I) ≤ (boundsQueueLoop x y s low up frontier).2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro frontier low up hmeas hdisj hmin hmax hcov
    rcases frontier with _ | ⟨⟨I_w, I_z⟩, rest⟩
    · rw [boundsQueueLoop_nil]
      refine ⟨hmin, hmax, fun I ↦ ?_⟩
      rcases hcov I with hI | ⟨_, hmem, _⟩
      · exact hI
      · cases hmem
    · set w := submatrixCols s I_w
      set z := submatrixCols s I_z
      set low' := updateLower low x y w
      set up' := updateUpper up x y w
      have hw_aug : IsUnit (ProbabilityTheory.gramMatrix (augDesign x w)).det :=
        isUnit_det_gramMatrix_augDesign_submatrixCols_of_full x s h I_w
      have hβ_w : simpleSlope (residualVec w x) (residualVec w y) = adjSlope x y w :=
        (adjSlope_eq_simpleSlope_residualVec hw_aug y).symm
      have hmin' : ∃ I_min : Finset κ, low' = adjSlope x y (submatrixCols s I_min) := by
        obtain ⟨I_min, rfl⟩ := hmin
        rcases min_choice (adjSlope x y (submatrixCols s I_min))
            (simpleSlope (residualVec w x) (residualVec w y)) with h1 | h2
        · exact ⟨I_min, h1⟩
        · exact ⟨I_w, h2.trans hβ_w⟩
      have hmax' : ∃ I_max : Finset κ, up' = adjSlope x y (submatrixCols s I_max) := by
        obtain ⟨I_max, rfl⟩ := hmax
        rcases max_choice (adjSlope x y (submatrixCols s I_max))
            (simpleSlope (residualVec w x) (residualVec w y)) with h1 | h2
        · exact ⟨I_max, h1⟩
        · exact ⟨I_w, h2.trans hβ_w⟩
      have hlow'_le : low' ≤ low := min_le_left _ _
      have hle_up' : up ≤ up' := le_max_left _ _
      have hdisj_head : Disjoint I_w I_z := hdisj (I_w, I_z) List.mem_cons_self
      have hdisj_rest : ∀ node ∈ rest, Disjoint node.1 node.2 :=
        fun node hmem ↦ hdisj node (List.mem_cons_of_mem _ hmem)
      rw [boundsQueueLoop]
      dsimp only
      split_ifs with hbranch
      · set z_star := selectBranchCovariate x y s I_w I_z hbranch.2
        have hz_mem : z_star ∈ I_z := selectBranchCovariate_mem x y s I_w I_z hbranch.2
        set frontier' :=
          rest ++ [(I_w, I_z.erase z_star), (insert z_star I_w, I_z.erase z_star)]
        have hlt : queueMeasure frontier' < n := by
          rw [← hmeas]; exact queueMeasure_branch_lt I_w I_z rest hz_mem
        have hdisj' : ∀ node ∈ frontier', Disjoint node.1 node.2 := by
          intro node hmem
          rw [List.mem_append, List.mem_cons, List.mem_singleton] at hmem
          rcases hmem with hrest | rfl | rfl
          · exact hdisj_rest node hrest
          · exact hdisj_head.mono_right (Finset.erase_subset z_star I_z)
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase z_star I_z,
              hdisj_head.mono_right (Finset.erase_subset z_star I_z)⟩
        have hcov' : ∀ I : Finset κ,
            (low' ≤ adjSlope x y (submatrixCols s I) ∧
              adjSlope x y (submatrixCols s I) ≤ up') ∨
            ∃ node ∈ frontier', node.1 ⊆ I ∧ I ⊆ node.1 ∪ node.2 := by
          intro I
          rcases hcov I with ⟨h1, h2⟩ | ⟨node, hmem, hsub1, hsub2⟩
          · exact Or.inl ⟨hlow'_le.trans h1, h2.trans hle_up'⟩
          · rw [List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · by_cases hzI : z_star ∈ I
              · refine Or.inr ⟨(insert z_star I_w, I_z.erase z_star), ?_,
                  Finset.insert_subset_iff.mpr ⟨hzI, hsub1⟩, ?_⟩
                · simp [frontier']
                · intro k hk
                  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  rcases eq_or_ne k z_star with rfl | hne
                  · exact Or.inl (Or.inl rfl)
                  · rcases Finset.mem_union.mp (hsub2 hk) with hkw | hkz
                    · exact Or.inl (Or.inr hkw)
                    · exact Or.inr ⟨hne, hkz⟩
              · refine Or.inr ⟨(I_w, I_z.erase z_star), ?_, hsub1, ?_⟩
                · simp [frontier']
                · intro k hk
                  rw [Finset.mem_union, Finset.mem_erase]
                  rcases Finset.mem_union.mp (hsub2 hk) with hkw | hkz
                  · exact Or.inl hkw
                  · exact Or.inr ⟨fun h_eq ↦ hzI (h_eq ▸ hk), hkz⟩
            · exact Or.inr ⟨node, List.mem_append_left _ hrest, hsub1, hsub2⟩
        exact ih (queueMeasure frontier') hlt frontier' low' up' rfl hdisj' hmin' hmax' hcov'
      · have hnp : ¬ HasPotential x y w z low' up' := by
          intro hpot
          apply hbranch
          refine ⟨hpot, ?_⟩
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          subst hemp
          have hrx : residualVec w x ≠ 0 :=
            ((isUnit_det_gramMatrix_augDesign_iff x w).mp hw_aug).2
          exact not_hasPotential_after_update_of_isEmpty y z hrx low up hpot
        have hlt : queueMeasure rest < n := by
          rw [← hmeas]; exact queueMeasure_tail_lt I_w I_z rest
        have hcov' : ∀ I : Finset κ,
            (low' ≤ adjSlope x y (submatrixCols s I) ∧
              adjSlope x y (submatrixCols s I) ≤ up') ∨
            ∃ node ∈ rest, node.1 ⊆ I ∧ I ⊆ node.1 ∪ node.2 := by
          intro I
          rcases hcov I with ⟨h1, h2⟩ | ⟨node, hmem, hsub1, hsub2⟩
          · exact Or.inl ⟨hlow'_le.trans h1, h2.trans hle_up'⟩
          · rw [List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · have hsub_z : I \ I_w ⊆ I_z := by
                intro k hk
                rw [Finset.mem_sdiff] at hk
                rcases Finset.mem_union.mp (hsub2 hk.1) with hkw | hkz
                · exact (hk.2 hkw).elim
                · exact hkz
              have hunion_I : I_w ∪ (I \ I_w) = I := Finset.union_sdiff_of_subset hsub1
              have h_wz : IsUnit (ProbabilityTheory.gramMatrix
                  (augDesign x (submatrixCols s (I_w ∪ I_z)))).det :=
                isUnit_det_gramMatrix_augDesign_submatrixCols_of_full x s h (I_w ∪ I_z)
              have hpruned := mem_Icc_of_not_hasPotential s hdisj_head hsub_z y h_wz hnp
              rw [hunion_I] at hpruned
              exact Or.inl hpruned
            · exact Or.inr ⟨node, hrest, hsub1, hsub2⟩
        exact ih (queueMeasure rest) hlt rest low' up' rfl hdisj_rest hmin' hmax' hcov'

private theorem bounds_spec [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    (∃ I_min : Finset κ, (bounds x y s).1 = adjSlope x y (submatrixCols s I_min)) ∧
      (∃ I_max : Finset κ, (bounds x y s).2 = adjSlope x y (submatrixCols s I_max)) ∧
      (∀ I : Finset κ,
        (bounds x y s).1 ≤ adjSlope x y (submatrixCols s I) ∧
          adjSlope x y (submatrixCols s I) ≤ (bounds x y s).2) := by
  have hemp_aug : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s ∅))).det :=
    isUnit_det_gramMatrix_augDesign_submatrixCols_of_full x s h ∅
  have hx_ne : x ≠ 0 := by
    have hrx := ((isUnit_det_gramMatrix_augDesign_iff x (submatrixCols s ∅)).mp hemp_aug).2
    rwa [residualVec_of_isEmpty] at hrx
  have h0 : simpleSlope x y = adjSlope x y (submatrixCols s ∅) :=
    (adjSlope_of_isEmpty hx_ne y (submatrixCols s ∅)).symm
  rw [bounds_def]
  refine boundsQueueLoop_invariant y h (queueMeasure [(∅, Finset.univ)])
    [(∅, Finset.univ)] (simpleSlope x y) (simpleSlope x y) rfl ?_ ⟨∅, h0⟩ ⟨∅, h0⟩ ?_
  · intro node hmem
    rw [List.mem_singleton] at hmem; subst hmem
    exact Finset.disjoint_empty_left Finset.univ
  · intro I
    exact Or.inr ⟨(∅, Finset.univ), List.mem_singleton_self _, Finset.empty_subset I, by simp⟩

/-- **Algorithm 1 Lower-Bound Soundness** (`\label{alg:bounds}`): under the paper's standing
full-column-rank assumption on `[x  s]`, the first output of `bounds x y s` is a lower bound for
$\beta_{x, y; s[, I]}$ across all $2^p$ covariate subsets `I : Finset κ`. -/
theorem bounds_lower_le_adjSlope [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) (I : Finset κ) :
    (bounds x y s).1 ≤ adjSlope x y (submatrixCols s I) :=
  ((bounds_spec y h).2.2 I).1

/-- **Algorithm 1 Upper-Bound Soundness** (`\label{alg:bounds}`): under the paper's standing
full-column-rank assumption on `[x  s]`, the second output of `bounds x y s` is an upper bound for
$\beta_{x, y; s[, I]}$ across all $2^p$ covariate subsets `I : Finset κ`. -/
theorem adjSlope_le_bounds_upper [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) (I : Finset κ) :
    adjSlope x y (submatrixCols s I) ≤ (bounds x y s).2 :=
  ((bounds_spec y h).2.2 I).2

/-- **Algorithm 1 Lower-Bound Achievability** (`\label{alg:bounds}`): `(bounds x y s).1` is achieved
by an actual covariate subset `I_min : Finset κ`. -/
theorem exists_adjSlope_eq_bounds_lower [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    ∃ I_min : Finset κ, (bounds x y s).1 = adjSlope x y (submatrixCols s I_min) :=
  (bounds_spec y h).1

/-- **Algorithm 1 Upper-Bound Achievability** (`\label{alg:bounds}`): `(bounds x y s).2` is achieved
by an actual covariate subset `I_max : Finset κ`. -/
theorem exists_adjSlope_eq_bounds_upper [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    ∃ I_max : Finset κ, (bounds x y s).2 = adjSlope x y (submatrixCols s I_max) :=
  (bounds_spec y h).2.1

/-- **Exact Agreement Between Branch-and-Bound (`BB`) and Brute Force (`BF`) for the Minimum Slope**
(Sections 2 and 3, `\label{alg:bounds}`): `(bounds x y s).1 = bruteForceMin x y s`. -/
theorem bounds_fst_eq_bruteForceMin [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    (bounds x y s).1 = bruteForceMin x y s := by
  obtain ⟨I_min, hmin⟩ := exists_adjSlope_eq_bounds_lower y h
  apply le_antisymm
  · rw [bruteForceMin_def, Finset.le_min'_iff]
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨I, _, rfl⟩
    exact bounds_lower_le_adjSlope y h I
  · rw [hmin]; exact bruteForceMin_le_adjSlope x y s I_min

/-- **Exact Agreement Between Branch-and-Bound (`BB`) and Brute Force (`BF`) for the Maximum Slope**
(Sections 2 and 3, `\label{alg:bounds}`): `(bounds x y s).2 = bruteForceMax x y s`. -/
theorem bounds_snd_eq_bruteForceMax [Fintype κ] [DecidableEq κ]
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) :
    (bounds x y s).2 = bruteForceMax x y s := by
  obtain ⟨I_max, hmax⟩ := exists_adjSlope_eq_bounds_upper y h
  apply le_antisymm
  · rw [hmax]; exact adjSlope_le_bruteForceMax x y s I_max
  · rw [bruteForceMax_def, Finset.max'_le_iff]
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨I, _, rfl⟩
    exact adjSlope_le_bounds_upper y h I

/-- **Partial Identification Under Back-Door Admissibility** (Section 1, line 87, and Section 5):
given a causal digraph `D : Digraph V`, treatment/outcome vertices `xNode, yNode : V`, and a map
`covNode : κ → V` associating covariate indices to vertices, if some covariate subset
`I : Finset κ` satisfies Pearl's back-door criterion
`D.IsBackDoorSet {xNode} {yNode} (covNode '' I)` and every back-door admissible subset
identifies the causal effect `τ` as `adjSlope x y (submatrixCols s I) = τ`, then `τ` lies in
`Set.Icc (bounds x y s).1 (bounds x y s).2`. -/
theorem causal_effect_mem_bounds_of_exists_admissible [Fintype κ] [DecidableEq κ]
    {V : Type*} (D : Digraph V) (xNode yNode : V) (covNode : κ → V)
    {x : ι → ℝ} (y : ι → ℝ) {s : Matrix ι κ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) {τ : ℝ}
    (h_ident : ∀ I : Finset κ,
      D.IsBackDoorSet {xNode} {yNode} (covNode '' (I : Set κ)) →
        adjSlope x y (submatrixCols s I) = τ)
    (hadm : ∃ I : Finset κ, D.IsBackDoorSet {xNode} {yNode} (covNode '' (I : Set κ))) :
    τ ∈ Set.Icc (bounds x y s).1 (bounds x y s).2 := by
  obtain ⟨I_adm, hbd⟩ := hadm
  rw [← h_ident I_adm hbd]
  exact ⟨bounds_lower_le_adjSlope y h I_adm, adjSlope_le_bounds_upper y h I_adm⟩

end BranchAndBoundAlgorithm

/-! ### Section 3 Table 3, Section 4 Covariate Counts, and Concrete `Fin 4` Witnesses -/

section CombinatorialCountsAndWitness

/-- With $p = |\kappa|$ covariates under consideration, the discrete space of covariate subsets has
cardinality $2^p$ (Section 1, line 82, and Section 2, line 116). -/
theorem card_covariate_models_eq_two_pow (κ : Type*) [Fintype κ] :
    Fintype.card (Finset κ) = 2 ^ Fintype.card κ :=
  Fintype.card_finset

/-- **Section 3, Table 3** (`\label{tab3}`): brute-force model counts $2^p$ for the four trial data
sets $\mathrm{NHANES}_1$ ($p = 10$), $\mathrm{AllCountries}$ ($p = 21$), $\mathrm{NHANES}_2$
($p = 27$), and $\mathrm{SUPPORT2}$ ($p = 30$). -/
theorem table3_bruteForce_queue_counts :
    2 ^ 10 = 1024 ∧
      2 ^ 21 = 2097152 ∧
      2 ^ 27 = 134217728 ∧
      2 ^ 30 = 1073741824 := by
  norm_num

/-- **Section 4 (`\label{applications}`, line 358)**: seven raw covariates plus all pairwise
interactions except the one between the two racial indicators yields
$\left(\binom{7}{2} - 1\right) + 7 = 27$ total covariate vectors and $2^{27} = 134{,}217{,}728$
models. -/
theorem nhanes2_covariate_count :
    (Nat.choose 7 2 - 1) + 7 = 27 ∧ 2 ^ ((Nat.choose 7 2 - 1) + 7) = 134217728 := by
  decide

private lemma fin_four_augDesign_spec :
    let x : Fin 4 → ℝ := ![2, 0, 1, -3]
    let y : Fin 4 → ℝ := ![1, -1, -3, 3]
    let s : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (![1, -1, 0, 0] i) (fun _ ↦ ![1, 1, -2, 0] i) j
    IsMeanZero x ∧
      IsMeanZero y ∧
      (∀ j : Fin 2, IsMeanZero (fun i ↦ s i j)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det ∧
      simpleSlope x y = -5 / 7 ∧
      adjSlope x y (submatrixCols s Finset.univ) = -1 := by
  intro x y s
  obtain ⟨hx_mean, hy_mean, hw_mean, hz_mean, haug_block, hsimple, _, hadj_val⟩ :=
    proposition_danny_fin_four_witness
  let w : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, -1, 0, 0] i
  let z : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -2, 0] i
  have hs_mean : ∀ j : Fin 2, IsMeanZero (fun i ↦ s i j) := fun j ↦ by
    fin_cases j
    · exact hw_mean 0
    · exact hz_mean 0
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inr 0)
      left_inv := fun c ↦ by rcases c with j | j <;> fin_cases j <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hs_eq : blockCovariates w z = s.submatrix id e := by
    ext i c
    rcases c with j | j <;> fin_cases j <;> simp [w, z, s, e]
    rfl
  have haug_s : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det := by
    have haug_eq : augDesign x (blockCovariates w z) =
        (augDesign x s).submatrix id (Equiv.sumCongr (Equiv.refl Unit) e) := by
      rw [hs_eq, augDesign_submatrix_equiv]
    rw [← isUnit_det_gramMatrix_submatrix_equiv (Equiv.sumCongr (Equiv.refl Unit) e), ← haug_eq]
    exact haug_block
  have hadj_univ : adjSlope x y (submatrixCols s Finset.univ) = -1 := by
    let eu : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hsub_u : submatrixCols s Finset.univ = s.submatrix id eu := by
      ext i j; simp [eu]
    have h1 : adjSlope x y (blockCovariates w z) = adjSlope x y s := by
      rw [hs_eq, adjSlope_submatrix_equiv e]
    have h2 : adjSlope x y (submatrixCols s Finset.univ) = adjSlope x y s := by
      rw [hsub_u, adjSlope_submatrix_equiv eu]
    rw [h2, ← h1, hadj_val]
  exact ⟨hx_mean, hy_mean, hs_mean, haug_s, hsimple, hadj_univ⟩

/-- Concrete non-vacuity witness on `Fin 4 → ℝ` with $p = 2$ covariates (`s : Matrix (Fin 4) (Fin 2)
ℝ`): all columns are mean-zero, `[x  s]` has full column rank, `bounds x y s` agrees with
brute-force minimization and maximization over all $2^2 = 4$ covariate subsets, and the interval
spans the unadjusted slope $-5/7$ and fully adjusted slope $-1$. -/
theorem branch_and_bound_fin_four_witness :
    let x : Fin 4 → ℝ := ![2, 0, 1, -3]
    let y : Fin 4 → ℝ := ![1, -1, -3, 3]
    let s : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (![1, -1, 0, 0] i) (fun _ ↦ ![1, 1, -2, 0] i) j
    IsMeanZero x ∧
      IsMeanZero y ∧
      (∀ j : Fin 2, IsMeanZero (fun i ↦ s i j)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det ∧
      (bounds x y s).1 = bruteForceMin x y s ∧
      (bounds x y s).2 = bruteForceMax x y s ∧
      (bounds x y s).1 ≤ -1 ∧
      -5 / 7 ≤ (bounds x y s).2 ∧
      (bounds x y s).1 < (bounds x y s).2 := by
  intro x y s
  obtain ⟨hx_mean, hy_mean, hs_mean, haug_s, hsimple, hadj_univ⟩ := fin_four_augDesign_spec
  have hbf_min := bounds_fst_eq_bruteForceMin y haug_s
  have hbf_max := bounds_snd_eq_bruteForceMax y haug_s
  have hemp_aug : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (submatrixCols s ∅))).det :=
    isUnit_det_gramMatrix_augDesign_submatrixCols_of_full x s haug_s ∅
  have hx_ne : x ≠ 0 := by
    have hrx := ((isUnit_det_gramMatrix_augDesign_iff x (submatrixCols s ∅)).mp hemp_aug).2
    rwa [residualVec_of_isEmpty] at hrx
  have hadj_empty : adjSlope x y (submatrixCols s ∅) = -5 / 7 := by
    rw [adjSlope_of_isEmpty hx_ne y (submatrixCols s ∅), hsimple]
  have hlow_le : (bounds x y s).1 ≤ -1 := by
    rw [← hadj_univ]; exact bounds_lower_le_adjSlope y haug_s Finset.univ
  have hup_ge : -5 / 7 ≤ (bounds x y s).2 := by
    rw [← hadj_empty]; exact adjSlope_le_bounds_upper y haug_s ∅
  exact ⟨hx_mean, hy_mean, hs_mean, haug_s, hbf_min, hbf_max, hlow_le, hup_ge, by linarith⟩

/-- Concrete causal DAG partial-identification witness on `Fin 4`: in the acyclic digraph
$1 \to 0$, $1 \to 2$, $0 \to 2$, $0 \to 3$ with treatment $0$, outcome $2$, confounder
$\mathrm{covNode}\,0 = 1$, and treatment descendant $\mathrm{covNode}\,1 = 3$, $\{0\}$ is the
unique back-door admissible subset (`Digraph.IsBackDoorSet`) while $\emptyset$, $\{1\}$, and
$\{0, 1\}$ fail the back-door criterion, and the causally identified effect $\tau = -1$ belongs to
`Set.Icc (bounds x y s).1 (bounds x y s).2` while differing from the unadjusted slope $-5/7$. -/
theorem causal_partial_identification_fin_four_witness :
    let D : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3)⟩
    let covNode : Fin 2 → Fin 4 := Fin.cases 1 (fun _ ↦ 3)
    let x : Fin 4 → ℝ := ![2, 0, 1, -3]
    let y : Fin 4 → ℝ := ![1, -1, -3, 3]
    let s : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (![1, -1, 0, 0] i) (fun _ ↦ ![1, 1, -2, 0] i) j
    D.IsAcyclic ∧
      D.IsBackDoorSet {0} {2} (covNode '' ({0} : Set (Fin 2))) ∧
      ¬ D.IsBackDoorSet {0} {2} (covNode '' (∅ : Set (Fin 2))) ∧
      ¬ D.IsBackDoorSet {0} {2} (covNode '' ({1} : Set (Fin 2))) ∧
      ¬ D.IsBackDoorSet {0} {2} (covNode '' ({0, 1} : Set (Fin 2))) ∧
      (-1 : ℝ) ∈ Set.Icc (bounds x y s).1 (bounds x y s).2 := by
  intro D covNode x y s
  let f : Fin 4 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2 | 3 => 3
  have hstep : ∀ {a b : Fin 4}, D.Adj a b → f a < f b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have htrans : ∀ {a b : Fin 4}, Relation.TransGen D.Adj a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  have hD_acyclic : D.IsAcyclic := fun v hv ↦ Nat.lt_irrefl (f v) (htrans hv)
  have hle : ∀ {a b : Fin 4}, Relation.ReflTransGen D.Adj a b → f a ≤ f b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hstep h).le
  have h1_mem : (1 : Fin 4) ∈ covNode '' ({0} : Set (Fin 2)) := ⟨0, rfl, rfl⟩
  have hbd_0 : D.IsBackDoorSet {0} {2} (covNode '' ({0} : Set (Fin 2))) := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro z ⟨k, hk, rfl⟩ ⟨u, hu, hzu⟩
      rw [Set.mem_singleton_iff] at hk hu
      subst hk hu
      exact absurd (hle hzu) (by decide)
    · rintro ⟨a, ha, b, hb, w, hw⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      cases w with
      | consFwd h₁ _ => exact h₁.1 rfl
      | consBwd h₁ rest =>
        rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact hw.2.start_notMem h1_mem
        all_goals exact absurd h (by decide)
  have hnot_empty : ¬ D.IsBackDoorSet {0} {2} (covNode '' (∅ : Set (Fin 2))) := by
    intro hbd
    have h10 : (D.deleteOutEdges {0}).Adj 1 0 := ⟨by decide, .inl ⟨rfl, rfl⟩⟩
    have h12 : (D.deleteOutEdges {0}).Adj 1 2 := ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩
    exact hbd.2 ⟨0, rfl, 2, rfl, .consBwd h10 (.consFwd h12 .nil), ⟨by simp, by simp, by simp⟩⟩
  have h03 : (3 : Fin 4) ∈ D.descendantSet {0} :=
    ⟨0, rfl, Relation.ReflTransGen.single (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩
  have hnot_1 : ¬ D.IsBackDoorSet {0} {2} (covNode '' ({1} : Set (Fin 2))) := by
    intro hbd
    exact hbd.1.le_bot ⟨⟨1, rfl, rfl⟩, h03⟩
  have hnot_01 : ¬ D.IsBackDoorSet {0} {2} (covNode '' ({0, 1} : Set (Fin 2))) := by
    intro hbd
    exact hbd.1.le_bot ⟨⟨1, by simp, rfl⟩, h03⟩
  obtain ⟨_, _, _, haug_s, _, _⟩ := fin_four_augDesign_spec
  have hadj_0 : adjSlope x y (submatrixCols s ({0} : Finset (Fin 2))) = -1 := by
    let w : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, -1, 0, 0] i
    let e0 : Fin 1 ≃ ↥({0} : Finset (Fin 2)) :=
      { toFun := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
        invFun := fun _ ↦ 0
        left_inv := fun j ↦ by fin_cases j; rfl
        right_inv := fun ⟨k, hk⟩ ↦ by rw [Finset.mem_singleton] at hk; subst hk; rfl }
    have hw0 : w = (submatrixCols s ({0} : Finset (Fin 2))).submatrix id e0 := by
      ext i j; fin_cases j; simp [w, s, e0]
    have hw_unit : IsUnit (ProbabilityTheory.gramMatrix w).det := by
      have hg : ProbabilityTheory.gramMatrix w 0 0 = 2 := by
        rw [ProbabilityTheory.gramMatrix_apply, Fin.sum_univ_four]; norm_num [w]
      rw [Matrix.det_fin_one, hg, isUnit_iff_ne_zero]; norm_num
    have hfit_wx : fittedVec w x = ![1, -1, 0, 0] := by
      have hwx : x = w *ᵥ ![1] + ![1, 1, 1, -3] := by
        ext i; rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
        fin_cases i <;> norm_num [x, w]
      have horth_e : wᵀ *ᵥ (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
        ext j; fin_cases j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        simp only [Matrix.transpose_apply]; norm_num [w]
      have hfit_e : fittedVec w (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
        rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_def, horth_e,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [hwx, fittedVec_add, fittedVec_mulVec hw_unit, hfit_e, add_zero]
      ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]; fin_cases i <;> norm_num [w]
    have hres_wx : residualVec w x = ![1, 1, 1, -3] := by
      ext i; rw [residualVec_apply, hfit_wx]; fin_cases i <;> norm_num [x]
    have haug_w : IsUnit (ProbabilityTheory.gramMatrix (augDesign x w)).det :=
      (isUnit_det_gramMatrix_augDesign_iff x w).mpr ⟨hw_unit, by
        rw [hres_wx]; intro h0; have h00 := congrFun h0 0; norm_num at h00⟩
    have hadj_w : adjSlope x y w = -1 := by
      rw [adjSlope_eq_dotProduct_residualVec_div haug_w y, hres_wx,
        dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
      norm_num [y]
    rw [← adjSlope_submatrix_equiv e0 x y (submatrixCols s ({0} : Finset (Fin 2))), ← hw0, hadj_w]
  have h_ident : ∀ I : Finset (Fin 2),
      D.IsBackDoorSet {0} {2} (covNode '' (I : Set (Fin 2))) →
        adjSlope x y (submatrixCols s I) = (-1 : ℝ) := by
    intro I hbd
    have hI0 : I = {0} := by
      by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      · have hIeq : I = {0, 1} := by ext j; fin_cases j <;> simp [h0, h1]
        rw [hIeq] at hbd; exact (hnot_01 (by simpa using hbd)).elim
      · ext j; fin_cases j <;> simp [h0, h1]
      · have hIeq : I = {1} := by ext j; fin_cases j <;> simp [h0, h1]
        rw [hIeq] at hbd; exact (hnot_1 (by simpa using hbd)).elim
      · have hIeq : I = ∅ := by ext j; fin_cases j <;> simp [h0, h1]
        rw [hIeq] at hbd; exact (hnot_empty (by simpa using hbd)).elim
    subst hI0; exact hadj_0
  exact ⟨hD_acyclic, hbd_0, hnot_empty, hnot_1, hnot_01,
    causal_effect_mem_bounds_of_exists_admissible D 0 2 covNode y haug_s h_ident
      ⟨{0}, by simpa using hbd_0⟩⟩

end CombinatorialCountsAndWitness

end Papers.arxiv_2408_09634

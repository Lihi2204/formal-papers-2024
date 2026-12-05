module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.Defs
public import PaperLib.Optimization.Combinatorial.NearestNeighborTsp
public import PaperLib.Statistics.LinearModel.Consistency

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Section 3.3: Predicting the Optimal Order, Algorithm 4, and Theorem 4

Formalization of Section 3.3 and the Appendix proof of Theorem 4 of
Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*
(`arXiv:2410.17392v1`):

1. **Symmetric Edge-Cost Matrix and Bridge to `Optimization.cyclicTourCost`**:
   Symmetric vertex-pair travel cost function `edgeCostFn β` induced by an undirected edge-cost
   vector `β : EdgePair m → ℝ`, agreement of `Optimization.cyclicNext` with `cyclicNext`, and the
   exact identity `trueRouteCost β a = Optimization.cyclicTourCost (edgeCostFn β) a` for every
   Hamiltonian tour `a` when `3 ≤ m`.
2. **Algorithm 4 and Finite-Gap Stability of Nearest-Neighbor Tours**:
   Nearest-neighbor heuristic output predicate `IsAlg4Output`, constructive existence
   `exists_isAlg4Output`, the Rosenkrantz–Stearns–Lewis approximation factor
   `rslApproxFactor m = (1 / 2) * ⌈log₂ m⌉ + 1 / 2`, metric triangle inequality assumption
   `SatisfiesEdgeTriangleInequality`, the true-cost approximation bound
   `trueRouteCost_le_rslApproxFactor_mul`, and finite-gap stability `exists_pos_gap_isAlg4Output`
   showing that any Algorithm 4 output under `β_hat` sufficiently close to `β_star` is an exact
   nearest-neighbor tour under `β_star`.
3. **Posterior Consistency of the Bayesian Estimator (`main.tex:519-532`)**:
   Sample-size rescaled representation `bayesEstimator_observedCostVec_eq` of the Bayesian ridge
   estimator under Model (2), deterministic/filter consistency
   `tendsto_bayesEstimator_of_consistency` as `X_D^{\mathsf{T}} X_D / n \to Q` (`Q.PosDef`) and
   `X_D^{\mathsf{T}} \epsilon / n \to 0`, and convergence in probability
   `tendsto_measure_bayesEstimator_dist_gt_zero`.
4. **Theorem 4, Case 1 Boundary Counterexample, and Joint Witness**:
   Eventual and convergence-in-probability forms of Theorem 4 for `trueRouteCost`,
   `predictedRouteCost` with any tolerance `ε_tol > 0`, and `predictedRouteCost` under the strict
   slack condition $\tau(\hat{\mathbf{a}}) < C \tau(\mathbf{a}^*)$ (`main.tex:537`), together with
   the Case 1 boundary shrinkage counterexample `boundary_shrinkage_predictedRouteCost_gt` at
   $\tau(\hat{\mathbf{a}}) = C \tau(\mathbf{a}^*)$ (`main.tex:535`) and the concrete joint
   non-vacuity witness `exists_thm_minproblimit_joint_witness_fin4` on `Fin 4`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2410_17392

/-! ### 1. Symmetric Edge-Cost Matrix and Bridge to `Optimization.cyclicTourCost` -/

/-- Symmetric vertex-pair travel cost function on `Fin m` induced by an undirected edge-cost
vector `β : EdgePair m → ℝ`, vanishing on the diagonal `u = v`. -/
def edgeCostFn {m : ℕ} (β : EdgePair m → ℝ) (u v : Fin m) : ℝ :=
  if h : u = v then 0 else β (mkEdgePair h)

theorem edgeCostFn_def {m : ℕ} (β : EdgePair m → ℝ) (u v : Fin m) :
    edgeCostFn β u v = if h : u = v then 0 else β (mkEdgePair h) := by
  rfl

@[simp]
theorem edgeCostFn_self {m : ℕ} (β : EdgePair m → ℝ) (u : Fin m) :
    edgeCostFn β u u = 0 := by
  simp [edgeCostFn]

theorem edgeCostFn_of_ne {m : ℕ} (β : EdgePair m → ℝ) {u v : Fin m} (h : u ≠ v) :
    edgeCostFn β u v = β (mkEdgePair h) := by
  simp [edgeCostFn, h]

theorem edgeCostFn_symm {m : ℕ} (β : EdgePair m → ℝ) (u v : Fin m) :
    edgeCostFn β u v = edgeCostFn β v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [edgeCostFn_of_ne β h, edgeCostFn_of_ne β (Ne.symm h), mkEdgePair_comm h]

theorem edgeCostFn_nonneg {m : ℕ} {β : EdgePair m → ℝ}
    (hβ : ∀ e : EdgePair m, 0 ≤ β e) (u v : Fin m) :
    0 ≤ edgeCostFn β u v := by
  by_cases h : u = v
  · subst h; simp
  · rw [edgeCostFn_of_ne β h]
    exact hβ (mkEdgePair h)

theorem abs_edgeCostFn_sub_lt {m : ℕ} {β₁ β₂ : EdgePair m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ e : EdgePair m, |β₁ e - β₂ e| < δ) (u v : Fin m) :
    |edgeCostFn β₁ u v - edgeCostFn β₂ u v| < δ := by
  by_cases h : u = v
  · subst h; simpa using hδ
  · rw [edgeCostFn_of_ne β₁ h, edgeCostFn_of_ne β₂ h]
    exact hβ (mkEdgePair h)

theorem optimization_cyclicNext_eq {m : ℕ} (i : Fin m) :
    Optimization.cyclicNext i = cyclicNext i := by
  ext
  rw [Optimization.cyclicNext_def, cyclicNext_def]

private def stepEdge {m : ℕ} (hm : 2 ≤ m) (a : Equiv.Perm (Fin m)) (r : Fin m) : EdgePair m :=
  mkEdgePair (a.injective.ne (cyclicNext_ne_self hm r).symm)

private lemma tourStepCost_edgeCostFn_eq {m : ℕ} (hm : 2 ≤ m)
    (β : EdgePair m → ℝ) (a : Equiv.Perm (Fin m)) (r : Fin m) :
    Optimization.tourStepCost (edgeCostFn β) (a : Fin m → Fin m) r = β (stepEdge hm a r) := by
  rw [Optimization.tourStepCost_def, optimization_cyclicNext_eq,
    edgeCostFn_of_ne β (a.injective.ne (cyclicNext_ne_self hm r).symm), stepEdge]

private lemma stepEdge_injective {m : ℕ} (hm : 3 ≤ m) (a : Equiv.Perm (Fin m)) :
    Function.Injective (stepEdge (by omega : 2 ≤ m) a) := by
  have hm2 : 2 ≤ m := by omega
  intro r₁ r₂ h
  have hinc₁ : (stepEdge hm2 a r₂).Inc (a r₁) := by
    rw [← h, stepEdge, EdgePair.inc_mkEdgePair_iff]
    exact Or.inl rfl
  have hinc₂ : (stepEdge hm2 a r₂).Inc (a (cyclicNext r₁)) := by
    rw [← h, stepEdge, EdgePair.inc_mkEdgePair_iff]
    exact Or.inr rfl
  rw [stepEdge, EdgePair.inc_mkEdgePair_iff] at hinc₁ hinc₂
  rcases hinc₁ with h1 | h1
  · exact a.injective h1
  · rcases hinc₂ with h2 | h2
    · have hr₁ : r₁ = cyclicNext r₂ := a.injective h1
      have hr₂ : cyclicNext r₁ = r₂ := a.injective h2
      have hprev : r₁ = cyclicPrev r₂ := by
        rw [← hr₂, cyclicPrev_cyclicNext]
      exact absurd (hr₁.symm.trans hprev) (cyclicNext_ne_cyclicPrev hm r₂)
    · exact cyclicNext_injective (a.injective h2)

private lemma filter_tourHasEdge_eq_image_stepEdge {m : ℕ} (hm : 2 ≤ m)
    (a : Equiv.Perm (Fin m)) :
    Finset.univ.filter (fun e : EdgePair m ↦ tourHasEdge (a : Fin m → Fin m) e) =
      Finset.univ.image (stepEdge hm a) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    rw [tourHasEdge_iff] at h
    rcases h with ⟨r, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩
    · refine ⟨r, ?_⟩
      dsimp [stepEdge]
      have hlt : a r < a (cyclicNext r) := by
        rw [hr1, hr2]; exact e.2
      rw [mkEdgePair_of_lt hlt]
      ext <;> simp [hr1, hr2]
    · refine ⟨r, ?_⟩
      dsimp [stepEdge]
      have hgt : a (cyclicNext r) < a r := by
        rw [hr1, hr2]; exact e.2
      rw [mkEdgePair_of_gt hgt]
      ext <;> simp [hr1, hr2]
  · rintro ⟨r, rfl⟩
    dsimp [stepEdge]
    rw [tourHasEdge_mkEdgePair_iff]
    exact ⟨r, Or.inl ⟨rfl, rfl⟩⟩

/-- For `m ≥ 3` and any Hamiltonian permutation `a : Equiv.Perm (Fin m)`, the edge-coded route
cost `trueRouteCost β a` equals the cyclic step-cost sum
`Optimization.cyclicTourCost (edgeCostFn β) a`. -/
theorem trueRouteCost_eq_cyclicTourCost {m : ℕ} (hm : 3 ≤ m)
    (β : EdgePair m → ℝ) (a : Equiv.Perm (Fin m)) :
    trueRouteCost β (a : Fin m → Fin m) =
      Optimization.cyclicTourCost (edgeCostFn β) (a : Fin m → Fin m) := by
  have hm2 : 2 ≤ m := by omega
  rw [trueRouteCost_apply]
  have hfilter :
      (∑ e : EdgePair m, edgeIndicator (a : Fin m → Fin m) e * β e) =
        ∑ e ∈ Finset.univ.filter (fun e : EdgePair m ↦ tourHasEdge (a : Fin m → Fin m) e),
          β e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeIndicator_apply]
    split_ifs <;> ring
  rw [hfilter, filter_tourHasEdge_eq_image_stepEdge hm2 a,
    Finset.sum_image (fun r₁ _ r₂ _ h ↦ stepEdge_injective hm a h),
    Optimization.cyclicTourCost_def]
  exact Finset.sum_congr rfl fun r _ ↦ (tourStepCost_edgeCostFn_eq hm2 β a r).symm

/-- For `m ≥ 3` and any Hamiltonian tour `a : Fin m → Fin m`, `trueRouteCost β a` equals
`Optimization.cyclicTourCost (edgeCostFn β) a`. -/
theorem trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour {m : ℕ} (hm : 3 ≤ m)
    (β : EdgePair m → ℝ) {a : Fin m → Fin m} (ha : IsHamiltonianTour a) :
    trueRouteCost β a = Optimization.cyclicTourCost (edgeCostFn β) a := by
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective a (isHamiltonianTour_iff a |>.mp ha)
  have hσ : (σ : Fin m → Fin m) = a := rfl
  rw [← hσ]
  exact trueRouteCost_eq_cyclicTourCost hm β σ

/-- For `m ≥ 3` and any Hamiltonian tour `a : Fin m → Fin m`, `predictedRouteCost β_hat a` equals
`Optimization.cyclicTourCost (edgeCostFn β_hat) a`. -/
theorem predictedRouteCost_eq_cyclicTourCost_of_isHamiltonianTour {m : ℕ} (hm : 3 ≤ m)
    (β_hat : EdgePair m → ℝ) {a : Fin m → Fin m} (ha : IsHamiltonianTour a) :
    predictedRouteCost β_hat a = Optimization.cyclicTourCost (edgeCostFn β_hat) a := by
  rw [predictedRouteCost_eq_trueRouteCost]
  exact trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour hm β_hat ha

/-! ### 2. Algorithm 4 and Finite-Gap Nearest-Neighbor Stability -/

/-- Output predicate for Algorithm 4 (`\label{Alg:getoptpath}`, Section 3.3, L272–288):
`a_hat` is a greedy nearest-neighbor Hamiltonian tour under the estimated symmetric edge-cost
function `edgeCostFn β_hat`. -/
def IsAlg4Output {m : ℕ} (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) : Prop :=
  Optimization.IsNearestNeighborTour (edgeCostFn β_hat) a_hat

theorem isAlg4Output_def {m : ℕ} (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) :
    IsAlg4Output β_hat a_hat = Optimization.IsNearestNeighborTour (edgeCostFn β_hat) a_hat := by
  rfl

@[simp]
theorem isAlg4Output_iff {m : ℕ} (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) :
    IsAlg4Output β_hat a_hat ↔ Optimization.IsNearestNeighborTour (edgeCostFn β_hat) a_hat := by
  rfl

theorem isHamiltonianTour_of_isAlg4Output {m : ℕ} {β_hat : EdgePair m → ℝ}
    {a_hat : Fin m → Fin m} (h : IsAlg4Output β_hat a_hat) :
    IsHamiltonianTour a_hat := by
  rw [isHamiltonianTour_iff]
  exact h.1

/-- Constructive existence of an Algorithm 4 nearest-neighbor tour starting at any initial vertex
`v₀ : Fin m` when `1 ≤ m`. -/
theorem exists_isAlg4Output {m : ℕ} (hm : 1 ≤ m) (β_hat : EdgePair m → ℝ) (v₀ : Fin m) :
    ∃ a_hat : Fin m → Fin m, IsAlg4Output β_hat a_hat ∧ a_hat ⟨0, hm⟩ = v₀ := by
  obtain ⟨τ, hτ0, hτ⟩ := Optimization.exists_isNearestNeighborTour hm (edgeCostFn β_hat) v₀
  exact ⟨τ, hτ, hτ0⟩

/-- The Rosenkrantz–Stearns–Lewis nearest-neighbor approximation factor
$C = \frac{1}{2} \lceil \log_2 m \rceil + \frac{1}{2}$ from Theorem 4
(`\label{thm:minproblimit}`, L303). -/
noncomputable def rslApproxFactor (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) + (1 / 2 : ℝ)

theorem rslApproxFactor_def (m : ℕ) :
    rslApproxFactor m = (1 / 2 : ℝ) * (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) + (1 / 2 : ℝ) := by
  rfl

/-- Assumption (b) of Theorem 4 (`\label{thm:minproblimit}`, L298): nonnegativity and metric
triangle inequality for the true symmetric edge costs `β_star`. -/
def SatisfiesEdgeTriangleInequality {m : ℕ} (β_star : EdgePair m → ℝ) : Prop :=
  (∀ e : EdgePair m, 0 ≤ β_star e) ∧
    ∀ u v w : Fin m, edgeCostFn β_star u w ≤ edgeCostFn β_star u v + edgeCostFn β_star v w

theorem satisfiesEdgeTriangleInequality_def {m : ℕ} (β_star : EdgePair m → ℝ) :
    SatisfiesEdgeTriangleInequality β_star =
      ((∀ e : EdgePair m, 0 ≤ β_star e) ∧
        ∀ u v w : Fin m,
          edgeCostFn β_star u w ≤ edgeCostFn β_star u v + edgeCostFn β_star v w) := by
  rfl

@[simp]
theorem satisfiesEdgeTriangleInequality_iff {m : ℕ} (β_star : EdgePair m → ℝ) :
    SatisfiesEdgeTriangleInequality β_star ↔
      (∀ e : EdgePair m, 0 ≤ β_star e) ∧
        ∀ u v w : Fin m,
          edgeCostFn β_star u w ≤ edgeCostFn β_star u v + edgeCostFn β_star v w := by
  rfl

/-- **Rosenkrantz–Stearns–Lewis Bound on `trueRouteCost`** (`main.tex:533-534`): for `m ≥ 3`, if
`β_star` satisfies the metric triangle inequality (`SatisfiesEdgeTriangleInequality β_star`), then
every nearest-neighbor tour `a_nn` under `β_star` and every Hamiltonian tour `a_star` satisfy
`trueRouteCost β_star a_nn ≤ rslApproxFactor m * trueRouteCost β_star a_star`. -/
theorem trueRouteCost_le_rslApproxFactor_mul {m : ℕ} (hm : 3 ≤ m)
    {β_star : EdgePair m → ℝ} (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_nn a_star : Fin m → Fin m}
    (hnn : IsAlg4Output β_star a_nn) (hstar : IsHamiltonianTour a_star) :
    trueRouteCost β_star a_nn ≤ rslApproxFactor m * trueRouteCost β_star a_star := by
  rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour hm β_star
      (isHamiltonianTour_of_isAlg4Output hnn),
    trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour hm β_star hstar,
    rslApproxFactor_def]
  exact Optimization.rosenkrantz_stearns_lewis_nearestNeighbor_bound_ceil_logb
    (by omega : 2 ≤ m) (edgeCostFn_self β_star) (edgeCostFn_nonneg htri.1)
    (edgeCostFn_symm β_star) htri.2 hnn (isHamiltonianTour_iff a_star |>.mp hstar)

private lemma exists_pos_lower_bound_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ δ > 0, ∀ a : α, 0 < f a → 2 * δ ≤ f a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset ℝ := (Finset.univ.image f).filter (fun x ↦ 0 < x)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS / 2, ?_, ?_⟩
    · have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
      have hpos : 0 < S.min' hS := (Finset.mem_filter.mp hmem).2
      linarith
    · intro a ha
      have haS : f a ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ a), ha⟩
      have hle : S.min' hS ≤ f a := Finset.min'_le S (f a) haS
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro a ha
    have haS : f a ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ a), ha⟩
    exact absurd ⟨f a, haS⟩ hS

/-- **Finite-Gap Stability of Nearest-Neighbor Tours** (`main.tex:533`): for any `m : ℕ` and any
true edge-cost vector `β_star : EdgePair m → ℝ`, there exists a positive margin `δ > 0` such that
whenever `∀ e, |β_hat e - β_star e| < δ`, every Algorithm 4 output `a_hat` under `β_hat` is also a
valid Algorithm 4 output under `β_star`. -/
theorem exists_pos_gap_isAlg4Output {m : ℕ} (β_star : EdgePair m → ℝ) :
    ∃ δ > 0, ∀ (β_hat : EdgePair m → ℝ),
      (∀ e : EdgePair m, |β_hat e - β_star e| < δ) →
        ∀ a_hat : Fin m → Fin m, IsAlg4Output β_hat a_hat → IsAlg4Output β_star a_hat := by
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := exists_pos_lower_bound_of_finite
    (fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦
      edgeCostFn β_star p.1.1 p.1.2 - edgeCostFn β_star p.2.1 p.2.2)
  refine ⟨δ, hδ_pos, fun β_hat hβ a_hat ha ↦ ⟨ha.1, fun i j hi hij ↦ ?_⟩⟩
  have hstep_hat := ha.2 i j hi hij
  rw [Optimization.tourStepCost_def] at hstep_hat ⊢
  by_contra hlt
  push Not at hlt
  have hgap := hδ_gap ((a_hat i, a_hat (Optimization.cyclicNext i)), (a_hat i, a_hat j))
    (sub_pos.mpr hlt)
  dsimp only at hgap
  have h1 := (abs_lt.mp (abs_edgeCostFn_sub_lt hδ_pos hβ
    (a_hat i) (a_hat (Optimization.cyclicNext i)))).1
  have h2 := (abs_lt.mp (abs_edgeCostFn_sub_lt hδ_pos hβ (a_hat i) (a_hat j))).2
  linarith

/-! ### 3. Posterior Consistency of the Bayesian Estimator (`main.tex:519-532`) -/

private lemma tendsto_finsetSum {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset β) {f : β → α → M} {l : Filter α} {a : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma isUnit_det_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) : IsUnit Q.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hv_ne
  rw [hv0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma matrix_smul_inv_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ℝ) (A : Matrix κ κ ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hA : IsUnit A.det
    · change ((Units.mk0 c hc : ℝˣ) • A)⁻¹ = (Units.mk0 c hc)⁻¹ • A⁻¹
      exact Matrix.inv_smul' A (Units.mk0 c hc) hA
    · have hcA : ¬ IsUnit (c • A).det := by
        rw [Matrix.det_smul]
        intro hmul
        exact hA (IsUnit.mul_iff.mp hmul).2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hcA,
        smul_zero]

/-- Sample-size rescaled representation of `bayesEstimator` under Model (2) (`main.tex:520-524`):
for `0 < n`, dividing both factors of $(X_D^{\mathsf{T}} X_D + R)^{-1} (X_D^{\mathsf{T}} Y + R \mu)$
by `n` expresses the posterior mean in terms of `designMomentMatrix D = n⁻¹ • (X_Dᵀ * X_D)` and
the scaled cross-terms `n⁻¹ • (R *ᵥ μ)` and `n⁻¹ • (X_Dᵀ *ᵥ ε)`. -/
theorem bayesEstimator_observedCostVec_eq {n m : ℕ} (hn : 0 < n)
    (D : Fin n → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ) (ε : Fin n → ℝ) :
    bayesEstimator (designMatrix D) R μ (observedCostVec D β_star ε) =
      (designMomentMatrix D + (n : ℝ)⁻¹ • R)⁻¹ *ᵥ
        (designMomentMatrix D *ᵥ β_star + (n : ℝ)⁻¹ • (R *ᵥ μ) +
          (n : ℝ)⁻¹ • ((designMatrix D)ᵀ *ᵥ ε)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmat :
      (designMatrix D)ᵀ * designMatrix D + R =
        (n : ℝ) • (designMomentMatrix D + (n : ℝ)⁻¹ • R) := by
    rw [smul_add, designMomentMatrix_def, designGramMatrix_eq_transpose_mul,
      smul_inv_smul₀ hn_ne, smul_inv_smul₀ hn_ne]
  have hvec :
      (n : ℝ)⁻¹ • ((designMatrix D)ᵀ *ᵥ observedCostVec D β_star ε + R *ᵥ μ) =
        designMomentMatrix D *ᵥ β_star + (n : ℝ)⁻¹ • (R *ᵥ μ) +
          (n : ℝ)⁻¹ • ((designMatrix D)ᵀ *ᵥ ε) := by
    rw [observedCostVec_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← designGramMatrix_eq_transpose_mul, smul_add, smul_add, ← Matrix.smul_mulVec,
      ← designMomentMatrix_def]
    ext e
    simp [add_assoc, add_comm]
  rw [bayesEstimator_def, hmat, matrix_smul_inv_eq, Matrix.smul_mulVec,
    ← Matrix.mulVec_smul, hvec]

private lemma tendsto_mulVec_of_tendsto {κ : Type*} [Fintype κ]
    {A : ℕ → Matrix κ κ ℝ} {M : Matrix κ κ ℝ} {v : ℕ → κ → ℝ} {w : κ → ℝ}
    (hA : Tendsto A atTop (𝓝 M)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k ↦ A k *ᵥ v k) atTop (𝓝 (M *ᵥ w)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) j).mul (tendsto_pi_nhds.1 hv j))

/-- **Deterministic/Filter Consistency of the Bayesian Estimator** (`main.tex:526-529`): as the
sample size `n k → ∞`, if `designMomentMatrix (D k) → Q` for a positive-definite matrix `Q` and
`(n k)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k) → 0`, then the Bayesian posterior mean
`bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k))` converges to the
true edge-cost parameter vector `β_star`. -/
theorem tendsto_bayesEstimator_of_consistency {m : ℕ}
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
      atTop (𝓝 β_star) := by
  have hQ_unit : IsUnit Q.det := isUnit_det_of_posDef hQ
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  let A : ℕ → Matrix (EdgePair m) (EdgePair m) ℝ :=
    fun k ↦ designMomentMatrix (D k) + (n k : ℝ)⁻¹ • R
  have hA : Tendsto A atTop (𝓝 Q) := by
    have hR0 : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • R) atTop (𝓝 0) := by
      simpa using hinv_n.smul_const R
    simpa [A] using hM.add hR0
  have hA_inv_entry :=
    ProbabilityTheory.tendsto_matrix_inv_of_isUnit
      (fun e₁ e₂ ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA e₁) e₂) hQ_unit
  have hA_inv : Tendsto (fun k ↦ (A k)⁻¹) atTop (𝓝 Q⁻¹) :=
    tendsto_pi_nhds.2 fun e₁ ↦ tendsto_pi_nhds.2 fun e₂ ↦ hA_inv_entry e₁ e₂
  let v : ℕ → EdgePair m → ℝ := fun k ↦
    designMomentMatrix (D k) *ᵥ β_star + (n k : ℝ)⁻¹ • (R *ᵥ μ) +
      (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)
  have hv : Tendsto v atTop (𝓝 (Q *ᵥ β_star)) := by
    have h1 : Tendsto (fun k ↦ designMomentMatrix (D k) *ᵥ β_star) atTop (𝓝 (Q *ᵥ β_star)) :=
      tendsto_mulVec_of_tendsto hM tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • (R *ᵥ μ)) atTop (𝓝 0) := by
      simpa using hinv_n.smul_const (R *ᵥ μ)
    simpa [v] using (h1.add h2).add hε
  have hprod : Tendsto (fun k ↦ (A k)⁻¹ *ᵥ v k) atTop (𝓝 β_star) := by
    have hmul := tendsto_mulVec_of_tendsto hA_inv hv
    have hQβ : Q⁻¹ *ᵥ (Q *ᵥ β_star) = β_star := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mulVec]
    rwa [hQβ] at hmul
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  have hk_pos : 0 < n k := Nat.cast_pos.mp hk
  exact (bayesEstimator_observedCostVec_eq hk_pos (D k) R μ β_star (ε k)).symm

/-- For every fixed tour `a : Fin m → Fin m`, under the consistency hypotheses of
`tendsto_bayesEstimator_of_consistency`, the predicted route cost `predictedRouteCost (β_hat k) a`
converges to the true route cost `trueRouteCost β_star a` (`main.tex:530`). -/
theorem tendsto_predictedRouteCost_of_consistency {m : ℕ}
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0))
    (a : Fin m → Fin m) :
    Tendsto
      (fun k ↦ predictedRouteCost
        (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k))) a)
      atTop (𝓝 (trueRouteCost β_star a)) := by
  have hβ := tendsto_bayesEstimator_of_consistency hn D R μ β_star ε hQ hM hε
  simp_rw [predictedRouteCost_apply, trueRouteCost_apply]
  exact tendsto_finsetSum Finset.univ fun e _ ↦
    tendsto_const_nhds.mul (tendsto_pi_nhds.1 hβ e)

/-- **In-Probability Consistency of the Bayesian Estimator** (`main.tex:527-529`): on a measure
space `(Ω, P)`, if `designMomentMatrix (D k) → Q` (`Q.PosDef`) as `n k → ∞` and the scaled noise
cross-terms `(n k)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)` converge to `0` in measure, then every
component of `bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω))`
converges to `β_star` in measure. -/
theorem tendsto_measure_bayesEstimator_dist_gt_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        δ ≤ |bayesEstimator (designMatrix (D k)) R μ
          (observedCostVec (D k) β_star (ε k ω)) e - β_star e|})
      atTop (𝓝 0) := by
  have hQ_unit : IsUnit Q.det := isUnit_det_of_posDef hQ
  let A : ℕ → Matrix (EdgePair m) (EdgePair m) ℝ :=
    fun k ↦ designMomentMatrix (D k) + (n k : ℝ)⁻¹ • R
  let b_det : ℕ → EdgePair m → ℝ :=
    fun k ↦ bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star 0)
  have hb_det : Tendsto b_det atTop (𝓝 β_star) := by
    refine tendsto_bayesEstimator_of_consistency hn D R μ β_star (fun _ ↦ 0) hQ hM ?_
    simp only [Matrix.mulVec_zero, smul_zero, tendsto_const_nhds]
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hA : Tendsto A atTop (𝓝 Q) := by
    have hR0 : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • R) atTop (𝓝 0) := by
      simpa using hinv_n.smul_const R
    simpa [A] using hM.add hR0
  have hA_inv_entry :=
    ProbabilityTheory.tendsto_matrix_inv_of_isUnit
      (fun e₁ e₂ ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA e₁) e₂) hQ_unit
  let B : ℝ := (∑ e₁ : EdgePair m, ∑ e₂ : EdgePair m, |Q⁻¹ e₁ e₂|) + 1
  have hB_pos : 0 < B := by
    have hsum_nonneg : 0 ≤ ∑ e₁ : EdgePair m, ∑ e₂ : EdgePair m, |Q⁻¹ e₁ e₂| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hev_det : ∀ᶠ k in atTop, ∀ e : EdgePair m, |b_det k e - β_star e| < δ / 2 := by
    rw [eventually_all]
    intro e
    have he := tendsto_pi_nhds.1 hb_det e
    exact Metric.tendsto_nhds.1 he (δ / 2) (half_pos hδ)
  have hev_inv : ∀ᶠ k in atTop, ∀ e₁ : EdgePair m, ∑ e₂ : EdgePair m, |(A k)⁻¹ e₁ e₂| ≤ B := by
    rw [eventually_all]
    intro e₁
    have hsum_tendsto :
        Tendsto (fun k ↦ ∑ e₂ : EdgePair m, |(A k)⁻¹ e₁ e₂|) atTop
          (𝓝 (∑ e₂ : EdgePair m, |Q⁻¹ e₁ e₂|)) :=
      tendsto_finsetSum Finset.univ fun e₂ _ ↦ (hA_inv_entry e₁ e₂).abs
    have hlt_B : (∑ e₂ : EdgePair m, |Q⁻¹ e₁ e₂|) < B := by
      have hrest :
          ∑ e₂ : EdgePair m, |Q⁻¹ e₁ e₂| ≤
            ∑ e₁' : EdgePair m, ∑ e₂ : EdgePair m, |Q⁻¹ e₁' e₂| :=
        Finset.single_le_sum (f := fun e₁' : EdgePair m ↦ ∑ e₂ : EdgePair m, |Q⁻¹ e₁' e₂|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e₁)
      dsimp [B]
      linarith
    filter_upwards [hsum_tendsto.eventually (gt_mem_nhds hlt_B)] with k hk
    exact le_of_lt hk
  let η : ℝ := (δ / 2) / B
  have hη_pos : 0 < η := div_pos (half_pos hδ) hB_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hε η hη_pos)
    (Eventually.of_forall (fun _ ↦ zero_le)) ?_
  filter_upwards [hn.eventually_gt_atTop 0, hev_det, hev_inv] with k hk_pos hdet_k hinv_k
  have hnk : 0 < n k := Nat.cast_pos.mp hk_pos
  refine measure_mono fun ω hω ↦ ?_
  rcases hω with ⟨e, he⟩
  rw [Set.mem_ofPred]
  by_contra hnot
  push Not at hnot
  have hdecomp :
      bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)) e =
        b_det k e +
          ((A k)⁻¹ *ᵥ ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω))) e := by
    have h1 := bayesEstimator_observedCostVec_eq hnk (D k) R μ β_star (ε k ω)
    have h0 := bayesEstimator_observedCostVec_eq hnk (D k) R μ β_star 0
    simp only [Matrix.mulVec_zero, smul_zero, add_zero] at h0
    rw [h1, Matrix.mulVec_add, ← h0]
    rfl
  have herr_le :
      |((A k)⁻¹ *ᵥ ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω))) e| ≤ δ / 2 := by
    rw [Matrix.mulVec, dotProduct]
    calc
      |∑ e₂ : EdgePair m,
          (A k)⁻¹ e e₂ * ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e₂|
        ≤ ∑ e₂ : EdgePair m,
            |(A k)⁻¹ e e₂ * ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e₂| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e₂ : EdgePair m, |(A k)⁻¹ e e₂| * η := by
        refine Finset.sum_le_sum fun e₂ _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hnot e₂)) (abs_nonneg _)
      _ = (∑ e₂ : EdgePair m, |(A k)⁻¹ e e₂|) * η := by
        rw [← Finset.sum_mul]
      _ ≤ B * η := mul_le_mul_of_nonneg_right (hinv_k e) (le_of_lt hη_pos)
      _ = δ / 2 := mul_div_cancel₀ (δ / 2) (ne_of_gt hB_pos)
  have htot :
      |bayesEstimator (designMatrix (D k)) R μ
          (observedCostVec (D k) β_star (ε k ω)) e - β_star e| < δ := by
    rw [hdecomp, show b_det k e +
        ((A k)⁻¹ *ᵥ ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω))) e - β_star e =
      (b_det k e - β_star e) +
        ((A k)⁻¹ *ᵥ ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω))) e by ring]
    have htri_abs := abs_add_le (b_det k e - β_star e)
      (((A k)⁻¹ *ᵥ ((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω))) e)
    have hde := hdet_k e
    linarith
  exact not_le_of_gt htot he

/-! ### 4. Theorem 4, Boundary Counterexample, and Joint Witness -/

/-- **Theorem 4, Eventual True Route Cost Bound** (`\label{thm:minproblimit}`, `main.tex:533-534`):
under the consistency assumptions of Theorem 4(a) and the triangle inequality of Theorem 4(b)
(`hm : 3 ≤ m`), any sequence of Algorithm 4 outputs `a_hat k` under the Bayesian posterior
estimates `β_hat k` and any optimal circuit `a_star` eventually satisfy
`trueRouteCost β_star (a_hat k) ≤ rslApproxFactor m * trueRouteCost β_star a_star`. -/
theorem thm_minproblimit_eventually_trueRouteCost {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → (Fin m → Fin m)}
    (ha_hat : ∀ k, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
      (a_hat k)) :
    ∀ᶠ k in atTop,
      trueRouteCost β_star (a_hat k) ≤ rslApproxFactor m * trueRouteCost β_star a_star := by
  obtain ⟨δ, hδ_pos, hδ_stab⟩ := exists_pos_gap_isAlg4Output β_star
  have hβ := tendsto_bayesEstimator_of_consistency hn D R μ β_star ε hQ hM hε
  have hev : ∀ᶠ k in atTop, ∀ e : EdgePair m,
      |bayesEstimator (designMatrix (D k)) R μ
        (observedCostVec (D k) β_star (ε k)) e - β_star e| < δ := by
    rw [eventually_all]
    intro e
    exact Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hβ e) δ hδ_pos
  filter_upwards [hev] with k hk
  have hnn_star : IsAlg4Output β_star (a_hat k) :=
    hδ_stab _ hk (a_hat k) (ha_hat k)
  exact trueRouteCost_le_rslApproxFactor_mul hm htri hnn_star
    (mem_hamiltonianTours_iff a_star |>.mp (isOptimalCircuit_iff _ _ _ |>.mp hstar).1)

/-- **Theorem 4, Eventual Predicted Route Cost Bound with Tolerance `ε_tol > 0`**
(`\label{thm:minproblimit}`, `main.tex:530-535`): under Theorem 4(a)–(b) (`3 ≤ m`), for every
`ε_tol > 0`, the predicted route cost `predictedRouteCost (β_hat k) (a_hat k)` is eventually at
most `rslApproxFactor m * trueRouteCost β_star a_star + ε_tol`. -/
theorem thm_minproblimit_eventually_predictedRouteCost_add_eps {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → (Fin m → Fin m)}
    (ha_hat : ∀ k, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
      (a_hat k))
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    ∀ᶠ k in atTop,
      predictedRouteCost
        (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
        (a_hat k) ≤
        rslApproxFactor m * trueRouteCost β_star a_star + ε_tol := by
  have htrue := thm_minproblimit_eventually_trueRouteCost hm hn D R μ β_star ε
    hQ hM hε htri hstar ha_hat
  have hβ := tendsto_bayesEstimator_of_consistency hn D R μ β_star ε hQ hM hε
  let δ : ℝ := ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)
  have hcard_pos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hε_tol hcard_pos
  have hev : ∀ᶠ k in atTop, ∀ e : EdgePair m,
      |bayesEstimator (designMatrix (D k)) R μ
        (observedCostVec (D k) β_star (ε k)) e - β_star e| < δ := by
    rw [eventually_all]
    intro e
    exact Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hβ e) δ hδ_pos
  filter_upwards [htrue, hev] with k htrue_k hk
  let β_hat := bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k))
  have hdiff := abs_predictedRouteCost_sub_trueRouteCost_le β_hat β_star (a_hat k)
  have hsum_le : (∑ e : EdgePair m, |β_hat e - β_star e|) ≤ ε_tol := by
    calc
      (∑ e : EdgePair m, |β_hat e - β_star e|)
        ≤ ∑ _e : EdgePair m, δ := Finset.sum_le_sum fun e _ ↦ le_of_lt (hk e)
      _ = (Fintype.card (EdgePair m) : ℝ) * δ := by simp
      _ ≤ ((Fintype.card (EdgePair m) : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
      _ = ε_tol := mul_div_cancel₀ ε_tol (ne_of_gt hcard_pos)
  have hpred_le : predictedRouteCost β_hat (a_hat k) ≤ trueRouteCost β_star (a_hat k) + ε_tol := by
    have := (abs_le.mp (hdiff.trans hsum_le)).2
    linarith
  linarith

private lemma exists_pos_slack_of_strict_slack {m : ℕ}
    (β_star : EdgePair m → ℝ) (a_star : Fin m → Fin m)
    (h_slack : ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn < rslApproxFactor m * trueRouteCost β_star a_star) :
    ∃ ε_slack > 0, ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn + ε_slack ≤ rslApproxFactor m * trueRouteCost β_star a_star := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_lower_bound_of_finite
    (fun a_nn : Fin m → Fin m ↦
      rslApproxFactor m * trueRouteCost β_star a_star - trueRouteCost β_star a_nn)
  refine ⟨2 * δ, by linarith, fun a_nn hnn ↦ ?_⟩
  have h := hδ_le a_nn (sub_pos.mpr (h_slack a_nn hnn))
  linarith

/-- **Theorem 4, Eventual Predicted Route Cost Bound under Strict Slack**
(`\label{thm:minproblimit}`, `main.tex:537-545`): under Theorem 4(a) and the strict slack condition
$\tau(\mathbf{a}_{\mathrm{NN}}) < C \tau(\mathbf{a}^*)$ for all nearest-neighbor tours under
`β_star`, the unshifted inequality
`predictedRouteCost (β_hat k) (a_hat k) ≤ rslApproxFactor m * trueRouteCost β_star a_star`
holds eventually. -/
theorem thm_minproblimit_eventually_of_strict_slack {m : ℕ}
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0))
    {a_star : Fin m → Fin m}
    (h_slack : ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn < rslApproxFactor m * trueRouteCost β_star a_star)
    {a_hat : ℕ → (Fin m → Fin m)}
    (ha_hat : ∀ k, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
      (a_hat k)) :
    ∀ᶠ k in atTop,
      predictedRouteCost
        (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
        (a_hat k) ≤
        rslApproxFactor m * trueRouteCost β_star a_star := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_stab⟩ := exists_pos_gap_isAlg4Output β_star
  obtain ⟨ε_slack, hε_slack_pos, hε_slack⟩ :=
    exists_pos_slack_of_strict_slack β_star a_star h_slack
  have hβ := tendsto_bayesEstimator_of_consistency hn D R μ β_star ε hQ hM hε
  have hcard_pos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ) + 1 := by positivity
  let δ : ℝ := min δ₀ (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hε_slack_pos hcard_pos)
  have hev : ∀ᶠ k in atTop, ∀ e : EdgePair m,
      |bayesEstimator (designMatrix (D k)) R μ
        (observedCostVec (D k) β_star (ε k)) e - β_star e| < δ := by
    rw [eventually_all]
    intro e
    exact Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hβ e) δ hδ_pos
  filter_upwards [hev] with k hk
  let β_hat := bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k))
  have hnn_star : IsAlg4Output β_star (a_hat k) :=
    hδ₀_stab β_hat (fun e ↦ lt_of_lt_of_le (hk e) (min_le_left _ _)) (a_hat k) (ha_hat k)
  have hslack_k := hε_slack (a_hat k) hnn_star
  have hdiff := abs_predictedRouteCost_sub_trueRouteCost_le β_hat β_star (a_hat k)
  have hsum_le : (∑ e : EdgePair m, |β_hat e - β_star e|) ≤ ε_slack := by
    calc
      (∑ e : EdgePair m, |β_hat e - β_star e|)
        ≤ ∑ _e : EdgePair m, (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
        Finset.sum_le_sum fun e _ ↦ le_of_lt (lt_of_lt_of_le (hk e) (min_le_right _ _))
      _ = (Fintype.card (EdgePair m) : ℝ) *
          (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) := by simp
      _ ≤ ((Fintype.card (EdgePair m) : ℝ) + 1) *
          (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hε_slack_pos hcard_pos))
      _ = ε_slack := mul_div_cancel₀ ε_slack (ne_of_gt hcard_pos)
  have hpred_le := (abs_le.mp (hdiff.trans hsum_le)).2
  linarith

/-- **Theorem 4, Eventual Predicted Route Cost Bound away from the RSL Boundary**
(`\label{thm:minproblimit}`, `main.tex:533-545`): under Theorem 4(a)–(b) (`3 ≤ m`), if no
nearest-neighbor tour under `β_star` attains the exact Rosenkrantz–Stearns–Lewis boundary equality
`trueRouteCost β_star a_nn = rslApproxFactor m * trueRouteCost β_star a_star`, then
`predictedRouteCost (β_hat k) (a_hat k) ≤ rslApproxFactor m * trueRouteCost β_star a_star` holds
eventually. -/
theorem thm_minproblimit_eventually_of_ne_boundary {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k)) atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    (h_ne : ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn ≠ rslApproxFactor m * trueRouteCost β_star a_star)
    {a_hat : ℕ → (Fin m → Fin m)}
    (ha_hat : ∀ k, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
      (a_hat k)) :
    ∀ᶠ k in atTop,
      predictedRouteCost
        (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k)))
        (a_hat k) ≤
        rslApproxFactor m * trueRouteCost β_star a_star := by
  have hstar_ham : IsHamiltonianTour a_star :=
    mem_hamiltonianTours_iff a_star |>.mp (isOptimalCircuit_iff _ _ _ |>.mp hstar).1
  refine thm_minproblimit_eventually_of_strict_slack hn D R μ β_star ε hQ hM hε ?_ ha_hat
  intro a_nn hnn
  exact lt_of_le_of_ne (trueRouteCost_le_rslApproxFactor_mul hm htri hnn hstar_ham)
    (h_ne a_nn hnn)

/-- **Theorem 4, Convergence in Probability for True and `+ ε_tol` Predicted Route Cost**
(`\label{thm:minproblimit}`, `main.tex:294-304, 517-536`): under Assumptions (a) and (b) on a
measure space `(Ω, P)` (`3 ≤ m`), the probability that `trueRouteCost β_star (a_hat k ω)` exceeds
`rslApproxFactor m * trueRouteCost β_star a_star` converges to `0`, and for every `ε_tol > 0`, the
probability that `predictedRouteCost (β_hat k ω) (a_hat k ω)` exceeds
`rslApproxFactor m * trueRouteCost β_star a_star + ε_tol` converges to `0`. -/
theorem thm_minproblimit_eps_prob
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor m * trueRouteCost β_star a_star <
          trueRouteCost β_star (a_hat k ω)})
      atTop (𝓝 0) ∧
    ∀ ε_tol > 0, Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor m * trueRouteCost β_star a_star + ε_tol <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_stab⟩ := exists_pos_gap_isAlg4Output β_star
  have hstar_ham : IsHamiltonianTour a_star :=
    mem_hamiltonianTours_iff a_star |>.mp (isOptimalCircuit_iff _ _ _ |>.mp hstar).1
  refine ⟨?_, fun ε_tol hε_tol ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_bayesEstimator_dist_gt_zero P hn D R μ β_star ε hQ hM hε hδ₀_pos)
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun k ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hnn_star : IsAlg4Output β_star (a_hat k ω) :=
      hδ₀_stab _ hnot (a_hat k ω) (ha_hat k ω)
    have hle := trueRouteCost_le_rslApproxFactor_mul hm htri hnn_star hstar_ham
    exact not_le_of_gt hω hle
  · have hcard_pos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ) + 1 := by positivity
    let δ : ℝ := min δ₀ (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hε_tol hcard_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_bayesEstimator_dist_gt_zero P hn D R μ β_star ε hQ hM hε hδ_pos)
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun k ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hnot
    push Not at hnot
    let β_hat := bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω))
    have hnn_star : IsAlg4Output β_star (a_hat k ω) :=
      hδ₀_stab β_hat (fun e ↦ lt_of_lt_of_le (hnot e) (min_le_left _ _))
        (a_hat k ω) (ha_hat k ω)
    have htrue_le := trueRouteCost_le_rslApproxFactor_mul hm htri hnn_star hstar_ham
    have hdiff := abs_predictedRouteCost_sub_trueRouteCost_le β_hat β_star (a_hat k ω)
    have hsum_le : (∑ e : EdgePair m, |β_hat e - β_star e|) ≤ ε_tol := by
      calc
        (∑ e : EdgePair m, |β_hat e - β_star e|)
          ≤ ∑ _e : EdgePair m, (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          Finset.sum_le_sum fun e _ ↦ le_of_lt (lt_of_lt_of_le (hnot e) (min_le_right _ _))
        _ = (Fintype.card (EdgePair m) : ℝ) *
            (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) := by simp
        _ ≤ ((Fintype.card (EdgePair m) : ℝ) + 1) *
            (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hε_tol hcard_pos))
        _ = ε_tol := mul_div_cancel₀ ε_tol (ne_of_gt hcard_pos)
    have hpred_le := (abs_le.mp (hdiff.trans hsum_le)).2
    linarith

/-- **Theorem 4, Probability-1 Convergence Form for True and `+ ε_tol` Predicted Route Cost**
(`\label{thm:minproblimit}`, `main.tex:294-304`): on a probability space `(Ω, P)`
(`[IsProbabilityMeasure P]`, `3 ≤ m`), under Assumptions (a) and (b), both
$P(\tau(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*)) \to 1$ and, for every $\varepsilon > 0$,
$P(\hat{y}(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*) + \varepsilon) \to 1$ as $n \to \infty$. -/
theorem thm_minproblimit_eps_prob_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        trueRouteCost β_star (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star})
      atTop (𝓝 1) ∧
    ∀ ε_tol > 0, Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star + ε_tol})
      atTop (𝓝 1) := by
  have h0 := thm_minproblimit_eps_prob P hm hn D R μ β_star ε hQ hM hε htri hstar ha_hat
  have hcomp : ∀ (f : ℕ → Ω → ℝ) (c : ℝ),
      Tendsto (fun k ↦ P {ω | c < f k ω}) atTop (𝓝 0) →
      Tendsto (fun k ↦ P {ω | f k ω ≤ c}) atTop (𝓝 1) := by
    intro f c hbad
    have hsub : Tendsto (fun k ↦ (1 : ℝ≥0∞) - P {ω | c < f k ω}) atTop (𝓝 1) := by
      have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hbad
        (Or.inl ENNReal.one_ne_top)
      rwa [tsub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · rw [tsub_le_iff_right]
      have hunion : Set.univ = {ω | f k ω ≤ c} ∪ {ω | c < f k ω} := by
        ext ω
        simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, true_iff]
        exact le_or_gt _ _
      calc
        (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P ({ω | f k ω ≤ c} ∪ {ω | c < f k ω}) := by rw [hunion]
        _ ≤ P {ω | f k ω ≤ c} + P {ω | c < f k ω} := measure_union_le _ _
    · calc
        P {ω | f k ω ≤ c} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
  exact ⟨hcomp (fun k ω ↦ trueRouteCost β_star (a_hat k ω)) _ h0.1,
    fun ε_tol hε_tol ↦ hcomp (fun k ω ↦ predictedRouteCost
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) _ (h0.2 ε_tol hε_tol)⟩

/-- **Theorem 4, Convergence in Probability under Strict Slack**
(`\label{thm:minproblimit}`, `main.tex:301-303, 537-545`): on a probability space `(Ω, P)`
(`[IsProbabilityMeasure P]`), under Assumption (a) and the strict slack condition
$\tau(\mathbf{a}_{\mathrm{NN}}) < C \tau(\mathbf{a}^*)$, the probability
$P(\hat{y}(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*))$ converges to `1` (and the complementary
violation probability converges to `0`) as $n \to \infty$. -/
theorem thm_minproblimit_prob
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ}
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    {a_star : Fin m → Fin m}
    (h_slack : ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn < rslApproxFactor m * trueRouteCost β_star a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor m * trueRouteCost β_star a_star <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0) ∧
    Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star})
      atTop (𝓝 1) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_stab⟩ := exists_pos_gap_isAlg4Output β_star
  obtain ⟨ε_slack, hε_slack_pos, hε_slack⟩ :=
    exists_pos_slack_of_strict_slack β_star a_star h_slack
  have hcard_pos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ) + 1 := by positivity
  let δ : ℝ := min δ₀ (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hε_slack_pos hcard_pos)
  let S : ℕ → Set Ω := fun k ↦
    {ω | predictedRouteCost
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω) ≤
      rslApproxFactor m * trueRouteCost β_star a_star}
  let B : ℕ → Set Ω := fun k ↦
    {ω | rslApproxFactor m * trueRouteCost β_star a_star <
      predictedRouteCost
        (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
        (a_hat k ω)}
  have hbad : Tendsto (fun k ↦ P (B k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_bayesEstimator_dist_gt_zero P hn D R μ β_star ε hQ hM hε hδ_pos)
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun k ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hnot
    push Not at hnot
    let β_hat := bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω))
    have hnn_star : IsAlg4Output β_star (a_hat k ω) :=
      hδ₀_stab β_hat (fun e ↦ lt_of_lt_of_le (hnot e) (min_le_left _ _))
        (a_hat k ω) (ha_hat k ω)
    have hslack_k := hε_slack (a_hat k ω) hnn_star
    have hdiff := abs_predictedRouteCost_sub_trueRouteCost_le β_hat β_star (a_hat k ω)
    have hsum_le : (∑ e : EdgePair m, |β_hat e - β_star e|) ≤ ε_slack := by
      calc
        (∑ e : EdgePair m, |β_hat e - β_star e|)
          ≤ ∑ _e : EdgePair m, (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          Finset.sum_le_sum fun e _ ↦ le_of_lt (lt_of_lt_of_le (hnot e) (min_le_right _ _))
        _ = (Fintype.card (EdgePair m) : ℝ) *
            (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) := by simp
        _ ≤ ((Fintype.card (EdgePair m) : ℝ) + 1) *
            (ε_slack / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hε_slack_pos hcard_pos))
        _ = ε_slack := mul_div_cancel₀ ε_slack (ne_of_gt hcard_pos)
    have hpred_le := (abs_le.mp (hdiff.trans hsum_le)).2
    linarith
  refine ⟨hbad, ?_⟩
  have hsub_tendsto : Tendsto (fun k ↦ (1 : ℝ≥0∞) - P (B k)) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hbad
      (Or.inl ENNReal.one_ne_top)
    rwa [tsub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_tendsto tendsto_const_nhds
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · rw [tsub_le_iff_right]
    have hunion : Set.univ = S k ∪ B k := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, S, B, Set.mem_ofPred, true_iff]
      exact le_or_gt _ _
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S k ∪ B k) := by rw [hunion]
      _ ≤ P (S k) + P (B k) := measure_union_le (S k) (B k)
  · calc
      P (S k) ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ

/-- **Theorem 4, Convergence in Probability away from the RSL Boundary**
(`\label{thm:minproblimit}`, `main.tex:301-303, 533-545`): on a probability space `(Ω, P)`
(`[IsProbabilityMeasure P]`, `3 ≤ m`), under Assumptions (a) and (b), if no nearest-neighbor tour
under `β_star` attains the exact Rosenkrantz–Stearns–Lewis boundary equality
`trueRouteCost β_star a_nn = rslApproxFactor m * trueRouteCost β_star a_star`, then
$P(\hat{y}(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*)) \to 1$ as $n \to \infty$. -/
theorem thm_minproblimit_prob_of_ne_boundary
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    (h_ne : ∀ a_nn : Fin m → Fin m, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn ≠ rslApproxFactor m * trueRouteCost β_star a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor m * trueRouteCost β_star a_star <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0) ∧
    Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star})
      atTop (𝓝 1) := by
  have hstar_ham : IsHamiltonianTour a_star :=
    mem_hamiltonianTours_iff a_star |>.mp (isOptimalCircuit_iff _ _ _ |>.mp hstar).1
  refine thm_minproblimit_prob P hn D R μ β_star ε hQ hM hε ?_ ha_hat
  intro a_nn hnn
  exact lt_of_le_of_ne (trueRouteCost_le_rslApproxFactor_mul hm htri hnn hstar_ham)
    (h_ne a_nn hnn)

/-- **Case 1 Boundary Shrinkage Counterexample at $\tau(\hat{\mathbf{a}}) = C \tau(\mathbf{a}^*)$**
(`main.tex:535`): for `m ≥ 3` and `β_star = 0`, `SatisfiesEdgeTriangleInequality 0` holds and
every tour `a` has `trueRouteCost 0 a = 0`, so the boundary equality
`trueRouteCost 0 a_hat = rslApproxFactor m * trueRouteCost 0 a_star = 0` holds. However, under any
positive shrinkage estimate `β_hat = fun _ ↦ (c + 1)⁻¹` (`0 < c`, corresponding to prior precision
`R = 1` and positive prior mean `μ = fun _ ↦ 1`), every Hamiltonian permutation
`a_hat : Equiv.Perm (Fin m)` has strictly positive predicted route cost
`predictedRouteCost β_hat a_hat = m * (c + 1)⁻¹ > 0 = rslApproxFactor m * trueRouteCost 0 a_star`,
refuting the unshifted boundary implication at `main.tex:535`. -/
theorem boundary_shrinkage_predictedRouteCost_gt {m : ℕ} (hm : 3 ≤ m)
    {c : ℝ} (hc : 0 < c) (a_star : Fin m → Fin m) (a_hat : Equiv.Perm (Fin m)) :
    SatisfiesEdgeTriangleInequality (0 : EdgePair m → ℝ) ∧
    trueRouteCost (0 : EdgePair m → ℝ) (a_hat : Fin m → Fin m) =
      rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star ∧
    predictedRouteCost (fun _ : EdgePair m ↦ (c + 1)⁻¹) (a_hat : Fin m → Fin m) =
      (m : ℝ) * (c + 1)⁻¹ ∧
    rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star <
      predictedRouteCost (fun _ : EdgePair m ↦ (c + 1)⁻¹) (a_hat : Fin m → Fin m) := by
  have hzero_edge : ∀ u v : Fin m, edgeCostFn (0 : EdgePair m → ℝ) u v = 0 := by
    intro u v
    by_cases h : u = v <;> simp [edgeCostFn, h]
  have htri : SatisfiesEdgeTriangleInequality (0 : EdgePair m → ℝ) := by
    rw [satisfiesEdgeTriangleInequality_iff]
    refine ⟨fun _ ↦ le_rfl, fun u v w ↦ ?_⟩
    simp [hzero_edge]
  have htrue_zero : ∀ a : Fin m → Fin m, trueRouteCost (0 : EdgePair m → ℝ) a = 0 := by
    intro a
    simp [trueRouteCost_apply]
  have hpred :
      predictedRouteCost (fun _ : EdgePair m ↦ (c + 1)⁻¹) (a_hat : Fin m → Fin m) =
        (m : ℝ) * (c + 1)⁻¹ := by
    rw [predictedRouteCost_apply, ← Finset.sum_mul, sum_edgeIndicator_eq_card hm a_hat]
  have hpos : (0 : ℝ) < (m : ℝ) * (c + 1)⁻¹ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hc1_pos : (0 : ℝ) < (c + 1)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_pos hm_pos hc1_pos
  refine ⟨htri, ?_, hpred, ?_⟩
  · simp
  · rw [htrue_zero, mul_zero, hpred]
    exact hpos

/-- True edge-cost vector on `EdgePair 4` induced by the 1D metric `Optimization.nnWitnessCost`
on the vertices `0, 1, -2, 5`. -/
def fin4WitnessBeta : EdgePair 4 → ℝ :=
  fun e ↦ Optimization.nnWitnessCost e.1.1 e.1.2

theorem fin4WitnessBeta_def :
    fin4WitnessBeta = fun e ↦ Optimization.nnWitnessCost e.1.1 e.1.2 := by
  rfl

@[simp]
theorem fin4WitnessBeta_apply (e : EdgePair 4) :
    fin4WitnessBeta e = Optimization.nnWitnessCost e.1.1 e.1.2 := by
  rfl

private lemma nnWitnessCost_apply (u v : Fin 4) :
    Optimization.nnWitnessCost u v =
      |Optimization.nnWitnessPos u - Optimization.nnWitnessPos v| :=
  rfl

private lemma nnWitnessCost_self (u : Fin 4) :
    Optimization.nnWitnessCost u u = 0 := by
  rw [nnWitnessCost_apply, sub_self, abs_zero]

private lemma nnWitnessCost_comm (u v : Fin 4) :
    Optimization.nnWitnessCost u v = Optimization.nnWitnessCost v u := by
  rw [nnWitnessCost_apply, nnWitnessCost_apply, abs_sub_comm]

private lemma nnWitnessPos_eval :
    Optimization.nnWitnessPos 0 = 0 ∧
    Optimization.nnWitnessPos 1 = 1 ∧
    Optimization.nnWitnessPos 2 = -2 ∧
    Optimization.nnWitnessPos 3 = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma nnWitnessOptTour_eval :
    Optimization.nnWitnessOptTour 0 = 0 ∧
    Optimization.nnWitnessOptTour 1 = 2 ∧
    Optimization.nnWitnessOptTour 2 = 1 ∧
    Optimization.nnWitnessOptTour 3 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma cyclicNext_fin4_eval :
    Optimization.cyclicNext (0 : Fin 4) = 1 ∧
    Optimization.cyclicNext (1 : Fin 4) = 2 ∧
    Optimization.cyclicNext (2 : Fin 4) = 3 ∧
    Optimization.cyclicNext (3 : Fin 4) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp]
theorem edgeCostFn_fin4WitnessBeta :
    edgeCostFn fin4WitnessBeta = Optimization.nnWitnessCost := by
  ext u v
  by_cases h : u = v
  · subst h
    rw [edgeCostFn_self, nnWitnessCost_self]
  · rw [edgeCostFn_of_ne fin4WitnessBeta h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [mkEdgePair_of_lt hlt, fin4WitnessBeta_apply]
    · rw [mkEdgePair_of_gt hgt, fin4WitnessBeta_apply, nnWitnessCost_comm]

/-- **Joint Non-Vacuity Witness for Theorem 4 on `Fin 4`**: the edge-cost vector `fin4WitnessBeta`
on `m = 4` vertices satisfies:
1. `SatisfiesEdgeTriangleInequality fin4WitnessBeta`;
2. `Optimization.nnWitnessOptTour` is an optimal Hamiltonian circuit of cost `14`;
3. `id : Fin 4 → Fin 4` is an Algorithm 4 output of strictly suboptimal cost `16`; and
4. Every Algorithm 4 output `a_nn` under `fin4WitnessBeta` satisfies the strict slack condition
   `trueRouteCost fin4WitnessBeta a_nn <`
   `rslApproxFactor 4 * trueRouteCost fin4WitnessBeta Optimization.nnWitnessOptTour`
   (`≤ 16 < 1.5 * 14 = 21`). -/
theorem exists_thm_minproblimit_joint_witness_fin4 :
    SatisfiesEdgeTriangleInequality fin4WitnessBeta ∧
    IsOptimalCircuit fin4WitnessBeta (hamiltonianTours 4) Optimization.nnWitnessOptTour ∧
    trueRouteCost fin4WitnessBeta Optimization.nnWitnessOptTour = 14 ∧
    IsAlg4Output fin4WitnessBeta (id : Fin 4 → Fin 4) ∧
    trueRouteCost fin4WitnessBeta (id : Fin 4 → Fin 4) = 16 ∧
    ∀ a_nn : Fin 4 → Fin 4, IsAlg4Output fin4WitnessBeta a_nn →
      trueRouteCost fin4WitnessBeta a_nn <
        rslApproxFactor 4 * trueRouteCost fin4WitnessBeta Optimization.nnWitnessOptTour := by
  have htri : SatisfiesEdgeTriangleInequality fin4WitnessBeta := by
    rw [satisfiesEdgeTriangleInequality_iff, edgeCostFn_fin4WitnessBeta]
    refine ⟨fun e ↦ abs_nonneg _, fun u v w ↦ abs_sub_le _ _ _⟩
  rcases Optimization.exists_nearestNeighborTour_strictly_suboptimal_fin4 with
    ⟨hnn_id, hbij_opt, _, _⟩
  have hham_opt : IsHamiltonianTour Optimization.nnWitnessOptTour :=
    (isHamiltonianTour_iff _).mpr hbij_opt
  have hham_id : IsHamiltonianTour (id : Fin 4 → Fin 4) :=
    (isHamiltonianTour_iff _).mpr Function.bijective_id
  rcases nnWitnessPos_eval with ⟨hp0, hp1, hp2, hp3⟩
  rcases nnWitnessOptTour_eval with ⟨ho0, ho1, ho2, ho3⟩
  rcases cyclicNext_fin4_eval with ⟨hn0, hn1, hn2, hn3⟩
  have hcost_opt : trueRouteCost fin4WitnessBeta Optimization.nnWitnessOptTour = 14 := by
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 4)
        fin4WitnessBeta hham_opt, edgeCostFn_fin4WitnessBeta,
      Optimization.cyclicTourCost_def, Fin.sum_univ_four]
    simp only [Optimization.tourStepCost_def,
      hn0, hn1, hn2, hn3, ho0, ho1, ho2, ho3, nnWitnessCost_apply, hp0, hp1, hp2, hp3]
    norm_num
  have hcost_id : trueRouteCost fin4WitnessBeta (id : Fin 4 → Fin 4) = 16 := by
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 4)
        fin4WitnessBeta hham_id, edgeCostFn_fin4WitnessBeta,
      Optimization.cyclicTourCost_def, Fin.sum_univ_four]
    simp only [Optimization.tourStepCost_def, id_eq,
      hn0, hn1, hn2, hn3, nnWitnessCost_apply, hp0, hp1, hp2, hp3]
    norm_num
  have hlower : ∀ a ∈ hamiltonianTours 4, 14 ≤ trueRouteCost fin4WitnessBeta a := by
    intro a ha
    rw [mem_hamiltonianTours_iff] at ha
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 4)
        fin4WitnessBeta ha, edgeCostFn_fin4WitnessBeta]
    have hbij : Function.Bijective a := (isHamiltonianTour_iff a).mp ha
    obtain ⟨i, hi⟩ := hbij.2 (2 : Fin 4)
    obtain ⟨j, hj⟩ := hbij.2 (3 : Fin 4)
    have h2 := Optimization.two_mul_cost_le_cyclicTourCost
      (c := Optimization.nnWitnessCost)
      nnWitnessCost_self nnWitnessCost_comm
      (fun u v w ↦ abs_sub_le _ _ _) a i j
    rw [hi, hj] at h2
    have h23 : Optimization.nnWitnessCost 2 3 = 7 := by
      rw [nnWitnessCost_apply, hp2, hp3]
      norm_num
    linarith
  have hupper : ∀ a : Fin 4 → Fin 4, IsHamiltonianTour a →
      trueRouteCost fin4WitnessBeta a ≤ 16 := by
    intro a ha
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 4)
        fin4WitnessBeta ha, edgeCostFn_fin4WitnessBeta, Optimization.cyclicTourCost_def]
    let e_a : Equiv.Perm (Fin 4) := Equiv.ofBijective a (isHamiltonianTour_iff a |>.mp ha)
    let e_next : Equiv.Perm (Fin 4) :=
      { toFun := cyclicNext
        invFun := cyclicPrev
        left_inv := cyclicPrev_cyclicNext
        right_inv := cyclicNext_cyclicPrev }
    have hstep_le : ∀ i : Fin 4,
        Optimization.tourStepCost Optimization.nnWitnessCost a i ≤
          |Optimization.nnWitnessPos (a i) - 1| +
            |Optimization.nnWitnessPos (a (cyclicNext i)) - 1| := by
      intro i
      rw [Optimization.tourStepCost_def, optimization_cyclicNext_eq, nnWitnessCost_apply]
      have h1 := abs_sub_le (Optimization.nnWitnessPos (a i)) 1
        (Optimization.nnWitnessPos (a (cyclicNext i)))
      rwa [abs_sub_comm 1 (Optimization.nnWitnessPos (a (cyclicNext i)))] at h1
    have hsum1 :
        (∑ i : Fin 4, |Optimization.nnWitnessPos (a i) - 1|) = 8 := by
      have hcomp := Equiv.sum_comp e_a (fun u : Fin 4 ↦ |Optimization.nnWitnessPos u - 1|)
      change (∑ i : Fin 4, |Optimization.nnWitnessPos (a i) - 1|) =
        ∑ u : Fin 4, |Optimization.nnWitnessPos u - 1| at hcomp
      rw [hcomp, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
      norm_num
    have hsum2 :
        (∑ i : Fin 4, |Optimization.nnWitnessPos (a (cyclicNext i)) - 1|) = 8 := by
      have hcomp := Equiv.sum_comp (e_next.trans e_a)
        (fun u : Fin 4 ↦ |Optimization.nnWitnessPos u - 1|)
      change (∑ i : Fin 4, |Optimization.nnWitnessPos (a (cyclicNext i)) - 1|) =
        ∑ u : Fin 4, |Optimization.nnWitnessPos u - 1| at hcomp
      rw [hcomp, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
      norm_num
    calc
      (∑ i : Fin 4, Optimization.tourStepCost Optimization.nnWitnessCost a i)
        ≤ ∑ i : Fin 4, (|Optimization.nnWitnessPos (a i) - 1| +
            |Optimization.nnWitnessPos (a (cyclicNext i)) - 1|) :=
        Finset.sum_le_sum fun i _ ↦ hstep_le i
      _ = (∑ i : Fin 4, |Optimization.nnWitnessPos (a i) - 1|) +
          (∑ i : Fin 4, |Optimization.nnWitnessPos (a (cyclicNext i)) - 1|) :=
        Finset.sum_add_distrib
      _ = 16 := by linarith
  have hopt : IsOptimalCircuit fin4WitnessBeta (hamiltonianTours 4)
      Optimization.nnWitnessOptTour := by
    rw [isOptimalCircuit_iff]
    refine ⟨(mem_hamiltonianTours_iff _).mpr hham_opt, fun a ha ↦ ?_⟩
    rw [hcost_opt]
    exact hlower a ha
  have halg4_id : IsAlg4Output fin4WitnessBeta (id : Fin 4 → Fin 4) := by
    rw [isAlg4Output_iff, edgeCostFn_fin4WitnessBeta]
    exact hnn_id
  have hrsl4 : rslApproxFactor 4 = 3 / 2 := by
    rw [rslApproxFactor_def, Optimization.ceil_logb_two_eq_clog_two (by decide : 1 ≤ 4)]
    have hclog : Nat.clog 2 4 = 2 := by decide
    rw [hclog]
    norm_num
  refine ⟨htri, hopt, hcost_opt, halg4_id, hcost_id, fun a_nn hnn ↦ ?_⟩
  have hle16 := hupper a_nn (isHamiltonianTour_of_isAlg4Output hnn)
  rw [hrsl4, hcost_opt]
  linarith

end Papers.arxiv_2410_17392

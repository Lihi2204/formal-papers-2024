module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inkee Jung, Siu-Cheong Lau, "Logifold: A
   Geometrical Foundation of Ensemble Machine Learning", arXiv:2407.16177 (v2),
   https://arxiv.org/abs/2407.16177. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2407_16177.LinearLogicalGraph

/-!
# Universal Approximation of Measurable Functions by Linear Logical Graphs

This module formalizes the universal approximation theorem in Section II-A of Inkee Jung and
Siu-Cheong Lau, *Logifold: A Geometrical Foundation of Ensemble Machine Learning*
(`arXiv:2407.16177v2`).

We prove that every affine sign chamber `affineChamber l D σ` of a measurable domain
$D \subseteq \mathbb{R}^n$ is measurable and every linear logical function `G.eval` is measurable.
Using half-open axis-aligned boxes $\prod_{j=1}^n [a_j, b_j)$, coordinate-threshold affine maps
$x \mapsto x_j - c$, and inner/outer regularity of Lebesgue measure `volume` on $\mathbb{R}^n$, we
prove Theorem II.4 (`thm:UAT`) directly for measurable functions $f : D \to T$ (together with
ambient corollaries for $f : \mathbb{R}^n \to T$):
1. For any measurable domain $D \subseteq \mathbb{R}^n$ with $\mu(D) < \infty$, any finite nonempty
   target set $T$, any measurable function $f : D \to T$, and any $\epsilon > 0$, there exist a
   linear logical graph $G$ and a measurable subset $E \subseteq D$ with $\mu(E) < \epsilon$ such
   that $G.\mathrm{eval}(x) = f(x)$ for all $x \in D \setminus E$.
2. Moreover, there exists a countable family of measurable subsets $D_i \subseteq D$ and linear
   logical graphs $G_i$ such that $G_i.\mathrm{eval}|_{D_i} \equiv f|_{D_i}$ for all $i \in
   \mathbb{N}$, $\mu(D \setminus \bigcup_{i=0}^\infty D_i) = 0$, and $\mu(D_i) > 0$ for all $i$
   whenever $\mu(D) > 0$.

## Main declarations

* `Papers.arxiv_2407_16177.measurableSet_affineChamber`: measurability of `affineChamber l D σ`.
* `Papers.arxiv_2407_16177.LinearLogicalGraph.measurable_eval`: measurability of `G.eval`.
* `Papers.arxiv_2407_16177.LinearLogicalGraph.measurable_evalOnDomain`: measurability of
  `G.evalOnDomain D`.
* `Papers.arxiv_2407_16177.halfOpenBox`: half-open axis-aligned box
  $\prod_{j=1}^n [a_j, b_j) \subseteq \mathbb{R}^n$.
* `Papers.arxiv_2407_16177.coordThresholdAffine`: affine map with coordinates $x \mapsto x_j - c$.
* `Papers.arxiv_2407_16177.halfOpenBoxStepGraph`: linear logical graph realizing any step function
  determined by membership in a finite family of half-open boxes.
* `Papers.arxiv_2407_16177.exists_halfOpenBoxListUnion_symmDiff_volume_lt`: regularity
  approximation of a finite-measure measurable set in $\mathbb{R}^n$ by a finite union of half-open
  boxes.
* `Papers.arxiv_2407_16177.universal_approximation_measurable`: Theorem II.4 Part 1 (`thm:UAT`)
  for $f : D \to T$.
* `Papers.arxiv_2407_16177.exists_countable_linearLogical_cover`: Theorem II.4 Part 2 (`thm:UAT`)
  for $f : D \to T$.
* `Papers.arxiv_2407_16177.universal_approximation_measurable_ambient`,
  `Papers.arxiv_2407_16177.exists_countable_linearLogical_cover_ambient`: ambient versions for
  $f : \mathbb{R}^n \to T$.

## Source correspondence

* Theorem II.4 (`thm:UAT`, `submission.tex`, Section II-A): `universal_approximation_measurable`,
  `exists_countable_linearLogical_cover`.
-/

public section

namespace Papers.arxiv_2407_16177

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal symmDiff

/-! ### Measurability of affine chambers and linear logical functions -/

private lemma continuous_affineMap_coord {n m : ℕ}
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (j : Fin m) :
    Continuous (fun x : Fin n → ℝ ↦ l x j) := by
  have hlin : Continuous (fun x : Fin n → ℝ ↦ l.linear x j) :=
    (continuous_apply j).comp l.linear.continuous_of_finiteDimensional
  have heq : (fun x : Fin n → ℝ ↦ l x j) = fun x ↦ l.linear x j + l 0 j := by
    ext x
    have hx : l x = l.linear x +ᵥ l 0 := by
      simpa [sub_zero] using l.map_vadd 0 x
    rw [hx, vadd_eq_add, Pi.add_apply]
  rw [heq]
  exact hlin.add continuous_const

private lemma measurableSet_affineSignPattern_apply_eq {n m : ℕ}
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (j : Fin m) (b : Bool) :
    MeasurableSet {x : Fin n → ℝ | affineSignPattern l x j = b} := by
  cases b with
  | true =>
    have hset : {x : Fin n → ℝ | affineSignPattern l x j = true} =
        (fun x : Fin n → ℝ ↦ l x j) ⁻¹' Set.Ici 0 := by
      ext x
      simp [affineSignPattern_apply_eq_true_iff]
    rw [hset]
    exact measurableSet_Ici.preimage (continuous_affineMap_coord l j).measurable
  | false =>
    have hset : {x : Fin n → ℝ | affineSignPattern l x j = false} =
        (fun x : Fin n → ℝ ↦ l x j) ⁻¹' Set.Iio 0 := by
      ext x
      simp [affineSignPattern_apply_eq_false_iff]
    rw [hset]
    exact measurableSet_Iio.preimage (continuous_affineMap_coord l j).measurable

/-- The set of points in $\mathbb{R}^n$ having a prescribed affine sign pattern `σ` under `l` is
Borel measurable. -/
lemma measurableSet_affineSignPattern_eq {n m : ℕ}
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (σ : SignPattern m) :
    MeasurableSet {x : Fin n → ℝ | affineSignPattern l x = σ} := by
  have hset : {x : Fin n → ℝ | affineSignPattern l x = σ} =
      ⋂ j : Fin m, {x : Fin n → ℝ | affineSignPattern l x j = σ j} := by
    ext x
    simp [funext_iff]
  rw [hset]
  exact MeasurableSet.iInter (fun j ↦ measurableSet_affineSignPattern_apply_eq l j (σ j))

/-- Every affine sign chamber `affineChamber l D σ` of a measurable domain `D : Set (Fin n → ℝ)` is
measurable. -/
theorem measurableSet_affineChamber {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (σ : SignPattern m) :
    MeasurableSet (affineChamber l D σ) := by
  have hset : affineChamber l D σ = D ∩ {x : Fin n → ℝ | affineSignPattern l x = σ} := by
    ext x
    exact mem_affineChamber_iff l D σ x
  rw [hset]
  exact hD.inter (measurableSet_affineSignPattern_eq l σ)

private lemma measurable_evalFrom_aux {n : ℕ} {T : Type*} [Finite T] [MeasurableSpace T]
    (G : LinearLogicalGraph n T) :
    ∀ (r : ℕ) (v : G.I), G.rank v = r → Measurable (G.evalFrom v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hrank
    cases hnode : G.node v with
    | single next =>
      cases next with
      | inr t =>
        have heq : G.evalFrom v = fun _ ↦ t := by
          ext x
          rw [G.evalFrom_eq, G.stepVertex_of_single v x (.inr t) hnode]
        rw [heq]
        exact measurable_const
      | inl w =>
        have hlt : G.rank w < G.rank v :=
          G.rank_lt v w (by rw [hnode, LinearLogicalNode.hasEdge_single_iff])
        have heq : G.evalFrom v = G.evalFrom w := by
          ext x
          rw [G.evalFrom_eq, G.stepVertex_of_single v x (.inl w) hnode]
        rw [heq]
        exact ih (G.rank w) (hrank ▸ hlt) w rfl
    | branch m hm l next =>
      let branchFun : SignPattern m → (Fin n → ℝ) → T := fun σ ↦
        match next σ with
        | .inr t => fun _ ↦ t
        | .inl w => G.evalFrom w
      have hbranch_meas : ∀ σ : SignPattern m, Measurable (branchFun σ) := by
        intro σ
        dsimp [branchFun]
        cases hnext : next σ with
        | inr t => exact measurable_const
        | inl w =>
          have hlt : G.rank w < G.rank v :=
            G.rank_lt v w (by
              rw [hnode, LinearLogicalNode.hasEdge_branch_iff]
              exact ⟨σ, hnext⟩)
          exact ih (G.rank w) (hrank ▸ hlt) w rfl
      have heval : ∀ x : Fin n → ℝ, G.evalFrom v x = branchFun (affineSignPattern l x) x := by
        intro x
        rw [G.evalFrom_eq, G.stepVertex_of_branch v x m hm l next hnode]
        dsimp [branchFun]
        cases next (affineSignPattern l x) <;> rfl
      intro s hs
      have hpre : G.evalFrom v ⁻¹' s =
          ⋃ σ : SignPattern m,
            {x : Fin n → ℝ | affineSignPattern l x = σ} ∩ (branchFun σ ⁻¹' s) := by
        ext x
        simp only [mem_preimage, heval, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hx ↦ ⟨affineSignPattern l x, rfl, hx⟩,
          fun ⟨σ, hσ, hx⟩ ↦ hσ.symm ▸ hx⟩
      rw [hpre]
      exact MeasurableSet.iUnion (fun σ ↦
        (measurableSet_affineSignPattern_eq l σ).inter (hbranch_meas σ hs))

/-- Every linear logical function `G.eval : (Fin n → ℝ) → T` is Borel measurable. -/
theorem LinearLogicalGraph.measurable_eval {n : ℕ} {T : Type*} [Finite T]
    [MeasurableSpace T] (G : LinearLogicalGraph n T) :
    Measurable G.eval := by
  have heq : G.eval = G.evalFrom G.source := funext (G.eval_def)
  rw [heq]
  exact measurable_evalFrom_aux G (G.rank G.source) G.source rfl

/-- The domain restriction `G.evalOnDomain D : D → T` of any linear logical graph is measurable. -/
theorem LinearLogicalGraph.measurable_evalOnDomain {n : ℕ} {T : Type*} [Finite T]
    [MeasurableSpace T] (G : LinearLogicalGraph n T) (D : Set (Fin n → ℝ)) :
    Measurable (G.evalOnDomain D) := by
  have heq : G.evalOnDomain D = G.eval ∘ ((↑) : D → Fin n → ℝ) :=
    funext (G.evalOnDomain_apply D)
  rw [heq]
  exact G.measurable_eval.comp measurable_subtype_coe

/-! ### Half-open axis-aligned boxes and realization of step functions -/

/-- The half-open axis-aligned box $\prod_{j=1}^n [a_j, b_j) \subseteq \mathbb{R}^n$ with lower
corner `a` and upper corner `b`. -/
def halfOpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin n, a j ≤ x j ∧ x j < b j}

@[simp]
lemma mem_halfOpenBox_iff {n : ℕ} (a b x : Fin n → ℝ) :
    x ∈ halfOpenBox a b ↔ ∀ j : Fin n, a j ≤ x j ∧ x j < b j := by
  rfl

/-- A half-open box is the product of half-open intervals `Set.Ico (a j) (b j)`. -/
lemma halfOpenBox_eq_pi {n : ℕ} (a b : Fin n → ℝ) :
    halfOpenBox a b = Set.univ.pi (fun j ↦ Set.Ico (a j) (b j)) := by
  ext x
  simp [halfOpenBox]

/-- Every half-open axis-aligned box in $\mathbb{R}^n$ is Borel measurable. -/
lemma measurableSet_halfOpenBox {n : ℕ} (a b : Fin n → ℝ) :
    MeasurableSet (halfOpenBox a b) := by
  rw [halfOpenBox_eq_pi]
  exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

/-- The union of a finite list of half-open axis-aligned boxes in $\mathbb{R}^n$, where each pair
`(a, b)` in the list represents `halfOpenBox a b`. -/
def halfOpenBoxListUnion {n : ℕ} (boxes : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    Set (Fin n → ℝ) :=
  ⋃ p ∈ boxes, halfOpenBox p.1 p.2

@[simp]
lemma mem_halfOpenBoxListUnion_iff {n : ℕ} (boxes : List ((Fin n → ℝ) × (Fin n → ℝ)))
    (x : Fin n → ℝ) :
    x ∈ halfOpenBoxListUnion boxes ↔ ∃ p ∈ boxes, x ∈ halfOpenBox p.1 p.2 := by
  simp [halfOpenBoxListUnion]

/-- Any finite union of half-open axis-aligned boxes in $\mathbb{R}^n$ is Borel measurable. -/
lemma measurableSet_halfOpenBoxListUnion {n : ℕ}
    (boxes : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    MeasurableSet (halfOpenBoxListUnion boxes) := by
  induction boxes with
  | nil =>
    have hempty : halfOpenBoxListUnion ([] : List ((Fin n → ℝ) × (Fin n → ℝ))) = ∅ := by
      ext x
      simp [halfOpenBoxListUnion]
    rw [hempty]
    exact MeasurableSet.empty
  | cons hd tl ih =>
    have hcons : halfOpenBoxListUnion (hd :: tl) =
        halfOpenBox hd.1 hd.2 ∪ halfOpenBoxListUnion tl := by
      ext x
      simp [halfOpenBoxListUnion]
    rw [hcons]
    exact (measurableSet_halfOpenBox hd.1 hd.2).union ih

/-- The coordinate-threshold affine map $\mathbb{R}^n \to \mathbb{R}^m$ whose `i`-th coordinate is
$x \mapsto x_{j_i} - c_i$, where `thresh i = (j_i, c_i)`. -/
def coordThresholdAffine {n m : ℕ} (thresh : Fin m → Fin n × ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) where
  toFun x i := x (thresh i).1 - (thresh i).2
  linear :=
    { toFun := fun x i ↦ x (thresh i).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_vadd' p v := by
    ext i
    change (v + p) (thresh i).1 - (thresh i).2 =
      v (thresh i).1 + (p (thresh i).1 - (thresh i).2)
    simp [Pi.add_apply, add_sub_assoc]

@[simp]
lemma coordThresholdAffine_apply {n m : ℕ} (thresh : Fin m → Fin n × ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    coordThresholdAffine thresh x i = x (thresh i).1 - (thresh i).2 := by
  rfl

/-- For a finite family of half-open boxes `(a i, b i)` indexed by `i : ι`, the combined
coordinate-threshold affine map testing $x_j - a_{i,j} \ge 0$ (`false` flag) and
$x_j - b_{i,j} < 0$ (`true` flag) for all `(i, j) : ι × Fin n`. -/
noncomputable def boxFamilyThresholdAffine {n : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin n → ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin (Fintype.card (ι × Fin n × Bool)) → ℝ) :=
  let e := Fintype.equivFin (ι × Fin n × Bool)
  coordThresholdAffine (fun idx ↦
    let q := e.symm idx
    match q.2.2 with
    | false => (q.2.1, a q.1 q.2.1)
    | true => (q.2.1, b q.1 q.2.1))

/-- Boolean predicate on sign patterns of `boxFamilyThresholdAffine a b` decoding whether a point
lies in the `i`-th half-open box `halfOpenBox (a i) (b i)`. -/
noncomputable def signPatternInBox {n : ℕ} {ι : Type*} [Fintype ι]
    (i : ι) (σ : SignPattern (Fintype.card (ι × Fin n × Bool))) : Bool :=
  let e := Fintype.equivFin (ι × Fin n × Bool)
  decide (∀ j : Fin n, σ (e (i, j, false)) = true ∧ σ (e (i, j, true)) = false)

/-- Evaluating `signPatternInBox i` on the affine sign pattern of `boxFamilyThresholdAffine a b` at
`x` decides membership `x ∈ halfOpenBox (a i) (b i)`. -/
lemma signPatternInBox_affineSignPattern_eq_true_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin n → ℝ) (i : ι) (x : Fin n → ℝ) :
    signPatternInBox i (affineSignPattern (boxFamilyThresholdAffine a b) x) = true ↔
      x ∈ halfOpenBox (a i) (b i) := by
  unfold signPatternInBox boxFamilyThresholdAffine
  rw [decide_eq_true_iff, mem_halfOpenBox_iff]
  refine forall_congr' (fun j ↦ ?_)
  rw [affineSignPattern_apply_eq_true_iff, affineSignPattern_apply_eq_false_iff]
  simp only [coordThresholdAffine_apply, Equiv.symm_apply_apply, sub_nonneg, sub_lt_zero]

/-- Any step function `g : (Fin n → ℝ) → T` determined by the box-membership profile
`fun i : ι ↦ decide (x ∈ halfOpenBox (a i) (b i))` via a decision rule `rule : (ι → Bool) → T` is
realized by a depth-1 linear logical graph `LinearLogicalGraph.ofChamberAssignment`. -/
noncomputable def halfOpenBoxStepGraph {n : ℕ} {ι : Type*} [Fintype ι]
    {T : Type*} [Finite T]
    (a b : ι → Fin n → ℝ) (rule : (ι → Bool) → T) :
    LinearLogicalGraph n T :=
  LinearLogicalGraph.ofChamberAssignment (boxFamilyThresholdAffine a b)
    (fun σ ↦ rule (fun i ↦ signPatternInBox i σ))

@[simp]
theorem halfOpenBoxStepGraph_eval {n : ℕ} {ι : Type*} [Fintype ι]
    {T : Type*} [Finite T]
    (a b : ι → Fin n → ℝ) (rule : (ι → Bool) → T) (x : Fin n → ℝ) :
    (halfOpenBoxStepGraph a b rule).eval x =
      rule (fun i ↦ @decide (x ∈ halfOpenBox (a i) (b i)) (Classical.propDecidable _)) := by
  unfold halfOpenBoxStepGraph
  rw [LinearLogicalGraph.ofChamberAssignment_eval]
  congr 1
  ext i
  by_cases hx : x ∈ halfOpenBox (a i) (b i)
  · have h1 : signPatternInBox i (affineSignPattern (boxFamilyThresholdAffine a b) x) = true :=
      (signPatternInBox_affineSignPattern_eq_true_iff a b i x).2 hx
    rw [h1, @decide_eq_true _ (Classical.propDecidable _) hx]
  · have h1 : signPatternInBox i (affineSignPattern (boxFamilyThresholdAffine a b) x) = false :=
      Bool.eq_false_iff.2 (fun ht ↦
        hx ((signPatternInBox_affineSignPattern_eq_true_iff a b i x).1 ht))
    rw [h1, @decide_eq_false _ (Classical.propDecidable _) hx]

/-- Given a finite family of lists of half-open boxes `boxes : T → List ((Fin n → ℝ) × (Fin n → ℝ))`
indexed by a finite nonempty target type `T`, construct a linear logical graph whose evaluation maps
every point `x` lying in a unique box union `halfOpenBoxListUnion (boxes t)` to `t`. -/
noncomputable def boxListFamilyGraph {n : ℕ}
    {T : Type*} [Fintype T] [Nonempty T]
    (boxes : T → List ((Fin n → ℝ) × (Fin n → ℝ))) :
    LinearLogicalGraph n T :=
  let ι := Σ t : T, Fin (boxes t).length
  let a : ι → Fin n → ℝ := fun ⟨t, k⟩ ↦ ((boxes t).get k).1
  let b : ι → Fin n → ℝ := fun ⟨t, k⟩ ↦ ((boxes t).get k).2
  let rule : (ι → Bool) → T := fun mem ↦
    if h : ∃ t : T, ∃ k : Fin (boxes t).length, mem ⟨t, k⟩ = true then
      Classical.choose h
    else
      Classical.arbitrary T
  halfOpenBoxStepGraph a b rule

/-- If `x` belongs to `halfOpenBoxListUnion (boxes t)` and does not belong to
`halfOpenBoxListUnion (boxes t')` for any `t' ≠ t`, then `boxListFamilyGraph boxes` evaluates to
`t` at `x`. -/
theorem boxListFamilyGraph_eval_of_unique_mem {n : ℕ}
    {T : Type*} [Fintype T] [Nonempty T]
    (boxes : T → List ((Fin n → ℝ) × (Fin n → ℝ)))
    {x : Fin n → ℝ} {t : T}
    (hmem : x ∈ halfOpenBoxListUnion (boxes t))
    (huniq : ∀ t' : T, x ∈ halfOpenBoxListUnion (boxes t') → t' = t) :
    (boxListFamilyGraph boxes).eval x = t := by
  classical
  unfold boxListFamilyGraph
  rw [halfOpenBoxStepGraph_eval]
  have hmem_idx : ∀ t' : T,
      (∃ k : Fin (boxes t').length,
        @decide (x ∈ halfOpenBox ((boxes t').get k).1 ((boxes t').get k).2)
          (Classical.propDecidable _) = true) ↔
        x ∈ halfOpenBoxListUnion (boxes t') := by
    intro t'
    rw [mem_halfOpenBoxListUnion_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(boxes t').get k, List.get_mem (boxes t') k, of_decide_eq_true hk⟩
    · rintro ⟨p, hp, hxp⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hp
      exact ⟨k, @decide_eq_true _ (Classical.propDecidable _) hxp⟩
  have hex : ∃ t' : T, ∃ k : Fin (boxes t').length,
      @decide (x ∈ halfOpenBox ((boxes t').get k).1 ((boxes t').get k).2)
        (Classical.propDecidable _) = true :=
    ⟨t, (hmem_idx t).2 hmem⟩
  dsimp
  split_ifs with h
  · exact huniq (Classical.choose h) ((hmem_idx (Classical.choose h)).1
      (Classical.choose_spec h))
  · exact False.elim (h hex)

/-! ### Regularity approximation of Lebesgue-measurable sets by half-open boxes -/

private lemma ball_half_subset_halfOpenBox {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball x (r / 2) ⊆
      halfOpenBox (fun j ↦ x j - r / 2) (fun j ↦ x j + r / 2) := by
  intro y hy
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hr)] at hy
  intro j
  have hj := hy j
  rw [Real.dist_eq, abs_lt] at hj
  exact ⟨by linarith, by linarith⟩

private lemma halfOpenBox_subset_ball {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    halfOpenBox (fun j ↦ x j - r / 2) (fun j ↦ x j + r / 2) ⊆
      Metric.ball x r := by
  intro y hy
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro j
  obtain ⟨h1, h2⟩ := hy j
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Any Lebesgue-measurable set `S : Set (Fin n → ℝ)` of finite measure (`volume S < ⊤`) can be
approximated to within any tolerance `δ > 0` in symmetric-difference measure by a finite union of
half-open axis-aligned boxes. -/
theorem exists_halfOpenBoxListUnion_symmDiff_volume_lt {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ boxes : List ((Fin n → ℝ) × (Fin n → ℝ)),
      volume (symmDiff S (halfOpenBoxListUnion boxes)) < δ := by
  classical
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  have hδ'_ne_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hhalf_pos : 0 < δ' / 2 := ENNReal.half_pos hδ'_pos.ne'
  obtain ⟨K, hKS, hK_comp, hSK_lt⟩ :=
    hS.exists_isCompact_sdiff_lt (μ := volume) hS_fin.ne hhalf_pos.ne'
  obtain ⟨O, hSO, hO_open, _, hOS_lt⟩ :=
    hS.exists_isOpen_sdiff_lt (μ := volume) hS_fin.ne hhalf_pos.ne'
  have hKO : K ⊆ O := hKS.trans hSO
  have hex_r : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ O :=
    fun x ↦ Metric.isOpen_iff.1 hO_open x.1 (hKO x.2)
  let r : K → ℝ := fun x ↦ Classical.choose (hex_r x)
  have hr_pos : ∀ x : K, 0 < r x := fun x ↦ (Classical.choose_spec (hex_r x)).1
  have hr_sub : ∀ x : K, Metric.ball x.1 (r x) ⊆ O :=
    fun x ↦ (Classical.choose_spec (hex_r x)).2
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := by
    intro y hy
    exact mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  obtain ⟨F, hF_cover⟩ :=
    hK_comp.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
      (fun _ ↦ Metric.isOpen_ball) hcover
  let boxCorners : K → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun x ↦ ((fun j ↦ x.1 j - r x / 2), (fun j ↦ x.1 j + r x / 2))
  let boxes : List ((Fin n → ℝ) × (Fin n → ℝ)) := F.toList.map boxCorners
  refine ⟨boxes, ?_⟩
  have hKU : K ⊆ halfOpenBoxListUnion boxes := by
    intro y hy
    have hyF := hF_cover hy
    simp only [mem_iUnion] at hyF
    rcases hyF with ⟨x, hxF, hyball⟩
    rw [mem_halfOpenBoxListUnion_iff]
    refine ⟨boxCorners x, List.mem_map.2 ⟨x, Finset.mem_toList.2 hxF, rfl⟩, ?_⟩
    exact ball_half_subset_halfOpenBox x.1 (hr_pos x) hyball
  have hUO : halfOpenBoxListUnion boxes ⊆ O := by
    intro y hy
    rw [mem_halfOpenBoxListUnion_iff] at hy
    rcases hy with ⟨p, hp, hyp⟩
    rcases List.mem_map.1 hp with ⟨x, _, rfl⟩
    exact hr_sub x (halfOpenBox_subset_ball x.1 (hr_pos x) hyp)
  have hsymm_sub : symmDiff S (halfOpenBoxListUnion boxes) ⊆ (S \ K) ∪ (O \ S) := by
    intro y hy
    rcases hy with ⟨hyS, hyU⟩ | ⟨hyU, hyS⟩
    · exact Or.inl ⟨hyS, fun hyK ↦ hyU (hKU hyK)⟩
    · exact Or.inr ⟨hUO hyU, hyS⟩
  calc
    volume (symmDiff S (halfOpenBoxListUnion boxes))
      ≤ volume ((S \ K) ∪ (O \ S)) := measure_mono hsymm_sub
    _ ≤ volume (S \ K) + volume (O \ S) := measure_union_le (S \ K) (O \ S)
    _ < δ' / 2 + δ' / 2 := ENNReal.add_lt_add hSK_lt hOS_lt
    _ = δ' := ENNReal.add_halves δ'
    _ ≤ δ := hδ'_le

/-! ### Theorem II.4: Universal Approximation Theorem for measurable functions -/

/-- Theorem II.4 Part 1 (`thm:UAT`): For any Lebesgue-measurable subset $D \subseteq \mathbb{R}^n$
with $\mu(D) < \infty$, any finite nonempty target set $T$, any measurable function $f : D \to T$,
and any $\epsilon > 0$, there exist a linear logical graph $G$ and a measurable subset
$E \subseteq D$ with $\mu(E) < \epsilon$ such that $G.\mathrm{eval}(x) = f(x)$ for all
$x \in D \setminus E$. -/
theorem universal_approximation_measurable {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {T : Type*} [Finite T] [Nonempty T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {f : D → T} (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (G : LinearLogicalGraph n T) (E : Set (Fin n → ℝ)),
      E ⊆ D ∧ MeasurableSet E ∧ volume E < ε ∧
      ∀ x : D, x.1 ∉ E → G.eval x.1 = f x := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hcard_pos : 0 < Fintype.card T := Fintype.card_pos
  have hcard_ne_zero : (Fintype.card T : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 hcard_pos.ne'
  have hcard_ne_top : (Fintype.card T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (Fintype.card T)
  let δ : ℝ≥0∞ := ε' / (Fintype.card T : ℝ≥0∞)
  have hδ_pos : 0 < δ := ENNReal.div_pos hε'_pos.ne' hcard_ne_top
  let S : T → Set (Fin n → ℝ) := fun t ↦ ((↑) : D → Fin n → ℝ) '' (f ⁻¹' {t})
  have hS_meas : ∀ t : T, MeasurableSet (S t) := fun t ↦
    (MeasurableEmbedding.subtype_coe hD).measurableSet_image.2
      ((MeasurableSet.singleton t).preimage hf)
  have hS_sub : ∀ t : T, S t ⊆ D := by
    rintro t x ⟨y, _, rfl⟩
    exact y.2
  have hS_fin : ∀ t : T, volume (S t) < ⊤ :=
    fun t ↦ (measure_mono (hS_sub t)).trans_lt hD_fin
  have hmem_S : ∀ (x : D) (t : T), x.1 ∈ S t ↔ f x = t := by
    intro x t
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hEq : y = x := Subtype.ext hyx
      rw [← hEq]
      exact hy
    · intro hfx
      exact ⟨x, hfx, rfl⟩
  have hex_boxes : ∀ t : T, ∃ boxes : List ((Fin n → ℝ) × (Fin n → ℝ)),
      volume (symmDiff (S t) (halfOpenBoxListUnion boxes)) < δ :=
    fun t ↦ exists_halfOpenBoxListUnion_symmDiff_volume_lt (hS_meas t) (hS_fin t) hδ_pos
  let boxes : T → List ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun t ↦ Classical.choose (hex_boxes t)
  have hboxes_lt : ∀ t : T, volume (symmDiff (S t) (halfOpenBoxListUnion (boxes t))) < δ :=
    fun t ↦ Classical.choose_spec (hex_boxes t)
  let G : LinearLogicalGraph n T := boxListFamilyGraph boxes
  let E : Set (Fin n → ℝ) :=
    D ∩ ⋃ t : T, symmDiff (S t) (halfOpenBoxListUnion (boxes t))
  have hE_sub : E ⊆ D := inter_subset_left
  have hE_meas : MeasurableSet E :=
    hD.inter (MeasurableSet.iUnion (fun t ↦
      (hS_meas t).symmDiff (measurableSet_halfOpenBoxListUnion (boxes t))))
  have hE_eq : ∀ x : D, x.1 ∉ E → G.eval x.1 = f x := by
    intro x hxE
    have hx_not_symm : ∀ t : T, x.1 ∉ symmDiff (S t) (halfOpenBoxListUnion (boxes t)) := by
      intro t hxt
      exact hxE ⟨x.2, mem_iUnion.2 ⟨t, hxt⟩⟩
    have hx_mem : x.1 ∈ halfOpenBoxListUnion (boxes (f x)) := by
      by_contra hnot
      exact hx_not_symm (f x) (Or.inl ⟨(hmem_S x (f x)).2 rfl, hnot⟩)
    have hx_uniq : ∀ t' : T, x.1 ∈ halfOpenBoxListUnion (boxes t') → t' = f x := by
      intro t' hxt'
      by_contra hne
      have hx_not_St' : x.1 ∉ S t' := fun hSt' ↦ hne ((hmem_S x t').1 hSt').symm
      exact hx_not_symm t' (Or.inr ⟨hxt', hx_not_St'⟩)
    exact boxListFamilyGraph_eval_of_unique_mem boxes hx_mem hx_uniq
  have hE_vol : volume E < ε := by
    have hsum_lt_aux : ∀ s : Finset T, s.Nonempty →
        (∑ t ∈ s, volume (symmDiff (S t) (halfOpenBoxListUnion (boxes t)))) < ∑ _t ∈ s, δ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hboxes_lt a
      | cons a s' ha hs' ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact ENNReal.add_lt_add (hboxes_lt a) ih
    have hsum_lt :
        (∑ t : T, volume (symmDiff (S t) (halfOpenBoxListUnion (boxes t)))) <
          ∑ _t : T, δ :=
      hsum_lt_aux Finset.univ Finset.univ_nonempty
    have hsum_δ : (∑ _t : T, δ) = ε' := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ]
      exact ENNReal.mul_div_cancel hcard_ne_zero hcard_ne_top
    calc
      volume E
        ≤ volume (⋃ t : T, symmDiff (S t) (halfOpenBoxListUnion (boxes t))) :=
          measure_mono inter_subset_right
      _ ≤ ∑ t : T, volume (symmDiff (S t) (halfOpenBoxListUnion (boxes t))) :=
          measure_iUnion_fintype_le volume _
      _ < ∑ _t : T, δ := hsum_lt
      _ = ε' := hsum_δ
      _ ≤ ε := hε'_le
  exact ⟨G, E, hE_sub, hE_meas, hE_vol, hE_eq⟩

private lemma eq_zero_of_forall_lt_inv_succ {r : ℝ≥0∞}
    (h : ∀ i : ℕ, r < ((i + 1 : ℕ) : ℝ≥0∞)⁻¹) : r = 0 := by
  by_contra hr
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr
  cases n with
  | zero =>
    simp at hn
  | succ i =>
    exact (h i).not_ge hn.le

/-- Theorem II.4 Part 2 (`thm:UAT`): For any Lebesgue-measurable subset $D \subseteq \mathbb{R}^n$
with $\mu(D) < \infty$, any finite nonempty target set $T$, and any measurable function
$f : D \to T$, there exists a countable family of measurable subsets $D_i \subseteq D$ and linear
logical graphs $G_i$ ($i \in \mathbb{N}$) such that $G_i.\mathrm{eval}|_{D_i} \equiv f|_{D_i}$,
$\mu(D \setminus \bigcup_{i=0}^\infty D_i) = 0$, and moreover $\mu(D_i) > 0$ for all
$i \in \mathbb{N}$ whenever $\mu(D) > 0$. -/
theorem exists_countable_linearLogical_cover {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {T : Type*} [Finite T] [Nonempty T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {f : D → T} (hf : Measurable f) :
    ∃ (D_i : ℕ → Set (Fin n → ℝ)) (G_i : ℕ → LinearLogicalGraph n T),
      (∀ i : ℕ, D_i i ⊆ D) ∧
      (∀ i : ℕ, MeasurableSet (D_i i)) ∧
      (∀ i : ℕ, ∀ x : D, x.1 ∈ D_i i → (G_i i).eval x.1 = f x) ∧
      volume (D \ ⋃ i : ℕ, D_i i) = 0 ∧
      (0 < volume D → ∀ i : ℕ, 0 < volume (D_i i)) := by
  classical
  let ε : ℕ → ℝ≥0∞ := fun i ↦
    if 0 < volume D then
      min (volume D / 2) (((i + 1 : ℕ) : ℝ≥0∞)⁻¹)
    else
      (((i + 1 : ℕ) : ℝ≥0∞)⁻¹)
  have hε_pos : ∀ i : ℕ, 0 < ε i := by
    intro i
    have hinv_pos : 0 < (((i + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
      ENNReal.inv_pos.2 (ENNReal.natCast_ne_top (i + 1))
    dsimp [ε]
    split_ifs with hpos
    · exact lt_min (ENNReal.half_pos hpos.ne') hinv_pos
    · exact hinv_pos
  have hex : ∀ i : ℕ, ∃ (G : LinearLogicalGraph n T) (E : Set (Fin n → ℝ)),
      E ⊆ D ∧ MeasurableSet E ∧ volume E < ε i ∧ ∀ x : D, x.1 ∉ E → G.eval x.1 = f x :=
    fun i ↦ universal_approximation_measurable hD hD_fin hf (hε_pos i)
  let G_i : ℕ → LinearLogicalGraph n T := fun i ↦ Classical.choose (hex i)
  let E : ℕ → Set (Fin n → ℝ) := fun i ↦ Classical.choose (Classical.choose_spec (hex i))
  have hE_spec : ∀ i : ℕ, E i ⊆ D ∧ MeasurableSet (E i) ∧ volume (E i) < ε i ∧
      ∀ x : D, x.1 ∉ E i → (G_i i).eval x.1 = f x :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hex i))
  let D_i : ℕ → Set (Fin n → ℝ) := fun i ↦ D \ E i
  refine ⟨D_i, G_i, fun _ ↦ sdiff_subset, fun i ↦ hD.diff (hE_spec i).2.1, ?_, ?_, ?_⟩
  · intro i x hx
    exact (hE_spec i).2.2.2 x hx.2
  · refine eq_zero_of_forall_lt_inv_succ (fun i ↦ ?_)
    have hsub : D \ ⋃ j : ℕ, D_i j ⊆ E i := by
      rintro x ⟨hxD, hxU⟩
      by_contra hxE
      exact hxU (mem_iUnion.2 ⟨i, ⟨hxD, hxE⟩⟩)
    have hε_le : ε i ≤ (((i + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
      dsimp [ε]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    exact (measure_mono hsub).trans_lt ((hE_spec i).2.2.1.trans_le hε_le)
  · intro hD_pos i
    by_contra hnot_pos
    have hzero : volume (D_i i) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hnot_pos)
    have hD_sub : D ⊆ D_i i ∪ E i := by
      intro x hx
      by_cases hxE : x ∈ E i
      · exact Or.inr hxE
      · exact Or.inl ⟨hx, hxE⟩
    have hD_le : volume D ≤ volume (D_i i) + volume (E i) := by
      calc
        volume D ≤ volume (D_i i ∪ E i) := measure_mono hD_sub
        _ ≤ volume (D_i i) + volume (E i) := measure_union_le (D_i i) (E i)
    rw [hzero, zero_add] at hD_le
    have hE_lt : volume (E i) < volume D := by
      have h1 : volume (E i) < ε i := (hE_spec i).2.2.1
      have h2 : ε i ≤ volume D / 2 := by
        dsimp [ε]
        split_ifs
        exact min_le_left _ _
      calc
        volume (E i) < ε i := h1
        _ ≤ volume D / 2 := h2
        _ < volume D := ENNReal.half_lt_self hD_pos.ne' hD_fin.ne
    exact hE_lt.not_ge hD_le

/-- Ambient corollary of Theorem II.4 Part 1 for a globally defined measurable function
`f : (Fin n → ℝ) → T`. -/
theorem universal_approximation_measurable_ambient {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {T : Type*} [Finite T] [Nonempty T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {f : (Fin n → ℝ) → T} (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (G : LinearLogicalGraph n T) (E : Set (Fin n → ℝ)),
      E ⊆ D ∧ MeasurableSet E ∧ volume E < ε ∧ ∀ x ∈ D \ E, G.eval x = f x := by
  obtain ⟨G, E, hsub, hE, hvol, heq⟩ :=
    universal_approximation_measurable hD hD_fin (hf.comp measurable_subtype_coe) hε
  exact ⟨G, E, hsub, hE, hvol, fun x hx ↦ heq ⟨x, hx.1⟩ hx.2⟩

/-- Ambient corollary of Theorem II.4 Part 2 for a globally defined measurable function
`f : (Fin n → ℝ) → T`. -/
theorem exists_countable_linearLogical_cover_ambient {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {T : Type*} [Finite T] [Nonempty T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {f : (Fin n → ℝ) → T} (hf : Measurable f) :
    ∃ (D_i : ℕ → Set (Fin n → ℝ)) (G_i : ℕ → LinearLogicalGraph n T),
      (∀ i : ℕ, D_i i ⊆ D) ∧
      (∀ i : ℕ, MeasurableSet (D_i i)) ∧
      (∀ i : ℕ, ∀ x ∈ D_i i, (G_i i).eval x = f x) ∧
      volume (D \ ⋃ i : ℕ, D_i i) = 0 ∧
      (0 < volume D → ∀ i : ℕ, 0 < volume (D_i i)) := by
  obtain ⟨D_i, G_i, hsub, hmeas, heq, hae, hpos⟩ :=
    exists_countable_linearLogical_cover hD hD_fin (hf.comp measurable_subtype_coe)
  exact ⟨D_i, G_i, hsub, hmeas, fun i x hx ↦ heq i ⟨x, hsub i hx⟩ hx, hae, hpos⟩

end Papers.arxiv_2407_16177

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v2), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2408_04385.Criteria
public import Papers.arxiv_2408_04385.Feasibility
public import Papers.arxiv_2408_04385.ReferencePolicies
public import Papers.arxiv_2408_04385.ShrinkingPolicy

import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# Special Cases ($d = 1$, Satisficing, Indicator Boxes) and Reparameterization Invariance

Single-criterion ($d = 1$) interval feasibility, counteracting mixtures with sharp repairs and a
counterexample to the same-side zero-mass claim (`MAIN.tex` line 908), satisficing and $d = 1$
tracing-map quantilization, indicator box aspirations without independence or mutual exclusivity,
and reparameterization equivariance/invariance (with $\mathrm{diag}(2, 1)$ counterexamples),
formalizing Sections 7.1 and 7.3 of Dima, Fischer, Heitzig, and Oliver (`arXiv:2408.04385v2`)
under standard Lean axioms.

## Source correspondence (`MAIN.tex`, `arXiv:2408.04385v2`, §§7.1, 7.3)

- $d = 1$ (lines 904–908): `vec1`, `stateFeasibilitySet_fin1_eq_interval`,
  `actionFeasibilitySet_fin1_eq_interval`, `d1_mixture_subset_iff`,
  `exists_optimal_d1_mixture_p1_zero`, `p1_eq_zero_of_optimal_d1_mixture`,
  `exists_d1_same_side_positive_opt`.
- Satisficing (lines 911–918): `shrinkStateAspiration_upper_lt_of_wider`,
  `satisficingWitnessEnv1D`, `satisficingWitness_strict_shrinking`,
  `pmfSetExpect_tracingMap_fin1_eq`.
- Indicator boxes (lines 919–924): `indicatorEvalFn`, `eventBox`,
  `stateVal_indicatorEvalFn_eq_prob`, `fulfillsAspiration_indicatorEvalFn_iff`,
  `eventBox_correlated_witness`.
- Reparameterization (lines 931–934): affine/linear equivariance; orthogonal invariance of
  Hausdorff distance, total variance, and Eq. (11); $\mathrm{diag}(2, 1)$ counterexamples.

## Formalization Notes

1. `MAIN.tex` line 908 claims an optimal $p_{a_0}$-maximizing mixture in $d = 1$ puts zero mass on
   the same-side action $a_1$. `exists_d1_same_side_positive_opt` gives a counterexample with
   $p_{a_1} = 4/7 > 0$ when $R_1 < R_2$; `exists_optimal_d1_mixture_p1_zero` ($R_2 \le R_1$) and
   `p1_eq_zero_of_optimal_d1_mixture` ($R_2 - R_1 < \Delta_1 - \Delta_2$) give sharp repairs.
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise RealInnerProductSpace

private lemma acyclic_fin_of_lt {A : Type*} (n : ℕ) (term : Set (Fin n)) (init : Fin n)
    (trans : {s : Fin n // s ∉ term} → A → PMF {s' : Fin n // s' ≠ init})
    (hlt : ∀ (u : Fin n) (hu : u ∉ term) (a : A) (v : Fin n) (hv : v ≠ init),
      trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0 → u < v) : ∀ s : Fin n, ¬ Relation.TransGen (fun u v ↦
      ∃ (hu : u ∉ term) (a : A) (hv : v ≠ init), trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0) s s := by
  have htr {u v : Fin n} (h : Relation.TransGen (fun u v ↦ ∃ (hu : u ∉ term) (a : A)
      (hv : v ≠ init), trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0) u v) : u < v := by
    induction h with
    | single h1 => obtain ⟨_, _, _, hne⟩ := h1; exact hlt _ _ _ _ _ hne
    | tail _ h2 ih => obtain ⟨_, _, _, hne⟩ := h2; exact ih.trans (hlt _ _ _ _ _ hne)
  exact fun s hs ↦ lt_irrefl s (htr hs)
private lemma pmfExpect_fin1_apply {α : Type*} [Fintype α] (p : PMF α) (g : α →
    EuclideanSpace ℝ (Fin 1)) : (pmfExpect p g).ofLp 0 =
      ∑ x : α, (p x).toReal * (g x).ofLp 0 := by
  rw [pmfExpect_apply_fintype, WithLp.ofLp_sum, Finset.sum_apply]; simp
private lemma pmfExpect_fin1_mono {α : Type*} [Fintype α] (p : PMF α) {u v : α → ℝ} (huv : ∀ x,
    p x ≠ 0 → u x ≤ v x) : ∑ x : α, (p x).toReal * u x ≤ ∑ x : α, (p x).toReal * v x :=
  Finset.sum_le_sum fun x _ ↦ if hx : p x = 0 then by simp [hx]
    else mul_le_mul_of_nonneg_left (huv x hx) ENNReal.toReal_nonneg

/-! ### 1. Section 7.1.1: Single Evaluation Metric ($d = 1$) and Counteracting Mixtures -/

section SingleMetric
/-- Canonical embedding of a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
theorem vec1_def (r : ℝ) : vec1 r = WithLp.toLp 2 ![r] := by rfl
@[simp] theorem vec1_ofLp (r : ℝ) : (vec1 r).ofLp 0 = r := by rfl
@[simp] theorem vec1_ofLp_zero (v : EuclideanSpace ℝ (Fin 1)) : vec1 (v.ofLp 0) = v := by
  ext i; obtain rfl := Fin.eq_zero i; rfl
theorem vec1_injective : Function.Injective vec1 := fun _ _ h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
@[simp] theorem vec1_inj {a b : ℝ} : vec1 a = vec1 b ↔ a = b := vec1_injective.eq_iff
theorem inner_vec1_left (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : ⟪vec1 c, v⟫ = c * v.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vec1, mul_comm]
private lemma vec1_image_Icc (a b : ℝ) :
    vec1 '' Icc a b = {v : EuclideanSpace ℝ (Fin 1) | a ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ b} :=
  Set.ext fun v ↦ ⟨fun ⟨_, ht, htv⟩ ↦ htv ▸ ht, fun hv ↦ ⟨v.ofLp 0, hv, vec1_ofLp_zero v⟩⟩
private lemma mem_segment_fin1_iff {x y v : EuclideanSpace ℝ (Fin 1)} (hxy : x.ofLp 0 ≤ y.ofLp 0)
    : v ∈ segment ℝ x y ↔ x.ofLp 0 ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ y.ofLp 0 := by
  refine ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ h ▸ by
      simpa using convex_Icc (x.ofLp 0) (y.ofLp 0) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ ha hb hab,
    fun ⟨hxv, hvy⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hxy with _ | hlt
  · exact (show v = x by ext i; obtain rfl := Fin.eq_zero i; linarith) ▸ left_mem_segment ℝ x y
  · have hd : 0 < y.ofLp 0 - x.ofLp 0 := sub_pos.mpr hlt
    refine ⟨(y.ofLp 0 - v.ofLp 0) / (y.ofLp 0 - x.ofLp 0),
      (v.ofLp 0 - x.ofLp 0) / (y.ofLp 0 - x.ofLp 0), div_nonneg (sub_nonneg.mpr hvy) hd.le,
      div_nonneg (sub_nonneg.mpr hxv) hd.le, by field_simp [hd.ne']; ring, ?_⟩
    ext i; obtain rfl := Fin.eq_zero i; simp; field_simp [hd.ne']; ring
private lemma pureStateVal_min_le_max {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E 1) (s : S) :
    (pureStateVal (directionalPurePolicy E f (vec1 (-1))) f s).ofLp 0 ≤
      (pureStateVal (directionalPurePolicy E f (vec1 1)) f s).ofLp 0 := by
  simpa [inner_vec1_left, pureStateVal_def] using inner_markovStateVal_le_directionalPurePolicy
    E f (vec1 1) (directionalPurePolicy E f (vec1 (-1))).toMarkovPolicy s
/-- In $d = 1$, $\mathcal{V}(s)$ is the closed interval between the minimizing and maximizing
directional pure policies. -/
theorem stateFeasibilitySet_fin1_eq_interval {S A : Type*} [Finite S] [Finite A] [Nonempty A] (E :
    Environment S A) (f : EvalFn E 1) (s : S) : stateFeasibilitySet E f s = {v : EuclideanSpace ℝ
    (Fin 1) | (pureStateVal (directionalPurePolicy E f (vec1 (-1))) f s).ofLp 0 ≤ v.ofLp 0 ∧
      v.ofLp 0 ≤ (pureStateVal (directionalPurePolicy E f (vec1 1)) f s).ofLp 0} := by
  let π₀ := directionalPurePolicy E f (vec1 (-1)); let π₁ := directionalPurePolicy E f (vec1 1)
  refine Subset.antisymm (fun v hv ↦ ?_) fun v hv ↦
    (convex_stateFeasibilitySet E f s).segment_subset
      (pureStateVal_mem_stateFeasibilitySet π₀ f s) (pureStateVal_mem_stateFeasibilitySet π₁ f s)
      ((mem_segment_fin1_iff (pureStateVal_min_le_max E f s)).mpr hv)
  rw [stateFeasibilitySet_eq_range_markovStateVal] at hv; obtain ⟨π, rfl⟩ := hv
  have hlo := inner_markovStateVal_le_directionalPurePolicy E f (vec1 (-1)) π s
  have hhi := inner_markovStateVal_le_directionalPurePolicy E f (vec1 1) π s
  simp only [inner_vec1_left] at hlo hhi; exact ⟨by linarith, by linarith⟩
/-- Image-of-`Icc` form of `stateFeasibilitySet_fin1_eq_interval`. -/
theorem stateFeasibilitySet_fin1_eq_image_Icc {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E 1) (s : S) : stateFeasibilitySet E f s =
      vec1 '' Icc ((pureStateVal (directionalPurePolicy E f (vec1 (-1))) f s).ofLp 0)
        ((pureStateVal (directionalPurePolicy E f (vec1 1)) f s).ofLp 0) := by
  rw [stateFeasibilitySet_fin1_eq_interval E f s, vec1_image_Icc]
/-- In $d = 1$, $\mathcal{Q}(s, a)$ is the closed interval between `pureActionVal πMin f s a` and
`pureActionVal πMax f s a`. -/
theorem actionFeasibilitySet_fin1_eq_interval {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E 1) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a = {q : EuclideanSpace ℝ (Fin 1) |
      (pureActionVal (directionalPurePolicy E f (vec1 (-1))) f s a).ofLp 0 ≤ q.ofLp 0 ∧
        q.ofLp 0 ≤ (pureActionVal (directionalPurePolicy E f (vec1 1)) f s a).ofLp 0} := by
  let π₀ := directionalPurePolicy E f (vec1 (-1)); let π₁ := directionalPurePolicy E f (vec1 1)
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  have hle : (pureActionVal π₀ f s a).ofLp 0 ≤ (pureActionVal π₁ f s a).ofLp 0 := by
    simp only [pureActionVal_eq_expect, pmfExpect_fin1_apply]
    exact pmfExpect_fin1_mono _ fun s' _ ↦ add_le_add le_rfl (pureStateVal_min_le_max E f s'.1)
  refine Subset.antisymm (fun q hq ↦ ?_) fun q hq ↦
    (convex_actionFeasibilitySet E f s a).segment_subset
      (pureActionVal_mem_actionFeasibilitySet π₀ f s a)
      (pureActionVal_mem_actionFeasibilitySet π₁ f s a) ((mem_segment_fin1_iff hle).mpr hq)
  rw [actionFeasibilitySet_eq_pmfSetExpect, mem_pmfSetExpect_iff] at hq; obtain ⟨g, hg, rfl⟩ := hq
  simp only [mem_ofPred_eq, pureActionVal_eq_expect, pmfExpect_fin1_apply]
  refine ⟨pmfExpect_fin1_mono _ fun s' hs' ↦ ?_, pmfExpect_fin1_mono _ fun s' hs' ↦ ?_⟩ <;>
    (obtain ⟨_, rfl, v, hv, hgv⟩ := hg s' hs'; rw [stateFeasibilitySet_fin1_eq_interval] at hv
     rw [← hgv]; exact add_le_add le_rfl (by first | exact hv.1 | exact hv.2))
/-- Image-of-`Icc` form of `actionFeasibilitySet_fin1_eq_interval`. -/
theorem actionFeasibilitySet_fin1_eq_image_Icc {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E 1) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a =
      vec1 '' Icc ((pureActionVal (directionalPurePolicy E f (vec1 (-1))) f s a).ofLp 0)
        ((pureActionVal (directionalPurePolicy E f (vec1 1)) f s a).ofLp 0) := by
  rw [actionFeasibilitySet_fin1_eq_interval E f s a, vec1_image_Icc]
/-- In $d = 1$, the reference simplex of `{πMin, πMax}` equals `stateFeasibilitySet`. -/
theorem refStateSimplex_fin1_eq_stateFeasibilitySet {S A : Type*} [Finite S] [Finite A]
    [Nonempty A] (E : Environment S A) (f : EvalFn E 1) (s : S) :
    refStateSimplex ![(directionalPurePolicy E f (vec1 (-1))).toMarkovPolicy,
      (directionalPurePolicy E f (vec1 1)).toMarkovPolicy] f s = stateFeasibilitySet E f s := by
  let π₀ := directionalPurePolicy E f (vec1 (-1)); let π₁ := directionalPurePolicy E f (vec1 1)
  rw [refStateSimplex_def, show (Set.range fun i : Fin 2 ↦
      markovStateVal (![π₀.toMarkovPolicy, π₁.toMarkovPolicy] i) f s) =
      {pureStateVal π₀ f s, pureStateVal π₁ f s} by ext v; simp [Fin.exists_fin_two,
      pureStateVal_def, eq_comm], convexHull_pair, stateFeasibilitySet_fin1_eq_interval]
  ext v; exact mem_segment_fin1_iff (pureStateVal_min_le_max E f s)
/-- Closed real interval `[c - r, c + r]` embedded into `EuclideanSpace ℝ (Fin 1)`. -/
def d1Interval (c r : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | c - r ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ c + r}
theorem d1Interval_def (c r : ℝ) :
    d1Interval c r = {v | c - r ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ c + r} := by rfl
theorem mem_d1Interval_iff {c r : ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ d1Interval c r ↔ c - r ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ c + r := by rfl
theorem d1Interval_eq_image_Icc (c r : ℝ) :
    d1Interval c r = vec1 '' Icc (c - r) (c + r) := (vec1_image_Icc (c - r) (c + r)).symm
private lemma affineIndependent_fin2_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Fin 2 → V} (hne : p 0 ≠ p 1) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
  intro g hg i; obtain rfl := Fin.eq_zero i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_zero] at hg
  exact hg.resolve_right (sub_ne_zero.mpr hne.symm)
/-- Vertex center of any nonempty closed interval `vec1 '' Icc a b` is its midpoint. -/
theorem polytopeVertexCenter_vec1_Icc {a b : ℝ} (hab : a ≤ b) :
    polytopeVertexCenter (vec1 '' Icc a b) = vec1 ((a + b) / 2) := by
  rw [show vec1 '' Icc a b = segment ℝ (vec1 a) (vec1 b) by rw [vec1_image_Icc]; ext v; exact
    (mem_segment_fin1_iff (x := vec1 a) (y := vec1 b) (by simpa using hab)).symm]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hext : ({vec1 a} : Set (EuclideanSpace ℝ (Fin 1))).extremePoints ℝ = {vec1 a} := by
      ext v; simp
    have hfin : (({vec1 a} : Set (EuclideanSpace ℝ (Fin 1))).extremePoints ℝ).Finite := by
      rw [hext]; exact finite_singleton _
    rw [segment_same, polytopeVertexCenter_of_finite hfin, show hfin.toFinset = {vec1 a} by
        rw [← Finset.coe_inj, hfin.coe_toFinset, hext, Finset.coe_singleton],
      Finset.centroid_singleton, id_eq]; congr 1; ring
  · let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨![vec1 a, vec1 b], affineIndependent_fin2_of_ne (by simp [vec1_inj, hlt.ne])⟩
    rw [← show s.closedSimplex = segment ℝ (vec1 a) (vec1 b) by rw [s.closedSimplex_def,
        show Set.range s.points = {vec1 a, vec1 b} by ext v; simp [s]; tauto, convexHull_pair],
      polytopeVertexCenter_closedSimplex, s.centroid_eq_smul_sum]
    ext i; obtain rfl := Fin.eq_zero i; simp [s, Fin.sum_univ_two, vec1]; ring
private lemma sum_toReal_pmf_fin3 (p : PMF (Fin 3)) : ∑ i : Fin 3, (p i).toReal = 1 := by
  simpa using pmfExpect_const p (1 : ℝ)
/-- Interval containment equivalence for `pmfSetExpect` of three 1D intervals
`[x + Δ i - R i, x + Δ i + R i]` inside `[x - w, x + w]`. -/
theorem d1_mixture_subset_iff (x w : ℝ) (Δ R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (p : PMF (Fin 3)) :
    pmfSetExpect p (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w ↔ ∑ i : Fin 3,
      (p i).toReal * (Δ i + R i) ≤ w ∧ -w ≤ ∑ i : Fin 3, (p i).toReal * (Δ i - R i) := by
  have hsum_x (f : Fin 3 → ℝ) :
      ∑ i : Fin 3, (p i).toReal * (x + f i) = x + ∑ i : Fin 3, (p i).toReal * f i := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf_fin3 p, one_mul]
  refine ⟨fun hsub ↦ ?_, fun ⟨_, _⟩ v hv ↦ ?_⟩
  · have hm (f : Fin 3 → ℝ) (hf : ∀ i, Δ i - R i ≤ f i ∧ f i ≤ Δ i + R i) :
        x - w ≤ x + ∑ i, (p i).toReal * f i ∧ x + ∑ i, (p i).toReal * f i ≤ x + w := by
      have hmem := hsub (pmfExpect_mem_pmfSetExpect (g := fun i ↦ vec1 (x + f i)) fun i _ ↦ by
        rw [mem_d1Interval_iff, vec1_ofLp]
        exact ⟨by linarith [(hf i).1], by linarith [(hf i).2]⟩)
      simpa [mem_d1Interval_iff, pmfExpect_fin1_apply, vec1_ofLp, hsum_x f] using hmem
    exact ⟨by linarith [(hm _ fun i ↦ ⟨by linarith [hR i], le_rfl⟩).2],
      by linarith [(hm _ fun i ↦ ⟨le_rfl, by linarith [hR i]⟩).1]⟩
  · rw [mem_pmfSetExpect_iff] at hv; obtain ⟨g, hg, rfl⟩ := hv
    have hs1 : ∑ i, (p i).toReal * (x + (Δ i - R i)) ≤ ∑ i, (p i).toReal * (g i).ofLp 0 :=
      pmfExpect_fin1_mono p fun i hi ↦ by linarith [(hg i hi).1]
    have hs2 : ∑ i, (p i).toReal * (g i).ofLp 0 ≤ ∑ i, (p i).toReal * (x + (Δ i + R i)) :=
      pmfExpect_fin1_mono p fun i hi ↦ by linarith [(hg i hi).2]
    rw [mem_d1Interval_iff, pmfExpect_fin1_apply]; rw [hsum_x] at hs1 hs2
    exact ⟨by linarith, by linarith⟩
private noncomputable def mkFin3PMF (w₀ w₁ w₂ : ℝ) (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i : Fin 3 ↦ ENNReal.ofReal (![w₀, w₁, w₂] i)) (by
    rw [Fin.sum_univ_three]; change ENNReal.ofReal w₀ + ENNReal.ofReal w₁ + ENNReal.ofReal w₂ = 1
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2, hsum]; simp)
private lemma mkFin3PMF_toReal (w₀ w₁ w₂ : ℝ) (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hsum :
    w₀ + w₁ + w₂ = 1) : (mkFin3PMF w₀ w₁ w₂ h0 h1 h2 hsum 0).toReal = w₀ ∧ (mkFin3PMF w₀ w₁ w₂
    h0 h1 h2 hsum 1).toReal = w₁ ∧ (mkFin3PMF w₀ w₁ w₂ h0 h1 h2 hsum 2).toReal = w₂ := by
  simp [mkFin3PMF, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
private lemma d1_feas_fin3_iff (x w : ℝ) (Δ R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (p : PMF (Fin 3)) :
    pmfSetExpect p (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w ↔
      (p 0).toReal * (Δ 0 + R 0 - w) + (p 1).toReal * (Δ 1 + R 1 - w) +
          (p 2).toReal * (Δ 2 + R 2 - w) ≤ 0 ∧ (p 0).toReal * (R 0 - Δ 0 - w) +
          (p 1).toReal * (R 1 - Δ 1 - w) + (p 2).toReal * (R 2 - Δ 2 - w) ≤ 0 := by
  have hs := sum_toReal_pmf_fin3 p; rw [Fin.sum_univ_three] at hs
  rw [d1_mixture_subset_iff x w Δ R hR, Fin.sum_univ_three, Fin.sum_univ_three]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;>
    nlinarith [show w * ((p 0).toReal + (p 1).toReal + (p 2).toReal) = w by rw [hs, mul_one]]
private lemma d1_push_mass_contradiction (x w : ℝ) (Δ R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (hRw : ∀
    i, R i ≤ w) (hΔ0 : 0 ≤ Δ 0) (p_opt : PMF (Fin 3)) (hopt_feas : pmfSetExpect p_opt (fun i ↦
    d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w) (hopt_max : ∀ p : PMF (Fin 3), pmfSetExpect p
    (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w → (p 0).toReal ≤ (p_opt 0).toReal)
    (hstrict : (p_opt 1).toReal * ((Δ 2 + R 2) - (Δ 1 + R 1)) < 0 ∨ (0 < (p_opt 1).toReal ∧
      (Δ 2 + R 2) - (Δ 1 + R 1) ≤ 0 ∧ (p_opt 0).toReal * (R 0 - Δ 0 - w) +
      ((p_opt 1).toReal + (p_opt 2).toReal) * (R 2 - Δ 2 - w) > 0)) : False := by
  set w₀ := (p_opt 0).toReal; set w₁ := (p_opt 1).toReal; set w₂ := (p_opt 2).toReal
  have hw0 : 0 ≤ w₀ := ENNReal.toReal_nonneg; have hw2 : 0 ≤ w₂ := ENNReal.toReal_nonneg
  have hw_sum : w₀ + w₁ + w₂ = 1 := by simpa [Fin.sum_univ_three] using sum_toReal_pmf_fin3 p_opt
  have hw1_pos : 0 < w₁ := hstrict.elim (fun h ↦ by_contra fun hle ↦ lt_irrefl (0 : ℝ) <| by
    rwa [le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg, zero_mul] at h) (·.1)
  let u (i : Fin 3) := Δ i + R i - w; let l (i : Fin 3) := R i - Δ i - w
  have hul (i : Fin 3) : u i + l i ≤ 0 := by dsimp [u, l]; linarith [hRw i]
  have hu0_pos : 0 < u 0 := by_contra fun hle ↦ by
    linarith [hopt_max (PMF.pure 0) ((d1_feas_fin3_iff x w Δ R hR _).mpr ⟨by
      simp [u, not_lt.mp hle], by simp; linarith [hRw 0, hΔ0]⟩),
      show (PMF.pure (0 : Fin 3) 0).toReal = 1 by simp]
  have hf := (d1_feas_fin3_iff x w Δ R hR p_opt).mp hopt_feas
  let Uq := w₀ * u 0 + (w₁ + w₂) * u 2; let Lq := w₀ * l 0 + (w₁ + w₂) * l 2
  have hUq_Lq : Uq + Lq ≤ 0 := by dsimp [Uq, Lq]; nlinarith [hul 0, hul 2, hw1_pos, hw2]
  have hUq_neg : Uq < 0 := hstrict.elim (fun h ↦ by
    linarith [hf.1, show Uq = w₀ * u 0 + w₁ * u 1 + w₂ * u 2 + w₁ * ((Δ 2 + R 2) - (Δ 1 + R 1))
      by dsimp [Uq, u]; ring]) (fun ⟨_, _, hLq⟩ ↦ by linarith)
  have hden : 0 < u 0 - Uq := sub_pos.mpr (by linarith); let ε := (-Uq) / (u 0 - Uq)
  have hε0 : 0 < ε := div_pos (neg_pos.mpr hUq_neg) hden
  have hε1 : ε < 1 := (div_lt_one hden).mpr (by linarith)
  let q₀ := (1 - ε) * w₀ + ε; let q₂ := (1 - ε) * (w₁ + w₂)
  have hq0 : 0 ≤ q₀ := add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) hw0) hε0.le
  have hq2 : 0 ≤ q₂ := mul_nonneg (sub_nonneg.mpr hε1.le) (add_nonneg hw1_pos.le hw2)
  have hqsum : q₀ + 0 + q₂ = 1 := by dsimp [q₀, q₂]; linear_combination (1 - ε) * hw_sum
  have hq_tr := mkFin3PMF_toReal q₀ 0 q₂ hq0 le_rfl hq2 hqsum
  have hle_opt := hopt_max (mkFin3PMF q₀ 0 q₂ hq0 le_rfl hq2 hqsum)
    ((d1_feas_fin3_iff x w Δ R hR _).mpr <| by
      rw [hq_tr.1, hq_tr.2.1, hq_tr.2.2]
      refine ⟨le_of_eq (by dsimp [q₀, q₂, ε]; field_simp [hden.ne']; dsimp [Uq, u]; ring), ?_⟩
      rw [show q₀ * l 0 + 0 * l 1 + q₂ * l 2 = (u 0 * Lq - Uq * l 0) / (u 0 - Uq) by
        dsimp [q₀, q₂, Lq, ε]; field_simp [hden.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [hu0_pos, hUq_neg, hul 0, hUq_Lq]) hden.le)
  rw [hq_tr.1] at hle_opt; dsimp [q₀] at hle_opt; nlinarith
/-- Sharp existence repair for `MAIN.tex` line 908: when `R 2 ≤ R 1`, some $p_0$-optimal
mixture assigns zero probability to `a_1`. -/
theorem exists_optimal_d1_mixture_p1_zero (x w : ℝ) (Δ R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hRw : ∀ i, R i ≤ w) (hΔ0 : 0 ≤ Δ 0) (hΔ1 : 0 ≤ Δ 1) (hΔ2 : Δ 2 ≤ 0) (hR21 : R 2 ≤ R 1)
    (p_opt : PMF (Fin 3)) (hopt_feas : pmfSetExpect p_opt (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆
      d1Interval x w) (hopt_max : ∀ p : PMF (Fin 3), pmfSetExpect p (fun i ↦
      d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w → (p 0).toReal ≤ (p_opt 0).toReal) :
    ∃ q : PMF (Fin 3), pmfSetExpect q (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆ d1Interval x w ∧
      (q 0).toReal = (p_opt 0).toReal ∧ q 1 = 0 := by
  set w₀ := (p_opt 0).toReal; set w₁ := (p_opt 1).toReal; set w₂ := (p_opt 2).toReal
  have hw0 : 0 ≤ w₀ := ENNReal.toReal_nonneg; have hw1 : 0 ≤ w₁ := ENNReal.toReal_nonneg
  have hw_sum : w₀ + w₁ + w₂ = 1 := by simpa [Fin.sum_univ_three] using sum_toReal_pmf_fin3 p_opt
  by_cases hw1_0 : w₁ = 0
  · exact ⟨p_opt, hopt_feas, rfl,
      ((ENNReal.toReal_eq_zero_iff _).mp hw1_0).resolve_right (p_opt.apply_ne_top 1)⟩
  · by_cases hLq : w₀ * (R 0 - Δ 0 - w) + (w₁ + w₂) * (R 2 - Δ 2 - w) ≤ 0
    · have hw12 : 0 ≤ w₁ + w₂ := add_nonneg hw1 ENNReal.toReal_nonneg
      let q := mkFin3PMF w₀ 0 (w₁ + w₂) hw0 le_rfl hw12 (by linarith)
      have hq_tr := mkFin3PMF_toReal w₀ 0 (w₁ + w₂) hw0 le_rfl hw12 (by linarith)
      refine ⟨q, (d1_feas_fin3_iff x w Δ R hR _).mpr ?_, hq_tr.1,
        ((ENNReal.toReal_eq_zero_iff _).mp hq_tr.2.1).resolve_right (q.apply_ne_top 1)⟩
      rw [hq_tr.1, hq_tr.2.1, hq_tr.2.2]
      exact ⟨by nlinarith [((d1_feas_fin3_iff x w Δ R hR p_opt).mp hopt_feas).1,
        mul_le_mul_of_nonneg_left (by linarith : Δ 2 + R 2 ≤ Δ 1 + R 1) hw1], by linarith⟩
    · exact (d1_push_mass_contradiction x w Δ R hR hRw hΔ0 p_opt hopt_feas hopt_max
        (Or.inr ⟨hw1.lt_of_ne' hw1_0, by linarith, lt_of_not_ge hLq⟩)).elim
/-- Sharp uniqueness repair for `MAIN.tex` line 908: when `R 2 - R 1 < Δ 1 - Δ 2`, every
$p_0$-optimal mixture satisfies `p_opt 1 = 0`. -/
theorem p1_eq_zero_of_optimal_d1_mixture (x w : ℝ) (Δ R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (hRw : ∀
    i, R i ≤ w) (hΔ0 : 0 ≤ Δ 0) (_hΔ1 : 0 ≤ Δ 1) (_hΔ2 : Δ 2 ≤ 0) (hgap : R 2 - R 1 < Δ 1 - Δ 2)
    (p_opt : PMF (Fin 3)) (hopt_feas : pmfSetExpect p_opt (fun i ↦ d1Interval (x + Δ i) (R i)) ⊆
    d1Interval x w) (hopt_max : ∀ p : PMF (Fin 3), pmfSetExpect p (fun i ↦ d1Interval (x + Δ i)
    (R i)) ⊆ d1Interval x w → (p 0).toReal ≤ (p_opt 0).toReal) : p_opt 1 = 0 := by
  by_contra hne; exact d1_push_mass_contradiction x w Δ R hR hRw hΔ0 p_opt hopt_feas hopt_max
    (Or.inl (mul_neg_of_pos_of_neg (ENNReal.toReal_pos hne (p_opt.apply_ne_top 1)) (by linarith)))
/-- Discrepancy #4 (`MAIN.tex` line 908) counterexample: when `R 1 = 0 < 1 = R 2`, the unique
optimal mixture assigns `4 / 7` to `a_1`, beating the best `p 1 = 0` mixture (`5 / 17`). -/
theorem exists_d1_same_side_positive_opt : let Δ : Fin 3 → ℝ := ![6 / 5, 1 / 10, -1 / 2]
    let R : Fin 3 → ℝ := ![1, 0, 1]
    (∀ i, 0 ≤ R i ∧ R i ≤ 1) ∧ 0 ≤ Δ 0 ∧ 0 ≤ Δ 1 ∧ Δ 2 ≤ 0 ∧ (∀ p : PMF (Fin 3), pmfSetExpect
    p (fun i ↦ d1Interval (Δ i) (R i)) ⊆ d1Interval 0 1 → p 1 = 0 → (p 0).toReal ≤ 5 / 17) ∧ ∃
    p_star : PMF (Fin 3), pmfSetExpect p_star (fun i ↦ d1Interval (Δ i) (R i)) ⊆ d1Interval 0 1 ∧
    (p_star 0).toReal = 3 / 7 ∧ (p_star 1).toReal = 4 / 7 ∧ (5 / 17 : ℝ) < (p_star 0).toReal := by
  intro Δ R; have hR_bd : ∀ i, 0 ≤ R i ∧ R i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [R]
  have hR0 : ∀ i, 0 ≤ R i := fun i ↦ (hR_bd i).1
  refine ⟨hR_bd, by norm_num [Δ], by norm_num [Δ], by norm_num [Δ], fun p hp hp1 ↦ ?_, ?_⟩
  · have hsum1 := sum_toReal_pmf_fin3 p
    have hhi := ((d1_feas_fin3_iff 0 1 Δ R hR0 p).mp (by simpa only [zero_add] using hp)).1
    rw [Fin.sum_univ_three] at hsum1; simp [hp1, Δ, R] at hsum1 hhi; linarith
  · let p_star := mkFin3PMF (3 / 7) (4 / 7) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    have htr :=
      mkFin3PMF_toReal (3 / 7) (4 / 7) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    refine ⟨p_star, ?_, htr.1, htr.2.1, by rw [htr.1]; norm_num⟩
    simpa only [zero_add] using (d1_feas_fin3_iff 0 1 Δ R hR0 p_star).mpr
      (by rw [htr.1, htr.2.1, htr.2.2]; dsimp [Δ, R]; constructor <;> norm_num)
end SingleMetric
/-! ### 2. Section 7.1.2: Relationship to Satisficing and $d = 1$ Tracing Maps -/
section Satisficing
private lemma tracingMap_fin1_apply {S A : Type*} [Finite S] {E : Environment S A} {R : Fin 2 →
    MarkovPolicy E} {f : EvalFn E 1} {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun
    i ↦ markovActionVal (R i) f s a)) (s' : S) (z : EuclideanSpace ℝ (Fin 1)) : (tracingMap hQ s'
    z).ofLp 0 = (markovStateVal (R 0) f s').ofLp 0 + (((markovStateVal (R 1) f s').ofLp 0 -
    (markovStateVal (R 0) f s').ofLp 0) / ((markovActionVal (R 1) f s a).ofLp 0 - (markovActionVal
    (R 0) f s a).ofLp 0)) * (z.ofLp 0 - (markovActionVal (R 0) f s a).ofLp 0) := by
  let q0 := (markovActionVal (R 0) f s a).ofLp 0; let q1 := (markovActionVal (R 1) f s a).ofLp 0
  let v0 := (markovStateVal (R 0) f s').ofLp 0; let v1 := (markovStateVal (R 1) f s').ofLp 0
  have hne : q0 ≠ q1 := fun heq ↦ hQ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    (by simpa [q0, q1] using congrArg vec1 heq)
  let ρ : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ⟨fun w ↦ vec1 (v0 + ((v1 - v0) / (q1 - q0)) * (w.ofLp 0 - q0)), ((v1 - v0) / (q1 - q0)) •
      LinearMap.id, fun p w ↦ by ext i; obtain rfl := Fin.eq_zero i; simp [vadd_eq_add]; ring⟩
  rw [← tracingMap_unique hQ s' ρ fun i ↦ by
    fin_cases i <;> dsimp
    · change vec1 (v0 + ((v1 - v0) / (q1 - q0)) * (q0 - q0)) = _; simp [q0, v0]
    · change vec1 (v0 + ((v1 - v0) / (q1 - q0)) * (q1 - q0)) = _
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm), add_sub_cancel, vec1_ofLp_zero]]; rfl
/-- Strict shrinking below $V^{\pi_{\max}}(s')$ (`MAIN.tex` lines 913–915): in $d = 1$, if
$[V^{\pi_{\min}}(s'), V^{\pi_{\max}}(s')]$ is strictly wider than
$[Q^{\pi_{\min}}(s, a), Q^{\pi_{\max}}(s, a)]$, shrinking `[e, Q^{\pi_{\max}}(s, a)]` around its
midpoint yields a state aspiration strictly below $V^{\pi_{\max}}(s')$. -/
theorem shrinkStateAspiration_upper_lt_of_wider {S A : Type*} [Finite S] {E : Environment S A}
    (f : EvalFn E 1) (piMin piMax : PureMarkovPolicy E) {s : E.NonTerminal} {a : A} (s' : S)
    (hQ : AffineIndependent ℝ (fun i : Fin 2 ↦ markovActionVal (![piMin.toMarkovPolicy,
      piMax.toMarkovPolicy] i) f s a)) (hQ_lt : (pureActionVal piMin f s a).ofLp 0 <
      (pureActionVal piMax f s a).ofLp 0) (hwider : (pureActionVal piMax f s a -
      pureActionVal piMin f s a).ofLp 0 < (pureStateVal piMax f s' - pureStateVal piMin f s').ofLp
      0) {e : ℝ} (he_lt : e < (pureActionVal piMax f s a).ofLp 0) :
    let E_a := vec1 '' Icc e ((pureActionVal piMax f s a).ofLp 0)
    let c := vec1 ((e + (pureActionVal piMax f s a).ofLp 0) / 2)
    ∀ y ∈ shrinkStateAspiration hQ E_a c s', y.ofLp 0 < (pureStateVal piMax f s').ofLp 0 := by
  intro E_a c y hy; rw [shrinkStateAspiration_def] at hy
  obtain ⟨_, ⟨_, ⟨_, ⟨t, ⟨_, _⟩, rfl⟩, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩ := hy
  set q0 := (pureActionVal piMin f s a).ofLp 0; set q1 := (pureActionVal piMax f s a).ofLp 0
  set v0 := (pureStateVal piMin f s').ofLp 0; set v1 := (pureStateVal piMax f s').ofLp 0
  have hr : stateShrinkFactor hQ E_a c s' ∈ Set.Icc (0 : ℝ) 1 := by
    rw [stateShrinkFactor_def]
    by_cases hKne : {r ∈ Set.Icc (0 : ℝ) 1 | r • (E_a - {c}) + {tracingMap hQ s' c} ⊆
        refStateSimplex ![piMin.toMarkovPolicy, piMax.toMarkovPolicy] f s'}.Nonempty
    · exact ⟨hKne.some_mem.1.1.trans (le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ hKne.some_mem),
        csSup_le hKne fun _ hr ↦ hr.1.2⟩
    · rw [not_nonempty_iff_eq_empty.mp hKne, Real.sSup_empty]; exact ⟨le_rfl, zero_le_one⟩
  have hslope : 1 < (v1 - v0) / (q1 - q0) := by
    rw [one_lt_div (sub_pos.mpr hQ_lt)]; simpa [q0, q1, v0, v1] using hwider
  have htr_val : (tracingMap hQ s' c).ofLp 0 = v1 - ((v1 - v0) / (q1 - q0)) * ((q1 - e) / 2) := by
    rw [show (tracingMap hQ s' c).ofLp 0 = v0 + ((v1 - v0) / (q1 - q0)) * (c.ofLp 0 - q0) from by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pureStateVal_def,
        ← pureActionVal_def] using tracingMap_fin1_apply hQ s' c,
      show c.ofLp 0 = (e + q1) / 2 from rfl]; field_simp [(sub_pos.mpr hQ_lt).ne']; ring
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, vec1_ofLp, htr_val, show c.ofLp 0 = (e + q1) / 2 from rfl]
  nlinarith [hr.1, hr.2, hslope, show t - (e + q1) / 2 ≤ (q1 - e) / 2 by linarith,
    show 0 < (q1 - e) / 2 by linarith]
private noncomputable def twoStep1DZeroPMF : PMF {u : Fin 4 // u ≠ 0} :=
  PMF.ofFintype (fun s' ↦ if s'.1 = 1 ∨ s'.1 = 2 then (2 : ENNReal)⁻¹ else 0) (by
    rw [show (Finset.univ : Finset {u : Fin 4 // u ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩,
      ⟨3, by decide⟩} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp [ENNReal.inv_two_add_inv_two])
private noncomputable def twoStep1DTrans
    (s : {u : Fin 4 // u ∉ ({3} : Set (Fin 4))}) (_ : Fin 2) : PMF {u : Fin 4 // u ≠ 0} :=
  if s.1 = 0 then twoStep1DZeroPMF else PMF.pure ⟨3, by decide⟩
/-- Concrete 2-step stochastic $d = 1$ MDP on `Fin 4` (`0` initial, `1, 2` intermediate, `3`
terminal) exhibiting strict loss of the satisficing upper endpoint under shrinking. -/
noncomputable def satisficingWitnessEnv1D : Environment (Fin 4) (Fin 2) where
  initState := 0; termStates := {3}; termStates_nonempty := ⟨3, rfl⟩; trans := twoStep1DTrans
  acyclic := acyclic_fin_of_lt 4 {3} 0 twoStep1DTrans fun u hu _ v hv hne ↦ by
    by_cases hu0 : u = 0
    · subst hu0; exact lt_of_le_of_ne (Fin.zero_le v) hv.symm
    · dsimp only [twoStep1DTrans] at hne; simp only [hu0, ↓reduceIte, PMF.pure_apply] at hne
      split_ifs at hne with heq
      · obtain rfl : v = 3 := congrArg Subtype.val heq
        exact lt_of_le_of_ne (Fin.le_last u) fun h ↦ hu (by simp [h])
      · exact False.elim (hne rfl)
@[simp] theorem satisficingWitnessEnv1D_initState :
    satisficingWitnessEnv1D.initState = 0 := by rfl
@[simp] theorem satisficingWitnessEnv1D_termStates :
    satisficingWitnessEnv1D.termStates = {3} := by rfl
private lemma satisficingWitnessEnv1D_trans_zero {hs₀ : (0 : Fin 4) ∉
    satisficingWitnessEnv1D.termStates} (a : Fin 2) (s' : satisficingWitnessEnv1D.NonInitial) :
    satisficingWitnessEnv1D.trans ⟨0, hs₀⟩ a s' = if s'.1 = 1 ∨ s'.1 = 2 then (2 : ENNReal)⁻¹
      else 0 := by
  change twoStep1DZeroPMF ⟨s'.1, by simpa using s'.2⟩ = _
  rw [twoStep1DZeroPMF, PMF.ofFintype_apply]
private lemma satisficingWitnessEnv1D_trans_ne {u : Fin 4}
    (hu : u ∉ satisficingWitnessEnv1D.termStates) (hu0 : u ≠ 0) (a : Fin 2) :
    satisficingWitnessEnv1D.trans ⟨u, hu⟩ a = PMF.pure ⟨3, by simp⟩ := by
  change (if u = 0 then twoStep1DZeroPMF else PMF.pure ⟨3, by decide⟩) = _; simp [hu0]; rfl
/-- Evaluation function for `satisficingWitnessEnv1D`: action `0` gives `0`, action `1` gives `2`
at state `1` and `1` at state `2`. -/
def satisficingWitnessEval1D : EvalFn satisficingWitnessEnv1D 1 := fun s a _ ↦
  if s.1 = 1 then (if a = 0 then vec1 0 else vec1 2)
  else if s.1 = 2 then (if a = 0 then vec1 0 else vec1 1) else vec1 0
private lemma satisficing_vals : (pureStateVal (fun _ ↦ (0 : Fin 2)) satisficingWitnessEval1D 1 =
    vec1 0 ∧ pureStateVal (fun _ ↦ (1 : Fin 2)) satisficingWitnessEval1D 1 = vec1 2 ∧
    pureStateVal (fun _ ↦ (0 : Fin 2)) satisficingWitnessEval1D 2 = vec1 0 ∧ pureStateVal
    (fun _ ↦ (1 : Fin 2)) satisficingWitnessEval1D 2 = vec1 1) ∧ ∀ (hs₀ : (0 : Fin 4) ∉
    satisficingWitnessEnv1D.termStates) (a : Fin 2), pureActionVal (fun _ ↦ (0 : Fin 2))
    satisficingWitnessEval1D ⟨0, hs₀⟩ a = vec1 0 ∧ pureActionVal (fun _ ↦ (1 : Fin 2))
    satisficingWitnessEval1D ⟨0, hs₀⟩ a = vec1 (3 / 2) := by
  have heval (u : Fin 4) (hu : u ∉ satisficingWitnessEnv1D.termStates) (hu0 : u ≠ 0) (i : Fin 2) :
      pureStateVal (fun _ ↦ i) satisficingWitnessEval1D u =
        satisficingWitnessEval1D ⟨u, hu⟩ i ⟨3, by simp⟩ := by
    change pureStateVal (fun _ ↦ i) satisficingWitnessEval1D
      (⟨u, hu⟩ : satisficingWitnessEnv1D.NonTerminal).1 = _
    rw [pureStateVal_eq_pureActionVal, pureActionVal_eq_expect,
      satisficingWitnessEnv1D_trans_ne hu hu0, pmfExpect_pure,
      pureStateVal_of_mem_termStates _ _ (by simp), add_zero]
  refine ⟨⟨(heval 1 (by simp) (by decide) 0).trans rfl,
    (heval 1 (by simp) (by decide) 1).trans rfl, (heval 2 (by simp) (by decide) 0).trans rfl,
    (heval 2 (by simp) (by decide) 1).trans rfl⟩, fun hs₀ a ↦ ?_⟩
  have hexp (i : Fin 2) : pureActionVal (fun _ ↦ i) satisficingWitnessEval1D ⟨0, hs₀⟩ a =
      (2 : ℝ)⁻¹ • pureStateVal (fun _ ↦ i) satisficingWitnessEval1D 1 +
        (2 : ℝ)⁻¹ • pureStateVal (fun _ ↦ i) satisficingWitnessEval1D 2 := by
    rw [pureActionVal_eq_expect, pmfExpect_apply_fintype, show (Finset.univ : Finset
        satisficingWitnessEnv1D.NonInitial) = {⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩} by
        ext ⟨v, hv⟩; fin_cases v <;> simp at hv ⊢, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton, pureStateVal_of_mem_termStates _ _
      (by simp : (3 : Fin 4) ∈ _)]
    simp_rw [show ∀ s', satisficingWitnessEval1D ⟨0, hs₀⟩ a s' = 0 from fun _ ↦ by
      ext k; obtain rfl := Fin.eq_zero k; rfl, zero_add, satisficingWitnessEnv1D_trans_zero]; simp
  refine ⟨?_, ?_⟩
  · rw [hexp 0, heval 1 (by simp) (by decide) 0, heval 2 (by simp) (by decide) 0]
    ext k; obtain rfl := Fin.eq_zero k; simp [satisficingWitnessEval1D]
  · rw [hexp 1, heval 1 (by simp) (by decide) 1, heval 2 (by simp) (by decide) 1]
    ext k; obtain rfl := Fin.eq_zero k; simp [satisficingWitnessEval1D]; norm_num
/-- Concrete witness on `satisficingWitnessEnv1D`: starting from $[1/2, V^{\pi_{\max}}(s_0)]$,
shrinking into successor `1` drops strictly below $V^{\pi_{\max}}(1) = 2$. -/
theorem satisficingWitness_strict_shrinking :
    let piMin : PureMarkovPolicy satisficingWitnessEnv1D := fun _ ↦ 0
    let piMax : PureMarkovPolicy satisficingWitnessEnv1D := fun _ ↦ 1
    let R := ![piMin.toMarkovPolicy, piMax.toMarkovPolicy]
    let s₀ : satisficingWitnessEnv1D.NonTerminal := ⟨0, by simp⟩
    let E₀ := vec1 '' Icc (1 / 2 : ℝ) ((pureStateVal piMax satisficingWitnessEval1D 0).ofLp 0)
    IsNondegenerateRefTuple R satisficingWitnessEval1D ∧ E₀ ⊆ stateFeasibilitySet
    satisficingWitnessEnv1D satisficingWitnessEval1D 0 ∧ ∃ hQ : AffineIndependent ℝ (fun i ↦
    markovActionVal (R i) satisficingWitnessEval1D s₀ 0), ∀ y ∈ shrinkStateAspiration hQ E₀
    (polytopeVertexCenter E₀) 1,
    y.ofLp 0 < (pureStateVal piMax satisficingWitnessEval1D 1).ofLp 0 := by
  intro π₀ π₁ R s₀ E₀
  obtain ⟨⟨h10, h11, h20, h21⟩, ha0⟩ := satisficing_vals
  have hs0_0 : pureStateVal π₀ satisficingWitnessEval1D 0 = vec1 0 :=
    (pureStateVal_eq_pureActionVal π₀ _ s₀).trans (ha0 s₀.2 0).1
  have hs0_1 : pureStateVal π₁ satisficingWitnessEval1D 0 = vec1 (3 / 2) :=
    (pureStateVal_eq_pureActionVal π₁ _ s₀).trans (ha0 s₀.2 1).2
  have hnd : IsNondegenerateRefTuple R satisficingWitnessEval1D := by
    rw [isNondegenerateRefTuple_iff]; refine ⟨fun ⟨sv, hsv⟩ ↦ affineIndependent_fin2_of_ne ?_,
        fun ⟨sv, hsv⟩ a hcont ↦ affineIndependent_fin2_of_ne ?_⟩
    · dsimp [R]; simp only [← pureStateVal_def]; fin_cases sv <;> dsimp
      exacts [(by rw [hs0_0, hs0_1]; simp; norm_num), (by rw [h10, h11]; simp),
        (by rw [h20, h21]; simp), False.elim (hsv (by simp))]
    · dsimp [R]; simp only [← pureActionVal_def]; by_cases hsv0 : sv = 0
      · subst hsv0; change pureActionVal π₀ _ ⟨0, hsv⟩ a ≠ pureActionVal π₁ _ ⟨0, hsv⟩ a
        rw [(ha0 hsv a).1, (ha0 hsv a).2]; simp; norm_num
      · obtain ⟨s', htr, hnt⟩ := hcont
        rw [satisficingWitnessEnv1D_trans_ne hsv hsv0, PMF.pure_apply] at htr
        exact False.elim (hnt (by simp [show s' = ⟨3, by simp⟩ from
          by_contra fun h ↦ htr (by simp [h])]))
  have hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) satisficingWitnessEval1D s₀ 0) :=
    (isNondegenerateRefTuple_iff.mp hnd).2 s₀ 0
      ⟨⟨1, by simp⟩, by rw [satisficingWitnessEnv1D_trans_zero]; norm_num, by simp⟩
  have hsubE : E₀ ⊆ stateFeasibilitySet satisficingWitnessEnv1D satisficingWitnessEval1D 0 := by
    refine Subset.trans ?_ (refStateSimplex_subset_stateFeasibilitySet R _ 0)
    rintro v ⟨t, ht, rfl⟩; rw [hs0_1, vec1_ofLp] at ht
    exact (convex_refStateSimplex R satisficingWitnessEval1D 0).segment_subset
      (by simpa [R, ← pureStateVal_def, hs0_0] using
        markovStateVal_mem_refStateSimplex R satisficingWitnessEval1D 0 0)
      (by simpa [R, ← pureStateVal_def, hs0_1] using
        markovStateVal_mem_refStateSimplex R satisficingWitnessEval1D 0 1)
      ((mem_segment_fin1_iff (x := vec1 0) (y := vec1 (3 / 2)) (by norm_num)).mpr
        ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩)
  refine ⟨hnd, hsubE, hQ, ?_⟩; dsimp only [E₀]
  have hq1 : (pureActionVal π₁ satisficingWitnessEval1D s₀ 0).ofLp 0 = 3 / 2 := by
    rw [(ha0 s₀.2 0).2, vec1_ofLp]
  rw [show (pureStateVal π₁ satisficingWitnessEval1D 0).ofLp 0 = 3 / 2 by rw [hs0_1, vec1_ofLp],
    polytopeVertexCenter_vec1_Icc (by norm_num), ← hq1]
  exact shrinkStateAspiration_upper_lt_of_wider satisficingWitnessEval1D π₀ π₁ 1 hQ
    (by rw [(ha0 s₀.2 0).1, (ha0 s₀.2 0).2]; norm_num)
    (by
      rw [(ha0 s₀.2 0).1, (ha0 s₀.2 0).2, h10, h11]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, vec1_ofLp]; norm_num)
    (e := 1 / 2) (by rw [hq1]; norm_num)
/-- Exact 1D tracing-map propagation (`MAIN.tex` line 917): in $d = 1$, when
$Q^{\pi_0}(s, a) < Q^{\pi_1}(s, a)$ and $V^{\pi_0}(s') \le V^{\pi_1}(s')$ for every $s'$,
$\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[\{f(s, a, s')\} + \rho_{s,a,s'}(\mathcal{E}_a)] =
\mathcal{E}_a$. -/
theorem pmfSetExpect_tracingMap_fin1_eq {S A : Type*} [Finite S] {E : Environment S A}
    {R : Fin 2 → MarkovPolicy E} {f : EvalFn E 1} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (hQ_lt : (markovActionVal (R 0) f s a).ofLp 0 < (markovActionVal (R 1) f s a).ofLp 0)
    (hV_le : ∀ s' : S, (markovStateVal (R 0) f s').ofLp 0 ≤ (markovStateVal (R 1) f s').ofLp 0)
    (a₀ b₀ : ℝ) : let E_a := vec1 '' Icc a₀ b₀
    pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + tracingMap hQ s'.1 '' E_a) = E_a := by
  intro E_a; refine Subset.antisymm (fun x hx ↦ ?_) (subset_pmfSetExpect_tracingMap_image hQ E_a)
  rw [mem_pmfSetExpect_iff] at hx; obtain ⟨g, hg, rfl⟩ := hx
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  have hmono (s' : S) {u v : ℝ} (huv : u ≤ v) :
      (tracingMap hQ s' (vec1 u)).ofLp 0 ≤ (tracingMap hQ s' (vec1 v)).ofLp 0 := by
    rw [tracingMap_fin1_apply, tracingMap_fin1_apply]; simp only [vec1_ofLp]
    nlinarith [mul_le_mul_of_nonneg_left
      (sub_le_sub_right huv ((markovActionVal (R 0) f s a).ofLp 0))
      (div_nonneg (sub_nonneg.mpr (hV_le s')) (sub_pos.mpr hQ_lt).le)]
  have hbd (s' : E.NonInitial) (hs' : E.trans s a s' ≠ 0) :
      (f s a s' + tracingMap hQ s'.1 (vec1 a₀)).ofLp 0 ≤ (g s').ofLp 0 ∧
        (g s').ofLp 0 ≤ (f s a s' + tracingMap hQ s'.1 (vec1 b₀)).ofLp 0 := by
    obtain ⟨_, rfl, _, ⟨w, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩, hgw⟩ := hg s' hs'
    rw [← hgw]; simp only [WithLp.ofLp_add, Pi.add_apply]
    exact ⟨add_le_add le_rfl (hmono s'.1 ht0), add_le_add le_rfl (hmono s'.1 ht1)⟩
  have htr (c : ℝ) : (pmfExpect (E.trans s a) fun s' ↦ f s a s' +
      tracingMap hQ s'.1 (vec1 c)).ofLp 0 = c := by
    rw [pmfExpect_add_tracingMap_eq_self hQ (vec1 c), vec1_ofLp]
  refine ⟨(pmfExpect (E.trans s a) g).ofLp 0, ⟨?_, ?_⟩, vec1_ofLp_zero _⟩
  · rw [← htr a₀, pmfExpect_fin1_apply, pmfExpect_fin1_apply]
    exact pmfExpect_fin1_mono _ fun s' hs' ↦ (hbd s' hs').1
  · rw [← htr b₀, pmfExpect_fin1_apply, pmfExpect_fin1_apply]
    exact pmfExpect_fin1_mono _ fun s' hs' ↦ (hbd s' hs').2
end Satisficing
/-! ### 3. Section 7.1.3: Event-Probability Indicator Box Aspirations -/
section IndicatorEvents
/-- Indicator evaluation function $f_i(s, a, s') = \mathbf{1}_{s' \in \mathcal{S}_\top \cap E_i}$
assigning `1` on transitions entering terminal states in `E_set i` and `0` elsewhere (`MAIN.tex`
line 920). -/
noncomputable def indicatorEvalFn {S A : Type*} (E : Environment S A) {d : ℕ}
    (E_set : Fin d → Set S) : EvalFn E d := by
  classical
  exact fun _ _ s' ↦ WithLp.toLp 2 fun i ↦ if s'.1 ∈ E.termStates ∧ s'.1 ∈ E_set i then 1 else 0
@[simp] theorem indicatorEvalFn_apply_pos {S A : Type*} (E : Environment S A) {d : ℕ} (E_set :
    Fin d → Set S) (s : E.NonTerminal) (a : A) (s' : E.NonInitial) (i : Fin d) (ht : s'.1 ∈
    E.termStates) (he : s'.1 ∈ E_set i) : (indicatorEvalFn E E_set s a s').ofLp i = 1 := by
  classical
  have hE : s'.1 ∈ E.termStates := ht
  simp [indicatorEvalFn, hE, he]
@[simp] theorem indicatorEvalFn_apply_neg {S A : Type*} (E : Environment S A) {d : ℕ} (E_set :
    Fin d → Set S) (s : E.NonTerminal) (a : A) (s' : E.NonInitial) (i : Fin d) (h : ¬ (s'.1 ∈
    E.termStates ∧ s'.1 ∈ E_set i)) : (indicatorEvalFn E E_set s a s').ofLp i = 0 := by
  classical
  have hE : ¬ (s'.1 ∈ E.termStates ∧ s'.1 ∈ E_set i) := h
  simp [indicatorEvalFn, hE]
/-- Event-probability box aspiration $[\alpha, 1]^k \times [0, \beta]^{d - k}$ (`MAIN.tex`
line 921). -/
def eventBox (d k : ℕ) (α β : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | (∀ i : Fin d, i.1 < k → α ≤ v.ofLp i ∧ v.ofLp i ≤ 1) ∧
    (∀ i : Fin d, k ≤ i.1 → 0 ≤ v.ofLp i ∧ v.ofLp i ≤ β)}
theorem eventBox_def (d k : ℕ) (α β : ℝ) : eventBox d k α β = {v | (∀ i : Fin d, i.1 < k →
    α ≤ v.ofLp i ∧ v.ofLp i ≤ 1) ∧ (∀ i : Fin d, k ≤ i.1 → 0 ≤ v.ofLp i ∧ v.ofLp i ≤ β)} := by rfl
theorem mem_eventBox_iff {d k : ℕ} {α β : ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ eventBox d k α β ↔ (∀ i : Fin d, i.1 < k → α ≤ v.ofLp i ∧ v.ofLp i ≤ 1) ∧
      (∀ i : Fin d, k ≤ i.1 → 0 ≤ v.ofLp i ∧ v.ofLp i ≤ β) := by rfl
theorem convex_eventBox (d k : ℕ) (α β : ℝ) : Convex ℝ (eventBox d k α β) := by
  intro u hu v hv a b ha hb hab; rw [mem_eventBox_iff] at hu hv ⊢
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun i hi ↦ convex_Icc α 1 (hu.1 i hi) (hv.1 i hi) ha hb hab,
    fun i hi ↦ convex_Icc 0 β (hu.2 i hi) (hv.2 i hi) ha hb hab⟩
theorem isCompact_eventBox (d k : ℕ) (α β : ℝ) : IsCompact (eventBox d k α β) := by
  let S_pi : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ if i.1 < k then Icc α 1 else Icc 0 β
  have hcomp : IsCompact S_pi := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have heq : eventBox d k α β = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' S_pi := by
    ext v; simp only [mem_eventBox_iff, mem_image, mem_univ_pi, S_pi]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨v.ofLp, fun i ↦ ?_, by ext; rfl⟩, fun ⟨w, hw, hwv⟩ ↦ hwv ▸
      ⟨fun i hi ↦ by simpa [hi] using hw i, fun i hi ↦ by simpa [not_lt.mpr hi] using hw i⟩⟩
    split_ifs with hi <;> [exact h1 i hi; exact h2 i (le_of_not_gt hi)]
  exact heq ▸ hcomp.image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional
theorem nonempty_eventBox (d k : ℕ) {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) :
    (eventBox d k α β).Nonempty :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k then 1 else 0), fun i hi ↦ by simp [hi, hα],
    fun i hi ↦ by simp [not_lt.mpr hi, hβ]⟩
/-- On any trajectory starting from a non-terminal state, the cumulative total of
`indicatorEvalFn E E_set` at coordinate `i` is the indicator of `h.termState.1 ∈ E_set i`. -/
theorem total_indicatorEvalFn_of_notMem {S A M : Type*} (E : Environment S A) {d : ℕ}
    (E_set : Fin d → Set S) {m : M} {s : S} (hs : s ∉ E.termStates)
    (h : TrajectoryFrom E M m s) (i : Fin d) [DecidablePred (· ∈ E_set i)] :
    (h.total (indicatorEvalFn E E_set)).ofLp i = if h.termState.1 ∈ E_set i then 1 else 0 := by
  induction h with
  | terminal hs_t => exact False.elim (hs hs_t)
  | @step _ s₀ hs₀ a _ s' _ rest ih =>
    simp only [TrajectoryFrom.total_step, WithLp.ofLp_add, Pi.add_apply,
      TrajectoryFrom.termState_step]; by_cases hs' : s'.1 ∈ E.termStates
    · cases rest with
      | terminal ht => by_cases he : s'.1 ∈ E_set i <;> simp [TrajectoryFrom.total_terminal _ ht,
          TrajectoryFrom.termState_terminal ht, hs', he]
      | step _ hs_nt _ _ _ _ _ => exact False.elim (hs_nt hs')
    · simp [hs', ih hs']
/-- For any non-terminal state $s$, the expected `indicatorEvalFn` coordinate equals the
trajectory probability of reaching a terminal state in `E_set i`. -/
theorem stateVal_indicatorEvalFn_eq_prob {S A M : Type*} [Finite S] [Finite A] [Finite M]
    {E : Environment S A} {d : ℕ} (E_set : Fin d → Set S) (π : MemoryPolicy E M) (m : M)
    {s : S} (hs : s ∉ E.termStates) (i : Fin d) [DecidablePred (· ∈ E_set i)] :
    (stateVal π (indicatorEvalFn E E_set) m s).ofLp i = ∑' h : TrajectoryFrom E M m s,
      if h.termState.1 ∈ E_set i then (trajPMF π m s h).toReal else 0 := by
  let _ : Fintype (TrajectoryFrom E M m s) := Fintype.ofFinite _
  rw [stateVal_def, pmfExpect_apply_fintype, tsum_fintype, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    total_indicatorEvalFn_of_notMem E E_set hs h i]; split_ifs <;> ring
theorem stateVal_indicatorEvalFn_mem_Icc {S A M : Type*} [Finite S] [Finite A] [Finite M]
    {E : Environment S A} {d : ℕ} (E_set : Fin d → Set S) (π : MemoryPolicy E M) (m : M) (s : S)
    (i : Fin d) : 0 ≤ (stateVal π (indicatorEvalFn E E_set) m s).ofLp i ∧
      (stateVal π (indicatorEvalFn E E_set) m s).ofLp i ≤ 1 := by
  classical
  by_cases hs : s ∈ E.termStates
  · simp [hs]
  · rw [stateVal_indicatorEvalFn_eq_prob E_set π m hs i]
    let _ : Fintype (TrajectoryFrom E M m s) := Fintype.ofFinite _; rw [tsum_fintype]
    exact ⟨Finset.sum_nonneg fun h _ ↦ by split_ifs <;> positivity,
      (Finset.sum_le_sum fun h _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        |>.trans_eq (by simpa using pmfExpect_const (trajPMF π m s) (1 : ℝ))⟩
/-- Event-probability box fulfillment equivalence (`MAIN.tex` lines 921–922) without any
independence or mutual-exclusivity hypotheses on `E_set`. -/
theorem fulfillsAspiration_indicatorEvalFn_iff {S A M : Type*} [Finite S] [Finite A] [Finite M]
    {E : Environment S A} {d : ℕ} (E_set : Fin d → Set S) (π : MemoryPolicy E M)
    (hs₀ : E.initState ∉ E.termStates) (k : ℕ) (α β : ℝ) [∀ i, DecidablePred (· ∈ E_set i)] :
    FulfillsAspiration π (indicatorEvalFn E E_set) (eventBox d k α β) ↔ (∀ i : Fin d, i.1 < k →
      α ≤ ∑' h : TrajectoryFrom E M π.initMem E.initState, if h.termState.1 ∈ E_set i then
        (trajPMF π π.initMem E.initState h).toReal else 0) ∧ (∀ i : Fin d, k ≤ i.1 →
      (∑' h : TrajectoryFrom E M π.initMem E.initState, if h.termState.1 ∈ E_set i then
        (trajPMF π π.initMem E.initState h).toReal else 0) ≤ β) := by
  rw [fulfillsAspiration_iff, mem_eventBox_iff]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) (forall₂_congr fun i _ ↦ ?_) <;>
    rw [← stateVal_indicatorEvalFn_eq_prob E_set π π.initMem hs₀ i]
  · exact and_iff_left (stateVal_indicatorEvalFn_mem_Icc E_set π π.initMem E.initState i).2
  · exact and_iff_right (stateVal_indicatorEvalFn_mem_Icc E_set π π.initMem E.initState i).1
private noncomputable def threeTermPMF : PMF {u : Fin 4 // u ≠ 0} :=
  PMF.ofFintype (fun s' ↦ if s'.1 = 1 then (2 : ENNReal)⁻¹
    else if s'.1 = 2 ∨ s'.1 = 3 then (4 : ENNReal)⁻¹ else 0) (by
      rw [show (Finset.univ : Finset {u : Fin 4 // u ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩,
          ⟨3, by decide⟩} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have h4 : (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
        rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (.inl (by norm_num))
          (.inl (by norm_num)), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
      simp [h4, ENNReal.inv_two_add_inv_two])
/-- One-step 4-state, 2-action MDP with three terminal outcomes `{1, 2, 3}` of probabilities
`(1/2, 1/4, 1/4)` under action `0` (and deterministic transition to `1` under action `1`). -/
noncomputable def correlatedEventEnv : Environment (Fin 4) (Fin 2) where
  initState := 0; termStates := {1, 2, 3}; termStates_nonempty := ⟨1, by simp⟩
  trans _ a := if a = 0 then threeTermPMF else PMF.pure ⟨1, by decide⟩
  acyclic := acyclic_fin_of_lt 4 {1, 2, 3} 0
    (fun _ a ↦ if a = 0 then threeTermPMF else PMF.pure ⟨1, by decide⟩) fun u hu _ v hv _ ↦ by
      fin_cases u; exacts [lt_of_le_of_ne (Fin.zero_le v) hv.symm,
        False.elim (hu (by simp)), False.elim (hu (by simp)), False.elim (hu (by simp))]
@[simp] theorem correlatedEventEnv_initState : correlatedEventEnv.initState = 0 := by rfl
@[simp] theorem correlatedEventEnv_termStates :
    correlatedEventEnv.termStates = {1, 2, 3} := by rfl
/-- Joint non-disjoint, non-independent witness fulfilling `eventBox 2 1 (2 / 3) (1 / 2)`
(`MAIN.tex` line 922): $E_0 = \{1, 2\}$ ($\Pr = 3/4 \ge 2/3$) and $E_1 = \{2, 3\}$
($\Pr = 1/2 \le 1/2$) overlap at $2$ and satisfy $\Pr(E_0 \cap E_1) = 1/4 \ne 3/8$. -/
theorem eventBox_correlated_witness : let E_set : Fin 2 → Set (Fin 4) := ![{1, 2}, {2, 3}]
    let π : MemoryPolicy correlatedEventEnv (Fin 2) :=
      { initMem := 0, act := fun _ _ ↦ PMF.pure (0, 1) }
    (E_set 0 ∩ E_set 1).Nonempty ∧
      (stateVal π (indicatorEvalFn correlatedEventEnv E_set) 0 0).ofLp 0 = 3 / 4 ∧
      (stateVal π (indicatorEvalFn correlatedEventEnv E_set) 0 0).ofLp 1 = 1 / 2 ∧
      ((1 / 4 : ℝ) ≠ (3 / 4) * (1 / 2)) ∧
      FulfillsAspiration π (indicatorEvalFn correlatedEventEnv E_set)
        (eventBox 2 1 (2 / 3) (1 / 2)) := by
  intro E_set π
  let s₀ : correlatedEventEnv.NonTerminal := ⟨0, by simp⟩
  let V := stateVal π (indicatorEvalFn correlatedEventEnv E_set) 0 0
  have hval : V = pmfExpect (correlatedEventEnv.trans s₀ 0)
      (indicatorEvalFn correlatedEventEnv E_set s₀ 0) := by
    change stateVal π (indicatorEvalFn correlatedEventEnv E_set) 0 s₀.1 = _
    rw [stateVal_eq_expect_actionVal, show π.act 0 s₀ = PMF.pure (0, 1) from rfl,
      pmfExpect_pure, actionVal_eq_expect_stateVal]
    exact pmfExpect_congr_support fun ⟨v, hv⟩ _ ↦ by
      rw [stateVal_of_mem_termStates π _ 1 (by fin_cases v <;> simp at hv ⊢), add_zero]
  have h3 (x : correlatedEventEnv.NonInitial) : (correlatedEventEnv.trans s₀ 0 x).toReal =
      (if x.1 = 1 then (2 : ENNReal)⁻¹ else if x.1 = 2 ∨ x.1 = 3 then (4 : ENNReal)⁻¹ else 0
        ).toReal := congrArg ENNReal.toReal <| by
    change (if (0 : Fin 2) = 0 then threeTermPMF else PMF.pure ⟨1, by decide⟩) ⟨x.1, by
      simpa using x.2⟩ = _
    simp [threeTermPMF, PMF.ofFintype_apply]
  have hcoord (i : Fin 2) : V.ofLp i =
      (2 : ℝ)⁻¹ * (indicatorEvalFn correlatedEventEnv E_set s₀ 0 ⟨1, by simp⟩).ofLp i +
      ((4 : ℝ)⁻¹ * (indicatorEvalFn correlatedEventEnv E_set s₀ 0 ⟨2, by simp⟩).ofLp i +
       (4 : ℝ)⁻¹ * (indicatorEvalFn correlatedEventEnv E_set s₀ 0 ⟨3, by simp⟩).ofLp i) := by
    rw [hval, pmfExpect_apply_fintype, WithLp.ofLp_sum, Finset.sum_apply, show (Finset.univ :
        Finset correlatedEventEnv.NonInitial) = {⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩} by
        ext ⟨v, hv⟩; fin_cases v <;> simp at hv ⊢, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h3]; norm_num
  have hc0 : V.ofLp 0 = 3 / 4 := by
    rw [hcoord 0, indicatorEvalFn_apply_pos _ _ s₀ 0 ⟨1, by simp⟩ 0 (by simp) (by simp [E_set]),
      indicatorEvalFn_apply_pos _ _ s₀ 0 ⟨2, by simp⟩ 0 (by simp) (by simp [E_set]),
      indicatorEvalFn_apply_neg _ _ s₀ 0 ⟨3, by simp⟩ 0 (by simp [E_set])]; norm_num
  have hc1 : V.ofLp 1 = 1 / 2 := by
    rw [hcoord 1, indicatorEvalFn_apply_neg _ _ s₀ 0 ⟨1, by simp⟩ 1 (by simp [E_set]),
      indicatorEvalFn_apply_pos _ _ s₀ 0 ⟨2, by simp⟩ 1 (by simp) (by simp [E_set]),
      indicatorEvalFn_apply_pos _ _ s₀ 0 ⟨3, by simp⟩ 1 (by simp) (by simp [E_set])]; norm_num
  refine ⟨⟨2, by simp [E_set]⟩, hc0, hc1, by norm_num, ?_⟩
  rw [fulfillsAspiration_iff, mem_eventBox_iff]; simp only [correlatedEventEnv_initState]
  exact ⟨fun i _ ↦ by obtain rfl : i = 0 := Fin.ext (by omega); rw [hc0]; norm_num,
    fun i _ ↦ by obtain rfl : i = 1 := Fin.ext (by omega); rw [hc1]; norm_num⟩
end IndicatorEvents
/-! ### 4. Section 7.3: Invariance and Equivariance under Reparameterization -/

section Reparameterization
/-- Evaluation function transformed by a linear map $T : \mathbb{R}^d \to \mathbb{R}^d$. -/
def linearEval {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (f : EvalFn E d) :
    EvalFn E d := fun s a s' ↦ T (f s a s')
theorem linearEval_def {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (f : EvalFn E d) :
    linearEval T f = fun s a s' ↦ T (f s a s') := by rfl
@[simp] theorem linearEval_apply {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (s' : E.NonInitial) :
    linearEval T f s a s' = T (f s a s') := by rfl
/-- Evaluation function transformed by a linear map $T$ together with a terminal translation $b$
applied upon entering any terminal state (`MAIN.tex` line 933). -/
noncomputable def affineTerminalShiftEval {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (f : EvalFn E d) : EvalFn E d := by
  classical
  exact fun s a s' ↦ if s'.1 ∈ E.termStates then T (f s a s') + b else T (f s a s')
@[simp] theorem affineTerminalShiftEval_apply_mem {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) {s' : E.NonInitial} (hs' : s'.1 ∈ E.termStates) :
    affineTerminalShiftEval T b f s a s' = T (f s a s') + b := by
  classical
  simp [affineTerminalShiftEval, hs']
@[simp] theorem affineTerminalShiftEval_apply_notMem {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) {s' : E.NonInitial} (hs' : s'.1 ∉ E.termStates) :
    affineTerminalShiftEval T b f s a s' = T (f s a s') := by
  classical
  simp [affineTerminalShiftEval, hs']
@[simp] theorem affineTerminalShiftEval_zero {S A : Type*} {E : Environment S A} {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (f : EvalFn E d) :
    affineTerminalShiftEval T 0 f = linearEval T f := by
  classical
  ext s a s' i; simp [affineTerminalShiftEval]
section MapEquivariance
private lemma pmfExpect_map_linearEquiv {α : Type*} {d : ℕ} (p : PMF α)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : α → EuclideanSpace ℝ (Fin d)) : pmfExpect p (fun x ↦ T (g x)) = T (pmfExpect p g) := by
  let Tc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { T with continuous_toFun := T.toLinearMap.continuous_of_finiteDimensional
             continuous_invFun := T.symm.toLinearMap.continuous_of_finiteDimensional }
  rw [pmfExpect_def, pmfExpect_def]; change ∑' x, (p x).toReal • Tc (g x) = Tc _
  rw [Tc.map_tsum]; exact tsum_congr fun x ↦ (map_smul Tc (p x).toReal (g x)).symm
private lemma pmfExpect_map_affine {α V W : Type*} [Finite α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (p : PMF α) (Φ : V →ᵃ[ℝ] W)
    (g : α → V) : pmfExpect p (fun x ↦ Φ (g x)) = Φ (pmfExpect p g) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [show (fun x ↦ Φ (g x)) = fun x ↦ Φ.linear (g x) + Φ 0 from funext fun x ↦ by
    simpa [vadd_eq_add] using Φ.map_vadd 0 (g x), pmfExpect_add, pmfExpect_const,
    show pmfExpect p (fun x ↦ Φ.linear (g x)) = Φ.linear (pmfExpect p g) from by
      simp only [pmfExpect_apply_fintype, map_sum, map_smul],
    ← vadd_eq_add, ← Φ.map_vadd 0, vadd_eq_add, add_zero]
private lemma affineEquiv_combo {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (Φ : V ≃ᵃ[ℝ] W) {a b : ℝ} {u v : V} (hab : a + b = 1) :
    Φ (a • u + b • v) = a • Φ u + b • Φ v := by
  have h (z : V) : Φ z = Φ.linear z + Φ 0 := by simpa [vadd_eq_add] using Φ.map_vadd 0 z
  rw [h (a • u + b • v), h u, h v, map_add, map_smul, map_smul]; simp only [smul_add]
  rw [add_assoc, add_assoc]; congr 1; rw [add_left_comm, ← add_smul, hab, one_smul]
/-- Set-valued expectation commutes with every affine map on finite discrete supports. -/
theorem pmfSetExpect_image_affine {α V W : Type*} [Finite α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (p : PMF α) (Φ : V →ᵃ[ℝ] W)
    (X : α → Set V) : pmfSetExpect p (fun x ↦ Φ '' X x) = Φ '' pmfSetExpect p X := by
  classical
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_pmfSetExpect_iff] at hv; obtain ⟨g, hg, rfl⟩ := hv
    let h : α → V := fun x ↦ if hx : p x ≠ 0 then (hg x hx).choose else 0
    refine ⟨pmfExpect p h, mem_pmfSetExpect_iff.mpr
      ⟨h, fun x hx ↦ by simpa [h, hx] using (hg x hx).choose_spec.1, rfl⟩,
      (pmfExpect_map_affine p Φ h).symm.trans <| pmfExpect_congr_support fun x hx ↦ by
        simpa [h, hx] using (hg x hx).choose_spec.2⟩
  · obtain ⟨_, hv', rfl⟩ := hv; rw [mem_pmfSetExpect_iff] at hv' ⊢; obtain ⟨h, hh, rfl⟩ := hv'
    exact ⟨fun x ↦ Φ (h x), fun x hx ↦ mem_image_of_mem Φ (hh x hx), pmfExpect_map_affine p Φ h⟩
theorem pmfSetExpect_image_linear {α V W : Type*} [Finite α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (p : PMF α) (T : V →ₗ[ℝ] W)
    (X : α → Set V) : pmfSetExpect p (fun x ↦ T '' X x) = T '' pmfSetExpect p X :=
  pmfSetExpect_image_affine p T.toAffineMap X
/-- Affine equivalences preserve extreme points. -/
theorem extremePoints_image_affineEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (Φ : V ≃ᵃ[ℝ] W) (P : Set V) :
    (Φ '' P).extremePoints ℝ = Φ '' P.extremePoints ℝ := by
  ext w; simp only [mem_extremePoints_iff_left, mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    refine ⟨u, ⟨hu, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ Φ.injective <| h (Φ x₁)
      ⟨x₁, hx₁, rfl⟩ (Φ x₂) ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, by
        rw [← affineEquiv_combo Φ hab, hc]⟩⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩; refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hc⟩
    exact congrArg Φ (h x₁ hx₁ x₂ hx₂
      ⟨a, b, ha, hb, hab, Φ.injective (by rw [affineEquiv_combo Φ hab, hc])⟩)
/-- Under finite nonempty extreme points, `polytopeVertexCenter` is affine-equivariant. -/
theorem polytopeVertexCenter_image_affineEquiv {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ]
    EuclideanSpace ℝ (Fin d)) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
    polytopeVertexCenter (Φ '' P) = Φ (polytopeVertexCenter P) := by
  have hfin' : ((Φ '' P).extremePoints ℝ).Finite :=
    (extremePoints_image_affineEquiv Φ P).symm ▸ hfin.image Φ
  have htf : hfin'.toFinset = hfin.toFinset.map ⟨Φ, Φ.injective⟩ := by
    rw [← Finset.coe_inj, hfin'.coe_toFinset, Finset.coe_map, hfin.coe_toFinset,
      extremePoints_image_affineEquiv]; rfl
  rw [polytopeVertexCenter_of_finite hfin', polytopeVertexCenter_of_finite hfin, htf,
    Finset.centroid_map, Finset.centroid_def, Finset.centroid_def]
  exact (hfin.toFinset.map_affineCombination id (hfin.toFinset.centroidWeights ℝ)
    (hfin.toFinset.sum_centroidWeights_eq_one_of_nonempty ℝ (hfin.toFinset_nonempty.mpr hne))
    Φ.toAffineMap).symm
theorem polytopeVertexCenter_image_linearEquiv {d : ℕ} (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin d)) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
    polytopeVertexCenter (T '' P) = T (polytopeVertexCenter P) :=
  polytopeVertexCenter_image_affineEquiv T.toAffineEquiv hfin hne
end MapEquivariance
section SharedEquivariance
variable {S A : Type*} {E : Environment S A} {d : ℕ}
variable (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
private lemma affineEquiv_apply_eq (x : EuclideanSpace ℝ (Fin d)) :
    Φ x = Φ.linear x + Φ 0 := by simpa [vadd_eq_add] using Φ.map_vadd 0 x
private lemma affineEquiv_linear_sub (u v : EuclideanSpace ℝ (Fin d)) :
    Φ.linear (u - v) = Φ u - Φ v := by
  rw [affineEquiv_apply_eq Φ u, affineEquiv_apply_eq Φ v, map_sub, add_sub_add_right_eq_sub]
private lemma mem_smul_sub_add_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}
    {r : ℝ} {e w y : V} : y ∈ r • (P - {e}) + {w} ↔ ∃ u ∈ P, r • (u - e) + w = y :=
  ⟨by rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩; exact ⟨u, hu, rfl⟩,
    fun ⟨u, hu, h⟩ ↦ h ▸ ⟨r • (u - e), ⟨u - e, ⟨u, hu, e, rfl, rfl⟩, rfl⟩, w, rfl, rfl⟩⟩
private lemma affineEquiv_image_smul_sub_add (E_a : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (e w : EuclideanSpace ℝ (Fin d)) :
    r • (Φ '' E_a - {Φ e}) + {Φ w} = Φ '' (r • (E_a - {e}) + {w}) := by
  have hpt (u) : r • (Φ u - Φ e) + Φ w = Φ (r • (u - e) + w) := by
    rw [← affineEquiv_linear_sub, ← map_smul, affineEquiv_apply_eq Φ (r • (u - e) + w),
      affineEquiv_apply_eq Φ w, map_add]; abel
  ext y; simp only [mem_smul_sub_add_iff, mem_image]
  exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨r • (u - e) + w, ⟨u, hu, rfl⟩, (hpt u).symm⟩,
    by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨Φ u, ⟨u, hu, rfl⟩, hpt u⟩⟩
private lemma affineEquiv_image_add_smul_sub (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (r ℓ : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    {ℓ • Φ.linear y + Φ x} + r • (Φ '' E_s - {Φ x}) = Φ '' ({ℓ • y + x} + r • (E_s - {x})) := by
  rw [add_comm, add_comm {ℓ • y + x}, ← show Φ (ℓ • y + x) = ℓ • Φ.linear y + Φ x by
    rw [affineEquiv_apply_eq, map_add, map_smul, affineEquiv_apply_eq Φ x]; abel]
  exact affineEquiv_image_smul_sub_add Φ E_s r x (ℓ • y + x)
private lemma affineEquiv_image_segment (x y : EuclideanSpace ℝ (Fin d)) :
    Φ '' segment ℝ x y = segment ℝ (Φ x) (Φ y) := Set.ext fun z ↦
  ⟨by rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, (affineEquiv_combo Φ hab).symm⟩,
   by rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, affineEquiv_combo Φ hab⟩⟩
private lemma convexHull_range_affineEquiv {ι : Type*} (g g' : ι → EuclideanSpace ℝ (Fin d))
    (h : ∀ i, g' i = Φ (g i)) : convexHull ℝ (Set.range g') =
      Φ '' convexHull ℝ (Set.range g) := by
  rw [show g' = Φ.toAffineMap ∘ g from funext h, Set.range_comp]
  exact (Φ.toAffineMap.image_convexHull _).symm
section FiniteState
variable [Finite S]
private lemma tracingMap_of_mem_termStates {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {s' : S} (hs' : s' ∈ E.termStates) (e : EuclideanSpace ℝ (Fin d)) :
    tracingMap hQ s' e = 0 := by
  rw [← tracingMap_unique hQ s' (AffineMap.const ℝ _ 0) fun i ↦ by
    rw [AffineMap.const_apply, markovStateVal_of_mem_termStates _ _ hs'], AffineMap.const_apply]
private lemma refStateSimplex_equiv_of_notMem {ι : Type*} (R : ι → MarkovPolicy E) {f f' :
    EvalFn E d} {s : S} (hV : ∀ i, markovStateVal (R i) f' s = Φ (markovStateVal (R i) f s)) :
    refStateSimplex R f' s = Φ '' refStateSimplex R f s := by
  rw [refStateSimplex_def, refStateSimplex_def]; exact convexHull_range_affineEquiv Φ _ _ hV
private lemma refActionSimplex_equiv {ι : Type*} (R : ι → MarkovPolicy E) {f f' : EvalFn E d} {s :
    E.NonTerminal} {a : A} (hQ : ∀ i, markovActionVal (R i) f' s a = Φ (markovActionVal (R i) f s
    a)) : refActionSimplex R f' s a = Φ '' refActionSimplex R f s a := by
  rw [refActionSimplex_def, refActionSimplex_def]; exact convexHull_range_affineEquiv Φ _ _ hQ
private lemma tracingMap_equiv_of_notMem {R : Fin (d + 1) → MarkovPolicy E} {f f' : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f' s a)) {s' : S} (hV : ∀ i,
    markovStateVal (R i) f' s' = Φ (markovStateVal (R i) f s')) (hQa : ∀ i, markovActionVal (R i)
    f' s a = Φ (markovActionVal (R i) f s a)) (e : EuclideanSpace ℝ (Fin d)) :
    tracingMap (f := f') hQ' s' (Φ e) = Φ (tracingMap (f := f) hQ s' e) := by
  let ρ' : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Φ.toAffineMap.comp (tracingMap (f := f) hQ s')).comp Φ.symm.toAffineMap
  rw [← tracingMap_unique hQ' s' ρ' fun i ↦ by
    rw [hQa i, hV i]; change Φ (tracingMap (f := f) hQ s' (Φ.symm (Φ _))) = _
    rw [Φ.symm_apply_apply, tracingMap_markovActionVal]]
  change Φ (tracingMap (f := f) hQ s' (Φ.symm (Φ e))) = _; rw [Φ.symm_apply_apply]
private lemma stateShrinkFactor_equiv {R : Fin (d + 1) → MarkovPolicy E} {f f' : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f' s a))
    (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S)
    (hV : s' ∉ E.termStates → ∀ i, markovStateVal (R i) f' s' = Φ (markovStateVal (R i) f s'))
    (hQa : ∀ i, markovActionVal (R i) f' s a = Φ (markovActionVal (R i) f s a)) :
    stateShrinkFactor (f := f') hQ' (Φ '' E_a) (Φ e) s' =
      stateShrinkFactor (f := f) hQ E_a e s' := by
  rw [stateShrinkFactor_def, stateShrinkFactor_def]; congr 1; ext r
  refine and_congr_right fun _ ↦ ?_; by_cases hs' : s' ∈ E.termStates
  · rw [tracingMap_of_mem_termStates hQ hs' e, tracingMap_of_mem_termStates hQ' hs' (Φ e),
      refStateSimplex_of_mem_termStates R _ hs', refStateSimplex_of_mem_termStates R _ hs']
    simp only [subset_singleton_iff, mem_smul_sub_add_iff, add_zero]; refine ⟨?_, ?_⟩
    · rintro h _ ⟨u, hu, rfl⟩
      have h0 := h (r • (Φ u - Φ e)) ⟨Φ u, mem_image_of_mem Φ hu, rfl⟩
      rw [← affineEquiv_linear_sub, ← map_smul, ← map_zero Φ.linear] at h0
      exact Φ.linear.injective h0
    · rintro h _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [← affineEquiv_linear_sub, ← map_smul, h (r • (v - e)) ⟨v, hv, rfl⟩, map_zero]
  · rw [tracingMap_equiv_of_notMem Φ hQ hQ' (hV hs') hQa e, affineEquiv_image_smul_sub_add,
      refStateSimplex_equiv_of_notMem Φ R (hV hs'), image_subset_image_iff Φ.injective]
private lemma directionalActionSet_equiv (R : Fin (d + 1) → MarkovPolicy E) {f f' : EvalFn E d}
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2))
    (hVs : ∀ j, markovStateVal (R j) f' s.1 = Φ (markovStateVal (R j) f s.1))
    (hQa : ∀ a j, markovActionVal (R j) f' s a = Φ (markovActionVal (R j) f s a)) :
    directionalActionSet R f' s (Φ x) i = directionalActionSet R f s x i := by
  refine Fin.cases (by rw [directionalActionSet_zero, directionalActionSet_zero]) (fun j ↦ ?_) i
  ext a; simp only [directionalActionSet_succ, mem_ofPred_eq, refActionSimplex_equiv Φ R (hQa a),
    hVs j, ← affineEquiv_image_segment Φ, ← image_inter Φ.injective, image_nonempty]
private def AffVQ (R : Fin (d + 1) → MarkovPolicy E) (f f' : EvalFn E d) (s : E.NonTerminal)
    (a : A) : Prop := (∀ j, markovStateVal (R j) f' s.1 = Φ (markovStateVal (R j) f s.1)) ∧
    (∀ j, markovActionVal (R j) f' s a = Φ (markovActionVal (R j) f s a))
section ActionOperatorsEquiv
variable {R : Fin (d + 1) → MarkovPolicy E} {f f' : EvalFn E d} {s : E.NonTerminal} {a : A}
private lemma actionShiftTarget_equiv (i : Fin (d + 2)) (h : AffVQ Φ R f f' s a) :
    actionShiftTarget R f' s a i = Φ (actionShiftTarget R f s a i) := by
  refine Fin.cases ?_ (fun j ↦ by simp [actionShiftTarget_succ, h.1 j]) i
  simp only [actionShiftTarget_zero, h.2, Finset.centroid_def]
  exact (Finset.univ.map_affineCombination (fun j ↦ markovActionVal (R j) f s a)
    (Finset.univ.centroidWeights ℝ) (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ
      Finset.univ_nonempty) Φ.toAffineMap).symm
private lemma actionShiftDir_equiv (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2))
    (h : AffVQ Φ R f f' s a) :
    actionShiftDir R f' s a (Φ x) i = Φ.linear (actionShiftDir R f s a x i) := by
  rw [actionShiftDir_def, actionShiftDir_def, actionShiftTarget_equiv Φ i h,
    affineEquiv_linear_sub]
private lemma actionShrinkFactor_equiv (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) (h : AffVQ Φ R f f' s a) : actionShrinkFactor
      R f' s r_max (Φ '' E_s) (Φ x) a i = actionShrinkFactor R f s r_max E_s x a i := by
  rw [actionShrinkFactor_def, actionShrinkFactor_def]; congr 1; ext r
  refine and_congr_right fun _ ↦ exists_congr fun ℓ ↦ and_congr_right fun _ ↦ ?_
  rw [actionShiftDir_equiv Φ x i h, affineEquiv_image_add_smul_sub,
    refActionSimplex_equiv Φ R h.2, image_subset_image_iff Φ.injective]
private lemma actionShiftDist_equiv (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) (h : AffVQ Φ R f f' s a) : actionShiftDist R
      f' s r_max (Φ '' E_s) (Φ x) a i = actionShiftDist R f s r_max E_s x a i := by
  rw [actionShiftDist_def, actionShiftDist_def]; congr 1; ext ℓ; refine and_congr_right fun _ ↦ ?_
  rw [actionShiftDir_equiv Φ x i h, actionShrinkFactor_equiv Φ r_max E_s x i h,
    affineEquiv_image_add_smul_sub, refActionSimplex_equiv Φ R h.2,
    image_subset_image_iff Φ.injective]
private lemma shrinkActionAspiration_equiv (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) (h : AffVQ Φ R f f' s a) :
    shrinkActionAspiration R f' s r_max (Φ '' E_s) (Φ x) a i =
      Φ '' shrinkActionAspiration R f s r_max E_s x a i := by
  rw [shrinkActionAspiration_def, shrinkActionAspiration_def,
    actionShiftDist_equiv Φ r_max E_s x i h, actionShiftDir_equiv Φ x i h,
    actionShrinkFactor_equiv Φ r_max E_s x i h, affineEquiv_image_add_smul_sub]
end ActionOperatorsEquiv
end FiniteState
end SharedEquivariance
section AffineInvariance
variable {S A M : Type*} {E : Environment S A} {d : ℕ}
variable (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
/-- Trajectory total under `affineTerminalShiftEval Φ.linear (Φ 0) f` transforms by `Φ` from
every non-terminal state. -/
theorem total_affineTerminalShiftEval_of_notMem (f : EvalFn E d) {m : M} {s : S}
    (hs : s ∉ E.termStates) (h : TrajectoryFrom E M m s) :
    h.total (affineTerminalShiftEval Φ.linear (Φ 0) f) = Φ (h.total f) := by
  induction h with
  | terminal hs_t => exact False.elim (hs hs_t)
  | @step _ s₀ hs₀ a _ s' _ rest ih =>
    simp only [TrajectoryFrom.total_step]; by_cases hs' : s'.1 ∈ E.termStates
    · cases rest with
      | terminal ht => rw [TrajectoryFrom.total_terminal _ ht, TrajectoryFrom.total_terminal _ ht,
          add_zero, add_zero, affineTerminalShiftEval_apply_mem _ _ _ _ _ hs',
          affineEquiv_apply_eq Φ (f ⟨s₀, hs₀⟩ a s')]; rfl
      | step _ hs_nt _ _ _ _ _ => exact False.elim (hs_nt hs')
    · rw [affineTerminalShiftEval_apply_notMem _ _ _ _ _ hs', ih hs', affineEquiv_apply_eq Φ
        (_ + _), affineEquiv_apply_eq Φ (rest.total f), map_add, add_assoc]; rfl
theorem stateVal_affineTerminalShiftEval_of_notMem [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (m : M) {s : S} (hs : s ∉ E.termStates) :
    stateVal π (affineTerminalShiftEval Φ.linear (Φ 0) f) m s = Φ (stateVal π f m s) := by
  rw [stateVal_def, pmfExpect_congr_support fun h _ ↦ total_affineTerminalShiftEval_of_notMem Φ
    f hs h, show (fun h : TrajectoryFrom E M m s ↦ Φ (h.total f)) = fun h ↦
    Φ.toAffineMap (h.total f) from rfl, pmfExpect_map_affine, ← stateVal_def]; rfl
theorem actionVal_affineTerminalShiftEval [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionVal π (affineTerminalShiftEval Φ.linear (Φ 0) f) s a m = Φ (actionVal π f s a m) := by
  rw [actionVal_def, actionVal_def, show Φ _ = Φ.toAffineMap (pmfExpect (E.trans s a)
    fun s' ↦ f s a s' + stateVal π f m s'.1) from rfl, ← pmfExpect_map_affine]
  refine pmfExpect_congr_support fun s' _ ↦ ?_; change _ = Φ (f s a s' + stateVal π f m s'.1)
  by_cases hs' : s'.1 ∈ E.termStates
  · rw [affineTerminalShiftEval_apply_mem _ _ _ _ _ hs', stateVal_of_mem_termStates _ _ _ hs',
      stateVal_of_mem_termStates _ _ _ hs', add_zero, add_zero,
      affineEquiv_apply_eq Φ (f s a s')]; rfl
  · rw [affineTerminalShiftEval_apply_notMem _ _ _ _ _ hs',
      stateVal_affineTerminalShiftEval_of_notMem Φ π f m hs', affineEquiv_apply_eq Φ (_ + _),
      affineEquiv_apply_eq Φ (stateVal π f m s'.1), map_add, add_assoc]; rfl
theorem markovStateVal_affineTerminalShiftEval_of_notMem [Finite S] [Finite A]
    (π : MarkovPolicy E) (f : EvalFn E d) {s : S} (hs : s ∉ E.termStates) :
    markovStateVal π (affineTerminalShiftEval Φ.linear (Φ 0) f) s =
      Φ (markovStateVal π f s) := by
  rw [markovStateVal_def, markovStateVal_def]
  exact stateVal_affineTerminalShiftEval_of_notMem Φ π.toMemoryPolicy f () hs
theorem markovActionVal_affineTerminalShiftEval [Finite S] [Finite A] (π : MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) : markovActionVal π
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s a = Φ (markovActionVal π f s a) := by
  rw [markovActionVal_def, markovActionVal_def]
  exact actionVal_affineTerminalShiftEval Φ π.toMemoryPolicy f s a ()
theorem pureStateVal_affineTerminalShiftEval_of_notMem [Finite S] [Finite A]
    (π : PureMarkovPolicy E) (f : EvalFn E d) {s : S} (hs : s ∉ E.termStates) : pureStateVal π
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s = Φ (pureStateVal π f s) := by
  rw [pureStateVal_def, pureStateVal_def]
  exact markovStateVal_affineTerminalShiftEval_of_notMem Φ π.toMarkovPolicy f hs
theorem pureActionVal_affineTerminalShiftEval [Finite S] [Finite A] (π : PureMarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) : pureActionVal π
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s a = Φ (pureActionVal π f s a) := by
  rw [pureActionVal_def, pureActionVal_def]
  exact markovActionVal_affineTerminalShiftEval Φ π.toMarkovPolicy f s a
theorem fulfillsAspiration_affineTerminalShiftEval_iff [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (hs₀ : E.initState ∉ E.termStates) (E₀ : Set
    (EuclideanSpace ℝ (Fin d))) : FulfillsAspiration π (affineTerminalShiftEval Φ.linear (Φ 0)
      f) (Φ '' E₀) ↔ FulfillsAspiration π f E₀ := by
  rw [fulfillsAspiration_iff, fulfillsAspiration_iff,
    stateVal_affineTerminalShiftEval_of_notMem Φ π f π.initMem hs₀, Φ.injective.mem_set_image]
theorem stateFeasibilitySet_affineTerminalShiftEval_of_notMem [Finite S] [Finite A]
    (f : EvalFn E d) {s : S} (hs : s ∉ E.termStates) : stateFeasibilitySet E
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s = Φ '' stateFeasibilitySet E f s := by
  ext v; simp only [mem_stateFeasibilitySet_iff, mem_image,
    stateVal_affineTerminalShiftEval_of_notMem Φ _ f _ hs]
  exact ⟨fun ⟨k, π, m, hv⟩ ↦ ⟨_, ⟨k, π, m, rfl⟩, hv⟩, fun ⟨_, ⟨k, π, m, rfl⟩, hv⟩ ↦ ⟨k, π, m, hv⟩⟩
theorem actionFeasibilitySet_affineTerminalShiftEval [Finite S] [Finite A] (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : actionFeasibilitySet E
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s a = Φ '' actionFeasibilitySet E f s a := by
  ext q; simp only [mem_actionFeasibilitySet_iff, mem_image,
    actionVal_affineTerminalShiftEval Φ _ f s a _]
  exact ⟨fun ⟨k, π, m, hq⟩ ↦ ⟨_, ⟨k, π, m, rfl⟩, hq⟩, fun ⟨_, ⟨k, π, m, rfl⟩, hq⟩ ↦ ⟨k, π, m, hq⟩⟩
private lemma affV [Finite S] [Finite A] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) {s :
    S} (hs : s ∉ E.termStates) (j : Fin (d + 1)) : markovStateVal (R j) (affineTerminalShiftEval
    Φ.linear (Φ 0) f) s = Φ (markovStateVal (R j) f s) :=
  markovStateVal_affineTerminalShiftEval_of_notMem Φ (R j) f hs
private lemma affQ [Finite S] [Finite A] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) (s :
    E.NonTerminal) (a : A) (j : Fin (d + 1)) : markovActionVal (R j) (affineTerminalShiftEval
    Φ.linear (Φ 0) f) s a = Φ (markovActionVal (R j) f s a) :=
  markovActionVal_affineTerminalShiftEval Φ (R j) f s a
private lemma affVQ [Finite S] [Finite A] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) (s :
    E.NonTerminal) (a : A) : AffVQ Φ R f (affineTerminalShiftEval Φ.linear (Φ 0) f) s a :=
  ⟨affV Φ R f s.2, affQ Φ R f s a⟩
theorem refStateSimplex_affineTerminalShiftEval_of_notMem [Finite S] [Finite A] {ι : Type*} (R :
    ι → MarkovPolicy E) (f : EvalFn E d) {s : S} (hs : s ∉ E.termStates) : refStateSimplex R
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s = Φ '' refStateSimplex R f s :=
  refStateSimplex_equiv_of_notMem Φ R fun i ↦
    markovStateVal_affineTerminalShiftEval_of_notMem Φ (R i) f hs
theorem refActionSimplex_affineTerminalShiftEval [Finite S] [Finite A] {ι : Type*} (R : ι →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) : refActionSimplex R
      (affineTerminalShiftEval Φ.linear (Φ 0) f) s a = Φ '' refActionSimplex R f s a :=
  refActionSimplex_equiv Φ R fun i ↦ markovActionVal_affineTerminalShiftEval Φ (R i) f s a
theorem isNondegenerateRefTuple_affineTerminalShiftEval_iff [Finite S] [Finite A]
    (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) : IsNondegenerateRefTuple R
      (affineTerminalShiftEval Φ.linear (Φ 0) f) ↔ IsNondegenerateRefTuple R f := by
  rw [isNondegenerateRefTuple_iff, isNondegenerateRefTuple_iff]; refine and_congr
    (forall_congr' fun s ↦ by simp_rw [affV Φ R f s.2]; exact Φ.affineIndependent_iff)
    (forall₃_congr fun s a _ ↦ by simp_rw [affQ Φ R f s a]; exact Φ.affineIndependent_iff)
theorem tracingMap_affineTerminalShiftEval_of_notMem [Finite S] [Finite A] {R : Fin (d + 1) →
    MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun
    i ↦ markovActionVal (R i) f s a)) (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i)
    (affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f) s a)) {s' : S} (hs' : s' ∉
    E.termStates) (e : EuclideanSpace ℝ (Fin d)) : tracingMap (f := affineTerminalShiftEval
    Φ.linear.toLinearMap (Φ 0) f) hQ' s' (Φ e) = Φ (tracingMap (f := f) hQ s' e) :=
  tracingMap_equiv_of_notMem Φ (f' := affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f)
    hQ hQ' (affV Φ R f hs') (affQ Φ R f s a) e
theorem stateShrinkFactor_affineTerminalShiftEval [Finite S] [Finite A] {R : Fin (d + 1) →
    MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun
    i ↦ markovActionVal (R i) f s a)) (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i)
    (affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f) s a)) (E_a : Set (EuclideanSpace ℝ
    (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (s' : S) : stateShrinkFactor (f :=
    affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f) hQ' (Φ '' E_a) (Φ e) s' =
      stateShrinkFactor (f := f) hQ E_a e s' := stateShrinkFactor_equiv Φ (f' :=
    affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f) hQ hQ' E_a e s'
    (fun hs' ↦ affV Φ R f hs') (affQ Φ R f s a)
theorem shrinkStateAspiration_affineTerminalShiftEval_of_notMem [Finite S] [Finite A] {R :
    Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A} (hQ :
    AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (hQ' : AffineIndependent ℝ (fun i ↦
    markovActionVal (R i) (affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0) f) s a)) (E_a :
    Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) {s' : S} (hs' : s' ∉
    E.termStates) : shrinkStateAspiration (f := affineTerminalShiftEval Φ.linear.toLinearMap (Φ 0)
    f) hQ' (Φ '' E_a) (Φ e) s' = Φ '' shrinkStateAspiration (f := f) hQ E_a e s' := by
  rw [shrinkStateAspiration_def hQ', shrinkStateAspiration_def hQ,
    stateShrinkFactor_affineTerminalShiftEval Φ hQ hQ' E_a e s',
    tracingMap_affineTerminalShiftEval_of_notMem Φ hQ hQ' hs' e, affineEquiv_image_smul_sub_add]
theorem directionalActionSet_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i :
    Fin (d + 2)) : directionalActionSet R (affineTerminalShiftEval Φ.linear (Φ 0) f) s (Φ x) i =
      directionalActionSet R f s x i :=
  directionalActionSet_equiv Φ R s x i (affV Φ R f s.2) (fun a ↦ affQ Φ R f s a)
theorem actionShiftTarget_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) (i : Fin (d + 2)) :
    actionShiftTarget R (affineTerminalShiftEval Φ.linear (Φ 0) f) s a i =
      Φ (actionShiftTarget R f s a i) := actionShiftTarget_equiv Φ i (affVQ Φ R f s a)
theorem actionShiftDir_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 2)) : actionShiftDir R (affineTerminalShiftEval Φ.linear (Φ 0) f) s a (Φ x) i =
      Φ.linear (actionShiftDir R f s a x i) := actionShiftDir_equiv Φ x i (affVQ Φ R f s a)
theorem actionShrinkFactor_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ
    (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : actionShrinkFactor R
    (affineTerminalShiftEval Φ.linear (Φ 0) f) s r_max (Φ '' E_s) (Φ x) a i = actionShrinkFactor R
    f s r_max E_s x a i := actionShrinkFactor_equiv Φ r_max E_s x i (affVQ Φ R f s a)
theorem actionShiftDist_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ
    (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : actionShiftDist R
    (affineTerminalShiftEval Φ.linear (Φ 0) f) s r_max (Φ '' E_s) (Φ x) a i = actionShiftDist R f
    s r_max E_s x a i := actionShiftDist_equiv Φ r_max E_s x i (affVQ Φ R f s a)
theorem shrinkActionAspiration_affineTerminalShiftEval [Finite S] [Finite A] (R : Fin (d + 1) →
    MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ
    (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : shrinkActionAspiration R
    (affineTerminalShiftEval Φ.linear (Φ 0) f) s r_max (Φ '' E_s) (Φ x) a i = Φ ''
    shrinkActionAspiration R f s r_max E_s x a i :=
  shrinkActionAspiration_equiv Φ r_max E_s x i (affVQ Φ R f s a)
theorem candidate_mixture_feasible_affineTerminalShiftEval_iff [Finite S] [Finite A] (R :
    Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set
    (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (cand : Fin (d + 2) → A) (p : PMF
    (Fin (d + 2))) : pmfSetExpect p (fun i ↦ shrinkActionAspiration R (affineTerminalShiftEval
    Φ.linear (Φ 0) f) s r_max (Φ '' E_s) (Φ x) (cand i) i) ⊆ Φ '' E_s ↔ pmfSetExpect p (fun i ↦
    shrinkActionAspiration R f s r_max E_s x (cand i) i) ⊆ E_s := by
  simp_rw [shrinkActionAspiration_affineTerminalShiftEval Φ]
  change pmfSetExpect p (fun i ↦ Φ.toAffineMap '' _) ⊆ Φ.toAffineMap '' E_s ↔ _
  rw [pmfSetExpect_image_affine]; exact image_subset_image_iff Φ.injective
end AffineInvariance
section LinearInvariance
variable {S A M : Type*} {E : Environment S A} {d : ℕ}
variable (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
theorem total_linearEval (f : EvalFn E d) {m : M} {s : S} (h : TrajectoryFrom E M m s) :
    h.total (linearEval T.toLinearMap f) = T (h.total f) := by
  induction h with | terminal _ => simp | step _ _ _ _ _ _ _ ih => simp [ih]
theorem stateVal_linearEval [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d) (m : M)
    (s : S) : stateVal π (linearEval T.toLinearMap f) m s = T (stateVal π f m s) := by
  rw [stateVal_def, pmfExpect_congr_support fun h _ ↦ total_linearEval T f h,
    pmfExpect_map_linearEquiv, ← stateVal_def]
theorem actionVal_linearEval [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) : actionVal π (linearEval T.toLinearMap f) s a m =
      T (actionVal π f s a m) := by
  rw [actionVal_def, actionVal_def, ← pmfExpect_map_linearEquiv (E.trans s a) T]
  exact pmfExpect_congr_support fun s' _ ↦ by
    rw [linearEval_apply, stateVal_linearEval, map_add]; rfl
theorem markovStateVal_linearEval [Finite S] (π : MarkovPolicy E) (f : EvalFn E d) (s : S) :
    markovStateVal π (linearEval T.toLinearMap f) s = T (markovStateVal π f s) := by
  rw [markovStateVal_def, markovStateVal_def]; exact stateVal_linearEval T π.toMemoryPolicy f () s
theorem markovActionVal_linearEval [Finite S] (π : MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : markovActionVal π (linearEval T.toLinearMap f) s a =
      T (markovActionVal π f s a) := by
  rw [markovActionVal_def, markovActionVal_def]; exact actionVal_linearEval T _ f s a ()
theorem pureStateVal_linearEval [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d) (s : S) :
    pureStateVal π (linearEval T.toLinearMap f) s = T (pureStateVal π f s) := by
  rw [pureStateVal_def, pureStateVal_def]; exact markovStateVal_linearEval T π.toMarkovPolicy f s
theorem pureActionVal_linearEval [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : pureActionVal π (linearEval T.toLinearMap f) s a =
      T (pureActionVal π f s a) := by
  rw [pureActionVal_def, pureActionVal_def]; exact markovActionVal_linearEval T _ f s a
theorem fulfillsAspiration_linearEval_iff [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) : FulfillsAspiration π (linearEval T.toLinearMap f)
      (T '' E₀) ↔ FulfillsAspiration π f E₀ := by
  rw [fulfillsAspiration_iff, fulfillsAspiration_iff, stateVal_linearEval,
    T.injective.mem_set_image]
theorem stateFeasibilitySet_linearEval [Finite S] (f : EvalFn E d) (s : S) :
    stateFeasibilitySet E (linearEval T.toLinearMap f) s = T '' stateFeasibilitySet E f s := by
  ext v; simp only [mem_stateFeasibilitySet_iff, mem_image, stateVal_linearEval T _ f _ s]
  exact ⟨fun ⟨k, π, m, hv⟩ ↦ ⟨_, ⟨k, π, m, rfl⟩, hv⟩, fun ⟨_, ⟨k, π, m, rfl⟩, hv⟩ ↦ ⟨k, π, m, hv⟩⟩
theorem actionFeasibilitySet_linearEval [Finite S] (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E (linearEval T.toLinearMap f) s a =
      T '' actionFeasibilitySet E f s a := by
  ext q; simp only [mem_actionFeasibilitySet_iff, mem_image, actionVal_linearEval T _ f s a _]
  exact ⟨fun ⟨k, π, m, hq⟩ ↦ ⟨_, ⟨k, π, m, rfl⟩, hq⟩, fun ⟨_, ⟨k, π, m, rfl⟩, hq⟩ ↦ ⟨k, π, m, hq⟩⟩
private lemma linV [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d) (s : S)
    (j : Fin (d + 1)) : markovStateVal (R j) (linearEval T.toLinearMap f) s =
      T.toAffineEquiv (markovStateVal (R j) f s) := markovStateVal_linearEval T (R j) f s
private lemma linQ [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (j : Fin (d + 1)) : markovActionVal (R j)
      (linearEval T.toLinearMap f) s a = T.toAffineEquiv (markovActionVal (R j) f s a) :=
  markovActionVal_linearEval T (R j) f s a
private lemma linVQ [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : AffVQ T.toAffineEquiv R f (linearEval T.toLinearMap f) s a :=
  ⟨linV T R f s.1, linQ T R f s a⟩
theorem refStateSimplex_linearEval [Finite S] {ι : Type*} (R : ι → MarkovPolicy E)
    (f : EvalFn E d) (s : S) :
    refStateSimplex R (linearEval T.toLinearMap f) s = T '' refStateSimplex R f s :=
  refStateSimplex_equiv_of_notMem T.toAffineEquiv R fun i ↦ markovStateVal_linearEval T (R i) f s
theorem refActionSimplex_linearEval [Finite S] {ι : Type*} (R : ι → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    refActionSimplex R (linearEval T.toLinearMap f) s a = T '' refActionSimplex R f s a :=
  refActionSimplex_equiv T.toAffineEquiv R fun i ↦ markovActionVal_linearEval T (R i) f s a
theorem isNondegenerateRefTuple_linearEval_iff [Finite S] (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) : IsNondegenerateRefTuple R (linearEval T.toLinearMap f) ↔
      IsNondegenerateRefTuple R f := by
  rw [isNondegenerateRefTuple_iff, isNondegenerateRefTuple_iff]
  refine and_congr (forall_congr' fun s ↦ ?_) (forall₃_congr fun s a _ ↦ ?_)
  · simp_rw [linV T R f s.1]; exact T.toAffineEquiv.affineIndependent_iff
  · simp_rw [linQ T R f s a]; exact T.toAffineEquiv.affineIndependent_iff
theorem tracingMap_linearEval [Finite S] {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) (linearEval T.toLinearMap f) s a))
    (s' : S) (e : EuclideanSpace ℝ (Fin d)) : tracingMap (f := linearEval T.toLinearMap f) hQ' s'
      (T e) = T (tracingMap (f := f) hQ s' e) :=
  tracingMap_equiv_of_notMem T.toAffineEquiv hQ hQ' (linV T R f s') (linQ T R f s a) e
theorem stateShrinkFactor_linearEval [Finite S] {R : Fin (d + 1) → MarkovPolicy E} {f :
    EvalFn E d} {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal
    (R i) f s a)) (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) (linearEval
    T.toLinearMap f) s a)) (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d))
    (s' : S) : stateShrinkFactor (f := linearEval T.toLinearMap f) hQ' (T '' E_a) (T e) s' =
      stateShrinkFactor (f := f) hQ E_a e s' :=
  stateShrinkFactor_equiv T.toAffineEquiv hQ hQ' E_a e s' (fun _ ↦ linV T R f s') (linQ T R f s a)
theorem shrinkStateAspiration_linearEval [Finite S] {R : Fin (d + 1) → MarkovPolicy E} {f :
    EvalFn E d} {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal
    (R i) f s a)) (hQ' : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) (linearEval
    T.toLinearMap f) s a)) (E_a : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d))
    (s' : S) : shrinkStateAspiration (f := linearEval T.toLinearMap f) hQ' (T '' E_a) (T e) s' =
      T '' shrinkStateAspiration (f := f) hQ E_a e s' := by
  rw [shrinkStateAspiration_def hQ', shrinkStateAspiration_def hQ,
    stateShrinkFactor_linearEval T hQ hQ' E_a e s', tracingMap_linearEval T hQ hQ' s' e]
  exact affineEquiv_image_smul_sub_add T.toAffineEquiv E_a _ e _
theorem directionalActionSet_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f :
    EvalFn E d) (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    directionalActionSet R (linearEval T.toLinearMap f) s (T x) i =
      directionalActionSet R f s x i :=
  directionalActionSet_equiv T.toAffineEquiv R s x i (linV T R f s.1) (linQ T R f s)
theorem actionShiftTarget_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) (i : Fin (d + 2)) :
    actionShiftTarget R (linearEval T.toLinearMap f) s a i = T (actionShiftTarget R f s a i) :=
  actionShiftTarget_equiv T.toAffineEquiv i (linVQ T R f s a)
theorem actionShiftDir_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    actionShiftDir R (linearEval T.toLinearMap f) s a (T x) i =
      T (actionShiftDir R f s a x i) := by
  rw [actionShiftDir_def, actionShiftDir_def, actionShiftTarget_linearEval T, map_sub]
theorem actionShrinkFactor_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f :
    EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d))) (x :
    EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : actionShrinkFactor R (linearEval
    T.toLinearMap f) s r_max (T '' E_s) (T x) a i = actionShrinkFactor R f s r_max E_s x a i :=
  actionShrinkFactor_equiv T.toAffineEquiv r_max E_s x i (linVQ T R f s a)
theorem actionShiftDist_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ
    (Fin d)) (a : A) (i : Fin (d + 2)) : actionShiftDist R (linearEval T.toLinearMap f) s r_max
      (T '' E_s) (T x) a i = actionShiftDist R f s r_max E_s x a i :=
  actionShiftDist_equiv T.toAffineEquiv r_max E_s x i (linVQ T R f s a)
theorem shrinkActionAspiration_linearEval [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f :
    EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d))) (x :
    EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : shrinkActionAspiration R (linearEval
    T.toLinearMap f) s r_max (T '' E_s) (T x) a i =
      T '' shrinkActionAspiration R f s r_max E_s x a i :=
  shrinkActionAspiration_equiv T.toAffineEquiv r_max E_s x i (linVQ T R f s a)
theorem candidate_mixture_feasible_linearEval_iff [Finite S] (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (cand : Fin (d + 2) → A) (p : PMF (Fin (d + 2))) :
    pmfSetExpect p (fun i ↦ shrinkActionAspiration R (linearEval T.toLinearMap f) s r_max
        (T '' E_s) (T x) (cand i) i) ⊆ T '' E_s ↔
      pmfSetExpect p (fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i) i) ⊆ E_s := by
  simp_rw [shrinkActionAspiration_linearEval T]
  change pmfSetExpect p (fun i ↦ T.toLinearMap '' _) ⊆ T.toLinearMap '' E_s ↔ _
  rw [pmfSetExpect_image_linear]; exact image_subset_image_iff T.injective
end LinearInvariance
section OrthogonalInvariance
variable {S A M : Type*} {E : Environment S A} {d : ℕ}
variable (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
/-- Myopic Hausdorff distance criterion is invariant under orthogonal transformations
(`MAIN.tex` lines 849, 933). -/
theorem aspirationHausdorffDist_linearIsometryEquiv (E_a E_s : Set (EuclideanSpace ℝ (Fin d))) :
    aspirationHausdorffDist (U '' E_a) (U '' E_s) = aspirationHausdorffDist E_a E_s := by
  rw [aspirationHausdorffDist_def, aspirationHausdorffDist_def]
  exact Metric.hausdorffDist_image U.isometry
theorem stateSecondMoment_linearEval_linearIsometryEquiv [Finite S] (π : MemoryPolicy E M)
    (f : EvalFn E d) (m : M) (s : S) : stateSecondMoment π (linearEval U.toLinearMap f) m s =
      stateSecondMoment π f m s := by
  rw [stateSecondMoment_def, stateSecondMoment_def]; refine pmfExpect_congr_support fun h _ ↦ ?_
  rw [total_linearEval U.toLinearEquiv f h, show U.toLinearEquiv _ = U _ from rfl, U.norm_map]
theorem actionSecondMoment_linearEval_linearIsometryEquiv [Finite S] (π : MemoryPolicy E M)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionSecondMoment π (linearEval U.toLinearMap f) s a m = actionSecondMoment π f s a m := by
  rw [actionSecondMoment_def, actionSecondMoment_def]
  refine pmfExpect_congr_support fun s' _ ↦ pmfExpect_congr_support fun h _ ↦ ?_
  rw [linearEval_apply, total_linearEval U.toLinearEquiv f h, show U.toLinearMap (f s a s') +
    U.toLinearEquiv (h.total f) = U (f s a s' + h.total f) from (map_add U _ _).symm, U.norm_map]
/-- Total Euclidean variance is invariant under orthogonal reparameterizations (`MAIN.tex` line
933). -/
theorem actionTotalVariance_linearEval_linearIsometryEquiv [Finite S] (π : MemoryPolicy E M)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionTotalVariance π (linearEval U.toLinearMap f) s a m = actionTotalVariance π f s a m := by
  rw [actionTotalVariance_def, actionTotalVariance_def]
  refine pmfExpect_congr_support fun s' _ ↦ pmfExpect_congr_support fun h _ ↦ ?_
  change ‖U (f s a s') + h.total (linearEval U.toLinearEquiv.toLinearMap f) -
    actionVal π (linearEval U.toLinearEquiv.toLinearMap f) s a m‖ ^ 2 = _
  rw [total_linearEval U.toLinearEquiv f h, actionVal_linearEval U.toLinearEquiv π f s a m,
    show U.toLinearEquiv _ = U _ from rfl, show U.toLinearEquiv _ = U _ from rfl, ← map_add,
    ← map_sub, U.norm_map]
/-- Cosine score is invariant under orthogonal transformations (`MAIN.tex` line 933). -/
@[simp] theorem cosineScore_linearIsometryEquiv (y z : EuclideanSpace ℝ (Fin d)) :
    cosineScore (U y) (U z) = cosineScore y z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [cosineScore_of_ne_zero _ (fun h ↦ hz (U.injective (h.trans (map_zero U).symm))),
      cosineScore_of_ne_zero _ hz, U.inner_map_map, U.norm_map]
/-- Equation (11) greedy backwards-induction reference-policy optimality predicate (`MAIN.tex`
lines 545–548): at every non-terminal state $s$, $\pi(s)$ maximizes `cosineScore y z(s, a)` where
$z(s, a) = Q^\pi(s, a) - \frac{\ell(s)}{\rho(s) + \ell(s)} x$. -/
def IsEq11GreedyPolicy [Finite S] (E : Environment S A) (f : EvalFn E d)
    (y x : EuclideanSpace ℝ (Fin d)) (π : PureMarkovPolicy E) : Prop :=
  ∀ (s : E.NonTerminal) (a : A),
    cosineScore y (pureActionVal π f s a - stepOffsetFactor E s.1 • x) ≤
      cosineScore y (pureActionVal π f s (π s) - stepOffsetFactor E s.1 • x)
theorem isEq11GreedyPolicy_def [Finite S] (E : Environment S A) (f : EvalFn E d) (y x :
    EuclideanSpace ℝ (Fin d)) (π : PureMarkovPolicy E) : IsEq11GreedyPolicy E f y x π =
      (∀ (s : E.NonTerminal) (a : A), cosineScore y (pureActionVal π f s a -
        stepOffsetFactor E s.1 • x) ≤ cosineScore y (pureActionVal π f s (π s) -
        stepOffsetFactor E s.1 • x)) := by rfl
theorem isEq11GreedyPolicy_iff [Finite S] (E : Environment S A) (f : EvalFn E d) (y x :
    EuclideanSpace ℝ (Fin d)) (π : PureMarkovPolicy E) : IsEq11GreedyPolicy E f y x π ↔
      ∀ (s : E.NonTerminal) (a : A), cosineScore y (pureActionVal π f s a -
        stepOffsetFactor E s.1 • x) ≤ cosineScore y (pureActionVal π f s (π s) -
        stepOffsetFactor E s.1 • x) := by rfl
/-- Equation (11) greedy directional policy selection is invariant under orthogonal
reparameterizations (`MAIN.tex` line 933). -/
theorem isEq11GreedyPolicy_linearIsometryEquiv_iff [Finite S] (E : Environment S A) (f :
    EvalFn E d) (y x : EuclideanSpace ℝ (Fin d)) (π : PureMarkovPolicy E) : IsEq11GreedyPolicy E
      (linearEval U.toLinearMap f) (U y) (U x) π ↔ IsEq11GreedyPolicy E f y x π := by
  rw [isEq11GreedyPolicy_iff E, isEq11GreedyPolicy_iff E]
  simp only [pureActionVal_linearEval, show ∀ z, U.toLinearEquiv z = U z from fun _ ↦ rfl,
    ← map_smul, ← map_sub, cosineScore_linearIsometryEquiv]
end OrthogonalInvariance
section NonOrthogonalCounterexamples
/-- Canonical embedding of `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp] theorem vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := by rfl
@[simp] theorem vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := by rfl
private lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, vec2]; ring
private lemma vec2_norm_eq {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖vec2 a b‖ = r := by rw [← sq_eq_sq₀ (norm_nonneg _) hr, vec2_norm_sq, h]
private lemma vec2_inner (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vec2]; ring
/-- Invertible diagonal linear transformation $\mathrm{diag}(2, 1)$ on $\mathbb{R}^2$. -/
noncomputable def diag21 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := vec2 (2 * v.ofLp 0) (v.ofLp 1); invFun v := vec2 (2⁻¹ * v.ofLp 0) (v.ofLp 1)
  map_add' u v := by ext i; fin_cases i <;> simp [vec2]; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [vec2]; ring
  left_inv v := by ext i; fin_cases i <;> simp [vec2]
  right_inv v := by ext i; fin_cases i <;> simp [vec2]
@[simp] theorem diag21_apply (x y : ℝ) : diag21 (vec2 x y) = vec2 (2 * x) y := by
  ext i; fin_cases i <;> simp [diag21, vec2]
private noncomputable def varCounterPMF : PMF {u : Fin 3 // u ≠ 0} :=
  PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹) (by
    rw [show (Finset.univ : Finset {u : Fin 3 // u ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by
      decide, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [ENNReal.inv_two_add_inv_two])
/-- One-step 3-state MDP with symmetric equiprobable terminal states `1` and `2`. -/
noncomputable def varCounterEnv : Environment (Fin 3) (Fin 2) where
  initState := 0; termStates := {1, 2}; termStates_nonempty := ⟨1, by simp⟩
  trans _ _ := varCounterPMF
  acyclic := acyclic_fin_of_lt 3 {1, 2} 0 (fun _ _ ↦ varCounterPMF) fun u hu _ v hv _ ↦ by
    fin_cases u; exacts [lt_of_le_of_ne (Fin.zero_le v) hv.symm,
      False.elim (hu (by simp)), False.elim (hu (by simp))]
@[simp] theorem varCounterEnv_initState : varCounterEnv.initState = 0 := by rfl
@[simp] theorem varCounterEnv_termStates : varCounterEnv.termStates = {1, 2} := by rfl
/-- Non-orthogonal counterexample for total variance (`MAIN.tex` line 933): under `diag(2, 1)`,
both `actionTotalVariance` changes value (`1 ↦ 4`) and the variance-minimizing preference between
actions `0` and `1` reverses (`1 < 9/4` vs `9/4 < 4`). -/
theorem exists_actionTotalVariance_not_linearEquiv_invariant :
    let f : EvalFn varCounterEnv 2 := fun _ a s' ↦
      if a = 0 then (if s'.1 = 1 then vec2 1 0 else vec2 (-1) 0)
      else (if s'.1 = 1 then vec2 0 (3 / 2) else vec2 0 (-3 / 2))
    let π : MemoryPolicy varCounterEnv (Fin 2) :=
      { initMem := 0, act := fun _ _ ↦ PMF.pure (0, 1) }
    let s₀ : varCounterEnv.NonTerminal := ⟨0, by simp⟩
    actionTotalVariance π f s₀ 0 0 = 1 ∧ actionTotalVariance π f s₀ 1 0 = 9 / 4 ∧
      actionTotalVariance π (linearEval diag21.toLinearMap f) s₀ 0 0 = 4 ∧
      actionTotalVariance π (linearEval diag21.toLinearMap f) s₀ 1 0 = 9 / 4 ∧
      actionTotalVariance π f s₀ 0 0 < actionTotalVariance π f s₀ 1 0 ∧
      actionTotalVariance π (linearEval diag21.toLinearMap f) s₀ 1 0 <
        actionTotalVariance π (linearEval diag21.toLinearMap f) s₀ 0 0 := by
  intro f π s₀
  have huniv : (Finset.univ : Finset varCounterEnv.NonInitial) = {⟨1, by simp⟩, ⟨2, by simp⟩} :=
    by ext ⟨v, hv⟩; fin_cases v <;> simp at hv ⊢
  have htr (a : Fin 2) (x : varCounterEnv.NonInitial) :
      (varCounterEnv.trans s₀ a x).toReal = 2⁻¹ := by
    change (varCounterPMF ⟨x.1, by simpa using x.2⟩).toReal = 2⁻¹
    rw [varCounterPMF, PMF.ofFintype_apply]; simp
  have hsym (g : EvalFn varCounterEnv 2) (a : Fin 2) (x y : ℝ)
      (h1 : g s₀ a ⟨1, by simp⟩ = vec2 x y) (h2 : g s₀ a ⟨2, by simp⟩ = vec2 (-x) (-y)) :
      actionTotalVariance π g s₀ a 0 = x ^ 2 + y ^ 2 := by
    have hneg : g s₀ a ⟨2, by simp⟩ = -(g s₀ a ⟨1, by simp⟩) := by
      rw [h1, h2]; ext i; fin_cases i <;> simp [vec2]
    have hmean : actionVal π g s₀ a 0 = 0 := by
      rw [actionVal_def, pmfExpect_apply_fintype, huniv, Finset.sum_insert (by simp),
        Finset.sum_singleton, stateVal_of_mem_termStates π g 0 (by simp),
        stateVal_of_mem_termStates π g 0 (by simp)]; simp [htr, hneg]
    rw [actionTotalVariance_def, hmean, pmfExpect_apply_fintype, huniv, Finset.sum_insert
        (by simp), Finset.sum_singleton,
      trajPMF_of_mem_termStates π 0 (by simp : (1 : Fin 3) ∈ _),
      trajPMF_of_mem_termStates π 0 (by simp : (2 : Fin 3) ∈ _), pmfExpect_pure, pmfExpect_pure,
      TrajectoryFrom.total_terminal _ (by simp), TrajectoryFrom.total_terminal _ (by simp),
      add_zero, add_zero, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, htr, htr, hneg, norm_neg,
      h1, vec2_norm_sq]; ring
  have h0 := hsym f 0 1 0 rfl (by ext i; fin_cases i <;> simp [f])
  have h1 := hsym f 1 0 (3 / 2) rfl (by ext i; fin_cases i <;> simp [f, neg_div])
  have h0' := hsym (linearEval diag21.toLinearMap f) 0 (2 * 1) 0 (by simp [f])
    (by ext i; fin_cases i <;> simp [f])
  have h1' := hsym (linearEval diag21.toLinearMap f) 1 (2 * 0) (3 / 2) (by simp [f])
    (by ext i; fin_cases i <;> simp [f, neg_div])
  norm_num at h0 h1 h0' h1'; exact ⟨h0, h1, h0', h1', by linarith, by linarith⟩
/-- Non-orthogonal counterexample for Equation (11) cosine maximization (`MAIN.tex` line 933):
`diag(2, 1)` reverses the strict ordering of `cosineScore y z₁` and `cosineScore y z₂`. -/
theorem cosineScore_not_linearEquiv_invariant :
    let y := vec2 2 3; let z₁ := vec2 1 0; let z₂ := vec2 0 1
    cosineScore y z₁ < cosineScore y z₂ ∧
      cosineScore (diag21 y) (diag21 z₂) < cosineScore (diag21 y) (diag21 z₁) := by
  dsimp only; rw [show diag21 (vec2 0 1) = vec2 0 1 by simp, show diag21 (vec2 1 0) = vec2 2 0
    by simp, cosineScore_of_ne_zero _ (fun h ↦ by simpa using congrArg (fun v ↦ v.ofLp 0) h),
    cosineScore_of_ne_zero _ (fun h ↦ by simpa using congrArg (fun v ↦ v.ofLp 1) h),
    cosineScore_of_ne_zero _ (fun h ↦ by simpa using congrArg (fun v ↦ v.ofLp 1) h),
    cosineScore_of_ne_zero _ (fun h ↦ by simpa using congrArg (fun v ↦ v.ofLp 0) h)]
  simp only [diag21_apply, vec2_inner, mul_zero, mul_one]
  rw [vec2_norm_eq (r := 1) zero_le_one (by norm_num), vec2_norm_eq (r := 1) zero_le_one
    (by norm_num), vec2_norm_eq (r := 2) (by norm_num) (by norm_num)]; constructor <;> norm_num
/-- Deterministic 2-state, 2-action MDP transitioning unconditionally from `0` to terminal `1`. -/
noncomputable def detTwoActionEnv : Environment (Fin 2) (Fin 2) where
  initState := 0; termStates := {1}; termStates_nonempty := ⟨1, rfl⟩
  trans _ _ := PMF.pure ⟨1, by decide⟩
  acyclic := acyclic_fin_of_lt 2 {1} 0 (fun _ _ ↦ PMF.pure ⟨1, by decide⟩) fun u hu _ v hv _ ↦ by
    fin_cases u; exacts [lt_of_le_of_ne (Fin.zero_le v) hv.symm, False.elim (hu (by simp))]
@[simp] theorem detTwoActionEnv_initState : detTwoActionEnv.initState = 0 := by rfl
@[simp] theorem detTwoActionEnv_termStates : detTwoActionEnv.termStates = {1} := by rfl
/-- Non-orthogonal counterexample at the policy level: under `diag(2, 1)`, the unique Eq. (11)
greedy policy flips from action `1` to action `0`. -/
theorem isEq11GreedyPolicy_not_linearEquiv_invariant :
    let f : EvalFn detTwoActionEnv 2 := fun _ a _ ↦ if a = 0 then vec2 1 0 else vec2 0 1
    let y := vec2 2 3; let π₁ : PureMarkovPolicy detTwoActionEnv := fun _ ↦ 1
    let π₀ : PureMarkovPolicy detTwoActionEnv := fun _ ↦ 0
    IsEq11GreedyPolicy detTwoActionEnv f y 0 π₁ ∧
      ¬ IsEq11GreedyPolicy detTwoActionEnv (linearEval diag21.toLinearMap f) (diag21 y) 0 π₁ ∧
      IsEq11GreedyPolicy detTwoActionEnv (linearEval diag21.toLinearMap f) (diag21 y) 0 π₀ := by
  dsimp only
  have hact (g : EvalFn detTwoActionEnv 2) (π : PureMarkovPolicy detTwoActionEnv)
      (s : detTwoActionEnv.NonTerminal) (a : Fin 2) :
      pureActionVal π g s a = g s a ⟨1, by simp⟩ := by
    rw [pureActionVal_eq_expect, show detTwoActionEnv.trans s a = PMF.pure ⟨1, by simp⟩ from rfl,
      pmfExpect_pure, pureStateVal_of_mem_termStates _ _ (by simp), add_zero]
  obtain ⟨h12, h21⟩ := cosineScore_not_linearEquiv_invariant
  refine ⟨fun s a ↦ ?_, fun h ↦ ?_, fun s a ↦ ?_⟩
  · simp only [smul_zero, sub_zero, hact]; fin_cases a; exacts [h12.le, le_rfl]
  · exact h21.not_ge (by have h0 := h ⟨0, by simp⟩ 0; simp only [smul_zero, sub_zero, hact,
      linearEval_apply, ↓reduceIte, Fin.reduceEq] at h0; exact h0)
  · simp only [smul_zero, sub_zero, hact]; fin_cases a; exacts [le_rfl, h21.le]
end NonOrthogonalCounterexamples
end Reparameterization
end Papers.arxiv_2408_04385

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2411_02898.ChangingVertexType
import Papers.arxiv_2411_02898.ExplorationLaw
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Moments.Basic

/-!
# Local Connectivity Estimates: Isolated Vertices and 2-Ball Expansion

Formalizes Section 4 of `arXiv:2411.02898` under standard Lean axioms:
1. **§4.1 Subcritical isolated vertices**: `isolatedTypeCount`, `isolatedTypeProb`,
   `integral_isolatedTypeCount`, `variance_isolatedTypeCount_le`,
   `tendsto_isolatedTypeProb_div_rpow`, `tendsto_isolatedTypeCount_asymp` (both `b_l = 0` and
   `0 < b_l`), `whp_isolatedTypeCount_pos`, and `main_thm_connectivity_1_subcritical`.
2. **§4.2 Supercritical degree & 2-ball bounds**: `twoBallSet`,
   `prob_degree_le_le_of_critical_above`, and
   `prob_twoBall_card_le_log_le` (`\label{ineq: Y_x}`, via `N(x)`-edge splitting and
   `MultiplicativeChernoff`).

## Source correspondence
* `MultiGraph.tex` (`arXiv:2411.02898v1`), §1 `\label{main thm: connectivity 1}` (i), §4.1, and
  §4.2.

## Proof adaptation note
* In §4.2 (`MultiGraph.tex:1070-1074`), `\label{ineq: Y_x}` bounds `P(d_x > K, Y_x ≤ log n)` via
  a collision event without isolating its probability; the statement itself is true and proved
  directly here via `N(x)`-edge splitting and `MultiplicativeChernoff` on a fixed `K`-subset of
  `N(x)`.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

private lemma tendsto_alpha_log_div_nat (α : ℝ) :
    Tendsto (fun n : ℕ ↦ α * Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def, mul_div_assoc] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
    one_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul α

/-! ### 1. Isolated-Vertex Moments and §4.1 Subcritical Connectivity -/

section SubcriticalConnectivity

/-- Number of isolated vertices of type `l` in `G : SimpleGraph (P.Vertex n)`. -/
noncomputable def isolatedTypeCount (P : GraphModelParams) (n : ℕ) (l : Fin P.m)
    (G : SimpleGraph (P.Vertex n)) : ℕ :=
  (@Finset.filter _ (fun x ↦ G.IsIsolated x) (Classical.decPred _) (P.typeSet n l)).card

/-- Definitional unfolding of `isolatedTypeCount`. -/
theorem isolatedTypeCount_def (P : GraphModelParams) (n : ℕ) (l : Fin P.m)
    (G : SimpleGraph (P.Vertex n)) : isolatedTypeCount P n l G =
    (@Finset.filter _ (fun x ↦ G.IsIsolated x) (Classical.decPred _) (P.typeSet n l)).card := by
  rfl

/-- Degree-zero characterization of `isolatedTypeCount`. -/
theorem isolatedTypeCount_eq_card_degree_zero (P : GraphModelParams) (n : ℕ) (l : Fin P.m)
    (G : SimpleGraph (P.Vertex n)) [∀ x, Fintype (G.neighborSet x)]
    [DecidablePred fun x ↦ G.degree x = 0] :
    isolatedTypeCount P n l G = ((P.typeSet n l).filter fun x ↦ G.degree x = 0).card := by
  rw [isolatedTypeCount_def]; congr 1; ext x; simp [SimpleGraph.degree_eq_zero]

/-- `isolatedTypeCount P n l G` is bounded by `P.typeCard n l`. -/
theorem isolatedTypeCount_le_typeCard (P : GraphModelParams) (n : ℕ) (l : Fin P.m)
    (G : SimpleGraph (P.Vertex n)) : isolatedTypeCount P n l G ≤ P.typeCard n l := by
  rw [isolatedTypeCount_def, ← P.card_typeSet n l]
  exact @Finset.card_filter_le _ _ _ (Classical.decPred _)

/-- Expressing `isolatedTypeCount` as a sum of `ℝ`-valued indicators over `P.typeSet n l`. -/
theorem isolatedTypeCount_eq_sum_indicator (P : GraphModelParams) (n : ℕ) (l : Fin P.m)
    (G : SimpleGraph (P.Vertex n)) : (isolatedTypeCount P n l G : ℝ) = ∑ x ∈ P.typeSet n l,
      ({G' : SimpleGraph (P.Vertex n) | G'.IsIsolated x}).indicator
        (1 : SimpleGraph (P.Vertex n) → ℝ) G := by
  classical rw [isolatedTypeCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : G.IsIsolated x <;> simp [hx]

private lemma measurableSet_isIsolated {V : Type*} [Countable V] (x : V) :
    MeasurableSet {G : SimpleGraph V | G.IsIsolated x} := by
  rw [show {G : SimpleGraph V | G.IsIsolated x} = ⋂ y : V, {G | ¬ G.Adj x y} by
    ext; simp [IsIsolated]]
  exact MeasurableSet.iInter fun y ↦
    (measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id x y)).compl

/-- Measurability of `G ↦ (isolatedTypeCount P n l G : ℝ)`. -/
@[fun_prop] theorem measurable_isolatedTypeCount (P : GraphModelParams) (n : ℕ) (l : Fin P.m) :
    Measurable (fun G : SimpleGraph (P.Vertex n) ↦ (isolatedTypeCount P n l G : ℝ)) := by
  simp_rw [isolatedTypeCount_eq_sum_indicator]; exact Finset.measurable_sum _ fun x _ ↦
    measurable_const.indicator (measurableSet_isIsolated x)

private lemma memLp_isolatedTypeCount (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) :
    MemLp (fun G : SimpleGraph (P.Vertex n) ↦ (isolatedTypeCount P n l G : ℝ)) 2
      (P.measure (fun _ ↦ p) n) := MemLp.of_bound
  (measurable_isolatedTypeCount P n l).aestronglyMeasurable (P.typeCard n l : ℝ)
  (Eventually.of_forall fun G ↦ (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le
    (Nat.cast_le.mpr (isolatedTypeCount_le_typeCard P n l G)))

/-- Exact probability that a vertex of type `l` is isolated at scale `p` on `P.Vertex n`. -/
noncomputable def isolatedTypeProb (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) : ℝ :=
  ∏ k : Fin P.m,
    (1 - (clampedProb (P.c l k * p) : ℝ)) ^ (P.typeCard n k - if k = l then 1 else 0)

/-- Definitional unfolding of `isolatedTypeProb`. -/
theorem isolatedTypeProb_def (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) :
    isolatedTypeProb P p n l = ∏ k : Fin P.m,
      (1 - (clampedProb (P.c l k * p) : ℝ)) ^ (P.typeCard n k - if k = l then 1 else 0) := by
  rfl

/-- `isolatedTypeProb P p n l` is nonnegative. -/
theorem isolatedTypeProb_nonneg (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) :
    0 ≤ isolatedTypeProb P p n l := by
  rw [isolatedTypeProb_def]
  exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr (clampedProb_coe_le_one _)) _

/-- `isolatedTypeProb P p n l` is at most `1`. -/
theorem isolatedTypeProb_le_one (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) :
    isolatedTypeProb P p n l ≤ 1 := by
  rw [isolatedTypeProb_def]; exact (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg
    (sub_nonneg.mpr (clampedProb_coe_le_one _)) _) fun _ _ ↦ pow_le_one₀ (sub_nonneg.mpr
      (clampedProb_coe_le_one _)) (sub_le_self _ (clampedProb_coe_nonneg _))).trans_eq
    Finset.prod_const_one

private def starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) : Finset (Sym2 V) :=
  (Finset.univ.erase x).image (s(x, ·))
private lemma mem_starEdges {V : Type*} [Fintype V] [DecidableEq V] {x : V} {e : Sym2 V} :
    e ∈ starEdges x ↔ ∃ y, y ≠ x ∧ s(x, y) = e := by simp [starEdges, and_comm]
private lemma starEdges_nonDiag {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    ∀ e ∈ starEdges x, ¬ e.IsDiag := fun _ he ↦
  let ⟨_, hy, h⟩ := mem_starEdges.mp he; h ▸ Sym2.mk_isDiag_iff.not.mpr hy.symm
private lemma prod_starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) (f : Sym2 V → ℝ) :
    ∏ e ∈ starEdges x, f e = ∏ y ∈ Finset.univ.erase x, f s(x, y) := Finset.prod_image
  fun _ hy _ _ heq ↦ (Sym2.eq_iff.mp heq).elim (·.2) fun h ↦ ((Finset.mem_erase.mp hy).1 h.2).elim

private lemma prod_erase_eq_isolatedTypeProb (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    {x : P.Vertex n} (hx : x.type = l) :
    ∏ y ∈ Finset.univ.erase x, (1 - (P.edgeProb p n s(x, y) : ℝ)) = isolatedTypeProb P p n l := by
  rw [show Finset.univ.erase x = Finset.univ.biUnion fun k ↦ (P.typeSet n k).erase x by
      ext y; simp [P.mem_typeSet_iff], Finset.prod_biUnion (fun _ _ _ _ hkj ↦
      (P.disjoint_typeSet n hkj).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
    isolatedTypeProb_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_congr rfl (fun y hy ↦ by rw [P.edgeProb_mk, hx,
    (P.mem_typeSet_iff n k y).mp (Finset.mem_of_mem_erase hy)]), Finset.prod_const]; congr 1
  by_cases hkl : k = l
  · subst hkl; simp [Finset.card_erase_of_mem ((P.mem_typeSet_iff n _ x).mpr hx), P.card_typeSet]
  · simp [hkl, Finset.erase_eq_of_notMem (by rw [P.mem_typeSet_iff, hx]; exact Ne.symm hkl),
      P.card_typeSet]

private lemma prob_all_notMem_star (P : GraphModelParams) (p : ℝ) (n : ℕ)
    (B : Finset (Sym2 (P.Vertex n))) (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (P.measure (fun _ ↦ p) n).real {G | ∀ e ∈ B, e ∉ G.edgeSet} =
      ∏ e ∈ B, (1 - (P.edgeProb p n e : ℝ)) := by
  rw [show {G : SimpleGraph (P.Vertex n) | ∀ e ∈ B, e ∉ G.edgeSet} =
      {G | (∀ e ∈ (∅ : Finset _), e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} by ext; simp,
    P.measure_def, measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder
      (P.edgeProb p n) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left _),
    Finset.prod_empty, one_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (P.edgeProb p n e).2.2)]

/-- Exact single-vertex isolation probability for `x` of type `l` (instance-free form). -/
theorem prob_isIsolated_eq (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    {x : P.Vertex n} (hx : x.type = l) : (P.measure (fun _ ↦ p) n).real
      {G : SimpleGraph (P.Vertex n) | G.IsIsolated x} = isolatedTypeProb P p n l := by
  rw [show {G : SimpleGraph (P.Vertex n) | G.IsIsolated x} =
      {G | ∀ e ∈ starEdges x, e ∉ G.edgeSet} by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.IsIsolated, mem_starEdges]
    exact ⟨fun h _ ⟨_, _, he⟩ ↦ by rw [← he, SimpleGraph.mem_edgeSet]; exact h _,
      fun h y ha ↦ h _ ⟨y, (G.ne_of_adj ha).symm, rfl⟩ ((SimpleGraph.mem_edgeSet G).mpr ha)⟩,
    prob_all_notMem_star P p n _ (starEdges_nonDiag x), prod_starEdges,
    prod_erase_eq_isolatedTypeProb P p n l hx]

/-- Exact single-vertex degree-zero probability for `x` of type `l`. -/
theorem prob_degree_eq_zero (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    {x : P.Vertex n} [∀ G : SimpleGraph (P.Vertex n), Fintype (G.neighborSet x)]
    (hx : x.type = l) : (P.measure (fun _ ↦ p) n).real
      {G : SimpleGraph (P.Vertex n) | G.degree x = 0} = isolatedTypeProb P p n l := by
  simpa only [SimpleGraph.degree_eq_zero] using prob_isIsolated_eq P p n l hx

/-- Exact product identity `(1 - q_{ll}) * P(IsIsolated x ∧ IsIsolated y) = P(IsIsolated x)^2`. -/
theorem mul_prob_isIsolated_and_eq_sq (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    {x y : P.Vertex n} (hx : x.type = l) (hy : y.type = l) (hne : x ≠ y) :
    (1 - (clampedProb (P.c l l * p) : ℝ)) * (P.measure (fun _ ↦ p) n).real
        {G | G.IsIsolated x ∧ G.IsIsolated y} = isolatedTypeProb P p n l ^ 2 := by
  have hev : {G : SimpleGraph (P.Vertex n) | G.IsIsolated x ∧ G.IsIsolated y} =
      {G | ∀ e ∈ starEdges x ∪ starEdges y, e ∉ G.edgeSet} := by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.IsIsolated, Finset.mem_union, mem_starEdges]
    exact ⟨fun ⟨h1, h2⟩ _ h ↦ h.elim
        (fun ⟨_, _, z⟩ ↦ by rw [← z, SimpleGraph.mem_edgeSet]; exact h1 _)
        (fun ⟨_, _, z⟩ ↦ by rw [← z, SimpleGraph.mem_edgeSet]; exact h2 _),
      fun h ↦ ⟨fun _ ha ↦ h _ (Or.inl ⟨_, (G.ne_of_adj ha).symm, rfl⟩)
          ((SimpleGraph.mem_edgeSet G).mpr ha), fun _ ha ↦
        h _ (Or.inr ⟨_, (G.ne_of_adj ha).symm, rfl⟩) ((SimpleGraph.mem_edgeSet G).mpr ha)⟩⟩
  have hdisj : Disjoint (starEdges x) ((starEdges y).erase s(x, y)) :=
    Finset.disjoint_left.mpr fun _ hex hey ↦ by
      obtain ⟨_, _, rfl⟩ := mem_starEdges.mp hex
      obtain ⟨hnee, hey'⟩ := Finset.mem_erase.mp hey; obtain ⟨_, _, heq⟩ := mem_starEdges.mp hey'
      exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hne h.1.symm)
        fun h ↦ hnee (by rw [← h.1, Sym2.eq_swap])
  rw [hev, prob_all_notMem_star P p n _ (fun e he ↦ (Finset.mem_union.mp he).elim
      (starEdges_nonDiag x e) (starEdges_nonDiag y e)),
    show starEdges x ∪ starEdges y = starEdges x ∪ (starEdges y).erase s(x, y) by
      ext e; by_cases he : e = s(x, y) <;> simp [he, mem_starEdges.mpr ⟨y, hne.symm, rfl⟩],
    Finset.prod_union hdisj, show (1 - (clampedProb (P.c l l * p) : ℝ)) =
      1 - (P.edgeProb p n s(x, y) : ℝ) by rw [P.edgeProb_mk, hx, hy], mul_left_comm,
    Finset.mul_prod_erase (starEdges y) (fun e ↦ 1 - (P.edgeProb p n e : ℝ))
      (mem_starEdges.mpr ⟨x, hne, Sym2.eq_swap⟩), prod_starEdges, prod_starEdges,
    prod_erase_eq_isolatedTypeProb P p n l hx, prod_erase_eq_isolatedTypeProb P p n l hy, sq]

/-- Exact pairwise degree-zero probability when `clampedProb (P.c l l * p) < 1`. -/
theorem prob_degree_eq_zero_and (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    (hq : (clampedProb (P.c l l * p) : ℝ) < 1) {x y : P.Vertex n}
    [∀ G : SimpleGraph (P.Vertex n), Fintype (G.neighborSet x)]
    [∀ G : SimpleGraph (P.Vertex n), Fintype (G.neighborSet y)]
    (hx : x.type = l) (hy : y.type = l) (hne : x ≠ y) : (P.measure (fun _ ↦ p) n).real
      {G | G.degree x = 0 ∧ G.degree y = 0} =
      isolatedTypeProb P p n l ^ 2 / (1 - (clampedProb (P.c l l * p) : ℝ)) := by
  simp only [SimpleGraph.degree_eq_zero]; exact eq_div_of_mul_eq (sub_pos.mpr hq).ne'
    (by rw [mul_comm]; exact mul_prob_isIsolated_and_eq_sq P p n l hx hy hne)

/-- Exact expectation of `isolatedTypeCount P n l`. -/
theorem integral_isolatedTypeCount (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m) :
    ∫ G, (isolatedTypeCount P n l G : ℝ) ∂(P.measure (fun _ ↦ p) n) =
      (P.typeCard n l : ℝ) * isolatedTypeProb P p n l := by
  simp_rw [isolatedTypeCount_eq_sum_indicator]
  rw [integral_sum_indicator_one _ (P.typeSet n l) _ fun x _ ↦ measurableSet_isIsolated x,
    Finset.sum_congr rfl fun x hx ↦ prob_isIsolated_eq P p n l ((P.mem_typeSet_iff n l x).mp hx),
    Finset.sum_const, P.card_typeSet, nsmul_eq_mul]

/-- Exact variance formula for `isolatedTypeCount P n l` when `clampedProb (P.c l l * p) < 1`. -/
theorem variance_isolatedTypeCount_eq (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    (hq : (clampedProb (P.c l l * p) : ℝ) < 1) :
    Var[fun G ↦ (isolatedTypeCount P n l G : ℝ); P.measure (fun _ ↦ p) n] =
      (P.typeCard n l : ℝ) * isolatedTypeProb P p n l * (1 - isolatedTypeProb P p n l) +
        (P.typeCard n l : ℝ) * ((P.typeCard n l : ℝ) - 1) * (isolatedTypeProb P p n l ^ 2 *
          ((clampedProb (P.c l l * p) : ℝ) / (1 - (clampedProb (P.c l l * p) : ℝ)))) := by
  classical
  let μ := P.measure (fun _ ↦ p) n; let q := isolatedTypeProb P p n l
  let qll := (clampedProb (P.c l l * p) : ℝ); have h1q : 0 < 1 - qll := sub_pos.mpr hq
  have hp1 : ∀ x ∈ P.typeSet n l, μ.real {G | G.IsIsolated x} = q := fun x hx ↦
    prob_isIsolated_eq P p n l ((P.mem_typeSet_iff n l x).mp hx)
  have hterm : ∀ x ∈ P.typeSet n l, ∀ y ∈ (P.typeSet n l).filter (· ≠ x),
      μ.real ({G | G.IsIsolated x} ∩ {G | G.IsIsolated y}) -
        μ.real {G | G.IsIsolated x} * μ.real {G | G.IsIsolated y} = q ^ 2 * (qll / (1 - qll)) := by
    intro x hx y hy; obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
    have hxy : μ.real {G | G.IsIsolated x ∧ G.IsIsolated y} = q ^ 2 / (1 - qll) :=
      eq_div_of_mul_eq h1q.ne' (by
        rw [mul_comm]
        exact mul_prob_isIsolated_and_eq_sq P p n l
          ((P.mem_typeSet_iff n l x).mp hx) ((P.mem_typeSet_iff n l y).mp hyS) hyx.symm)
    change μ.real {G | G.IsIsolated x ∧ G.IsIsolated y} - _ = _; rw [hxy, hp1 x hx, hp1 y hyS]
    field_simp [h1q.ne']; ring
  simp_rw [isolatedTypeCount_eq_sum_indicator]
  rw [variance_sum_indicator_one_eq (P.typeSet n l) fun x _ ↦ measurableSet_isIsolated x,
    Finset.sum_congr rfl fun x hx ↦ by rw [hp1 x hx], Finset.sum_const, P.card_typeSet,
    nsmul_eq_mul, mul_assoc]
  congr 1
  have hinner : ∀ x ∈ P.typeSet n l,
      ∑ y ∈ (P.typeSet n l).filter (fun y ↦ y ≠ x),
        ((P.measure (fun _ ↦ p) n).real ({G | G.IsIsolated x} ∩ {G | G.IsIsolated y}) -
          (P.measure (fun _ ↦ p) n).real {G | G.IsIsolated x} *
            (P.measure (fun _ ↦ p) n).real {G | G.IsIsolated y}) =
      ((P.typeCard n l : ℝ) - 1) * (q ^ 2 * (qll / (1 - qll))) := fun x hx ↦ by
    have hflt_eq : (P.typeSet n l).filter (· ≠ x) = (P.typeSet n l).erase x := by
      ext y; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    calc ∑ y ∈ (P.typeSet n l).filter (· ≠ x),
          ((P.measure (fun _ ↦ p) n).real ({G | G.IsIsolated x} ∩ {G | G.IsIsolated y}) -
            (P.measure (fun _ ↦ p) n).real {G | G.IsIsolated x} *
              (P.measure (fun _ ↦ p) n).real {G | G.IsIsolated y})
        = ∑ _y ∈ (P.typeSet n l).filter (· ≠ x), q ^ 2 * (qll / (1 - qll)) :=
          Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
      _ = (((P.typeSet n l).filter (· ≠ x)).card : ℝ) * (q ^ 2 * (qll / (1 - qll))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((P.typeCard n l : ℝ) - 1) * (q ^ 2 * (qll / (1 - qll))) := by
          rw [hflt_eq, Finset.card_erase_of_mem hx, P.card_typeSet,
            Nat.cast_sub (P.card_typeSet n l ▸ Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
  calc _ = ∑ _x ∈ P.typeSet n l,
          ((P.typeCard n l : ℝ) - 1) * (q ^ 2 * (qll / (1 - qll))) :=
        Finset.sum_congr rfl fun x hx ↦
          (Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl).trans (hinner x hx)
    _ = _ := by rw [Finset.sum_const, P.card_typeSet, nsmul_eq_mul]; ring

/-- Second-moment upper bound on `Var(I_n)` when `clampedProb (P.c l l * p) < 1`. -/
theorem variance_isolatedTypeCount_le (P : GraphModelParams) (p : ℝ) (n : ℕ) (l : Fin P.m)
    (hq : (clampedProb (P.c l l * p) : ℝ) < 1) :
    Var[fun G ↦ (isolatedTypeCount P n l G : ℝ); P.measure (fun _ ↦ p) n] ≤
      (P.typeCard n l : ℝ) * isolatedTypeProb P p n l +
        ((P.typeCard n l : ℝ) * isolatedTypeProb P p n l) ^ 2 *
          ((clampedProb (P.c l l * p) : ℝ) / (1 - (clampedProb (P.c l l * p) : ℝ))) := by
  rw [variance_isolatedTypeCount_eq P p n l hq]; have hq0 := isolatedTypeProb_nonneg P p n l
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hq0)
    (sub_le_self _ hq0)) ((mul_le_mul_of_nonneg_right (by nlinarith : (P.typeCard n l : ℝ) *
      ((P.typeCard n l : ℝ) - 1) ≤ _ ^ 2) (mul_nonneg (sq_nonneg _)
        (div_nonneg (clampedProb_coe_nonneg _) (sub_pos.mpr hq).le))).trans_eq (by ring))

private lemma neg_sub_two_sq_le_log_one_sub {p : ℝ} (hp1 : p ≤ 1 / 2) :
    -p - 2 * p ^ 2 ≤ Real.log (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p); rw [Real.log_inv] at hlog
  have hdiv : (1 - p)⁻¹ - 1 = p + p ^ 2 / (1 - p) := by field_simp [h1p.ne']; ring
  linarith [show p ^ 2 / (1 - p) ≤ 2 * p ^ 2 by rw [div_le_iff₀ h1p]; nlinarith [sq_nonneg p]]

/-- Asymptotic isolation probability: `isolatedTypeProb P (α log n / n) n l / n ^ (-α b_l) → 1`. -/
theorem tendsto_isolatedTypeProb_div_rpow (P : GraphModelParams) (l : Fin P.m) {α : ℝ}
    (hα : 0 < α) : Tendsto (fun n : ℕ ↦
      isolatedTypeProb P (α * Real.log n / n) n l / (n : ℝ) ^ (-(α * P.bVec l))) atTop (𝓝 1) := by
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  have hckp : ∀ k : Fin P.m, Tendsto (fun n ↦ P.c l k * p n) atTop (𝓝 0) := fun k ↦ by
    simpa using (tendsto_alpha_log_div_nat α).const_mul (P.c l k)
  let term : Fin P.m → ℕ → ℝ := fun k n ↦ ((P.typeCard n k - if k = l then 1 else 0 : ℕ) : ℝ) *
    Real.log (1 - P.c l k * p n) + α * P.a k * P.c l k * Real.log n
  have hterm0 : ∀ k : Fin P.m, Tendsto (term k) atTop (𝓝 0) := fun k ↦ by
    have hbound : Tendsto (fun n ↦ (P.a k * n) * (2 * (P.c l k * p n) ^ 2) +
        2 * (P.c l k * p n)) atTop (𝓝 0) := by
      simpa using ((((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * P.a k * P.c l k ^ 2 * α ^ 2)).congr' (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        dsimp only [p, Function.comp_def]; rw [add_zero]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
        ).add ((hckp k).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound.neg) hbound ?_ ?_ <;>
    · filter_upwards [eventually_gt_atTop 1,
        (hckp k).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hck
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hq_nn : 0 ≤ P.c l k * p n := mul_nonneg (P.hc_nonneg l k)
        (div_nonneg (mul_nonneg hα.le (Real.log_nonneg (by exact_mod_cast hn.le))) hnr.le)
      let Nk : ℕ := P.typeCard n k - if k = l then 1 else 0
      have hNk_le : (Nk : ℝ) ≤ P.a k * n := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
        (by rw [P.typeCard_def]; exact Nat.floor_le (mul_nonneg (P.ha k).le hnr.le))
      have hNk_diff : |(Nk : ℝ) - P.a k * n| ≤ 2 := abs_le.mpr ⟨by
        have hlt := P.typeCard_def n k ▸ Nat.lt_floor_add_one (P.a k * n)
        have hle : (P.typeCard n k : ℝ) ≤ (Nk : ℝ) + 1 := by
          exact_mod_cast (by dsimp [Nk]; split_ifs <;> omega : P.typeCard n k ≤ Nk + 1)
        linarith, by linarith⟩
      have habs : |term k n| ≤ (P.a k * n) * (2 * (P.c l k * p n) ^ 2) + 2 * (P.c l k * p n) := by
        rw [show term k n = (Nk : ℝ) * (Real.log (1 - P.c l k * p n) + P.c l k * p n) +
            ((Nk : ℝ) - P.a k * n) * (-(P.c l k * p n)) by
          dsimp only [term, Nk, p]; field_simp [hnr.ne']; ring]
        exact (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hNk_le (abs_le.mpr ⟨by linarith [neg_sub_two_sq_le_log_one_sub hck], by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - P.c l k * p n),
              sq_nonneg (P.c l k * p n)]⟩) (abs_nonneg _) (mul_nonneg (P.ha k).le hnr.le)) (by
          rw [abs_mul, abs_neg, abs_of_nonneg hq_nn]
          exact mul_le_mul_of_nonneg_right hNk_diff hq_nn))
      rcases abs_le.mp habs with ⟨_, _⟩; linarith
  refine (by
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      (by simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hterm0 k)
    rwa [Real.exp_zero] at h :
    Tendsto (fun n ↦ Real.exp (∑ k : Fin P.m, term k n)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 1, Filter.eventually_all.mpr fun k ↦
    (hckp k).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hq
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_nn : 0 ≤ p n :=
    div_nonneg (mul_nonneg hα.le (Real.log_nonneg (by exact_mod_cast hn.le))) hnr.le
  rw [show isolatedTypeProb P (p n) n l = Real.exp (∑ k : Fin P.m,
      ((P.typeCard n k - if k = l then 1 else 0 : ℕ) : ℝ) * Real.log (1 - P.c l k * p n)) by
      rw [isolatedTypeProb_def, Real.exp_sum]; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg l k) hp_nn,
          (hq k).trans (by norm_num)⟩, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by linarith [hq k] : 0 < 1 - P.c l k * p n), mul_comm],
    show (n : ℝ) ^ (-(α * P.bVec l)) = Real.exp (-(∑ k : Fin P.m,
      α * P.a k * P.c l k * Real.log n)) by
      rw [Real.rpow_def_of_pos hnr, P.bVec_def]; simp only [Finset.mul_sum, mul_neg]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    ← Real.exp_sub, sub_neg_eq_add, ← Finset.sum_add_distrib]

/-- Subcritical asymptotic equivalence in probability for `isolatedTypeCount P n l` when
`0 < α` and `α * P.bVec l < 1`. -/
theorem tendsto_isolatedTypeCount_asymp (P : GraphModelParams) (l : Fin P.m) {α : ℝ}
    (hα : 0 < α) (hsub : α * P.bVec l < 1) : AsympSimInProb (P.measure fun n ↦ α * Real.log n / n)
      (fun n G ↦ (isolatedTypeCount P n l G : ℝ))
      (fun n ↦ P.a l * (n : ℝ) ^ (1 - α * P.bVec l)) := by
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  let A : ℕ → ℝ := fun n ↦ P.a l * (n : ℝ) ^ (1 - α * P.bVec l)
  let E : ℕ → ℝ := fun n ↦ (P.typeCard n l : ℝ) * isolatedTypeProb P (p n) n l
  have hE_sim : Tendsto (fun n ↦ E n / A n) atTop (𝓝 1) := by
    refine (by simpa [div_self (P.ha l).ne'] using ((P.tendsto_typeCard_div_nat l).div_const
      (P.a l)).mul (tendsto_isolatedTypeProb_div_rpow P l hα) : Tendsto (fun n ↦
        (P.typeCard n l : ℝ) / n / P.a l *
          (isolatedTypeProb P (p n) n l / (n : ℝ) ^ (-(α * P.bVec l)))) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp only [E, A, p]
    rw [sub_eq_add_neg, Real.rpow_add hnr, Real.rpow_one]; ring
  have hE_top : Tendsto E atTop atTop := ((((tendsto_rpow_atTop (sub_pos.mpr hsub)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (P.ha l)).atTop_mul_pos zero_lt_one hE_sim).congr'
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact mul_div_cancel₀ _
          (mul_pos (P.ha l) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).ne')
  have hqll0 : Tendsto (fun n ↦ (clampedProb (P.c l l * p n) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_alpha_log_div_nat α).const_mul (P.c l l))
      (Eventually.of_forall fun _ ↦ clampedProb_coe_nonneg _) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact clampedProb_coe_le (mul_nonneg (P.hc_nonneg l l) (div_nonneg (mul_nonneg hα.le
          (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn))) (Nat.cast_nonneg n))))
  have hvar_ratio0 : Tendsto (fun n ↦
      Var[fun G ↦ (isolatedTypeCount P n l G : ℝ); P.measure p n] / (E n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (tendsto_inv_atTop_zero.comp hE_top).add
        (hqll0.div (tendsto_const_nhds.sub hqll0) (by norm_num)) : Tendsto (fun n ↦ (E n)⁻¹ +
          (clampedProb (P.c l l * p n) : ℝ) / (1 - (clampedProb (P.c l l * p n) : ℝ))) atTop
          (𝓝 0)) (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    filter_upwards [hE_top.eventually_gt_atTop 0,
      hqll0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hEn hq
    rw [div_le_iff₀ (sq_pos_of_pos hEn)]
    exact (variance_isolatedTypeCount_le P (p n) n l hq).trans_eq (by
      change E n + E n ^ 2 * _ = _; field_simp [hEn.ne'])
  intro ε hε; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hvar_ratio0.const_mul (4 / ε ^ 2)).mul (hE_sim.pow 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, hE_top.eventually_gt_atTop 0,
    hE_sim.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with n hn hEn hEdist
  have hAn : 0 < A n := mul_pos (P.ha l) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hcheb : (P.measure p n) {G | ε / 2 * A n ≤ |(isolatedTypeCount P n l G : ℝ) - E n|} ≤
      ENNReal.ofReal (Var[fun G ↦ (isolatedTypeCount P n l G : ℝ); P.measure p n] /
        (ε / 2 * A n) ^ 2) := by
    have h := meas_ge_le_variance_div_sq (memLp_isolatedTypeCount P (p n) n l)
      (mul_pos (half_pos hε) hAn)
    rwa [integral_isolatedTypeCount] at h
  refine (measureReal_mono (fun G hG ↦ by
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [← le_div_iff₀ hAn, ← abs_of_pos hAn, ← abs_div, sub_div]
    linarith [show |E n / A n - 1| < ε / 2 by simpa [Real.dist_eq] using hEdist,
      abs_sub_le ((isolatedTypeCount P n l G : ℝ) / A n) (E n / A n) 1] :
      {G : SimpleGraph (P.Vertex n) | ε ≤ |(isolatedTypeCount P n l G : ℝ) / A n - 1|} ⊆
      {G | (ε / 2 * A n) ≤ |(isolatedTypeCount P n l G : ℝ) - E n|})
    (measure_ne_top _ _)).trans ((ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb).trans_eq
    (by field_simp [hε.ne', hAn.ne', hEn.ne']; ring))

/-- With high probability, `0 < isolatedTypeCount P n l` when `0 < α` and `α * P.bVec l < 1`. -/
theorem whp_isolatedTypeCount_pos (P : GraphModelParams) (l : Fin P.m) {α : ℝ}
    (hα : 0 < α) (hsub : α * P.bVec l < 1) :
    Whp (P.measure fun n ↦ α * Real.log n / n) (fun n ↦ {G | 0 < isolatedTypeCount P n l G}) := by
  refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_
    (tendsto_isolatedTypeCount_asymp P l hα hsub (1 / 2) (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with n _
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Nat.le_zero] at hG ⊢; rw [hG]; norm_num

/-- **Theorem 1.10 (i)**: when `0 < α` and `α * P.bMin < 1`,
`G(n, m, a, c, α log n / n)` is disconnected w.h.p. (both `P.bMin = 0` and `0 < P.bMin`). -/
theorem main_thm_connectivity_1_subcritical (P : GraphModelParams) {α : ℝ}
    (hα : 0 < α) (hsub : α * P.bMin < 1) :
    Whp (P.measure fun n ↦ α * Real.log n / n) (fun _ ↦ {G | ¬ G.Connected}) := by
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.bVec
  refine (whp_isolatedTypeCount_pos P l hα
    (by simpa [GraphModelParams.bMin_def, ← hl] using hsub)).mono ?_
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ).atTop_mul_pos (Finset.sum_pos
    (fun k _ ↦ P.ha k) P.univ_nonempty) P.tendsto_totalVerts_div_nat).congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'))).eventually_ge_atTop 2]
    with n hn G hG hconn
  simp only [Set.mem_ofPred_eq, isolatedTypeCount_def, Finset.card_pos] at hG
  obtain ⟨x, hx⟩ := hG; obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [P.card_vertex]; exact_mod_cast hn : 2 ≤ Fintype.card (P.Vertex n)) x
  obtain ⟨w⟩ := hconn.preconnected x y
  cases w with
  | nil => exact hyx rfl
  | @cons _ z _ hadj _ => exact ((@Finset.mem_filter (P.Vertex n) (fun x ↦ G.IsIsolated x)
      (Classical.decPred _) (P.typeSet n l) x).mp hx).2 z hadj

end SubcriticalConnectivity

/-! ### 2. Supercritical Degree and 2-Ball Expansion Bounds (§4.2) -/

section SupercriticalLocal

/-- Finset of vertices at graph distance at most `2` from `x` in `G`. -/
noncomputable def twoBallSet {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
  @Finset.filter V (fun y ↦ y = x ∨ G.Adj x y ∨ ∃ v, G.Adj x v ∧ G.Adj v y)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `twoBallSet`. -/
theorem twoBallSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : twoBallSet G x =
    @Finset.filter V (fun y ↦ y = x ∨ G.Adj x y ∨ ∃ v, G.Adj x v ∧ G.Adj v y)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `twoBallSet G x`. -/
@[simp, grind =] theorem mem_twoBallSet_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) :
    y ∈ twoBallSet G x ↔ y = x ∨ G.Adj x y ∨ ∃ v, G.Adj x v ∧ G.Adj v y := by
  classical rw [twoBallSet_def]; simp

/-- `x` always belongs to `twoBallSet G x`. -/
theorem self_mem_twoBallSet {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    x ∈ twoBallSet G x := (mem_twoBallSet_iff G x x).mpr (Or.inl rfl)

/-- `twoBallSet G x` is nonempty. -/
theorem twoBallSet_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (twoBallSet G x).Nonempty := ⟨x, self_mem_twoBallSet G x⟩

/-- Decomposition of `twoBallSet G x` as `{x} ∪ N(x) ∪ N(N(x))`. -/
theorem twoBallSet_eq_union_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (x : V) : twoBallSet G x =
    insert x (G.neighborFinset x ∪ (G.neighborFinset x).biUnion fun v ↦ G.neighborFinset v) := by
  ext y; simp [mem_twoBallSet_iff]

/-- Every vertex in `twoBallSet G x` is reachable from `x` in `G`. -/
theorem reachable_of_mem_twoBallSet {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (hy : y ∈ twoBallSet G x) : G.Reachable x y :=
  ((mem_twoBallSet_iff G x y).mp hy).elim (· ▸ SimpleGraph.Reachable.refl _)
    fun h ↦ h.elim (·.reachable) fun ⟨_, hxv, hvy⟩ ↦ hxv.reachable.trans hvy.reachable

/-- `(twoBallSet G x).card` is bounded above by `componentSize G x`. -/
theorem card_twoBallSet_le_componentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (twoBallSet G x).card ≤ componentSize G x := by
  rw [componentSize_def, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (fun _ hy ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (SimpleGraph.ConnectedComponent.eq.mpr
      (reachable_of_mem_twoBallSet hy).symm)) (Set.toFinite _)

private noncomputable def maxC (P : GraphModelParams) : ℝ :=
  Finset.univ.sup' P.univ_nonempty fun k ↦ Finset.univ.sup' P.univ_nonempty fun l ↦ P.c k l
private lemma c_le_maxC (P : GraphModelParams) (k l : Fin P.m) : P.c k l ≤ maxC P :=
  (Finset.le_sup' (fun j ↦ P.c k j) (Finset.mem_univ l)).trans
    (Finset.le_sup' (fun i ↦ Finset.univ.sup' P.univ_nonempty fun j ↦ P.c i j) (Finset.mem_univ k))

private lemma sum_compl_c_ge (P : GraphModelParams) (n : ℕ) (S : Finset (P.Vertex n))
    (k : Fin P.m) : (n : ℝ) * P.bVec k - (P.m + S.card : ℝ) * maxC P ≤ ∑ v ∈ Sᶜ, P.c k v.type := by
  have hS : ∑ v ∈ S, P.c k v.type ≤ (S.card : ℝ) * maxC P :=
    (Finset.sum_le_sum fun v _ ↦ c_le_maxC P k v.type).trans_eq (by simp [nsmul_eq_mul])
  have h1 : ∑ l : Fin P.m, (P.a l * n - 1) * P.c k l ≤ ∑ l, (P.typeCard n l : ℝ) * P.c k l :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (by
      have : (P.typeCard n l : ℝ) = ⌊P.a l * n⌋₊ := by rw [P.typeCard_def]
      linarith [Nat.lt_floor_add_one (P.a l * n)]) (P.hc_nonneg k l)
  have huniv : ∑ v : P.Vertex n, P.c k v.type = ∑ l, (P.typeCard n l : ℝ) * P.c k l := by
    rw [← P.biUnion_typeSet n, Finset.sum_biUnion fun _ _ _ _ h ↦ P.disjoint_typeSet n h]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [(P.mem_typeSet_iff n l v).mp hv],
        Finset.sum_const, P.card_typeSet, nsmul_eq_mul]
  linarith [Finset.sum_add_sum_compl S (fun v : P.Vertex n ↦ P.c k v.type),
    (Finset.sum_le_sum fun l _ ↦ c_le_maxC P k l).trans_eq
      (by simp [nsmul_eq_mul] : ∑ _l : Fin P.m, maxC P = (P.m : ℝ) * maxC P),
    show ∑ l : Fin P.m, (P.a l * n - 1) * P.c k l = (n : ℝ) * P.bVec k - ∑ l, P.c k l by
      rw [P.bVec_def, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext l; ring]

private lemma measurableSet_exists_adj {V : Type*} (S : Finset V) (y : V) :
    MeasurableSet {G : SimpleGraph V | ∃ v ∈ S, G.Adj v y} := by
  rw [show {G : SimpleGraph V | ∃ v ∈ S, G.Adj v y} = ⋃ v ∈ S, {G | G.Adj v y} by ext; simp]
  exact Finset.measurableSet_biUnion S fun v _ ↦
    measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id v y)

private lemma star_sum_edgeProb_ge (P : GraphModelParams) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in atTop, ∀ x : P.Vertex n, α * P.bMin * Real.log n - 1 ≤
      ∑ y ∈ Finset.univ.erase x, (P.edgeProb (α * Real.log n / n) n s(x, y) : ℝ) := by
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  have htail0 : Tendsto (fun n ↦ ((P.m + 1 : ℝ) * maxC P) * p n) atTop (𝓝 0) := by
    simpa using (tendsto_alpha_log_div_nat α).const_mul ((P.m + 1 : ℝ) * maxC P)
  filter_upwards [eventually_gt_atTop 1,
    htail0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn htail x
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_nn : 0 ≤ p n :=
    div_nonneg (mul_nonneg hα.le (Real.log_nonneg (by exact_mod_cast hn.le))) hnr.le
  have hmax : maxC P * p n ≤ 1 := (le_mul_of_one_le_left (mul_nonneg ((P.hc_nonneg x.type
    x.type).trans (c_le_maxC P _ _)) hp_nn) (by exact_mod_cast Nat.le_add_left 1 P.m :
      (1 : ℝ) ≤ P.m + 1)).trans (by simpa [mul_assoc] using htail)
  rw [show ∑ y ∈ Finset.univ.erase x, (P.edgeProb (p n) n s(x, y) : ℝ) =
      (∑ y ∈ ({x} : Finset (P.Vertex n))ᶜ, P.c x.type y.type) * p n by
    rw [Finset.sum_mul, Finset.compl_singleton]; exact Finset.sum_congr rfl fun y _ ↦ by
      rw [P.edgeProb_mk, clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg _ _) hp_nn,
        (mul_le_mul_of_nonneg_right (c_le_maxC P _ _) hp_nn).trans hmax⟩]]
  have hcompl := sum_compl_c_ge P n {x} x.type; rw [Finset.card_singleton, Nat.cast_one] at hcompl
  linarith [mul_le_mul_of_nonneg_right (show (n : ℝ) * P.bMin - ((P.m : ℝ) + 1) * maxC P ≤
    ∑ y ∈ ({x} : Finset (P.Vertex n))ᶜ, P.c x.type y.type by
    linarith [mul_le_mul_of_nonneg_left (P.bMin_le_bVec x.type) hnr.le]) hp_nn,
    show ((n : ℝ) * P.bMin - ((P.m : ℝ) + 1) * maxC P) * p n =
      α * P.bMin * Real.log n - ((P.m + 1 : ℝ) * maxC P) * p n by
      rw [sub_mul]; dsimp only [p]; field_simp [hnr.ne']]

/-- **Inequality**: uniform `o(n^{-1})` upper bound on small vertex
degrees when `1 < α * P.bMin`, for every fixed `K : ℕ` (instance-free `ncard` form). -/
theorem prob_ncard_neighborSet_le_of_critical_above (P : GraphModelParams) (hb : 0 < P.bMin)
    {α : ℝ} (hα : 1 < α * P.bMin) (K : ℕ) : ∀ᶠ n in atTop, ∀ x : P.Vertex n,
    (P.measure (fun m ↦ α * Real.log m / m) n).real
        {G : SimpleGraph (P.Vertex n) | (G.neighborSet x).ncard ≤ K} ≤
      (n : ℝ) ^ (-(1 + (α * P.bMin - 1) / 2)) := by
  classical
  let η : ℝ := (α * P.bMin - 1) / 2; have hα_pos : 0 < α := pos_of_mul_pos_left (by linarith) hb.le
  let θ : ℝ := max 1 (Real.log (4 * (α * P.bMin) / η)); let r : ℝ := 1 - Real.exp (-θ)
  have hθ_pos : 0 < θ := zero_lt_one.trans_le (le_max_left _ _)
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ_pos.le))
  have hr_bound : 1 + (7 / 4 : ℝ) * η ≤ r * (α * P.bMin) := by
    have hexp : Real.exp (-θ) ≤ η / (4 * (α * P.bMin)) := by
      have h1 := Real.exp_le_exp.mpr
        (neg_le_neg (le_max_right 1 (Real.log (4 * (α * P.bMin) / η))))
      rwa [Real.exp_neg (Real.log _), Real.exp_log (by dsimp [η]; positivity), inv_div] at h1
    have hmul : Real.exp (-θ) * (α * P.bMin) ≤ η / 4 := (mul_le_mul_of_nonneg_right hexp
      (by positivity)).trans_eq (by field_simp [(zero_lt_one.trans hα).ne'])
    dsimp [r, η] at hmul ⊢; nlinarith
  filter_upwards [eventually_gt_atTop 1, star_sum_edgeProb_ge P hα_pos,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((θ * K + 1) / ((3 / 4 : ℝ) * η))] with n hn hsum hlog_big x
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let p_n := α * Real.log n / n; let μ := P.measure (fun m ↦ α * Real.log m / m) n
  let W := Finset.univ.erase x
  let X : W → SimpleGraph (P.Vertex n) → ℝ := fun y ↦
    ({G : SimpleGraph (P.Vertex n) | ∃ z ∈ ({x} : Finset _), G.Adj z y.1}).indicator fun _ ↦ 1
  have hindep := iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure (P.edgeProb p_n n)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x _) : Disjoint {x} W)
  have hX_meas : ∀ y ∈ (Finset.univ : Finset W), AEMeasurable (X y) μ := fun y _ ↦
    (measurable_const.indicator (measurableSet_exists_adj {x} y.1)).aemeasurable
  have hX_01 : ∀ y ∈ (Finset.univ : Finset W), ∀ᵐ G ∂μ, X y G ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ Eventually.of_forall fun G ↦ by by_cases hG : G.Adj x y.1 <;> simp [X, hG]
  have hsum_X : ∀ G : SimpleGraph (P.Vertex n), (∑ y : W, X y G) = ((G.neighborSet x).ncard : ℝ) :=
    fun G ↦ by
      rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree,
        show G.neighborFinset x = W.filter fun y ↦ G.Adj x y by
          ext y; simp [W, and_iff_right_of_imp fun h ↦ (G.ne_of_adj h).symm],
        Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort W]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : G.Adj x y.1 <;> simp [X, hy]
  have hsum_int : ∑ y : W, (inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb p_n n))[X y] =
      ∑ y ∈ W, (P.edgeProb p_n n s(x, y) : ℝ) := by
    rw [← Finset.sum_coe_sort W fun y ↦ (P.edgeProb p_n n s(x, y) : ℝ)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      dsimp only [X]; rw [show (fun _ ↦ (1 : ℝ)) = (1 : SimpleGraph (P.Vertex n) → ℝ) from rfl,
        integral_indicator_one (measurableSet_exists_adj {x} y.1),
        show {G : SimpleGraph (P.Vertex n) | ∃ z ∈ ({x} : Finset _), G.Adj z y.1} =
          {G | s(x, y.1) ∈ G.edgeSet} by ext G; simp [SimpleGraph.mem_edgeSet],
        SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _
          (Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp y.2).1.symm)]
  rw [show {G : SimpleGraph (P.Vertex n) | (G.neighborSet x).ncard ≤ K} =
      {G : SimpleGraph (P.Vertex n) | ∑ y : W, X y G ≤ (K : ℝ)} by
    ext G; simp only [Set.mem_ofPred_eq, hsum_X G, Nat.cast_le]]
  refine (measure_le_le_exp_mul_mgf (K : ℝ) (neg_nonpos.mpr hθ_pos.le)
    (hindep.integrable_exp_mul_sum_of_ae_mem_Icc hX_meas hX_01 (-θ))).trans
    ((mul_le_mul_of_nonneg_left (hindep.mgf_sum_le_exp_mul_exp_sub_one hX_meas hX_01 (-θ))
      (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.rpow_def_of_pos hnr]; refine Real.exp_le_exp.mpr ?_
  rw [show Real.exp (-θ) - 1 = -r by dsimp [r]; ring]
  refine (add_le_add le_rfl (mul_le_mul_of_nonpos_right ((hsum x).trans_eq hsum_int.symm)
    (neg_nonpos.mpr hr_nn))).trans ?_
  have hlog_lin := (div_le_iff₀ (by dsimp [η]; positivity : 0 < (3 / 4 : ℝ) * η)).mp hlog_big
  dsimp only [Function.comp_def] at hlog_lin; rw [neg_neg, show (α * P.bMin - 1) / 2 = η from rfl]
  linarith [sub_le_self 1 (Real.exp_pos (-θ)).le, mul_le_mul_of_nonneg_right hr_bound
    (Real.log_nonneg (by exact_mod_cast hn.le : (1 : ℝ) ≤ n)),
    show (α * P.bMin * Real.log n - 1) * -r = r - r * (α * P.bMin) * Real.log n by ring]

/-- **Inequality**: uniform `o(n^{-1})` upper bound on small vertex
degrees `G.degree x ≤ K` when `1 < α * P.bMin`. -/
theorem prob_degree_le_le_of_critical_above (P : GraphModelParams) (hb : 0 < P.bMin)
    {α : ℝ} (hα : 1 < α * P.bMin) (K : ℕ) : ∀ᶠ n in atTop, ∀ (x : P.Vertex n)
      [∀ G : SimpleGraph (P.Vertex n), Fintype (G.neighborSet x)], (P.measure
        (fun m ↦ α * Real.log m / m) n).real {G : SimpleGraph (P.Vertex n) | G.degree x ≤ K} ≤
      (n : ℝ) ^ (-(1 + (α * P.bMin - 1) / 2)) := by
  filter_upwards [prob_ncard_neighborSet_le_of_critical_above P hb hα K] with n hn x _
  simpa only [SimpleGraph.ncard_neighborSet] using hn x

private lemma inhomogeneousRandomMeasure_real_inter_eq_mul_of_split {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {A B : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V, (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ A ↔ G₂ ∈ A))
    (hB : ∀ G₁ G₂ : SimpleGraph V, (∀ e ∈ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ B ↔ G₂ ∈ B)) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real (A ∩ B) =
      (SimpleGraph.inhomogeneousRandomMeasure V q).real A *
        (SimpleGraph.inhomogeneousRandomMeasure V q).real B := by
  classical
  let mkB : (E → Bool) → SimpleGraph V := fun b ↦
    SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ E, b ⟨e, h⟩ = true}
  have hmkB : ∀ b (e : Sym2 V) (he : e ∈ E), e ∈ (mkB b).edgeSet ↔ b ⟨e, he⟩ = true :=
    fun b e he ↦ Sym2.ind (fun _ _ he ↦ by
      simp only [mkB, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hb⟩, _⟩ ↦ hb, fun hb ↦ ⟨⟨he, hb⟩, Sym2.mk_isDiag_iff.not.mp (hE _ he)⟩⟩) e he
  let Φ : (E → Bool) → ℝ := fun b ↦ if mkB b ∈ B then 1 else 0
  have hΦ_eq : ∀ G : SimpleGraph V, Φ (fun e ↦ @decide (e.1 ∈ G.edgeSet)
      (Classical.propDecidable _)) = B.indicator (fun _ ↦ (1 : ℝ)) G := fun G ↦ by
    by_cases hGB : G ∈ B <;> simp [Φ, hGB, hB (mkB fun e ↦
      @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) G fun e he ↦ by simp [hmkB _ e he]]
  have h1 := integral_indicator_mul_inhomogeneousRandomMeasure_split q E hE hA Φ
  have h2 := integral_indicator_mul_inhomogeneousRandomMeasure_split q E hE (A := Set.univ)
    (fun _ _ _ ↦ Iff.rfl) Φ
  simp_rw [hΦ_eq, setIntegral_indicator (Set.toFinite B).measurableSet, setIntegral_const,
    smul_eq_mul, mul_one] at h1 h2; rw [Set.univ_inter, probReal_univ, one_mul] at h2; rw [h1, h2]

private lemma exp_le_one_add_add_sq_div_two_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    Real.exp w ≤ 1 + w + w ^ 2 / 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t)
      (1 + t - Real.exp t) t := fun t ↦ by
    simpa using (((hasDerivAt_id t).const_add 1).fun_add
      ((hasDerivAt_pow 2 t).div_const 2)).fun_sub (Real.hasDerivAt_exp t)
  have hle := (antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t]) hw
  norm_num at hle; linarith

private lemma bipartiteNeighborCount_le_twoBallSet_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x : V} {S₀ W₀ : Finset V} (hsub : ∀ v ∈ S₀, G.Adj x v) :
    bipartiteNeighborCount S₀ W₀ G ≤ (twoBallSet G x).card := by
  rw [bipartiteNeighborCount_def]; refine @Finset.card_le_card V (@Finset.filter V (fun y ↦
    ∃ v ∈ S₀, G.Adj v y) (Classical.decPred _) W₀) (twoBallSet G x) fun y hy ↦
    let ⟨_, v, hv, hvy⟩ := (@Finset.mem_filter V _ (Classical.decPred _) W₀ y).mp hy
    (mem_twoBallSet_iff G x y).mpr (Or.inr (Or.inr ⟨v, hsub v hv, hvy⟩))

private lemma prob_twoBall_fiber_bound (P : GraphModelParams) {α : ℝ} (hα : 0 < α) {K n : ℕ}
    (hn : 1 < n) (hK_bound : (64 : ℝ) < (K : ℝ) * (α * P.bMin))
    (hKp : (K : ℝ) * maxC P * (α * Real.log n / n) ≤ 1 / 2)
    (hmax : maxC P * (α * Real.log n / n) ≤ 1)
    (hn_big : 2 * ((P.m + (K + 1) : ℝ) * maxC P) ≤ (n : ℝ) * P.bMin) (x : P.Vertex n)
    {N₀ : Finset (P.Vertex n)} (hN₀_sub : N₀ ⊆ Finset.univ.erase x) (hN₀_card : K < N₀.card) :
    (P.measure (fun m ↦ α * Real.log m / m) n).real
        {G | (∀ y, G.Adj x y ↔ y ∈ N₀) ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n} ≤
      (P.measure (fun m ↦ α * Real.log m / m) n).real {G | ∀ y, G.Adj x y ↔ y ∈ N₀} *
        (n : ℝ) ^ (-3 : ℝ) := by
  classical
  let p_n := α * Real.log n / n; let μ := P.measure (fun _ ↦ p_n) n
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_nn : 0 ≤ p_n :=
    div_nonneg (mul_nonneg hα.le (Real.log_nonneg (by exact_mod_cast hn.le))) hnr.le
  let S₀ := ((N₀.sort (· ≤ ·)).take K).toFinset; let W₀ := Finset.univ \ insert x S₀
  have hS₀_sub : S₀ ⊆ N₀ := fun _ hv ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hS₀_card : S₀.card = K := by
    rw [List.toFinset_card_of_nodup (N₀.sort_nodup (· ≤ ·)).take, List.length_take,
      Finset.length_sort]; exact min_eq_left hN₀_card.le
  have hxS₀ : x ∉ S₀ := fun hx ↦ (Finset.mem_erase.mp (hN₀_sub (hS₀_sub hx))).1 rfl
  have hdisj_SW : Disjoint S₀ W₀ := Finset.disjoint_left.mpr fun _ hvS hvW ↦
    (Finset.mem_sdiff.mp hvW).2 (Finset.mem_insert_of_mem hvS)
  have hsplit_prob := inhomogeneousRandomMeasure_real_inter_eq_mul_of_split (P.edgeProb p_n n)
    (W₀.biUnion fun y ↦ S₀.image (s(·, y)))
    (fun _ he ↦ let ⟨_, hyW, hey⟩ := Finset.mem_biUnion.mp he
      let ⟨_, hvS, h⟩ := Finset.mem_image.mp hey
      h ▸ Sym2.mk_isDiag_iff.not.mpr fun h' ↦ Finset.disjoint_left.mp hdisj_SW hvS (h' ▸ hyW))
    (A := {G | ∀ y, G.Adj x y ↔ y ∈ N₀})
    (B := {G | (bipartiteNeighborCount S₀ W₀ G : ℝ) ≤ Real.log n})
    (fun G₁ G₂ hext ↦ forall_congr' fun z ↦ by
      simpa [SimpleGraph.mem_edgeSet] using hext s(x, z) fun hz ↦
        let ⟨_, hyW, hez⟩ := Finset.mem_biUnion.mp hz
        let ⟨_, hvS, heq⟩ := Finset.mem_image.mp hez
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hxS₀ (h.1 ▸ hvS))
          fun h ↦ (Finset.mem_sdiff.mp hyW).2 (h.2 ▸ Finset.mem_insert_self x S₀))
    (fun G₁ G₂ hext ↦ by
      suffices bipartiteNeighborCount S₀ W₀ G₁ = bipartiteNeighborCount S₀ W₀ G₂ by simp [this]
      simp only [bipartiteNeighborCount_def]; congr 1; ext y; simp only [Finset.mem_filter]
      exact and_congr_right fun hyW ↦ exists_congr fun v ↦ and_congr_right fun hvS ↦ by
        simpa [SimpleGraph.mem_edgeSet] using
          hext s(v, y) (Finset.mem_biUnion.mpr ⟨y, hyW, Finset.mem_image_of_mem _ hvS⟩))
  let X : W₀ → SimpleGraph (P.Vertex n) → ℝ := fun y ↦
    ({G : SimpleGraph (P.Vertex n) | ∃ v ∈ S₀, G.Adj v y.1}).indicator fun _ ↦ 1
  have hindep :=
    iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure (P.edgeProb p_n n) hdisj_SW
  have hX_meas : ∀ y ∈ (Finset.univ : Finset W₀), AEMeasurable (X y) μ :=
    fun y _ ↦ (measurable_const.indicator (measurableSet_exists_adj S₀ y.1)).aemeasurable
  have hX_01 : ∀ y ∈ (Finset.univ : Finset W₀), ∀ᵐ G ∂μ, X y G ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ Eventually.of_forall fun G ↦ by by_cases hG : ∃ v ∈ S₀, G.Adj v y.1 <;> simp [X, hG]
  have hsum_X : ∀ G, ∑ y : W₀, X y G = (bipartiteNeighborCount S₀ W₀ G : ℝ) := fun G ↦
    (Finset.sum_coe_sort W₀ fun y ↦ ({G' : SimpleGraph (P.Vertex n) |
      ∃ v ∈ S₀, G'.Adj v y}.indicator (fun _ ↦ (1 : ℝ)) G)).trans
      (bipartiteNeighborCount_eq_sum_indicator S₀ W₀ G).symm
  have hmean_y : ∀ y : W₀, (3 / 4 : ℝ) * ∑ v ∈ S₀, P.c v.type y.1.type * p_n ≤ μ[X y] := fun y ↦ by
    let qy : ℝ := ∑ v ∈ S₀, P.c v.type y.1.type * p_n
    have hqy_nn : 0 ≤ qy := Finset.sum_nonneg fun v _ ↦ mul_nonneg (P.hc_nonneg _ _) hp_nn
    have hqy_half : qy ≤ 1 / 2 := (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
      (c_le_maxC P _ _) hp_nn).trans (by simpa [Finset.sum_const, hS₀_card, mul_assoc] using hKp)
    have hprob_y : μ.real {G : SimpleGraph (P.Vertex n) | ∃ v ∈ S₀, G.Adj v y.1} =
        1 - ∏ v ∈ S₀, (1 - P.c v.type y.1.type * p_n) := by
      rw [← compl_compl {G : SimpleGraph (P.Vertex n) | ∃ v ∈ S₀, G.Adj v y.1},
        probReal_compl_eq_one_sub (measurableSet_exists_adj S₀ y.1).compl,
        show {G : SimpleGraph (P.Vertex n) | ∃ v ∈ S₀, G.Adj v y.1}ᶜ =
          {G | ∀ v ∈ S₀, ∀ z ∈ ({y.1} : Finset (P.Vertex n)), ¬ G.Adj v z} by ext G; simp,
        show μ = P.measure (fun _ ↦ p_n) n from rfl, P.measure_def,
        inhomogeneousRandomMeasure_real_no_edge_between _ (hdisj_SW.mono_right
          (Finset.singleton_subset_iff.mpr y.2)), Finset.prod_singleton]
      congr 1; exact Finset.prod_congr rfl fun v _ ↦ by
        rw [P.edgeProb_mk, clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg _ _) hp_nn,
          (mul_le_mul_of_nonneg_right (c_le_maxC P _ _) hp_nn).trans hmax⟩]
    have hprod_le : ∏ v ∈ S₀, (1 - P.c v.type y.1.type * p_n) ≤ Real.exp (-qy) :=
      (Finset.prod_le_prod₀ (g := fun v ↦ Real.exp (-(P.c v.type y.1.type * p_n)))
        (fun _ _ ↦ sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
          (c_le_maxC P _ _) hp_nn).trans hmax)) fun v _ ↦ by
          linarith [Real.add_one_le_exp (-(P.c v.type y.1.type * p_n))]).trans_eq (by
        dsimp only [qy]; rw [← Real.exp_sum, Finset.sum_neg_distrib])
    dsimp only [X, μ]; rw [show (fun _ ↦ (1 : ℝ)) = (1 : SimpleGraph (P.Vertex n) → ℝ) from rfl,
      integral_indicator_one (measurableSet_exists_adj S₀ y.1), hprob_y]
    nlinarith [show (-qy) ^ 2 = qy ^ 2 by ring,
      exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr hqy_nn)]
  let μ_Z : ℝ := ∑ y : W₀, μ[X y]
  have hμZ_ge : 24 * Real.log n ≤ μ_Z := by
    have hW₀_c : ∀ v ∈ S₀, (1 / 2 : ℝ) * (n : ℝ) * P.bMin ≤ ∑ y ∈ W₀, P.c v.type y.type := by
      intro v _; have h1 := sum_compl_c_ge P n (insert x S₀) v.type
      rw [show (insert x S₀)ᶜ = W₀ by ext y; simp [W₀], Finset.card_insert_of_notMem hxS₀,
        hS₀_card, Nat.cast_add, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_left (P.bMin_le_bVec v.type) hnr.le]
    have hsum_c : 24 * Real.log n ≤ (3 / 4 : ℝ) * ∑ v ∈ S₀, (∑ y ∈ W₀, P.c v.type y.type) * p_n :=
      ((mul_le_mul_of_nonneg_right (by linarith : 24 ≤ (3 / 8 : ℝ) * (K * (α * P.bMin)))
        (Real.log_nonneg (by exact_mod_cast hn.le))).trans_eq (by
          rw [Finset.sum_const, hS₀_card, nsmul_eq_mul]; dsimp only [p_n]
          field_simp [hnr.ne']; ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun v hv ↦ mul_le_mul_of_nonneg_right (hW₀_c v hv) hp_nn) (by norm_num))
    refine hsum_c.trans ((le_of_eq ?_).trans (Finset.sum_le_sum fun y _ ↦ hmean_y y))
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_coe_sort W₀]
  refine (measureReal_mono (fun G ⟨hN, hY⟩ ↦ ⟨hN, (Nat.cast_le.mpr
    (bipartiteNeighborCount_le_twoBallSet_card fun v hv ↦ (hN v).mpr (hS₀_sub hv))).trans hY⟩ :
    {G | (∀ y, G.Adj x y ↔ y ∈ N₀) ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n} ⊆
    {G | ∀ y, G.Adj x y ↔ y ∈ N₀} ∩ {G | (bipartiteNeighborCount S₀ W₀ G : ℝ) ≤ Real.log n})
    (measure_ne_top _ _)).trans ?_
  change μ.real _ ≤ _; dsimp only [μ, p_n]; rw [P.measure_def, hsplit_prob]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono (fun G hG ↦ by
    simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hsum_X G]; linarith :
    {G : SimpleGraph (P.Vertex n) | (bipartiteNeighborCount S₀ W₀ G : ℝ) ≤ Real.log n} ⊆
    {G | ∑ y : W₀, X y G ≤ (1 - 1 / 2) * μ_Z}) (measure_ne_top _ _)).trans
    ((hindep.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 (by norm_num)).trans (by
      rw [Real.rpow_def_of_pos hnr]; refine Real.exp_le_exp.mpr ?_
      dsimp only [μ_Z, X, μ] at hμZ_ge; rw [P.measure_def] at hμZ_ge; linarith))) measureReal_nonneg

/-- **Inequality**: when `1 < α * P.bMin`, `P((twoBallSet G x).card ≤ log n)`
is `o(n^{-1})` uniformly (`N(x)`-edge splitting & `MultiplicativeChernoff`). -/
theorem prob_twoBall_card_le_log_le (P : GraphModelParams) (hb : 0 < P.bMin)
    {α : ℝ} (hα : 1 < α * P.bMin) : ∀ᶠ n in atTop, ∀ x : P.Vertex n,
    (P.measure (fun m ↦ α * Real.log m / m) n).real
        {G : SimpleGraph (P.Vertex n) | ((twoBallSet G x).card : ℝ) ≤ Real.log n} ≤
      2 * (n : ℝ) ^ (-(1 + min ((α * P.bMin - 1) / 2) (1 / 2))) := by
  classical
  let η : ℝ := (α * P.bMin - 1) / 2; let ε₀ : ℝ := min η (1 / 2)
  have hα_pos : 0 < α := pos_of_mul_pos_left (zero_lt_one.trans hα) hb.le
  let K : ℕ := ⌈64 / (α * P.bMin)⌉₊ + 1
  have hK_bound : (64 : ℝ) < (K : ℝ) * (α * P.bMin) := (div_lt_iff₀ (zero_lt_one.trans hα)).mp
    (by dsimp only [K]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (64 / (α * P.bMin))])
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  have hKp0 : Tendsto (fun n ↦ (K : ℝ) * maxC P * p n) atTop (𝓝 0) := by
    simpa using (tendsto_alpha_log_div_nat α).const_mul ((K : ℝ) * maxC P)
  have hmax0 : Tendsto (fun n ↦ maxC P * p n) atTop (𝓝 0) := by
    simpa using (tendsto_alpha_log_div_nat α).const_mul (maxC P)
  filter_upwards [eventually_gt_atTop 1, prob_degree_le_le_of_critical_above P hb hα K,
    hKp0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hmax0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hb).eventually_ge_atTop
      (2 * ((P.m + (K + 1) : ℝ) * maxC P))] with n hn hdeg hKp hmax hn_big x
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); let μ := P.measure p n
  let F_x := (Finset.univ.erase x).powerset.filter fun N₀ ↦ K < N₀.card
  have hfib_sum_le : μ.real {G | K < G.degree x ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n} ≤
      (n : ℝ) ^ (-3 : ℝ) := by
    refine ((measureReal_mono (fun G ⟨hKd, hY⟩ ↦ Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun y hy ↦ Finset.mem_erase.mpr ⟨(G.ne_of_adj
          ((G.mem_neighborFinset x y).mp hy)).symm, Finset.mem_univ _⟩, by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]⟩)
        ⟨fun y ↦ (G.mem_neighborFinset x y).symm, hY⟩ :
        {G : SimpleGraph (P.Vertex n) | K < G.degree x ∧
          ((twoBallSet G x).card : ℝ) ≤ Real.log n} ⊆ ⋃ N₀ ∈ F_x,
          {G | (∀ y, G.Adj x y ↔ y ∈ N₀) ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n})
      (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (μ := μ) F_x _)).trans
      (((Finset.sum_le_sum fun N₀ hN₀ ↦ prob_twoBall_fiber_bound P hα_pos hn hK_bound hKp hmax
        hn_big x (Finset.mem_powerset.mp (Finset.mem_filter.mp hN₀).1)
        (Finset.mem_filter.mp hN₀).2).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_of_le_one_left (Real.rpow_nonneg hnr.le _) ?_))
    rw [← measureReal_biUnion_finset (fun N₁ _ N₂ _ hne ↦ Set.disjoint_left.mpr fun G h1 h2 ↦
      hne (Finset.ext fun y ↦ (h1 y).symm.trans (h2 y))) fun _ _ ↦ (Set.toFinite _).measurableSet]
    exact measureReal_le_one
  have h1_le : μ.real {G | G.degree x ≤ K} ≤ (n : ℝ) ^ (-(1 + ε₀)) :=
    (hdeg x).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le)
      (by have : ε₀ ≤ η := min_le_left _ _; dsimp only [η] at *; linarith))
  have h2_le : μ.real {G | K < G.degree x ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n} ≤
      (n : ℝ) ^ (-(1 + ε₀)) := hfib_sum_le.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn.le) (by have : ε₀ ≤ 1 / 2 := min_le_right _ _; linarith))
  exact (measureReal_mono (fun G hG ↦ (le_or_gt (G.degree x) K).elim Or.inl fun hk ↦ Or.inr
    ⟨hk, hG⟩) (measure_ne_top _ _)).trans ((measureReal_union_le
    {G | G.degree x ≤ K} {G | K < G.degree x ∧ ((twoBallSet G x).card : ℝ) ≤ Real.log n}).trans
    (by linarith))

end SupercriticalLocal

/-! ### 3. Non-vacuity witness -/

section Witnesses

/-- Concrete witness verifying `isolatedTypeCount`, `twoBallSet`, and `isolatedTypeProb`. -/
theorem exists_connectivityLocal_witness :
    let l0 : Fin sampleTwoTypeParams.m := ⟨0, sampleTwoTypeParams.hm⟩
    let ha0 : sampleTwoTypeParams.a l0 = 1 := rfl
    let x0 : sampleTwoTypeParams.Vertex 1 := sampleTwoTypeParams.mkVertex 1 l0 ⟨0, by simp [ha0]⟩
    (isolatedTypeCount sampleTwoTypeParams 1 l0 ⊥ = 1) ∧
      (twoBallSet (⊥ : SimpleGraph (sampleTwoTypeParams.Vertex 1)) x0 = {x0}) ∧
      ((sampleTwoTypeParams.measure (fun _ ↦ 1 / 2) 1).real
        {G : SimpleGraph (sampleTwoTypeParams.Vertex 1) | G.IsIsolated x0} =
        isolatedTypeProb sampleTwoTypeParams (1 / 2) 1 l0) := by
  refine ⟨?_, by ext y; simp, prob_isIsolated_eq sampleTwoTypeParams (1 / 2) 1 _ rfl⟩
  rw [isolatedTypeCount_def, show @Finset.filter (sampleTwoTypeParams.Vertex 1)
      (fun x ↦ (⊥ : SimpleGraph (sampleTwoTypeParams.Vertex 1)).IsIsolated x)
      (Classical.decPred _) (sampleTwoTypeParams.typeSet 1 _) =
      sampleTwoTypeParams.typeSet 1 _ by classical rw [Finset.filter_eq_self]; simp,
    GraphModelParams.card_typeSet, GraphModelParams.typeCard_def,
    show sampleTwoTypeParams.a ⟨0, sampleTwoTypeParams.hm⟩ = 1 from rfl]; norm_num

end Witnesses

end Papers.arxiv_2411_02898

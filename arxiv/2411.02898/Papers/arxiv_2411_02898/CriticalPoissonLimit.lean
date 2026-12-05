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

public import PaperLib.Probability.Moments.Central
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_02898.CriticalPoisson
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Critical Connectivity Poisson Limit and Giant-Plus-Isolates Decomposition

Formalizes the Poisson limit for isolated vertices and critical connectivity theorem for
finite-type inhomogeneous random graphs `G(n, m, a, c, p(n))` (`n * b * p(n) - log n → c`) under
standard Lean axioms:
1. `isolatedVertexCount`: definition, `G.degree x = 0 ↔ componentSize G x = 1`, measurability.
2. `criticalPoissonRate`: `(∑_{b_k = b} a_k) * exp (-c)` with strict positivity.
3. `tendsto_factorialMoment_isolatedVertexCount` and Theorem 4.3 (`thm_poisson`): weak
   convergence in `ProbabilityMeasure ℕ` and `tvDist` convergence to `poissonMeasure`.
4. Theorem 1.11 (`main_thm_critical_connectivity`) and Remark 4.4
   (`tendsto_prob_connected_critical`): giant-plus-isolates decomposition, `|C_1(G)| ~ (∑ a_k) n`,
   Poisson limit, and connectivity probability `exp (-criticalPoissonRate P c)`.
5. `exists_critical_connectivity_witness`: witness on `sampleTwoTypeParams`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898v1`):
* Section 1, `\label{main thm: critical connectivity}`: `main_thm_critical_connectivity`.
* Section 4.3, `\label{thm: poisson}` and Remark: `criticalPoissonRate`,
  `tendsto_factorialMoment_isolatedVertexCount`, `thm_poisson`, `tendsto_prob_connected_critical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset NNReal Nat ProbabilityTheory Topology

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Isolated vertex count and degree-zero component equivalence -/
/-- Number of isolated (degree-zero) vertices in a finite simple graph `G`. -/
noncomputable def isolatedVertexCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Finset.card V (@Finset.filter V (fun x ↦ G.IsIsolated x) (Classical.decPred _) Finset.univ)
/-- Definitional unfolding of `isolatedVertexCount`. -/
theorem isolatedVertexCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    isolatedVertexCount G = @Finset.card V (@Finset.filter V (fun x ↦ G.IsIsolated x)
      (Classical.decPred _) Finset.univ) := by unfold isolatedVertexCount; rfl
/-- Characterization of `isolatedVertexCount` via `G.degree x = 0`. -/
theorem isolatedVertexCount_eq_card_degree_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [∀ x, Fintype (G.neighborSet x)] [DecidablePred fun x ↦ G.degree x = 0] :
    isolatedVertexCount G = (Finset.univ.filter fun x ↦ G.degree x = 0).card := by
  rw [isolatedVertexCount_def]; congr 1; ext x; simp [SimpleGraph.degree_eq_zero]
/-- A vertex `x` is isolated iff its connected component has cardinality `1`. -/
theorem isIsolated_iff_componentSize_eq_one {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    G.IsIsolated x ↔ componentSize G x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h1 y hadj ↦ ?_⟩
  · rw [componentSize_def, show (G.connectedComponentMk x).supp = {x} by
      ext y; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨w⟩ ↦ by cases w.reverse with | nil => rfl | cons h _ => exact (hx _ h).elim,
        fun h ↦ by subst h; rfl⟩, Set.ncard_singleton]
  · have h2 : 2 ≤ componentSize G x := by
      rw [componentSize_def]; exact (Set.ncard_pair (G.ne_of_adj hadj)).symm.trans_le
        (Set.ncard_le_ncard (fun z hz ↦ hz.elim (fun h ↦ h ▸
          ConnectedComponent.connectedComponentMk_mem) fun h ↦
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr
            (h ▸ hadj.symm.reachable))) (Set.toFinite _))
    omega
/-- A vertex `x` has degree `0` iff its connected component has cardinality `1`. -/
theorem degree_eq_zero_iff_componentSize_eq_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (x : V) [Fintype (G.neighborSet x)] : G.degree x = 0 ↔ componentSize G x = 1 :=
  (SimpleGraph.degree_eq_zero (G := G) (v := x)).trans (isIsolated_iff_componentSize_eq_one G x)
/-- Characterization of `isolatedVertexCount` as the number of vertices in size-1 components. -/
theorem isolatedVertexCount_eq_card_filter_componentSize_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) : isolatedVertexCount G = @Finset.card V
      (@Finset.filter V (fun x ↦ componentSize G x = 1) (Classical.decPred _) Finset.univ) := by
  rw [isolatedVertexCount_def]; congr 1; ext x; simp [isIsolated_iff_componentSize_eq_one]
/-- `isolatedVertexCount G` is bounded by `Fintype.card V`. -/
theorem isolatedVertexCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    isolatedVertexCount G ≤ Fintype.card V := by
  rw [isolatedVertexCount_def, ← Finset.card_univ (α := V)]
  exact @Finset.card_filter_le V Finset.univ (fun x ↦ G.IsIsolated x) (Classical.decPred _)
/-- Expressing `isolatedVertexCount G` as a sum of `ℕ`-valued indicators over `V`. -/
theorem isolatedVertexCount_eq_sum_indicator_nat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    isolatedVertexCount G = ∑ x : V,
      ({G' : SimpleGraph V | G'.IsIsolated x}).indicator (1 : SimpleGraph V → ℕ) G := by
  classical rw [isolatedVertexCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : G.IsIsolated x <;> simp [hx]
/-- Expressing `(isolatedVertexCount G : ℝ)` as a sum of `ℝ`-valued indicators over `V`. -/
theorem isolatedVertexCount_eq_sum_indicator {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (isolatedVertexCount G : ℝ) = ∑ x : V,
      ({G' : SimpleGraph V | G'.IsIsolated x}).indicator (1 : SimpleGraph V → ℝ) G := by
  classical rw [isolatedVertexCount_eq_sum_indicator_nat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : G.IsIsolated x <;> simp [hx]
private lemma measurableSet_isIsolated {V : Type*} [Countable V] (x : V) :
    MeasurableSet {G : SimpleGraph V | G.IsIsolated x} := by
  rw [show {G : SimpleGraph V | G.IsIsolated x} = ⋂ y : V, {G | ¬ G.Adj x y} by
    ext G; simp [SimpleGraph.IsIsolated]]
  exact MeasurableSet.iInter fun y ↦
    (measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id x y)).compl
/-- Measurability of `isolatedVertexCount : SimpleGraph V → ℕ`. -/
@[fun_prop] theorem measurable_isolatedVertexCount {V : Type*} [Fintype V] :
    Measurable (isolatedVertexCount (V := V)) := by
  rw [funext (isolatedVertexCount_eq_sum_indicator_nat (V := V))]
  exact Finset.measurable_sum _ fun x _ ↦ measurable_const.indicator (measurableSet_isIsolated x)
/-- Measurability of `G ↦ (isolatedVertexCount G : ℝ)`. -/
@[fun_prop] theorem measurable_natCast_isolatedVertexCount {V : Type*} [Fintype V] :
    Measurable (fun G : SimpleGraph V ↦ (isolatedVertexCount G : ℝ)) :=
  measurable_from_top.comp measurable_isolatedVertexCount
noncomputable instance instIsProbabilityMeasureMapIsolatedVertexCount (P : GraphModelParams)
    (p : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure ((P.measure p n).map isolatedVertexCount) :=
  (Measure.isProbabilityMeasure_map_iff measurable_isolatedVertexCount.aemeasurable).mpr
    inferInstance

/-! ### 2. Critical Poisson rate -/
/-- Limiting Poisson parameter `A * exp (-c)` where `A = ∑_{b_k = b} a_k`. -/
noncomputable def criticalPoissonRate (P : GraphModelParams) (c : ℝ) : ℝ≥0 :=
  ⟨(∑ k ∈ Finset.univ.filter (fun k ↦ P.bVec k = P.bMin), P.a k) * Real.exp (-c),
    mul_nonneg (Finset.sum_nonneg fun k _ ↦ (P.ha k).le) (Real.exp_nonneg _)⟩
/-- Definitional unfolding of `criticalPoissonRate`. -/
theorem criticalPoissonRate_def (P : GraphModelParams) (c : ℝ) : criticalPoissonRate P c =
    ⟨(∑ k ∈ Finset.univ.filter (fun k ↦ P.bVec k = P.bMin), P.a k) * Real.exp (-c),
      mul_nonneg (Finset.sum_nonneg fun k _ ↦ (P.ha k).le) (Real.exp_nonneg _)⟩ := by
  unfold criticalPoissonRate; rfl
/-- Real coercion of `criticalPoissonRate`. -/
@[simp] theorem criticalPoissonRate_coe (P : GraphModelParams) (c : ℝ) :
    (criticalPoissonRate P c : ℝ) =
      (∑ k ∈ Finset.univ.filter (fun k ↦ P.bVec k = P.bMin), P.a k) * Real.exp (-c) :=
  congrArg NNReal.toReal (criticalPoissonRate_def P c)
/-- Strict positivity of `criticalPoissonRate P c` for every `GraphModelParams` and `c : ℝ`. -/
theorem criticalPoissonRate_pos (P : GraphModelParams) (c : ℝ) : 0 < criticalPoissonRate P c := by
  rw [← NNReal.coe_pos, criticalPoissonRate_coe]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.bVec
  exact mul_pos (Finset.sum_pos' (fun k _ ↦ (P.ha k).le) ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [P.bMin_def, hk₀]⟩, P.ha k₀⟩) (Real.exp_pos _)

/-! ### 3. Falling factorial moment convergence and Theorem 4.3 (`thm_poisson`) -/
private lemma critical_prob_decay (P : GraphModelParams) (hb : 0 < P.bMin) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ 2) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 ≤ p n ∧ P.maxInteraction * p n ≤ 1 / 2) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hp0 : Tendsto p atTop (𝓝 0) := (by
    simpa using ((hp.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      tendsto_natCast_atTop_atTop)).add hlog).div_const P.bMin : Tendsto (fun n : ℕ ↦
      (((n : ℝ) * P.bMin * p n - Real.log n) * (n : ℝ)⁻¹ + Real.log n / n) / P.bMin)
      atTop (𝓝 0)).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hb.ne']; ring)
  have hC0 : Tendsto (fun n : ℕ ↦ P.maxInteraction * p n) atTop (𝓝 0) := by
    simpa using hp0.const_mul P.maxInteraction
  have hev_p : ∀ᶠ n in atTop, 0 ≤ p n ∧ P.maxInteraction * p n ≤ 1 / 2 ∧
      p n ≤ 2 * Real.log n / (P.bMin * n) := by
    filter_upwards [eventually_gt_atTop 0, hp.eventually (Ioo_mem_nhds (by linarith : c - 1 < c)
        (by linarith : c < c + 1)), hC0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (max (2 - c) (c + 1)))] with n hn ⟨hlo, hhi⟩ hCp hlogM
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ⟨h1, h2⟩ : 2 - c < Real.log n ∧ c + 1 < Real.log n := max_lt_iff.mp hlogM
    refine ⟨by nlinarith [mul_pos hnr hb], hCp, (le_div_iff₀ (mul_pos hb hnr)).mpr ?_⟩
    linarith [show p n * (P.bMin * n) = (n : ℝ) * P.bMin * p n by ring]
  refine ⟨hp0, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa using ((by simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2
      one_ne_zero).comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦
      (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0)).const_mul (4 / P.bMin ^ 2)))
    (Eventually.of_forall fun _ ↦ by positivity) ?_, hev_p.mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  filter_upwards [eventually_gt_atTop 0, hev_p] with n hn ⟨hp_nn, _, hp_le⟩
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_nn hp_le 2) hnr.le).trans_eq ?_
  field_simp [hnr.ne', hb.ne']; ring
private lemma neg_sub_two_sq_le_log_one_sub {q : ℝ} (hq : q ≤ 1 / 2) :
    -q - 2 * q ^ 2 ≤ Real.log (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1q); rw [Real.log_inv] at hlog
  have hdiv : (1 - q)⁻¹ - 1 = q + q ^ 2 / (1 - q) := by field_simp [h1q.ne']; ring
  have hle : q ^ 2 / (1 - q) ≤ 2 * q ^ 2 := by rw [div_le_iff₀ h1q]; nlinarith [sq_nonneg q]
  linarith
private noncomputable def starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Finset (Sym2 V) := (Finset.univ.erase x).image fun y ↦ s(x, y)
private lemma mem_starEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {x : V} {e : Sym2 V} :
    e ∈ starEdges x ↔ ∃ y, y ≠ x ∧ s(x, y) = e := by simp [starEdges, and_comm]
private lemma starEdges_nonDiag {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    ∀ e ∈ starEdges x, ¬ e.IsDiag := fun e he ↦ by
  obtain ⟨y, hy, rfl⟩ := mem_starEdges_iff.mp he; exact Sym2.mk_isDiag_iff.not.mpr hy.symm
private lemma prod_starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) (f : Sym2 V → ℝ) :
    ∏ e ∈ starEdges x, f e = ∏ y ∈ Finset.univ.erase x, f s(x, y) := Finset.prod_image fun
  _ ha _ _ heq ↦ (Sym2.eq_iff.mp heq).elim (·.2) fun ⟨_, h⟩ ↦ ((Finset.mem_erase.mp ha).1 h).elim
private noncomputable def isoProb (P : GraphModelParams) (p : ℝ) (n : ℕ) (k : Fin P.m) : ℝ :=
  ∏ l : Fin P.m,
    (1 - (clampedProb (P.c k l * p) : ℝ)) ^ (P.typeCard n l - if l = k then 1 else 0)
private lemma prod_starEdges_eq_isoProb (P : GraphModelParams) (p : ℝ) (n : ℕ) (x : P.Vertex n) :
    ∏ e ∈ starEdges x, (1 - (P.edgeProb p n e : ℝ)) = isoProb P p n x.type := by
  rw [prod_starEdges, show Finset.univ.erase x = Finset.univ.biUnion fun l ↦
      (P.typeSet n l).erase x by
    ext y; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, P.mem_typeSet_iff,
      and_true, true_and]; exact ⟨fun hy ↦ ⟨y.type, hy, rfl⟩, fun ⟨_, hy, _⟩ ↦ hy⟩,
    Finset.prod_biUnion (fun l _ j _ hlj ↦ (P.disjoint_typeSet n hlj).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)), isoProb]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Finset.prod_congr rfl (fun y hy ↦ by rw [P.edgeProb_mk,
    (P.mem_typeSet_iff n l y).mp (Finset.mem_of_mem_erase hy)]), Finset.prod_const]; congr 1
  by_cases hlk : l = x.type
  · subst hlk; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Finset.card_erase_of_mem ((P.mem_typeSet_iff n _ x).mpr rfl), P.card_typeSet]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hlk h).elim), Finset.erase_eq_of_notMem
      (by rw [P.mem_typeSet_iff]; exact Ne.symm hlk), P.card_typeSet, Nat.sub_zero]
private lemma tendsto_nat_mul_isoProb (P : GraphModelParams) (hb : 0 < P.bMin) {c : ℝ}
    {p : ℕ → ℝ} (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c))
    (k : Fin P.m) : Tendsto (fun n : ℕ ↦ (n : ℝ) * isoProb P (p n) n k) atTop
      (𝓝 (if P.bVec k = P.bMin then Real.exp (-c) else 0)) := by
  obtain ⟨hp0, hnp2, hev_p⟩ := critical_prob_decay P hb hp
  let Nl (l : Fin P.m) (n : ℕ) : ℕ := P.typeCard n l - if l = k then 1 else 0
  let term (l : Fin P.m) (n : ℕ) : ℝ :=
    (Nl l n : ℝ) * Real.log (1 - P.c k l * p n) + (P.a l * n) * (P.c k l * p n)
  let errSum : ℕ → ℝ := fun n ↦ ∑ l : Fin P.m, term l n
  have herr0 : Tendsto errSum atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' Finset.univ term (fun _ ↦ 0) fun l _ ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by
          simpa using (hnp2.const_mul (2 * P.a l * P.c k l ^ 2)).add
            ((hp0.const_mul (P.c k l)).const_mul 2) : Tendsto (fun n : ℕ ↦ (2 * P.a l *
            P.c k l ^ 2) * ((n : ℝ) * (p n) ^ 2) + 2 * (P.c k l * p n)) atTop (𝓝 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop 0, P.eventually_typeCard_pos l, hev_p] with
        n hn hlc ⟨hp_nn, hCp⟩
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hq_nn : 0 ≤ P.c k l * p n := mul_nonneg (P.hc_nonneg k l) hp_nn
      have hq_half := (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction k l) hp_nn).trans hCp
      have hNl_le : (Nl l n : ℝ) ≤ P.a l * n := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
        (by rw [P.typeCard_def]; exact Nat.floor_le (mul_nonneg (P.ha l).le hnr.le))
      have hNl_diff : |(Nl l n : ℝ) - P.a l * n| ≤ 2 := by
        have hfl : P.a l * n - 1 < (P.typeCard n l : ℝ) := by
          rw [P.typeCard_def]; linarith [Nat.lt_floor_add_one (P.a l * n)]
        have hsub : (P.typeCard n l : ℝ) - 1 ≤ (Nl l n : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_sub hlc]
          exact_mod_cast (by dsimp [Nl]; split_ifs <;> omega : P.typeCard n l - 1 ≤ Nl l n)
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, show term l n = (Nl l n : ℝ) * (Real.log (1 - P.c k l * p n) +
        P.c k l * p n) + ((Nl l n : ℝ) - P.a l * n) * (-(P.c k l * p n)) by
        dsimp only [term]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by
        rw [abs_mul, abs_neg, abs_of_nonneg hq_nn]
        exact mul_le_mul_of_nonneg_right hNl_diff hq_nn))
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (Nl l n : ℝ) * |Real.log (1 - P.c k l * p n) + P.c k l * p n|
          ≤ (P.a l * n) * (2 * (P.c k l * p n) ^ 2) := mul_le_mul hNl_le (abs_le.mpr ⟨by
              linarith [neg_sub_two_sq_le_log_one_sub hq_half], by
                linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - P.c k l * p n),
                  sq_nonneg (P.c k l * p n)]⟩) (abs_nonneg _) (mul_nonneg (P.ha l).le hnr.le)
        _ = _ := by ring
  have hmain_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * P.bVec k * p n + Real.log n))
      atTop (𝓝 (if P.bVec k = P.bMin then Real.exp (-c) else 0)) := by
    by_cases hk : P.bVec k = P.bMin
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
      exact Real.continuous_exp.continuousAt.tendsto.comp (hp.neg.congr fun n ↦ by rw [hk]; ring)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]; let α : ℝ := P.bVec k / P.bMin
      refine Real.tendsto_exp_atBot.comp (((hp.const_mul (-α)).add_atBot
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
          (neg_lt_zero.mpr (sub_pos.mpr ((one_lt_div hb).mpr (lt_of_le_of_ne
            (P.bMin_le_bVec k) (Ne.symm hk))))))).congr fun n ↦ ?_)
      dsimp only [α, Function.comp_def]; field_simp [hb.ne']; ring
  have herr_exp : Tendsto (fun n : ℕ ↦ Real.exp (errSum n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp herr0
  refine (by simpa using hmain_exp.mul herr_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) *
    P.bVec k * p n + Real.log n) * Real.exp (errSum n)) atTop _).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hev_p] with n hn ⟨hp_nn, hCp⟩
  have hiso_eq : isoProb P (p n) n k =
      Real.exp (∑ l : Fin P.m, (Nl l n : ℝ) * Real.log (1 - P.c k l * p n)) := by
    rw [isoProb, Real.exp_sum]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hq_le := (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction k l) hp_nn).trans hCp
    rw [clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg k l) hp_nn, hq_le.trans (by norm_num)⟩,
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - P.c k l * p n), mul_comm]
  have herr_id : errSum n = ∑ l : Fin P.m, (Nl l n : ℝ) * Real.log (1 - P.c k l * p n) +
      (n : ℝ) * P.bVec k * p n := by
    dsimp only [errSum, term]; rw [Finset.sum_add_distrib, P.bVec_def, Finset.mul_sum,
      Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hiso_eq, ← Real.exp_add, herr_id, show -(n : ℝ) * P.bVec k * p n + Real.log n + _ =
    Real.log n + ∑ l : Fin P.m, (Nl l n : ℝ) * Real.log (1 - P.c k l * p n) by ring,
    Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn)]

private noncomputable def internalEdges {V : Type*} [DecidableEq V] {r : ℕ}
    (f : Fin r → V) (s : Finset (Fin r)) : Finset (Sym2 V) :=
  s.offDiag.image fun ij ↦ s(f ij.1, f ij.2)
private lemma prod_starEdges_biUnion {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {f : Fin r → V} (hf : Function.Injective f) (g : Sym2 V → ℝ) (s : Finset (Fin r)) :
    ∏ i ∈ s, ∏ e ∈ starEdges (f i), g e =
      (∏ e ∈ s.biUnion (fun i ↦ starEdges (f i)), g e) * (∏ e ∈ internalEdges f s, g e) := by
  induction s using Finset.induction_on with
  | empty => simp [internalEdges]
  | @insert i₀ s hi₀ ih =>
    have hinter : starEdges (f i₀) ∩ s.biUnion (fun i ↦ starEdges (f i)) =
        s.image (fun j ↦ s(f i₀, f j)) := by
      ext e; simp only [Finset.mem_inter, mem_starEdges_iff, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨?_, fun ⟨j, hj, he⟩ ↦ let hne : f j ≠ f i₀ := fun h ↦ hi₀ (hf h ▸ hj)
        ⟨⟨f j, hne, he⟩, ⟨j, hj, f i₀, hne.symm, he ▸ Sym2.eq_swap⟩⟩⟩
      rintro ⟨⟨_, _, rfl⟩, ⟨j, hj, _, _, heq⟩⟩; exact ⟨j, hj, (Sym2.eq_iff.mp heq).elim
        (fun ⟨h1, _⟩ ↦ (hi₀ (hf h1.symm ▸ hj)).elim) fun ⟨h1, _⟩ ↦ h1 ▸ rfl⟩
    have hint_eq : internalEdges f (insert i₀ s) =
        internalEdges f s ∪ s.image (fun j ↦ s(f i₀, f j)) := by
      ext e; simp only [internalEdges, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag,
        Finset.mem_insert]
      refine ⟨?_, fun h ↦ h.elim (fun ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, h⟩ ↦ ⟨(a, b), ⟨Or.inr ha,
        Or.inr hb, hab⟩, h⟩) fun ⟨j, hj, h⟩ ↦ ⟨(i₀, j), ⟨Or.inl rfl, Or.inr hj,
        fun (h : i₀ = j) ↦ hi₀ (h ▸ hj)⟩, h⟩⟩
      rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩; dsimp at ha hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> [exact (hab rfl).elim;
        exact Or.inr ⟨b, hb, rfl⟩; exact Or.inr ⟨a, ha, Sym2.eq_swap⟩;
        exact Or.inl ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩]
    have hdisj : Disjoint (internalEdges f s) (s.image (fun j ↦ s(f i₀, f j))) :=
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp he₁; obtain ⟨ha, hb, _⟩ :=
          Finset.mem_offDiag.mp hm; obtain ⟨j, _, heq⟩ := Finset.mem_image.mp he₂
        exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hi₀ (hf h.1 ▸ ha)) fun h ↦ hi₀ (hf h.1 ▸ hb)
    have hm := Finset.prod_union_inter (s₁ := starEdges (f i₀))
      (s₂ := s.biUnion (fun i ↦ starEdges (f i))) (f := g)
    rw [hinter] at hm; rw [Finset.prod_insert hi₀, ih, Finset.biUnion_insert, hint_eq,
      Finset.prod_union hdisj, ← mul_assoc, ← hm]; ring
private lemma tendsto_fiber_card_div_pow (P : GraphModelParams) {r : ℕ} (hr : 1 ≤ r)
    (κ : Fin r → Fin P.m) : Tendsto (fun n : ℕ ↦ (((Fintype.piFinset fun _ : Fin r ↦
      (Finset.univ : Finset (P.Vertex n))).filter fun f ↦ Function.Injective f ∧
        (fun i ↦ (f i).type) = κ).card : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 (∏ i : Fin r, P.a (κ i))) := by
  classical
  let S_all (n) : Finset (Fin r → P.Vertex n) := Fintype.piFinset fun i ↦ P.typeSet n (κ i)
  let S_inj : ∀ n, Finset (Fin r → P.Vertex n) := fun n ↦ (Fintype.piFinset fun _ : Fin r ↦
    (Finset.univ : Finset (P.Vertex n))).filter fun f ↦
      Function.Injective f ∧ (fun i ↦ (f i).type) = κ
  have hsub : ∀ n, S_inj n ⊆ S_all n := fun n f hf ↦ Fintype.mem_piFinset.mpr fun i ↦
    (P.mem_typeSet_iff n (κ i) (f i)).mpr (congrFun (Finset.mem_filter.mp hf).2.2 i)
  have hlim_all : Tendsto (fun n : ℕ ↦ ((S_all n).card : ℝ) / (n : ℝ) ^ r) atTop
      (𝓝 (∏ i : Fin r, P.a (κ i))) := (tendsto_finset_prod' Finset.univ (fun i n ↦
    (P.typeCard n (κ i) : ℝ) / n) (fun i ↦ P.a (κ i)) fun i _ ↦
      P.tendsto_typeCard_div_nat (κ i)).congr' ((eventually_gt_atTop 0).mono fun n _ ↦ by
    simp [S_all, Fintype.card_piFinset, P.card_typeSet, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have herr_lim : Tendsto (fun n : ℕ ↦ ((S_all n \ S_inj n).card : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using ((P.tendsto_totalVerts_div_nat.pow (r - 1)).const_mul (r * r : ℝ)).mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ (r * r : ℝ) * ((P.totalVerts n : ℝ) / n) ^ (r - 1) * (n : ℝ)⁻¹)
        atTop (𝓝 0)) (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let P_off := (Finset.univ : Finset (Fin r)).offDiag
    have hcov : S_all n \ S_inj n ⊆ P_off.biUnion fun p ↦ (S_all n).filter fun f ↦
        f p.1 = f p.2 := fun f hf ↦ by
      obtain ⟨hf_all, hf_not⟩ := Finset.mem_sdiff.mp hf
      obtain ⟨i, j, heq, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        by_contra! hinj; exact hf_not (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
          Finset.mem_univ _, hinj, funext fun i ↦
          (P.mem_typeSet_iff n (κ i) (f i)).mp (Fintype.mem_piFinset.mp hf_all i)⟩)
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, Finset.mem_filter.mpr ⟨hf_all, heq⟩⟩
    have hpair_le : ∀ p ∈ P_off, ((S_all n).filter fun f ↦ f p.1 = f p.2).card ≤
        (P.totalVerts n) ^ (r - 1) := fun p hp ↦ by
      let proj : {f // f ∈ (S_all n).filter fun f ↦ f p.1 = f p.2} →
          (↥(Finset.univ.erase p.2) → P.Vertex n) := fun x t ↦ x.1 t.1
      refine (Fintype.card_coe _).symm.trans_le ((Fintype.card_le_of_injective proj fun x y hxy ↦
        by ext i; by_cases hi : i = p.2
           · subst hi; rw [← (Finset.mem_filter.mp x.2).2, ← (Finset.mem_filter.mp y.2).2]
             exact congrFun hxy ⟨p.1, Finset.mem_erase.mpr
               ⟨(Finset.mem_offDiag.mp hp).2.2, Finset.mem_univ _⟩⟩
           · exact congrFun hxy ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩).trans_eq (by
        rw [Fintype.card_fun, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, P.card_vertex]))
    have hdiff_le : ((S_all n \ S_inj n).card : ℝ) ≤
        (r * r : ℝ) * (P.totalVerts n : ℝ) ^ (r - 1) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum hpair_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul]) |>.trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ P_off).trans_eq (by simp))))
    refine (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans_eq ?_
    rw [div_pow, show (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hr]]; field_simp [(Nat.cast_pos (α := ℝ).mpr hn).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_all.sub herr_lim)
    hlim_all (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hsub n))) (by positivity))
  rw [← sub_div]; refine div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr ?_) (by positivity)
  exact_mod_cast (Finset.card_sdiff_add_card_eq_card (hsub n)).symm.le

/-- **Factorial moment convergence of `isolatedVertexCount`**: in the critical regime
`n * bMin * p(n) - log n → c`, the `r`-th falling factorial moment converges to
`(criticalPoissonRate P c : ℝ) ^ r` for every `r : ℕ`. -/
theorem tendsto_factorialMoment_isolatedVertexCount (P : GraphModelParams) (hb : 0 < P.bMin)
    {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n ↦ factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r (P.measure p n))
      atTop (𝓝 ((criticalPoissonRate P c : ℝ) ^ r)) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos; · simp
  have hr : 1 ≤ r := hr_pos; obtain ⟨hp0, _, hev_p⟩ := critical_prob_decay P hb hp
  let δ : ℕ → ℝ := fun n ↦ (1 - P.maxInteraction * p n) ^ (r * r)
  have hC0 : Tendsto (fun n ↦ P.maxInteraction * p n) atTop (𝓝 0) := by
    simpa using hp0.const_mul P.maxInteraction
  have hδ1 : Tendsto δ atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hC0).pow (r * r)
  have hδ_inv : Tendsto (fun n ↦ (δ n)⁻¹) atTop (𝓝 1) := by simpa using hδ1.inv₀ one_ne_zero
  let S_inj (n) : Finset (Fin r → P.Vertex n) := (Fintype.piFinset fun _ : Fin r ↦
    (Finset.univ : Finset (P.Vertex n))).filter Function.Injective
  let prodTerm (n) (f : Fin r → P.Vertex n) : ℝ := ∏ i : Fin r, isoProb P (p n) n (f i).type
  let cyl (n : ℕ) (f : Fin r → P.Vertex n) : Set (SimpleGraph (P.Vertex n)) :=
    ⋂ i : Fin r, {G | G.IsIsolated (f i)}
  have hsum_κ : Tendsto (fun n ↦ ∑ f ∈ S_inj n, prodTerm n f) atTop
      (𝓝 ((criticalPoissonRate P c : ℝ) ^ r)) := by
    simp_rw [show ∀ n, ∑ f ∈ S_inj n, prodTerm n f = ∑ κ : Fin r → Fin P.m, (((S_inj n).filter
        fun f ↦ (fun i ↦ (f i).type) = κ).card : ℝ) * ∏ i : Fin r, isoProb P (p n) n (κ i) by
      intro n; rw [← Finset.sum_fiberwise_of_maps_to (s := S_inj n) (t := Finset.univ)
        (g := fun f i ↦ (f i).type) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun κ _ ↦ by rw [Finset.sum_congr rfl (fun f hf ↦
        Finset.prod_congr rfl fun i _ ↦ by rw [congrFun (Finset.mem_filter.mp hf).2 i]),
        Finset.sum_const, nsmul_eq_mul]]
    rw [criticalPoissonRate_coe, Finset.sum_mul, Finset.sum_filter, Fintype.sum_pow]
    refine tendsto_finset_sum' Finset.univ _ _ fun κ _ ↦ ?_
    rw [show (∏ i : Fin r, if P.bVec (κ i) = P.bMin then P.a (κ i) * Real.exp (-c) else 0) =
        (∏ i : Fin r, P.a (κ i)) * (∏ i : Fin r, if P.bVec (κ i) = P.bMin then Real.exp (-c)
          else 0) by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    refine ((tendsto_fiber_card_div_pow P hr κ).mul (tendsto_finset_prod' Finset.univ
      (fun i n ↦ (n : ℝ) * isoProb P (p n) n (κ i)) _ fun i _ ↦
        tendsto_nat_mul_isoProb P hb hp (κ i))).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [S_inj]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.filter_filter]
      field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  have hfac_eq : ∀ n, factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r (P.measure p n) =
      ∑ f ∈ S_inj n, (P.measure p n).real (cyl n f) := fun n ↦ by
    simp_rw [isolatedVertexCount_eq_sum_indicator_nat]
    exact factorialMoment_sum_indicator_eq_inj Finset.univ
      (fun x _ ↦ measurableSet_isIsolated x) r
  have hprod_id : ∀ n (f : Fin r → P.Vertex n), Function.Injective f → prodTerm n f =
      (P.measure p n).real (cyl n f) *
        ∏ e ∈ internalEdges f Finset.univ, (1 - (P.edgeProb (p n) n e : ℝ)) := fun n f hfinj ↦ by
    let E_f := (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ starEdges (f i))
    have hcyl : cyl n f = {G : SimpleGraph (P.Vertex n) | (∀ e ∈ (∅ : Finset
        (Sym2 (P.Vertex n))), e ∈ G.edgeSet) ∧ (∀ e ∈ E_f, e ∉ G.edgeSet)} := by
      ext G; simp only [cyl, Set.mem_iInter, Set.mem_ofPred_eq, SimpleGraph.IsIsolated, E_f,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.mem_biUnion,
        Finset.mem_univ, true_and, mem_starEdges_iff]
      exact ⟨fun hG e ⟨i, y, _, he⟩ ↦ he ▸ (mem_edgeSet G).not.mpr (hG i y),
        fun hG i y hadj ↦ hG s(f i, y) ⟨i, y, (G.ne_of_adj hadj).symm, rfl⟩
          ((mem_edgeSet G).mpr hadj)⟩
    rw [hcyl, P.measure_def, measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder
        (P.edgeProb (p n) n) (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun e he ↦
          let ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he; starEdges_nonDiag (f i) e hei)
        (Finset.disjoint_empty_left _), Finset.prod_empty, one_mul, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (P.edgeProb (p n) n e).2.2),
      ← prod_starEdges_biUnion hfinj _ Finset.univ]
    exact (Finset.prod_congr rfl fun i _ ↦ prod_starEdges_eq_isoProb P (p n) n (f i)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_κ
    (by simpa using hδ_inv.mul hsum_κ) ?_ ?_
  · filter_upwards [hev_p] with n _; rw [hfac_eq n]; refine Finset.sum_le_sum fun f hf ↦ ?_
    rw [hprod_id n f (Finset.mem_filter.mp hf).2]; exact mul_le_of_le_one_right measureReal_nonneg
      (Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (P.edgeProb (p n) n e).2.2)
        fun e _ ↦ sub_le_self 1 (P.edgeProb (p n) n e).2.1)
  · filter_upwards [hev_p] with n ⟨hp_nn, _⟩
    rw [hfac_eq n, Finset.mul_sum]; refine Finset.sum_le_sum fun f hf ↦ ?_
    rw [le_inv_mul_iff₀ (pow_pos (by linarith) _), mul_comm,
      hprod_id n f (Finset.mem_filter.mp hf).2]
    have hcard_int : (internalEdges f Finset.univ).card ≤ r * r :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp))
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by linarith)
      (by nlinarith [P.maxInteraction_nonneg, hp_nn]) hcard_int).trans ?_) measureReal_nonneg
    rw [← Finset.prod_const]; refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    linarith [(P.edgeProb_coe_le hp_nn n u v).trans
      (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction _ _) hp_nn)]
private lemma integrable_descPochhammer_isolatedVertexCount (P : GraphModelParams) (p : ℕ → ℝ)
    (n r : ℕ) : Integrable (fun G : SimpleGraph (P.Vertex n) ↦
      (descPochhammer ℝ r).eval (isolatedVertexCount G : ℝ)) (P.measure p n) := by
  simp_rw [descPochhammer_eval_eq_descFactorial]
  refine Integrable.of_bound ((measurable_from_top (f := fun k : ℕ ↦ (k.descFactorial r :
    ℝ))).comp measurable_isolatedVertexCount).aestronglyMeasurable ((P.totalVerts n : ℝ) ^ r)
    (Eventually.of_forall fun G ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Nat.descFactorial_le_pow _ r).trans
    (Nat.pow_le_pow_left ((isolatedVertexCount_le_card G).trans_eq (P.card_vertex n)) r)
private lemma integrable_isolatedVertexCount (P : GraphModelParams) (p : ℕ → ℝ) (n : ℕ) :
    Integrable (fun G : SimpleGraph (P.Vertex n) ↦ (isolatedVertexCount G : ℝ))
      (P.measure p n) :=
  Integrable.of_bound measurable_natCast_isolatedVertexCount.aestronglyMeasurable
    (P.totalVerts n : ℝ) (Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (isolatedVertexCount_le_card G).trans_eq (P.card_vertex n))

/-- Pointwise PMF convergence of `isolatedVertexCount` to
`poissonMeasure (criticalPoissonRate P c)`. -/
theorem tendsto_probReal_isolatedVertexCount_eq (P : GraphModelParams) (hb : 0 < P.bMin)
    {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) (q : ℕ) :
    Tendsto (fun n ↦ (P.measure p n).real {G | isolatedVertexCount G = q})
      atTop (𝓝 ((poissonMeasure (criticalPoissonRate P c)).real {q})) :=
  tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment
    (fun _ ↦ measurable_isolatedVertexCount.aemeasurable)
    (fun r ↦ Eventually.of_forall fun n ↦ integrable_descPochhammer_isolatedVertexCount P p n r)
    (tendsto_factorialMoment_isolatedVertexCount P hb hp) q

/-- Total-variation convergence of the law of `isolatedVertexCount` to
`poissonMeasure (criticalPoissonRate P c)`. -/
theorem tendsto_tvDist_isolatedVertexCount_poisson (P : GraphModelParams) (hb : 0 < P.bMin)
    {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ tvDist ((P.measure p n).map isolatedVertexCount)
        (poissonMeasure (criticalPoissonRate P c))) atTop (𝓝 0) :=
  tendsto_tvDist_poissonMeasure_of_tendsto_factorialMoment
    (fun _ ↦ measurable_isolatedVertexCount.aemeasurable)
    (fun r ↦ Eventually.of_forall fun n ↦ integrable_descPochhammer_isolatedVertexCount P p n r)
    (tendsto_factorialMoment_isolatedVertexCount P hb hp)

/-- **Theorem 4.3**: in the critical regime `n * b * p(n) - log n → c`,
the number of isolated vertices `isolatedVertexCount` converges weakly (in `ProbabilityMeasure ℕ`)
and in total variation to `poissonMeasure (criticalPoissonRate P c)`. -/
theorem thm_poisson (P : GraphModelParams) (hb : 0 < P.bMin) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ((P.measure p n).map isolatedVertexCount).toProbabilityMeasure)
        atTop (𝓝 (poissonMeasure (criticalPoissonRate P c)).toProbabilityMeasure) ∧
      Tendsto (fun n ↦ tvDist ((P.measure p n).map isolatedVertexCount)
          (poissonMeasure (criticalPoissonRate P c))) atTop (𝓝 0) :=
  ⟨tendsto_probabilityMeasure_poissonMeasure_of_tendsto_factorialMoment (fun r ↦
    Eventually.of_forall fun n ↦ by
      rw [Measure.coe_toProbabilityMeasure]; exact (integrable_map_measure
        measurable_from_top.aestronglyMeasurable measurable_isolatedVertexCount.aemeasurable).mpr
          (integrable_descPochhammer_isolatedVertexCount P p n r))
    (fun r ↦ (tendsto_factorialMoment_isolatedVertexCount P hb hp r).congr fun n ↦ by
      rw [Measure.coe_toProbabilityMeasure, factorialMoment_def, factorialMoment_def,
        integral_map measurable_isolatedVertexCount.aemeasurable
          measurable_from_top.aestronglyMeasurable]),
    tendsto_tvDist_isolatedVertexCount_poisson P hb hp⟩

/-! ### 4. Giant-plus-isolates decomposition & Theorem 1.11 (`main_thm_critical_connectivity`) -/
private def giantIsolatesSet (P : GraphModelParams) (n : ℕ) : Set (SimpleGraph (P.Vertex n)) :=
  {G | secondLargestComponentSize G ≤ 1 ∧ 2 ≤ largestComponentSize G ∧ (∀ x : P.Vertex n,
    x ∈ largestComponentSet G ∨ ∀ [Fintype (G.neighborSet x)], G.degree x = 0) ∧
    largestComponentSize G + isolatedVertexCount G = P.totalVerts n}
private lemma giantIsolatesSet_eq (P : GraphModelParams) (n : ℕ) : giantIsolatesSet P n =
    {G : SimpleGraph (P.Vertex n) | secondLargestComponentSize G ≤ 1 ∧
      2 ≤ largestComponentSize G ∧ (∀ x : P.Vertex n, x ∈ largestComponentSet G ∨
        ∀ [Fintype (G.neighborSet x)], G.degree x = 0) ∧
      largestComponentSize G + isolatedVertexCount G = P.totalVerts n} := rfl
private lemma secondLargestComponentSize_le_one_of_unique_large {V : Type*} [Fintype V]
    {G : SimpleGraph V} (huniq : ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ →
      2 ≤ C₁.supp.ncard → 2 ≤ C₂.supp.ncard → False) : secondLargestComponentSize G ≤ 1 := by
  rw [secondLargestComponentSize_def]; refine csSup_le' ?_; rintro m ⟨C₁, C₂, hne, h1, rfl⟩
  by_contra hgt; obtain ⟨x, hx⟩ := C₂.nonempty_supp
  exact huniq C₁ C₂ hne ((by omega : 2 ≤ C₂.supp.ncard).trans (by
    rw [h1, ← (ConnectedComponent.mem_supp_iff C₂ x).mp hx]
    exact componentSize_le_largestComponentSize G x)) (by omega)
private lemma giant_plus_isolates_det {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {βn : ℝ} (hβn : 0 ≤ βn) (hV : 2 * βn + 2 ≤ (Fintype.card V : ℝ))
    (hno_mid : ¬ ∃ x : V, 2 ≤ componentSize G x ∧ (componentSize G x : ℝ) ≤ βn)
    (hno_cut : ¬ ∃ S : Finset V, βn ≤ (S.card : ℝ) ∧ βn ≤ (Sᶜ.card : ℝ) ∧
      ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) :
    secondLargestComponentSize G ≤ 1 ∧ 2 ≤ largestComponentSize G ∧
      (∀ x : V, x ∈ largestComponentSet G ∨ ∀ [Fintype (G.neighborSet x)], G.degree x = 0) ∧
      largestComponentSize G + isolatedVertexCount G = Fintype.card V := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have hsec : secondLargestComponentSize G ≤ 1 :=
    secondLargestComponentSize_le_one_of_unique_large fun C₁ C₂ hne_C hC1 hC2 ↦ by
      have hbig : ∀ C : G.ConnectedComponent, 2 ≤ C.supp.ncard → βn < C.supp.ncard := fun C _ ↦ by
        obtain ⟨x, hx⟩ := C.nonempty_supp
        rw [← (ConnectedComponent.mem_supp_iff C x).mp hx, ← componentSize_def]
        exact lt_of_not_ge (hno_mid ⟨x, by
          rwa [componentSize_def, (ConnectedComponent.mem_supp_iff C x).mp hx], ·⟩)
      let S₁ := (Set.toFinite C₁.supp).toFinset
      have hS₁ : (S₁ : Set V) = C₁.supp := Set.Finite.coe_toFinset _
      refine hno_cut ⟨S₁, by rw [← Set.ncard_coe_finset, hS₁]; exact (hbig C₁ hC1).le,
        (hbig C₂ hC2).le.trans (by
          rw [← Set.ncard_coe_finset (S₁ᶜ)]; exact Nat.cast_le.mpr (Set.ncard_le_ncard
            (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hz1 ↦ hne_C
              (((ConnectedComponent.mem_supp_iff C₁ z).mp (hS₁ ▸ Finset.mem_coe.mpr
                hz1)).symm.trans ((ConnectedComponent.mem_supp_iff C₂ z).mp hz))))
            (Set.toFinite _))), fun u hu v hv hadj ↦
          (Finset.mem_compl.mp hv) (Finset.mem_coe.mp (by
            rw [hS₁, ConnectedComponent.mem_supp_iff]; exact (((ConnectedComponent.mem_supp_iff C₁
              u).mp (hS₁ ▸ hu)).symm.trans (ConnectedComponent.eq.mpr hadj.reachable)).symm))⟩
  have hge2 : 2 ≤ largestComponentSize G := by
    by_contra hlt1; obtain ⟨S, _, hScard⟩ :=
      Finset.exists_subset_card_eq (Nat.div_le_self (Finset.univ : Finset V).card 2)
    rw [Finset.card_univ] at hScard
    have hhalf : βn ≤ ((Fintype.card V / 2 : ℕ) : ℝ) := by
      linarith [show (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V / 2 : ℕ) : ℝ) + 1 by
        exact_mod_cast (by omega : Fintype.card V ≤ 2 * (Fintype.card V / 2) + 1)]
    exact hno_cut ⟨S, hScard ▸ hhalf, hhalf.trans (by
      exact_mod_cast (by rw [Finset.card_compl, hScard]; omega : Fintype.card V / 2 ≤ Sᶜ.card)),
      fun u _ v _ hadj ↦ (isIsolated_iff_componentSize_eq_one G u).mpr (by
        have := componentSize_pos G u; have := componentSize_le_largestComponentSize G u
        omega) v hadj⟩
  have hmem : ∀ {x}, G.connectedComponentMk x = largestComponent G → x ∈ largestComponentSet G :=
    fun hx ↦ by
      rw [largestComponentSet_eq_supp, ← hx]; exact ConnectedComponent.connectedComponentMk_mem
  have h1_of_ne : ∀ x : V, G.connectedComponentMk x ≠ largestComponent G →
      componentSize G x = 1 := fun x hx ↦ by
    have hle1 : componentSize G x ≤ 1 :=
      (le_secondLargestComponentSize_of_ne (Ne.symm hx) (largestComponent_spec G)).trans hsec
    have := componentSize_pos G x; omega
  have hall : ∀ x : V,
      x ∈ largestComponentSet G ∨ ∀ [Fintype (G.neighborSet x)], G.degree x = 0 := fun x ↦
    (em _).imp hmem fun hx {_} ↦ (degree_eq_zero_iff_componentSize_eq_one G x).mpr (h1_of_ne x hx)
  refine ⟨hsec, hge2, hall, ?_⟩
  let L := (Set.toFinite (largestComponentSet G)).toFinset
  let Iso := @Finset.filter V (fun x ↦ G.IsIsolated x) (Classical.decPred _) Finset.univ
  have hL : (L : Set V) = largestComponentSet G := Set.Finite.coe_toFinset _
  have hdisj : Disjoint L Iso := Finset.disjoint_left.mpr fun x hxL hxI ↦ by
    have h1 := (isIsolated_iff_componentSize_eq_one G x).mp (Finset.mem_filter.mp hxI).2
    rw [componentSize_def, (ConnectedComponent.mem_supp_iff _ _).mp
      (by rw [← largestComponentSet_eq_supp, ← hL]; exact hxL),
      largestComponent_spec G] at h1; omega
  have hcov : L ∪ Iso = Finset.univ := Finset.eq_univ_of_forall fun x ↦ Finset.mem_union.mpr
    ((em _).imp (fun hx ↦ Finset.mem_coe.mp (hL.symm ▸ hmem hx)) fun hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isIsolated_iff_componentSize_eq_one G x).mpr (h1_of_ne x hx)⟩)
  rw [← show L.card = largestComponentSize G by
      rw [← Set.ncard_coe_finset, hL, ncard_largestComponentSet],
    ← (isolatedVertexCount_def G).symm, ← Finset.card_union_of_disjoint hdisj,
    hcov, Finset.card_univ]
private lemma whp_giant_plus_isolates (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Whp (P.measure p) (giantIsolatesSet P) := by
  let β := P.bMin / (3 * P.maxInteraction); let A_sum := ∑ k : Fin P.m, P.a k
  have hC_pos := P.maxInteraction_pos hb; have hβ_pos : 0 < β := div_pos hb (by positivity)
  have hA_pos : 0 < A_sum := Finset.sum_pos (fun k _ ↦ P.ha k) P.univ_nonempty
  let E₁ : ∀ n, Set (SimpleGraph (P.Vertex n)) :=
    fun n ↦ {G | ∃ x : P.Vertex n, 2 ≤ componentSize G x ∧ (componentSize G x : ℝ) ≤ β * n}
  let E₂ : ∀ n, Set (SimpleGraph (P.Vertex n)) := fun n ↦ {G | ∃ S : Finset (P.Vertex n),
    β * n ≤ (S.card : ℝ) ∧ β * n ≤ (Sᶜ.card : ℝ) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v}
  have hβ_le : β ≤ (1 / 3 : ℝ) * A_sum := by
    obtain ⟨k₀⟩ := P.nonempty_fin
    rw [show β = (1 / 3 : ℝ) * (P.bMin / P.maxInteraction) by dsimp [β]; ring]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hC_pos).mpr ?_) (by norm_num)
    dsimp [A_sum]; rw [Finset.sum_mul]; exact ((P.bMin_le_bVec k₀).trans_eq (P.bVec_def k₀)).trans
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (P.c_le_maxInteraction k₀ l)
        (P.ha l).le)
  refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet)
    (f := fun n ↦ (P.measure p n).real (E₁ n) + (P.measure p n).real (E₂ n)) ?_ (by
      simpa [E₁, E₂] using (lemma_connectivity_critical P hb hp).add
        (tendsto_exists_balanced_cut_zero P hb hconn hp hβ_pos))
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (24 / A_sum)), P.tendsto_totalVerts_div_nat.eventually (Ioi_mem_nhds
      (by linarith : (3 / 4 : ℝ) * A_sum < A_sum))] with n hn hn_big hratio
  exact (measureReal_mono (μ := P.measure p n) (fun G hG_compl ↦ by
    rw [Set.mem_compl_iff, giantIsolatesSet_eq] at hG_compl; by_contra hnot
    simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    exact hG_compl (P.card_vertex n ▸ giant_plus_isolates_det
      (mul_nonneg hβ_pos.le (Nat.cast_nonneg n)) (by
        rw [P.card_vertex]; nlinarith [(lt_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hn)).mp hratio,
          (div_le_iff₀ hA_pos).mp hn_big]) hnot.1 hnot.2)) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
private lemma asympSimInProb_largestComponentSize (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    AsympSimInProb (P.measure p) (fun _ G ↦ (largestComponentSize G : ℝ))
      (fun n ↦ (∑ k : Fin P.m, P.a k) * n) := by
  let A_sum : ℝ := ∑ k : Fin P.m, P.a k
  have hA_pos : 0 < A_sum := Finset.sum_pos (fun k _ ↦ P.ha k) P.univ_nonempty
  have hmean : Tendsto (fun n ↦ ∫ G, (isolatedVertexCount G : ℝ) ∂(P.measure p n))
      atTop (𝓝 (criticalPoissonRate P c : ℝ)) := by
    simpa [factorialMoment_one, moment_one] using
      tendsto_factorialMoment_isolatedVertexCount P hb hp 1
  have hmean_ev : ∀ᶠ n in atTop, (∫ G, (isolatedVertexCount G : ℝ) ∂(P.measure p n)) ≤
      (criticalPoissonRate P c : ℝ) + 1 :=
    (hmean.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hn ↦ hn.le
  have hV_lim : Tendsto (fun n : ℕ ↦ (P.totalVerts n : ℝ) / (A_sum * n)) atTop (𝓝 1) :=
    (div_self hA_pos.ne' ▸ P.tendsto_totalVerts_div_nat.div_const A_sum).congr fun _ ↦ by ring
  intro ε hε
  have hmarkov_lim : Tendsto (fun n : ℕ ↦
      ((criticalPoissonRate P c : ℝ) + 1) / ((ε / 2) * (A_sum * n))) atTop (𝓝 0) := by
    have hmul := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul
      (((criticalPoissonRate P c : ℝ) + 1) / ((ε / 2) * A_sum))
    rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ by dsimp [Function.comp_def]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero] using ((whp_iff_compl_tendsto_zero (P.measure p) (giantIsolatesSet P)
      fun _ ↦ (Set.toFinite _).measurableSet).mp (whp_giant_plus_isolates P hb hconn hp)).add
        hmarkov_lim) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, hmean_ev,
    hV_lim.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with n hn hE_le hV_dist
  have hAn_pos : 0 < A_sum * n := mul_pos hA_pos (Nat.cast_pos.mpr hn)
  have hV_abs : |(P.totalVerts n : ℝ) / (A_sum * n) - 1| < ε / 2 := Real.dist_eq _ 1 ▸ hV_dist
  let E_markov : Set (SimpleGraph (P.Vertex n)) :=
    {G | (ε / 2) * (A_sum * n) ≤ (isolatedVertexCount G : ℝ)}
  have hsub : {G : SimpleGraph (P.Vertex n) |
        ε ≤ |(largestComponentSize G : ℝ) / (A_sum * n) - 1|} ⊆
      (giantIsolatesSet P n)ᶜ ∪ E_markov := fun G hG ↦ by
    by_cases hGI : G ∈ giantIsolatesSet P n; swap; · exact Or.inl hGI
    refine Or.inr ?_; change (ε / 2) * (A_sum * n) ≤ (isolatedVertexCount G : ℝ)
    rw [giantIsolatesSet_eq] at hGI; by_contra! hI_lt
    have hsumG : (largestComponentSize G : ℝ) + isolatedVertexCount G = P.totalVerts n := by
      exact_mod_cast hGI.2.2.2
    have habs : |(largestComponentSize G : ℝ) / (A_sum * n) - 1| ≤
        |(P.totalVerts n : ℝ) / (A_sum * n) - 1| + (isolatedVertexCount G : ℝ) / (A_sum * n) := by
      rw [show (largestComponentSize G : ℝ) / (A_sum * n) - 1 =
          ((P.totalVerts n : ℝ) / (A_sum * n) - 1) - (isolatedVertexCount G : ℝ) / (A_sum * n) by
        field_simp [hAn_pos.ne']; linarith]
      exact (abs_sub ((P.totalVerts n : ℝ) / (A_sum * n) - 1)
        ((isolatedVertexCount G : ℝ) / (A_sum * n))).trans_eq
        ((abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hAn_pos.le)).symm ▸ rfl)
    have hG' : ε ≤ |(largestComponentSize G : ℝ) / (A_sum * n) - 1| := hG
    linarith only [hG', habs, hV_abs, (div_lt_iff₀ hAn_pos).mpr hI_lt]
  linarith only [measureReal_mono (μ := P.measure p n) hsub (measure_ne_top (P.measure p n) _),
    measureReal_union_le (μ := P.measure p n) (giantIsolatesSet P n)ᶜ E_markov,
    (le_div_iff₀' (mul_pos (half_pos hε) hAn_pos)).mpr ((mul_meas_ge_le_integral_of_nonneg
      (μ := P.measure p n) (Eventually.of_forall fun G ↦ Nat.cast_nonneg (isolatedVertexCount G))
      (integrable_isolatedVertexCount P p n) ((ε / 2) * (A_sum * n))).trans hE_le)]

/-- **Remark 4.4 (`\label{thm: poisson}` corollary)**: in the critical regime
`n * b * p(n) - log n → c`, the probability that `G(n, m, a, c, p(n))` is connected converges to
`exp (-criticalPoissonRate P c)`. -/
theorem tendsto_prob_connected_critical (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (P.measure p n).real {G : SimpleGraph (P.Vertex n) | G.Connected})
      atTop (𝓝 (Real.exp (-(criticalPoissonRate P c : ℝ)))) := by
  have hzero := tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment
    (fun (_ : ℕ) ↦ measurable_isolatedVertexCount.aemeasurable)
    (fun r ↦ Eventually.of_forall fun n ↦ integrable_descPochhammer_isolatedVertexCount P p n r)
    (tendsto_factorialMoment_isolatedVertexCount P hb hp)
  have hverts_top : Tendsto (fun n : ℕ ↦ (P.totalVerts n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ).atTop_mul_pos (Finset.sum_pos (fun k _ ↦ P.ha k)
      P.univ_nonempty) P.tendsto_totalVerts_div_nat).congr' ((eventually_gt_atTop 0).mono
      fun n hn ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using hzero.sub ((whp_iff_compl_tendsto_zero (P.measure p) (giantIsolatesSet P) fun _ ↦
      (Set.toFinite _).measurableSet).mp (whp_giant_plus_isolates P hb hconn hp))) hzero ?_ ?_
  · filter_upwards [hverts_top.eventually_ge_atTop 2] with n hn
    have : Nonempty (P.Vertex n) := Fintype.card_pos_iff.mp
      (by rw [P.card_vertex]; exact Nat.cast_pos (α := ℝ).mp (by linarith))
    linarith [(measureReal_mono (μ := P.measure p n) (fun G hI0 ↦ by
      by_cases hE : G ∈ giantIsolatesSet P n; swap; · exact Or.inr hE
      rw [giantIsolatesSet_eq] at hE
      refine Or.inl ((connected_iff_largestComponentSize_eq_card G).mpr ?_)
      rw [P.card_vertex]; have := hE.2.2.2; change isolatedVertexCount G = 0 at hI0; omega :
        {G : SimpleGraph (P.Vertex n) | isolatedVertexCount G = 0} ⊆
          {G | G.Connected} ∪ (giantIsolatesSet P n)ᶜ) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)]
  · filter_upwards [hverts_top.eventually_ge_atTop 2] with n hn
    have : Nontrivial (P.Vertex n) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [P.card_vertex]; exact_mod_cast hn)
    refine measureReal_mono (μ := P.measure p n) (fun G hG ↦ ?_) (measure_ne_top _ _)
    change isolatedVertexCount G = 0; rw [isolatedVertexCount_eq_sum_indicator_nat]
    exact Finset.sum_eq_zero fun x _ ↦
      Set.indicator_of_notMem (hG.preconnected.not_isIsolated x) _

/-- **Theorem 1.11**: in the critical connectivity
regime `n * b * p(n) - log n → c` under `P.IsConnectedCollapsed`:
(i) w.h.p. `G` consists of a single giant component and isolated vertices;
(ii) the giant component size satisfies `|C_1(G)| ~ (∑ k, a_k) n` in probability;
(iii) the number of isolated vertices converges weakly and in total variation to
`poissonMeasure (criticalPoissonRate P c)`;
(iv) the connectivity probability converges to `exp (-criticalPoissonRate P c)`. -/
theorem main_thm_critical_connectivity (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Whp (P.measure p) (fun n ↦ {G : SimpleGraph (P.Vertex n) |
        secondLargestComponentSize G ≤ 1 ∧ 2 ≤ largestComponentSize G ∧
          (∀ x : P.Vertex n,
            x ∈ largestComponentSet G ∨ ∀ [Fintype (G.neighborSet x)], G.degree x = 0) ∧
          largestComponentSize G + isolatedVertexCount G = P.totalVerts n}) ∧
      AsympSimInProb (P.measure p) (fun _ G ↦ (largestComponentSize G : ℝ))
        (fun n ↦ (∑ k : Fin P.m, P.a k) * n) ∧
      (Tendsto (fun n ↦ ((P.measure p n).map isolatedVertexCount).toProbabilityMeasure)
          atTop (𝓝 (poissonMeasure (criticalPoissonRate P c)).toProbabilityMeasure) ∧
        Tendsto (fun n ↦ tvDist ((P.measure p n).map isolatedVertexCount)
            (poissonMeasure (criticalPoissonRate P c))) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ (P.measure p n).real {G : SimpleGraph (P.Vertex n) | G.Connected})
        atTop (𝓝 (Real.exp (-(criticalPoissonRate P c : ℝ)))) :=
  ⟨funext (giantIsolatesSet_eq P) ▸ whp_giant_plus_isolates P hb hconn hp,
   asympSimInProb_largestComponentSize P hb hconn hp, thm_poisson P hb hp,
   tendsto_prob_connected_critical P hb hconn hp⟩

/-! ### 5. Non-vacuity witness -/
/-- Non-vacuity witness verifying `bMin`, `criticalPoissonRate`, `isolatedVertexCount`, and
`main_thm_critical_connectivity` on the asymmetric 2-type model `sampleTwoTypeParams`. -/
theorem exists_critical_connectivity_witness :
    let p : ℕ → ℝ := fun n ↦ Real.log n / (2 * n)
    sampleTwoTypeParams.bMin = 2 ∧ (criticalPoissonRate sampleTwoTypeParams 0 : ℝ) = 1 ∧
      isolatedVertexCount (⊥ : SimpleGraph (sampleTwoTypeParams.Vertex 1)) = 3 ∧
      Tendsto (fun n ↦ (sampleTwoTypeParams.measure p n).real
        {G : SimpleGraph (sampleTwoTypeParams.Vertex n) | G.Connected})
        atTop (𝓝 (Real.exp (-1))) := by
  let p : ℕ → ℝ := fun n ↦ Real.log n / (2 * n)
  have hb0 : sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩ = 2 := by
    rw [GraphModelParams.bVec_def]; change ∑ l : Fin 2,
      (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 0 l = 2; simp [Fin.sum_univ_two]
  have hb1 : sampleTwoTypeParams.bVec ⟨1, by decide⟩ = 3 := by
    rw [GraphModelParams.bVec_def]; change ∑ l : Fin 2,
      (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 1 l = 3; simp [Fin.sum_univ_two]; norm_num
  have hbMin_eq : sampleTwoTypeParams.bMin = 2 := by
    rw [GraphModelParams.bMin_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ _)).trans_eq hb0)
      (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> linarith [hb0, hb1])
  have hrate_eq : (criticalPoissonRate sampleTwoTypeParams 0 : ℝ) = 1 := by
    rw [criticalPoissonRate_coe, hbMin_eq, neg_zero, Real.exp_zero, mul_one,
      show Finset.univ.filter (fun k ↦ sampleTwoTypeParams.bVec k = 2) = {⟨0,
        sampleTwoTypeParams.hm⟩} by ext k; fin_cases k <;> simp [hb0, hb1, Fin.ext_iff],
      Finset.sum_singleton]; rfl
  have hiso_eq : isolatedVertexCount (⊥ : SimpleGraph (sampleTwoTypeParams.Vertex 1)) = 3 := by
    rw [isolatedVertexCount_def, @Finset.filter_true_of_mem _ _ (Classical.decPred _) Finset.univ
        fun _ _ _ h ↦ h, Finset.card_univ, GraphModelParams.card_vertex,
      GraphModelParams.totalVerts_def]; simp_rw [GraphModelParams.typeCard_def]
    change ∑ k : Fin 2, ⌊(![1, 2] : Fin 2 → ℝ) k * ((1 : ℕ) : ℝ)⌋₊ = 3; simp [Fin.sum_univ_two]
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * sampleTwoTypeParams.bMin * p n - Real.log n)
      atTop (𝓝 0) := tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
    rw [hbMin_eq]; dsimp only [p]; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring)
  have hmain := (main_thm_critical_connectivity sampleTwoTypeParams
    bMin_pos_sampleTwoTypeParams isConnectedCollapsed_sampleTwoTypeParams hp).2.2.2
  rw [hrate_eq] at hmain; exact ⟨hbMin_eq, hrate_eq, hiso_eq, hmain⟩

end Papers.arxiv_2411_02898

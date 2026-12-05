module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CyclicPartition
public import Papers.arxiv_2402_06744.RandomGeometricGraph

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Bernstein

/-!
# Concentration and Connectivity Bounds for Circle Random Geometric Graphs

This module formalizes Bernstein degree concentration, multiplicative Chernoff common-neighbor
concentration, consecutive counterclockwise cyclic gap bounds, and graph connectivity probability
bounds for circle random geometric graphs from De Vita, Fernández Bonder, and Groisman,
*The energy landscape of the Kuramoto model in random geometric graphs in a circle*
(`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `measureReal_exists_abs_degree_sub_gt_le`, `measureReal_exists_two_mul_le_degree_le`.
- `measureReal_exists_adj_and_commonNeighbors_lt_le`.
- `cyclicAngleGap`, `cyclicAngleGap_def`, `sum_cyclicAngleGap`,
  `measureReal_compl_sortedAngleSample_gap_and_connected_le`,
  `measureReal_exists_not_adj_cyclicPrev_le`,
  `measureReal_not_connected_openGeometricGraph_le`.

## Source correspondence

- `main_arxiv.tex`:
  - Lines 562–571, `\label{bernstein}` and `\label{bernstein2}` (Bernstein degree bounds).
  - Lines 573–582, `\label{bernstein3}` (common-neighbor Chernoff bound).
  - Lines 597–600 (consecutive sorted cyclic gap `< ε_n` and connectivity tail bound).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology unitInterval ProbabilityTheory

/-! ### 5. Bernstein degree concentration, Chernoff common neighbors, and cyclic connectivity -/

section ConcentrationAndConnectivity

private abbrev Circle2Pi : Type := AddCircle (2 * Real.pi)

private lemma degree_openGeometricGraph_eq_card_subtype {n : ℕ}
    (ω : Fin n → Circle2Pi) (r : ℝ) (i : Fin n)
    [DecidablePred fun j : {j : Fin n // j ≠ i} ↦ ω j.1 ∈ Metric.ball (ω i) r] :
    (openGeometricGraph ω r).degree i =
      #{j : {j : Fin n // j ≠ i} | ω j.1 ∈ Metric.ball (ω i) r} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j hj ↦ ⟨j,
      (openGeometricGraph_adj ω r i j |>.mp ((SimpleGraph.mem_neighborFinset _ _ _).1 hj)).1.symm⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j hj ↦ ?_)
  · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hj
    rw [openGeometricGraph_adj] at hadj
    simpa [Metric.mem_ball, dist_comm] using hadj.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball] at hj
    exact ⟨j.1, (SimpleGraph.mem_neighborFinset _ _ _).2
      ((openGeometricGraph_adj ω r i j.1).2 ⟨j.2.symm, by rwa [dist_comm]⟩), rfl⟩

private lemma measureReal_piSplitAt_le {n : ℕ} (i : Fin n)
    {E : Set (Circle2Pi × ({j : Fin n // j ≠ i} → Circle2Pi))} (hE : MeasurableSet E)
    {B : ℝ} (hB : 0 ≤ B)
    (hslice : ∀ x : Circle2Pi,
      (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦
        (AddCircle.haarAddCircle : Measure Circle2Pi)).real (Prod.mk x ⁻¹' E) ≤ B) :
    (circleSampleMeasure n).real
      ((Equiv.piSplitAt i fun _ : Fin n ↦ Circle2Pi) ⁻¹' E) ≤ B := by
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let μJ : Measure ({j : Fin n // j ≠ i} → Circle2Pi) := Measure.pi fun _ ↦ μ
  have hsplit : MeasurePreserving (Equiv.piSplitAt i fun _ : Fin n ↦ Circle2Pi)
      (circleSampleMeasure n) (μ.prod μJ) := by
    rw [circleSampleMeasure_def, uniformSampleMeasure_def]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μ) i
  have htot : circleSampleMeasure n ((Equiv.piSplitAt i fun _ : Fin n ↦ Circle2Pi) ⁻¹' E) ≤
      ENNReal.ofReal B := by
    rw [hsplit.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hE]
    calc
      ∫⁻ x, μJ (Prod.mk x ⁻¹' E) ∂μ ≤ ∫⁻ _x, ENNReal.ofReal B ∂μ := lintegral_mono fun x ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μJ _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (hslice x)
      _ = ENNReal.ofReal B := by simp [μ]
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hB htot

private lemma measureReal_abs_degree_sub_gt_le_single {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    {r lam : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) (hlam : 0 < lam) :
    (circleSampleMeasure n).real
        {ω | lam < |((openGeometricGraph ω r).degree i : ℝ) -
          ((n - 1 : ℝ) * r / Real.pi)|} ≤
      2 * Real.exp (-(lam ^ 2 / 2) / ((n : ℝ) * r / Real.pi + lam / 3)) := by
  classical
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let J := {j : Fin n // j ≠ i}
  let μJ : Measure (J → Circle2Pi) := Measure.pi fun _ : J ↦ μ
  let p : ℝ := r / Real.pi
  have hp_pos : 0 < p := div_pos hr.1 Real.pi_pos
  have hp_le_one : p ≤ 1 := (div_le_one Real.pi_pos).mpr hr.2
  have hcardJ : (Fintype.card J : ℝ) = (n : ℝ) - 1 := by
    have hnat : Fintype.card J = n - 1 := by
      simpa only [Fintype.card_unique, Fintype.card_fin] using
        Fintype.card_subtype_compl (fun j : Fin n ↦ j = i)
    rw [hnat, Nat.cast_sub hn, Nat.cast_one]
  let cnt : Circle2Pi × (J → Circle2Pi) → ℝ :=
    fun q ↦ ∑ j : J, if dist (q.2 j) q.1 < r then (1 : ℝ) else 0
  have hcnt_meas : Measurable cnt := Finset.measurable_sum _ fun _ _ ↦
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  let Eset : Set (Circle2Pi × (J → Circle2Pi)) :=
    {q | lam < |cnt q - ((n - 1 : ℝ) * r / Real.pi)|}
  have hEset_meas : MeasurableSet Eset := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hcnt_meas.sub measurable_const))
  have hpre : (Equiv.piSplitAt i fun _ : Fin n ↦ Circle2Pi) ⁻¹' Eset =
      {ω | lam < |((openGeometricGraph ω r).degree i : ℝ) -
        ((n - 1 : ℝ) * r / Real.pi)|} := by
    ext ω
    change lam < |(∑ j : J, if dist (ω j.1) (ω i) < r then (1 : ℝ) else 0) -
        ((n - 1 : ℝ) * r / Real.pi)| ↔
      lam < |((openGeometricGraph ω r).degree i : ℝ) - ((n - 1 : ℝ) * r / Real.pi)|
    rw [degree_openGeometricGraph_eq_card_subtype ω r i, Finset.card_filter, Nat.cast_sum]
    simp only [Metric.mem_ball, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rfl
  rw [← hpre]
  refine measureReal_piSplitAt_le i hEset_meas (by positivity) fun x ↦ ?_
  let g : Circle2Pi → ℝ := fun y ↦ Set.indicator (Metric.ball x r) (fun _ ↦ (1 : ℝ)) y - p
  have hg_meas : Measurable g :=
    (measurable_const.indicator Metric.isOpen_ball.measurableSet).sub measurable_const
  let X : J → (J → Circle2Pi) → ℝ := fun j ω' ↦ g (ω' j)
  have hindep : iIndepFun X μJ :=
    (iIndepFun_pi (μ := fun _ : J ↦ μ) fun _ ↦ aemeasurable_id).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hball_prob : μ.real (Metric.ball x r) = p :=
    haarAddCircle_real_ball x ⟨hr.1.le, hr.2⟩
  have hint_ind : Integrable (Set.indicator (Metric.ball x r) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := measure_ne_top _ _))
  have hmean_g : ∫ y, g y ∂μ = 0 := by
    rw [integral_sub hint_ind (integrable_const p),
      integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul, hball_prob, sub_self]
  have hmean : ∀ j ∈ (Finset.univ : Finset J), μJ[X j] = 0 := fun j _ ↦ by
    have heval := measurePreserving_eval (fun _ : J ↦ μ) j
    have hmap : ∫ y, g y ∂(Measure.map (Function.eval j) μJ) = ∫ ω', X j ω' ∂μJ :=
      integral_map heval.measurable.aemeasurable hg_meas.aestronglyMeasurable
    rw [heval.map_eq, hmean_g] at hmap; exact hmap.symm
  have hb : ∀ j ∈ (Finset.univ : Finset J), ∀ᵐ ω' ∂μJ, |X j ω'| ≤ 1 := fun j _ ↦
    ae_of_all _ fun ω' ↦ by
      by_cases hmem : ω' j ∈ Metric.ball x r
      · simp only [X, g, Set.indicator_of_mem hmem, abs_le]; exact ⟨by linarith, by linarith⟩
      · simp only [X, g, Set.indicator_of_notMem hmem, zero_sub, abs_neg,
          abs_of_pos hp_pos, hp_le_one]
  have hsq_le : ∀ j : J, ∫ ω', (X j ω') ^ 2 ∂μJ ≤ p := fun j ↦ by
    have heval := measurePreserving_eval (fun _ : J ↦ μ) j
    have hmap : ∫ y, (g y) ^ 2 ∂(Measure.map (Function.eval j) μJ) = ∫ ω', (X j ω') ^ 2 ∂μJ :=
      integral_map heval.measurable.aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable
    have hg_eq : ∀ y : Circle2Pi,
        (g y) ^ 2 = (1 - 2 * p) * Set.indicator (Metric.ball x r) (fun _ ↦ (1 : ℝ)) y + p ^ 2 :=
      fun y ↦ by by_cases hy : y ∈ Metric.ball x r <;> simp [g, hy]; ring
    rw [heval.map_eq] at hmap; rw [← hmap]; simp_rw [hg_eq]
    rw [integral_add (hint_ind.const_mul (1 - 2 * p)) (integrable_const (p ^ 2)),
      integral_const_mul, integral_indicator_const _ Metric.isOpen_ball.measurableSet,
      smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, hball_prob]
    nlinarith
  set v : ℝ := ∑ j ∈ (Finset.univ : Finset J), ∫ ω', (X j ω') ^ 2 ∂μJ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (n : ℝ) * r / Real.pi := by
    have h1 : v ≤ ((n : ℝ) - 1) * p :=
      (Finset.sum_le_sum fun j _ ↦ hsq_le j).trans_eq (by simp [hcardJ])
    have h2 : (n : ℝ) * r / Real.pi = (n : ℝ) * p := mul_div_assoc _ _ _
    linarith [hp_pos]
  have hsub_ev : Prod.mk x ⁻¹' Eset ⊆
      {ω' : J → Circle2Pi | lam ≤ |∑ j ∈ Finset.univ, X j ω'|} := fun ω' hω' ↦ by
    simp only [Set.mem_preimage, Eset, Set.mem_ofPred_eq] at hω' ⊢
    have hind_sum : (∑ j : J, Set.indicator (Metric.ball x r) (fun _ ↦ (1 : ℝ)) (ω' j)) =
        cnt (x, ω') := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : dist (ω' j) x < r <;> simp [Metric.mem_ball, hj]
    have hsum_eq : ∑ j ∈ (Finset.univ : Finset J), X j ω' =
        cnt (x, ω') - ((n - 1 : ℝ) * r / Real.pi) := by
      simp only [X, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcardJ, hind_sum, p]; ring
    rw [hsum_eq]; exact hω'.le
  have hbern := hindep.measureReal_abs_sum_ge_le_of_abs_le
    (fun j _ ↦ (hg_meas.comp (measurable_pi_apply j)).aemeasurable) hmean hb hlam.le
  refine (measureReal_mono hsub_ev).trans (hbern.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hden1 : 0 < 2 * (v + 1 * lam / 3) :=
    mul_pos two_pos (add_pos_of_nonneg_of_pos hv_nn (by positivity))
  have hden2 : 0 < (n : ℝ) * r / Real.pi + lam / 3 := by
    have : 0 < (n : ℝ) * r / Real.pi := div_pos (mul_pos (by positivity) hr.1) Real.pi_pos
    positivity
  have hdiv : lam ^ 2 / (2 * ((n : ℝ) * r / Real.pi + lam / 3)) ≤
      lam ^ 2 / (2 * (v + 1 * lam / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg lam) hden1 (by linarith)
  have hlhs : -lam ^ 2 / (2 * (v + 1 * lam / 3)) = -(lam ^ 2 / (2 * (v + 1 * lam / 3))) :=
    neg_div _ _
  have hrhs : -(lam ^ 2 / 2) / ((n : ℝ) * r / Real.pi + lam / 3) =
      -(lam ^ 2 / (2 * ((n : ℝ) * r / Real.pi + lam / 3))) := by
    field_simp [hden2.ne']
  linarith

/-- **Bernstein degree concentration on the circle**: for `1 ≤ n`, `r ∈ (0, π]`, and `0 < lam`,
the probability under `circleSampleMeasure n` that any vertex degree deviates from its exact
expectation `(n - 1) * r / π` by more than `lam` is at most
`2 * n * exp (-(lam ^ 2 / 2) / (n * r / π + lam / 3))`. -/
theorem measureReal_exists_abs_degree_sub_gt_le {n : ℕ} (hn : 1 ≤ n) {r lam : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) (hlam : 0 < lam) :
    (circleSampleMeasure n).real
        {ω | ∃ i : Fin n, lam < |((openGeometricGraph ω r).degree i : ℝ) -
          ((n - 1 : ℝ) * r / Real.pi)|} ≤
      2 * (n : ℝ) * Real.exp (-(lam ^ 2 / 2) / ((n : ℝ) * r / Real.pi + lam / 3)) := by
  have hunion : {ω : Fin n → Circle2Pi |
      ∃ i : Fin n, lam < |((openGeometricGraph ω r).degree i : ℝ) -
        ((n - 1 : ℝ) * r / Real.pi)|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {ω | lam < |((openGeometricGraph ω r).degree i : ℝ) -
          ((n - 1 : ℝ) * r / Real.pi)|} := by ext ω; simp
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ measureReal_abs_degree_sub_gt_le_single hn i hr hlam).trans
    (le_of_eq ?_)
  simp; ring

/-- **Bernstein upper-degree tail bound**: for `1 ≤ n` and `r ∈ (0, π]`, the probability under
`circleSampleMeasure n` that some vertex has degree at least `2 * n * r / π` is at most
`2 * n * exp (-(3 / 8) * n * r / π)`. -/
theorem measureReal_exists_two_mul_le_degree_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω | ∃ i : Fin n,
          2 * (n : ℝ) * r / Real.pi ≤ ((openGeometricGraph ω r).degree i : ℝ)} ≤
      2 * (n : ℝ) * Real.exp (-(3 / 8 : ℝ) * (n : ℝ) * r / Real.pi) := by
  let lam : ℝ := (n : ℝ) * r / Real.pi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_div_pos : 0 < r / Real.pi := div_pos hr.1 Real.pi_pos
  have hlam_pos : 0 < lam := div_pos (mul_pos hn_pos hr.1) Real.pi_pos
  have hsub : {ω : Fin n → Circle2Pi |
      ∃ i : Fin n,
        2 * (n : ℝ) * r / Real.pi ≤ ((openGeometricGraph ω r).degree i : ℝ)} ⊆
      {ω | ∃ i : Fin n, lam < |((openGeometricGraph ω r).degree i : ℝ) -
        ((n - 1 : ℝ) * r / Real.pi)|} := by
    rintro ω ⟨i, hi⟩
    refine ⟨i, (?_ : lam < _).trans_le (le_abs_self _)⟩
    have halg : ((n - 1 : ℝ) * r / Real.pi) = lam - r / Real.pi := by dsimp only [lam]; ring
    have h2 : 2 * (n : ℝ) * r / Real.pi = 2 * lam := by dsimp only [lam]; ring
    linarith
  refine (measureReal_mono hsub).trans
    ((measureReal_exists_abs_degree_sub_gt_le hn hr hlam_pos).trans (le_of_eq ?_))
  congr 2; dsimp only [lam]; field_simp [hn_pos.ne', hr.1.ne', Real.pi_ne_zero]; ring

private lemma commonNeighbors_eq_card_subtype {n : ℕ} (ω : Fin n → Circle2Pi)
    (r : ℝ) {i j : Fin n}
    [DecidablePred fun k : {k : Fin n // ¬(k = i ∨ k = j)} ↦
      ω k.1 ∈ Metric.ball (ω i) r ∩ Metric.ball (ω j) r] :
    #((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) =
      #{k : {k : Fin n // ¬(k = i ∨ k = j)} |
        ω k.1 ∈ Metric.ball (ω i) r ∩ Metric.ball (ω j) r} := by
  refine Finset.card_bij
    (fun k hk ↦ ⟨k, by
      rcases Finset.mem_inter.mp hk with ⟨hi, hj⟩
      rw [SimpleGraph.mem_neighborFinset, openGeometricGraph_adj] at hi hj
      exact fun h ↦ h.elim (fun hki ↦ hi.1 hki.symm) (fun hkj ↦ hj.1 hkj.symm)⟩)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun k hk ↦ ?_)
  · rcases Finset.mem_inter.mp hk with ⟨hi, hj⟩
    rw [SimpleGraph.mem_neighborFinset, openGeometricGraph_adj] at hi hj
    simpa [Metric.mem_ball, dist_comm] using And.intro hi.2 hj.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Metric.mem_ball] at hk
    refine ⟨k.1, Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [SimpleGraph.mem_neighborFinset, openGeometricGraph_adj]
      exact ⟨fun h ↦ k.2 (Or.inl h.symm), by rw [dist_comm]; exact hk.1⟩
    · rw [SimpleGraph.mem_neighborFinset, openGeometricGraph_adj]
      exact ⟨fun h ↦ k.2 (Or.inr h.symm), by rw [dist_comm]; exact hk.2⟩

private lemma measureReal_adj_and_commonNeighbors_lt_le_pair {n : ℕ} (hn : 8 ≤ n)
    {i j : Fin n} (hij : i ≠ j) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω | (openGeometricGraph ω r).Adj i j ∧
          (#((openGeometricGraph ω r).neighborFinset i ∩
            (openGeometricGraph ω r).neighborFinset j) : ℝ) <
            (n : ℝ) * r / (4 * Real.pi)} ≤
      Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) := by
  classical
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let P := {k : Fin n // k = i ∨ k = j}
  let K := {k : Fin n // ¬(k = i ∨ k = j)}
  let μP : Measure (P → Circle2Pi) := Measure.pi fun _ : P ↦ μ
  let μK : Measure (K → Circle2Pi) := Measure.pi fun _ : K ↦ μ
  let iP : P := ⟨i, Or.inl rfl⟩
  let jP : P := ⟨j, Or.inr rfl⟩
  have hijP : iP ≠ jP := fun h ↦ hij (congrArg Subtype.val h)
  have hcardK : Fintype.card K = n - 2 := by
    have hcardP : Fintype.card P = 2 := by
      have heq : (Finset.univ.filter fun k : Fin n ↦ k = i ∨ k = j) = {i, j} := by ext k; simp
      rw [Fintype.card_of_subtype (Finset.univ.filter fun k : Fin n ↦ k = i ∨ k = j)
        (fun _ ↦ by simp), heq, Finset.card_pair hij]
    have hcompl := Fintype.card_subtype_compl (fun k : Fin n ↦ k = i ∨ k = j)
    change Fintype.card K = Fintype.card (Fin n) - Fintype.card P at hcompl
    rwa [Fintype.card_fin, hcardP] at hcompl
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Circle2Pi)
    (fun k ↦ k = i ∨ k = j)
  have hsplit : MeasurePreserving eqv (circleSampleMeasure n) (μP.prod μK) := by
    rw [circleSampleMeasure_def, uniformSampleMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ) (fun k ↦ k = i ∨ k = j)
  let cntK : (P → Circle2Pi) × (K → Circle2Pi) → ℕ :=
    fun q ↦ #{k : K | dist (q.2 k) (q.1 iP) < r ∧ dist (q.2 k) (q.1 jP) < r}
  have hcntK_meas : Measurable cntK := by
    rw [show cntK = fun q ↦ ∑ k : K,
        if dist (q.2 k) (q.1 iP) < r ∧ dist (q.2 k) (q.1 jP) < r then (1 : ℕ) else 0 from
      funext fun _ ↦ Finset.card_filter _ _]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (((measurable_pi_apply k).comp measurable_snd).dist
        ((measurable_pi_apply iP).comp measurable_fst)) measurable_const).inter
      (measurableSet_lt (((measurable_pi_apply k).comp measurable_snd).dist
        ((measurable_pi_apply jP).comp measurable_fst)) measurable_const)
  let Eset : Set ((P → Circle2Pi) × (K → Circle2Pi)) :=
    {q | dist (q.1 iP) (q.1 jP) < r ∧ (cntK q : ℝ) < (n : ℝ) * r / (4 * Real.pi)}
  have hEset_meas : MeasurableSet Eset :=
    (measurableSet_lt (((measurable_pi_apply iP).comp measurable_fst).dist
        ((measurable_pi_apply jP).comp measurable_fst)) measurable_const).inter
      (measurableSet_lt ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hcntK_meas)
        measurable_const)
  have hpre : eqv ⁻¹' Eset =
      {ω | (openGeometricGraph ω r).Adj i j ∧
        (#((openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j) : ℝ) <
          (n : ℝ) * r / (4 * Real.pi)} := by
    ext ω
    change (dist (ω i) (ω j) < r ∧
        (#{k : K | dist (ω k.1) (ω i) < r ∧ dist (ω k.1) (ω j) < r} : ℝ) <
          (n : ℝ) * r / (4 * Real.pi)) ↔
      (openGeometricGraph ω r).Adj i j ∧
        (#((openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j) : ℝ) <
          (n : ℝ) * r / (4 * Real.pi)
    rw [openGeometricGraph_adj, commonNeighbors_eq_card_subtype ω r]
    simp only [hij, ne_eq, not_false_eq_true, true_and, Set.mem_inter_iff, Metric.mem_ball]
    rfl
  let rate : ℝ := Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r)
  let Aset : Set (P → Circle2Pi) := {u | dist (u iP) (u jP) < r}
  have hAset_meas : MeasurableSet Aset :=
    measurableSet_lt ((measurable_pi_apply iP).dist (measurable_pi_apply jP)) measurable_const
  have hslice_le : ∀ u : P → Circle2Pi,
      μK (Prod.mk u ⁻¹' Eset) ≤ Aset.indicator (fun _ ↦ ENNReal.ofReal rate) u := fun u ↦ by
    by_cases hu : dist (u iP) (u jP) < r
    · rw [Set.indicator_of_mem hu]
      let S : Set Circle2Pi := Metric.ball (u iP) r ∩ Metric.ball (u jP) r
      have hS_meas : MeasurableSet S :=
        Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hlaw := hasLaw_card_filter_mem_uniformSample (ι := K) μ hS_meas
      have hp_ge : r / (2 * Real.pi) ≤ μ.real S := haarAddCircle_real_ball_inter_ge hr hu
      let m : ℝ := μ.real S * (Fintype.card K : ℝ)
      have hm_ge : (3 / (8 * Real.pi)) * (n : ℝ) * r ≤ m := by
        have hn_sub : (3 / 4 : ℝ) * (n : ℝ) ≤ (Fintype.card K : ℝ) := by
          rw [hcardK, Nat.cast_sub (by omega : 2 ≤ n)]
          have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        calc
          (3 / (8 * Real.pi)) * (n : ℝ) * r
              = (r / (2 * Real.pi)) * ((3 / 4 : ℝ) * (n : ℝ)) := by ring
          _ ≤ μ.real S * (Fintype.card K : ℝ) :=
                mul_le_mul hp_ge hn_sub (by positivity) measureReal_nonneg
      have hsub_ev : Prod.mk u ⁻¹' Eset ⊆
          {ω'' : K → Circle2Pi | (#{k : K | ω'' k ∈ S} : ℝ) ≤ (1 - (1 / 3 : ℝ)) * m} :=
        fun ω'' hω'' ↦ by
          simp only [Set.mem_preimage, Eset, Set.mem_ofPred_eq, hu, true_and, cntK] at hω'' ⊢
          have heq_card : #{k : K | ω'' k ∈ S} =
              #{k : K | dist (ω'' k) (u iP) < r ∧ dist (ω'' k) (u jP) < r} := by
            simp [S, Metric.mem_ball]
          have hquarter : (n : ℝ) * r / (4 * Real.pi) =
              (1 - (1 / 3 : ℝ)) * ((3 / (8 * Real.pi)) * (n : ℝ) * r) := by ring
          rw [heq_card]; linarith
      have hchern := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [uniformSampleMeasure_def K μ] at hchern
      have hexp_le : -m * (1 / 3 : ℝ) ^ 2 / 2 ≤ -(1 / (48 * Real.pi)) * (n : ℝ) * r := by
        have h48 : -(1 / (48 * Real.pi)) * (n : ℝ) * r =
            -((3 / (8 * Real.pi)) * (n : ℝ) * r) * (1 / 3 : ℝ) ^ 2 / 2 := by ring
        linarith [hm_ge]
      have hreal : μK.real (Prod.mk u ⁻¹' Eset) ≤ rate :=
        (measureReal_mono hsub_ev).trans (hchern.trans (Real.exp_le_exp.mpr hexp_le))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μK _)]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hemp : Prod.mk u ⁻¹' Eset = ∅ := by ext ω''; simp [Eset, hu]
      simp [Aset, hu, hemp]
  have hAset_prob : μP Aset = ENNReal.ofReal (r / Real.pi) := by
    have hpair := TauCeti.measurePreserving_eval_pair (fun _ : P ↦ μ) hijP
    let D : Set (Circle2Pi × Circle2Pi) := {q | dist q.1 q.2 < r}
    have hD_meas : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
    rw [show Aset = (fun u : P → Circle2Pi ↦ (u iP, u jP)) ⁻¹' D from rfl,
      hpair.measure_preimage hD_meas.nullMeasurableSet, Measure.prod_apply hD_meas]
    have hsliceD : ∀ x : Circle2Pi, μ (Prod.mk x ⁻¹' D) = ENNReal.ofReal (r / Real.pi) := fun x ↦ by
      have hball : Prod.mk x ⁻¹' D = Metric.ball x r := by
        ext y; simp [D, Metric.mem_ball, dist_comm]
      rw [hball, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
      exact congrArg ENNReal.ofReal (haarAddCircle_real_ball x ⟨hr.1.le, hr.2⟩)
    simp_rw [hsliceD]; simp [μ]
  have hr_div_nn : 0 ≤ r / Real.pi := div_nonneg hr.1.le Real.pi_pos.le
  have hrate_nn : 0 ≤ rate := (Real.exp_pos _).le
  have htot : circleSampleMeasure n
      {ω | (openGeometricGraph ω r).Adj i j ∧
        (#((openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j) : ℝ) <
          (n : ℝ) * r / (4 * Real.pi)} ≤ ENNReal.ofReal (rate * (r / Real.pi)) := by
    rw [← hpre, hsplit.measure_preimage hEset_meas.nullMeasurableSet, Measure.prod_apply hEset_meas]
    calc
      ∫⁻ u, μK (Prod.mk u ⁻¹' Eset) ∂μP
          ≤ ∫⁻ u, Aset.indicator (fun _ ↦ ENNReal.ofReal rate) u ∂μP := lintegral_mono hslice_le
      _ = ENNReal.ofReal rate * μP Aset := lintegral_indicator_const hAset_meas _
      _ = ENNReal.ofReal (rate * (r / Real.pi)) := by
            rw [hAset_prob, ENNReal.ofReal_mul hrate_nn]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hrate_nn hr_div_nn) htot

/-- **Common-neighbor Chernoff tail bound**: for `8 ≤ n` and `r ∈ (0, π]`, the probability under
`circleSampleMeasure n` that there exist adjacent vertices `i, j : Fin n` with fewer than
`n * r / (4 * π)` common neighbors in `openGeometricGraph ω r` is at most
`n ^ 2 * exp (-(1 / (48 * π)) * n * r) * (r / π)`. -/
theorem measureReal_exists_adj_and_commonNeighbors_lt_le {n : ℕ} (hn : 8 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω | ∃ i j : Fin n, (openGeometricGraph ω r).Adj i j ∧
          (#((openGeometricGraph ω r).neighborFinset i ∩
            (openGeometricGraph ω r).neighborFinset j) : ℝ) <
            (n : ℝ) * r / (4 * Real.pi)} ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) := by
  let ev : Fin n × Fin n → Set (Fin n → Circle2Pi) := fun pq ↦
    {ω | (openGeometricGraph ω r).Adj pq.1 pq.2 ∧
      (#((openGeometricGraph ω r).neighborFinset pq.1 ∩
        (openGeometricGraph ω r).neighborFinset pq.2) : ℝ) <
        (n : ℝ) * r / (4 * Real.pi)}
  have hunion : {ω : Fin n → Circle2Pi |
      ∃ i j : Fin n, (openGeometricGraph ω r).Adj i j ∧
        (#((openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j) : ℝ) <
          (n : ℝ) * r / (4 * Real.pi)} =
      ⋃ pq ∈ (Finset.univ : Finset (Fin n × Fin n)), ev pq := by ext ω; simp [ev, Prod.exists]
  have hpair_le : ∀ pq : Fin n × Fin n,
      (circleSampleMeasure n).real (ev pq) ≤
        Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) := fun ⟨i, j⟩ ↦ by
    by_cases hij : i = j
    · subst hij
      rw [show ev (i, i) = ∅ by ext ω; simp [ev], measureReal_empty]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg hr.1.le Real.pi_pos.le)
    · exact measureReal_adj_and_commonNeighbors_lt_le_pair hn hij hr
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun pq _ ↦ hpair_le pq).trans (le_of_eq ?_)
  simp; ring

/-- Counterclockwise cyclic gap preceding index `j : Fin n` in `sortedAngleSample ω`:
`sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)` for `j.val > 0`, and the
wrap-around gap `2 * π + sortedAngleSample ω 0 - sortedAngleSample ω (ODE.cyclicPrev 0)` at
`j.val = 0`. -/
def cyclicAngleGap {n : ℕ} [NeZero n] (ω : Fin n → AddCircle (2 * Real.pi)) (j : Fin n) : ℝ :=
  if j.val = 0 then 2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)
  else sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)

/-- Definitional unfolding of `cyclicAngleGap`. -/
theorem cyclicAngleGap_def {n : ℕ} [NeZero n] (ω : Fin n → AddCircle (2 * Real.pi)) (j : Fin n) :
    cyclicAngleGap ω j =
      if j.val = 0 then 2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)
      else sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j) := by rfl

/-- The `n` consecutive cyclic counterclockwise gaps of `sortedAngleSample ω` telescope to the
full period `2 * Real.pi`. -/
theorem sum_cyclicAngleGap {n : ℕ} [NeZero n] (ω : Fin n → AddCircle (2 * Real.pi)) :
    (∑ j : Fin n, cyclicAngleGap ω j) = 2 * Real.pi := by
  let j0 : Fin n := ⟨0, NeZero.pos n⟩
  have hterm : ∀ j : Fin n,
      cyclicAngleGap ω j = (if j = j0 then (2 * Real.pi : ℝ) else 0) +
        (sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)) := fun j ↦ by
    have hj0 : (j.val = 0) = (j = j0) := propext ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    rw [cyclicAngleGap_def]
    simp_rw [hj0]
    by_cases h : j = j0 <;> simp [h]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ODE.sum_cyclicPrev, sub_self,
    add_zero]
  simp [Finset.sum_ite_eq']

private lemma cyclicPrev_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    j ≠ ODE.cyclicPrev j := by
  intro h
  have hval := congrArg Fin.val h
  rw [ODE.cyclicPrev_val] at hval
  by_cases hj : j.val = 0
  · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval; omega
  · have hmod : (j.val + n - 1) % n = j.val - 1 := by
      rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < n)]
    omega

private lemma gap_mem_Ioo_of_nonempty_arcs {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {ω : Fin n → Circle2Pi} {r : ℝ} (hne : Pairwise (fun i j : Fin n ↦ ω i ≠ ω j))
    (harcs : ∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ angleRep (ω k - ω i) ∈ Set.Ioo 0 r)
    (j : Fin n) : cyclicAngleGap ω j ∈ Set.Ioo 0 r := by
  have hstrict : StrictMono (sortedAngleSample ω) := strictMono_sortedAngleSample_of_pairwise_ne hne
  let j' : Fin n := ODE.cyclicPrev j
  obtain ⟨k, hki, hk_arc⟩ := harcs (circleSortPerm ω j')
  let m : Fin n := (circleSortPerm ω).symm k
  have hmj' : m ≠ j' := fun h ↦ hki (by simp [m, ← h])
  have hdiff_coe : sortedCircleSample ω m - sortedCircleSample ω j' =
      (((sortedAngleSample ω m - sortedAngleSample ω j' : ℝ)) : Circle2Pi) := by
    rw [← coe_sortedAngleSample, ← coe_sortedAngleSample, ← QuotientAddGroup.mk_sub]
  have hm_mem := sortedAngleSample_mem_Ico ω m
  have hj'_mem := sortedAngleSample_mem_Ico ω j'
  have hj_mem := sortedAngleSample_mem_Ico ω j
  have hzk : ω k = sortedCircleSample ω m := by simp [m]
  have hzj' : ω (circleSortPerm ω j') = sortedCircleSample ω j' :=
    (sortedCircleSample_apply ω j').symm
  rw [hzj', hzk] at hk_arc
  by_cases hj0 : j.val = 0
  · have hj'_val : j'.val = n - 1 := by
      dsimp only [j']; rw [ODE.cyclicPrev_val, hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hm_lt_j' : m < j' := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by omega)) hmj'
    have hθ_lt : sortedAngleSample ω m < sortedAngleSample ω j' := hstrict hm_lt_j'
    have hwrap_mem : 2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' ∈
        Set.Ico 0 (2 * Real.pi) := ⟨by linarith [hm_mem.1, hj'_mem.2], by linarith [hθ_lt]⟩
    have hwrap_coe : (((2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' : ℝ)) :
        Circle2Pi) = sortedCircleSample ω m - sortedCircleSample ω j' := by
      rw [hdiff_coe, show 2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' =
        (sortedAngleSample ω m - sortedAngleSample ω j') + (2 * Real.pi) by ring,
        QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    rw [← hwrap_coe, angleRep_coe_of_mem hwrap_mem] at hk_arc
    have hθj_le_m : sortedAngleSample ω j ≤ sortedAngleSample ω m :=
      hstrict.monotone (Fin.le_iff_val_le_val.mpr (by omega))
    have hgap_eq : cyclicAngleGap ω j =
        2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω j' := by
      rw [cyclicAngleGap_def]; simp [hj0, j']
    rw [hgap_eq]
    exact ⟨by linarith [hj_mem.1, hj'_mem.2], by linarith [hk_arc.2, hθj_le_m]⟩
  · have hj'_val : j'.val = j.val - 1 := by
      dsimp only [j']
      rw [ODE.cyclicPrev_val, show j.val + n - 1 = (j.val - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < n)]
    have hpos_gap : 0 < sortedAngleSample ω j - sortedAngleSample ω j' :=
      sub_pos.mpr (hstrict (Fin.lt_def.mpr (by omega)))
    have hgap_eq : cyclicAngleGap ω j = sortedAngleSample ω j - sortedAngleSample ω j' := by
      rw [cyclicAngleGap_def]; simp [hj0, j']
    rw [hgap_eq]
    rcases lt_or_gt_of_ne hmj' with hm_lt_j' | hj'_lt_m
    · have hθ_lt : sortedAngleSample ω m < sortedAngleSample ω j' := hstrict hm_lt_j'
      have hwrap_mem : 2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' ∈
          Set.Ico 0 (2 * Real.pi) := ⟨by linarith [hm_mem.1, hj'_mem.2], by linarith [hθ_lt]⟩
      have hwrap_coe : (((2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' : ℝ)) :
          Circle2Pi) = sortedCircleSample ω m - sortedCircleSample ω j' := by
        rw [hdiff_coe, show 2 * Real.pi + sortedAngleSample ω m - sortedAngleSample ω j' =
          (sortedAngleSample ω m - sortedAngleSample ω j') + (2 * Real.pi) by ring,
          QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [← hwrap_coe, angleRep_coe_of_mem hwrap_mem] at hk_arc
      exact ⟨hpos_gap, by linarith [hj_mem.2, hm_mem.1, hk_arc.2]⟩
    · have hj_le_m : j ≤ m := Fin.le_iff_val_le_val.mpr (by
        have hlt_val : j'.val < m.val := hj'_lt_m; omega)
      have hsub_mem : sortedAngleSample ω m - sortedAngleSample ω j' ∈
          Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hstrict hj'_lt_m], by linarith [hm_mem.2, hj'_mem.1]⟩
      rw [hdiff_coe, angleRep_coe_of_mem hsub_mem] at hk_arc
      exact ⟨hpos_gap, (sub_le_sub_right (hstrict.monotone hj_le_m) _).trans_lt hk_arc.2⟩

private lemma adj_cyclicPrev_of_gap_mem_Ioo {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {ω : Fin n → Circle2Pi} {r : ℝ} (hr : r ≤ Real.pi) {j : Fin n}
    (hgap : cyclicAngleGap ω j ∈ Set.Ioo 0 r) :
    (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j) := by
  rcases hgap with ⟨hgap_pos, hgap_lt⟩
  rw [openGeometricGraph_adj]
  refine ⟨cyclicPrev_ne_self hn j, ?_⟩
  have hcoe_gap : ((cyclicAngleGap ω j : ℝ) : Circle2Pi) =
      sortedCircleSample ω j - sortedCircleSample ω (ODE.cyclicPrev j) := by
    rw [← coe_sortedAngleSample, ← coe_sortedAngleSample, ← QuotientAddGroup.mk_sub,
      cyclicAngleGap_def]
    split_ifs with hj0
    · rw [show 2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j) =
        (sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)) + (2 * Real.pi) by ring,
        QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    · rfl
  rw [dist_eq_norm, ← hcoe_gap,
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
  · rw [abs_of_pos hgap_pos]; exact hgap_lt
  · rw [abs_of_pos hgap_pos, abs_of_pos Real.two_pi_pos]; linarith

private lemma connected_of_forall_adj_cyclicPrev {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hadj : ∀ j : Fin n, G.Adj j (ODE.cyclicPrev j)) : G.Connected := by
  let v0 : Fin n := ⟨0, NeZero.pos n⟩
  have hreach : ∀ (k : ℕ) (hk : k < n), G.Reachable v0 ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl v0
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hprev : ODE.cyclicPrev ⟨k + 1, hk⟩ = ⟨k, hk'⟩ := by
        ext; rw [ODE.cyclicPrev_val, show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk']
      have hstep : G.Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by simpa [hprev] using (hadj ⟨k + 1, hk⟩).symm
      exact (ih hk').trans hstep.reachable
  exact G.connected_iff_exists_forall_reachable.mpr ⟨v0, fun j ↦ hreach j.val j.isLt⟩

private lemma measureReal_forall_notMem_arc_single {n : ℕ} (i : Fin n) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (2 * Real.pi)) :
    (circleSampleMeasure n).real
        {ω | ∀ k : Fin n, k ≠ i → angleRep (ω k - ω i) ∉ Set.Ioo 0 r} ≤
      (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  let J := {k : Fin n // k ≠ i}
  have hcardJ : Fintype.card J = n - 1 := by
    simpa only [Fintype.card_unique, Fintype.card_fin] using
      Fintype.card_subtype_compl (fun k : Fin n ↦ k = i)
  let Eset : Set (Circle2Pi × (J → Circle2Pi)) :=
    {q | ∀ k : J, angleRep (q.2 k - q.1) ∉ Set.Ioo 0 r}
  have hEset_meas : MeasurableSet Eset := by
    rw [show Eset = ⋂ k : J, {q | angleRep (q.2 k - q.1) ∉ Set.Ioo 0 r} by
      ext q; simp [Eset]]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hdiff_cont : Continuous (fun q : Circle2Pi × (J → Circle2Pi) ↦ q.2 k - q.1) :=
      ((continuous_apply k).comp continuous_snd).sub continuous_fst
    exact
      (measurableSet_Ioo.preimage (measurable_angleRep.comp hdiff_cont.measurable)).compl
  have hpre : (Equiv.piSplitAt i fun _ : Fin n ↦ Circle2Pi) ⁻¹' Eset =
      {ω | ∀ k : Fin n, k ≠ i → angleRep (ω k - ω i) ∉ Set.Ioo 0 r} := by
    ext ω; simp [Eset, J, Subtype.forall]
  have hbase_nn : 0 ≤ 1 - r / (2 * Real.pi) :=
    sub_nonneg.mpr ((div_le_one Real.two_pi_pos).mpr hr.2)
  rw [← hpre]
  refine measureReal_piSplitAt_le i hEset_meas (pow_nonneg hbase_nn _) fun x ↦ ?_
  have havoid := measureReal_forall_not_mem_uniformSample (ι := J) AddCircle.haarAddCircle
    (measurableSet_angleRep_sub_mem_Ioo x r)
  rw [hcardJ, haarAddCircle_real_angleRep_sub_mem_Ioo x hr,
    uniformSampleMeasure_def J AddCircle.haarAddCircle] at havoid
  exact le_of_eq havoid

private def goodSortedEvent {n : ℕ} [NeZero n] (r : ℝ) : Set (Fin n → Circle2Pi) :=
  {ω | StrictMono (sortedAngleSample ω) ∧
    (∀ j : Fin n,
      (if j.val = 0 then
        2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)
      else
        sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)) ∈ Set.Ioo 0 r) ∧
    (∀ j : Fin n,
      (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)) ∧
    (openGeometricGraph (sortedCircleSample ω) r).Connected ∧
    (openGeometricGraph ω r).Connected}

/-- **Consecutive cyclic sorted gap and connectivity bound**: for `2 ≤ n` (`[NeZero n]`) and
`r ∈ (0, π]`, outside an event of `circleSampleMeasure n` `.real` probability at most
`(n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1)`:
1. `StrictMono (sortedAngleSample ω)`,
2. every consecutive cyclic counterclockwise gap of `sortedAngleSample ω` lies in `Set.Ioo 0 r`,
3. every `j : Fin n` is adjacent to `ODE.cyclicPrev j` in
   `openGeometricGraph (sortedCircleSample ω) r`,
4. both `openGeometricGraph (sortedCircleSample ω) r` and `openGeometricGraph ω r` are
   connected. -/
theorem measureReal_compl_sortedAngleSample_gap_and_connected_le
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω : Fin n → AddCircle (2 * Real.pi) |
          ¬ (StrictMono (sortedAngleSample ω) ∧
            (∀ j : Fin n,
              (if j.val = 0 then
                2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)
              else
                sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)) ∈
                Set.Ioo 0 r) ∧
            (∀ j : Fin n,
              (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)) ∧
            (openGeometricGraph (sortedCircleSample ω) r).Connected ∧
            (openGeometricGraph ω r).Connected)} ≤
      (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  let badDistinct : Set (Fin n → Circle2Pi) := {ω | ¬ Pairwise (fun i j : Fin n ↦ ω i ≠ ω j)}
  let badArc : Fin n → Set (Fin n → Circle2Pi) :=
    fun i ↦ {ω | ∀ k : Fin n, k ≠ i → angleRep (ω k - ω i) ∉ Set.Ioo 0 r}
  have hsub : (goodSortedEvent (n := n) r)ᶜ ⊆
      badDistinct ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badArc i := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_or,
      not_exists, badDistinct, badArc, Set.mem_ofPred_eq, not_not, not_forall] at hnot
    obtain ⟨hne, harcs_raw⟩ := hnot
    have harcs : ∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ angleRep (ω k - ω i) ∈ Set.Ioo 0 r :=
      fun i ↦ let ⟨k, hki, hmem⟩ := harcs_raw i; ⟨k, hki, hmem⟩
    have hgaps : ∀ j : Fin n, cyclicAngleGap ω j ∈ Set.Ioo 0 r :=
      gap_mem_Ioo_of_nonempty_arcs hn hne harcs
    have hadj : ∀ j : Fin n,
        (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j) :=
      fun j ↦ adj_cyclicPrev_of_gap_mem_Ioo hn hr.2 (hgaps j)
    have hconn_sorted : (openGeometricGraph (sortedCircleSample ω) r).Connected :=
      connected_of_forall_adj_cyclicPrev hadj
    exact hω ⟨strictMono_sortedAngleSample_of_pairwise_ne hne,
      fun j ↦ by simpa only [← cyclicAngleGap_def] using hgaps j,
      hadj, hconn_sorted, (openGeometricGraphSortedIso ω r).connected_iff.mp
        hconn_sorted⟩
  have hnull : (circleSampleMeasure n).real badDistinct = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (ae_pairwise_ne_circleSampleMeasure n)
  have hr_two_pi : r ∈ Set.Icc 0 (2 * Real.pi) := ⟨hr.1.le, by linarith [hr.2, Real.pi_pos]⟩
  calc
    (circleSampleMeasure n).real (goodSortedEvent (n := n) r)ᶜ
        ≤ (circleSampleMeasure n).real
            (badDistinct ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badArc i) := measureReal_mono hsub
    _ ≤ (circleSampleMeasure n).real badDistinct +
          (circleSampleMeasure n).real (⋃ i ∈ (Finset.univ : Finset (Fin n)), badArc i) :=
          measureReal_union_le _ _
    _ ≤ 0 + ∑ i ∈ (Finset.univ : Finset (Fin n)), (circleSampleMeasure n).real (badArc i) := by
          rw [hnull]; gcongr; exact measureReal_biUnion_finset_le _ _
    _ ≤ 0 + ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 - r / (2 * Real.pi)) ^ (n - 1) := by
          gcongr with i _; exact measureReal_forall_notMem_arc_single i hr_two_pi
    _ = (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
          rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Probability bound for the failure of consecutive cyclic adjacency in the counterclockwise sorted
circle geometric graph (`2 ≤ n`, `r ∈ (0, π]`). -/
theorem measureReal_exists_not_adj_cyclicPrev_le
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω | ∃ j : Fin n,
          ¬ (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)} ≤
      (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have hsub : {ω : Fin n → Circle2Pi | ∃ j : Fin n,
      ¬ (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)} ⊆
      (goodSortedEvent (n := n) r)ᶜ := fun _ ⟨j, hj⟩ hgood ↦ hj (hgood.2.2.1 j)
  exact (measureReal_mono hsub).trans
    (measureReal_compl_sortedAngleSample_gap_and_connected_le hn hr)

/-- Connectivity failure probability bound for the circle random geometric graph (`2 ≤ n`,
`r ∈ (0, π]`). -/
theorem measureReal_not_connected_openGeometricGraph_le
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real
        {ω | ¬ (openGeometricGraph ω r).Connected} ≤
      (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hsub : {ω : Fin n → Circle2Pi | ¬ (openGeometricGraph ω r).Connected} ⊆
      (goodSortedEvent (n := n) r)ᶜ := fun _ (hω : ¬ _) hgood ↦ hω hgood.2.2.2.2
  exact (measureReal_mono hsub).trans
    (measureReal_compl_sortedAngleSample_gap_and_connected_le hn hr)

end ConcentrationAndConnectivity


end Papers.arxiv_2402_06744

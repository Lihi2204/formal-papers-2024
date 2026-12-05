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

public import Papers.arxiv_2411_02898.BranchingProgeny
public import Papers.arxiv_2411_02898.Model
public import Papers.arxiv_2411_02898.SmallClusterCovariance
public import Papers.arxiv_2411_02898.Subcritical

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Main Giant-Component Phase-Transition Theorems

This module assembles the main giant-component phase-transition theorems of `arXiv:2411.02898`
under standard Lean axioms:

1. **Inhomogeneous giant-component phase transition (`main_thm_component`)**: for every
   connected-type model `P` and `lam > 0`, establishes the subcritical `O(log n)` upper bound
   when `lam * P.perronRoot < 1` and the supercritical linear giant component, per-type vertex
   asymptotics, strict sub-unity of `q k`, and `O(log n)` bound on all non-giant components when
   `1 < lam * P.perronRoot`.
2. **Weighted operator-norm formulation (`bollobas_thm`)**: translates `main_thm_component` to
   `P.weightedOpNorm P.lambdaMatrix` via `perronRoot_eq_weightedOperatorNorm`, and proves
   `largestComponentSize G / n → 0` in probability at the critical threshold
   `lam * P.weightedOpNorm P.lambdaMatrix = 1` via critical Poisson continuity
   (`exists_gt_inv_perronRoot_one_sub_lt`) and upper-set stochastic domination.
3. **Homogeneous Erdős–Rényi phase transition (`erdos_renyi_phase_transition`)**: specializes to
   `G(Fin n, clampedProb (c / n))` for `0 < c` via `homogeneousParams`.
4. **Non-vacuity witness (`witness_giantComponentMain_sampleTwoTypeParams`)**: instantiates the
   subcritical, critical, supercritical, and homogeneous results on `sampleTwoTypeParams` and
   `G(Fin n, clampedProb (2 / n))`.

## Main declarations

* `main_thm_component`, `bollobas_thm`, `erdos_renyi_phase_transition`,
  `witness_giantComponentMain_sampleTwoTypeParams`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* Section 1, Theorem 1.1 (`MultiGraph.tex:112-118`): `erdos_renyi_phase_transition`.
* Section 1, `\label{bollobas thm}` (`MultiGraph.tex:197-206`, Remark 1.8 `MultiGraph.tex:229-231`):
  `bollobas_thm`.
* Section 1, `\label{main thm: component}` (`MultiGraph.tex:217-226`) and Section 3.2 Step 5:
  `main_thm_component`.

## Formalization Notes

* In `\label{main thm: component}` (ii) (`MultiGraph.tex:222-224`) and `\label{bollobas thm}` (ii)
  (`MultiGraph.tex:202-204`), the paper writes `q_k` for the giant-component survival fraction
  `1 - q_k` where `q_k` is the Poisson branching extinction probability from Definition
  `\label{def: associated bp}`. We formalize the sharp statements with
  `1 - poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k` (see also
  `witness_homogeneous_extinction_ne_survival`).
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal SimpleGraph Topology

/-! ### 1. Subcritical and Critical `o(n)` Largest-Component Convergence -/

section InhomogeneousMain

private lemma tendstoInProb_largestComponentSize_div_of_subcritical (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam * P.perronRoot < 1) :
    TendstoInProb (P.measure fun m ↦ lam / m)
      (fun n G ↦ (largestComponentSize G : ℝ) / n) 0 := by
  obtain ⟨C, _, hwhp⟩ := main_thm_component_subcritical P hconn hlam hsub
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ ↦ C * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hlog1.const_mul C
  let E : ∀ n, Set (SimpleGraph (P.Vertex n)) := fun n ↦
    {G | (largestComponentSize G : ℝ) ≤ C * Real.log n}
  have hcompl0 :=
    (whp_iff_compl_tendsto_zero (P.measure fun m ↦ lam / m) E
      fun _ ↦ (Set.toFinite _).measurableSet).mp hwhp
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompl0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hlog_div.eventually (Iio_mem_nhds hε)] with n hn hlt
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  intro hmem
  have hle1 : (largestComponentSize G : ℝ) / n ≤ C * Real.log (n : ℝ) / n :=
    div_le_div_of_nonneg_right hmem hnr.le
  have hle2 : ε ≤ (largestComponentSize G : ℝ) / n := by
    have := hG
    rwa [Set.mem_ofPred_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnr.le)] at this
  linarith [Set.mem_Iio.mp hlt]

private lemma tendstoInProb_largestComponentSize_div_of_critical (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam)
    (hcrit : lam * P.perronRoot = 1) :
    TendstoInProb (P.measure fun m ↦ lam / m)
      (fun n G ↦ (largestComponentSize G : ℝ) / n) 0 := by
  have : NeZero P.m := ⟨P.hm.ne'⟩
  have hμ_pos : 0 < P.perronRoot := by
    by_contra hle
    have h0 : P.perronRoot = 0 := le_antisymm (not_lt.mp hle) P.perronRoot_nonneg
    rw [h0, mul_zero] at hcrit
    exact zero_ne_one hcrit
  have hpos : ∃ i j : Fin P.m, 0 < P.c i j := by
    by_contra hnone
    push Not at hnone
    have hc0 : ∀ i j : Fin P.m, P.c i j = 0 := fun i j ↦
      le_antisymm (hnone i j) (P.hc_nonneg i j)
    have hlam0 : P.lambdaMatrix = 0 := by
      ext i j; simp [GraphModelParams.lambdaMatrix_apply, hc0]
    have hmul := P.lambdaMatrix_mulVec_perronVec
    rw [hlam0, Matrix.zero_mulVec] at hmul
    obtain ⟨j, hj⟩ := Function.ne_iff.mp P.perronVec_ne_zero
    have hμ0 : P.perronRoot = 0 :=
      (mul_eq_zero.mp (by simpa using (congrFun hmul j).symm)).resolve_right hj
    rw [hμ0] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  have hirr : P.lambdaMatrix.IsIrreducible := isIrreducible_lambdaMatrix P hconn hpos
  let A : ℝ := ∑ k : Fin P.m, P.a k
  have hA_pos : 0 < A := Finset.sum_pos (fun k _ ↦ P.ha k) P.univ_nonempty
  intro ε hε
  obtain ⟨lam', hlam'_gt, hq'_gt⟩ :=
    exists_gt_inv_perronRoot_one_sub_lt hirr (div_pos hε (mul_pos zero_lt_two hA_pos))
  have hlam_eq : 1 / Matrix.perronRoot P.lambdaMatrix = lam := by
    rw [← P.perronRoot_def]
    field_simp [hμ_pos.ne']
    linarith
  have hlam_lt : lam < lam' := hlam_eq ▸ hlam'_gt
  have hlam'_pos : 0 < lam' := hlam.trans hlam_lt
  have hsup' : 1 < P.perronRoot * lam' := by
    calc (1 : ℝ) = lam * P.perronRoot := hcrit.symm
      _ < lam' * P.perronRoot := mul_lt_mul_of_pos_right hlam_lt hμ_pos
      _ = P.perronRoot * lam' := mul_comm _ _
  obtain ⟨_, hα'_pos, hTot', -, -⟩ := supercritical_giant_asymp P hconn hlam'_pos hsup'
  let q' := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam'
  let α' : ℝ := ∑ k : Fin P.m, P.a k * (1 - q' k)
  have hα'_lt : α' < ε / 2 := by
    have hsum_lt : α' < ∑ k : Fin P.m, P.a k * (ε / (2 * A)) :=
      Finset.sum_lt_sum_of_nonempty P.univ_nonempty fun k _ ↦
        mul_lt_mul_of_pos_left (by linarith [hq'_gt k]) (P.ha k)
    have hsum_eq : ∑ k : Fin P.m, P.a k * (ε / (2 * A)) = ε / 2 := by
      rw [← Finset.sum_mul]
      change A * (ε / (2 * A)) = ε / 2
      field_simp [hA_pos.ne']
    linarith
  have hlim' := hTot' (1 / 2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq_set :
      {G : SimpleGraph (P.Vertex n) | ε ≤ |(largestComponentSize G : ℝ) / n - 0|} =
        {G | ⌈ε * (n : ℝ)⌉₊ ≤ largestComponentSize G} := by
    ext G
    simp only [Set.mem_ofPred_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnr.le), le_div_iff₀ hnr, Nat.ceil_le]
  have hmono :
      (P.measure (fun m ↦ lam / m) n).real {G | ⌈ε * (n : ℝ)⌉₊ ≤ largestComponentSize G} ≤
        (P.measure (fun m ↦ lam' / m) n).real {G | ⌈ε * (n : ℝ)⌉₊ ≤ largestComponentSize G} :=
    P.measure_real_mono_of_isUpperSet (div_le_div_of_nonneg_right hlam_lt.le hnr.le)
      (isUpperSet_largestComponentSize_ge _)
  have hsub' :
      {G : SimpleGraph (P.Vertex n) | ⌈ε * (n : ℝ)⌉₊ ≤ largestComponentSize G} ⊆
        {G | (1 / 2 : ℝ) ≤ |(largestComponentSize G : ℝ) / (α' * n) - 1|} := fun G hG ↦ by
    have hceil : ε * (n : ℝ) ≤ (largestComponentSize G : ℝ) := Nat.ceil_le.mp hG
    have hα'n : 0 < α' * (n : ℝ) := mul_pos hα'_pos hnr
    have hlt_num : (3 / 2 : ℝ) * (α' * n) < (largestComponentSize G : ℝ) := by
      have h1 : (3 / 2 : ℝ) * α' < ε := by linarith
      have h2 : (3 / 2 : ℝ) * α' * n < ε * n := mul_lt_mul_of_pos_right h1 hnr
      linarith
    have hgt : (3 / 2 : ℝ) < (largestComponentSize G : ℝ) / (α' * n) :=
      (lt_div_iff₀ hα'n).mpr hlt_num
    change (1 / 2 : ℝ) ≤ |(largestComponentSize G : ℝ) / (α' * n) - 1|
    exact (by linarith : (1 / 2 : ℝ) ≤ (largestComponentSize G : ℝ) / (α' * n) - 1).trans
      (le_abs_self _)
  rw [heq_set]
  exact hmono.trans (measureReal_mono hsub' (measure_ne_top _ _))

/-! ### 2. Main Inhomogeneous Phase-Transition Theorems -/

/-- Phase transition for the largest and non-giant connected components in a connected-type
finite-type inhomogeneous random graph model: subcritical `O(log n)` upper bound when
`lam * P.perronRoot < 1`, and supercritical linear giant component with survival fraction
`1 - q k`, per-type asymptotics, `q k < 1`, and `O(log n)` upper bound on all non-giant
components when `1 < lam * P.perronRoot`. -/
theorem main_thm_component (P : GraphModelParams) (hconn : P.IsConnectedCollapsed) {lam : ℝ}
    (hlam : 0 < lam) :
    (lam * P.perronRoot < 1 →
      ∃ C : ℝ, 0 < C ∧ Whp (P.measure fun m ↦ lam / m) fun n ↦
        {G | (largestComponentSize G : ℝ) ≤ C * Real.log n}) ∧
      (1 < lam * P.perronRoot →
        let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam
        (∀ k : Fin P.m, q k < 1) ∧
          0 < (∑ k : Fin P.m, P.a k * (1 - q k)) ∧
          AsympSimInProb (P.measure fun m ↦ lam / m)
            (fun _ G ↦ (largestComponentSize G : ℝ))
            (fun n ↦ (∑ k : Fin P.m, P.a k * (1 - q k)) * n) ∧
          (∀ k : Fin P.m, AsympSimInProb (P.measure fun m ↦ lam / m)
            (fun _ G ↦ (largestComponentCardType G k : ℝ))
            (fun n ↦ P.a k * (1 - q k) * n)) ∧
          ∃ β : ℝ, 0 < β ∧ Whp (P.measure fun m ↦ lam / m) fun n ↦
            {G : SimpleGraph (P.Vertex n) |
              (secondLargestComponentSize G : ℝ) ≤ β * Real.log n ∧
              ∀ [Nonempty (P.Vertex n)], ∀ C' : G.ConnectedComponent,
                C' ≠ largestComponent G → (C'.supp.ncard : ℝ) ≤ β * Real.log n}) := by
  refine ⟨fun hsub ↦ main_thm_component_subcritical P hconn hlam hsub, fun hsup ↦ ?_⟩
  obtain ⟨hq_lt, hS_pos, hTot, hType, β, hβ_pos, hsec_whp⟩ :=
    supercritical_giant_asymp P hconn hlam (by linarith)
  refine ⟨hq_lt, hS_pos, hTot, hType, β, hβ_pos, hsec_whp.mono ?_⟩
  refine Filter.Eventually.of_forall fun n G hG ↦ ⟨hG, ?_⟩
  intro _ C' hne
  have hle : C'.supp.ncard ≤ secondLargestComponentSize G :=
    le_secondLargestComponentSize_of_ne (Ne.symm hne) (largestComponent_spec G)
  exact (Nat.cast_le.mpr hle).trans hG

/-- Weighted operator-norm phase-transition theorem for connected-type finite-type inhomogeneous
random graphs: `largestComponentSize G / n → 0` in probability whenever
`lam * P.weightedOpNorm P.lambdaMatrix ≤ 1` (with `O(log n)` bound w.h.p. when `< 1`), and
supercritical giant-component asymptotics with survival fractions `1 - q k` plus strict
`O(log n)` second-largest component bound when `1 < lam * P.weightedOpNorm P.lambdaMatrix`. -/
theorem bollobas_thm (P : GraphModelParams) (hconn : P.IsConnectedCollapsed) {lam : ℝ}
    (hlam : 0 < lam) :
    ((lam * P.weightedOpNorm P.lambdaMatrix ≤ 1 →
        TendstoInProb (P.measure fun m ↦ lam / m)
          (fun n G ↦ (largestComponentSize G : ℝ) / n) 0) ∧
      (lam * P.weightedOpNorm P.lambdaMatrix < 1 →
        ∃ C : ℝ, 0 < C ∧ Whp (P.measure fun m ↦ lam / m) fun n ↦
          {G | (largestComponentSize G : ℝ) ≤ C * Real.log n})) ∧
      (1 < lam * P.weightedOpNorm P.lambdaMatrix →
        let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam
        AsympSimInProb (P.measure fun m ↦ lam / m)
          (fun _ G ↦ (largestComponentSize G : ℝ))
          (fun n ↦ (∑ k : Fin P.m, P.a k * (1 - q k)) * n) ∧
          (∀ k : Fin P.m, AsympSimInProb (P.measure fun m ↦ lam / m)
            (fun _ G ↦ (largestComponentCardType G k : ℝ))
            (fun n ↦ P.a k * (1 - q k) * n)) ∧
          ∃ C : ℝ, 0 < C ∧ Whp (P.measure fun m ↦ lam / m) fun n ↦
            {G : SimpleGraph (P.Vertex n) |
              (secondLargestComponentSize G : ℝ) < C * Real.log n}) := by
  rw [← P.perronRoot_eq_weightedOperatorNorm]
  refine ⟨⟨fun hle ↦ ?_, fun hsub ↦ main_thm_component_subcritical P hconn hlam hsub⟩,
    fun hsup ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with hcrit | hsub
    · exact tendstoInProb_largestComponentSize_div_of_critical P hconn hlam hcrit
    · exact tendstoInProb_largestComponentSize_div_of_subcritical P hconn hlam hsub
  · obtain ⟨_, _, hTot, hType, β, hβ_pos, hsec_whp⟩ :=
      supercritical_giant_asymp P hconn hlam (by linarith)
    refine ⟨hTot, hType, β + 1, add_pos hβ_pos one_pos, hsec_whp.mono ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn G hG
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hle : (secondLargestComponentSize G : ℝ) ≤ β * Real.log (n : ℝ) := hG
    change (secondLargestComponentSize G : ℝ) < (β + 1) * Real.log (n : ℝ)
    linarith

end InhomogeneousMain

/-! ### 3. Homogeneous Erdős–Rényi Phase Transition -/

section HomogeneousMain

/-- Classical phase transition for the homogeneous Erdős–Rényi random graph
`G(Fin n, clampedProb (c / n))` with `0 < c`: all components have size `< C * log n` w.h.p.
when `c < 1`, and a linear giant component `D * n ≤ largestComponentSize G ≤ C * n` with all
other components of size `< C * log n` w.h.p. when `1 < c`. -/
theorem erdos_renyi_phase_transition {c : ℝ} (hc0 : 0 < c) :
    (c < 1 → ∃ C : ℝ, 0 < C ∧ Whp (fun n ↦ G(Fin n, clampedProb (c / n))) fun n ↦
      {G | ∀ x : Fin n, (componentSize G x : ℝ) < C * Real.log n}) ∧
      (1 < c → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
        Whp (fun n ↦ G(Fin n, clampedProb (c / n))) fun n ↦
          {G | D * n ≤ (largestComponentSize G : ℝ) ∧
            (largestComponentSize G : ℝ) ≤ C * n ∧
            (secondLargestComponentSize G : ℝ) < C * Real.log n ∧
            ∀ [Nonempty (Fin n)], ∀ C' : G.ConnectedComponent,
              C' ≠ largestComponent G → (C'.supp.ncard : ℝ) < C * Real.log n}) := by
  refine ⟨fun hc1 ↦ erdos_renyi_component_subcritical hc0 hc1, fun hc1 ↦ ?_⟩
  have hsup : 1 < homogeneousParams.perronRoot * c := by
    rw [perronRoot_homogeneousParams, one_mul]
    exact hc1
  obtain ⟨hq_lt, _, hTot, _, β, hβ_pos, hsec_whp⟩ :=
    supercritical_giant_asymp homogeneousParams isConnectedCollapsed_homogeneousParams hc0 hsup
  let q := poissonExtinctionProb homogeneousParams.lambdaMatrix
    homogeneousParams.lambdaMatrix_nonneg c
  let k₀ : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
  have huniv : (Finset.univ : Finset (Fin homogeneousParams.m)) = {k₀} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by
      have hj : (j : ℕ) < 1 := homogeneousParams_m ▸ j.2
      have hk : (k₀ : ℕ) = 0 := rfl
      omega)
  have hα_sum : ∑ k : Fin homogeneousParams.m, homogeneousParams.a k * (1 - q k) = 1 - q k₀ := by
    rw [huniv, Finset.sum_singleton, homogeneousParams_a, one_mul]
  let α : ℝ := 1 - q k₀
  have hα_pos : 0 < α := sub_pos.mpr (hq_lt k₀)
  let D : ℝ := (1 - q k₀) / 2
  let C : ℝ := max 1 (β + 1)
  have hD_pos : 0 < D := half_pos hα_pos
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left 1 (β + 1))
  have hC_ge1 : 1 ≤ C := le_max_left 1 (β + 1)
  have hβ_lt_C : β < C := lt_of_lt_of_le (lt_add_one β) (le_max_right 1 (β + 1))
  have hTot' : AsympSimInProb (homogeneousParams.measure fun m ↦ c / m)
      (fun _ G ↦ (largestComponentSize G : ℝ)) (fun n ↦ α * n) := by
    rw [show α = ∑ k : Fin homogeneousParams.m, homogeneousParams.a k * (1 - q k)
      from hα_sum.symm]
    exact hTot
  have hD_whp : Whp (homogeneousParams.measure fun m ↦ c / m)
      fun n ↦ {G | D * n ≤ (largestComponentSize G : ℝ)} := by
    refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_ (hTot' (1 / 2) (by norm_num))
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hαn : 0 < α * (n : ℝ) := mul_pos hα_pos hnr
    have hlt : (largestComponentSize G : ℝ) < (α / 2) * n := not_le.mp hG
    have hdiv : (largestComponentSize G : ℝ) / (α * n) < 1 / 2 := by
      rw [div_lt_iff₀ hαn]
      linarith
    change (1 / 2 : ℝ) ≤ |(largestComponentSize G : ℝ) / (α * n) - 1|
    rw [abs_sub_comm]
    exact (by linarith : (1 / 2 : ℝ) ≤ 1 - (largestComponentSize G : ℝ) / (α * n)).trans
      (le_abs_self _)
  have hsec_lt_whp : Whp (homogeneousParams.measure fun m ↦ c / m)
      fun n ↦ {G | (secondLargestComponentSize G : ℝ) < C * Real.log n} := by
    refine hsec_whp.mono ?_
    filter_upwards [eventually_ge_atTop 2] with n hn G hG
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hle : (secondLargestComponentSize G : ℝ) ≤ β * Real.log (n : ℝ) := hG
    change (secondLargestComponentSize G : ℝ) < C * Real.log (n : ℝ)
    nlinarith
  have hboth := Whp.and (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) hD_whp hsec_lt_whp
  refine ⟨C, D, hC_pos, hD_pos, ?_⟩
  rw [whp_binomialRandom_iff_homogeneousParams]
  refine hboth.mono ?_
  filter_upwards with n G ⟨hG_lo, hG_sec⟩
  let G' := G.comap (homogeneousVertexEquiv n).symm
  have hG'_card : (largestComponentSize G' : ℝ) ≤ C * n := by
    have hle : (largestComponentSize G' : ℝ) ≤ n := by
      exact_mod_cast (largestComponentSize_le_card G').trans_eq (Fintype.card_fin n)
    have hleC : (n : ℝ) ≤ C * n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC_ge1 (Nat.cast_nonneg n)
    exact hle.trans hleC
  have hG'_sec : (secondLargestComponentSize G' : ℝ) < C * Real.log n := by
    change (secondLargestComponentSize (G.comap (homogeneousVertexEquiv n).symm) : ℝ) <
      C * Real.log n
    rwa [secondLargestComponentSize_comap]
  refine ⟨?_, hG'_card, hG'_sec, fun C' hne ↦ ?_⟩
  · rwa [largestComponentSize_comap]
  · have hle : C'.supp.ncard ≤ secondLargestComponentSize G' :=
      le_secondLargestComponentSize_of_ne (Ne.symm hne) (largestComponent_spec G')
    exact (Nat.cast_le.mpr hle).trans_lt hG'_sec

end HomogeneousMain

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness instantiating `main_thm_component` (subcritical and supercritical),
`bollobas_thm` (critical boundary and supercritical), and `erdos_renyi_phase_transition` on
`sampleTwoTypeParams` and `G(Fin n, clampedProb (2 / n))`. -/
theorem witness_giantComponentMain_sampleTwoTypeParams :
    let P := sampleTwoTypeParams
    let μ := P.perronRoot
    (0 < μ ∧ (1 / (2 * μ)) * μ < 1 ∧ (1 / μ) * P.weightedOpNorm P.lambdaMatrix = 1 ∧
      1 < (2 / μ) * μ) ∧
      (∃ C : ℝ, 0 < C ∧ Whp (P.measure fun m ↦ (1 / (2 * μ)) / m) fun n ↦
        {G | (largestComponentSize G : ℝ) ≤ C * Real.log n}) ∧
      TendstoInProb (P.measure fun m ↦ (1 / μ) / m)
        (fun n G ↦ (largestComponentSize G : ℝ) / n) 0 ∧
      (let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg (2 / μ)
      (∀ k : Fin P.m, q k < 1) ∧ 0 < (∑ k : Fin P.m, P.a k * (1 - q k)) ∧
        AsympSimInProb (P.measure fun m ↦ (2 / μ) / m)
          (fun _ G ↦ (largestComponentSize G : ℝ))
          (fun n ↦ (∑ k : Fin P.m, P.a k * (1 - q k)) * n)) ∧
      (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ Whp (fun n ↦ G(Fin n, clampedProb (2 / n))) fun n ↦
        {G | D * n ≤ (largestComponentSize G : ℝ) ∧ (largestComponentSize G : ℝ) ≤ C * n}) := by
  have hμ := perronRoot_pos_sampleTwoTypeParams
  have hconn := isConnectedCollapsed_sampleTwoTypeParams
  let P := sampleTwoTypeParams
  let μ := P.perronRoot
  have hsub_lt : (1 / (2 * μ)) * μ < 1 := by
    have heq : (1 / (2 * μ)) * μ = 1 / 2 := by
      calc (1 / (2 * μ)) * μ = (1 / 2) * (μ / μ) := by ring
        _ = 1 / 2 := by rw [div_self hμ.ne', mul_one]
    linarith
  have hcrit_eq : (1 / μ) * P.weightedOpNorm P.lambdaMatrix = 1 := by
    rw [← P.perronRoot_eq_weightedOperatorNorm]
    exact one_div_mul_cancel hμ.ne'
  have hsup_lt : 1 < (2 / μ) * μ := by
    rw [div_mul_cancel₀ _ hμ.ne']
    norm_num
  have hmain_sub :=
    (main_thm_component P hconn (div_pos one_pos (mul_pos zero_lt_two hμ))).1 hsub_lt
  have hbol_crit := (bollobas_thm P hconn (one_div_pos.mpr hμ)).1.1 hcrit_eq.le
  have hmain_sup := (main_thm_component P hconn (div_pos zero_lt_two hμ)).2 hsup_lt
  obtain ⟨C, D, hC, hD, hER⟩ :=
    (erdos_renyi_phase_transition (c := 2) zero_lt_two).2 one_lt_two
  refine ⟨⟨hμ, hsub_lt, hcrit_eq, hsup_lt⟩, hmain_sub, hbol_crit,
    ⟨hmain_sup.1, hmain_sup.2.1, hmain_sup.2.2.1⟩, C, D, hC, hD, ?_⟩
  refine hER.mono ?_
  filter_upwards with n G hG
  exact ⟨hG.1, hG.2.1⟩

end Witnesses

end Papers.arxiv_2411_02898

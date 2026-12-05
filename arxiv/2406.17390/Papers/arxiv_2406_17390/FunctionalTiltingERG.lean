module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs
public import Papers.arxiv_2406_17390.MGFConcentration
public import Papers.arxiv_2406_17390.TriangleVerticesLDP
public import Papers.arxiv_2406_17390.VariationalStirling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Functional Tilting Exponential Random Graphs

Formalizes Sections 3.1.2 and 3.3 of Chakraborty–van der Hofstad–den Hollander
(*Tame sparse exponential random graphs*) under standard Lean axioms:

1. **Partition function and $V_T(G_n)/n$ concentration (`theorem_func_tilting_partition`,
   `theorem_func_tilting_vt_tail_exp`, `theorem_func_tilting_vt_conc`)**: asymptotic evaluation
   of `(n * log n)⁻¹ * log Z_n(g)` and exponential-`n log n` concentration of `V_T(G_n) / n`
   at the unique maximizer `aStar ∈ (0, 1)` of `a ↦ g a - (1 / 3) * a` on `[0, 1]`
   (repaired Lemma `prop:thumar301259pm` and Theorem `thm-func-tilting-ERG`).
2. **Edge MGF, concentration, and LDP (`lemma_func_tilting_edge_mgf`,
   `theorem_func_tilting_edge_conc`, `remark_func_tilting_edge_ldp`)**: exact evaluation of the
   scaled edge log-MGF `n⁻¹ * log E_g[exp(t * e(G_n))] → (1 / 2) * lam * (exp t - 1) + aStar * t`
   for any continuous `g` on `[0, 1]` with unique interior maximizer, yielding edge concentration
   at `aStar + lam / 2` and the Gärtner–Ellis edge LDP (Lemma `lem-edge-MGF-functional`,
   Theorem `thm-func-tilting-ERG`, and Remark `rem-LDP-edges`).
3. **Power-tilting example and missing-`log n` counterexample (`powerTiltingFn`, `powerAlphaStar`,
   `corollary_power_functional_tilting`, `corollary_power_functional_tilting_vt_conc`,
   `corollary_power_functional_tilting_edge_conc`, `counterexample_cor_power_missing_log_n`)**:
   repaired Corollary `cor:weddec20308pm` with the `(n * log n)⁻¹` normalization and an explicit
   proof that dividing only by `n` diverges to `+∞` at `α = 1 / 2`, `β = 1 / 3`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Uniform Partition Sum Estimates and Exponential Tail Bounds -/

section UniformPartitionBounds

private lemma discreteMeasurableSpace_simpleGraph_local (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  ⟨fun s ↦ by
    change MeasurableSpace.MeasurableSet' inferInstance s
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial⟩

private noncomputable def funcTiltingSum (p : unitInterval) (g : ℝ → ℝ) (n : ℕ)
    (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S,
    Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q}

private lemma funcTiltingSum_nonneg (p : unitInterval) (g : ℝ → ℝ) (n : ℕ) (S : Finset ℕ) :
    0 ≤ funcTiltingSum p g n S :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg

private lemma funcTiltingSum_sparseER_eq (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    funcTiltingSum (sparseERProb lam n) g n (Finset.range (n + 1)) =
      functionalTiltingPartition lam g n := by
  rw [funcTiltingSum, functionalTiltingPartition_eq_sum, sparseERMeasure_def]

private lemma integral_functionalTiltingWeight_mul_indicator_eq_sum
    (p : unitInterval) (g : ℝ → ℝ) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∫ G, functionalTiltingWeight g n G *
        {G : SimpleGraph (Fin n) | P (triangleVertexCount G)}.indicator
          (1 : SimpleGraph (Fin n) → ℝ) G ∂erdosRenyiMeasure (Fin n) p =
      funcTiltingSum p g n ((Finset.range (n + 1)).filter P) := by
  classical
  have := discreteMeasurableSpace_simpleGraph_local n
  rw [integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype, funcTiltingSum]
  have hpart : ∀ q ∈ (Finset.range (n + 1)).filter P,
      Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
        (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
        (erdosRenyiMeasure (Fin n) p).real {G} *
          (functionalTiltingWeight g n G *
            {G : SimpleGraph (Fin n) | P (triangleVertexCount G)}.indicator
              (1 : SimpleGraph (Fin n) → ℝ) G) := by
    intro q hq
    have hPq : P q := (Finset.mem_filter.mp hq).2
    have hset : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} =
        ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
          ({G} : Set (SimpleGraph (Fin n))) := by ext G; simp
    rw [hset, measureReal_biUnion_finset
      (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G), Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    have hmem : G ∈ {G : SimpleGraph (Fin n) | P (triangleVertexCount G)} := by
      simp [hG, hPq]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, functionalTiltingWeight_def, hG,
      mul_comm]
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · have hbi : ((Finset.range (n + 1)).filter P).biUnion
        (fun q ↦ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q)) =
        Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ P (triangleVertexCount G)) := by
      ext G
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨q, ⟨_, hPq⟩, hGq⟩
        simpa [hGq] using hPq
      · intro hPG
        refine ⟨triangleVertexCount G, ⟨?_, hPG⟩, rfl⟩
        exact Nat.lt_succ_of_le (by simpa using triangleVertexCount_le_card G)
    rw [hbi]
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SimpleGraph (Fin n)))
        (fun G ↦ P (triangleVertexCount G))
        (fun G ↦ (erdosRenyiMeasure (Fin n) p).real {G} *
          (functionalTiltingWeight g n G *
            {G : SimpleGraph (Fin n) | P (triangleVertexCount G)}.indicator
              (1 : SimpleGraph (Fin n) → ℝ) G))).symm
    have hzero :
        ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ ¬P (triangleVertexCount G)),
          (erdosRenyiMeasure (Fin n) p).real {G} *
          (functionalTiltingWeight g n G *
            {G : SimpleGraph (Fin n) | P (triangleVertexCount G)}.indicator
              (1 : SimpleGraph (Fin n) → ℝ) G) = 0 := by
      refine Finset.sum_eq_zero fun G hG ↦ ?_
      have hnot : G ∉ {G : SimpleGraph (Fin n) | P (triangleVertexCount G)} := by
        simpa using (Finset.mem_filter.mp hG).2
      rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [smul_eq_mul, measureReal_def]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

private lemma integral_functionalTiltingWeight_eq_sum (p : unitInterval) (g : ℝ → ℝ) (n : ℕ) :
    ∫ G, functionalTiltingWeight g n G ∂erdosRenyiMeasure (Fin n) p =
      funcTiltingSum p g n (Finset.range (n + 1)) := by
  have h := integral_functionalTiltingWeight_mul_indicator_eq_sum p g n (fun _ ↦ True)
  have hind : ∀ G : SimpleGraph (Fin n),
      functionalTiltingWeight g n G *
          {G : SimpleGraph (Fin n) | True}.indicator (1 : SimpleGraph (Fin n) → ℝ) G =
        functionalTiltingWeight g n G := fun G ↦ by
    simp
  simp_rw [hind] at h
  simpa using h

private lemma abs_triangleMainLog_add_third_le {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (_hlam : lam_min ≤ lam_max) :
    ∃ M > 0, ∀ n ≥ 1, ∀ q ≤ n, ∀ lam : ℝ, lam_min ≤ lam → lam ≤ lam_max →
      |triangleMainLog n q lam + (1 / 3 : ℝ) * (q : ℝ) * Real.log n| ≤ M * (n : ℝ) := by
  have hcont : ContinuousOn (fun a : ℝ ↦ |linearLambda a 0 1|) (Set.Icc 0 1) :=
    (continuousOn_linearLambda 0 1).abs
  obtain ⟨a₀, _, ha₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hcont
  let M : ℝ := |linearLambda a₀ 0 1| + max |Real.log lam_min| |Real.log lam_max| + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ |linearLambda a₀ 0 1| := abs_nonneg _
    have h2 : 0 ≤ max |Real.log lam_min| |Real.log lam_max| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    dsimp only [M]
    linarith
  refine ⟨M, hM_pos, ?_⟩
  intro n hn q hq lam hlo hhi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_mem : (q : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg q) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hq)⟩
  have heq : triangleMainLog n q lam + (1 / 3 : ℝ) * (q : ℝ) * Real.log n =
      (n : ℝ) * linearLambda ((q : ℝ) / n) 0 lam := by
    rw [triangleMainLog_eq_linearLambda hn]
    ring
  have hsplit : linearLambda ((q : ℝ) / n) 0 lam =
      linearLambda ((q : ℝ) / n) 0 1 + ((q : ℝ) / n) * Real.log lam := by
    rw [linearLambda_def, linearLambda_def, Real.log_one]
    ring
  have hlog_bound : |Real.log lam| ≤ max |Real.log lam_min| |Real.log lam_max| := by
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_min hlo
    have h1 : Real.log lam_min ≤ Real.log lam := Real.log_le_log hlam_min hlo
    have h2 : Real.log lam ≤ Real.log lam_max := Real.log_le_log hlam_pos hhi
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
      le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hlin_bound : |linearLambda ((q : ℝ) / n) 0 lam| ≤ M := by
    rw [hsplit]
    have htri := abs_add_le (linearLambda ((q : ℝ) / n) 0 1) (((q : ℝ) / n) * Real.log lam)
    have h1 : |linearLambda ((q : ℝ) / n) 0 1| ≤ |linearLambda a₀ 0 1| := ha₀_max ha_mem
    have h2 : |((q : ℝ) / n) * Real.log lam| ≤ max |Real.log lam_min| |Real.log lam_max| := by
      rw [abs_mul, abs_of_nonneg ha_mem.1]
      exact (mul_le_mul_of_nonneg_right ha_mem.2 (abs_nonneg _)).trans (by simpa using hlog_bound)
    dsimp only [M]
    linarith
  rw [heq, abs_mul, abs_of_pos hn_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hlin_bound hn_pos.le

private lemma tendsto_err_div_nat_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) +
        Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hp1_ne : (n : ℝ) ^ ((9 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2_ne : (n : ℝ) ^ ((1 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hfirst : (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) / (n : ℝ) =
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [div_eq_div_iff hn_pos.ne' hp2_ne]
    calc
      (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)
        = ((n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.log (n : ℝ) := by ring
      _ = Real.log (n : ℝ) * (n : ℝ) := by rw [← hrpow]; ring
  rw [add_div, add_div, Real.rpow_one, hfirst]

private lemma tendsto_exp_neg_mul_n_log_n_zero {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n : ℕ ↦ Real.exp (-D * (n : ℝ) * Real.log n)) atTop (𝓝 0) := by
  have hnlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1 : ℝ)] with n hn
    dsimp only [Function.comp_def] at hn
    have hmul := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hneg : Tendsto (fun n : ℕ ↦ (-D) * ((n : ℝ) * Real.log (n : ℝ))) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hD) hnlog
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun n ↦ by
    dsimp only [Function.comp_def]
    congr 1
    ring

private lemma uniform_term_upper_bound {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) (g : ℝ → ℝ) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      ∀ q ≤ n,
        Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
            (erdosRenyiMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
          Real.exp ((n : ℝ) * Real.log n * (g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n)) +
            K * (n : ℝ)) := by
  have hlam_max : 0 < lam_max := lt_of_lt_of_le hlam_min hlam
  obtain ⟨C_up, hC_up_pos, N_up, hup⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform hlam_max
  obtain ⟨M, hM_pos, hM⟩ := abs_triangleMainLog_add_third_le hlam_min hlam
  obtain ⟨N_err, hN_err⟩ := eventually_atTop.mp
    (tendsto_err_div_nat_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨M + C_up + 1, by positivity, max (max N_up N_err) 2, ?_⟩
  intro n hn p hnp_lo hnp_hi q hq
  have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_err : N_err ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < (p : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le hlam_min hnp_lo) hn_pos.le
  have hprob := hup n hn_up p hp0 hnp_hi q hq
  have hmain := (abs_le.mp (hM n hn1 q hq ((n : ℝ) * (p : ℝ)) hnp_lo hnp_hi)).2
  have herr_div : ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ) ≤ 1 :=
    hN_err n hn_err
  have herr : (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1 ≤ (n : ℝ) :=
    (div_le_one hn_pos).mp herr_div
  have hmul_le := mul_le_mul_of_nonneg_left hprob
    (Real.exp_pos ((n : ℝ) * Real.log n * g ((q : ℝ) / n))).le
  refine hmul_le.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hthird : (n : ℝ) * Real.log n * ((1 / 3 : ℝ) * ((q : ℝ) / n)) =
      (1 / 3 : ℝ) * (q : ℝ) * Real.log n := by
    field_simp [hn_pos.ne']
  have hsub : (n : ℝ) * Real.log n * (g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n)) =
      (n : ℝ) * Real.log n * g ((q : ℝ) / n) - (1 / 3 : ℝ) * (q : ℝ) * Real.log n := by
    rw [mul_sub, hthird]
  rw [hsub]
  nlinarith

private lemma uniform_term_lower_bound {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) (g : ℝ → ℝ) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      ∀ q ≤ n, q = 0 ∨ 3 ≤ q →
        Real.exp ((n : ℝ) * Real.log n * (g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n)) -
            K * (n : ℝ)) ≤
          Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
            (erdosRenyiMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  obtain ⟨C_lo, hC_lo_pos, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam_min hlam
  obtain ⟨M, hM_pos, hM⟩ := abs_triangleMainLog_add_third_le hlam_min hlam
  refine ⟨M + 2 * C_lo + 1, by positivity, max N_lo 2, ?_⟩
  intro n hn p hnp_lo hnp_hi q hq hq_case
  have hn_lo : N_lo ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprob := hlo n hn_lo p hnp_lo hnp_hi q hq hq_case
  have hmain := (abs_le.mp (hM n hn1 q hq ((n : ℝ) * (p : ℝ)) hnp_lo hnp_hi)).1
  have hlog_le : Real.log (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left hprob
    (Real.exp_pos ((n : ℝ) * Real.log n * g ((q : ℝ) / n))).le
  refine le_trans ?_ hmul_le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hthird : (n : ℝ) * Real.log n * ((1 / 3 : ℝ) * ((q : ℝ) / n)) =
      (1 / 3 : ℝ) * (q : ℝ) * Real.log n := by
    field_simp [hn_pos.ne']
  have hsub : (n : ℝ) * Real.log n * (g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n)) =
      (n : ℝ) * Real.log n * g ((q : ℝ) / n) - (1 / 3 : ℝ) * (q : ℝ) * Real.log n := by
    rw [mul_sub, hthird]
  rw [hsub]
  nlinarith

private lemma uniform_funcTiltingSum_upper {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) (g : ℝ → ℝ) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      ∀ (S : Finset ℕ) (B : ℝ),
        S ⊆ Finset.range (n + 1) →
        (∀ q ∈ S, g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n) ≤ B) →
        funcTiltingSum p g n S ≤
          Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) := by
  obtain ⟨K, hK_pos, N₀, hterm⟩ := uniform_term_upper_bound hlam_min hlam g
  refine ⟨K + 2, by positivity, max N₀ 2, ?_⟩
  intro n hn p hnp_lo hnp_hi S B hS_sub hB
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hnlog_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg n) hlogn_nn
  have hsum_le : funcTiltingSum p g n S ≤
      (S.card : ℝ) * Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) := by
    rw [funcTiltingSum]
    calc
      ∑ q ∈ S, Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
            (erdosRenyiMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) | triangleVertexCount G = q}
        ≤ ∑ _q ∈ S, Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hq))
            refine (hterm n hn0 p hnp_lo hnp_hi q hq_le).trans (Real.exp_le_exp.mpr ?_)
            have hmul := mul_le_mul_of_nonneg_left (hB q hq) hnlog_nn
            linarith
      _ = (S.card : ℝ) * Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (S.card : ℝ) ≤ Real.exp (2 * (n : ℝ)) := by
    have hc1 : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans_eq (Finset.card_range (n + 1))
    have hc2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by linarith
    exact (hc1.trans hc2).trans (by simpa [add_comm] using Real.add_one_le_exp (2 * (n : ℝ)))
  calc
    funcTiltingSum p g n S
      ≤ (S.card : ℝ) * Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) := hsum_le
    _ ≤ Real.exp (2 * (n : ℝ)) * Real.exp ((n : ℝ) * Real.log n * B + K * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * Real.log n * B + (K + 2) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma uniform_funcTiltingSum_lower {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      Real.exp ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - ε)) ≤
        funcTiltingSum p g n (Finset.range (n + 1)) := by
  obtain ⟨K, hK_pos, N_lo, hterm⟩ := uniform_term_lower_bound hlam_min hlam g
  have hF_cont : ContinuousOn (fun a ↦ g a - (1 / 3 : ℝ) * a) (Set.Icc 0 1) :=
    hg.sub (continuousOn_const.mul continuousOn_id)
  have hfloor_tendsto : Tendsto (fun n : ℕ ↦ (Nat.floor (aStar * (n : ℝ)) : ℝ) / (n : ℝ))
      atTop (𝓝 aStar) := by
    have hlo_lim : Tendsto (fun n : ℕ ↦ aStar - (n : ℝ)⁻¹) atTop (𝓝 aStar) := by
      have hsub := (tendsto_const_nhds (x := aStar)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim
      (tendsto_const_nhds (x := aStar)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : aStar * (n : ℝ) - 1 < (Nat.floor (aStar * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (aStar * (n : ℝ))]
      rw [le_div_iff₀ hn_pos]
      have : (aStar - (n : ℝ)⁻¹) * (n : ℝ) = aStar * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (mul_nonneg haStar.1.le hn_pos.le)
  have hmem_ev : ∀ᶠ n : ℕ in atTop,
      (Nat.floor (aStar * (n : ℝ)) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
    exact (Nat.floor_le (mul_nonneg haStar.1.le hn_pos.le)).trans (by nlinarith [haStar.2])
  have hF_tendsto : Tendsto
      (fun n : ℕ ↦ g ((Nat.floor (aStar * (n : ℝ)) : ℝ) / n) -
        (1 / 3 : ℝ) * ((Nat.floor (aStar * (n : ℝ)) : ℝ) / n))
      atTop (𝓝 (g aStar - (1 / 3 : ℝ) * aStar)) := by
    have hwithin : Tendsto (fun n : ℕ ↦ (Nat.floor (aStar * (n : ℝ)) : ℝ) / (n : ℝ))
        atTop (𝓝[Set.Icc 0 1] aStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfloor_tendsto hmem_ev
    exact (hF_cont aStar ⟨haStar.1.le, haStar.2.le⟩).tendsto.comp hwithin
  have hF_ge : ∀ᶠ n : ℕ in atTop,
      g aStar - (1 / 3 : ℝ) * aStar - ε / 2 ≤
        g ((Nat.floor (aStar * (n : ℝ)) : ℝ) / n) -
          (1 / 3 : ℝ) * ((Nat.floor (aStar * (n : ℝ)) : ℝ) / n) :=
    hF_tendsto.eventually (le_mem_nhds (by linarith))
  have hlog_big : ∀ᶠ n : ℕ in atTop, K / (ε / 2) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hq_ge3 : ∀ᶠ n : ℕ in atTop, 3 ≤ Nat.floor (aStar * (n : ℝ)) := by
    have hmul_tendsto : Tendsto (fun n : ℕ ↦ aStar * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop haStar.1 tendsto_natCast_atTop_atTop
    filter_upwards [hmul_tendsto.eventually_ge_atTop (3 : ℝ)] with n hn
    exact Nat.le_floor hn
  have hcomb := hF_ge.and (hlog_big.and (hq_ge3.and (eventually_ge_atTop (max N_lo 2))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcomb
  refine ⟨N₀, fun n hn p hnp_lo hnp_hi ↦ ?_⟩
  rcases hN₀ n hn with ⟨hFn, hlogn, hq3, hn_max⟩
  have hn_lo : N_lo ≤ n := le_trans (le_max_left _ _) hn_max
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set q : ℕ := Nat.floor (aStar * (n : ℝ))
  have hq_le : q ≤ n := by
    have h1 : (q : ℝ) ≤ aStar * (n : ℝ) := Nat.floor_le (mul_nonneg haStar.1.le hn_pos.le)
    have h2 : (q : ℝ) ≤ (n : ℝ) := h1.trans (by nlinarith [haStar.2])
    exact_mod_cast h2
  have hsingle : Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
        (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
      funcTiltingSum p g n (Finset.range (n + 1)) := by
    rw [funcTiltingSum]
    exact Finset.single_le_sum
      (f := fun k : ℕ ↦ Real.exp ((n : ℝ) * Real.log n * g ((k : ℝ) / n)) *
        (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = k})
      (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le))
  have hlb := hterm n hn_lo p hnp_lo hnp_hi q hq_le (Or.inr hq3)
  refine le_trans (Real.exp_le_exp.mpr ?_) (hlb.trans hsingle)
  have hK_le : K ≤ (ε / 2) * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogn (half_pos hε).le
    rwa [mul_div_cancel₀ _ (half_pos hε).ne'] at h
  have hKn : K * (n : ℝ) ≤ (ε / 2) * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hFmul : (n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - ε / 2) ≤
      (n : ℝ) * Real.log n * (g ((q : ℝ) / n) - (1 / 3 : ℝ) * ((q : ℝ) / n)) :=
    mul_le_mul_of_nonneg_left hFn (mul_nonneg hn_pos.le hlogn_pos.le)
  linarith

private lemma uniform_funcTiltingSum_out_ratio_le_exp {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p p' : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      lam_min ≤ (n : ℝ) * (p' : ℝ) → (n : ℝ) * (p' : ℝ) ≤ lam_max →
      funcTiltingSum p g n
          ((Finset.range (n + 1)).filter (fun q : ℕ ↦ δ ≤ |(q : ℝ) / (n : ℝ) - aStar|)) ≤
        Real.exp (-D * (n : ℝ) * Real.log n) *
          funcTiltingSum p' g n (Finset.range (n + 1)) := by
  let Kset : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {a : ℝ | δ ≤ |a - aStar|}
  have hF_cont : ContinuousOn (fun a ↦ g a - (1 / 3 : ℝ) * a) (Set.Icc 0 1) :=
    hg.sub (continuousOn_const.mul continuousOn_id)
  by_cases hKne : Kset.Nonempty
  · have hK_closed : IsClosed {a : ℝ | δ ≤ |a - aStar|} :=
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hK_compact : IsCompact Kset := isCompact_Icc.inter_right hK_closed
    obtain ⟨a₀, ha₀K, ha₀_max⟩ :=
      hK_compact.exists_isMaxOn hKne (hF_cont.mono Set.inter_subset_left)
    set gap : ℝ := (g aStar - (1 / 3 : ℝ) * aStar) - (g a₀ - (1 / 3 : ℝ) * a₀)
    have hgap_pos : 0 < gap := by
      have hne : a₀ ≠ aStar := by
        intro heq
        have h1 : δ ≤ |a₀ - aStar| := ha₀K.2
        rw [heq, sub_self, abs_zero] at h1
        linarith
      exact sub_pos.mpr (huniq a₀ ha₀K.1 hne)
    obtain ⟨K_up, hK_up_pos, N_up, hup⟩ := uniform_funcTiltingSum_upper hlam_min hlam g
    obtain ⟨N_lo, hlo⟩ := uniform_funcTiltingSum_lower hlam_min hlam hg haStar (div_pos hgap_pos
      (by norm_num : (0 : ℝ) < 2))
    obtain ⟨N_log, hN_log⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (K_up / (gap / 4)))
    refine ⟨gap / 4, by positivity, max (max N_up N_lo) (max N_log 2), ?_⟩
    intro n hn p p' hnp_lo hnp_hi hnp'_lo hnp'_hi
    have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_log : N_log ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_up := hup n hn_up p hnp_lo hnp_hi
      ((Finset.range (n + 1)).filter (fun q : ℕ ↦ δ ≤ |(q : ℝ) / (n : ℝ) - aStar|))
      (g a₀ - (1 / 3 : ℝ) * a₀)
      (Finset.filter_subset _ _)
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq_range, hq_far⟩
        have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_range)
        have hmem : (q : ℝ) / (n : ℝ) ∈ Kset :=
          ⟨⟨div_nonneg (Nat.cast_nonneg q) hn_pos.le,
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr hq_le)⟩, hq_far⟩
        exact ha₀_max hmem)
    have hZ_lo := hlo n hn_lo p' hnp'_lo hnp'_hi
    have hlog_ge : K_up / (gap / 4) ≤ Real.log (n : ℝ) := hN_log n hn_log
    have hK_le : K_up ≤ (gap / 4) * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ gap / 4)
      rwa [mul_div_cancel₀ _ (by positivity : (gap / 4) ≠ 0)] at h
    have hexp_le :
        Real.exp ((n : ℝ) * Real.log n * (g a₀ - (1 / 3 : ℝ) * a₀) + K_up * (n : ℝ)) ≤
        Real.exp (-(gap / 4) * (n : ℝ) * Real.log n) *
          Real.exp ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - gap / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hKn : K_up * (n : ℝ) ≤ (gap / 4) * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      dsimp only [gap] at hKn ⊢
      linarith
    exact hS_up.trans (hexp_le.trans (mul_le_mul_of_nonneg_left hZ_lo (Real.exp_pos _).le))
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, 1, ?_⟩
    intro n hn p p' _ _ _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hempty :
        (Finset.range (n + 1)).filter (fun q : ℕ ↦ δ ≤ |(q : ℝ) / (n : ℝ) - aStar|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hfar
      have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hmem : (q : ℝ) / (n : ℝ) ∈ Kset :=
        ⟨⟨div_nonneg (Nat.cast_nonneg q) hn_pos.le,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr hq_le)⟩, hfar⟩
      rw [hKne] at hmem
      exact hmem
    rw [hempty, funcTiltingSum, Finset.sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (funcTiltingSum_nonneg _ _ _ _)

end UniformPartitionBounds

/-! ### 2. Partition Function and Triangle-Vertex Concentration -/

section PartitionAndVTConcentration

/-- Theorem `thm-func-tilting-ERG` and Lemma `prop:thumar301259pm`: logarithmic asymptotics of
the functional-tilting partition function at scale `n * log n`. -/
theorem theorem_func_tilting_partition {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      g a - (1 / 3 : ℝ) * a ≤ g aStar - (1 / 3 : ℝ) * aStar) :
    Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) * Real.log n)⁻¹ * Real.log (functionalTiltingPartition lam g n))
      atTop (𝓝 (g aStar - (1 / 3 : ℝ) * aStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K_up, hK_up_pos, N_up, hup⟩ := uniform_funcTiltingSum_upper hlam le_rfl g
  obtain ⟨N_lo, hlo⟩ := uniform_funcTiltingSum_lower hlam le_rfl hg haStar (half_pos hε)
  obtain ⟨N_log, hN_log⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (K_up / (ε / 2)))
  refine ⟨max (max N_up N_lo) (max N_log (Nat.ceil lam + 2)), fun n hn ↦ ?_⟩
  have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lam2 : Nat.ceil lam + 2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _) hn_lam2
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 2) hn_lam2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnlog_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
  have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]
    field_simp [hn_pos.ne']
  have hZ_pos : 0 < functionalTiltingPartition lam g n := functionalTiltingPartition_pos lam g n
  have hZ_up : functionalTiltingPartition lam g n ≤
      Real.exp ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar) + K_up * (n : ℝ)) := by
    rw [← funcTiltingSum_sparseER_eq]
    exact hup n hn_up (sparseERProb lam n) hnp.ge hnp.le (Finset.range (n + 1))
      (g aStar - (1 / 3 : ℝ) * aStar) (Finset.Subset.refl _) (fun q hq ↦ by
        have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        exact hmax ((q : ℝ) / n)
          ⟨div_nonneg (Nat.cast_nonneg q) hn_pos.le,
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr hq_le)⟩)
  have hZ_lo : Real.exp ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - ε / 2)) ≤
      functionalTiltingPartition lam g n := by
    rw [← funcTiltingSum_sparseER_eq]
    exact hlo n hn_lo (sparseERProb lam n) hnp.ge hnp.le
  have hlog_up : Real.log (functionalTiltingPartition lam g n) ≤
      (n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar) + K_up * (n : ℝ) :=
    (Real.log_le_iff_le_exp hZ_pos).mpr hZ_up
  have hlog_lo : (n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - ε / 2) ≤
      Real.log (functionalTiltingPartition lam g n) :=
    (Real.le_log_iff_exp_le hZ_pos).mpr hZ_lo
  have hdiv_up : ((n : ℝ) * Real.log n)⁻¹ * Real.log (functionalTiltingPartition lam g n) ≤
      g aStar - (1 / 3 : ℝ) * aStar + K_up / Real.log n := by
    have h := mul_le_mul_of_nonneg_left hlog_up (inv_nonneg.mpr hnlog_pos.le)
    have hrew : ((n : ℝ) * Real.log n)⁻¹ *
          ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar) + K_up * (n : ℝ)) =
        g aStar - (1 / 3 : ℝ) * aStar + K_up / Real.log n := by
      field_simp [hn_pos.ne', hlogn_pos.ne']
    linarith
  have hdiv_lo : g aStar - (1 / 3 : ℝ) * aStar - ε / 2 ≤
      ((n : ℝ) * Real.log n)⁻¹ * Real.log (functionalTiltingPartition lam g n) := by
    have h := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hnlog_pos.le)
    have hrew : ((n : ℝ) * Real.log n)⁻¹ *
          ((n : ℝ) * Real.log n * (g aStar - (1 / 3 : ℝ) * aStar - ε / 2)) =
        g aStar - (1 / 3 : ℝ) * aStar - ε / 2 := by
      field_simp [hn_pos.ne', hlogn_pos.ne']
    linarith
  have hK_div : K_up / Real.log n ≤ ε / 2 := by
    have hlog_ge : K_up / (ε / 2) ≤ Real.log (n : ℝ) := hN_log n hn_log
    rw [div_le_iff₀ hlogn_pos]
    have h := mul_le_mul_of_nonneg_left hlog_ge (half_pos hε).le
    rw [mul_div_cancel₀ _ (half_pos hε).ne'] at h
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Exponential-`n log n` tail bound for `V_T(G_n) / n` under `functionalTiltingMeasure lam g n`
when `a ↦ g a - (1 / 3) * a` has a unique maximizer `aStar ∈ (0, 1)`. -/
theorem theorem_func_tilting_vt_tail_exp {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      (functionalTiltingMeasure lam g n).real
          {G : SimpleGraph (Fin n) | δ ≤ |(triangleVertexCount G : ℝ) / n - aStar|} ≤
        Real.exp (-D * (n : ℝ) * Real.log n) := by
  obtain ⟨D, hD_pos, N₀, hbound⟩ :=
    uniform_funcTiltingSum_out_ratio_le_exp hlam le_rfl hg haStar huniq hδ
  refine ⟨D, hD_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ (Nat.ceil lam + 1))] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_lam1 : Nat.ceil lam + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn_lam1)
  have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]
    field_simp [hn_pos.ne']
  classical
  rw [functionalTiltingMeasure_real_apply, sparseERMeasure_def,
    integral_functionalTiltingWeight_mul_indicator_eq_sum (sparseERProb lam n) g n
      (fun q ↦ δ ≤ |(q : ℝ) / (n : ℝ) - aStar|)]
  have hratio := hbound n hn0 (sparseERProb lam n) (sparseERProb lam n)
    hnp.ge hnp.le hnp.ge hnp.le
  rw [funcTiltingSum_sparseER_eq] at hratio
  have hZ_pos : 0 < functionalTiltingPartition lam g n := functionalTiltingPartition_pos lam g n
  have hmul := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hZ_pos.le)
  refine hmul.trans_eq ?_
  rw [← mul_assoc, mul_comm (functionalTiltingPartition lam g n)⁻¹ _, mul_assoc,
    inv_mul_cancel₀ hZ_pos.ne', mul_one]

/-- Repaired Lemma `prop:thumar301259pm` and Theorem `thm-func-tilting-ERG`: under uniqueness
of the interior maximizer `aStar ∈ (0, 1)`, `V_T(G_n) / n → aStar` in probability under
`functionalTiltingMeasure lam g n`. -/
theorem theorem_func_tilting_vt_conc {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam g n)
      (fun n G ↦ (triangleVertexCount G : ℝ) / n) aStar := by
  intro δ hδ
  obtain ⟨D, hD_pos, htail⟩ := theorem_func_tilting_vt_tail_exp hlam hg haStar huniq hδ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_n_log_n_zero hD_pos)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) htail

end PartitionAndVTConcentration

/-! ### 3. Edge MGF, Concentration, and Large Deviation Principle -/

section EdgeMGFAndLDP

private lemma triangleMainLog_sub_eq (n q : ℕ) {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    triangleMainLog n q lam₁ - triangleMainLog n q lam₂ = (q : ℝ) * Real.log (lam₁ / lam₂) := by
  rw [triangleMainLog_def, triangleMainLog_def, Real.log_div h₁.ne' h₂.ne']
  ring

private lemma tendsto_tilted_partition_ratio {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar)
    (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log
          (funcTiltingSum (tiltedEdgeProb (sparseERProb lam n) t) g n (Finset.range (n + 1)) /
            functionalTiltingPartition lam g n))
      atTop (𝓝 (aStar * t)) := by
  set lam' : ℝ := lam * Real.exp t
  have hlam'_pos : 0 < lam' := mul_pos hlam (Real.exp_pos t)
  set lam_min : ℝ := min lam lam' / 2
  set lam_max : ℝ := max lam lam' * 2
  have hlam_min_pos : 0 < lam_min := by positivity
  have hlam_le : lam_min ≤ lam_max := by
    dsimp only [lam_min, lam_max]
    linarith [min_le_left lam lam', le_max_left lam lam']
  have hlam_in : lam_min ≤ lam ∧ lam ≤ lam_max :=
    ⟨by dsimp only [lam_min]; linarith [min_le_left lam lam'],
      by dsimp only [lam_max]; linarith [le_max_left lam lam']⟩
  have hlam'_in_strict : lam_min < lam' ∧ lam' < lam_max :=
    ⟨by dsimp only [lam_min]; linarith [min_le_right lam lam'],
      by dsimp only [lam_max]; linarith [le_max_right lam lam']⟩
  have hp'_in : ∀ᶠ n : ℕ in atTop,
      lam_min ≤ (n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ∧
        (n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ≤ lam_max := by
    have hlt := tendsto_mul_tiltedEdgeProb hlam t
    exact (hlt.eventually (le_mem_nhds hlam'_in_strict.1)).and
      (hlt.eventually (ge_mem_nhds hlam'_in_strict.2))
  obtain ⟨C_up, hC_up_pos, N_up, hup_prob⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform (lt_of_lt_of_le hlam_min_pos hlam_le)
  obtain ⟨C_lo, hC_lo_pos, N_lo, hlo_prob⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam_min_pos hlam_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  set δ : ℝ := ε' / (4 * (|t| + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨D, hD_pos, N_out, hout⟩ :=
    uniform_funcTiltingSum_out_ratio_le_exp hlam_min_pos hlam_le hg haStar huniq hδ_pos
  have hratio_t := tendsto_log_tiltedEdgeProb_div_sparseERProb hlam t
  have hratio_close : ∀ᶠ n : ℕ in atTop,
      |Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ)) - t| ≤
        ε' / 4 := by
    have hball := (Metric.tendsto_atTop.mp hratio_t) (ε' / 4) (by positivity)
    filter_upwards [eventually_atTop.mpr hball] with n hn
    exact le_of_lt (by simpa [Real.dist_eq] using hn)
  have herr_small : ∀ᶠ n : ℕ in atTop,
      C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) +
        C_lo * (Real.log n + 1) ≤ (ε' / 2) * (n : ℝ) := by
    have hcomb_zero : Tendsto
        (fun n : ℕ ↦ (C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) +
          C_lo * (Real.log n + 1)) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C_up *
            (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using tendsto_err_div_nat_zero.const_mul C_up
      have h2 : Tendsto (fun n : ℕ ↦ C_lo * ((Real.log (n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
        have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
          have h :=
            ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
              tendsto_natCast_atTop_atTop
          simpa [Function.comp_def, Real.rpow_one] using h
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hadd : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
          simpa [add_div] using hlog.add hinv
        simpa using hadd.const_mul C_lo
      have h12 : Tendsto (fun n : ℕ ↦
          C_up * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)) +
            C_lo * ((Real.log (n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using h1.add h2
      exact h12.congr fun n ↦ by ring
    filter_upwards [hcomb_zero.eventually (ge_mem_nhds (half_pos hε'_pos)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hn_pos).mp hn
  have htail_half : ∀ᶠ n : ℕ in atTop, Real.exp (-D * (n : ℝ) * Real.log n) ≤ 1 / 2 :=
    (tendsto_exp_neg_mul_n_log_n_zero hD_pos).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have htail_exp : ∀ᶠ n : ℕ in atTop,
      -D * (n : ℝ) * Real.log n ≤ (aStar * t + ε') * (n : ℝ) := by
    have hlog_ge : ∀ᶠ n : ℕ in atTop, (|aStar * t| + ε') / D ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hlog_ge, eventually_ge_atTop (1 : ℕ)] with n hlog h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : |aStar * t| + ε' ≤ D * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog hD_pos.le
      rwa [mul_div_cancel₀ _ hD_pos.ne'] at h
    have hneg : -D * Real.log (n : ℝ) ≤ aStar * t + ε' := by
      linarith [neg_abs_le (aStar * t)]
    have h := mul_le_mul_of_nonneg_right hneg hn_pos.le
    linarith
  have hlog2_small : ∀ᶠ n : ℕ in atTop, Real.log 2 / (n : ℝ) < ε' :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε'_pos)
  have hev := hp'_in.and (hratio_close.and (herr_small.and (htail_half.and
    (htail_exp.and (hlog2_small.and
      (eventually_ge_atTop (max (max N_up N_lo) (max N_out (Nat.ceil lam + 2)))))))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rcases hN₁ n hn with
    ⟨⟨hp'_lo, hp'_hi⟩, hratio_n, herr_n, hhalf_n, htail_n, hlog2_n, hn_max⟩
  have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_max
  have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_max
  have hn_out : N_out ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_max
  have hn_lam2 : Nat.ceil lam + 2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 2) hn_lam2)
  set p := sparseERProb lam n
  set p' := tiltedEdgeProb p t
  have hnp : (n : ℝ) * (p : ℝ) = lam := by
    dsimp only [p]
    rw [coe_sparseERProb_of_le hlam.le hn_lam]
    field_simp [hn_pos.ne']
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right (hnp.symm ▸ hlam) hn_pos.le
  have hp'_pos : 0 < (p' : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le hlam_min_pos hp'_lo) hn_pos.le
  have hnp_lo : lam_min ≤ (n : ℝ) * (p : ℝ) := hnp.symm ▸ hlam_in.1
  have hnp_hi : (n : ℝ) * (p : ℝ) ≤ lam_max := hnp.symm ▸ hlam_in.2
  classical
  let S_out : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun q : ℕ ↦ δ ≤ |(q : ℝ) / (n : ℝ) - aStar|)
  let S_in : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun q : ℕ ↦ ¬(δ ≤ |(q : ℝ) / (n : ℝ) - aStar|))
  have hsplit_p : functionalTiltingPartition lam g n =
      funcTiltingSum p g n S_out + funcTiltingSum p g n S_in := by
    rw [← funcTiltingSum_sparseER_eq, funcTiltingSum, funcTiltingSum, funcTiltingSum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit_p' : funcTiltingSum p' g n (Finset.range (n + 1)) =
      funcTiltingSum p' g n S_out + funcTiltingSum p' g n S_in := by
    rw [funcTiltingSum, funcTiltingSum, funcTiltingSum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hterm_comp : ∀ q ∈ S_in,
      Real.exp ((aStar * t - ε') * (n : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q} ≤
        (erdosRenyiMeasure (Fin n) p').real {G | triangleVertexCount G = q} ∧
      (erdosRenyiMeasure (Fin n) p').real {G | triangleVertexCount G = q} ≤
        Real.exp ((aStar * t + ε') * (n : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q} := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_range, hq_near⟩
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_range)
    have hq_lt : |(q : ℝ) / (n : ℝ) - aStar| < δ := not_le.mp hq_near
    by_cases hq12 : q = 1 ∨ q = 2
    · have hempty : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rcases hq12 with rfl | rfl
        · exact (triangleVertexCount_ne_one_two G).1
        · exact (triangleVertexCount_ne_one_two G).2
      simp only [hempty, measureReal_empty, mul_zero, le_rfl, and_self]
    · have hq_case : q = 0 ∨ 3 ≤ q := by omega
      have hp_up := hup_prob n hn_up p hp_pos hnp_hi q hq_le
      have hp_lo := hlo_prob n hn_lo p hnp_lo hnp_hi q hq_le hq_case
      have hp'_up := hup_prob n hn_up p' hp'_pos hp'_hi q hq_le
      have hp'_lo := hlo_prob n hn_lo p' hp'_lo hp'_hi q hq_le hq_case
      set r : ℝ := Real.log ((p' : ℝ) / (p : ℝ))
      have hdiff_log : triangleMainLog n q ((n : ℝ) * (p' : ℝ)) -
          triangleMainLog n q ((n : ℝ) * (p : ℝ)) = (q : ℝ) * r := by
        rw [triangleMainLog_sub_eq n q (mul_pos hn_pos hp'_pos) (mul_pos hn_pos hp_pos)]
        congr 2
        field_simp [hn_pos.ne']
      have hqr_close : |(q : ℝ) * r - aStar * t * (n : ℝ)| ≤ (ε' / 2) * (n : ℝ) := by
        have hident : (q : ℝ) * r - aStar * t * (n : ℝ) =
            (q : ℝ) * (r - t) + ((q : ℝ) / (n : ℝ) - aStar) * (n : ℝ) * t := by
          field_simp [hn_pos.ne']
          ring
        rw [hident]
        have htri := abs_add_le ((q : ℝ) * (r - t)) (((q : ℝ) / (n : ℝ) - aStar) * (n : ℝ) * t)
        have h1 : |(q : ℝ) * (r - t)| ≤ (ε' / 4) * (n : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
          exact (mul_le_mul (Nat.cast_le.mpr hq_le) hratio_n (abs_nonneg _) hn_pos.le).trans_eq
            (mul_comm _ _)
        have h2 : |((q : ℝ) / (n : ℝ) - aStar) * (n : ℝ) * t| ≤ (ε' / 4) * (n : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hn_pos]
          have hdt : δ * |t| ≤ ε' / 4 := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (|t| + 1))]
            have hstep : ε' * |t| ≤ ε' * (|t| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε'_pos.le
            linarith only [hstep]
          have hmul : |(q : ℝ) / (n : ℝ) - aStar| * (n : ℝ) * |t| ≤ δ * |t| * (n : ℝ) := by
            have h := mul_le_mul_of_nonneg_right hq_lt.le (mul_nonneg hn_pos.le (abs_nonneg t))
            calc
              |(q : ℝ) / (n : ℝ) - aStar| * (n : ℝ) * |t|
                = |(q : ℝ) / (n : ℝ) - aStar| * ((n : ℝ) * |t|) := by ring
              _ ≤ δ * ((n : ℝ) * |t|) := h
              _ = δ * |t| * (n : ℝ) := by ring
          exact hmul.trans (mul_le_mul_of_nonneg_right hdt hn_pos.le)
        linarith only [htri, h1, h2]
      constructor
      · refine le_trans (mul_le_mul_of_nonneg_left hp_up (Real.exp_pos _).le) ?_
        rw [← Real.exp_add]
        refine le_trans (Real.exp_le_exp.mpr ?_) hp'_lo
        have hlo_qr := (abs_le.mp hqr_close).1
        linarith only [hdiff_log, hlo_qr, herr_n]
      · refine hp'_up.trans (le_trans (Real.exp_le_exp.mpr ?_)
          (by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_left hp_lo (Real.exp_pos _).le))
        have hhi_qr := (abs_le.mp hqr_close).2
        linarith only [hdiff_log, hhi_qr, herr_n]
  have hSin_lo : Real.exp ((aStar * t - ε') * (n : ℝ)) * funcTiltingSum p g n S_in ≤
      funcTiltingSum p' g n S_in := by
    rw [funcTiltingSum, funcTiltingSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_lo := (hterm_comp q hq).1
    have hmul := mul_le_mul_of_nonneg_left hq_lo
      (Real.exp_pos ((n : ℝ) * Real.log n * g ((q : ℝ) / n))).le
    linarith
  have hSin_hi : funcTiltingSum p' g n S_in ≤
      Real.exp ((aStar * t + ε') * (n : ℝ)) * funcTiltingSum p g n S_in := by
    rw [funcTiltingSum, funcTiltingSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_hi := (hterm_comp q hq).2
    have hmul := mul_le_mul_of_nonneg_left hq_hi
      (Real.exp_pos ((n : ℝ) * Real.log n * g ((q : ℝ) / n))).le
    linarith
  have hSout_p : funcTiltingSum p g n S_out ≤
      Real.exp (-D * (n : ℝ) * Real.log n) * functionalTiltingPartition lam g n := by
    rw [← funcTiltingSum_sparseER_eq]
    exact hout n hn_out p p hnp_lo hnp_hi hnp_lo hnp_hi
  have hSout_p' : funcTiltingSum p' g n S_out ≤
      Real.exp (-D * (n : ℝ) * Real.log n) * functionalTiltingPartition lam g n := by
    rw [← funcTiltingSum_sparseER_eq]
    exact hout n hn_out p' p hp'_lo hp'_hi hnp_lo hnp_hi
  have hZ_pos : 0 < functionalTiltingPartition lam g n := functionalTiltingPartition_pos lam g n
  have hSin_p_ge : (1 / 2 : ℝ) * functionalTiltingPartition lam g n ≤
      funcTiltingSum p g n S_in := by
    have h1 : funcTiltingSum p g n S_out ≤ (1 / 2 : ℝ) * functionalTiltingPartition lam g n :=
      hSout_p.trans (mul_le_mul_of_nonneg_right hhalf_n hZ_pos.le)
    linarith
  have hSin_p_le : funcTiltingSum p g n S_in ≤ functionalTiltingPartition lam g n := by
    have hnn := funcTiltingSum_nonneg p g n S_out
    linarith
  have hZ'_lo : (1 / 2 : ℝ) * Real.exp ((aStar * t - ε') * (n : ℝ)) *
        functionalTiltingPartition lam g n ≤
      funcTiltingSum p' g n (Finset.range (n + 1)) := by
    have hnn := funcTiltingSum_nonneg p' g n S_out
    have h1 : Real.exp ((aStar * t - ε') * (n : ℝ)) *
          ((1 / 2 : ℝ) * functionalTiltingPartition lam g n) ≤
        funcTiltingSum p' g n S_in :=
      (mul_le_mul_of_nonneg_left hSin_p_ge (Real.exp_pos _).le).trans hSin_lo
    linarith
  have hZ'_hi : funcTiltingSum p' g n (Finset.range (n + 1)) ≤
      2 * Real.exp ((aStar * t + ε') * (n : ℝ)) * functionalTiltingPartition lam g n := by
    have h1 : funcTiltingSum p' g n S_in ≤
        Real.exp ((aStar * t + ε') * (n : ℝ)) * functionalTiltingPartition lam g n :=
      hSin_hi.trans (mul_le_mul_of_nonneg_left hSin_p_le (Real.exp_pos _).le)
    have h2 : funcTiltingSum p' g n S_out ≤
        Real.exp ((aStar * t + ε') * (n : ℝ)) * functionalTiltingPartition lam g n :=
      hSout_p'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htail_n) hZ_pos.le)
    linarith
  have hratio_lo : (1 / 2 : ℝ) * Real.exp ((aStar * t - ε') * (n : ℝ)) ≤
      funcTiltingSum p' g n (Finset.range (n + 1)) / functionalTiltingPartition lam g n :=
    (le_div_iff₀ hZ_pos).mpr hZ'_lo
  have hratio_hi : funcTiltingSum p' g n (Finset.range (n + 1)) /
        functionalTiltingPartition lam g n ≤
      2 * Real.exp ((aStar * t + ε') * (n : ℝ)) :=
    (div_le_iff₀ hZ_pos).mpr hZ'_hi
  have hratio_pos : 0 < funcTiltingSum p' g n (Finset.range (n + 1)) /
      functionalTiltingPartition lam g n :=
    lt_of_lt_of_le (by positivity) hratio_lo
  have hlog_lo : (aStar * t - ε') * (n : ℝ) - Real.log 2 ≤
      Real.log (funcTiltingSum p' g n (Finset.range (n + 1)) /
        functionalTiltingPartition lam g n) := by
    have h := Real.log_le_log (by positivity) hratio_lo
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp] at h
    linarith
  have hlog_hi : Real.log (funcTiltingSum p' g n (Finset.range (n + 1)) /
        functionalTiltingPartition lam g n) ≤
      (aStar * t + ε') * (n : ℝ) + Real.log 2 := by
    have h := Real.log_le_log hratio_pos hratio_hi
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hdiv_lo : aStar * t - ε' - Real.log 2 / (n : ℝ) ≤
      (n : ℝ)⁻¹ * Real.log (funcTiltingSum p' g n (Finset.range (n + 1)) /
        functionalTiltingPartition lam g n) := by
    have h := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * ((aStar * t - ε') * (n : ℝ) - Real.log 2) =
        aStar * t - ε' - Real.log 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hdiv_hi : (n : ℝ)⁻¹ * Real.log (funcTiltingSum p' g n (Finset.range (n + 1)) /
        functionalTiltingPartition lam g n) ≤
      aStar * t + ε' + Real.log 2 / (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * ((aStar * t + ε') * (n : ℝ) + Real.log 2) =
        aStar * t + ε' + Real.log 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  dsimp only [ε'] at hdiv_lo hdiv_hi hlog2_n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Lemma `lem-edge-MGF-functional`: scaled edge log-MGF under `functionalTiltingMeasure lam g n`
converges to `edgeLimCGF lam aStar t = (1 / 2) * lam * (exp t - 1) + aStar * t`. -/
theorem lemma_func_tilting_edge_mgf {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar)
    (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ *
          Real.log (∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂functionalTiltingMeasure lam g n))
      atTop (𝓝 (edgeLimCGF lam aStar t)) := by
  have hsum := (tendsto_tiltedEdgePhi_pow_choose_two hlam t).add
    (tendsto_tilted_partition_ratio hlam hg haStar huniq t)
  rw [← edgeLimCGF_apply lam aStar t] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have hmgf_eq :
      ∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂functionalTiltingMeasure lam g n =
        (tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2) *
          (funcTiltingSum (tiltedEdgeProb (sparseERProb lam n) t) g n (Finset.range (n + 1)) /
            functionalTiltingPartition lam g n) := by
    rw [integral_functionalTiltingMeasure, sparseERMeasure_def]
    have hcomm :
        (∫ G, functionalTiltingWeight g n G * Real.exp (t * (edgeCount G : ℝ))
          ∂erdosRenyiMeasure (Fin n) (sparseERProb lam n)) =
        ∫ G, Real.exp (t * (edgeCount G : ℝ)) * functionalTiltingWeight g n G
          ∂erdosRenyiMeasure (Fin n) (sparseERProb lam n) :=
      integral_congr_ae (ae_of_all _ fun G ↦ mul_comm _ _)
    rw [hcomm, integral_exp_edgeCount_mul, integral_functionalTiltingWeight_eq_sum]
    ring
  have hphi_pos : 0 < (tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2) :=
    pow_pos (tiltedEdgePhi_pos _ _) _
  have hZ'_pos :
      0 < funcTiltingSum (tiltedEdgeProb (sparseERProb lam n) t) g n (Finset.range (n + 1)) := by
    rw [← integral_functionalTiltingWeight_eq_sum]
    have := discreteMeasurableSpace_simpleGraph_local n
    rw [integral_pos_iff_support_of_nonneg (fun G ↦ (functionalTiltingWeight_pos g n G).le)
      Integrable.of_finite]
    have hsupp : Function.support (functionalTiltingWeight g n) = Set.univ := by
      ext G
      simp [(functionalTiltingWeight_pos g n G).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hZ_pos : 0 < functionalTiltingPartition lam g n := functionalTiltingPartition_pos lam g n
  rw [hmgf_eq, Real.log_mul hphi_pos.ne' (div_pos hZ'_pos hZ_pos).ne', mul_add]

/-- Theorem `thm-func-tilting-ERG`: under uniqueness of the interior maximizer `aStar ∈ (0, 1)`,
`e(G_n) / n → aStar + lam / 2` in probability under `functionalTiltingMeasure lam g n`. -/
theorem theorem_func_tilting_edge_conc {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam g n)
      (fun n G ↦ (edgeCount G : ℝ) / n) (aStar + lam / 2) := by
  have hmeas : ∀ n, Measurable (fun G : SimpleGraph (Fin n) ↦ (edgeCount G : ℝ)) := fun n ↦ by
    have := discreteMeasurableSpace_simpleGraph_local n
    exact Measurable.of_discrete
  have hint : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun G : SimpleGraph (Fin n) ↦ Real.exp (t * (edgeCount G : ℝ)))
        (functionalTiltingMeasure lam g n) := fun _ ↦
    Eventually.of_forall fun n ↦ by
      have := discreteMeasurableSpace_simpleGraph_local n
      exact Integrable.of_finite
  have hφ0 : edgeLimCGF lam aStar 0 = 0 := by
    simp [edgeLimCGF_apply]
  have hφ_deriv : HasDerivAt (edgeLimCGF lam aStar) (aStar + lam / 2) 0 := by
    have h := hasDerivAt_edgeLimCGF lam aStar 0
    convert h using 1
    simp
    ring
  exact tendstoInProb_of_tendsto_log_mgf hmeas hint hφ0 hφ_deriv
    (lemma_func_tilting_edge_mgf hlam hg haStar huniq)

/-- Remark `rem-LDP-edges` (functional tilting case): the scaled edge count `e(G_n) / n` under
`functionalTiltingMeasure lam g n` satisfies a large deviation principle at speed `n` with
good rate function `edgeLDPRate lam aStar`. -/
theorem remark_func_tilting_edge_ldp {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {aStar : ℝ} (haStar : aStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar →
      g a - (1 / 3 : ℝ) * a < g aStar - (1 / 3 : ℝ) * aStar) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ (functionalTiltingMeasure lam g n).map (fun G ↦ (edgeCount G : ℝ) / n))
      (edgeLDPRate lam aStar) := by
  have hmeas : ∀ n, Measurable (fun G : SimpleGraph (Fin n) ↦ (edgeCount G : ℝ)) := fun n ↦ by
    have := discreteMeasurableSpace_simpleGraph_local n
    exact Measurable.of_discrete
  have hint : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun G : SimpleGraph (Fin n) ↦ Real.exp (t * (edgeCount G : ℝ)))
        (functionalTiltingMeasure lam g n) := fun _ ↦
    Eventually.of_forall fun n ↦ by
      have := discreteMeasurableSpace_simpleGraph_local n
      exact Integrable.of_finite
  have hldp := hasLDP_of_tendsto_log_mgf_scaled hmeas (differentiable_edgeLimCGF lam aStar) hint
    (lemma_func_tilting_edge_mgf hlam hg haStar huniq)
  have hrate : gartnerEllisRate (edgeLimCGF lam aStar) = edgeLDPRate lam aStar :=
    funext fun x ↦ gartnerEllisRate_edgeLimCGF hlam aStar x
  rwa [hrate] at hldp

end EdgeMGFAndLDP

/-! ### 4. Power-Tilting Example (Repaired Corollary `cor:weddec20308pm`) and Counterexample -/

section PowerTiltingExample

/-- Power-law functional tilting weight $g(x) = \beta x^\alpha$. -/
noncomputable def powerTiltingFn (β α x : ℝ) : ℝ :=
  β * x ^ α

/-- Definitional expansion of `powerTiltingFn`. -/
theorem powerTiltingFn_def (β α : ℝ) :
    powerTiltingFn β α = fun x ↦ β * x ^ α := by
  rfl

/-- Pointwise evaluation of `powerTiltingFn`. -/
@[simp]
theorem powerTiltingFn_apply (β α x : ℝ) :
    powerTiltingFn β α x = β * x ^ α := by
  rfl

/-- Unique interior maximizer $a^\star = (3\alpha\beta)^{1 / (1 - \alpha)}$ of
$a \mapsto \beta a^\alpha - \frac{1}{3} a$. -/
noncomputable def powerAlphaStar (β α : ℝ) : ℝ :=
  (3 * α * β) ^ (1 / (1 - α))

/-- Definitional expansion of `powerAlphaStar`. -/
theorem powerAlphaStar_def (β α : ℝ) :
    powerAlphaStar β α = (3 * α * β) ^ (1 / (1 - α)) := by
  rfl

/-- Continuity of `powerTiltingFn β α` on `[0, 1]` for `α ∈ (0, 1)`. -/
theorem continuousOn_powerTiltingFn {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (powerTiltingFn β α) (Set.Icc 0 1) := by
  rw [powerTiltingFn_def]
  exact (continuous_const.mul (Real.continuous_rpow_const hα.1.le)).continuousOn

/-- For `α ∈ (0, 1)`, `β > 0`, and `3 * α * β < 1`, the maximizer `powerAlphaStar β α` lies
strictly in `(0, 1)`. -/
theorem powerAlphaStar_mem_Ioo {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (h3 : 3 * α * β < 1) :
    powerAlphaStar β α ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [powerAlphaStar_def]
  have hα0 : 0 < α := hα.1
  have hbase_pos : 0 < 3 * α * β := by positivity
  have hexp_pos : 0 < 1 / (1 - α) := div_pos zero_lt_one (sub_pos.mpr hα.2)
  exact ⟨Real.rpow_pos_of_pos hbase_pos _,
    Real.rpow_lt_one hbase_pos.le h3 hexp_pos⟩

/-- For `α ∈ (0, 1)`, `β > 0`, and `3 * α * β < 1`, `powerAlphaStar β α` is the unique maximizer
of `a ↦ powerTiltingFn β α a - (1 / 3) * a` on `[0, 1]`. -/
theorem powerTiltingFn_unique_max {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (h3 : 3 * α * β < 1) :
    ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ powerAlphaStar β α →
      powerTiltingFn β α a - (1 / 3 : ℝ) * a <
        powerTiltingFn β α (powerAlphaStar β α) - (1 / 3 : ℝ) * powerAlphaStar β α := by
  set aStar : ℝ := powerAlphaStar β α
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := powerAlphaStar_mem_Ioo hα hβ h3
  have hα0 : 0 < α := hα.1
  have hbase_pos : 0 < 3 * α * β := by positivity
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  let F : ℝ → ℝ := fun x ↦ powerTiltingFn β α x - (1 / 3 : ℝ) * x
  have hF_cont : Continuous F :=
    (continuous_const.mul (Real.continuous_rpow_const hα.1.le)).sub
      (continuous_const.mul continuous_id)
  have hF_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt F (β * α * x ^ (α - 1) - 1 / 3) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ β * y ^ α) (β * (α * x ^ (α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul β
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * y) (1 / 3 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 3 : ℝ)
    have hsub := hd1.fun_sub hd2
    have hEq : (fun y : ℝ ↦ β * y ^ α - (1 / 3 : ℝ) * y) = F := rfl
    rw [hEq] at hsub
    convert hsub using 1
    ring
  have haStar_pow : aStar ^ (α - 1) = (3 * α * β)⁻¹ := by
    dsimp only [aStar]
    rw [powerAlphaStar_def, ← Real.rpow_mul hbase_pos.le]
    have hexp : 1 / (1 - α) * (α - 1) = -1 := by
      field_simp [h1α_pos.ne']
      ring
    rw [hexp, Real.rpow_neg_one]
  have hcrit : β * α * aStar ^ (α - 1) = 1 / 3 := by
    rw [haStar_pow]
    field_simp [hα.1.ne', hβ.ne']
  have hmono_left : StrictMonoOn F (Set.Icc 0 aStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 aStar) hF_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hF_deriv x hx.1).deriv]
    have hpow_gt : aStar ^ (α - 1) < x ^ (α - 1) := by
      have hneg : 0 < 1 - α := h1α_pos
      have h1 : x ^ (1 - α) < aStar ^ (1 - α) :=
        Real.rpow_lt_rpow hx.1.le hx.2 hneg
      have hinv : (aStar ^ (1 - α))⁻¹ < (x ^ (1 - α))⁻¹ :=
        (inv_lt_inv₀ (Real.rpow_pos_of_pos haStar.1 _) (Real.rpow_pos_of_pos hx.1 _)).mpr h1
      have hrew : ∀ y : ℝ, 0 < y → (y ^ (1 - α))⁻¹ = y ^ (α - 1) := fun y hy ↦ by
        rw [← Real.rpow_neg hy.le]
        congr 1; ring
      rwa [hrew aStar haStar.1, hrew x hx.1] at hinv
    have hmul : β * α * aStar ^ (α - 1) < β * α * x ^ (α - 1) :=
      mul_lt_mul_of_pos_left hpow_gt (mul_pos hβ hα.1)
    linarith
  have hanti_right : StrictAntiOn F (Set.Icc aStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc aStar 1) hF_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans haStar.1 hx.1
    rw [(hF_deriv x hx_pos).deriv]
    have hpow_lt : x ^ (α - 1) < aStar ^ (α - 1) := by
      have h1 : aStar ^ (1 - α) < x ^ (1 - α) :=
        Real.rpow_lt_rpow haStar.1.le hx.1 h1α_pos
      have hinv : (x ^ (1 - α))⁻¹ < (aStar ^ (1 - α))⁻¹ :=
        (inv_lt_inv₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos haStar.1 _)).mpr h1
      have hrew : ∀ y : ℝ, 0 < y → (y ^ (1 - α))⁻¹ = y ^ (α - 1) := fun y hy ↦ by
        rw [← Real.rpow_neg hy.le]
        congr 1; ring
      rwa [hrew x hx_pos, hrew aStar haStar.1] at hinv
    have hmul : β * α * x ^ (α - 1) < β * α * aStar ^ (α - 1) :=
      mul_lt_mul_of_pos_left hpow_lt (mul_pos hβ hα.1)
    linarith
  intro a ha hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono_left ⟨ha.1, hlt.le⟩ ⟨haStar.1.le, le_rfl⟩ hlt
  · exact hanti_right ⟨le_rfl, haStar.2.le⟩ ⟨hgt.le, ha.2⟩ hgt

private lemma powerTiltingFn_max_val {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) :
    powerTiltingFn β α (powerAlphaStar β α) - (1 / 3 : ℝ) * powerAlphaStar β α =
      β * (3 * α * β) ^ (-(α / (α - 1))) -
        (1 / 3 : ℝ) * (3 * α * β) ^ (-(1 / (α - 1))) := by
  have hα0 : 0 < α := hα.1
  have hbase_nn : 0 ≤ 3 * α * β := by positivity
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hα1_ne : α - 1 ≠ 0 := by linarith [hα.2]
  rw [powerTiltingFn_apply, powerAlphaStar_def, ← Real.rpow_mul hbase_nn]
  have he1 : 1 / (1 - α) * α = -(α / (α - 1)) := by
    field_simp [h1α_ne, hα1_ne]
    ring
  have he2 : 1 / (1 - α) = -(1 / (α - 1)) := by
    field_simp [h1α_ne, hα1_ne]
    ring
  rw [he1, he2]

/-- Repaired Corollary `cor:weddec20308pm`: for $g(x) = \beta x^\alpha$ with $\alpha \in (0, 1)$,
$\beta > 0$, and $3\alpha\beta < 1$, the partition function normalized by `(n * log n)⁻¹`
converges to
$\beta (3\alpha\beta)^{-\alpha/(\alpha-1)} - \frac{1}{3}(3\alpha\beta)^{-1/(\alpha-1)}$. -/
theorem corollary_power_functional_tilting {lam α β : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (h3 : 3 * α * β < 1) :
    Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) * Real.log n)⁻¹ *
          Real.log (functionalTiltingPartition lam (powerTiltingFn β α) n))
      atTop
      (𝓝 (β * (3 * α * β) ^ (-(α / (α - 1))) -
        (1 / 3 : ℝ) * (3 * α * β) ^ (-(1 / (α - 1))))) := by
  rw [← powerTiltingFn_max_val hα hβ]
  refine theorem_func_tilting_partition hlam (continuousOn_powerTiltingFn hα)
    (powerAlphaStar_mem_Ioo hα hβ h3) fun a ha ↦ ?_
  by_cases hne : a = powerAlphaStar β α
  · rw [hne]
  · exact (powerTiltingFn_unique_max hα hβ h3 a ha hne).le

/-- Triangle-vertex concentration for the power-tilting model $g(x) = \beta x^\alpha$. -/
theorem corollary_power_functional_tilting_vt_conc {lam α β : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (h3 : 3 * α * β < 1) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam (powerTiltingFn β α) n)
      (fun n G ↦ (triangleVertexCount G : ℝ) / n) (powerAlphaStar β α) :=
  theorem_func_tilting_vt_conc hlam (continuousOn_powerTiltingFn hα)
    (powerAlphaStar_mem_Ioo hα hβ h3) (powerTiltingFn_unique_max hα hβ h3)

/-- Edge-count concentration for the power-tilting model $g(x) = \beta x^\alpha$. -/
theorem corollary_power_functional_tilting_edge_conc {lam α β : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (h3 : 3 * α * β < 1) :
    TendstoInProb (fun n ↦ functionalTiltingMeasure lam (powerTiltingFn β α) n)
      (fun n G ↦ (edgeCount G : ℝ) / n) (powerAlphaStar β α + lam / 2) :=
  theorem_func_tilting_edge_conc hlam (continuousOn_powerTiltingFn hα)
    (powerAlphaStar_mem_Ioo hα hβ h3) (powerTiltingFn_unique_max hα hβ h3)

/-- Divergence to `+∞` of the unnormalized `(n : ℝ)⁻¹ * log Z_n(g)` at `α = 1 / 2`, `β = 1 / 3`
when the `log n` factor is omitted from Corollary `cor:weddec20308pm`. -/
theorem tendsto_atTop_cor_power_missing_log_n {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (functionalTiltingPartition lam (powerTiltingFn (1 / 3) (1 / 2)) n))
      atTop atTop := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 1 / 3 := by norm_num
  have h3 : 3 * (1 / 2 : ℝ) * (1 / 3 : ℝ) < 1 := by norm_num
  have hlim := corollary_power_functional_tilting hlam hα hβ h3
  set L : ℝ :=
    (1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1))) -
      (1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-(1 / ((1 / 2 : ℝ) - 1)))
  have hL_eq : L = 1 / 12 := by
    dsimp only [L]
    have h1 : (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) = 1 / 2 := by norm_num
    have h2 : -((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1)) = 1 := by norm_num
    have h3' : -(1 / ((1 / 2 : ℝ) - 1)) = 2 := by norm_num
    rw [h1, h2, h3', Real.rpow_one, Real.rpow_two]
    norm_num
  have hL_pos : 0 < L := by rw [hL_eq]; norm_num
  have hprod : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) *
        (((n : ℝ) * Real.log n)⁻¹ *
          Real.log (functionalTiltingPartition lam (powerTiltingFn (1 / 3) (1 / 2)) n)))
      atTop atTop :=
    Tendsto.atTop_mul_pos hL_pos
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hlim
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  field_simp [hn_pos.ne', hlog_pos.ne']

/-- Counterexample to the literal statement of `eqn:thumar30107pm` in Corollary
`cor:weddec20308pm` (which omits the `log n` factor in the denominator): at `α = 1 / 2` and
`β = 1 / 3`, `n⁻¹ * log Z_n(g)` diverges to `+∞` and therefore does not converge to the claimed
finite limit. -/
theorem counterexample_cor_power_missing_log_n {lam : ℝ} (hlam : 0 < lam) :
    ¬ Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (functionalTiltingPartition lam (powerTiltingFn (1 / 3) (1 / 2)) n))
      atTop
      (𝓝 ((1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1))) -
        (1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-(1 / ((1 / 2 : ℝ) - 1))))) := by
  intro hconv
  have htop := tendsto_atTop_cor_power_missing_log_n hlam
  set L : ℝ :=
    (1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1))) -
      (1 / 3 : ℝ) * (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (-(1 / ((1 / 2 : ℝ) - 1)))
  have hlt := hconv.eventually (gt_mem_nhds (by linarith : L < L + 1))
  have hge := htop.eventually_ge_atTop (L + 1)
  obtain ⟨n, hn_lt, hn_ge⟩ := (hlt.and hge).exists
  linarith

end PowerTiltingExample

end Papers.arxiv_2406_17390

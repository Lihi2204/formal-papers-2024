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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact

/-!
# Linear-Tilted Sparse Exponential Random Graphs

Formalizes Sections 3.1.1 and 3.2 (Lemma `eqn:satoct71210pm`, Theorem `thm-linear-tilting-ERG`,
and Remark `rem-LDP-edges` for linear tilting) of Chakraborty–van der Hofstad–den Hollander
under standard Lean axioms:

1. **Uniform partition-function bounds and asymptotics** (`tendsto_linear_tilting_partition_general`
   and `lemma_linear_tilting_partition_asymp`): second-order asymptotics
   $\log Z_n(\frac{1}{3} + \frac{\theta}{\log n})
   = n \max_{a \in [0, 1]} \Lambda(a, \theta, \lambda) + o(n^{19/20})$ and first-order limit for
   arbitrary sequences $p_n$ with $n p_n \to \lambda'$.
2. **Vertex-in-triangles concentration** (`theorem_linear_tilting_partition`,
   `theorem_linear_tilting_vt_exp_tail`, `theorem_linear_tilting_vt_log_tail`, and
   `theorem_linear_tilting_vt_conc`): exponential tail bound and convergence in probability of
   $V_T(G_n) / n$ to the unique maximizer `linearAlphaStar θ lam`.
3. **Edge-count MGF, concentration, and LDP** (`linearEdgeLimCGF`, `lemma_linear_tilting_edge_mgf`,
   `theorem_linear_tilting_edge_conc`, and `remark_linear_tilting_edge_ldp`): scaled log-MGF
   convergence, law of large numbers $e(G_n)/n \to \lambda / 2 + a^\star$, and full Gärtner–Ellis
   large deviation principle for $e(G_n) / n$ under the linear-tilted ERGM.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Algebraic, Variational, and Measure Decomposition Helpers -/

section Helpers

private lemma discreteMeasurableSpace_simpleGraph (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  ⟨fun s ↦ by
    change MeasurableSpace.MeasurableSet' inferInstance s
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial⟩

private lemma integral_linearTiltingWeight_indicator_eq_sum (p : unitInterval) (β : ℝ) (n : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ∫ G, linearTiltingWeight β n G *
        {G : SimpleGraph (Fin n) | P (triangleVertexCount G)}.indicator
          (1 : SimpleGraph (Fin n) → ℝ) G ∂erdosRenyiMeasure (Fin n) p =
      ∑ q ∈ (Finset.range (n + 1)).filter P,
        Real.exp (β * Real.log n * (q : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hpart : ∀ q ∈ (Finset.range (n + 1)).filter P,
      Real.exp (β * Real.log n * (q : ℝ)) *
        (erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q} =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
        (erdosRenyiMeasure (Fin n) p).real {G} *
          (linearTiltingWeight β n G *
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
    have hGq : triangleVertexCount G = q := (Finset.mem_filter.mp hG).2
    have hmem : G ∈ {G : SimpleGraph (Fin n) | P (triangleVertexCount G)} := by
      simpa [hGq] using hPq
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, linearTiltingWeight_def, hGq, mul_comm]
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · have hsub_eq : ((Finset.range (n + 1)).filter P).biUnion
        (fun q ↦ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q)) =
        Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ P (triangleVertexCount G)) := by
      ext G
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨q, hq, hGq⟩ ↦ hGq ▸ hq.2, fun hPG ↦ ⟨triangleVertexCount G, ?_, rfl⟩⟩
      exact ⟨Nat.lt_succ_of_le (by simpa using triangleVertexCount_le_card G), hPG⟩
    rw [hsub_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot ↦ ?_
    have hnotmem : G ∉ {G : SimpleGraph (Fin n) | P (triangleVertexCount G)} := by
      simpa [Finset.mem_filter] using hnot
    simp [Set.indicator_of_notMem hnotmem]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

private lemma integral_linearTiltingWeight_eq_sum (p : unitInterval) (β : ℝ) (n : ℕ) :
    ∫ G, linearTiltingWeight β n G ∂erdosRenyiMeasure (Fin n) p =
      ∑ q ∈ Finset.range (n + 1),
        Real.exp (β * Real.log n * (q : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  simpa using integral_linearTiltingWeight_indicator_eq_sum p β n (fun _ ↦ True)

private lemma integral_linearTiltingWeight_pos (p : unitInterval) (β : ℝ) (n : ℕ) :
    0 < ∫ G, linearTiltingWeight β n G ∂erdosRenyiMeasure (Fin n) p := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hsum_pos : (0 : ℝ) < ∑ G : SimpleGraph (Fin n), (erdosRenyiMeasure (Fin n) p).real {G} := by
    have huni : (Set.univ : Set (SimpleGraph (Fin n))) =
        ⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), {G} := by ext; simp
    have htot : (erdosRenyiMeasure (Fin n) p).real Set.univ = 1 := probReal_univ
    rw [huni, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G)] at htot
    linarith
  by_contra hle
  push Not at hle
  have hzero : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      (erdosRenyiMeasure (Fin n) p).real {G} * linearTiltingWeight β n G = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun G _ ↦
      smul_nonneg measureReal_nonneg (linearTiltingWeight_pos β n G).le).mp
      (le_antisymm hle (Finset.sum_nonneg fun G _ ↦
        smul_nonneg measureReal_nonneg (linearTiltingWeight_pos β n G).le))
  have hzero' : ∑ G : SimpleGraph (Fin n), (erdosRenyiMeasure (Fin n) p).real {G} = 0 :=
    Finset.sum_eq_zero fun G hG ↦
      (mul_eq_zero.mp (hzero G hG)).resolve_right (linearTiltingWeight_pos β n G).ne'
  linarith

private lemma nat_succ_le_exp_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h2
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (Real.exp_log (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).symm.trans_le
    (Real.exp_le_exp.mpr hlog)

private lemma linearTiltingBeta_mul_log_add_triangleMainLog {n q : ℕ} {θ lam : ℝ} (hn : 2 ≤ n) :
    linearTiltingBeta θ n * Real.log n * (q : ℝ) + triangleMainLog n q lam =
      (n : ℝ) * linearLambda ((q : ℝ) / n) θ lam := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [triangleMainLog_eq_linearLambda hn1, linearTiltingBeta_def,
    linearLambda_def ((q : ℝ) / n) 0 lam, linearLambda_def ((q : ℝ) / n) θ lam]
  field_simp [hn_pos.ne', hlog_pos.ne']
  ring

/-- Shifting the density parameter `lam` by `Real.exp t` shifts the tilting parameter `θ` by `t`
in `linearLambda`. -/
theorem linearLambda_mul_exp {a θ lam t : ℝ} (hlam : 0 < lam) :
    linearLambda a θ (lam * Real.exp t) = linearLambda a (θ + t) lam := by
  rw [linearLambda_def, linearLambda_def, Real.log_mul hlam.ne' (Real.exp_pos t).ne', Real.log_exp]
  ring

/-- Shifting the density parameter `lam` by `Real.exp t` shifts `θ` by `t` in `lambdaStarMax`. -/
theorem lambdaStarMax_mul_exp {θ lam t : ℝ} (hlam : 0 < lam) :
    lambdaStarMax θ (lam * Real.exp t) = lambdaStarMax (θ + t) lam := by
  rw [lambdaStarMax_def, lambdaStarMax_def]
  simp_rw [linearLambda_mul_exp hlam]

private lemma linearLambda_sub_lam (a θ lam₁ lam₂ : ℝ) :
    linearLambda a θ lam₁ - linearLambda a θ lam₂ = a * (Real.log lam₁ - Real.log lam₂) := by
  rw [linearLambda_def, linearLambda_def]
  ring

private lemma abs_lambdaStarMax_sub_le {θ lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    |lambdaStarMax θ lam₁ - lambdaStarMax θ lam₂| ≤ |Real.log lam₁ - Real.log lam₂| := by
  have hle : ∀ {u v : ℝ}, 0 < u → 0 < v →
      lambdaStarMax θ u - lambdaStarMax θ v ≤ |Real.log u - Real.log v| := by
    intro u v hu hv
    set a := linearAlphaStar θ u
    have ha : a ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hu
    have h1eq : lambdaStarMax θ u = linearLambda a θ u := lambdaStarMax_eq_linearLambda_alphaStar hu
    have h2ge : linearLambda a θ v ≤ lambdaStarMax θ v :=
      linearLambda_le_lambdaStarMax hv (Set.Ioo_subset_Icc_self ha)
    have hdiff := linearLambda_sub_lam a θ u v
    have hbound : a * (Real.log u - Real.log v) ≤ |Real.log u - Real.log v| := by
      calc a * (Real.log u - Real.log v)
          ≤ a * |Real.log u - Real.log v| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.1.le
        _ ≤ 1 * |Real.log u - Real.log v| := mul_le_mul_of_nonneg_right ha.2.le (abs_nonneg _)
        _ = |Real.log u - Real.log v| := one_mul _
    linarith
  rw [abs_le]
  have hrev := hle h2 h1
  rw [abs_sub_comm] at hrev
  exact ⟨by linarith, hle h1 h2⟩

private lemma exists_lip_linearLambda_near_alphaStar {θ lam : ℝ} (hlam : 0 < lam) :
    ∃ r > 0, ∃ M > 0, ∀ a : ℝ, |a - linearAlphaStar θ lam| ≤ r →
      |linearLambda a θ lam - lambdaStarMax θ lam| ≤ M * |a - linearAlphaStar θ lam| := by
  set aStar := linearAlphaStar θ lam
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  let r : ℝ := min (aStar / 2) ((1 - aStar) / 2)
  have hr_pos : 0 < r := lt_min (half_pos haStar.1) (half_pos (sub_pos.mpr haStar.2))
  have hr1 : r ≤ aStar / 2 := min_le_left _ _
  have hr2 : r ≤ (1 - aStar) / 2 := min_le_right _ _
  let M : ℝ := |θ| + |Real.log ((1 - aStar) / 2)| + (1 / 3 : ℝ) * |Real.log (aStar / 6)| +
    (1 / 3 : ℝ) * Real.log 6 + |Real.log lam| + 1
  have hlog6_nn : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨r, hr_pos, M, hM_pos, fun a ha_close ↦ ?_⟩
  rw [lambdaStarMax_eq_linearLambda_alphaStar hlam]
  rcases eq_or_ne a aStar with rfl | hne
  · simp [aStar]
  · have ha_lo : aStar / 2 ≤ a := by linarith [(abs_le.mp ha_close).1]
    have ha_hi : a ≤ (1 + aStar) / 2 := by linarith [(abs_le.mp ha_close).2]
    have hlt : min a aStar < max a aStar := by
      rcases lt_or_gt_of_ne hne with h | h <;> simp [h.le, h]
    have hsub_Icc : Set.Icc (min a aStar) (max a aStar) ⊆ Set.Icc 0 1 := fun x hx ↦
      ⟨le_trans (by linarith [haStar.1]) (le_trans (le_min ha_lo (by linarith [haStar.1])) hx.1),
        le_trans hx.2 (le_trans (max_le ha_hi (by linarith [haStar.2])) (by linarith [haStar.2]))⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ linearLambda x θ lam)
      (fun x ↦ θ + Real.log (1 - x) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam) hlt
      ((continuousOn_linearLambda θ lam).mono hsub_Icc) (fun x hx ↦
        hasDerivAt_linearLambda
          (lt_of_lt_of_le (half_pos haStar.1)
            (le_trans (le_min ha_lo (by linarith [haStar.1])) hx.1.le))
          (lt_of_le_of_lt
            (le_trans hx.2.le (max_le ha_hi (by linarith [haStar.2]))) (by linarith [haStar.2])))
    have hc_lo : aStar / 2 ≤ c := le_trans (le_min ha_lo (by linarith [haStar.1])) hc.1.le
    have hc_hi : c ≤ (1 + aStar) / 2 := le_trans hc.2.le (max_le ha_hi (by linarith [haStar.2]))
    have hlog1c : |Real.log (1 - c)| ≤ |Real.log ((1 - aStar) / 2)| := by
      have hlo := Real.log_le_log (half_pos (sub_pos.mpr haStar.2))
        (show (1 - aStar) / 2 ≤ 1 - c by linarith)
      have hhi : Real.log (1 - c) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [haStar.1])
      rw [abs_of_nonpos hhi, abs_of_nonpos (hlo.trans hhi)]; linarith
    have hlogc3 : |Real.log ((1 / 3 : ℝ) * c)| ≤ |Real.log (aStar / 6)| := by
      have hlo := Real.log_le_log (by linarith [haStar.1] : 0 < aStar / 6)
        (show aStar / 6 ≤ (1 / 3 : ℝ) * c by linarith)
      have hhi : Real.log ((1 / 3 : ℝ) * c) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith [haStar.2])
      rw [abs_of_nonpos hhi, abs_of_nonpos (hlo.trans hhi)]; linarith
    have hderiv_le : |θ + Real.log (1 - c) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * c) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam| ≤ M := by
      have htri1 := abs_add_le
        (θ + Real.log (1 - c) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * c) - (1 / 3 : ℝ) * Real.log 6)
        (Real.log lam)
      have htri2 := abs_sub
        (θ + Real.log (1 - c) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * c)) ((1 / 3 : ℝ) * Real.log 6)
      have htri3 := abs_sub (θ + Real.log (1 - c)) ((1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * c))
      have htri4 := abs_add_le θ (Real.log (1 - c))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at htri3
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) * Real.log 6)] at htri2
      dsimp only [M]; linarith
    have hmul : linearLambda (max a aStar) θ lam - linearLambda (min a aStar) θ lam =
        (θ + Real.log (1 - c) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * c) -
          (1 / 3 : ℝ) * Real.log 6 + Real.log lam) * (max a aStar - min a aStar) := by
      have h := congrArg (· * (max a aStar - min a aStar)) hslope
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', eq_comm] at h
    have hmax_min : |linearLambda a θ lam - linearLambda aStar θ lam| =
        |linearLambda (max a aStar) θ lam - linearLambda (min a aStar) θ lam| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le, min_eq_left h.le, abs_sub_comm]
      · rw [max_eq_left h.le, min_eq_right h.le]
    have hdist : max a aStar - min a aStar = |a - aStar| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le, min_eq_left h.le, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
      · rw [max_eq_left h.le, min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]
    rw [hmax_min, hmul, abs_mul, abs_of_pos (sub_pos.mpr hlt), hdist]
    exact mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)

private lemma tendsto_err_div_rpow_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) /
      (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop)
  refine (by simpa using (h1.add h2).add h3 : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20) +
      Real.log (n : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20) +
      (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) ^ ((19 : ℝ) / 20) =
      (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hp1_ne : (n : ℝ) ^ ((9 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2_ne : (n : ℝ) ^ ((1 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [add_div, add_div, hrpow,
    show (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) /
      ((n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 20)) =
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20) by field_simp [hp1_ne, hp2_ne]]

private lemma tendsto_err_div_nat_zero :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((19 : ℝ) / 20)) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmul : ((n : ℝ) ^ ((19 : ℝ) / 20)) * ((n : ℝ) ^ ((1 : ℝ) / 20)) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hp2_ne : (n : ℝ) ^ ((1 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hp2_ne, hn_pos.ne']
    linarith
  refine (by simpa using tendsto_err_div_rpow_zero.mul hfac : Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ) ^ ((19 : ℝ) / 20)) *
      (((n : ℝ) ^ ((19 : ℝ) / 20)) / (n : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_ne : (n : ℝ) ^ ((19 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hp_ne, hn_pos.ne']

end Helpers

/-! ### 2. Partition Function Asymptotics (Lemma `eqn:satoct71210pm`) -/

section PartitionFunction

private lemma abs_log_linearTiltingWeight_integral_sub_le {lam' : ℝ} (hlam' : 0 < lam') (θ : ℝ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam' / 2 ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ 2 * lam' →
      |Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
          ∂erdosRenyiMeasure (Fin n) p) - (n : ℝ) * lambdaStarMax θ lam'| ≤
        (n : ℝ) * |Real.log ((n : ℝ) * (p : ℝ)) - Real.log lam'| +
          C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) := by
  have hlam_min : 0 < lam' / 2 := half_pos hlam'
  have hlam_max : 0 < 2 * lam' := by linarith
  obtain ⟨C_up, hC_up, N_up, hup⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform hlam_max
  obtain ⟨C_lo, hC_lo, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam_min
      (by linarith : lam' / 2 ≤ 2 * lam')
  obtain ⟨r, hr_pos, M, hM_pos, hlip⟩ := exists_lip_linearLambda_near_alphaStar (θ := θ) hlam'
  set aStar := linearAlphaStar θ lam'
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam'
  let C : ℝ := max (C_up + 2) (C_lo + M)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let N₀ : ℕ := max (max N_up N_lo) (max (max 4 (Nat.ceil (1 / r) + 1)) (Nat.ceil (4 / aStar) + 1))
  refine ⟨C, hC_pos, N₀, fun n hn p hnp_lo hnp_hi ↦ ?_⟩
  have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) := by positivity
  set lam_n : ℝ := (n : ℝ) * (p : ℝ)
  have hlam_n_pos : 0 < lam_n := lt_of_lt_of_le hlam_min hnp_lo
  have hp0 : 0 < (p : ℝ) := pos_of_mul_pos_right hlam_n_pos hn_pos.le
  set Z : ℝ := ∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G ∂erdosRenyiMeasure (Fin n) p
  have hZ_pos : 0 < Z := integral_linearTiltingWeight_pos p (linearTiltingBeta θ n) n
  have hZ_sum := integral_linearTiltingWeight_eq_sum p (linearTiltingBeta θ n) n
  have hterm_le : ∀ q ∈ Finset.range (n + 1),
      Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
        Real.exp ((n : ℝ) * lambdaStarMax θ lam_n +
          C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
    intro q hq
    have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    refine (mul_le_mul_of_nonneg_left (hup n hn_up p hp0 hnp_hi q hqn) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have halg := linearTiltingBeta_mul_log_add_triangleMainLog (n := n) (q := q)
      (θ := θ) (lam := lam_n) hn2
    have hmax := linearLambda_le_lambdaStarMax (θ := θ) hlam_n_pos
      ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hqn)⟩
    have hnmul := mul_le_mul_of_nonneg_left hmax hn_pos.le
    linarith
  have hZ_upper : Real.log Z ≤ (n : ℝ) * lambdaStarMax θ lam' +
      (n : ℝ) * |Real.log lam_n - Real.log lam'| +
      C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) := by
    rw [Real.log_le_iff_le_exp hZ_pos]
    calc Z ≤ ∑ _q ∈ Finset.range (n + 1),
            Real.exp ((n : ℝ) * lambdaStarMax θ lam_n +
              C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
            rw [show Z = _ from hZ_sum]; exact Finset.sum_le_sum hterm_le
      _ = ((n + 1 : ℕ) : ℝ) *
            Real.exp ((n : ℝ) * lambdaStarMax θ lam_n +
              C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Real.exp (Real.log n + 1) *
            Real.exp ((n : ℝ) * lambdaStarMax θ lam_n +
              C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) :=
            mul_le_mul_of_nonneg_right (nat_succ_le_exp_log_add_one hn1) (Real.exp_pos _).le
      _ ≤ Real.exp ((n : ℝ) * lambdaStarMax θ lam' +
            (n : ℝ) * |Real.log lam_n - Real.log lam'| +
            C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hstar_diff := (abs_le.mp (abs_lambdaStarMax_sub_le (θ := θ) hlam_n_pos hlam')).2
            have hC_ge : C_up + 2 ≤ C := le_max_left _ _
            nlinarith
  set q : ℕ := Nat.floor (aStar * (n : ℝ))
  have hq_le_real : (q : ℝ) ≤ aStar * (n : ℝ) := Nat.floor_le (mul_nonneg haStar.1.le hn_pos.le)
  have hq_gt_real : aStar * (n : ℝ) - 1 < (q : ℝ) := by
    have := Nat.lt_floor_add_one (aStar * (n : ℝ)); linarith
  have hq_le_n : q ≤ n := by
    have hq_le_n' : (q : ℝ) ≤ (n : ℝ) := hq_le_real.trans (by nlinarith [haStar.2])
    exact_mod_cast hq_le_n'
  have hq_ge3 : 3 ≤ q := by
    have h4a : 4 / aStar ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    have han4 : 4 ≤ aStar * (n : ℝ) := (div_le_iff₀ haStar.1).mp h4a |>.trans_eq (mul_comm _ _)
    have hq_gt3 : 3 < q := by exact_mod_cast (show (3 : ℝ) < (q : ℝ) by linarith)
    omega
  have hdist_q : |(q : ℝ) / n - aStar| ≤ (n : ℝ)⁻¹ := by
    have h1 : (q : ℝ) / n - aStar ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hn_pos]; exact hq_le_real
    have h2 : aStar - (n : ℝ)⁻¹ < (q : ℝ) / n := by
      rw [lt_div_iff₀ hn_pos]
      have hmul : (aStar - (n : ℝ)⁻¹) * (n : ℝ) = aStar * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, h1.trans (inv_nonneg.mpr hn_pos.le)⟩
  have hinv_le_r : (n : ℝ)⁻¹ ≤ r := by
    have h1r : 1 / r ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) hn))))
    rw [one_div] at h1r
    exact (inv_le_comm₀ hn_pos hr_pos).mpr h1r
  have hlip_q : |linearLambda ((q : ℝ) / n) θ lam' - lambdaStarMax θ lam'| ≤ M * (n : ℝ)⁻¹ :=
    (hlip ((q : ℝ) / n) (hdist_q.trans hinv_le_r)).trans
      (mul_le_mul_of_nonneg_left hdist_q hM_pos.le)
  have hZ_lower : (n : ℝ) * lambdaStarMax θ lam' -
      (n : ℝ) * |Real.log lam_n - Real.log lam'| -
      C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) ≤ Real.log Z := by
    rw [Real.le_log_iff_exp_le hZ_pos]
    have hsingle : Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
        (erdosRenyiMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤ Z := by
      rw [show Z = _ from hZ_sum]
      exact Finset.single_le_sum
        (f := fun k : ℕ ↦ Real.exp (linearTiltingBeta θ n * Real.log n * (k : ℝ)) *
          (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = k})
        (fun k _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le_n))
    have hprob_lo := hlo n hn_lo p hnp_lo hnp_hi q hq_le_n (Or.inr hq_ge3)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hprob_lo (Real.exp_pos _).le).trans hsingle)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have halg := linearTiltingBeta_mul_log_add_triangleMainLog (n := n) (q := q)
      (θ := θ) (lam := lam_n) hn2
    have hlam_diff := linearLambda_sub_lam ((q : ℝ) / n) θ lam_n lam'
    have hq_nn : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hq_le_n' : (q : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hq_le_n
    have hterm_lam : -((n : ℝ) * |Real.log lam_n - Real.log lam'|) ≤
        (n : ℝ) * (((q : ℝ) / n) * (Real.log lam_n - Real.log lam')) := by
      rw [show (n : ℝ) * (((q : ℝ) / n) * (Real.log lam_n - Real.log lam')) =
          (q : ℝ) * (Real.log lam_n - Real.log lam') by field_simp [hn_pos.ne']]
      have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log lam_n - Real.log lam')) hq_nn
      nlinarith [abs_nonneg (Real.log lam_n - Real.log lam')]
    have hlip_scaled : -(M : ℝ) ≤
        (n : ℝ) * (linearLambda ((q : ℝ) / n) θ lam' - lambdaStarMax θ lam') := by
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hlip_q).1 hn_pos.le
      have h2 : (n : ℝ) * -(M * (n : ℝ)⁻¹) = -M := by field_simp [hn_pos.ne']
      linarith
    have hC_ge : C_lo + M ≤ C := le_max_right _ _
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- General partition-function limit for linear tilting under an arbitrary edge-probability
sequence `p : ℕ → unitInterval` with `n * p n → lam' > 0`. -/
theorem tendsto_linear_tilting_partition_general {lam' : ℝ} (hlam' : 0 < lam') (θ : ℝ)
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 lam')) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
          ∂erdosRenyiMeasure (Fin n) (p n)))
      atTop (𝓝 (lambdaStarMax θ lam')) := by
  obtain ⟨C, _hC_pos, N₀, hbound⟩ := abs_log_linearTiltingWeight_integral_sub_le hlam' θ
  have hlo : ∀ᶠ n : ℕ in atTop, lam' / 2 ≤ (n : ℝ) * (p n : ℝ) :=
    hp.eventually (le_mem_nhds (by linarith))
  have hhi : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) ≤ 2 * lam' :=
    hp.eventually (ge_mem_nhds (by linarith))
  have hlog_zero : Tendsto
      (fun n : ℕ ↦ |Real.log ((n : ℝ) * (p n : ℝ)) - Real.log lam'|) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ))) atTop (𝓝 (Real.log lam')) :=
      (Real.continuousAt_log hlam'.ne').tendsto.comp hp
    simpa [sub_self] using (hlog.sub_const (Real.log lam')).abs
  have hrhs : Tendsto (fun n : ℕ ↦
      |Real.log ((n : ℝ) * (p n : ℝ)) - Real.log lam'| +
      C * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hlog_zero.add (tendsto_err_div_nat_zero.const_mul C)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [hlo, hhi, Filter.eventually_ge_atTop (max N₀ 1)] with n hlo_n hhi_n hn
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hb := hbound n (le_trans (le_max_left _ _) hn) (p n) hlo_n hhi_n
  rw [Real.norm_eq_abs]
  have heq : (n : ℝ)⁻¹ * Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
        ∂erdosRenyiMeasure (Fin n) (p n)) - lambdaStarMax θ lam' =
      (Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
        ∂erdosRenyiMeasure (Fin n) (p n)) - (n : ℝ) * lambdaStarMax θ lam') / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [heq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
          ∂erdosRenyiMeasure (Fin n) (p n)) - (n : ℝ) * lambdaStarMax θ lam'|
      ≤ (n : ℝ) * |Real.log ((n : ℝ) * (p n : ℝ)) - Real.log lam'| +
        C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) := hb
    _ = (|Real.log ((n : ℝ) * (p n : ℝ)) - Real.log lam'| +
        C * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ))) * (n : ℝ) := by
      field_simp [hn_pos.ne']

/-- Lemma `eqn:satoct71210pm` (second-order partition-function asymptotics for linear tilting):
$$\log Z_n\bigl(\tfrac{1}{3} + \tfrac{\theta}{\log n}\bigr)
  = n \max_{a \in [0, 1]} \Lambda(a, \theta, \lambda) + o(n^{19/20}).$$ -/
theorem lemma_linear_tilting_partition_asymp {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n) -
          (n : ℝ) * lambdaStarMax θ lam) / (n : ℝ) ^ ((19 : ℝ) / 20))
      atTop (𝓝 0) := by
  obtain ⟨C, _hC_pos, N₀, hbound⟩ := abs_log_linearTiltingWeight_integral_sub_le hlam θ
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_err_div_rpow_zero.const_mul C)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ (Nat.ceil lam + 1))] with n hn
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by
      exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn))
  have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
  have hb := hbound n hn_N₀ (sparseERProb lam n) (by linarith) (by linarith)
  rw [hnp, sub_self, abs_zero, mul_zero, zero_add, ← sparseERMeasure_def,
    ← linearTiltingPartition_def] at hb
  have hden_pos : 0 < (n : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hden_pos.le

end PartitionFunction

/-! ### 3. Theorem `thm-linear-tilting-ERG` and Remark `rem-LDP-edges` -/

section MainTheorems

/-- Theorem `thm-linear-tilting-ERG`, Eq. `(3.3)`: limiting free energy for linear tilting. -/
theorem theorem_linear_tilting_partition {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n))
      atTop (𝓝 (lambdaStarMax θ lam)) := by
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (sparseERProb lam n : ℝ)) atTop (𝓝 lam) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil lam + 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_lam : lam ≤ (n : ℝ) :=
      (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
    rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
  simpa only [linearTiltingPartition_def, sparseERMeasure_def] using
    tendsto_linear_tilting_partition_general hlam θ hp

/-- Theorem `thm-linear-tilting-ERG`, Eq. `(3.19)` (exponential tail form valid for all `ε > 0`):
there exists `δ > 0` such that eventually
$\mathbb{P}_{\beta_n}(|V_T(G_n)/n - a^\star| \ge \varepsilon) \le e^{-\frac{1}{2} n \delta}$. -/
theorem theorem_linear_tilting_vt_exp_tail {lam : ℝ} (hlam : 0 < lam) (θ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      (linearTiltingMeasure lam (linearTiltingBeta θ n) n).real
        {G : SimpleGraph (Fin n) |
          ε ≤ |(triangleVertexCount G : ℝ) / n - linearAlphaStar θ lam|} ≤
        Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * δ) := by
  set aStar := linearAlphaStar θ lam
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ Metric.ball aStar ε
  by_cases hKne : K.Nonempty
  · have hK_compact : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    obtain ⟨a₀, ha₀K, ha₀max⟩ := hK_compact.exists_isMaxOn hKne
      ((continuousOn_linearLambda θ lam).mono Set.sdiff_subset)
    have ha₀_ne : a₀ ≠ aStar := fun heq ↦ ha₀K.2 (by simp [heq, hε])
    have hlt : linearLambda a₀ θ lam < lambdaStarMax θ lam := by
      rw [lambdaStarMax_eq_linearLambda_alphaStar hlam]
      exact linearLambda_lt_linearAlphaStar hlam ha₀K.1 ha₀_ne
    set δ : ℝ := lambdaStarMax θ lam - linearLambda a₀ θ lam
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    obtain ⟨C_up, _hC_up, N_up, hup⟩ :=
      erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform hlam
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        (C_up + 2) * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)) ≤
          (1 / 4 : ℝ) * δ :=
      (tendsto_err_div_nat_zero.const_mul (C_up + 2)).eventually
        (ge_mem_nhds (by rw [mul_zero]; linarith))
    have hpart_ev : ∀ᶠ n : ℕ in atTop,
        lambdaStarMax θ lam - (1 / 4 : ℝ) * δ ≤
          (n : ℝ)⁻¹ * Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n) :=
      (theorem_linear_tilting_partition hlam θ).eventually (le_mem_nhds (by linarith))
    refine ⟨δ, hδ_pos, ?_⟩
    filter_upwards [herr_ev, hpart_ev,
      Filter.eventually_ge_atTop (max N_up (Nat.ceil lam + 2))] with n herr_n hpart_n hn
    have hn_up : N_up ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _) (le_trans (le_max_right _ _) hn)
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) := by positivity
    have hn_lam : lam ≤ (n : ℝ) :=
      (Nat.le_ceil lam).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn))
    have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
      rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
    have hp0 : 0 < (sparseERProb lam n : ℝ) := by
      have hnp_pos : 0 < (n : ℝ) * (sparseERProb lam n : ℝ) := by rw [hnp]; exact hlam
      exact pos_of_mul_pos_right hnp_pos hn_pos.le
    classical
    let P : ℕ → Prop := fun q ↦ ε ≤ |(q : ℝ) / n - aStar|
    have hmeas_eq : (linearTiltingMeasure lam (linearTiltingBeta θ n) n).real
        {G : SimpleGraph (Fin n) | ε ≤ |(triangleVertexCount G : ℝ) / n - aStar|} =
        (linearTiltingPartition lam (linearTiltingBeta θ n) n)⁻¹ *
          ∑ q ∈ (Finset.range (n + 1)).filter P,
            Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
              (sparseERMeasure lam n).real
                {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
      rw [linearTiltingMeasure_real_apply, sparseERMeasure_def]
      congr 1
      exact integral_linearTiltingWeight_indicator_eq_sum
        (sparseERProb lam n) (linearTiltingBeta θ n) n P
    have hterm_le : ∀ q ∈ (Finset.range (n + 1)).filter P,
        Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
            (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
          Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ) +
            C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_rng, hPq⟩
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_rng)
      have hq_K : ((q : ℝ) / n) ∈ K :=
        ⟨⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hqn)⟩,
          by rw [Metric.mem_ball, Real.dist_eq, not_lt]; exact hPq⟩
      have hprob := hup n hn_up (sparseERProb lam n) hp0 hnp.le q hqn
      rw [hnp, ← sparseERMeasure_def] at hprob
      refine (mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have halg := linearTiltingBeta_mul_log_add_triangleMainLog (n := n) (q := q)
        (θ := θ) (lam := lam) hn2
      have hlam_le : linearLambda ((q : ℝ) / n) θ lam ≤ lambdaStarMax θ lam - δ := by
        have hle : linearLambda ((q : ℝ) / n) θ lam ≤ linearLambda a₀ θ lam := ha₀max hq_K
        dsimp only [δ]; linarith
      have hnmul := mul_le_mul_of_nonneg_left hlam_le hn_pos.le
      linarith
    have hcard_le : (((Finset.range (n + 1)).filter P).card : ℝ) ≤ Real.exp (Real.log n + 1) :=
      (show (((Finset.range (n + 1)).filter P).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))).trans
        (nat_succ_le_exp_log_add_one hn1)
    have hnum_le : ∑ q ∈ (Finset.range (n + 1)).filter P,
        Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
          (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
        Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ + (1 / 4 : ℝ) * δ)) := by
      calc ∑ q ∈ (Finset.range (n + 1)).filter P,
              Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
                (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q}
          ≤ (((Finset.range (n + 1)).filter P).card : ℝ) *
              Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ) +
                C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
            refine (Finset.sum_le_sum hterm_le).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (Real.log n + 1) *
              Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ) +
                C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
        _ ≤ Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ + (1 / 4 : ℝ) * δ)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have herr_mul : (C_up + 2) *
                ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) ≤
                (1 / 4 : ℝ) * δ * (n : ℝ) := by
              have h := mul_le_mul_of_nonneg_right herr_n hn_pos.le
              have hsimp : (C_up + 2) *
                  (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)) * (n : ℝ) =
                  (C_up + 2) * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) := by
                field_simp [hn_pos.ne']
              linarith
            nlinarith
    have hZ_ge : Real.exp ((n : ℝ) * (lambdaStarMax θ lam - (1 / 4 : ℝ) * δ)) ≤
        linearTiltingPartition lam (linearTiltingBeta θ n) n := by
      rw [← Real.le_log_iff_exp_le (linearTiltingPartition_pos _ _ _)]
      have h := mul_le_mul_of_nonneg_left hpart_n hn_pos.le
      have hsimp : (n : ℝ) * ((n : ℝ)⁻¹ *
          Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n)) =
          Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n) := by
        field_simp [hn_pos.ne']
      linarith
    have hinv_le : (linearTiltingPartition lam (linearTiltingBeta θ n) n)⁻¹ ≤
        Real.exp (-((n : ℝ) * (lambdaStarMax θ lam - (1 / 4 : ℝ) * δ))) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hZ_ge
    rw [hmeas_eq]
    calc (linearTiltingPartition lam (linearTiltingBeta θ n) n)⁻¹ *
            ∑ q ∈ (Finset.range (n + 1)).filter P,
              Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
                (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q}
        ≤ Real.exp (-((n : ℝ) * (lambdaStarMax θ lam - (1 / 4 : ℝ) * δ))) *
            Real.exp ((n : ℝ) * (lambdaStarMax θ lam - δ + (1 / 4 : ℝ) * δ)) :=
          mul_le_mul hinv_le hnum_le
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
            (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * δ) := by rw [← Real.exp_add]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hempty : {G : SimpleGraph (Fin n) |
        ε ≤ |(triangleVertexCount G : ℝ) / n - aStar|} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      by_contra hge
      have hmem : ((triangleVertexCount G : ℝ) / n) ∈ K :=
        ⟨⟨by positivity, (div_le_one hn_pos).mpr
            (Nat.cast_le.mpr (by simpa using triangleVertexCount_le_card G))⟩,
          by rw [Metric.mem_ball, Real.dist_eq, not_lt]; exact not_lt.mp hge⟩
      rw [hKne] at hmem
      exact hmem
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

/-- Theorem `thm-linear-tilting-ERG`, Eq. `(3.19)` (logarithmic form under the sharp non-empty-tail
condition `ε ≤ max a⋆ (1 - a⋆)` ensuring positive event probability). -/
theorem theorem_linear_tilting_vt_log_tail {lam : ℝ} (hlam : 0 < lam) (θ : ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ max (linearAlphaStar θ lam) (1 - linearAlphaStar θ lam)) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.log ((linearTiltingMeasure lam (linearTiltingBeta θ n) n).real
        {G : SimpleGraph (Fin n) |
          ε ≤ |(triangleVertexCount G : ℝ) / n - linearAlphaStar θ lam|}) ≤
        -(1 / 2 : ℝ) * (n : ℝ) * δ := by
  obtain ⟨δ, hδ, hexp⟩ := theorem_linear_tilting_vt_exp_tail hlam θ hε
  obtain ⟨_C_lo, _hC_lo, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam le_rfl
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hexp, Filter.eventually_ge_atTop (max N_lo (max 3 (Nat.ceil lam + 1)))]
    with n hle hn
  have hn_lo : N_lo ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by
      exact_mod_cast le_trans (Nat.le_add_right _ 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
  set aStar := linearAlphaStar θ lam
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  have hprob_pos : 0 < (linearTiltingMeasure lam (linearTiltingBeta θ n) n).real
      {G : SimpleGraph (Fin n) | ε ≤ |(triangleVertexCount G : ℝ) / n - aStar|} := by
    classical
    let P : ℕ → Prop := fun q ↦ ε ≤ |(q : ℝ) / n - aStar|
    rw [linearTiltingMeasure_real_apply, sparseERMeasure_def,
      integral_linearTiltingWeight_indicator_eq_sum
        (sparseERProb lam n) (linearTiltingBeta θ n) n P]
    refine mul_pos (inv_pos.mpr (linearTiltingPartition_pos _ _ _)) ?_
    have hq_ex : ∃ q ∈ (Finset.range (n + 1)).filter P, q = 0 ∨ 3 ≤ q := by
      rcases le_max_iff.mp hε_le with h1 | h2
      · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, Or.inl rfl⟩
        dsimp only [P]
        rw [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos haStar.1]; exact h1
      · refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩,
          Or.inr hn3⟩
        dsimp only [P]
        rw [div_self hn_pos.ne', abs_of_pos (sub_pos.mpr haStar.2)]; exact h2
    obtain ⟨q, hq_mem, hq_case⟩ := hq_ex
    have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1)
    have hlo_q := hlo n hn_lo (sparseERProb lam n) hnp.ge hnp.le q hqn hq_case
    have hterm_pos : 0 < Real.exp (linearTiltingBeta θ n * Real.log n * (q : ℝ)) *
        (erdosRenyiMeasure (Fin n) (sparseERProb lam n)).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = q} :=
      mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) hlo_q)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun k : ℕ ↦ Real.exp (linearTiltingBeta θ n * Real.log n * (k : ℝ)) *
        (erdosRenyiMeasure (Fin n) (sparseERProb lam n)).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = k})
      (fun k _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hq_mem)
  exact (Real.log_le_iff_le_exp hprob_pos).mpr hle

/-- Theorem `thm-linear-tilting-ERG`, Eq. `(3.4)`: convergence in probability of `V_T(G_n) / n`
to `linearAlphaStar θ lam` under the linear-tilted ERGM. -/
theorem theorem_linear_tilting_vt_conc {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    TendstoInProb (fun n ↦ linearTiltingMeasure lam (linearTiltingBeta θ n) n)
      (fun n G ↦ (triangleVertexCount G : ℝ) / n) (linearAlphaStar θ lam) := by
  intro ε hε
  obtain ⟨δ, hδ, hexp⟩ := theorem_linear_tilting_vt_exp_tail hlam θ hε
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * δ)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ (-(1 / 2 : ℝ) * δ) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun n ↦ ?_
    dsimp only [Function.comp_def]; congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hexp

/-- Limiting scaled cumulant-generating function for edge counts under the linear-tilted ERGM:
$$\Lambda_{\mathrm{lin}}(\lambda, \theta; t) = \tfrac{1}{2}\lambda(e^t - 1)
  + \max_{a \in [0, 1]} \Lambda(a, \theta + t, \lambda)
  - \max_{a \in [0, 1]} \Lambda(a, \theta, \lambda).$$ -/
noncomputable def linearEdgeLimCGF (lam θ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lam * (Real.exp t - 1) + lambdaStarMax (θ + t) lam - lambdaStarMax θ lam

/-- Definitional expansion of `linearEdgeLimCGF`. -/
theorem linearEdgeLimCGF_def (lam θ : ℝ) :
    linearEdgeLimCGF lam θ = fun t ↦
      (1 / 2 : ℝ) * lam * (Real.exp t - 1) + lambdaStarMax (θ + t) lam - lambdaStarMax θ lam := by
  rfl

/-- Pointwise evaluation of `linearEdgeLimCGF`. -/
@[simp]
theorem linearEdgeLimCGF_apply (lam θ t : ℝ) :
    linearEdgeLimCGF lam θ t =
      (1 / 2 : ℝ) * lam * (Real.exp t - 1) + lambdaStarMax (θ + t) lam - lambdaStarMax θ lam := by
  rfl

/-- `linearEdgeLimCGF lam θ 0 = 0`. -/
theorem linearEdgeLimCGF_zero (lam θ : ℝ) : linearEdgeLimCGF lam θ 0 = 0 := by
  simp [linearEdgeLimCGF_apply]

/-- Derivative of `linearEdgeLimCGF lam θ` at any `t : ℝ` for `0 < lam`. -/
theorem hasDerivAt_linearEdgeLimCGF {lam : ℝ} (hlam : 0 < lam) (θ t : ℝ) :
    HasDerivAt (linearEdgeLimCGF lam θ)
      ((1 / 2 : ℝ) * lam * Real.exp t + linearAlphaStar (θ + t) lam) t := by
  rw [linearEdgeLimCGF_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * lam * (Real.exp s - 1))
      ((1 / 2 : ℝ) * lam * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul ((1 / 2 : ℝ) * lam)
  have h2 : HasDerivAt (fun s : ℝ ↦ lambdaStarMax (θ + s) lam)
      (linearAlphaStar (θ + t) lam) t :=
    hasDerivAt_lambdaStarMax_at (θ := θ) hlam t
  simpa using (h1.fun_add h2).sub_const (lambdaStarMax θ lam)

/-- Derivative of `linearEdgeLimCGF lam θ` at `t = 0` equals `lam / 2 + linearAlphaStar θ lam`. -/
theorem hasDerivAt_linearEdgeLimCGF_zero {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    HasDerivAt (linearEdgeLimCGF lam θ) (lam / 2 + linearAlphaStar θ lam) 0 := by
  convert hasDerivAt_linearEdgeLimCGF hlam θ 0 using 1
  simp [div_eq_mul_inv, mul_comm]

/-- Global differentiability of `linearEdgeLimCGF lam θ` for `0 < lam`. -/
theorem differentiable_linearEdgeLimCGF {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    Differentiable ℝ (linearEdgeLimCGF lam θ) :=
  fun t ↦ (hasDerivAt_linearEdgeLimCGF hlam θ t).differentiableAt

/-- Scaled log-MGF limit for the edge count `edgeCount G` under the linear-tilted ERGM. -/
theorem lemma_linear_tilting_edge_mgf {lam : ℝ} (hlam : 0 < lam) (θ t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (∫ G, Real.exp (t * (edgeCount G : ℝ))
          ∂linearTiltingMeasure lam (linearTiltingBeta θ n) n))
      atTop (𝓝 (linearEdgeLimCGF lam θ t)) := by
  have h1 := tendsto_tiltedEdgePhi_pow_choose_two hlam t
  have h2 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
        ∂erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)))
      atTop (𝓝 (lambdaStarMax (θ + t) lam)) := by
    rw [← lambdaStarMax_mul_exp (θ := θ) (t := t) hlam]
    exact tendsto_linear_tilting_partition_general (mul_pos hlam (Real.exp_pos t)) θ
      (tendsto_mul_tiltedEdgeProb hlam t)
  have h3 := theorem_linear_tilting_partition hlam θ
  have hcomb : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log ((tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2)) +
      (n : ℝ)⁻¹ * Real.log (∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
        ∂erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)) -
      (n : ℝ)⁻¹ * Real.log (linearTiltingPartition lam (linearTiltingBeta θ n) n))
      atTop (𝓝 (linearEdgeLimCGF lam θ t)) := by
    rw [linearEdgeLimCGF_apply]
    exact (h1.add h2).sub h3
  refine hcomb.congr fun n ↦ ?_
  have hint_eq : ∫ G, Real.exp (t * (edgeCount G : ℝ))
        ∂linearTiltingMeasure lam (linearTiltingBeta θ n) n =
      (linearTiltingPartition lam (linearTiltingBeta θ n) n)⁻¹ *
        ((tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2) *
          ∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
            ∂erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)) := by
    rw [integral_linearTiltingMeasure, sparseERMeasure_def]
    congr 1
    calc ∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G *
            Real.exp (t * (edgeCount G : ℝ)) ∂erdosRenyiMeasure (Fin n) (sparseERProb lam n)
        = ∫ G, Real.exp (t * (edgeCount G : ℝ)) *
            linearTiltingWeight (linearTiltingBeta θ n) n G
            ∂erdosRenyiMeasure (Fin n) (sparseERProb lam n) :=
          integral_congr_ae (ae_of_all _ fun G ↦ mul_comm _ _)
      _ = (tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2) *
            ∫ G, linearTiltingWeight (linearTiltingBeta θ n) n G
              ∂erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t) :=
          integral_exp_edgeCount_mul n (sparseERProb lam n) t
            (linearTiltingWeight (linearTiltingBeta θ n) n)
  have hZ_pos := linearTiltingPartition_pos lam (linearTiltingBeta θ n) n
  have hphi_pos := pow_pos (tiltedEdgePhi_pos (sparseERProb lam n) t) (n.choose 2)
  have htilted_pos := integral_linearTiltingWeight_pos
    (tiltedEdgeProb (sparseERProb lam n) t) (linearTiltingBeta θ n) n
  rw [hint_eq,
    Real.log_mul (inv_pos.mpr hZ_pos).ne' (mul_pos hphi_pos htilted_pos).ne',
    Real.log_inv,
    Real.log_mul hphi_pos.ne' htilted_pos.ne']
  ring

/-- Theorem `thm-linear-tilting-ERG`, Eq. `(3.5)`: convergence in probability of `e(G_n) / n`
to `lam / 2 + linearAlphaStar θ lam` under the linear-tilted ERGM. -/
theorem theorem_linear_tilting_edge_conc {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    TendstoInProb (fun n ↦ linearTiltingMeasure lam (linearTiltingBeta θ n) n)
      (fun n G ↦ (edgeCount G : ℝ) / n) (lam / 2 + linearAlphaStar θ lam) := by
  refine tendstoInProb_of_tendsto_log_mgf
    (X := fun n G ↦ (edgeCount G : ℝ))
    (fun n ↦ by have := discreteMeasurableSpace_simpleGraph n; exact Measurable.of_discrete)
    (fun _ ↦ Filter.Eventually.of_forall fun n ↦ by
      have := discreteMeasurableSpace_simpleGraph n; exact Integrable.of_finite)
    (linearEdgeLimCGF_zero lam θ)
    (hasDerivAt_linearEdgeLimCGF_zero hlam θ)
    (fun t ↦ lemma_linear_tilting_edge_mgf hlam θ t)

/-- Remark `rem-LDP-edges` (linear-tilting case): full Gärtner–Ellis large deviation principle
for `e(G_n) / n` at speed `n` under the linear-tilted ERGM. -/
theorem remark_linear_tilting_edge_ldp {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ (linearTiltingMeasure lam (linearTiltingBeta θ n) n).map
        (fun G ↦ (edgeCount G : ℝ) / n))
      (gartnerEllisRate (linearEdgeLimCGF lam θ)) := by
  refine hasLDP_of_tendsto_log_mgf_scaled
    (X := fun n G ↦ (edgeCount G : ℝ))
    (fun n ↦ by have := discreteMeasurableSpace_simpleGraph n; exact Measurable.of_discrete)
    (differentiable_linearEdgeLimCGF hlam θ)
    (fun _ ↦ Filter.Eventually.of_forall fun n ↦ by
      have := discreteMeasurableSpace_simpleGraph n; exact Integrable.of_finite)
    (fun t ↦ lemma_linear_tilting_edge_mgf hlam θ t)

end MainTheorems

end Papers.arxiv_2406_17390

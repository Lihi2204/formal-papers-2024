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
public import Papers.arxiv_2406_17390.TriangleVerticesLDP
public import Papers.arxiv_2406_17390.MGFConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Edge MGF, Concentration, and Large Deviation Principle

Formalizes Section 2.5 of Chakraborty–van der Hofstad–den Hollander (`arXiv:2406.17390`) under
standard Lean axioms:

1. **Exact conditional edge-tilting identity (`cond_edge_mgf_eq`)** and the scaled log-MGF limit
   (Lemma `lem:tuedec201245pm`) for both exact conditioning (`lemma_cond_edge_mgf_eq`,
   `lemma_cond_edge_mgf_eq_floor`) and upper-tail conditioning (`lemma_cond_edge_mgf_ge`).
2. **Concentration of edge counts (Theorem `thm-conc-edges`)** conditionally on
   $V_T(G_n) \ge a n$ (`theorem_conc_edges_ge`) and $V_T(G_n) = \lfloor a n \rfloor$
   (`theorem_conc_edges_eq`).
3. **Repaired LDP for conditional edge counts (Corollary `cor-LDP-edges`)** via the
   Gärtner–Ellis theorem (`corollary_ldp_edges_eq`, `corollary_ldp_edges_eq_floor`,
   `corollary_ldp_edges_ge`), using the repaired rate function `edgeLDPRate`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Exact Conditional Edge MGF Identity and `triangleMainLog` Difference -/

section ConditionalEdgeMGFIdentity

private lemma discreteMeasurableSpace_simpleGraph (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  ⟨fun s ↦ by
    change MeasurableSpace.MeasurableSet' inferInstance s
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial⟩

/-- Exact edge-tilting identity for the conditional edge MGF given any event `A` of positive
probability under `sparseERMeasure lam n` (Equations `eqn:tuedev201115am`–`eqn:tuedec201155am`). -/
theorem cond_edge_mgf_eq (lam : ℝ) (n : ℕ) (t : ℝ)
    {A : Set (SimpleGraph (Fin n))} (hA : 0 < (sparseERMeasure lam n).real A) :
    ∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂((sparseERMeasure lam n)[| A]) =
      (tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2) *
        ((erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)).real A /
          (sparseERMeasure lam n).real A) := by
  have := discreteMeasurableSpace_simpleGraph n
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← integral_indicator hA_meas]
  have hind : A.indicator (fun G : SimpleGraph (Fin n) ↦ Real.exp (t * (edgeCount G : ℝ))) =
      fun G ↦ Real.exp (t * (edgeCount G : ℝ)) *
        A.indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    by_cases hG : G ∈ A <;> simp [hG]
  rw [hind, sparseERMeasure_def,
    integral_exp_edgeCount_mul n (sparseERProb lam n) t (A.indicator 1),
    integral_indicator_one hA_meas, ← sparseERMeasure_def]
  field_simp [hA.ne']

/-- Exact difference identity for `triangleMainLog` across two parameter values `lam₁, lam₂`:
all terms independent of `lam` cancel identically for every `n, q : ℕ`. -/
theorem triangleMainLog_sub_triangleMainLog (n q : ℕ) (lam₁ lam₂ : ℝ) :
    triangleMainLog n q lam₂ - triangleMainLog n q lam₁ =
      (q : ℝ) * (Real.log lam₂ - Real.log lam₁) := by
  rw [triangleMainLog_def, triangleMainLog_def]
  ring

end ConditionalEdgeMGFIdentity

/-! ### 2. Conditional Edge MGF Limit (Lemma `lem:tuedec201245pm`) -/

section ConditionalEdgeMGFLimit

private lemma tendsto_err_div_self_zero :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    simp
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) +
      Real.log (n : ℝ) / (n : ℝ) +
      (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hp1_ne : (n : ℝ) ^ ((9 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [add_div, add_div]
  congr 2
  symm
  conv_lhs => arg 2; rw [hrpow]
  rw [mul_div_mul_left _ _ hp1_ne]

private lemma tendsto_log_add_one_div_self_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    simp
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr fun n ↦ (add_div _ _ _).symm

private lemma tendsto_floor_mul_div_self {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ (Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  have hlo : Tendsto (fun n : ℕ ↦ a - (1 : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := Nat.sub_one_lt_floor (a * (n : ℝ))
    rw [le_div_iff₀ hn_pos]
    have hmul : (a - 1 / (n : ℝ)) * (n : ℝ) = a * (n : ℝ) - 1 := by
      field_simp [hn_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (mul_nonneg ha hn_pos.le)

private lemma tendsto_ceil_mul_div_self {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ (Nat.ceil (a * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  have hhi : Tendsto (fun n : ℕ ↦ a + (1 : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn_pos]
    exact Nat.le_ceil (a * (n : ℝ))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := Nat.ceil_lt_add_one (mul_nonneg ha hn_pos.le)
    rw [div_le_iff₀ hn_pos]
    have hmul : (a + 1 / (n : ℝ)) * (n : ℝ) = a * (n : ℝ) + 1 := by
      field_simp [hn_pos.ne']
    linarith

private lemma eventually_params_in_band {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    let lam_min := min lam (lam * Real.exp t) / 2
    let lam_max := max lam (lam * Real.exp t) * 2
    0 < lam_min ∧ lam_min ≤ lam_max ∧
      ∀ᶠ n : ℕ in atTop,
        0 < (sparseERProb lam n : ℝ) ∧
        lam_min ≤ (n : ℝ) * (sparseERProb lam n : ℝ) ∧
        (n : ℝ) * (sparseERProb lam n : ℝ) ≤ lam_max ∧
        0 < (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ∧
        lam_min ≤ (n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ∧
        (n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ) ≤ lam_max := by
  intro lam_min lam_max
  have hle_pos : 0 < lam * Real.exp t := mul_pos hlam (Real.exp_pos t)
  have hmin_pos : 0 < lam_min := by
    dsimp only [lam_min]
    exact half_pos (lt_min hlam hle_pos)
  have hmin_lt_lam : lam_min < lam := by
    dsimp only [lam_min]
    linarith [min_le_left lam (lam * Real.exp t)]
  have hlam_lt_max : lam < lam_max := by
    dsimp only [lam_max]
    linarith [le_max_left lam (lam * Real.exp t)]
  have hmin_lt_le : lam_min < lam * Real.exp t := by
    dsimp only [lam_min]
    linarith [min_le_right lam (lam * Real.exp t)]
  have hle_lt_max : lam * Real.exp t < lam_max := by
    dsimp only [lam_max]
    linarith [le_max_right lam (lam * Real.exp t)]
  refine ⟨hmin_pos, (hmin_lt_lam.trans hlam_lt_max).le, ?_⟩
  have hlo_t := (tendsto_mul_tiltedEdgeProb hlam t).eventually (lt_mem_nhds hmin_lt_le)
  have hhi_t := (tendsto_mul_tiltedEdgeProb hlam t).eventually (gt_mem_nhds hle_lt_max)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop lam,
    eventually_tiltedEdgeProb_pos_lt_one hlam t, hlo_t, hhi_t] with n hn hpt hlo hhi
  have hn_pos : (0 : ℝ) < (n : ℝ) := hlam.trans hn
  have hnp_eq : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn.le]
    field_simp [hn_pos.ne']
  exact ⟨(sparseERProb_pos_lt_one hlam hn).1, by rw [hnp_eq]; exact hmin_lt_lam.le,
    by rw [hnp_eq]; exact hlam_lt_max.le, hpt.1, hlo.le, hhi.le⟩

private lemma eventually_q_ge_three_and_rpow {a : ℝ} (ha : 0 < a) {q : ℕ → ℕ}
    (hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a)) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ q n ∧ (a / 2) * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ) := by
  have hge_half : ∀ᶠ n : ℕ in atTop, a / 2 ≤ (q n : ℝ) / (n : ℝ) :=
    (hq_lim.eventually (lt_mem_nhds (half_lt_self ha))).mono fun _ h ↦ h.le
  have hlin : Tendsto (fun n : ℕ ↦ (a / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos ha) tendsto_natCast_atTop_atTop
  filter_upwards [hge_half, hlin.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℕ)]
    with n hhalf h3 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge_lin : (a / 2) * (n : ℝ) ≤ (q n : ℝ) := (le_div_iff₀ hn_pos).mp hhalf
  have hq3 : 3 ≤ q n := by
    have : (3 : ℝ) ≤ (q n : ℝ) := h3.trans hq_ge_lin
    exact_mod_cast this
  have hrpow_le : (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((19 : ℝ) / 20)
        ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hn1) (by norm_num)
      _ = (n : ℝ) := Real.rpow_one (n : ℝ)
  exact ⟨hq3, (mul_le_mul_of_nonneg_left hrpow_le (half_pos ha).le).trans hq_ge_lin⟩

private lemma tendsto_cond_edge_mgf_of_sandwich {lam a t : ℝ} (hlam : 0 < lam)
    {q : ℕ → ℕ} (hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    {A : ∀ n, Set (SimpleGraph (Fin n))} {C_hi C_lo : ℝ}
    (hhi : ∀ᶠ n : ℕ in atTop,
      (erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) ≤
        Real.exp (triangleMainLog n (q n)
            ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) +
          C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) ∧
      (sparseERMeasure lam n).real (A n) ≤
        Real.exp (triangleMainLog n (q n) ((n : ℝ) * (sparseERProb lam n : ℝ)) +
          C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)))
    (hlo : ∀ᶠ n : ℕ in atTop,
      Real.exp (triangleMainLog n (q n)
            ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) -
          C_lo * (Real.log n + 1)) ≤
        (erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) ∧
      Real.exp (triangleMainLog n (q n) ((n : ℝ) * (sparseERProb lam n : ℝ)) -
          C_lo * (Real.log n + 1)) ≤
        (sparseERMeasure lam n).real (A n)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂((sparseERMeasure lam n)[| A n])))
      atTop (𝓝 (edgeLimCGF lam a t)) := by
  have hratio_lim : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) /
          (sparseERMeasure lam n).real (A n)))
      atTop (𝓝 (a * t)) := by
    let u : ℕ → ℝ := fun n ↦
      ((q n : ℝ) / (n : ℝ)) *
        Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ))
    let err : ℕ → ℝ := fun n ↦
      C_hi * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) / (n : ℝ)) +
        C_lo * ((Real.log n + 1) / (n : ℝ))
    have hu : Tendsto u atTop (𝓝 (a * t)) :=
      hq_lim.mul (tendsto_log_tiltedEdgeProb_div_sparseERProb hlam t)
    have herr : Tendsto err atTop (𝓝 0) := by
      have h1 := tendsto_err_div_self_zero.const_mul C_hi
      have h2 := tendsto_log_add_one_div_self_zero.const_mul C_lo
      simpa [err] using h1.add h2
    have hlow_lim : Tendsto (fun n ↦ u n - err n) atTop (𝓝 (a * t)) := by
      simpa using hu.sub herr
    have hhi_lim : Tendsto (fun n ↦ u n + err n) atTop (𝓝 (a * t)) := by
      simpa using hu.add herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
    · filter_upwards [hhi, hlo, tendsto_natCast_atTop_atTop.eventually_gt_atTop lam,
        eventually_tiltedEdgeProb_pos_lt_one hlam t, eventually_ge_atTop (1 : ℕ)]
        with n hhi_n hlo_n hn_lam hpt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_pos : 0 < (sparseERProb lam n : ℝ) := (sparseERProb_pos_lt_one hlam hn_lam).1
      have hpt_pos : 0 < (tiltedEdgeProb (sparseERProb lam n) t : ℝ) := hpt.1
      have hnum_pos : 0 < (erdosRenyiMeasure (Fin n)
          (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo_n.1
      have hden_pos : 0 < (sparseERMeasure lam n).real (A n) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo_n.2
      have hlog_num : triangleMainLog n (q n)
            ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) - C_lo * (Real.log n + 1) ≤
          Real.log ((erdosRenyiMeasure (Fin n)
            (tiltedEdgeProb (sparseERProb lam n) t)).real (A n)) :=
        (Real.le_log_iff_exp_le hnum_pos).mpr hlo_n.1
      have hlog_den : Real.log ((sparseERMeasure lam n).real (A n)) ≤
          triangleMainLog n (q n) ((n : ℝ) * (sparseERProb lam n : ℝ)) +
            C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) :=
        (Real.log_le_iff_le_exp hden_pos).mpr hhi_n.2
      have hlog_sub : Real.log ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) -
            Real.log ((n : ℝ) * (sparseERProb lam n : ℝ)) =
          Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ)) := by
        rw [← Real.log_div (mul_pos hn_pos hpt_pos).ne' (mul_pos hn_pos hp_pos).ne',
          mul_div_mul_left _ _ hn_pos.ne']
      have hdiff_log :
          (q n : ℝ) * Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) /
              (sparseERProb lam n : ℝ)) -
            (C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) +
              C_lo * (Real.log n + 1)) ≤
          Real.log ((erdosRenyiMeasure (Fin n)
              (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) /
            (sparseERMeasure lam n).real (A n)) := by
        rw [Real.log_div hnum_pos.ne' hden_pos.ne']
        have hmain := triangleMainLog_sub_triangleMainLog n (q n)
          ((n : ℝ) * (sparseERProb lam n : ℝ))
          ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ))
        rw [hlog_sub] at hmain
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_log (inv_nonneg.mpr hn_pos.le)
      refine le_trans ?_ hmul
      dsimp only [u, err]
      field_simp [hn_pos.ne']
      linarith
    · filter_upwards [hhi, hlo, tendsto_natCast_atTop_atTop.eventually_gt_atTop lam,
        eventually_tiltedEdgeProb_pos_lt_one hlam t, eventually_ge_atTop (1 : ℕ)]
        with n hhi_n hlo_n hn_lam hpt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_pos : 0 < (sparseERProb lam n : ℝ) := (sparseERProb_pos_lt_one hlam hn_lam).1
      have hpt_pos : 0 < (tiltedEdgeProb (sparseERProb lam n) t : ℝ) := hpt.1
      have hnum_pos : 0 < (erdosRenyiMeasure (Fin n)
          (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo_n.1
      have hden_pos : 0 < (sparseERMeasure lam n).real (A n) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo_n.2
      have hlog_num : Real.log ((erdosRenyiMeasure (Fin n)
            (tiltedEdgeProb (sparseERProb lam n) t)).real (A n)) ≤
          triangleMainLog n (q n)
            ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) +
            C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) :=
        (Real.log_le_iff_le_exp hnum_pos).mpr hhi_n.1
      have hlog_den : triangleMainLog n (q n) ((n : ℝ) * (sparseERProb lam n : ℝ)) -
            C_lo * (Real.log n + 1) ≤
          Real.log ((sparseERMeasure lam n).real (A n)) :=
        (Real.le_log_iff_exp_le hden_pos).mpr hlo_n.2
      have hlog_sub : Real.log ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ)) -
            Real.log ((n : ℝ) * (sparseERProb lam n : ℝ)) =
          Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) / (sparseERProb lam n : ℝ)) := by
        rw [← Real.log_div (mul_pos hn_pos hpt_pos).ne' (mul_pos hn_pos hp_pos).ne',
          mul_div_mul_left _ _ hn_pos.ne']
      have hdiff_log :
          Real.log ((erdosRenyiMeasure (Fin n)
              (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) /
            (sparseERMeasure lam n).real (A n)) ≤
          (q n : ℝ) * Real.log ((tiltedEdgeProb (sparseERProb lam n) t : ℝ) /
              (sparseERProb lam n : ℝ)) +
            (C_hi * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) +
              C_lo * (Real.log n + 1)) := by
        rw [Real.log_div hnum_pos.ne' hden_pos.ne']
        have hmain := triangleMainLog_sub_triangleMainLog n (q n)
          ((n : ℝ) * (sparseERProb lam n : ℝ))
          ((n : ℝ) * (tiltedEdgeProb (sparseERProb lam n) t : ℝ))
        rw [hlog_sub] at hmain
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_log (inv_nonneg.mpr hn_pos.le)
      refine hmul.trans ?_
      dsimp only [u, err]
      field_simp [hn_pos.ne']
      linarith
  have hsum : Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ((tiltedEdgePhi (sparseERProb lam n) t) ^ (n.choose 2)) +
        (n : ℝ)⁻¹ * Real.log
          ((erdosRenyiMeasure (Fin n) (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) /
            (sparseERMeasure lam n).real (A n)))
      atTop (𝓝 (edgeLimCGF lam a t)) := by
    rw [edgeLimCGF_apply]
    exact (tendsto_tiltedEdgePhi_pow_choose_two hlam t).add hratio_lim
  refine hsum.congr' ?_
  filter_upwards [hlo] with n hlo_n
  have hnum_pos : 0 < (erdosRenyiMeasure (Fin n)
      (tiltedEdgeProb (sparseERProb lam n) t)).real (A n) :=
    lt_of_lt_of_le (Real.exp_pos _) hlo_n.1
  have hden_pos : 0 < (sparseERMeasure lam n).real (A n) :=
    lt_of_lt_of_le (Real.exp_pos _) hlo_n.2
  rw [cond_edge_mgf_eq lam n t hden_pos,
    Real.log_mul (pow_pos (tiltedEdgePhi_pos _ _) _).ne' (div_pos hnum_pos hden_pos).ne',
    mul_add]

private lemma eventually_sparseERMeasure_triangleVertexCount_eq_pos {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) {q : ℕ → ℕ} (hq_le : ∀ᶠ n : ℕ in atTop, q n ≤ n)
    (hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a)) :
    ∀ᶠ n : ℕ in atTop,
      0 < (sparseERMeasure lam n).real
        {G : SimpleGraph (Fin n) | triangleVertexCount G = q n} := by
  obtain ⟨C, _, N₀, hge⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam le_rfl
  filter_upwards [eventually_ge_atTop N₀, tendsto_natCast_atTop_atTop.eventually_gt_atTop lam,
    hq_le, eventually_q_ge_three_and_rpow ha.1 hq_lim] with n hn hn_lam hqn hq3
  have hn_pos : (0 : ℝ) < (n : ℝ) := hlam.trans hn_lam
  have hnp_eq : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam.le]
    field_simp [hn_pos.ne']
  rw [sparseERMeasure_def]
  exact lt_of_lt_of_le (Real.exp_pos _)
    (hge n hn (sparseERProb lam n) hnp_eq.ge hnp_eq.le (q n) hqn (Or.inr hq3.1))

/-- **Lemma `lem:tuedec201245pm` (exact conditioning, general sequence)**: for any `lam > 0`,
`a ∈ (0, 1]`, and sequence `q n ≤ n` with `q n / n → a`, the scaled conditional log-MGF of the
edge count given `V_T(G_n) = q n` converges to `edgeLimCGF lam a t`. -/
theorem lemma_cond_edge_mgf_eq {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {q : ℕ → ℕ} (hq_le : ∀ᶠ n : ℕ in atTop, q n ≤ n)
    (hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ))
        ∂((sparseERMeasure lam n)[| {G : SimpleGraph (Fin n) | triangleVertexCount G = q n}])))
      atTop (𝓝 (edgeLimCGF lam a t)) := by
  obtain ⟨hmin_pos, hband_le, hband⟩ := eventually_params_in_band hlam t
  set lam_min := min lam (lam * Real.exp t) / 2
  set lam_max := max lam (lam * Real.exp t) * 2
  obtain ⟨C_hi, _, N_hi, hhi⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform (lt_of_lt_of_le hmin_pos hband_le)
  obtain ⟨C_lo, _, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hmin_pos hband_le
  refine tendsto_cond_edge_mgf_of_sandwich hlam hq_lim (C_hi := C_hi) (C_lo := C_lo) ?_ ?_
  · filter_upwards [eventually_ge_atTop N_hi, hband, hq_le] with n hn hb hqn
    refine ⟨hhi n hn _ hb.2.2.2.1 hb.2.2.2.2.2 (q n) hqn, ?_⟩
    rw [sparseERMeasure_def]
    exact hhi n hn _ hb.1 hb.2.2.1 (q n) hqn
  · filter_upwards [eventually_ge_atTop N_lo, hband, hq_le,
      eventually_q_ge_three_and_rpow ha.1 hq_lim] with n hn hb hqn hq3
    refine ⟨hlo n hn _ hb.2.2.2.2.1 hb.2.2.2.2.2 (q n) hqn (Or.inr hq3.1), ?_⟩
    rw [sparseERMeasure_def]
    exact hlo n hn _ hb.2.1 hb.2.2.1 (q n) hqn (Or.inr hq3.1)

/-- **Lemma `lem:tuedec201245pm` (exact floor conditioning)**: specialization of
`lemma_cond_edge_mgf_eq` to `q n = Nat.floor (a * n)`. -/
theorem lemma_cond_edge_mgf_eq_floor {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ))
        ∂((sparseERMeasure lam n)[|
          {G : SimpleGraph (Fin n) | triangleVertexCount G = Nat.floor (a * (n : ℝ))}])))
      atTop (𝓝 (edgeLimCGF lam a t)) :=
  lemma_cond_edge_mgf_eq hlam ha
    (Eventually.of_forall fun n ↦
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) ha.2))
    (tendsto_floor_mul_div_self ha.1.le) t

/-- **Lemma `lem:tuedec201245pm` (upper-tail conditioning)**: for `lam > 0` and `a ∈ (0, 1]`, the
scaled conditional log-MGF of the edge count given `V_T(G_n) ≥ a n` converges to
`edgeLimCGF lam a t`. -/
theorem lemma_cond_edge_mgf_ge {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ))
        ∂((sparseERMeasure lam n)[|
          {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}])))
      atTop (𝓝 (edgeLimCGF lam a t)) := by
  let q : ℕ → ℕ := fun n ↦ Nat.ceil (a * (n : ℝ))
  have hq_le : ∀ n : ℕ, q n ≤ n := fun n ↦
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) ha.2)
  have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a) :=
    tendsto_ceil_mul_div_self ha.1.le
  have hset_eq : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)} =
        {G : SimpleGraph (Fin n) | q n ≤ triangleVertexCount G} := by
    intro n
    ext G
    simp only [Set.mem_ofPred_eq, q]
    exact Nat.ceil_le.symm
  obtain ⟨hmin_pos, hband_le, hband⟩ := eventually_params_in_band hlam t
  obtain ⟨C_hi, _, N_hi, hhi⟩ :=
    erdosRenyiMeasure_triangleVertexCount_ge_le_exp_uniform hmin_pos hband_le (half_pos ha.1)
  obtain ⟨C_lo, _, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hmin_pos hband_le
  refine tendsto_cond_edge_mgf_of_sandwich hlam hq_lim (C_hi := C_hi) (C_lo := C_lo) ?_ ?_
  · filter_upwards [eventually_ge_atTop N_hi, hband,
      eventually_q_ge_three_and_rpow ha.1 hq_lim] with n hn hb hq3
    rw [hset_eq n]
    refine ⟨hhi n hn _ hb.2.2.2.2.1 hb.2.2.2.2.2 (q n) (hq_le n) hq3.2, ?_⟩
    rw [sparseERMeasure_def]
    exact hhi n hn _ hb.2.1 hb.2.2.1 (q n) (hq_le n) hq3.2
  · filter_upwards [eventually_ge_atTop N_lo, hband,
      eventually_q_ge_three_and_rpow ha.1 hq_lim] with n hn hb hq3
    rw [hset_eq n]
    have hsub : {G : SimpleGraph (Fin n) | triangleVertexCount G = q n} ⊆
        {G : SimpleGraph (Fin n) | q n ≤ triangleVertexCount G} :=
      fun _ hG ↦ le_of_eq hG.symm
    refine ⟨(hlo n hn _ hb.2.2.2.2.1 hb.2.2.2.2.2 (q n) (hq_le n) (Or.inr hq3.1)).trans
      (measureReal_mono hsub), ?_⟩
    rw [sparseERMeasure_def]
    exact (hlo n hn _ hb.2.1 hb.2.2.1 (q n) (hq_le n) (Or.inr hq3.1)).trans
      (measureReal_mono hsub)

end ConditionalEdgeMGFLimit

/-! ### 3. Edge Concentration and Repaired Edge LDP (`thm-conc-edges`, `cor-LDP-edges`) -/

section ConcentrationAndLDP

private noncomputable def condOrBase {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (A : ∀ n, Set (Ω n)) (n : ℕ) : Measure (Ω n) := by
  classical
  exact if 0 < (μ n).real (A n) then (μ n)[| A n] else μ n

private lemma isProbabilityMeasure_condOrBase {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (A : ∀ n, Set (Ω n)) (n : ℕ) :
    IsProbabilityMeasure (condOrBase μ A n) := by
  classical
  dsimp only [condOrBase]
  split_ifs with h
  · have hne : (μ n) (A n) ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at h
      exact lt_irrefl 0 h
    exact cond_isProbabilityMeasure hne
  · infer_instance

private lemma eventually_condOrBase_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {A : ∀ n, Set (Ω n)}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < (μ n).real (A n)) :
    ∀ᶠ n : ℕ in atTop, condOrBase μ A n = (μ n)[| A n] := by
  classical
  filter_upwards [hpos] with n hn
  simp [condOrBase, hn]

private lemma tendstoInProb_congr_measure_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ₁ μ₂ : ∀ n, Measure (Ω n)} (hμ : ∀ᶠ n in atTop, μ₁ n = μ₂ n)
    {X : ∀ n, Ω n → ℝ} {c : ℝ} (h : TendstoInProb μ₁ X c) :
    TendstoInProb μ₂ X c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hμ] with n hn
  rw [hn]

private lemma hasLDP_congr_eventually {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} {ν₁ ν₂ : ℕ → Measure X} (hν : ∀ᶠ n : ℕ in atTop, ν₁ n = ν₂ n)
    {I : X → ℝ≥0∞} :
    HasLDP atTop ε ν₁ I ↔ HasLDP atTop ε ν₂ I := by
  rw [hasLDP_iff_sInf_image, hasLDP_iff_sInf_image]
  have hliminf : ∀ S : Set X,
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (ν₁ n S)) atTop =
        liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (ν₂ n S)) atTop := fun S ↦
    liminf_congr (hν.mono fun n hn ↦ by rw [hn])
  have hlimsup : ∀ S : Set X,
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (ν₁ n S)) atTop =
        limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (ν₂ n S)) atTop := fun S ↦
    limsup_congr (hν.mono fun n hn ↦ by rw [hn])
  simp_rw [hliminf, hlimsup]

private lemma cond_edge_conc_and_ldp_of_mgf {lam a : ℝ} (hlam : 0 < lam)
    {A : ∀ n, Set (SimpleGraph (Fin n))}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < (sparseERMeasure lam n).real (A n))
    (hmgf : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂((sparseERMeasure lam n)[| A n])))
      atTop (𝓝 (edgeLimCGF lam a t))) :
    TendstoInProb (fun n ↦ (sparseERMeasure lam n)[| A n])
      (fun n G ↦ (edgeCount G : ℝ) / (n : ℝ)) (a + lam / 2) ∧
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ ((sparseERMeasure lam n)[| A n]).map (fun G ↦ (edgeCount G : ℝ) / (n : ℝ)))
      (edgeLDPRate lam a) := by
  let μ : ∀ n, Measure (SimpleGraph (Fin n)) := condOrBase (sparseERMeasure lam) A
  have : ∀ n, IsProbabilityMeasure (μ n) := isProbabilityMeasure_condOrBase (sparseERMeasure lam) A
  have hμ_eq : ∀ᶠ n : ℕ in atTop, μ n = (sparseERMeasure lam n)[| A n] :=
    eventually_condOrBase_eq hpos
  have hX_meas : ∀ n, Measurable (fun G : SimpleGraph (Fin n) ↦ (edgeCount G : ℝ)) := fun n ↦ by
    have := discreteMeasurableSpace_simpleGraph n
    exact Measurable.of_discrete
  have hint : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun G : SimpleGraph (Fin n) ↦ Real.exp (t * (edgeCount G : ℝ))) (μ n) :=
    fun _ ↦ Eventually.of_forall fun n ↦ by
      have := discreteMeasurableSpace_simpleGraph n
      exact Integrable.of_finite
  have hmgf_μ : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (∫ G, Real.exp (t * (edgeCount G : ℝ)) ∂(μ n)))
      atTop (𝓝 (edgeLimCGF lam a t)) := fun t ↦
    (hmgf t).congr' (hμ_eq.mono fun n hn ↦ by dsimp only; rw [hn])
  have hφ0 : edgeLimCGF lam a 0 = 0 := by simp
  have hφ_deriv : HasDerivAt (edgeLimCGF lam a) (a + lam / 2) 0 := by
    have h := hasDerivAt_edgeLimCGF lam a 0
    have hval : (1 / 2 : ℝ) * lam * Real.exp 0 + a = a + lam / 2 := by
      simp [Real.exp_zero]
      ring
    rwa [hval] at h
  have hconc_μ : TendstoInProb μ (fun n G ↦ (edgeCount G : ℝ) / (n : ℝ)) (a + lam / 2) :=
    tendstoInProb_of_tendsto_log_mgf hX_meas hint hφ0 hφ_deriv hmgf_μ
  have hldp_μ : HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ (μ n).map (fun G ↦ (edgeCount G : ℝ) / (n : ℝ))) (edgeLDPRate lam a) := by
    have hldp := hasLDP_of_tendsto_log_mgf_scaled hX_meas (differentiable_edgeLimCGF lam a)
      hint hmgf_μ
    have hrate : gartnerEllisRate (edgeLimCGF lam a) = edgeLDPRate lam a :=
      funext (gartnerEllisRate_edgeLimCGF hlam a)
    rwa [hrate] at hldp
  refine ⟨tendstoInProb_congr_measure_eventually hμ_eq hconc_μ, ?_⟩
  exact (hasLDP_congr_eventually (hμ_eq.mono fun n hn ↦ by rw [hn])).mp hldp_μ

private lemma eventually_sparseERMeasure_triangleVertexCount_ge_pos {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < (sparseERMeasure lam n).real
        {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)} := by
  let q : ℕ → ℕ := fun n ↦ Nat.ceil (a * (n : ℝ))
  have hpos_eq := eventually_sparseERMeasure_triangleVertexCount_eq_pos hlam ha
    (Eventually.of_forall fun n ↦
      Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) ha.2))
    (tendsto_ceil_mul_div_self ha.1.le)
  filter_upwards [hpos_eq] with n hn
  have hsub : {G : SimpleGraph (Fin n) | triangleVertexCount G = q n} ⊆
      {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)} := fun G hG ↦ by
    change a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)
    rw [hG]
    exact Nat.le_ceil (a * (n : ℝ))
  exact lt_of_lt_of_le hn (measureReal_mono hsub)

/-- **Theorem `thm-conc-edges` (upper-tail conditioning)**: conditionally on $V_T(G_n) \ge a n$,
the normalized edge count $e(G_n) / n$ converges in probability to $a + \lambda / 2$. -/
theorem theorem_conc_edges_ge {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoInProb
      (fun n ↦ (sparseERMeasure lam n)[|
        {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}])
      (fun n G ↦ (edgeCount G : ℝ) / (n : ℝ)) (a + lam / 2) :=
  (cond_edge_conc_and_ldp_of_mgf hlam
    (eventually_sparseERMeasure_triangleVertexCount_ge_pos hlam ha)
    (lemma_cond_edge_mgf_ge hlam ha)).1

/-- **Theorem `thm-conc-edges` (exact floor conditioning)**: conditionally on
$V_T(G_n) = \lfloor a n \rfloor$, the normalized edge count $e(G_n) / n$ converges in probability
to $a + \lambda / 2$. -/
theorem theorem_conc_edges_eq {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoInProb
      (fun n ↦ (sparseERMeasure lam n)[|
        {G : SimpleGraph (Fin n) | triangleVertexCount G = Nat.floor (a * (n : ℝ))}])
      (fun n G ↦ (edgeCount G : ℝ) / (n : ℝ)) (a + lam / 2) :=
  (cond_edge_conc_and_ldp_of_mgf hlam
    (eventually_sparseERMeasure_triangleVertexCount_eq_pos hlam ha
      (Eventually.of_forall fun n ↦
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) ha.2))
      (tendsto_floor_mul_div_self ha.1.le))
    (lemma_cond_edge_mgf_eq_floor hlam ha)).1

/-- **Repaired Corollary `cor-LDP-edges` (exact conditioning, general sequence)**: conditionally on
$V_T(G_n) = q_n$ with $q_n \le n$ and $q_n / n \to a \in (0, 1]$, the normalized edge count
$e(G_n) / n$ satisfies an LDP at speed $n$ with repaired good rate function `edgeLDPRate lam a`. -/
theorem corollary_ldp_edges_eq {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {q : ℕ → ℕ} (hq_le : ∀ᶠ n : ℕ in atTop, q n ≤ n)
    (hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 a)) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ ((sparseERMeasure lam n)[|
        {G : SimpleGraph (Fin n) | triangleVertexCount G = q n}]).map
          (fun G ↦ (edgeCount G : ℝ) / (n : ℝ)))
      (edgeLDPRate lam a) :=
  (cond_edge_conc_and_ldp_of_mgf hlam
    (eventually_sparseERMeasure_triangleVertexCount_eq_pos hlam ha hq_le hq_lim)
    (lemma_cond_edge_mgf_eq hlam ha hq_le hq_lim)).2

/-- **Repaired Corollary `cor-LDP-edges` (exact floor conditioning)**: specialization of
`corollary_ldp_edges_eq` to $q_n = \lfloor a n \rfloor$. -/
theorem corollary_ldp_edges_eq_floor {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ ((sparseERMeasure lam n)[|
        {G : SimpleGraph (Fin n) | triangleVertexCount G = Nat.floor (a * (n : ℝ))}]).map
          (fun G ↦ (edgeCount G : ℝ) / (n : ℝ)))
      (edgeLDPRate lam a) :=
  corollary_ldp_edges_eq hlam ha
    (Eventually.of_forall fun n ↦
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) ha.2))
    (tendsto_floor_mul_div_self ha.1.le)

/-- **Repaired Corollary `cor-LDP-edges` (upper-tail conditioning)**: conditionally on
$V_T(G_n) \ge a n$, the normalized edge count $e(G_n) / n$ satisfies an LDP at speed $n$ with
repaired good rate function `edgeLDPRate lam a`. -/
theorem corollary_ldp_edges_ge {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ)))
      (fun n ↦ ((sparseERMeasure lam n)[|
        {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}]).map
          (fun G ↦ (edgeCount G : ℝ) / (n : ℝ)))
      (edgeLDPRate lam a) :=
  (cond_edge_conc_and_ldp_of_mgf hlam
    (eventually_sparseERMeasure_triangleVertexCount_ge_pos hlam ha)
    (lemma_cond_edge_mgf_ge hlam ha)).2

end ConcentrationAndLDP

end Papers.arxiv_2406_17390

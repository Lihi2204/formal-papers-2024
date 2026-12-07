module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.TwoDimDecompParam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# General 2D Decomposition Formula (Theorem `theo:peigne`)

This module proves Theorem 3.1 (`theo:peigne`, `arkiv_version.tex:682–713`) of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`):

- `counterexample_theo_peigne_zero`: records the boundary discrepancy at `n = 0`, where
  `Q2D G 0 = 1` whereas the empty sum `∑ m ∈ Finset.range 0, ...` vanishes.
- `theo_peigne`: for every `G ∈ Conca` and `n ≥ 1`,
  $$Q^G_n = \sum_{m=0}^{n-1} \binom{n-1}{m} \int_0^1 G(t)\, Q^{NL(t)}_m\, Q^{NR(t)}_{n-1-m}\,
    |L(t)|^m\, |R(t)|^{n-1-m}\, dt.$$
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Auxiliary continuity, nonnegativity, and finite-sum lintegral helpers -/

private theorem continuous_coord0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) := by
  simpa [Function.comp_def] using continuous_fst.comp equivProd2D.continuous

private theorem continuous_coord1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1) := by
  simpa [Function.comp_def] using continuous_snd.comp equivProd2D.continuous

private theorem isClosed_hypograph_conca {G : ℝ → ℝ} (hG : G ∈ Conca) : IsClosed (hypograph G) := by
  have hsub := hypograph_mem_subPrism hG
  rw [mem_subPrism_iff, isSubPrism_def, isFloor_def] at hsub
  exact hsub.1.1.1.isClosed

private theorem Q_nonneg {E : Type*} [MeasureSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] (K F_emb : Set E) (m : ℕ) : 0 ≤ Q K F_emb m := by
  rw [Q_def, Measure.real]; exact ENNReal.toReal_nonneg

private theorem Q2D_nonneg (G : ℝ → ℝ) (m : ℕ) : 0 ≤ Q2D G m := by
  rw [Q2D_def, QFloor_def]; exact Q_nonneg _ _ _

private theorem leftArea_nonneg (G : ℝ → ℝ) (t : ℝ) : 0 ≤ leftArea G t := by
  rw [leftArea_def, Measure.real]; exact ENNReal.toReal_nonneg

private theorem rightArea_nonneg (G : ℝ → ℝ) (t : ℝ) : 0 ≤ rightArea G t := by
  rw [rightArea_def, Measure.real]; exact ENNReal.toReal_nonneg

private theorem lintegral_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ≥0∞} (hf : ∀ b ∈ s, Measurable (f b)) :
    ∫⁻ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    rw [lintegral_add_left (hf b (Finset.mem_insert_self b s)),
      ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))]

/-! ### Left/right sub-probabilities and joint measurability -/

private noncomputable def leftSubProb (G : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin m => volume.restrict (hypograph G)))
    {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      (∀ j : Fin m, u j ∈ leftDom G t) ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} :
          Set (EuclideanSpace ℝ (Fin 2)))) u}

private noncomputable def rightSubProb (G : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin m => volume.restrict (hypograph G)))
    {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      (∀ j : Fin m, u j ∈ rightDom G t) ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2)))) u}

private theorem measurableSet_leftDom {G : ℝ → ℝ} (hG : G ∈ Conca) (t : ℝ) :
    MeasurableSet (leftDom G t) := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ t} :=
    isClosed_le continuous_coord0 continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | (p 0 / t) * G t ≤ p 1} :=
    isClosed_le ((continuous_coord0.div_const t).mul continuous_const) continuous_coord1
  have hEq : leftDom G t = hypograph G ∩ ({p | p 0 ≤ t} ∩ {p | (p 0 / t) * G t ≤ p 1}) := by
    ext p; simp [mem_leftDom_iff]
  rw [hEq]
  exact ((isClosed_hypograph_conca hG).inter (h1.inter h2)).measurableSet

private theorem measurableSet_rightDom {G : ℝ → ℝ} (hG : G ∈ Conca) (t : ℝ) :
    MeasurableSet (rightDom G t) := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | t ≤ p 0} :=
    isClosed_le continuous_const continuous_coord0
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | ((1 - p 0) / (1 - t)) * G t ≤ p 1} :=
    isClosed_le (((continuous_const.sub continuous_coord0).div_const (1 - t)).mul continuous_const)
      continuous_coord1
  have hEq : rightDom G t =
      hypograph G ∩ ({p | t ≤ p 0} ∩ {p | ((1 - p 0) / (1 - t)) * G t ≤ p 1}) := by
    ext p; simp [mem_rightDom_iff]
  rw [hEq]
  exact ((isClosed_hypograph_conca hG).inter (h1.inter h2)).measurableSet

private theorem leftSubProb_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) :
    leftSubProb G m t = ENNReal.ofReal (Q2D (normLeft G t) m * (leftArea G t) ^ m) := by
  set S1 : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} : Set _)
  have hS1_comp : IsCompact S1 :=
    isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
  have hE_meas : MeasurableSet {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      InConvexPositionWithFloor S1 u} :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS1_comp).measurableSet
  have hL_sub : leftDom G t ⊆ hypograph G := fun p hp => (mem_leftDom_iff G t p).mp hp |>.1
  have hL_meas : MeasurableSet (leftDom G t) := measurableSet_leftDom hG t
  have hvol_lt : volume (leftDom G t) ≠ ∞ := by
    have hle : volume (leftDom G t) ≤ volume (hypograph G) := measure_mono hL_sub
    rw [volume_hypograph_eq_one hG] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hset_eq : {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      (∀ j : Fin m, u j ∈ leftDom G t) ∧ InConvexPositionWithFloor S1 u} =
      {u | InConvexPositionWithFloor S1 u} ∩ Set.pi Set.univ (fun _ : Fin m => leftDom G t) := by
    ext u; simp [and_comm]
  rw [leftSubProb, hset_eq, ← Measure.restrict_apply hE_meas,
    ← measure_pi_restrict_univ (fun _ : Fin m => volume.restrict (hypograph G)) _]
  have hrestr : (volume.restrict (hypograph G)).restrict (leftDom G t) =
      volume.restrict (leftDom G t) := by
    rw [Measure.restrict_restrict hL_meas, Set.inter_eq_left.mpr hL_sub]
  simp_rw [hrestr]
  rcases eq_or_lt_of_le (leftArea_nonneg G t) with hA0 | hApos
  · have hvol0 : volume (leftDom G t) = 0 := by
      rw [leftArea_def, Measure.real] at hA0
      exact (ENNReal.toReal_eq_zero_iff _).mp hA0.symm |>.resolve_right hvol_lt
    cases m with
    | zero =>
      have hQ0 : Q2D (normLeft G t) 0 = 1 := Q2D_zero (normLeft_mem_conca hG t)
      have huniv : {u : Fin 0 → EuclideanSpace ℝ (Fin 2) | InConvexPositionWithFloor S1 u} =
          Set.univ := by ext u; simp [inConvexPositionWithFloor_def]
      rw [huniv, hQ0, pow_zero, mul_one, ENNReal.ofReal_one]
      have hpi : Measure.pi (fun _ : Fin 0 => volume.restrict (leftDom G t)) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin 2))) =
          Set.univ.pi (fun _ => Set.univ) by simp, Measure.pi_pi]; simp
      exact hpi
    | succ m' =>
      rw [← hA0, zero_pow (Nat.succ_ne_zero m'), mul_zero, ENNReal.ofReal_zero]
      have hzero : volume.restrict (leftDom G t) = 0 := Measure.restrict_eq_zero.mpr hvol0
      have hle : Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (leftDom G t))
          {u | InConvexPositionWithFloor S1 u} ≤
          Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (leftDom G t)) Set.univ :=
        measure_mono (subset_univ _)
      have huniv0 :
          Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (leftDom G t)) Set.univ = 0 := by
        rw [show (Set.univ : Set (Fin (m' + 1) → EuclideanSpace ℝ (Fin 2))) =
          Set.univ.pi (fun _ => Set.univ) by simp, Measure.pi_pi, hzero]; simp
      exact le_antisymm (huniv0 ▸ hle) zero_le
  · have hvol_pos : volume (leftDom G t) ≠ 0 := by
      intro h0; rw [leftArea_def, Measure.real, h0, ENNReal.toReal_zero] at hApos
      exact lt_irrefl 0 hApos
    have hsmul : volume.restrict (leftDom G t) =
        volume (leftDom G t) • uniformMeasureOn (leftDom G t) := by
      rw [uniformMeasureOn_def, smul_smul, ENNReal.mul_inv_cancel hvol_pos hvol_lt, one_smul]
    simp_rw [hsmul]
    have : IsProbabilityMeasure (uniformMeasureOn (leftDom G t)) :=
      isProbabilityMeasure_uniformMeasureOn hvol_pos hvol_lt
    rw [measure_pi_const_smul (uniformMeasureOn (leftDom G t)) (volume (leftDom G t)) hvol_lt,
      smul_apply, smul_eq_mul, Fintype.card_fin]
    have hQ : Q (leftDom G t) S1 m = Q2D (normLeft G t) m := Q_leftDom_eq hG ht hApos m
    have hQ_lt : Measure.pi (fun _ : Fin m => uniformMeasureOn (leftDom G t))
        {u | InConvexPositionWithFloor S1 u} ≠ ∞ := measure_ne_top _ _
    rw [← hQ, ENNReal.ofReal_mul (Q_nonneg _ _ _), ENNReal.ofReal_pow hApos.le,
      show ENNReal.ofReal (leftArea G t) = volume (leftDom G t) by
        rw [leftArea_def, Measure.real, ENNReal.ofReal_toReal hvol_lt],
      Q_def, Measure.real, ENNReal.ofReal_toReal hQ_lt, mul_comm]

private theorem rightSubProb_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) :
    rightSubProb G m t = ENNReal.ofReal (Q2D (normRight G t) m * (rightArea G t) ^ m) := by
  set S2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} : Set _)
  have hS2_comp : IsCompact S2 :=
    isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
  have hE_meas : MeasurableSet {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      InConvexPositionWithFloor S2 u} :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS2_comp).measurableSet
  have hR_sub : rightDom G t ⊆ hypograph G := fun p hp => (mem_rightDom_iff G t p).mp hp |>.1
  have hR_meas : MeasurableSet (rightDom G t) := measurableSet_rightDom hG t
  have hvol_lt : volume (rightDom G t) ≠ ∞ := by
    have hle : volume (rightDom G t) ≤ volume (hypograph G) := measure_mono hR_sub
    rw [volume_hypograph_eq_one hG] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hset_eq : {u : Fin m → EuclideanSpace ℝ (Fin 2) |
      (∀ j : Fin m, u j ∈ rightDom G t) ∧ InConvexPositionWithFloor S2 u} =
      {u | InConvexPositionWithFloor S2 u} ∩ Set.pi Set.univ (fun _ : Fin m => rightDom G t) := by
    ext u; simp [and_comm]
  rw [rightSubProb, hset_eq, ← Measure.restrict_apply hE_meas,
    ← measure_pi_restrict_univ (fun _ : Fin m => volume.restrict (hypograph G)) _]
  have hrestr : (volume.restrict (hypograph G)).restrict (rightDom G t) =
      volume.restrict (rightDom G t) := by
    rw [Measure.restrict_restrict hR_meas, Set.inter_eq_left.mpr hR_sub]
  simp_rw [hrestr]
  rcases eq_or_lt_of_le (rightArea_nonneg G t) with hA0 | hApos
  · have hvol0 : volume (rightDom G t) = 0 := by
      rw [rightArea_def, Measure.real] at hA0
      exact (ENNReal.toReal_eq_zero_iff _).mp hA0.symm |>.resolve_right hvol_lt
    cases m with
    | zero =>
      have hQ0 : Q2D (normRight G t) 0 = 1 := Q2D_zero (normRight_mem_conca hG t)
      have huniv : {u : Fin 0 → EuclideanSpace ℝ (Fin 2) | InConvexPositionWithFloor S2 u} =
          Set.univ := by ext u; simp [inConvexPositionWithFloor_def]
      rw [huniv, hQ0, pow_zero, mul_one, ENNReal.ofReal_one]
      have hpi : Measure.pi (fun _ : Fin 0 => volume.restrict (rightDom G t)) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin 2))) =
          Set.univ.pi (fun _ => Set.univ) by simp, Measure.pi_pi]; simp
      exact hpi
    | succ m' =>
      rw [← hA0, zero_pow (Nat.succ_ne_zero m'), mul_zero, ENNReal.ofReal_zero]
      have hzero : volume.restrict (rightDom G t) = 0 := Measure.restrict_eq_zero.mpr hvol0
      have hle : Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (rightDom G t))
          {u | InConvexPositionWithFloor S2 u} ≤
          Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (rightDom G t)) Set.univ :=
        measure_mono (subset_univ _)
      have huniv0 :
          Measure.pi (fun _ : Fin (m' + 1) => volume.restrict (rightDom G t)) Set.univ = 0 := by
        rw [show (Set.univ : Set (Fin (m' + 1) → EuclideanSpace ℝ (Fin 2))) =
          Set.univ.pi (fun _ => Set.univ) by simp, Measure.pi_pi, hzero]; simp
      exact le_antisymm (huniv0 ▸ hle) zero_le
  · have hvol_pos : volume (rightDom G t) ≠ 0 := by
      intro h0; rw [rightArea_def, Measure.real, h0, ENNReal.toReal_zero] at hApos
      exact lt_irrefl 0 hApos
    have hsmul : volume.restrict (rightDom G t) =
        volume (rightDom G t) • uniformMeasureOn (rightDom G t) := by
      rw [uniformMeasureOn_def, smul_smul, ENNReal.mul_inv_cancel hvol_pos hvol_lt, one_smul]
    simp_rw [hsmul]
    have : IsProbabilityMeasure (uniformMeasureOn (rightDom G t)) :=
      isProbabilityMeasure_uniformMeasureOn hvol_pos hvol_lt
    rw [measure_pi_const_smul (uniformMeasureOn (rightDom G t)) (volume (rightDom G t)) hvol_lt,
      smul_apply, smul_eq_mul, Fintype.card_fin]
    have hQ : Q (rightDom G t) S2 m = Q2D (normRight G t) m := Q_rightDom_eq hG ht hApos m
    have hQ_lt : Measure.pi (fun _ : Fin m => uniformMeasureOn (rightDom G t))
        {u | InConvexPositionWithFloor S2 u} ≠ ∞ := measure_ne_top _ _
    rw [← hQ, ENNReal.ofReal_mul (Q_nonneg _ _ _), ENNReal.ofReal_pow hApos.le,
      show ENNReal.ofReal (rightArea G t) = volume (rightDom G t) by
        rw [rightArea_def, Measure.real, ENNReal.ofReal_toReal hvol_lt],
      Q_def, Measure.real, ENNReal.ofReal_toReal hQ_lt, mul_comm]

private theorem isClosed_joint_convexPosition_pair {G : ℝ → ℝ} (hG : G ∈ Conca) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsClosed {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
      p.1 ∈ Icc (0 : ℝ) 1 ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({q, WithLp.toLp 2 ![p.1, G p.1]} : Set (EuclideanSpace ℝ (Fin 2))))
        p.2} := by
  have hG' := hG; rw [mem_conca_iff] at hG'
  have hcont := hG'.2.1
  have hchar : ∀ (t : ℝ) (u : Fin m → EuclideanSpace ℝ (Fin 2)),
      InConvexPositionWithFloor
        (convexHull ℝ ({q, WithLp.toLp 2 ![t, G t]} : Set (EuclideanSpace ℝ (Fin 2)))) u ↔
      ∀ i : Fin m, ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∀ j : Fin m, ⟪v, u j⟫ ≤ ⟪v, u i⟫) ∧
        ⟪v, q⟫ ≤ ⟪v, u i⟫ ∧ ⟪v, WithLp.toLp 2 ![t, G t]⟫ ≤ ⟪v, u i⟫ := by
    intro t u
    rw [inConvexPositionWithFloor_def]
    refine forall_congr' fun i => ?_
    set S : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ ({q, WithLp.toLp 2 ![t, G t]} : Set _)
    have hS_comp : IsCompact S :=
      isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
    have hC_closed : IsClosed (convexHull ℝ (Set.range u ∪ S)) :=
      (isCompact_convexHull_of_isCompact
        ((isCompact_range continuous_of_discreteTopology).union hS_comp)).isClosed
    have hui : u i ∈ convexHull ℝ (Set.range u ∪ S) := subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
    rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
      (convex_convexHull ℝ _) hC_closed hui]
    constructor
    · rintro ⟨v, hv, hle⟩
      exact ⟨v, by simpa [Metric.mem_sphere] using hv,
        fun j => hle (u j) (subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩)),
        hle q (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp)))),
        hle _ (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp))))⟩
    · rintro ⟨v, hv, h1, h2, h3⟩
      refine ⟨v, by simpa [Metric.mem_sphere] using hv, fun y hy => ?_⟩
      have hhalf : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ⟪v, z⟫ ≤ ⟪v, u i⟫} := by
        intro a ha b hb s r hs hr hsr
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc s * ⟪v, a⟫ + r * ⟪v, b⟫ ≤ s * ⟪v, u i⟫ + r * ⟪v, u i⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hr)
          _ = (s + r) * ⟪v, u i⟫ := by ring
          _ = ⟪v, u i⟫ := by rw [hsr, one_mul]
      refine convexHull_min ?_ hhalf hy
      rintro z (⟨j, rfl⟩ | hz)
      · exact h1 j
      · exact convexHull_min (by rintro w (rfl | rfl); exacts [h2, h3]) hhalf hz
  have hset : {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
      p.1 ∈ Icc (0 : ℝ) 1 ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({q, WithLp.toLp 2 ![p.1, G p.1]} : Set (EuclideanSpace ℝ (Fin 2))))
        p.2} =
      {p | p.1 ∈ Icc (0 : ℝ) 1} ∩
        ⋂ i : Fin m, Prod.fst '' {w : (ℝ × (Fin m → EuclideanSpace ℝ (Fin 2))) ×
            EuclideanSpace ℝ (Fin 2) |
          w.1.1 ∈ Icc (0 : ℝ) 1 ∧
          w.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
          (∀ j : Fin m, ⟪w.2, w.1.2 j⟫ ≤ ⟪w.2, w.1.2 i⟫) ∧
          ⟪w.2, q⟫ ≤ ⟪w.2, w.1.2 i⟫ ∧
          ⟪w.2, WithLp.toLp 2 ![w.1.1, G w.1.1]⟫ ≤ ⟪w.2, w.1.2 i⟫} := by
    ext ⟨t, u⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_image]
    rw [hchar]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨ht, fun i => ?_⟩
      obtain ⟨v, hv, h1, h2, h3⟩ := h i
      exact ⟨((t, u), v), ⟨ht, hv, h1, h2, h3⟩, rfl⟩
    · rintro ⟨ht, h⟩
      refine ⟨ht, fun i => ?_⟩
      obtain ⟨⟨_, v⟩, ⟨_, hv, h1, h2, h3⟩, hEq⟩ := h i
      cases hEq
      exact ⟨v, hv, h1, h2, h3⟩
  rw [hset]
  refine (isClosed_Icc.preimage continuous_fst).inter (isClosed_iInter fun i => ?_)
  set K : Set ((ℝ × (Fin m → EuclideanSpace ℝ (Fin 2))) × EuclideanSpace ℝ (Fin 2)) :=
    {w | w.1.1 ∈ Icc (0 : ℝ) 1 ∧
      w.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ j : Fin m, ⟪w.2, w.1.2 j⟫ ≤ ⟪w.2, w.1.2 i⟫) ∧
      ⟪w.2, q⟫ ≤ ⟪w.2, w.1.2 i⟫ ∧
      ⟪w.2, WithLp.toLp 2 ![w.1.1, G w.1.1]⟫ ≤ ⟪w.2, w.1.2 i⟫}
  have hK_cl : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim
    have ht_lim : Tendsto (fun n => (seq n).1.1) atTop (𝓝 w.1.1) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
    have hu_lim : ∀ j, Tendsto (fun n => (seq n).1.2 j) atTop (𝓝 (w.1.2 j)) := fun j =>
      ((continuous_apply j).comp
        (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp hlim
    have hv_lim : Tendsto (fun n => (seq n).2) atTop (𝓝 w.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have ht_icc : w.1.1 ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun n => (hseq n).1)
    have hv_sph : w.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.isClosed_sphere.mem_of_tendsto hv_lim (Eventually.of_forall fun n => (hseq n).2.1)
    have hGt_lim : Tendsto (fun n => G (seq n).1.1) atTop (𝓝 (G w.1.1)) :=
      (hcont w.1.1 ht_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
          (Eventually.of_forall fun n => (hseq n).1))
    have hapex_lim : Tendsto (fun n => WithLp.toLp 2 ![(seq n).1.1, G (seq n).1.1]) atTop
        (𝓝 (WithLp.toLp 2 ![w.1.1, G w.1.1])) := by
      simpa [Function.comp_def] using
        equivProd2D.symm.continuous.continuousAt.tendsto.comp (ht_lim.prodMk_nhds hGt_lim)
    refine ⟨ht_icc, hv_sph, fun j => ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto (hv_lim.inner (hu_lim j)) (hv_lim.inner (hu_lim i))
        (Eventually.of_forall fun n => (hseq n).2.2.1 j)
    · exact le_of_tendsto_of_tendsto (hv_lim.inner tendsto_const_nhds) (hv_lim.inner (hu_lim i))
        (Eventually.of_forall fun n => (hseq n).2.2.2.1)
    · exact le_of_tendsto_of_tendsto (hv_lim.inner hapex_lim) (hv_lim.inner (hu_lim i))
        (Eventually.of_forall fun n => (hseq n).2.2.2.2)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hsub : ({p} : Set _) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Kᶜ := by
    rintro ⟨p', v⟩ ⟨rfl, hv⟩ hmem
    exact hp ⟨(p', v), hmem, rfl⟩
  obtain ⟨U, V, hUo, _, hpU, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      hK_cl.isOpen_compl hsub
  refine Filter.mem_of_superset (hUo.mem_nhds (hpU rfl)) ?_
  rintro p' hp' ⟨⟨p'', v⟩, hmem, rfl⟩
  exact hUV ⟨hp', hSV hmem.2.1⟩ hmem

private theorem measurable_leftSubProb_indicator {G : ℝ → ℝ} (hG : G ∈ Conca) (m : ℕ) :
    Measurable ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m)) := by
  have hG' := hG; rw [mem_conca_iff] at hG'
  have hvol := volume_hypograph_eq_one hG
  have : IsProbabilityMeasure (volume.restrict (hypograph G)) := by
    constructor; rw [Measure.restrict_apply_univ, hvol]
  set μm := Measure.pi (fun _ : Fin m => volume.restrict (hypograph G))
  set J : Set (ℝ × (Fin m → EuclideanSpace ℝ (Fin 2))) :=
    {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, p.2 j ∈ leftDom G p.1) ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![p.1, G p.1]} :
          Set (EuclideanSpace ℝ (Fin 2)))) p.2}
  have hJ_meas : MeasurableSet J := by
    have hind : Measurable ((Icc (0 : ℝ) 1).indicator G) :=
      measurable_indicator_Icc_of_continuousOn hG'.2.1
    have hD_meas : MeasurableSet (hypograph G) := (isClosed_hypograph_conca hG).measurableSet
    have hdom : MeasurableSet {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
        p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ leftDom G p.1} := by
      have hEq : {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
          p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ leftDom G p.1} =
          {p | p.1 ∈ Ioo (0 : ℝ) 1} ∩
            ⋂ j : Fin m, ({p | p.2 j ∈ hypograph G} ∩ {p | (p.2 j) 0 ≤ p.1} ∩
              {p | ((p.2 j) 0 / p.1) * (Icc (0 : ℝ) 1).indicator G p.1 ≤ (p.2 j) 1}) := by
        ext ⟨t, u⟩
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_leftDom_iff]
        constructor
        · rintro ⟨ht, h⟩
          exact ⟨ht, fun j => ⟨⟨(h j).1, (h j).2.1⟩, by
            rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht)]; exact (h j).2.2⟩⟩
        · rintro ⟨ht, h⟩
          exact ⟨ht, fun j => ⟨(h j).1.1, (h j).1.2, by
            have := (h j).2; rwa [Set.indicator_of_mem (Ioo_subset_Icc_self ht)] at this⟩⟩
      rw [hEq]
      refine (measurableSet_Ioo.preimage measurable_fst).inter (MeasurableSet.iInter fun j => ?_)
      have hcoord0 : Measurable (fun p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) => (p.2 j) 0) :=
        continuous_coord0.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      have hcoord1 : Measurable (fun p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) => (p.2 j) 1) :=
        continuous_coord1.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      exact ((hD_meas.preimage ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_le hcoord0 measurable_fst)).inter
        (measurableSet_le ((hcoord0.div measurable_fst).mul (hind.comp measurable_fst)) hcoord1)
    have hpos_meas : MeasurableSet {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
        p.1 ∈ Icc (0 : ℝ) 1 ∧
        InConvexPositionWithFloor
          (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![p.1, G p.1]} :
            Set (EuclideanSpace ℝ (Fin 2)))) p.2} :=
      (isClosed_joint_convexPosition_pair hG m (WithLp.toLp 2 ![(0 : ℝ), 0])).measurableSet
    have hJ_eq : J = {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ leftDom G p.1} ∩
        {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ InConvexPositionWithFloor
          (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![p.1, G p.1]} :
            Set (EuclideanSpace ℝ (Fin 2)))) p.2} := by
      ext ⟨t, u⟩
      simp only [J, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨ht, h1, h2⟩ => ⟨⟨ht, h1⟩, Ioo_subset_Icc_self ht, h2⟩,
        fun ⟨⟨ht, h1⟩, _, h2⟩ => ⟨ht, h1, h2⟩⟩
    rw [hJ_eq]
    exact hdom.inter hpos_meas
  have hEq : (Ioo (0 : ℝ) 1).indicator (leftSubProb G m) =
      fun t => ∫⁻ u, J.indicator 1 (t, u) ∂μm := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hpre : Prod.mk t ⁻¹' J =
          {u : Fin m → EuclideanSpace ℝ (Fin 2) |
            (∀ j : Fin m, u j ∈ leftDom G t) ∧
            InConvexPositionWithFloor
              (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} :
                Set (EuclideanSpace ℝ (Fin 2)))) u} := by
        ext u; simp only [J, Set.mem_preimage, Set.mem_ofPred_eq, ht, true_and]
      change μm _ = _
      have hpre_meas : MeasurableSet (Prod.mk t ⁻¹' J) := hJ_meas.preimage measurable_prodMk_left
      rw [← hpre, ← lintegral_indicator_one hpre_meas]
      refine lintegral_congr fun u => ?_
      by_cases h : (t, u) ∈ J <;> simp [h]
    · rw [Set.indicator_of_notMem ht]
      have hzero :
          ∀ u, J.indicator (1 : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) (t, u) = 0 := by
        intro u; have hnot : (t, u) ∉ J := fun h => ht h.1
        simp [Set.indicator_of_notMem hnot]
      simp [hzero]
  rw [hEq]
  exact (measurable_const.indicator hJ_meas).lintegral_prod_right'

private theorem measurable_rightSubProb_indicator {G : ℝ → ℝ} (hG : G ∈ Conca) (m : ℕ) :
    Measurable ((Ioo (0 : ℝ) 1).indicator (rightSubProb G m)) := by
  have hG' := hG; rw [mem_conca_iff] at hG'
  have hvol := volume_hypograph_eq_one hG
  have : IsProbabilityMeasure (volume.restrict (hypograph G)) := by
    constructor; rw [Measure.restrict_apply_univ, hvol]
  set μm := Measure.pi (fun _ : Fin m => volume.restrict (hypograph G))
  set J : Set (ℝ × (Fin m → EuclideanSpace ℝ (Fin 2))) :=
    {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, p.2 j ∈ rightDom G p.1) ∧
      InConvexPositionWithFloor
        (convexHull ℝ ({WithLp.toLp 2 ![p.1, G p.1], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2)))) p.2}
  have hJ_meas : MeasurableSet J := by
    have hind : Measurable ((Icc (0 : ℝ) 1).indicator G) :=
      measurable_indicator_Icc_of_continuousOn hG'.2.1
    have hD_meas : MeasurableSet (hypograph G) := (isClosed_hypograph_conca hG).measurableSet
    have hdom : MeasurableSet {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
        p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ rightDom G p.1} := by
      have hEq : {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
          p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ rightDom G p.1} =
          {p | p.1 ∈ Ioo (0 : ℝ) 1} ∩
            ⋂ j : Fin m, ({p | p.2 j ∈ hypograph G} ∩ {p | p.1 ≤ (p.2 j) 0} ∩
              {p | ((1 - (p.2 j) 0) / (1 - p.1)) * (Icc (0 : ℝ) 1).indicator G p.1 ≤
                (p.2 j) 1}) := by
        ext ⟨t, u⟩
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_rightDom_iff]
        constructor
        · rintro ⟨ht, h⟩
          exact ⟨ht, fun j => ⟨⟨(h j).1, (h j).2.1⟩, by
            rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht)]; exact (h j).2.2⟩⟩
        · rintro ⟨ht, h⟩
          exact ⟨ht, fun j => ⟨(h j).1.1, (h j).1.2, by
            have := (h j).2; rwa [Set.indicator_of_mem (Ioo_subset_Icc_self ht)] at this⟩⟩
      rw [hEq]
      refine (measurableSet_Ioo.preimage measurable_fst).inter (MeasurableSet.iInter fun j => ?_)
      have hcoord0 : Measurable (fun p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) => (p.2 j) 0) :=
        continuous_coord0.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      have hcoord1 : Measurable (fun p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) => (p.2 j) 1) :=
        continuous_coord1.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      exact ((hD_meas.preimage ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_le measurable_fst hcoord0)).inter
        (measurableSet_le
          (((measurable_const.sub hcoord0).div (measurable_const.sub measurable_fst)).mul
            (hind.comp measurable_fst)) hcoord1)
    have hpos_meas : MeasurableSet {p : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) |
        p.1 ∈ Icc (0 : ℝ) 1 ∧
        InConvexPositionWithFloor
          (convexHull ℝ ({WithLp.toLp 2 ![p.1, G p.1], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2)))) p.2} := by
      have hcl := isClosed_joint_convexPosition_pair hG m (WithLp.toLp 2 ![(1 : ℝ), 0])
      have hpair : ∀ t : ℝ, ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2))) =
          {WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![t, G t]} := fun t => Set.pair_comm _ _
      simp_rw [hpair]
      exact hcl.measurableSet
    have hJ_eq : J = {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ rightDom G p.1} ∩
        {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ InConvexPositionWithFloor
          (convexHull ℝ ({WithLp.toLp 2 ![p.1, G p.1], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2)))) p.2} := by
      ext ⟨t, u⟩
      simp only [J, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨ht, h1, h2⟩ => ⟨⟨ht, h1⟩, Ioo_subset_Icc_self ht, h2⟩,
        fun ⟨⟨ht, h1⟩, _, h2⟩ => ⟨ht, h1, h2⟩⟩
    rw [hJ_eq]
    exact hdom.inter hpos_meas
  have hEq : (Ioo (0 : ℝ) 1).indicator (rightSubProb G m) =
      fun t => ∫⁻ u, J.indicator 1 (t, u) ∂μm := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hpre : Prod.mk t ⁻¹' J =
          {u : Fin m → EuclideanSpace ℝ (Fin 2) |
            (∀ j : Fin m, u j ∈ rightDom G t) ∧
            InConvexPositionWithFloor
              (convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
                Set (EuclideanSpace ℝ (Fin 2)))) u} := by
        ext u; simp only [J, Set.mem_preimage, Set.mem_ofPred_eq, ht, true_and]
      change μm _ = _
      have hpre_meas : MeasurableSet (Prod.mk t ⁻¹' J) := hJ_meas.preimage measurable_prodMk_left
      rw [← hpre, ← lintegral_indicator_one hpre_meas]
      refine lintegral_congr fun u => ?_
      by_cases h : (t, u) ∈ J <;> simp [h]
    · rw [Set.indicator_of_notMem ht]
      have hzero :
          ∀ u, J.indicator (1 : ℝ × (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) (t, u) = 0 := by
        intro u; have hnot : (t, u) ∉ J := fun h => ht h.1
        simp [Set.indicator_of_notMem hnot]
      simp [hzero]
  rw [hEq]
  exact (measurable_const.indicator hJ_meas).lintegral_prod_right'

/-! ### Subset decomposition at a fixed apex `(t, G(t))` -/

private theorem apex_measure_eq_sum {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
      {u : Fin k → EuclideanSpace ℝ (Fin 2) |
        InConvexPositionWithFloor (embedFloor (by decide : 1 ≤ 2) '' floor2D)
          (Fin.cons (WithLp.toLp 2 ![t, G t]) u)} =
    ∑ m ∈ Finset.range (k + 1),
      ((Nat.choose k m : ℝ≥0∞)) * (leftSubProb G m t * rightSubProb G (k - m) t) := by
  have hvol := volume_hypograph_eq_one hG
  set μD : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (hypograph G)
  have : IsProbabilityMeasure μD := by
    constructor; rw [Measure.restrict_apply_univ, hvol]
  set μk := Measure.pi (fun _ : Fin k => μD)
  set F2 : Set (EuclideanSpace ℝ (Fin 2)) := embedFloor (by decide : 1 ≤ 2) '' floor2D
  set S1 : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} : Set _)
  set S2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} : Set _)
  set Good : Set (Fin k → EuclideanSpace ℝ (Fin 2)) :=
    {u | ∀ i : Fin k, u i ∈ hypograph G ∧ u i ∉ decompBadLines G t}
  have hGood_compl : μk Goodᶜ = 0 := by
    have hsub : Goodᶜ ⊆ ⋃ i : Fin k,
        ({u : Fin k → EuclideanSpace ℝ (Fin 2) | u i ∉ hypograph G} ∪
          {u | u i ∈ decompBadLines G t}) := by
      intro u hu
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
        not_not] at hu
      obtain ⟨i, hi⟩ := hu
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_union_null ?_ ?_)
    · have h1 : {u : Fin k → EuclideanSpace ℝ (Fin 2) | u i ∉ hypograph G} =
          Function.eval i ⁻¹' (hypograph G)ᶜ := rfl
      rw [h1, (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μD) i).measure_preimage
        (isClosed_hypograph_conca hG).measurableSet.compl.nullMeasurableSet]
      simp [μD, Measure.restrict_apply (isClosed_hypograph_conca hG).measurableSet.compl]
    · have h1 : {u : Fin k → EuclideanSpace ℝ (Fin 2) | u i ∈ decompBadLines G t} =
          Function.eval i ⁻¹' decompBadLines G t := rfl
      have hbad_μD : μD (decompBadLines G t) = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (volume_decompBadLines_eq_zero G t).le)
          zero_le
      rw [h1, (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μD) i).measure_preimage
        (NullMeasurableSet.of_null hbad_μD)]
      exact hbad_μD
  have hdisj_strict : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ leftDomStrict G t → p ∈ rightDomStrict G t → False := by
    intro p hL hR
    rw [mem_leftDomStrict_iff] at hL
    rw [mem_rightDomStrict_iff] at hR
    linarith [hL.2.2.1, hR.2.1]
  set Target : Set (Fin k → EuclideanSpace ℝ (Fin 2)) :=
    {u | InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)}
  let eL : ∀ J : Finset (Fin k), Fin J.card ≃ {i : Fin k // i ∈ J} := fun J =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let eR : ∀ J : Finset (Fin k), Fin (k - J.card) ≃ {i : Fin k // i ∉ J} := fun J => by
    have hcard : Fintype.card {i : Fin k // i ∉ J} = k - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    exact (Fintype.equivFinOfCardEq hcard).symm
  let PieceS : Finset (Fin k) → Set (Fin k → EuclideanSpace ℝ (Fin 2)) := fun J =>
    {u | (∀ i ∈ J, u i ∈ leftDomStrict G t) ∧ (∀ i ∉ J, u i ∈ rightDomStrict G t) ∧
      InConvexPositionWithFloor S1 (fun a : Fin J.card => u (eL J a).1) ∧
      InConvexPositionWithFloor S2 (fun a : Fin (k - J.card) => u (eR J a).1)}
  let Piece : Finset (Fin k) → Set (Fin k → EuclideanSpace ℝ (Fin 2)) := fun J =>
    {u | (∀ i ∈ J, u i ∈ leftDom G t) ∧ (∀ i ∉ J, u i ∈ rightDom G t) ∧
      InConvexPositionWithFloor S1 (fun a : Fin J.card => u (eL J a).1) ∧
      InConvexPositionWithFloor S2 (fun a : Fin (k - J.card) => u (eR J a).1)}
  have hTarget_ae : Target ∩ Good = (⋃ J : Finset (Fin k), PieceS J) ∩ Good := by
    ext u
    constructor
    · rintro ⟨huT, huG⟩
      refine ⟨?_, huG⟩
      have hiff := (inConvexPositionWithFloor_cons_apex_iff hG ht huG).mp huT
      rcases hiff with ⟨hsplit, hleft, hright⟩
      let : DecidablePred (fun i : Fin k => u i ∈ leftDomStrict G t) := Classical.decPred _
      let J : Finset (Fin k) := Finset.univ.filter (fun i => u i ∈ leftDomStrict G t)
      refine Set.mem_iUnion.mpr ⟨J, ?_, ?_, ?_, ?_⟩
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i hi
        exact (hsplit i).resolve_left fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      · rw [inConvexPositionWithFloor_def]
        intro a
        have hrange : Set.range (fun b : Fin J.card => u (eL J b).1) =
            {p | ∃ l : Fin k, u l ∈ leftDomStrict G t ∧ u l = p} := by
          ext p
          simp only [Set.mem_range, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨b, rfl⟩; exact ⟨(eL J b).1, (Finset.mem_filter.mp (eL J b).2).2, rfl⟩
          · rintro ⟨l, hl, rfl⟩
            exact ⟨(eL J).symm ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩, by simp⟩
        rw [hrange]
        exact hleft (eL J a).1 (Finset.mem_filter.mp (eL J a).2).2
      · rw [inConvexPositionWithFloor_def]
        intro a
        have hrange : Set.range (fun b : Fin (k - J.card) => u (eR J b).1) =
            {p | ∃ l : Fin k, u l ∈ rightDomStrict G t ∧ u l = p} := by
          ext p
          simp only [Set.mem_range, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨b, rfl⟩
            have hnotL : u (eR J b).1 ∉ leftDomStrict G t := fun h =>
              (eR J b).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact ⟨(eR J b).1, (hsplit _).resolve_left hnotL, rfl⟩
          · rintro ⟨l, hl, rfl⟩
            have hnotJ : l ∉ J := fun hJ => hdisj_strict (u l) (Finset.mem_filter.mp hJ).2 hl
            exact ⟨(eR J).symm ⟨l, hnotJ⟩, by simp⟩
        rw [hrange]
        have haR : u (eR J a).1 ∈ rightDomStrict G t :=
          (hsplit _).resolve_left fun h =>
            (eR J a).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hright (eR J a).1 haR
    · rintro ⟨huU, huG⟩
      refine ⟨?_, huG⟩
      obtain ⟨J, hL, hR, hposL, hposR⟩ := Set.mem_iUnion.mp huU
      change InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)
      rw [inConvexPositionWithFloor_cons_apex_iff hG ht huG]
      refine ⟨fun i => if hi : i ∈ J then Or.inl (hL i hi) else Or.inr (hR i hi),
        fun i hiL => ?_, fun i hiR => ?_⟩
      · have hiJ : i ∈ J := by
          by_contra hi; exact hdisj_strict (u i) hiL (hR i hi)
        have hrange : {p | ∃ l : Fin k, u l ∈ leftDomStrict G t ∧ u l = p} =
            Set.range (fun b : Fin J.card => u (eL J b).1) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨l, hl, rfl⟩
            have hlJ : l ∈ J := by by_contra h; exact hdisj_strict (u l) hl (hR l h)
            exact ⟨(eL J).symm ⟨l, hlJ⟩, by simp⟩
          · rintro ⟨b, rfl⟩; exact ⟨(eL J b).1, hL _ (eL J b).2, rfl⟩
        rw [hrange]
        rw [inConvexPositionWithFloor_def] at hposL
        simpa [S1] using hposL ((eL J).symm ⟨i, hiJ⟩)
      · have hiJ : i ∉ J := fun hi => hdisj_strict (u i) (hL i hi) hiR
        have hrange : {p | ∃ l : Fin k, u l ∈ rightDomStrict G t ∧ u l = p} =
            Set.range (fun b : Fin (k - J.card) => u (eR J b).1) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨l, hl, rfl⟩
            have hlJ : l ∉ J := fun h => hdisj_strict (u l) (hL l h) hl
            exact ⟨(eR J).symm ⟨l, hlJ⟩, by simp⟩
          · rintro ⟨b, rfl⟩; exact ⟨(eR J b).1, hR _ (eR J b).2, rfl⟩
        rw [hrange]
        rw [inConvexPositionWithFloor_def] at hposR
        simpa [S2] using hposR ((eR J).symm ⟨i, hiJ⟩)
  have hPiece_ae : ∀ J : Finset (Fin k), PieceS J ∩ Good = Piece J ∩ Good := by
    intro J
    ext u
    simp only [Set.mem_inter_iff, PieceS, Piece, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, huG⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_, h3, h4⟩, huG⟩
      · have h := h1 i hi; rw [mem_leftDomStrict_iff] at h
        rw [mem_leftDom_iff]; exact ⟨h.1, h.2.2.1.le, h.2.2.2.le⟩
      · have h := h2 i hi; rw [mem_rightDomStrict_iff] at h
        rw [mem_rightDom_iff]; exact ⟨h.1, h.2.1.le, h.2.2.2.le⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, huG⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_, h3, h4⟩, huG⟩
      · have h := h1 i hi; rw [mem_leftDom_iff] at h
        have hD := h.1; rw [mem_hypograph_iff] at hD
        have hnb := (huG i).2; simp only [mem_decompBadLines_iff, not_or] at hnb
        rw [mem_leftDomStrict_iff]
        exact ⟨h.1, lt_of_le_of_ne hD.1.1 (Ne.symm hnb.1), lt_of_le_of_ne h.2.1 hnb.2.2.1,
          lt_of_le_of_ne h.2.2 (Ne.symm hnb.2.2.2.2.1)⟩
      · have h := h2 i hi; rw [mem_rightDom_iff] at h
        have hD := h.1; rw [mem_hypograph_iff] at hD
        have hnb := (huG i).2; simp only [mem_decompBadLines_iff, not_or] at hnb
        rw [mem_rightDomStrict_iff]
        exact ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm hnb.2.2.1), lt_of_le_of_ne hD.1.2 hnb.2.1,
          lt_of_le_of_ne h.2.2 (Ne.symm hnb.2.2.2.2.2)⟩
  have hPieceS_disj : Pairwise (Function.onFun Disjoint PieceS) := by
    intro J₁ J₂ hne
    change Disjoint (PieceS J₁) (PieceS J₂)
    rw [Set.disjoint_left]
    intro u h1 h2
    apply hne
    ext i
    constructor
    · intro hi1; by_contra hi2; exact hdisj_strict (u i) (h1.1 i hi1) (h2.2.1 i hi2)
    · intro hi2; by_contra hi1; exact hdisj_strict (u i) (h2.1 i hi2) (h1.2.1 i hi1)
  have hS1_comp : IsCompact S1 :=
    isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
  have hS2_comp : IsCompact S2 :=
    isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
  have hPieceS_meas : ∀ J : Finset (Fin k), MeasurableSet (PieceS J) := by
    intro J
    have hD_cl := isClosed_hypograph_conca hG
    have hLS_meas : MeasurableSet (leftDomStrict G t) := by
      have hEq : leftDomStrict G t = hypograph G ∩
          ({p | 0 < p 0} ∩ {p | p 0 < t} ∩ {p | (p 0 / t) * G t < p 1}) := by
        ext p; simp [mem_leftDomStrict_iff]; tauto
      rw [hEq]
      exact hD_cl.measurableSet.inter
        (((isOpen_lt continuous_const continuous_coord0).measurableSet.inter
          (isOpen_lt continuous_coord0 continuous_const).measurableSet).inter
          (isOpen_lt ((continuous_coord0.div_const t).mul continuous_const)
            continuous_coord1).measurableSet)
    have hRS_meas : MeasurableSet (rightDomStrict G t) := by
      have hEq : rightDomStrict G t = hypograph G ∩
          ({p | t < p 0} ∩ {p | p 0 < 1} ∩ {p | ((1 - p 0) / (1 - t)) * G t < p 1}) := by
        ext p; simp [mem_rightDomStrict_iff]; tauto
      rw [hEq]
      exact hD_cl.measurableSet.inter
        (((isOpen_lt continuous_const continuous_coord0).measurableSet.inter
          (isOpen_lt continuous_coord0 continuous_const).measurableSet).inter
          (isOpen_lt (((continuous_const.sub continuous_coord0).div_const (1 - t)).mul
            continuous_const) continuous_coord1).measurableSet)
    have h1 : MeasurableSet {u : Fin k → EuclideanSpace ℝ (Fin 2) |
        ∀ i ∈ J, u i ∈ leftDomStrict G t} := by
      rw [show {u : Fin k → EuclideanSpace ℝ (Fin 2) | ∀ i ∈ J, u i ∈ leftDomStrict G t} =
          ⋂ i ∈ J, Function.eval i ⁻¹' leftDomStrict G t by ext u; simp]
      exact MeasurableSet.biInter J.countable_toSet fun i _ =>
        hLS_meas.preimage (measurable_pi_apply i)
    have h2 : MeasurableSet {u : Fin k → EuclideanSpace ℝ (Fin 2) |
        ∀ i ∉ J, u i ∈ rightDomStrict G t} := by
      rw [show {u : Fin k → EuclideanSpace ℝ (Fin 2) | ∀ i ∉ J, u i ∈ rightDomStrict G t} =
          ⋂ i : Fin k, ⋂ (_ : i ∉ J), Function.eval i ⁻¹' rightDomStrict G t by ext u; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        hRS_meas.preimage (measurable_pi_apply i)
    have h3 : MeasurableSet {u : Fin k → EuclideanSpace ℝ (Fin 2) |
        InConvexPositionWithFloor S1 (fun a : Fin J.card => u (eL J a).1)} :=
      (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS1_comp).measurableSet.preimage
        (Measurable.of_eval fun a => measurable_pi_apply (eL J a).1)
    have h4 : MeasurableSet {u : Fin k → EuclideanSpace ℝ (Fin 2) |
        InConvexPositionWithFloor S2 (fun a : Fin (k - J.card) => u (eR J a).1)} :=
      (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS2_comp).measurableSet.preimage
        (Measurable.of_eval fun a => measurable_pi_apply (eR J a).1)
    exact h1.inter (h2.inter (h3.inter h4))
  have hPiece_val : ∀ J : Finset (Fin k),
      μk (Piece J) = leftSubProb G J.card t * rightSubProb G (k - J.card) t := by
    intro J
    set eSplit := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin k => EuclideanSpace ℝ (Fin 2)) (· ∈ J)
    have hmpS := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k => μD) (· ∈ J)
    set mL := MeasurableEquiv.piCongrLeft
      (fun _ : {i : Fin k // i ∈ J} => EuclideanSpace ℝ (Fin 2)) (eL J)
    set mR := MeasurableEquiv.piCongrLeft
      (fun _ : {i : Fin k // i ∉ J} => EuclideanSpace ℝ (Fin 2)) (eR J)
    have hmpL := measurePreserving_piCongrLeft (fun _ : {i : Fin k // i ∈ J} => μD) (eL J)
    have hmpR := measurePreserving_piCongrLeft (fun _ : {i : Fin k // i ∉ J} => μD) (eR J)
    set EL' : Set (Fin J.card → EuclideanSpace ℝ (Fin 2)) :=
      {v | (∀ a, v a ∈ leftDom G t) ∧ InConvexPositionWithFloor S1 v}
    set ER' : Set (Fin (k - J.card) → EuclideanSpace ℝ (Fin 2)) :=
      {v | (∀ a, v a ∈ rightDom G t) ∧ InConvexPositionWithFloor S2 v}
    have hEL'_meas : MeasurableSet EL' := by
      have ha : MeasurableSet {v : Fin J.card → EuclideanSpace ℝ (Fin 2) |
          ∀ a, v a ∈ leftDom G t} := by
        rw [show {v : Fin J.card → EuclideanSpace ℝ (Fin 2) | ∀ a, v a ∈ leftDom G t} =
            ⋂ a, Function.eval a ⁻¹' leftDom G t by ext v; simp]
        exact MeasurableSet.iInter fun a =>
          (measurableSet_leftDom hG t).preimage (measurable_pi_apply a)
      exact ha.inter (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS1_comp).measurableSet
    have hER'_meas : MeasurableSet ER' := by
      have ha : MeasurableSet {v : Fin (k - J.card) → EuclideanSpace ℝ (Fin 2) |
          ∀ a, v a ∈ rightDom G t} := by
        rw [show {v : Fin (k - J.card) → EuclideanSpace ℝ (Fin 2) | ∀ a, v a ∈ rightDom G t} =
            ⋂ a, Function.eval a ⁻¹' rightDom G t by ext v; simp]
        exact MeasurableSet.iInter fun a =>
          (measurableSet_rightDom hG t).preimage (measurable_pi_apply a)
      exact ha.inter (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hS2_comp).measurableSet
    set EL : Set ({i : Fin k // i ∈ J} → EuclideanSpace ℝ (Fin 2)) := mL.symm ⁻¹' EL'
    set ER : Set ({i : Fin k // i ∉ J} → EuclideanSpace ℝ (Fin 2)) := mR.symm ⁻¹' ER'
    have hEL_meas : MeasurableSet EL := mL.symm.measurable hEL'_meas
    have hER_meas : MeasurableSet ER := mR.symm.measurable hER'_meas
    have hpre : Piece J = eSplit ⁻¹' (EL ×ˢ ER) := by
      ext u
      simp only [Piece, Set.mem_preimage, Set.mem_prod, EL, ER, EL', ER', Set.mem_ofPred_eq]
      have hmL : ∀ a, mL.symm (eSplit u).1 a = u (eL J a).1 := fun _ => rfl
      have hmR : ∀ a, mR.symm (eSplit u).2 a = u (eR J a).1 := fun _ => rfl
      have hfunL : mL.symm (eSplit u).1 = fun a => u (eL J a).1 := funext hmL
      have hfunR : mR.symm (eSplit u).2 = fun a => u (eR J a).1 := funext hmR
      rw [hfunL, hfunR]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨fun a => h1 _ (eL J a).2, h3⟩, fun a => h2 _ (eR J a).2, h4⟩
      · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_, h3, h4⟩
        · simpa using h1 ((eL J).symm ⟨i, hi⟩)
        · simpa using h2 ((eR J).symm ⟨i, hi⟩)
    rw [hpre, hmpS.measure_preimage (hEL_meas.prod hER_meas).nullMeasurableSet, Measure.prod_prod]
    congr 1
    · have h1 := hmpL.measure_preimage hEL_meas.nullMeasurableSet
      have h2 : mL ⁻¹' EL = EL' := by ext v; simp [EL]
      rw [h2] at h1
      change _ = (Measure.pi fun _ => μD) EL'
      convert h1.symm
    · have h1 := hmpR.measure_preimage hER_meas.nullMeasurableSet
      have h2 : mR ⁻¹' ER = ER' := by ext v; simp [ER]
      rw [h2] at h1
      change _ = (Measure.pi fun _ => μD) ER'
      convert h1.symm
  have hmeas_eq_inter : ∀ A : Set (Fin k → EuclideanSpace ℝ (Fin 2)), μk A = μk (A ∩ Good) := by
    intro A
    have hdiff : μk (A \ (A ∩ Good)) = 0 :=
      measure_mono_null (fun u hu => fun hG => hu.2 ⟨hu.1, hG⟩) hGood_compl
    exact (measure_eq_measure_of_null_sdiff Set.inter_subset_left hdiff).symm
  rw [hmeas_eq_inter Target, hTarget_ae, ← hmeas_eq_inter (⋃ J, PieceS J),
    measure_iUnion hPieceS_disj hPieceS_meas, tsum_fintype]
  have hterm : ∀ J : Finset (Fin k),
      μk (PieceS J) = leftSubProb G J.card t * rightSubProb G (k - J.card) t := fun J => by
    rw [hmeas_eq_inter (PieceS J), hPiece_ae J, ← hmeas_eq_inter (Piece J), hPiece_val J]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (k + 1)) (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ J)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcongr : ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.card = m),
      leftSubProb G J.card t * rightSubProb G (k - J.card) t =
      ∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.card = m),
        leftSubProb G m t * rightSubProb G (k - m) t :=
    Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun J : Finset (Fin k) => J.card = m)).card =
      Nat.choose k m := by
    have hEq : Finset.univ.filter (fun J : Finset (Fin k) => J.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin k)) := by
      ext J; simp [Finset.mem_powersetCard]
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-! ### Main Theorems (Section 3.1, `arkiv_version.tex:682–713`) -/

/-- Boundary counterexample for Theorem `theo:peigne` (`arkiv_version.tex:682–685`):
the statement claims Equation (15) for all `n ≥ 0`, but at `n = 0` the left-hand side is
`Q2D G 0 = 1` whereas the empty sum `∑ m ∈ Finset.range 0, ...` equals `0 ≠ 1`. -/
theorem counterexample_theo_peigne_zero {G : ℝ → ℝ} (hG : G ∈ Conca) :
    Q2D G 0 ≠ ∑ m ∈ Finset.range 0, ((Nat.choose (0 - 1) m : ℝ)) *
      ∫ t in (0 : ℝ)..1, G t * Q2D (normLeft G t) m * Q2D (normRight G t) (0 - 1 - m) *
        (leftArea G t) ^ m * (rightArea G t) ^ (0 - 1 - m) := by
  rw [Q2D_zero hG, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Theorem `theo:peigne` (`arkiv_version.tex:682–713`, repaired for `n ≥ 1`):
general 2D recursive decomposition formula for `Q^G_n`. -/
theorem theo_peigne {G : ℝ → ℝ} (hG : G ∈ Conca) {n : ℕ} (hn : 1 ≤ n) :
    Q2D G n = ∑ m ∈ Finset.range n, ((Nat.choose (n - 1) m : ℝ)) *
      ∫ t in (0 : ℝ)..1, G t * Q2D (normLeft G t) m * Q2D (normRight G t) (n - 1 - m) *
        (leftArea G t) ^ m * (rightArea G t) ^ (n - 1 - m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Q2D_succ_eq_lintegral_apex hG k]
  have hG' := hG; rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, hnonneg, _⟩
  have hvol := volume_hypograph_eq_one hG
  have : IsProbabilityMeasure (volume.restrict (hypograph G)) := by
    constructor; rw [Measure.restrict_apply_univ, hvol]
  have hcongr_apex : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) *
        (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
          {u : Fin k → EuclideanSpace ℝ (Fin 2) |
            InConvexPositionWithFloor (embedFloor (by decide : 1 ≤ 2) '' floor2D)
              (Fin.cons (WithLp.toLp 2 ![t, G t]) u)} =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∑ m ∈ Finset.range (k + 1),
        ((Nat.choose k m : ℝ≥0∞)) *
          (ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [apex_measure_eq_sum hG ht k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hcongr_apex]
  have hind_G : Measurable (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t)) :=
    ENNReal.measurable_ofReal.comp (measurable_indicator_Icc_of_continuousOn hcont)
  have hswap : ∫⁻ t in Ioo (0 : ℝ) 1, ∑ m ∈ Finset.range (k + 1),
        ((Nat.choose k m : ℝ≥0∞)) *
          (ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t)) =
      ∑ m ∈ Finset.range (k + 1), ((Nat.choose k m : ℝ≥0∞)) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t) := by
    have hEq_ind : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∑ m ∈ Finset.range (k + 1), ((Nat.choose k m : ℝ≥0∞)) *
          (ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t))) =
        ∑ m ∈ Finset.range (k + 1), ((Nat.choose k m : ℝ≥0∞)) *
          (ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t) *
            ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m) t *
              (Ioo (0 : ℝ) 1).indicator (rightSubProb G (k - m)) t)) := by
      intro t ht
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht), Set.indicator_of_mem ht,
        Set.indicator_of_mem ht]
    have hmeas_prod : ∀ m : ℕ, Measurable (fun t =>
        ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t) *
          ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m) t *
            (Ioo (0 : ℝ) 1).indicator (rightSubProb G (k - m)) t)) := fun m =>
      hind_G.mul ((measurable_leftSubProb_indicator hG m).mul
        (measurable_rightSubProb_indicator hG (k - m)))
    have hmeas_term : ∀ m ∈ Finset.range (k + 1), Measurable (fun t =>
        ((Nat.choose k m : ℝ≥0∞)) *
          (ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t) *
            ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m) t *
              (Ioo (0 : ℝ) 1).indicator (rightSubProb G (k - m)) t))) := fun m _ =>
      measurable_const.mul (hmeas_prod m)
    rw [setLIntegral_congr_fun measurableSet_Ioo hEq_ind,
      lintegral_sum_finset (Finset.range (k + 1)) hmeas_term]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lintegral_const_mul _ (hmeas_prod m)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht), Set.indicator_of_mem ht,
      Set.indicator_of_mem ht]
  rw [hswap]
  have hterm_eq : ∀ m ∈ Finset.range (k + 1),
      ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1,
          G t * Q2D (normLeft G t) m * Q2D (normRight G t) (k - m) *
            (leftArea G t) ^ m * (rightArea G t) ^ (k - m)) := by
    intro m _
    set f : ℝ → ℝ := fun t =>
      G t * Q2D (normLeft G t) m * Q2D (normRight G t) (k - m) *
        (leftArea G t) ^ m * (rightArea G t) ^ (k - m)
    have hf_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t := fun t ht =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnonneg t (Ioo_subset_Icc_self ht))
        (Q2D_nonneg _ _)) (Q2D_nonneg _ _)) (pow_nonneg (leftArea_nonneg G t) m))
        (pow_nonneg (rightArea_nonneg G t) (k - m))
    have hf_ofReal : ∀ t ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t) =
          ENNReal.ofReal (f t) := by
      intro t ht
      rw [leftSubProb_eq hG ht m, rightSubProb_eq hG ht (k - m)]
      have h1 : 0 ≤ Q2D (normLeft G t) m * (leftArea G t) ^ m :=
        mul_nonneg (Q2D_nonneg _ _) (pow_nonneg (leftArea_nonneg G t) m)
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (hnonneg t (Ioo_subset_Icc_self ht))]
      congr 1; simp only [f]; ring
    have hf_le : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ G t := by
      intro t ht
      rw [Real.norm_of_nonneg (hf_nn t ht)]
      have hL_le1 : leftSubProb G m t ≤ 1 := by
        calc leftSubProb G m t ≤
              Measure.pi (fun _ : Fin m => volume.restrict (hypograph G)) Set.univ :=
              measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have hR_le1 : rightSubProb G (k - m) t ≤ 1 := by
        calc rightSubProb G (k - m) t ≤
              Measure.pi (fun _ : Fin (k - m) => volume.restrict (hypograph G)) Set.univ :=
              measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have hprod_le1 : ENNReal.ofReal (f t) ≤ ENNReal.ofReal (G t) := by
        rw [← hf_ofReal t ht]
        calc ENNReal.ofReal (G t) * (leftSubProb G m t * rightSubProb G (k - m) t)
            ≤ ENNReal.ofReal (G t) * (1 * 1) :=
              mul_le_mul_right (mul_le_mul' hL_le1 hR_le1) _
          _ = ENNReal.ofReal (G t) := by simp
      exact (ENNReal.ofReal_le_ofReal_iff (hnonneg t (Ioo_subset_Icc_self ht))).mp hprod_le1
    have hf_aestrongly : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hmeas_en : Measurable (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t) *
          ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m) t *
            (Ioo (0 : ℝ) 1).indicator (rightSubProb G (k - m)) t)) :=
        hind_G.mul ((measurable_leftSubProb_indicator hG m).mul
          (measurable_rightSubProb_indicator hG (k - m)))
      have hmeas_real : Measurable (fun t => (ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G t) *
          ((Ioo (0 : ℝ) 1).indicator (leftSubProb G m) t *
            (Ioo (0 : ℝ) 1).indicator (rightSubProb G (k - m)) t)).toReal) :=
        ENNReal.measurable_toReal.comp hmeas_en
      refine hmeas_real.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht), Set.indicator_of_mem ht,
        Set.indicator_of_mem ht, hf_ofReal t ht, ENNReal.toReal_ofReal (hf_nn t ht)]
    have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono' hf_aestrongly
        (ae_restrict_of_forall_mem measurableSet_Ioo hf_le)
    rw [setLIntegral_congr_fun measurableSet_Ioo hf_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [Finset.sum_congr rfl fun m hm => by rw [hterm_eq m hm]]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    congr 1
    refine ENNReal.toReal_ofReal ?_
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnonneg t (Ioo_subset_Icc_self ht))
        (Q2D_nonneg _ _)) (Q2D_nonneg _ _)) (pow_nonneg (leftArea_nonneg G t) m))
        (pow_nonneg (rightArea_nonneg G t) (k - m))
  · intro m _
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

end

end Papers.arxiv_2411_08456

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# 2D Hypographs, Left/Right Sub-domains, and Normalized Top Functions

This module provides the analytic foundations for Section 3.1 of Marckert and Morin
(`arXiv:2411.08456v1`, lines 646–679):

- Volume and `SubPrism` membership of `hypograph G` for `G ∈ Conca`, together with the base cases
  `Q2D G 0 = 1` and `Q2D G 1 = 1`.
- The left and right sub-domains `leftDom G t` (`L(t)`) and `rightDom G t` (`R(t)`), their areas
  `leftArea G t` and `rightArea G t`, explicit integral formulas, and
  `|L(t)| + |R(t)| = 1 - G(t)/2`.
- The normalized top functions `normLeft G t` (`NL(t)`) and `normRight G t` (`NR(t)`) and their
  membership in `Conca`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Measure-preserving identification of `ℝ^2` with `ℝ × ℝ` -/

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
noncomputable def equivProd2D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p 0, p 1)
      invFun := fun p => WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun p => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        ext <;> rfl
      map_add' := fun x y => by
        ext <;> rfl
      map_smul' := fun c x => by
        ext <;> rfl }

@[simp]
theorem equivProd2D_apply (p : EuclideanSpace ℝ (Fin 2)) :
    equivProd2D p = (p 0, p 1) := by rfl

@[simp]
theorem equivProd2D_symm_apply (p : ℝ × ℝ) :
    equivProd2D.symm p = WithLp.toLp 2 ![p.1, p.2] := by rfl

/-- `equivProd2D` preserves 2D Lebesgue measure. -/
theorem volume_preserving_equivProd2D :
    MeasurePreserving equivProd2D volume volume := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hcomp := h2.comp h1
  have hfun : (fun p : EuclideanSpace ℝ (Fin 2) => (p 0, p 1)) = equivProd2D := by
    funext p; rfl
  rw [← hfun]
  exact hcomp

theorem volume_preserving_equivProd2D_symm :
    MeasurePreserving equivProd2D.symm volume volume :=
  volume_preserving_equivProd2D.symm equivProd2D.toHomeomorph.toMeasurableEquiv

private theorem isClosed_region {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  have h0 : Tendsto (fun n => u n 0) atTop (𝓝 (x 0)) :=
    (continuous_fst.comp equivProd2D.continuous).continuousAt.tendsto.comp hlim
  have h1 : Tendsto (fun n => u n 1) atTop (𝓝 (x 1)) :=
    (continuous_snd.comp equivProd2D.continuous).continuousAt.tendsto.comp hlim
  have hx0 : x 0 ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto h0 (Eventually.of_forall fun n => (hu n).1)
  have h0_in : Tendsto (fun n => u n 0) atTop (𝓝[Icc a b] (x 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (Eventually.of_forall fun n => (hu n).1)
  have hfu : Tendsto (fun n => f (u n 0)) atTop (𝓝 (f (x 0))) := (hf (x 0) hx0).tendsto.comp h0_in
  have hgu : Tendsto (fun n => g (u n 0)) atTop (𝓝 (g (x 0))) := (hg (x 0) hx0).tendsto.comp h0_in
  exact ⟨hx0, le_of_tendsto_of_tendsto hfu h1 (Eventually.of_forall fun n => (hu n).2.1),
    le_of_tendsto_of_tendsto h1 hgu (Eventually.of_forall fun n => (hu n).2.2)⟩

private theorem volume_region_eq_integral {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)} =
      ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc a b ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)}
  set T : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a b ∧ f q.1 ≤ q.2 ∧ q.2 ≤ g q.1}
  have hS : S = equivProd2D ⁻¹' T := by ext p; simp [S, T]
  have hT_eq : T = equivProd2D.symm ⁻¹' S := by ext q; simp [S, T]
  have hT_meas : MeasurableSet T := by
    rw [hT_eq]
    exact ((isClosed_region hf hg).preimage equivProd2D.symm.continuous).measurableSet
  rw [hS, volume_preserving_equivProd2D.measure_preimage hT_meas.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply hT_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Icc a b).indicator (fun x => ENNReal.ofReal (g x - f x)) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · have hpre : Prod.mk x ⁻¹' T = Icc (f x) (g x) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Icc, T, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [Set.indicator_of_mem hx, hpre, Real.volume_Icc]
    · have hpre : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, T, Set.mem_ofPred_eq]
        exact fun h => hx h.1
      rw [Set.indicator_of_notMem hx, hpre, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x => g x - f x) (Icc a b) volume :=
    (hg.sub hf).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.mpr (hfg x hx))]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

private theorem embedFloor2D_zero (z : EuclideanSpace ℝ (Fin 1)) :
    embedFloor (by decide : 1 ≤ 2) z 0 = z 0 := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
    (initCoords_embedFloor (by decide : 1 ≤ 2) z)
  rwa [initCoords_apply] at h

private theorem embedFloor2D_one (z : EuclideanSpace ℝ (Fin 1)) :
    embedFloor (by decide : 1 ≤ 2) z 1 = 0 := by
  simpa [lastCoord_apply] using lastCoord_embedFloor (by decide : 1 ≤ 2) z

private theorem integral_id_eq (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 :=
  integral_id

/-! ### Basic properties of `G ∈ Conca` and `hypograph G` -/

/-- For `G ∈ Conca` and `t ∈ (0, 1)`, `G t > 0`. -/
theorem pos_of_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < G t := by
  rw [mem_conca_iff] at hG
  rcases hG with ⟨hconc, _, hnonneg, hint⟩
  have hGt_nn : 0 ≤ G t := hnonneg t (Ioo_subset_Icc_self ht)
  by_contra hle
  have hGt0 : G t = 0 := le_antisymm (not_lt.mp hle) hGt_nn
  have hzero : ∀ x ∈ Ioo (0 : ℝ) 1, G x = 0 := by
    intro x hx
    have hGx_nn : 0 ≤ G x := hnonneg x (Ioo_subset_Icc_self hx)
    rcases lt_trichotomy x t with hxt | rfl | htx
    · set a : ℝ := (1 - t) / (1 - x)
      set b : ℝ := (t - x) / (1 - x)
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) h1x.le
      have hb : 0 ≤ b := div_nonneg (by linarith) h1x.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
      have hcomb : a • x + b • (1 : ℝ) = t := by
        simp only [smul_eq_mul, a, b]; field_simp; ring
      have hineq := hconc.2 (Ioo_subset_Icc_self hx) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
        ha hb hab
      rw [hcomb, hGt0] at hineq
      have hG1 : 0 ≤ G 1 := hnonneg 1 ⟨zero_le_one, le_rfl⟩
      have ha_pos : 0 < a := div_pos (by linarith [ht.2]) h1x
      have hprod : a * G x ≤ 0 := by
        simp only [smul_eq_mul] at hineq
        nlinarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hprod ha_pos) hGx_nn
    · exact hGt0
    · set a : ℝ := (x - t) / x
      set b : ℝ := t / x
      have hx0 : 0 < x := hx.1
      have ha : 0 ≤ a := div_nonneg (by linarith) hx0.le
      have hb : 0 ≤ b := div_nonneg ht.1.le hx0.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
      have hcomb : a • (0 : ℝ) + b • x = t := by
        simp only [smul_eq_mul, a, b]; field_simp; ring
      have hineq := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (Ioo_subset_Icc_self hx)
        ha hb hab
      rw [hcomb, hGt0] at hineq
      have hG0 : 0 ≤ G 0 := hnonneg 0 ⟨le_rfl, zero_le_one⟩
      have hb_pos : 0 < b := div_pos ht.1 hx0
      have hprod : b * G x ≤ 0 := by
        simp only [smul_eq_mul] at hineq
        nlinarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hprod hb_pos) hGx_nn
  have hint0 : ∫ x in (0 : ℝ)..1, G x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  linarith

/-- Concavity lower bound on `[0, t]`: `(x / t) * G t ≤ G x`. -/
theorem linear_le_of_mem_conca_left {G : ℝ → ℝ} (hG : G ∈ Conca) {t x : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) t) :
    (x / t) * G t ≤ G x := by
  rw [mem_conca_iff] at hG
  rcases hG with ⟨hconc, _, hnonneg, _⟩
  set a : ℝ := 1 - x / t
  set b : ℝ := x / t
  have ha : 0 ≤ a := by
    have : x / t ≤ 1 := (div_le_one ht.1).mpr hx.2
    linarith
  have hb : 0 ≤ b := div_nonneg hx.1 ht.1.le
  have hab : a + b = 1 := by simp [a, b]
  have hcomb : a • (0 : ℝ) + b • t = x := by
    simp only [smul_eq_mul, a, b]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp; ring
  have hineq := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (Ioo_subset_Icc_self ht)
    ha hb hab
  rw [hcomb] at hineq
  have hG0 : 0 ≤ G 0 := hnonneg 0 ⟨le_rfl, zero_le_one⟩
  simp only [smul_eq_mul] at hineq
  nlinarith

/-- Concavity lower bound on `[t, 1]`: `((1 - x) / (1 - t)) * G t ≤ G x`. -/
theorem linear_le_of_mem_conca_right {G : ℝ → ℝ} (hG : G ∈ Conca) {t x : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc t 1) :
    ((1 - x) / (1 - t)) * G t ≤ G x := by
  rw [mem_conca_iff] at hG
  rcases hG with ⟨hconc, _, hnonneg, _⟩
  have h1t : 0 < 1 - t := by linarith [ht.2]
  set a : ℝ := (1 - x) / (1 - t)
  set b : ℝ := (x - t) / (1 - t)
  have ha : 0 ≤ a := div_nonneg (by linarith [hx.2]) h1t.le
  have hb : 0 ≤ b := div_nonneg (by linarith [hx.1]) h1t.le
  have hab : a + b = 1 := by
    simp only [a, b]
    have hne : 1 - t ≠ 0 := h1t.ne'
    field_simp; ring
  have hcomb : a • t + b • (1 : ℝ) = x := by
    simp only [smul_eq_mul, a, b]
    have hne : 1 - t ≠ 0 := h1t.ne'
    field_simp; ring
  have hineq := hconc.2 (Ioo_subset_Icc_self ht) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    ha hb hab
  rw [hcomb] at hineq
  have hG1 : 0 ≤ G 1 := hnonneg 1 ⟨zero_le_one, le_rfl⟩
  simp only [smul_eq_mul] at hineq
  nlinarith

/-- For any `G ∈ Conca` and `x ∈ [0, 1]`, `G x ≤ 2` (so `D_G ⊆ [0, 1] × [0, 2]`). -/
theorem le_two_of_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G x ≤ 2 := by
  have hG' := hG
  rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, _, hint⟩
  have hioo : ∀ t ∈ Ioo (0 : ℝ) 1, G t ≤ 2 := by
    intro t ht
    have h1 : IntervalIntegrable G volume 0 t :=
      (hcont.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have h2 : IntervalIntegrable G volume t 1 :=
      (hcont.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le
    have hsplit : (∫ u in (0 : ℝ)..t, G u) + ∫ u in t..1, G u = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals h1 h2, hint]
    have hL : t * G t / 2 ≤ ∫ u in (0 : ℝ)..t, G u := by
      have hlin : ∫ u in (0 : ℝ)..t, (u / t) * G t = t * G t / 2 := by
        have hmul : (fun u => (u / t) * G t) = fun u => (G t / t) * u := by funext u; ring
        rw [hmul, intervalIntegral.integral_const_mul, integral_id_eq]
        have ht0 : t ≠ 0 := ht.1.ne'
        field_simp; ring
      rw [← hlin]
      refine intervalIntegral.integral_mono_on ht.1.le ?_ h1 fun u hu =>
        linear_le_of_mem_conca_left hG ht hu
      exact Continuous.intervalIntegrable (by fun_prop) 0 t
    have hR : (1 - t) * G t / 2 ≤ ∫ u in t..1, G u := by
      have hlin : ∫ u in t..1, ((1 - u) / (1 - t)) * G t = (1 - t) * G t / 2 := by
        have hmul : (fun u => ((1 - u) / (1 - t)) * G t) = fun u => (G t / (1 - t)) * (1 - u) := by
          funext u; ring
        rw [hmul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) t 1),
          intervalIntegral.integral_const, integral_id_eq]
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        simp only [smul_eq_mul, mul_one]
        field_simp; ring
      rw [← hlin]
      refine intervalIntegral.integral_mono_on ht.2.le ?_ h2 fun u hu =>
        linear_le_of_mem_conca_right hG ht hu
      exact Continuous.intervalIntegrable (by fun_prop) t 1
    linarith
  have hcl : x ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hx
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hlim : Tendsto (fun n => G (u n)) atTop (𝓝 (G x)) :=
    (hcont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hioo (u n) (hu_mem n))

/-- For any `G ∈ Conca`, the hypograph `D_G` has 2D Lebesgue measure `1`. -/
theorem volume_hypograph_eq_one {G : ℝ → ℝ} (hG : G ∈ Conca) :
    volume (hypograph G) = 1 := by
  rw [mem_conca_iff] at hG
  rcases hG with ⟨_, hcont, hnonneg, hint⟩
  have hvol := volume_region_eq_integral (a := 0) (b := 1) zero_le_one
    continuousOn_const hcont hnonneg
  have hEq : hypograph G =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ p 1 ∧ p 1 ≤ G (p 0)} := by
    ext p; exact mem_hypograph_iff G p
  rw [hEq, hvol]
  simp [hint]

/-- The embedded 2D floor `[0, 1] × {0}` equals `convexHull ℝ {(0, 0), (1, 0)}`. -/
theorem embedFloor_floor2D_eq_convexHull :
    embedFloor (by decide : 1 ≤ 2) '' floor2D =
      convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_floor2D_iff] at hz
    refine ⟨z 0, hz, ?_⟩
    ext i
    fin_cases i
    · change (1 - z 0) * 0 + z 0 * 1 = embedFloor (by decide : 1 ≤ 2) z 0
      rw [embedFloor2D_zero]; ring
    · change (1 - z 0) * 0 + z 0 * 0 = embedFloor (by decide : 1 ≤ 2) z 1
      rw [embedFloor2D_one]; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨WithLp.toLp 2 ![t], ?_, ?_⟩
    · rw [mem_floor2D_iff]; exact ht
    · ext i
      fin_cases i
      · change embedFloor (by decide : 1 ≤ 2) (WithLp.toLp 2 ![t]) 0 = (1 - t) * 0 + t * 1
        rw [embedFloor2D_zero]; simp
      · change embedFloor (by decide : 1 ≤ 2) (WithLp.toLp 2 ![t]) 1 = (1 - t) * 0 + t * 0
        rw [embedFloor2D_one]; ring

/-- For any `G ∈ Conca`, the hypograph `D_G` belongs to `SubPrism floor2D`. -/
theorem hypograph_mem_subPrism {G : ℝ → ℝ} (hG : G ∈ Conca) :
    hypograph G ∈ SubPrism (d := 2) (by decide) floor2D := by
  have hG' := hG
  rw [mem_conca_iff] at hG'
  rcases hG' with ⟨hconc, hcont, hnonneg, _⟩
  rw [mem_subPrism_iff, isSubPrism_def, isFloor_def]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, 2, by norm_num, ?_⟩, volume_hypograph_eq_one hG⟩
  · have hclosed : IsClosed (hypograph G) := by
      have hEq : hypograph G =
          {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ p 1 ∧ p 1 ≤ G (p 0)} := by
        ext p; exact mem_hypograph_iff G p
      rw [hEq]
      exact isClosed_region continuousOn_const hcont
    have hbox : IsCompact (equivProd2D.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)) :=
      (isCompact_Icc.prod isCompact_Icc).image equivProd2D.symm.continuous
    refine hbox.of_isClosed_subset hclosed fun p hp => ?_
    rw [mem_hypograph_iff] at hp
    refine ⟨(p 0, p 1), ⟨hp.1, hp.2.1, hp.2.2.trans (le_two_of_mem_conca hG hp.1)⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  · intro p hp q hq a b ha hb hab
    rw [mem_hypograph_iff] at hp hq ⊢
    refine ⟨(convex_Icc (0 : ℝ) 1) hp.1 hq.1 ha hb hab, ?_, ?_⟩
    · have : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
      rw [this]; nlinarith [hp.2.1, hq.2.1]
    · have h0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
      have h1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
      rw [h0, h1]
      have hc := hconc.2 hp.1 hq.1 ha hb hab
      simp only [smul_eq_mul] at hc
      nlinarith [hp.2.2, hq.2.2]
  · intro p hp
    rw [mem_hypograph_iff] at hp
    rw [lastCoord_apply]
    exact hp.2.1
  · ext p
    simp only [Set.mem_ofPred_eq, mem_hypograph_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨hx, _, _⟩, hlast⟩
      refine ⟨WithLp.toLp 2 ![p 0], (mem_floor2D_iff _).mpr hx, ?_⟩
      ext i
      fin_cases i
      · change embedFloor (by decide : 1 ≤ 2) (WithLp.toLp 2 ![p 0]) 0 = p 0
        rw [embedFloor2D_zero]; rfl
      · change embedFloor (by decide : 1 ≤ 2) (WithLp.toLp 2 ![p 0]) 1 = p 1
        rw [embedFloor2D_one]
        rw [lastCoord_apply] at hlast
        exact hlast.symm
    · rintro ⟨z, hz, rfl⟩
      rw [mem_floor2D_iff] at hz
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [embedFloor2D_zero]; exact hz
      · rw [embedFloor2D_one]
      · rw [embedFloor2D_zero, embedFloor2D_one]; exact hnonneg (z 0) hz
      · rw [lastCoord_apply]; exact embedFloor2D_one z
  · intro p hp
    rw [mem_hypograph_iff] at hp
    exact ⟨by simpa [mem_floor2D_iff, initCoords_apply] using hp.1,
      by simpa [lastCoord_apply] using hp.2.2.trans (le_two_of_mem_conca hG hp.1)⟩

/-- Base case `n = 0`: `Q2D G 0 = 1` for every `G ∈ Conca`. -/
theorem Q2D_zero {G : ℝ → ℝ} (hG : G ∈ Conca) : Q2D G 0 = 1 := by
  have hvol := volume_hypograph_eq_one hG
  rw [Q2D_def, QFloor_def]
  exact Q_zero (by rw [hvol]; exact one_ne_zero) (by rw [hvol]; exact ENNReal.one_ne_top)

/-- Base case `n = 1`: `Q2D G 1 = 1` for every `G ∈ Conca`. -/
theorem Q2D_one {G : ℝ → ℝ} (hG : G ∈ Conca) : Q2D G 1 = 1 := by
  have hvol := volume_hypograph_eq_one hG
  have hprob : IsProbabilityMeasure (uniformMeasureOn (hypograph G)) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [hvol]; exact one_ne_zero)
      (by rw [hvol]; exact ENNReal.one_ne_top)
  rw [Q2D_def, QFloor_def, Q_def, Measure.real]
  set μ := Measure.pi (fun _ : Fin 1 => uniformMeasureOn (hypograph G))
  set E : Set (Fin 1 → EuclideanSpace ℝ (Fin 2)) :=
    {u | InConvexPositionWithFloor (embedFloor (by decide : 1 ≤ 2) '' floor2D) u}
  have hsub : Set.pi Set.univ (fun _ : Fin 1 => hypograph G) ⊆ E := by
    intro u hu
    rw [Set.mem_ofPred_eq, inConvexPositionWithFloor_def]
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hu0 : u 0 ∈ hypograph G := hu 0 trivial
    rw [mem_hypograph_iff] at hu0
    have hF_comp : IsCompact (embedFloor (by decide : 1 ≤ 2) '' floor2D) := by
      rw [embedFloor_floor2D_eq_convexHull]
      exact isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
    have hC_closed : IsClosed
        (convexHull ℝ (Set.range u ∪ embedFloor (by decide : 1 ≤ 2) '' floor2D)) :=
      (isCompact_convexHull_of_isCompact
        ((isCompact_range continuous_of_discreteTopology).union hF_comp)).isClosed
    have hmem : u 0 ∈ convexHull ℝ (Set.range u ∪ embedFloor (by decide : 1 ≤ 2) '' floor2D) :=
      subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩)
    rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
      (convex_convexHull ℝ _) hC_closed hmem]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hv_norm : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two]
    have hinner : ∀ p : EuclideanSpace ℝ (Fin 2), ⟪v, p⟫ = p 1 := by
      intro p
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct, Fin.sum_univ_two]
    refine ⟨v, hv_norm, fun y hy => ?_⟩
    have hhalf : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ⟪v, z⟫ ≤ ⟪v, u 0⟫} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, hinner] at ha hb ⊢
      have : (s • a + t • b) 1 = s * a 1 + t * b 1 := rfl
      rw [this]
      nlinarith
    exact convexHull_min (by
      rintro z (⟨j, rfl⟩ | ⟨w, _, rfl⟩)
      · rw [Fin.eq_zero j]; exact le_rfl (a := ⟪v, u 0⟫)
      · simp only [Set.mem_ofPred_eq, hinner, embedFloor2D_one]; exact hu0.2.1) hhalf hy
  have hpi_one : μ (Set.pi Set.univ (fun _ : Fin 1 => hypograph G)) = 1 := by
    simp [μ, Measure.pi_pi, hvol]
  have hle : μ E ≤ 1 := by
    calc μ E ≤ μ Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hge : 1 ≤ μ E := hpi_one ▸ measure_mono hsub
  rw [le_antisymm hle hge]
  simp

/-! ### Left and right sub-domains `L(t)` and `R(t)` and their areas -/

/-- The left sub-domain `L(t)` above the segment `[(0, 0), (t, G(t))]` (`arkiv_version.tex:664`). -/
def leftDom (G : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ hypograph G | p 0 ≤ t ∧ (p 0 / t) * G t ≤ p 1}

@[simp]
theorem mem_leftDom_iff (G : ℝ → ℝ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ leftDom G t ↔ p ∈ hypograph G ∧ p 0 ≤ t ∧ (p 0 / t) * G t ≤ p 1 := by rfl

/-- The right sub-domain `R(t)` above the segment `[(t, G(t)), (1, 0)]`
(`arkiv_version.tex:662`, repairing the typo `G(1) - G(t)` on line 665). -/
def rightDom (G : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ hypograph G | t ≤ p 0 ∧ ((1 - p 0) / (1 - t)) * G t ≤ p 1}

@[simp]
theorem mem_rightDom_iff (G : ℝ → ℝ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rightDom G t ↔ p ∈ hypograph G ∧ t ≤ p 0 ∧ ((1 - p 0) / (1 - t)) * G t ≤ p 1 := by rfl

/-- The 2D area `|L(t)|` of the left sub-domain `L(t)`. -/
noncomputable def leftArea (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  volume.real (leftDom G t)

theorem leftArea_def (G : ℝ → ℝ) (t : ℝ) :
    leftArea G t = volume.real (leftDom G t) := by rfl

/-- The 2D area `|R(t)|` of the right sub-domain `R(t)`. -/
noncomputable def rightArea (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  volume.real (rightDom G t)

theorem rightArea_def (G : ℝ → ℝ) (t : ℝ) :
    rightArea G t = volume.real (rightDom G t) := by rfl

/-- Explicit integral formula `|L(t)| = ∫_0^t G(x) dx - t G(t) / 2`. -/
theorem leftArea_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftArea G t = (∫ x in (0 : ℝ)..t, G x) - t * G t / 2 := by
  have hG' := hG
  rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, hnonneg, _⟩
  have hEq : leftDom G t = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (0 : ℝ) t ∧ (p 0 / t) * G t ≤ p 1 ∧ p 1 ≤ G (p 0)} := by
    ext p
    simp only [mem_leftDom_iff, mem_hypograph_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h0, _⟩, _, hle⟩, hxt, hlin⟩
      exact ⟨⟨h0, hxt⟩, hlin, hle⟩
    · rintro ⟨⟨h0, hxt⟩, hlin, hle⟩
      have hGt : 0 ≤ G t := hnonneg t (Ioo_subset_Icc_self ht)
      have h0p : 0 ≤ (p 0 / t) * G t := mul_nonneg (div_nonneg h0 ht.1.le) hGt
      exact ⟨⟨⟨h0, hxt.trans ht.2.le⟩, h0p.trans hlin, hle⟩, hxt, hlin⟩
  have hvol : volume (leftDom G t) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..t, (G x - (x / t) * G t)) := by
    rw [hEq]
    exact volume_region_eq_integral ht.1.le (by fun_prop)
      (hcont.mono (Icc_subset_Icc le_rfl ht.2.le))
      (fun x hx => linear_le_of_mem_conca_left hG ht hx)
  have hG_int : IntervalIntegrable G volume 0 t :=
    (hcont.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hlin_int : IntervalIntegrable (fun x => (x / t) * G t) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hlin : ∫ x in (0 : ℝ)..t, (x / t) * G t = t * G t / 2 := by
    have hmul : (fun x => (x / t) * G t) = fun x => (G t / t) * x := by funext x; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_id_eq]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp; ring
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..t, (G x - (x / t) * G t) :=
    intervalIntegral.integral_nonneg ht.1.le fun x hx =>
      sub_nonneg.mpr (linear_le_of_mem_conca_left hG ht hx)
  rw [leftArea_def, Measure.real, hvol, ENNReal.toReal_ofReal hnn,
    intervalIntegral.integral_sub hG_int hlin_int, hlin]

/-- Explicit integral formula `|R(t)| = ∫_t^1 G(x) dx - (1 - t) G(t) / 2`. -/
theorem rightArea_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rightArea G t = (∫ x in t..1, G x) - (1 - t) * G t / 2 := by
  have hG' := hG
  rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, hnonneg, _⟩
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hEq : rightDom G t = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc t 1 ∧ ((1 - p 0) / (1 - t)) * G t ≤ p 1 ∧ p 1 ≤ G (p 0)} := by
    ext p
    simp only [mem_rightDom_iff, mem_hypograph_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, _, hle⟩, htx, hlin⟩
      exact ⟨⟨htx, h1⟩, hlin, hle⟩
    · rintro ⟨⟨htx, h1⟩, hlin, hle⟩
      have hGt : 0 ≤ G t := hnonneg t (Ioo_subset_Icc_self ht)
      have h0p : 0 ≤ ((1 - p 0) / (1 - t)) * G t :=
        mul_nonneg (div_nonneg (by linarith) h1t.le) hGt
      exact ⟨⟨⟨ht.1.le.trans htx, h1⟩, h0p.trans hlin, hle⟩, htx, hlin⟩
  have hvol : volume (rightDom G t) =
      ENNReal.ofReal (∫ x in t..1, (G x - ((1 - x) / (1 - t)) * G t)) := by
    rw [hEq]
    exact volume_region_eq_integral ht.2.le (by fun_prop)
      (hcont.mono (Icc_subset_Icc ht.1.le le_rfl))
      (fun x hx => linear_le_of_mem_conca_right hG ht hx)
  have hG_int : IntervalIntegrable G volume t 1 :=
    (hcont.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hlin_int : IntervalIntegrable (fun x => ((1 - x) / (1 - t)) * G t) volume t 1 :=
    Continuous.intervalIntegrable (by fun_prop) t 1
  have hlin : ∫ x in t..1, ((1 - x) / (1 - t)) * G t = (1 - t) * G t / 2 := by
    have hmul : (fun x => ((1 - x) / (1 - t)) * G t) = fun x => (G t / (1 - t)) * (1 - x) := by
      funext x; ring
    rw [hmul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) t 1),
      intervalIntegral.integral_const, integral_id_eq]
    have hne : 1 - t ≠ 0 := h1t.ne'
    simp only [smul_eq_mul, mul_one]
    field_simp; ring
  have hnn : 0 ≤ ∫ x in t..1, (G x - ((1 - x) / (1 - t)) * G t) :=
    intervalIntegral.integral_nonneg ht.2.le fun x hx =>
      sub_nonneg.mpr (linear_le_of_mem_conca_right hG ht hx)
  rw [rightArea_def, Measure.real, hvol, ENNReal.toReal_ofReal hnn,
    intervalIntegral.integral_sub hG_int hlin_int, hlin]

/-- Area identity `|L(t)| + |R(t)| = 1 - G(t)/2` (`arkiv_version.tex:668`). -/
theorem leftArea_add_rightArea {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftArea G t + rightArea G t = 1 - G t / 2 := by
  have hG' := hG
  rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, _, hint⟩
  rw [leftArea_eq hG ht, rightArea_eq hG ht]
  have h1 : IntervalIntegrable G volume 0 t :=
    (hcont.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have h2 : IntervalIntegrable G volume t 1 :=
    (hcont.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hsplit : (∫ x in (0 : ℝ)..t, G x) + ∫ x in t..1, G x = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2, hint]
  linarith

/-! ### Normalized top functions `normLeft` (`NL(t)`) and `normRight` (`NR(t)`) -/

/-- The normalized top function `NL(t)` of the left sub-domain `L(t)`
(`arkiv_version.tex:677`), defaulting to the constant function `1 ∈ Conca` when `|L(t)| = 0`. -/
noncomputable def normLeft (G : ℝ → ℝ) (t u : ℝ) : ℝ :=
  if 0 < leftArea G t ∧ t ∈ Ioo (0 : ℝ) 1 then
    (t / leftArea G t) * (G (t * u) - u * G t)
  else 1

theorem normLeft_def (G : ℝ → ℝ) (t u : ℝ) :
    normLeft G t u =
      if 0 < leftArea G t ∧ t ∈ Ioo (0 : ℝ) 1 then
        (t / leftArea G t) * (G (t * u) - u * G t)
      else 1 := by rfl

/-- The normalized top function `NR(t)` of the right sub-domain `R(t)`
(`arkiv_version.tex:678`), defaulting to the constant function `1 ∈ Conca` when `|R(t)| = 0`. -/
noncomputable def normRight (G : ℝ → ℝ) (t u : ℝ) : ℝ :=
  if 0 < rightArea G t ∧ t ∈ Ioo (0 : ℝ) 1 then
    ((1 - t) / rightArea G t) * (G (t + (1 - t) * u) - (1 - u) * G t)
  else 1

theorem normRight_def (G : ℝ → ℝ) (t u : ℝ) :
    normRight G t u =
      if 0 < rightArea G t ∧ t ∈ Ioo (0 : ℝ) 1 then
        ((1 - t) / rightArea G t) * (G (t + (1 - t) * u) - (1 - u) * G t)
      else 1 := by rfl

private theorem const_one_mem_conca : (fun _ : ℝ => (1 : ℝ)) ∈ Conca := by
  rw [mem_conca_iff]
  refine ⟨concaveOn_const 1 (convex_Icc 0 1), continuousOn_const, fun _ _ => zero_le_one, ?_⟩
  simp

/-- For any `G ∈ Conca` and any `t : ℝ`, `normLeft G t ∈ Conca`. -/
theorem normLeft_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) (t : ℝ) :
    normLeft G t ∈ Conca := by
  by_cases hcond : 0 < leftArea G t ∧ t ∈ Ioo (0 : ℝ) 1
  · rcases hcond with ⟨hL, ht⟩
    have hfun : normLeft G t = fun u => (t / leftArea G t) * (G (t * u) - u * G t) := by
      funext u
      rw [normLeft_def, ite_eq_left_iff]
      intro h; exact (h ⟨hL, ht⟩).elim
    rw [hfun]
    have hG' := hG
    rw [mem_conca_iff] at hG'
    rcases hG' with ⟨hconc, hcont, _, _⟩
    rw [mem_conca_iff]
    have hscale : 0 < t / leftArea G t := div_pos ht.1 hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      have htx : t * x ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1.le hx.1, by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
      have hty : t * y ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1.le hy.1, by nlinarith [ht.1, ht.2, hy.1, hy.2]⟩
      have hc := hconc.2 htx hty ha hb hab
      simp only [smul_eq_mul] at hc ⊢
      have harg : t * (a * x + b * y) = a * (t * x) + b * (t * y) := by ring
      rw [harg]
      have hlin : (a * x + b * y) * G t = a * (x * G t) + b * (y * G t) := by ring
      rw [hlin]
      nlinarith
    · have hcomp : ContinuousOn (fun u => G (t * u)) (Icc (0 : ℝ) 1) :=
        hcont.comp (continuous_const.mul continuous_id).continuousOn fun u hu =>
          ⟨mul_nonneg ht.1.le hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩
      exact continuousOn_const.mul (hcomp.sub (continuousOn_id.mul continuousOn_const))
    · intro u hu
      have htu : t * u ∈ Icc (0 : ℝ) t := ⟨mul_nonneg ht.1.le hu.1, by nlinarith [ht.1, hu.2]⟩
      have hle := linear_le_of_mem_conca_left hG ht htu
      have ht0 : t ≠ 0 := ht.1.ne'
      have hsimp : (t * u / t) * G t = u * G t := by field_simp
      rw [hsimp] at hle
      exact mul_nonneg hscale.le (sub_nonneg.mpr hle)
    · rw [intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun u => G (t * u)) volume 0 1 := by
        have hcomp : ContinuousOn (fun u => G (t * u)) (Icc (0 : ℝ) 1) :=
          hcont.comp (continuous_const.mul continuous_id).continuousOn fun u hu =>
            ⟨mul_nonneg ht.1.le hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩
        exact hcomp.intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun u => u * G t) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [intervalIntegral.integral_sub hint1 hint2]
      have hsub1 : ∫ u in (0 : ℝ)..1, G (t * u) = t⁻¹ * ∫ x in (0 : ℝ)..t, G x := by
        simpa [mul_zero, mul_one, smul_eq_mul] using
          intervalIntegral.integral_comp_mul_left G (a := (0 : ℝ)) (b := 1) ht.1.ne'
      have hsub2 : ∫ u in (0 : ℝ)..1, u * G t = G t / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id_eq]
        ring
      rw [hsub1, hsub2]
      have hArea := leftArea_eq hG ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hL0 : leftArea G t ≠ 0 := hL.ne'
      field_simp
      linarith
  · have hfun : normLeft G t = fun _ => 1 := by
      funext u
      rw [normLeft_def, ite_eq_right_iff]
      intro h; exact (hcond h).elim
    rw [hfun]
    exact const_one_mem_conca

/-- For any `G ∈ Conca` and any `t : ℝ`, `normRight G t ∈ Conca`. -/
theorem normRight_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) (t : ℝ) :
    normRight G t ∈ Conca := by
  by_cases hcond : 0 < rightArea G t ∧ t ∈ Ioo (0 : ℝ) 1
  · rcases hcond with ⟨hR, ht⟩
    have hfun : normRight G t =
        fun u => ((1 - t) / rightArea G t) * (G (t + (1 - t) * u) - (1 - u) * G t) := by
      funext u
      rw [normRight_def, ite_eq_left_iff]
      intro h; exact (h ⟨hR, ht⟩).elim
    rw [hfun]
    have hG' := hG
    rw [mem_conca_iff] at hG'
    rcases hG' with ⟨hconc, hcont, _, _⟩
    rw [mem_conca_iff]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hscale : 0 < (1 - t) / rightArea G t := div_pos h1t hR
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      have htx : t + (1 - t) * x ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, h1t, hx.1], by nlinarith [h1t, hx.2]⟩
      have hty : t + (1 - t) * y ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, h1t, hy.1], by nlinarith [h1t, hy.2]⟩
      have hc := hconc.2 htx hty ha hb hab
      simp only [smul_eq_mul] at hc ⊢
      have harg : t + (1 - t) * (a * x + b * y) =
          a * (t + (1 - t) * x) + b * (t + (1 - t) * y) := by
        calc t + (1 - t) * (a * x + b * y)
            = (a + b) * t + (1 - t) * (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (t + (1 - t) * x) + b * (t + (1 - t) * y) := by ring
      rw [harg]
      have hlin : (1 - (a * x + b * y)) * G t = a * ((1 - x) * G t) + b * ((1 - y) * G t) := by
        calc (1 - (a * x + b * y)) * G t
            = ((a + b) - (a * x + b * y)) * G t := by rw [hab]
          _ = a * ((1 - x) * G t) + b * ((1 - y) * G t) := by ring
      rw [hlin]
      nlinarith
    · have hcomp : ContinuousOn (fun u => G (t + (1 - t) * u)) (Icc (0 : ℝ) 1) :=
        hcont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun u hu => ⟨by nlinarith [ht.1, h1t, hu.1], by nlinarith [h1t, hu.2]⟩
      exact continuousOn_const.mul
        (hcomp.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
    · intro u hu
      have htu : t + (1 - t) * u ∈ Icc t 1 :=
        ⟨by nlinarith [h1t, hu.1], by nlinarith [h1t, hu.2]⟩
      have hle := linear_le_of_mem_conca_right hG ht htu
      have hne : 1 - t ≠ 0 := h1t.ne'
      have hsimp : ((1 - (t + (1 - t) * u)) / (1 - t)) * G t = (1 - u) * G t := by
        field_simp; ring
      rw [hsimp] at hle
      exact mul_nonneg hscale.le (sub_nonneg.mpr hle)
    · rw [intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun u => G (t + (1 - t) * u)) volume 0 1 := by
        have hcomp : ContinuousOn (fun u => G (t + (1 - t) * u)) (Icc (0 : ℝ) 1) :=
          hcont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
            fun u hu => ⟨by nlinarith [ht.1, h1t, hu.1], by nlinarith [h1t, hu.2]⟩
        exact hcomp.intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun u => (1 - u) * G t) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [intervalIntegral.integral_sub hint1 hint2]
      have hsub1 : ∫ u in (0 : ℝ)..1, G (t + (1 - t) * u) = (1 - t)⁻¹ * ∫ x in t..1, G x := by
        have h1 : ∫ u in (0 : ℝ)..1, G (t + (1 - t) * u) =
            (1 - t)⁻¹ * ∫ y in (0 : ℝ)..(1 - t), G (t + y) := by
          simpa [mul_zero, mul_one, smul_eq_mul] using
            intervalIntegral.integral_comp_mul_left (fun y => G (t + y))
              (a := (0 : ℝ)) (b := 1) h1t.ne'
        have h2 : ∫ y in (0 : ℝ)..(1 - t), G (t + y) = ∫ x in t..1, G x := by
          have := intervalIntegral.integral_comp_add_left G (a := (0 : ℝ)) (b := 1 - t) t
          simp only [add_zero, add_sub_cancel] at this
          exact this
        rw [h1, h2]
      have hsub2 : ∫ u in (0 : ℝ)..1, (1 - u) * G t = G t / 2 := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
          intervalIntegral.integral_const, integral_id_eq]
        simp only [smul_eq_mul, mul_one]
        ring
      rw [hsub1, hsub2]
      have hArea := rightArea_eq hG ht
      have hne : 1 - t ≠ 0 := h1t.ne'
      have hR0 : rightArea G t ≠ 0 := hR.ne'
      field_simp
      linarith
  · have hfun : normRight G t = fun _ => 1 := by
      funext u
      rw [normRight_def, ite_eq_right_iff]
      intro h; exact (hcond h).elim
    rw [hfun]
    exact const_one_mem_conca

end

end Papers.arxiv_2411_08456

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

public import Papers.arxiv_2411_08456.TwoDimDecompBase

/-!
# Affine Normalization and 2D Geometric Decomposition at an Apex

This module proves the two core geometric ingredients for Theorem `theo:peigne` (Section 3.1 of
Marckert and Morin, `arXiv:2411.08456v1`, lines 676–698):

- `Q_leftDom_eq` and `Q_rightDom_eq`: affine invariance identities expressing the convex-position
  probabilities in `leftDom G t` and `rightDom G t` (relative to the segments `S_1` and `S_2`) as
  `Q2D (normLeft G t) m` and `Q2D (normRight G t) m`.
- `inConvexPositionWithFloor_cons_apex_iff`: exact geometric equivalence characterizing when `k`
  points in `hypograph G \ decompBadLines G t` are in convex position together with the floor
  `[0, 1] × {0}` and apex `(t, G(t))`, in terms of independent left and right sub-problems.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Affine normalization of `L(t)` and `R(t)` -/

private noncomputable def affineLeft (G : ℝ → ℝ) (t : ℝ) (hL : 0 < leftArea G t)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toAffineEquiv
    { toFun := fun p =>
        WithLp.toLp 2 ![p 0 / t, (t / leftArea G t) * (p 1 - (p 0 / t) * G t)]
      invFun := fun q =>
        WithLp.toLp 2 ![t * q 0, (leftArea G t / t) * q 1 + q 0 * G t]
      left_inv := fun p => by
        have ht0 : t ≠ 0 := ht.1.ne'
        have hL0 : leftArea G t ≠ 0 := hL.ne'
        ext i
        fin_cases i
        · change t * (p 0 / t) = p 0
          exact mul_div_cancel₀ _ ht0
        · change (leftArea G t / t) * ((t / leftArea G t) * (p 1 - (p 0 / t) * G t)) +
              (p 0 / t) * G t = p 1
          field_simp; ring
      right_inv := fun q => by
        have ht0 : t ≠ 0 := ht.1.ne'
        have hL0 : leftArea G t ≠ 0 := hL.ne'
        ext i
        fin_cases i
        · change (t * q 0) / t = q 0
          exact mul_div_cancel_left₀ _ ht0
        · change (t / leftArea G t) *
              (((leftArea G t / t) * q 1 + q 0 * G t) - ((t * q 0) / t) * G t) = q 1
          field_simp; ring
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }

private noncomputable def affineRight (G : ℝ → ℝ) (t : ℝ) (hR : 0 < rightArea G t)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p =>
        WithLp.toLp 2 ![p 0 / (1 - t), ((1 - t) / rightArea G t) * (p 1 + (p 0 / (1 - t)) * G t)]
      invFun := fun q =>
        WithLp.toLp 2 ![(1 - t) * q 0, (rightArea G t / (1 - t)) * q 1 - q 0 * G t]
      left_inv := fun p => by
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        have hR0 : rightArea G t ≠ 0 := hR.ne'
        ext i
        fin_cases i
        · change (1 - t) * (p 0 / (1 - t)) = p 0
          exact mul_div_cancel₀ _ h1t
        · change (rightArea G t / (1 - t)) *
              (((1 - t) / rightArea G t) * (p 1 + (p 0 / (1 - t)) * G t)) -
              (p 0 / (1 - t)) * G t = p 1
          field_simp; ring
      right_inv := fun q => by
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        have hR0 : rightArea G t ≠ 0 := hR.ne'
        ext i
        fin_cases i
        · change ((1 - t) * q 0) / (1 - t) = q 0
          exact mul_div_cancel_left₀ _ h1t
        · change ((1 - t) / rightArea G t) *
              (((rightArea G t / (1 - t)) * q 1 - q 0 * G t) +
                (((1 - t) * q 0) / (1 - t)) * G t) = q 1
          field_simp; ring
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  (AffineEquiv.vaddConst ℝ (WithLp.toLp 2 ![-t, -G t])).trans L.toAffineEquiv

/-- Affine invariance identity for the left sub-domain `L(t)`:
`Q (leftDom G t) S_1 m = Q2D (normLeft G t) m`. -/
theorem Q_leftDom_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < leftArea G t) (m : ℕ) :
    Q (leftDom G t)
      (convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} :
        Set (EuclideanSpace ℝ (Fin 2)))) m = Q2D (normLeft G t) m := by
  let Φ := affineLeft G t hL ht
  have hvol_lt : volume (leftDom G t) ≠ ∞ := by
    have hle : volume (leftDom G t) ≤ volume (hypograph G) :=
      measure_mono fun p hp => (mem_leftDom_iff G t p).mp hp |>.1
    rw [volume_hypograph_eq_one hG] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hvol_pos : volume (leftDom G t) ≠ 0 := by
    intro h0
    rw [leftArea_def, Measure.real, h0, ENNReal.toReal_zero] at hL
    exact lt_irrefl 0 hL
  have hΦ_apply : ∀ p : EuclideanSpace ℝ (Fin 2),
      Φ p = WithLp.toLp 2 ![p 0 / t, (t / leftArea G t) * (p 1 - (p 0 / t) * G t)] := fun _ => rfl
  have himg_dom : Φ '' leftDom G t = hypograph (normLeft G t) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_leftDom_iff] at hp
      rcases hp with ⟨hpD, hpt, hlin⟩
      rw [mem_hypograph_iff] at hpD ⊢
      rw [hΦ_apply]
      have ht0 : t ≠ 0 := ht.1.ne'
      have hscale : 0 < t / leftArea G t := div_pos ht.1 hL
      refine ⟨⟨div_nonneg hpD.1.1 ht.1.le, (div_le_one ht.1).mpr hpt⟩,
        mul_nonneg hscale.le (sub_nonneg.mpr hlin), ?_⟩
      change (t / leftArea G t) * (p 1 - (p 0 / t) * G t) ≤ normLeft G t (p 0 / t)
      rw [normLeft_def, ite_eq_left_iff.mpr (fun h => (h ⟨hL, ht⟩).elim),
        mul_div_cancel₀ _ ht0]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpD.2.2 _) hscale.le
    · intro hq
      rw [mem_hypograph_iff] at hq
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      have ht0 : t ≠ 0 := ht.1.ne'
      have hL0 : leftArea G t ≠ 0 := hL.ne'
      have hG_nn : 0 ≤ G t := by
        have hG' := hG; rw [mem_conca_iff] at hG'
        exact hG'.2.2.1 t (Ioo_subset_Icc_self ht)
      have hq_le : q 1 ≤ (t / leftArea G t) * (G (t * q 0) - q 0 * G t) := by
        simpa [normLeft_def, hL, ht] using hq.2.2
      rw [mem_leftDom_iff, mem_hypograph_iff]
      have hcoord0 : (Φ.symm q) 0 = t * q 0 := rfl
      have hcoord1 : (Φ.symm q) 1 = (leftArea G t / t) * q 1 + q 0 * G t := rfl
      rw [hcoord0, hcoord1]
      have hq1_bound : (leftArea G t / t) * q 1 ≤ G (t * q 0) - q 0 * G t := by
        have := mul_le_mul_of_nonneg_left hq_le (div_nonneg hL.le ht.1.le)
        have hsimp : (leftArea G t / t) * ((t / leftArea G t) * (G (t * q 0) - q 0 * G t)) =
            G (t * q 0) - q 0 * G t := by field_simp
        linarith
      refine ⟨⟨⟨mul_nonneg ht.1.le hq.1.1, by nlinarith [ht.1, ht.2, hq.1.1, hq.1.2]⟩,
        by nlinarith [div_nonneg hL.le ht.1.le, hq.2.1, hq.1.1, hG_nn],
        by linarith⟩, by nlinarith [ht.1, hq.1.2], ?_⟩
      have hsimp : (t * q 0 / t) * G t = q 0 * G t := by field_simp
      rw [hsimp]
      nlinarith [div_nonneg hL.le ht.1.le, hq.2.1]
  have himg_floor : Φ '' convexHull ℝ
      ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} :
        Set (EuclideanSpace ℝ (Fin 2))) =
      embedFloor (by decide : 1 ≤ 2) '' floor2D := by
    change Φ.toAffineMap '' _ = _
    rw [Φ.toAffineMap.image_convexHull, embedFloor_floor2D_eq_convexHull]
    congr 1
    rw [Set.image_pair]
    congr 1
    · ext i; fin_cases i <;> simp [Φ, affineLeft]
    · congr 1
      have ht0 : t ≠ 0 := ht.1.ne'
      ext i
      fin_cases i
      · simp [Φ, affineLeft, ht0]
      · simp [Φ, affineLeft, ht0]
  rw [Q2D_def, QFloor_def, ← himg_dom, ← himg_floor]
  exact (Q_image_affineEquiv Φ hvol_pos hvol_lt).symm

/-- Affine invariance identity for the right sub-domain `R(t)`:
`Q (rightDom G t) S_2 m = Q2D (normRight G t) m`. -/
theorem Q_rightDom_eq {G : ℝ → ℝ} (hG : G ∈ Conca) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hR : 0 < rightArea G t) (m : ℕ) :
    Q (rightDom G t)
      (convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
        Set (EuclideanSpace ℝ (Fin 2)))) m = Q2D (normRight G t) m := by
  let Φ := affineRight G t hR ht
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h1t_ne : 1 - t ≠ 0 := h1t.ne'
  have hvol_lt : volume (rightDom G t) ≠ ∞ := by
    have hle : volume (rightDom G t) ≤ volume (hypograph G) :=
      measure_mono fun p hp => (mem_rightDom_iff G t p).mp hp |>.1
    rw [volume_hypograph_eq_one hG] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hvol_pos : volume (rightDom G t) ≠ 0 := by
    intro h0
    rw [rightArea_def, Measure.real, h0, ENNReal.toReal_zero] at hR
    exact lt_irrefl 0 hR
  have hΦ_apply : ∀ p : EuclideanSpace ℝ (Fin 2),
      Φ p = WithLp.toLp 2 ![(p 0 - t) / (1 - t),
        ((1 - t) / rightArea G t) * (p 1 - ((1 - p 0) / (1 - t)) * G t)] := by
    intro p
    ext i
    fin_cases i
    · change (p 0 + (-t)) / (1 - t) = (p 0 - t) / (1 - t)
      ring
    · change ((1 - t) / rightArea G t) * ((p 1 + (-G t)) + ((p 0 + (-t)) / (1 - t)) * G t) =
        ((1 - t) / rightArea G t) * (p 1 - ((1 - p 0) / (1 - t)) * G t)
      field_simp; ring
  have hΦ_symm : ∀ q : EuclideanSpace ℝ (Fin 2),
      Φ.symm q = WithLp.toLp 2 ![t + (1 - t) * q 0,
        (rightArea G t / (1 - t)) * q 1 + (1 - q 0) * G t] := by
    intro q
    apply Φ.injective
    rw [Φ.apply_symm_apply, hΦ_apply]
    have hR0 : rightArea G t ≠ 0 := hR.ne'
    ext i
    fin_cases i
    · change q 0 = ((t + (1 - t) * q 0) - t) / (1 - t)
      field_simp; ring
    · change q 1 = ((1 - t) / rightArea G t) *
        (((rightArea G t / (1 - t)) * q 1 + (1 - q 0) * G t) -
          ((1 - (t + (1 - t) * q 0)) / (1 - t)) * G t)
      field_simp; ring
  have himg_dom : Φ '' rightDom G t = hypograph (normRight G t) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_rightDom_iff] at hp
      rcases hp with ⟨hpD, htp, hlin⟩
      rw [mem_hypograph_iff] at hpD ⊢
      rw [hΦ_apply]
      have hscale : 0 < (1 - t) / rightArea G t := div_pos h1t hR
      refine ⟨⟨div_nonneg (by linarith) h1t.le, (div_le_one h1t).mpr (by linarith [hpD.1.2])⟩,
        mul_nonneg hscale.le (sub_nonneg.mpr hlin), ?_⟩
      change ((1 - t) / rightArea G t) * (p 1 - ((1 - p 0) / (1 - t)) * G t) ≤
        normRight G t ((p 0 - t) / (1 - t))
      rw [normRight_def, ite_eq_left_iff.mpr (fun h => (h ⟨hR, ht⟩).elim)]
      have harg1 : t + (1 - t) * ((p 0 - t) / (1 - t)) = p 0 := by field_simp; ring
      have harg2 : 1 - (p 0 - t) / (1 - t) = (1 - p 0) / (1 - t) := by field_simp; ring
      rw [harg1, harg2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpD.2.2 _) hscale.le
    · intro hq
      rw [mem_hypograph_iff] at hq
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      have hR0 : rightArea G t ≠ 0 := hR.ne'
      have hG_nn : 0 ≤ G t := by
        have hG' := hG; rw [mem_conca_iff] at hG'
        exact hG'.2.2.1 t (Ioo_subset_Icc_self ht)
      have hq_le : q 1 ≤ ((1 - t) / rightArea G t) *
          (G (t + (1 - t) * q 0) - (1 - q 0) * G t) := by
        simpa [normRight_def, hR, ht] using hq.2.2
      rw [mem_rightDom_iff, mem_hypograph_iff, hΦ_symm]
      change (t + (1 - t) * q 0 ∈ Icc (0 : ℝ) 1 ∧
        0 ≤ (rightArea G t / (1 - t)) * q 1 + (1 - q 0) * G t ∧
        (rightArea G t / (1 - t)) * q 1 + (1 - q 0) * G t ≤ G (t + (1 - t) * q 0)) ∧
        t ≤ t + (1 - t) * q 0 ∧
        ((1 - (t + (1 - t) * q 0)) / (1 - t)) * G t ≤
          (rightArea G t / (1 - t)) * q 1 + (1 - q 0) * G t
      have hq1_bound : (rightArea G t / (1 - t)) * q 1 ≤
          G (t + (1 - t) * q 0) - (1 - q 0) * G t := by
        have := mul_le_mul_of_nonneg_left hq_le (div_nonneg hR.le h1t.le)
        have hsimp : (rightArea G t / (1 - t)) *
            (((1 - t) / rightArea G t) * (G (t + (1 - t) * q 0) - (1 - q 0) * G t)) =
            G (t + (1 - t) * q 0) - (1 - q 0) * G t := by field_simp
        linarith
      refine ⟨⟨⟨by nlinarith [ht.1, h1t, hq.1.1], by nlinarith [h1t, hq.1.2]⟩,
        by nlinarith [div_nonneg hR.le h1t.le, hq.2.1, hq.1.2, hG_nn],
        by linarith⟩, by nlinarith [h1t, hq.1.1], ?_⟩
      have hsimp : ((1 - (t + (1 - t) * q 0)) / (1 - t)) * G t = (1 - q 0) * G t := by
        field_simp; ring
      rw [hsimp]
      nlinarith [div_nonneg hR.le h1t.le, hq.2.1]
  have himg_floor : Φ '' convexHull ℝ
      ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
        Set (EuclideanSpace ℝ (Fin 2))) =
      embedFloor (by decide : 1 ≤ 2) '' floor2D := by
    change Φ.toAffineMap '' _ = _
    rw [Φ.toAffineMap.image_convexHull, embedFloor_floor2D_eq_convexHull]
    congr 1
    rw [Set.image_pair]
    congr 1
    · change Φ (WithLp.toLp 2 ![t, G t]) = _
      rw [hΦ_apply]
      ext i
      fin_cases i
      · simp
      · simp [h1t_ne]
    · congr 1
      change Φ (WithLp.toLp 2 ![(1 : ℝ), 0]) = _
      rw [hΦ_apply]
      ext i
      fin_cases i
      · simp [h1t_ne]
      · simp
  rw [Q2D_def, QFloor_def, ← himg_dom, ← himg_floor]
  exact (Q_image_affineEquiv Φ hvol_pos hvol_lt).symm

/-! ### 2D Geometric Decomposition at an Apex `(t, G(t))` -/

/-- Strict left sub-domain (excluding boundary lines `x = 0`, `x = t`, and `S_1`). -/
def leftDomStrict (G : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ hypograph G | 0 < p 0 ∧ p 0 < t ∧ (p 0 / t) * G t < p 1}

@[simp]
theorem mem_leftDomStrict_iff (G : ℝ → ℝ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ leftDomStrict G t ↔ p ∈ hypograph G ∧ 0 < p 0 ∧ p 0 < t ∧ (p 0 / t) * G t < p 1 := by rfl

/-- Strict right sub-domain (excluding boundary lines `x = t`, `x = 1`, and `S_2`). -/
def rightDomStrict (G : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ hypograph G | t < p 0 ∧ p 0 < 1 ∧ ((1 - p 0) / (1 - t)) * G t < p 1}

@[simp]
theorem mem_rightDomStrict_iff (G : ℝ → ℝ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rightDomStrict G t ↔
      p ∈ hypograph G ∧ t < p 0 ∧ p 0 < 1 ∧ ((1 - p 0) / (1 - t)) * G t < p 1 := by rfl

/-- The union of the six measure-zero boundary lines for the decomposition at `t`. -/
def decompBadLines (G : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = 0 ∨ p 0 = 1 ∨ p 0 = t ∨ p 1 = 0 ∨
    p 1 = (p 0 / t) * G t ∨ p 1 = ((1 - p 0) / (1 - t)) * G t}

@[simp]
theorem mem_decompBadLines_iff (G : ℝ → ℝ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ decompBadLines G t ↔
      p 0 = 0 ∨ p 0 = 1 ∨ p 0 = t ∨ p 1 = 0 ∨
        p 1 = (p 0 / t) * G t ∨ p 1 = ((1 - p 0) / (1 - t)) * G t := by rfl

private theorem volume_verticalLine_eq_zero (c : ℝ) :
    volume ({p : EuclideanSpace ℝ (Fin 2) | p 0 = c}) = 0 := by
  set T : Set (ℝ × ℝ) := {q | q.1 = c}
  have hS : {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = equivProd2D ⁻¹' T := by
    ext p; simp [T]
  have hT_meas : MeasurableSet T :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  rw [hS, volume_preserving_equivProd2D.measure_preimage hT_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hT_meas]
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), volume (Prod.mk x ⁻¹' T) = 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with x hne
    have hpre : Prod.mk x ⁻¹' T = ∅ := by ext y; simp [T, hne]
    rw [hpre, measure_empty]
  rw [lintegral_congr_ae hzero]
  simp

private theorem volume_graphLine_eq_zero (f : ℝ → ℝ) (hf : Continuous f) :
    volume ({p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)}) = 0 := by
  set T : Set (ℝ × ℝ) := {q | q.2 = f q.1}
  have hS : {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)} = equivProd2D ⁻¹' T := by
    ext p; simp [T]
  have hT_meas : MeasurableSet T :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [hS, volume_preserving_equivProd2D.measure_preimage hT_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hT_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' T = {f x} := by ext y; simp [T]
    rw [hpre]; simp
  simp [hslice]

/-- The bad boundary lines for the 2D decomposition at `t` have 2D Lebesgue measure `0`. -/
theorem volume_decompBadLines_eq_zero (G : ℝ → ℝ) (t : ℝ) :
    volume (decompBadLines G t) = 0 := by
  have hunion : decompBadLines G t =
      {p | p 0 = 0} ∪ {p | p 0 = 1} ∪ {p | p 0 = t} ∪ {p | p 1 = 0} ∪
      {p | p 1 = (p 0 / t) * G t} ∪ {p | p 1 = ((1 - p 0) / (1 - t)) * G t} := by
    ext p; simp only [mem_decompBadLines_iff, Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hunion]
  refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null ?_ ?_) ?_) ?_) ?_) ?_
  · exact volume_verticalLine_eq_zero 0
  · exact volume_verticalLine_eq_zero 1
  · exact volume_verticalLine_eq_zero t
  · exact volume_graphLine_eq_zero (fun _ => 0) continuous_const
  · exact volume_graphLine_eq_zero (fun x => (x / t) * G t) (by fun_prop)
  · exact volume_graphLine_eq_zero (fun x => ((1 - x) / (1 - t)) * G t) (by fun_prop)

private theorem inner2D (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private theorem supporting_left_extends_right {G : ℝ → ℝ} (hG : G ∈ Conca)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ leftDomStrict G t) (hv : ‖v‖ = 1)
    (hp0 : ⟪v, WithLp.toLp 2 ![(0 : ℝ), 0]⟫ ≤ ⟪v, p⟫)
    (hapex : ⟪v, WithLp.toLp 2 ![t, G t]⟫ ≤ ⟪v, p⟫) :
    ∀ w ∈ hypograph G, t ≤ w 0 → ⟪v, w⟫ ≤ ⟪v, p⟫ := by
  have hG' := hG; rw [mem_conca_iff] at hG'
  rcases hG' with ⟨hconc, _, _, _⟩
  rw [mem_leftDomStrict_iff] at hp
  rcases hp with ⟨hpD, hp_pos, hp_lt, hp_above⟩
  rw [mem_hypograph_iff] at hpD
  rw [inner2D, inner2D] at hp0 hapex
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hp0 hapex
  have hv1_nn : 0 ≤ v 1 := by
    have ha : 0 ≤ 1 - p 0 / t := by
      have : p 0 / t ≤ 1 := (div_le_one ht.1).mpr hp_lt.le
      linarith
    have hb : 0 ≤ p 0 / t := div_nonneg hp_pos.le ht.1.le
    have hcomb : (1 - p 0 / t) * 0 + (p 0 / t) * (v 0 * t + v 1 * G t) ≤
        (1 - p 0 / t) * (v 0 * p 0 + v 1 * p 1) + (p 0 / t) * (v 0 * p 0 + v 1 * p 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hp0 ha) (mul_le_mul_of_nonneg_left hapex hb)
    have ht0 : t ≠ 0 := ht.1.ne'
    have hdiff : 0 ≤ v 1 * (p 1 - (p 0 / t) * G t) := by
      have h1 : (p 0 / t) * (v 0 * t + v 1 * G t) = v 0 * p 0 + v 1 * ((p 0 / t) * G t) := by
        field_simp
      linarith
    exact nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hp_above)
  have hv1_pos : 0 < v 1 := by
    refine lt_of_le_of_ne hv1_nn fun hv10 => ?_
    have hv0_cases : v 0 = 1 ∨ v 0 = -1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, ← hv10] using hsq
    rcases hv0_cases with hv0 | hv0
    · rw [hv0, ← hv10] at hapex; linarith
    · rw [hv0, ← hv10] at hp0; linarith
  intro w hw htw
  rw [mem_hypograph_iff] at hw
  rw [inner2D, inner2D]
  have hwx : 0 < w 0 - p 0 := by linarith
  set a : ℝ := (w 0 - t) / (w 0 - p 0)
  set b : ℝ := (t - p 0) / (w 0 - p 0)
  have ha : 0 ≤ a := div_nonneg (by linarith) hwx.le
  have hb : 0 < b := div_pos (by linarith) hwx
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hcomb : a • p 0 + b • w 0 = t := by
    simp only [smul_eq_mul, a, b]; field_simp; ring
  have hc := hconc.2 hpD.1 hw.1 ha hb.le hab
  rw [hcomb] at hc
  simp only [smul_eq_mul] at hc
  have hy_ineq : a * p 1 + b * w 1 ≤ G t := by nlinarith [hpD.2.2, hw.2.2]
  have hdot : a * (v 0 * p 0 + v 1 * p 1) + b * (v 0 * w 0 + v 1 * w 1) ≤
      v 0 * t + v 1 * G t := by
    have hx_eq : a * (v 0 * p 0) + b * (v 0 * w 0) = v 0 * t := by
      calc a * (v 0 * p 0) + b * (v 0 * w 0) = v 0 * (a * p 0 + b * w 0) := by ring
        _ = v 0 * t := by rw [show a * p 0 + b * w 0 = t from by simpa [smul_eq_mul] using hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hy_ineq hv1_pos.le]
  have hfinal : b * (v 0 * w 0 + v 1 * w 1) ≤ b * (v 0 * p 0 + v 1 * p 1) := by
    have : a * (v 0 * p 0 + v 1 * p 1) + b * (v 0 * p 0 + v 1 * p 1) = v 0 * p 0 + v 1 * p 1 := by
      calc a * (v 0 * p 0 + v 1 * p 1) + b * (v 0 * p 0 + v 1 * p 1)
          = (a + b) * (v 0 * p 0 + v 1 * p 1) := by ring
        _ = v 0 * p 0 + v 1 * p 1 := by rw [hab, one_mul]
    linarith
  exact le_of_mul_le_mul_left hfinal hb

private theorem supporting_right_extends_left {G : ℝ → ℝ} (hG : G ∈ Conca)
    {t : ℝ} {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rightDomStrict G t) (hv : ‖v‖ = 1)
    (hapex : ⟪v, WithLp.toLp 2 ![t, G t]⟫ ≤ ⟪v, p⟫)
    (hp1 : ⟪v, WithLp.toLp 2 ![(1 : ℝ), 0]⟫ ≤ ⟪v, p⟫) :
    ∀ w ∈ hypograph G, w 0 ≤ t → ⟪v, w⟫ ≤ ⟪v, p⟫ := by
  have hG' := hG; rw [mem_conca_iff] at hG'
  rcases hG' with ⟨hconc, _, _, _⟩
  rw [mem_rightDomStrict_iff] at hp
  rcases hp with ⟨hpD, hp_gt, hp_lt1, hp_above⟩
  rw [mem_hypograph_iff] at hpD
  rw [inner2D, inner2D] at hapex hp1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at hapex hp1
  have h1t : 0 < 1 - t := by linarith
  have hv1_nn : 0 ≤ v 1 := by
    have ha : 0 ≤ (1 - p 0) / (1 - t) := div_nonneg (by linarith) h1t.le
    have hb : 0 ≤ (p 0 - t) / (1 - t) := div_nonneg (by linarith) h1t.le
    have h1t_ne : 1 - t ≠ 0 := h1t.ne'
    have hcomb : ((1 - p 0) / (1 - t)) * (v 0 * t + v 1 * G t) + ((p 0 - t) / (1 - t)) * v 0 ≤
        ((1 - p 0) / (1 - t)) * (v 0 * p 0 + v 1 * p 1) +
        ((p 0 - t) / (1 - t)) * (v 0 * p 0 + v 1 * p 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hapex ha) (mul_le_mul_of_nonneg_left hp1 hb)
    have hlhs : ((1 - p 0) / (1 - t)) * (v 0 * t + v 1 * G t) + ((p 0 - t) / (1 - t)) * v 0 =
        v 0 * p 0 + v 1 * (((1 - p 0) / (1 - t)) * G t) := by field_simp; ring
    have hrhs : ((1 - p 0) / (1 - t)) * (v 0 * p 0 + v 1 * p 1) +
        ((p 0 - t) / (1 - t)) * (v 0 * p 0 + v 1 * p 1) = v 0 * p 0 + v 1 * p 1 := by
      field_simp; ring
    have hdiff : 0 ≤ v 1 * (p 1 - ((1 - p 0) / (1 - t)) * G t) := by linarith
    exact nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hp_above)
  have hv1_pos : 0 < v 1 := by
    refine lt_of_le_of_ne hv1_nn fun hv10 => ?_
    have hv0_cases : v 0 = 1 ∨ v 0 = -1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, ← hv10] using hsq
    rcases hv0_cases with hv0 | hv0
    · rw [hv0, ← hv10] at hp1; linarith
    · rw [hv0, ← hv10] at hapex; linarith
  intro w hw hwt
  rw [mem_hypograph_iff] at hw
  rw [inner2D, inner2D]
  have hpx : 0 < p 0 - w 0 := by linarith
  set a : ℝ := (p 0 - t) / (p 0 - w 0)
  set b : ℝ := (t - w 0) / (p 0 - w 0)
  have ha : 0 < a := div_pos (by linarith) hpx
  have hb : 0 ≤ b := div_nonneg (by linarith) hpx.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hcomb : a • w 0 + b • p 0 = t := by
    simp only [smul_eq_mul, a, b]; field_simp; ring
  have hc := hconc.2 hw.1 hpD.1 ha.le hb hab
  rw [hcomb] at hc
  simp only [smul_eq_mul] at hc
  have hy_ineq : a * w 1 + b * p 1 ≤ G t := by nlinarith [hw.2.2, hpD.2.2]
  have hdot : a * (v 0 * w 0 + v 1 * w 1) + b * (v 0 * p 0 + v 1 * p 1) ≤
      v 0 * t + v 1 * G t := by
    have hx_eq : a * (v 0 * w 0) + b * (v 0 * p 0) = v 0 * t := by
      calc a * (v 0 * w 0) + b * (v 0 * p 0) = v 0 * (a * w 0 + b * p 0) := by ring
        _ = v 0 * t := by rw [show a * w 0 + b * p 0 = t from by simpa [smul_eq_mul] using hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hy_ineq hv1_pos.le]
  have hfinal : a * (v 0 * w 0 + v 1 * w 1) ≤ a * (v 0 * p 0 + v 1 * p 1) := by
    have : a * (v 0 * p 0 + v 1 * p 1) + b * (v 0 * p 0 + v 1 * p 1) = v 0 * p 0 + v 1 * p 1 := by
      calc a * (v 0 * p 0 + v 1 * p 1) + b * (v 0 * p 0 + v 1 * p 1)
          = (a + b) * (v 0 * p 0 + v 1 * p 1) := by ring
        _ = v 0 * p 0 + v 1 * p 1 := by rw [hab, one_mul]
    linarith
  exact le_of_mul_le_mul_left hfinal ha

/-- Key 2D geometric decomposition (`arkiv_version.tex:697`): for `k` points in
`hypograph G \ decompBadLines G t`, convex position with the floor `[0, 1] × {0}` and apex
`(t, G(t))` is equivalent to every point lying in `leftDomStrict G t ∪ rightDomStrict G t` with
the left and right subsets independently in convex position with `S_1` and `S_2`. -/
theorem inConvexPositionWithFloor_cons_apex_iff {G : ℝ → ℝ} (hG : G ∈ Conca)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {k : ℕ} {u : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ i : Fin k, u i ∈ hypograph G ∧ u i ∉ decompBadLines G t) :
    InConvexPositionWithFloor (embedFloor (by decide : 1 ≤ 2) '' floor2D)
      (Fin.cons (WithLp.toLp 2 ![t, G t]) u) ↔
    (∀ i : Fin k, u i ∈ leftDomStrict G t ∨ u i ∈ rightDomStrict G t) ∧
    (∀ i : Fin k, u i ∈ leftDomStrict G t →
      u i ∈ frontier (convexHull ℝ ({p | ∃ j : Fin k, u j ∈ leftDomStrict G t ∧ u j = p} ∪
        convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![t, G t]} :
          Set (EuclideanSpace ℝ (Fin 2)))))) ∧
    (∀ i : Fin k, u i ∈ rightDomStrict G t →
      u i ∈ frontier (convexHull ℝ ({p | ∃ j : Fin k, u j ∈ rightDomStrict G t ∧ u j = p} ∪
        convexHull ℝ ({WithLp.toLp 2 ![t, G t], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2)))))) := by
  set p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  set p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  set apex : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, G t]
  set F2 : Set (EuclideanSpace ℝ (Fin 2)) := embedFloor (by decide : 1 ≤ 2) '' floor2D
  set S1 : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({p0, apex} : Set _)
  set S2 : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({apex, p1} : Set _)
  set PL : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ j : Fin k, u j ∈ leftDomStrict G t ∧ u j = p}
  set PR : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ j : Fin k, u j ∈ rightDomStrict G t ∧ u j = p}
  set C : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range (Fin.cons apex u) ∪ F2)
  set CL : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (PL ∪ S1)
  set CR : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (PR ∪ S2)
  have hGt : 0 < G t := pos_of_mem_conca hG ht
  have hF2_eq : F2 = convexHull ℝ ({p0, p1} : Set _) := embedFloor_floor2D_eq_convexHull
  have hp0_C : p0 ∈ C :=
    subset_convexHull ℝ _ (Or.inr (by rw [hF2_eq]; exact subset_convexHull ℝ _ (by simp)))
  have hp1_C : p1 ∈ C :=
    subset_convexHull ℝ _ (Or.inr (by rw [hF2_eq]; exact subset_convexHull ℝ _ (by simp)))
  have hapex_C : apex ∈ C := subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩)
  have hC_closed : IsClosed C := by
    have hF_comp : IsCompact F2 := by
      rw [hF2_eq]
      exact isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
    exact (isCompact_convexHull_of_isCompact
      ((isCompact_range continuous_of_discreteTopology).union hF_comp)).isClosed
  have hCL_closed : IsClosed CL := by
    have hPL_fin : PL.Finite :=
      (Set.finite_range u).subset (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
    have hS1_comp : IsCompact S1 :=
      isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
    exact (isCompact_convexHull_of_isCompact (hPL_fin.isCompact.union hS1_comp)).isClosed
  have hCR_closed : IsClosed CR := by
    have hPR_fin : PR.Finite :=
      (Set.finite_range u).subset (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
    have hS2_comp : IsCompact S2 :=
      isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
    exact (isCompact_convexHull_of_isCompact (hPR_fin.isCompact.union hS2_comp)).isClosed
  have hCL_sub : CL ⊆ C := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (⟨j, _, rfl⟩ | hz)
    · exact subset_convexHull ℝ _ (Or.inl ⟨j.succ, rfl⟩)
    · exact convexHull_min (by rintro w (rfl | rfl); exacts [hp0_C, hapex_C])
        (convex_convexHull ℝ _) hz
  have hCR_sub : CR ⊆ C := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (⟨j, _, rfl⟩ | hz)
    · exact subset_convexHull ℝ _ (Or.inl ⟨j.succ, rfl⟩)
    · exact convexHull_min (by rintro w (rfl | rfl); exacts [hapex_C, hp1_C])
        (convex_convexHull ℝ _) hz
  constructor
  · intro hpos
    rw [inConvexPositionWithFloor_def] at hpos
    have hsplit : ∀ i : Fin k, u i ∈ leftDomStrict G t ∨ u i ∈ rightDomStrict G t := by
      intro i
      obtain ⟨hD, hnotbad⟩ := hu i
      have hD' := hD
      rw [mem_hypograph_iff] at hD'
      simp only [mem_decompBadLines_iff, not_or] at hnotbad
      rcases hnotbad with ⟨hx0, hx1, hxt, hy0, hyS1, hyS2⟩
      have hx_pos : 0 < u i 0 := lt_of_le_of_ne hD'.1.1 (Ne.symm hx0)
      have hx_lt1 : u i 0 < 1 := lt_of_le_of_ne hD'.1.2 hx1
      have hy_pos : 0 < u i 1 := lt_of_le_of_ne hD'.2.1 (Ne.symm hy0)
      have hfront : u i ∈ frontier C := by simpa [C] using hpos i.succ
      have hui_C : u i ∈ C := subset_convexHull ℝ _ (Or.inl ⟨i.succ, rfl⟩)
      obtain ⟨v, hv, hsupp⟩ :=
        (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          (convex_convexHull ℝ _) hC_closed hui_C).mp hfront
      have hv0 := hsupp p0 hp0_C
      have hv1 := hsupp p1 hp1_C
      have hvA := hsupp apex hapex_C
      rw [inner2D, inner2D] at hv0 hv1 hvA
      simp only [p0, p1, apex, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
        add_zero] at hv0 hv1 hvA
      have hno_strict_bary : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
          b + c * t = u i 0 → c * G t = u i 1 → False := by
        intro a b c ha hb hc habc hbx hcy
        have hsum : a * 0 + b * v 0 + c * (v 0 * t + v 1 * G t) =
            v 0 * u i 0 + v 1 * u i 1 := by
          calc a * 0 + b * v 0 + c * (v 0 * t + v 1 * G t)
              = v 0 * (b + c * t) + v 1 * (c * G t) := by ring
            _ = v 0 * u i 0 + v 1 * u i 1 := by rw [hbx, hcy]
        have hEq0 : 0 = v 0 * u i 0 + v 1 * u i 1 := by nlinarith
        have hEq1 : v 0 = v 0 * u i 0 + v 1 * u i 1 := by nlinarith
        have hEqA : v 0 * t + v 1 * G t = v 0 * u i 0 + v 1 * u i 1 := by nlinarith
        have hv0_zero : v 0 = 0 := by linarith
        have hv1_zero : v 1 = 0 := by nlinarith
        have hnorm0 : ‖v‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, hv0_zero, hv1_zero]
        rw [hv] at hnorm0
        norm_num at hnorm0
      rcases lt_or_gt_of_ne hxt with hlt | hgt
      · left
        refine ⟨hD, hx_pos, hlt, ?_⟩
        rcases lt_or_gt_of_ne hyS1 with hy_lt | hy_gt
        · exfalso
          set c : ℝ := u i 1 / G t
          set b : ℝ := u i 0 - c * t
          set a : ℝ := 1 - b - c
          have hc : 0 < c := div_pos hy_pos hGt
          have hct : c * t < u i 0 := by
            have : (u i 1 / G t) * t < ((u i 0 / t) * G t / G t) * t :=
              mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hy_lt hGt) ht.1
            have ht0 : t ≠ 0 := ht.1.ne'
            have hGt0 : G t ≠ 0 := hGt.ne'
            have hsimp : ((u i 0 / t) * G t / G t) * t = u i 0 := by field_simp
            linarith
          have hb : 0 < b := sub_pos.mpr hct
          have ha : 0 < a := by
            have h1t : 0 < 1 - t := by linarith [ht.2]
            have h1 : c * (1 - t) < (u i 0 / t) * (1 - t) := by
              have : c < u i 0 / t := by
                have := div_lt_div_of_pos_right hy_lt hGt
                have hGt0 : G t ≠ 0 := hGt.ne'
                have hsimp : (u i 0 / t) * G t / G t = u i 0 / t := by field_simp
                linarith
              exact mul_lt_mul_of_pos_right this h1t
            have h2 : u i 0 / t < 1 := (div_lt_one ht.1).mpr hlt
            have h3 : u i 0 + c * (1 - t) < 1 := by
              have hsimp : u i 0 + (u i 0 / t) * (1 - t) = u i 0 / t := by
                have ht0 : t ≠ 0 := ht.1.ne'
                field_simp; ring
              linarith
            simp only [a, b]
            linarith
          exact hno_strict_bary a b c ha hb hc (by ring) (by ring) (div_mul_cancel₀ _ hGt.ne')
        · exact hy_gt
      · right
        refine ⟨hD, hgt, hx_lt1, ?_⟩
        rcases lt_or_gt_of_ne hyS2 with hy_lt | hy_gt
        · exfalso
          have h1t : 0 < 1 - t := by linarith [ht.2]
          set c : ℝ := u i 1 / G t
          set b : ℝ := u i 0 - c * t
          set a : ℝ := 1 - b - c
          have hc : 0 < c := div_pos hy_pos hGt
          have hc_lt : c < (1 - u i 0) / (1 - t) := by
            have := div_lt_div_of_pos_right hy_lt hGt
            have hGt0 : G t ≠ 0 := hGt.ne'
            have hsimp : ((1 - u i 0) / (1 - t)) * G t / G t = (1 - u i 0) / (1 - t) := by
              field_simp
            linarith
          have ha : 0 < a := by
            have h1 : c * (1 - t) < 1 - u i 0 := by
              have := mul_lt_mul_of_pos_right hc_lt h1t
              rwa [div_mul_cancel₀ _ h1t.ne'] at this
            simp only [a, b]; linarith
          have hb : 0 < b := by
            have h1 : c * t < ((1 - u i 0) / (1 - t)) * t :=
              mul_lt_mul_of_pos_right hc_lt ht.1
            have h2 : ((1 - u i 0) / (1 - t)) * t < u i 0 := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ h1t]
              nlinarith
            simp only [b]; linarith
          exact hno_strict_bary a b c ha hb hc (by ring) (by ring) (div_mul_cancel₀ _ hGt.ne')
        · exact hy_gt
    refine ⟨hsplit, fun i hi => ?_, fun i hi => ?_⟩
    · have hfront : u i ∈ frontier C := by simpa [C] using hpos i.succ
      have hui_C : u i ∈ C := subset_convexHull ℝ _ (Or.inl ⟨i.succ, rfl⟩)
      obtain ⟨v, hv, hsupp⟩ :=
        (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          (convex_convexHull ℝ _) hC_closed hui_C).mp hfront
      have hui_CL : u i ∈ CL := subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩)
      exact (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
        (convex_convexHull ℝ _) hCL_closed hui_CL).mpr ⟨v, hv, fun y hy => hsupp y (hCL_sub hy)⟩
    · have hfront : u i ∈ frontier C := by simpa [C] using hpos i.succ
      have hui_C : u i ∈ C := subset_convexHull ℝ _ (Or.inl ⟨i.succ, rfl⟩)
      obtain ⟨v, hv, hsupp⟩ :=
        (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          (convex_convexHull ℝ _) hC_closed hui_C).mp hfront
      have hui_CR : u i ∈ CR := subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩)
      exact (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
        (convex_convexHull ℝ _) hCR_closed hui_CR).mpr ⟨v, hv, fun y hy => hsupp y (hCR_sub hy)⟩
  · rintro ⟨hsplit, hleft, hright⟩
    rw [inConvexPositionWithFloor_def]
    have hsub := hypograph_mem_subPrism hG
    rw [mem_subPrism_iff, isSubPrism_def, isFloor_def] at hsub
    have hD_conv : Convex ℝ (hypograph G) := hsub.1.1.2.1
    have hD_closed : IsClosed (hypograph G) := hsub.1.1.1.isClosed
    have hC_sub_D : C ⊆ hypograph G := by
      refine convexHull_min ?_ hD_conv
      rintro z (⟨j, rfl⟩ | hz)
      · refine Fin.cases ?_ (fun i => (hu i).1) j
        rw [Fin.cons_zero, mem_hypograph_iff]
        exact ⟨Ioo_subset_Icc_self ht, hGt.le, le_rfl⟩
      · rw [hF2_eq] at hz
        refine convexHull_min ?_ hD_conv hz
        have hG' := hG; rw [mem_conca_iff] at hG'
        rintro w (rfl | rfl)
        · rw [mem_hypograph_iff]; exact ⟨by simp [p0], le_rfl, hG'.2.2.1 0 (by simp)⟩
        · rw [mem_hypograph_iff]; exact ⟨by simp [p1], le_rfl, hG'.2.2.1 1 (by simp)⟩
    intro idx
    refine Fin.cases ?_ (fun i => ?_) idx
    · rw [Fin.cons_zero]
      have hapex_D : apex ∈ hypograph G := by
        rw [mem_hypograph_iff]; exact ⟨Ioo_subset_Icc_self ht, hGt.le, le_rfl⟩
      have hapex_front_D : apex ∈ frontier (hypograph G) := by
        rw [frontier, hD_closed.closure_eq]
        refine ⟨hapex_D, fun hint => ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior apex hint
        let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, G t + ε / 2]
        have hq_mem : q ∈ hypograph G := by
          apply interior_subset
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
          simp only [q, apex, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, sub_self, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
          have hpos : 0 < ε / 2 := half_pos hε
          rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hpos.le]
          linarith
        rw [mem_hypograph_iff] at hq_mem
        have : G t + ε / 2 ≤ G t := by simpa [q] using hq_mem.2.2
        linarith
      obtain ⟨v, hv, hsupp⟩ :=
        (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          hD_conv hD_closed hapex_D).mp hapex_front_D
      exact (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
        (convex_convexHull ℝ _) hC_closed hapex_C).mpr ⟨v, hv, fun y hy => hsupp y (hC_sub_D hy)⟩
    · rw [Fin.cons_succ]
      have hui_C : u i ∈ C := subset_convexHull ℝ _ (Or.inl ⟨i.succ, rfl⟩)
      have hhalf_conv : ∀ (v : EuclideanSpace ℝ (Fin 2)),
          Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ⟪v, z⟫ ≤ ⟪v, u i⟫} := by
        intro v a ha b hb s r hs hr hsr
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc s * ⟪v, a⟫ + r * ⟪v, b⟫ ≤ s * ⟪v, u i⟫ + r * ⟪v, u i⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hr)
          _ = (s + r) * ⟪v, u i⟫ := by ring
          _ = ⟪v, u i⟫ := by rw [hsr, one_mul]
      rcases hsplit i with hiL | hiR
      · have hui_CL : u i ∈ CL := subset_convexHull ℝ _ (Or.inl ⟨i, hiL, rfl⟩)
        obtain ⟨v, hv, hsupp⟩ :=
          (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
            (convex_convexHull ℝ _) hCL_closed hui_CL).mp (hleft i hiL)
        have hvp0 : ⟪v, p0⟫ ≤ ⟪v, u i⟫ :=
          hsupp p0 (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp))))
        have hvA : ⟪v, apex⟫ ≤ ⟪v, u i⟫ :=
          hsupp apex (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp))))
        have hext := supporting_left_extends_right hG ht hiL hv hvp0 hvA
        refine (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          (convex_convexHull ℝ _) hC_closed hui_C).mpr ⟨v, hv, ?_⟩
        refine convexHull_min ?_ (hhalf_conv v)
        rintro z (⟨j, rfl⟩ | hz)
        · refine Fin.cases (by simpa using hvA) (fun j' => ?_) j
          rw [Fin.cons_succ]
          rcases hsplit j' with hjL | hjR
          · exact hsupp (u j') (subset_convexHull ℝ _ (Or.inl ⟨j', hjL, rfl⟩))
          · exact hext (u j') (hu j').1 hjR.2.1.le
        · rw [hF2_eq] at hz
          refine convexHull_min ?_ (hhalf_conv v) hz
          rintro w (rfl | rfl)
          · exact hvp0
          · have hp1_D : p1 ∈ hypograph G := by
              have hG' := hG; rw [mem_conca_iff] at hG'
              rw [mem_hypograph_iff]; exact ⟨by simp [p1], le_rfl, hG'.2.2.1 1 (by simp)⟩
            exact hext p1 hp1_D (by simpa [p1] using ht.2.le)
      · have hui_CR : u i ∈ CR := subset_convexHull ℝ _ (Or.inl ⟨i, hiR, rfl⟩)
        obtain ⟨v, hv, hsupp⟩ :=
          (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
            (convex_convexHull ℝ _) hCR_closed hui_CR).mp (hright i hiR)
        have hvA : ⟪v, apex⟫ ≤ ⟪v, u i⟫ :=
          hsupp apex (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp))))
        have hvp1 : ⟪v, p1⟫ ≤ ⟪v, u i⟫ :=
          hsupp p1 (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ (by simp))))
        have hext := supporting_right_extends_left hG hiR hv hvA hvp1
        refine (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2)
          (convex_convexHull ℝ _) hC_closed hui_C).mpr ⟨v, hv, ?_⟩
        refine convexHull_min ?_ (hhalf_conv v)
        rintro z (⟨j, rfl⟩ | hz)
        · refine Fin.cases (by simpa using hvA) (fun j' => ?_) j
          rw [Fin.cons_succ]
          rcases hsplit j' with hjL | hjR
          · exact hext (u j') (hu j').1 hjL.2.2.1.le
          · exact hsupp (u j') (subset_convexHull ℝ _ (Or.inl ⟨j', hjR, rfl⟩))
        · rw [hF2_eq] at hz
          refine convexHull_min ?_ (hhalf_conv v) hz
          rintro w (rfl | rfl)
          · have hp0_D : p0 ∈ hypograph G := by
              have hG' := hG; rw [mem_conca_iff] at hG'
              rw [mem_hypograph_iff]; exact ⟨by simp [p0], le_rfl, hG'.2.2.1 0 (by simp)⟩
            exact hext p0 hp0_D (by simpa [p0] using ht.1.le)
          · exact hvp1

end

end Papers.arxiv_2411_08456

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.PolylineTubes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Bisector Parallel Offset Lanes with Circle Endpoints

Exact bisector parallel offset lanes for a `SimpleRadialPolyline` (`bisectorVec`, `startCirclePt`,
`endCirclePt`, `offsetVertices`, `offsetLanePath`) with endpoints on `Metric.sphere z_u r` and
`Metric.sphere z_v r`, pairwise disjointness across distinct lanes (`exists_offset_lane_width`),
and strict exterior containment outside `closedBall z_u r ∪ closedBall z_v r`.
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace PolylineTubes

/-! ### 1. Exact Bisector Parallel Offset Lanes with Circle Endpoints -/

/-- Bisector vector at interior vertex `j` (`1 ≤ j ≤ L.length - 2`) of a simple polyline `L`. -/
noncomputable def bisectorVec (L : List ℂ) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < L.length) : ℂ :=
  let v₀ := rot90 (segUnit L (j - 1) (by omega))
  let v₁ := rot90 (segUnit L j hj2)
  (1 + dot2 v₀ v₁)⁻¹ • (v₀ + v₁)

lemma bisectorVec_dot_left {L : List ℂ} (hL : IsSimplePolyline L)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < L.length) :
    dot2 (bisectorVec L j hj1 hj2) (rot90 (segUnit L (j - 1) (by omega))) = 1 := by
  unfold bisectorVec
  set u₀ := segUnit L (j - 1) (by omega)
  set u₁ := segUnit L j hj2
  have hu₀ : ‖u₀‖ = 1 := norm_segUnit (hL.2.1 (j - 1) (by omega))
  have hden : 0 < 1 + dot2 (rot90 u₀) (rot90 u₁) := by
    rw [dot2_rot90_rot90]
    have hsub : j - 1 + 1 = j := by omega
    have h1 := hL.2.2.1 (j - 1) (by omega)
    simpa [u₀, u₁, hsub] using h1
  rw [dot2_smul_left, dot2_add_left, dot2_self, norm_rot90, hu₀, one_pow, dot2_comm (rot90 u₁)]
  exact inv_mul_cancel₀ (ne_of_gt hden)

lemma bisectorVec_dot_right {L : List ℂ} (hL : IsSimplePolyline L)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < L.length) :
    dot2 (bisectorVec L j hj1 hj2) (rot90 (segUnit L j hj2)) = 1 := by
  unfold bisectorVec
  set u₀ := segUnit L (j - 1) (by omega)
  set u₁ := segUnit L j hj2
  have hu₁ : ‖u₁‖ = 1 := norm_segUnit (hL.2.1 j hj2)
  have hden : 0 < 1 + dot2 (rot90 u₀) (rot90 u₁) := by
    rw [dot2_rot90_rot90]
    have hsub : j - 1 + 1 = j := by omega
    have h1 := hL.2.2.1 (j - 1) (by omega)
    simpa [u₀, u₁, hsub] using h1
  rw [dot2_smul_left, dot2_add_left, dot2_self, norm_rot90, hu₁, one_pow]
  have : dot2 (rot90 u₀) (rot90 u₁) + 1 = 1 + dot2 (rot90 u₀) (rot90 u₁) := by ring
  rw [this]
  exact inv_mul_cancel₀ (ne_of_gt hden)

lemma bisectorVec_dot_sum_unit {L : List ℂ}
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < L.length) :
    dot2 (bisectorVec L j hj1 hj2)
      (segUnit L (j - 1) (by omega) + segUnit L j hj2) = 0 := by
  unfold bisectorVec
  set u₀ := segUnit L (j - 1) (by omega)
  set u₁ := segUnit L j hj2
  have h0 : dot2 (rot90 u₀ + rot90 u₁) (u₀ + u₁) = 0 := by
    rw [dot2_add_left, dot2_add_right, dot2_add_right, dot2_rot90_self, dot2_rot90_self,
      dot2_rot90_eq_cross2, dot2_rot90_eq_cross2, cross2_antisymm u₁ u₀]
    ring
  rw [dot2_smul_left, h0, mul_zero]

/-- Start circle endpoint of offset lane `s` on `sphere z_u r`. -/
noncomputable def startCirclePt {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r)
    (s : ℝ) : ℂ :=
  let u₀ := segUnit P.L 0 (by have := P.length_ge; omega)
  z_u + (Real.sqrt (r ^ 2 - s ^ 2)) • u₀ + s • rot90 u₀

/-- End circle endpoint of offset lane `s` on `sphere z_v r`. -/
noncomputable def endCirclePt {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r)
    (s : ℝ) : ℂ :=
  let um := segUnit P.L (P.L.length - 2) (by have := P.length_ge; omega)
  z_v - (Real.sqrt (r ^ 2 - s ^ 2)) • um + s • rot90 um

lemma startCirclePt_on_sphere {z_u z_v : ℂ} {r s : ℝ} (hr : 0 < r)
    (P : SimpleRadialPolyline z_u z_v r) (hs : |s| ≤ r) :
    ‖startCirclePt P s - z_u‖ = r := by
  unfold startCirclePt
  set u₀ := segUnit P.L 0 (by have := P.length_ge; omega)
  have hu₀ : ‖u₀‖ = 1 := norm_segUnit (P.isSimple.2.1 0 (by have := P.length_ge; omega))
  have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hs]
  have hsub : z_u + Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ - z_u =
      Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ := by ring
  rw [hsub]
  have hsq : ‖Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_add_dot2, dot2_smul_left, dot2_smul_right, dot2_self_rot90,
      norm_smul, norm_smul, hu₀, norm_rot90, hu₀, mul_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith),
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀)]

lemma endCirclePt_on_sphere {z_u z_v : ℂ} {r s : ℝ} (hr : 0 < r)
    (P : SimpleRadialPolyline z_u z_v r) (hs : |s| ≤ r) :
    ‖endCirclePt P s - z_v‖ = r := by
  unfold endCirclePt
  set um := segUnit P.L (P.L.length - 2) (by have := P.length_ge; omega)
  have hum : ‖um‖ = 1 :=
    norm_segUnit (P.isSimple.2.1 (P.L.length - 2) (by have := P.length_ge; omega))
  have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hs]
  have hsub : z_v - Real.sqrt (r ^ 2 - s ^ 2) • um + s • rot90 um - z_v =
      (-(Real.sqrt (r ^ 2 - s ^ 2) • um)) + s • rot90 um := by ring
  rw [hsub]
  have hsq : ‖(-(Real.sqrt (r ^ 2 - s ^ 2) • um)) + s • rot90 um‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_add_dot2, dot2_neg_left, dot2_smul_left, dot2_smul_right, dot2_self_rot90,
      norm_neg, norm_smul, norm_smul, hum, norm_rot90, hum, mul_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith),
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg ((-(Real.sqrt (r ^ 2 - s ^ 2) • um)) + s • rot90 um)]

lemma startCirclePt_injective {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) :
    Function.Injective (startCirclePt P) := by
  intro s₁ s₂ h
  set u₀ := segUnit P.L 0 (by have := P.length_ge; omega)
  have hu₀ : ‖u₀‖ = 1 := norm_segUnit (P.isSimple.2.1 0 (by have := P.length_ge; omega))
  have hd := congrArg (fun x ↦ dot2 (x - z_u) (rot90 u₀)) h
  have hcalc : ∀ s : ℝ, dot2 (startCirclePt P s - z_u) (rot90 u₀) = s := by
    intro s
    have hsub : startCirclePt P s - z_u = Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ := by
      unfold startCirclePt; change z_u + _ + _ - z_u = _; ring
    rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self_rot90, dot2_self,
      norm_rot90, hu₀]
    ring
  rwa [hcalc s₁, hcalc s₂] at hd

lemma endCirclePt_injective {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) :
    Function.Injective (endCirclePt P) := by
  intro s₁ s₂ h
  set um := segUnit P.L (P.L.length - 2) (by have := P.length_ge; omega)
  have hum : ‖um‖ = 1 :=
    norm_segUnit (P.isSimple.2.1 (P.L.length - 2) (by have := P.length_ge; omega))
  have hd := congrArg (fun x ↦ dot2 (x - z_v) (rot90 um)) h
  have hcalc : ∀ s : ℝ, dot2 (endCirclePt P s - z_v) (rot90 um) = s := by
    intro s
    have hsub : endCirclePt P s - z_v = -(Real.sqrt (r ^ 2 - s ^ 2) • um) + s • rot90 um := by
      unfold endCirclePt; change z_v - _ + _ - z_v = _; ring
    rw [hsub, dot2_add_left, dot2_neg_left, dot2_smul_left, dot2_smul_left, dot2_self_rot90,
      dot2_self, norm_rot90, hum]
    ring
  rwa [hcalc s₁, hcalc s₂] at hd

/-- Vertex list of offset lane `s` for a `SimpleRadialPolyline`. -/
noncomputable def offsetVertices {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r)
    (s : ℝ) : List ℂ :=
  (List.finRange P.L.length).map fun j ↦
    if hj0 : j.1 = 0 then startCirclePt P s
    else if hjl : j.1 = P.L.length - 1 then endCirclePt P s
    else P.L[j.1]'j.2 + s • bisectorVec P.L j.1 (by omega) (by omega)

lemma offsetVertices_length {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) (s : ℝ) :
    (offsetVertices P s).length = P.L.length := by
  simp [offsetVertices]

lemma offsetVertices_get0 {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) (s : ℝ) :
    (offsetVertices P s)[0]'(by rw [offsetVertices_length]; have := P.length_ge; omega) =
      startCirclePt P s := by
  simp [offsetVertices]

lemma offsetVertices_getLast {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) (s : ℝ) :
    (offsetVertices P s)[(offsetVertices P s).length - 1]'(by
      rw [offsetVertices_length]; have := P.length_ge; omega) = endCirclePt P s := by
  have hge := P.length_ge
  simp [offsetVertices, show P.L.length - 1 ≠ 0 by omega]

lemma offsetVertices_getMid {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) (s : ℝ)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < P.L.length) :
    (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) =
      P.L[j]'(by omega) + s • bisectorVec P.L j hj1 hj2 := by
  simp [offsetVertices, show j ≠ 0 by omega, show j ≠ P.L.length - 1 by omega]

/-- The piecewise-linear `_root_.Path` along offset lane `s` between `startCirclePt P s` and
`endCirclePt P s`. -/
noncomputable def offsetLanePath {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r)
    (s : ℝ) : _root_.Path (startCirclePt P s) (endCirclePt P s) :=
  (polyPath (offsetVertices P s)
    (by rw [offsetVertices_length]; have := P.length_ge; omega)).cast
    (offsetVertices_get0 P s).symm (offsetVertices_getLast P s).symm

lemma offsetLanePath_range {z_u z_v : ℂ} {r : ℝ} (P : SimpleRadialPolyline z_u z_v r) (s : ℝ) :
    Set.range (offsetLanePath P s) = polyRange (offsetVertices P s) := by
  simpa [offsetLanePath] using polyPath_range (offsetVertices P s)
    (by rw [offsetVertices_length]; have := P.length_ge; omega)

lemma offsetLanePath_injective {z_u z_v : ℂ} {r : ℝ} {P : SimpleRadialPolyline z_u z_v r} {s : ℝ}
    (h : IsSimplePolyline (offsetVertices P s)) :
    Function.Injective (offsetLanePath P s) :=
  polyPath_injective h

/-! ### 2. Factored Geometric Helpers for `exists_offset_lane_width` -/

private lemma radial_start_eq_add_segUnit {z_u z_v : ℂ} {r : ℝ}
    (P : SimpleRadialPolyline z_u z_v r) :
    P.L[0]'(by have := P.length_ge; omega) =
      z_u + r • segUnit P.L 0 (by have := P.length_ge; omega) := by
  have hge4 := P.length_ge
  have hau : P.L[1]'(by omega) - P.L[0]'(by omega) =
      ((1 : ℝ) / 5) • (P.L[1]'(by omega) - z_u) := by
    have h1 : P.L[1]'(by omega) - P.L[0]'(by omega) =
        (P.L[1]'(by omega) - z_u) - (P.L[0]'(by omega) - z_u) := by ring
    rw [h1, P.start_radial]; apply Complex.ext <;> simp <;> ring
  have hsmul := norm_smul_segUnit (P.isSimple.2.1 0 (by omega))
  rw [hau, norm_smul, Real.norm_of_nonneg (by norm_num), P.second_on_collar] at hsmul
  have h4 := congrArg (fun w : ℂ ↦ (4 : ℝ) • w) hsmul
  rw [smul_smul, smul_smul] at h4
  have hc1 : (4 : ℝ) * ((1 : ℝ) / 5 * ((5 / 4) * r)) = r := by ring
  have hc2 : (4 : ℝ) * ((1 : ℝ) / 5) = 4 / 5 := by norm_num
  rw [hc1, hc2, ← P.start_radial] at h4
  rw [h4]; ring

private lemma radial_end_eq_sub_segUnit {z_u z_v : ℂ} {r : ℝ}
    (P : SimpleRadialPolyline z_u z_v r) :
    P.L[P.L.length - 1]'(by have := P.length_ge; omega) =
      z_v - r • segUnit P.L (P.L.length - 2) (by have := P.length_ge; omega) := by
  have hge4 := P.length_ge
  have hidx : P.L.length - 2 + 1 = P.L.length - 1 := by omega
  have hbv : P.L[P.L.length - 1]'(by omega) - P.L[P.L.length - 2]'(by omega) =
      -(((1 : ℝ) / 5) • (P.L[P.L.length - 2]'(by omega) - z_v)) := by
    have h1 : P.L[P.L.length - 1]'(by omega) - P.L[P.L.length - 2]'(by omega) =
        (P.L[P.L.length - 1]'(by omega) - z_v) - (P.L[P.L.length - 2]'(by omega) - z_v) := by ring
    rw [h1, P.end_radial]; apply Complex.ext <;> simp <;> ring
  have hsmul := norm_smul_segUnit (P.isSimple.2.1 (P.L.length - 2) (by omega))
  simp only [hidx] at hsmul
  rw [hbv, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), P.penult_on_collar] at hsmul
  have h4 := congrArg (fun w : ℂ ↦ (4 : ℝ) • w) hsmul
  rw [smul_smul, smul_neg, smul_smul] at h4
  have hc1 : (4 : ℝ) * ((1 : ℝ) / 5 * ((5 / 4) * r)) = r := by ring
  have hc2 : (4 : ℝ) * ((1 : ℝ) / 5) = 4 / 5 := by norm_num
  rw [hc1, hc2, ← P.end_radial] at h4
  rw [h4]; ring

private lemma offsetVertices_disp {z_u z_v : ℂ} {r Bmax s : ℝ} (hr : 0 < r)
    (P : SimpleRadialPolyline z_u z_v r)
    (hBmax_ge2 : 2 ≤ Bmax)
    (hbNorm_le : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < P.L.length),
      ‖bisectorVec P.L j hj1 hj2‖ ≤ Bmax)
    (hs_le_r : |s| ≤ r / 4) (j : ℕ) (hj : j < P.L.length) :
    dist ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; exact hj)) (P.L[j]'hj) ≤
      |s| * Bmax := by
  have hge4 := P.length_ge
  rw [dist_eq_norm]
  have hsqrt_le : r - Real.sqrt (r ^ 2 - s ^ 2) ≤ |s| := by
    have hsq : (r - |s|) ^ 2 ≤ r ^ 2 - s ^ 2 := by
      have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      nlinarith [abs_nonneg s]
    have h1 : r - |s| ≤ Real.sqrt (r ^ 2 - s ^ 2) := by
      calc r - |s| = Real.sqrt ((r - |s|) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (r ^ 2 - s ^ 2) := Real.sqrt_le_sqrt hsq
    linarith
  have hsqrt_le_r : Real.sqrt (r ^ 2 - s ^ 2) ≤ r := by
    calc Real.sqrt (r ^ 2 - s ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r := Real.sqrt_sq (le_of_lt hr)
  by_cases hj0 : j = 0
  · subst hj0
    rw [offsetVertices_get0, radial_start_eq_add_segUnit P]; unfold startCirclePt
    set u₀ := segUnit P.L 0 (by omega)
    have hu₀ : ‖u₀‖ = 1 := norm_segUnit (P.isSimple.2.1 0 (by omega))
    have hdiff : z_u + Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ - (z_u + r • u₀) =
        (Real.sqrt (r ^ 2 - s ^ 2) - r) • u₀ + s • rot90 u₀ := by
      apply Complex.ext <;> simp <;> ring
    rw [hdiff]
    calc ‖(Real.sqrt (r ^ 2 - s ^ 2) - r) • u₀ + s • rot90 u₀‖
        ≤ ‖(Real.sqrt (r ^ 2 - s ^ 2) - r) • u₀‖ + ‖s • rot90 u₀‖ := norm_add_le _ _
      _ = |Real.sqrt (r ^ 2 - s ^ 2) - r| * 1 + |s| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀, norm_rot90, hu₀]
      _ ≤ |s| + |s| := by rw [abs_of_nonpos (by linarith)]; linarith
      _ ≤ |s| * Bmax := by nlinarith [abs_nonneg s, hBmax_ge2]
  · by_cases hjl : j = P.L.length - 1
    · subst hjl
      have hget : (offsetVertices P s)[P.L.length - 1]'(by rw [offsetVertices_length]; omega) =
          endCirclePt P s := by
        convert offsetVertices_getLast P s using 1
        congr 1; rw [offsetVertices_length]
      rw [hget, radial_end_eq_sub_segUnit P]; unfold endCirclePt
      set um := segUnit P.L (P.L.length - 2) (by omega)
      have hum : ‖um‖ = 1 := norm_segUnit (P.isSimple.2.1 (P.L.length - 2) (by omega))
      have hdiff : z_v - Real.sqrt (r ^ 2 - s ^ 2) • um + s • rot90 um - (z_v - r • um) =
          (r - Real.sqrt (r ^ 2 - s ^ 2)) • um + s • rot90 um := by
        apply Complex.ext <;> simp <;> ring
      rw [hdiff]
      calc ‖(r - Real.sqrt (r ^ 2 - s ^ 2)) • um + s • rot90 um‖
          ≤ ‖(r - Real.sqrt (r ^ 2 - s ^ 2)) • um‖ + ‖s • rot90 um‖ := norm_add_le _ _
        _ = |r - Real.sqrt (r ^ 2 - s ^ 2)| * 1 + |s| * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hum, norm_rot90, hum]
        _ ≤ |s| + |s| := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ |s| * Bmax := by nlinarith [abs_nonneg s, hBmax_ge2]
    · rw [offsetVertices_getMid P s j (by omega) (by omega), add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbNorm_le j (by omega) (by omega)) (abs_nonneg s)

private lemma offsetSeg_disp {z_u z_v : ℂ} {r Bmax s : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hvtx : ∀ (j : ℕ) (hj : j < P.L.length),
      dist ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; exact hj)) (P.L[j]'hj) ≤
        |s| * Bmax)
    (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (seg ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega))
              ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
         (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s| * Bmax := by
  rw [dist_eq_norm]
  set d₀ := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) -
    P.L[j]'(Nat.lt_of_succ_lt hj)
  set d₁ := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) - P.L[j + 1]'hj
  have hdiff : seg ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega))
                   ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t -
               seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t =
      (1 - t) • d₀ + t • d₁ := by
    rw [seg_eq_add_smul, seg_eq_add_smul]; apply Complex.ext <;> simp [d₀, d₁] <;> ring
  rw [hdiff]
  have h1 : ‖d₀‖ ≤ |s| * Bmax := by simpa [dist_eq_norm, d₀] using hvtx j (Nat.lt_of_succ_lt hj)
  have h2 : ‖d₁‖ ≤ |s| * Bmax := by simpa [dist_eq_norm, d₁] using hvtx (j + 1) hj
  calc ‖(1 - t) • d₀ + t • d₁‖
      ≤ ‖(1 - t) • d₀‖ + ‖t • d₁‖ := norm_add_le _ _
    _ = (1 - t) * ‖d₀‖ + t * ‖d₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
          Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * (|s| * Bmax) + t * (|s| * Bmax) := by nlinarith [ht.1, ht.2]
    _ = |s| * Bmax := by ring

private lemma offsetSeg_parallel {z_u z_v : ℂ} {r Bmax d_len s : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hdlen : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      d_len ≤ ‖P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)‖)
    (hvtx : ∀ (j : ℕ) (hj : j < P.L.length),
      dist ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; exact hj)) (P.L[j]'hj) ≤
        |s| * Bmax)
    (hsB : |s| * Bmax ≤ d_len / 4) (j : ℕ) (hj : j + 1 < P.L.length) :
    let a := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)
    let b := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)
    let u := segUnit P.L j hj
    dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
    dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
    0 < dot2 (b - a) u := by
  have hge4 := P.length_ge
  set u := segUnit P.L j hj
  have hu : ‖u‖ = 1 := norm_segUnit (P.isSimple.2.1 j hj)
  have hlen : 0 < ‖P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (P.isSimple.2.1 j hj).symm)
  have hvec_orig : P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj) =
      ‖P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)‖ • u :=
    (norm_smul_segUnit (P.isSimple.2.1 j hj)).symm
  have hdot_orig : dot2 (P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = 0 := by
    rw [hvec_orig, dot2_smul_left, dot2_self_rot90, mul_zero]
  have ha_dot : dot2 ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) -
      P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [offsetVertices_get0, radial_start_eq_add_segUnit P]; unfold startCirclePt
      have hdiff : z_u + Real.sqrt (r ^ 2 - s ^ 2) • u + s • rot90 u - (z_u + r • u) =
          (Real.sqrt (r ^ 2 - s ^ 2) - r) • u + s • rot90 u := by
        apply Complex.ext <;> simp <;> ring
      rw [hdiff, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self_rot90, dot2_self,
        norm_rot90, hu]; ring
    · rw [offsetVertices_getMid P s j (by omega) hj, add_sub_cancel_left, dot2_smul_left,
        bisectorVec_dot_right P.isSimple j (by omega) hj, mul_one]
  have hb_dot : dot2 ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
      P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s := by
    have hsplit : (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
        P.L[j]'(Nat.lt_of_succ_lt hj) =
        ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) - P.L[j + 1]'hj) +
        (P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)) := by ring
    rw [hsplit, dot2_add_left, hdot_orig, add_zero]
    by_cases hjl : j + 1 = P.L.length - 1
    · have hget : (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) =
          endCirclePt P s := by
        convert offsetVertices_getLast P s using 1; congr 1
        rw [offsetVertices_length]; exact hjl
      have hjeq : j = P.L.length - 2 := by omega
      subst hjeq; rw [hget]
      have hlast_eq : P.L[P.L.length - 2 + 1]'hj = z_v - r • u := by
        have hidx : P.L.length - 2 + 1 = P.L.length - 1 := by omega
        simpa [hidx, u] using radial_end_eq_sub_segUnit P
      rw [hlast_eq]; unfold endCirclePt
      have hdiff : z_v - Real.sqrt (r ^ 2 - s ^ 2) • u + s • rot90 u - (z_v - r • u) =
          (r - Real.sqrt (r ^ 2 - s ^ 2)) • u + s • rot90 u := by
        apply Complex.ext <;> simp <;> ring
      rw [hdiff, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self_rot90, dot2_self,
        norm_rot90, hu]; ring
    · rw [offsetVertices_getMid P s (j + 1) (by omega) (by omega), add_sub_cancel_left,
        dot2_smul_left]
      have := bisectorVec_dot_left P.isSimple (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [this, mul_one]
  have hpos_dir : 0 < dot2
      ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
      (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)) u := by
    have hsplit : (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
        (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) =
        (P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)) +
        ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) - P.L[j + 1]'hj) -
        ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) -
         P.L[j]'(Nat.lt_of_succ_lt hj)) := by ring
    rw [hsplit, dot2_sub_left, dot2_add_left]
    have hmain : dot2 (P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)) u =
        ‖P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)‖ := by
      conv_lhs => rw [hvec_orig]
      rw [dot2_smul_left, dot2_self, hu]; ring
    have herr1 : |dot2 ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
        P.L[j + 1]'hj) u| ≤ |s| * Bmax := by
      calc _ ≤ ‖(offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj) -
                  P.L[j + 1]'hj‖ * ‖u‖ := abs_dot2_le_norm_mul _ _
        _ ≤ (|s| * Bmax) * 1 := by
            rw [hu]; exact mul_le_mul_of_nonneg_right
              (by simpa [dist_eq_norm] using hvtx (j + 1) hj) zero_le_one
        _ = |s| * Bmax := mul_one _
    have herr2 : |dot2 ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) -
        P.L[j]'(Nat.lt_of_succ_lt hj)) u| ≤ |s| * Bmax := by
      calc _ ≤ ‖(offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega) -
                  P.L[j]'(Nat.lt_of_succ_lt hj)‖ * ‖u‖ := abs_dot2_le_norm_mul _ _
        _ ≤ (|s| * Bmax) * 1 := by
            rw [hu]; exact mul_le_mul_of_nonneg_right
              (by simpa [dist_eq_norm] using hvtx j (Nat.lt_of_succ_lt hj)) zero_le_one
        _ = |s| * Bmax := mul_one _
    have hdlen_j := hdlen j hj
    linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).2]
  exact ⟨ha_dot, hb_dot, hpos_dir⟩

private lemma offsetSegUnit_eq {z_u z_v : ℂ} {r s : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hpar : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      0 < dot2 (b - a) u)
    (j : ℕ) (hj : j + 1 < (offsetVertices P s).length) :
    segUnit (offsetVertices P s) j hj =
      segUnit P.L j (by rwa [offsetVertices_length] at hj) := by
  have hj' : j + 1 < P.L.length := by rwa [offsetVertices_length] at hj
  obtain ⟨ha, hb, hpos⟩ := hpar j hj'
  set a := (offsetVertices P s)[j]'(Nat.lt_of_succ_lt hj)
  set b := (offsetVertices P s)[j + 1]'hj
  set u := segUnit P.L j hj'
  have hu : ‖u‖ = 1 := norm_segUnit (P.isSimple.2.1 j hj')
  have hortho : dot2 (b - a) (rot90 u) = 0 := by
    have : b - a = (b - P.L[j]'(Nat.lt_of_succ_lt hj')) -
        (a - P.L[j]'(Nat.lt_of_succ_lt hj')) := by ring
    rw [this, dot2_sub_left, hb, ha, sub_self]
  have hvec : b - a = (dot2 (b - a) u) • u := by
    have := eq_ortho_decomp u (b - a) hu
    rwa [hortho, zero_smul, add_zero] at this
  have hne_ab : a ≠ b := by
    intro heq
    rw [heq, sub_self] at hpos
    have h0 : (0 : ℂ) = (0 : ℝ) • (0 : ℂ) := by simp
    rw [h0, dot2_smul_left, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hnorm : ‖b - a‖ = dot2 (b - a) u := by
    conv_lhs => rw [hvec]
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (le_of_lt hpos)]
  have hsmul : ‖b - a‖ • segUnit (offsetVertices P s) j hj = b - a :=
    norm_smul_segUnit hne_ab
  rw [hnorm] at hsmul
  have hcancel := congrArg (fun w : ℂ ↦ (dot2 (b - a) u)⁻¹ • w) (hsmul.trans hvec)
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul] using hcancel

private lemma offsetVertices_isSimple {z_u z_v : ℂ} {r Bmax d_na s : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hdna_pos : 0 < d_na)
    (hdna : ∀ (i j : ℕ) (hi : i + 1 < P.L.length) (hj : j + 1 < P.L.length), i + 2 ≤ j →
      ∀ x ∈ segSet (P.L[i]'(Nat.lt_of_succ_lt hi)) (P.L[i + 1]'hi),
      ∀ y ∈ segSet (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj), d_na ≤ dist x y)
    (hdisp : ∀ (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist (seg ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega))
                ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
           (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s| * Bmax)
    (hpar : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      0 < dot2 (b - a) u)
    (hsB : |s| * Bmax ≤ d_na / 4) :
    IsSimplePolyline (offsetVertices P s) := by
  have hge4 := P.length_ge
  have hlen := offsetVertices_length P s
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j hj
    have hpos := (hpar j (by omega)).2.2
    intro heq; rw [heq, sub_self] at hpos
    have h0 : (0 : ℂ) = (0 : ℝ) • (0 : ℂ) := by simp
    rw [h0, dot2_smul_left, zero_mul] at hpos; exact lt_irrefl 0 hpos
  · intro j hj
    rw [offsetSegUnit_eq P hpar j (Nat.lt_of_succ_lt hj), offsetSegUnit_eq P hpar (j + 1) hj]
    exact P.isSimple.2.2.1 j (by omega)
  · intro i j hi hj hij
    rw [Set.disjoint_left]
    rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hi' : i + 1 < P.L.length := by omega
    have hj' : j + 1 < P.L.length := by omega
    have hd1 := hdisp i hi' t₁ ht₁
    have hd2 := hdisp j hj' t₂ ht₂
    rw [← heq] at hd1
    have hna := hdna i j hi' hj' hij _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have htri := dist_triangle
      (seg (P.L[i]'(Nat.lt_of_succ_lt hi')) (P.L[i + 1]'hi') t₁)
      (seg ((offsetVertices P s)[j]'(Nat.lt_of_succ_lt hj))
           ((offsetVertices P s)[j + 1]'hj) t₂)
      (seg (P.L[j]'(Nat.lt_of_succ_lt hj')) (P.L[j + 1]'hj') t₂)
    rw [dist_comm (seg (P.L[i]'(Nat.lt_of_succ_lt hi')) (P.L[i + 1]'hi') t₁)
      (seg ((offsetVertices P s)[j]'(Nat.lt_of_succ_lt hj))
           ((offsetVertices P s)[j + 1]'hj) t₂)] at htri
    linarith

private lemma offsetAdj_disjoint {z_u z_v : ℂ} {r s₁ s₂ : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hpar1 : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s₁)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s₁)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₁ ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₁ ∧
      0 < dot2 (b - a) u)
    (hpar2 : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s₂)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₂ ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₂ ∧
      0 < dot2 (b - a) u)
    (hne : s₁ ≠ s₂) (j : ℕ) (hj : j + 2 < P.L.length) :
    Disjoint
      (segSet ((offsetVertices P s₁)[j]'(by rw [offsetVertices_length]; omega))
              ((offsetVertices P s₁)[j + 1]'(by rw [offsetVertices_length]; omega)))
      (segSet ((offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; omega))
              ((offsetVertices P s₂)[j + 2]'(by rw [offsetVertices_length]; exact hj))) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, htx⟩
  set u₀ := segUnit P.L j (Nat.lt_of_succ_lt hj)
  set u₁ := segUnit P.L (j + 1) hj
  have hu₀ : ‖u₀‖ = 1 := norm_segUnit (P.isSimple.2.1 j (Nat.lt_of_succ_lt hj))
  have hu₁ : ‖u₁‖ = 1 := norm_segUnit (P.isSimple.2.1 (j + 1) hj)
  have hdot_pos : 0 < 1 + dot2 u₀ u₁ := P.isSimple.2.2.1 j hj
  obtain ⟨ha1, hb1, hpos1⟩ := hpar1 j (Nat.lt_of_succ_lt hj)
  obtain ⟨ha2, hb2, hpos2⟩ := hpar2 (j + 1) hj
  set a₁ := (offsetVertices P s₁)[j]'(by rw [offsetVertices_length]; omega)
  set b₁ := (offsetVertices P s₁)[j + 1]'(by rw [offsetVertices_length]; omega)
  set a₂ := (offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; omega)
  set b₂ := (offsetVertices P s₂)[j + 2]'(by rw [offsetVertices_length]; exact hj)
  set len₁ : ℝ := dot2 (b₁ - a₁) u₀
  set len₂ : ℝ := dot2 (b₂ - a₂) u₁
  have hlen1_pos : 0 < len₁ := hpos1
  have hlen2_pos : 0 < len₂ := hpos2
  have hba1 : b₁ - a₁ = len₁ • u₀ := by
    have hortho : dot2 (b₁ - a₁) (rot90 u₀) = 0 := by
      have : b₁ - a₁ = (b₁ - P.L[j]'(by omega)) - (a₁ - P.L[j]'(by omega)) := by ring
      rw [this, dot2_sub_left, hb1, ha1, sub_self]
    have := eq_ortho_decomp u₀ (b₁ - a₁) hu₀
    rwa [hortho, zero_smul, add_zero] at this
  have hba2 : b₂ - a₂ = len₂ • u₁ := by
    have hortho : dot2 (b₂ - a₂) (rot90 u₁) = 0 := by
      have : b₂ - a₂ = (b₂ - P.L[j + 1]'(by omega)) - (a₂ - P.L[j + 1]'(by omega)) := by ring
      rw [this, dot2_sub_left, hb2, ha2, sub_self]
    have := eq_ortho_decomp u₁ (b₂ - a₂) hu₁
    rwa [hortho, zero_smul, add_zero] at this
  have hb1_eq : b₁ = P.L[j + 1]'(by omega) + s₁ • bisectorVec P.L (j + 1) (by omega) hj :=
    offsetVertices_getMid P s₁ (j + 1) (by omega) hj
  have ha2_eq : a₂ = P.L[j + 1]'(by omega) + s₂ • bisectorVec P.L (j + 1) (by omega) hj :=
    offsetVertices_getMid P s₂ (j + 1) (by omega) hj
  have hx1_vec : seg a₁ b₁ t₁ - P.L[j + 1]'(by omega) =
      s₁ • bisectorVec P.L (j + 1) (by omega) hj - ((1 - t₁) * len₁) • u₀ := by
    have h1 : seg a₁ b₁ t₁ - b₁ = -((1 - t₁) • (b₁ - a₁)) := by
      rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
    have h2 : seg a₁ b₁ t₁ - P.L[j + 1]'(by omega) =
        (b₁ - P.L[j + 1]'(by omega)) + (seg a₁ b₁ t₁ - b₁) := by ring
    rw [h2, h1, hba1, smul_smul, hb1_eq, add_sub_cancel_left]; ring
  have hx2_vec : seg a₂ b₂ t₂ - P.L[j + 1]'(by omega) =
      s₂ • bisectorVec P.L (j + 1) (by omega) hj + (t₂ * len₂) • u₁ := by
    have h2 : seg a₂ b₂ t₂ - P.L[j + 1]'(by omega) =
        (a₂ - P.L[j + 1]'(by omega)) + (seg a₂ b₂ t₂ - a₂) := by ring
    rw [h2, seg_eq_add_smul, add_sub_cancel_left, hba2, smul_smul, ha2_eq, add_sub_cancel_left]
  have hbis0 : dot2 (bisectorVec P.L (j + 1) (by omega) hj) (u₀ + u₁) = 0 := by
    simpa [Nat.add_sub_cancel] using bisectorVec_dot_sum_unit (L := P.L) (j + 1) (by omega) hj
  have hd1 : dot2 (seg a₁ b₁ t₁ - P.L[j + 1]'(by omega)) (u₀ + u₁) =
      -((1 - t₁) * len₁) * (1 + dot2 u₀ u₁) := by
    rw [hx1_vec, dot2_sub_left, dot2_smul_left, hbis0, mul_zero, zero_sub,
      dot2_smul_left, dot2_add_right, dot2_self, hu₀]; ring
  have hd2 : dot2 (seg a₂ b₂ t₂ - P.L[j + 1]'(by omega)) (u₀ + u₁) =
      (t₂ * len₂) * (1 + dot2 u₀ u₁) := by
    rw [hx2_vec, dot2_add_left, dot2_smul_left, hbis0, mul_zero, zero_add,
      dot2_smul_left, dot2_add_right, dot2_self, hu₁, dot2_comm u₁ u₀]; ring
  have hdeq : dot2 (seg a₁ b₁ t₁ - P.L[j + 1]'(by omega)) (u₀ + u₁) =
      dot2 (seg a₂ b₂ t₂ - P.L[j + 1]'(by omega)) (u₀ + u₁) := by rw [htx]
  rw [hd1, hd2] at hdeq
  have hA : 0 ≤ (1 - t₁) * (len₁ * (1 + dot2 u₀ u₁)) :=
    mul_nonneg (sub_nonneg.mpr ht₁.2) (le_of_lt (mul_pos hlen1_pos hdot_pos))
  have hB : 0 ≤ t₂ * (len₂ * (1 + dot2 u₀ u₁)) :=
    mul_nonneg ht₂.1 (le_of_lt (mul_pos hlen2_pos hdot_pos))
  have ht1_eq : t₁ = 1 := by
    have h0 : (1 - t₁) * (len₁ * (1 + dot2 u₀ u₁)) = 0 := by linarith
    have h1 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt (mul_pos hlen1_pos hdot_pos))
    linarith
  have ht2_eq : t₂ = 0 := by
    have h0 : t₂ * (len₂ * (1 + dot2 u₀ u₁)) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (mul_pos hlen2_pos hdot_pos))
  rw [ht1_eq, seg_one, ht2_eq, seg_zero, hb1_eq, ha2_eq] at htx
  have hvec_eq := add_left_cancel htx
  have hd_rot := congrArg (fun z ↦ dot2 z (rot90 u₁)) hvec_eq
  rw [dot2_smul_left, dot2_smul_left, bisectorVec_dot_right P.isSimple (j + 1) (by omega) hj,
    mul_one, mul_one] at hd_rot
  exact hne hd_rot.symm

private lemma offsetLanePath_interior_outside {z_u z_v : ℂ} {r Bmax s : ℝ} (hr : 0 < r)
    (P : SimpleRadialPolyline z_u z_v r)
    (hs_le_r : |s| ≤ r / 4) (hsB_r : |s| * Bmax ≤ r / 16)
    (hsimple : IsSimplePolyline (offsetVertices P s))
    (hdisp : ∀ (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist (seg ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega))
                ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
           (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s| * Bmax)
    (hpar : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      0 < dot2 (b - a) u)
    (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) :
    r < ‖offsetLanePath P s t - z_u‖ ∧ r < ‖offsetLanePath P s t - z_v‖ := by
  have hge4 := P.length_ge
  set γ := offsetLanePath P s
  have hinj : Function.Injective γ := polyPath_injective hsimple
  have hne0 : γ t ≠ startCirclePt P s := fun heq ↦
    (ne_of_gt ht.1) (hinj (heq.trans γ.source.symm))
  have hne1 : γ t ≠ endCirclePt P s := fun heq ↦
    (ne_of_lt ht.2) (hinj (heq.trans γ.target.symm))
  have hmem : γ t ∈ polyRange (offsetVertices P s) := by
    rw [← offsetLanePath_range]; exact ⟨t, rfl⟩
  rcases Set.mem_iUnion.mp hmem with ⟨⟨j, hj⟩, ⟨τ, hτ, hγeq⟩⟩
  have hj' : j + 1 < P.L.length := by rw [offsetVertices_length] at hj; omega
  have hdisp_j := hdisp j hj' τ hτ
  rw [hγeq] at hdisp_j
  by_cases hj0 : j = 0
  · subst hj0
    have hτ0 : 0 < τ := by
      rcases eq_or_lt_of_le hτ.1 with h0 | h0
      · exfalso; apply hne0; rw [← hγeq, ← h0, seg_zero, offsetVertices_get0]
      · exact h0
    obtain ⟨ha0, hb0, hpos0⟩ := hpar 0 hj'
    set u₀ := segUnit P.L 0 hj'
    have hu₀ : ‖u₀‖ = 1 := norm_segUnit (P.isSimple.2.1 0 hj')
    have hstart_dot_u : dot2 (startCirclePt P s - z_u) u₀ = Real.sqrt (r ^ 2 - s ^ 2) := by
      unfold startCirclePt
      have hsub : z_u + Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ - z_u =
          Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ := by ring
      rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self, hu₀,
        dot2_rot90_self]; ring
    have hstart_dot_v : dot2 (startCirclePt P s - z_u) (rot90 u₀) = s := by
      unfold startCirclePt
      have hsub : z_u + Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ - z_u =
          Real.sqrt (r ^ 2 - s ^ 2) • u₀ + s • rot90 u₀ := by ring
      rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self_rot90, dot2_self,
        norm_rot90, hu₀]; ring
    set b₁ := (offsetVertices P s)[1]'(by rw [offsetVertices_length]; exact hj')
    have hdot_u_gt : Real.sqrt (r ^ 2 - s ^ 2) < dot2 (γ t - z_u) u₀ := by
      rw [← hγeq, seg_eq_add_smul, offsetVertices_get0]
      have hvec : startCirclePt P s + τ • (b₁ - startCirclePt P s) - z_u =
          (startCirclePt P s - z_u) + τ • (b₁ - startCirclePt P s) := by ring
      rw [hvec, dot2_add_left, dot2_smul_left, hstart_dot_u]
      have hpos0' : 0 < dot2 (b₁ - startCirclePt P s) u₀ := by
        simpa [b₁, offsetVertices_get0] using hpos0
      nlinarith
    have hdot_v_eq : dot2 (γ t - z_u) (rot90 u₀) = s := by
      rw [← hγeq, seg_eq_add_smul, offsetVertices_get0]
      have hvec : startCirclePt P s + τ • (b₁ - startCirclePt P s) - z_u =
          (startCirclePt P s - z_u) + τ • (b₁ - startCirclePt P s) := by ring
      rw [hvec, dot2_add_left, dot2_smul_left, hstart_dot_v]
      have hortho : dot2 (b₁ - startCirclePt P s) (rot90 u₀) = 0 := by
        have h1 : b₁ - startCirclePt P s =
            (b₁ - P.L[0]'(by omega)) - (startCirclePt P s - P.L[0]'(by omega)) := by ring
        rw [h1, dot2_sub_left, hb0,
          show dot2 (startCirclePt P s - P.L[0]'(by omega)) (rot90 u₀) = s by
            simpa [offsetVertices_get0] using ha0, sub_self]
      rw [hortho, mul_zero, add_zero]
    have hgt_u : r < ‖γ t - z_u‖ := by
      have hsq := norm_sq_ortho_decomp u₀ (γ t - z_u) hu₀
      rw [hdot_v_eq] at hsq
      have hsq_gt : r ^ 2 < ‖γ t - z_u‖ ^ 2 := by
        rw [hsq]
        have hrt : 0 ≤ Real.sqrt (r ^ 2 - s ^ 2) := Real.sqrt_nonneg _
        have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hs_le_r]
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ r ^ 2 - s ^ 2)]
      nlinarith [norm_nonneg (γ t - z_u)]
    have hgt_v : r < ‖γ t - z_v‖ := by
      set y := seg (P.L[0]'(by omega)) (P.L[1]'hj') τ
      have hy_u : ‖y - z_u‖ ≤ (5 / 4) * r := by
        have hvec : y - z_u = (1 - τ) • (P.L[0]'(by omega) - z_u) +
            τ • (P.L[1]'hj' - z_u) := by
          dsimp only [y]; rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
        rw [hvec]
        calc ‖(1 - τ) • (P.L[0]'(by omega) - z_u) + τ • (P.L[1]'hj' - z_u)‖
            ≤ ‖(1 - τ) • (P.L[0]'(by omega) - z_u)‖ + ‖τ • (P.L[1]'hj' - z_u)‖ := norm_add_le _ _
          _ = (1 - τ) * r + τ * ((5 / 4) * r) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
                Real.norm_of_nonneg hτ.1, P.start_on_sphere, P.second_on_collar]
          _ ≤ (5 / 4) * r := by nlinarith [hτ.1, hτ.2]
      have htri1 : dist z_u z_v ≤ dist z_u y + dist y z_v := dist_triangle _ _ _
      have htri2 : dist y z_v ≤ dist y (γ t) + dist (γ t) z_v := dist_triangle _ _ _
      rw [dist_comm z_u y, dist_eq_norm y z_u] at htri1
      rw [dist_comm y (γ t), dist_eq_norm (γ t) z_v] at htri2
      have hsep := P.sep
      linarith
    exact ⟨hgt_u, hgt_v⟩
  · by_cases hjl : j = P.L.length - 2
    · subst hjl
      set bm := (offsetVertices P s)[P.L.length - 2 + 1]'(by
        rw [offsetVertices_length]; exact hj')
      have hget1 : bm = endCirclePt P s := by
        dsimp [bm]
        rw [← offsetVertices_getLast P s]
        congr 1; rw [offsetVertices_length]; omega
      have hτ1 : τ < 1 := by
        rcases eq_or_lt_of_le hτ.2 with h1 | h1
        · exfalso; apply hne1; rw [← hγeq, h1, seg_one, hget1]
        · exact h1
      obtain ⟨ham, hbm, hposm⟩ := hpar (P.L.length - 2) hj'
      set um := segUnit P.L (P.L.length - 2) hj'
      have hum : ‖um‖ = 1 := norm_segUnit (P.isSimple.2.1 (P.L.length - 2) hj')
      have hend_dot_u : dot2 (endCirclePt P s - z_v) um = -Real.sqrt (r ^ 2 - s ^ 2) := by
        unfold endCirclePt
        have hsub : z_v - Real.sqrt (r ^ 2 - s ^ 2) • um + s • rot90 um - z_v =
            -(Real.sqrt (r ^ 2 - s ^ 2) • um) + s • rot90 um := by ring
        rw [hsub, dot2_add_left, dot2_neg_left, dot2_smul_left, dot2_smul_left, dot2_self, hum,
          dot2_rot90_self]; ring
      have hend_dot_v : dot2 (endCirclePt P s - z_v) (rot90 um) = s := by
        unfold endCirclePt
        have hsub : z_v - Real.sqrt (r ^ 2 - s ^ 2) • um + s • rot90 um - z_v =
            -(Real.sqrt (r ^ 2 - s ^ 2) • um) + s • rot90 um := by ring
        rw [hsub, dot2_add_left, dot2_neg_left, dot2_smul_left, dot2_smul_left,
          dot2_self_rot90, dot2_self, norm_rot90, hum]; ring
      have hdot_u_lt : dot2 (γ t - z_v) um < -Real.sqrt (r ^ 2 - s ^ 2) := by
        rw [← hγeq]
        set am := (offsetVertices P s)[P.L.length - 2]'(by rw [offsetVertices_length]; omega)
        have hvec : seg am (endCirclePt P s) τ - z_v =
            (endCirclePt P s - z_v) - (1 - τ) • (endCirclePt P s - am) := by
          rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
        have hγ' : seg am bm τ = seg am (endCirclePt P s) τ := by rw [hget1]
        rw [hγ', hvec, dot2_sub_left, dot2_smul_left, hend_dot_u]
        have hposm' : 0 < dot2 (endCirclePt P s - am) um := by
          change 0 < dot2 (bm - am) um at hposm; rwa [hget1] at hposm
        nlinarith
      have hdot_v_eq : dot2 (γ t - z_v) (rot90 um) = s := by
        rw [← hγeq]
        set am := (offsetVertices P s)[P.L.length - 2]'(by rw [offsetVertices_length]; omega)
        have hvec : seg am (endCirclePt P s) τ - z_v =
            (endCirclePt P s - z_v) - (1 - τ) • (endCirclePt P s - am) := by
          rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
        have hγ' : seg am bm τ = seg am (endCirclePt P s) τ := by rw [hget1]
        rw [hγ', hvec, dot2_sub_left, dot2_smul_left, hend_dot_v]
        have hortho : dot2 (endCirclePt P s - am) (rot90 um) = 0 := by
          have h1 : endCirclePt P s - am =
              (endCirclePt P s - P.L[P.L.length - 2]'(by omega)) -
              (am - P.L[P.L.length - 2]'(by omega)) := by ring
          have hbm' : dot2 (endCirclePt P s - P.L[P.L.length - 2]'(by omega)) (rot90 um) = s := by
            change dot2 (bm - P.L[P.L.length - 2]'(by omega)) (rot90 um) = s at hbm
            rwa [hget1] at hbm
          rw [h1, dot2_sub_left, hbm', ham, sub_self]
        rw [hortho, mul_zero, sub_zero]
      have hgt_v : r < ‖γ t - z_v‖ := by
        have hsq := norm_sq_ortho_decomp um (γ t - z_v) hum
        rw [hdot_v_eq] at hsq
        have hsq_gt : r ^ 2 < ‖γ t - z_v‖ ^ 2 := by
          rw [hsq]
          have hrt : 0 ≤ Real.sqrt (r ^ 2 - s ^ 2) := Real.sqrt_nonneg _
          have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hs_le_r]
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ r ^ 2 - s ^ 2)]
        nlinarith [norm_nonneg (γ t - z_v)]
      have hgt_u : r < ‖γ t - z_u‖ := by
        set y := seg (P.L[P.L.length - 2]'(by omega)) (P.L[P.L.length - 2 + 1]'hj') τ
        have hlast_idx : P.L[P.L.length - 2 + 1]'hj' = P.L[P.L.length - 1]'(by omega) := by
          congr 1; omega
        have hy_v : ‖y - z_v‖ ≤ (5 / 4) * r := by
          have hvec : y - z_v = (1 - τ) • (P.L[P.L.length - 2]'(by omega) - z_v) +
              τ • (P.L[P.L.length - 1]'(by omega) - z_v) := by
            have hy' : y =
                seg (P.L[P.L.length - 2]'(by omega)) (P.L[P.L.length - 1]'(by omega)) τ := by
              simp [y, hlast_idx]
            rw [hy', seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
          rw [hvec]
          calc ‖(1 - τ) • (P.L[P.L.length - 2]'(by omega) - z_v) +
                τ • (P.L[P.L.length - 1]'(by omega) - z_v)‖
              ≤ ‖(1 - τ) • (P.L[P.L.length - 2]'(by omega) - z_v)‖ +
                ‖τ • (P.L[P.L.length - 1]'(by omega) - z_v)‖ := norm_add_le _ _
            _ = (1 - τ) * ((5 / 4) * r) + τ * r := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
                  Real.norm_of_nonneg hτ.1, P.penult_on_collar, P.end_on_sphere]
            _ ≤ (5 / 4) * r := by nlinarith [hτ.1, hτ.2]
        have htri1 : dist z_u z_v ≤ dist z_u y + dist y z_v := dist_triangle _ _ _
        have htri2 : dist z_u y ≤ dist z_u (γ t) + dist (γ t) y := dist_triangle _ _ _
        rw [dist_eq_norm y z_v] at htri1
        rw [dist_comm z_u (γ t), dist_eq_norm (γ t) z_u] at htri2
        have hsep := P.sep
        linarith
      exact ⟨hgt_u, hgt_v⟩
    · set y := seg (P.L[j]'(Nat.lt_of_succ_lt hj')) (P.L[j + 1]'hj') τ
      have hy_u : (5 / 4) * r ≤ ‖y - z_u‖ :=
        P.interior_outside_u j (by omega) (by omega) y ⟨τ, hτ, rfl⟩
      have hy_v : (5 / 4) * r ≤ ‖y - z_v‖ :=
        P.interior_outside_v j (by omega) (by omega) y ⟨τ, hτ, rfl⟩
      have htri_u : dist y z_u ≤ dist y (γ t) + dist (γ t) z_u := dist_triangle _ _ _
      have htri_v : dist y z_v ≤ dist y (γ t) + dist (γ t) z_v := dist_triangle _ _ _
      rw [dist_comm y (γ t), dist_eq_norm y z_u, dist_eq_norm (γ t) z_u] at htri_u
      rw [dist_comm y (γ t), dist_eq_norm y z_v, dist_eq_norm (γ t) z_v] at htri_v
      exact ⟨by linarith, by linarith⟩

private lemma offsetLanes_disjoint {z_u z_v : ℂ} {r Bmax d_na s₁ s₂ : ℝ}
    (P : SimpleRadialPolyline z_u z_v r)
    (hdna_pos : 0 < d_na)
    (hdna : ∀ (i j : ℕ) (hi : i + 1 < P.L.length) (hj : j + 1 < P.L.length), i + 2 ≤ j →
      ∀ x ∈ segSet (P.L[i]'(Nat.lt_of_succ_lt hi)) (P.L[i + 1]'hi),
      ∀ y ∈ segSet (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj), d_na ≤ dist x y)
    (hdisp1 : ∀ (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist (seg ((offsetVertices P s₁)[j]'(by rw [offsetVertices_length]; omega))
                ((offsetVertices P s₁)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
           (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s₁| * Bmax)
    (hdisp2 : ∀ (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist (seg ((offsetVertices P s₂)[j]'(by rw [offsetVertices_length]; omega))
                ((offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
           (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s₂| * Bmax)
    (hpar1 : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s₁)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s₁)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₁ ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₁ ∧
      0 < dot2 (b - a) u)
    (hpar2 : ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s₂)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₂ ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s₂ ∧
      0 < dot2 (b - a) u)
    (hs1B : |s₁| * Bmax ≤ d_na / 4) (hs2B : |s₂| * Bmax ≤ d_na / 4) (hne : s₁ ≠ s₂) :
    Disjoint (polyRange (offsetVertices P s₁)) (polyRange (offsetVertices P s₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases Set.mem_iUnion.mp hx₁ with ⟨⟨i, hi⟩, hxi⟩
  rcases Set.mem_iUnion.mp hx₂ with ⟨⟨j, hj⟩, hxj⟩
  have hi' : i + 1 < P.L.length := by rw [offsetVertices_length] at hi; omega
  have hj' : j + 1 < P.L.length := by rw [offsetVertices_length] at hj; omega
  by_cases hij : i = j
  · subst hij
    rcases hxi with ⟨t₁, ht₁, rfl⟩
    rcases hxj with ⟨t₂, ht₂, htx⟩
    obtain ⟨ha1, hb1, _⟩ := hpar1 i hi'
    obtain ⟨ha2, hb2, _⟩ := hpar2 i hi'
    set u := segUnit P.L i hi'
    have hdot_seg : ∀ (s : ℝ) (a b : ℂ) (t : ℝ),
        dot2 (a - P.L[i]'(Nat.lt_of_succ_lt hi')) (rot90 u) = s →
        dot2 (b - P.L[i]'(Nat.lt_of_succ_lt hi')) (rot90 u) = s →
        dot2 (seg a b t - P.L[i]'(Nat.lt_of_succ_lt hi')) (rot90 u) = s := by
      intro s a b t ha hb
      have hsub : seg a b t - P.L[i]'(Nat.lt_of_succ_lt hi') =
          (1 - t) • (a - P.L[i]'(Nat.lt_of_succ_lt hi')) +
          t • (b - P.L[i]'(Nat.lt_of_succ_lt hi')) := by
        rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
      rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, ha, hb]; ring
    have hd1 := hdot_seg s₁ _ _ t₁ ha1 hb1
    have hd2 := hdot_seg s₂ _ _ t₂ ha2 hb2
    rw [← htx] at hd1
    exact hne (hd1.symm.trans hd2)
  · by_cases hij1 : i + 1 = j
    · subst hij1
      exact Set.disjoint_left.mp (offsetAdj_disjoint P hpar1 hpar2 hne i hj') hxi hxj
    · by_cases hji1 : j + 1 = i
      · subst hji1
        exact Set.disjoint_left.mp (offsetAdj_disjoint P hpar2 hpar1 hne.symm j hi') hxj hxi
      · rcases hxi with ⟨t₁, ht₁, rfl⟩
        rcases hxj with ⟨t₂, ht₂, htx⟩
        have hd1 := hdisp1 i hi' t₁ ht₁
        have hd2 := hdisp2 j hj' t₂ ht₂
        rw [← htx] at hd1
        have hna : d_na ≤ dist (seg (P.L[i]'(Nat.lt_of_succ_lt hi')) (P.L[i + 1]'hi') t₁)
            (seg (P.L[j]'(Nat.lt_of_succ_lt hj')) (P.L[j + 1]'hj') t₂) := by
          by_cases hlt : i + 2 ≤ j
          · exact hdna i j hi' hj' hlt _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
          · rw [dist_comm]
            exact hdna j i hj' hi' (by omega) _ ⟨t₂, ht₂, rfl⟩ _ ⟨t₁, ht₁, rfl⟩
        set pj := seg ((offsetVertices P s₂)[j]'(by rw [offsetVertices_length]; omega))
          ((offsetVertices P s₂)[j + 1]'(by rw [offsetVertices_length]; exact hj')) t₂
        have htri := dist_triangle
          (seg (P.L[i]'(Nat.lt_of_succ_lt hi')) (P.L[i + 1]'hi') t₁)
          pj
          (seg (P.L[j]'(Nat.lt_of_succ_lt hj')) (P.L[j + 1]'hj') t₂)
        rw [dist_comm (seg (P.L[i]'(Nat.lt_of_succ_lt hi')) (P.L[i + 1]'hi') t₁) pj] at htri
        linarith

/-! ### 3. Main Parallel Offset Tube Theorem -/

/-- Parallel offset tube theorem for a `SimpleRadialPolyline`: there exists `ε > 0` (at most
`min ε_max (r / 4)`) such that for every `s ∈ [-ε, ε]`, `offsetLanePath P s` is injective, its
open interior lies strictly outside `closedBall z_u r ∪ closedBall z_v r`, every point on it is
within `< ρ` of `polyRange P.L`, and distinct lanes `s₁ ≠ s₂` are completely disjoint. -/
theorem exists_offset_lane_width {z_u z_v : ℂ} {r ρ ε_max : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hεmax : 0 < ε_max)
    (P : SimpleRadialPolyline z_u z_v r) :
    ∃ ε > 0, ε ≤ ε_max ∧ ε ≤ r / 4 ∧
      (∀ s, |s| ≤ ε → IsSimplePolyline (offsetVertices P s)) ∧
      (∀ s, |s| ≤ ε → ∀ x ∈ polyRange (offsetVertices P s),
        ∃ y ∈ polyRange P.L, dist x y < ρ) ∧
      (∀ s, |s| ≤ ε →
        ∀ t ∈ Set.Ioo (0 : I) 1,
          r < ‖offsetLanePath P s t - z_u‖ ∧ r < ‖offsetLanePath P s t - z_v‖) ∧
      (∀ s₁ s₂, |s₁| ≤ ε → |s₂| ≤ ε → s₁ ≠ s₂ →
        Disjoint (polyRange (offsetVertices P s₁)) (polyRange (offsetVertices P s₂))) := by
  have hge4 := P.length_ge
  classical
  let bNorm : Fin P.L.length → ℝ := fun j ↦
    if h : 1 ≤ j.1 ∧ j.1 + 1 < P.L.length then ‖bisectorVec P.L j.1 h.1 h.2‖ else 0
  let Bmax : ℝ := 2 + ∑ j : Fin P.L.length, bNorm j
  have hBmax_ge2 : 2 ≤ Bmax := by
    have hnn : 0 ≤ ∑ j : Fin P.L.length, bNorm j :=
      Finset.sum_nonneg fun j _ ↦ by dsimp [bNorm]; split_ifs <;> positivity
    linarith
  have hBmax_pos : 0 < Bmax := by linarith
  have hbNorm_le : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < P.L.length),
      ‖bisectorVec P.L j hj1 hj2‖ ≤ Bmax := by
    intro j hj1 hj2
    have hle := Finset.single_le_sum (f := bNorm)
      (fun k _ ↦ by dsimp [bNorm]; split_ifs <;> positivity)
      (Finset.mem_univ (⟨j, by omega⟩ : Fin P.L.length))
    have heq : bNorm ⟨j, by omega⟩ = ‖bisectorVec P.L j hj1 hj2‖ := by simp [bNorm, hj1, hj2]
    linarith
  have hex_len : ∃ d_len > 0, ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      d_len ≤ ‖P.L[j + 1]'hj - P.L[j]'(Nat.lt_of_succ_lt hj)‖ := by
    let S : Finset (Fin (P.L.length - 1)) := Finset.univ
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨S.inf' hSne (fun j ↦ ‖P.L[j.1 + 1]'(by omega) - P.L[j.1]'(by omega)‖), ?_, ?_⟩
    · change 0 < S.inf' hSne _
      rw [Finset.lt_inf'_iff]; intro j _
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (P.isSimple.2.1 j.1 (by omega)).symm)
    · intro j hj; exact Finset.inf'_le _ (Finset.mem_univ (⟨j, by omega⟩ : Fin (P.L.length - 1)))
  obtain ⟨d_len, hdlen_pos, hdlen⟩ := hex_len
  have hex_nonadj : ∃ d_na > 0, ∀ (i j : ℕ) (hi : i + 1 < P.L.length) (hj : j + 1 < P.L.length),
      i + 2 ≤ j → ∀ x ∈ segSet (P.L[i]'(Nat.lt_of_succ_lt hi)) (P.L[i + 1]'hi),
        ∀ y ∈ segSet (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj), d_na ≤ dist x y := by
    let pairs : Finset (Fin (P.L.length - 1) × Fin (P.L.length - 1)) :=
      Finset.univ.filter (fun p ↦ p.1.1 + 2 ≤ p.2.1)
    have hpair_d : ∀ p ∈ pairs, ∃ δ > 0,
        ∀ x ∈ segSet (P.L[p.1.1]'(by omega)) (P.L[p.1.1 + 1]'(by omega)),
        ∀ y ∈ segSet (P.L[p.2.1]'(by omega)) (P.L[p.2.1 + 1]'(by omega)), δ ≤ dist x y := by
      intro p hp
      have hij : p.1.1 + 2 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
      exact exists_pos_dist_of_disjoint_compact (isCompact_segSet _ _) (isCompact_segSet _ _)
        (P.isSimple.2.2.2 p.1.1 p.2.1 (by omega) (by omega) hij)
    by_cases hne : pairs.Nonempty
    · choose f hf_pos hf_le using fun p (hp : p ∈ pairs) ↦ hpair_d p hp
      refine ⟨pairs.inf' hne (fun p ↦ if hp : p ∈ pairs then f p hp else 1), ?_, ?_⟩
      · change 0 < pairs.inf' hne _
        rw [Finset.lt_inf'_iff]; intro p hp
        simp only [hp, ↓reduceDIte]; exact hf_pos p hp
      · intro i j hi hj hij x hx y hy
        let p : Fin (P.L.length - 1) × Fin (P.L.length - 1) := (⟨i, by omega⟩, ⟨j, by omega⟩)
        have hp : p ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hle := Finset.inf'_le (fun p ↦ if hp : p ∈ pairs then f p hp else 1) hp
        simp only [hp, ↓reduceDIte] at hle
        exact hle.trans (hf_le p hp x hx y hy)
    · refine ⟨1, one_pos, fun i j hi hj hij ↦ ?_⟩
      exfalso
      exact hne ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨d_na, hdna_pos, hdna⟩ := hex_nonadj
  let ε : ℝ := min ε_max (min (r / 4) (min (r / (16 * Bmax))
    (min (d_len / (4 * Bmax)) (min (d_na / (4 * Bmax)) (ρ / (2 * Bmax))))))
  have hε_pos : 0 < ε := by
    apply lt_min hεmax; apply lt_min (by positivity); apply lt_min (by positivity)
    apply lt_min (by positivity); apply lt_min (by positivity) (by positivity)
  have hε_max : ε ≤ ε_max := min_le_left _ _
  have hε_r4 : ε ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_B_r : ε * Bmax ≤ r / 16 := by
    have h1 : ε ≤ r / (16 * Bmax) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Bmax)).mp h1
    linarith
  have hε_B_len : ε * Bmax ≤ d_len / 4 := by
    have h1 : ε ≤ d_len / (4 * Bmax) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Bmax)).mp h1
    linarith
  have hε_B_na : ε * Bmax ≤ d_na / 4 := by
    have h1 : ε ≤ d_na / (4 * Bmax) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Bmax)).mp h1
    linarith
  have hε_B_rho : ε * Bmax < ρ := by
    have h1 : ε ≤ ρ / (2 * Bmax) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Bmax)).mp h1
    linarith
  have hvtx : ∀ s, |s| ≤ ε → ∀ (j : ℕ) (hj : j < P.L.length),
      dist ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; exact hj)) (P.L[j]'hj) ≤
        |s| * Bmax := fun s hs ↦
    offsetVertices_disp hr P hBmax_ge2 hbNorm_le (hs.trans hε_r4)
  have hdisp : ∀ s, |s| ≤ ε → ∀ (j : ℕ) (hj : j + 1 < P.L.length) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 →
      dist (seg ((offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega))
                ((offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)) t)
           (seg (P.L[j]'(Nat.lt_of_succ_lt hj)) (P.L[j + 1]'hj) t) ≤ |s| * Bmax := fun s hs ↦
    offsetSeg_disp P (hvtx s hs)
  have hpar : ∀ s, |s| ≤ ε → ∀ (j : ℕ) (hj : j + 1 < P.L.length),
      let a := (offsetVertices P s)[j]'(by rw [offsetVertices_length]; omega)
      let b := (offsetVertices P s)[j + 1]'(by rw [offsetVertices_length]; exact hj)
      let u := segUnit P.L j hj
      dot2 (a - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      dot2 (b - P.L[j]'(Nat.lt_of_succ_lt hj)) (rot90 u) = s ∧
      0 < dot2 (b - a) u := fun s hs ↦
    offsetSeg_parallel P hdlen (hvtx s hs)
      ((mul_le_mul_of_nonneg_right hs (le_of_lt hBmax_pos)).trans hε_B_len)
  have hsimple : ∀ s, |s| ≤ ε → IsSimplePolyline (offsetVertices P s) := fun s hs ↦
    offsetVertices_isSimple P hdna_pos hdna (hdisp s hs) (hpar s hs)
      ((mul_le_mul_of_nonneg_right hs (le_of_lt hBmax_pos)).trans hε_B_na)
  refine ⟨ε, hε_pos, hε_max, hε_r4, hsimple, ?_, ?_, ?_⟩
  · intro s hs x hx
    rcases Set.mem_iUnion.mp hx with ⟨⟨j, hj⟩, ⟨t, ht, rfl⟩⟩
    have hj' : j + 1 < P.L.length := by rw [offsetVertices_length] at hj; omega
    refine ⟨seg (P.L[j]'(Nat.lt_of_succ_lt hj')) (P.L[j + 1]'hj') t,
      Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, ⟨t, ht, rfl⟩⟩, ?_⟩
    exact (hdisp s hs j hj' t ht).trans_lt
      ((mul_le_mul_of_nonneg_right hs (le_of_lt hBmax_pos)).trans_lt hε_B_rho)
  · intro s hs t ht
    exact offsetLanePath_interior_outside hr P (hs.trans hε_r4)
      ((mul_le_mul_of_nonneg_right hs (le_of_lt hBmax_pos)).trans hε_B_r)
      (hsimple s hs) (hdisp s hs) (hpar s hs) t ht
  · intro s₁ s₂ hs₁ hs₂ hne
    exact offsetLanes_disjoint P hdna_pos hdna (hdisp s₁ hs₁) (hdisp s₂ hs₂)
      (hpar s₁ hs₁) (hpar s₂ hs₂)
      ((mul_le_mul_of_nonneg_right hs₁ (le_of_lt hBmax_pos)).trans hε_B_na)
      ((mul_le_mul_of_nonneg_right hs₂ (le_of_lt hBmax_pos)).trans hε_B_na) hne

end PolylineTubes

end

end Papers.arxiv_2403_04905

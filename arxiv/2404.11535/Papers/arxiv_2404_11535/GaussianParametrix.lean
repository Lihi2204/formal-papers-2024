module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.GraphDistance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dilated Gaussian Parametrix (Proposition 7 and Volume Doubling)

Formalizes Section 6.2 (`\label{sec: ex of param}`, `main.tex:1045–1151`), Section 7.3
(`main.tex:1207–1234`), and Section 1.2.3 (`main.tex:284–291`) of `arXiv:2404.11535v1`:

- **Dilated Gaussian parametrix (`\eqref{eq. defn param exp}`)**: `gaussianParametrix` and its
  kernel/regularity API (`gaussianParametrix_of_pos`, `gaussianParametrix_zero`,
  `gaussianParametrix_nonneg`, `gaussianParametrix_symm`).
- **Proposition 7 (`\label{prop. Gaussian parametrix}`)**:
  `isParametrix_gaussianParametrix_of_combLowerBound` under `(G1)`, `(G2)`, and `(G3')`, with
  specializations to `combGraphDist`, `normalizedCombGraphDist`, `degenerateConductanceDist`,
  `laplacianAdaptedDist`, and `edgeWeightedGraphDist`.
- **Section 7.3 under Volume Doubling `(V1)`**: `volumeBall`, `IsVolumeDoubling`, and
  `isParametrix_gaussianParametrix_of_volumeDoubling` under `(G1)`, `(G2)`, `(G3)`, and `(V1)`.
- **Section 1.2.3 Gaussian heat kernel expansion**: `gaussianHeatKernel_eq` and
  `gaussianHeatKernel_eq_of_combLowerBound`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. Dilated Gaussian Parametrix (`\eqref{eq. defn param exp}`, Proposition 7, `(V1)`) -/

section GaussianParametrix

/-- **Dilated Gaussian kernel** $H_d$ (`\eqref{eq. defn param exp}`, `main.tex:1051–1057`). -/
noncomputable def gaussianParametrix {V : Type*} (θ : V → ℝ) (d : V → V → ℝ)
    (x y : V) (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then (if x = y then (θ x)⁻¹ else 0)
    else (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-(θ x * θ y * d x y ^ 2) / t)

lemma gaussianParametrix_def {V : Type*} (θ : V → ℝ) (d : V → V → ℝ) (x y : V) (t : ℝ) :
    gaussianParametrix θ d x y t = by
      classical
      exact if t ≤ 0 then (if x = y then (θ x)⁻¹ else 0)
        else (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-(θ x * θ y * d x y ^ 2) / t) := rfl

lemma gaussianParametrix_of_nonpos {V : Type*} (θ : V → ℝ) (d : V → V → ℝ)
    (x y : V) {t : ℝ} (ht : t ≤ 0) :
    gaussianParametrix θ d x y t = by classical exact if x = y then (θ x)⁻¹ else 0 := by
  classical rw [gaussianParametrix_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

lemma gaussianParametrix_zero {V : Type*} (θ : V → ℝ) (d : V → V → ℝ) (x y : V) :
    gaussianParametrix θ d x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0 :=
  gaussianParametrix_of_nonpos θ d x y le_rfl

lemma gaussianParametrix_of_pos {V : Type*} (θ : V → ℝ) (d : V → V → ℝ)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    gaussianParametrix θ d x y t =
      (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-(θ x * θ y * d x y ^ 2) / t) := by
  classical rw [gaussianParametrix_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

lemma gaussianParametrix_nonneg {V : Type*} {θ : V → ℝ} (hθ : ∀ x : V, 0 < θ x)
    (d : V → V → ℝ) (x y : V) (t : ℝ) : 0 ≤ gaussianParametrix θ d x y t := by
  classical rw [gaussianParametrix_def]; split_ifs
  · exact inv_nonneg.mpr (hθ x).le
  · exact le_rfl
  · positivity

lemma gaussianParametrix_symm {V : Type*} (θ : V → ℝ) {d : V → V → ℝ}
    (hd : ∀ x y : V, d x y = d y x) (x y : V) (t : ℝ) :
    gaussianParametrix θ d x y t = gaussianParametrix θ d y x t := by
  classical
  rw [gaussianParametrix_def, gaussianParametrix_def]
  split_ifs with ht hxy hyx hyx
  · subst hxy; rfl
  · exact absurd hxy.symm hyx
  · exact absurd hyx.symm hxy
  · rfl
  · rw [mul_comm (θ x) (θ y), hd x y]

private lemma gaussianParametrix_diag_eq {V : Type*} {θ : V → ℝ} {d : V → V → ℝ}
    (hθ : ∀ z : V, 0 < θ z) (hd0 : ∀ z : V, d z z = 0) (x : V) (t : ℝ) :
    gaussianParametrix θ d x x t = (θ x)⁻¹ := by
  rcases le_or_gt t 0 with ht | ht
  · classical simp [gaussianParametrix_of_nonpos θ d x x ht]
  · rw [gaussianParametrix_of_pos θ d x x ht]; simp [hd0 x, Real.sqrt_mul_self (hθ x).le]

private lemma exp_neg_div_le_div {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c / t) ≤ t / c := by
  have h1 : c / t ≤ Real.exp (c / t) := by linarith [Real.add_one_le_exp (c / t)]
  rw [le_div_iff₀ hc]
  calc Real.exp (-c / t) * c = Real.exp (-(c / t)) * (c / t) * t := by
        rw [neg_div]; field_simp [ht.ne']
    _ ≤ Real.exp (-(c / t)) * Real.exp (c / t) * t := by gcongr
    _ = t := by rw [← Real.exp_add]; simp

private lemma exp_neg_sq_mul_le {u c : ℝ} (hc : 0 < c) :
    u * Real.exp (-c * u ^ 2) ≤ (Real.sqrt c)⁻¹ := by
  set s : ℝ := Real.sqrt c * u
  have hsq : s ^ 2 = c * u ^ 2 := by dsimp only [s]; rw [mul_pow, Real.sq_sqrt hc.le]
  have h1 : s ≤ Real.exp (s ^ 2) := by
    nlinarith [Real.add_one_le_exp (s ^ 2), sq_nonneg (s - 1)]
  have h2 : s * Real.exp (-c * u ^ 2) ≤ 1 := by
    rw [show -c * u ^ 2 = -(s ^ 2) by rw [hsq]; ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
    exact h1
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  calc u * Real.exp (-c * u ^ 2)
      = (Real.sqrt c)⁻¹ * (s * Real.exp (-c * u ^ 2)) := by
        dsimp only [s]; field_simp [hsqrt_pos.ne']
    _ ≤ (Real.sqrt c)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsqrt_pos.le)
    _ = (Real.sqrt c)⁻¹ := mul_one _

private lemma sq_mul_exp_neg_le_four {z : ℝ} (hz : 0 ≤ z) : z ^ 2 * Real.exp (-z) ≤ 4 := by
  have h1 : z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
  have h2 : (z / 2) ^ 2 ≤ Real.exp z := by
    calc (z / 2) ^ 2 ≤ (Real.exp (z / 2)) ^ 2 := by nlinarith
      _ = Real.exp (z / 2 + z / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp z := by ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]; linarith

private lemma exp_neg_div_mul_div_sq_le_linear {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c / t) * (c / t ^ 2) ≤ (27 / c ^ 2) * t := by
  set z : ℝ := c / t
  have hz : 0 ≤ z := div_nonneg hc.le ht.le
  have h1 : z / 3 ≤ Real.exp (z / 3) := by linarith [Real.add_one_le_exp (z / 3)]
  have h2 : (z / 3) ^ 3 ≤ Real.exp z := by
    have hsq : (z / 3) ^ 2 ≤ (Real.exp (z / 3)) ^ 2 := by nlinarith
    calc (z / 3) ^ 3 = (z / 3) ^ 2 * (z / 3) := by ring
      _ ≤ (Real.exp (z / 3)) ^ 2 * Real.exp (z / 3) :=
          mul_le_mul hsq h1 (by positivity) (sq_nonneg _)
      _ = Real.exp z := by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h27 : z ^ 3 * Real.exp (-z) ≤ 27 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]; linarith
  have heq : Real.exp (-c / t) * (c / t ^ 2) = (t / c ^ 2) * (z ^ 3 * Real.exp (-z)) := by
    dsimp only [z]; rw [neg_div]; field_simp [hc.ne', ht.ne']
  rw [heq]; exact (mul_le_mul_of_nonneg_left h27 (by positivity)).trans_eq (by ring)

private lemma deriv_gaussianParametrix_of_pos {V : Type*} (θ : V → ℝ) (d : V → V → ℝ)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ gaussianParametrix θ d x y s) t =
      (Real.sqrt (θ x * θ y))⁻¹ *
        (Real.exp (-(θ x * θ y * d x y ^ 2) / t) * ((θ x * θ y * d x y ^ 2) / t ^ 2)) := by
  set c : ℝ := θ x * θ y * d x y ^ 2
  have h_ev : (fun s ↦ gaussianParametrix θ d x y s) =ᶠ[nhds t]
      fun s ↦ (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-c / s) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
      gaussianParametrix_of_pos θ d x y hs
  have h_div : HasDerivAt (fun s : ℝ ↦ -c / s) (c / t ^ 2) t := by
    simp_rw [div_eq_mul_inv]
    refine (((hasDerivAt_id' t).inv ht.ne').const_mul (-c)).congr_deriv ?_
    simp [div_eq_mul_inv]
  rw [Filter.EventuallyEq.deriv_eq h_ev]
  exact (((Real.hasDerivAt_exp (-c / t)).comp t h_div).const_mul _).deriv

private lemma inv_sqrt_mul_le_inv_eta {V : Type*} {θ : V → ℝ} {η : ℝ}
    [hη : HasVertexWeightLowerBound θ η] (x y : V) :
    (Real.sqrt (θ x * θ y))⁻¹ ≤ η⁻¹ :=
  inv_anti₀ hη.lower_pos ((Real.sqrt_mul_self hη.lower_pos.le).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [hη.lower_pos, hη.lt_apply x, hη.lt_apply y])))

private lemma gaussianParametrix_le_inv_eta {V : Type*} {θ : V → ℝ} {η : ℝ}
    [hη : HasVertexWeightLowerBound θ η] (d : LowerBoundedGraphMetric V)
    (x y : V) (t : ℝ) : gaussianParametrix θ d.dist x y t ≤ η⁻¹ := by
  classical
  have hθ : ∀ z, 0 < θ z := fun z ↦ hη.lower_pos.trans (hη.lt_apply z)
  rw [gaussianParametrix_def]
  split_ifs with ht hxy
  · exact inv_θ_le x
  · exact inv_nonneg.mpr hη.lower_pos.le
  · have hexp : Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t) ≤ 1 := by
      rw [Real.exp_le_one_iff, div_le_iff₀ (not_le.mp ht), zero_mul, neg_nonpos]
      exact mul_nonneg (mul_nonneg (hθ x).le (hθ y).le) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      ((mul_one _).trans_le (inv_sqrt_mul_le_inv_eta (η := η) x y))

private lemma gaussianParametrix_mono_time {V : Type*} {θ : V → ℝ}
    (hθ : ∀ z : V, 0 < θ z) (d : LowerBoundedGraphMetric V)
    (x y : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gaussianParametrix θ d.dist x y s ≤ gaussianParametrix θ d.dist x y t := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · by_cases hxy : x = y
    · subst hxy; simp [gaussianParametrix_diag_eq hθ d.dist_self]
    · rw [gaussianParametrix_zero]
      classical rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      exact gaussianParametrix_nonneg hθ d.dist x y t
  · rw [gaussianParametrix_of_pos θ d.dist x y hs_pos,
      gaussianParametrix_of_pos θ d.dist x y (hs_pos.trans_le hst)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (hθ x).le (hθ y).le) (sq_nonneg _)) hs_pos hst

private lemma abs_deriv_gaussianParametrix_le {V : Type*} {θ : V → ℝ} {η : ℝ}
    [hη : HasVertexWeightLowerBound θ η] (d : LowerBoundedGraphMetric V)
    (x y : V) {s : ℝ} (t₀ : ℝ) (hs : 0 < s) (hst₀ : s < t₀) :
    |deriv (fun u ↦ gaussianParametrix θ d.dist x y u) s| ≤
      (16 / (η ^ 2 * d.delta ^ 2)) * gaussianParametrix θ d.dist x y (2 * t₀) := by
  have hη_pos : 0 < η := hη.lower_pos
  have hδ_pos : 0 < d.delta := d.delta_pos
  rw [deriv_gaussianParametrix_of_pos θ d.dist x y hs]
  by_cases hxy : x = y
  · subst hxy
    rw [d.dist_self x, zero_pow two_ne_zero, mul_zero, zero_div, mul_zero, mul_zero, abs_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (gaussianParametrix_nonneg (fun z ↦ hη_pos.trans (hη.lt_apply z)) d.dist x x (2 * t₀))
  · set c : ℝ := θ x * θ y * d.dist x y ^ 2
    have hc_min : η ^ 2 * d.delta ^ 2 ≤ c := by
      have h1 : η ^ 2 ≤ θ x * θ y := by nlinarith [hη.lt_apply x, hη.lt_apply y]
      have h2 : d.delta ^ 2 ≤ d.dist x y ^ 2 := by nlinarith [d.delta_le_of_ne x y hxy]
      dsimp only [c]; nlinarith [sq_pos_of_pos hη_pos, sq_pos_of_pos hδ_pos]
    have hc_pos : 0 < c := (mul_pos (sq_pos_of_pos hη_pos) (sq_pos_of_pos hδ_pos)).trans_le hc_min
    have h_split : Real.exp (-c / s) * (c / s ^ 2) =
        (4 / c) * ((c / (2 * s)) ^ 2 * Real.exp (-(c / (2 * s)))) * Real.exp (-(c / (2 * s))) := by
      have hexp : Real.exp (-c / s) = Real.exp (-(c / (2 * s))) * Real.exp (-(c / (2 * s))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hc_pos.ne', hs.ne']; ring
    have h4 := sq_mul_exp_neg_le_four (by positivity : 0 ≤ c / (2 * s))
    have h4c : 4 / c ≤ 4 / (η ^ 2 * d.delta ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (sq_pos_of_pos hη_pos) (sq_pos_of_pos hδ_pos)) hc_min
    have hexp_t₀ : Real.exp (-(c / (2 * s))) ≤ Real.exp (-c / (2 * t₀)) := by
      rw [neg_div, Real.exp_le_exp, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
    rw [abs_of_nonneg (by positivity), gaussianParametrix_of_pos θ d.dist x y (by linarith)]
    calc (Real.sqrt (θ x * θ y))⁻¹ * (Real.exp (-c / s) * (c / s ^ 2))
        ≤ (Real.sqrt (θ x * θ y))⁻¹ *
            ((16 / (η ^ 2 * d.delta ^ 2)) * Real.exp (-c / (2 * t₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          rw [h_split]
          calc (4 / c) * ((c / (2 * s)) ^ 2 * Real.exp (-(c / (2 * s)))) *
                  Real.exp (-(c / (2 * s)))
              ≤ (4 / (η ^ 2 * d.delta ^ 2)) * 4 * Real.exp (-c / (2 * t₀)) := by gcongr
            _ = (16 / (η ^ 2 * d.delta ^ 2)) * Real.exp (-c / (2 * t₀)) := by ring
      _ = (16 / (η ^ 2 * d.delta ^ 2)) *
            ((Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-c / (2 * t₀))) := by ring

private lemma summable_nonneg_iff_tsum_ofReal {α : Type*} {a : α → ℝ} (ha : ∀ x, 0 ≤ a x) :
    Summable a ↔ (∑' x : α, ENNReal.ofReal (a x)) ≠ ⊤ := by
  let b : α → ℝ≥0 := fun x ↦ ⟨a x, ha x⟩
  have hb : (fun x ↦ ENNReal.ofReal (a x)) = fun x ↦ (b x : ℝ≥0∞) :=
    funext fun x ↦ by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hb, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; exact Iff.rfl

private lemma summable_and_tsum_comm_nonneg {α β : Type*} {f : α → β → ℝ}
    (hf_nn : ∀ a b, 0 ≤ f a b) (hf_row : ∀ a, Summable (f a))
    (hf_outer : Summable (fun a ↦ ∑' b, f a b)) :
    (∀ b, Summable (fun a ↦ f a b)) ∧ Summable (fun b ↦ ∑' a, f a b) ∧
      (∑' b, ∑' a, f a b) = ∑' a, ∑' b, f a b := by
  have h_tot : (∑' a, ∑' b, ENNReal.ofReal (f a b)) ≠ ⊤ := by
    have h1 : (fun a ↦ ∑' b, ENNReal.ofReal (f a b)) = fun a ↦ ENNReal.ofReal (∑' b, f a b) :=
      funext fun a ↦ (ENNReal.ofReal_tsum_of_nonneg (hf_nn a) (hf_row a)).symm
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ tsum_nonneg (hf_nn a)) hf_outer]
    exact ENNReal.ofReal_ne_top
  have h_comm : (∑' b, ∑' a, ENNReal.ofReal (f a b)) = ∑' a, ∑' b, ENNReal.ofReal (f a b) :=
    tsum_comm
  have h_col : ∀ b, Summable (fun a ↦ f a b) := fun b ↦ by
    rw [summable_nonneg_iff_tsum_ofReal (fun a ↦ hf_nn a b)]
    exact fun htop ↦ h_tot (h_comm ▸ eq_top_iff.mpr
      (htop ▸ le_tsum (fun b' ↦ ∑' a, ENNReal.ofReal (f a b')) b))
  have h_outer2 : Summable (fun b ↦ ∑' a, f a b) := by
    rw [summable_nonneg_iff_tsum_ofReal (fun b ↦ tsum_nonneg (fun a ↦ hf_nn a b))]
    have h1 : (fun b ↦ ENNReal.ofReal (∑' a, f a b)) = fun b ↦ ∑' a, ENNReal.ofReal (f a b) :=
      funext fun b ↦ ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hf_nn a b) (h_col b)
    rw [h1, h_comm]; exact h_tot
  refine ⟨h_col, h_outer2, ?_⟩
  have h_eq : ENNReal.ofReal (∑' b, ∑' a, f a b) = ENNReal.ofReal (∑' a, ∑' b, f a b) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun b ↦ tsum_nonneg (fun a ↦ hf_nn a b)) h_outer2,
      ENNReal.ofReal_tsum_of_nonneg (fun a ↦ tsum_nonneg (hf_nn a)) hf_outer]
    simpa only [ENNReal.ofReal_tsum_of_nonneg (hf_nn _) (hf_row _),
      ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hf_nn a _) (h_col _)] using h_comm
  have h_toReal := congrArg ENNReal.toReal h_eq
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hf_nn _ _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hf_nn _ _)] at h_toReal

private lemma summable_and_tsum_le_of_partition {V : Type*} (x : V) {g : V → ℝ}
    (hg_nn : ∀ y : V, 0 ≤ g y) (P : ℕ → V → Prop)
    (hP_not_x : ∀ n : ℕ, ¬ P n x) (hP_ex : ∀ y : V, y ≠ x → ∃ n : ℕ, P n y)
    (hP_uniq : ∀ {n₁ n₂ : ℕ} {y : V}, P n₁ y → P n₂ y → n₁ = n₂)
    {a : ℕ → ℝ} (ha_sum : Summable a)
    (hslice : ∀ n : ℕ,
      Summable (fun y : V ↦ by classical exact if P n y then g y else 0) ∧
      (∑' y : V, by classical exact if P n y then g y else 0) ≤ a n) :
    Summable g ∧ (∑' y : V, g y) ≤ g x + ∑' n : ℕ, a n := by
  classical
  let f : ℕ → V → ℝ := fun n y ↦ if P n y then g y else 0
  have hf_nn : ∀ n y, 0 ≤ f n y := fun n y ↦ by
    dsimp only [f]; split_ifs
    · exact hg_nn y
    · exact le_rfl
  have hf_outer : Summable (fun n : ℕ ↦ ∑' y : V, f n y) :=
    Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg (hf_nn n)) (fun n ↦ (hslice n).2) ha_sum
  have h_comm := summable_and_tsum_comm_nonneg hf_nn (fun n ↦ (hslice n).1) hf_outer
  have hg_eq : ∀ y : V, g y = (if y = x then g x else 0) + ∑' n : ℕ, f n y := fun y ↦ by
    by_cases hyx : y = x
    · subst hyx; simp [f, hP_not_x]
    · obtain ⟨n₀, hn₀⟩ := hP_ex y hyx
      have hts : (∑' n : ℕ, f n y) = g y := by
        rw [tsum_eq_single n₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hn₀ h
        · intro n hn; exact ite_eq_right_iff.mpr fun hny ↦ absurd (hP_uniq hny hn₀) hn
      simp [hyx, hts]
  have h_diag_sum : Summable (fun y : V ↦ if y = x then g x else 0) :=
    summable_of_ne_finset_zero (s := {x}) fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hy)
  refine ⟨(h_diag_sum.add h_comm.2.1).congr fun y ↦ (hg_eq y).symm, ?_⟩
  rw [tsum_congr hg_eq, h_diag_sum.tsum_add h_comm.2.1, tsum_ite_eq, h_comm.2.2]
  exact add_le_add_right (hf_outer.tsum_le_tsum (fun n ↦ (hslice n).2) ha_sum) (g x)

private lemma summable_pow_mul_exp_neg_sq {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    Summable (fun n : ℕ ↦ R ^ n * Real.exp (-α * (n : ℝ) ^ 2)) := by
  let r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos (-α)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Filter.Tendsto (fun k : ℕ ↦ R * r ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul R
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hM₀_le : R * r ^ M₀ ≤ 1 / 2 := (hM₀ M₀ le_rfl).le
  refine (summable_nat_add_iff M₀).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) ((summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ M₀)))
  set m : ℕ := k + M₀
  have hexp_pow : Real.exp (-α * (m : ℝ) ^ 2) = r ^ (m * m) := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hr_le : r ^ (m * m) ≤ (r ^ M₀) ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr_pos.le hr_lt_one.le
      (Nat.mul_le_mul_right m (Nat.le_add_left M₀ k))
  calc R ^ m * Real.exp (-α * (m : ℝ) ^ 2) = R ^ m * r ^ (m * m) := by rw [hexp_pow]
    _ ≤ R ^ m * (r ^ M₀) ^ m := mul_le_mul_of_nonneg_left hr_le (pow_nonneg hR m)
    _ = (R * r ^ M₀) ^ m := (mul_pow R (r ^ M₀) m).symm
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg hr_pos.le M₀)) hM₀_le m
    _ = (1 / 2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ k := by dsimp only [m]; rw [pow_add]; ring

private theorem isParametrix_gaussianParametrix_of_l1_bdd {V : Type*} {w : V → V → ℝ}
    {θ : V → ℝ} {M η : ℝ} [hG : IsInfiniteWeightedGraph V w θ]
    [hbd : IsLaplacianBounded w θ M] [hη : HasVertexWeightLowerBound θ η]
    [hfin : IsCombinatorialLocallyFinite w] (d : LowerBoundedGraphMetric V)
    (h_l1 : ∀ t₀ : ℝ, 0 < t₀ → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : V,
      Summable (fun y : V ↦ gaussianParametrix θ d.dist x y t₀ * θ y) ∧
      (∑' y : V, gaussianParametrix θ d.dist x y t₀ * θ y) ≤ C₁) :
    IsParametrix w θ 0 (gaussianParametrix θ d.dist) := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := hG.weight_nonneg
  have hη_pos : 0 < η := hη.lower_pos
  have hδ_pos : 0 < d.delta := d.delta_pos
  have hH_nn : ∀ x y t, 0 ≤ gaussianParametrix θ d.dist x y t :=
    gaussianParametrix_nonneg hθ d.dist
  have h_smooth : ∀ x y : V,
      ContDiffOn ℝ ⊤ (fun t : ℝ ↦ gaussianParametrix θ d.dist x y t) (Set.Ioi 0) := fun x y ↦
    (contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.div contDiffOn_id fun t ht ↦ ne_of_gt ht))).congr
      fun t ht ↦ gaussianParametrix_of_pos θ d.dist x y ht
  have h_cont : ∀ x y : V,
      ContinuousOn (fun t : ℝ ↦ gaussianParametrix θ d.dist x y t) (Set.Ici 0) := by
    intro x y t ht
    rcases eq_or_lt_of_le ht with rfl | ht0
    · by_cases hxy : x = y
      · subst hxy
        simp_rw [gaussianParametrix_diag_eq hθ d.dist_self]
        exact continuousWithinAt_const
      · rw [ContinuousWithinAt, gaussianParametrix_zero]
        classical
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, Metric.tendsto_nhdsWithin_nhds]
        set c : ℝ := θ x * θ y * d.dist x y ^ 2
        have hc_pos : 0 < c :=
          mul_pos (mul_pos (hθ x) (hθ y)) (sq_pos_of_pos (d.dist_pos_of_ne hxy))
        have hsqrt_pos : 0 < Real.sqrt (θ x * θ y) := Real.sqrt_pos.mpr (mul_pos (hθ x) (hθ y))
        set K : ℝ := (Real.sqrt (θ x * θ y))⁻¹ / c
        have hK_pos : 0 < K := by positivity
        refine fun ε hε ↦ ⟨ε / K, div_pos hε hK_pos, fun s hs hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hdist ⊢
        rcases eq_or_lt_of_le hs with rfl | hs0
        · classical simp [gaussianParametrix_zero, hxy, hε]
        · have hs_lt : s < ε / K := by simpa [abs_of_pos hs0] using hdist
          rw [abs_of_nonneg (hH_nn x y s), gaussianParametrix_of_pos θ d.dist x y hs0]
          calc (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-c / s)
              ≤ (Real.sqrt (θ x * θ y))⁻¹ * (s / c) :=
                mul_le_mul_of_nonneg_left (exp_neg_div_le_div hc_pos hs0)
                  (inv_nonneg.mpr hsqrt_pos.le)
            _ = K * s := by dsimp only [K]; ring
            _ < ε := (mul_lt_mul_of_pos_left hs_lt hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne')
    · exact (((h_smooth x y).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds ht0)).continuousAt.continuousWithinAt
  have h_l1_right_t : ∀ (x : V) {t : ℝ}, 0 < t →
      Summable (fun y : V ↦ gaussianParametrix θ d.dist x y t * θ y) := fun x t ht ↦
    ((h_l1 t ht).choose_spec.2 x).1
  have h_fin_zero : ∀ (x : V) (f : V → ℝ),
      Summable (fun z : V ↦ w x z * f z) ∧
        (∑' z : V, w x z * f z) = ∑ z ∈ (hfin.finite_neighbors x).toFinset, w x z * f z := by
    intro x f
    have h0 : ∀ z ∉ (hfin.finite_neighbors x).toFinset, w x z * f z = 0 := fun z hz ↦ by
      have hw0 : w x z = 0 := by
        by_contra hne; exact hz ((hfin.finite_neighbors x).mem_toFinset.mpr hne)
      simp [hw0]
    exact ⟨summable_of_ne_finset_zero h0, tsum_eq_sum h0⟩
  set K_d : ℝ := 16 / (η ^ 2 * d.delta ^ 2)
  have hKd_nn : 0 ≤ K_d := by positivity
  refine ⟨h_cont, h_smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht; rw [inLpTheta_one_iff hθ_nn]
    exact (h_l1_right_t x ht).congr fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn x y t)]
  · intro y t ht; rw [inLpTheta_one_iff hθ_nn]
    exact (h_l1_right_t y ht).congr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn x y t),
        gaussianParametrix_symm θ d.dist_symm x y t]
  · intro t₀ ht₀; obtain ⟨C₁, _, hspec⟩ := h_l1 t₀ ht₀
    refine ⟨C₁, fun x s hs ↦ ?_⟩
    rw [lpThetaNorm_one_eq_tsum hθ_nn]
    have h_le : ∀ y : V, ‖gaussianParametrix θ d.dist x y s‖ * θ y ≤
        gaussianParametrix θ d.dist x y t₀ * θ y := fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn x y s)]
      exact mul_le_mul_of_nonneg_right
        (gaussianParametrix_mono_time hθ d x y hs.1.le hs.2.le) (hθ_nn y)
    exact ((Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (norm_nonneg _) (hθ_nn y)) h_le
      (hspec x).1).tsum_le_tsum h_le (hspec x).1).trans (hspec x).2
  · intro _ _; exact ⟨η⁻¹, fun x y t _ ↦ by
      rw [abs_of_nonneg (hH_nn x y t)]; exact gaussianParametrix_le_inv_eta d x y t⟩
  · intro x T hT
    exact ⟨fun z ↦ gaussianParametrix θ d.dist x z T, h_l1_right_t x hT, fun z s hs ↦ by
      rw [abs_of_nonneg (hH_nn x z s)]; exact gaussianParametrix_mono_time hθ d x z hs.1 hs.2⟩
  · exact gaussianParametrix_zero θ d.dist
  · intro x y
    let g_deriv : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else
      deriv (fun s ↦ gaussianParametrix θ d.dist x y s) t
    have hg_deriv_cont : ContinuousOn g_deriv (Set.Ici 0) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht0
      · rw [ContinuousWithinAt,
          show g_deriv 0 = 0 from ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          Metric.tendsto_nhdsWithin_nhds]
        by_cases hxy : x = y
        · subst hxy; refine fun ε hε ↦ ⟨1, zero_lt_one, fun s _ _ ↦ ?_⟩
          dsimp only [g_deriv]; split_ifs with hle
          · simpa using hε
          · rw [deriv_gaussianParametrix_of_pos θ d.dist x x (not_le.mp hle)]
            simpa [d.dist_self x] using hε
        · set c : ℝ := θ x * θ y * d.dist x y ^ 2
          have hc_pos : 0 < c :=
            mul_pos (mul_pos (hθ x) (hθ y)) (sq_pos_of_pos (d.dist_pos_of_ne hxy))
          have hsqrt_pos : 0 < Real.sqrt (θ x * θ y) := Real.sqrt_pos.mpr (mul_pos (hθ x) (hθ y))
          set K : ℝ := (Real.sqrt (θ x * θ y))⁻¹ * (27 / c ^ 2)
          have hK_pos : 0 < K := by positivity
          refine fun ε hε ↦ ⟨ε / K, div_pos hε hK_pos, fun s _ hdist ↦ ?_⟩
          rw [Real.dist_eq, sub_zero] at hdist ⊢
          dsimp only [g_deriv]; split_ifs with hle
          · simpa using hε
          · have hs0 : 0 < s := not_le.mp hle
            have hs_lt : s < ε / K := by simpa [abs_of_pos hs0] using hdist
            rw [deriv_gaussianParametrix_of_pos θ d.dist x y hs0, abs_of_nonneg (by positivity)]
            calc (Real.sqrt (θ x * θ y))⁻¹ * (Real.exp (-c / s) * (c / s ^ 2))
                ≤ (Real.sqrt (θ x * θ y))⁻¹ * ((27 / c ^ 2) * s) :=
                  mul_le_mul_of_nonneg_left (exp_neg_div_mul_div_sq_le_linear hc_pos hs0)
                    (inv_nonneg.mpr hsqrt_pos.le)
              _ = K * s := by dsimp only [K]; ring
              _ < ε := (mul_lt_mul_of_pos_left hs_lt hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne')
      · have h_ev : g_deriv =ᶠ[nhds t] deriv (fun s ↦ gaussianParametrix θ d.dist x y s) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht0) fun s hs ↦ by
            dsimp only [g_deriv]; split_ifs with hle
            · exact absurd hle (not_le.mpr hs)
            · rfl
        exact (((ContDiffOn.continuousOn_deriv_of_isOpen (h_smooth x y) isOpen_Ioi
          (by simp)).continuousAt (isOpen_Ioi.mem_nhds ht0)).congr h_ev.symm).continuousWithinAt
    let g_lap : ℝ → ℝ := fun t ↦ (θ x)⁻¹ * ∑ z ∈ (hfin.finite_neighbors x).toFinset,
      w x z * (gaussianParametrix θ d.dist x y t - gaussianParametrix θ d.dist z y t)
    have h_lap_cont : ContinuousOn g_lap (Set.Ici 0) := by
      classical
      refine continuousOn_const.mul ?_
      induction (hfin.finite_neighbors x).toFinset using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert z s hz ih =>
        simp only [Finset.sum_insert hz]
        exact (continuousOn_const.mul ((h_cont x y).sub (h_cont z y))).add ih
    refine ⟨fun t ↦ g_lap t + g_deriv t, h_lap_cont.add hg_deriv_cont, fun t ht ↦ ?_⟩
    rw [heatOp_def, graphWeightLaplacian_real, (h_fin_zero x _).2]
    dsimp only [g_lap, g_deriv]; split_ifs with hle
    · exact absurd hle (not_le.mpr ht)
    · rfl
  · intro x t ht; rw [inLpTheta_one_iff hθ_nn]; obtain ⟨C₁, _, hspec⟩ := h_l1 t ht
    have h_maj : ∀ y : V,
        ‖graphWeightLaplacian w θ (fun z ↦ gaussianParametrix θ d.dist z y t) x‖ * θ y ≤
          (θ x)⁻¹ * ∑' z : V, w x z * (gaussianParametrix θ d.dist x y t * θ y +
            gaussianParametrix θ d.dist z y t * θ y) := fun y ↦ by
      rw [Real.norm_eq_abs, graphWeightLaplacian_real, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hθ_nn x))]
      have h_lap_sum := ((h_fin_zero x (fun z ↦
        gaussianParametrix θ d.dist x y t - gaussianParametrix θ d.dist z y t)).1).norm
      have h_dom_z : ∀ z : V,
          ‖w x z * (gaussianParametrix θ d.dist x y t - gaussianParametrix θ d.dist z y t)‖ ≤
            w x z * (gaussianParametrix θ d.dist x y t + gaussianParametrix θ d.dist z y t) :=
        fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.graphWeight.nonneg x z)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (hH_nn x y t), abs_of_nonneg (hH_nn z y t)]))
          (hG.graphWeight.nonneg x z)
      have hts := (norm_tsum_le_tsum_norm h_lap_sum).trans
        (h_lap_sum.tsum_le_tsum h_dom_z (h_fin_zero x _).1)
      calc (θ x)⁻¹ * |∑' z : V, w x z *
              (gaussianParametrix θ d.dist x y t - gaussianParametrix θ d.dist z y t)| * θ y
          ≤ (θ x)⁻¹ * (∑' z : V, w x z *
              (gaussianParametrix θ d.dist x y t + gaussianParametrix θ d.dist z y t)) * θ y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr (hθ_nn x))) (hθ_nn y)
        _ = (θ x)⁻¹ * ∑' z : V, w x z * (gaussianParametrix θ d.dist x y t * θ y +
              gaussianParametrix θ d.dist z y t * θ y) := by
            rw [mul_assoc, ← tsum_mul_right]
            exact congrArg ((θ x)⁻¹ * ·) (tsum_congr fun z ↦ by ring)
    have h_comm := summable_and_tsum_comm_nonneg
      (f := fun z y : V ↦ w x z * (gaussianParametrix θ d.dist x y t * θ y +
        gaussianParametrix θ d.dist z y t * θ y))
      (fun z y ↦ mul_nonneg (hG.graphWeight.nonneg x z)
        (add_nonneg (mul_nonneg (hH_nn x y t) (hθ_nn y)) (mul_nonneg (hH_nn z y t) (hθ_nn y))))
      (fun z ↦ (((hspec x).1.add (hspec z).1).mul_left (w x z)).congr fun y ↦ by ring)
      (Summable.of_nonneg_of_le
        (fun z ↦ tsum_nonneg fun y ↦ mul_nonneg (hG.graphWeight.nonneg x z)
          (add_nonneg (mul_nonneg (hH_nn x y t) (hθ_nn y)) (mul_nonneg (hH_nn z y t) (hθ_nn y))))
        (fun z ↦ by
          rw [tsum_mul_left, ((hspec x).1).tsum_add (hspec z).1]
          exact mul_le_mul_of_nonneg_left (add_le_add (hspec x).2 (hspec z).2)
            (hG.graphWeight.nonneg x z))
        ((hG.graphWeight.summable x).mul_right (C₁ + C₁)))
    exact Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (norm_nonneg _) (hθ_nn y))
      h_maj (h_comm.2.1.mul_left _)
  · intro x t ht; rw [inLpTheta_one_iff hθ_nn]
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (norm_nonneg _) (hθ_nn y))
      (fun y ↦ ?_) ((h_l1_right_t x (t := 2 * (t + 1)) (by linarith)).mul_left K_d)
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (abs_deriv_gaussianParametrix_le (η := η) d x y (t + 1) ht (by linarith)) (hθ_nn y)).trans_eq
      (by ring)
  · intro x t₀ ht₀; obtain ⟨C₁, _, hspec⟩ := h_l1 (2 * t₀) (by linarith)
    refine ⟨K_d * C₁, fun s hs ↦ ?_⟩
    rw [lpThetaNorm_one_eq_tsum hθ_nn]
    have h_le : ∀ y : V, ‖deriv (fun u ↦ gaussianParametrix θ d.dist x y u) s‖ * θ y ≤
        K_d * (gaussianParametrix θ d.dist x y (2 * t₀) * θ y) := fun y ↦ by
      rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (abs_deriv_gaussianParametrix_le (η := η) d x y t₀ hs.1 hs.2) (hθ_nn y)).trans_eq (by ring)
    have hs_sum := Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (norm_nonneg _) (hθ_nn y)) h_le ((hspec x).1.mul_left K_d)
    calc (∑' y : V, ‖deriv (fun u ↦ gaussianParametrix θ d.dist x y u) s‖ * θ y)
        ≤ ∑' y : V, K_d * (gaussianParametrix θ d.dist x y (2 * t₀) * θ y) :=
          hs_sum.tsum_le_tsum h_le ((hspec x).1.mul_left K_d)
      _ = K_d * ∑' y : V, gaussianParametrix θ d.dist x y (2 * t₀) * θ y := tsum_mul_left
      _ ≤ K_d * C₁ := mul_le_mul_of_nonneg_left (hspec x).2 hKd_nn
  · intro x s hs
    refine ⟨s / 2, fun z ↦ K_d * gaussianParametrix θ d.dist x z (2 * (2 * s)),
      half_pos hs, ((h_l1_right_t x (t := 2 * (2 * s)) (by linarith)).mul_left K_d).congr
        fun z ↦ by ring,
      fun z v hv ↦ ?_⟩
    rw [abs_lt] at hv
    exact ⟨by linarith [hv.1], abs_deriv_gaussianParametrix_le (η := η) d x z (2 * s)
      (by linarith [hv.1]) (by linarith [hv.2])⟩
  · intro t₀ ht₀
    obtain ⟨C₁, _, hspec⟩ := h_l1 t₀ ht₀
    obtain ⟨C₂, _, hspec₂⟩ := h_l1 (2 * t₀) (by linarith)
    refine ⟨2 * M * C₁ + K_d * C₂, fun y s hs ↦ ?_⟩
    have h_lap_bound : ∀ z : V,
        |graphWeightLaplacian w θ (fun u ↦ gaussianParametrix θ d.dist u y s) z| * θ z ≤
          (∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
            (∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀) := fun z ↦ by
      rw [graphWeightLaplacian_real, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hθ_nn z))]
      have h_lap_sum := ((h_fin_zero z (fun u ↦
        gaussianParametrix θ d.dist z y s - gaussianParametrix θ d.dist u y s)).1).norm
      have h_dom_u : ∀ u : V,
          ‖w z u * (gaussianParametrix θ d.dist z y s - gaussianParametrix θ d.dist u y s)‖ ≤
            w z u * gaussianParametrix θ d.dist y z t₀ +
              w u z * gaussianParametrix θ d.dist y u t₀ := fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.graphWeight.nonneg z u),
          hG.graphWeight.symm u z, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hG.graphWeight.nonneg z u)
        calc |gaussianParametrix θ d.dist z y s - gaussianParametrix θ d.dist u y s|
            ≤ |gaussianParametrix θ d.dist z y s| + |gaussianParametrix θ d.dist u y s| :=
              abs_sub _ _
          _ = gaussianParametrix θ d.dist y z s + gaussianParametrix θ d.dist y u s := by
              rw [abs_of_nonneg (hH_nn z y s), abs_of_nonneg (hH_nn u y s),
                gaussianParametrix_symm θ d.dist_symm z y s,
                gaussianParametrix_symm θ d.dist_symm u y s]
          _ ≤ gaussianParametrix θ d.dist y z t₀ + gaussianParametrix θ d.dist y u t₀ :=
              add_le_add (gaussianParametrix_mono_time hθ d y z hs.1.le hs.2.le)
                (gaussianParametrix_mono_time hθ d y u hs.1.le hs.2.le)
      have hs1 := (hG.graphWeight.summable z).mul_right (gaussianParametrix θ d.dist y z t₀)
      have hs2 := ((h_fin_zero z (fun u ↦ gaussianParametrix θ d.dist y u t₀)).1).congr
        fun u ↦ by rw [hG.graphWeight.symm]
      have hts := (norm_tsum_le_tsum_norm h_lap_sum).trans
        ((h_lap_sum.tsum_le_tsum h_dom_u (hs1.add hs2)).trans_eq (hs1.tsum_add hs2))
      calc (θ z)⁻¹ * |∑' u : V, w z u *
              (gaussianParametrix θ d.dist z y s - gaussianParametrix θ d.dist u y s)| * θ z
          ≤ (θ z)⁻¹ * ((∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
              (∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀)) * θ z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr (hθ_nn z))) (hθ_nn z)
        _ = (∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
              (∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀) := by
            rw [mul_comm (θ z)⁻¹, mul_assoc, inv_mul_cancel₀ (hθ z).ne', mul_one]
    have h_first_le : ∀ z : V, (∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) ≤
        M * (gaussianParametrix θ d.dist y z t₀ * θ z) := fun z ↦ by
      rw [tsum_mul_right, ← weightedDegree_def]
      exact (mul_le_mul_of_nonneg_right
        (weightedDegree_le_mul_theta (w := w) (θ := θ) M hθ z) (hH_nn y z t₀)).trans_eq (by ring)
    have h_first_sum := Summable.of_nonneg_of_le
      (fun z ↦ tsum_nonneg fun u ↦ mul_nonneg (hG.graphWeight.nonneg z u) (hH_nn y z t₀))
      h_first_le ((hspec y).1.mul_left M)
    have h_comm := summable_and_tsum_comm_nonneg
      (f := fun u z : V ↦ w u z * gaussianParametrix θ d.dist y u t₀)
      (fun u z ↦ mul_nonneg (hG.graphWeight.nonneg u z) (hH_nn y u t₀))
      (fun u ↦ (hG.graphWeight.summable u).mul_right _) h_first_sum
    have h_deriv_le : ∀ z : V,
        |deriv (fun τ ↦ gaussianParametrix θ d.dist z y τ) s| * θ z ≤
          K_d * (gaussianParametrix θ d.dist y z (2 * t₀) * θ z) := fun z ↦ by
      have hsymm_d : deriv (fun τ ↦ gaussianParametrix θ d.dist z y τ) s =
          deriv (fun τ ↦ gaussianParametrix θ d.dist y z τ) s := by
        congr 1; exact funext fun τ ↦ gaussianParametrix_symm θ d.dist_symm z y τ
      rw [hsymm_d]
      exact (mul_le_mul_of_nonneg_right
        (abs_deriv_gaussianParametrix_le (η := η) d y z t₀ hs.1 hs.2) (hθ_nn z)).trans_eq (by ring)
    have h_tot_le : ∀ z : V, ‖heatOp w θ (gaussianParametrix θ d.dist) z y s‖ * θ z ≤
        ((∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
          (∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀)) +
        K_d * (gaussianParametrix θ d.dist y z (2 * t₀) * θ z) := fun z ↦ by
      rw [Real.norm_eq_abs, heatOp_def]
      exact ((mul_le_mul_of_nonneg_right (abs_add_le _ _) (hθ_nn z)).trans_eq (add_mul _ _ _)).trans
        (add_le_add (h_lap_bound z) (h_deriv_le z))
    have h_rhs_sum := (h_first_sum.add h_comm.2.1).add ((hspec₂ y).1.mul_left K_d)
    have h_lhs_sum := Summable.of_nonneg_of_le
      (fun z ↦ mul_nonneg (norm_nonneg _) (hθ_nn z)) h_tot_le h_rhs_sum
    refine ⟨(inLpTheta_one_iff hθ_nn _).mpr h_lhs_sum, ?_⟩
    rw [lpThetaNorm_one_eq_tsum hθ_nn]
    have h_ts1 : (∑' z : V, ∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) ≤ M * C₁ :=
      (h_first_sum.tsum_le_tsum h_first_le ((hspec y).1.mul_left M)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hspec y).2 hbd.bound_pos.le)
    calc (∑' z : V, ‖heatOp w θ (gaussianParametrix θ d.dist) z y s‖ * θ z)
        ≤ ∑' z : V, (((∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
            (∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀)) +
            K_d * (gaussianParametrix θ d.dist y z (2 * t₀) * θ z)) :=
          h_lhs_sum.tsum_le_tsum h_tot_le h_rhs_sum
      _ = ((∑' z : V, ∑' u : V, w z u * gaussianParametrix θ d.dist y z t₀) +
            (∑' z : V, ∑' u : V, w u z * gaussianParametrix θ d.dist y u t₀)) +
            (∑' z : V, K_d * (gaussianParametrix θ d.dist y z (2 * t₀) * θ z)) := by
          rw [(h_first_sum.add h_comm.2.1).tsum_add ((hspec₂ y).1.mul_left K_d),
            h_first_sum.tsum_add h_comm.2.1]
      _ ≤ (M * C₁ + M * C₁) + K_d * C₂ := by
          rw [h_comm.2.2, tsum_mul_left]
          exact add_le_add (add_le_add h_ts1 h_ts1)
            (mul_le_mul_of_nonneg_left (hspec₂ y).2 hKd_nn)
      _ = 2 * M * C₁ + K_d * C₂ := by ring
  · intro _ _
    refine ⟨2 * M * η⁻¹ + η⁻¹ * (4 / (η ^ 2 * d.delta ^ 2)), fun x y s hs ↦ ?_⟩
    rw [pow_zero, mul_one, heatOp_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa [Real.norm_eq_abs] using norm_graphWeightLaplacian_le hG.graphWeight hθ
        (f := fun z ↦ gaussianParametrix θ d.dist z y s) (B := η⁻¹)
        (fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn z y s)]
          exact gaussianParametrix_le_inv_eta d z y s) x
    · rw [deriv_gaussianParametrix_of_pos θ d.dist x y hs.1]
      by_cases hxy : x = y
      · subst hxy
        rw [d.dist_self x, zero_pow two_ne_zero, mul_zero, zero_div, mul_zero, mul_zero, abs_zero]
        exact mul_nonneg (inv_nonneg.mpr hη_pos.le)
          (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · set c : ℝ := θ x * θ y * d.dist x y ^ 2
        have hc_min : η ^ 2 * d.delta ^ 2 ≤ c := by
          have h1 : η ^ 2 ≤ θ x * θ y := by nlinarith [hη.lt_apply x, hη.lt_apply y]
          have h2 : d.delta ^ 2 ≤ d.dist x y ^ 2 := by nlinarith [d.delta_le_of_ne x y hxy]
          dsimp only [c]; nlinarith [sq_pos_of_pos hη_pos, sq_pos_of_pos hδ_pos]
        have hc_pos : 0 < c :=
          (mul_pos (sq_pos_of_pos hη_pos) (sq_pos_of_pos hδ_pos)).trans_le hc_min
        have h_alg : Real.exp (-c / s) * (c / s ^ 2) ≤ 4 / (η ^ 2 * d.delta ^ 2) := by
          have h4 := sq_mul_exp_neg_le_four (div_nonneg hc_pos.le hs.1.le)
          have heq : Real.exp (-c / s) * (c / s ^ 2) =
              c⁻¹ * ((c / s) ^ 2 * Real.exp (-(c / s))) := by
            rw [neg_div]; field_simp [hc_pos.ne', hs.1.ne']
          rw [heq]
          calc c⁻¹ * ((c / s) ^ 2 * Real.exp (-(c / s)))
              ≤ (η ^ 2 * d.delta ^ 2)⁻¹ * 4 :=
                mul_le_mul
                  (inv_anti₀ (mul_pos (sq_pos_of_pos hη_pos) (sq_pos_of_pos hδ_pos)) hc_min)
                  h4 (by positivity) (by positivity)
            _ = 4 / (η ^ 2 * d.delta ^ 2) := by ring
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (inv_sqrt_mul_le_inv_eta (η := η) x y) h_alg (by positivity)
          (inv_nonneg.mpr hη_pos.le)

/-- Volume $V_d(x, r) = \sum_{y \in V : d(x, y) < r} \theta(y)$ of the open $d$-ball of radius
$r$ centered at $x$ (`main.tex:1220–1223`). -/
noncomputable def volumeBall {V : Type*} (θ : V → ℝ) (d : V → V → ℝ) (x : V) (r : ℝ) : ℝ :=
  ∑' y : V, @ite _ (d x y < r) (Classical.propDecidable _) (θ y) 0

/-- Condition `(V1)` (`main.tex:1214–1218`): volume doubling $V_d(x, 2r) \le C_d V_d(x, r)$
for all $x \in V$ and $r > 0$. -/
class IsVolumeDoubling {V : Type*} (θ : V → ℝ) (d : V → V → ℝ) (C_d : ℝ) : Prop where
  /-- Strict positivity of the doubling constant $C_d$. -/
  const_pos : 0 < C_d
  /-- Finiteness of open-ball volumes for all radii. -/
  summable_ball : ∀ (x : V) (r : ℝ),
    Summable (fun y : V ↦ @ite _ (d x y < r) (Classical.propDecidable _) (θ y) 0)
  /-- Doubling inequality $V_d(x, 2r) \le C_d V_d(x, r)$ for all $x \in V$ and $r > 0$. -/
  doubling : ∀ (x : V) (r : ℝ), 0 < r → volumeBall θ d x (2 * r) ≤ C_d * volumeBall θ d x r

private lemma volumeBall_delta_eq {V : Type*} (θ : V → ℝ) (d : LowerBoundedGraphMetric V)
    (x : V) : volumeBall θ d.dist x d.delta = θ x := by
  dsimp only [volumeBall]; rw [tsum_eq_single x]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (by rw [d.dist_self]; exact d.delta_pos) h
  · intro y hy
    exact ite_eq_right_iff.mpr fun h ↦ absurd (d.delta_le_of_ne x y hy.symm) (not_le.mpr h)

private lemma volumeBall_two_pow_mul_delta_le {V : Type*} {θ : V → ℝ} {C_d : ℝ}
    (d : LowerBoundedGraphMetric V) [hvd : IsVolumeDoubling θ d.dist C_d] (x : V) (n : ℕ) :
    volumeBall θ d.dist x ((2 : ℝ) ^ n * d.delta) ≤ C_d ^ n * θ x := by
  have hCd_pos : 0 < C_d := hvd.const_pos
  have hδ_pos : 0 < d.delta := d.delta_pos
  induction n with
  | zero => simp [volumeBall_delta_eq]
  | succ n ih =>
    rw [show (2 : ℝ) ^ (n + 1) * d.delta = 2 * ((2 : ℝ) ^ n * d.delta) by rw [pow_succ]; ring]
    calc volumeBall θ d.dist x (2 * ((2 : ℝ) ^ n * d.delta))
        ≤ C_d * volumeBall θ d.dist x ((2 : ℝ) ^ n * d.delta) :=
          hvd.doubling x ((2 : ℝ) ^ n * d.delta) (by positivity)
      _ ≤ C_d * (C_d ^ n * θ x) := mul_le_mul_of_nonneg_left ih hCd_pos.le
      _ = C_d ^ (n + 1) * θ x := by rw [pow_succ]; ring

private lemma sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      calc ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by push_cast; ring
        _ ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        _ ≤ 4 * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- **Proposition 7 under Volume Doubling (`main.tex:1207–1234`, Section 7.3)**: on a locally
finite infinite weighted graph satisfying `(G1)`, `(G2)`, and `(V1)` for a lower-bounded metric
$d$, the dilated Gaussian $H_d$ is a parametrix of order $k = 0$. -/
theorem isParametrix_gaussianParametrix_of_volumeDoubling {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η C_d : ℝ} [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [hη : HasVertexWeightLowerBound θ η]
    [IsCombinatorialLocallyFinite w] (d : LowerBoundedGraphMetric V)
    [hvd : IsVolumeDoubling θ d.dist C_d] :
    IsParametrix w θ 0 (gaussianParametrix θ d.dist) := by
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := hG.weight_nonneg
  have hη_pos : 0 < η := hη.lower_pos
  have hδ_pos : 0 < d.delta := d.delta_pos
  have hCd_pos : 0 < C_d := hvd.const_pos
  refine isParametrix_gaussianParametrix_of_l1_bdd (M := M) (η := η) d fun t₀ ht₀ ↦ ?_
  set α : ℝ := η ^ 2 * d.delta ^ 2 / (2 * t₀)
  have hα : 0 < α := by positivity
  let a : ℕ → ℝ := fun n ↦
    η⁻¹ * ((2 * t₀) / (η * d.delta ^ 2)) * C_d * (C_d ^ n * Real.exp (-α * (n : ℝ) ^ 2))
  have ha_sum : Summable a := (summable_pow_mul_exp_neg_sq hCd_pos.le hα).mul_left _
  refine ⟨1 + ∑' n : ℕ, a n,
    add_nonneg zero_le_one (tsum_nonneg fun n ↦ by dsimp only [a]; positivity), fun x ↦ ?_⟩
  let P : ℕ → V → Prop := fun n y ↦
    (2 : ℝ) ^ n * d.delta ≤ d.dist x y ∧ d.dist x y < (2 : ℝ) ^ (n + 1) * d.delta
  have hpart := summable_and_tsum_le_of_partition x
    (g := fun y : V ↦ gaussianParametrix θ d.dist x y t₀ * θ y)
    (fun y ↦ mul_nonneg (gaussianParametrix_nonneg hθ d.dist x y t₀) (hθ_nn y)) P
    (fun n h ↦ by
      dsimp only [P] at h; rw [d.dist_self] at h
      linarith [show (0 : ℝ) < (2 : ℝ) ^ n * d.delta by positivity])
    (fun y hyx ↦ by
      have hex : ∃ k : ℕ, d.dist x y < (2 : ℝ) ^ (k + 1) * d.delta := by
        obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
            (Filter.eventually_gt_atTop (d.dist x y / d.delta)))
        have h1 : d.dist x y < (2 : ℝ) ^ k * d.delta := (div_lt_iff₀ hδ_pos).mp (hk k le_rfl)
        have h2 : (2 : ℝ) ^ k * d.delta ≤ (2 : ℝ) ^ (k + 1) * d.delta :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hδ_pos.le
        exact ⟨k, by linarith⟩
      classical
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      rcases hfind : Nat.find hex with _ | m
      · simpa using d.delta_le_of_ne x y hyx.symm
      · exact not_lt.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self m)))
    (fun {n₁ n₂ y} h1 h2 ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 : ℝ) ^ (n₁ + 1) * d.delta ≤ (2 : ℝ) ^ n₂ * d.delta :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)) hδ_pos.le
        linarith [h1.2, h2.1]
      · have hle : (2 : ℝ) ^ (n₂ + 1) * d.delta ≤ (2 : ℝ) ^ n₁ * d.delta :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)) hδ_pos.le
        linarith [h2.2, h1.1])
    ha_sum
    (fun n ↦ by
      classical
      set β : ℝ := η * ((2 : ℝ) ^ n * d.delta) ^ 2 / (2 * t₀)
      have hβ_pos : 0 < β := by positivity
      let K_n : ℝ := η⁻¹ * Real.exp (-β * θ x) * Real.exp (-α * (n : ℝ) ^ 2)
      have hK_nn : 0 ≤ K_n := by positivity
      have h_le_ball : ∀ y : V,
          (if P n y then gaussianParametrix θ d.dist x y t₀ * θ y else 0) ≤
            K_n * (@ite _ (d.dist x y < (2 : ℝ) ^ (n + 1) * d.delta)
              (Classical.propDecidable _) (θ y) 0) := fun y ↦ by
        split_ifs with hP hball
        · rw [gaussianParametrix_of_pos θ d.dist x y ht₀]
          have hsqrt_le : (Real.sqrt (θ x * θ y))⁻¹ * θ y ≤ η⁻¹ * θ y :=
            mul_le_mul_of_nonneg_right (inv_sqrt_mul_le_inv_eta (η := η) x y) (hθ_nn y)
          have hc_ge : η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2 ≤ θ x * θ y * d.dist x y ^ 2 := by
            have hd2 : ((2 : ℝ) ^ n * d.delta) ^ 2 ≤ d.dist x y ^ 2 :=
              pow_le_pow_left₀ (by positivity) hP.1 2
            have h1 : η * ((2 : ℝ) ^ n * d.delta) ^ 2 ≤ θ y * d.dist x y ^ 2 :=
              mul_le_mul (hη.lt_apply y).le hd2 (sq_nonneg _) (hθ_nn y)
            calc η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2
                = θ x * (η * ((2 : ℝ) ^ n * d.delta) ^ 2) := by ring
              _ ≤ θ x * (θ y * d.dist x y ^ 2) := mul_le_mul_of_nonneg_left h1 (hθ_nn x)
              _ = θ x * θ y * d.dist x y ^ 2 := by ring
          have hexp_split : Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t₀) ≤
              Real.exp (-β * θ x) * Real.exp (-α * (n : ℝ) ^ 2) := by
            refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_add _ _)
            have h4pow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
              rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
            have hnum : η ^ 2 * d.delta ^ 2 * (n : ℝ) ^ 2 ≤
                η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2 := by
              calc η ^ 2 * d.delta ^ 2 * (n : ℝ) ^ 2
                  ≤ η ^ 2 * d.delta ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
                    rw [← h4pow]; exact mul_le_mul_of_nonneg_left (sq_le_four_pow n) (by positivity)
                _ = η * (((2 : ℝ) ^ n * d.delta) ^ 2 * η) := by ring
                _ ≤ η * (((2 : ℝ) ^ n * d.delta) ^ 2 * θ x) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hη.lt_apply x).le (sq_nonneg _)) hη_pos.le
                _ = η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2 := by ring
            have h4n : α * (n : ℝ) ^ 2 ≤ (η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2) / (2 * t₀) := by
              dsimp only [α]; rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hnum (by positivity)
            have h_eq : -β * θ x = -((η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2) / (2 * t₀)) := by
              dsimp only [β]; ring
            have h_twice : 2 * ((η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2) / (2 * t₀)) ≤
                (θ x * θ y * d.dist x y ^ 2) / t₀ := by
              have h2eq : 2 * ((η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2) / (2 * t₀)) =
                  (η * θ x * ((2 : ℝ) ^ n * d.delta) ^ 2) / t₀ := by ring
              rw [h2eq]
              exact div_le_div_of_nonneg_right hc_ge ht₀.le
            rw [neg_div]; linarith
          calc (Real.sqrt (θ x * θ y))⁻¹ *
                  Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t₀) * θ y
              = ((Real.sqrt (θ x * θ y))⁻¹ * θ y) *
                  Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t₀) := by ring
            _ ≤ (η⁻¹ * θ y) * (Real.exp (-β * θ x) * Real.exp (-α * (n : ℝ) ^ 2)) :=
                mul_le_mul hsqrt_le hexp_split (Real.exp_nonneg _)
                  (mul_nonneg (inv_nonneg.mpr hη_pos.le) (hθ_nn y))
            _ = K_n * θ y := by dsimp only [K_n]; ring
        · exact absurd hP.2 hball
        · exact mul_nonneg hK_nn (hθ_nn y)
        · simp
      have h_ball_sum := (hvd.summable_ball x ((2 : ℝ) ^ (n + 1) * d.delta)).mul_left K_n
      have hs_slice := Summable.of_nonneg_of_le
        (fun y ↦ by
          split_ifs
          · exact mul_nonneg (gaussianParametrix_nonneg hθ d.dist x y t₀) (hθ_nn y)
          · exact le_rfl)
        h_le_ball h_ball_sum
      have h_absorb : θ x * Real.exp (-β * θ x) ≤ (2 * t₀) / (η * d.delta ^ 2) := by
        have h1 : β * θ x ≤ Real.exp (β * θ x) := by linarith [Real.add_one_le_exp (β * θ x)]
        have h2 : θ x * Real.exp (-β * θ x) ≤ β⁻¹ := by
          rw [show -β * θ x = -(β * θ x) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_iff₀ (Real.exp_pos _), le_inv_mul_iff₀ hβ_pos]
          linarith
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
        have hβ_ge : η * d.delta ^ 2 / (2 * t₀) ≤ β := by
          dsimp only [β]
          have hd_sq : d.delta ^ 2 ≤ ((2 : ℝ) ^ n * d.delta) ^ 2 :=
            pow_le_pow_left₀ hδ_pos.le (le_mul_of_one_le_left hδ_pos.le hpow1) 2
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_sq hη_pos.le)
            (by positivity)
        exact h2.trans ((inv_anti₀ (by positivity) hβ_ge).trans_eq (by field_simp))
      refine ⟨by convert hs_slice, ?_⟩
      convert (hs_slice.tsum_le_tsum h_le_ball h_ball_sum).trans _
      calc (∑' y : V, K_n * (@ite _ (d.dist x y < (2 : ℝ) ^ (n + 1) * d.delta)
              (Classical.propDecidable _) (θ y) 0))
          = K_n * volumeBall θ d.dist x ((2 : ℝ) ^ (n + 1) * d.delta) := tsum_mul_left
        _ ≤ K_n * (C_d ^ (n + 1) * θ x) :=
            mul_le_mul_of_nonneg_left (volumeBall_two_pow_mul_delta_le d x (n + 1)) hK_nn
        _ = η⁻¹ * (θ x * Real.exp (-β * θ x)) * Real.exp (-α * (n : ℝ) ^ 2) * C_d ^ (n + 1) := by
            dsimp only [K_n]; ring
        _ ≤ η⁻¹ * ((2 * t₀) / (η * d.delta ^ 2)) * Real.exp (-α * (n : ℝ) ^ 2) *
              C_d ^ (n + 1) := by gcongr
        _ = a n := by dsimp only [a]; rw [pow_succ]; ring)
  have h0 : gaussianParametrix θ d.dist x x t₀ * θ x = 1 := by
    rw [gaussianParametrix_diag_eq hθ d.dist_self, inv_mul_cancel₀ (hθ x).ne']
  exact ⟨hpart.1, hpart.2.trans (by rw [h0])⟩

private noncomputable def combBallFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (x : V) : ℕ → Finset V
  | 0 => {x}
  | m + 1 => combBallFinset G x m ∪ (combBallFinset G x m).biUnion (fun u ↦ G.neighborFinset u)

private lemma mem_combBallFinset_of_walk_aux {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {w x y : V} (p : G.Walk x y) :
    ∀ k : ℕ, x ∈ combBallFinset G w k → y ∈ combBallFinset G w (k + p.length) := by
  induction p with
  | nil => intro k hk; simpa using hk
  | @cons u v z hadj q ih =>
    intro k hk
    have hv : v ∈ combBallFinset G w (k + 1) := by
      simp only [combBallFinset, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨u, hk, (G.mem_neighborFinset u v).mpr hadj⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1) hv

private lemma mem_combBallFinset_of_walk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {x y : V} (p : G.Walk x y) : y ∈ combBallFinset G x p.length := by
  simpa using mem_combBallFinset_of_walk_aux p 0 (Finset.mem_singleton_self x)

private lemma card_combBallFinset_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {N : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ N) (x : V) (m : ℕ) :
    (combBallFinset G x m).card ≤ (N + 1) ^ m := by
  induction m with
  | zero => simp [combBallFinset]
  | succ m ih =>
    simp only [combBallFinset]
    have hbi := Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul (combBallFinset G x m) _ N fun u _ ↦ hdeg u)
    calc (combBallFinset G x m ∪
            (combBallFinset G x m).biUnion (fun u ↦ G.neighborFinset u)).card
        ≤ (combBallFinset G x m).card + (combBallFinset G x m).card * N :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)
      _ = (combBallFinset G x m).card * (N + 1) := by ring
      _ ≤ (N + 1) ^ (m + 1) := (Nat.mul_le_mul_right _ ih).trans_eq (pow_succ _ m).symm

/-- **Proposition 7 (`\label{prop. Gaussian parametrix}`, `main.tex:1049–1151`)**: on an
infinite weighted graph satisfying `(G1)`, `(G2)`, and `(G3')`, for any lower-bounded graph
metric $d$ bounded below by a positive multiple $c_0 d_G$ of the combinatorial distance, the
dilated Gaussian $H_d$ is a parametrix of order $k = 0$. -/
theorem isParametrix_gaussianParametrix_of_combLowerBound {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η c₀ : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [hη : HasVertexWeightLowerBound θ η]
    [hdeg : IsBoundedCombinatorialDegree w N] (d : LowerBoundedGraphMetric V)
    (hc₀_pos : 0 < c₀)
    (hc₀_le : ∀ x y : V, c₀ * (combGraphDist w hG.graphWeight hG.connected).dist x y ≤ d.dist x y) :
    IsParametrix w θ 0 (gaussianParametrix θ d.dist) := by
  have hfin : IsCombinatorialLocallyFinite w := hdeg.toLocallyFinite
  let _ := hfin.instLocallyFiniteSupportGraph w hG.graphWeight
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := hG.weight_nonneg
  have hη_pos : 0 < η := hη.lower_pos
  have hδ_pos : 0 < d.delta := d.delta_pos
  classical
  refine isParametrix_gaussianParametrix_of_l1_bdd (M := M) (η := η) d fun t₀ ht₀ ↦ ?_
  set α : ℝ := η ^ 2 * c₀ ^ 2 / (2 * t₀)
  have hα : 0 < α := by positivity
  let R : ℝ := (N + 1 : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  let a : ℕ → ℝ := fun n ↦
    (Real.sqrt (2 * t₀) / (η * d.delta)) * (R ^ (n + 1) * Real.exp (-α * ((n + 1 : ℕ) : ℝ) ^ 2))
  have ha_sum : Summable a :=
    ((summable_nat_add_iff 1).mpr (summable_pow_mul_exp_neg_sq hR_nn hα)).mul_left _
  refine ⟨1 + ∑' n : ℕ, a n,
    add_nonneg zero_le_one (tsum_nonneg fun n ↦ by dsimp only [a]; positivity), fun x ↦ ?_⟩
  let dG := (combGraphDist w hG.graphWeight hG.connected).dist
  let P : ℕ → V → Prop := fun n y ↦ dG x y = (n + 1 : ℕ)
  have hpart := summable_and_tsum_le_of_partition x
    (g := fun y : V ↦ gaussianParametrix θ d.dist x y t₀ * θ y)
    (fun y ↦ mul_nonneg (gaussianParametrix_nonneg hθ d.dist x y t₀) (hθ_nn y)) P
    (fun n h ↦ by
      dsimp only [P, dG] at h; rw [(combGraphDist w hG.graphWeight hG.connected).dist_self] at h
      exact absurd h (by positivity))
    (fun y hyx ↦ by
      obtain ⟨m, _, _, hm⟩ := exists_walk_length_eq_combGraphDist hG.graphWeight hG.connected x y
      have hm_pos : 0 < m := by
        by_contra hm0; have hm_eq : m = 0 := by omega
        subst hm_eq
        exact hyx (((combGraphDist w hG.graphWeight hG.connected).dist_eq_zero_iff x y).mp
          (by simpa using hm)).symm
      refine ⟨m - 1, ?_⟩; dsimp only [P, dG]; rw [hm]; congr 1; omega)
    (fun {n₁ n₂ y} h1 h2 ↦ by
      dsimp only [P] at h1 h2
      have hnat : n₁ + 1 = n₂ + 1 := Nat.cast_injective (h1.symm.trans h2); omega)
    ha_sum
    (fun n ↦ by
      let B_n : Finset V := combBallFinset (supportGraph w hG.graphWeight) x (n + 1)
      let C_n : ℝ := (Real.sqrt (2 * t₀) / (η * d.delta)) * Real.exp (-α * ((n + 1 : ℕ) : ℝ) ^ 2)
      have hC_nn : 0 ≤ C_n :=
        mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (mul_pos hη_pos hδ_pos).le) (Real.exp_nonneg _)
      have h_le_fin : ∀ y : V,
          (if P n y then gaussianParametrix θ d.dist x y t₀ * θ y else 0) ≤
            if y ∈ B_n then C_n else 0 := fun y ↦ by
        split_ifs with hP hyB
        · have hyx : y ≠ x := by
            rintro rfl; dsimp only [P, dG] at hP
            rw [(combGraphDist w hG.graphWeight hG.connected).dist_self] at hP
            exact absurd hP (by positivity)
          rw [gaussianParametrix_of_pos θ d.dist x y ht₀]
          set u : ℝ := Real.sqrt (θ x * θ y) * d.dist x y
          have h_u_bound : u * Real.exp (-(1 / (2 * t₀)) * u ^ 2) ≤ Real.sqrt (2 * t₀) :=
            (exp_neg_sq_mul_le (by positivity)).trans_eq (by rw [one_div, Real.sqrt_inv, inv_inv])
          have h_denom_ge := mul_le_mul (Real.sqrt_le_sqrt (hη.lt_apply x).le)
            (d.delta_le_of_ne x y hyx.symm) hδ_pos.le (Real.sqrt_nonneg _)
          have h_first : Real.sqrt (θ y) *
              Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) ≤
              Real.sqrt (2 * t₀) / (Real.sqrt η * d.delta) := by
            have hu_eq : u = Real.sqrt (θ y) * (Real.sqrt (θ x) * d.dist x y) := by
              dsimp only [u]; rw [Real.sqrt_mul (hθ_nn x)]; ring
            have husq : -(1 / (2 * t₀)) * u ^ 2 = -(θ x * θ y * d.dist x y ^ 2) / (2 * t₀) := by
              dsimp only [u]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hθ_nn x) (hθ_nn y))]; ring
            rw [husq] at h_u_bound; rw [le_div_iff₀ (by positivity)]
            calc (Real.sqrt (θ y) * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) *
                    (Real.sqrt η * d.delta)
                ≤ (Real.sqrt (θ y) * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) *
                    (Real.sqrt (θ x) * d.dist x y) :=
                  mul_le_mul_of_nonneg_left h_denom_ge (by positivity)
              _ = u * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) := by rw [hu_eq]; ring
              _ ≤ Real.sqrt (2 * t₀) := h_u_bound
          have hd_ge : c₀ * ((n + 1 : ℕ) : ℝ) ≤ d.dist x y := by
            have h1 := hc₀_le x y; dsimp only [P, dG] at hP; rwa [hP] at h1
          have h_second : Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) ≤
              Real.exp (-α * ((n + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Real.exp_le_exp]
            have hθxy : η ^ 2 ≤ θ x * θ y := by
              rw [sq]; exact mul_le_mul (hη.lt_apply x).le (hη.lt_apply y).le hη_pos.le (hθ_nn x)
            have hd2 : (c₀ * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ d.dist x y ^ 2 :=
              pow_le_pow_left₀ (by positivity) hd_ge 2
            have h1 : η ^ 2 * (c₀ * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ θ x * θ y * d.dist x y ^ 2 :=
              mul_le_mul hθxy hd2 (sq_nonneg _) (mul_nonneg (hθ_nn x) (hθ_nn y))
            dsimp only [α]
            have h_rhs : -(η ^ 2 * c₀ ^ 2 / (2 * t₀)) * ((n + 1 : ℕ) : ℝ) ^ 2 =
                -(η ^ 2 * (c₀ * ((n + 1 : ℕ) : ℝ)) ^ 2) / (2 * t₀) := by ring
            rw [h_rhs, neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          have h_split : (Real.sqrt (θ x * θ y))⁻¹ *
              Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t₀) * θ y =
              (Real.sqrt η)⁻¹ * ((Real.sqrt η / Real.sqrt (θ x)) *
                (Real.sqrt (θ y) * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) *
                Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) := by
            have hexp : Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t₀) =
                Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) *
                Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp, Real.sqrt_mul (hθ_nn x)]
            have hdiv : θ y / Real.sqrt (θ y) = Real.sqrt (θ y) := Real.div_sqrt
            calc (Real.sqrt (θ x) * Real.sqrt (θ y))⁻¹ *
                    (Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) *
                      Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) * θ y
                = (Real.sqrt (θ x))⁻¹ * (θ y / Real.sqrt (θ y)) *
                    Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) *
                    Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) := by ring
              _ = (Real.sqrt (θ x))⁻¹ * Real.sqrt (θ y) *
                    Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) *
                    Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)) := by rw [hdiv]
              _ = (Real.sqrt η)⁻¹ * ((Real.sqrt η / Real.sqrt (θ x)) *
                    (Real.sqrt (θ y) * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) *
                    Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) := by
                  field_simp [(Real.sqrt_pos.mpr hη_pos).ne', (Real.sqrt_pos.mpr (hθ x)).ne']
          have h_sqrt_rat : Real.sqrt η / Real.sqrt (θ x) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.mpr (hθ x))).mpr (Real.sqrt_le_sqrt (hη.lt_apply x).le)
          have h_rhs_nn : 0 ≤ 1 * (Real.sqrt (2 * t₀) / (Real.sqrt η * d.delta)) := by positivity
          rw [h_split]
          calc (Real.sqrt η)⁻¹ * ((Real.sqrt η / Real.sqrt (θ x)) *
                  (Real.sqrt (θ y) * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀))) *
                  Real.exp (-(θ x * θ y * d.dist x y ^ 2) / (2 * t₀)))
              ≤ (Real.sqrt η)⁻¹ * (1 * (Real.sqrt (2 * t₀) / (Real.sqrt η * d.delta)) *
                  Real.exp (-α * ((n + 1 : ℕ) : ℝ) ^ 2)) := by gcongr
            _ = C_n := by
                dsimp only [C_n]
                have hη_eq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη_pos.le
                field_simp [(Real.sqrt_pos.mpr hη_pos).ne', hη_pos.ne', hδ_pos.ne']; nlinarith
        · exfalso; apply hyB
          obtain ⟨m, p, hp, hm⟩ :=
            exists_walk_length_eq_combGraphDist hG.graphWeight hG.connected x y
          have hm_eq : m = n + 1 := Nat.cast_injective (hm.symm.trans hP)
          dsimp only [B_n]; rw [← hm_eq, ← hp]; exact mem_combBallFinset_of_walk p
        · exact hC_nn
        · exact le_rfl
      have h_fin_sum : Summable (fun y : V ↦ if y ∈ B_n then C_n else 0) :=
        summable_of_ne_finset_zero (s := B_n) fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy
      have hs_slice := Summable.of_nonneg_of_le
        (fun y ↦ by
          split_ifs
          · exact mul_nonneg (gaussianParametrix_nonneg hθ d.dist x y t₀) (hθ_nn y)
          · exact le_rfl)
        h_le_fin h_fin_sum
      refine ⟨hs_slice, ?_⟩
      have h_card : (B_n.card : ℝ) ≤ R ^ (n + 1) := by
        dsimp only [B_n, R]
        exact_mod_cast card_combBallFinset_le (fun u ↦ by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact degree_supportGraph_le w N hG.graphWeight u) x (n + 1)
      have h_sum_eq : (∑' y : V, if y ∈ B_n then C_n else 0) = (B_n.card : ℝ) * C_n := by
        rw [tsum_eq_sum fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy,
          Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h,
          Finset.sum_const, nsmul_eq_mul]
      calc (∑' y : V, if P n y then gaussianParametrix θ d.dist x y t₀ * θ y else 0)
          ≤ ∑' y : V, (if y ∈ B_n then C_n else 0) := hs_slice.tsum_le_tsum h_le_fin h_fin_sum
        _ = (B_n.card : ℝ) * C_n := h_sum_eq
        _ ≤ R ^ (n + 1) * C_n := mul_le_mul_of_nonneg_right h_card hC_nn
        _ = a n := by dsimp only [a, C_n]; ring)
  have h0 : gaussianParametrix θ d.dist x x t₀ * θ x = 1 := by
    rw [gaussianParametrix_diag_eq hθ d.dist_self, inv_mul_cancel₀ (hθ x).ne']
  exact ⟨hpart.1, hpart.2.trans (by rw [h0])⟩

/-- Specialization of Proposition 7 to the **combinatorial graph distance** $d_G$. -/
theorem isParametrix_gaussianParametrix_combGraphDist {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] :
    IsParametrix w θ 0
      (gaussianParametrix θ (combGraphDist w hG.graphWeight hG.connected).dist) :=
  isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N
    (combGraphDist w hG.graphWeight hG.connected) zero_lt_one (fun x y ↦ by rw [one_mul])

/-- Specialization of Proposition 7 to the **normalized combinatorial graph distance** $\rho_G$. -/
theorem isParametrix_gaussianParametrix_normalizedCombGraphDist {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] :
    IsParametrix w θ 0 (gaussianParametrix θ (normalizedCombGraphDist w θ M).dist) :=
  isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N
    (normalizedCombGraphDist w θ M)
    (inv_pos.mpr (Real.sqrt_pos.mpr (laplacianSupRatio_pos M)))
    (fun _ _ ↦ by rw [normalizedCombGraphDist_dist])

/-- Specialization of Proposition 7 to the **degenerate conductance intrinsic metric**
$d_\theta^w$. -/
theorem isParametrix_gaussianParametrix_degenerateConductanceDist {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [hbd : IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] :
    IsParametrix w θ 0 (gaussianParametrix θ (degenerateConductanceDist w θ M).dist) :=
  isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N
    (degenerateConductanceDist w θ M)
    (Real.sqrt_pos.mpr (lt_min zero_lt_one (inv_pos.mpr hbd.bound_pos)))
    (mul_combGraphDist_le_weightedDist hG.graphWeight hG.connected
      (Real.sqrt_nonneg _) (degenerateConductanceEdgeCost_ge M))

/-- Specialization of Proposition 7 to the **Laplacian-adapted path metric** $\tilde{d}_G$. -/
theorem isParametrix_gaussianParametrix_laplacianAdaptedDist {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [hbd : IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] :
    IsParametrix w θ 0 (gaussianParametrix θ (laplacianAdaptedDist w θ M).dist) :=
  isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N
    (laplacianAdaptedDist w θ M)
    (lt_min zero_lt_one (Real.sqrt_pos.mpr (inv_pos.mpr hbd.bound_pos)))
    (mul_combGraphDist_le_weightedDist hG.graphWeight hG.connected
      (le_min zero_le_one (Real.sqrt_nonneg _)) (laplacianAdaptedEdgeCost_ge M))

/-- Specialization of Proposition 7 to the **edge-weighted graph distance** $\tilde{d}_G$
under `(E1)` (`main.tex:1204–1205`). -/
theorem isParametrix_gaussianParametrix_edgeWeightedGraphDist {V : Type*} (w : V → V → ℝ)
    {θ : V → ℝ} {M η δ_tilde : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] [hE1 : HasEdgeWeightLowerBound w δ_tilde] :
    IsParametrix w θ 0
      (gaussianParametrix θ
        (edgeWeightedGraphDist w δ_tilde hG.graphWeight hG.connected).dist) :=
  isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N
    (edgeWeightedGraphDist w δ_tilde hG.graphWeight hG.connected)
    hE1.lower_pos
    (mul_combGraphDist_le_weightedDist hG.graphWeight hG.connected hE1.lower_pos.le
      fun u v hadj ↦ hE1.lower_le u v ((supportGraph_adj w hG.graphWeight u v).mp hadj).ne')

end GaussianParametrix

/-! ### 4. Section 1.2.3: Gaussian Heat Kernel Expansion (`main.tex:284–291`) -/

section GaussianHeatKernelExpansion

/-- **Section 1.2.3 (`main.tex:284–291`)**: whenever the dilated Gaussian $H_d$ is a parametrix of
order $0$, the heat kernel $H_G$ on $G$ admits the exact expansion
$H_G(x, y; t) = (\theta(x)\theta(y))^{-1/2} \exp(-\theta(x)\theta(y) d(x, y)^2 / t) +
(H_d * F_d)(x, y; t)$ for all $t > 0$. -/
theorem gaussianHeatKernel_eq {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    (d : LowerBoundedGraphMetric V) {H_G : V → V → ℝ → ℝ}
    (h_param : IsParametrix w θ 0 (gaussianParametrix θ d.dist))
    (hHG : IsHeatKernel w θ H_G) (x y : V) {t : ℝ} (ht : 0 < t) :
    H_G x y t =
      (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t) +
        graphConv θ (gaussianParametrix θ d.dist)
          (parametrixNeumannSeries w θ (gaussianParametrix θ d.dist)) x y t := by
  rw [heatKernel_eq_parametrixHeatKernel (M := M) h_param hHG x y ht,
    gaussianParametrix_of_pos θ d.dist x y ht]

/-- **Section 1.2.3 & Proposition 7 combined**: under `(G1)`, `(G2)`, `(G3')`, and a
combinatorial lower bound $c_0 d_G \le d$, the heat kernel $H_G$ expands around $H_d$. -/
theorem gaussianHeatKernel_eq_of_combLowerBound {V : Type*} (w : V → V → ℝ) {θ : V → ℝ}
    {M η c₀ : ℝ} (N : ℕ) [hG : IsInfiniteWeightedGraph V w θ]
    [IsLaplacianBounded w θ M] [HasVertexWeightLowerBound θ η]
    [IsBoundedCombinatorialDegree w N] (d : LowerBoundedGraphMetric V)
    (hc₀_pos : 0 < c₀)
    (hc₀_le : ∀ x y : V, c₀ * (combGraphDist w hG.graphWeight hG.connected).dist x y ≤ d.dist x y)
    {H_G : V → V → ℝ → ℝ} (hHG : IsHeatKernel w θ H_G) (x y : V) {t : ℝ} (ht : 0 < t) :
    H_G x y t =
      (Real.sqrt (θ x * θ y))⁻¹ * Real.exp (-(θ x * θ y * d.dist x y ^ 2) / t) +
        graphConv θ (gaussianParametrix θ d.dist)
          (parametrixNeumannSeries w θ (gaussianParametrix θ d.dist)) x y t :=
  gaussianHeatKernel_eq (M := M) d
    (isParametrix_gaussianParametrix_of_combLowerBound w (M := M) (η := η) N d hc₀_pos hc₀_le)
    hHG x y ht

end GaussianHeatKernelExpansion

/-! ### 5. Concrete Intended-Domain Instances for `(E1)` and `(V1)` on $\mathbb{Z}$ -/

section ConcreteGaussianInstances

open WeightedGraph in
private def walkOfGraphEq {V : Type*} {G H : SimpleGraph V} (h : G = H) {u v : V} :
    G.Walk u v → H.Walk u v
  | .nil => .nil
  | .cons hadj q => .cons (h ▸ hadj) (walkOfGraphEq h q)

private lemma length_walkOfGraphEq {V : Type*} {G H : SimpleGraph V} (h : G = H) {u v : V}
    (p : G.Walk u v) : (walkOfGraphEq h p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkOfGraphEq, ih]

private lemma exists_intLineWalk_length_eq (x y : ℤ) :
    ∃ q : SimpleGraph.intLineGraph.Walk x y, q.length = (x - y).natAbs := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (x - y).natAbs = n := ⟨_, rfl⟩
  rw [hn]
  induction n generalizing x with
  | zero =>
    have hxy : x = y := by omega
    subst hxy; exact ⟨.nil, rfl⟩
  | succ n ih =>
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hadj : SimpleGraph.intLineGraph.Adj x (x + 1) :=
        SimpleGraph.intLineGraph_adj.mpr (by rw [abs_of_nonpos (by omega)]; omega)
      obtain ⟨q, hq⟩ := ih (x + 1) (by omega)
      exact ⟨.cons hadj q, by simp [hq]⟩
    · simp at hn
    · have hadj : SimpleGraph.intLineGraph.Adj x (x - 1) :=
        SimpleGraph.intLineGraph_adj.mpr (by rw [abs_of_pos (by omega)]; omega)
      obtain ⟨q, hq⟩ := ih (x - 1) (by omega)
      exact ⟨.cons hadj q, by simp [hq]⟩

private lemma walk_weight_one_eq_length_gp {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

open WeightedGraph in
private lemma combGraphDist_intLine_eq (x y : ℤ) :
    (combGraphDist (simpleGraphWeight SimpleGraph.intLineGraph)
      (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
      intLine_isInfiniteWeightedGraph.connected).dist x y = ((x - y).natAbs : ℝ) := by
  obtain ⟨m, p, hp, hm⟩ := exists_walk_length_eq_combGraphDist
    (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
    intLine_isInfiniteWeightedGraph.connected x y
  rw [hm]
  congr 1
  have hsupp := supportGraph_simpleGraphWeight SimpleGraph.intLineGraph
  let hp' := walkOfGraphEq hsupp p
  have hle1 : (x - y).natAbs ≤ m := by
    have hed : SimpleGraph.intLineGraph.edist x y ≤ (m : ℕ∞) := by
      rw [← hp, ← length_walkOfGraphEq hsupp p]
      exact SimpleGraph.edist_le hp'
    rw [SimpleGraph.edist_intLineGraph] at hed
    exact Nat.cast_le.mp hed
  have hle2 : m ≤ (x - y).natAbs := by
    obtain ⟨q, hq_len⟩ := exists_intLineWalk_length_eq x y
    let q' := walkOfGraphEq hsupp.symm q
    have hw_le := SimpleGraph.weightedDist_le_weight
      (G := supportGraph (simpleGraphWeight SimpleGraph.intLineGraph)
        (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph))
      (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) q'
    rw [combGraphDist_apply] at hm
    rw [hm, walk_weight_one_eq_length_gp, length_walkOfGraphEq hsupp.symm q, hq_len] at hw_le
    exact Nat.cast_le.mp hw_le
  exact le_antisymm hle2 hle1

/-- The combinatorial graph distance on $\mathbb{Z}$ with unit vertex weights satisfies the
volume doubling condition `(V1)` with constant $C_d = 3$. -/
theorem intLine_isVolumeDoubling :
    let _ := intLine_isInfiniteWeightedGraph
    IsVolumeDoubling (fun _ : ℤ ↦ (1 : ℝ))
      (combGraphDist (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
        (WeightedGraph.isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
        intLine_isInfiniteWeightedGraph.connected).dist 3 where
  const_pos := by norm_num
  summable_ball x r := by
    classical
    obtain ⟨N, hN⟩ := exists_nat_gt r
    refine summable_of_ne_finset_zero (s := Finset.Icc (x - (N : ℤ)) (x + (N : ℤ))) fun y hy ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy
    rw [combGraphDist_intLine_eq]
    have hge : r ≤ ((x - y).natAbs : ℝ) := by
      have habs : (N : ℝ) ≤ ((x - y).natAbs : ℝ) := by
        have hnat : N ≤ (x - y).natAbs := by omega
        exact_mod_cast hnat
      linarith
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)
  doubling x r hr := by
    classical
    let dZ := (combGraphDist (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (WeightedGraph.isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
      intLine_isInfiniteWeightedGraph.connected).dist
    let m : ℕ := ⌈r⌉₊ - 1
    have hm_lt : (m : ℝ) < r := by
      have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
      have h1 : ((⌈r⌉₊ - 1 : ℕ) : ℝ) = (⌈r⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      dsimp only [m]
      rw [h1]
      linarith [Nat.ceil_lt_add_one hr.le]
    have hr_le : r ≤ (m + 1 : ℝ) := by
      have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
      have h1 : ((⌈r⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈r⌉₊ : ℝ) := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
      dsimp only [m]
      linarith [Nat.le_ceil r]
    have hball_r :
        volumeBall (fun _ : ℤ ↦ (1 : ℝ)) dZ x r = (2 * (m : ℝ) + 1) := by
      dsimp only [volumeBall, dZ]
      simp_rw [combGraphDist_intLine_eq]
      let S₁ : Finset ℤ := Finset.Icc (x - (m : ℤ)) (x + (m : ℤ))
      rw [tsum_eq_sum (s := S₁)]
      · have hsum1 : ∑ y ∈ S₁, (if ((x - y).natAbs : ℝ) < r then (1 : ℝ) else 0) =
            ∑ _y ∈ S₁, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Finset.mem_Icc] at hy
          have hle_m : ((x - y).natAbs : ℝ) ≤ (m : ℝ) := by
            have hnat : (x - y).natAbs ≤ m := by omega
            exact_mod_cast hnat
          exact ite_eq_left_iff.mpr fun h ↦ absurd (hle_m.trans_lt hm_lt) h
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [S₁]
        rw [Int.card_Icc]
        have hcard : x + (m : ℤ) + 1 - (x - (m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hcard, Int.toNat_natCast]
        push_cast; ring
      · intro y hy
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy
        have hgt_m : (m + 1 : ℕ) ≤ (x - y).natAbs := by omega
        have hge_r : r ≤ ((x - y).natAbs : ℝ) := by
          have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((x - y).natAbs : ℝ) := Nat.cast_le.mpr hgt_m
          push_cast at hcast
          linarith
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge_r)
    have hball_2r :
        volumeBall (fun _ : ℤ ↦ (1 : ℝ)) dZ x (2 * r) ≤ (4 * (m : ℝ) + 3) := by
      dsimp only [volumeBall, dZ]
      simp_rw [combGraphDist_intLine_eq]
      let S₂ : Finset ℤ := Finset.Icc (x - ((2 * m + 1 : ℕ) : ℤ)) (x + ((2 * m + 1 : ℕ) : ℤ))
      rw [tsum_eq_sum (s := S₂)]
      · have hsum2 : ∑ y ∈ S₂, (if ((x - y).natAbs : ℝ) < 2 * r then (1 : ℝ) else 0) ≤
            ∑ _y ∈ S₂, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs <;> norm_num
        refine hsum2.trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [S₂]
        rw [Int.card_Icc]
        have hcard : x + ((2 * m + 1 : ℕ) : ℤ) + 1 - (x - ((2 * m + 1 : ℕ) : ℤ)) =
            ((4 * m + 3 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hcard, Int.toNat_natCast]
        push_cast; ring
      · intro y hy
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy
        have hgt_2m : 2 * m + 2 ≤ (x - y).natAbs := by push_cast at hy; omega
        have hge_2r : 2 * r ≤ ((x - y).natAbs : ℝ) := by
          have hcast : ((2 * m + 2 : ℕ) : ℝ) ≤ ((x - y).natAbs : ℝ) := Nat.cast_le.mpr hgt_2m
          push_cast at hcast
          linarith
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge_2r)
    rw [hball_r]
    linarith [hball_2r, (Nat.cast_nonneg (α := ℝ) m)]

/-- Concrete instantiation of Proposition 7 under `(E1)` (`edgeWeightedGraphDist`) on $\mathbb{Z}$
with unit edge and vertex weights. -/
theorem isParametrix_gaussianParametrix_intLine_edgeWeighted :
    let _ := intLine_isInfiniteWeightedGraph
    let _ := intLine_hasEdgeWeightLowerBound
    IsParametrix (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) (fun _ : ℤ ↦ 1) 0
      (gaussianParametrix (fun _ : ℤ ↦ 1)
        (edgeWeightedGraphDist (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
          (1 / 2) (WeightedGraph.isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
          intLine_isInfiniteWeightedGraph.connected).dist) := by
  let _ := intLine_isInfiniteWeightedGraph
  let _ := intLine_isLaplacianBounded
  let _ := intLine_hasVertexWeightLowerBound
  let _ := intLine_isBoundedCombinatorialDegree
  let _ := intLine_hasEdgeWeightLowerBound
  exact isParametrix_gaussianParametrix_edgeWeightedGraphDist
    (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) (M := 2) (η := 1 / 2)
    (δ_tilde := 1 / 2) 2

/-- Concrete instantiation of Proposition 7 under volume doubling `(V1)` on $\mathbb{Z}$ with unit
edge and vertex weights. -/
theorem isParametrix_gaussianParametrix_intLine_volumeDoubling :
    let _ := intLine_isInfiniteWeightedGraph
    IsParametrix (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) (fun _ : ℤ ↦ 1) 0
      (gaussianParametrix (fun _ : ℤ ↦ 1)
        (combGraphDist (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
          (WeightedGraph.isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
          intLine_isInfiniteWeightedGraph.connected).dist) := by
  let _ := intLine_isInfiniteWeightedGraph
  let _ := intLine_isLaplacianBounded
  let _ := intLine_hasVertexWeightLowerBound
  let _ := intLine_isCombinatorialLocallyFinite
  let _ := intLine_isVolumeDoubling
  exact isParametrix_gaussianParametrix_of_volumeDoubling
    (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) (M := 2) (η := 1 / 2) (C_d := 3)
    (combGraphDist (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (WeightedGraph.isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
      intLine_isInfiniteWeightedGraph.connected)

end ConcreteGaussianInstances

end Papers.arxiv_2404_11535

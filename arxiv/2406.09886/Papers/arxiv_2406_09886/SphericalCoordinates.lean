module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Order.PiLex

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Spherical Coordinates, Geodesic Distance, Lexicographic Order, and Planar Rotation

Formalization of the spherical coordinate parameterization (`eq:def_spherical_coordinates`),
lexicographic order on $\mathbb{S}^{d-1}$, geodesic distance (including
`aemeasurable_sphereDist_pair`), order statistics with endpoints, and last-two-coordinate planar
rotations from Section 2.1 (lines 486–547) of Aurzada–Döring–Pitters (`arXiv:2406.09886`).
-/

@[expose] public section

open MeasureTheory Metric Set Finset Real
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Spherical coordinates on `EuclideanSpace ℝ (Fin d)` -/

section SphericalCoordinates

/-- Euclidean norm of the trailing coordinates `(x_k, …, x_{d-1})` of `x`. -/
noncomputable def sphericalTailNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  √(∑ j : Fin d with k ≤ j.1, (x j) ^ 2)

theorem sphericalTailNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalTailNorm x k = √(∑ j : Fin d with k ≤ j.1, (x j) ^ 2) := rfl

/-- Polar angle `φ_k(x) ∈ [0, π]` for `k : Fin (d - 2)`, defaulting to `0` when the trailing
tail norm vanishes. -/
noncomputable def sphericalPhi (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 2)) : ℝ :=
  if sphericalTailNorm x k.1 = 0 then 0
  else Real.arccos (x ⟨k.1, by omega⟩ / sphericalTailNorm x k.1)

theorem sphericalPhi_def (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 2)) :
    sphericalPhi d hd x k =
      if sphericalTailNorm x k.1 = 0 then 0
      else Real.arccos (x ⟨k.1, by omega⟩ / sphericalTailNorm x k.1) := rfl

/-- Azimuthal angle `θ(x) ∈ [0, 2π)` in the last two coordinates `(x_{d-1}, x_{d-2})`, defaulting
to `0` when both components vanish. -/
noncomputable def sphericalTheta (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let a := Complex.arg ((x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I)
  if a < 0 then a + 2 * Real.pi else a

theorem sphericalTheta_def (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalTheta d hd x =
      let a := Complex.arg ((x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I)
      if a < 0 then a + 2 * Real.pi else a := rfl

/-- Split a trailing coordinate sum into the leading `d - 2` terms and the last two terms. -/
theorem sum_filter_split_last_two {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ d - 2)
    (f : Fin d → ℝ) :
    (∑ j : Fin d with k ≤ j.1, f j) =
      (∑ j : Fin (d - 2) with k ≤ j.1, f ⟨j.1, by omega⟩) +
        (f ⟨d - 2, by omega⟩ + f ⟨d - 1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j : Fin d ↦ k ≤ j.1)
    (fun j : Fin d ↦ j.1 < d - 2)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (d - 2)))
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [show ((Finset.univ.filter fun j : Fin d ↦ k ≤ j.1).filter fun j : Fin d ↦ ¬j.1 < d - 2) =
        {⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega,
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

private lemma sum_fin_split_last_two {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    (∑ i : Fin d, f i) =
      (∑ k : Fin (d - 2), f ⟨k.1, by omega⟩) + (f ⟨d - 2, by omega⟩ + f ⟨d - 1, by omega⟩) := by
  simpa using sum_filter_split_last_two hd (Nat.zero_le (d - 2)) f

theorem sphericalTailNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ sphericalTailNorm x k := Real.sqrt_nonneg _

theorem sphericalTailNorm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalTailNorm x k ^ 2 = ∑ j : Fin d with k ≤ j.1, (x j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sphericalTailNorm_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    sphericalTailNorm x 0 = ‖x‖ := by
  rw [sphericalTailNorm, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt <| Finset.sum_congr (by ext; simp) fun _ _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]

private lemma norm_lastTwoComplex {d : ℕ} (hd : 2 ≤ d) (x : Euc d) :
    ‖(x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I‖ =
      sphericalTailNorm x (d - 2) := by
  have h := sum_filter_split_last_two hd le_rfl (fun j ↦ (x j) ^ 2)
  rw [show (Finset.univ.filter fun j : Fin (d - 2) ↦ d - 2 ≤ j.1) = ∅ by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega, Finset.sum_empty, zero_add] at h
  rw [Complex.norm_def, Complex.normSq_apply, sphericalTailNorm, h]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]; congr 1; ring

theorem sphericalPhi_mem_Icc (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 2)) : sphericalPhi d hd x k ∈ Set.Icc 0 Real.pi := by
  unfold sphericalPhi; split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem sphericalTheta_mem_Ico (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalTheta d hd x ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold sphericalTheta
  set z : ℂ := (x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I
  have h1 := Complex.neg_pi_lt_arg z; have h2 := Complex.arg_le_pi z
  dsimp only; split_ifs with ha
  · exact ⟨by linarith, by linarith⟩
  · push Not at ha; exact ⟨ha, by linarith [Real.pi_pos]⟩

theorem sphericalPhi_smul_of_pos (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (d - 2)) :
    sphericalPhi d hd (c • x) k = sphericalPhi d hd x k := by
  have htn : sphericalTailNorm (c • x) k.1 = c * sphericalTailNorm x k.1 := by
    unfold sphericalTailNorm
    rw [show (∑ j : Fin d with k.1 ≤ j.1, ((c • x) j) ^ 2) =
        c ^ 2 * ∑ j : Fin d with k.1 ≤ j.1, (x j) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [PiLp.smul_apply, mul_pow],
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold sphericalPhi; rw [htn]
  simp only [mul_eq_zero, hc.ne', false_or, PiLp.smul_apply, smul_eq_mul]
  split_ifs; · rfl
  · rw [mul_div_mul_left _ _ hc.ne']

theorem sphericalTheta_smul_of_pos (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalTheta d hd (c • x) = sphericalTheta d hd x := by
  unfold sphericalTheta
  rw [show ((c • x) ⟨d - 1, by omega⟩ : ℂ) + ((c • x) ⟨d - 2, by omega⟩ : ℂ) * Complex.I =
      (c : ℂ) * ((x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I) by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring, Complex.arg_real_mul _ hc]

private lemma sphericalTailNorm_step_sin_cos (d : ℕ) (hd : 2 ≤ d) (x : Euc d) (k : Fin (d - 2)) :
    x ⟨k.1, by omega⟩ = sphericalTailNorm x k.1 * Real.cos (sphericalPhi d hd x k) ∧
      sphericalTailNorm x (k.1 + 1) =
        sphericalTailNorm x k.1 * Real.sin (sphericalPhi d hd x k) := by
  have hstep : sphericalTailNorm x k.1 ^ 2 =
      (x ⟨k.1, by omega⟩) ^ 2 + sphericalTailNorm x (k.1 + 1) ^ 2 := by
    rw [sphericalTailNorm_sq, sphericalTailNorm_sq,
      show (Finset.univ.filter fun j : Fin d ↦ k.1 ≤ j.1) =
        insert ⟨k.1, by omega⟩ (Finset.univ.filter fun j : Fin d ↦ k.1 + 1 ≤ j.1) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
  unfold sphericalPhi; split_ifs with h0
  · rw [h0, zero_pow two_ne_zero] at hstep
    simp [sq_eq_zero_iff.mp (by nlinarith : (x ⟨k.1, by omega⟩) ^ 2 = 0),
      sq_eq_zero_iff.mp (by nlinarith : sphericalTailNorm x (k.1 + 1) ^ 2 = 0), h0]
  · have hpos : 0 < sphericalTailNorm x k.1 :=
      lt_of_le_of_ne (sphericalTailNorm_nonneg x k.1) (Ne.symm h0)
    have hdiv : |x ⟨k.1, by omega⟩ / sphericalTailNorm x k.1| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpos.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (sphericalTailNorm x (k.1 + 1))])
    have hsub : 1 - (x ⟨k.1, by omega⟩ / sphericalTailNorm x k.1) ^ 2 =
        (sphericalTailNorm x (k.1 + 1) / sphericalTailNorm x k.1) ^ 2 := by
      field_simp [h0]; linarith
    exact ⟨by rw [Real.cos_arccos (abs_le.mp hdiv).1 (abs_le.mp hdiv).2, mul_div_cancel₀ _ h0],
      by rw [Real.sin_arccos, hsub,
          Real.sqrt_sq (div_nonneg (sphericalTailNorm_nonneg x _) hpos.le),
          mul_div_cancel₀ _ h0]⟩

private lemma sphericalTailNorm_eq_norm_mul_prod_sin (d : ℕ) (hd : 2 ≤ d) (x : Euc d) :
    ∀ n : ℕ, n ≤ d - 2 →
      sphericalTailNorm x n =
        ‖x‖ * ∏ j : Fin (d - 2) with j.1 < n, Real.sin (sphericalPhi d hd x j) := by
  intro n; induction n with
  | zero => intro _; simp [sphericalTailNorm_zero]
  | succ n ih =>
    intro hn
    rw [(sphericalTailNorm_step_sin_cos d hd x ⟨n, by omega⟩).2, ih (by omega),
      show (Finset.univ.filter fun j : Fin (d - 2) ↦ j.1 < n + 1) =
        insert ⟨n, by omega⟩ (Finset.univ.filter fun j : Fin (d - 2) ↦ j.1 < n) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.prod_insert (by simp)]; ring

/-- Reconstruction of the first `d - 2` coordinates (`eq:def_spherical_coordinates`). -/
theorem eq_mul_cos_sphericalPhi (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 2)) :
    x ⟨k.1, by omega⟩ =
      ‖x‖ * Real.cos (sphericalPhi d hd x k) *
        ∏ j : Fin (d - 2) with j.1 < k.1, Real.sin (sphericalPhi d hd x j) := by
  rw [(sphericalTailNorm_step_sin_cos d hd x k).1,
    sphericalTailNorm_eq_norm_mul_prod_sin d hd x k.1 (by omega)]; ring

/-- Reconstruction of the last two coordinates `(x_{d-2}, x_{d-1})`. -/
theorem last_two_eq_sin_cos_sphericalTheta (d : ℕ) (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ⟨d - 2, by omega⟩ =
        ‖x‖ * Real.sin (sphericalTheta d hd x) *
          ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd x j) ∧
      x ⟨d - 1, by omega⟩ =
        ‖x‖ * Real.cos (sphericalTheta d hd x) *
          ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd x j) := by
  set z : ℂ := (x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I
  have hsin : Real.sin (sphericalTheta d hd x) = Real.sin (Complex.arg z) := by
    unfold sphericalTheta; dsimp only; split_ifs <;> simp [Real.sin_add_two_pi, z]
  have hcos : Real.cos (sphericalTheta d hd x) = Real.cos (Complex.arg z) := by
    unfold sphericalTheta; dsimp only; split_ifs <;> simp [Real.cos_add_two_pi, z]
  have hprod : sphericalTailNorm x (d - 2) =
      ‖x‖ * ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd x j) := by
    simpa [Finset.filter_true_of_mem fun (j : Fin (d - 2)) (_ : j ∈ Finset.univ) ↦ j.isLt] using
      sphericalTailNorm_eq_norm_mul_prod_sin d hd x (d - 2) le_rfl
  exact ⟨by rw [show x ⟨d - 2, by omega⟩ = z.im by simp [z], ← Complex.norm_mul_sin_arg,
      norm_lastTwoComplex hd x, hsin, hprod]; ring,
    by rw [show x ⟨d - 1, by omega⟩ = z.re by simp [z], ← Complex.norm_mul_cos_arg,
      norm_lastTwoComplex hd x, hcos, hprod]; ring⟩

private lemma measurable_sphericalTailNorm {d : ℕ} (k : ℕ) :
    Measurable (fun x : Euc d ↦ sphericalTailNorm x k) := by unfold sphericalTailNorm; fun_prop

theorem measurable_sphericalPhi_apply (d : ℕ) (hd : 2 ≤ d) (k : Fin (d - 2)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ sphericalPhi d hd x k) :=
  Measurable.ite ((measurable_sphericalTailNorm k.1) (measurableSet_singleton 0)) measurable_const
    (Real.continuous_arccos.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, by omega⟩ : Fin d)).continuous.measurable).div
        (measurable_sphericalTailNorm k.1)))

theorem measurable_sphericalPhi (d : ℕ) (hd : 2 ≤ d) : Measurable (sphericalPhi d hd) :=
  Measurable.of_eval (measurable_sphericalPhi_apply d hd)

theorem measurable_sphericalTheta (d : ℕ) (hd : 2 ≤ d) : Measurable (sphericalTheta d hd) := by
  have ha := Complex.measurable_arg.comp
    ((Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨d - 1, by omega⟩ : Fin d)).continuous.measurable).add
      ((Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨d - 2, by omega⟩ : Fin d)).continuous.measurable).mul
        (measurable_const (a := Complex.I))))
  exact Measurable.ite (ha measurableSet_Iio) (ha.add measurable_const) ha

/-- Spherical-coordinate expansion of the inner product (lines 555–560 of `occupation_time.tex`). -/
theorem inner_eq_spherical_sum (d : ℕ) (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ =
      ‖x‖ * ‖y‖ *
        ((∑ k : Fin (d - 2),
            Real.cos (sphericalPhi d hd x k) * Real.cos (sphericalPhi d hd y k) *
              ∏ j : Fin (d - 2) with j.1 < k.1,
                Real.sin (sphericalPhi d hd x j) * Real.sin (sphericalPhi d hd y j)) +
          Real.cos (sphericalTheta d hd x - sphericalTheta d hd y) *
            ∏ j : Fin (d - 2),
              Real.sin (sphericalPhi d hd x j) * Real.sin (sphericalPhi d hd y j)) := by
  obtain ⟨hx1, hx2⟩ := last_two_eq_sin_cos_sphericalTheta d hd x
  obtain ⟨hy1, hy2⟩ := last_two_eq_sin_cos_sphericalTheta d hd y
  rw [show ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm],
    sum_fin_split_last_two hd, mul_add, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eq_mul_cos_sphericalPhi d hd x k, eq_mul_cos_sphericalPhi d hd y k, Finset.prod_mul_distrib]
    ring
  · rw [hx1, hx2, hy1, hy2, Real.cos_sub, Finset.prod_mul_distrib]; ring

end SphericalCoordinates

/-! ### 2. Geodesic distance, lexicographic order, and planar rotation -/

section GeodesicOrderRotation

theorem aemeasurable_sphereDist_pair {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure α} {f g : α → sphere (0 : E) 1}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun a ↦ TauCeti.sphereDist (f a) (g a)) μ :=
  TauCeti.continuous_sphereDist.measurable.comp_aemeasurable (hf.prodMk hg)

/-- Strict lexicographic order on the unit sphere (lines 502–507 of `occupation_time.tex`). -/
def sphereLexLT (d : ℕ) (hd : 2 ≤ d) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  sphericalTheta d hd u < sphericalTheta d hd v ∨
    (sphericalTheta d hd u = sphericalTheta d hd v ∧
      ∃ k : Fin (d - 2),
        (∀ j : Fin (d - 2), j < k → sphericalPhi d hd u j = sphericalPhi d hd v j) ∧
        sphericalPhi d hd u k < sphericalPhi d hd v k)

theorem sphereLexLT_def (d : ℕ) (hd : 2 ≤ d) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLexLT d hd u v =
      (sphericalTheta d hd u < sphericalTheta d hd v ∨
        (sphericalTheta d hd u = sphericalTheta d hd v ∧
          ∃ k : Fin (d - 2),
            (∀ j : Fin (d - 2), j < k → sphericalPhi d hd u j = sphericalPhi d hd v j) ∧
            sphericalPhi d hd u k < sphericalPhi d hd v k)) := rfl

/-- Non-strict lexicographic order on the unit sphere (lines 502–507 of `occupation_time.tex`). -/
def sphereLexLE (d : ℕ) (hd : 2 ≤ d) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  u = v ∨ sphereLexLT d hd u v

theorem sphereLexLE_def (d : ℕ) (hd : 2 ≤ d) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLexLE d hd u v = (u = v ∨ sphereLexLT d hd u v) := rfl

theorem sphereLexLT_iff_theta_lt_of_ne (d : ℕ) (hd : 2 ≤ d)
    {u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hne : sphericalTheta d hd u ≠ sphericalTheta d hd v) :
    sphereLexLT d hd u v ↔ sphericalTheta d hd u < sphericalTheta d hd v := by
  simp [sphereLexLT, hne]

/-- Spherical-coordinate embedding into `ℝ ×ₗ Lex (Fin (d - 2) → ℝ)`. -/
noncomputable def sphereCoordsLex (d : ℕ) (hd : 2 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ ×ₗ Lex (Fin (d - 2) → ℝ) :=
  toLex (sphericalTheta d hd u, toLex (sphericalPhi d hd u))

theorem sphereCoordsLex_def (d : ℕ) (hd : 2 ≤ d) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereCoordsLex d hd u = toLex (sphericalTheta d hd u, toLex (sphericalPhi d hd u)) := rfl

theorem injective_sphereCoordsLex (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (sphereCoordsLex d hd) := by
  intro u v huv
  have hθ : sphericalTheta d hd u = sphericalTheta d hd v := congrArg (fun p ↦ (ofLex p).1) huv
  have hφ : ∀ k, sphericalPhi d hd u k = sphericalPhi d hd v k := fun k ↦
    congrFun (congrArg (fun p ↦ ofLex (ofLex p).2) huv) k
  apply Subtype.ext; ext i
  by_cases hi : i.1 < d - 2
  · have hu := eq_mul_cos_sphericalPhi d hd (u : Euc d) ⟨i.1, hi⟩
    have hv := eq_mul_cos_sphericalPhi d hd (v : Euc d) ⟨i.1, hi⟩
    rw [show (⟨i.1, by omega⟩ : Fin d) = i from Fin.ext rfl] at hu hv
    rw [hu, hv, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, hφ]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hφ j]
  · obtain ⟨hu1, hu2⟩ := last_two_eq_sin_cos_sphericalTheta d hd (u : Euc d)
    obtain ⟨hv1, hv2⟩ := last_two_eq_sin_cos_sphericalTheta d hd (v : Euc d)
    rcases (by omega : i.1 = d - 2 ∨ i.1 = d - 1) with h | h
    · rw [show i = ⟨d - 2, by omega⟩ from Fin.ext h, hu1, hv1, norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere v, hθ]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hφ j]
    · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext h, hu2, hv2, norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere v, hθ]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hφ j]

/-- Linear order on `S^{d-1}` pulled back along `sphereCoordsLex`. -/
@[instance_reducible]
noncomputable def sphereLexLinearOrder (d : ℕ) (hd : 2 ≤ d) :
    LinearOrder (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  LinearOrder.lift' (sphereCoordsLex d hd) (injective_sphereCoordsLex d hd)

theorem sphereLexLT_iff_lt (d : ℕ) (hd : 2 ≤ d) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLexLT d hd u v ↔ @LT.lt _ (sphereLexLinearOrder d hd).toLT u v := by
  change sphereLexLT d hd u v ↔ sphereCoordsLex d hd u < sphereCoordsLex d hd v
  rw [sphereLexLT, sphereCoordsLex, sphereCoordsLex, Prod.Lex.lt_iff]; rfl

/-- The `k`-th lexicographic order statistic `U_{m:k+1}` of an `m`-tuple on `S^{d-1}`. -/
noncomputable def sphereOrderStatistic (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin m) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  u (@Tuple.sort m _ (sphereLexLinearOrder d hd) u k)

theorem sphereOrderStatistic_def (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin m) :
    sphereOrderStatistic d hd u k = u (@Tuple.sort m _ (sphereLexLinearOrder d hd) u k) := rfl

/-- Endpoint-padded order-statistic sequence `(O, U_{m:1}, …, U_{m:m}, O)`. -/
noncomputable def sphereOrderStatisticWithEndpoints (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (O : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  Fin.cons O (Fin.snoc (sphereOrderStatistic d hd u) O)

theorem sphereOrderStatisticWithEndpoints_def (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (O : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereOrderStatisticWithEndpoints d hd O u =
      Fin.cons O (Fin.snoc (sphereOrderStatistic d hd u) O) := rfl

theorem tuple_sort_eq_of_strictMono {m : ℕ} {α : Type*} [LinearOrder α]
    {u : Fin m → α} {τ : Equiv.Perm (Fin m)} (hs : ∀ i j : Fin m, i < j → u (τ i) < u (τ j)) :
    Tuple.sort u = τ := by
  have hsm : StrictMono (u ∘ τ) := hs
  have heq := Tuple.unique_monotone (Tuple.monotone_sort u) hsm.monotone
  exact Equiv.ext fun i ↦ (hsm.injective.of_comp_right τ.surjective) (congrFun heq i)

theorem sphereOrderStatistic_eq_sort_theta (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {u : Fin m → Sph d} (hinj : Function.Injective fun j ↦ sphericalTheta d hd (u j)) (k : Fin m) :
    sphereOrderStatistic d hd u k = u (Tuple.sort (fun j ↦ sphericalTheta d hd (u j)) k) := by
  have hθ : StrictMono ((fun j ↦ sphericalTheta d hd (u j)) ∘
      Tuple.sort (fun j ↦ sphericalTheta d hd (u j))) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp (Tuple.sort _).injective)
  have hperm : @Tuple.sort m _ (sphereLexLinearOrder d hd) u =
      Tuple.sort (fun j ↦ sphericalTheta d hd (u j)) :=
    @tuple_sort_eq_of_strictMono m _ (sphereLexLinearOrder d hd) u _ fun _ _ hij ↦
      (sphereLexLT_iff_lt d hd _ _).mp (Or.inl (hθ hij))
  simp [sphereOrderStatistic, hperm]

private lemma rotLastTwo_inv_coord {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (x : Euc d) (i : Fin d) :
    (if i.1 = d - 2 then
      Real.cos (-α) * (Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩) +
      Real.sin (-α) * (Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩)
    else if i.1 = d - 1 then
      Real.cos (-α) * (Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩) -
      Real.sin (-α) * (Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩)
    else if i.1 = d - 2 then Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩
    else if i.1 = d - 1 then Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩
    else x i) = x i := by
  split_ifs with h1 h2
  · rw [show x i = x ⟨d - 2, by omega⟩ from congrArg x (Fin.ext h1), Real.cos_neg, Real.sin_neg]
    linear_combination x ⟨d - 2, by omega⟩ * Real.cos_sq_add_sin_sq α
  · rw [show x i = x ⟨d - 1, by omega⟩ from congrArg x (Fin.ext h2), Real.cos_neg, Real.sin_neg]
    linear_combination x ⟨d - 1, by omega⟩ * Real.cos_sq_add_sin_sq α
  · rfl

/-- Planar rotation linear isometry rotating `(x_{d-1}, x_{d-2})` by angle `α`. -/
noncomputable def planarRotationLastTwo (d : ℕ) (hd : 2 ≤ d) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        if i.1 = d - 2 then Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩
        else if i.1 = d - 1 then Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩
        else x i
      invFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        if i.1 = d - 2 then
          Real.cos (-α) * x ⟨d - 2, by omega⟩ + Real.sin (-α) * x ⟨d - 1, by omega⟩
        else if i.1 = d - 1 then
          Real.cos (-α) * x ⟨d - 1, by omega⟩ - Real.sin (-α) * x ⟨d - 2, by omega⟩
        else x i
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      left_inv := fun x ↦ by
        ext i; simpa [show d - 1 ≠ d - 2 by omega] using rotLastTwo_inv_coord hd α x i
      right_inv := fun x ↦ by
        ext i; simpa [show d - 1 ≠ d - 2 by omega, neg_neg] using rotLastTwo_inv_coord hd (-α) x i }
  norm_map' := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine congrArg Real.sqrt ?_
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [sum_fin_split_last_two hd, sum_fin_split_last_two hd]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp [show k.1 ≠ d - 2 by omega, show k.1 ≠ d - 1 by omega]
    · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        show d - 1 ≠ d - 2 by omega]
      linear_combination
        ((x ⟨d - 2, by omega⟩) ^ 2 + (x ⟨d - 1, by omega⟩) ^ 2) * Real.cos_sq_add_sin_sq α

theorem planarRotationLastTwo_apply (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (x : Euc d) (i : Fin d) :
    planarRotationLastTwo d hd α x i =
      if i.1 = d - 2 then Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩
      else if i.1 = d - 1 then Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩
      else x i := rfl

/-- Planar rotation preserves every polar angle `φ_k`. -/
theorem sphericalPhi_planarRotationLastTwo (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (d - 2)) :
    sphericalPhi d hd (planarRotationLastTwo d hd α x) k = sphericalPhi d hd x k := by
  have hlt (j : Fin (d - 2)) :
      planarRotationLastTwo d hd α x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le d 2)⟩ =
        x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le d 2)⟩ := by
    rw [planarRotationLastTwo_apply]; simp [show j.1 ≠ d - 2 by omega, show j.1 ≠ d - 1 by omega]
  have hy1 : planarRotationLastTwo d hd α x ⟨d - 2, by omega⟩ =
      Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩ := by
    rw [planarRotationLastTwo_apply]; simp
  have hy2 : planarRotationLastTwo d hd α x ⟨d - 1, by omega⟩ =
      Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩ := by
    rw [planarRotationLastTwo_apply]; simp [show d - 1 ≠ d - 2 by omega]
  have htail : sphericalTailNorm (planarRotationLastTwo d hd α x) k.1 =
      sphericalTailNorm x k.1 := by
    unfold sphericalTailNorm; congr 1
    rw [sum_filter_split_last_two hd (by omega), sum_filter_split_last_two hd (by omega)]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hlt j]
    · rw [hy1, hy2]
      linear_combination
        ((x ⟨d - 2, by omega⟩) ^ 2 + (x ⟨d - 1, by omega⟩) ^ 2) * Real.cos_sq_add_sin_sq α
  unfold sphericalPhi; rw [htail, hlt k]

/-- Planar rotation shifts `θ` by `+α` in `AddCircle (2 * π)` away from the axis. -/
theorem sphericalTheta_planarRotationLastTwo_coe (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : sphericalTailNorm x (d - 2) ≠ 0) :
    ((sphericalTheta d hd (planarRotationLastTwo d hd α x) : ℝ) : AddCircle (2 * Real.pi)) =
      (sphericalTheta d hd x : AddCircle (2 * Real.pi)) + (α : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set y := planarRotationLastTwo d hd α x
  set zx : ℂ := (x ⟨d - 1, by omega⟩ : ℂ) + (x ⟨d - 2, by omega⟩ : ℂ) * Complex.I
  set zy : ℂ := (y ⟨d - 1, by omega⟩ : ℂ) + (y ⟨d - 2, by omega⟩ : ℂ) * Complex.I
  have hzy : zy = Complex.exp (α * Complex.I) * zx := by
    have hy1 : y ⟨d - 2, by omega⟩ =
        Real.cos α * x ⟨d - 2, by omega⟩ + Real.sin α * x ⟨d - 1, by omega⟩ := by
      rw [show y = planarRotationLastTwo d hd α x from rfl, planarRotationLastTwo_apply]; simp
    have hy2 : y ⟨d - 1, by omega⟩ =
        Real.cos α * x ⟨d - 1, by omega⟩ - Real.sin α * x ⟨d - 2, by omega⟩ := by
      rw [show y = planarRotationLastTwo d hd α x from rfl, planarRotationLastTwo_apply]
      simp [show d - 1 ≠ d - 2 by omega]
    simp only [zy, zx, hy1, hy2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(x ⟨d - 2, by omega⟩ : ℂ) * (Real.sin α : ℂ) * Complex.I_sq
  have hzx_ne : ‖zx‖ ≠ 0 := by rw [norm_lastTwoComplex hd x]; exact hx
  have hzy_norm : ‖zy‖ = ‖zx‖ := by rw [hzy, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcoe (w : Euc d) :
      ((sphericalTheta d hd w : ℝ) : AddCircle (2 * Real.pi)) =
        ((Complex.arg ((w ⟨d - 1, by omega⟩ : ℂ) + (w ⟨d - 2, by omega⟩ : ℂ) * Complex.I) : ℝ) :
          AddCircle (2 * Real.pi)) := by
    unfold sphericalTheta; dsimp only; split_ifs <;> simp
  rw [hcoe y, hcoe x, ← AddCircle.coe_add]
  apply (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) ≃ₜ Circle).injective
  apply Subtype.ext
  rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk,
    Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hzx_ne)
  calc (‖zx‖ : ℂ) * Complex.exp (↑(Complex.arg zy) * Complex.I)
      = zy := by rw [← hzy_norm, Complex.norm_mul_exp_arg_mul_I]
    _ = Complex.exp (↑α * Complex.I) * ((‖zx‖ : ℂ) * Complex.exp (↑(Complex.arg zx) * Complex.I)) :=
        by rw [hzy, Complex.norm_mul_exp_arg_mul_I]
    _ = (‖zx‖ : ℂ) * (Complex.exp (↑(Complex.arg zx) * Complex.I) *
          Complex.exp (↑α * Complex.I)) := by ring

theorem sphereDist_planarRotationLastTwo (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    TauCeti.sphereDist
        (⟨planarRotationLastTwo d hd α u, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (⟨planarRotationLastTwo d hd α v, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
      TauCeti.sphereDist u v := by
  have hmap (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (⟨planarRotationLastTwo d hd α x, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
        (planarRotationLastTwo d hd α).unitSphereEquiv x :=
    Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply _ x).symm
  rw [hmap u, hmap v]
  exact TauCeti.sphereDist_map_linearIsometryEquiv (planarRotationLastTwo d hd α) u v

end GeodesicOrderRotation

end Papers.arxiv_2406_09886

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Bergman.NonDiagonal

import PaperLib.Analysis.ReproducingKernel.Leech
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bergman Kernel Counterexamples and Minimal Pre-Certificates

This module establishes two families of results for `bergmanKernel`:

1. **Non-diagonal certificate with `𝔟⁻¹ - s⁻¹ ⋡ 0` and `(1 - 2 z w̄) s ⋡ 0`**: constructs `funnyP`
   and `funnyS = (1 - funnyP)⁻¹` on `(1 / 4)𝔻`, proves `isCompletePickKernel_funnyS_ball` and
   `posSemidef_one_sub_bergman_div_funnyS`, while refuting `𝔟⁻¹ - funnyS⁻¹ ⪰ 0` and
   `(1 - 2 z w̄) funnyS ⪰ 0`.
2. **Minimal pre-certificates for `bergmanKernel`**: defines `IsPreCertificate` and
   `IsMinimalPreCertificate`, proves Loewner-order stability of the second Shimorin inequality and
   scalar rigidity under rank-one positive-semidefinite domination, and proves that both
   `p₀(z, w) = 2 z w̄` on `r𝔻` (`0 < r ≤ 1`) and `p_μ(z, w) = g_μ(z) conj (g_μ(w))` on `𝔻`
   (`0 < ‖μ‖ < 1`) are minimal pre-certificates for `bergmanKernel` at `0`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Example 8.5 (lastex) and Section 10
(Questions 10.5 (q:475)–10.6 (q:6), lines 3101–3106).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter InnerProductSpace Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Private Kernel Helpers -/

private lemma posSemidef_rankOne_conj {X : Type*} (f : X → ℂ) :
    Matrix.PosSemidef fun z w ↦ f z * conj (f w) := by
  have heq : (fun z w ↦ star (star (f z)) * star (f w)) = fun z w ↦ f z * conj (f w) := by
    ext z w; simp [RCLike.star_def]
  exact heq ▸ TauCeti.posSemidef_rankOne (fun z ↦ star (f z))

private lemma posSemidef_inv_one_sub_conj_mul {X : Type*} {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ < 1) :
    Matrix.PosSemidef fun z w ↦ (1 - φ z * conj (φ w))⁻¹ := by
  let f : X → Metric.ball (0 : ℂ) 1 := fun x ↦
    ⟨conj (φ x), by rw [mem_ball_zero_iff, RCLike.norm_conj]; exact hφ x⟩
  have heq : (fun z w ↦ (1 - φ z * conj (φ w))⁻¹) =
      Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := ℂ))) f f := by
    ext z w; simp [TauCeti.druryArvesonKernel_def, f, mul_comm]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := ℂ)).submatrix f

private lemma posSemidef_inv_one_sub_of_posSemidef {X : Type*} {P : X → X → ℂ}
    (hP : Matrix.PosSemidef P) (hP_lt : ∀ x, (P x x).re < 1) :
    Matrix.PosSemidef fun z w ↦ (1 - P z w)⁻¹ := by
  let K := hP.KolmogorovSpace; let b : X → K := hP.kolmogorovFeature
  have hb (x : X) : ‖b x‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, Matrix.PosSemidef.norm_kolmogorovFeature_sq hP]; exact hP_lt x
  let f : X → Metric.ball (0 : K) 1 := fun x ↦ ⟨b x, mem_ball_zero_iff.mpr (hb x)⟩
  have heq : (fun z w ↦ (1 - P z w)⁻¹) =
      Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := K))) f f := by
    ext z w; simp [TauCeti.druryArvesonKernel_def, f, b,
      Matrix.PosSemidef.inner_kolmogorovFeature hP]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := K)).submatrix f

private lemma isCompletePickKernel_inv_one_sub_of_posSemidef {X : Type*} [Nonempty X]
    {P : X → X → ℂ} (hP : Matrix.PosSemidef P) (hP_lt : ∀ x, (P x x).re < 1) :
    IsCompletePickKernel fun z w ↦ (1 - P z w)⁻¹ := by
  let K := hP.KolmogorovSpace; let b : X → K := hP.kolmogorovFeature
  have hb (x : X) : ‖b x‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, Matrix.PosSemidef.norm_kolmogorovFeature_sq hP]; exact hP_lt x
  have h1sub_ne (z w : X) : 1 - P z w ≠ 0 := by
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hP]
    exact TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
      ⟨b z, mem_ball_zero_iff.mpr (hb z)⟩ ⟨b w, mem_ball_zero_iff.mpr (hb w)⟩
  have hs_ne (z w : X) : (1 - P z w)⁻¹ ≠ 0 := inv_ne_zero (h1sub_ne z w)
  have hirr : IsIrreducibleKernel (fun z w ↦ (1 - P z w)⁻¹) := isIrreducibleKernel_iff.mpr
    ⟨inferInstance, fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦
      hs_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
  refine ((isCompletePickKernel_irreducible_tfae (posSemidef_inv_one_sub_of_posSemidef hP hP_lt)
    (fun x ↦ hs_ne x x) hirr).out 3 1).mp ?_
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, b,
    fun _ ↦ one_ne_zero, hb, fun z w ↦ ?_⟩
  simp [b, Matrix.PosSemidef.inner_kolmogorovFeature hP]

/-! ### 2. Non-Diagonal Certificate with `𝔟⁻¹ - s⁻¹ ⋡ 0` -/

/-- The positive-semidefinite kernel
`P(z, w) = z conj w (3 - 2 z - 2 conj w + 2 z conj w) + 8 (z conj w)³ / (1 - z conj w)`. -/
def funnyP (z w : ℂ) : ℂ :=
  z * conj w * (3 - 2 * z - 2 * conj w + 2 * z * conj w) + 8 * (z * conj w) ^ 3 / (1 - z * conj w)

theorem funnyP_def (z w : ℂ) : funnyP z w =
    z * conj w * (3 - 2 * z - 2 * conj w + 2 * z * conj w) +
      8 * (z * conj w) ^ 3 / (1 - z * conj w) := by rfl

/-- The complete Pick kernel `s(z, w) = (1 - funnyP z w)⁻¹`. -/
def funnyS (z w : ℂ) : ℂ := (1 - funnyP z w)⁻¹

theorem funnyS_def (z w : ℂ) : funnyS z w = (1 - funnyP z w)⁻¹ := by rfl

/-- Evaluating `funnyS` at `(z, 0)` yields `1`. -/
@[simp, grind =] theorem funnyS_apply_zero (z : ℂ) : funnyS z 0 = 1 := by
  simp [funnyS_def, funnyP_def]

/-- `funnyP` is positive semidefinite on `Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem posSemidef_funnyP_ball :
    Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) (1 / 4) ↦ funnyP z.1 w.1 := by
  let 𝔻₄ := Metric.ball (0 : ℂ) (1 / 4)
  have hlt1 (z : 𝔻₄) : ‖z.1‖ < 1 := (mem_ball_zero_iff.mp z.2).trans (by norm_num)
  have h1 := posSemidef_rankOne_conj (fun z : 𝔻₄ ↦ z.1)
  have h2 := (posSemidef_rankOne_conj (fun z : 𝔻₄ ↦ z.1 * (1 - z.1))).smul
    (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := (posSemidef_mul' (posSemidef_rankOne_conj (fun z : 𝔻₄ ↦ z.1 ^ 3))
    (posSemidef_inv_one_sub_conj_mul hlt1)).smul (by norm_num : (0 : ℝ) ≤ 8)
  have heq : (fun z w : 𝔻₄ ↦ funnyP z.1 w.1) =
      (fun z w : 𝔻₄ ↦ z.1 * conj w.1) +
        (fun z w : 𝔻₄ ↦ (2 : ℝ) • ((z.1 * (1 - z.1)) * conj (w.1 * (1 - w.1)))) +
        fun z w : 𝔻₄ ↦ (8 : ℝ) • ((z.1 ^ 3 * conj (w.1 ^ 3)) * (1 - z.1 * conj w.1)⁻¹) := by
    ext z w
    simp only [funnyP_def, Pi.add_apply, Complex.real_smul, Complex.ofReal_ofNat, map_mul,
      map_sub, map_one, map_pow, div_eq_mul_inv, mul_pow]; ring
  exact heq ▸ (h1.add h2).add h3

/-- For every `z ∈ Metric.ball (0 : ℂ) (1 / 4)`, `(funnyP z z).re < 1`. -/
theorem re_funnyP_self_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    (funnyP z z).re < 1 := by
  rw [mem_ball_zero_iff] at hz
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1m_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hterm1 : (z * conj z * (3 - 2 * z - 2 * conj z + 2 * z * conj z)).re =
      ‖z‖ ^ 2 * (3 - 4 * z.re + 2 * ‖z‖ ^ 2) := by
    rw [show 2 * z * conj z = 2 * (z * conj z) by ring, hzz,
      show (3 : ℂ) - 2 * z - 2 * conj z + 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) =
        ((3 - 4 * z.re + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) by apply Complex.ext <;> simp; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm2 : (8 * (z * conj z) ^ 3 / (1 - z * conj z)).re =
      8 * ‖z‖ ^ 6 / (1 - ‖z‖ ^ 2) := by
    rw [hzz, show (8 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 3 / (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) =
        ((8 * ‖z‖ ^ 6 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [funnyP_def, Complex.add_re, hterm1, hterm2]
  have hre_ge : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have h1 : ‖z‖ ^ 2 * (3 - 4 * z.re + 2 * ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 * (3 + 4 * ‖z‖ + 2 * ‖z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hsq : ‖z‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg z]
  have h2 : ‖z‖ ^ 2 * (3 + 4 * ‖z‖ + 2 * ‖z‖ ^ 2) < 1 / 2 := by nlinarith [norm_nonneg z]
  have h3 : 8 * ‖z‖ ^ 6 / (1 - ‖z‖ ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ h1m_pos]
    have h6 : ‖z‖ ^ 6 < 1 / 4096 :=
      calc ‖z‖ ^ 6 = (‖z‖ ^ 2) ^ 3 := by ring
        _ < (1 / 16 : ℝ) ^ 3 := pow_lt_pow_left₀ hsq (sq_nonneg _) (by norm_num)
        _ = 1 / 4096 := by norm_num
    nlinarith
  linarith

/-- `funnyS` is a complete Pick kernel on `Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem isCompletePickKernel_funnyS_ball :
    IsCompletePickKernel fun z w : Metric.ball (0 : ℂ) (1 / 4) ↦ funnyS z.1 w.1 := by
  have : Nonempty (Metric.ball (0 : ℂ) (1 / 4)) := ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
  exact isCompletePickKernel_inv_one_sub_of_posSemidef posSemidef_funnyP_ball
    (fun z ↦ re_funnyP_self_lt_one z.2)

/-- On `Metric.ball (0 : ℂ) (1 / 4)`, `1 - bergmanKernel / funnyS` is positive semidefinite. -/
theorem posSemidef_one_sub_bergman_div_funnyS :
    Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) (1 / 4) ↦
      1 - bergmanKernel z.1 w.1 / funnyS z.1 w.1 := by
  let 𝔻₄ := Metric.ball (0 : ℂ) (1 / 4)
  let term : ℕ → 𝔻₄ → 𝔻₄ → ℂ := fun n z w ↦
    ((1 - 2 * ((n + 1 : ℕ) : ℂ) * z.1) * conj (1 - 2 * ((n + 1 : ℕ) : ℂ) * w.1)) *
      (z.1 * conj w.1) ^ (n + 1)
  have hterm_psd (n : ℕ) : Matrix.PosSemidef (term n) := by
    have h2 : Matrix.PosSemidef (fun z w : 𝔻₄ ↦ (z.1 * conj w.1) ^ (n + 1)) := by
      have heq : (fun z w : 𝔻₄ ↦ (z.1 * conj w.1) ^ (n + 1)) =
          fun z w : 𝔻₄ ↦ z.1 ^ (n + 1) * conj (w.1 ^ (n + 1)) := by ext z w; simp [mul_pow]
      exact heq ▸ posSemidef_rankOne_conj (fun z : 𝔻₄ ↦ z.1 ^ (n + 1))
    exact posSemidef_mul' (posSemidef_rankOne_conj (fun z : 𝔻₄ ↦ 1 - 2 * ((n + 1 : ℕ) : ℂ) * z.1))
      h2
  have hhasSum (z w : 𝔻₄) :
      HasSum (fun n : ℕ ↦ term n z w) (1 - bergmanKernel z.1 w.1 / funnyS z.1 w.1) := by
    set x : ℂ := z.1 * conj w.1
    have hx : ‖x‖ < 1 := by
      simp only [x, norm_mul, RCLike.norm_conj]
      nlinarith [mem_ball_zero_iff.mp z.2, mem_ball_zero_iff.mp w.2, norm_nonneg z.1,
        norm_nonneg w.1]
    have h1x_ne : 1 - x ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hx
    have hs0 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_norm_lt_one hx
    have hs1 : HasSum (fun n : ℕ ↦ (n : ℂ) * x ^ n) (x / (1 - x) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hx
    have hs2 : HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * x ^ n) (x * (1 + x) / (1 - x) ^ 3) :=
      hasSum_sq_mul_geometric_of_norm_lt_one hx
    have hs1' : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * x ^ n) (x / (1 - x) ^ 2 + (1 - x)⁻¹) :=
      (hs1.add hs0).congr_fun fun n ↦ by ring
    have hs2' : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) ^ 2 * x ^ n)
        (x * (1 + x) / (1 - x) ^ 3 + 2 * (x / (1 - x) ^ 2) + (1 - x)⁻¹) :=
      ((hs2.add (hs1.mul_left 2)).add hs0).congr_fun fun n ↦ by ring
    have hcomb := ((hs0.mul_left x).sub (hs1'.mul_left (2 * (z.1 + conj w.1) * x))).add
      (hs2'.mul_left (4 * x ^ 2))
    have hlhs : (fun n : ℕ ↦ x * x ^ n - 2 * (z.1 + conj w.1) * x * (((n : ℂ) + 1) * x ^ n) +
        4 * x ^ 2 * (((n : ℂ) + 1) ^ 2 * x ^ n)) = fun n : ℕ ↦ term n z w := by
      ext n; have hconj_n : conj (((n : ℂ) + 1)) = (n : ℂ) + 1 := by simp
      simp only [term, map_sub, map_one, map_mul, map_ofNat, Nat.cast_add, Nat.cast_one, hconj_n,
        pow_succ]
      have hx_eq : x = z.1 * conj w.1 := rfl
      rw [hx_eq]; ring
    have hrhs : x * (1 - x)⁻¹ -
        2 * (z.1 + conj w.1) * x * (x / (1 - x) ^ 2 + (1 - x)⁻¹) +
        4 * x ^ 2 * (x * (1 + x) / (1 - x) ^ 3 + 2 * (x / (1 - x) ^ 2) + (1 - x)⁻¹) =
        1 - bergmanKernel z.1 w.1 / funnyS z.1 w.1 := by
      simp only [bergmanKernel_apply, funnyS_def, funnyP_def, div_inv_eq_mul]
      have hx_eq : x = z.1 * conj w.1 := rfl
      rw [← hx_eq]; field_simp [h1x_ne]; ring
    rwa [hlhs, hrhs] at hcomb
  refine Matrix.PosSemidef.of_forall_tendsto (l := atTop)
    (K := fun N : ℕ ↦ ∑ n ∈ Finset.range N, term n)
    (fun N ↦ Matrix.posSemidef_sum (Finset.range N) fun n _ ↦ hterm_psd n) fun z w ↦ ?_
  have heq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N, term n) z w) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, term n z w := by ext N; simp [Finset.sum_apply]
  exact heq ▸ (hhasSum z w).tendsto_sum_nat

/-- On `Metric.ball (0 : ℂ) (1 / 4)`, `bergmanKernel⁻¹ - funnyS⁻¹` is not positive semidefinite. -/
theorem not_posSemidef_inv_bergman_sub_inv_funnyS :
    ¬ Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) (1 / 4) ↦
        (bergmanKernel z.1 w.1)⁻¹ - (funnyS z.1 w.1)⁻¹ := by
  intro hpsd; let 𝔻₄ := Metric.ball (0 : ℂ) (1 / 4)
  let z₁ : 𝔻₄ := ⟨(1 / 5 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let z₂ : 𝔻₄ := ⟨(-(1 / 5) : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.of fun z w : 𝔻₄ ↦ (bergmanKernel z.1 w.1)⁻¹ - (funnyS z.1 w.1)⁻¹).submatrix
      ![z₁, z₂] ![z₁, z₂]
  have hnonneg : 0 ≤ (star (![(7 : ℂ), 3]) ⬝ᵥ M *ᵥ ![(7 : ℂ), 3]).re :=
    (hpsd.submatrix ![z₁, z₂]).re_dotProduct_nonneg ![(7 : ℂ), 3]
  have hsum : star (![(7 : ℂ), 3]) ⬝ᵥ M *ᵥ ![(7 : ℂ), 3] = -(146 / 975 : ℂ) := by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Matrix.submatrix_apply, Matrix.of_apply, z₁, z₂,
      bergmanKernel_apply, funnyS_def, funnyP_def, inv_inv, map_neg, map_div₀, map_one, map_ofNat,
      RCLike.star_def]
    norm_num
  rw [hsum] at hnonneg; norm_num at hnonneg

/-- On `Metric.ball (0 : ℂ) (1 / 4)`, `(1 - 2 z conj w) * funnyS z w` is not positive semidefinite;
equivalently, the diagonal master certificate `(1 - 2 z conj w)⁻¹` is not a factor of `funnyS`. -/
theorem not_posSemidef_one_sub_two_mul_funnyS :
    ¬ Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) (1 / 4) ↦
        (1 - 2 * z.1 * conj w.1) * funnyS z.1 w.1 := by
  intro hpsd; let 𝔻₄ := Metric.ball (0 : ℂ) (1 / 4)
  let z₀ : 𝔻₄ := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let z₁ : 𝔻₄ := ⟨(1 / 5 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let z₂ : 𝔻₄ := ⟨(-(1 / 10) : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let pts : Fin 3 → 𝔻₄ := ![z₀, z₁, z₂]; let v : Fin 3 → ℂ := ![-2, 1, 1]
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    (Matrix.of fun z w : 𝔻₄ ↦ (1 - 2 * z.1 * conj w.1) * funnyS z.1 w.1).submatrix pts pts
  have hnonneg : 0 ≤ (star v ⬝ᵥ M *ᵥ v).re := (hpsd.submatrix pts).re_dotProduct_nonneg v
  have hsum : star v ⬝ᵥ M *ᵥ v =
      (1725 / 1703 : ℂ) + 2 * (66300 / 67273 : ℂ) + (485100 / 478067 : ℂ) - 4 := by
    simp only [M, pts, v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.star_apply, Matrix.submatrix_apply, Matrix.of_apply, z₀, z₁, z₂,
      funnyS_def, funnyP_def, map_zero, map_neg, map_div₀, map_one, map_ofNat, RCLike.star_def]
    norm_num
  rw [hsum] at hnonneg; norm_num at hnonneg

/-! ### 3. Pre-Certificates and Minimal Pre-Certificates for the Bergman Kernel -/

/-- A kernel `p` on `X` is a pre-certificate for `k` at basepoint `z₀` if `p` is positive
semidefinite and `p * k - schurKernel k z₀` is positive semidefinite. -/
def IsPreCertificate {X : Type*} (z₀ : X) (k p : X → X → ℂ) : Prop :=
  Matrix.PosSemidef p ∧ Matrix.PosSemidef fun w v ↦ p w v * k w v - schurKernel k z₀ w v

theorem isPreCertificate_def {X : Type*} (z₀ : X) (k p : X → X → ℂ) :
    IsPreCertificate z₀ k p =
      (Matrix.PosSemidef p ∧ Matrix.PosSemidef fun w v ↦ p w v * k w v - schurKernel k z₀ w v) := by
  rfl

theorem isPreCertificate_iff {X : Type*} {z₀ : X} {k p : X → X → ℂ} :
    IsPreCertificate z₀ k p ↔
      Matrix.PosSemidef p ∧ Matrix.PosSemidef fun w v ↦ p w v * k w v - schurKernel k z₀ w v :=
  Iff.rfl

/-- A pre-certificate `p` for `k` at `z₀` is minimal if every pre-certificate `q` for `k` at `z₀`
dominated by `p` in the Loewner order (`p - q ⪰ 0`) equals `p`. -/
def IsMinimalPreCertificate {X : Type*} (z₀ : X) (k p : X → X → ℂ) : Prop :=
  IsPreCertificate z₀ k p ∧
    ∀ q : X → X → ℂ, IsPreCertificate z₀ k q → Matrix.PosSemidef (fun w v ↦ p w v - q w v) → q = p

theorem isMinimalPreCertificate_def {X : Type*} (z₀ : X) (k p : X → X → ℂ) :
    IsMinimalPreCertificate z₀ k p = (IsPreCertificate z₀ k p ∧
      ∀ q : X → X → ℂ, IsPreCertificate z₀ k q →
        Matrix.PosSemidef (fun w v ↦ p w v - q w v) → q = p) := by rfl

theorem isMinimalPreCertificate_iff {X : Type*} {z₀ : X} {k p : X → X → ℂ} :
    IsMinimalPreCertificate z₀ k p ↔ IsPreCertificate z₀ k p ∧
      ∀ q : X → X → ℂ, IsPreCertificate z₀ k q →
        Matrix.PosSemidef (fun w v ↦ p w v - q w v) → q = p := Iff.rfl

/-- Downward Loewner stability of the upper Shimorin inequality: if `ℓ ⪰ 0`, `schurKernel ℓ z₀ -
p * ℓ ⪰ 0`, and `p - q ⪰ 0`, then `schurKernel ℓ z₀ - q * ℓ ⪰ 0`. -/
theorem posSemidef_schurKernel_sub_mul_of_le {X : Type*} {z₀ : X} {ℓ p q : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ)
    (hpℓ : Matrix.PosSemidef fun w v ↦ schurKernel ℓ z₀ w v - p w v * ℓ w v)
    (hpq : Matrix.PosSemidef fun w v ↦ p w v - q w v) :
    Matrix.PosSemidef fun w v ↦ schurKernel ℓ z₀ w v - q w v * ℓ w v := by
  have hsum := hpℓ.add (posSemidef_mul' hpq hℓ)
  have heq : ((fun w v ↦ schurKernel ℓ z₀ w v - p w v * ℓ w v) +
      fun w v ↦ (p w v - q w v) * ℓ w v) =
      fun w v ↦ schurKernel ℓ z₀ w v - q w v * ℓ w v := by ext w v; simp [Pi.add_apply]; ring
  exact heq ▸ hsum

/-- Any positive-semidefinite kernel `q` dominated in the Loewner order by a nonzero rank-one
kernel `f(z) conj(f(w))` is a scalar multiple `c • (f(z) conj(f(w)))` with `c ∈ [0, 1]`. -/
theorem eq_smul_rankOne_of_posSemidef_sub {X : Type*} {f : X → ℂ} {q : X → X → ℂ} {x₀ : X}
    (hx₀ : f x₀ ≠ 0) (hq : Matrix.PosSemidef q)
    (hsub : Matrix.PosSemidef fun z w ↦ f z * conj (f w) - q z w) :
    ∃ c : ℝ, c ∈ Set.Icc 0 1 ∧ ∀ z w, q z w = (c : ℂ) * (f z * conj (f w)) := by
  have hnorm_pos : 0 < ‖f x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hq0_re : 0 ≤ (q x₀ x₀).re := (RCLike.nonneg_iff.mp (hq.diag_nonneg (i := x₀))).1
  have hq0_im : (q x₀ x₀).im = 0 := (RCLike.nonneg_iff.mp (hq.diag_nonneg (i := x₀))).2
  have hsub0 : 0 ≤ (f x₀ * conj (f x₀) - q x₀ x₀).re :=
    (RCLike.nonneg_iff.mp (hsub.diag_nonneg (i := x₀))).1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.ofReal_re] at hsub0
  let c : ℝ := (q x₀ x₀).re / ‖f x₀‖ ^ 2
  refine ⟨c, ⟨div_nonneg hq0_re hnorm_pos.le, (div_le_one hnorm_pos).mpr (by linarith)⟩, ?_⟩
  let b := hq.kolmogorovFeature
  have hb_col (z : X) : b z = (conj (f z) / conj (f x₀)) • b x₀ := by
    let u : Fin 2 → ℂ := ![conj (f z), -conj (f x₀)]
    have h1 : 0 ≤ (star u ⬝ᵥ
        ((Matrix.of fun a d ↦ f a * conj (f d) - q a d).submatrix ![x₀, z] ![x₀, z]) *ᵥ u).re :=
      (hsub.submatrix ![x₀, z]).re_dotProduct_nonneg u
    have hval : star u ⬝ᵥ
        ((Matrix.of fun a d ↦ f a * conj (f d) - q a d).submatrix ![x₀, z] ![x₀, z]) *ᵥ u =
        -(f z * conj (f z) * q x₀ x₀ - f z * conj (f x₀) * q x₀ z -
          f x₀ * conj (f z) * q z x₀ + f x₀ * conj (f x₀) * q z z) := by
      simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, map_neg, starRingEnd_self_apply,
        Matrix.submatrix_apply, Matrix.of_apply]; ring
    rw [hval, Complex.neg_re] at h1
    have hnorm_sq : ‖conj (f z) • b x₀ - conj (f x₀) • b z‖ ^ 2 =
        (f z * conj (f z) * q x₀ x₀ - f z * conj (f x₀) * q x₀ z -
          f x₀ * conj (f z) * q z x₀ + f x₀ * conj (f x₀) * q z z).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, starRingEnd_self_apply, b,
        Matrix.PosSemidef.inner_kolmogorovFeature hq]
      rw [show conj (f z) * (f z * q x₀ x₀) - conj (f x₀) * (f z * q x₀ z) -
          (conj (f z) * (f x₀ * q z x₀) - conj (f x₀) * (f x₀ * q z z)) =
          f z * conj (f z) * q x₀ x₀ - f z * conj (f x₀) * q x₀ z -
          f x₀ * conj (f z) * q z x₀ + f x₀ * conj (f x₀) * q z z by ring]
      rfl
    have hnn := sq_nonneg ‖conj (f z) • b x₀ - conj (f x₀) • b z‖
    have heq0 : conj (f z) • b x₀ = conj (f x₀) • b z :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn)))
    have hfx₀_conj : conj (f x₀) ≠ 0 := fun h ↦ hx₀ (by simpa using congrArg (starRingEnd ℂ) h)
    rw [div_eq_mul_inv, mul_comm, mul_smul, heq0, inv_smul_smul₀ hfx₀_conj]
  intro z w
  rw [← Matrix.PosSemidef.inner_kolmogorovFeature hq]
  change ⟪b z, b w⟫_ℂ = _
  rw [hb_col z, hb_col w, inner_smul_left, inner_smul_right, map_div₀, starRingEnd_self_apply,
    starRingEnd_self_apply, Matrix.PosSemidef.inner_kolmogorovFeature hq]
  have hq0_eq : q x₀ x₀ = ((q x₀ x₀).re : ℂ) := Complex.ext (by simp) hq0_im
  have hnorm_eq : f x₀ * conj (f x₀) = ((‖f x₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfx₀_conj : conj (f x₀) ≠ 0 := fun h ↦ hx₀ (by simpa using congrArg (starRingEnd ℂ) h)
  have hc_mul : (c : ℂ) * (f x₀ * conj (f x₀)) = q x₀ x₀ := by
    rw [hnorm_eq, show (c : ℂ) = (((q x₀ x₀).re / ‖f x₀‖ ^ 2 : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hnorm_pos.ne', ← hq0_eq]
  field_simp [hx₀, hfx₀_conj]
  linear_combination -(f z * conj (f w) * hc_mul)

/-- On `Metric.ball (0 : ℂ) r` (`0 < r ≤ 1`), `p₀(z, w) = 2 * z * conj w` is a minimal
pre-certificate for `bergmanKernel` at the origin. -/
theorem isMinimalPreCertificate_bergman_two_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let 𝔻r := Metric.ball (0 : ℂ) r
    let z₀ : 𝔻r := ⟨0, Metric.mem_ball_self hr0⟩
    IsMinimalPreCertificate z₀ (fun z w : 𝔻r ↦ bergmanKernel z.1 w.1)
      (fun z w : 𝔻r ↦ 2 * z.1 * conj w.1) := by
  intro 𝔻r z₀
  let kB : 𝔻r → 𝔻r → ℂ := fun z w ↦ bergmanKernel z.1 w.1
  let p₀ : 𝔻r → 𝔻r → ℂ := fun z w ↦ 2 * z.1 * conj w.1
  have hlt1 (z : 𝔻r) : ‖z.1‖ < 1 := (mem_ball_zero_iff.mp z.2).trans_le hr1
  have h1zw_ne (z w : 𝔻r) : 1 - z.1 * conj w.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) <| by
      have hnorm : ‖z.1 * conj w.1‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [hlt1 z, hlt1 w, norm_nonneg z.1, norm_nonneg w.1]
      rwa [← h, norm_one] at hnorm
  have hschur (z w : 𝔻r) : schurKernel kB z₀ z w = kB z w - 1 := by
    simp [schurKernel_apply, kB, z₀]
  have hp₀_psd : Matrix.PosSemidef p₀ := by
    refine Eq.subst (motive := Matrix.PosSemidef) ?_
      ((posSemidef_rankOne_conj (fun z : 𝔻r ↦ z.1)).smul (by norm_num : (0 : ℝ) ≤ 2))
    ext z w; change ((2 : ℝ) : ℂ) * (z.1 * conj w.1) = p₀ z w; simp [p₀, mul_assoc]
  have hkB_psd : Matrix.PosSemidef kB := by
    have heq : kB = fun z w : 𝔻r ↦ (1 - z.1 * conj w.1)⁻¹ * (1 - z.1 * conj w.1)⁻¹ := by
      ext z w; simp [kB, bergmanKernel_apply, sq]
    exact heq ▸ posSemidef_mul' (posSemidef_inv_one_sub_conj_mul hlt1)
      (posSemidef_inv_one_sub_conj_mul hlt1)
  have hpre_psd : Matrix.PosSemidef fun z w : 𝔻r ↦ p₀ z w * kB z w - schurKernel kB z₀ z w := by
    have heq : (fun z w : 𝔻r ↦ (z.1 ^ 2 * conj (w.1 ^ 2)) * kB z w) =
        fun z w : 𝔻r ↦ p₀ z w * kB z w - schurKernel kB z₀ z w := by
      ext z w; rw [hschur]; simp only [p₀, kB, bergmanKernel_apply, map_pow]
      have hne := h1zw_ne z w; field_simp [hne]; ring
    exact heq ▸ posSemidef_mul' (posSemidef_rankOne_conj (fun z : 𝔻r ↦ z.1 ^ 2)) hkB_psd
  refine ⟨⟨hp₀_psd, hpre_psd⟩, fun q hq_pre hpq ↦ ?_⟩
  let f : 𝔻r → ℂ := fun z ↦ (Real.sqrt 2 : ℂ) * z.1
  have hfp₀ (z w : 𝔻r) : f z * conj (f w) = p₀ z w := by
    simp only [f, p₀, map_mul, Complex.conj_ofReal]
    rw [show (Real.sqrt 2 : ℂ) * z.1 * ((Real.sqrt 2 : ℂ) * conj w.1) =
        ((Real.sqrt 2 ^ 2 : ℝ) : ℂ) * z.1 * conj w.1 by push_cast; ring,
      Real.sq_sqrt zero_le_two]; norm_num
  let x₀ : 𝔻r := ⟨((r / 2 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
  have hx₀ : f x₀ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have hpq' : Matrix.PosSemidef fun z w : 𝔻r ↦ f z * conj (f w) - q z w := by
    simpa only [hfp₀] using hpq
  obtain ⟨c, ⟨hc0, hc1⟩, hq_eq⟩ := eq_smul_rankOne_of_posSemidef_sub hx₀ hq_pre.1 hpq'
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · ext z w; simp [hq_eq z w, hfp₀ z w, p₀]
  · exfalso
    let t : ℝ := min (r / 2) (Real.sqrt (1 - c))
    have ht_pos : 0 < t := lt_min (by positivity) (Real.sqrt_pos.mpr (by linarith))
    have ht_lt_r : t < r := (min_le_left _ _).trans_lt (by linarith)
    have ht_sq_le : t ^ 2 ≤ 1 - c := by
      have hle : t ≤ Real.sqrt (1 - c) := min_le_right _ _
      exact (pow_le_pow_left₀ ht_pos.le hle 2).trans (by rw [Real.sq_sqrt (by linarith)])
    let zt : 𝔻r := ⟨(t : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt_r⟩
    have hdiag : 0 ≤ (q zt zt * kB zt zt - schurKernel kB z₀ zt zt).re :=
      (RCLike.nonneg_iff.mp (hq_pre.2.diag_nonneg (i := zt))).1
    have ht_lt1 : t < 1 := ht_lt_r.trans_le hr1
    have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1t_ne : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr h1t_pos.ne'
    have hval : q zt zt * kB zt zt - schurKernel kB z₀ zt zt =
        ((t ^ 2 * (2 * c - 2 + t ^ 2) / (1 - t ^ 2) ^ 2 : ℝ) : ℂ) := by
      rw [hq_eq zt zt, hfp₀ zt zt, hschur zt zt]
      simp only [p₀, kB, bergmanKernel_apply, zt, Complex.conj_ofReal]
      push_cast; field_simp [h1t_ne]; ring
    rw [hval, Complex.ofReal_re, div_nonneg_iff] at hdiag
    rcases hdiag with ⟨hnum, _⟩ | ⟨_, hden⟩
    · nlinarith [sq_pos_of_pos ht_pos]
    · nlinarith [sq_pos_of_pos h1t_pos]

/-- For `0 < ‖μ‖ < 1`, the rank-one kernel
`p_μ(z, w) = bergmanCertMap μ z * conj (bergmanCertMap μ w)` is a minimal pre-certificate for
`bergmanKernel` on `Metric.ball (0 : ℂ) 1` at the origin. -/
theorem isMinimalPreCertificate_bergman_certRankOne {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) :
    let 𝔻 := Metric.ball (0 : ℂ) 1
    let z₀ : 𝔻 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    IsMinimalPreCertificate z₀ (fun z w : 𝔻 ↦ bergmanKernel z.1 w.1)
      (fun z w : 𝔻 ↦ bergmanCertMap μ z.1 * conj (bergmanCertMap μ w.1)) := by
  intro 𝔻 z₀
  let kB : 𝔻 → 𝔻 → ℂ := fun z w ↦ bergmanKernel z.1 w.1
  let f : 𝔻 → ℂ := fun z ↦ bergmanCertMap μ z.1
  let p : 𝔻 → 𝔻 → ℂ := fun z w ↦ f z * conj (f w)
  have hschur (z w : 𝔻) : schurKernel kB z₀ z w = kB z w - 1 := by
    simp [schurKernel_apply, kB, z₀]
  have hpre_eq (z w : 𝔻) : p z w * kB z w - schurKernel kB z₀ z w =
      bergmanCertDefect μ z.1 w.1 := by
    rw [hschur, ← bergmanCertMap_mul_conj_sub_one_mul_bergman_add_one hμ0 hμ1 z.2 w.2]
    simp only [p, f, kB]; ring
  have hpre_psd : Matrix.PosSemidef fun z w : 𝔻 ↦ p z w * kB z w - schurKernel kB z₀ z w := by
    simpa only [hpre_eq] using posSemidef_bergmanCertDefect_ball hμ1
  refine ⟨⟨posSemidef_rankOne_conj f, hpre_psd⟩, fun q hq_pre hpq ↦ ?_⟩
  let x₀ : 𝔻 := ⟨μ, mem_ball_zero_iff.mpr hμ1⟩
  have hdef_x₀ : bergmanCertDefect μ μ μ = 0 := by simp [bergmanCertDefect_def]
  have hkB_x₀ : kB x₀ x₀ = ((((1 - ‖μ‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [kB, bergmanKernel_apply, x₀, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h1m_pos : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith
  have hkB_gt1 : 1 < ((1 - ‖μ‖ ^ 2) ^ 2)⁻¹ :=
    (one_lt_inv₀ (sq_pos_of_pos h1m_pos)).mpr (by nlinarith [sq_pos_of_pos hμ0])
  have hx₀ : f x₀ ≠ 0 := fun hf0 ↦ by
    have h1 := congrArg Complex.re (hpre_eq x₀ x₀)
    rw [show p x₀ x₀ = 0 by simp [p, hf0], zero_mul, hschur, zero_sub, hdef_x₀, hkB_x₀] at h1
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.zero_re] at h1
    linarith
  obtain ⟨c, ⟨_, hc1⟩, hq_eq⟩ := eq_smul_rankOne_of_posSemidef_sub hx₀ hq_pre.1 hpq
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · ext z w; simp [hq_eq z w, f]
  · exfalso
    have hdiag : 0 ≤ (q x₀ x₀ * kB x₀ x₀ - schurKernel kB z₀ x₀ x₀).re :=
      (RCLike.nonneg_iff.mp (hq_pre.2.diag_nonneg (i := x₀))).1
    have hp_x₀ : p x₀ x₀ = ((‖f x₀‖ ^ 2 : ℝ) : ℂ) := by
      simp [p, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hval : q x₀ x₀ * kB x₀ x₀ - schurKernel kB z₀ x₀ x₀ =
        (((c - 1) * ‖f x₀‖ ^ 2 * ((1 - ‖μ‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
      have h1 := hpre_eq x₀ x₀
      rw [hdef_x₀] at h1
      calc q x₀ x₀ * kB x₀ x₀ - schurKernel kB z₀ x₀ x₀
          = ((c - 1 : ℝ) : ℂ) * (p x₀ x₀ * kB x₀ x₀) +
              (p x₀ x₀ * kB x₀ x₀ - schurKernel kB z₀ x₀ x₀) := by
            rw [hq_eq x₀ x₀]; push_cast; ring
        _ = (((c - 1) * ‖f x₀‖ ^ 2 * ((1 - ‖μ‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
            rw [h1, add_zero, hp_x₀, hkB_x₀]; push_cast; ring
    rw [hval, Complex.ofReal_re] at hdiag
    have hpos : 0 < ‖f x₀‖ ^ 2 * ((1 - ‖μ‖ ^ 2) ^ 2)⁻¹ :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx₀)) (by positivity)
    nlinarith

end Papers.arxiv_2405_16319

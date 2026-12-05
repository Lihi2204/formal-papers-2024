module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import Papers.arxiv_2403_16328.QuadraticEigenDecomp
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Fourier Damping and Finite-Projection Uniform CLT

Gaussian Fourier damping for `‖x‖²` oscillatory integrals on `EuclideanSpace ℝ (Fin q)`, Taylor
characteristic-function bounds for normalized i.i.d. sums, and dimension-free finite-`q`
quadratic-form characteristic convergence for `K`-group sums and single-sample
observations from `arXiv:2403.16328` under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

section GaussianDamping

@[to_additive]
private lemma prod_filter_lt_eq_fin {M₀ : Type*} [CommMonoid M₀] {m q : ℕ} (f : Fin m → M₀)
    (g : Fin q → M₀) (h : ∀ (k : Fin q) (hk : k.1 < m), g k = f ⟨k.1, hk⟩)
    (h1 : ∀ k : Fin q, ¬ k.1 < m → g k = 1) :
    ∏ k : Fin q, g k = ∏ k : Fin m with k.1 < q, f k := by
  rw [(Finset.prod_subset (Finset.filter_subset (fun k : Fin q ↦ k.1 < m) _) fun k _ hk ↦ h1 k
    (by simpa using hk)).symm]
  exact Finset.prod_bij (fun (k : Fin q) hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m)) (fun k
    _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩) (fun _ _ _ _ h ↦ Fin.ext (congrArg
    (Fin.val (n := m)) h)) (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) fun k hk ↦ h k (Finset.mem_filter.mp hk).2

private lemma norm_pow_four_le_card_mul_sum {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    ‖x‖ ^ 4 ≤ (q : ℝ) * ∑ k : Fin q, x k ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.real_norm_sq_eq]
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin q ↦ x k ^ 2)
  simp only [Finset.card_fin, ← pow_mul] at hsq; exact hsq

private lemma pow_three_le_one_add_pow_four {x : ℝ} (hx : 0 ≤ x) : x ^ 3 ≤ 1 + x ^ 4 := by
  rcases le_or_gt x 1 with h | h
  · linarith [pow_le_one₀ hx h (n := 3), pow_nonneg hx 4]
  · linarith [pow_le_pow_right₀ h.le (by omega : 3 ≤ 4)]

private lemma integrable_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (t : ℝ) {G : Ω → ℝ} (hG : Measurable G) :
    Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (G ω : ℂ) * Complex.I)) P :=
  Integrable.of_bound ((Complex.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ ↦
    (t : ℂ) * (x : ℂ) * Complex.I)).measurable.comp hG).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [show (t : ℂ) * (G ω : ℂ) * Complex.I =
      ((t * G ω : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])

/-- Gaussian Fourier damping bound for `∫ exp(i t ‖x‖²)` on `EuclideanSpace ℝ (Fin q)`. -/
theorem exists_const_norm_integral_cexp_norm_sq_sub_le (q : ℕ) (t δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure ρ₁]
      [IsProbabilityMeasure ρ₂] {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      Integrable (fun x ↦ ‖x‖ ^ 2) ρ₁ → Integrable (fun x ↦ ‖x‖ ^ 2) ρ₂ →
      (∫ x, ‖x‖ ^ 2 ∂ρ₁ ≤ q) → (∫ x, ‖x‖ ^ 2 ∂ρ₂ ≤ q) →
      (∀ u, ‖charFun ρ₁ u - charFun ρ₂ u‖ ≤ A * ‖u‖ ^ 3 + B * ‖u‖ ^ 4) →
      ‖∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) ∂ρ₁ -
        ∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) ∂ρ₂‖ ≤ 2 * δ * q + C * (A + B) := by
  let a : ℂ := (δ : ℂ) - (t : ℂ) * Complex.I; let b : ℂ := (4 * a)⁻¹
  have ha_ne : a ≠ 0 := fun h ↦ by
    have hre : a.re = δ := by simp [a]
    rw [h] at hre; simp at hre; linarith
  have hb_re : 0 < b.re := by
    rw [Complex.inv_re, show (4 * a).re = 4 * δ by simp [a]]
    exact div_pos (by positivity) (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) ha_ne))
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re
  let c : ℂ := ((Real.pi / b) ^ ((q : ℂ) / 2))⁻¹
  have hcpow_ne : (Real.pi / b) ^ ((q : ℂ) / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hb_ne, Real.pi_ne_zero]
  have hint_gauss : ∀ r : ℝ, 0 < r → Integrable (fun u : EuclideanSpace ℝ (Fin q) ↦
      Real.exp (-r * ‖u‖ ^ 2)) := fun r hr ↦
    ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := Fin q) (b := (r
    : ℂ)) (by simpa using hr) 0 0).norm).congr
        (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow])
  have hint_g := hint_gauss b.re hb_re; have hint_u4 : Integrable (fun u : EuclideanSpace ℝ (Fin
    q) ↦ Real.exp (-b.re * ‖u‖ ^ 2) * ‖u‖ ^ 4) := by
    refine ((hint_gauss (b.re / 2) (half_pos hb_re)).const_mul ((4 / b.re) ^ 2)).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_); rw [Real.norm_of_nonneg (by positivity)]
    have hs : (b.re / 4 * ‖u‖ ^ 2) ^ 2 ≤ Real.exp (b.re / 2 * ‖u‖ ^ 2) := (pow_le_pow_left₀ (b :=
      Real.exp (b.re / 4 * ‖u‖ ^ 2)) (by positivity)
        (by linarith [Real.add_one_le_exp (b.re / 4 * ‖u‖ ^ 2)]) 2).trans_eq <| by
        rw [sq, ← Real.exp_add]; congr 1; ring
    have hu4 : ‖u‖ ^ 4 ≤ (4 / b.re) ^ 2 * Real.exp (b.re / 2 * ‖u‖ ^ 2) := by
      rw [show ‖u‖ ^ 4 = (4 / b.re) ^ 2 * (b.re / 4 * ‖u‖ ^ 2) ^ 2 by field_simp [hb_re.ne']]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    exact (mul_le_mul_of_nonneg_left hu4 (Real.exp_pos _).le).trans_eq <| by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_u34 : Integrable (fun u : EuclideanSpace ℝ (Fin q) ↦ Real.exp (-b.re * ‖u‖ ^ 2) * (‖u‖
    ^ 3 + ‖u‖ ^ 4)) := (hint_g.add (hint_u4.const_mul 2)).mono' (by fun_prop) (ae_of_all _ fun u ↦
    by
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      nlinarith [pow_three_le_one_add_pow_four (norm_nonneg u), Real.exp_pos (-b.re * ‖u‖ ^ 2)])
  let C : ℝ := ‖c‖ * ∫ u : EuclideanSpace ℝ (Fin q), Real.exp (-b.re * ‖u‖ ^ 2) * (‖u‖ ^ 3 + ‖u‖ ^
    4)
  refine ⟨C, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ by positivity),
    fun ρ₁ ρ₂ _ _ {A B} hA hB hρ₁_int hρ₂_int hρ₁_sq hρ₂_sq hcf ↦ ?_⟩
  have h_damp_err : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure ρ],
    Integrable (fun x ↦ ‖x‖ ^ 2) ρ → (∫ x, ‖x‖ ^ 2 ∂ρ ≤ q) → ‖∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2
    : ℝ) * Complex.I) ∂ρ - ∫ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ‖ ≤ δ * q := fun ρ _
    hsq_int hsq_le ↦ by
    have h2_int : Integrable (fun x ↦ Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ))) ρ :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
          rw [Complex.norm_exp, show (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = -δ * ‖x‖ ^ 2 by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp [a]]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
    rw [← integral_sub (integrable_cexp_mul_I ρ t (by fun_prop)) h2_int]
    refine (norm_integral_le_of_norm_le (hsq_int.const_mul δ) (ae_of_all _ fun x ↦ ?_)).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hsq_le hδ.le)
    rw [show Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) - Complex.exp (-a * ((‖x‖ ^ 2 : ℝ)
      : ℂ)) = Complex.exp (((t * ‖x‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (((1 - Real.exp (-(δ * ‖x‖ ^ 2))
      : ℝ) : ℂ)) by
          rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, mul_sub, mul_one, ←
            Complex.exp_add]; exact congrArg₂ (· - ·) (congrArg Complex.exp (by push_cast; ring))
            (congrArg Complex.exp (by simp only [a]; push_cast; ring)),
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])))]
    linarith [Real.add_one_le_exp (-(δ * ‖x‖ ^ 2))]
  have h_damp_eq : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure ρ], ∫ x,
    Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ = c * ∫ u, Complex.exp (-b * ((‖u‖ ^ 2 : ℝ) : ℂ)) *
    charFun ρ u := fun ρ _ ↦ by
    let K : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) → ℂ := fun p ↦ Complex.exp (-b *
      ((‖p.2‖ ^ 2 : ℝ) : ℂ) + Complex.I * ⟪p.1, p.2⟫)
    have hK_int : Integrable K (ρ.prod volume) := (hint_g.comp_snd ρ).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Complex.norm_exp, show (-b * ((‖p.2‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ⟪p.1, p.2⟫).re = -b.re * ‖p.2‖ ^ 2 by
        simp [Complex.mul_re, -Complex.ofReal_pow]])
    have hinner_x : ∀ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) = c * ∫ u, K (x, u) := fun x ↦ by
      have hgf := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb_re
        Complex.I x; simp only [Fintype.card_fin, ← Complex.ofReal_pow] at hgf
      have h4b : (4 * b)⁻¹ = a := by dsimp only [b]; field_simp [ha_ne]
      rw [hgf, show Complex.I ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * b) = -a * ((‖x‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.I_sq, neg_one_mul, div_eq_mul_inv, h4b]; ring,
        ← mul_assoc, inv_mul_cancel₀ hcpow_ne, one_mul]
    simp_rw [hinner_x, integral_const_mul]; rw [integral_integral_swap hK_int]
    exact congrArg (c * ·) (integral_congr_ae (ae_of_all _ fun _ ↦
      (by simp_rw [K, Complex.exp_add, integral_const_mul, charFun_apply, mul_comm Complex.I])))
  have hρ_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure ρ], Integrable
    (fun u ↦ Complex.exp (-b * ((‖u‖ ^ 2 : ℝ) : ℂ)) * charFun ρ u) := fun ρ _ ↦ hint_g.mono'
    (((by fun_prop : Continuous _).mul continuous_charFun)).aestronglyMeasurable (ae_of_all _ fun
    u ↦ by
        rw [norm_mul, Complex.norm_exp, show (-b * ((‖u‖ ^ 2 : ℝ) : ℂ)).re = -b.re * ‖u‖ ^ 2 by
          simp [Complex.mul_re, -Complex.ofReal_pow]]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_charFun_le_one _))
  have hdiff_damp : ‖∫ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₁ - ∫ x, Complex.exp (-a *
    ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₂‖ ≤ C * (A + B) := by
    rw [h_damp_eq ρ₁, h_damp_eq ρ₂, ← mul_sub, ← integral_sub (hρ_int ρ₁) (hρ_int ρ₂), norm_mul];
      dsimp only [C]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le (hint_u34.const_mul (A + B))
      (ae_of_all _ fun u ↦ ?_)).trans (by rw [integral_const_mul, mul_comm])) (norm_nonneg _)
    rw [← mul_sub, norm_mul, Complex.norm_exp, show (-b * ((‖u‖ ^ 2 : ℝ) : ℂ)).re =
      -b.re * ‖u‖ ^ 2 by simp [Complex.mul_re, -Complex.ofReal_pow]]
    have hAB : A * ‖u‖ ^ 3 + B * ‖u‖ ^ 4 ≤ (A + B) * (‖u‖ ^ 3 + ‖u‖ ^ 4) := by
      nlinarith [pow_nonneg (norm_nonneg u) 3, pow_nonneg (norm_nonneg u) 4]
    exact (mul_le_mul_of_nonneg_left ((hcf u).trans hAB) (Real.exp_pos _).le).trans_eq (by ring)
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) *
    Complex.I) ∂ρ₁) (∫ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₁) (∫ x, Complex.exp ((t : ℂ) *
    (‖x‖ ^ 2 : ℝ) * Complex.I) ∂ρ₂); have htri2 := norm_sub_le_norm_sub_add_norm_sub (∫ x,
    Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₁) (∫ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₂)
    (∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) ∂ρ₂)
  rw [norm_sub_rev (∫ x, Complex.exp (-a * ((‖x‖ ^ 2 : ℝ) : ℂ)) ∂ρ₂)] at htri2
  linarith [h_damp_err ρ₁ hρ₁_int hρ₁_sq, h_damp_err ρ₂ hρ₂_int hρ₂_sq, hdiff_damp]

end GaussianDamping

section BerryEsseenCharFun

/-- Quantitative cubic-plus-quartic characteristic-function error bound for normalized i.i.d. sums
in `EuclideanSpace ℝ (Fin q)` against `exp(-E[⟪Y, u⟫²] / 2)`. -/
theorem norm_charFun_iid_sum_sub_exp_le {α : Type*} [MeasurableSpace α] {q : ℕ} {μ : Measure α}
    [IsProbabilityMeasure μ] {Y : α → EuclideanSpace ℝ (Fin q)} (hY_meas : Measurable Y)
    (hY_mem4 : ∀ k, MemLp (fun x ↦ Y x k) 4 μ) (hY_mean : ∀ k, ∫ x, Y x k ∂μ = 0)
    {B4 : ℝ} (hY_pow4 : ∀ k, ∫ x, Y x k ^ 4 ∂μ ≤ B4) {m_n : ℕ} (hm_n : 1 ≤ m_n)
    {u : EuclideanSpace ℝ (Fin q)} (hv_le : ∫ x, ⟪Y x, u⟫ ^ 2 ∂μ ≤ ‖u‖ ^ 2) :
    let P := Measure.pi fun _ : Fin m_n ↦ μ
    let S : (Fin m_n → α) → EuclideanSpace ℝ (Fin q) :=
      fun z ↦ (√(m_n : ℝ))⁻¹ • ∑ i : Fin m_n, Y (z i)
    let v : ℝ := ∫ x, ⟪Y x, u⟫ ^ 2 ∂μ
    ‖charFun (P.map S) u - Complex.exp (-((v / 2 : ℝ) : ℂ))‖ ≤
      (1 + (q : ℝ) ^ 2 * max B4 0) / (6 * √(m_n : ℝ)) * ‖u‖ ^ 3 +
        (8 * (m_n : ℝ))⁻¹ * ‖u‖ ^ 4 := by
  intro P S v; have hm_pos : (0 : ℝ) < (m_n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(m_n : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_char : charFun (P.map S) u = (charFun (μ.map Y) ((√(m_n : ℝ))⁻¹ • u)) ^ m_n := by
    have hind := iIndepFun_pi (μ := fun _ : Fin m_n ↦ μ) (X := fun _ ↦ Y) fun _ ↦
      hY_meas.aemeasurable; have hsum_cf : charFun (P.map fun z ↦ ∑ i : Fin m_n, Y (z i)) = ∏ i :
      Fin m_n, charFun (P.map fun z ↦ Y (z i)) := hind.charFun_map_fun_sum_eq_prod fun i ↦
      (hY_meas.comp (measurable_pi_apply i)).aemeasurable
    have hsum_am : AEMeasurable (fun z : Fin m_n → α ↦ ∑ i : Fin m_n, Y (z i)) P :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY_meas.comp (measurable_pi_apply i)).aemeasurable
    rw [show S = (fun x ↦ (√(m_n : ℝ))⁻¹ • x) ∘ fun z ↦ ∑ i : Fin m_n, Y (z i) from rfl, ←
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsum_am, charFun_map_smul, congrFun
      hsum_cf ((√(m_n : ℝ))⁻¹ • u), Finset.prod_apply]; have hfac : ∀ i : Fin m_n, P.map (fun z ↦
      Y (z i)) = μ.map Y := fun i ↦ (Measure.map_map hY_meas (measurable_pi_apply i)).symm.trans
      (congrArg (Measure.map Y) (measurePreserving_eval (fun _ : Fin m_n ↦ μ) i).map_eq)
    simp [hfac]
  let b1 : ℂ := ((Real.exp (-(v / (2 * (m_n : ℝ)))) : ℝ) : ℂ); let f : α → ℝ := fun x ↦ ⟪Y x, u⟫
  have hb1_pow : b1 ^ m_n = Complex.exp (-((v / 2 : ℝ) : ℂ)) := by
    dsimp only [b1]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← Complex.ofReal_neg]; congr 2; field_simp [hm_pos.ne']
  have hf_meas : Measurable f := (continuous_id.inner continuous_const).measurable.comp hY_meas
  have hf_mem4 : MemLp f 4 μ := (memLp_finsetSum' Finset.univ fun k _ ↦
    (hY_mem4 k).const_mul (u k)).ae_eq (ae_of_all _ fun _ ↦ by
      simp [f, PiLp.inner_apply, Finset.sum_apply])
  have hf1 : ∫ x, f x ∂μ = 0 := by
    rw [show f = fun x ↦ ∑ k : Fin q, u k * Y x k from funext fun _ ↦ by simp [f, PiLp.inner_apply],
      integral_finsetSum _ fun k _ ↦ ((hY_mem4 k).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul, hY_mean]
  have hf3_int : Integrable (fun x ↦ |f x| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using
      (hf_mem4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow'
  have hf3 : ∫ x, |f x| ^ 3 ∂μ ≤ ‖u‖ ^ 3 * (1 + (q : ℝ) ^ 2 * max B4 0) := by
    have hint_sum4 : Integrable (fun x ↦ (q : ℝ) * ∑ k : Fin q, Y x k ^ 4) μ :=
      (integrable_finsetSum _ fun k _ ↦ integrable_pow_of_memLp_four (hY_mem4 k) le_rfl).const_mul
      _; have hint_Y4 : Integrable (fun x ↦ ‖Y x‖ ^ 4) μ := hint_sum4.mono'
      (hY_meas.norm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact norm_pow_four_le_card_mul_sum (Y x))
    have hY_norm4 : ∫ x, ‖Y x‖ ^ 4 ∂μ ≤ (q : ℝ) ^ 2 * max B4 0 := (integral_mono hint_Y4 hint_sum4
      fun x ↦ norm_pow_four_le_card_mul_sum (Y x)).trans <| by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_pow_of_memLp_four
          (hY_mem4 k) le_rfl]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (hY_pow4 k).trans (le_max_left B4 0)) (Nat.cast_nonneg q)).trans_eq (by simp; ring)
    have h1Y_int : Integrable (fun x ↦ 1 + ‖Y x‖ ^ 4) μ := ((integrable_const (1 : ℝ)).add
      hint_Y4).congr (ae_of_all _ fun _ ↦ Pi.add_apply _ _ _)
    refine (integral_mono hf3_int (h1Y_int.const_mul (‖u‖ ^ 3)) fun x ↦ (pow_le_pow_left₀
      (abs_nonneg _) (abs_real_inner_le_norm (Y x) u) 3).trans <|
        (by ring : (‖Y x‖ * ‖u‖) ^ 3 = ‖u‖ ^ 3 * ‖Y x‖ ^ 3) ▸ mul_le_mul_of_nonneg_left
          (pow_three_le_one_add_pow_four (norm_nonneg _)) (pow_nonneg (norm_nonneg _) 3)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const 1) hint_Y4, integral_const,
      probReal_univ, one_smul]; gcongr
  let s : ℝ := (√(m_n : ℝ))⁻¹; have hs2 : s ^ 2 = (m_n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hm_pos.le]
  let a1 : ℂ := charFun (μ.map Y) (s • u); let a2 : ℂ := ((1 - v / (2 * (m_n : ℝ)) : ℝ) : ℂ)
  have ha1_a2 : ‖a1 - a2‖ ≤ ‖u‖ ^ 3 * (1 + (q : ℝ) ^ 2 * max B4 0) /
      (6 * (m_n : ℝ) * √(m_n : ℝ)) := by
    have hcf_eq : a1 = ∫ x, Complex.exp (((s * f x : ℝ) : ℂ) * Complex.I) ∂μ := by
      dsimp only [a1]; rw [charFun_apply, integral_map hY_meas.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_smul_right])
    have hf1_int : Integrable (fun x ↦ ((s * f x : ℝ) : ℂ) * Complex.I) μ := ((hf_mem4.integrable
      (by norm_num)).const_mul s).ofReal.mul_const Complex.I; have hf2_int : Integrable (fun x ↦
      ((s * f x : ℝ) : ℂ) ^ 2 / 2) μ := (((integrable_pow_of_memLp_four hf_mem4
      (by omega : 2 ≤ 4)).const_mul (s ^ 2)).ofReal.div_const 2).congr (ae_of_all _ fun _ ↦
      (by dsimp only; simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring))
    have h12 : Integrable (fun x ↦ (1 : ℂ) + ((s * f x : ℝ) : ℂ) * Complex.I) μ :=
      ((integrable_const (1 : ℂ)).add hf1_int).congr (ae_of_all _ fun _ ↦ Pi.add_apply _ _ _)
    have hquad_int : Integrable (fun x ↦ (1 : ℂ) + ((s * f x : ℝ) : ℂ) * Complex.I - ((s * f x :
      ℝ) : ℂ) ^ 2 / 2) μ := (h12.sub hf2_int).congr (ae_of_all _ fun _ ↦ Pi.sub_apply _ _ _)
    have ha2_eq : a2 = ∫ x, ((1 : ℂ) + ((s * f x : ℝ) : ℂ) * Complex.I - ((s * f x : ℝ) : ℂ) ^ 2 /
      2) ∂μ := by
      rw [integral_sub h12 hf2_int, integral_add (integrable_const (1 : ℂ)) hf1_int,
        integral_const, probReal_univ, one_smul, integral_mul_const, integral_complex_ofReal,
        integral_const_mul, hf1, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, show (fun x ↦
        ((s * f x : ℝ) : ℂ) ^ 2 / 2) = fun x ↦ ((s ^ 2 / 2 * f x ^ 2 : ℝ) : ℂ)
          by ext; push_cast; ring, integral_complex_ofReal, integral_const_mul, hs2]
      dsimp only [a2, v, f]; rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 2; field_simp [hm_pos.ne']
    have hexp_int : Integrable (fun x ↦ Complex.exp (((s * f x : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound ((Complex.continuous_exp.comp (by fun_prop : Continuous fun y : ℝ ↦
        ((s * y : ℝ) : ℂ) * Complex.I)).measurable.comp hf_meas).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [hcf_eq, ha2_eq, ← integral_sub hexp_int hquad_int]
    refine (norm_integral_le_of_norm_le (hf3_int.const_mul (s ^ 3 / 6)) (ae_of_all _ fun x ↦ by
      have hb := ProbabilityTheory.norm_exp_mul_I_sub_quadratic_le_cube (s * f x)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s), mul_pow] at hb
      exact le_trans (le_of_eq (by push_cast; rfl)) (hb.trans_eq (by ring)))).trans ?_
    rw [integral_const_mul]; refine (mul_le_mul_of_nonneg_left hf3 (by positivity)).trans_eq ?_
    rw [show s ^ 3 = ((m_n : ℝ) * √(m_n : ℝ))⁻¹ by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hs2, mul_inv]]
    field_simp [hm_pos.ne', hsqrt_pos.ne']
  have ha2_b1 : ‖a2 - b1‖ ≤ ‖u‖ ^ 4 / (8 * (m_n : ℝ) ^ 2) := by
    dsimp only [a2, b1]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hv2 : v ^ 2 ≤ ‖u‖ ^ 4 := by simpa only [← pow_mul] using pow_le_pow_left₀ hv_nn hv_le 2
    exact (ProbabilityTheory.abs_one_sub_sub_exp_neg_le (w := v / (2 * (m_n : ℝ)))
      (by positivity)).trans ((by field_simp [hm_pos.ne']; ring :
        (v / (2 * (m_n : ℝ))) ^ 2 / 2 = v ^ 2 / (8 * (m_n : ℝ) ^ 2)) ▸
        div_le_div_of_nonneg_right hv2 (by positivity))
  have hprod : ‖a1 ^ m_n - b1 ^ m_n‖ ≤ (m_n : ℝ) * ‖a1 - b1‖ := by
    simpa [Finset.prod_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.univ : Finset (Fin m_n)) (a := fun _ ↦
      a1) (b := fun _ ↦ b1) (fun _ _ ↦ norm_charFun_le_one _) fun _ _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [hS_char, ← hb1_pow]; exact (hprod.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub a1 a2 b1).trans (add_le_add ha1_a2 ha2_b1))
    hm_pos.le)).trans_eq (by field_simp [hm_pos.ne', hsqrt_pos.ne'])

end BerryEsseenCharFun

section FiniteProjectionCLT

private instance isProbabilityMeasure_chiSquaredOne :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

private def finiteProjVec {m : ℕ} (q : ℕ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (δ : Fin m → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun k : Fin q ↦ if hk : k.1 < m then
    √(normalizedWeights δ ⟨k.1, hk⟩) * stdPrincipalComp b δ ⟨k.1, hk⟩ z₀ else 0

private def finiteProjWeights {m : ℕ} (q : ℕ) (δ : Fin m → ℝ) (k : Fin q) : ℝ :=
  if hk : k.1 < m then normalizedWeights δ ⟨k.1, hk⟩ else 0

private lemma finiteProjWeights_nonneg {m q : ℕ} {δ : Fin m → ℝ}
    (hw_nn : ∀ k, 0 ≤ normalizedWeights δ k) (k : Fin q) : 0 ≤ finiteProjWeights q δ k := by
  dsimp only [finiteProjWeights]; split_ifs with hk <;> [exact hw_nn _; exact le_rfl]

private lemma finiteProjWeights_le_one {m q : ℕ} {δ : Fin m → ℝ}
    (hw_le : ∀ k, normalizedWeights δ k ≤ 1) (k : Fin q) : finiteProjWeights q δ k ≤ 1 := by
  dsimp only [finiteProjWeights]; split_ifs with hk <;> [exact hw_le _; exact zero_le_one]

private def finiteProjGauss {m : ℕ} (q : ℕ) (δ : Fin m → ℝ) : Measure (EuclideanSpace ℝ (Fin q)) :=
  (Measure.pi fun k : Fin q ↦ gaussianReal 0 (finiteProjWeights q δ k).toNNReal).map (WithLp.toLp 2)

private instance isProbabilityMeasure_finiteProjGauss {m : ℕ} (q : ℕ) (δ : Fin m → ℝ) :
    IsProbabilityMeasure (finiteProjGauss q δ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma measurable_finiteProjVec {m : ℕ} (q : ℕ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (δ : Fin m → ℝ) :
    Measurable (finiteProjVec q b δ) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun k ↦ by
    dsimp only [finiteProjVec, WithLp.ofLp_toLp]; split_ifs <;> [fun_prop; exact measurable_const])

private lemma finiteProjVec_comp_props {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {m q : ℕ} {Ψ : α → EuclideanSpace ℝ (Fin m)} (hΨ_meas : Measurable Ψ)
    (h4 : MemLp Ψ 4 ν) (hmean : ∫ x, Ψ x ∂ν = 0)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) {δ : Fin m → ℝ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hpos : 0 < ∑ j : Fin m, (δ j) ^ 2) {M : ℝ}
    (hmom4 : ∀ j : Fin m, ∫ x, ⟪Ψ x, b j⟫ ^ 4 ∂ν ≤ M * (δ j) ^ 2) (k : Fin q) :
    MemLp (fun x ↦ finiteProjVec q b δ (Ψ x) k) 4 ν ∧ (∫ x, finiteProjVec q b δ (Ψ x) k ∂ν = 0) ∧
      ∫ x, (finiteProjVec q b δ (Ψ x) k) ^ 4 ∂ν ≤ max M 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin m)) := ν.map Ψ; have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΨ_meas.aemeasurable).mpr inferInstance; have hμ4 :
    MemLp id 4 μ := (memLp_map_measure_iff aestronglyMeasurable_id hΨ_meas.aemeasurable).mpr h4
  have hμ_mean : ∫ z, z ∂μ = 0 := (integral_map hΨ_meas.aemeasurable
    aestronglyMeasurable_id).trans hmean
  dsimp only [finiteProjVec, WithLp.ofLp_toLp]; split_ifs with hk
  · set k' : Fin m := ⟨k.1, hk⟩
    have hstd4 : MemLp (stdPrincipalComp b δ k') 4 μ := memLp_stdPrincipalComp hμ4 b δ k'
    refine ⟨((memLp_map_measure_iff hstd4.aestronglyMeasurable hΨ_meas.aemeasurable).mp
      hstd4).const_mul _, ?_, ?_⟩
    · rw [integral_const_mul, ← integral_map hΨ_meas.aemeasurable (measurable_stdPrincipalComp b δ
        k').aestronglyMeasurable, integral_stdPrincipalComp_eq_zero (hμ4.mono_exponent
        (by norm_num)) hμ_mean, mul_zero]
    · by_cases hδ0 : δ k' = 0
      · simp [stdPrincipalComp_def, hδ0]
      · have hw_nn := normalizedWeights_nonneg hδ_nn k'
        have hw2_le : (normalizedWeights δ k') ^ 2 ≤ 1 := by
          nlinarith [hw_nn, normalizedWeights_le_one hpos k']
        have hsq4 : (√(δ k')) ^ 4 = (δ k') ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ((hδ_nn k').lt_of_ne' hδ0).le]
        rw [show (fun x ↦ (√(normalizedWeights δ k') * stdPrincipalComp b δ k' (Ψ x)) ^ 4) = fun x
          ↦ (normalizedWeights δ k') ^ 2 * ((⟪Ψ x, b k'⟫ ^ 4) / (δ k') ^ 2) from funext fun x ↦ by
            rw [mul_pow, show √(normalizedWeights δ k') ^ 4 = (normalizedWeights δ k') ^ 2 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hw_nn]]
            simp only [stdPrincipalComp_def, hδ0, ↓reduceIte, div_pow, hsq4],
          integral_const_mul, integral_div]
        exact (mul_le_mul hw2_le (((div_le_iff₀ (sq_pos_of_ne_zero hδ0)).mpr (hmom4 k')).trans
          (le_max_left M 0)) (div_nonneg (integral_nonneg fun _ ↦ by positivity) (sq_nonneg _))
          zero_le_one).trans_eq (one_mul _)
  · exact ⟨memLp_const 0, by simp, by simp⟩

private lemma charFun_truncChiSq_eq_finiteProjGauss {m q : ℕ} (δ : Fin m → ℝ)
    (hw_nn : ∀ k, 0 ≤ normalizedWeights δ k) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        fun W ↦ ∑ k : Fin m with k.1 < q, normalizedWeights δ k * (W k - 1)) t =
      Complex.exp (-((t * ∑ k : Fin q, finiteProjWeights q δ k : ℝ) : ℂ) * Complex.I) *
        ∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) ∂(finiteProjGauss q δ) := by
  let w := normalizedWeights δ; let wExt := finiteProjWeights q δ
  let wq : Fin m → ℝ := fun k ↦ if k.1 < q then w k else 0
  have hw_ext_nn := finiteProjWeights_nonneg (q := q) hw_nn
  have hWq_eq : (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map (fun W ↦
      ∑ k : Fin m with k.1 < q, w k * (W k - 1)) = weightedChiSqCenteredLaw wq := by
    rw [weightedChiSqCenteredLaw_def]; congr 1; ext W; simp [wq, Finset.sum_filter]
  have hsum_w : ∑ k : Fin m, wq k = ∑ k : Fin q, wExt k :=
    (by simp [wq, Finset.sum_filter] : ∑ k : Fin m, wq k = ∑ k : Fin m with k.1 < q, w k).trans
      (sum_filter_lt_eq_fin w wExt (fun _ hk ↦ by simp [wExt, finiteProjWeights, hk, w])
        fun _ hk ↦ by simp [wExt, finiteProjWeights, hk]).symm
  rw [hWq_eq, charFun_weightedChiSqCenteredLaw, hsum_w]; congr 1
  rw [show finiteProjGauss q δ = (Measure.pi fun k : Fin q ↦ gaussianReal 0 (wExt k).toNNReal).map
    (WithLp.toLp 2) from rfl, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ y : Fin q → ℝ, Complex.exp ((t : ℂ) * ((‖WithLp.toLp 2 y‖ ^ 2 : ℝ) : ℂ) *
    Complex.I) = ∏ k : Fin q, Complex.exp ((t : ℂ) * ((y k ^ 2 : ℝ) : ℂ) * Complex.I) from
        fun _ ↦ by rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum,
          Finset.sum_mul, Complex.exp_sum],
    integral_fintype_prod_eq_prod (μ := fun k : Fin q ↦ gaussianReal 0 (wExt k).toNNReal) (f :=
      fun k y ↦ Complex.exp ((t : ℂ) * ((y ^ 2 : ℝ) : ℂ) * Complex.I))]
  have hfac : ∀ k : Fin q, (∫ y : ℝ, Complex.exp ((t : ℂ) * ((y ^ 2 : ℝ) : ℂ) * Complex.I)
    ∂gaussianReal 0 (wExt k).toNNReal) = (1 - 2 * Complex.I * ((t * wExt k : ℝ) : ℂ)) ^ (-(1 : ℂ)
    / 2) := fun k ↦ by
    have hv : gaussianReal 0 (wExt k).toNNReal = (gaussianReal (0 : ℝ) 1).map (√(wExt k) * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
      exact NNReal.coe_injective (by
        rw [Real.coe_toNNReal _ (hw_ext_nn k)]; exact (Real.sq_sqrt (hw_ext_nn k)).symm)
    have hcf := TauCeti.Probability.charFun_chiSquaredMeasure (k := 1) zero_le_one (t * wExt k)
    rw [← TauCeti.Probability.gaussianReal_map_sq, charFun_apply_real, integral_map (by fun_prop)
      (by fun_prop)] at hcf; rw [hv, integral_map (by fun_prop) (by fun_prop)]; push_cast at hcf ⊢
    exact hcf ▸ integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (hw_ext_nn
        k)]; push_cast; congr 1; ring)
  simp_rw [hfac]; exact ((Finset.prod_subset (Finset.filter_subset (fun k : Fin m ↦ k.1 < q)
    Finset.univ) fun k _ hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [wq, hk]).symm.trans
    (Finset.prod_congr rfl fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [wq, w, hk])).trans
    (prod_filter_lt_eq_fin (fun k : Fin m ↦ (1 - 2 * Complex.I * ((t * w k : ℝ) : ℂ)) ^
      (-(1 : ℂ) / 2)) (fun k : Fin q ↦ (1 - 2 * Complex.I * ((t * wExt k : ℝ) : ℂ)) ^
      (-(1 : ℂ) / 2)) (fun k hk ↦ by simp [wExt, finiteProjWeights, hk, w])
      fun k hk ↦ by simp [wExt, finiteProjWeights, hk]).symm

private lemma charFun_finiteProjGauss {m q : ℕ} (δ : Fin m → ℝ)
    (hw_nn : ∀ k, 0 ≤ normalizedWeights δ k) (u : EuclideanSpace ℝ (Fin q)) :
    charFun (finiteProjGauss q δ) u =
      Complex.exp (-(((∑ k : Fin q, finiteProjWeights q δ k * u k ^ 2) / 2 : ℝ) : ℂ)) := by
  have hw_ext_nn := finiteProjWeights_nonneg (q := q) hw_nn
  rw [show finiteProjGauss q δ = (Measure.pi fun k : Fin q ↦ gaussianReal 0 (finiteProjWeights q δ
    k).toNNReal).map (WithLp.toLp 2) from rfl, charFun_pi]
  have hterm : ∀ k : Fin q, charFun (gaussianReal 0 (finiteProjWeights q δ k).toNNReal) (u k) =
    Complex.exp (-((finiteProjWeights q δ k * u k ^ 2 / 2 : ℝ) : ℂ)) := fun k ↦ by
    rw [charFun_gaussianReal]; simp [Real.coe_toNNReal _ (hw_ext_nn k)]
  simp_rw [hterm, ← Complex.exp_sum]; congr 1; push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma integrable_and_norm_sq_map_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {q : ℕ} {wExt : Fin q → ℝ} (hw_le : ∀ k, wExt k ≤ 1) {φ : Ω → EuclideanSpace ℝ (Fin q)}
    (hφ : Measurable φ)
    (hk : ∀ k : Fin q, Integrable (fun ω ↦ (φ ω k) ^ 2) ρ ∧ ∫ ω, (φ ω k) ^ 2 ∂ρ = wExt k) :
    Integrable (fun x ↦ ‖x‖ ^ 2) (ρ.map φ) ∧ ∫ x, ‖x‖ ^ 2 ∂(ρ.map φ) ≤ q :=
  ⟨(integrable_map_measure (by fun_prop) hφ.aemeasurable).mpr <|
      (integrable_finsetSum Finset.univ fun k _ ↦ (hk k).1).congr
        (ae_of_all _ fun ω ↦ (EuclideanSpace.real_norm_sq_eq (φ ω)).symm),
    by rw [integral_map hφ.aemeasurable (by fun_prop)]; simp_rw [EuclideanSpace.real_norm_sq_eq,
         integral_finsetSum _ fun k _ ↦ (hk k).1, fun k ↦ (hk k).2]
       exact (Finset.sum_le_sum fun k _ ↦ hw_le k).trans_eq (by simp)⟩

private lemma integrable_and_sq_finiteProjGauss {m q : ℕ} {δ : Fin m → ℝ}
    (hw_nn : ∀ k, 0 ≤ normalizedWeights δ k) (hw_le : ∀ k, normalizedWeights δ k ≤ 1) :
    Integrable (fun x ↦ ‖x‖ ^ 2) (finiteProjGauss q δ) ∧
      ∫ x, ‖x‖ ^ 2 ∂(finiteProjGauss q δ) ≤ q := by
  have hw_ext_nn := finiteProjWeights_nonneg (q := q) hw_nn; refine integrable_and_norm_sq_map_le
    (finiteProjWeights_le_one (q := q) hw_le) (PiLp.continuous_toLp 2 _).measurable fun k ↦ ?_
  have hg2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (finiteProjWeights q δ k).toNNReal) := by
    simpa using
      memLp_id_gaussianReal' (μ := 0) (v := (finiteProjWeights q δ k).toNNReal) 2 (by simp)
  refine ⟨(hg2.comp_measurePreserving (measurePreserving_eval _ k)).integrable_sq, ?_⟩
  rw [integral_comp_eval (μ := fun j : Fin q ↦ gaussianReal 0 (finiteProjWeights q δ j).toNNReal)
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal, zero_pow
    (by norm_num), add_zero, Real.coe_toNNReal _ (hw_ext_nn k)]

private lemma memLp_and_sq_iid_sum {α : Type*} [MeasurableSpace α] {q m_n : ℕ} {μ : Measure α}
    [IsProbabilityMeasure μ] {Y : α → EuclideanSpace ℝ (Fin q)}
    (hY2 : ∀ k, MemLp (fun x ↦ Y x k) 2 μ) (hY_mean : ∀ k, ∫ x, Y x k ∂μ = 0)
    (hm_n : 1 ≤ m_n) (k : Fin q) :
    let Pr := Measure.pi fun _ : Fin m_n ↦ μ
    let S : (Fin m_n → α) → EuclideanSpace ℝ (Fin q) := fun z ↦ (√(m_n : ℝ))⁻¹ • ∑ j, Y (z j)
    MemLp (fun z ↦ S z k) 2 Pr ∧ (∫ z, S z k ∂Pr = 0) ∧
      ∫ z, (S z k) ^ 2 ∂Pr = ∫ x, (Y x k) ^ 2 ∂μ := by
  intro Pr S; have hzk2 : ∀ j : Fin m_n, MemLp (fun z : Fin m_n → α ↦ Y (z j) k) 2 Pr := fun j ↦
    (hY2 k).comp_measurePreserving (measurePreserving_eval _ j)
  have hzk_mean : ∀ j : Fin m_n, ∫ z, Y (z j) k ∂Pr = 0 := fun j ↦ (integral_comp_eval (μ := fun _
    : Fin m_n ↦ μ) (hY2 k).aestronglyMeasurable).trans (hY_mean k)
  have hSk : ∀ z, S z k = (√(m_n : ℝ))⁻¹ * ∑ j : Fin m_n, Y (z j) k := fun z ↦
    ((EuclideanSpace.proj k).map_smul ((√(m_n : ℝ))⁻¹) (∑ j, Y (z j))).trans (congrArg ((√(m_n :
    ℝ))⁻¹ * ·) (map_sum (EuclideanSpace.proj k) (fun j ↦ Y (z j)) _))
  refine ⟨((memLp_finsetSum' Finset.univ fun j _ ↦ hzk2 j).const_mul (√(m_n : ℝ))⁻¹).ae_eq
    (ae_of_all _ fun z ↦ by simp [hSk z, Finset.sum_apply]), ?_, ?_⟩
  · simp_rw [hSk]; rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hzk2 j).integrable
      one_le_two]; simp [hzk_mean]
  · have hm_pos : (0 : ℝ) < (m_n : ℝ) := Nat.cast_pos.mpr hm_n
    have hsum2 := integral_finsetSum_sq_of_indep (iIndepFun_pi (X := fun _ x ↦ Y x k) fun _ ↦ (hY2
      k).aemeasurable) hzk2 hzk_mean Finset.univ
    have hj_sq : ∀ j : Fin m_n, ∫ z, (Y (z j) k) ^ 2 ∂Pr = ∫ x, (Y x k) ^ 2 ∂μ := fun j ↦
      integral_comp_eval (μ := fun _ : Fin m_n ↦ μ) (hY2 k).integrable_sq.aestronglyMeasurable
    rw [show (∑ j : Fin m_n, ∫ z, (Y (z j) k) ^ 2 ∂Pr) = (m_n : ℝ) * ∫ x, (Y x k) ^ 2 ∂μ by
        simp [hj_sq]] at hsum2
    rw [show (fun z ↦ (S z k) ^ 2) = fun z ↦ ((√(m_n : ℝ))⁻¹) ^ 2 *
        (∑ j : Fin m_n, Y (z j) k) ^ 2 from funext fun z ↦ by rw [hSk z, mul_pow],
      integral_const_mul, inv_pow, Real.sq_sqrt hm_pos.le, hsum2]; field_simp [hm_pos.ne']

/-- **Dimension-free finite-`q` multi-group quadratic-form CLT**: for fixed `K, q : ℕ`, `M, t : ℝ`,
and `ε > 0`, there exists `N : ℕ` independent of dimension `m`, group spaces `α r`, measures `ν r`,
maps `Ψ r`, basis `b`, and weights `δ` so that `∀ r, N ≤ nk r` implies
`‖φ_{Uq}(t) - φ_{Wq}(t)‖ < ε`. -/
theorem exists_nat_uniform_finiteProj_multiGroup_charFun_lt.{u} {K q : ℕ} {M : ℝ} (t ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α : Fin K → Type u} [∀ r, MeasurableSpace (α r)] (m : ℕ) (nk : Fin K → ℕ)
      (ν : (r : Fin K) → Measure (α r)) [∀ r, IsProbabilityMeasure (ν r)]
      (Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)),
      (∀ r, MemLp (Ψ r) 4 (ν r)) → (∀ r, ∫ x, Ψ r x ∂(ν r) = 0) →
      ∀ (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (δ : Fin m → ℝ),
      (∀ k, 0 ≤ δ k) → (0 < ∑ j : Fin m, (δ j) ^ 2) →
      (∀ k l : Fin m, ∑ r : Fin K, ∫ x, ⟪Ψ r x, b k⟫ * ⟪Ψ r x, b l⟫ ∂(ν r) =
        if k = l then δ k else 0) →
      (∀ (r : Fin K) (k : Fin m), ∫ x, ⟪Ψ r x, b k⟫ ^ 4 ∂(ν r) ≤ M * (δ k) ^ 2) → (∀ r, N ≤ nk r) →
      let P := Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk r) ↦ ν r
      let w := normalizedWeights δ
      let Uq : ((r : Fin K) → Fin (nk r) → α r) → ℝ := fun Y ↦ ∑ k : Fin m with k.1 < q, w k *
        ((∑ r : Fin K, (√(nk r : ℝ))⁻¹ * ∑ j : Fin (nk r), stdPrincipalComp b δ k (Ψ r (Y r j))) ^ 2
          - 1)
      let Wq : (Fin m → ℝ) → ℝ := fun W ↦ ∑ k : Fin m with k.1 < q, w k * (W k - 1)
      ‖charFun (P.map Uq) t - charFun ((Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.chiSquaredMeasure 1).map Wq) t‖ < ε := by
  by_cases hq0 : q = 0
  · subst hq0; refine ⟨1, fun {α} _ m nk ν _ Ψ _ _ b δ _ _ _ _ _ ↦ ?_⟩; intro P w Uq Wq
    rw [show Uq = fun _ ↦ 0 from funext fun _ ↦ by simp [Uq],
      show Wq = fun _ ↦ 0 from funext fun _ ↦ by simp [Wq],
      Measure.map_const, measure_univ, one_smul, Measure.map_const, measure_univ, one_smul,
      sub_self, norm_zero]; exact hε
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0); let δ₀ := ε / (4 * q)
    obtain ⟨C, hC_nn, hC⟩ := exists_const_norm_integral_cexp_norm_sq_sub_le q t δ₀ (by positivity)
    have h2dq : 2 * δ₀ * q = ε / 2 := by dsimp only [δ₀]; field_simp [hq_pos.ne']; norm_num
    have htend : Tendsto (fun n : ℕ ↦ C * ((K : ℝ) * ((1 + (q : ℝ) ^ 2 * max M 0) / (6 * √((n : ℝ)
      + 1)) + (8 * ((n : ℝ) + 1))⁻¹))) atTop (𝓝 0) := by
      have hn1 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using (((tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) <
        6) (Real.tendsto_sqrt_atTop.comp hn1)) (a := 1 + (q : ℝ) ^ 2 * max M 0)).add
        (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
          hn1))).const_mul (K : ℝ)).const_mul C
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε); refine ⟨N₀ + 1,
      fun {α} _ m nk ν _ Ψ h4 hmean b δ hδ_nn hpos hcov hmom4 hnk ↦ ?_⟩; intro P w Uq Wq
    obtain ⟨Ψ', hΨ'_meas, hΨ'_ae⟩ : ∃ Ψ' : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m), (∀ r,
      Measurable (Ψ' r)) ∧ (∀ r, Ψ' r =ᵐ[ν r] Ψ r) := ⟨fun r ↦ (h4 r).aestronglyMeasurable.mk (Ψ
      r), fun r ↦ (h4 r).aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun r ↦ (h4
      r).aestronglyMeasurable.ae_eq_mk.symm⟩
    have h4' : ∀ r, MemLp (Ψ' r) 4 (ν r) := fun r ↦ (h4 r).ae_eq (hΨ'_ae r).symm; have hmean' : ∀
      r, ∫ x, Ψ' r x ∂(ν r) = 0 := fun r ↦ (integral_congr_ae (hΨ'_ae r)).trans (hmean r)
    have hcov' : ∀ k l : Fin m, ∑ r : Fin K, ∫ x, ⟪Ψ' r x, b k⟫ * ⟪Ψ' r x, b l⟫ ∂(ν r) = if k = l
      then δ k else 0 := fun k l ↦ (Finset.sum_congr rfl fun r _ ↦ integral_congr_ae <| by
        filter_upwards [hΨ'_ae r] with x hx; simp [hx]).trans (hcov k l)
    have hmom4' : ∀ (r : Fin K) (k : Fin m), ∫ x, ⟪Ψ' r x, b k⟫ ^ 4 ∂(ν r) ≤ M * (δ k) ^ 2 := fun
      r k ↦ (integral_congr_ae <| by
        filter_upwards [hΨ'_ae r] with x hx; simp [hx]).trans_le (hmom4 r k)
    let Uq' : ((r : Fin K) → Fin (nk r) → α r) → ℝ := fun Y ↦ ∑ k : Fin m with k.1 < q, w k * ((∑
      r : Fin K, (√(nk r : ℝ))⁻¹ * ∑ j : Fin (nk r), stdPrincipalComp b δ k (Ψ' r (Y r j))) ^ 2 -
      1); have hUq_ae : Uq =ᵐ[P] Uq' := by
      have hall : ∀ᵐ Y ∂P, ∀ (r : Fin K) (j : Fin (nk r)), Ψ' r (Y r j) = Ψ r (Y r j) :=
        ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ ((measurePreserving_eval (fun _ : Fin (nk r)
        ↦ ν r) j).comp (measurePreserving_eval (fun r' : Fin K ↦ Measure.pi fun _ : Fin (nk r') ↦
        ν r') r)).quasiMeasurePreserving.ae (hΨ'_ae r)
      filter_upwards [hall] with Y hY; dsimp only [Uq, Uq']; simp_rw [hY]
    rw [Measure.map_congr hUq_ae]; have hw_nn : ∀ k, 0 ≤ w k := normalizedWeights_nonneg hδ_nn
    have hw_le : ∀ k, w k ≤ 1 := normalizedWeights_le_one hpos
    let wExt := finiteProjWeights q δ; have hw_ext_le := finiteProjWeights_le_one (q := q) hw_le
    let Yr : (r : Fin K) → α r → EuclideanSpace ℝ (Fin q) := fun r x ↦ finiteProjVec q b δ (Ψ' r
      x); have hYr_meas : ∀ r, Measurable (Yr r) := fun r ↦ (measurable_finiteProjVec q b δ).comp
      (hΨ'_meas r); have hYr_props := fun (r : Fin K) (k : Fin q) ↦ finiteProjVec_comp_props (q :=
      q) (hΨ'_meas r) (h4' r) (hmean' r) b hδ_nn hpos (hmom4' r) k
    let c_coord : Fin q → ℝ := fun k ↦ if hk : k.1 < m then (if δ ⟨k.1, hk⟩ = 0 then 0 else √(w
      ⟨k.1, hk⟩) / √(δ ⟨k.1, hk⟩)) else 0; let b_coord : Fin q → EuclideanSpace ℝ (Fin m) := fun k
      ↦ if hk : k.1 < m then b ⟨k.1, hk⟩ else 0; have hYr_eq_cb : ∀ (r : Fin K) (x : α r) (k : Fin
      q), Yr r x k = c_coord k * ⟪Ψ' r x, b_coord k⟫ := fun r x k ↦ by
      dsimp only [Yr, finiteProjVec, WithLp.ofLp_toLp, c_coord, b_coord, w]; by_cases hk : k.1 < m
      · simp only [hk, ↓reduceDIte, stdPrincipalComp_def]
        by_cases h0 : δ ⟨k.1, hk⟩ = 0 <;> [simp [h0]; · simp [h0]; ring]
      · simp [hk]
    have hYr_cov_sum : ∀ k l : Fin q, ∑ r : Fin K, ∫ x, Yr r x k * Yr r x l ∂(ν r) = if k = l then
      wExt k else 0 := fun k l ↦ by
      simp_rw [fun r x ↦ hYr_eq_cb r x k, fun r x ↦ hYr_eq_cb r x l, show ∀ (r : Fin K) (x : α r),
        (c_coord k * ⟪Ψ' r x, b_coord k⟫) * (c_coord l * ⟪Ψ' r x, b_coord l⟫) = (c_coord k *
        c_coord l) * (⟪Ψ' r x, b_coord k⟫ * ⟪Ψ' r x, b_coord l⟫) from
            fun _ _ ↦ by ring, integral_const_mul, ← Finset.mul_sum]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, c_coord, b_coord, wExt, finiteProjWeights]
        by_cases hk : k.1 < m
        · simp only [hk, ↓reduceDIte, hcov']; by_cases h0 : δ ⟨k.1, hk⟩ = 0
          · simp [h0, normalizedWeights_def]
          · simp only [h0, ↓reduceIte]; rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (hw_nn _),
              Real.sq_sqrt ((hδ_nn _).lt_of_ne' h0).le, div_mul_cancel₀ _ h0]
        · simp [hk]
      · simp only [hkl, ↓reduceIte, c_coord, b_coord]; by_cases hk : k.1 < m
        · by_cases hl : l.1 < m
          · simp [hk, hl, hcov', show (⟨k.1, hk⟩ : Fin m) ≠ ⟨l.1, hl⟩ from fun h ↦ hkl (Fin.ext
              (congrArg (Fin.val (n := m)) h))]
          · simp [hk, hl]
        · simp [hk]
    let Sr' : (r : Fin K) → (Fin (nk r) → α r) → EuclideanSpace ℝ (Fin q) := fun r z ↦ (√(nk r :
      ℝ))⁻¹ • ∑ j : Fin (nk r), Yr r (z j)
    have hSr'_meas : ∀ r, Measurable (Sr' r) := fun r ↦ (Finset.measurable_sum Finset.univ fun j _
      ↦ (hYr_meas r).comp (measurable_pi_apply j)).const_smul (√(nk r : ℝ))⁻¹; let Sr : (r : Fin
      K) → ((r' : Fin K) → Fin (nk r') → α r') → EuclideanSpace ℝ (Fin q) := fun r Y ↦ Sr' r (Y r)
    let Ssum : ((r : Fin K) → Fin (nk r) → α r) → EuclideanSpace ℝ (Fin q) := fun Y ↦ ∑ r, Sr r Y
    have hSsum_meas : Measurable Ssum := Finset.measurable_sum Finset.univ fun r _ ↦ (hSr'_meas
      r).comp (measurable_pi_apply r)
    have hnk_ge1 : ∀ r : Fin K, 1 ≤ nk r := fun r ↦ (Nat.le_add_left 1 N₀).trans (hnk r)
    let μ_fam : (r' : Fin K) → Measure (Fin (nk r') → α r') := fun r' ↦ Measure.pi fun _ : Fin (nk
      r') ↦ ν r'; have hind_Sr : iIndepFun Sr P := iIndepFun_pi (μ := μ_fam) (X := Sr') fun r ↦
      (hSr'_meas r).aemeasurable
    have hSr_sq : ∀ (r : Fin K) (k : Fin q), MemLp (fun Y ↦ Sr r Y k) 2 P ∧ (∫ Y, Sr r Y k ∂P = 0)
      ∧ ∫ Y, (Sr r Y k) ^ 2 ∂P = ∫ x, (Yr r x k) ^ 2 ∂(ν r) := fun r k ↦ by
      obtain ⟨h1, h2, h3⟩ := memLp_and_sq_iid_sum (fun j ↦ ((hYr_props r j).1).mono_exponent
        (by norm_num)) (fun j ↦ (hYr_props r j).2.1) (hnk_ge1 r) k
      exact ⟨h1.comp_measurePreserving (measurePreserving_eval μ_fam r), (integral_comp_eval (μ :=
        μ_fam) h1.aestronglyMeasurable).trans h2, (integral_comp_eval (μ := μ_fam)
        h1.integrable_sq.aestronglyMeasurable).trans h3⟩
    have hSsum_apply : ∀ Y (k : Fin q), Ssum Y k = ∑ r : Fin K, Sr r Y k := fun Y k ↦ map_sum
      (EuclideanSpace.proj k) (fun r ↦ Sr r Y) Finset.univ; have hPS_int_sq : Integrable (fun x :
      EuclideanSpace ℝ (Fin q) ↦ ‖x‖ ^ 2) (P.map Ssum) ∧ ∫ x, ‖x‖ ^ 2 ∂(P.map Ssum) ≤ q := by
      refine integrable_and_norm_sq_map_le hw_ext_le hSsum_meas fun k ↦ ?_
      have hind_k : iIndepFun (fun r Y ↦ Sr r Y k) P := hind_Sr.comp (fun _ x ↦ x k) fun _ ↦
        (EuclideanSpace.proj k).continuous.measurable; have hSsum_k2 : MemLp (fun Y ↦ Ssum Y k) 2
        P := (memLp_finsetSum' Finset.univ fun r _ ↦ (hSr_sq r k).1).ae_eq
          (ae_of_all _ fun Y ↦ by simp [hSsum_apply Y k, Finset.sum_apply])
      refine ⟨hSsum_k2.integrable_sq, ?_⟩; simp_rw [hSsum_apply _ k]
      rw [integral_finsetSum_sq_of_indep hind_k (fun r ↦ (hSr_sq r k).1) (fun r ↦ (hSr_sq r
        k).2.1) Finset.univ]; simp_rw [(hSr_sq _ k).2.2]; simpa [sq] using hYr_cov_sum k k
    let a₀ : ℝ := (1 + (q : ℝ) ^ 2 * max M 0) / (6 * √((N₀ : ℝ) + 1))
    let b₀ : ℝ := (8 * ((N₀ : ℝ) + 1))⁻¹; let A : ℝ := (K : ℝ) * a₀; let B : ℝ := (K : ℝ) * b₀
    have hcf_diff : ∀ u : EuclideanSpace ℝ (Fin q), ‖charFun (P.map Ssum) u - charFun
      (finiteProjGauss q δ) u‖ ≤ A * ‖u‖ ^ 3 + B * ‖u‖ ^ 4 := fun u ↦ by
      let vr : Fin K → ℝ := fun r ↦ ∫ x, ⟪Yr r x, u⟫ ^ 2 ∂(ν r)
      have hvr_nn : ∀ r, 0 ≤ vr r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hvr_sum : ∑ r : Fin K, vr r = ∑ k : Fin q, wExt k * u k ^ 2 := by
        have hint_kl : ∀ (r : Fin K) (k l : Fin q), Integrable (fun x ↦ (u k * u l) * (Yr r x k *
          Yr r x l)) (ν r) := fun r k l ↦ (MemLp.integrable_mul (p := 2) (q := 2) (((hYr_props r
          k).1).mono_exponent (by norm_num)) (((hYr_props r l).1).mono_exponent
          (by norm_num))).const_mul _; have hvr_eq : ∀ r : Fin K, vr r = ∑ k : Fin q, ∑ l : Fin q,
          (u k * u l) * ∫ x, Yr r x k * Yr r x l ∂(ν r) := fun r ↦ by
          dsimp only [vr]; rw [show (fun x ↦ ⟪Yr r x, u⟫ ^ 2) = fun x ↦ ∑ k : Fin q, ∑ l : Fin q,
            (u k * u l) * (Yr r x k * Yr r x l) from funext fun _ ↦ by
                simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.mul_sum,
                  Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
            integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl r k l]
          simp_rw [integral_finsetSum _ fun l _ ↦ hint_kl r _ l, integral_const_mul]
        simp_rw [hvr_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; have hl_eq : ∀ l : Fin q, (∑ r : Fin K, (u k * u l) * ∫ x, Yr r x k
          * Yr r x l ∂(ν r)) = if l = k then (u k * u k) * wExt k else 0 := fun l ↦
          (by rw [← Finset.mul_sum, hYr_cov_sum k l]; by_cases hlk : l = k <;> simp [hlk, Ne.symm])
        simp_rw [hl_eq]; simp [sq, mul_comm]
      have hvr_le : ∀ r : Fin K, vr r ≤ ‖u‖ ^ 2 := fun r ↦ (Finset.single_le_sum (fun r' _ ↦
        hvr_nn r') (Finset.mem_univ r)).trans <| by
          rw [hvr_sum, EuclideanSpace.real_norm_sq_eq u]
          exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hw_ext_le k)
      have hSsum_cf : charFun (P.map Ssum) u = ∏ r : Fin K, charFun ((μ_fam r).map (Sr' r)) u := by
        have hcf_prod : charFun (P.map fun Y ↦ ∑ r : Fin K, Sr r Y) = ∏ r : Fin K, charFun (P.map
          (Sr r)) := hind_Sr.charFun_map_fun_sum_eq_prod fun r ↦ ((hSr'_meas r).comp
          (measurable_pi_apply r)).aemeasurable; rw [show Ssum = fun Y ↦ ∑ r : Fin K, Sr r Y from
          rfl, congrFun hcf_prod u, Finset.prod_apply]; exact Finset.prod_congr rfl fun r _ ↦ by
          rw [show Sr r = Sr' r ∘ Function.eval r from rfl, ← Measure.map_map (hSr'_meas r)
            (measurable_pi_apply r), (measurePreserving_eval μ_fam r).map_eq]
      have hG_cf : charFun (finiteProjGauss q δ) u = ∏ r : Fin K, Complex.exp (-((vr r / 2 : ℝ) :
        ℂ)) := by
        rw [charFun_finiteProjGauss δ hw_nn u, ← hvr_sum, ← Complex.exp_sum]
        congr 1; push_cast; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      rw [hSsum_cf, hG_cf]; refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ (fun _
        _ ↦ norm_charFun_le_one u) fun r _ ↦ by
          rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]; exact Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (div_nonneg (hvr_nn r) zero_le_two))).trans
        ((Finset.sum_le_sum (g := fun _ : Fin K ↦ a₀ * ‖u‖ ^ 3 + b₀ * ‖u‖ ^ 4) fun r _ ↦
          ?_).trans_eq (by simp [A, B]; ring))
      have hbe := norm_charFun_iid_sum_sub_exp_le (hYr_meas r) (fun k ↦ (hYr_props r k).1) (fun k
        ↦ (hYr_props r k).2.1) (fun k ↦ (hYr_props r k).2.2) (hnk_ge1 r) (hvr_le r)
      dsimp only at hbe; rw [max_eq_left (le_max_right M 0)] at hbe
      have hn_le : (N₀ : ℝ) + 1 ≤ (nk r : ℝ) := by exact_mod_cast hnk r
      exact hbe.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_le)
        (by positivity))) (pow_nonneg (norm_nonneg u) 3)) (mul_le_mul_of_nonneg_right (inv_anti₀
        (by positivity) (by linarith)) (pow_nonneg (norm_nonneg u) 4)))
    have hsum_w_eq : ∑ k : Fin q, wExt k = ∑ k : Fin m with k.1 < q, w k :=
      sum_filter_lt_eq_fin w wExt (fun _ hk ↦ by simp [wExt, finiteProjWeights, hk, w])
        fun _ hk ↦ by simp [wExt, finiteProjWeights, hk]
    have hUq'_eq : ∀ Y, Uq' Y = ‖Ssum Y‖ ^ 2 - ∑ k : Fin q, wExt k := fun Y ↦ by
      have hSr_coord : ∀ (r : Fin K) (k : Fin q), Sr r Y k = if hk : k.1 < m then √(w ⟨k.1, hk⟩) *
        ((√(nk r : ℝ))⁻¹ * ∑ j : Fin (nk r), stdPrincipalComp b δ ⟨k.1, hk⟩ (Ψ' r (Y r j))) else 0
        := fun r k ↦ by
        have h1 : Sr r Y k = (√(nk r : ℝ))⁻¹ * ∑ j : Fin (nk r), Yr r (Y r j) k :=
          ((EuclideanSpace.proj k).map_smul ((√(nk r : ℝ))⁻¹) (∑ j, Yr r (Y r j))).trans (congrArg
          ((√(nk r : ℝ))⁻¹ * ·) (map_sum (EuclideanSpace.proj k) (fun j ↦ Yr r (Y r j)) _))
        rw [h1]; dsimp only [Yr, finiteProjVec, WithLp.ofLp_toLp]; by_cases hk : k.1 < m
        · simp only [hk, ↓reduceDIte, ← Finset.mul_sum]; ring
        · simp [hk]
      rw [EuclideanSpace.real_norm_sq_eq, hsum_w_eq, sum_filter_lt_eq_fin (fun k ↦ w k * (∑ r :
        Fin K, (√(nk r : ℝ))⁻¹ * ∑ j : Fin (nk r), stdPrincipalComp b δ k (Ψ' r (Y r j))) ^ 2)
        (fun k : Fin q ↦ Ssum Y k ^ 2) (fun k hk ↦ by
          have hsum_r : ∑ r : Fin K, Sr r Y k = √(w ⟨k.1, hk⟩) * ∑ r : Fin K, (√(nk r : ℝ))⁻¹ * ∑
            j : Fin (nk r), stdPrincipalComp b δ ⟨k.1, hk⟩ (Ψ' r (Y r j)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp [hSr_coord r k, hk]
          rw [hSsum_apply Y k, hsum_r, mul_pow, Real.sq_sqrt (hw_nn _)])
        (fun k hk ↦ by rw [hSsum_apply Y k]; simp [hSr_coord _ k, hk]), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcf_Uq' : charFun (P.map Uq') t = Complex.exp (-((t * ∑ k : Fin q, wExt k : ℝ) : ℂ) *
      Complex.I) * ∫ x, Complex.exp ((t : ℂ) * (‖x‖ ^ 2 : ℝ) * Complex.I) ∂(P.map Ssum) := by
      have hUq'_meas : Measurable Uq' := (funext hUq'_eq) ▸ (hSsum_meas.norm.pow_const 2).sub
        measurable_const; rw [charFun_apply_real, integral_map hUq'_meas.aemeasurable
        (by fun_prop), integral_map hSsum_meas.aemeasurable (by fun_prop), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun Y ↦
        (by dsimp only; rw [hUq'_eq Y, ← Complex.exp_add]; congr 1; push_cast; ring))
    obtain ⟨hG_int, hG_sq⟩ := integrable_and_sq_finiteProjGauss (q := q) hw_nn hw_le
    rw [hcf_Uq', charFun_truncChiSq_eq_finiteProjGauss δ hw_nn t, ← mul_sub, norm_mul, ←
      Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hC_bound := hC (P.map Ssum) (finiteProjGauss q δ) (by positivity) (by positivity)
      hPS_int_sq.1 hG_int hPS_int_sq.2 hG_sq hcf_diff
    have hCAB_nn : 0 ≤ C * (A + B) := mul_nonneg hC_nn (by positivity)
    have hCAB_lt : C * (A + B) < ε / 2 := by
      have h0 := hN₀ N₀ le_rfl; rw [Real.dist_eq, sub_zero, show C * ((K : ℝ) * ((1 + (q : ℝ) ^ 2
        * max M 0) / (6 * √((N₀ : ℝ) + 1)) + (8 * ((N₀ : ℝ) + 1))⁻¹)) =
          C * (A + B) by dsimp only [A, B, a₀, b₀]; ring, abs_of_nonneg hCAB_nn] at h0; exact h0
    linarith

/-- **Dimension-free finite-`q` single-sample quadratic-form CLT**: `K = 1` specialization of
`exists_nat_uniform_finiteProj_multiGroup_charFun_lt`. -/
theorem exists_nat_uniform_finiteProj_charFun_lt {q : ℕ} {M : ℝ} (t ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (m n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ],
      MemLp id 4 μ → (∫ z, z ∂μ = 0) →
      ∀ (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (δ : Fin m → ℝ),
      (∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k) →
      (0 < ∑ j : Fin m, (δ j) ^ 2) → (∀ k, ∫ z, ⟪z, b k⟫ ^ 4 ∂μ ≤ M * (δ k) ^ 2) → N ≤ n →
      let P := Measure.pi fun _ : Fin (n + 1) ↦ μ; let w := normalizedWeights δ
      let Uq : (Fin (n + 1) → EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ∑ k : Fin m with k.1 < q,
        w k * (((√((n : ℝ) + 1))⁻¹ * ∑ i : Fin (n + 1), stdPrincipalComp b δ k (z i)) ^ 2 - 1)
      let Wq : (Fin m → ℝ) → ℝ := fun W ↦ ∑ k : Fin m with k.1 < q, w k * (W k - 1)
      ‖charFun (P.map Uq) t - charFun ((Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.chiSquaredMeasure 1).map Wq) t‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_uniform_finiteProj_multiGroup_charFun_lt.{0} (K := 1) (q := q) (M
    := M) t ε hε; refine ⟨N, fun m n μ _ h4 hmean b δ heig hpos hmom4 hn ↦ ?_⟩; intro P w Uq Wq
  have h2 : MemLp id 2 μ := h4.mono_exponent (by norm_num)
  have h1 := hN (α := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin m)) m (fun _ ↦ n + 1) (fun _ ↦ μ) (fun
    _ ↦ id) (fun _ ↦ h4) (fun _ ↦ hmean) b δ (eigenvalue_nonneg_of_memLp h2 heig) hpos
    (fun k l ↦ by simpa [Fin.sum_univ_one] using integral_inner_eigenbasis_mul_eq h2 hmean heig k l)
    (fun _ k ↦ hmom4 k) (fun _ ↦ hn.trans (Nat.le_succ n))
  dsimp only at h1; let Uq₁ : (Fin 1 → Fin (n + 1) → EuclideanSpace ℝ (Fin m)) → ℝ := fun Y ↦ ∑ k
    : Fin m with k.1 < q, normalizedWeights δ k * ((∑ r : Fin 1, (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ j :
    Fin (n + 1), stdPrincipalComp b δ k (id (Y r j))) ^ 2 - 1)
  have hUq₁_eq : Uq₁ = Uq ∘ Function.eval (0 : Fin 1) := funext fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_one, Nat.cast_add, Nat.cast_one]; rfl
  have hmap_eq : (Measure.pi fun _ : Fin 1 ↦ P).map Uq₁ = P.map Uq := by
    rw [hUq₁_eq, ← Measure.map_map (g := Uq) (by dsimp only [Uq]; fun_prop) (measurable_pi_apply
      (0 : Fin 1)), (measurePreserving_eval (fun _ : Fin 1 ↦ P) (0 : Fin 1)).map_eq]
  change ‖charFun ((Measure.pi fun _ : Fin 1 ↦ P).map Uq₁) t - charFun ((Measure.pi fun _ : Fin m
    ↦ TauCeti.Probability.chiSquaredMeasure 1).map Wq) t‖ < ε at h1; rwa [hmap_eq] at h1

end FiniteProjectionCLT

section NonVacuity

private example : ∃ N : ℕ, ∀ n ≥ N,
    let δ : Fin 1 → ℝ := fun _ ↦ 1; let b := EuclideanSpace.basisFun (Fin 1) ℝ
    let μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal δ)
    let Uq : (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) → ℝ := fun z ↦ ∑ k : Fin 1 with k.1 < 1,
      normalizedWeights δ k * (((√((n : ℝ) + 1))⁻¹ * ∑ i, stdPrincipalComp b δ k (z i)) ^ 2 - 1)
    let Wq : (Fin 1 → ℝ) → ℝ := fun W ↦ ∑ k : Fin 1 with k.1 < 1, normalizedWeights δ k * (W k - 1)
    ‖charFun ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map Uq) 1 - charFun ((Measure.pi fun _ : Fin 1 ↦
      TauCeti.Probability.chiSquaredMeasure 1).map Wq) 1‖ < (1 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_uniform_finiteProj_charFun_lt (q := 1) (M := 3) 1 1 zero_lt_one
  refine ⟨N, fun n hn ↦ ?_⟩; let δ : Fin 1 → ℝ := fun _ ↦ 1
  let b := EuclideanSpace.basisFun (Fin 1) ℝ; let μ := multivariateGaussian 0 (Matrix.diagonal δ)
  have hpsd : (Matrix.diagonal δ).PosSemidef := Matrix.PosSemidef.diagonal fun _ ↦ zero_le_one
  refine hN 1 n μ (IsGaussian.memLp_id μ 4 (by simp)) integral_id_multivariateGaussian b δ
    (fun k ↦ by rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd]; ext j
                simp [b, δ, EuclideanSpace.single, PiLp.single_apply]) (by simp [δ]) (fun k ↦ ?_) hn
  obtain rfl : k = 0 := Subsingleton.elim k 0
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hpsd (i := (0 : Fin 1))
  simp_rw [show ∀ z : EuclideanSpace ℝ (Fin 1), ⟪z, b 0⟫ = z 0 from fun _ ↦ by
    simp [b, PiLp.inner_apply]]
  rw [← integral_map (φ := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (f := fun x : ℝ ↦ x ^ 4)
    hmp.measurable.aemeasurable (by fun_prop), hmp.map_eq]
  simpa [δ] using (TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1).le

end NonVacuity

end Papers.arxiv_2403_16328

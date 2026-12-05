module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.AbsMax

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Section 3 Key Lemmas (Schwarz-Pick Coefficient Bound, Rotating Equivalence, Log Inequalities)

This module proves the four foundational lemmas from Section 3 of Liu and Xu
(`main.tex`, lines 680–721):

1. **Lemma E** (`Papers.arxiv_2404_07666.norm_taylorCoeff_le_one_sub_sq_of_norm_le`):
   coefficient bound `|a_n| ≤ 1 - |a_0|^2` for holomorphic maps on `Metric.ball 0 1` bounded by `1`.
2. **Lemma F** (`Papers.arxiv_2404_07666.injOn_and_ball_subset_image_add_conj_iff`):
   equivalence between uniform univalence and disk covering of the rotating holomorphic family
   `h + μ g` (`‖μ‖ = 1`) and of the rotating harmonic family `h + μ conj g` (`‖μ‖ = 1`) on
   `Metric.ball 0 ρ` (`0 < ρ ≤ 1`).
3. **Lemma G** (`Papers.arxiv_2404_07666.log_gt_half_sub_inv`): the logarithmic inequality
   `ln x > (x - 1/x)/2` for `0 < x < 1`.
4. **Lemma H** (`Papers.arxiv_2404_07666.one_add_mul_log_div_lt`): the logarithmic inequality
   `1 + x ln (x / (1 + x)) < 1 / (2 (x + 1/2))` for `1 ≤ x`.

## Main declarations

* `Papers.arxiv_2404_07666.norm_taylorCoeff_le_one_sub_sq_of_norm_le`: Lemma E
  (`|a_n| ≤ 1 - |a_0|^2`).
* `Papers.arxiv_2404_07666.norm_taylorCoeff_le_sub_sq_div_of_norm_le`: scaled Lemma E
  (`|a_n| ≤ M - |a_0|^2 / M`).
* `Papers.arxiv_2404_07666.injOn_and_ball_subset_image_add_conj_iff`: Lemma F on
  `Metric.ball 0 ρ` for `0 < ρ ≤ 1`.
* `Papers.arxiv_2404_07666.log_gt_half_sub_inv`,
  `Papers.arxiv_2404_07666.one_add_mul_log_div_lt`: Lemmas G and H.

## Source correspondence

Corresponds to `main.tex`, Section 3:

* Lemma E (lines 685–687): `norm_taylorCoeff_le_one_sub_sq_of_norm_le`.
* Lemma F (lines 690–692): `injOn_and_ball_subset_image_add_conj_iff`.
* Lemma G (lines 695–697): `log_gt_half_sub_inv`.
* Lemma H (lines 701–720): `one_add_mul_log_div_lt`.

## Formalization Notes

None. In Lemma F (`line 690`), the domain disk `ball 0 ρ` lies inside the domain of holomorphy
`ball 0 1`, so `0 < ρ ≤ 1` is explicit in `injOn_and_ball_subset_image_add_conj_iff`.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Lemma E: Holomorphic unit-bounded coefficient estimate -/

section LemmaE

private noncomputable def dslopeIterK : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | k + 1, f => dslope (dslopeIterK k f) 0

private lemma differentiableOn_dslopeIterK {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (k : ℕ) : DifferentiableOn ℂ (dslopeIterK k f) (ball 0 1) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr ih

private lemma eq_sum_add_pow_mul_dslopeIterK (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    f z = (∑ j ∈ Finset.range k, dslopeIterK j f 0 * z ^ j) + z ^ k * dslopeIterK k f z := by
  induction k with
  | zero => simp [dslopeIterK]
  | succ k ih =>
    have hstep : dslopeIterK k f z = dslopeIterK k f 0 + z * dslopeIterK (k + 1) f z := by
      have hsub := sub_smul_dslope (dslopeIterK k f) 0 z
      simp only [sub_zero, smul_eq_mul] at hsub
      exact eq_add_of_sub_eq' hsub.symm
    rw [ih, hstep, Finset.sum_range_succ]
    ring

private lemma iteratedDeriv_pow_mul_zeroK {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (m k : ℕ) :
    iteratedDeriv m (fun z ↦ z ^ k * h z) 0 = if m = k then (k.factorial : ℂ) * h 0 else
      if m < k then 0 else iteratedDeriv m (fun z ↦ z ^ k * h z) 0 := by
  have hh_smooth : ContDiffAt ℂ m h 0 :=
    ((hh.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
  have hpow_smooth : ContDiffAt ℂ m (fun z : ℂ ↦ z ^ k) 0 := contDiffAt_id.pow k
  split_ifs with hmk hlt
  · subst hmk
    rw [iteratedDeriv_fun_mul hpow_smooth hh_smooth, Finset.sum_eq_single m]
    · rw [iteratedDeriv_fun_pow_zero]
      simp
    · intro i _ him
      rw [iteratedDeriv_fun_pow_zero]
      simp [him]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  · rw [iteratedDeriv_fun_mul hpow_smooth hh_smooth]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ne : i ≠ k := by rw [Finset.mem_range] at hi; omega
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi_ne]
  · rfl

private lemma iteratedDeriv_sum_const_mul_pow_zeroK (c : ℕ → ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ ∑ j ∈ Finset.range k, c j * z ^ j) 0 = 0 := by
  have hterm : ∀ j ∈ Finset.range k, ContDiffAt ℂ k (fun z : ℂ ↦ c j * z ^ j) 0 := fun j _ ↦
    contDiffAt_const.mul (contDiffAt_id.pow j)
  rw [iteratedDeriv_fun_sum hterm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hkj : k ≠ j := by rw [Finset.mem_range] at hj; omega
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp [hkj]

private lemma dslopeIterK_zero_eq_taylorCoeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (k : ℕ) : dslopeIterK k f 0 = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  have hdecomp : f = fun z ↦ (∑ j ∈ Finset.range k, dslopeIterK j f 0 * z ^ j) +
      z ^ k * dslopeIterK k f z := funext (eq_sum_add_pow_mul_dslopeIterK f k)
  have h1 : ContDiffAt ℂ k (fun z : ℂ ↦ ∑ j ∈ Finset.range k, dslopeIterK j f 0 * z ^ j) 0 :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (contDiffAt_id.pow j)
  have h2 : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ k * dslopeIterK k f z) 0 :=
    (contDiffAt_id.pow k).mul
      ((((differentiableOn_dslopeIterK hf k).analyticOnNhd isOpen_ball) 0
        (mem_ball_self one_pos)).contDiffAt)
  have hder : iteratedDeriv k f 0 = (k.factorial : ℂ) * dslopeIterK k f 0 := by
    conv_lhs => rw [hdecomp]
    rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_sum_const_mul_pow_zeroK, zero_add]
    simpa using iteratedDeriv_pow_mul_zeroK (differentiableOn_dslopeIterK hf k) k k
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hder, mul_div_cancel_left₀ _ hk]

private lemma norm_pow_exp_two_pi_I_divK (n j : ℕ) :
    ‖exp (2 * Real.pi * I / n) ^ j‖ = 1 := by
  have h1 : 2 * Real.pi * I / (n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_pow, h1, norm_exp_ofReal_mul_I, one_pow]

private lemma sum_pow_exp_two_pi_I_divK {n k : ℕ} (hk : k < n) :
    ∑ j ∈ Finset.range n, (exp (2 * Real.pi * I / n) ^ k) ^ j = if k = 0 then (n : ℂ) else 0 := by
  split_ifs with hk0
  · subst hk0; simp
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set ω := exp (2 * Real.pi * I / n)
    have hωn : (ω ^ k) ^ n = 1 := by
      rw [← pow_mul, mul_comm k n, pow_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hnc,
        exp_two_pi_mul_I, one_pow]
    have hωk : ω ^ k ≠ 1 := by
      rw [← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have hI : 2 * Real.pi * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have h_eq : (k : ℂ) / n = m := by
        apply mul_right_cancel₀ hI
        calc (k : ℂ) / n * (2 * Real.pi * I) = ↑k * (2 * Real.pi * I / ↑n) := by ring
          _ = ↑m * (2 * Real.pi * I) := hm
      have h_re : (k : ℝ) / n = m := by simpa [div_ofReal] using congrArg re h_eq
      have hm0 : (0 : ℝ) < m := by rw [← h_re]; positivity
      have hm1 : (m : ℝ) < 1 := by rw [← h_re, div_lt_one hn_pos]; exact_mod_cast hk
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      have : m < (1 : ℤ) := by exact_mod_cast hm1
      omega
    rw [geom_sum_eq hωk, hωn, sub_self, zero_div]

private lemma rootOfUnityAvg_eq_const_add_pow_mulK {g R : ℂ → ℂ} {c : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ w, g w = ∑ k ∈ Finset.range n, c k * w ^ k + w ^ n * R w) (z : ℂ) :
    let ω := exp (2 * Real.pi * I / n)
    (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, g (ω ^ j * z) =
      c 0 + z ^ n * ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, R (ω ^ j * z)) := by
  intro ω
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωn : ω ^ n = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hnc, exp_two_pi_mul_I]
  have h_sum_g : ∑ j ∈ Finset.range n, g (ω ^ j * z) =
      ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range n, c k * (ω ^ j * z) ^ k) +
        z ^ n * ∑ j ∈ Finset.range n, R (ω ^ j * z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg _, mul_pow, ← pow_mul, mul_comm j n, pow_mul, hωn, one_pow, one_mul]
  have h_poly : ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range n, c k * (ω ^ j * z) ^ k) =
      (n : ℂ) * c 0 := by
    rw [Finset.sum_comm]
    have h_congr : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, c k * (ω ^ j * z) ^ k =
        ∑ k ∈ Finset.range n, c k * z ^ k * if k = 0 then (n : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← sum_pow_exp_two_pi_I_divK (Finset.mem_range.mp hk), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm j k, pow_mul]; ring
    rw [h_congr, Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro k _ hk0; simp [hk0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hn))
  rw [h_sum_g, h_poly, mul_add, inv_mul_cancel_left₀ hnc, ← mul_assoc, mul_comm (n : ℂ)⁻¹,
    mul_assoc]

private lemma norm_zero_le_one_of_norm_pow_mul_le_oneK {Ψ : ℂ → ℂ} {n : ℕ}
    (hΨ : DifferentiableOn ℂ Ψ (ball 0 1)) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ n * Ψ z‖ ≤ 1) :
    ‖Ψ 0‖ ≤ 1 := by
  suffices ∀ r ∈ Ioo (0 : ℝ) 1, ‖Ψ 0‖ ≤ 1 / r ^ n by
    have h_tend : Tendsto (fun r : ℝ ↦ 1 / r ^ n) (𝓝[<] 1) (𝓝 (1 / 1 ^ n)) :=
      ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    rw [one_pow, div_one] at h_tend
    exact ge_of_tendsto h_tend (eventually_nhdsWithin_iff.mpr
      ((eventually_gt_nhds zero_lt_one).mono fun r hr1 hr2 ↦ this r ⟨hr1, hr2⟩))
  intro r ⟨hr0, hr1⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hΨ.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl) (fun w hw ↦ ?_)
    (subset_closure (mem_ball_self hr0))
  have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; exact hr1
  rw [le_div_iff₀ (pow_pos hr0 n), mul_comm, ← hw_norm, ← norm_pow, ← norm_mul]
  exact h w hw_ball

private lemma one_sub_conj_mul_ne_zeroK {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have h1 : ‖conj a * z‖ = 1 := by
    rw [sub_eq_zero] at h0
    simp [← h0]
  rw [norm_mul, RCLike.norm_conj] at h1
  exact h.ne h1

private lemma norm_mobius_le_oneK {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖a‖ * ‖z‖ < 1) : ‖(z - a) / (1 - conj a * z)‖ ≤ 1 := by
  have hden : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr (one_sub_conj_mul_ne_zeroK h)
  have hid : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
      one_re, one_im]
    ring
  have hnn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  rw [norm_div, div_le_one hden]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Lemma E**: if `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` with `‖f z‖ ≤ 1` for all
`z ∈ Metric.ball 0 1`, then for every `n ≥ 1`, `‖iteratedDeriv n f 0 / n !‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem norm_taylorCoeff_le_one_sub_sq_of_norm_le {f : ℂ → ℂ} {n : ℕ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hf0_le : ‖f 0‖ ≤ 1 := h1 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le hf0_le with hf0_eq | hf0_lt
  · have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := fun w hw ↦ by
      simp only [Function.comp_apply, hf0_eq]; exact h1 w hw
    have hconst := eq_const_of_exists_max hf (mem_ball_self one_pos) hmax
    have hder : iteratedDeriv n f 0 = 0 := by
      have h_ev := hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [h_ev.iteratedDeriv_eq n]
      change iteratedDeriv n (fun _ ↦ f 0) 0 = 0
      rw [iteratedDeriv_const]
      simp [show n ≠ 0 by omega]
    rw [hder, zero_div, norm_zero, hf0_eq, one_pow, sub_self]
  · set R : ℂ → ℂ := dslopeIterK n f
    have hR_diff : DifferentiableOn ℂ R (ball 0 1) := differentiableOn_dslopeIterK hf n
    have hR0 : R 0 = iteratedDeriv n f 0 / (n.factorial : ℂ) := dslopeIterK_zero_eq_taylorCoeff hf n
    let ω := exp (2 * Real.pi * I / n)
    let G : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ω ^ j * z)
    let H : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, R (ω ^ j * z)
    have h_rot : ∀ j, MapsTo (fun z ↦ ω ^ j * z) (ball 0 1) (ball 0 1) := fun j z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow_exp_two_pi_I_divK, one_mul]
      exact mem_ball_zero_iff.mp hz
    have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
      (DifferentiableOn.fun_sum fun j _ ↦
        hf.comp (differentiableOn_id.const_mul _) (h_rot j)).const_mul (n : ℂ)⁻¹
    have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
      (DifferentiableOn.fun_sum fun j _ ↦
        hR_diff.comp (differentiableOn_id.const_mul _) (h_rot j)).const_mul (n : ℂ)⁻¹
    have hGH : ∀ z ∈ ball (0 : ℂ) 1, G z = f 0 + z ^ n * H z := fun z _ ↦ by
      simpa [G, H, ω, dslopeIterK] using
        rootOfUnityAvg_eq_const_add_pow_mulK hn (eq_sum_add_pow_mul_dslopeIterK f n) z
    have hG_le : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h_sum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦ h1 _ (h_rot j hz)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h_sum_le
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn_pos, mul_one]
      exact (norm_sum_le _ _).trans h_sum_le
    have hH0 : H 0 = R 0 := by
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [H, inv_mul_cancel_left₀ hnc]
    let c₀ := f 0
    let Ψ : ℂ → ℂ := fun z ↦ H z / (1 - conj c₀ * G z)
    have h_den : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj c₀ * G z ≠ 0 := fun z hz ↦
      one_sub_conj_mul_ne_zeroK
        (by nlinarith [norm_nonneg c₀, norm_nonneg (G z), hG_le z hz])
    have hΨ_diff : DifferentiableOn ℂ Ψ (ball 0 1) :=
      hH_diff.div ((differentiableOn_const 1).sub (hG_diff.const_mul _)) h_den
    have hΨ_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ n * Ψ z‖ ≤ 1 := fun z hz ↦ by
      have h_eq : z ^ n * Ψ z = (G z - c₀) / (1 - conj c₀ * G z) := by
        dsimp only [Ψ, c₀]
        rw [hGH z hz]
        ring
      rw [h_eq]
      exact norm_mobius_le_oneK hf0_lt.le (hG_le z hz)
        (by nlinarith [norm_nonneg c₀, norm_nonneg (G z), hG_le z hz])
    have hΨ0 := norm_zero_le_one_of_norm_pow_mul_le_oneK hΨ_diff hΨ_bound
    have hG0 : G 0 = c₀ := by
      rw [hGH 0 (mem_ball_self one_pos), zero_pow (by omega), zero_mul, add_zero]
    have h_den0 : 1 - conj c₀ * G 0 = ((1 - ‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [hG0, conj_mul']
      push_cast
      ring
    have h_pos : 0 < 1 - ‖c₀‖ ^ 2 := by nlinarith [norm_nonneg c₀]
    have hΨ0_eq : ‖Ψ 0‖ = ‖H 0‖ / (1 - ‖c₀‖ ^ 2) := by
      dsimp only [Ψ]
      rw [h_den0, norm_div, Complex.norm_real, Real.norm_of_nonneg h_pos.le]
    rw [hΨ0_eq, div_le_one h_pos] at hΨ0
    rwa [← hR0, ← hH0]

/-- Corollary of Lemma E for bounded analytic maps `‖f z‖ ≤ M` (`0 < M`):
`‖iteratedDeriv n f 0 / n !‖ ≤ M - ‖f 0‖ ^ 2 / M` for `1 ≤ n`. -/
theorem norm_taylorCoeff_le_sub_sq_div_of_norm_le {f : ℂ → ℂ} {M : ℝ} {n : ℕ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hM : 0 < M)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ M - ‖f 0‖ ^ 2 / M := by
  have h1 := norm_taylorCoeff_le_one_sub_sq_of_norm_le (hf.div_const (M : ℂ)) (fun z hz ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    exact hbound z hz) hn
  rw [iteratedDeriv_div_const, div_div, mul_comm (M : ℂ) (n.factorial : ℂ), ← div_div,
    norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 hM.le
  have h_lhs : M * (‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ / M) =
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ := mul_div_cancel₀ _ hM.ne'
  have h_rhs : M * (1 - (‖f 0‖ / M) ^ 2) = M - ‖f 0‖ ^ 2 / M := by
    field_simp [hM.ne']
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le] at hmul
  rw [← norm_div] at hmul
  rwa [h_lhs, h_rhs] at hmul

end LemmaE

/-! ### Lemma F: Univalence and covering equivalence for `h + μ g` and `h + μ conj g` -/

section LemmaF

private lemma exists_unit_mul_eq_mul_conj (μ w : ℂ) (hμ : ‖μ‖ = 1) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ν * w = μ * conj w := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  · refine ⟨μ * conj w / w, ?_, div_mul_cancel₀ _ hw⟩
    rw [norm_div, norm_mul, hμ, one_mul, norm_conj, div_self (norm_ne_zero_iff.mpr hw)]

private lemma injOn_add_conj_of_forall_injOn_add {h g : ℂ → ℂ} {S : Set ℂ}
    (H : ∀ ν : ℂ, ‖ν‖ = 1 → Set.InjOn (fun z ↦ h z + ν * g z) S) :
    ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) S := by
  intro μ hμ z₁ hz₁ z₂ hz₂ heq
  dsimp only at heq
  obtain ⟨ν, hν, hrel⟩ := exists_unit_mul_eq_mul_conj μ (g z₁ - g z₂) hμ
  apply H ν hν hz₁ hz₂
  have hsub : h z₁ - h z₂ = -(μ * conj (g z₁ - g z₂)) := by
    rw [map_sub, mul_sub]
    linear_combination heq
  rw [mul_sub] at hrel
  dsimp only
  linear_combination hsub + hrel

private lemma injOn_add_of_forall_injOn_add_conj {h g : ℂ → ℂ} {S : Set ℂ}
    (H : ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) S) :
    ∀ ν : ℂ, ‖ν‖ = 1 → Set.InjOn (fun z ↦ h z + ν * g z) S := by
  intro ν hν z₁ hz₁ z₂ hz₂ heq
  dsimp only at heq
  obtain ⟨μ, hμ, hrel⟩ := exists_unit_mul_eq_mul_conj ν (conj (g z₁ - g z₂)) hν
  rw [conj_conj] at hrel
  apply H μ hμ hz₁ hz₂
  have hsub : h z₁ - h z₂ = -(ν * (g z₁ - g z₂)) := by
    rw [mul_sub]
    linear_combination heq
  rw [map_sub, mul_sub] at hrel
  dsimp only
  linear_combination hsub + hrel

private lemma not_mem_image_ball_of_mem_sphere_of_injOn {F : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hcont : ContinuousOn F (closedBall 0 ρ)) (hinj : Set.InjOn F (ball 0 ρ))
    {z_star : ℂ} (hzs : z_star ∈ sphere (0 : ℂ) ρ) :
    F z_star ∉ F '' ball (0 : ℂ) ρ := by
  rintro ⟨z₀, hz₀, hEq⟩
  have hz₀_lt : ‖z₀‖ < ρ := mem_ball_zero_iff.mp hz₀
  have hzs_norm : ‖z_star‖ = ρ := mem_sphere_zero_iff_norm.mp hzs
  have hdist_pos : 0 < dist z₀ z_star := by
    rw [dist_eq_norm]
    have htri : ρ - ‖z₀‖ ≤ ‖z₀ - z_star‖ := by
      have := norm_sub_norm_le z_star z₀
      rw [hzs_norm, norm_sub_rev] at this
      exact this
    linarith
  set δ := min ((ρ - ‖z₀‖) / 2) (dist z₀ z_star / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hz₀_lt)) (half_pos hdist_pos)
  have hδ_ball : ball z₀ δ ⊆ ball (0 : ℂ) ρ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have : δ ≤ (ρ - ‖z₀‖) / 2 := min_le_left _ _
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < δ + ‖z₀‖ := by linarith
      _ < ρ := by linarith
  have hopen : IsOpen (F '' ball z₀ δ) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hcont.mono (hδ_ball.trans ball_subset_closedBall)) (hinj.mono hδ_ball) rfl
  have hFz_mem : F z_star ∈ F '' ball z₀ δ := ⟨z₀, mem_ball_self hδ_pos, hEq⟩
  have hnhds : F '' ball z₀ δ ∈ 𝓝 (F z_star) := hopen.mem_nhds hFz_mem
  have hcont_at : ContinuousWithinAt F (closedBall 0 ρ) z_star :=
    hcont z_star (sphere_subset_closedBall hzs)
  have hev_img : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) ρ] z_star, F z ∈ F '' ball z₀ δ :=
    hcont_at hnhds
  have hlt_ball : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) ρ] z_star,
      dist z z_star < dist z₀ z_star / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z_star (half_pos hdist_pos))
  obtain ⟨η, hη_pos, hη⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (hev_img.and hlt_ball)
  set t : ℝ := max (1 / 2) (1 - η / (2 * ρ))
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith [div_pos hη_pos (mul_pos two_pos hρ)])
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set z₁ : ℂ := (t : ℂ) * z_star
  have hz₁_ball : z₁ ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hzs_norm]
    exact mul_lt_of_lt_one_left hρ ht_lt1
  have hz₁_dist : z₁ ∈ ball z_star η := by
    rw [mem_ball, dist_eq_norm,
      show z₁ - z_star = (((t - 1 : ℝ) : ℂ)) * z_star by dsimp [z₁]; push_cast; ring,
      norm_mul, Complex.norm_real, hzs_norm, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht_lt1),
      neg_sub]
    have h1 : 1 - t ≤ η / (2 * ρ) := by
      have : 1 - η / (2 * ρ) ≤ t := le_max_right _ _
      linarith
    calc (1 - t) * ρ ≤ (η / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
      _ = η / 2 := by field_simp [hρ.ne']
      _ < η := half_lt_self hη_pos
  obtain ⟨⟨z₂, hz₂_ball, hFz₂⟩, _⟩ := hη ⟨hz₁_dist, ball_subset_closedBall hz₁_ball⟩
  have hz₂_ne : z₁ ≠ z₂ := by
    intro h_eq
    subst h_eq
    rw [mem_ball] at hz₂_ball
    have htri := dist_triangle_left z₀ z_star z₁
    have hle_d : δ ≤ dist z₀ z_star / 2 := min_le_right _ _
    linarith
  exact hz₂_ne (hinj hz₁_ball (hδ_ball hz₂_ball) hFz₂.symm)

private lemma ball_subset_image_of_sphere_transfer {F₀ : ℂ → ℂ} {ρ σ : ℝ}
    (hρ0 : 0 < ρ) (hF₀_cont : ContinuousOn F₀ (closedBall 0 ρ))
    (hF₀_inj : Set.InjOn F₀ (ball 0 ρ)) (hF₀_0 : F₀ 0 = 0)
    (h_transfer : ∀ z_star ∈ sphere (0 : ℂ) ρ,
      ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 ρ) ∧ Set.InjOn G (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ G '' ball 0 ρ ∧ G z_star = F₀ z_star) :
    ball (0 : ℂ) σ ⊆ F₀ '' ball 0 ρ := by
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨w₀, hw₀_ball, hw₀_nmem⟩ := hnot
  let V : Set ℂ := F₀ '' ball (0 : ℂ) ρ
  have hV_open : IsOpen V :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hF₀_cont.mono ball_subset_closedBall) hF₀_inj rfl
  have h0V : (0 : ℂ) ∈ V := ⟨0, mem_ball_self hρ0, hF₀_0⟩
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (t : ℂ) * w₀ ∈ V}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h0V⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t_star := sSup S
  have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0V⟩,
      csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  set w_star : ℂ := (t_star : ℂ) * w₀
  have hw_star_ball : w_star ∈ ball (0 : ℂ) σ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_star_Icc.1]
    exact (mul_le_of_le_one_left (norm_nonneg w₀) ht_star_Icc.2).trans_lt
      (mem_ball_zero_iff.mp hw₀_ball)
  have hw_star_cl : w_star ∈ closure V := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ := min (ε / (‖w₀‖ + 1)) (1 : ℝ)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith [norm_nonneg w₀])) one_pos
    obtain ⟨t, htS, _⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self t_star hδ_pos)
    refine ⟨(t : ℂ) * w₀, htS.2, ?_⟩
    rw [dist_eq_norm, show w_star - (t : ℂ) * w₀ = (((t_star - t : ℝ) : ℂ)) * w₀ by
      dsimp [w_star]; push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hS_bdd htS))]
    have ht_diff : t_star - t < ε / (‖w₀‖ + 1) := lt_of_lt_of_le (by linarith) (min_le_left _ _)
    calc (t_star - t) * ‖w₀‖ ≤ (t_star - t) * (‖w₀‖ + 1) := mul_le_mul_of_nonneg_left
          (by linarith) (sub_nonneg.mpr (le_csSup hS_bdd htS))
      _ < (ε / (‖w₀‖ + 1)) * (‖w₀‖ + 1) := mul_lt_mul_of_pos_right ht_diff
          (by linarith [norm_nonneg w₀])
      _ = ε := div_mul_cancel₀ _ (by linarith [norm_nonneg w₀])
  have hw_star_nV : w_star ∉ V := by
    intro hwV
    by_cases ht1 : t_star = 1
    · dsimp [w_star] at hwV; rw [ht1, ofReal_one, one_mul] at hwV
      exact hw₀_nmem hwV
    · have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_star_Icc.2 ht1
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open w_star hwV
      set δ := min ((1 - t_star) / 2) (r / (2 * (‖w₀‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr ht_lt1))
        (div_pos hr_pos (by positivity))
      set t' := t_star + δ
      have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht_star_Icc.1],
          by linarith [min_le_left ((1 - t_star) / 2) (r / (2 * (‖w₀‖ + 1)))]⟩
      have ht'_V : (t' : ℂ) * w₀ ∈ V := by
        apply hr_ball
        rw [mem_ball, dist_eq_norm, show (t' : ℂ) * w₀ - w_star = ((δ : ℝ) : ℂ) * w₀ by
          dsimp [t', w_star]; push_cast; ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le]
        have hδ2 : δ ≤ r / (2 * (‖w₀‖ + 1)) := min_le_right _ _
        calc δ * ‖w₀‖ ≤ (r / (2 * (‖w₀‖ + 1))) * (‖w₀‖ + 1) :=
              mul_le_mul hδ2 (by linarith) (norm_nonneg w₀) (by positivity)
          _ = r / 2 := by field_simp [show ‖w₀‖ + 1 ≠ 0 by positivity]
          _ < r := half_lt_self hr_pos
      linarith [le_csSup hS_bdd ⟨ht'_Icc, ht'_V⟩]
  have hcl_sub : closure V ⊆ F₀ '' closedBall 0 ρ :=
    ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
      hF₀_cont).isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)
  obtain ⟨z_star, hz_star_cb, hz_star_eq⟩ := hcl_sub hw_star_cl
  have hz_star_sp : z_star ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.mp hz_star_cb) ?_
    by_contra hlt
    push Not at hlt
    exact hw_star_nV ⟨z_star, mem_ball_zero_iff.mpr hlt, hz_star_eq⟩
  obtain ⟨G, hG_cont, hG_inj, hG_cov, hGz⟩ := h_transfer z_star hz_star_sp
  have h_nmem := not_mem_image_ball_of_mem_sphere_of_injOn hρ0 hG_cont hG_inj hz_star_sp
  exact h_nmem (hG_cov (hGz ▸ hz_star_eq ▸ hw_star_ball))

private lemma ball_subset_image_of_lt_one {h g : ℂ → ℂ} {ρ σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 0) (hg0 : g 0 = 0)
    (H : ∀ ν : ℂ, ‖ν‖ = 1 →
      Set.InjOn (fun z ↦ h z + ν * g z) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + ν * g z) '' ball 0 ρ) :
    ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 ρ := by
  have hinj_F := injOn_add_conj_of_forall_injOn_add (fun ν hν ↦ (H ν hν).1)
  intro μ hμ
  refine ⟨hinj_F μ hμ, ball_subset_image_of_sphere_transfer hρ0
    ((hh.continuousOn.add (continuousOn_const.mul
      (continuous_conj.comp_continuousOn hg.continuousOn))).mono (closedBall_subset_ball hρ1))
    (hinj_F μ hμ) (by simp [hh0, hg0]) fun z_star _ ↦ ?_⟩
  obtain ⟨ν, hν, hrel⟩ := exists_unit_mul_eq_mul_conj μ (g z_star) hμ
  exact ⟨fun z ↦ h z + ν * g z,
    (hh.continuousOn.add (continuousOn_const.mul hg.continuousOn)).mono
      (closedBall_subset_ball hρ1),
    (H ν hν).1, (H ν hν).2, by dsimp only; rw [hrel]⟩

private lemma ball_subset_image_holomorphic_of_lt_one {h g : ℂ → ℂ} {ρ σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 0) (hg0 : g 0 = 0)
    (H : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 ρ) :
    ∀ ν : ℂ, ‖ν‖ = 1 →
      Set.InjOn (fun z ↦ h z + ν * g z) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + ν * g z) '' ball 0 ρ := by
  have hinj_G := injOn_add_of_forall_injOn_add_conj (fun μ hμ ↦ (H μ hμ).1)
  intro ν hν
  refine ⟨hinj_G ν hν, ball_subset_image_of_sphere_transfer hρ0
    ((hh.continuousOn.add (continuousOn_const.mul hg.continuousOn)).mono
      (closedBall_subset_ball hρ1))
    (hinj_G ν hν) (by simp [hh0, hg0]) fun z_star _ ↦ ?_⟩
  obtain ⟨μ, hμ, hrel⟩ := exists_unit_mul_eq_mul_conj ν (conj (g z_star)) hν
  rw [conj_conj] at hrel
  exact ⟨fun z ↦ h z + μ * conj (g z),
    (hh.continuousOn.add (continuousOn_const.mul
      (continuous_conj.comp_continuousOn hg.continuousOn))).mono (closedBall_subset_ball hρ1),
    (H μ hμ).1, (H μ hμ).2, by dsimp only; rw [hrel]⟩

private lemma exists_radius_lt_one_covering_of_unitBall {h g : ℂ → ℂ} {σ : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (H : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball 0 1) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 1) :
    ∀ s ∈ Ioo (0 : ℝ) σ, ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ μ : ℂ, ‖μ‖ = 1 → ball (0 : ℂ) s ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 r := by
  intro s ⟨hs0, hsσ⟩
  have hloc : ∀ p : Circle × closedBall (0 : ℂ) s,
      ∃ (r : ℝ) (U : Set Circle) (W : Set ℂ),
        r ∈ Ioo (0 : ℝ) 1 ∧ IsOpen U ∧ IsOpen W ∧ p.1 ∈ U ∧ (p.2 : ℂ) ∈ W ∧
        ∀ μ ∈ U, ∀ w ∈ W, w ∈ (fun z ↦ h z + (μ : ℂ) * conj (g z)) '' ball 0 r := by
    rintro ⟨μ₀, w₀, hw₀⟩
    have hw₀_σ : w₀ ∈ ball (0 : ℂ) σ := closedBall_subset_ball hsσ hw₀
    obtain ⟨z₀, hz₀_ball, hz₀_eq⟩ := (H (μ₀ : ℂ) (Circle.norm_coe μ₀)).2 hw₀_σ
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
    set ε := (1 - ‖z₀‖) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr hz₀_lt)
    have hcb_sub : closedBall z₀ ε ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ε + ‖z₀‖ := by linarith
        _ < 1 := by dsimp [ε]; linarith
    set F₀ : ℂ → ℂ := fun z ↦ h z + (μ₀ : ℂ) * conj (g z)
    have hF₀_cont : ContinuousOn F₀ (closedBall z₀ ε) :=
      (hh.continuousOn.add (continuousOn_const.mul
        (continuous_conj.comp_continuousOn hg.continuousOn))).mono hcb_sub
    have hsp_ne : (sphere z₀ ε).Nonempty := ⟨z₀ + (ε : ℂ), by simp [abs_of_pos hε_pos]⟩
    have hnorm_cont : ContinuousOn (fun z : ℂ ↦ ‖F₀ z - w₀‖) (sphere z₀ ε) :=
      continuous_norm.comp_continuousOn
        ((hF₀_cont.mono sphere_subset_closedBall).sub continuousOn_const)
    obtain ⟨z_min, hz_min_sp, hz_min_is⟩ := (isCompact_sphere z₀ ε).exists_isMinOn hsp_ne hnorm_cont
    set δ := ‖F₀ z_min - w₀‖
    have hz_min_ball : z_min ∈ ball (0 : ℂ) 1 := hcb_sub (sphere_subset_closedBall hz_min_sp)
    have hz_min_ne : z_min ≠ z₀ := fun h_eq ↦ by
      rw [h_eq, mem_sphere, dist_self] at hz_min_sp; linarith
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h_eq ↦
      hz_min_ne ((H (μ₀ : ℂ) (Circle.norm_coe μ₀)).1 hz_min_ball hz₀_ball (h_eq.trans hz₀_eq.symm)))
    obtain ⟨zg_max, _, hzg_max⟩ := (isCompact_closedBall z₀ ε).exists_isMaxOn
      ⟨z₀, mem_closedBall_self hε_pos.le⟩
      (continuous_norm.comp_continuousOn (hg.continuousOn.mono hcb_sub))
    set M_g := ‖g zg_max‖ + 1
    have hMg_pos : 0 < M_g := by positivity
    set r := (1 + ‖z₀‖) / 2
    have hr_ioo : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [r]; linarith [norm_nonneg z₀], by dsimp [r]; linarith⟩
    have hball_sub_r : ball z₀ ε ⊆ ball (0 : ℂ) r := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < ε + ‖z₀‖ := by linarith
        _ = r := by dsimp [ε, r]; ring
    refine ⟨r, (fun μ : Circle ↦ dist (μ : ℂ) (μ₀ : ℂ)) ⁻¹' Iio (δ / (4 * M_g)),
      ball w₀ (δ / 4), hr_ioo, isOpen_Iio.preimage (continuous_subtype_val.dist continuous_const),
      isOpen_ball, by simpa using div_pos hδ_pos (by positivity), mem_ball_self (by positivity),
      fun μ hμ w hw ↦ ?_⟩
    set F : ℂ → ℂ := fun z ↦ h z + (μ : ℂ) * conj (g z)
    have hF_diff_cont : ContinuousOn F (closedBall z₀ ε) :=
      (hh.continuousOn.add (continuousOn_const.mul
        (continuous_conj.comp_continuousOn hg.continuousOn))).mono hcb_sub
    have hF_inj : Set.InjOn F (ball z₀ ε) :=
      (H (μ : ℂ) (Circle.norm_coe μ)).1.mono (hcb_sub.trans' ball_subset_closedBall)
    have hdiff_F : ∀ z ∈ closedBall z₀ ε, ‖F z - F₀ z‖ < δ / 4 := fun z hz ↦ by
      have hsub : F z - F₀ z = ((μ : ℂ) - (μ₀ : ℂ)) * conj (g z) := by dsimp [F, F₀]; ring
      rw [hsub, norm_mul, norm_conj]
      have hμ_lt : ‖(μ : ℂ) - (μ₀ : ℂ)‖ < δ / (4 * M_g) := by simpa [dist_eq_norm] using hμ
      have hgz_le : ‖g z‖ < M_g := lt_of_le_of_lt (hzg_max hz) (by dsimp [M_g]; linarith)
      calc ‖(μ : ℂ) - (μ₀ : ℂ)‖ * ‖g z‖ < (δ / (4 * M_g)) * M_g :=
            mul_lt_mul'' hμ_lt hgz_le (norm_nonneg _) (norm_nonneg _)
        _ = δ / 4 := by field_simp [hMg_pos.ne']
    have hsphere : ∀ z ∈ sphere z₀ ε, δ / 2 ≤ ‖F z - F z₀‖ := fun z hz ↦ by
      have h1 : δ ≤ ‖F₀ z - w₀‖ := hz_min_is hz
      have h2 : ‖F₀ z - F z‖ < δ / 4 := by
        rw [norm_sub_rev]; exact hdiff_F z (sphere_subset_closedBall hz)
      have h3 : ‖F z₀ - w₀‖ < δ / 4 := by
        simpa [hz₀_eq] using hdiff_F z₀ (mem_closedBall_self hε_pos.le)
      have h_tri : ‖F₀ z - w₀‖ ≤ ‖F₀ z - F z‖ + ‖F z - F z₀‖ + ‖F z₀ - w₀‖ :=
        calc ‖F₀ z - w₀‖ = ‖(F₀ z - F z) + (F z - F z₀) + (F z₀ - w₀)‖ := by ring_nf
          _ ≤ ‖(F₀ z - F z) + (F z - F z₀)‖ + ‖F z₀ - w₀‖ := norm_add_le _ _
          _ ≤ ‖F₀ z - F z‖ + ‖F z - F z₀‖ + ‖F z₀ - w₀‖ := by gcongr; exact norm_add_le _ _
      dsimp [δ] at h1 h2 h3 ⊢
      have h_sub : ‖F₀ z_min - w₀‖ - (‖F₀ z - F z‖ + ‖F z₀ - w₀‖) ≤ ‖F z - F z₀‖ :=
        sub_le_iff_le_add.mpr (h1.trans (by
          calc ‖F₀ z - w₀‖ ≤ ‖F₀ z - F z‖ + ‖F z - F z₀‖ + ‖F z₀ - w₀‖ := h_tri
            _ = ‖F z - F z₀‖ + (‖F₀ z - F z‖ + ‖F z₀ - w₀‖) := by ring))
      have h_sum : ‖F₀ z - F z‖ + ‖F z₀ - w₀‖ < ‖F₀ z_min - w₀‖ / 2 := by linarith
      have h_half : ‖F₀ z_min - w₀‖ / 2 < ‖F₀ z_min - w₀‖ - (‖F₀ z - F z‖ + ‖F z₀ - w₀‖) := by
        linarith
      exact (h_half.trans_le h_sub).le
    have hcov_loc := ball_subset_image_ball_of_continuousOn_of_injOn hε_pos hF_diff_cont
      hF_inj hsphere
    have hw_loc : w ∈ ball (F z₀) (δ / 2) := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have h3 : ‖F z₀ - w₀‖ < δ / 4 := by
        simpa [hz₀_eq] using hdiff_F z₀ (mem_closedBall_self hε_pos.le)
      calc ‖w - F z₀‖ = ‖(w - w₀) + (w₀ - F z₀)‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w₀ - F z₀‖ := norm_add_le _ _
        _ = ‖w - w₀‖ + ‖F z₀ - w₀‖ := by rw [norm_sub_rev w₀ (F z₀)]
        _ < δ / 4 + δ / 4 := add_lt_add hw h3
        _ = δ / 2 := by ring
    obtain ⟨z, hz_loc, rfl⟩ := hcov_loc hw_loc
    exact ⟨z, hball_sub_r hz_loc, rfl⟩
  choose r_p U_p W_p hr_p hU_p hW_p hμ_p hw_p hcov_p using hloc
  let cov (p : Circle × closedBall (0 : ℂ) s) : Set (Circle × closedBall (0 : ℂ) s) :=
    (Prod.fst ⁻¹' U_p p) ∩ ((fun q : Circle × closedBall (0 : ℂ) s ↦ (q.2 : ℂ)) ⁻¹' W_p p)
  have hcov_open : ∀ p, IsOpen (cov p) := fun p ↦
    ((hU_p p).preimage continuous_fst).inter
      ((hW_p p).preimage (continuous_subtype_val.comp continuous_snd))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover cov hcov_open fun x _ ↦
    mem_iUnion.mpr ⟨x, hμ_p x, hw_p x⟩
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := ht (mem_univ ((1 : Circle),
      (⟨0, mem_closedBall_self hs0.le⟩ : closedBall (0 : ℂ) s)))
    simp [hemp] at h0
  let R := max (1 / 2 : ℝ) (t.sup' ht_ne (fun p ↦ r_p p))
  refine ⟨R, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) ((Finset.sup'_lt_iff ht_ne).mpr fun p _ ↦ (hr_p p).2)⟩,
    fun μ hμ w hw ↦ ?_⟩
  have hmem := ht (mem_univ (⟨μ, mem_sphere_zero_iff_norm.mpr hμ⟩, ⟨w, ball_subset_closedBall hw⟩))
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨p, hp_t, hp_μ, hp_w⟩ := hmem
  obtain ⟨z, hz_rp, hFz⟩ := hcov_p p ⟨μ, mem_sphere_zero_iff_norm.mpr hμ⟩ hp_μ w hp_w
  exact ⟨z, ball_subset_ball
    ((Finset.le_sup' (fun q ↦ r_p q) hp_t).trans (le_max_right _ _)) hz_rp, hFz⟩

/-- **Lemma F**: for `0 < ρ ≤ 1`, `0 < σ`, and `h, g : ℂ → ℂ` holomorphic on `Metric.ball 0 1`
with `h 0 = 0` and `g 0 = 0`, the holomorphic family `z ↦ h z + μ * g z` is univalent on
`Metric.ball 0 ρ` and covers `Metric.ball 0 σ` for every unit complex number `μ` if and only if
the harmonic family `z ↦ h z + μ * conj (g z)` is univalent on `Metric.ball 0 ρ` and covers
`Metric.ball 0 σ` for every unit complex number `μ`. -/
theorem injOn_and_ball_subset_image_add_conj_iff {h g : ℂ → ℂ} {ρ σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ : 0 < σ)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 0) (hg0 : g 0 = 0) :
    (∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * g z) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + μ * g z) '' ball 0 ρ) ↔
    (∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball 0 ρ) ∧
        ball (0 : ℂ) σ ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 ρ) := by
  rcases hρ1.eq_or_lt with rfl | hρ_lt
  · constructor
    · intro H μ hμ
      refine ⟨injOn_add_conj_of_forall_injOn_add (fun ν hν ↦ (H ν hν).1) μ hμ, fun w hw ↦ ?_⟩
      have hw_norm : ‖w‖ < σ := mem_ball_zero_iff.mp hw
      set s := (‖w‖ + σ) / 2
      have hs0 : 0 < s := by dsimp [s]; linarith [norm_nonneg w]
      have hsσ : s < σ := by dsimp [s]; linarith
      set r := s / σ
      have hr0 : 0 < r := div_pos hs0 hσ
      have hr1 : r < 1 := (div_lt_one hσ).mpr hsσ
      have H_sub : ∀ ν : ℂ, ‖ν‖ = 1 →
          Set.InjOn (fun z ↦ h z + ν * g z) (ball 0 r) ∧
            ball (0 : ℂ) s ⊆ (fun z ↦ h z + ν * g z) '' ball 0 r := fun ν hν ↦ by
        refine ⟨(H ν hν).1.mono (ball_subset_ball hr1.le), fun u hu ↦ ?_⟩
        let fν : ℂ → ℂ := fun z ↦ h z + ν * g z
        have hfν_diff : DifferentiableOn ℂ fν (ball 0 1) := hh.add (hg.const_mul ν)
        have hfν0 : fν 0 = 0 := by simp [fν, hh0, hg0]
        let ψ := Function.invFunOn fν (ball 0 1)
        have hψ_diff : DifferentiableOn ℂ ψ (ball 0 σ) :=
          (hfν_diff.invFunOn isOpen_ball (H ν hν).1).mono (H ν hν).2
        let φ : ℂ → ℂ := fun ζ ↦ ψ ((σ : ℂ) * ζ)
        have hφ0 : φ 0 = 0 := by
          change ψ ((σ : ℂ) * 0) = 0
          rw [mul_zero]
          simpa only [fν, hh0, hg0, mul_zero, add_zero] using
            (H ν hν).1.leftInvOn_invFunOn (mem_ball_self one_pos)
        have hφ_maps : MapsTo φ (ball 0 1) (closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
          have hσζ : (σ : ℂ) * ζ ∈ ball (0 : ℂ) σ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
            exact mul_lt_of_lt_one_right hσ (mem_ball_zero_iff.mp hζ)
          rw [mem_closedBall_zero_iff]
          exact (mem_ball_zero_iff.mp (Function.invFunOn_mem ((H ν hν).2 hσζ))).le
        have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
          hψ_diff.comp (differentiableOn_id.const_mul (σ : ℂ)) fun ζ hζ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
            exact mul_lt_of_lt_one_right hσ (mem_ball_zero_iff.mp hζ)
        have hζ_ball : u / (σ : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ.le,
            div_lt_one hσ]
          exact (mem_ball_zero_iff.mp hu).trans hsσ
        have h_schwarz := norm_le_norm_of_mapsTo_ball hφ_diff hφ_maps hφ0
          (mem_ball_zero_iff.mp hζ_ball)
        have hφu : φ (u / (σ : ℂ)) = ψ u := by
          dsimp [φ]; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hσ.ne')]
        rw [hφu, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ.le] at h_schwarz
        have hψu_ball : ψ u ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, show r = s / σ from rfl, lt_div_iff₀ hσ]
          have hu_s : ‖u‖ < s := mem_ball_zero_iff.mp hu
          linarith [mul_le_mul_of_nonneg_right h_schwarz hσ.le,
            show ‖u‖ / σ * σ = ‖u‖ by field_simp [hσ.ne']]
        exact ⟨ψ u, hψu_ball, Function.invFunOn_eq ((H ν hν).2 (ball_subset_ball hsσ.le hu))⟩
      have h_res := ball_subset_image_of_lt_one hr0 hr1 hh hg hh0 hg0 H_sub μ hμ
      have hw_s : w ∈ ball (0 : ℂ) s := by rw [mem_ball_zero_iff]; dsimp [s]; linarith
      exact image_mono (ball_subset_ball hr1.le) (h_res.2 hw_s)
    · intro H ν hν
      refine ⟨injOn_add_of_forall_injOn_add_conj (fun μ hμ ↦ (H μ hμ).1) ν hν, fun w hw ↦ ?_⟩
      have hw_norm : ‖w‖ < σ := mem_ball_zero_iff.mp hw
      set s := (‖w‖ + σ) / 2
      have hs0 : 0 < s := by dsimp [s]; linarith [norm_nonneg w, hw_norm]
      have hsσ : s < σ := by dsimp [s]; linarith [hw_norm]
      obtain ⟨r, hr, hcov_r⟩ := exists_radius_lt_one_covering_of_unitBall hh hg H s ⟨hs0, hsσ⟩
      have H_sub : ∀ μ : ℂ, ‖μ‖ = 1 →
          Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball 0 r) ∧
            ball (0 : ℂ) s ⊆ (fun z ↦ h z + μ * conj (g z)) '' ball 0 r :=
        fun μ hμ ↦ ⟨(H μ hμ).1.mono (ball_subset_ball hr.2.le), hcov_r μ hμ⟩
      have h_res := ball_subset_image_holomorphic_of_lt_one hr.1 hr.2 hh hg hh0 hg0 H_sub ν hν
      have hw_s : w ∈ ball (0 : ℂ) s := by rw [mem_ball_zero_iff]; dsimp [s]; linarith
      exact image_mono (ball_subset_ball hr.2.le) (h_res.2 hw_s)
  · exact ⟨ball_subset_image_of_lt_one hρ0 hρ_lt hh hg hh0 hg0,
      ball_subset_image_holomorphic_of_lt_one hρ0 hρ_lt hh hg hh0 hg0⟩

end LemmaF

/-! ### Lemmas G and H: Elementary logarithmic inequalities -/

section LemmasGH

/-- **Lemma G**: for `0 < x < 1`, `Real.log x > (x - x⁻¹) / 2`. -/
theorem log_gt_half_sub_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x - x⁻¹) / 2 < Real.log x := by
  let φ : ℝ → ℝ := fun t ↦ Real.log t - (t - t⁻¹) / 2
  have hderiv : ∀ t ∈ Icc x 1, HasDerivAt φ (-(t - 1) ^ 2 / (2 * t ^ 2)) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - s⁻¹) / 2) ((1 - (-t ^ (-2 : ℤ))) / 2) t := by
      have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-t ^ (-2 : ℤ)) t := by
        simpa using hasDerivAt_inv ht0.ne'
      have := ((hasDerivAt_id t).sub hinv).div_const 2
      simpa [zpow_neg, zpow_two] using this
    convert h1.sub h2 using 1
    have hneg2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := by simp [zpow_neg]
    rw [hneg2]
    field_simp [ht0.ne']
    ring
  have hanti : StrictAntiOn φ (Icc x 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x 1) (fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hx0.trans ht.1
    rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne)))
      (by positivity)
  have hlt := hanti ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ1] at hlt
  dsimp [φ] at hlt
  linarith

/-- **Lemma H**: for `1 ≤ x`, `1 + x * Real.log (x / (1 + x)) < 1 / (2 * (x + 1 / 2))`. -/
theorem one_add_mul_log_div_lt {x : ℝ} (hx : 1 ≤ x) :
    1 + x * Real.log (x / (1 + x)) < 1 / (2 * (x + 1 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ 1 + t * Real.log (t / (1 + t)) - 1 / (2 * t + 1)
  let dg : ℝ → ℝ := fun t ↦ Real.log (t / (1 + t)) + 1 / (1 + t) + 1 / (2 * (t + 1 / 2) ^ 2)
  have hq_deriv (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) ht1
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, mul_one, add_sub_cancel_right]
  have hdg : ∀ t : ℝ, 1 ≤ t → HasDerivAt g (dg t) t := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have ht1 : 0 < 1 + t := by linarith
    have h2t1 : 0 < 2 * t + 1 := by linarith
    have hq_pos : 0 < t / (1 + t) := div_pos ht0 ht1
    have hlog := (hq_deriv t ht).log hq_pos.ne'
    have hmul := (hasDerivAt_id t).mul hlog
    have hinv2 : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s + 1)) (-(2 : ℝ) / (2 * t + 1) ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
      refine ((hasDerivAt_const t (1 : ℝ)).div hlin h2t1.ne').congr_deriv ?_
      simp
    refine ((hmul.const_add 1).sub hinv2).congr_deriv ?_
    dsimp [dg]
    field_simp [ht0.ne', ht1.ne', h2t1.ne', show t + 1 / 2 ≠ 0 by linarith]
    ring
  have hddg : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt dg (-(1 / 2 * t ^ 2 + 1 / 8 * (2 * t - 1)) /
        (t * (1 + t) ^ 2 * (t + 1 / 2) ^ 3)) t := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have ht1 : 0 < 1 + t := by linarith
    have ht12 : 0 < t + 1 / 2 := by linarith
    have hq_pos : 0 < t / (1 + t) := div_pos ht0 ht1
    have h1 := (hq_deriv t ht).log hq_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 / (1 + s)) (-1 / (1 + t) ^ 2) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      refine ((hasDerivAt_const t (1 : ℝ)).div hl ht1.ne').congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 / (2 * (s + 1 / 2) ^ 2))
        (-(4 * (t + 1 / 2)) / (2 * (t + 1 / 2) ^ 2) ^ 2) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1 / 2) ^ 2) (4 * (t + 1 / 2)) t := by
        have hsq := ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).pow 2
        refine (hsq.const_mul 2).congr_deriv ?_
        simp; ring
      refine ((hasDerivAt_const t (1 : ℝ)).div hl (by positivity)).congr_deriv ?_
      simp
    refine ((h1.add h2).add h3).congr_deriv ?_
    field_simp [ht0.ne', ht1.ne', ht12.ne']
    ring
  have hdg_anti : StrictAntiOn dg (Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1)
      (fun t ht ↦ (hddg t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [(hddg t ht.le).deriv]
    have hnum_pos : 0 < 1 / 2 * t ^ 2 + 1 / 8 * (2 * t - 1) := by nlinarith [ht.le]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) (by positivity)
  have hdg_tend : Tendsto dg atTop (𝓝 0) := by
    have hlog_tend : Tendsto (fun t : ℝ ↦ Real.log (t / (1 + t))) atTop (𝓝 0) := by
      have hdiv_tend : Tendsto (fun t : ℝ ↦ t / (1 + t)) atTop (𝓝 1) := by
        have hev : (fun t : ℝ ↦ t / (1 + t)) =ᶠ[atTop] fun t : ℝ ↦ 1 / (1 / t + 1) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
        rw [tendsto_congr' hev]
        have hinv : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hsum : Tendsto (fun t : ℝ ↦ 1 / t + 1) atTop (𝓝 (0 + 1)) :=
          hinv.add tendsto_const_nhds
        simpa [one_div] using hsum.inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
      exact ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_tend).trans (by simp)
    have h1_tend : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
    have h2_tend : Tendsto (fun t : ℝ ↦ 1 / (2 * (t + 1 / 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))))
    simpa [dg] using (hlog_tend.add h1_tend).add h2_tend
  have hdg_pos : ∀ t : ℝ, 1 ≤ t → 0 < dg t := fun t ht ↦ by
    have h_ge : 0 ≤ dg (t + 1) :=
      le_of_tendsto hdg_tend (eventually_atTop.mpr ⟨t + 1, fun s hs ↦ by
        rcases hs.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hdg_anti (show (1 : ℝ) ≤ t + 1 from by linarith)
            (show (1 : ℝ) ≤ s from by linarith) hlt).le⟩)
    have hlt1 : dg (t + 1) < dg t :=
      hdg_anti ht (show (1 : ℝ) ≤ t + 1 from by linarith) (lt_add_one t)
    exact lt_of_le_of_lt h_ge hlt1
  have hg_mono : StrictMonoOn g (Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hdg t ht.le).deriv]; exact hdg_pos t ht.le
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hlog_term : Tendsto (fun t : ℝ ↦ t * Real.log (t / (1 + t))) atTop (𝓝 (-1)) := by
      have hev : (fun t : ℝ ↦ t * Real.log (t / (1 + t))) =ᶠ[atTop]
          fun t : ℝ ↦ -((t : ℝ) * Real.log (1 + 1 / t)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hinv : (t / (1 + t))⁻¹ = 1 + 1 / t := by field_simp [ht.ne']; ring
        rw [← hinv, Real.log_inv]; ring
      rw [tendsto_congr' hev]
      have h_mul : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[>] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num : (1 + id (0 : ℝ)) ≠ 0)
          simpa using this
        have hsl' : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
          simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
        exact hsl'.mono_left (nhdsWithin_mono 0 fun x hx ↦ hx.ne')
      have h_inv_tend : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
          eventually_atTop.mpr ⟨1, fun t ht ↦ one_div_pos.mpr (zero_lt_one.trans_le ht)⟩⟩
      have h_comp : Tendsto (fun t : ℝ ↦ t * Real.log (1 + 1 / t)) atTop (𝓝 1) := by
        refine (h_mul.comp h_inv_tend).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp [Function.comp_apply, mul_comm]
      simpa using h_comp.neg
    have hinv_tend : Tendsto (fun t : ℝ ↦ 1 / (2 * t + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
          tendsto_const_nhds)
    simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_term).sub hinv_tend
  have hg_lt : g x < 0 := by
    have hlt1 : g x < g (x + 1) :=
      hg_mono hx (show (1 : ℝ) ≤ x + 1 from by linarith) (lt_add_one x)
    have h_le : g (x + 1) ≤ 0 :=
      ge_of_tendsto hg_tend (eventually_atTop.mpr ⟨x + 1, fun s hs ↦ by
        rcases hs.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hg_mono (show (1 : ℝ) ≤ x + 1 from by linarith)
            (show (1 : ℝ) ≤ s from by linarith) hlt).le⟩)
    exact lt_of_lt_of_le hlt1 h_le
  have h2x : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
  rw [h2x]; dsimp [g] at hg_lt; linarith

end LemmasGH

end Papers.arxiv_2404_07666

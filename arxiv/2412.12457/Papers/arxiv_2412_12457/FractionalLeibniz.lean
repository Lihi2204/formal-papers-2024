module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2412_12457.SobolevCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Leibniz Rule, Sobolev Interpolation, and Appendix A Identities

Formalizes Section 2 (`\label{FractionalLeibniz}`, lines
381–456) and Appendix A (`\label{Appendix1Id1}`, lines 2065–2164) of Aitzhan–Ambrose,
`arXiv:2412.12457` (2024-12-16).

## Formalization Notes

1. `\label{InterpolationInequality}` omits `0 ≤ p`; it fails for $p < 0$ (witnessed by
   $N = 2$, $l = 2$, $p = -2$, $u(x) = 1 + \cos x$).
2. `\label{AppendixCotlarsId}` omits $s > N/2$, non-resonance of $\alpha$, and mean-zero
   $\hat{f}(0) = 0$; the general identity carries the defect $-\hat{f}(0)^2$.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Fractional Leibniz Rule -/

section FractionalLeibniz

/-- Saut–Temam commutator constant $\max(1, s) \cdot 3^s$ for $s > 1$. -/
def sautTemamConst (s : ℝ) : ℝ := max (1 : ℝ) s * (3 : ℝ) ^ s

lemma sautTemamConst_def (s : ℝ) : sautTemamConst s = max (1 : ℝ) s * (3 : ℝ) ^ s := by rfl

lemma sautTemamConst_pos (s : ℝ) : 0 < sautTemamConst s := by
  rw [sautTemamConst_def]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))
    (Real.rpow_pos_of_pos (by norm_num) s)

lemma sautTemamConst_nonneg (s : ℝ) : 0 ≤ sautTemamConst s := (sautTemamConst_pos s).le

private lemma abs_latticeNorm_rpow_sub_le_small {N : ℕ} {s : ℝ} (hs : 1 < s)
    (k j : Fin N → ℤ) (h : latticeNorm (k - j) ≤ 2 * latticeNorm j) :
    |latticeNorm k ^ s - latticeNorm (k - j) ^ s| ≤
      sautTemamConst s * (latticeNorm j ^ s + latticeNorm (k - j) ^ (s - 1) * latticeNorm j) := by
  have hs0 : 0 ≤ s := by linarith
  have htri : latticeNorm k ≤ latticeNorm (k - j) + latticeNorm j := by
    simpa [sub_add_cancel] using latticeNorm_add_le (k - j) j
  have h1 : latticeNorm k ^ s ≤ (3 : ℝ) ^ s * latticeNorm j ^ s :=
    (Real.rpow_le_rpow (latticeNorm_nonneg k) (by linarith) hs0).trans_eq
      (Real.mul_rpow (by norm_num) (latticeNorm_nonneg j))
  have h2 : latticeNorm (k - j) ^ s ≤ (3 : ℝ) ^ s * latticeNorm j ^ s := by
    refine (Real.rpow_le_rpow (latticeNorm_nonneg _) h hs0).trans ?_
    rw [Real.mul_rpow (by norm_num) (latticeNorm_nonneg j)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by norm_num) (by norm_num) hs0)
      (Real.rpow_nonneg (latticeNorm_nonneg j) s)
  have habs : |latticeNorm k ^ s - latticeNorm (k - j) ^ s| ≤ (3 : ℝ) ^ s * latticeNorm j ^ s :=
    abs_le.mpr ⟨by linarith [Real.rpow_nonneg (latticeNorm_nonneg k) s],
      by linarith [Real.rpow_nonneg (latticeNorm_nonneg (k - j)) s]⟩
  have h3_le : (3 : ℝ) ^ s ≤ sautTemamConst s := by
    rw [sautTemamConst_def]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) s) (le_max_left 1 s)
  have hrhs : latticeNorm j ^ s ≤
      latticeNorm j ^ s + latticeNorm (k - j) ^ (s - 1) * latticeNorm j :=
    le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (latticeNorm_nonneg _) _) (latticeNorm_nonneg j))
  exact habs.trans ((mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg (latticeNorm_nonneg j) s)
    ).trans (mul_le_mul_of_nonneg_left hrhs (sautTemamConst_nonneg s)))

private lemma abs_latticeNorm_rpow_sub_le_large {N : ℕ} {s : ℝ} (hs : 1 < s)
    (m j : Fin N → ℤ) (h : 2 * latticeNorm j < latticeNorm m) :
    |latticeNorm (m + j) ^ s - latticeNorm m ^ s| ≤
      sautTemamConst s * (latticeNorm j ^ s + latticeNorm m ^ (s - 1) * latticeNorm j) := by
  let g : ℝ → ℝ := fun t ↦ ∑ i : Fin N, ((m i : ℝ) + t * (j i : ℝ)) ^ 2
  let g' : ℝ → ℝ := fun t ↦ 2 * ∑ i : Fin N, ((m i : ℝ) + t * (j i : ℝ)) * (j i : ℝ)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun x : ℝ ↦ ((m i : ℝ) + x * (j i : ℝ)) ^ 2)
          (2 * (((m i : ℝ) + t * (j i : ℝ)) * (j i : ℝ))) t := fun i _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (m i : ℝ) + x * (j i : ℝ)) (j i : ℝ) t := by
        simpa using ((hasDerivAt_id t).mul_const (j i : ℝ)).const_add (m i : ℝ)
      convert hlin.fun_mul hlin using 1
      · funext x; ring
      · ring
    simpa [g, g', Finset.mul_sum] using HasDerivAt.fun_sum hterm
  let dot : ℝ := ∑ i : Fin N, (m i : ℝ) * (j i : ℝ)
  have hcs_dot : |dot| ≤ latticeNorm m * latticeNorm j := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i ↦ (m i : ℝ)) (fun i ↦ (j i : ℝ))
    have hsq : dot ^ 2 ≤ (latticeNorm m * latticeNorm j) ^ 2 := by
      rw [mul_pow, latticeNorm_sq, latticeNorm_sq]; simpa [dot, latticeNormSq_def] using hcs
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (latticeNorm_nonneg m) (latticeNorm_nonneg j))
  have hg_expand (t : ℝ) : g t = latticeNorm m ^ 2 + 2 * t * dot + t ^ 2 * latticeNorm j ^ 2 := by
    simp only [g, dot, latticeNorm_sq, latticeNormSq_def, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < g t := by
    rintro t ⟨ht0, ht1⟩
    have hlow : (latticeNorm m - t * latticeNorm j) ^ 2 ≤ g t := by
      rw [hg_expand t, sub_sq]
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hcs_dot).1 (by linarith : 0 ≤ 2 * t)]
    have hm_pos : 0 < latticeNorm m / 2 := by linarith [latticeNorm_nonneg j]
    have hdiff : latticeNorm m / 2 < latticeNorm m - t * latticeNorm j := by
      nlinarith [latticeNorm_nonneg j]
    exact lt_of_lt_of_le (sq_pos_of_pos hm_pos) ((pow_le_pow_left₀ hm_pos.le hdiff.le 2).trans hlow)
  let f : ℝ → ℝ := fun t ↦ g t ^ (s / 2)
  let f' : ℝ → ℝ := fun t ↦ s * g t ^ (s / 2 - 1) *
    ∑ i : Fin N, ((m i : ℝ) + t * (j i : ℝ)) * (j i : ℝ)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hraw := (Real.hasDerivAt_rpow_const (p := s / 2)
      (Or.inl (hgt_pos t ht).ne')).comp t (hg_deriv t)
    have hd : f' t = s / 2 * g t ^ (s / 2 - 1) * g' t := by dsimp only [f', g']; ring
    exact hd ▸ hraw
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖f' t‖ ≤ sautTemamConst s * (latticeNorm m ^ (s - 1) * latticeNorm j) := fun t ht ↦ by
    have hgt := hgt_pos t (Set.Ico_subset_Icc_self ht)
    have hcs_t : |∑ i : Fin N, ((m i : ℝ) + t * (j i : ℝ)) * (j i : ℝ)| ≤
        g t ^ (1 / 2 : ℝ) * latticeNorm j := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun i ↦ (m i : ℝ) + t * (j i : ℝ)) (fun i ↦ (j i : ℝ))
      have hsq : (∑ i : Fin N, ((m i : ℝ) + t * (j i : ℝ)) * (j i : ℝ)) ^ 2 ≤
          (g t ^ (1 / 2 : ℝ) * latticeNorm j) ^ 2 := by
        rw [mul_pow, ← Real.rpow_two (g t ^ (1 / 2 : ℝ)), ← Real.rpow_mul hgt.le,
          one_div_mul_cancel two_ne_zero, Real.rpow_one, latticeNorm_sq]
        simpa [g, latticeNormSq_def] using hcs
      exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.rpow_nonneg hgt.le _) (latticeNorm_nonneg j))
    have hgt_up : g t ≤ ((3 / 2 : ℝ) * latticeNorm m) ^ 2 := by
      have hup : g t ≤ (latticeNorm m + t * latticeNorm j) ^ 2 := by
        rw [hg_expand t, add_sq]
        nlinarith [ht.1, mul_le_mul_of_nonneg_left (abs_le.mp hcs_dot).2
          (by linarith [ht.1] : 0 ≤ 2 * t)]
      exact hup.trans (pow_le_pow_left₀
        (add_nonneg (latticeNorm_nonneg m) (mul_nonneg ht.1 (latticeNorm_nonneg j)))
        (by nlinarith [ht.2.le, latticeNorm_nonneg j]) 2)
    have hpow : g t ^ ((s - 1) / 2) ≤ (3 / 2 : ℝ) ^ (s - 1) * latticeNorm m ^ (s - 1) := by
      have hle := Real.rpow_le_rpow hgt.le hgt_up (by linarith : 0 ≤ (s - 1) / 2)
      rw [← Real.rpow_two ((3 / 2 : ℝ) * latticeNorm m),
        ← Real.rpow_mul (by positivity [latticeNorm_nonneg m]),
        show (2 : ℝ) * ((s - 1) / 2) = s - 1 by ring,
        Real.mul_rpow (by norm_num) (latticeNorm_nonneg m)] at hle
      exact hle
    have hconst : s * (3 / 2 : ℝ) ^ (s - 1) ≤ sautTemamConst s := by
      rw [sautTemamConst_def, max_eq_right hs.le]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by norm_num) (by norm_num)
        (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
        (by linarith)
    have hrpow_comb : g t ^ (s / 2 - 1) * g t ^ (1 / 2 : ℝ) = g t ^ ((s - 1) / 2) := by
      rw [← Real.rpow_add hgt]; congr 1; ring
    rw [Real.norm_eq_abs]
    have hstep1 : |f' t| ≤ s * g t ^ (s / 2 - 1) * (g t ^ (1 / 2 : ℝ) * latticeNorm j) := by
      dsimp [f']
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s),
        abs_of_nonneg (Real.rpow_nonneg hgt.le _)]
      exact mul_le_mul_of_nonneg_left hcs_t (mul_nonneg (by linarith) (Real.rpow_nonneg hgt.le _))
    have hstep2 : s * g t ^ (s / 2 - 1) * (g t ^ (1 / 2 : ℝ) * latticeNorm j) =
        s * g t ^ ((s - 1) / 2) * latticeNorm j := by
      rw [← mul_assoc (s * g t ^ (s / 2 - 1)), mul_assoc s (g t ^ (s / 2 - 1)), hrpow_comb]
    refine (hstep1.trans_eq hstep2).trans ?_
    calc s * g t ^ ((s - 1) / 2) * latticeNorm j
        ≤ (s * (3 / 2 : ℝ) ^ (s - 1)) * (latticeNorm m ^ (s - 1) * latticeNorm j) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith))
            (latticeNorm_nonneg j)).trans_eq (by ring)
      _ ≤ sautTemamConst s * (latticeNorm m ^ (s - 1) * latticeNorm j) :=
          mul_le_mul_of_nonneg_right hconst
            (mul_nonneg (Real.rpow_nonneg (latticeNorm_nonneg m) _) (latticeNorm_nonneg j))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hf_deriv t ht).hasDerivWithinAt) hbound
  have hf0 : f 0 = latticeNorm m ^ s := by
    have hg0 : g 0 = latticeNorm m ^ 2 := by rw [hg_expand 0]; ring
    dsimp [f]; rw [hg0, ← Real.rpow_two (latticeNorm m), ← Real.rpow_mul (latticeNorm_nonneg m)]
    ring_nf
  have hf1 : f 1 = latticeNorm (m + j) ^ s := by
    have hg1 : g 1 = latticeNorm (m + j) ^ 2 := by
      rw [latticeNorm_sq, latticeNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [one_mul, Int.cast_add]
    dsimp [f]; rw [hg1, ← Real.rpow_two (latticeNorm (m + j)),
      ← Real.rpow_mul (latticeNorm_nonneg _)]; ring_nf
  rw [Real.norm_eq_abs, hf1, hf0] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.rpow_nonneg (latticeNorm_nonneg j) s)) (sautTemamConst_nonneg s))

/-- Saut–Temam fractional symbol commutator estimate: for $s > 1$
and $k, j \in \mathbb{Z}^N$,
$\big||k|^s - |k - j|^s\big| \le C_s (|j|^s + |k - j|^{s - 1} |j|)$. -/
theorem abs_latticeNorm_rpow_sub_le {N : ℕ} {s : ℝ} (hs : 1 < s) (k j : Fin N → ℤ) :
    |latticeNorm k ^ s - latticeNorm (k - j) ^ s| ≤
      sautTemamConst s * (latticeNorm j ^ s + latticeNorm (k - j) ^ (s - 1) * latticeNorm j) := by
  by_cases h : latticeNorm (k - j) ≤ 2 * latticeNorm j
  · exact abs_latticeNorm_rpow_sub_le_small hs k j h
  · push Not at h
    simpa [sub_add_cancel] using abs_latticeNorm_rpow_sub_le_large hs (k - j) j h

/-- Fractional Leibniz constant $\sqrt{2} C_s C_{N, s_0}$. -/
def fracLeibnizConst (N : ℕ) (s s₀ : ℝ) : ℝ :=
  Real.sqrt 2 * sautTemamConst s * sobolevConst N s₀

lemma fracLeibnizConst_def (N : ℕ) (s s₀ : ℝ) :
    fracLeibnizConst N s s₀ = Real.sqrt 2 * sautTemamConst s * sobolevConst N s₀ := by rfl

lemma fracLeibnizConst_nonneg (N : ℕ) (s s₀ : ℝ) : 0 ≤ fracLeibnizConst N s s₀ := by
  rw [fracLeibnizConst_def]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sautTemamConst_nonneg s))
    (sobolevConst_nonneg N s₀)

lemma fracLeibnizConst_pos {N : ℕ} (s : ℝ) {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) :
    0 < fracLeibnizConst N s s₀ := by
  rw [fracLeibnizConst_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (sautTemamConst_pos s))
    (sobolevConst_pos hs₀)

namespace QPSobolev

variable {N : ℕ}

private def jpBracketMul {s₀ : ℝ} (u : QPSobolev N (s₀ + 1)) : QPSobolev N s₀ :=
  ofMultiplier (fun k ↦ (jpBracket k : ℂ)) 1 zero_le_one
    (fun k ↦ by simp [Complex.conj_ofReal])
    (fun k ↦ by
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (jpBracket_pos k).le]
      conv_lhs => rhs; rw [← Real.rpow_one (jpBracket k)]
      rw [← Real.rpow_add (jpBracket_pos k)]) u

private lemma summable_latticeNorm_mul_coeff {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (s₀ + 1)) :
    Summable (fun j : Fin N → ℤ ↦ latticeNorm j * ‖u.coeff j‖) ∧
      ∑' j : Fin N → ℤ, latticeNorm j * ‖u.coeff j‖ ≤ sobolevConst N s₀ * ‖u‖ := by
  let w := jpBracketMul u
  have hw_coeff (j : Fin N → ℤ) : ‖w.coeff j‖ = jpBracket j * ‖u.coeff j‖ := by
    dsimp [w, jpBracketMul]
    rw [ofMultiplier_coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpBracket_pos j).le]
  have hle (j : Fin N → ℤ) : latticeNorm j * ‖u.coeff j‖ ≤ ‖w.coeff j‖ := by
    rw [hw_coeff]; exact mul_le_mul_of_nonneg_right (latticeNorm_le_jpBracket j) (norm_nonneg _)
  have hsum : Summable (fun j : Fin N → ℤ ↦ latticeNorm j * ‖u.coeff j‖) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (latticeNorm_nonneg j) (norm_nonneg _))
      hle (summable_norm_coeff hs₀ w)
  have hw_norm : ‖w‖ ≤ ‖u‖ := by
    simpa [w, jpBracketMul] using norm_ofMultiplier_le (fun k ↦ (jpBracket k : ℂ)) 1 zero_le_one
      _ _ u
  exact ⟨hsum, (Summable.tsum_le_tsum hle hsum (summable_norm_coeff hs₀ w)).trans
    ((tsum_norm_coeff_le hs₀ w).trans
      (mul_le_mul_of_nonneg_left hw_norm (sobolevConst_nonneg N s₀)))⟩

private lemma fracLeibnizComm_herm {s s₀ : ℝ} (u : QPSobolev N (max s (s₀ + 1)))
    (v : QPSobolev N (max s₀ (s - 1))) (k : Fin N → ℤ) :
    (∑' j : Fin N → ℤ, ((latticeNorm (-k) ^ s - latticeNorm (-k - j) ^ s : ℝ) : ℂ) *
        u.coeff j * v.coeff (-k - j)) =
      star (∑' j : Fin N → ℤ, ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) *
        u.coeff j * v.coeff (k - j)) := by
  rw [Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
    ← (Equiv.neg (Fin N → ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsub : -k - -j = -(k - j) := by abel
  simp only [Equiv.neg_apply, hsub, latticeNorm_neg, u.hermitian, v.hermitian,
    Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, Complex.star_def]

private lemma fracLeibnizComm_bound_aux {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (max s (s₀ + 1))) (v : QPSobolev N (max s₀ (s - 1))) :
    Summable (fun k : Fin N → ℤ ↦
        ‖∑' j : Fin N → ℤ, ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) *
          u.coeff j * v.coeff (k - j)‖ ^ 2) ∧
    ∑' k : Fin N → ℤ,
        ‖∑' j : Fin N → ℤ, ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) *
          u.coeff j * v.coeff (k - j)‖ ^ 2 ≤
      (fracLeibnizConst N s s₀ *
        (‖castLE (le_max_left s (s₀ + 1)) u‖ * ‖castLE (le_max_left s₀ (s - 1)) v‖ +
         ‖castLE (le_max_right s (s₀ + 1)) u‖ * ‖castLE (le_max_right s₀ (s - 1)) v‖)) ^ 2 := by
  let u₁ := castLE (le_max_left s (s₀ + 1)) u
  let u₂ := castLE (le_max_right s (s₀ + 1)) u
  let v₁ := castLE (le_max_left s₀ (s - 1)) v
  let v₂ := castLE (le_max_right s₀ (s - 1)) v
  let du₁ := fracDerivL2 (by linarith : 0 ≤ s) u₁
  let dv₂ := fracDerivL2 (by linarith : 0 ≤ s - 1) v₂
  let a₁ : (Fin N → ℤ) → ℝ := fun m ↦ ‖v₁.coeff m‖
  let b₁ : (Fin N → ℤ) → ℝ := fun j ↦ ‖du₁.coeff j‖
  let a₂ : (Fin N → ℤ) → ℝ := fun j ↦ latticeNorm j * ‖u₂.coeff j‖
  let b₂ : (Fin N → ℤ) → ℝ := fun m ↦ ‖dv₂.coeff m‖
  have ha₁ : Summable (fun m ↦ |a₁ m|) := by simpa [a₁, abs_norm] using summable_norm_coeff hs₀ v₁
  have hb₁ : Summable (fun j ↦ b₁ j ^ 2) := summable_norm_sq_of_nonneg le_rfl du₁
  have ha₂_pair := summable_latticeNorm_mul_coeff hs₀ u₂
  have ha₂ : Summable (fun j ↦ |a₂ j|) := by
    simpa [a₂, abs_of_nonneg (mul_nonneg (latticeNorm_nonneg _) (norm_nonneg _))] using ha₂_pair.1
  have hb₂ : Summable (fun m ↦ b₂ m ^ 2) := summable_norm_sq_of_nonneg le_rfl dv₂
  have hy₁ := young_l1_l2_convolution a₁ b₁ ha₁ hb₁
  have hy₂ := young_l1_l2_convolution a₂ b₂ ha₂ hb₂
  let S₁ : (Fin N → ℤ) → ℝ := fun k ↦ ∑' m, |a₁ m| * |b₁ (k - m)|
  let S₂ : (Fin N → ℤ) → ℝ := fun k ↦ ∑' j, |a₂ j| * |b₂ (k - j)|
  have hS₁_sum (k : Fin N → ℤ) : Summable (fun j ↦ b₁ j * a₁ (k - j)) :=
    ((Equiv.subLeft k).summable_iff.mpr (summable_abs_mul_sub a₁ b₁ ha₁ hb₁ k)).congr
      fun j ↦ by simp [a₁, b₁, abs_norm, mul_comm]
  have hS₁_eq (k : Fin N → ℤ) : ∑' j, b₁ j * a₁ (k - j) = S₁ k := by
    dsimp [S₁]; rw [← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun j ↦ by simp [a₁, b₁, abs_norm, mul_comm]
  have hS₂_sum (k : Fin N → ℤ) : Summable (fun j ↦ a₂ j * b₂ (k - j)) :=
    (summable_abs_mul_sub a₂ b₂ ha₂ hb₂ k).congr fun j ↦ by
      simp [a₂, b₂, abs_norm, abs_of_nonneg (latticeNorm_nonneg j)]
  have hS₂_eq (k : Fin N → ℤ) : ∑' j, a₂ j * b₂ (k - j) = S₂ k :=
    tsum_congr fun j ↦ by simp [a₂, b₂, abs_norm, abs_of_nonneg (latticeNorm_nonneg j)]
  have hpt_j (k j : Fin N → ℤ) :
      ‖((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) * u.coeff j * v.coeff (k - j)‖ ≤
        sautTemamConst s * (b₁ j * a₁ (k - j) + a₂ j * b₂ (k - j)) := by
    have hb₁_eq : b₁ j = latticeNorm j ^ s * ‖u.coeff j‖ := by
      dsimp [b₁, du₁]; rw [fracDerivL2_coeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg j) s), castLE_coeff]
    have hb₂_eq : b₂ (k - j) = latticeNorm (k - j) ^ (s - 1) * ‖v.coeff (k - j)‖ := by
      dsimp [b₂, dv₂]; rw [fracDerivL2_coeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg _) (s - 1)), castLE_coeff]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hb₁_eq, hb₂_eq]
    dsimp [a₁, a₂, v₁, u₂]; rw [castLE_coeff, castLE_coeff]
    have hst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (abs_latticeNorm_rpow_sub_le hs k j) (norm_nonneg (u.coeff j)))
      (norm_nonneg (v.coeff (k - j)))
    exact hst.trans_eq (by ring)
  have hsum_k (k : Fin N → ℤ) : Summable (fun j : Fin N → ℤ ↦
      ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) * u.coeff j * v.coeff (k - j)) :=
    Summable.of_norm_bounded (((hS₁_sum k).add (hS₂_sum k)).mul_left (sautTemamConst s)) (hpt_j k)
  have hnorm_k (k : Fin N → ℤ) : ‖∑' j, ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) *
      u.coeff j * v.coeff (k - j)‖ ^ 2 ≤ 2 * sautTemamConst s ^ 2 * (S₁ k ^ 2 + S₂ k ^ 2) := by
    have h1 : ‖∑' j, ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) *
        u.coeff j * v.coeff (k - j)‖ ≤ sautTemamConst s * (S₁ k + S₂ k) := by
      refine (norm_tsum_le_tsum_norm (hsum_k k).norm).trans ?_
      refine (Summable.tsum_le_tsum (hpt_j k) (hsum_k k).norm
        (((hS₁_sum k).add (hS₂_sum k)).mul_left (sautTemamConst s))).trans_eq ?_
      rw [tsum_mul_left, (hS₁_sum k).tsum_add (hS₂_sum k), hS₁_eq k, hS₂_eq k]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2 : (S₁ k + S₂ k) ^ 2 ≤ 2 * (S₁ k ^ 2 + S₂ k ^ 2) := by
      nlinarith [sq_nonneg (S₁ k - S₂ k)]
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))
  have hsum_rhs := (hy₁.1.add hy₂.1).mul_left (2 * sautTemamConst s ^ 2)
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hnorm_k hsum_rhs
  refine ⟨hsum_lhs, (Summable.tsum_le_tsum hnorm_k hsum_lhs hsum_rhs).trans ?_⟩
  rw [tsum_mul_left, hy₁.1.tsum_add hy₂.1]
  have hL1_v₁ : (∑' m, |a₁ m|) ^ 2 ≤ (sobolevConst N s₀ * ‖v₁‖) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _)
      (by simpa [a₁, abs_norm] using tsum_norm_coeff_le hs₀ v₁) 2
  have hL2_u₁ : ∑' j, b₁ j ^ 2 ≤ ‖u₁‖ ^ 2 := by
    rw [show ∑' j, b₁ j ^ 2 = ‖du₁‖ ^ 2 from by rw [norm_sq_eq]; simp [b₁]]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fracDerivL2_le _ u₁) 2
  have hL1_u₂ : (∑' j, |a₂ j|) ^ 2 ≤ (sobolevConst N s₀ * ‖u₂‖) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _)
      (by simpa [a₂, abs_of_nonneg (mul_nonneg (latticeNorm_nonneg _) (norm_nonneg _))] using
        ha₂_pair.2) 2
  have hL2_v₂ : ∑' m, b₂ m ^ 2 ≤ ‖v₂‖ ^ 2 := by
    rw [show ∑' m, b₂ m ^ 2 = ‖dv₂‖ ^ 2 from by rw [norm_sq_eq]; simp [b₂]]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fracDerivL2_le _ v₂) 2
  have hS₁_le : ∑' k, S₁ k ^ 2 ≤ (sobolevConst N s₀ * (‖u₁‖ * ‖v₁‖)) ^ 2 :=
    hy₁.2.trans ((mul_le_mul hL1_v₁ hL2_u₁ (tsum_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)).trans_eq (by ring))
  have hS₂_le : ∑' k, S₂ k ^ 2 ≤ (sobolevConst N s₀ * (‖u₂‖ * ‖v₂‖)) ^ 2 :=
    hy₂.2.trans ((mul_le_mul hL1_u₂ hL2_v₂ (tsum_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)).trans_eq (by ring))
  have hadd_sq : (sobolevConst N s₀ * (‖u₁‖ * ‖v₁‖)) ^ 2 +
      (sobolevConst N s₀ * (‖u₂‖ * ‖v₂‖)) ^ 2 ≤
      (sobolevConst N s₀ * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖)) ^ 2 := by
    have h0 : 0 ≤ (sobolevConst N s₀ * (‖u₁‖ * ‖v₁‖)) *
        (sobolevConst N s₀ * (‖u₂‖ * ‖v₂‖)) := by
      positivity [sobolevConst_nonneg N s₀]
    nlinarith
  calc 2 * sautTemamConst s ^ 2 * (∑' k, S₁ k ^ 2 + ∑' k, S₂ k ^ 2)
      ≤ 2 * sautTemamConst s ^ 2 * (sobolevConst N s₀ * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left ((add_le_add hS₁_le hS₂_le).trans hadd_sq) (by positivity)
    _ = (fracLeibnizConst N s s₀ * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖)) ^ 2 := by
        rw [fracLeibnizConst_def]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Fractional Leibniz commutator $D^s_x(uv) - u D^s_x v \in L^2_{qp}$, defined for $s > 1$ and
$s_0 > N / 2$. -/
def fracLeibnizComm {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (max s (s₀ + 1))) (v : QPSobolev N (max s₀ (s - 1))) : QPSobolev N 0 where
  coeff k := ∑' j : Fin N → ℤ,
    ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) * u.coeff j * v.coeff (k - j)
  hermitian := fracLeibnizComm_herm u v
  summable_sq := by
    simpa only [mul_zero, Real.rpow_zero, one_mul] using (fracLeibnizComm_bound_aux hs hs₀ u v).1

@[simp] lemma fracLeibnizComm_coeff {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (max s (s₀ + 1))) (v : QPSobolev N (max s₀ (s - 1))) (k : Fin N → ℤ) :
    (fracLeibnizComm hs hs₀ u v).coeff k =
      ∑' j : Fin N → ℤ,
        ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) * u.coeff j * v.coeff (k - j) :=
  by rfl

/-- Fractional Leibniz commutator estimate:
$\|[D^s_x, u] v\|_{L^2_{qp}} \le C_{N, s, s_0} (\|u\|_{H^s} \|v\|_{H^{s_0}} +
\|u\|_{H^{s_0 + 1}} \|v\|_{H^{s - 1}})$. -/
theorem norm_fracLeibnizComm_le {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (max s (s₀ + 1))) (v : QPSobolev N (max s₀ (s - 1))) :
    ‖fracLeibnizComm hs hs₀ u v‖ ≤ fracLeibnizConst N s s₀ *
      (‖castLE (le_max_left s (s₀ + 1)) u‖ * ‖castLE (le_max_left s₀ (s - 1)) v‖ +
       ‖castLE (le_max_right s (s₀ + 1)) u‖ * ‖castLE (le_max_right s₀ (s - 1)) v‖) := by
  have hsq : ‖fracLeibnizComm hs hs₀ u v‖ ^ 2 ≤ (fracLeibnizConst N s s₀ *
      (‖castLE (le_max_left s (s₀ + 1)) u‖ * ‖castLE (le_max_left s₀ (s - 1)) v‖ +
       ‖castLE (le_max_right s (s₀ + 1)) u‖ * ‖castLE (le_max_right s₀ (s - 1)) v‖)) ^ 2 := by
    rw [norm_sq_eq]
    simpa only [mul_zero, Real.rpow_zero, one_mul, fracLeibnizComm_coeff] using
      (fracLeibnizComm_bound_aux hs hs₀ u v).2
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (fracLeibnizConst_nonneg N s s₀)
      (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    (by simpa [sq] using hsq)

/-- Modewise decomposition of `fracLeibnizComm` as
$|k|^s \widehat{uv}(k) - \sum_j \hat{u}(j) |k - j|^s \hat{v}(k - j)$. -/
theorem fracLeibnizComm_coeff_eq_sub {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (u : QPSobolev N (max s (s₀ + 1))) (v : QPSobolev N (max s₀ (s - 1))) (k : Fin N → ℤ) :
    (fracLeibnizComm hs hs₀ u v).coeff k =
      ((latticeNorm k ^ s : ℝ) : ℂ) * (∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j)) -
        ∑' j : Fin N → ℤ, u.coeff j * (((latticeNorm (k - j) ^ s : ℝ) : ℂ) * v.coeff (k - j)) := by
  let u₀ := castLE (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right s (s₀ + 1))) u
  let u₂ := castLE (le_max_right s (s₀ + 1)) u
  let v₁ := castLE (le_max_left s₀ (s - 1)) v
  let v₂ := castLE (le_max_right s₀ (s - 1)) v
  let dv₂ := fracDerivL2 (by linarith : 0 ≤ s - 1) v₂
  have hsum_uv : Summable (fun j : Fin N → ℤ ↦ u.coeff j * v.coeff (k - j)) :=
    (summable_conv_term u₀.coeff v₁.coeff (summable_norm_coeff hs₀ u₀)
      (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs₀) v₁) k).congr fun j ↦ by
      simp only [u₀, v₁, castLE_coeff]
  have hsum_udv : Summable (fun j : Fin N → ℤ ↦
      u.coeff j * (((latticeNorm (k - j) ^ s : ℝ) : ℂ) * v.coeff (k - j))) := by
    have hlat : Summable (fun j : Fin N → ℤ ↦ (latticeNorm k + latticeNorm j) * ‖u₂.coeff j‖) :=
      (((summable_norm_coeff hs₀ u₀).mul_left (latticeNorm k)).add
        (summable_latticeNorm_mul_coeff hs₀ u₂).1).congr fun j ↦ by
        simp only [u₀, u₂, castLE_coeff]; ring
    refine Summable.of_norm_bounded (hlat.mul_right ‖dv₂‖) fun j ↦ ?_
    have hpow : latticeNorm (k - j) ^ s = latticeNorm (k - j) * latticeNorm (k - j) ^ (s - 1) := by
      rw [show s = 1 + (s - 1) by ring, Real.rpow_add' (latticeNorm_nonneg _) (by linarith),
        Real.rpow_one, add_sub_cancel_left]
    have htri : latticeNorm (k - j) ≤ latticeNorm k + latticeNorm j := by
      simpa [sub_eq_add_neg, latticeNorm_neg] using latticeNorm_add_le k (-j)
    have hdv : latticeNorm (k - j) ^ (s - 1) * ‖v.coeff (k - j)‖ ≤ ‖dv₂‖ := by
      simpa [dv₂, fracDerivL2_coeff, v₂, castLE_coeff, Real.rpow_zero, one_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg _) (s - 1))] using
        norm_coeff_le dv₂ (k - j)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg _) s), hpow]
    calc ‖u.coeff j‖ * (latticeNorm (k - j) * latticeNorm (k - j) ^ (s - 1) * ‖v.coeff (k - j)‖)
        = (latticeNorm (k - j) * ‖u₂.coeff j‖) *
            (latticeNorm (k - j) ^ (s - 1) * ‖v.coeff (k - j)‖) := by
          simp only [u₂, castLE_coeff]; ring
      _ ≤ ((latticeNorm k + latticeNorm j) * ‖u₂.coeff j‖) * ‖dv₂‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right htri (norm_nonneg _)) hdv
            (mul_nonneg (Real.rpow_nonneg (latticeNorm_nonneg _) _) (norm_nonneg _))
            (mul_nonneg (add_nonneg (latticeNorm_nonneg k) (latticeNorm_nonneg j)) (norm_nonneg _))
  rw [fracLeibnizComm_coeff, ← tsum_mul_left, ← (hsum_uv.mul_left _).tsum_sub hsum_udv]
  exact tsum_congr fun j ↦ by push_cast; ring

/-- Operator equality for `fracLeibnizComm` when $v \in H^s_{qp}$ ($s > N / 2$):
`fracLeibnizComm = D^s_x(uv) - u D^s_x v` in $L^2_{qp}$. -/
theorem fracLeibnizComm_eq {s s₀ : ℝ} (hs : 1 < s) (hs₀ : (N : ℝ) / 2 < s₀)
    (hNs : (N : ℝ) / 2 < s) (u : QPSobolev N (max s (s₀ + 1)))
    (v : QPSobolev N (max s₀ (s - 1))) (v_Hs : QPSobolev N s)
    (hv : ∀ k : Fin N → ℤ, v_Hs.coeff k = v.coeff k) :
    fracLeibnizComm hs hs₀ u v =
      fracDerivL2 (by linarith : 0 ≤ s) (algebraMul hNs (castLE (le_max_left s (s₀ + 1)) u) v_Hs) -
      l1L2Mul hs₀ (castLE (le_trans (le_add_of_nonneg_right zero_le_one)
        (le_max_right s (s₀ + 1))) u) (fracDerivL2 (by linarith : 0 ≤ s) v_Hs) := by
  ext k
  rw [fracLeibnizComm_coeff_eq_sub hs hs₀ u v k, sub_coeff, fracDerivL2_coeff, algebraMul_coeff,
    l1L2Mul_coeff]
  simp only [castLE_coeff, hv, fracDerivL2_coeff]

/-- Specialized fractional Leibniz commutator at $s_0 = s - 1$ for $s > N / 2 + 1$. -/
def fracLeibnizComm_sub_one {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (u : QPSobolev N s) (v : QPSobolev N (s - 1)) : QPSobolev N 0 :=
  fracLeibnizComm (by linarith [div_nonneg (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2)] : 1 < s)
    (by linarith : (N : ℝ) / 2 < s - 1)
    (castLE (by rw [sub_add_cancel, max_self]) u) (castLE (by rw [max_self]) v)

@[simp] lemma fracLeibnizComm_sub_one_coeff {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (u : QPSobolev N s) (v : QPSobolev N (s - 1)) (k : Fin N → ℤ) :
    (fracLeibnizComm_sub_one hs u v).coeff k =
      ∑' j : Fin N → ℤ,
        ((latticeNorm k ^ s - latticeNorm (k - j) ^ s : ℝ) : ℂ) * u.coeff j * v.coeff (k - j) := by
  rw [fracLeibnizComm_sub_one, fracLeibnizComm_coeff]; simp only [castLE_coeff]

private lemma norm_castLE_of_eq {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) (heq : s₁ = s₂) (u : QPSobolev N s₂) :
    ‖castLE hle u‖ = ‖u‖ := by subst heq; rw [castLE_refl]

/-- Specialized fractional Leibniz estimate at $s_0 = s - 1$ for $s > N / 2 + 1$:
$\|[D^s_x, u] v\|_{L^2_{qp}} \le 2 C_{N, s, s - 1} \|u\|_{H^s_{qp}} \|v\|_{H^{s - 1}_{qp}}$. -/
theorem norm_fracLeibnizComm_sub_one_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (u : QPSobolev N s) (v : QPSobolev N (s - 1)) :
    ‖fracLeibnizComm_sub_one hs u v‖ ≤ 2 * fracLeibnizConst N s (s - 1) * ‖u‖ * ‖v‖ := by
  have hle := norm_fracLeibnizComm_le
    (by linarith [div_nonneg (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2)] : 1 < s)
    (by linarith : (N : ℝ) / 2 < s - 1)
    (castLE (by rw [sub_add_cancel, max_self]) u) (castLE (by rw [max_self]) v)
  have hu1 := norm_castLE_of_eq (le_max_left s (s - 1 + 1)) (by rw [sub_add_cancel, max_self])
    (castLE (by rw [sub_add_cancel, max_self]) u)
  have hu2 := norm_castLE_of_eq (le_max_right s (s - 1 + 1)) (by rw [sub_add_cancel, max_self])
    (castLE (by rw [sub_add_cancel, max_self]) u)
  have hv1 := norm_castLE_of_eq (le_max_left (s - 1) (s - 1)) (by rw [max_self])
    (castLE (by rw [max_self]) v)
  have hu0 : ‖castLE (by rw [sub_add_cancel, max_self] : max s (s - 1 + 1) ≤ s) u‖ = ‖u‖ :=
    norm_castLE_of_eq _ (by rw [sub_add_cancel, max_self]) u
  have hv0 : ‖castLE (by rw [max_self] : max (s - 1) (s - 1) ≤ s - 1) v‖ = ‖v‖ :=
    norm_castLE_of_eq _ (by rw [max_self]) v
  rw [hu1, hu2, hv1] at hle
  rw [hu0, hv0] at hle
  exact hle.trans_eq (by ring)

end QPSobolev

end FractionalLeibniz

/-! ### Sobolev Interpolation -/

section Interpolation

namespace QPSobolev

variable {N : ℕ}

/-- Corrected Sobolev interpolation inequality: for
$0 \le p \le l$ with $0 < l$ and $u \in H^l_{qp}$,
$\|u\|_{H^p_{qp}} \le \|u\|_{H^l_{qp}}^{p / l} \|u\|_{L^2_{qp}}^{1 - p / l}$. -/
theorem norm_castLE_interpolation {p l : ℝ} (hp : 0 ≤ p) (hpl : p ≤ l) (hl : 0 < l)
    (u : QPSobolev N l) :
    ‖castLE hpl u‖ ≤ ‖u‖ ^ (p / l) * ‖toL2 hl.le u‖ ^ (1 - p / l) := by
  by_cases hp0 : p = 0
  · subst hp0; have heq : castLE hpl u = toL2 hl.le u := by ext k; simp [toL2_coeff]
    simp [heq]
  by_cases hpl_eq : p = l
  · subst hpl_eq; have heq : castLE hpl u = u := by ext k; simp
    simp [heq, div_self hl.ne']
  by_cases hu0 : u = 0
  · subst hu0
    simp [Real.zero_rpow (div_ne_zero hp0 hl.ne'),
      Real.zero_rpow (sub_ne_zero.mpr ((div_lt_one hl).mpr (lt_of_le_of_ne hpl hpl_eq)).ne')]
  have hθ0 : 0 < p / l := div_pos (lt_of_le_of_ne hp (Ne.symm hp0)) hl
  have hθ1 : 0 < 1 - p / l := sub_pos.mpr ((div_lt_one hl).mpr (lt_of_le_of_ne hpl hpl_eq))
  have hA_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have huL2_ne : toL2 hl.le u ≠ 0 := fun h ↦ hu0 (by
    ext k; simpa [toL2_coeff] using congrArg (fun w : QPSobolev N 0 ↦ w.coeff k) h)
  have hB_pos : 0 < ‖toL2 hl.le u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huL2_ne)
  let θ := p / l; let A := ‖u‖ ^ 2; let B := ‖toL2 hl.le u‖ ^ 2
  let a : (Fin N → ℤ) → ℝ := fun k ↦ jpBracket k ^ (2 * l) * ‖u.coeff k‖ ^ 2
  let b : (Fin N → ℤ) → ℝ := fun k ↦ ‖u.coeff k‖ ^ 2
  have hA_sum : ∑' k, a k = A := (norm_sq_eq u).symm
  have hB_sum : ∑' k, b k = B := by
    rw [show B = ∑' k, jpBracket k ^ (2 * (0 : ℝ)) * ‖(toL2 hl.le u).coeff k‖ ^ 2 from norm_sq_eq _]
    simp [b, toL2_coeff]
  have hpt (k : Fin N → ℤ) :
      jpBracket k ^ (2 * p) * ‖u.coeff k‖ ^ 2 / (A ^ θ * B ^ (1 - θ)) ≤
        θ * (a k / A) + (1 - θ) * (b k / B) := by
    have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le hθ1.le
      (div_nonneg (mul_nonneg (jpBracket_rpow_pos k (2 * l)).le (sq_nonneg _)) hA_pos.le :
        0 ≤ a k / A)
      (div_nonneg (sq_nonneg _) hB_pos.le : 0 ≤ b k / B) (add_sub_cancel θ 1)
    have hsplit : (a k / A) ^ θ * (b k / B) ^ (1 - θ) =
        jpBracket k ^ (2 * p) * ‖u.coeff k‖ ^ 2 / (A ^ θ * B ^ (1 - θ)) := by
      rw [Real.div_rpow (mul_nonneg (jpBracket_rpow_pos k (2 * l)).le (sq_nonneg _)) hA_pos.le,
        Real.div_rpow (sq_nonneg _) hB_pos.le, div_mul_div_comm]
      congr 1
      by_cases hck : ‖u.coeff k‖ = 0
      · rw [hck, sq, mul_zero, mul_zero, Real.zero_rpow hθ0.ne', zero_mul]; ring
      · have hck_pos : 0 < ‖u.coeff k‖ ^ 2 :=
          sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hck))
        rw [Real.mul_rpow (jpBracket_rpow_pos k (2 * l)).le hck_pos.le, mul_assoc,
          ← Real.rpow_add hck_pos, add_sub_cancel, Real.rpow_one,
          ← Real.rpow_mul (jpBracket_pos k).le, show 2 * l * θ = 2 * p from by
            dsimp [θ]; field_simp [hl.ne']]
    rwa [hsplit] at hy
  have hsum_L : Summable
      (fun k ↦ jpBracket k ^ (2 * p) * ‖u.coeff k‖ ^ 2 / (A ^ θ * B ^ (1 - θ))) :=
    ((castLE hpl u).summable_sq.mul_right (A ^ θ * B ^ (1 - θ))⁻¹).congr fun k ↦ by
      simp [castLE_coeff, div_eq_mul_inv]
  have hsum_R : Summable (fun k ↦ θ * (a k / A) + (1 - θ) * (b k / B)) :=
    ((u.summable_sq.div_const A).mul_left θ).add
      (((summable_norm_sq_of_nonneg hl.le u).div_const B).mul_left (1 - θ))
  have htsum := Summable.tsum_le_tsum hpt hsum_L hsum_R
  have hR_val : ∑' k, (θ * (a k / A) + (1 - θ) * (b k / B)) = 1 := by
    rw [((u.summable_sq.div_const A).mul_left θ).tsum_add
        (((summable_norm_sq_of_nonneg hl.le u).div_const B).mul_left (1 - θ)),
      tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const, hA_sum, hB_sum,
      div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, add_sub_cancel]
  have hL_val : ∑' k, jpBracket k ^ (2 * p) * ‖u.coeff k‖ ^ 2 / (A ^ θ * B ^ (1 - θ)) =
      ‖castLE hpl u‖ ^ 2 / (A ^ θ * B ^ (1 - θ)) := by
    rw [tsum_div_const, norm_sq_eq]; congr 1; congr 1; ext k; simp
  rw [hR_val, hL_val, div_le_one (mul_pos (Real.rpow_pos_of_pos hA_pos _)
    (Real.rpow_pos_of_pos hB_pos _))] at htsum
  have hrhs_sq : (‖u‖ ^ θ * ‖toL2 hl.le u‖ ^ (1 - θ)) ^ 2 = A ^ θ * B ^ (1 - θ) := by
    dsimp [A, B]
    rw [mul_pow, ← Real.rpow_two (‖u‖ ^ θ), ← Real.rpow_two (‖toL2 hl.le u‖ ^ (1 - θ)),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm θ 2, mul_comm (1 - θ) 2, Real.rpow_mul (norm_nonneg _),
      Real.rpow_mul (norm_nonneg _), Real.rpow_two, Real.rpow_two]
  rw [← hrhs_sq] at htsum
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (by simpa [sq] using htsum)

/-- Counterexample refuting `\label{InterpolationInequality}` for $p < 0$: with $N = 2$,
$l = 2 > N/2$, $p = -2$, and $u(x) = 1 + \cos x$,
$\|u\|_{H^2}^{-1} \|u\|_{L^2}^2 = (3/2)/\sqrt{3} < \sqrt{9/8} = \|u\|_{H^{-2}}$. -/
theorem exists_counterexample_interpolation_neg_p :
    ∃ (N : ℕ) (_ : 2 ≤ N) (l p : ℝ) (hl : (N : ℝ) / 2 < l) (hpl : p ≤ l) (u : QPSobolev N l),
      ‖u‖ ^ (p / l) * ‖toL2 (nonneg_of_div_two_lt hl) u‖ ^ (1 - p / l) <
        ‖castLE hpl u‖ := by
  let S : Finset (Fin 2 → ℤ) := {0, ![1, 0], ![-1, 0]}
  let c : (Fin 2 → ℤ) → ℂ := fun k ↦
    if k = 0 then (1 : ℂ) else if k = ![1, 0] ∨ k = ![-1, 0] then (1 / 2 : ℂ) else 0
  have hc_supp : ∀ k, k ∉ S → c k = 0 := fun k hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [c, hk.1, hk.2.1, hk.2.2]
  have hc_herm : ∀ k : Fin 2 → ℤ, c (-k) = star (c k) := fun k ↦ by
    by_cases h0 : k = 0
    · subst h0; simp [c]
    · by_cases h1 : k = ![1, 0]
      · subst h1
        have hn : -(![1, 0] : Fin 2 → ℤ) = ![-1, 0] := by decide
        have hn0 : ![-1, 0] ≠ (0 : Fin 2 → ℤ) := by decide
        have h10 : ![1, 0] ≠ (0 : Fin 2 → ℤ) := by decide
        simp [c, hn, hn0, h10]
      · by_cases h2 : k = ![-1, 0]
        · subst h2
          have hm : -(![-1, 0] : Fin 2 → ℤ) = ![1, 0] := by decide
          have hn0 : ![1, 0] ≠ (0 : Fin 2 → ℤ) := by decide
          have h20 : ![-1, 0] ≠ (0 : Fin 2 → ℤ) := by decide
          simp [c, hm, hn0, h20]
        · have hn0 : -k ≠ 0 := by rwa [neg_ne_zero]
          have hn1 : -k ≠ ![1, 0] := fun h ↦ h2 (by rw [← neg_neg k, h]; decide)
          have hn2 : -k ≠ ![-1, 0] := fun h ↦ h1 (by rw [← neg_neg k, h]; decide)
          simp [c, h0, h1, h2, hn0, hn1, hn2]
  let u : QPSobolev 2 2 := ofFinset S c hc_supp hc_herm
  have hnorm_formula (s : ℝ) (hs : s ≤ 2) : ‖castLE hs u‖ ^ 2 = 1 + (2 : ℝ) ^ (s - 1) := by
    rw [norm_sq_eq, tsum_eq_sum (s := S) fun k hk ↦ by
      simp [u, castLE_coeff, ofFinset_coeff, hc_supp k hk]]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hjp1 : jpBracket (![1, 0] : Fin 2 → ℤ) = Real.sqrt 2 := by
      rw [jpBracket_def, latticeNormSq_def, Fin.sum_univ_two]; norm_num
    have hjp_m1 : jpBracket (![-1, 0] : Fin 2 → ℤ) = Real.sqrt 2 := by
      rw [jpBracket_def, latticeNormSq_def, Fin.sum_univ_two]; norm_num
    have h2s : Real.sqrt 2 ^ (2 * s) = (2 : ℝ) ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hc0 : ‖(castLE hs u).coeff 0‖ = 1 := by simp [u, castLE_coeff, ofFinset_coeff, c]
    have hc1 : ‖(castLE hs u).coeff ![1, 0]‖ = 1 / 2 := by
      simp [u, castLE_coeff, ofFinset_coeff, c, show (![1, 0] : Fin 2 → ℤ) ≠ 0 by decide]
    have hcm1 : ‖(castLE hs u).coeff ![-1, 0]‖ = 1 / 2 := by
      simp [u, castLE_coeff, ofFinset_coeff, c, show (![-1, 0] : Fin 2 → ℤ) ≠ 0 by decide]
    rw [jpBracket_zero, Real.one_rpow, hc0, one_pow, mul_one, hjp1, hjp_m1, h2s, hc1, hcm1]
    have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = 1 + (s - 1) by ring]
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [hpow]; ring
  have h2 : ‖u‖ ^ 2 = 3 := by
    have h := hnorm_formula 2 le_rfl; rw [castLE_refl] at h; simpa using h.trans (by norm_num)
  have h0 : ‖toL2 (by norm_num : (0 : ℝ) ≤ 2) u‖ ^ 2 = 3 / 2 := by
    have h := hnorm_formula 0 (by norm_num)
    have hcast : castLE (by norm_num : (0 : ℝ) ≤ 2) u = toL2 (by norm_num : (0 : ℝ) ≤ 2) u := by
      ext k; simp [toL2_coeff]
    rw [hcast, zero_sub, Real.rpow_neg zero_le_two, Real.rpow_one] at h; linarith
  have hm2 : ‖castLE (by norm_num : (-2 : ℝ) ≤ 2) u‖ ^ 2 = 9 / 8 := by
    have h := hnorm_formula (-2) (by norm_num)
    rw [show (-2 : ℝ) - 1 = -(3 : ℝ) by norm_num, Real.rpow_neg zero_le_two] at h
    linarith [show ((2 : ℝ) ^ (3 : ℝ))⁻¹ = 1 / 8 by norm_num]
  refine ⟨2, le_rfl, 2, -2, by norm_num, by norm_num, u, ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [show ((-2 : ℝ) / 2) = -1 by norm_num, show (1 - (-1 : ℝ)) = 2 by norm_num,
    Real.rpow_neg (norm_nonneg _), Real.rpow_one, Real.rpow_two, mul_pow, inv_pow, h2, h0, hm2]
  norm_num

end QPSobolev

end Interpolation

/-! ### Appendix A Identities -/

section AppendixA

namespace QPSobolev

variable {N : ℕ}

private lemma summable_l1_l2_l2 {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀)
    (f : QPSobolev N s₀) (g h : QPSobolev N 0) :
    Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦
      f.coeff p.2 * g.coeff (p.1 - p.2) * h.coeff (-p.1)) := by
  let F : (Fin N → ℤ) × (Fin N → ℤ) → ℝ := fun q ↦
    ‖f.coeff q.1‖ * ((1 / 2 : ℝ) * (‖g.coeff (q.2 - q.1)‖ ^ 2 + ‖h.coeff (-q.2)‖ ^ 2))
  have hg : Summable (fun k : Fin N → ℤ ↦ ‖g.coeff k‖ ^ 2) := summable_norm_sq_of_nonneg le_rfl g
  have hh : Summable (fun k : Fin N → ℤ ↦ ‖h.coeff (-k)‖ ^ 2) :=
    (Equiv.neg (Fin N → ℤ)).summable_iff.mpr (summable_norm_sq_of_nonneg le_rfl h)
  have hgsq : ‖g‖ ^ 2 = ∑' m, ‖g.coeff m‖ ^ 2 := by rw [norm_sq_eq]; simp
  have hhsq : ‖h‖ ^ 2 = ∑' m, ‖h.coeff m‖ ^ 2 := by rw [norm_sq_eq]; simp
  have hF_in (j : Fin N → ℤ) : Summable (fun k ↦ F (j, k)) :=
    ((((Equiv.subRight j).summable_iff.mpr hg).add hh).mul_left (1 / 2 : ℝ)).mul_left ‖f.coeff j‖
  have hF_t (j : Fin N → ℤ) :
      (∑' k, F (j, k)) = ‖f.coeff j‖ * ((1 / 2 : ℝ) * (‖g‖ ^ 2 + ‖h‖ ^ 2)) := by
    have hg_s : Summable (fun k ↦ ‖g.coeff (k - j)‖ ^ 2) :=
      (Equiv.subRight j).summable_iff.mpr hg
    have hg_t : ∑' k, ‖g.coeff (k - j)‖ ^ 2 = ‖g‖ ^ 2 :=
      ((Equiv.subRight j).tsum_eq (fun m ↦ ‖g.coeff m‖ ^ 2)).trans hgsq.symm
    have hh_t : ∑' k, ‖h.coeff (-k)‖ ^ 2 = ‖h‖ ^ 2 :=
      ((Equiv.neg (Fin N → ℤ)).tsum_eq (fun m ↦ ‖h.coeff m‖ ^ 2)).trans hhsq.symm
    dsimp [F]; rw [tsum_mul_left, tsum_mul_left, hg_s.tsum_add hh, hg_t, hh_t]
  have hF_sum : Summable (fun j ↦ ∑' k, F (j, k)) :=
    ((summable_norm_coeff hs₀ f).mul_right ((1 / 2 : ℝ) * (‖g‖ ^ 2 + ‖h‖ ^ 2))).congr
      fun j ↦ (hF_t j).symm
  have hF : Summable F :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (norm_nonneg _) (by positivity)).mpr ⟨hF_in, hF_sum⟩
  refine Summable.of_norm_bounded ((Equiv.prodComm (Fin N → ℤ) (Fin N → ℤ)).summable_iff.mpr hF)
    fun p ↦ ?_
  change ‖f.coeff p.2 * g.coeff (p.1 - p.2) * h.coeff (-p.1)‖ ≤ F (p.2, p.1)
  dsimp [F]; rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖g.coeff (p.1 - p.2)‖ - ‖h.coeff (-p.1)‖)]) (norm_nonneg _)

/-! #### Trilinear Product Symmetry -/

/-- Trilinear Fourier pairing symmetry: for $s > N / 2$ and
$u, v, w \in H^s_{qp}$,
$\sum_k \widehat{uv}(k) \hat{w}(-k) = \sum_k \hat{u}(k) \widehat{vw}(-k) =
\sum_k \hat{v}(k) \widehat{uw}(-k)$. -/
theorem tsum_algebraMul_coeff_mul_neg_eq {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v w : QPSobolev N s) :
    (∑' k : Fin N → ℤ, (algebraMul hs u v).coeff k * w.coeff (-k) =
        ∑' k : Fin N → ℤ, u.coeff k * (algebraMul hs v w).coeff (-k)) ∧
      (∑' k : Fin N → ℤ, u.coeff k * (algebraMul hs v w).coeff (-k) =
        ∑' k : Fin N → ℤ, v.coeff k * (algebraMul hs u w).coeff (-k)) := by
  have hL (a b : QPSobolev N s) :
      ∑' k : Fin N → ℤ, a.coeff k * b.coeff (-k) = (algebraMul hs a b).coeff 0 := by
    simp [algebraMul_coeff]
  exact ⟨by rw [hL (algebraMul hs u v) w, algebraMul_assoc, ← hL u (algebraMul hs v w)],
    by rw [hL u (algebraMul hs v w), ← algebraMul_assoc, algebraMul_comm hs u v, algebraMul_assoc,
      ← hL v (algebraMul hs u w)]⟩

/-- Fourier pairing symmetry for `l1L2Mul`: for $s_0 > N / 2$,
$f \in H^{s_0}_{qp}$, and $g, h \in L^2_{qp}$,
$\sum_k \widehat{fg}(k) \hat{h}(-k) = \sum_k \hat{g}(k) \widehat{fh}(-k)$. -/
theorem tsum_l1L2Mul_coeff_mul_neg {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀)
    (f : QPSobolev N s₀) (g h : QPSobolev N 0) :
    ∑' k : Fin N → ℤ, (l1L2Mul hs₀ f g).coeff k * h.coeff (-k) =
      ∑' k : Fin N → ℤ, g.coeff k * (l1L2Mul hs₀ f h).coeff (-k) := by
  have hS := summable_l1_l2_l2 hs₀ f g h
  let e : (Fin N → ℤ) × (Fin N → ℤ) ≃ (Fin N → ℤ) × (Fin N → ℤ) :=
    ⟨fun p ↦ (p.1 + p.2, p.2), fun p ↦ (p.1 - p.2, p.2),
     fun p ↦ Prod.ext (add_sub_cancel_right _ _) rfl, fun p ↦ Prod.ext (sub_add_cancel _ _) rfl⟩
  have hSe : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦
      f.coeff p.2 * g.coeff p.1 * h.coeff (-(p.1 + p.2))) :=
    (e.summable_iff.mpr hS).congr fun p ↦ by simp [e]
  calc ∑' k, (l1L2Mul hs₀ f g).coeff k * h.coeff (-k)
      = ∑' k, ∑' j, f.coeff j * g.coeff (k - j) * h.coeff (-k) :=
        tsum_congr fun k ↦ by rw [l1L2Mul_coeff, ← tsum_mul_right]
    _ = ∑' p : (Fin N → ℤ) × (Fin N → ℤ), f.coeff p.2 * g.coeff (p.1 - p.2) * h.coeff (-p.1) :=
        (hS.tsum_prod' (fun k ↦ hS.comp_injective (Prod.mk_right_injective k))).symm
    _ = ∑' p : (Fin N → ℤ) × (Fin N → ℤ), f.coeff p.2 * g.coeff p.1 * h.coeff (-(p.1 + p.2)) := by
        rw [← e.tsum_eq]; exact tsum_congr fun p ↦ by simp [e]
    _ = ∑' m, ∑' j, f.coeff j * g.coeff m * h.coeff (-(m + j)) :=
        hSe.tsum_prod' (fun m ↦ hSe.comp_injective (Prod.mk_right_injective m))
    _ = ∑' m, g.coeff m * (l1L2Mul hs₀ f h).coeff (-m) := by
        refine tsum_congr fun m ↦ ?_
        rw [l1L2Mul_coeff, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [show -m - j = -(m + j) by abel]; ring

/-- Self-adjointness of multiplication by $f \in H^{s_0}_{qp}$ ($s_0 > N / 2$) on $L^2_{qp}$:
$\langle f g, h \rangle_{L^2_{qp}} = \langle g, f h \rangle_{L^2_{qp}}$. -/
theorem inner_l1L2Mul_left {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀)
    (f : QPSobolev N s₀) (g h : QPSobolev N 0) :
    ⟪l1L2Mul hs₀ f g, h⟫_ℝ = ⟪g, l1L2Mul hs₀ f h⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← tsum_coeff_mul_neg_zero, ← tsum_coeff_mul_neg_zero]
  exact tsum_l1L2Mul_coeff_mul_neg hs₀ f g h

/-! #### Vanishing of Power-Derivative Pairings -/

/-- Vanishing of power-derivative Fourier pairings: for $s > N / 2 + 1$,
$u \in H^s_{qp}$, and $n \in \mathbb{N}$,
$\sum_k \widehat{u^n}(k) \widehat{\partial_x u}(-k) = 0$. -/
theorem tsum_algebraPow_mul_derivOp_eq_zero {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u : QPSobolev N s) (n : ℕ) :
    ∑' k : Fin N → ℤ,
      (algebraPow (lt_trans (lt_add_one _) hs) u n).coeff k * (derivOp α u).coeff (-k) = 0 := by
  have h0 := congrArg (fun w : QPSobolev N (s - 1) ↦ w.coeff 0) (derivOp_algebraPow hs α u n)
  rw [derivOp_coeff, freqDot_zero, Complex.ofReal_zero, mul_zero, zero_mul, smul_coeff,
    algebraMul_coeff] at h0
  simp only [castLE_coeff, zero_sub] at h0
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
  exact (mul_eq_zero.mp h0.symm).resolve_left hne

/-- $L^2_{qp}$ inner product form of `\label{Appendix2Id1}` for $s > N / 2 + 1$. -/
theorem inner_algebraPow_derivOp_eq_zero {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u : QPSobolev N s) (n : ℕ) :
    ⟪toL2 (nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (algebraPow (lt_trans (lt_add_one _) hs) u n),
      toL2 (nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)) (derivOp α u)⟫_ℝ = 0 := by
  apply Complex.ofReal_injective
  rw [← tsum_coeff_mul_neg_zero, Complex.ofReal_zero]
  simpa only [toL2_coeff] using tsum_algebraPow_mul_derivOp_eq_zero hs α u n

private def hasFreqBound {s : ℝ} (α : Fin N → ℝ) (B : ℝ) (w : QPSobolev N s) : Prop :=
  ∀ k : Fin N → ℤ, B ≤ |freqDot α k| → w.coeff k = 0

private lemma hasFreqBound_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    {Ba Bb : ℝ} {a b : QPSobolev N s} (ha : hasFreqBound α Ba a) (hb : hasFreqBound α Bb b) :
    hasFreqBound α (Ba + Bb) (algebraMul hs a b) := fun k hk ↦ by
  rw [algebraMul_coeff]
  have h0 : ∀ j : Fin N → ℤ, a.coeff j * b.coeff (k - j) = 0 := fun j ↦ by
    by_cases hja : Ba ≤ |freqDot α j|
    · rw [ha j hja, zero_mul]
    · by_cases hjb : Bb ≤ |freqDot α (k - j)|
      · rw [hb (k - j) hjb, mul_zero]
      · push Not at hja hjb
        have htri : |freqDot α k| ≤ |freqDot α j| + |freqDot α (k - j)| := by
          have hadd := freqDot_add α j (k - j)
          rw [add_sub_cancel] at hadd
          rw [hadd]; exact abs_add_le (freqDot α j) (freqDot α (k - j))
        linarith
  rw [tsum_congr h0, tsum_zero]

private def truncFreqDeriv {s : ℝ} (α : Fin N → ℝ) (B : ℝ) : QPSobolev N s →L[ℝ] QPSobolev N s :=
  ofMultiplier (fun k ↦ if |freqDot α k| < B then Complex.I * (freqDot α k : ℂ) else 0)
    (max B 0) (le_max_right B 0)
    (fun k ↦ by simp only [freqDot_neg, abs_neg]; split_ifs <;>
      simp [Complex.conj_I, Complex.conj_ofReal])
    (fun k ↦ by
      split_ifs with hk
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hk.le.trans (le_max_left B 0)) (jpBracket_rpow_pos k s).le
      · simp only [norm_zero, mul_zero]
        exact mul_nonneg (le_max_right B 0) (jpBracket_rpow_pos k s).le)

private lemma truncFreqDeriv_coeff_of_bound {s : ℝ} (α : Fin N → ℝ) {Ba B : ℝ} (hB : Ba ≤ B)
    {w : QPSobolev N s} (hw : hasFreqBound α Ba w) (k : Fin N → ℤ) :
    (truncFreqDeriv α B w).coeff k = Complex.I * (freqDot α k : ℂ) * w.coeff k := by
  rw [truncFreqDeriv, ofMultiplier_coeff]
  split_ifs with hk
  · rfl
  · rw [hw k (hB.trans (not_lt.mp hk)), mul_zero, mul_zero]

private lemma truncFreqDeriv_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    {Ba Bb B : ℝ} (hB : Ba + Bb ≤ B) {a b : QPSobolev N s}
    (ha : hasFreqBound α Ba a) (hb : hasFreqBound α Bb b)
    (hBa : Ba ≤ B) (hBb : Bb ≤ B) :
    truncFreqDeriv α B (algebraMul hs a b) =
      algebraMul hs (truncFreqDeriv α B a) b + algebraMul hs a (truncFreqDeriv α B b) := by
  ext k
  have hL : (truncFreqDeriv α B (algebraMul hs a b)).coeff k =
      (if |freqDot α k| < B then Complex.I * (freqDot α k : ℂ) else 0) *
        (algebraMul hs a b).coeff k := by
    rw [truncFreqDeriv, ofMultiplier_coeff]
  rw [add_coeff, hL, algebraMul_coeff, algebraMul_coeff, algebraMul_coeff]
  have h1 := summable_conv_term (truncFreqDeriv α B a).coeff b.coeff
    (summable_norm_coeff hs _) (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) _) k
  have h2 := summable_conv_term a.coeff (truncFreqDeriv α B b).coeff
    (summable_norm_coeff hs _) (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) _) k
  rw [← h1.tsum_add h2]
  split_ifs with hk
  · rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    rw [truncFreqDeriv_coeff_of_bound α hBa ha j, truncFreqDeriv_coeff_of_bound α hBb hb (k - j),
      show freqDot α k = freqDot α j + freqDot α (k - j) by rw [← freqDot_add, add_sub_cancel],
      Complex.ofReal_add]
    ring
  · have hzero (j : Fin N → ℤ) :
        (truncFreqDeriv α B a).coeff j * b.coeff (k - j) +
          a.coeff j * (truncFreqDeriv α B b).coeff (k - j) = 0 := by
      rw [truncFreqDeriv_coeff_of_bound α hBa ha j, truncFreqDeriv_coeff_of_bound α hBb hb (k - j)]
      by_cases hja : Ba ≤ |freqDot α j|
      · simp [ha j hja]
      · by_cases hjb : Bb ≤ |freqDot α (k - j)|
        · simp [hb (k - j) hjb]
        · push Not at hja hjb
          have htri : |freqDot α k| ≤ |freqDot α j| + |freqDot α (k - j)| := by
            have hadd := freqDot_add α j (k - j); rw [add_sub_cancel] at hadd
            rw [hadd]; exact abs_add_le (freqDot α j) (freqDot α (k - j))
          linarith [not_lt.mp hk]
    rw [zero_mul, tsum_congr hzero, tsum_zero]

private lemma truncFreqDeriv_algebraPow_eq {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    {n_cut : ℝ} (hn : 0 < n_cut) (u : QPSobolev N s) (m : ℕ) :
    let B := ((m + 1 : ℕ) : ℝ) * n_cut + 1
    truncFreqDeriv α B (algebraPow hs (chiTrunc α n_cut u) (m + 1)) =
      ((m : ℝ) + 1) • algebraMul hs (algebraPow hs (chiTrunc α n_cut u) m)
        (chiDerivOp α n_cut u) := by
  intro B
  let v := chiTrunc α n_cut u
  have hv_b : hasFreqBound α n_cut v := fun k hk ↦ by simp [v, chiTrunc_coeff, not_lt.mpr hk]
  have hnB : n_cut ≤ B := by
    dsimp [B]; push_cast; nlinarith [hn, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hv_d : truncFreqDeriv α B v = chiDerivOp α n_cut u := by
    ext k; rw [truncFreqDeriv, ofMultiplier_coeff, chiDerivOp_coeff]
    simp only [v, chiTrunc_coeff]
    by_cases h1 : |freqDot α k| < B <;> by_cases h2 : |freqDot α k| < n_cut
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (lt_of_lt_of_le h2 hnB) h1
    · simp [h1, h2]
  have hsupp : ∀ r : ℕ, hasFreqBound α ((r : ℝ) * n_cut + 1) (algebraPow hs v r) := fun r ↦ by
    induction r with
    | zero =>
      intro k hk; rw [algebraPow_zero, constOne_coeff]
      split_ifs with h0
      · exfalso; rw [h0, freqDot_zero, abs_zero] at hk; simp at hk; linarith
      · rfl
    | succ r ih =>
      rw [algebraPow_succ, show ((r + 1 : ℕ) : ℝ) * n_cut + 1 = ((r : ℝ) * n_cut + 1) + n_cut
        from by push_cast; ring]
      exact hasFreqBound_algebraMul hs α ih hv_b
  have hind : ∀ r : ℕ, r ≤ m → truncFreqDeriv α B (algebraPow hs v (r + 1)) =
      ((r : ℝ) + 1) • algebraMul hs (algebraPow hs v r) (chiDerivOp α n_cut u) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hr_le : ((0 : ℝ) * n_cut + 1) + n_cut ≤ B := by
        dsimp [B]; push_cast; nlinarith [hn, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h0b : hasFreqBound α ((0 : ℝ) * n_cut + 1) (algebraPow hs v 0) := by
        simpa using hsupp 0
      have h0d : truncFreqDeriv α B (algebraPow hs v 0) = 0 := by
        ext k; rw [truncFreqDeriv, ofMultiplier_coeff, algebraPow_zero, constOne_coeff, zero_coeff]
        by_cases hk0 : k = 0 <;> simp [hk0]
      rw [algebraPow_succ, truncFreqDeriv_algebraMul hs α hr_le h0b hv_b
        (by linarith) hnB, h0d, zero_algebraMul, zero_add, hv_d]; simp
    | succ r ih =>
      intro hr
      have hm : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
      have hr_le : (((r + 1 : ℕ) : ℝ) * n_cut + 1) + n_cut ≤ B := by
        dsimp [B]; push_cast; nlinarith [hn]
      have hBa : ((r + 1 : ℕ) : ℝ) * n_cut + 1 ≤ B := by linarith
      have hih := ih (Nat.le_of_succ_le hr)
      rw [algebraPow_succ, truncFreqDeriv_algebraMul hs α hr_le (hsupp (r + 1)) hv_b
        hBa hnB, hih, hv_d]
      have hterm : algebraMul hs
          (((r : ℝ) + 1) • algebraMul hs (algebraPow hs v r) (chiDerivOp α n_cut u)) v =
          ((r : ℝ) + 1) • algebraMul hs (algebraPow hs v (r + 1)) (chiDerivOp α n_cut u) := by
        rw [smul_algebraMul, algebraMul_assoc, algebraMul_comm hs (chiDerivOp α n_cut u) v,
          ← algebraMul_assoc, algebraPow_succ]
      rw [hterm]
      nth_rw 2 [← one_smul ℝ (algebraMul hs (algebraPow hs v (r + 1)) (chiDerivOp α n_cut u))]
      rw [← add_smul]; simp [Nat.cast_add]
  exact hind m le_rfl

/-- Vanishing of truncated power-derivative pairings for all $s > N / 2$:
if $v = \chi_n u$, then $\langle v^m, \chi_n \partial_x v \rangle_{L^2_{qp}} = 0$. -/
theorem inner_algebraPow_chiDerivOp_eq_zero {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (α : Fin N → ℝ) (n_cut : ℝ) (u : QPSobolev N s) (m : ℕ) :
    ⟪toL2 (nonneg_of_div_two_lt hs) (algebraPow hs (chiTrunc α n_cut u) m),
      chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs) (chiTrunc α n_cut u))⟫_ℝ = 0 := by
  by_cases hn : n_cut ≤ 0
  · have hz : chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs) (chiTrunc α n_cut u)) = 0 := by
      ext k; simp [chiDerivOp_coeff, not_lt.mpr (hn.trans (abs_nonneg _))]
    rw [hz, inner_zero_right]
  · push Not at hn
    apply Complex.ofReal_injective
    rw [← tsum_coeff_mul_neg_zero, Complex.ofReal_zero]
    have htsum_eq :
        ∑' k : Fin N → ℤ, (toL2 (nonneg_of_div_two_lt hs)
            (algebraPow hs (chiTrunc α n_cut u) m)).coeff k *
          (chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs)
            (chiTrunc α n_cut u))).coeff (-k) =
        (algebraMul hs (algebraPow hs (chiTrunc α n_cut u) m)
          (chiDerivOp α n_cut u)).coeff 0 := by
      rw [algebraMul_coeff]; refine tsum_congr fun k ↦ ?_
      rw [toL2_coeff, zero_sub]; congr 1
      simp only [chiDerivOp_coeff, toL2_coeff, chiTrunc_coeff]; split_ifs <;> rfl
    rw [htsum_eq]
    have h0 := congrArg (fun w : QPSobolev N s ↦ w.coeff 0)
      (truncFreqDeriv_algebraPow_eq hs α hn u m)
    rw [smul_coeff] at h0
    have hleft : (truncFreqDeriv α (((m + 1 : ℕ) : ℝ) * n_cut + 1)
        (algebraPow hs (chiTrunc α n_cut u) (m + 1))).coeff 0 = 0 := by
      rw [truncFreqDeriv, ofMultiplier_coeff]; simp
    rw [hleft] at h0
    have hne : (((m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (m : ℝ) + 1 ≠ 0)
    exact (mul_eq_zero.mp h0.symm).resolve_left hne

/-- $n = 2$ specialization of `\label{Appendix2Id1}` for truncated functions:
$\langle \chi_n ((\chi_n u)(\chi_n \partial_x u)), u \rangle_{L^2_{qp}} = 0$ for $s > N / 2$. -/
theorem inner_algebraMul_self_chiDerivOp_eq_zero {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (α : Fin N → ℝ) (n_cut : ℝ) (u : QPSobolev N s) :
    ⟪chiTrunc α n_cut (l1L2Mul hs (chiTrunc α n_cut u)
        (chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs) u))),
      toL2 (nonneg_of_div_two_lt hs) u⟫_ℝ = 0 := by
  let v := chiTrunc α n_cut u
  have hv_trunc : chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs) u) =
      chiDerivOp α n_cut (toL2 (nonneg_of_div_two_lt hs) v) := by
    ext k; simp only [chiDerivOp_coeff, toL2_coeff, v, chiTrunc_coeff]; split_ifs <;> rfl
  have hct : chiTrunc α n_cut (toL2 (nonneg_of_div_two_lt hs) u) =
      toL2 (nonneg_of_div_two_lt hs) v := by
    ext k; simp [toL2_coeff, v, chiTrunc_coeff]
  rw [inner_chiTrunc_left, hct, hv_trunc, inner_l1L2Mul_left, real_inner_comm]
  have hmul : l1L2Mul hs v (toL2 (nonneg_of_div_two_lt hs) v) =
      toL2 (nonneg_of_div_two_lt hs) (algebraPow hs v 2) := by
    ext k; simp [algebraPow_succ, algebraPow_zero]
  rw [hmul]
  exact inner_algebraPow_chiDerivOp_eq_zero hs α n_cut u 2

/-! #### Integration by Parts -/

private lemma tsum_l1L2Mul_freqDeriv_symm {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀)
    (α : Fin N → ℝ) (v : QPSobolev N (s₀ + 1)) (w dw : QPSobolev N 0)
    (hdw : ∀ k : Fin N → ℤ, dw.coeff k = Complex.I * (freqDot α k : ℂ) * w.coeff k) :
    ∑' k : Fin N → ℤ, (l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v) dw).coeff k *
        w.coeff (-k) =
      -(1 / 2 : ℂ) * ∑' k : Fin N → ℤ,
        (l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) w).coeff k *
          w.coeff (-k) := by
  let v₀ := castLE (by linarith : s₀ ≤ s₀ + 1) v
  let dv := derivOp α v
  have hS1 := summable_l1_l2_l2 hs₀ v₀ dw w
  have hS2 := summable_l1_l2_l2 (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) dv w w
  let e : (Fin N → ℤ) × (Fin N → ℤ) ≃ (Fin N → ℤ) × (Fin N → ℤ) :=
    ⟨fun p ↦ (p.2 - p.1, p.2), fun p ↦ (p.2 - p.1, p.2),
     fun p ↦ Prod.ext (by simp [sub_sub_cancel]) rfl,
     fun p ↦ Prod.ext (by simp [sub_sub_cancel]) rfl⟩
  have hSe : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦
      v₀.coeff p.2 * dw.coeff (-p.1) * w.coeff (p.1 - p.2)) :=
    (e.summable_iff.mpr hS1).congr fun p ↦ by
      dsimp [e]
      rw [show p.2 - p.1 - p.2 = -p.1 by abel, show -(p.2 - p.1) = p.1 - p.2 by abel]
  have hLHS : ∑' k, (l1L2Mul hs₀ v₀ dw).coeff k * w.coeff (-k) =
      ∑' p : (Fin N → ℤ) × (Fin N → ℤ), v₀.coeff p.2 * dw.coeff (p.1 - p.2) * w.coeff (-p.1) :=
    (tsum_congr fun k ↦ by rw [l1L2Mul_coeff, ← tsum_mul_right]).trans
      (hS1.tsum_prod' (fun k ↦ hS1.comp_injective (Prod.mk_right_injective k))).symm
  have hLHS_e : ∑' k, (l1L2Mul hs₀ v₀ dw).coeff k * w.coeff (-k) =
      ∑' p : (Fin N → ℤ) × (Fin N → ℤ), v₀.coeff p.2 * dw.coeff (-p.1) * w.coeff (p.1 - p.2) := by
    rw [hLHS, ← e.tsum_eq]
    exact tsum_congr fun p ↦ by
      rw [show (e p).1 - (e p).2 = -p.1 from by dsimp [e]; abel,
        show -(e p).1 = p.1 - p.2 from by dsimp [e]; abel]; rfl
  have hRHS : ∑' k, (l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) dv w).coeff k *
        w.coeff (-k) =
      ∑' p : (Fin N → ℤ) × (Fin N → ℤ), dv.coeff p.2 * w.coeff (p.1 - p.2) * w.coeff (-p.1) :=
    (tsum_congr fun k ↦ by rw [l1L2Mul_coeff, ← tsum_mul_right]).trans
      (hS2.tsum_prod' (fun k ↦ hS2.comp_injective (Prod.mk_right_injective k))).symm
  have hdouble :
      (2 : ℂ) * ∑' k, (l1L2Mul hs₀ v₀ dw).coeff k * w.coeff (-k) =
        -(∑' k, (l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) dv w).coeff k *
          w.coeff (-k)) := by
    rw [two_mul]
    conv_lhs => arg 1; rw [hLHS]
    conv_lhs => arg 2; rw [hLHS_e]
    rw [← hS1.tsum_add hSe, hRHS, ← tsum_neg]
    refine tsum_congr fun p ↦ ?_
    rw [hdw (p.1 - p.2), hdw (-p.1)]
    have hdot : freqDot α (p.1 - p.2) + freqDot α (-p.1) = -freqDot α p.2 := by
      rw [← freqDot_add, show p.1 - p.2 + -p.1 = -p.2 by abel, freqDot_neg]
    have hdv_p : dv.coeff p.2 = Complex.I * (freqDot α p.2 : ℂ) * v₀.coeff p.2 := by
      simp [dv, derivOp_coeff, v₀, castLE_coeff]
    have hlin : (freqDot α (p.1 - p.2) : ℂ) + (freqDot α (-p.1) : ℂ) = -(freqDot α p.2 : ℂ) := by
      rw [← Complex.ofReal_add, hdot, Complex.ofReal_neg]
    rw [hdv_p]
    calc v₀.coeff p.2 * (Complex.I * (freqDot α (p.1 - p.2) : ℂ) * w.coeff (p.1 - p.2)) *
          w.coeff (-p.1) +
        v₀.coeff p.2 * (Complex.I * (freqDot α (-p.1) : ℂ) * w.coeff (-p.1)) * w.coeff (p.1 - p.2)
        = Complex.I * ((freqDot α (p.1 - p.2) : ℂ) + (freqDot α (-p.1) : ℂ)) *
            v₀.coeff p.2 * w.coeff (p.1 - p.2) * w.coeff (-p.1) := by ring
      _ = -(Complex.I * (freqDot α p.2 : ℂ) * v₀.coeff p.2 *
            w.coeff (p.1 - p.2) * w.coeff (-p.1)) := by rw [hlin]; ring
  calc ∑' k, (l1L2Mul hs₀ v₀ dw).coeff k * w.coeff (-k)
      = (1 / 2 : ℂ) * ((2 : ℂ) * ∑' k, (l1L2Mul hs₀ v₀ dw).coeff k * w.coeff (-k)) := by ring
    _ = -(1 / 2 : ℂ) * ∑' k, (l1L2Mul _ dv w).coeff k * w.coeff (-k) := by rw [hdouble]; ring

/-- Bilinear integration by parts in Fourier space: for
$s_0 > N / 2$, $v \in H^{s_0 + 1}_{qp}$, and $u \in H^1_{qp}$,
$\sum_k \widehat{v \partial_x u}(k) \hat{u}(-k) =
-\frac{1}{2} \sum_k \widehat{v_x u}(k) \hat{u}(-k)$. -/
theorem tsum_mul_derivOp_eq {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (α : Fin N → ℝ)
    (v : QPSobolev N (s₀ + 1)) (u : QPSobolev N 1) :
    ∑' k : Fin N → ℤ,
        (l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v)
          (toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1) (derivOp α u))).coeff k *
        (toL2 zero_le_one u).coeff (-k) =
      -(1 / 2 : ℂ) * ∑' k : Fin N → ℤ,
        (l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v)
          (toL2 zero_le_one u)).coeff k *
        (toL2 zero_le_one u).coeff (-k) :=
  tsum_l1L2Mul_freqDeriv_symm hs₀ α v (toL2 zero_le_one u)
    (toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1) (derivOp α u))
    fun k ↦ by simp [toL2_coeff, derivOp_coeff]

/-- Frequency-truncated integration by parts:
$\langle v (\chi_n \partial_x u), \chi_n u \rangle_{L^2_{qp}} =
-\frac{1}{2} \langle (\partial_x v) (\chi_n u), \chi_n u \rangle_{L^2_{qp}}$. -/
theorem inner_l1L2Mul_chiDerivOp_chiTrunc {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (α : Fin N → ℝ)
    (n_cut : ℝ) (v : QPSobolev N (s₀ + 1)) (u : QPSobolev N 0) :
    ⟪l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v) (chiDerivOp α n_cut u),
        chiTrunc α n_cut u⟫_ℝ =
      -(1 / 2 : ℝ) *
        ⟪l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) (chiTrunc α n_cut u),
          chiTrunc α n_cut u⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ← tsum_coeff_mul_neg_zero, ← tsum_coeff_mul_neg_zero]
  exact tsum_l1L2Mul_freqDeriv_symm hs₀ α v (chiTrunc α n_cut u) (chiDerivOp α n_cut u)
    fun k ↦ by simp only [chiDerivOp_coeff, chiTrunc_coeff]; split_ifs <;> simp

/-- Outer-$\chi_n$ variant of `inner_l1L2Mul_chiDerivOp_chiTrunc` for `\label{L2CauchyEstimate}`. -/
theorem inner_chiTrunc_l1L2Mul_chiDerivOp {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (α : Fin N → ℝ)
    (n_cut : ℝ) (v : QPSobolev N (s₀ + 1)) (u : QPSobolev N 0) :
    ⟪chiTrunc α n_cut (l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v)
        (chiDerivOp α n_cut u)), u⟫_ℝ =
      -(1 / 2 : ℝ) *
        ⟪l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) (chiTrunc α n_cut u),
          chiTrunc α n_cut u⟫_ℝ := by
  rw [inner_chiTrunc_left]; exact inner_l1L2Mul_chiDerivOp_chiTrunc hs₀ α n_cut v u

/-- Integration by parts when $\chi_n u = u$. -/
theorem inner_l1L2Mul_chiDerivOp_eq {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (α : Fin N → ℝ)
    (n_cut : ℝ) (v : QPSobolev N (s₀ + 1)) {u : QPSobolev N 0} (hu : chiTrunc α n_cut u = u) :
    ⟪l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v) (chiDerivOp α n_cut u), u⟫_ℝ =
      -(1 / 2 : ℝ) *
        ⟪l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) u, u⟫_ℝ := by
  have h := inner_l1L2Mul_chiDerivOp_chiTrunc hs₀ α n_cut v u; rwa [hu] at h

/-- Energy bound from `\label{IntegrationByParts}`:
$|\langle \chi_n (v \chi_n \partial_x u), u \rangle_{L^2_{qp}}| \le
\frac{1}{2} C_{N, s_0} \|\partial_x v\|_{H^{s_0}_{qp}} \|u\|_{L^2_{qp}}^2$. -/
theorem abs_inner_l1L2Mul_chiDerivOp_le {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (α : Fin N → ℝ)
    (n_cut : ℝ) (v : QPSobolev N (s₀ + 1)) (u : QPSobolev N 0) :
    |⟪chiTrunc α n_cut (l1L2Mul hs₀ (castLE (by linarith : s₀ ≤ s₀ + 1) v)
        (chiDerivOp α n_cut u)), u⟫_ℝ| ≤
      (1 / 2 : ℝ) * sobolevConst N s₀ * ‖derivOp α v‖ * ‖u‖ ^ 2 := by
  rw [inner_chiTrunc_l1L2Mul_chiDerivOp, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcs := abs_real_inner_le_norm
    (l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) (chiTrunc α n_cut u))
    (chiTrunc α n_cut u)
  have hmul := norm_l1L2Mul_le (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v)
    (chiTrunc α n_cut u)
  rw [show sobolevConst N (s₀ + 1 - 1) = sobolevConst N s₀ by rw [add_sub_cancel_right]] at hmul
  have htrunc := norm_chiTrunc_le α n_cut u
  have h0 : 0 ≤ sobolevConst N s₀ * ‖derivOp α v‖ :=
    mul_nonneg (sobolevConst_nonneg N s₀) (norm_nonneg _)
  have h1 : |⟪l1L2Mul (by linarith : (N : ℝ) / 2 < s₀ + 1 - 1) (derivOp α v) (chiTrunc α n_cut u),
      chiTrunc α n_cut u⟫_ℝ| ≤ sobolevConst N s₀ * ‖derivOp α v‖ * ‖u‖ ^ 2 := by
    refine (hcs.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))).trans ?_
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left htrunc h0) htrunc (norm_nonneg _)
      (mul_nonneg h0 (norm_nonneg u))
    exact hprod.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)

/-! #### Cotlar's Identity -/

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_cotlar_identity (x y : ℝ) :
    -(Real.sign x * Real.sign y) - 1 + Real.sign (x + y) * (Real.sign x + Real.sign y) =
      if x = 0 ∧ y = 0 then (-1 : ℝ) else 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_neg (add_neg hx hy), hx.ne]
  · simp [Real.sign_of_neg hx, hx.ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx.ne)]
    rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy <;>
      simp [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg, Real.sign_of_pos, *]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hy.ne)]; simp [Real.sign_of_neg hy]
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hy.ne')]; simp [Real.sign_of_pos hy]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx.ne')]
    rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy <;>
      simp [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg, Real.sign_of_pos, *]
  · simp [Real.sign_of_pos hx, hx.ne']
  · simp [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (add_pos hx hy), hx.ne']

/-- General quasiperiodic Cotlar identity: for $s > N / 2$,
non-resonant $\alpha \in \mathbb{R}^N$, and $f \in H^s_{qp}$,
$(H f)^2 - f^2 = 2 H(f H f) - \hat{f}(0)^2 \cdot 1$. -/
theorem cotlar_identity_general {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (f : QPSobolev N s) :
    algebraMul hs (hilbertTransform α f) (hilbertTransform α f) - algebraMul hs f f =
      (2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f)) -
        ((f.coeff 0).re ^ 2) • constOne s := by
  have hf_sum := summable_norm_coeff hs f
  have hHf_sum := summable_norm_coeff hs (hilbertTransform α f)
  have hf_sq := summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) f
  have hHf_sq := summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) (hilbertTransform α f)
  ext k
  have h2H : ((2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f))).coeff k =
      (hilbertTransform α (algebraMul hs f (hilbertTransform α f))).coeff k +
      (hilbertTransform α (algebraMul hs (hilbertTransform α f) f)).coeff k := by
    rw [algebraMul_comm hs (hilbertTransform α f) f, smul_coeff]; push_cast; ring
  have hsub1 : (algebraMul hs (hilbertTransform α f) (hilbertTransform α f) -
      algebraMul hs f f).coeff k =
      ∑' j : Fin N → ℤ,
        (((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 : ℝ) : ℂ) *
          f.coeff j * f.coeff (k - j)) := by
    rw [sub_coeff, algebraMul_coeff, algebraMul_coeff,
      ← (summable_conv_term _ _ hHf_sum hHf_sq k).tsum_sub (summable_conv_term _ _ hf_sum hf_sq k)]
    refine tsum_congr fun j ↦ ?_
    simp only [hilbertTransform_coeff]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    calc (-Complex.I * (Real.sign (freqDot α j) : ℂ) * f.coeff j) *
          (-Complex.I * (Real.sign (freqDot α (k - j)) : ℂ) * f.coeff (k - j)) -
          f.coeff j * f.coeff (k - j)
        = (Complex.I * Complex.I * (Real.sign (freqDot α j) : ℂ) *
            (Real.sign (freqDot α (k - j)) : ℂ) - 1) * f.coeff j * f.coeff (k - j) := by ring
      _ = (((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 : ℝ) : ℂ) *
            f.coeff j * f.coeff (k - j)) := by rw [hI2]; push_cast; ring
  have hsub2 : ((2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f))).coeff k =
      ∑' j : Fin N → ℤ,
        (((-(Real.sign (freqDot α k) *
          (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j)))) : ℝ) : ℂ) *
          f.coeff j * f.coeff (k - j)) := by
    rw [h2H, hilbertTransform_coeff, hilbertTransform_coeff, algebraMul_coeff, algebraMul_coeff,
      ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_conv_term f.coeff (hilbertTransform α f).coeff hf_sum hHf_sq k).mul_left
        _).tsum_add
        ((summable_conv_term (hilbertTransform α f).coeff f.coeff hHf_sum hf_sq k).mul_left _)]
    refine tsum_congr fun j ↦ ?_
    simp only [hilbertTransform_coeff]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    calc -Complex.I * (Real.sign (freqDot α k) : ℂ) *
          (f.coeff j * (-Complex.I * (Real.sign (freqDot α (k - j)) : ℂ) * f.coeff (k - j))) +
        -Complex.I * (Real.sign (freqDot α k) : ℂ) *
          (-Complex.I * (Real.sign (freqDot α j) : ℂ) * f.coeff j * f.coeff (k - j))
        = (Complex.I * Complex.I) * (Real.sign (freqDot α k) : ℂ) *
            ((Real.sign (freqDot α j) : ℂ) + (Real.sign (freqDot α (k - j)) : ℂ)) *
            f.coeff j * f.coeff (k - j) := by ring
      _ = (((-(Real.sign (freqDot α k) *
            (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j)))) : ℝ) : ℂ) *
            f.coeff j * f.coeff (k - j)) := by rw [hI2]; push_cast; ring
  have hff := summable_conv_term f.coeff f.coeff hf_sum hf_sq k
  have hsum_A : Summable (fun j : Fin N → ℤ ↦
      ((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 : ℝ) : ℂ) *
        f.coeff j * f.coeff (k - j)) := by
    refine Summable.of_norm_bounded (hff.norm.mul_left 2) fun j ↦ ?_
    have hm : |Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (abs_sign_le_one _) (abs_sign_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hbd : |-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hm).2], by linarith [(abs_le.mp hm).1]⟩
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hsum_B : Summable (fun j : Fin N → ℤ ↦
      ((-(Real.sign (freqDot α k) *
        (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j)))) : ℝ) : ℂ) *
        f.coeff j * f.coeff (k - j)) := by
    refine Summable.of_norm_bounded (hff.norm.mul_left 2) fun j ↦ ?_
    have hbd : |-(Real.sign (freqDot α k) *
        (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j))))| ≤ 2 := by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul (abs_sign_le_one _)
        ((abs_add_le _ _).trans (add_le_add (abs_sign_le_one _) (abs_sign_le_one _)))
        (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hdiff_eq :
      (algebraMul hs (hilbertTransform α f) (hilbertTransform α f) - algebraMul hs f f).coeff k -
        ((2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f))).coeff k =
      -(((f.coeff 0).re ^ 2 • constOne s).coeff k) := by
    rw [hsub1, hsub2, ← hsum_A.tsum_sub hsum_B]
    have hterm (j : Fin N → ℤ) :
        ((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 : ℝ) : ℂ) *
            f.coeff j * f.coeff (k - j) -
          ((-(Real.sign (freqDot α k) *
            (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j)))) : ℝ) : ℂ) *
            f.coeff j * f.coeff (k - j) =
          if j = 0 ∧ k = 0 then -(f.coeff 0 * f.coeff 0) else 0 := by
      have hid := sign_cotlar_identity (freqDot α j) (freqDot α (k - j))
      rw [show freqDot α j + freqDot α (k - j) = freqDot α k from by
        rw [← freqDot_add, add_sub_cancel]] at hid
      have hnr : (freqDot α j = 0 ∧ freqDot α (k - j) = 0) ↔ (j = 0 ∧ k = 0) :=
        ⟨fun ⟨hj, hkj⟩ ↦ by
          have hj0 : j = 0 := by by_contra hne; exact (isNonresonant_iff α).mp hα j hne hj
          have hk0 : k - j = 0 := by
            by_contra hne; exact (isNonresonant_iff α).mp hα (k - j) hne hkj
          exact ⟨hj0, by rw [← sub_add_cancel k j, hk0, hj0, add_zero]⟩,
         fun ⟨hj0, hk0⟩ ↦ by subst hj0 hk0; simp⟩
      simp only [hnr] at hid
      have hfactor :
          ((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 : ℝ) : ℂ) *
              f.coeff j * f.coeff (k - j) -
            ((-(Real.sign (freqDot α k) *
              (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j)))) : ℝ) : ℂ) *
              f.coeff j * f.coeff (k - j) =
            (((-(Real.sign (freqDot α j) * Real.sign (freqDot α (k - j))) - 1 +
              Real.sign (freqDot α k) *
                (Real.sign (freqDot α j) + Real.sign (freqDot α (k - j))) : ℝ) : ℂ)) *
              f.coeff j * f.coeff (k - j) := by push_cast; ring
      rw [hfactor, hid]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · simp
    simp_rw [hterm]
    rw [tsum_eq_single (0 : Fin N → ℤ) (fun j hj ↦ by simp [hj])]
    simp only [true_and, smul_coeff, constOne_coeff]
    have him0 : (f.coeff 0).im = 0 := by
      have h0 := f.hermitian 0; rw [neg_zero, Complex.star_def] at h0
      have him := congrArg Complex.im h0; simp only [Complex.conj_im] at him; linarith
    have hre0 : f.coeff 0 = ((f.coeff 0).re : ℂ) := Complex.ext rfl (by simp [him0])
    split_ifs with hk0
    · conv_lhs => rw [hre0]
      push_cast; ring
    · simp
  rw [sub_coeff] at hdiff_eq
  rw [sub_coeff, sub_coeff, sub_eq_iff_eq_add.mp hdiff_eq]; ring

/-- Mean-zero quasiperiodic Cotlar identity: for $s > N / 2$,
non-resonant $\alpha \in \mathbb{R}^N$, and $f \in H^s_{qp}$ with $\hat{f}(0) = 0$,
$(H f)^2 - f^2 = 2 H(f H f)$. -/
theorem cotlar_identity_of_coeff_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) {f : QPSobolev N s} (hf0 : f.coeff 0 = 0) :
    algebraMul hs (hilbertTransform α f) (hilbertTransform α f) - algebraMul hs f f =
      (2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f)) := by
  simpa [hf0] using cotlar_identity_general hs hα f

/-- Pointwise evaluation form of `cotlar_identity_of_coeff_zero`. -/
theorem eval_cotlar_identity_of_coeff_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) {f : QPSobolev N s} (hf0 : f.coeff 0 = 0) (x : ℝ) :
    ((hilbertTransform α f).eval α x) ^ 2 - (f.eval α x) ^ 2 =
      2 * (hilbertTransform α (algebraMul hs f (hilbertTransform α f))).eval α x := by
  have h := congrArg (fun u : QPSobolev N s ↦ u.eval α x) (cotlar_identity_of_coeff_zero hs hα hf0)
  have hterm (u : QPSobolev N s) : Summable (fun k : Fin N → ℤ ↦
      u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) :=
    Summable.of_norm_bounded (summable_norm_coeff hs u) fun k ↦ by
      rw [norm_mul, show Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
        ((freqDot α k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsub : (algebraMul hs (hilbertTransform α f) (hilbertTransform α f) -
      algebraMul hs f f).eval α x =
      (algebraMul hs (hilbertTransform α f) (hilbertTransform α f)).eval α x -
        (algebraMul hs f f).eval α x := by
    rw [eval_def, evalComplex_def, eval_def, evalComplex_def, eval_def, evalComplex_def,
      ← Complex.sub_re, ← (hterm _).tsum_sub (hterm _)]
    congr 1; exact tsum_congr fun k ↦ by rw [sub_coeff]; ring
  have hsmul : ((2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f))).eval α x =
      2 * (hilbertTransform α (algebraMul hs f (hilbertTransform α f))).eval α x := by
    rw [eval_def, evalComplex_def, eval_def, evalComplex_def]
    simp_rw [smul_coeff, mul_assoc]
    rw [tsum_mul_left, Complex.re_ofReal_mul]
  rw [hsub, eval_algebraMul, eval_algebraMul, ← sq, ← sq, hsmul] at h
  exact h

/-- Counterexample showing `\label{AppendixCotlarsId}` fails without $\hat{f}(0) = 0$: for
$N = 2$, $s = 2 > N/2$, non-resonant $\alpha = (1, \sqrt{2})$, and $f = 1$,
$(Hf)^2 - f^2 = -1 \neq 0 = 2 H(f Hf)$. -/
theorem exists_counterexample_cotlar_nonzero_mean :
    ∃ (N : ℕ) (_ : 2 ≤ N) (s : ℝ) (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (_ : IsNonresonant α)
      (f : QPSobolev N s),
      algebraMul hs (hilbertTransform α f) (hilbertTransform α f) - algebraMul hs f f ≠
        (2 : ℝ) • hilbertTransform α (algebraMul hs f (hilbertTransform α f)) := by
  refine ⟨2, le_rfl, 2, by norm_num, sqrtTwoFreq, isNonresonant_sqrtTwoFreq, constOne 2, ?_⟩
  have hH1 : hilbertTransform sqrtTwoFreq (constOne 2) = 0 := by
    ext k; simp only [hilbertTransform_coeff, constOne_coeff, zero_coeff]
    split_ifs with hk <;> simp [hk]
  intro heq
  have h0 := congrArg (fun u : QPSobolev 2 2 ↦ u.coeff 0) heq
  rw [hH1, zero_algebraMul, algebraMul_constOne, zero_sub, neg_coeff, constOne_coeff,
    algebraMul_zero, map_zero, smul_zero, zero_coeff] at h0
  simp at h0

end QPSobolev

end AppendixA

end Papers.arxiv_2412_12457

end

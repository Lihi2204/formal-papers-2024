module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.FourierSpectral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Sobolev Embedding, Cubic Gradient Bound, and Periodic Poincaré Inequality

Formalizes Lemma 2.7 from Section 2.4 of Xiao Li, Zhonghua Qiao, Cheng Wang,
and Nan Zheng, *Global-in-time energy stability analysis for the exponential time differencing
Runge--Kutta scheme for the phase field crystal equation* (`arXiv:2406.06272v1`), constructing
explicit grid-independent constants $C_2(\Omega)$ and $C_3(\Omega)$ on $\Omega = (0, L)^3$:

1. Discrete Poincaré inequality: $\|\nabla_h f\|_2 \le C_3 \|\Delta_h f\|_2$ with $C_3 = L / 4$.
2. Discrete cubic gradient estimate: $\|\nabla_h(f^3)\|_2 \le 3 \|f\|_\infty^2 \|\nabla_h f\|_2$.
3. Three-dimensional discrete Agmon / $H_h^2 \hookrightarrow \ell^\infty$ embedding:
   $\|f\|_\infty \le C_2 (|\bar{f}| + \|\Delta_h f\|_2)$ with
   $C_2 = \max(1, \frac{\sqrt{13}}{8}\sqrt{L})$.

## Main declarations

* `Papers.arxiv_2406_06272.poincareConstC3`,
  `Papers.arxiv_2406_06272.sobolevConstC2`: explicit domain-dependent constants $C_3$ and $C_2$.
* `Papers.arxiv_2406_06272.lem2_grad_lap_bound`: discrete Poincaré bound
  $\|\nabla_h f\|_2 \le C_3 \|\Delta_h f\|_2$.
* `Papers.arxiv_2406_06272.lem2_cubic_grad_bound`: discrete cubic gradient estimate
  $\|\nabla_h(f^3)\|_2 \le 3 \|f\|_\infty^2 \|\nabla_h f\|_2$.
* `Papers.arxiv_2406_06272.lem2_linf_bound`: discrete $H_h^2 \hookrightarrow \ell^\infty$
  embedding $\|f\|_\infty \le C_2 (|\bar{f}| + \|\Delta_h f\|_2)$.

## Source correspondence

* `draft1.tex` (Section 2.4):
  * Lemma 2.7, Eqs. (2.14)–(2.15):
    `lem2_linf_bound`, `lem2_cubic_grad_bound`, `lem2_grad_lap_bound`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

/-! ### 1. Domain Constants and Symmetric Frequency Distance -/

/-- Explicit discrete Poincaré constant $C_3(\Omega) = L / 4$ on $\Omega = (0, L)^3$. -/
noncomputable def poincareConstC3 (L : ℝ) : ℝ := L / 4

lemma poincareConstC3_def (L : ℝ) : poincareConstC3 L = L / 4 := rfl

/-- Explicit discrete $H_h^2 \hookrightarrow \ell^\infty$ embedding constant
$C_2(\Omega) = \max(1, \frac{\sqrt{13}}{8}\sqrt{L})$ on $\Omega = (0, L)^3$. -/
noncomputable def sobolevConstC2 (L : ℝ) : ℝ := max 1 ((Real.sqrt 13 / 8) * Real.sqrt L)

lemma poincareConstC3_pos {L : ℝ} (hL : 0 < L) : 0 < poincareConstC3 L := by
  rw [poincareConstC3_def]
  linarith

lemma one_le_sobolevConstC2 (L : ℝ) : 1 ≤ sobolevConstC2 L :=
  le_max_left 1 _

lemma sobolevConstC2_pos (L : ℝ) : 0 < sobolevConstC2 L :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevConstC2 L)

section SpectralBounds

variable {N : ℕ} [NeZero N]

private def symmDist (N : ℕ) (r : ZMod N) : ℕ :=
  min r.val (N - r.val)

private lemma symmDist_pos_of_ne_zero {r : ZMod N} (hr : r ≠ 0) :
    1 ≤ symmDist N r := by
  have hval_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr ((ZMod.val_eq_zero r).mp h0)
  have hval_lt : r.val < N := ZMod.val_lt r
  dsimp [symmDist]
  omega

omit [NeZero N] in
private lemma two_mul_symmDist_le (r : ZMod N) :
    2 * symmDist N r ≤ N := by
  dsimp [symmDist]
  omega

private lemma sin_pi_div_ge_two_mul_symmDist (r : ZMod N) :
    2 * (symmDist N r : ℝ) / (N : ℝ) ≤ Real.sin (Real.pi * (r.val : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsin_eq : Real.sin (Real.pi * (r.val : ℝ) / (N : ℝ)) =
      Real.sin (Real.pi * (symmDist N r : ℝ) / (N : ℝ)) := by
    dsimp [symmDist]
    by_cases hle : r.val ≤ N - r.val
    · rw [min_eq_left hle]
    · rw [min_eq_right (Nat.le_of_not_le hle), Nat.cast_sub (ZMod.val_lt r).le]
      have harg : Real.pi * ((N : ℝ) - (r.val : ℝ)) / (N : ℝ) =
          Real.pi - Real.pi * (r.val : ℝ) / (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [harg, Real.sin_pi_sub]
  rw [hsin_eq]
  have htheta_nonneg : 0 ≤ Real.pi * (symmDist N r : ℝ) / (N : ℝ) := by positivity
  have htheta_le : Real.pi * (symmDist N r : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have h2 : (2 : ℝ) * (symmDist N r : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast two_mul_symmDist_le r
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin htheta_nonneg htheta_le
  have hcalc : (2 / Real.pi) * (Real.pi * (symmDist N r : ℝ) / (N : ℝ)) =
      2 * (symmDist N r : ℝ) / (N : ℝ) := by
    field_simp [Real.pi_ne_zero, hN_pos.ne']
  linarith

private lemma lapEig3D_ge_symmDist_sq {L : ℝ} (hL : 0 < L) (k : GridIdx N) :
    (16 / L ^ 2) *
        ((symmDist N k.1 : ℝ) ^ 2 + (symmDist N k.2.1 : ℝ) ^ 2 + (symmDist N k.2.2 : ℝ) ^ 2) ≤
      lapEig3D L N k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hangle : ∀ r : ZMod N,
      (r.val : ℝ) * Real.pi * meshSize L N / L = Real.pi * (r.val : ℝ) / (N : ℝ) := fun r ↦ by
    rw [meshSize_def]
    field_simp [hL.ne', hN_ne]
  have hsq : ∀ r : ZMod N,
      (2 * (symmDist N r : ℝ) / (N : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (r.val : ℝ) / (N : ℝ)) ^ 2 :=
    fun r ↦ pow_le_pow_left₀ (by positivity) (sin_pi_div_ge_two_mul_symmDist r) 2
  rw [lapEig3D_def]
  dsimp only
  rw [hangle k.1, hangle k.2.1, hangle k.2.2]
  have hsum : (2 * (symmDist N k.1 : ℝ) / (N : ℝ)) ^ 2 +
      (2 * (symmDist N k.2.1 : ℝ) / (N : ℝ)) ^ 2 +
      (2 * (symmDist N k.2.2 : ℝ) / (N : ℝ)) ^ 2 ≤
      Real.sin (Real.pi * (k.1.val : ℝ) / (N : ℝ)) ^ 2 +
        Real.sin (Real.pi * (k.2.1.val : ℝ) / (N : ℝ)) ^ 2 +
        Real.sin (Real.pi * (k.2.2.val : ℝ) / (N : ℝ)) ^ 2 :=
    add_le_add (add_le_add (hsq k.1) (hsq k.2.1)) (hsq k.2.2)
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 / meshSize L N ^ 2 by positivity)
  have hident : (4 / meshSize L N ^ 2) *
      ((2 * (symmDist N k.1 : ℝ) / (N : ℝ)) ^ 2 +
        (2 * (symmDist N k.2.1 : ℝ) / (N : ℝ)) ^ 2 +
        (2 * (symmDist N k.2.2 : ℝ) / (N : ℝ)) ^ 2) =
      (16 / L ^ 2) *
        ((symmDist N k.1 : ℝ) ^ 2 + (symmDist N k.2.1 : ℝ) ^ 2 + (symmDist N k.2.2 : ℝ) ^ 2) := by
    rw [meshSize_def]
    field_simp [hL.ne', hN_ne]
    ring
  linarith

private lemma lapEig3D_ge_sixteen_div_sq {L : ℝ} (hL : 0 < L) {k : GridIdx N} (hk : k ≠ 0) :
    16 / L ^ 2 ≤ lapEig3D L N k := by
  have h1 : (1 : ℝ) ≤ (symmDist N k.1 : ℝ) ^ 2 +
      (symmDist N k.2.1 : ℝ) ^ 2 + (symmDist N k.2.2 : ℝ) ^ 2 := by
    by_cases hk1 : k.1 ≠ 0
    · have hd : (1 : ℝ) ≤ (symmDist N k.1 : ℝ) := by exact_mod_cast symmDist_pos_of_ne_zero hk1
      nlinarith [sq_nonneg (symmDist N k.1 : ℝ), sq_nonneg (symmDist N k.2.1 : ℝ),
        sq_nonneg (symmDist N k.2.2 : ℝ)]
    by_cases hk2 : k.2.1 ≠ 0
    · have hd : (1 : ℝ) ≤ (symmDist N k.2.1 : ℝ) := by exact_mod_cast symmDist_pos_of_ne_zero hk2
      nlinarith [sq_nonneg (symmDist N k.1 : ℝ), sq_nonneg (symmDist N k.2.1 : ℝ),
        sq_nonneg (symmDist N k.2.2 : ℝ)]
    by_cases hk3 : k.2.2 ≠ 0
    · have hd : (1 : ℝ) ≤ (symmDist N k.2.2 : ℝ) := by exact_mod_cast symmDist_pos_of_ne_zero hk3
      nlinarith [sq_nonneg (symmDist N k.1 : ℝ), sq_nonneg (symmDist N k.2.1 : ℝ),
        sq_nonneg (symmDist N k.2.2 : ℝ)]
    push Not at hk1 hk2 hk3
    exfalso
    exact hk (Prod.ext hk1 (Prod.ext hk2 hk3))
  calc 16 / L ^ 2 = (16 / L ^ 2) * 1 := by ring
    _ ≤ (16 / L ^ 2) *
          ((symmDist N k.1 : ℝ) ^ 2 + (symmDist N k.2.1 : ℝ) ^ 2 + (symmDist N k.2.2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ lapEig3D L N k := lapEig3D_ge_symmDist_sq hL k

/-! ### 2. Discrete Poincaré Inequality and Cubic Gradient Bound (Eq. (2.15)) -/

/-- Second part of **Eq. (2.15)** (Lemma 2.7): discrete Poincaré inequality
$\|\nabla_h f\|_2 \le C_3 \|\Delta_h f\|_2$ with $C_3 = L / 4$. -/
theorem lem2_grad_lap_bound {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) f ≤
      poincareConstC3 L * norm2H (meshSize L N) (lapH (meshSize L N) f) := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _)
        (mul_nonneg (poincareConstC3_pos hL).le (norm2H_nonneg _ _)),
    mul_pow, gradNorm2H_sq_eq_sum_dft3D hL, lapH_norm2H_sq_eq_sum_dft3D hL,
    mul_left_comm (poincareConstC3 L ^ 2) (L ^ 3)]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  by_cases hk : k = 0
  · subst hk
    simp only [lapEig3D_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, le_refl]
  · have hlam : 16 / L ^ 2 ≤ lapEig3D L N k := lapEig3D_ge_sixteen_div_sq hL hk
    have hlam_nonneg : 0 ≤ lapEig3D L N k := lapEig3D_nonneg L k
    have hquad : lapEig3D L N k ≤ poincareConstC3 L ^ 2 * lapEig3D L N k ^ 2 := by
      have h1 : 1 ≤ poincareConstC3 L ^ 2 * lapEig3D L N k := by
        calc (1 : ℝ) = (L ^ 2 / 16) * (16 / L ^ 2) := by field_simp [hL.ne']
          _ ≤ (L ^ 2 / 16) * lapEig3D L N k := mul_le_mul_of_nonneg_left hlam (by positivity)
          _ = poincareConstC3 L ^ 2 * lapEig3D L N k := by rw [poincareConstC3_def]; ring
      nlinarith
    exact (mul_le_mul_of_nonneg_right hquad (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

private lemma sq_diff_cube_le (f : GridFun N) (p q : GridIdx N) :
    (f q ^ 3 - f p ^ 3) ^ 2 ≤ 9 * normInfH N f ^ 4 * (f q - f p) ^ 2 := by
  have hfac : f q ^ 3 - f p ^ 3 = (f q ^ 2 + f q * f p + f p ^ 2) * (f q - f p) := by ring
  have hq : |f q| ≤ normInfH N f := abs_apply_le_normInfH f q
  have hp : |f p| ≤ normInfH N f := abs_apply_le_normInfH f p
  have hM : 0 ≤ normInfH N f := normInfH_nonneg f
  have hquad : |f q ^ 2 + f q * f p + f p ^ 2| ≤ 3 * normInfH N f ^ 2 := by
    have htri1 := abs_add_le (f q ^ 2 + f q * f p) (f p ^ 2)
    have htri2 := abs_add_le (f q ^ 2) (f q * f p)
    have ha1 : |f q ^ 2| ≤ normInfH N f ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg (f q)]
    have ha2 : |f q * f p| ≤ normInfH N f ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (f q), abs_nonneg (f p)]
    have ha3 : |f p ^ 2| ≤ normInfH N f ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg (f p)]
    linarith
  have hsq_quad : (f q ^ 2 + f q * f p + f p ^ 2) ^ 2 ≤ 9 * normInfH N f ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hquad 2
    rw [sq_abs] at this
    linarith [show (3 * normInfH N f ^ 2) ^ 2 = 9 * normInfH N f ^ 4 by ring]
  rw [hfac, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq_quad (sq_nonneg _)

/-- First part of **Eq. (2.15)** (Lemma 2.7): discrete cubic gradient estimate
$\|\nabla_h (f^3)\|_2 \le 3 \|f\|_\infty^2 \cdot \|\nabla_h f\|_2$. -/
theorem lem2_cubic_grad_bound {h : ℝ} (hh : 0 ≤ h) (f : GridFun N) :
    gradNorm2H h (fun p ↦ f p ^ 3) ≤ 3 * normInfH N f ^ 2 * gradNorm2H h f := by
  have hM : 0 ≤ normInfH N f := normInfH_nonneg f
  rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _) (mul_nonneg (by positivity) (gradNorm2H_nonneg _ _)),
    mul_pow, gradNorm2H_sq hh, gradNorm2H_sq hh, norm2H_sq hh, norm2H_sq hh, norm2H_sq hh,
    norm2H_sq hh, norm2H_sq hh, norm2H_sq hh, innerH_def, innerH_def, innerH_def,
    innerH_def, innerH_def, innerH_def]
  have hcoeff : (3 * normInfH N f ^ 2) ^ 2 = 9 * normInfH N f ^ 4 := by ring
  rw [hcoeff]
  have hdir : ∀ shift : GridIdx N → GridIdx N,
      (h ^ 3 * ∑ p : GridIdx N, ((f (shift p) ^ 3 - f p ^ 3) / h) *
        ((f (shift p) ^ 3 - f p ^ 3) / h)) ≤
      9 * normInfH N f ^ 4 *
        (h ^ 3 * ∑ p : GridIdx N, ((f (shift p) - f p) / h) * ((f (shift p) - f p) / h)) := by
    intro shift
    have hrew1 : h ^ 3 * ∑ p : GridIdx N, ((f (shift p) ^ 3 - f p ^ 3) / h) *
        ((f (shift p) ^ 3 - f p ^ 3) / h) =
        (h ^ 3 / h ^ 2) * ∑ p : GridIdx N, (f (shift p) ^ 3 - f p ^ 3) ^ 2 := by
      simp_rw [← sq, div_pow, ← Finset.sum_div]
      ring
    have hrew2 : h ^ 3 * ∑ p : GridIdx N, ((f (shift p) - f p) / h) *
        ((f (shift p) - f p) / h) =
        (h ^ 3 / h ^ 2) * ∑ p : GridIdx N, (f (shift p) - f p) ^ 2 := by
      simp_rw [← sq, div_pow, ← Finset.sum_div]
      ring
    rw [hrew1, hrew2, mul_left_comm (9 * normInfH N f ^ 4) (h ^ 3 / h ^ 2)]
    conv_rhs => rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
      (div_nonneg (pow_nonneg hh 3) (sq_nonneg h))
    exact sq_diff_cube_le f p (shift p)
  have hx := hdir fun p ↦ (p.1 + 1, p.2.1, p.2.2)
  have hy := hdir fun p ↦ (p.1, p.2.1 + 1, p.2.2)
  have hz := hdir fun p ↦ (p.1, p.2.1, p.2.2 + 1)
  simp only [diffX_def, diffY_def, diffZ_def]
  linarith

/-! ### 3. Three-Dimensional Discrete Agmon / $H_h^2 \hookrightarrow \ell^\infty$ Embedding -/

private def signedCoord (N : ℕ) (r : ZMod N) : ℤ :=
  if r.val ≤ N - r.val then (r.val : ℤ) else (r.val : ℤ) - (N : ℤ)

private lemma coe_signedCoord (r : ZMod N) :
    (signedCoord N r : ZMod N) = r := by
  dsimp [signedCoord]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

private lemma natAbs_signedCoord (r : ZMod N) :
    (signedCoord N r).natAbs = symmDist N r := by
  have hlt : r.val < N := ZMod.val_lt r
  dsimp [signedCoord, symmDist]
  split_ifs with hle
  · rw [min_eq_left hle, Int.natAbs_natCast]
  · rw [min_eq_right (Nat.le_of_not_le hle)]
    omega

private lemma signedCoord_mem_Icc (r : ZMod N) :
    signedCoord N r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have hlt : r.val < N := ZMod.val_lt r
  rw [Finset.mem_Icc]
  dsimp [signedCoord]
  split_ifs <;> omega

private def signedTriple (N : ℕ) (k : GridIdx N) : ℤ × ℤ × ℤ :=
  (signedCoord N k.1, signedCoord N k.2.1, signedCoord N k.2.2)

private lemma signedTriple_injective : Function.Injective (signedTriple N) := by
  intro k₁ k₂ h
  have h1 : signedCoord N k₁.1 = signedCoord N k₂.1 := congrArg Prod.fst h
  have h2 : signedCoord N k₁.2.1 = signedCoord N k₂.2.1 := congrArg (fun v ↦ v.2.1) h
  have h3 : signedCoord N k₁.2.2 = signedCoord N k₂.2.2 := congrArg (fun v ↦ v.2.2) h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← coe_signedCoord k₁.1, h1, coe_signedCoord]
  · rw [← coe_signedCoord k₁.2.1, h2, coe_signedCoord]
  · rw [← coe_signedCoord k₁.2.2, h3, coe_signedCoord]

private def infNorm3 (v : ℤ × ℤ × ℤ) : ℕ :=
  max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)

private lemma infNorm3_pos_of_ne_zero {v : ℤ × ℤ × ℤ} (hv : v ≠ 0) :
    1 ≤ infNorm3 v := by
  dsimp [infNorm3]
  by_contra h0
  have h1 : v.1.natAbs = 0 := by omega
  have h2 : v.2.1.natAbs = 0 := by omega
  have h3 : v.2.2.natAbs = 0 := by omega
  exact hv (Prod.ext (Int.natAbs_eq_zero.mp h1)
    (Prod.ext (Int.natAbs_eq_zero.mp h2) (Int.natAbs_eq_zero.mp h3)))

private lemma infNorm3_signedTriple_le (k : GridIdx N) :
    infNorm3 (signedTriple N k) ≤ N := by
  have hlt1 : k.1.val < N := ZMod.val_lt k.1
  have hlt2 : k.2.1.val < N := ZMod.val_lt k.2.1
  have hlt3 : k.2.2.val < N := ZMod.val_lt k.2.2
  dsimp [infNorm3, signedTriple]
  rw [natAbs_signedCoord, natAbs_signedCoord, natAbs_signedCoord]
  dsimp [symmDist]
  omega

private def box3 (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ
    (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ))

private lemma mem_box3_iff (R : ℕ) (v : ℤ × ℤ × ℤ) :
    v ∈ box3 R ↔ infNorm3 v ≤ R := by
  simp only [box3, Finset.mem_product, Finset.mem_Icc, infNorm3]
  omega

private lemma card_box3 (R : ℕ) : (box3 R).card = (2 * R + 1) ^ 3 := by
  simp only [box3, Finset.card_product, Int.card_Icc]
  have h : (R : ℤ) + 1 - -(R : ℤ) = ((2 * R + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]
  ring

private lemma card_shell3 {R : ℕ} (hR : 1 ≤ R) :
    ((box3 R).filter fun v ↦ infNorm3 v = R).card ≤ 26 * R ^ 2 := by
  have hsub : ((box3 R).filter fun v ↦ infNorm3 v = R) ⊆ box3 R \ box3 (R - 1) := by
    intro v hv
    rw [Finset.mem_filter, mem_box3_iff] at hv
    rw [Finset.mem_sdiff, mem_box3_iff, mem_box3_iff]
    omega
  have hbox_sub : box3 (R - 1) ⊆ box3 R := by
    intro v hv
    rw [mem_box3_iff] at hv ⊢
    omega
  have hcard_sdiff : (box3 R \ box3 (R - 1)).card = (2 * R + 1) ^ 3 - (2 * (R - 1) + 1) ^ 3 := by
    rw [Finset.card_sdiff_of_subset hbox_sub, card_box3, card_box3]
  have hle : ((box3 R).filter fun v ↦ infNorm3 v = R).card ≤
      (2 * R + 1) ^ 3 - (2 * (R - 1) + 1) ^ 3 :=
    (Finset.card_le_card hsub).trans_eq hcard_sdiff
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one] at hle
  zify [Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 2 * m.succ + 1) 3] at hle ⊢
  nlinarith [sq_nonneg (m : ℤ)]

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ R ∈ Finset.Icc 1 N, (1 : ℝ) / ((R : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      have hstrong : ∀ m : ℕ, 1 ≤ m →
          ∑ R ∈ Finset.Icc 1 m, (1 : ℝ) / ((R : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0; simp; norm_num
          · have hIcc' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc', Finset.sum_insert (by simp)]
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have hstep' : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast
              rw [div_sub_div _ _ hk_pos.ne' (by positivity),
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith [ihk (Nat.pos_of_ne_zero hk0)]
      have hfin := hstrong (n + 1) (by omega)
      have hnonneg : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_infNorm3_inv_pow4_le (N : ℕ) :
    ∑ v ∈ (box3 N).erase 0, (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) ≤ 52 := by
  have hpart : ∑ v ∈ (box3 N).erase 0, (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) =
      ∑ R ∈ Finset.Icc 1 N, ∑ v ∈ (box3 N).filter (fun w ↦ infNorm3 w = R),
        (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_erase, ne_eq, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨hv0, hvN⟩
        refine ⟨infNorm3 v, ⟨infNorm3_pos_of_ne_zero hv0, (mem_box3_iff N v).mp hvN⟩, hvN, rfl⟩
      · rintro ⟨R, ⟨hR1, _⟩, hvN, hR⟩
        refine ⟨fun hv0 ↦ ?_, hvN⟩
        subst hv0
        simp [infNorm3] at hR
        omega
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_filter] at hv1 hv2
      exact hne (hv1.2.symm.trans hv2.2)
  rw [hpart]
  calc ∑ R ∈ Finset.Icc 1 N, ∑ v ∈ (box3 N).filter (fun w ↦ infNorm3 w = R),
          (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4)
      ≤ ∑ R ∈ Finset.Icc 1 N, (26 : ℝ) * ((1 : ℝ) / ((R : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          rw [Finset.mem_Icc] at hR
          have hcongr : ∑ v ∈ (box3 N).filter (fun w ↦ infNorm3 w = R),
              (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) =
              (((box3 N).filter fun w ↦ infNorm3 w = R).card : ℝ) *
                ((1 : ℝ) / ((R : ℝ) ^ 4)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [(Finset.mem_filter.mp hv).2]
          rw [hcongr]
          have hsub : ((box3 N).filter fun w ↦ infNorm3 w = R) ⊆
              (box3 R).filter fun w ↦ infNorm3 w = R := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨(mem_box3_iff R v).mpr hv.2.le, hv.2⟩
          have hcard : (((box3 N).filter fun w ↦ infNorm3 w = R).card : ℝ) ≤ 26 * (R : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_le_card hsub).trans (card_shell3 hR.1)
          have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
          calc (((box3 N).filter fun w ↦ infNorm3 w = R).card : ℝ) * ((1 : ℝ) / ((R : ℝ) ^ 4))
              ≤ (26 * (R : ℝ) ^ 2) * ((1 : ℝ) / ((R : ℝ) ^ 4)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 26 * ((1 : ℝ) / ((R : ℝ) ^ 2)) := by field_simp [hR_pos.ne']
    _ = 26 * ∑ R ∈ Finset.Icc 1 N, (1 : ℝ) / ((R : ℝ) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ 26 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two N) (by norm_num)
    _ = 52 := by norm_num

omit [NeZero N] in
private lemma signedTriple_zero : signedTriple N 0 = 0 := by
  simp [signedTriple, signedCoord]

private lemma sum_lapEig3D_inv_sq_le {L : ℝ} (hL : 0 < L) :
    ∑ k ∈ Finset.univ.erase (0 : GridIdx N), (1 : ℝ) / lapEig3D L N k ^ 2 ≤ (13 / 64) * L ^ 4 := by
  have hterm : ∀ k ∈ Finset.univ.erase (0 : GridIdx N),
      (1 : ℝ) / lapEig3D L N k ^ 2 ≤
        (L ^ 4 / 256) * ((1 : ℝ) / ((infNorm3 (signedTriple N k) : ℝ) ^ 4)) := by
    intro k hk
    rw [Finset.mem_erase] at hk
    have hk_ne : k ≠ 0 := hk.1
    have hv_ne : signedTriple N k ≠ 0 := fun h0 ↦
      hk_ne (signedTriple_injective (h0.trans signedTriple_zero.symm))
    have hR1 : 1 ≤ infNorm3 (signedTriple N k) := infNorm3_pos_of_ne_zero hv_ne
    have hR_pos : (0 : ℝ) < (infNorm3 (signedTriple N k) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_le_sum : (infNorm3 (signedTriple N k) : ℝ) ^ 2 ≤
        (symmDist N k.1 : ℝ) ^ 2 + (symmDist N k.2.1 : ℝ) ^ 2 + (symmDist N k.2.2 : ℝ) ^ 2 := by
      have hmax : infNorm3 (signedTriple N k) =
          max (symmDist N k.1) (max (symmDist N k.2.1) (symmDist N k.2.2)) := by
        dsimp [infNorm3, signedTriple]
        rw [natAbs_signedCoord, natAbs_signedCoord, natAbs_signedCoord]
      rw [hmax]
      rcases le_total (symmDist N k.2.1) (symmDist N k.2.2) with h23 | h32
      · rw [max_eq_right h23]
        rcases le_total (symmDist N k.1) (symmDist N k.2.2) with h13 | h31
        · rw [max_eq_right h13]
          nlinarith [sq_nonneg (symmDist N k.1 : ℝ), sq_nonneg (symmDist N k.2.1 : ℝ)]
        · rw [max_eq_left h31]
          nlinarith [sq_nonneg (symmDist N k.2.1 : ℝ), sq_nonneg (symmDist N k.2.2 : ℝ)]
      · rw [max_eq_left h32]
        rcases le_total (symmDist N k.1) (symmDist N k.2.1) with h12 | h21
        · rw [max_eq_right h12]
          nlinarith [sq_nonneg (symmDist N k.1 : ℝ), sq_nonneg (symmDist N k.2.2 : ℝ)]
        · rw [max_eq_left h21]
          nlinarith [sq_nonneg (symmDist N k.2.1 : ℝ), sq_nonneg (symmDist N k.2.2 : ℝ)]
    have hlam_ge : (16 / L ^ 2) * ((infNorm3 (signedTriple N k) : ℝ) ^ 2) ≤ lapEig3D L N k :=
      (mul_le_mul_of_nonneg_left hR_le_sum (by positivity)).trans (lapEig3D_ge_symmDist_sq hL k)
    have hlow_pos : 0 < (16 / L ^ 2) * ((infNorm3 (signedTriple N k) : ℝ) ^ 2) := by positivity
    have hsq_ge : ((16 / L ^ 2) * ((infNorm3 (signedTriple N k) : ℝ) ^ 2)) ^ 2 ≤
        lapEig3D L N k ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hlam_ge 2
    have hinv_le : (1 : ℝ) / lapEig3D L N k ^ 2 ≤
        1 / (((16 / L ^ 2) * ((infNorm3 (signedTriple N k) : ℝ) ^ 2)) ^ 2) :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlow_pos) hsq_ge
    have hident : (1 : ℝ) / (((16 / L ^ 2) * ((infNorm3 (signedTriple N k) : ℝ) ^ 2)) ^ 2) =
        (L ^ 4 / 256) * ((1 : ℝ) / ((infNorm3 (signedTriple N k) : ℝ) ^ 4)) := by
      field_simp [hL.ne', hR_pos.ne']
      ring
    linarith
  have himg : ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
      (1 : ℝ) / ((infNorm3 (signedTriple N k) : ℝ) ^ 4) ≤
      ∑ v ∈ (box3 N).erase 0, (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) := by
    rw [← Finset.sum_image (f := fun v : ℤ × ℤ × ℤ ↦ (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4))
      (g := signedTriple N) (fun a _ b _ h ↦ signedTriple_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [Finset.mem_erase] at hk ⊢
    refine ⟨fun h0 ↦ hk.1 (signedTriple_injective (h0.trans signedTriple_zero.symm)),
      (mem_box3_iff N _).mpr (infNorm3_signedTriple_le k)⟩
  calc ∑ k ∈ Finset.univ.erase (0 : GridIdx N), (1 : ℝ) / lapEig3D L N k ^ 2
      ≤ ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
          (L ^ 4 / 256) * ((1 : ℝ) / ((infNorm3 (signedTriple N k) : ℝ) ^ 4)) :=
        Finset.sum_le_sum hterm
    _ = (L ^ 4 / 256) * ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
          (1 : ℝ) / ((infNorm3 (signedTriple N k) : ℝ) ^ 4) := by rw [← Finset.mul_sum]
    _ ≤ (L ^ 4 / 256) * ∑ v ∈ (box3 N).erase 0, (1 : ℝ) / ((infNorm3 v : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left himg (by positivity)
    _ ≤ (L ^ 4 / 256) * 52 := mul_le_mul_of_nonneg_left (sum_infNorm3_inv_pow4_le N) (by positivity)
    _ = (13 / 64) * L ^ 4 := by ring

private lemma abs_apply_le_sum_norm_dft3D (f : GridFun N) (p : GridIdx N) :
    |f p| ≤ ∑ k : GridIdx N, ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ := by
  have hinv := congrFun (idft3D_dft3D fun q ↦ (f q : ℂ)) p
  have hnorm_char : ∀ z : ZMod N, ‖ZMod.stdAddChar z‖ = 1 := fun z ↦ by
    have hz : z = ((z.val : ℤ) : ZMod N) := by simp
    rw [hz, ZMod.stdAddChar_coe]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (z.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hnorm_lhs : ‖idft3D N (dft3D N fun q ↦ (f q : ℂ)) p‖ = |f p| := by
    rw [hinv, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs]
  obtain ⟨i, j, l⟩ := p
  simp only [idft3D_def, ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
  calc ‖∑ x : ZMod N, ∑ x_1 : ZMod N, ∑ x_2 : ZMod N,
          (N : ℂ) ^ 3 * ((N : ℂ)⁻¹ * (ZMod.stdAddChar (x * i) * ((N : ℂ)⁻¹ *
            (ZMod.stdAddChar (x_1 * j) * ((N : ℂ)⁻¹ *
              (ZMod.stdAddChar (x_2 * l) *
                dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)))))))‖
      ≤ ∑ x : ZMod N, ‖∑ x_1 : ZMod N, ∑ x_2 : ZMod N,
          (N : ℂ) ^ 3 * ((N : ℂ)⁻¹ * (ZMod.stdAddChar (x * i) * ((N : ℂ)⁻¹ *
            (ZMod.stdAddChar (x_1 * j) * ((N : ℂ)⁻¹ *
              (ZMod.stdAddChar (x_2 * l) *
                dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)))))))‖ := norm_sum_le _ _
    _ ≤ ∑ x : ZMod N, ∑ x_1 : ZMod N, ‖∑ x_2 : ZMod N,
          (N : ℂ) ^ 3 * ((N : ℂ)⁻¹ * (ZMod.stdAddChar (x * i) * ((N : ℂ)⁻¹ *
            (ZMod.stdAddChar (x_1 * j) * ((N : ℂ)⁻¹ *
              (ZMod.stdAddChar (x_2 * l) *
                dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)))))))‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ x : ZMod N, ∑ x_1 : ZMod N, ∑ x_2 : ZMod N,
          ‖(N : ℂ) ^ 3 * ((N : ℂ)⁻¹ * (ZMod.stdAddChar (x * i) * ((N : ℂ)⁻¹ *
            (ZMod.stdAddChar (x_1 * j) * ((N : ℂ)⁻¹ *
              (ZMod.stdAddChar (x_2 * l) *
                dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)))))))‖ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ = ∑ x : ZMod N, ∑ x_1 : ZMod N, ∑ x_2 : ZMod N,
          ‖dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦
          Finset.sum_congr rfl fun x_2 _ ↦ ?_
        simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, hnorm_char, one_mul]
        have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        field_simp [hN_real]

/-- **Eq. (2.14)** (Lemma 2.7): discrete 3D $H_h^2 \hookrightarrow \ell^\infty$
Sobolev embedding $\|f\|_\infty \le C_2 (|\bar{f}| + \|\Delta_h f\|_2)$. -/
theorem lem2_linf_bound {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    normInfH N f ≤
      sobolevConstC2 L * (|meanH N f| + norm2H (meshSize L N) (lapH (meshSize L N) f)) := by
  refine normInfH_le fun p ↦ ?_
  have hsum_split : ∑ k : GridIdx N, ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ =
      |meanH N f| + ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
        ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : GridIdx N))]
    have h0 : dft3D N (fun q ↦ (f q : ℂ)) (0 : GridIdx N) = (meanH N f : ℂ) :=
      dft3D_zero_eq_meanH f
    rw [h0, Complex.norm_real, Real.norm_eq_abs]
  have hcs : (∑ k ∈ Finset.univ.erase (0 : GridIdx N), ‖dft3D N (fun q ↦ (f q : ℂ)) k‖) ^ 2 ≤
      (∑ k ∈ Finset.univ.erase (0 : GridIdx N), (1 : ℝ) / lapEig3D L N k ^ 2) *
        (∑ k ∈ Finset.univ.erase (0 : GridIdx N),
          lapEig3D L N k ^ 2 * ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ ^ 2) := by
    have hfac : ∀ k ∈ Finset.univ.erase (0 : GridIdx N),
        ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ =
          (1 / lapEig3D L N k) * (lapEig3D L N k * ‖dft3D N (fun q ↦ (f q : ℂ)) k‖) := by
      intro k hk
      have hlam_pos : 0 < lapEig3D L N k := lapEig3D_pos hL (Finset.mem_erase.mp hk).1
      field_simp [hlam_pos.ne']
    rw [Finset.sum_congr rfl hfac]
    simpa only [one_div_pow, mul_pow] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : GridIdx N))
        (fun k ↦ (1 : ℝ) / lapEig3D L N k)
        (fun k ↦ lapEig3D L N k * ‖dft3D N (fun q ↦ (f q : ℂ)) k‖)
  have hsum_lap : ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
      lapEig3D L N k ^ 2 * ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ ^ 2 ≤
      norm2H (meshSize L N) (lapH (meshSize L N) f) ^ 2 / L ^ 3 := by
    rw [lapH_norm2H_sq_eq_sum_dft3D hL, mul_div_cancel_left₀ _ (by positivity)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
  have htail_sq : (∑ k ∈ Finset.univ.erase (0 : GridIdx N),
      ‖dft3D N (fun q ↦ (f q : ℂ)) k‖) ^ 2 ≤
      ((Real.sqrt 13 / 8) * Real.sqrt L * norm2H (meshSize L N) (lapH (meshSize L N) f)) ^ 2 := by
    have h1 : ((Real.sqrt 13 / 8) * Real.sqrt L *
        norm2H (meshSize L N) (lapH (meshSize L N) f)) ^ 2 =
        ((13 / 64) * L ^ 4) * (norm2H (meshSize L N) (lapH (meshSize L N) f) ^ 2 / L ^ 3) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13),
        Real.sq_sqrt hL.le]
      field_simp [hL.ne']
      ring
    rw [h1]
    exact hcs.trans (mul_le_mul (sum_lapEig3D_inv_sq_le hL) hsum_lap
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
  have htail : ∑ k ∈ Finset.univ.erase (0 : GridIdx N), ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ ≤
      (Real.sqrt 13 / 8) * Real.sqrt L * norm2H (meshSize L N) (lapH (meshSize L N) f) := by
    rw [← sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (norm2H_nonneg _ _))]
    exact htail_sq
  have hC2_ge1 : 1 ≤ sobolevConstC2 L := one_le_sobolevConstC2 L
  have hC2_ge2 : (Real.sqrt 13 / 8) * Real.sqrt L ≤ sobolevConstC2 L := le_max_right _ _
  calc |f p| ≤ ∑ k : GridIdx N, ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ := abs_apply_le_sum_norm_dft3D f p
    _ = |meanH N f| + ∑ k ∈ Finset.univ.erase (0 : GridIdx N),
          ‖dft3D N (fun q ↦ (f q : ℂ)) k‖ := hsum_split
    _ ≤ 1 * |meanH N f| +
          ((Real.sqrt 13 / 8) * Real.sqrt L) * norm2H (meshSize L N) (lapH (meshSize L N) f) := by
        linarith
    _ ≤ sobolevConstC2 L * |meanH N f| +
          sobolevConstC2 L * norm2H (meshSize L N) (lapH (meshSize L N) f) :=
        add_le_add (mul_le_mul_of_nonneg_right hC2_ge1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hC2_ge2 (norm2H_nonneg _ _))
    _ = sobolevConstC2 L * (|meanH N f| + norm2H (meshSize L N) (lapH (meshSize L N) f)) := by ring

end SpectralBounds

end Papers.arxiv_2406_06272

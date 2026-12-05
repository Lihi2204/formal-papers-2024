/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17520.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact

/-!
# General-Degree Blaschke Products with Prescribed Maximal Critical Order

Constructs, for every integer $N \ge 3$, a finite Blaschke product of degree $N$ with all zeros in
$\mathbb{D} \setminus \{0\}$ whose continuous argument $\psi_B$ achieves maximal critical order
`blaschkeMaxOrder σ = N`.

## Main declarations

* `Papers.arxiv_2401_17520.exists_degree_eq_blaschkeMaxOrder_eq`: for every $N \ge 3$, existence
  of $\sigma : \mathrm{Fin}\, N \to \mathbb{C}$ with $\sigma_j \in \mathbb{D} \setminus \{0\}$ and
  `blaschkeMaxOrder σ = N`.

## Source correspondence

Corresponds to `main.tex`:
- Section 5.1 (general case $N \ge 3$ of Theorem 2):
  `exists_degree_eq_blaschkeMaxOrder_eq`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2401_17520

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma iteratedDeriv_re_eq {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ⊤ f x) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ (f t).re) x = (iteratedDeriv r f x).re := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have hderiv_ev : deriv (fun t : ℝ ↦ (f t).re) =ᶠ[𝓝 x] fun t : ℝ ↦ (deriv f t).re := by
      filter_upwards [hf.eventually (by simp)] with t ht
      exact (hasDerivAt_re_comp (ht.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq r]
    exact ih (hf.derivWithin (by simp))

private lemma hasDerivAt_exp_mul_real (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using h1.cexp

private lemma iteratedDeriv_exp_mul_real (c : ℂ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) x =
      c ^ r * Complex.exp (c * (x : ℂ)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
        fun t : ℝ ↦ c ^ r * Complex.exp (c * (t : ℂ)) := funext ih
    rw [hfun, ((hasDerivAt_exp_mul_real c x).const_mul (c ^ r)).deriv, pow_succ]
    ring

private lemma blaschkeOrderAt_le_of_periodic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N : ℕ}
    (hbound : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
      ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) θ ≠ 0) :
    ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
      ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) θ ≠ 0 := by
  intro θ hθ
  by_cases hle : θ ≤ Real.pi
  · exact hbound θ ⟨by linarith [hθ.1, Real.pi_pos], hle⟩
  · push Not at hle
    obtain ⟨r, hr2, hrN, hne⟩ := hbound (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩
    refine ⟨r, hr2, hrN, ?_⟩
    have hper := iteratedDeriv_blaschkeArg_periodic hσ (by omega : 1 ≤ r) (θ - 2 * Real.pi)
    rw [sub_add_cancel] at hper
    rwa [hper]

private lemma iteratedDeriv_tsum_real {g : ℕ → ℝ → ℝ} {u : ℕ → ℕ → ℝ} {r : ℕ}
    (hg : ∀ n, ContDiff ℝ ⊤ (g n))
    (hu : ∀ k ≤ r, Summable (u k))
    (hbound : ∀ k ≤ r, ∀ n x, ‖iteratedDeriv k (g n) x‖ ≤ u k n) (x : ℝ) :
    iteratedDeriv r (fun y ↦ ∑' n, g n y) x = ∑' n, iteratedDeriv r (g n) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y ↦ ∑' n, g n y) =
        fun y ↦ ∑' n, iteratedDeriv r (g n) y :=
      funext fun y ↦ ih (fun k hk ↦ hu k (by omega)) (fun k hk ↦ hbound k (by omega)) y
    rw [hfun]
    have hdiff : ∀ n, Differentiable ℝ (iteratedDeriv r (g n)) := fun n ↦
      (hg n).differentiable_iteratedDeriv r (by simp)
    have hbound' : ∀ n y, ‖deriv (iteratedDeriv r (g n)) y‖ ≤ u (r + 1) n := fun n y ↦ by
      rw [← iteratedDeriv_succ]
      exact hbound (r + 1) le_rfl n y
    have h0 : Summable (fun n ↦ iteratedDeriv r (g n) 0) :=
      .of_norm_bounded (hu r (by omega)) (fun n ↦ hbound r (by omega) n 0)
    simpa [iteratedDeriv_succ] using deriv_tsum_apply (hu (r + 1) le_rfl) hdiff hbound' h0 x

private lemma iteratedDeriv_mul_exp_sub_one_pow_zero (M : ℕ) :
    ∀ (f : ℝ → ℂ), ContDiff ℝ ⊤ f →
      (∀ m < M, iteratedDeriv m (fun θ : ℝ ↦
        f θ * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ M) 0 = 0) ∧
      iteratedDeriv M (fun θ : ℝ ↦
        f θ * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ M) 0 =
        f 0 * (M.factorial : ℂ) * Complex.I ^ M := by
  induction M with
  | zero =>
    intro f _
    exact ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero m), by simp⟩
  | succ M ih =>
    intro f hf
    let φ : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) - 1
    let g : ℝ → ℂ := fun θ ↦
      deriv f θ * φ θ + ((M + 1 : ℕ) : ℂ) * f θ * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
    have hφ_cd : ContDiff ℝ ⊤ φ :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).sub contDiff_const
    have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ :=
      fun θ ↦ by simpa [φ] using (hasDerivAt_exp_mul_real Complex.I θ).sub_const 1
    have hg_cd : ContDiff ℝ ⊤ g :=
      ((hf.deriv').mul hφ_cd).add
        ((contDiff_const.mul hf).mul
          (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))
    have hstep : deriv (fun θ : ℝ ↦ f θ * φ θ ^ (M + 1)) = fun θ : ℝ ↦ g θ * φ θ ^ M := by
      ext θ
      have hd1 : HasDerivAt f (deriv f θ) θ := (hf.differentiable (by simp) θ).hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ φ t ^ (M + 1))
          (((M + 1 : ℕ) : ℂ) * φ θ ^ M * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
        simpa using (hφ_deriv θ).fun_pow (M + 1)
      refine (hd1.mul hd2).deriv.trans ?_
      dsimp only [g]; rw [pow_succ]; ring
    have hg0 : g 0 = ((M + 1 : ℕ) : ℂ) * Complex.I * f 0 := by
      simp [g, φ]; ring
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · cases m with
      | zero => simp
      | succ m =>
        rw [iteratedDeriv_succ', hstep]
        exact (ih g hg_cd).1 m (by omega)
    · rw [iteratedDeriv_succ', hstep, (ih g hg_cd).2, hg0, Nat.factorial_succ, pow_succ]
      push_cast; ring

private lemma norm_iteratedDeriv_exp_mul_sub_one_pow (M r : ℕ) (θ : ℝ) :
    ‖iteratedDeriv r (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ M) θ‖ ≤
      ((M + 1 : ℝ) ^ r) * (2 : ℝ) ^ M := by
  have hexp : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ M) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (M + 1),
        ((-1 : ℂ) ^ (M - j) * (M.choose j : ℂ)) *
          Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (x : ℂ)) := by
    ext x
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    have hmul : Complex.exp (Complex.I * (x : ℂ)) *
        Complex.exp ((j : ℂ) * (Complex.I * (x : ℂ))) =
        Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp ((j : ℂ) * (Complex.I * (x : ℂ))) * (-1) ^ (M - j) * ↑(M.choose j))
        = ((-1 : ℂ) ^ (M - j) * (M.choose j : ℂ)) *
            (Complex.exp (Complex.I * (x : ℂ)) *
              Complex.exp ((j : ℂ) * (Complex.I * (x : ℂ)))) := by ring
      _ = _ := by rw [hmul]
  rw [hexp]
  have hterm_cd : ∀ j ∈ Finset.range (M + 1),
      ContDiffAt ℝ r (fun x : ℝ ↦ ((-1 : ℂ) ^ (M - j) * (M.choose j : ℂ)) *
        Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (x : ℂ))) θ := fun j _ ↦
    contDiffAt_const.mul ((contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).cexp)
  rw [iteratedDeriv_fun_sum hterm_cd]
  calc ‖∑ j ∈ Finset.range (M + 1), iteratedDeriv r (fun x : ℝ ↦
          ((-1 : ℂ) ^ (M - j) * (M.choose j : ℂ)) *
            Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (x : ℂ))) θ‖
      ≤ ∑ j ∈ Finset.range (M + 1), ‖iteratedDeriv r (fun x : ℝ ↦
          ((-1 : ℂ) ^ (M - j) * (M.choose j : ℂ)) *
            Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (x : ℂ))) θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * ((M + 1 : ℝ) ^ r) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul_real]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
        have he1 : ‖Complex.exp ((Complex.I * ((j + 1 : ℕ) : ℂ)) * (θ : ℂ))‖ = 1 := by
          rw [show (Complex.I * ((j + 1 : ℕ) : ℂ)) * (θ : ℂ) =
            ((((j + 1 : ℕ) * θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [he1, mul_one]
        have hjle : ((j + 1 : ℕ) : ℝ) ≤ (M + 1 : ℝ) := by
          have := Finset.mem_range.mp hj
          exact_mod_cast (by omega : j + 1 ≤ M + 1)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjle r) (by positivity)
    _ = ((M + 1 : ℝ) ^ r) * (2 : ℝ) ^ M := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          mul_comm]

private lemma sum_roots_of_unity {N : ℕ} (hN : 0 < N) (s : ℕ) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (j.1 * s) =
      if N ∣ s then (N : ℂ) else 0 := by
  let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have huN : u ^ N = 1 := by
    dsimp only [u]; rw [← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hN0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ j : Fin N, u ^ (j.1 * (N * k)) = 1 := fun j ↦ by
      rw [show j.1 * (N * k) = N * (j.1 * k) by ring, pow_mul, huN, one_pow]
    simp [u, hterm]
  · have hus : u ^ s ≠ 1 := by
      intro h1
      dsimp only [u] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have heq : ((s : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((s : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I)
            = (s : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hsn : (s : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp (mul_right_cancel₀ h2pi heq)
      have hs_int : (s : ℤ) = k * (N : ℤ) := by exact_mod_cast hsn
      have hk_nn : 0 ≤ k := by nlinarith
      refine hdvd ⟨k.toNat, ?_⟩
      have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
      exact Int.ofNat.inj (by
        change (s : ℤ) = ((N * k.toNat : ℕ) : ℤ)
        push_cast; rw [hkt]; linarith)
    have hsum : ∑ j : Fin N, u ^ (j.1 * s) = ∑ j ∈ Finset.range N, (u ^ s) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ u ^ (j * s))]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, pow_mul]
    rw [hsum, geom_sum_eq hus, ← pow_mul, mul_comm, pow_mul, huN, one_pow, sub_self, zero_div]

private def generalZero (N : ℕ) (t : ℝ) (j : Fin N) : ℂ :=
  let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let ζ : ℂ := (t : ℂ) * Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ)))
  let w : ℂ := starRingEnd ℂ (ζ * u ^ j.1)
  w / (1 + w)

private lemma generalZero_mem_ball_and_ne_zero {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (j : Fin N) :
    generalZero N t j ∈ ball (0 : ℂ) 1 ∧ generalZero N t j ≠ 0 := by
  dsimp only [generalZero]
  set u : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  set ζ : ℂ := (t : ℂ) * Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ)))
  set w : ℂ := starRingEnd ℂ (ζ * u ^ j.1)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ : ‖ζ‖ = t := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_of_nonneg ht0.le,
      show Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ)) =
        ((Real.pi * ((N - 1 : ℕ) : ℝ) / (2 * N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw : ‖w‖ = t := by
    dsimp only [w]; rw [RCLike.norm_conj, norm_mul, norm_pow, hζ, hu, one_pow, mul_one]
  have hden : 1 - t ≤ ‖1 + w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-w)
    simpa [hw] using h1
  have hden_pos : 0 < ‖1 + w‖ := by linarith
  refine ⟨?_, div_ne_zero (norm_pos_iff.mp (hw.symm ▸ ht0)) (norm_pos_iff.mp hden_pos)⟩
  rw [mem_ball_zero_iff, norm_div, hw, div_lt_one hden_pos]
  linarith

private lemma blaschkeArgDeriv_generalZero_eq_tsum {N : ℕ} (hN : 3 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (θ : ℝ) :
    blaschkeArgDeriv (generalZero N t) θ =
      (N : ℝ) + 2 * (N : ℝ) * ∑' m : ℕ, t ^ ((m + 1) * N) *
        (Complex.I ^ ((m + 1) * (N - 1)) * Complex.exp (Complex.I * (θ : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ ((m + 1) * N - 1)).re := by
  let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let ζ : ℂ := (t : ℂ) * Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ)))
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ)) - 1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ : ‖ζ‖ = t := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_of_nonneg ht0.le,
      show Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ)) =
        ((Real.pi * ((N - 1 : ℕ) : ℝ) / (2 * N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζN : ζ ^ N = (t : ℂ) ^ N * Complex.I ^ (N - 1) := by
    dsimp only [ζ]; rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (2 * (N : ℂ))) =
        ((N - 1 : ℕ) : ℂ) * (Real.pi / 2 * Complex.I) := by field_simp [hN0]
    rw [hmul, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hz_le : ‖z‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hζz_lt : ‖ζ * z‖ < 1 := by
    rw [norm_mul, hζ]; nlinarith
  have hterm_id : ∀ j : Fin N,
      (1 + starRingEnd ℂ (generalZero N t j) * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - starRingEnd ℂ (generalZero N t j) * Complex.exp (Complex.I * (θ : ℂ))) =
      -1 + 2 * ((1 + ζ * u ^ j.1) / (1 - ζ * u ^ j.1 * z)) := fun j ↦ by
    have hconj : starRingEnd ℂ (generalZero N t j) = ζ * u ^ j.1 / (1 + ζ * u ^ j.1) := by
      dsimp only [generalZero]; simp [u, ζ]
    rw [hconj]
    have h1 : 1 + ζ * u ^ j.1 ≠ 0 := by
      intro h0
      have hle : 1 - t ≤ ‖1 + ζ * u ^ j.1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(ζ * u ^ j.1))
        simpa [norm_mul, norm_pow, hζ, hu] using this
      rw [h0, norm_zero] at hle; linarith
    have h2 : 1 - ζ * u ^ j.1 * z ≠ 0 := by
      intro h0
      have hnorm : ‖ζ * u ^ j.1 * z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      have hlt : ‖ζ * u ^ j.1 * z‖ < 1 := by
        rw [norm_mul, norm_mul, norm_pow, hζ, hu, one_pow, mul_one]; nlinarith
      linarith
    have hden_eq : 1 - ζ * u ^ j.1 / (1 + ζ * u ^ j.1) * Complex.exp (Complex.I * (θ : ℂ)) =
        (1 - ζ * u ^ j.1 * z) / (1 + ζ * u ^ j.1) := by
      dsimp only [z]; field_simp [h1]; ring
    have hnum_eq : 1 + ζ * u ^ j.1 / (1 + ζ * u ^ j.1) * Complex.exp (Complex.I * (θ : ℂ)) =
        (1 + ζ * u ^ j.1 + ζ * u ^ j.1 * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 + ζ * u ^ j.1) := by
      field_simp [h1]
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ h1]
    field_simp [h2]; dsimp only [z]; ring
  have hgeom : ∀ j : Fin N, HasSum
      (fun s : ℕ ↦ (1 + ζ * u ^ j.1) * (ζ * u ^ j.1 * z) ^ s)
      ((1 + ζ * u ^ j.1) / (1 - ζ * u ^ j.1 * z)) := fun j ↦ by
    have hlt : ‖ζ * u ^ j.1 * z‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, hζ, hu, one_pow, mul_one]; nlinarith
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hlt).mul_left (1 + ζ * u ^ j.1)
  have hsum_j : HasSum
      (fun s : ℕ ↦ (ζ * z) ^ s * (∑ j : Fin N, u ^ (j.1 * s)) +
        ζ ^ (s + 1) * z ^ s * (∑ j : Fin N, u ^ (j.1 * (s + 1))))
      (∑ j : Fin N, (1 + ζ * u ^ j.1) / (1 - ζ * u ^ j.1 * z)) := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ ↦ hgeom j)
    refine h.congr_fun fun s ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp1 : (u ^ j.1) ^ s = u ^ (j.1 * s) := (pow_mul u j.1 s).symm
    have hp2 : u ^ j.1 * u ^ (j.1 * s) = u ^ (j.1 * (s + 1)) := by
      rw [← pow_add, mul_add, mul_one, add_comm]
    have halg : ∀ a b : ℂ, a ^ s * b ^ s * u ^ (j.1 * s) +
        a ^ (s + 1) * b ^ s * u ^ (j.1 * (s + 1)) =
        (1 + a * u ^ j.1) * (a * u ^ j.1 * b) ^ s := fun a b ↦ by
      rw [mul_pow, mul_pow, hp1, add_mul, one_mul, pow_succ]
      calc a ^ s * b ^ s * u ^ (j.1 * s) + a ^ s * a * b ^ s * u ^ (j.1 * (s + 1))
          = a ^ s * b ^ s * u ^ (j.1 * s) + a ^ s * a * b ^ s * (u ^ j.1 * u ^ (j.1 * s)) := by
            rw [hp2]
        _ = a ^ s * u ^ (j.1 * s) * b ^ s + a * u ^ j.1 * (a ^ s * u ^ (j.1 * s) * b ^ s) := by
            ring
    rw [show (ζ * z) ^ s = ζ ^ s * z ^ s from mul_pow ζ z s]
    exact halg ζ z
  have hdecomp_m : ∀ m : ℕ, ζ ^ ((m + 1) * N) * z ^ ((m + 1) * N - 1) =
      ζ * ((ζ * z) ^ N) ^ m * (ζ * z) ^ (N - 1) := fun m ↦ by
    have halg : ∀ a b : ℂ, a ^ ((m + 1) * N) * b ^ ((m + 1) * N - 1) =
        a * ((a * b) ^ N) ^ m * (a * b) ^ (N - 1) := fun a b ↦ by
      rw [← pow_mul, mul_pow, mul_pow]
      have h1 : (m + 1) * N - 1 = N * m + (N - 1) := by
        have : (m + 1) * N = N * m + N := by ring
        omega
      have h2 : (m + 1) * N = 1 + N * m + (N - 1) := by
        have : (m + 1) * N = N * m + N := by ring
        omega
      rw [h1, h2, pow_add, pow_add, pow_one, pow_add]; ring
    exact halg ζ z
  have hsum2 : Summable (fun m : ℕ ↦ ζ ^ ((m + 1) * N) * z ^ ((m + 1) * N - 1)) := by
    have hpow : ‖ζ * z‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg _) hζz_lt (by omega)
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (by positivity) hpow).mul_left ‖ζ‖).mul_right
        (‖ζ * z‖ ^ (N - 1))) fun m ↦ ?_
    rw [hdecomp_m m, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hpart1 : HasSum (fun s : ℕ ↦ (ζ * z) ^ s * (∑ j : Fin N, u ^ (j.1 * s)))
      ((N : ℂ) + (N : ℂ) * ∑' m : ℕ, (ζ * z) ^ ((m + 1) * N)) := by
    have h1 : HasSum (fun k : ℕ ↦ (N : ℂ) * (ζ * z) ^ (k * N))
        ((N : ℂ) + (N : ℂ) * ∑' m : ℕ, (ζ * z) ^ ((m + 1) * N)) := by
      have hgeomN : HasSum (fun k : ℕ ↦ (ζ * z) ^ (k * N)) (∑' k : ℕ, (ζ * z) ^ (k * N)) := by
        have hpow : ‖(ζ * z) ^ N‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hζz_lt (by omega)
        simpa [mul_comm, pow_mul] using (hasSum_geometric_of_norm_lt_one hpow).summable.hasSum
      have hsplit := hgeomN.summable.tsum_eq_zero_add
      have hmul := hgeomN.mul_left (N : ℂ)
      rw [hsplit] at hmul
      simpa [mul_add, mul_one] using hmul
    have hinj : Function.Injective (fun k : ℕ ↦ k * N) := fun a b hab ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hab
    have hsupp : ∀ s : ℕ, s ∉ Set.range (fun k : ℕ ↦ k * N) →
        (ζ * z) ^ s * (∑ j : Fin N, u ^ (j.1 * s)) = 0 := fun s hs ↦ by
      rw [sum_roots_of_unity (by omega)]
      have hndvd : ¬ N ∣ s := fun ⟨k, hk⟩ ↦ hs ⟨k, by linarith⟩
      simp [hndvd]
    refine (hinj.hasSum_iff hsupp).mp ?_
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [sum_roots_of_unity (by omega)]
    simp [mul_comm]
  have hpart2 : HasSum (fun s : ℕ ↦ ζ ^ (s + 1) * z ^ s * (∑ j : Fin N, u ^ (j.1 * (s + 1))))
      ((N : ℂ) * ∑' m : ℕ, ζ ^ ((m + 1) * N) * z ^ ((m + 1) * N - 1)) := by
    have h2 := hsum2.hasSum.mul_left (N : ℂ)
    let ι : ℕ → ℕ := fun m ↦ (m + 1) * N - 1
    have hinj : Function.Injective ι := fun a b hab ↦ by
      dsimp only [ι] at hab
      have h1 : (a + 1) * N = (b + 1) * N := by
        have : 1 ≤ (a + 1) * N := Nat.mul_pos (Nat.succ_pos a) (by omega)
        have : 1 ≤ (b + 1) * N := Nat.mul_pos (Nat.succ_pos b) (by omega)
        omega
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) h1
      omega
    have hsupp : ∀ s : ℕ, s ∉ Set.range ι →
        ζ ^ (s + 1) * z ^ s * (∑ j : Fin N, u ^ (j.1 * (s + 1))) = 0 := fun s hs ↦ by
      rw [sum_roots_of_unity (by omega)]
      have hndvd : ¬ N ∣ (s + 1) := fun ⟨k, hk⟩ ↦ by
        have hk0 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
        refine hs ⟨k - 1, ?_⟩
        dsimp only [ι]
        have : (k - 1 + 1) * N = s + 1 := by rw [Nat.sub_add_cancel hk0, mul_comm, hk]
        omega
      simp [hndvd]
    refine (hinj.hasSum_iff hsupp).mp ?_
    refine h2.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def, ι]
    have hsucc : (m + 1) * N - 1 + 1 = (m + 1) * N :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (by omega))
    rw [hsucc, sum_roots_of_unity (by omega)]
    simp [mul_comm]
  have hsum_total : ∑ j : Fin N, (1 + ζ * u ^ j.1) / (1 - ζ * u ^ j.1 * z) =
      (N : ℂ) + (N : ℂ) * ∑' m : ℕ,
        ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) * z ^ ((m + 1) * N - 1) := by
    rw [hsum_j.unique (hpart1.add hpart2), add_assoc, ← mul_add]
    congr 2
    have hsum1 : Summable (fun m : ℕ ↦ (ζ * z) ^ ((m + 1) * N)) := by
      have hpow : ‖(ζ * z) ^ N‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hζz_lt (by omega)
      have := (hasSum_geometric_of_norm_lt_one hpow).summable.comp_injective Nat.succ_injective
      simpa [Function.comp_def, ← pow_mul, mul_comm] using this
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun m ↦ ?_
    have hsucc : (m + 1) * N = ((m + 1) * N - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (by omega))).symm
    rw [mul_pow, hsucc, pow_succ z, ← hsucc]
    dsimp only [z]; ring
  rw [blaschkeArgDeriv_def, ← Complex.re_sum]
  simp_rw [hterm_id]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, hsum_total]
  have hsum3 : Summable (fun m : ℕ ↦
      ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) * z ^ ((m + 1) * N - 1)) := by
    have hpow : ‖ζ * z‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg _) hζz_lt (by omega)
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (by positivity) hpow).mul_left ‖ζ‖).mul_right
        (‖ζ * z‖ ^ (N - 1))) fun m ↦ ?_
    have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hexp1, mul_one, ← norm_mul, hdecomp_m m, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_pow]
  have hre_tsum : (∑' m : ℕ,
      ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) * z ^ ((m + 1) * N - 1)).re =
      ∑' m : ℕ, t ^ ((m + 1) * N) *
        (Complex.I ^ ((m + 1) * (N - 1)) * Complex.exp (Complex.I * (θ : ℂ)) *
          z ^ ((m + 1) * N - 1)).re := by
    rw [show (∑' m : ℕ, ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) *
        z ^ ((m + 1) * N - 1)).re =
        Complex.reCLM (∑' m : ℕ, ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) *
          z ^ ((m + 1) * N - 1)) from rfl,
      Complex.reCLM.map_tsum hsum3]
    refine tsum_congr fun m ↦ ?_
    have hζm : ζ ^ ((m + 1) * N) = ((t ^ ((m + 1) * N) : ℝ) : ℂ) *
        Complex.I ^ ((m + 1) * (N - 1)) := by
      rw [mul_comm (m + 1) N, pow_mul, hζN, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm N (m + 1), mul_comm (N - 1) (m + 1)]
      push_cast; rfl
    change (ζ ^ ((m + 1) * N) * Complex.exp (Complex.I * (θ : ℂ)) * z ^ ((m + 1) * N - 1)).re = _
    rw [hζm, mul_assoc, mul_assoc, Complex.re_ofReal_mul, ← mul_assoc]
  have hlin : ∀ S : ℂ, (N • (-1 : ℂ) + 2 * ((N : ℂ) + (N : ℂ) * S)).re =
      (N : ℝ) + 2 * (N : ℝ) * S.re := fun S ↦ by
    simp only [nsmul_eq_mul, mul_neg, mul_one, Complex.add_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, zero_mul, sub_zero]
    ring
  rw [hlin, hre_tsum]

private lemma summable_general_majorant (N r : ℕ) (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ ↦ (((m + 1) * N : ℝ) ^ r) * q ^ ((m + 1) * N)) := by
  have hbase : Summable (fun k : ℕ ↦ (k : ℝ) ^ r * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one r (by rwa [Real.norm_of_nonneg hq0])
  have hinj : Function.Injective (fun m : ℕ ↦ (m + 1) * N) := fun a b hab ↦ by
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hab
    omega
  simpa [Function.comp_def, Nat.cast_mul] using hbase.comp_injective hinj

private lemma exists_pos_lower_bound_general_h {N : ℕ} (hN : 3 ≤ N) :
    let h : ℝ → ℂ := fun θ ↦ Complex.I ^ N * Complex.exp (Complex.I * (θ : ℂ)) *
      ((N : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1) *
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ (N - 2)
    ∃ δ > 0, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      δ ≤ ∑ s ∈ Finset.range (N - 1), |iteratedDeriv s (fun x ↦ (h x).re) θ| := by
  intro h
  let f₁ : ℝ → ℂ := fun θ ↦ Complex.I ^ (N - 1) *
    (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ (N - 1))
  have hf₁_cd : ContDiff ℝ ⊤ f₁ :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul
      (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.sub contDiff_const).pow (N - 1)))
  have hf₁_deriv : ∀ θ : ℝ, HasDerivAt f₁ (h θ) θ := fun θ ↦ by
    have he := hasDerivAt_exp_mul_real Complex.I θ
    have hp : HasDerivAt (fun t : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (N - 1))
        (((N - 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ (N - 2) *
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
      have hsub : N - 1 - 1 = N - 2 := by omega
      simpa [hsub] using (he.sub_const 1).fun_pow (N - 1)
    refine ((he.mul hp).const_mul (Complex.I ^ (N - 1))).congr_deriv ?_
    have hN1 : N = (N - 1) + 1 := by omega
    have hN2 : N - 1 = (N - 2) + 1 := by omega
    have hcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    dsimp only [h]
    rw [hcast, hN1, pow_succ, ← hN1, hN2, pow_succ (Complex.exp (Complex.I * (θ : ℂ)) - 1),
      ← hN2]
    ring
  have hh_eq_deriv : h = deriv f₁ := funext fun θ ↦ (hf₁_deriv θ).deriv.symm
  have hh_cd : ContDiff ℝ ⊤ h := hh_eq_deriv ▸ hf₁_cd.deriv'
  have hpos_all : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      0 < ∑ s ∈ Finset.range (N - 1), |iteratedDeriv s (fun x ↦ (h x).re) θ| := by
    intro θ hθ
    by_cases hθ0 : θ = 0
    · subst hθ0
      refine Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨N - 2, Finset.mem_range.mpr (by omega), ?_⟩
      rw [abs_pos, iteratedDeriv_re_eq hh_cd.contDiffAt (N - 2), hh_eq_deriv,
        ← iteratedDeriv_succ', show (N - 2) + 1 = N - 1 by omega]
      dsimp only [f₁]
      rw [iteratedDeriv_const_mul_field]
      have hval := (iteratedDeriv_mul_exp_sub_one_pow_zero (N - 1)
        (fun x ↦ Complex.exp (Complex.I * (x : ℂ)))
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).2
      rw [hval]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hi2 : Complex.I ^ (N - 1) * (((N - 1).factorial : ℂ) * Complex.I ^ (N - 1)) =
          (((-1 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) : ℝ) : ℂ) := by
        calc Complex.I ^ (N - 1) * (((N - 1).factorial : ℂ) * Complex.I ^ (N - 1))
            = (Complex.I ^ (N - 1)) ^ 2 * ((N - 1).factorial : ℂ) := by ring
          _ = (Complex.I ^ 2) ^ (N - 1) * ((N - 1).factorial : ℂ) := by
              rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]
          _ = ((-1 : ℂ) ^ (N - 1)) * ((N - 1).factorial : ℂ) := by rw [Complex.I_sq]
          _ = (((-1 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hi2, Complex.ofReal_re]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
        intro h1
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hmul : (θ : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          calc (θ : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hθk : θ = (k : ℝ) * (2 * Real.pi) :=
          Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
        have hk0 : k = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
            nlinarith [hθ.1, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            nlinarith [hθ.2, Real.pi_pos]
        subst hk0; exact hθ0 (by simpa using hθk)
      set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hz1 : ‖z‖ = 1 := by
        dsimp only [z]; rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hz_ne1 : z - 1 ≠ 0 := sub_ne_zero.mpr hexp_ne
      have hNz_ne : (N : ℂ) * z - 1 ≠ 0 := by
        intro h0
        have : ‖(N : ℂ) * z‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
        rw [norm_mul, Complex.norm_natCast, hz1, mul_one] at this
        have : (N : ℝ) ≥ 3 := by exact_mod_cast hN
        linarith
      have hh_ne : h θ ≠ 0 := by
        dsimp only [h]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero N Complex.I_ne_zero)
          (Complex.exp_ne_zero _)) hNz_ne) (pow_ne_zero (N - 2) hz_ne1)
      have hh_deriv : HasDerivAt h (h θ * (Complex.I + (N : ℂ) * Complex.I * z / ((N : ℂ) * z - 1) +
          ((N - 2 : ℕ) : ℂ) * (Complex.I * z / (z - 1)))) θ := by
        have he := hasDerivAt_exp_mul_real Complex.I θ
        have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I ^ N * Complex.exp (Complex.I * (t : ℂ)))
            (Complex.I ^ N * (Complex.I * z)) θ := he.const_mul _
        have h2 : HasDerivAt (fun t : ℝ ↦ (N : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - 1)
            ((N : ℂ) * (Complex.I * z)) θ := (he.const_mul (N : ℂ)).sub_const 1
        have h3 : HasDerivAt (fun t : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (N - 2))
            (((N - 2 : ℕ) : ℂ) * (z - 1) ^ (N - 3) * (Complex.I * z)) θ := by
          have hsub : N - 2 - 1 = N - 3 := by omega
          simpa [hsub, z] using (he.sub_const 1).fun_pow (N - 2)
        refine ((h1.mul h2).mul h3).congr_deriv ?_
        have hN3 : N - 2 = (N - 3) + 1 := by omega
        dsimp only [h]
        have hpow : (z - 1) ^ (N - 2) = (z - 1) ^ (N - 3) * (z - 1) := by
          rw [hN3, pow_succ]
        change (Complex.I ^ N * (Complex.I * z) * ((N : ℂ) * z - 1) +
            Complex.I ^ N * z * ((N : ℂ) * (Complex.I * z))) * (z - 1) ^ (N - 2) +
            Complex.I ^ N * z * ((N : ℂ) * z - 1) *
              (((N - 2 : ℕ) : ℂ) * (z - 1) ^ (N - 3) * (Complex.I * z)) =
          Complex.I ^ N * z * ((N : ℂ) * z - 1) * (z - 1) ^ (N - 2) *
            (Complex.I + (N : ℂ) * Complex.I * z / ((N : ℂ) * z - 1) +
              ((N - 2 : ℕ) : ℂ) * (Complex.I * z / (z - 1)))
        rw [mul_add, mul_add]
        have ht2 : Complex.I ^ N * z * ((N : ℂ) * z - 1) * (z - 1) ^ (N - 2) *
            ((N : ℂ) * Complex.I * z / ((N : ℂ) * z - 1)) =
            Complex.I ^ N * z * (z - 1) ^ (N - 2) * ((N : ℂ) * Complex.I * z) := by
          calc _ = Complex.I ^ N * z * (z - 1) ^ (N - 2) *
                (((N : ℂ) * z - 1) * ((N : ℂ) * Complex.I * z / ((N : ℂ) * z - 1))) := by ring
            _ = _ := by rw [mul_div_cancel₀ _ hNz_ne]
        have ht3 : Complex.I ^ N * z * ((N : ℂ) * z - 1) * (z - 1) ^ (N - 2) *
            (((N - 2 : ℕ) : ℂ) * (Complex.I * z / (z - 1))) =
            Complex.I ^ N * z * ((N : ℂ) * z - 1) * (z - 1) ^ (N - 3) *
              (((N - 2 : ℕ) : ℂ) * (Complex.I * z)) := by
          rw [hpow]
          calc _ = Complex.I ^ N * z * ((N : ℂ) * z - 1) * (z - 1) ^ (N - 3) *
                ((N - 2 : ℕ) : ℂ) * ((z - 1) * (Complex.I * z / (z - 1))) := by ring
            _ = _ := by rw [mul_div_cancel₀ _ hz_ne1]; ring
        rw [ht2, ht3]; ring
      have him_pos : 0 < (deriv h θ / h θ).im := by
        rw [hh_deriv.deriv, mul_div_cancel_left₀ _ hh_ne]
        have hterm1 : ((N : ℂ) * Complex.I * z / ((N : ℂ) * z - 1)) =
            Complex.I + Complex.I / ((N : ℂ) * z - 1) := by
          field_simp [hNz_ne]; ring
        have him_small : |(Complex.I / ((N : ℂ) * z - 1)).im| ≤ 1 / ((N : ℝ) - 1) := by
          have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          calc |(Complex.I / ((N : ℂ) * z - 1)).im|
              ≤ ‖Complex.I / ((N : ℂ) * z - 1)‖ := Complex.abs_im_le_norm _
            _ = 1 / ‖(N : ℂ) * z - 1‖ := by rw [norm_div, Complex.norm_I]
            _ ≤ 1 / ((N : ℝ) - 1) := by
                refine one_div_le_one_div_of_le hN_pos ?_
                have hrev := norm_sub_norm_le ((N : ℂ) * z) 1
                rw [norm_mul, Complex.norm_natCast, hz1, mul_one, norm_one] at hrev
                exact hrev
        have him_half : (Complex.I * z / (z - 1)).im = 1 / 2 := by
          have hnsq : z.re * z.re + z.im * z.im = 1 := by
            have := Complex.normSq_eq_norm_sq z
            rw [hz1, one_pow, Complex.normSq_apply] at this; exact this
          have hz_sq : Complex.normSq (z - 1) = 2 * (1 - z.re) := by
            rw [Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
            linarith
          have h1z_ne : 1 - z.re ≠ 0 := by
            intro h0
            have hnsq0 := hz_sq
            rw [h0, mul_zero] at hnsq0
            exact hz_ne1 (Complex.normSq_eq_zero.mp hnsq0)
          rw [Complex.div_im, hz_sq]
          simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
            Complex.sub_re, Complex.one_re, Complex.mul_re, zero_sub, Complex.sub_im,
            Complex.one_im, sub_zero]
          field_simp [h1z_ne]; linarith
        rw [hterm1]
        simp only [Complex.add_im, Complex.I_im, Complex.mul_im, Complex.natCast_re,
          Complex.natCast_im, zero_mul, add_zero, him_half]
        have hN_real : (3 : ℝ) ≤ N := by exact_mod_cast hN
        have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]
        have hbound_im : -(1 / ((N : ℝ) - 1)) ≤ (Complex.I / ((N : ℂ) * z - 1)).im :=
          neg_le_of_abs_le him_small
        have hdiv_le : 1 / ((N : ℝ) - 1) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hre_or : (h θ).re ≠ 0 ∨ deriv (fun x ↦ (h x).re) θ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h1 : (h θ).re = 0 := hboth.1
        have h2 : (deriv h θ).re = 0 := by
          have := hboth.2
          rwa [← iteratedDeriv_one, iteratedDeriv_re_eq hh_cd.contDiffAt 1,
            iteratedDeriv_one] at this
        have hdiv_real : deriv h θ / h θ = (((deriv h θ).im / (h θ).im : ℝ) : ℂ) := by
          have hz_eq : h θ = ((h θ).im : ℂ) * Complex.I := Complex.ext (by simp [h1]) (by simp)
          have hw_eq : deriv h θ = ((deriv h θ).im : ℂ) * Complex.I :=
            Complex.ext (by simp [h2]) (by simp)
          conv_lhs => rw [hz_eq, hw_eq]
          rw [mul_div_mul_right _ _ Complex.I_ne_zero]
          push_cast; rfl
        rw [hdiv_real, Complex.ofReal_im] at him_pos
        exact lt_irrefl 0 him_pos
      rcases hre_or with h0 | h1
      · refine Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simpa using h0
      · refine Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        simpa using h1
  let F : ℝ → ℝ := fun θ ↦ ∑ s ∈ Finset.range (N - 1), |iteratedDeriv s (fun x ↦ (h x).re) θ|
  have hF_cont : Continuous F := by
    have hre_cd : ContDiff ℝ ⊤ (fun x : ℝ ↦ (h x).re) := Complex.reCLM.contDiff.comp hh_cd
    have hterm_cont : ∀ s ∈ Finset.range (N - 1),
        Continuous (fun θ : ℝ ↦ |iteratedDeriv s (fun x ↦ (h x).re) θ|) := fun s _ ↦
      (hre_cd.continuous_iteratedDeriv s (by simp)).abs
    have hsum_cont : ∀ s : Finset ℕ, (∀ i ∈ s, Continuous (fun θ : ℝ ↦
        |iteratedDeriv i (fun x ↦ (h x).re) θ|)) →
        Continuous (fun θ : ℝ ↦ ∑ i ∈ s, |iteratedDeriv i (fun x ↦ (h x).re) θ|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using continuous_const
      | @insert a s ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    exact hsum_cont _ hterm_cont
  have hne_Icc : (Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hF_cont.continuousOn
  exact ⟨F θ₀, hpos_all θ₀ hθ₀_mem, fun θ hθ ↦ hθ₀_min hθ⟩

/-- For every $N \ge 3$, there exists a finite Blaschke product of degree $N$ with all zeros in
$\mathbb{D} \setminus \{0\}$ and maximal critical order `blaschkeMaxOrder σ = N`. -/
theorem exists_degree_eq_blaschkeMaxOrder_eq {N : ℕ} (hN : 3 ≤ N) :
    ∃ σ : Fin N → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧ blaschkeMaxOrder σ = N := by
  let h : ℝ → ℂ := fun θ ↦ Complex.I ^ N * Complex.exp (Complex.I * (θ : ℂ)) *
    ((N : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1) *
    (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ (N - 2)
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_lower_bound_general_h hN
  let g_base : ℕ → ℝ → ℝ := fun m θ ↦
    (Complex.I ^ ((m + 1) * (N - 1)) * Complex.exp (Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ ((m + 1) * N - 1)).re
  have hg_base_cd : ∀ m : ℕ, ContDiff ℝ ⊤ (g_base m) := fun m ↦
    Complex.reCLM.contDiff.comp
      ((contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul
        (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.sub contDiff_const).pow _))
  have hg_base_bound : ∀ m r : ℕ, ∀ θ : ℝ,
      ‖iteratedDeriv r (g_base m) θ‖ ≤ (((m + 1) * N : ℝ) ^ r) * (2 : ℝ) ^ ((m + 1) * N) := by
    intro m r θ
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.I ^ ((m + 1) * (N - 1)) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1))) :=
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul
        (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.sub contDiff_const).pow _))
    have hfun : g_base m = fun x : ℝ ↦ (Complex.I ^ ((m + 1) * (N - 1)) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1))).re := by
      ext x; dsimp only [g_base]; ring_nf
    rw [hfun, iteratedDeriv_re_eq hcd.contDiffAt r, iteratedDeriv_const_mul_field]
    have h1 : ‖(Complex.I ^ ((m + 1) * (N - 1)) * iteratedDeriv r (fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1)) θ).re‖ ≤
        ‖Complex.I ^ ((m + 1) * (N - 1)) * iteratedDeriv r (fun x : ℝ ↦
          Complex.exp (Complex.I * (x : ℂ)) *
            (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1)) θ‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul] at h1
    have h2 := norm_iteratedDeriv_exp_mul_sub_one_pow ((m + 1) * N - 1) r θ
    have hsucc : ((m + 1) * N - 1 : ℕ) + 1 = (m + 1) * N :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (by omega))
    have hcast : (((m + 1) * N - 1 : ℕ) : ℝ) + 1 = ((m + 1) * N : ℝ) := by
      exact_mod_cast hsucc
    have hpow2 : (2 : ℝ) ^ ((m + 1) * N - 1) ≤ (2 : ℝ) ^ ((m + 1) * N) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc ‖(Complex.I ^ ((m + 1) * (N - 1)) * _).re‖
        ≤ (((m + 1) * N - 1 : ℕ) + 1 : ℝ) ^ r * (2 : ℝ) ^ ((m + 1) * N - 1) := h1.trans h2
      _ = (((m + 1) * N : ℝ) ^ r) * (2 : ℝ) ^ ((m + 1) * N - 1) := by rw [hcast]
      _ ≤ (((m + 1) * N : ℝ) ^ r) * (2 : ℝ) ^ ((m + 1) * N) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
  let tailTerm : ℕ → ℕ → ℝ := fun r m ↦
    2 * (N : ℝ) * (64 : ℝ) ^ N * (((m + 2) * N : ℝ) ^ r) * (1 / 4 : ℝ) ^ ((m + 2) * N)
  have htail_sum : ∀ r : ℕ, Summable (tailTerm r) := fun r ↦ by
    have h1 := (summable_general_majorant N r hN (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective Nat.succ_injective
    have h2 : (fun m : ℕ ↦ 2 * (N : ℝ) * (64 : ℝ) ^ N *
        ((((m + 1 : ℕ) + 1 : ℝ) * (N : ℝ)) ^ r * (1 / 4 : ℝ) ^ (((m + 1) + 1) * N))) =
        tailTerm r := by
      ext m; dsimp only [tailTerm]; push_cast; ring
    rw [← h2]
    exact h1.mul_left (2 * (N : ℝ) * (64 : ℝ) ^ N)
  let C : ℝ := ∑ s ∈ Finset.range (N - 1), ∑' m : ℕ, tailTerm (s + 1) m
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun s _ ↦ tsum_nonneg fun m ↦ by
    dsimp only [tailTerm]; positivity
  let t : ℝ := min (1 / 8) ((N : ℝ) * δ / (C + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (mul_pos (by positivity) hδ0) (by linarith))
  have ht8 : t ≤ 1 / 8 := min_le_left _ _
  have htC : t ≤ (N : ℝ) * δ / (C + 1) := min_le_right _ _
  let σ : Fin N → ℂ := generalZero N t
  have hσ_all : ∀ j : Fin N, σ j ∈ ball (0 : ℂ) 1 ∧ σ j ≠ 0 := fun j ↦
    generalZero_mem_ball_and_ne_zero ht0 (by linarith) j
  have hσ : ∀ j : Fin N, σ j ∈ ball (0 : ℂ) 1 := fun j ↦ (hσ_all j).1
  have hne : ∃ j : Fin N, σ j ≠ 0 := ⟨⟨0, by omega⟩, (hσ_all ⟨0, by omega⟩).2⟩
  refine ⟨σ, hσ_all, ?_⟩
  have hiter_deriv : ∀ r : ℕ, 1 ≤ r → ∀ θ : ℝ,
      iteratedDeriv (r + 1) (blaschkeArg σ) θ =
        2 * (N : ℝ) * ∑' m : ℕ, t ^ ((m + 1) * N) * iteratedDeriv r (g_base m) θ := by
    intro r hr θ
    rw [iteratedDeriv_succ_blaschkeArg hσ]
    have hfun : blaschkeArgDeriv σ = fun x ↦
        (N : ℝ) + (2 * (N : ℝ)) * ∑' m : ℕ, (t ^ ((m + 1) * N) * g_base m x) :=
      funext (blaschkeArgDeriv_generalZero_eq_tsum hN ht0 ht8)
    rw [hfun, iteratedDeriv_const_add (by omega : 0 < r), iteratedDeriv_const_mul_field]
    congr 1
    have hu : ∀ k ≤ r, Summable (fun m : ℕ ↦
        (((m + 1) * N : ℝ) ^ k) * (2 * t) ^ ((m + 1) * N)) := fun k _ ↦
      summable_general_majorant N k hN (by positivity) (by linarith)
    have hbd : ∀ k ≤ r, ∀ m x,
        ‖iteratedDeriv k (fun y ↦ t ^ ((m + 1) * N) * g_base m y) x‖ ≤
          (((m + 1) * N : ℝ) ^ k) * (2 * t) ^ ((m + 1) * N) := fun k _ m x ↦ by
      rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc t ^ ((m + 1) * N) * ‖iteratedDeriv k (g_base m) x‖
          ≤ t ^ ((m + 1) * N) * ((((m + 1) * N : ℝ) ^ k) * (2 : ℝ) ^ ((m + 1) * N)) :=
            mul_le_mul_of_nonneg_left (hg_base_bound m k x) (by positivity)
        _ = (((m + 1) * N : ℝ) ^ k) * (2 * t) ^ ((m + 1) * N) := by rw [mul_pow]; ring
    have hts := iteratedDeriv_tsum_real
      (g := fun m y ↦ t ^ ((m + 1) * N) * g_base m y)
      (fun m ↦ contDiff_const.mul (hg_base_cd m)) hu hbd θ
    simpa [iteratedDeriv_const_mul_field] using hts
  have hg_zero_lt : ∀ m r : ℕ, r < (m + 1) * N - 1 → iteratedDeriv r (g_base m) 0 = 0 := by
    intro m r hr
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.I ^ ((m + 1) * (N - 1)) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1))) :=
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul
        (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.sub contDiff_const).pow _))
    have hfun : g_base m = fun x : ℝ ↦ (Complex.I ^ ((m + 1) * (N - 1)) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ ((m + 1) * N - 1))).re := by
      ext x; dsimp only [g_base]; ring_nf
    rw [hfun, iteratedDeriv_re_eq hcd.contDiffAt r, iteratedDeriv_const_mul_field,
      (iteratedDeriv_mul_exp_sub_one_pow_zero ((m + 1) * N - 1)
        (fun x ↦ Complex.exp (Complex.I * (x : ℂ)))
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).1 r hr, mul_zero, Complex.zero_re]
  have hg0_eq : iteratedDeriv (N - 1) (g_base 0) 0 =
      (-1 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) := by
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.I ^ (N - 1) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ (N - 1))) :=
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul
        (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.sub contDiff_const).pow _))
    have hfun : g_base 0 = fun x : ℝ ↦ (Complex.I ^ (N - 1) *
        (Complex.exp (Complex.I * (x : ℂ)) *
          (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ (N - 1))).re := by
      ext x; dsimp only [g_base]; simp [mul_assoc]
    rw [hfun, iteratedDeriv_re_eq hcd.contDiffAt (N - 1), iteratedDeriv_const_mul_field,
      (iteratedDeriv_mul_exp_sub_one_pow_zero (N - 1)
        (fun x ↦ Complex.exp (Complex.I * (x : ℂ)))
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hi2 : Complex.I ^ (N - 1) * (((N - 1).factorial : ℂ) * Complex.I ^ (N - 1)) =
        (((-1 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) : ℝ) : ℂ) := by
      calc Complex.I ^ (N - 1) * (((N - 1).factorial : ℂ) * Complex.I ^ (N - 1))
          = (Complex.I ^ (N - 1)) ^ 2 * ((N - 1).factorial : ℂ) := by ring
        _ = (Complex.I ^ 2) ^ (N - 1) * ((N - 1).factorial : ℂ) := by
            rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]
        _ = ((-1 : ℂ) ^ (N - 1)) * ((N - 1).factorial : ℂ) := by rw [Complex.I_sq]
        _ = (((-1 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hi2, Complex.ofReal_re]
  have hg0_deriv : deriv (g_base 0) = fun x ↦ (h x).re := by
    ext θ
    have he := hasDerivAt_exp_mul_real Complex.I θ
    have hp : HasDerivAt (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ (N - 1))
        (((N - 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ (N - 2) *
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
      have hsub : N - 1 - 1 = N - 2 := by omega
      simpa [hsub] using (he.sub_const 1).fun_pow (N - 1)
    have hfull : HasDerivAt (fun x : ℝ ↦ Complex.I ^ (N - 1) * Complex.exp (Complex.I * (x : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ (N - 1)) (h θ) θ := by
      refine ((he.const_mul (Complex.I ^ (N - 1))).mul hp).congr_deriv ?_
      have hN1 : N = (N - 1) + 1 := by omega
      have hN2 : N - 1 = (N - 2) + 1 := by omega
      have hcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      dsimp only [h]
      rw [hcast, hN1, pow_succ, ← hN1, hN2, pow_succ (Complex.exp (Complex.I * (θ : ℂ)) - 1),
        ← hN2]
      ring
    have hfun : g_base 0 = fun x : ℝ ↦ (Complex.I ^ (N - 1) * Complex.exp (Complex.I * (x : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ)) - 1) ^ (N - 1)).re := by
      ext x; simp [g_base]
    rw [hfun]
    exact (hasDerivAt_re_comp hfull).deriv
  rw [blaschkeMaxOrder_eq_iff hσ hne]
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, ?_⟩, blaschkeOrderAt_le_of_periodic hσ fun θ hθ ↦ ?_⟩
  · rw [blaschkeOrderAt_eq_iff hσ hne (by omega : 2 ≤ N)]
    refine ⟨fun r hr2 hrN ↦ ?_, ?_⟩
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [hiter_deriv r' (by omega) 0]
      have hzero : (fun m : ℕ ↦ t ^ ((m + 1) * N) * iteratedDeriv r' (g_base m) 0) = fun _ ↦ 0 := by
        ext m
        have hlt : r' < (m + 1) * N - 1 := by
          have : 1 * N ≤ (m + 1) * N := Nat.mul_le_mul_right N (Nat.succ_pos m)
          omega
        simp [hg_zero_lt m r' hlt]
      rw [hzero, tsum_zero, mul_zero]
    · have hN_eq : iteratedDeriv N (blaschkeArg σ) 0 =
          iteratedDeriv ((N - 1) + 1) (blaschkeArg σ) 0 := by congr 1; omega
      rw [hN_eq, hiter_deriv (N - 1) (by omega) 0]
      have hsingle : (∑' m : ℕ, t ^ ((m + 1) * N) * iteratedDeriv (N - 1) (g_base m) 0) =
          t ^ N * iteratedDeriv (N - 1) (g_base 0) 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm
          have hlt : N - 1 < (m + 1) * N - 1 := by
            have : 2 * N ≤ (m + 1) * N := Nat.mul_le_mul_right N (by omega)
            omega
          simp [hg_zero_lt m (N - 1) hlt]
      rw [hsingle, hg0_eq]
      exact mul_ne_zero (by positivity) (mul_ne_zero (pow_ne_zero N ht0.ne')
        (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
  · have hsum_pos :
        0 < ∑ s ∈ Finset.range (N - 1), |iteratedDeriv (s + 2) (blaschkeArg σ) θ| := by
      have hdiff_le : ∀ s ∈ Finset.range (N - 1),
          |iteratedDeriv (s + 2) (blaschkeArg σ) θ -
            2 * (N : ℝ) * t ^ N * iteratedDeriv s (fun x ↦ (h x).re) θ| ≤
            t ^ (2 * N) * ∑' m : ℕ, tailTerm (s + 1) m := fun s _ ↦ by
        rw [show s + 2 = (s + 1) + 1 by omega, hiter_deriv (s + 1) (by omega) θ]
        have hsum_m : Summable (fun m : ℕ ↦
            t ^ ((m + 1) * N) * iteratedDeriv (s + 1) (g_base m) θ) := by
          refine Summable.of_norm_bounded (summable_general_majorant N (s + 1) hN (by positivity)
            (by linarith : 2 * t < 1)) fun m ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          calc t ^ ((m + 1) * N) * ‖iteratedDeriv (s + 1) (g_base m) θ‖
              ≤ t ^ ((m + 1) * N) * ((((m + 1) * N : ℝ) ^ (s + 1)) * (2 : ℝ) ^ ((m + 1) * N)) :=
                mul_le_mul_of_nonneg_left (hg_base_bound m (s + 1) θ) (by positivity)
            _ = (((m + 1) * N : ℝ) ^ (s + 1)) * (2 * t) ^ ((m + 1) * N) := by rw [mul_pow]; ring
        rw [hsum_m.tsum_eq_zero_add, mul_add]
        have hlead : 2 * (N : ℝ) * (t ^ ((0 + 1) * N) * iteratedDeriv (s + 1) (g_base 0) θ) =
            2 * (N : ℝ) * t ^ N * iteratedDeriv s (fun x ↦ (h x).re) θ := by
          rw [iteratedDeriv_succ', hg0_deriv]; simp [mul_assoc]
        rw [hlead, add_sub_cancel_left]
        have htail_bd : ∀ m : ℕ, ‖2 * (N : ℝ) * (t ^ ((m + 2) * N) *
            iteratedDeriv (s + 1) (g_base (m + 1)) θ)‖ ≤ t ^ (2 * N) * tailTerm (s + 1) m := by
          intro m
          rw [norm_mul (2 * (N : ℝ)), norm_mul (t ^ ((m + 2) * N)),
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ ((m + 2) * N))]
          have hpow_t : t ^ ((m + 2) * N) ≤ t ^ (2 * N) * (1 / 8 : ℝ) ^ (m * N) := by
            rw [show (m + 2) * N = 2 * N + m * N by ring, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht8 _) (by positivity)
          have hpow_simp : (1 / 8 : ℝ) ^ (m * N) * (2 : ℝ) ^ ((m + 2) * N) =
              (64 : ℝ) ^ N * (1 / 4 : ℝ) ^ ((m + 2) * N) := by
            have h64 : (64 : ℝ) ^ N = (8 : ℝ) ^ (2 * N) := by
              rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
            rw [h64, show (m + 2) * N = 2 * N + m * N by ring, pow_add, pow_add]
            have h8 : (1 / 8 : ℝ) ^ (m * N) * (2 : ℝ) ^ (m * N) = (1 / 4 : ℝ) ^ (m * N) := by
              rw [← mul_pow]; norm_num
            have h2 : (8 : ℝ) ^ (2 * N) * (1 / 4 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * N) := by
              rw [← mul_pow]; norm_num
            calc (1 / 8 : ℝ) ^ (m * N) * ((2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (m * N))
                = (2 : ℝ) ^ (2 * N) * ((1 / 8 : ℝ) ^ (m * N) * (2 : ℝ) ^ (m * N)) := by ring
              _ = (8 : ℝ) ^ (2 * N) * (1 / 4 : ℝ) ^ (2 * N) * (1 / 4 : ℝ) ^ (m * N) := by
                  rw [h8, h2]
              _ = (8 : ℝ) ^ (2 * N) * ((1 / 4 : ℝ) ^ (2 * N) * (1 / 4 : ℝ) ^ (m * N)) := by ring
          have hgb : ‖iteratedDeriv (s + 1) (g_base (m + 1)) θ‖ ≤
              (((m + 2) * N : ℝ) ^ (s + 1)) * (2 : ℝ) ^ ((m + 2) * N) := by
            have h0 := hg_base_bound (m + 1) (s + 1) θ
            have hcast1 : ((↑(m + 1) + 1) * (N : ℝ)) = ((m + 2 : ℝ) * (N : ℝ)) := by
              push_cast; ring
            have hcast2 : (m + 1 + 1) * N = (m + 2) * N := by ring
            rwa [hcast1, hcast2] at h0
          calc 2 * (N : ℝ) * (t ^ ((m + 2) * N) * ‖iteratedDeriv (s + 1) (g_base (m + 1)) θ‖)
              ≤ 2 * (N : ℝ) * (t ^ ((m + 2) * N) *
                  ((((m + 2) * N : ℝ) ^ (s + 1)) * (2 : ℝ) ^ ((m + 2) * N))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgb (by positivity)) (by positivity)
            _ ≤ 2 * (N : ℝ) * (t ^ (2 * N) * (1 / 8 : ℝ) ^ (m * N) *
                  ((((m + 2) * N : ℝ) ^ (s + 1)) * (2 : ℝ) ^ ((m + 2) * N))) := by gcongr
            _ = t ^ (2 * N) * (2 * (N : ℝ) * (((m + 2) * N : ℝ) ^ (s + 1)) *
                  ((1 / 8 : ℝ) ^ (m * N) * (2 : ℝ) ^ ((m + 2) * N))) := by ring
            _ = t ^ (2 * N) * tailTerm (s + 1) m := by
                rw [hpow_simp]; dsimp only [tailTerm]; ring
        have hdom : Summable (fun m : ℕ ↦ t ^ (2 * N) * tailTerm (s + 1) m) :=
          (htail_sum (s + 1)).mul_left (t ^ (2 * N))
        have hnorm_sum : Summable (fun m : ℕ ↦ ‖2 * (N : ℝ) *
            (t ^ ((m + 2) * N) * iteratedDeriv (s + 1) (g_base (m + 1)) θ)‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bd hdom
        rw [← Real.norm_eq_abs, ← tsum_mul_left, ← tsum_mul_left]
        exact (norm_tsum_le_tsum_norm hnorm_sum).trans
          (Summable.tsum_le_tsum htail_bd hnorm_sum hdom)
      have htri : ∀ s ∈ Finset.range (N - 1),
          2 * (N : ℝ) * t ^ N * |iteratedDeriv s (fun x ↦ (h x).re) θ| -
            t ^ (2 * N) * ∑' m : ℕ, tailTerm (s + 1) m ≤
          |iteratedDeriv (s + 2) (blaschkeArg σ) θ| := fun s hs ↦ by
        have h1 := hdiff_le s hs
        have h2 := abs_sub_abs_le_abs_sub
          (2 * (N : ℝ) * t ^ N * iteratedDeriv s (fun x ↦ (h x).re) θ)
          (iteratedDeriv (s + 2) (blaschkeArg σ) θ)
        rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) * t ^ N)] at h2
        linarith
      have hsum_ge := Finset.sum_le_sum htri
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
      have hδ_θ := hδ θ ⟨hθ.1.le, hθ.2⟩
      have htN_le : t ^ N ≤ t := by
        calc t ^ N ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le (by linarith) (by omega)
          _ = t := pow_one t
      have hC_lt : C * t ^ N < (N : ℝ) * δ := by
        have h1 : C * t ≤ (N : ℝ) * δ * (C / (C + 1)) := by
          calc C * t ≤ C * ((N : ℝ) * δ / (C + 1)) := mul_le_mul_of_nonneg_left htC hC_nn
            _ = (N : ℝ) * δ * (C / (C + 1)) := by ring
        have h2 : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h3 : (N : ℝ) * δ * (C / (C + 1)) < (N : ℝ) * δ :=
          mul_lt_of_lt_one_right (mul_pos (by positivity) hδ0) h2
        exact (mul_le_mul_of_nonneg_left htN_le hC_nn).trans_lt (h1.trans_lt h3)
      have h2N : t ^ (2 * N) = t ^ N * t ^ N := by rw [two_mul, pow_add]
      have hNδ_pos : 0 < (N : ℝ) * δ := mul_pos (by positivity) hδ0
      have hstrict : 0 < 2 * (N : ℝ) * t ^ N * δ - t ^ (2 * N) * C := by
        rw [h2N]
        have hfac : 2 * (N : ℝ) * t ^ N * δ - t ^ N * t ^ N * C =
            t ^ N * (2 * (N : ℝ) * δ - C * t ^ N) := by ring
        rw [hfac]
        exact mul_pos (pow_pos ht0 N) (by linarith)
      have hle2 : 2 * (N : ℝ) * t ^ N * δ - t ^ (2 * N) * C ≤
          2 * (N : ℝ) * t ^ N *
            (∑ s ∈ Finset.range (N - 1), |iteratedDeriv s (fun x ↦ (h x).re) θ|) -
            t ^ (2 * N) * C :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hδ_θ (by positivity)) _
      exact hstrict.trans_le (hle2.trans hsum_ge)
    by_contra hall; push Not at hall
    have h0 : ∑ s ∈ Finset.range (N - 1), |iteratedDeriv (s + 2) (blaschkeArg σ) θ| = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hall (s + 2) (by omega) (by have := Finset.mem_range.mp hs; omega), abs_zero]
    linarith

end Papers.arxiv_2401_17520

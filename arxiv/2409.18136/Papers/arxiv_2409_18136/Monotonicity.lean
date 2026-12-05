module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_18136.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2409_18136.Basis
import Papers.arxiv_2409_18136.ExtendedChebyshev

/-!
# Monotonicity and Sign Criteria for Fundamental Function Derivatives

Formalization of Section 4 of `arXiv:2409.18136v1`:
- `Prop3`: for real exponents $\Lambda_n \in \mathbb{R}^{n+1}$ ($n \ge 1$, generalizing $n \ge 2$),
  $\Phi_{\Lambda_n}'(x) > 0$ for all $x > 0$ iff $\exists j,\ \lambda_j \ge 0$.
- `\eqref{seconddeerid}`: second-derivative recurrence
  $\Phi_{\Lambda_n}'' = \Phi_{\Lambda_{n-2}} + \lambda_n^2 \Phi_{\Lambda_n} +
  (\lambda_n + \lambda_{n-1}) \Phi_{\Lambda_{n-1}}$ (and its $n = 1$ analogue).
- Repaired `Prop4`: for $n \ge 2$ (or $n = 1$ with $\Lambda_n \ne 0$), if $\lambda_j + \lambda_k
  \ge 0$ for some $j \ne k$, then $\Phi_{\Lambda_n}'(x) > 0$ and $\Phi_{\Lambda_n}''(x) > 0$ for
  all $x > 0$.
- Symmetric-exponent corollary: if $-\Lambda_n$ is a permutation of $\Lambda_n$, then
  $\Phi_{\Lambda_n}^{(k)}(x) \ge 0$ for all $k \in \mathbb{N}$ and all $x \ge 0$.
- Final theorem: if $\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ for all $x > 0$, then
  $\sum_{j=0}^n \mathrm{Re}\,\lambda_j \ge 0$ (and $\sum_{j=0}^n \lambda_j \ge 0$ for real
  exponents).

## Main declarations

- `Papers.arxiv_2409_18136.firstDeriv_pos_iff_exists_nonneg_of_real` (`Prop3`)
- `Papers.arxiv_2409_18136.secondDeriv_fundamentalFun_eq` (`\eqref{seconddeerid}`)
- `Papers.arxiv_2409_18136.secondDeriv_fundamentalFun_two_eq`
- `Papers.arxiv_2409_18136.deriv_and_secondDeriv_pos_of_add_nonneg`,
  `Papers.arxiv_2409_18136.deriv_and_secondDeriv_pos_iff_of_add_nonneg` (repaired and sharp
  `Prop4`)
- `Papers.arxiv_2409_18136.iteratedDeriv_pos_of_disjoint_pairs`,
  `Papers.arxiv_2409_18136.third_and_fourthDeriv_pos_of_two_pairs` (`main.tex` lines 856–866)
- `Papers.arxiv_2409_18136.IsSymmetricFreq`, `Papers.arxiv_2409_18136.isSymmetricFreq_def`,
  `Papers.arxiv_2409_18136.isSymmetricFreq_zero`,
  `Papers.arxiv_2409_18136.isSymmetricFreq_perm`,
  `Papers.arxiv_2409_18136.isSymmetricFreq_pair`,
  `Papers.arxiv_2409_18136.isSymmetricFreq_triple`
- `Papers.arxiv_2409_18136.iteratedDeriv_nonneg_of_symmetric` (symmetric-$\Lambda_n$ corollary)
- `Papers.arxiv_2409_18136.sum_re_nonneg_of_iteratedDeriv_succ_nonneg`,
  `Papers.arxiv_2409_18136.sum_im_eq_zero_and_re_nonneg_of_iteratedDeriv_succ_nonneg`,
  `Papers.arxiv_2409_18136.sum_nonneg_of_iteratedDeriv_succ_nonneg` (Section 4 final theorem)

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 4 (lines 752–900): `Prop3`, `Prop4`, `\eqref{seconddeerid}`, symmetric-$\Lambda_n$
    corollary, and final theorem.

## Formalization Notes

- `Prop4` (`main.tex` lines 807–816): omits $n \ge 2$ (or $\Lambda_n \ne 0$ when $n = 1$); at
  $n = 1, \Lambda_1 = (0, 0)$ we have $\lambda_0 + \lambda_1 = 0 \ge 0$ yet $\Phi_{(0,0)}''(x) = 0$
  for all $x > 0$. Repaired in `Papers.arxiv_2409_18136.deriv_and_secondDeriv_pos_of_add_nonneg`.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators Interval
open Filter MeasureTheory intervalIntegral Topology

private theorem hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  Complex.ofRealCLM.hasDerivAt (x := u)

private theorem deriv_fundamentalFun_eq {n : ℕ} (Λ : Fin (n + 2) → ℂ) :
    deriv (fundamentalFun Λ) =
      fun t ↦ Λ (Fin.last (n + 1)) * fundamentalFun Λ t + fundamentalFun (Fin.init Λ) t := by
  ext t
  have h := congrFun (expDiffStep_fundamentalFun Λ) t
  rw [expDiffStep_def] at h
  linear_combination h

private theorem iteratedDeriv_add_eq (f : ℝ → ℂ) (j k : ℕ) :
    iteratedDeriv (j + k) f = iteratedDeriv j (iteratedDeriv k f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add]
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]

private theorem exists_perm_map_two {α : Type*} {a b j k : α}
    (hab : a ≠ b) (hjk : j ≠ k) : ∃ σ : Equiv.Perm α, σ a = j ∧ σ b = k := by
  classical
  let τ₁ := Equiv.swap a j
  let τ₂ := Equiv.swap (τ₁ b) k
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · have hj_ne : j ≠ τ₁ b := by
      have hne := τ₁.injective.ne hab
      simpa [τ₁] using hne
    change τ₂ (τ₁ a) = j
    have hτ₁a : τ₁ a = j := Equiv.swap_apply_left a j
    rw [hτ₁a]
    exact Equiv.swap_apply_of_ne_of_ne hj_ne hjk
  · change τ₂ (τ₁ b) = k
    exact Equiv.swap_apply_left (τ₁ b) k

private theorem fundamentalFun_real_im_zero {n : ℕ} (Λ : Fin (n + 1) → ℝ) (t : ℝ) :
    (fundamentalFun (Complex.ofReal ∘ Λ) t).im = 0 :=
  fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by simp⟩ t

private theorem fundamentalFun_real_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (fundamentalFun (Complex.ofReal ∘ Λ) x).re := by
  rcases hx.eq_or_lt with rfl | hpos
  · rcases n with _ | n
    · simp
    · simp [fundamentalFun_succ_dim_zero]
  · exact (fundamentalFun_pos_of_real Λ hpos).le

private theorem fundamentalFun_real_succ_re {n : ℕ} (Λ : Fin (n + 2) → ℝ) (x : ℝ) :
    (fundamentalFun (Complex.ofReal ∘ Λ) x).re =
      ∫ t in (0 : ℝ)..x, Real.exp (Λ (Fin.last (n + 1)) * (x - t)) *
        (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t).re := by
  rw [fundamentalFun_succ_dim]
  have hlast : (Complex.ofReal ∘ Λ) (Fin.last (n + 1)) = (Λ (Fin.last (n + 1)) : ℂ) := rfl
  have hinit : Fin.init (Complex.ofReal ∘ Λ) = Complex.ofReal ∘ Fin.init Λ := rfl
  rw [hlast, hinit]
  have hfun : (fun t : ℝ ↦ Complex.exp ((Λ (Fin.last (n + 1)) : ℂ) * ((x - t : ℝ) : ℂ)) *
        fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t) =
      fun t : ℝ ↦ ((Real.exp (Λ (Fin.last (n + 1)) * (x - t)) *
        (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t).re : ℝ) : ℂ) := by
    ext t
    have him := fundamentalFun_real_im_zero (Fin.init Λ) t
    have hexp : Complex.exp ((Λ (Fin.last (n + 1)) : ℂ) * ((x - t : ℝ) : ℂ)) =
        ((Real.exp (Λ (Fin.last (n + 1)) * (x - t)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hexp]
    apply Complex.ext
    · simp [Complex.mul_re, him]
    · simp [Complex.mul_im, him]
  rw [hfun, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-! ### `Prop3`: sign of $\Phi_{\Lambda_n}'$ on $(0, \infty)$ -/

section Prop3

private theorem fundamentalFun_real_le_pow_mul_exp :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℝ) {ε : ℝ}, (∀ j, Λ j ≤ ε) → ∀ {x : ℝ}, 0 ≤ x →
      (fundamentalFun (Complex.ofReal ∘ Λ) x).re ≤
        x ^ n / (Nat.factorial n : ℝ) * Real.exp (ε * x)
  | 0, Λ, ε, hε, x, hx => by
    have hexp : Complex.exp ((Λ 0 : ℂ) * (x : ℂ)) = ((Real.exp (Λ 0 * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [fundamentalFun_zero_dim]
    simp only [Function.comp_apply, hexp, Complex.ofReal_re, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hε 0) hx)
  | n + 1, Λ, ε, hε, x, hx => by
    rw [fundamentalFun_real_succ_re]
    have hcont1 : Continuous (fun t : ℝ ↦ Real.exp (Λ (Fin.last (n + 1)) * (x - t)) *
        (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t).re) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (Complex.continuous_re.comp
          (contDiff_fundamentalFun (Complex.ofReal ∘ Fin.init Λ)).continuous)
    have hcont2 : Continuous (fun t : ℝ ↦ (Real.exp (ε * x) / (Nat.factorial n : ℝ)) * t ^ n) :=
      continuous_const.mul (continuous_pow n)
    have hmono :
        ∫ t in (0 : ℝ)..x, Real.exp (Λ (Fin.last (n + 1)) * (x - t)) *
          (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t).re ≤
        ∫ t in (0 : ℝ)..x, (Real.exp (ε * x) / (Nat.factorial n : ℝ)) * t ^ n := by
      refine intervalIntegral.integral_mono_on hx
        (hcont1.intervalIntegrable 0 x) (hcont2.intervalIntegrable 0 x) fun t ht ↦ ?_
      have h1 : Real.exp (Λ (Fin.last (n + 1)) * (x - t)) ≤ Real.exp (ε * (x - t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hε _) (by linarith [ht.2]))
      have h2 := fundamentalFun_real_le_pow_mul_exp (Fin.init Λ) (fun i ↦ hε i.castSucc) ht.1
      have hnn := fundamentalFun_real_nonneg (Fin.init Λ) ht.1
      calc
        Real.exp (Λ (Fin.last (n + 1)) * (x - t)) *
            (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) t).re ≤
          Real.exp (ε * (x - t)) * (t ^ n / (Nat.factorial n : ℝ) * Real.exp (ε * t)) :=
            mul_le_mul h1 h2 hnn (Real.exp_pos _).le
        _ = (Real.exp (ε * x) / (Nat.factorial n : ℝ)) * t ^ n := by
            have hmul : Real.exp (ε * (x - t)) *
                (t ^ n / (Nat.factorial n : ℝ) * Real.exp (ε * t)) =
                (Real.exp (ε * (x - t)) * Real.exp (ε * t)) / (Nat.factorial n : ℝ) * t ^ n := by
              ring
            rw [hmul, ← Real.exp_add, show ε * (x - t) + ε * t = ε * x by ring]
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.factorial_succ]
    push_cast
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hn1]

/-- Sign criterion for $\Phi_{\Lambda_n}'$ (`Prop3`, generalized to $n \ge 1$): for real exponents
$\Lambda_n \in \mathbb{R}^{n+1}$ with $n \ge 1$, $\Phi_{\Lambda_n}'(x) > 0$ for all $x > 0$ iff
there exists $j \in \{0, \dots, n\}$ with $\lambda_j \ge 0$. -/
theorem firstDeriv_pos_iff_exists_nonneg_of_real {n : ℕ} (hn : 1 ≤ n) (Λ : Fin (n + 1) → ℝ) :
    (∀ x : ℝ, 0 < x → 0 < (iteratedDeriv 1 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re) ↔
      ∃ j : Fin (n + 1), 0 ≤ Λ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  constructor
  · intro hpos
    by_contra hneg
    push Not at hneg
    let ε : ℝ := Finset.univ.sup' Finset.univ_nonempty Λ
    have hε_lt : ε < 0 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hneg j
    have hΛ_le : ∀ j, Λ j ≤ ε := fun j ↦ Finset.le_sup' Λ (Finset.mem_univ j)
    let φ : ℝ → ℝ := fun x ↦ (fundamentalFun (Complex.ofReal ∘ Λ) x).re
    have hφ_cont : Continuous φ :=
      Complex.continuous_re.comp (contDiff_fundamentalFun (Complex.ofReal ∘ Λ)).continuous
    have hφ_bound : ∀ x : ℝ, 0 ≤ x →
        φ x ≤ x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp (ε * x) := fun x hx ↦
      fundamentalFun_real_le_pow_mul_exp Λ hΛ_le hx
    have h_tendsto_bound :
        Tendsto (fun x : ℝ ↦ x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp (ε * x))
          atTop (𝓝 0) := by
      let c : ℝ := (-ε)⁻¹ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
      have hε_neg : 0 < -ε := neg_pos.mpr hε_lt
      have h_inner : Tendsto (fun x : ℝ ↦ (-ε * x) ^ (m + 1) * Real.exp (-(-ε * x)))
          atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          (tendsto_id.const_mul_atTop hε_neg)
      have h_scaled := h_inner.const_mul c
      rw [mul_zero] at h_scaled
      refine h_scaled.congr fun x ↦ ?_
      have hne : -ε ≠ 0 := hε_neg.ne'
      simp only [c]
      rw [show -(-ε * x) = ε * x by ring, mul_pow]
      have hinv : (-ε)⁻¹ ^ (m + 1) * (-ε) ^ (m + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
      calc
        ((-ε)⁻¹ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
            ((-ε) ^ (m + 1) * x ^ (m + 1) * Real.exp (ε * x)) =
          (((-ε)⁻¹ ^ (m + 1) * (-ε) ^ (m + 1)) *
            (x ^ (m + 1) * Real.exp (ε * x))) / (Nat.factorial (m + 1) : ℝ) := by ring
        _ = x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp (ε * x) := by
          rw [hinv, one_mul]; ring
    have hφ_tendsto : Tendsto φ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_bound
        (Filter.eventually_ge_atTop 0 |>.mono fun x hx ↦ fundamentalFun_real_nonneg Λ hx)
        (Filter.eventually_ge_atTop 0 |>.mono fun x hx ↦ hφ_bound x hx)
    have hφ1_pos : 0 < φ 1 := fundamentalFun_pos_of_real Λ zero_lt_one
    have hev : ∀ᶠ x in atTop, φ x < φ 1 ∧ 1 < x :=
      (hφ_tendsto.eventually (gt_mem_nhds hφ1_pos)).and (eventually_gt_atTop 1)
    obtain ⟨M, hM_lt, hM_gt1⟩ := hev.exists
    obtain ⟨c, hc_mem, hc_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, by linarith⟩ hφ_cont.continuousOn
    have hφ0 : φ 0 = 0 := by simp [φ, fundamentalFun_succ_dim_zero]
    have hφ1_le : φ 1 ≤ φ c := hc_max ⟨zero_le_one, hM_gt1.le⟩
    have hc_ne0 : c ≠ 0 := by
      rintro rfl
      linarith
    have hc_neM : c ≠ M := by
      rintro rfl
      linarith
    have hc_Ioo : c ∈ Set.Ioo 0 M :=
      ⟨lt_of_le_of_ne hc_mem.1 hc_ne0.symm, lt_of_le_of_ne hc_mem.2 hc_neM⟩
    have hloc : IsLocalMax φ c := hc_max.isLocalMax (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
    have hderiv0 : deriv φ c = 0 := hloc.deriv_eq_zero
    have hpos_c := hpos c hc_Ioo.1
    rw [re_iteratedDeriv_fundamentalFun, iteratedDeriv_one] at hpos_c
    exact hpos_c.ne' hderiv0
  · rintro ⟨j, hj⟩ x hx
    let σ := Equiv.swap j (Fin.last (m + 1))
    let Λ' := Λ ∘ σ
    have hperm : fundamentalFun (Complex.ofReal ∘ Λ) = fundamentalFun (Complex.ofReal ∘ Λ') :=
      (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
    have hlast : Λ' (Fin.last (m + 1)) = Λ j := by simp [Λ', σ]
    have hstep := congrArg Complex.re (congrFun (deriv_fundamentalFun_eq (Complex.ofReal ∘ Λ')) x)
    have hinit : Fin.init (Complex.ofReal ∘ Λ') = Complex.ofReal ∘ Fin.init Λ' := rfl
    have hlast_c : (Complex.ofReal ∘ Λ') (Fin.last (m + 1)) = (Λ j : ℂ) := by
      simp [Function.comp_apply, hlast]
    rw [hperm, iteratedDeriv_one, hstep, Complex.add_re, hinit,
      hlast_c, show (Λ j : ℂ) * fundamentalFun (Complex.ofReal ∘ Λ') x =
        ((Λ j : ℝ) : ℂ) * fundamentalFun (Complex.ofReal ∘ Λ') x from rfl,
      Complex.re_ofReal_mul]
    have hpos1 : 0 < (fundamentalFun (Complex.ofReal ∘ Λ') x).re := fundamentalFun_pos_of_real Λ' hx
    have hpos2 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re :=
      fundamentalFun_pos_of_real (Fin.init Λ') hx
    nlinarith

end Prop3

/-! ### Identity `\eqref{seconddeerid}` and `Prop4` -/

section Prop4

/-- Second-derivative recurrence `\eqref{seconddeerid}`: for $n + 3$ exponents ($n \ge 0$),
$\Phi_{\Lambda_{n+2}}''(x) = \Phi_{\Lambda_n}(x) + \lambda_{n+2}^2 \Phi_{\Lambda_{n+2}}(x) +
(\lambda_{n+2} + \lambda_{n+1})\, \Phi_{\Lambda_{n+1}}(x)$. -/
theorem secondDeriv_fundamentalFun_eq {n : ℕ} (Λ : Fin (n + 3) → ℂ) (x : ℝ) :
    iteratedDeriv 2 (fundamentalFun Λ) x =
      fundamentalFun (Fin.init (Fin.init Λ)) x +
        (Λ (Fin.last (n + 2))) ^ 2 * fundamentalFun Λ x +
        (Λ (Fin.last (n + 2)) + Λ (Fin.castSucc (Fin.last (n + 1)))) *
          fundamentalFun (Fin.init Λ) x := by
  let μ := Λ (Fin.last (n + 2))
  let ν := Λ (Fin.castSucc (Fin.last (n + 1)))
  have hν : (Fin.init Λ) (Fin.last (n + 1)) = ν := rfl
  have h1 := deriv_fundamentalFun_eq Λ
  have h2 := deriv_fundamentalFun_eq (Fin.init Λ)
  have h2x := congrFun h2 x
  rw [hν] at h2x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  nth_rw 1 [h1]
  have hd1 : HasDerivAt (fun t ↦ μ * fundamentalFun Λ t) (μ * deriv (fundamentalFun Λ) x) x :=
    ((contDiff_fundamentalFun Λ).differentiable (by simp)).differentiableAt.hasDerivAt.const_mul μ
  have hd2 : HasDerivAt (fundamentalFun (Fin.init Λ)) (deriv (fundamentalFun (Fin.init Λ)) x) x :=
    ((contDiff_fundamentalFun (Fin.init Λ)).differentiable (by simp)).differentiableAt.hasDerivAt
  rw [(hd1.fun_add hd2).deriv, congrFun h1 x, h2x]
  change μ * (μ * fundamentalFun Λ x + fundamentalFun (Fin.init Λ) x) +
      (ν * fundamentalFun (Fin.init Λ) x + fundamentalFun (Fin.init (Fin.init Λ)) x) =
    fundamentalFun (Fin.init (Fin.init Λ)) x + μ ^ 2 * fundamentalFun Λ x +
      (μ + ν) * fundamentalFun (Fin.init Λ) x
  ring

/-- Second-derivative identity in the $2$-exponent ($n = 1$) case:
$\Phi_{(\lambda_0, \lambda_1)}''(x) = \lambda_1^2 \Phi_{(\lambda_0, \lambda_1)}(x) +
(\lambda_1 + \lambda_0) \Phi_{(\lambda_0)}(x)$. -/
theorem secondDeriv_fundamentalFun_two_eq (Λ : Fin 2 → ℂ) (x : ℝ) :
    iteratedDeriv 2 (fundamentalFun Λ) x =
      (Λ 1) ^ 2 * fundamentalFun Λ x + (Λ 1 + Λ 0) * fundamentalFun (Fin.init Λ) x := by
  have h1 := deriv_fundamentalFun_eq Λ
  have hlast : Λ (Fin.last 1) = Λ 1 := rfl
  have h0 : (Fin.init Λ) (Fin.last 0) = Λ 0 := rfl
  have h2x : deriv (fundamentalFun (Fin.init Λ)) x = Λ 0 * fundamentalFun (Fin.init Λ) x := by
    have hstep := congrFun (expDiffOp_fundamentalFun (Fin.init Λ)) x
    rw [expDiffOp_succ, expDiffOp_zero, expDiffStep_def, Pi.zero_apply, h0] at hstep
    exact sub_eq_zero.mp hstep
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  nth_rw 1 [h1]
  have hd1 : HasDerivAt (fun t ↦ Λ (Fin.last 1) * fundamentalFun Λ t)
      (Λ (Fin.last 1) * deriv (fundamentalFun Λ) x) x :=
    ((contDiff_fundamentalFun Λ).differentiable (by simp)).differentiableAt.hasDerivAt.const_mul _
  have hd2 : HasDerivAt (fundamentalFun (Fin.init Λ)) (deriv (fundamentalFun (Fin.init Λ)) x) x :=
    ((contDiff_fundamentalFun (Fin.init Λ)).differentiable (by simp)).differentiableAt.hasDerivAt
  rw [(hd1.fun_add hd2).deriv, congrFun h1 x, h2x, hlast]
  ring

/-- Positivity of $\Phi_{\Lambda_n}'$ and $\Phi_{\Lambda_n}''$ (`Prop4`, repaired): for real
exponents $\Lambda_n \in \mathbb{R}^{n+1}$ with $n \ge 2$ (or $\Lambda_n \ne 0$ when $n = 1$), if
there exist $j \ne k$ with $\lambda_j + \lambda_k \ge 0$, then $\Phi_{\Lambda_n}'(x) > 0$ and
$\Phi_{\Lambda_n}''(x) > 0$ for all $x > 0$. -/
theorem deriv_and_secondDeriv_pos_of_add_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℝ)
    (hnondeg : 2 ≤ n ∨ Λ ≠ 0) {j k : Fin (n + 1)} (hjk : j ≠ k) (hadd : 0 ≤ Λ j + Λ k)
    {x : ℝ} (hx : 0 < x) :
    0 < (iteratedDeriv 1 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re ∧
      0 < (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re := by
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hjk (Fin.ext (by omega))
  have hex_nonneg : ∃ i : Fin (n + 1), 0 ≤ Λ i := by
    by_contra hall
    push Not at hall
    linarith [hall j, hall k]
  refine ⟨(firstDeriv_pos_iff_exists_nonneg_of_real hn1 Λ).mpr hex_nonneg x hx, ?_⟩
  rcases hnondeg with hn2 | hΛ_ne
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hlast_ne : (Fin.last (m + 2) : Fin (m + 3)) ≠ Fin.castSucc (Fin.last (m + 1)) :=
      (Fin.castSucc_lt_last _).ne'
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_two hlast_ne hjk
    let Λ' := Λ ∘ σ
    have hperm : fundamentalFun (Complex.ofReal ∘ Λ) = fundamentalFun (Complex.ofReal ∘ Λ') :=
      (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
    have h2 := congrArg Complex.re
      (secondDeriv_fundamentalFun_eq (Complex.ofReal ∘ Λ') x)
    have hinit1 : Fin.init (Complex.ofReal ∘ Λ') = Complex.ofReal ∘ Fin.init Λ' := rfl
    have hinit2 : Fin.init (Fin.init (Complex.ofReal ∘ Λ')) =
        Complex.ofReal ∘ Fin.init (Fin.init Λ') := rfl
    have hL1 : (Complex.ofReal ∘ Λ') (Fin.last (m + 2)) = (Λ j : ℂ) := by
      simp [Function.comp_apply, Λ', hσ1]
    have hL2 : (Complex.ofReal ∘ Λ') (Fin.castSucc (Fin.last (m + 1))) = (Λ k : ℂ) := by
      simp [Function.comp_apply, Λ', hσ2]
    rw [hperm, h2, hinit2, hinit1, hL1, hL2, Complex.add_re, Complex.add_re]
    have hpow_re : ((Λ j : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') x).re =
        (Λ j) ^ 2 * (fundamentalFun (Complex.ofReal ∘ Λ') x).re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hsum_re : (((Λ j : ℂ) + (Λ k : ℂ)) * fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re =
        (Λ j + Λ k) * (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re := by
      rw [← Complex.ofReal_add, Complex.re_ofReal_mul]
    rw [hpow_re, hsum_re]
    have hp0 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ')) x).re :=
      fundamentalFun_pos_of_real _ hx
    have hp1 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re :=
      fundamentalFun_pos_of_real _ hx
    have hp2 : 0 < (fundamentalFun (Complex.ofReal ∘ Λ') x).re :=
      fundamentalFun_pos_of_real _ hx
    nlinarith [sq_nonneg (Λ j)]
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_map_two (by decide : (1 : Fin 2) ≠ 0) hjk
      let Λ' := Λ ∘ σ
      have hperm : fundamentalFun (Complex.ofReal ∘ Λ) = fundamentalFun (Complex.ofReal ∘ Λ') :=
        (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
      have h2 := congrArg Complex.re
        (secondDeriv_fundamentalFun_two_eq (Complex.ofReal ∘ Λ') x)
      have hinit : Fin.init (Complex.ofReal ∘ Λ') = Complex.ofReal ∘ Fin.init Λ' := rfl
      have hL1 : (Complex.ofReal ∘ Λ') 1 = (Λ j : ℂ) := by simp [Function.comp_apply, Λ', hσ1]
      have hL0 : (Complex.ofReal ∘ Λ') 0 = (Λ k : ℂ) := by simp [Function.comp_apply, Λ', hσ0]
      rw [hperm, h2, hinit, hL1, hL0, Complex.add_re]
      have hpow_re : ((Λ j : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') x).re =
          (Λ j) ^ 2 * (fundamentalFun (Complex.ofReal ∘ Λ') x).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hsum_re :
          (((Λ j : ℂ) + (Λ k : ℂ)) * fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re =
            (Λ j + Λ k) * (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re := by
        rw [← Complex.ofReal_add, Complex.re_ofReal_mul]
      rw [hpow_re, hsum_re]
      have hp1 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re :=
        fundamentalFun_pos_of_real _ hx
      have hp2 : 0 < (fundamentalFun (Complex.ofReal ∘ Λ') x).re :=
        fundamentalFun_pos_of_real _ hx
      have hjk_nz : Λ j ≠ 0 ∨ Λ k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hΛ_ne
        funext i
        have hi : i = j ∨ i = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
        rcases hi with rfl | rfl
        · exact hall.1
        · exact hall.2
      rcases hjk_nz with hj_nz | hk_nz
      · have hj2 : 0 < (Λ j) ^ 2 := sq_pos_of_ne_zero hj_nz
        nlinarith
      · by_cases hj0 : Λ j = 0
        · have hadd_pos : 0 < Λ j + Λ k :=
            lt_of_le_of_ne hadd (fun h ↦ hk_nz (by linarith))
          nlinarith [sq_nonneg (Λ j)]
        · have hj2 : 0 < (Λ j) ^ 2 := sq_pos_of_ne_zero hj0
          nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      have hlast_ne : (Fin.last (m + 2) : Fin (m + 3)) ≠ Fin.castSucc (Fin.last (m + 1)) :=
        (Fin.castSucc_lt_last _).ne'
      obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_two hlast_ne hjk
      let Λ' := Λ ∘ σ
      have hperm : fundamentalFun (Complex.ofReal ∘ Λ) = fundamentalFun (Complex.ofReal ∘ Λ') :=
        (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
      have h2 := congrArg Complex.re
        (secondDeriv_fundamentalFun_eq (Complex.ofReal ∘ Λ') x)
      have hinit1 : Fin.init (Complex.ofReal ∘ Λ') = Complex.ofReal ∘ Fin.init Λ' := rfl
      have hinit2 : Fin.init (Fin.init (Complex.ofReal ∘ Λ')) =
          Complex.ofReal ∘ Fin.init (Fin.init Λ') := rfl
      have hL1 : (Complex.ofReal ∘ Λ') (Fin.last (m + 2)) = (Λ j : ℂ) := by
        simp [Function.comp_apply, Λ', hσ1]
      have hL2 : (Complex.ofReal ∘ Λ') (Fin.castSucc (Fin.last (m + 1))) = (Λ k : ℂ) := by
        simp [Function.comp_apply, Λ', hσ2]
      rw [hperm, h2, hinit2, hinit1, hL1, hL2, Complex.add_re, Complex.add_re]
      have hpow_re : ((Λ j : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') x).re =
          (Λ j) ^ 2 * (fundamentalFun (Complex.ofReal ∘ Λ') x).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hsum_re :
          (((Λ j : ℂ) + (Λ k : ℂ)) * fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re =
            (Λ j + Λ k) * (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re := by
        rw [← Complex.ofReal_add, Complex.re_ofReal_mul]
      rw [hpow_re, hsum_re]
      have hp0 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ')) x).re :=
        fundamentalFun_pos_of_real _ hx
      have hp1 : 0 < (fundamentalFun (Complex.ofReal ∘ Fin.init Λ') x).re :=
        fundamentalFun_pos_of_real _ hx
      have hp2 : 0 < (fundamentalFun (Complex.ofReal ∘ Λ') x).re :=
        fundamentalFun_pos_of_real _ hx
      nlinarith [sq_nonneg (Λ j)]

/-- Sharp necessary and sufficient characterization for `Prop4`: if there exist $j \ne k$ with
$\lambda_j + \lambda_k \ge 0$, then $\Phi_{\Lambda_n}'(x) > 0$ and $\Phi_{\Lambda_n}''(x) > 0$ for
all $x > 0$ iff $n \ge 2$ or $\Lambda_n \ne 0$. -/
theorem deriv_and_secondDeriv_pos_iff_of_add_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℝ)
    {j k : Fin (n + 1)} (hjk : j ≠ k) (hadd : 0 ≤ Λ j + Λ k) :
    (∀ x : ℝ, 0 < x →
      0 < (iteratedDeriv 1 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re ∧
        0 < (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re) ↔
      2 ≤ n ∨ Λ ≠ 0 := by
  refine ⟨fun hpos ↦ ?_, fun hnondeg x hx ↦
    deriv_and_secondDeriv_pos_of_add_nonneg Λ hnondeg hjk hadd hx⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hlt2, rfl⟩ := hnot
  have hn1 : n = 1 := by
    rcases n with _ | _ | _
    · exact (hjk (Fin.ext (by omega))).elim
    · rfl
    · omega
  subst hn1
  have h1 := (hpos 1 zero_lt_one).2
  have h0c : (Complex.ofReal ∘ (0 : Fin 2 → ℝ)) = (0 : Fin 2 → ℂ) := by ext i; simp
  have hzero : iteratedDeriv 2 (fundamentalFun (0 : Fin 2 → ℂ)) 1 = 0 :=
    (iteratedDeriv_succ_fundamentalFun_eq_zero_iff (0 : Fin 2 → ℂ)).mpr rfl 1
  rw [h0c, hzero, Complex.zero_re] at h1
  exact lt_irrefl 0 h1

end Prop4

/-! ### Symmetric-exponent corollary and final theorem -/

section SymmetricAndFinal

/-- A real exponent vector $\Lambda_n \in \mathbb{R}^{n+1}$ is *symmetric* if there exists a
permutation $\pi$ of $\{0, \dots, n\}$ such that $-\lambda_j = \lambda_{\pi(j)}$ for all $j$. -/
@[expose] def IsSymmetricFreq {n : ℕ} (Λ : Fin (n + 1) → ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin (n + 1)), ∀ j, -Λ j = Λ (π j)

/-- Unfolding equivalence for `IsSymmetricFreq`. -/
theorem isSymmetricFreq_def {n : ℕ} (Λ : Fin (n + 1) → ℝ) :
    IsSymmetricFreq Λ ↔ ∃ π : Equiv.Perm (Fin (n + 1)), ∀ j, -Λ j = Λ (π j) := Iff.rfl

/-- Zero frequency vector $\Lambda_n = 0$ is symmetric. -/
theorem isSymmetricFreq_zero {n : ℕ} : IsSymmetricFreq (0 : Fin (n + 1) → ℝ) :=
  ⟨Equiv.refl _, fun _ ↦ by simp⟩

/-- Symmetry of a real frequency vector is preserved under arbitrary permutations. -/
theorem isSymmetricFreq_perm {n : ℕ} {Λ : Fin (n + 1) → ℝ} (h : IsSymmetricFreq Λ)
    (σ : Equiv.Perm (Fin (n + 1))) : IsSymmetricFreq (Λ ∘ σ) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨(σ.trans π).trans σ.symm, fun j ↦ ?_⟩
  simp [hπ (σ j)]

/-- Opposite frequency pair $(-a, a)$ is symmetric for every $a \in \mathbb{R}$. -/
theorem isSymmetricFreq_pair (a : ℝ) : IsSymmetricFreq ![-a, a] :=
  ⟨Equiv.swap 0 1, fun j ↦ by fin_cases j <;> simp⟩

/-- Symmetric triple $(-a, 0, a)$ is symmetric for every $a \in \mathbb{R}$. -/
theorem isSymmetricFreq_triple (a : ℝ) : IsSymmetricFreq ![-a, 0, a] :=
  ⟨Equiv.swap 0 2, fun j ↦ by fin_cases j <;> simp [Equiv.swap_apply_def]⟩

private theorem card_filter_succ_real {m : ℕ} (Λ : Fin (m + 1) → ℝ) (v : ℝ) :
    (Finset.univ.filter fun j ↦ Λ j = v).card =
      (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = v).card +
        if Λ (Fin.last m) = v then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rfl

private theorem isSymmetricFreq_init_init {m : ℕ} {Λ : Fin (m + 3) → ℝ}
    (hsym : IsSymmetricFreq Λ)
    (hpair : Λ (Fin.last (m + 2)) + Λ (Fin.castSucc (Fin.last (m + 1))) = 0) :
    IsSymmetricFreq (Fin.init (Fin.init Λ)) := by
  obtain ⟨π, hπ⟩ := hsym
  have hcard_le : ∀ v : ℝ,
      (Finset.univ.filter fun j ↦ Λ j = v).card ≤
        (Finset.univ.filter fun j ↦ Λ j = -v).card := by
    intro v
    refine Finset.card_le_card_of_injOn π ?_ (fun i _ j _ h ↦ π.injective h)
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith [hπ j]
  have hcard_eq : ∀ v : ℝ,
      (Finset.univ.filter fun j ↦ Λ j = v).card =
        (Finset.univ.filter fun j ↦ Λ j = -v).card := fun v ↦
    le_antisymm (hcard_le v) (by simpa [neg_neg] using hcard_le (-v))
  let Λ' := Fin.init (Fin.init Λ)
  have hcard_red : ∀ v : ℝ,
      (Finset.univ.filter fun j ↦ Λ' j = v).card =
        (Finset.univ.filter fun j ↦ Λ' j = -v).card := by
    intro v
    have hs1 := card_filter_succ_real Λ v
    have hs2 := card_filter_succ_real (Fin.init Λ) v
    have hs1n := card_filter_succ_real Λ (-v)
    have hs2n := card_filter_succ_real (Fin.init Λ) (-v)
    have hinit_last : (Fin.init Λ) (Fin.last (m + 1)) = Λ (Fin.castSucc (Fin.last (m + 1))) := rfl
    have hpair_eq : Λ (Fin.last (m + 2)) = -Λ (Fin.castSucc (Fin.last (m + 1))) :=
      eq_neg_of_add_eq_zero_left hpair
    have heqv := hcard_eq v
    rw [hs1, hs2, hs1n, hs2n, hinit_last, hpair_eq] at heqv
    simp only [neg_eq_iff_eq_neg, neg_neg] at heqv
    change (Finset.univ.filter fun j ↦ Λ' j = v).card + _ + _ =
      (Finset.univ.filter fun j ↦ Λ' j = -v).card + _ + _ at heqv
    omega
  have hcard_fib : ∀ v : ℝ,
      Fintype.card { j : Fin (m + 1) // -Λ' j = v } =
        Fintype.card { j : Fin (m + 1) // Λ' j = v } := fun v ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ -Λ' j = v) =
        Finset.univ.filter fun j : Fin (m + 1) ↦ Λ' j = -v := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hfilt]
    exact (hcard_red v).symm
  refine ⟨Equiv.ofFiberEquiv fun v ↦ Fintype.equivOfCardEq (hcard_fib v), fun j ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map (fun v ↦ Fintype.equivOfCardEq (hcard_fib v)) j).symm

private theorem iteratedDeriv_zero_params_nonneg {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (iteratedDeriv k (fundamentalFun (0 : Fin (n + 1) → ℂ)) x).re := by
  have hPhi : fundamentalFun (0 : Fin (n + 1) → ℂ) =
      fun t : ℝ ↦ (t : ℂ) ^ n / (Nat.factorial n : ℂ) := funext fundamentalFun_zero_params
  have hder : ∀ m : ℕ, ∀ t : ℝ,
      iteratedDeriv m (fun u : ℝ ↦ (u : ℂ) ^ n) t =
        ((Nat.descFactorial n m : ℕ) : ℂ) * (t : ℂ) ^ (n - m) := by
    intro m t
    induction m generalizing t with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv m (fun u : ℝ ↦ (u : ℂ) ^ n) =
          fun u : ℝ ↦ ((Nat.descFactorial n m : ℕ) : ℂ) * (u : ℂ) ^ (n - m) :=
        funext fun u ↦ ih u
      rw [hfn]
      have hd : HasDerivAt (fun u : ℝ ↦ ((Nat.descFactorial n m : ℕ) : ℂ) * (u : ℂ) ^ (n - m))
          (((Nat.descFactorial n m : ℕ) : ℂ) *
            (((n - m : ℕ) : ℂ) * (t : ℂ) ^ (n - m - 1))) t := by
        simpa using ((hasDerivAt_ofReal t).fun_pow (n - m)).const_mul
          ((Nat.descFactorial n m : ℕ) : ℂ)
      rw [hd.deriv, Nat.descFactorial_succ, show n - (m + 1) = n - m - 1 from rfl]
      push_cast
      ring
  rw [hPhi, iteratedDeriv_div_const, hder k x]
  have hcast : (((Nat.descFactorial n k : ℕ) : ℂ) * (x : ℂ) ^ (n - k)) / (Nat.factorial n : ℂ) =
      (((Nat.descFactorial n k : ℝ) * x ^ (n - k) / (Nat.factorial n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  positivity

/-- Iterated pairwise-nonnegative derivative positivity (`main.tex` lines 856–866): if
$\Lambda_n \in \mathbb{R}^{n+1}$ contains $r \ge 1$ pairwise disjoint pairs of indices with
nonnegative frequency sums and $2r \le n$ (or $\Lambda_n \ne 0$), then
$\Phi_{\Lambda_n}^{(d)}(x) > 0$ for all $1 \le d \le 2r$ and all $x > 0$. -/
theorem iteratedDeriv_pos_of_disjoint_pairs :
    ∀ {r : ℕ}, 1 ≤ r →
      ∀ {n : ℕ} (Λ : Fin (n + 1) → ℝ) (p : Fin r → Bool → Fin (n + 1)),
        Function.Injective (Function.uncurry p) →
        (∀ i : Fin r, 0 ≤ Λ (p i false) + Λ (p i true)) →
        (2 * r ≤ n ∨ Λ ≠ 0) →
        ∀ {d : ℕ}, 1 ≤ d → d ≤ 2 * r → ∀ {x : ℝ}, 0 < x →
          0 < (iteratedDeriv d (fundamentalFun (Complex.ofReal ∘ Λ)) x).re := by
  intro r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction m with
  | zero =>
    intro n Λ p hp_inj hp_sum hnondeg d hd1 hd2 x hx
    have hne : p 0 false ≠ p 0 true := fun h ↦ by
      have hinj := @hp_inj (0, false) (0, true) h
      simp at hinj
    have h12 := deriv_and_secondDeriv_pos_of_add_nonneg Λ
      (by simpa using hnondeg) hne (hp_sum 0) hx
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · exact h12.1
    · exact h12.2
  | succ m ih =>
    intro n Λ p hp_inj hp_sum hnondeg d hd1 hd2 x hx
    have hcard_le : 2 * (m + 2) ≤ n + 1 := by
      have hc := Fintype.card_le_of_injective (Function.uncurry p) hp_inj
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hchoice : ∃ (i₀ : Fin (m + 2)) (b₀ : Bool),
        2 * (m + 1) ≤ k ∨ Λ (p i₀ b₀) ≠ 0 := by
      by_cases hk : 2 * (m + 1) ≤ k
      · exact ⟨0, false, Or.inl hk⟩
      · have hcard_eq : Fintype.card (Fin (m + 2) × Bool) = Fintype.card (Fin (k + 3)) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          omega
        have hbij : Function.Bijective (Function.uncurry p) :=
          (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, hcard_eq⟩
        have hΛ_ne : Λ ≠ 0 := hnondeg.resolve_left (by omega)
        have hex_nz : ∃ idx : Fin (k + 3), Λ idx ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hΛ_ne (funext hall)
        obtain ⟨idx, hidx⟩ := hex_nz
        obtain ⟨⟨i₀, b₀⟩, hsurj⟩ := hbij.2 idx
        have hpeq : p i₀ b₀ = idx := hsurj
        rw [← hpeq] at hidx
        exact ⟨i₀, b₀, Or.inr hidx⟩
    obtain ⟨i₀, b₀, hi₀⟩ := hchoice
    have hlast_ne : (Fin.last (k + 2) : Fin (k + 3)) ≠ Fin.castSucc (Fin.last (k + 1)) :=
      (Fin.castSucc_lt_last _).ne'
    have hp_ne : p i₀ b₀ ≠ p i₀ (!b₀) := fun h ↦ by
      have hinj := @hp_inj (i₀, b₀) (i₀, !b₀) h
      cases b₀ <;> simp at hinj
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_two hlast_ne hp_ne
    let Λ' := Λ ∘ σ
    have hperm : fundamentalFun (Complex.ofReal ∘ Λ) = fundamentalFun (Complex.ofReal ∘ Λ') :=
      (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
    rw [hperm]
    have hL1 : Λ' (Fin.last (k + 2)) = Λ (p i₀ b₀) := by simp [Λ', hσ1]
    have hL2 : Λ' (Fin.castSucc (Fin.last (k + 1))) = Λ (p i₀ (!b₀)) := by simp [Λ', hσ2]
    have hsum_i₀ : 0 ≤ Λ (p i₀ b₀) + Λ (p i₀ (!b₀)) := by
      cases b₀
      · simpa using hp_sum i₀
      · simpa [add_comm] using hp_sum i₀
    have hlt_rem : ∀ (i : Fin (m + 1)) (b : Bool),
        (σ.symm (p (i₀.succAbove i) b)).val < k + 1 := by
      intro i b
      have hne_i : i₀.succAbove i ≠ i₀ := i₀.succAbove_ne i
      have hne_last : σ.symm (p (i₀.succAbove i) b) ≠ Fin.last (k + 2) := fun h ↦ by
        have h1 : p (i₀.succAbove i) b = p i₀ b₀ := by
          have := congrArg σ h
          simpa [hσ1] using this
        exact hne_i (congrArg Prod.fst (@hp_inj (i₀.succAbove i, b) (i₀, b₀) h1))
      have hne_prev : σ.symm (p (i₀.succAbove i) b) ≠ Fin.castSucc (Fin.last (k + 1)) := fun h ↦ by
        have h1 : p (i₀.succAbove i) b = p i₀ (!b₀) := by
          have := congrArg σ h
          simpa [hσ2] using this
        exact hne_i (congrArg Prod.fst (@hp_inj (i₀.succAbove i, b) (i₀, !b₀) h1))
      have hv1 : (σ.symm (p (i₀.succAbove i) b)).val ≠ k + 2 :=
        fun h ↦ hne_last (Fin.ext h)
      have hv2 : (σ.symm (p (i₀.succAbove i) b)).val ≠ k + 1 :=
        fun h ↦ hne_prev (Fin.ext h)
      have hv_lt := (σ.symm (p (i₀.succAbove i) b)).isLt
      omega
    let q₂ : Fin (m + 1) → Bool → Fin (k + 1) :=
      fun i b ↦ ⟨(σ.symm (p (i₀.succAbove i) b)).val, hlt_rem i b⟩
    let q₁ : Fin (m + 1) → Bool → Fin (k + 2) :=
      fun i b ↦ ⟨(σ.symm (p (i₀.succAbove i) b)).val, Nat.lt_succ_of_lt (hlt_rem i b)⟩
    have hq₂_inj : Function.Injective (Function.uncurry q₂) := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      have hval : (σ.symm (p (i₀.succAbove i₁) b₁)).val =
          (σ.symm (p (i₀.succAbove i₂) b₂)).val :=
        congrArg (Fin.val : Fin (k + 1) → ℕ) h
      have hfin : σ.symm (p (i₀.succAbove i₁) b₁) = σ.symm (p (i₀.succAbove i₂) b₂) :=
        Fin.ext hval
      have hp_eq : (i₀.succAbove i₁, b₁) = (i₀.succAbove i₂, b₂) :=
        @hp_inj (i₀.succAbove i₁, b₁) (i₀.succAbove i₂, b₂) (σ.symm.injective hfin)
      have hi : i₁ = i₂ := i₀.succAbove_right_injective (congrArg Prod.fst hp_eq)
      have hb : b₁ = b₂ := congrArg Prod.snd hp_eq
      exact Prod.ext hi hb
    have hq₁_inj : Function.Injective (Function.uncurry q₁) := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      have hval : (σ.symm (p (i₀.succAbove i₁) b₁)).val =
          (σ.symm (p (i₀.succAbove i₂) b₂)).val :=
        congrArg (Fin.val : Fin (k + 2) → ℕ) h
      have hq₂_eq : Function.uncurry q₂ (i₁, b₁) = Function.uncurry q₂ (i₂, b₂) :=
        Fin.ext hval
      exact hq₂_inj hq₂_eq
    have hq₂_val : ∀ (i : Fin (m + 1)) (b : Bool),
        Fin.init (Fin.init Λ') (q₂ i b) = Λ (p (i₀.succAbove i) b) := fun i b ↦ by
      change Λ (σ (Fin.castSucc (Fin.castSucc (q₂ i b)))) = _
      have hc : Fin.castSucc (Fin.castSucc (q₂ i b)) = σ.symm (p (i₀.succAbove i) b) :=
        Fin.ext rfl
      rw [hc, σ.apply_symm_apply]
    have hq₁_val : ∀ (i : Fin (m + 1)) (b : Bool),
        Fin.init Λ' (q₁ i b) = Λ (p (i₀.succAbove i) b) := fun i b ↦ by
      change Λ (σ (Fin.castSucc (q₁ i b))) = _
      have hc : Fin.castSucc (q₁ i b) = σ.symm (p (i₀.succAbove i) b) := Fin.ext rfl
      rw [hc, σ.apply_symm_apply]
    have hq₂_sum : ∀ i : Fin (m + 1),
        0 ≤ Fin.init (Fin.init Λ') (q₂ i false) + Fin.init (Fin.init Λ') (q₂ i true) :=
      fun i ↦ by rw [hq₂_val, hq₂_val]; exact hp_sum (i₀.succAbove i)
    have hq₁_sum : ∀ i : Fin (m + 1),
        0 ≤ Fin.init Λ' (q₁ i false) + Fin.init Λ' (q₁ i true) :=
      fun i ↦ by rw [hq₁_val, hq₁_val]; exact hp_sum (i₀.succAbove i)
    have hsecond : iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ')) =
        fun t : ℝ ↦ fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ')) t +
          (Λ (p i₀ b₀) : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') t +
          ((Λ (p i₀ b₀) : ℂ) + (Λ (p i₀ (!b₀)) : ℂ)) *
            fundamentalFun (Complex.ofReal ∘ Fin.init Λ') t := by
      ext t
      rw [secondDeriv_fundamentalFun_eq]
      have hinit1 : Fin.init (Complex.ofReal ∘ Λ') = Complex.ofReal ∘ Fin.init Λ' := rfl
      have hinit2 : Fin.init (Fin.init (Complex.ofReal ∘ Λ')) =
          Complex.ofReal ∘ Fin.init (Fin.init Λ') := rfl
      have hc1 : (Complex.ofReal ∘ Λ') (Fin.last (k + 2)) = (Λ (p i₀ b₀) : ℂ) := by
        simp [Function.comp_apply, hL1]
      have hc2 : (Complex.ofReal ∘ Λ') (Fin.castSucc (Fin.last (k + 1))) =
          (Λ (p i₀ (!b₀)) : ℂ) := by
        simp [Function.comp_apply, hL2]
      rw [hinit2, hinit1, hc1, hc2]
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
      · exact (deriv_and_secondDeriv_pos_of_add_nonneg Λ' (Or.inl (by omega)) hlast_ne
          (by rw [hL1, hL2]; exact hsum_i₀) hx).1
      · exact (deriv_and_secondDeriv_pos_of_add_nonneg Λ' (Or.inl (by omega)) hlast_ne
          (by rw [hL1, hL2]; exact hsum_i₀) hx).2
      · obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 2 := ⟨d - 2, by omega⟩
        have hd'1 : 1 ≤ d' := by omega
        have hd'2 : d' ≤ 2 * (m + 1) := by omega
        have hcomp : iteratedDeriv (d' + 2) (fundamentalFun (Complex.ofReal ∘ Λ')) =
            iteratedDeriv d' (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ'))) :=
          iteratedDeriv_add_eq _ d' 2
        have hc_a := contDiff_fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))
        have hc_b := contDiff_const (c := (Λ (p i₀ b₀) : ℂ) ^ 2).mul
          (contDiff_fundamentalFun (Complex.ofReal ∘ Λ'))
        have hc_c := contDiff_const (c := (Λ (p i₀ b₀) : ℂ) + (Λ (p i₀ (!b₀)) : ℂ)).mul
          (contDiff_fundamentalFun (Complex.ofReal ∘ Fin.init Λ'))
        have hder_split :
            iteratedDeriv (d' + 2) (fundamentalFun (Complex.ofReal ∘ Λ')) x =
              iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))) x +
                (Λ (p i₀ b₀) : ℂ) ^ 2 *
                  iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Λ')) x +
                ((Λ (p i₀ b₀) : ℂ) + (Λ (p i₀ (!b₀)) : ℂ)) *
                  iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Fin.init Λ')) x := by
          rw [hcomp, hsecond,
            iteratedDeriv_fun_add ((hc_a.add hc_b).contDiffAt.of_le le_top)
              (hc_c.contDiffAt.of_le le_top),
            iteratedDeriv_fun_add (hc_a.contDiffAt.of_le le_top) (hc_b.contDiffAt.of_le le_top),
            iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
        have hre_split :
            (iteratedDeriv (d' + 2) (fundamentalFun (Complex.ofReal ∘ Λ')) x).re =
              (iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))) x).re +
                (Λ (p i₀ b₀)) ^ 2 *
                  (iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Λ')) x).re +
                (Λ (p i₀ b₀) + Λ (p i₀ (!b₀))) *
                  (iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Fin.init Λ')) x).re := by
          rw [hder_split, Complex.add_re, Complex.add_re,
            ← Complex.ofReal_pow, Complex.re_ofReal_mul,
            ← Complex.ofReal_add, Complex.re_ofReal_mul]
        rw [hre_split]
        have hpos_mid : 0 < (iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Λ')) x).re :=
          ih_d d' (by omega) hd'1 (by omega)
        have hpos_init :
            0 < (iteratedDeriv d' (fundamentalFun (Complex.ofReal ∘ Fin.init Λ')) x).re :=
          ih (Nat.succ_pos m) (Fin.init Λ') q₁ hq₁_inj hq₁_sum (Or.inl (by omega)) hd'1 hd'2 hx
        rcases hi₀ with hk_ge | hnz
        · have hpos_red : 0 < (iteratedDeriv d'
              (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))) x).re :=
            ih (Nat.succ_pos m) (Fin.init (Fin.init Λ')) q₂ hq₂_inj hq₂_sum (Or.inl hk_ge)
              hd'1 hd'2 hx
          nlinarith [sq_nonneg (Λ (p i₀ b₀))]
        · have hnn_red : 0 ≤ (iteratedDeriv d'
              (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))) x).re := by
            by_cases hred0 : Fin.init (Fin.init Λ') = 0
            · rw [hred0, show (Complex.ofReal ∘ (0 : Fin (k + 1) → ℝ)) = (0 : Fin (k + 1) → ℂ)
                by ext i; simp]
              exact iteratedDeriv_zero_params_nonneg hx.le
            · exact (ih (Nat.succ_pos m) (Fin.init (Fin.init Λ')) q₂ hq₂_inj hq₂_sum
                (Or.inr hred0) hd'1 hd'2 hx).le
          have hsq_pos : 0 < (Λ (p i₀ b₀)) ^ 2 := sq_pos_of_ne_zero hnz
          nlinarith

/-- Positivity of third and fourth derivatives from two disjoint nonnegative pairs (`main.tex`
lines 856–862): if $\lambda_{n+2} + \lambda_{n+1} \ge 0$ and $(\lambda_0, \dots, \lambda_n)$
contains $j \ne k$ with $\lambda_j + \lambda_k \ge 0$, and $n \ge 2$ (i.e. total order $\ge 4$)
or $\Lambda \ne 0$, then $\Phi_\Lambda'''(x) > 0$ and $\Phi_\Lambda^{(4)}(x) > 0$ for all
$x > 0$. -/
theorem third_and_fourthDeriv_pos_of_two_pairs {m : ℕ} (Λ : Fin (m + 3) → ℝ)
    (hnondeg : 2 ≤ m ∨ Λ ≠ 0)
    (hlast : 0 ≤ Λ (Fin.last (m + 2)) + Λ (Fin.castSucc (Fin.last (m + 1))))
    {j k : Fin (m + 1)} (hjk : j ≠ k)
    (hpair : 0 ≤ Fin.init (Fin.init Λ) j + Fin.init (Fin.init Λ) k)
    {x : ℝ} (hx : 0 < x) :
    0 < (iteratedDeriv 3 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re ∧
      0 < (iteratedDeriv 4 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re := by
  let p : Fin 2 → Bool → Fin (m + 3) := fun i b ↦
    if i = 0 then
      if b then Fin.castSucc (Fin.castSucc k) else Fin.castSucc (Fin.castSucc j)
    else
      if b then Fin.castSucc (Fin.last (m + 1)) else Fin.last (m + 2)
  have hp_inj : Function.Injective (Function.uncurry p) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hv : (p i₁ b₁).val = (p i₂ b₂).val := congrArg Fin.val h
    have hj_lt := j.isLt
    have hk_lt := k.isLt
    have hval0 : ∀ b : Bool, (p 0 b).val = if b then k.val else j.val := by
      rintro (_ | _) <;> simp [p]
    have hval1 : ∀ (b : Bool) (i : Fin 2), i ≠ 0 →
        (p i b).val = if b then m + 1 else m + 2 := by
      rintro (_ | _) i hi <;> simp [p, hi]
    by_cases hi1 : i₁ = 0 <;> by_cases hi2 : i₂ = 0
    · subst hi1 hi2
      rw [hval0, hval0] at hv
      cases b₁ <;> cases b₂
      · rfl
      · exact (hjk (Fin.ext hv)).elim
      · exact (hjk (Fin.ext hv.symm)).elim
      · rfl
    · subst hi1
      rw [hval0, hval1 b₂ i₂ hi2] at hv
      cases b₁ <;> cases b₂ <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega)
    · subst hi2
      rw [hval1 b₁ i₁ hi1, hval0] at hv
      cases b₁ <;> cases b₂ <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega)
    · have hi_eq : i₁ = i₂ := by
        have h1 := i₁.isLt
        have h2 := i₂.isLt
        have hn1 : i₁.val ≠ 0 := fun h0 ↦ hi1 (Fin.ext h0)
        have hn2 : i₂.val ≠ 0 := fun h0 ↦ hi2 (Fin.ext h0)
        exact Fin.ext (by omega)
      rw [hval1 b₁ i₁ hi1, hval1 b₂ i₂ hi2] at hv
      cases b₁ <;> cases b₂
      · exact Prod.ext hi_eq rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
      · exact Prod.ext hi_eq rfl
  have hp_sum : ∀ i : Fin 2, 0 ≤ Λ (p i false) + Λ (p i true) := fun i ↦ by
    fin_cases i
    · simpa [p, Fin.init] using hpair
    · simpa [p] using hlast
  have hnondeg' : 2 * 2 ≤ m + 2 ∨ Λ ≠ 0 := hnondeg.imp_left (by omega)
  exact ⟨iteratedDeriv_pos_of_disjoint_pairs (by omega) Λ p hp_inj hp_sum hnondeg'
      (by omega) (by omega) hx,
    iteratedDeriv_pos_of_disjoint_pairs (by omega) Λ p hp_inj hp_sum hnondeg'
      (by omega) (by omega) hx⟩

/-- Symmetric-exponent corollary (Section 4): if $\Lambda_n \in \mathbb{R}^{n+1}$ is symmetric,
then $\Phi_{\Lambda_n}^{(k)}(x) \ge 0$ for all $k \in \mathbb{N}$ and all $x \ge 0$. -/
theorem iteratedDeriv_nonneg_of_symmetric :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℝ), IsSymmetricFreq Λ →
      ∀ (k : ℕ) {x : ℝ}, 0 ≤ x →
        0 ≤ (iteratedDeriv k (fundamentalFun (Complex.ofReal ∘ Λ)) x).re := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro Λ hsym k x hx
    by_cases hΛ0 : Λ = 0
    · subst hΛ0
      have h0 : (Complex.ofReal ∘ (0 : Fin (n + 1) → ℝ)) = (0 : Fin (n + 1) → ℂ) := by
        ext i; simp
      rw [h0]
      exact iteratedDeriv_zero_params_nonneg hx
    · have hex : ∃ j : Fin (n + 1), Λ j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hΛ0 (funext hall)
      obtain ⟨j, hj⟩ := hex
      obtain ⟨π, hπ⟩ := hsym
      let l := π j
      have hlj : l ≠ j := fun h ↦ by
        have hneg := hπ j
        rw [show π j = l from rfl, h] at hneg
        exact hj (by linarith)
      have hsum_jl : Λ l + Λ j = 0 := by linarith [hπ j]
      rcases n with _ | _ | m
      · exact (hlj (Fin.ext (by omega))).elim
      · obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_map_two (by decide : (1 : Fin 2) ≠ 0) hlj.symm
        let Λ' := Λ ∘ σ
        have hperm : fundamentalFun (Complex.ofReal ∘ Λ) =
            fundamentalFun (Complex.ofReal ∘ Λ') :=
          (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
        rw [hperm]
        have hL1 : Λ' 1 = Λ j := by simp [Λ', hσ1]
        have hL0 : Λ' 0 = Λ l := by simp [Λ', hσ0]
        have hsecond : iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ')) =
            fun t : ℝ ↦ ((Λ j : ℝ) : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') t := by
          ext t
          rw [secondDeriv_fundamentalFun_two_eq]
          have h1c : (Complex.ofReal ∘ Λ') 1 = (Λ j : ℂ) := by
            simp [Function.comp_apply, hL1]
          have h0c : (Complex.ofReal ∘ Λ') 0 = (Λ l : ℂ) := by
            simp [Function.comp_apply, hL0]
          rw [h1c, h0c]
          have hadd_c : (Λ j : ℂ) + (Λ l : ℂ) = 0 := by
            rw [← Complex.ofReal_add, add_comm, hsum_jl, Complex.ofReal_zero]
          rw [hadd_c, zero_mul, add_zero]
        induction k using Nat.strong_induction_on generalizing x with
        | ind k ih_k =>
          rcases k with _ | _ | k
          · simpa using fundamentalFun_real_nonneg Λ' hx
          · rcases hx.eq_or_lt with rfl | hpos
            · rw [iteratedDeriv_fundamentalFun_zero_self]; norm_num
            · have hexp_nn : ∃ i : Fin 2, 0 ≤ Λ' i := by
                by_cases hjp : 0 ≤ Λ j
                · exact ⟨1, by rwa [hL1]⟩
                · exact ⟨0, by rw [hL0]; linarith⟩
              exact ((firstDeriv_pos_iff_exists_nonneg_of_real le_rfl Λ').mpr
                hexp_nn x hpos).le
          · have hcomp : iteratedDeriv (k + 2) (fundamentalFun (Complex.ofReal ∘ Λ')) =
                iteratedDeriv k (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ'))) :=
              iteratedDeriv_add_eq _ k 2
            rw [hcomp, hsecond, iteratedDeriv_const_mul_field]
            rw [show ((Λ j : ℂ) ^ 2) = (((Λ j ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
              Complex.re_ofReal_mul]
            exact mul_nonneg (sq_nonneg _) (ih_k k (by omega) hx)
      · have hlast_ne : (Fin.last (m + 2) : Fin (m + 3)) ≠ Fin.castSucc (Fin.last (m + 1)) :=
          (Fin.castSucc_lt_last _).ne'
        obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_two hlast_ne hlj.symm
        let Λ' := Λ ∘ σ
        have hperm : fundamentalFun (Complex.ofReal ∘ Λ) =
            fundamentalFun (Complex.ofReal ∘ Λ') :=
          (fundamentalFun_perm (Complex.ofReal ∘ Λ) σ).symm
        rw [hperm]
        have hL1 : Λ' (Fin.last (m + 2)) = Λ j := by simp [Λ', hσ1]
        have hL2 : Λ' (Fin.castSucc (Fin.last (m + 1))) = Λ l := by simp [Λ', hσ2]
        have hsym' : IsSymmetricFreq Λ' := isSymmetricFreq_perm ⟨π, hπ⟩ σ
        have hsym_red : IsSymmetricFreq (Fin.init (Fin.init Λ')) :=
          isSymmetricFreq_init_init hsym' (by rw [hL1, hL2]; linarith)
        have hsecond : iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ')) =
            fun t : ℝ ↦ fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ')) t +
              ((Λ j : ℝ) : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') t := by
          ext t
          rw [secondDeriv_fundamentalFun_eq]
          have hinit2 : Fin.init (Fin.init (Complex.ofReal ∘ Λ')) =
              Complex.ofReal ∘ Fin.init (Fin.init Λ') := rfl
          have h1c : (Complex.ofReal ∘ Λ') (Fin.last (m + 2)) = (Λ j : ℂ) := by
            simp [Function.comp_apply, hL1]
          have h2c : (Complex.ofReal ∘ Λ') (Fin.castSucc (Fin.last (m + 1))) = (Λ l : ℂ) := by
            simp [Function.comp_apply, hL2]
          rw [hinit2, h1c, h2c]
          have hadd_c : (Λ j : ℂ) + (Λ l : ℂ) = 0 := by
            rw [← Complex.ofReal_add, add_comm, hsum_jl, Complex.ofReal_zero]
          rw [hadd_c, zero_mul, add_zero]
        induction k using Nat.strong_induction_on generalizing x with
        | ind k ih_k =>
          rcases k with _ | _ | k
          · simpa using fundamentalFun_real_nonneg Λ' hx
          · rcases hx.eq_or_lt with rfl | hpos
            · rw [iteratedDeriv_fundamentalFun_zero_lt _ (by omega)]; norm_num
            · have hexp_nn : ∃ i : Fin (m + 3), 0 ≤ Λ' i := by
                by_cases hjp : 0 ≤ Λ j
                · exact ⟨Fin.last (m + 2), by rwa [hL1]⟩
                · exact ⟨Fin.castSucc (Fin.last (m + 1)), by rw [hL2]; linarith⟩
              exact ((firstDeriv_pos_iff_exists_nonneg_of_real (by omega) Λ').mpr
                hexp_nn x hpos).le
          · have hcomp : iteratedDeriv (k + 2) (fundamentalFun (Complex.ofReal ∘ Λ')) =
                iteratedDeriv k (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ'))) :=
              iteratedDeriv_add_eq _ k 2
            have hadd_der :
                iteratedDeriv k (fun t : ℝ ↦
                    fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ')) t +
                      ((Λ j : ℝ) : ℂ) ^ 2 * fundamentalFun (Complex.ofReal ∘ Λ') t) x =
                  iteratedDeriv k (fundamentalFun (Complex.ofReal ∘ Fin.init (Fin.init Λ'))) x +
                    ((Λ j : ℝ) : ℂ) ^ 2 *
                      iteratedDeriv k (fundamentalFun (Complex.ofReal ∘ Λ')) x := by
              rw [iteratedDeriv_fun_add
                  ((contDiff_fundamentalFun _).contDiffAt.of_le le_top)
                  ((contDiff_const.mul (contDiff_fundamentalFun _)).contDiffAt.of_le le_top),
                iteratedDeriv_const_mul_field]
            rw [hcomp, hsecond, hadd_der, Complex.add_re,
              show ((Λ j : ℂ) ^ 2) = (((Λ j ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
              Complex.re_ofReal_mul]
            exact add_nonneg (ih_n m (by omega) (Fin.init (Fin.init Λ')) hsym_red k hx)
              (mul_nonneg (sq_nonneg _) (ih_k k (by omega) hx))

private theorem sum_finsuppAntidiag_one {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag 1, ∏ j, Λ j ^ s j =
      ∑ j, Λ j := by
  have hset : (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag 1 =
      Finset.univ.image (fun j : Fin (n + 1) ↦ Finsupp.single j 1) := by
    ext s
    simp only [Finset.mem_finsuppAntidiag, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsum, _⟩
      have hsum' : ∑ j : Fin (n + 1), s j = 1 := hsum
      have hne : ∃ j : Fin (n + 1), s j ≠ 0 := by
        by_contra hz
        push Not at hz
        have h0 : ∑ j : Fin (n + 1), s j = 0 := Finset.sum_eq_zero fun j _ ↦ hz j
        omega
      obtain ⟨j, hj⟩ := hne
      have hj1 : s j = 1 := by
        have hle : s j ≤ ∑ k : Fin (n + 1), s k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      refine ⟨j, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij; simp [hj1]
      · have hle2 : s i + s j ≤ ∑ k : Fin (n + 1), s k :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            (Finset.mem_univ j) hij
        rw [Finsupp.single_eq_of_ne hij]
        omega
    · rintro ⟨j, rfl⟩
      simp
  rw [hset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      rw [Finsupp.single_eq_of_ne hi, pow_zero]
    · simp
  · intro i _ j _ hij
    have h := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) hij
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h
    split_ifs at h with hji
    exact hji.symm

/-- Necessary condition for nonnegativity of $\Phi_{\Lambda_n}^{(n+1)}$ on $(0, \infty)$ (Section 4
final theorem): if $\mathrm{Re}\,\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ for all $x > 0$, then
$\sum_{j=0}^n \mathrm{Re}\,\lambda_j \ge 0$. -/
theorem sum_re_nonneg_of_iteratedDeriv_succ_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    (hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) x).re) :
    0 ≤ ∑ j : Fin (n + 1), (Λ j).re := by
  have hcont : Continuous fun x : ℝ ↦ (iteratedDeriv (n + 1) (fundamentalFun Λ) x).re :=
    Complex.continuous_re.comp
      ((contDiff_fundamentalFun Λ).continuous_iteratedDeriv (n + 1) le_top)
  have htend :
      Tendsto (fun x : ℝ ↦ (iteratedDeriv (n + 1) (fundamentalFun Λ) x).re)
        (𝓝[>] 0) (𝓝 (iteratedDeriv (n + 1) (fundamentalFun Λ) 0).re) :=
    hcont.continuousAt.continuousWithinAt.tendsto
  have h0_le : 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) 0).re :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx ↦ hnonneg x hx)
  have htay := congrArg Complex.re (iteratedDeriv_fundamentalFun_zero_taylor Λ 1)
  rw [sum_finsuppAntidiag_one, Complex.re_sum] at htay
  rwa [htay] at h0_le

/-- Necessary condition for nonnegativity of real-valued $\Phi_{\Lambda_n}^{(n+1)}$ on $(0, \infty)$
for complex exponents $\Lambda_n \in \mathbb{C}^{n+1}$: $\sum_{j=0}^n \lambda_j$ is real and
nonnegative (`main.tex` lines 879–882). -/
theorem sum_im_eq_zero_and_re_nonneg_of_iteratedDeriv_succ_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    (hreal : ∀ x : ℝ, (fundamentalFun Λ x).im = 0)
    (hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) x).re) :
    (∑ j : Fin (n + 1), Λ j).im = 0 ∧ 0 ≤ (∑ j : Fin (n + 1), Λ j).re := by
  have htay := iteratedDeriv_fundamentalFun_zero_taylor Λ 1
  rw [sum_finsuppAntidiag_one] at htay
  refine ⟨?_, ?_⟩
  · rw [← htay]
    exact iteratedDeriv_fundamentalFun_im_eq_zero hreal (n + 1) 0
  · rw [Complex.re_sum]
    exact sum_re_nonneg_of_iteratedDeriv_succ_nonneg Λ hnonneg

/-- Necessary condition for nonnegativity of $\Phi_{\Lambda_n}^{(n+1)}$ on $(0, \infty)$ for real
exponents $\Lambda_n \in \mathbb{R}^{n+1}$ (Section 4 final theorem). -/
theorem sum_nonneg_of_iteratedDeriv_succ_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℝ)
    (hnonneg : ∀ x : ℝ, 0 < x →
      0 ≤ (iteratedDeriv (n + 1) (fundamentalFun (Complex.ofReal ∘ Λ)) x).re) :
    0 ≤ ∑ j : Fin (n + 1), Λ j := by
  simpa using sum_re_nonneg_of_iteratedDeriv_succ_nonneg (Complex.ofReal ∘ Λ) hnonneg

end SymmetricAndFinal

end Papers.arxiv_2409_18136

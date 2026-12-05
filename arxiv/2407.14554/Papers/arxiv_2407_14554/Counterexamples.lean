module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554, https://arxiv.org/abs/2407.14554. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2407_14554.Corollaries

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2407.14554v1`)

This module records machine-checked counterexamples on genuine canonical $\hat{I}$-function
witnesses (`expParams` and `stieltjesParams`) demonstrating the three sign/inequality
discrepancies documented in `README.md#formalization-notes` for `arXiv:2407.14554v1`:

1. `erratum1_counterexample` (`main.tex` lines 133, 137, 143, eqs. `(15)`–`(17)`): the Mellin
   transform $\mathcal{M}\{\hat{I}(z x^\sigma)\}(s)$ evaluates to the **reflected** kernel
   $\theta(-s/\sigma) / (\sigma z^{s/\sigma})$ rather than the unreflected
   $\theta(+s/\sigma) / (\sigma z^{s/\sigma})$; at `expParams`, $\sigma = 1$, $z = 1$, and
   $s = 1/2$, the true Mellin transform is $\Gamma(1/2)$ whereas the unreflected expression gives
   $\Gamma(-1/2) = -2\,\Gamma(1/2) \ne \Gamma(1/2)$.
2. `erratum2_counterexample` (`main.tex` lines 148 and 213): the upper convergence condition on
   the Mellin strip requires
   $\mathrm{Re}(s) < \sigma \min_{1 \le j \le n} (1 - \mathrm{Re}(a_j)) / e_j$
   (equivalently $\mathrm{Re}[s + \sigma \max_{1 \le j \le n} (a_j - 1)/e_j] < 0$), not
   $\mathrm{Re}[s + \sigma \min_{1 \le j \le n} (a_j - 1)/e_j] > 0$; for
   `stieltjesParams` ($(p,q,m,n) = (1,1,1,1)$, $(a_1,e_1,A_1) = (0,1,1)$, $(b_1,f_1,B_1) = (0,1,1)$)
   and $\sigma = 1$, the point $s = 2$ satisfies the source paper's inequality
   $2 + 1 \cdot (0 - 1)/1 = 1 > 0$ yet lies outside the true convergence strip
   $\mathrm{Re}(s) < 1$ (and similarly at $s = 3$ for the product strip condition on
   line 213).
3. `erratum3_counterexample` (`main.tex` lines 200 and 207, eqs. `(23)`–`(24)`): the argument of
   the $\hat{I}$-function in $\mathcal{M}\{\hat{I}(z_1 x^\sigma)\hat{I}(z_2 x^\mu)\}(s)$ is
   $z_2 z_1^{-\mu/\sigma}$ rather than $z_2 / z_1^{-\mu/\sigma} = z_2 z_1^{+\mu/\sigma}$; at
   `expParams` for both factors with $\sigma = \mu = 1$, $z_1 = 2$, $z_2 = 1$, and $s = 1$, the
   true Mellin transform equals $\int_0^\infty e^{-3x}\,dx = 1/3$ whereas the expression with
   argument $z_2 z_1^{+\mu/\sigma} = 2$ equals $\int_0^\infty e^{-6x}\,dx = 1/6 \ne 1/3$.
-/

@[expose] public section

namespace Papers.arxiv_2407_14554

open Complex MeasureTheory Set Filter

section Counterexamples

/-! ### Erratum 1: Unreflected Kernel $\theta(s/\sigma)$ vs. $\theta(-s/\sigma)$ -/

/-- **Erratum 1 counterexample (`main.tex` lines 133, 137, 143, eqs. `(15)`–`(17)`)**: on the
canonical Exponential bundle `expParams` (satisfying `expParams.IsHatI`, `expParams.IsFoxH`,
`0 < expParams.delta`, and `expParams.IsValidAbscissa 1`) with $\sigma = 1$, $z = 1$, and
$s = 1/2$, the true Mellin transform
`mellin (fun x ↦ hatIFunction expParams 1 (1 * x ^ (1 : ℝ))) (1 / 2)` equals $\Gamma(1/2)$,
whereas the paper's unreflected expression
`hatIKernel expParams ((1 / 2 : ℂ) / 1) / (1 * (1 : ℂ) ^ ((1 / 2 : ℂ) / 1))` equals
$\Gamma(-1/2) = -2\,\Gamma(1/2) \ne \Gamma(1/2)$. -/
theorem erratum1_counterexample :
    mellin (fun x : ℝ ↦ hatIFunction expParams 1 (1 * x ^ (1 : ℝ))) (1 / 2 : ℂ) ≠
      hatIKernel expParams ((1 / 2 : ℂ) / 1) / ((1 : ℂ) * (1 : ℂ) ^ ((1 / 2 : ℂ) / 1)) := by
  have hdelta : 0 < expParams.delta := by rw [expParams_delta]; exact zero_lt_one
  have hc : expParams.IsValidAbscissa 1 := expParams_isValidAbscissa zero_lt_one
  have hs : (expParams.scaleDiv zero_lt_one).IsValidAbscissa (1 / 2 : ℂ).re := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl, fun i _ ↦ Fin.elim0 i⟩
    simp [expParams, RathieParams.scaleDiv]
  have htrue : mellin (fun x : ℝ ↦ hatIFunction expParams 1 (1 * x ^ (1 : ℝ))) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 2 : ℂ) := by
    rw [mellin_hatIFunction_rpow expParams_isHatI hdelta hc zero_lt_one zero_lt_one hs]
    simp [hatIKernel_expParams_neg]
  have hpaper :
      hatIKernel expParams ((1 / 2 : ℂ) / 1) / ((1 : ℂ) * (1 : ℂ) ^ ((1 / 2 : ℂ) / 1)) =
        Complex.Gamma (-(1 / 2 : ℂ)) := by
    have hker : hatIKernel expParams (1 / 2 : ℂ) = Complex.Gamma (-(1 / 2 : ℂ)) := by
      have h := hatIKernel_expParams_neg (-(1 / 2 : ℂ))
      simpa using h
    simp only [div_one, Complex.one_cpow, one_mul, hker]
  rw [htrue, hpaper]
  have hrec := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  norm_num at hrec
  have hne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  intro heq
  rw [heq] at hrec
  apply hne
  rw [heq]
  linear_combination (2 / 3 : ℂ) * hrec

/-! ### Erratum 2: Reversed Upper Strip Inequality (`main.tex` lines 148 and 213) -/

/-- Canonical Fox $H$-function / $\hat{I}$-function bundle `stieltjesParams` with
$(p, q, m, n) = (1, 1, 1, 1)$, $(a_1, e_1, A_1) = (0, 1, 1)$, and $(b_1, f_1, B_1) = (0, 1, 1)$
(whose Mellin–Barnes integral realizes $(1 + u)^{-1}$ on $(0, \infty)$). -/
def stieltjesParams : RathieParams 1 1 1 1 where
  hm := le_rfl
  hn := le_rfl
  a := fun _ ↦ 0
  e := fun _ ↦ 1
  A := fun _ ↦ 1
  b := fun _ ↦ 0
  f := fun _ ↦ 1
  B := fun _ ↦ 1
  he := fun _ ↦ zero_lt_one
  hf := fun _ ↦ zero_lt_one
  hA := fun _ ↦ zero_lt_one
  hB := fun _ ↦ zero_lt_one

theorem stieltjesParams_isFoxH : stieltjesParams.IsFoxH :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem stieltjesParams_isHatI : stieltjesParams.IsHatI :=
  stieltjesParams_isFoxH.isHatI

theorem stieltjesParams_delta : stieltjesParams.delta = 2 := by
  rw [stieltjesParams.delta_eq_hatIDelta stieltjesParams_isHatI]
  simp [stieltjesParams]
  norm_num

theorem stieltjesParams_isValidAbscissa_half : stieltjesParams.IsValidAbscissa (1 / 2) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ Or.inl rfl⟩
  · simp [stieltjesParams]
  · simp [stieltjesParams]; norm_num

/-- **Erratum 2 counterexample (`main.tex` lines 148 and 213)**: for the genuine canonical bundle
`stieltjesParams` (`IsFoxH`, `IsHatI`, `delta = 2 > 0`, `IsValidAbscissa (1/2)`) with $\sigma = 1$,
the point $s = (2 : \mathbb{C})$ satisfies both inequalities stated in `main.tex` lines 147–148
($\mathrm{Re}(s + 1 \cdot b_1/f_1) = 2 > 0$ and
$\mathrm{Re}(s + 1 \cdot (a_1 - 1)/e_1) = 1 > 0$), yet violates the true upper convergence
boundary $\mathrm{Re}(s) < 1$
(`¬ (stieltjesParams.scaleDiv zero_lt_one).IsValidAbscissa (2 : ℂ).re`). Similarly, at
$s = (3 : \mathbb{C})$ with two copies of `stieltjesParams` ($\sigma = \mu = 1$), the product
strip inequality in `main.tex` line 213 holds
($\mathrm{Re}(3 + 1 \cdot (-1) + 1 \cdot (-1)) = 1 > 0$) while the true strip condition
`¬ (stieltjesParams.scaleDiv zero_lt_one).IsValidAbscissa (3 : ℂ).re` fails. -/
theorem erratum2_counterexample :
    (0 < (2 : ℂ).re + 1 * ((stieltjesParams.b 0).re / stieltjesParams.f 0) ∧
      0 < (2 : ℂ).re + 1 * (((stieltjesParams.a 0).re - 1) / stieltjesParams.e 0) ∧
      ¬ (stieltjesParams.scaleDiv zero_lt_one).IsValidAbscissa (2 : ℂ).re) ∧
    (0 < (3 : ℂ).re + 1 * (((stieltjesParams.a 0).re - 1) / stieltjesParams.e 0) +
        1 * (((stieltjesParams.a 0).re - 1) / stieltjesParams.e 0) ∧
      ¬ (stieltjesParams.scaleDiv zero_lt_one).IsValidAbscissa (3 : ℂ).re) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [stieltjesParams]
  · simp [stieltjesParams]
  · intro hvalid
    have h2 := hvalid.2.1 0 (by simp)
    simp [stieltjesParams, RathieParams.scaleDiv] at h2
  · simp [stieltjesParams]
    norm_num
  · intro hvalid
    have h2 := hvalid.2.1 0 (by simp)
    simp [stieltjesParams, RathieParams.scaleDiv] at h2

/-! ### Erratum 3: Exponent Sign on $z_1^{\pm \mu/\sigma}$ (`main.tex` lines 200 and 207) -/

/-- Helper evaluation $\int_0^\infty e^{-a x}\,dx = a^{-1}$ for $a > 0$. -/
private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, Real.exp (-(a * x)) = a⁻¹ := by
  have h1 := integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simp only [mul_zero, smul_eq_mul] at h1
  have h0 : ∫ x : ℝ in Ioi 0, Real.exp (-x) = 1 := by
    simpa using integral_exp_neg_Ioi 0
  rw [h0, mul_one] at h1
  exact h1

/-- **Erratum 3 counterexample (`main.tex` lines 200 and 207, eqs. `(23)`–`(24)`)**: taking
`expParams` for both factors with $\sigma = 1$, $\mu = 1$, $z_1 = 2$, $z_2 = 1$, and $s = 1$,
the true Mellin transform (evaluated with argument $z_2 z_1^{-\mu/\sigma} = 1 \cdot 2^{-1} = 1/2$
in `mellin_hatIFunction_rpow_mul`) equals $((1/3 : ℝ) : ℂ)$, whereas evaluating the right-hand side
of eqs. `(23)`–`(24)` with the source paper's argument
$z_2 / z_1^{-\mu/\sigma} = z_2 z_1^{+\mu/\sigma} = 1 \cdot 2^{+1} = 2$ equals
$((1/6 : ℝ) : ℂ) \ne ((1/3 : ℝ) : ℂ)$. -/
theorem erratum3_counterexample :
    let w_true : ℝ := (1 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))
    let w_paper : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))
    (((1 : ℝ) * (2 : ℝ) ^ ((1 : ℂ) / (1 : ℝ)) : ℂ)⁻¹ *
        hatIFunction (prodMellinParams expParams expParams zero_lt_one zero_lt_one 1)
          (1 / 2) w_true) ≠
      (((1 : ℝ) * (2 : ℝ) ^ ((1 : ℂ) / (1 : ℝ)) : ℂ)⁻¹ *
        hatIFunction (prodMellinParams expParams expParams zero_lt_one zero_lt_one 1)
          (1 / 2) w_paper) := by
  intro w_true w_paper
  have hdelta : 0 < expParams.delta := by rw [expParams_delta]; exact zero_lt_one
  have hc1 : expParams.IsValidAbscissa 1 := expParams_isValidAbscissa zero_lt_one
  have hc2 : expParams.IsValidAbscissa (1 / 2) := expParams_isValidAbscissa (by norm_num)
  have hs1 : (expParams.scaleDiv zero_lt_one).IsValidAbscissa ((1 : ℂ).re - 1 * (1 / 2)) := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl, fun i _ ↦ Fin.elim0 i⟩
    simp [expParams, RathieParams.scaleDiv]
    norm_num
  have hw_true_eq : w_true = (1 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) := rfl
  have hw_paper_eq : w_paper = (4 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) := by
    dsimp only [w_paper]
    norm_num
  have heval : ∀ z₂ : ℝ, 0 < z₂ →
      (((1 : ℝ) * (2 : ℝ) ^ ((1 : ℂ) / (1 : ℝ)) : ℂ)⁻¹ *
        hatIFunction (prodMellinParams expParams expParams zero_lt_one zero_lt_one 1) (1 / 2)
          (z₂ * (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))) =
      (((2 + z₂)⁻¹ : ℝ) : ℂ) := by
    intro z₂ hz₂
    have hm := mellin_hatIFunction_rpow_mul expParams_isHatI expParams_isHatI hdelta hdelta
      hc1 hc2 zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2) hz₂ hs1
    have hmul_eq :
        (((1 : ℝ) * (2 : ℝ) ^ ((1 : ℂ) / (1 : ℝ)) : ℂ)⁻¹ *
          hatIFunction (prodMellinParams expParams expParams zero_lt_one zero_lt_one 1) (1 / 2)
            (z₂ * (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))) =
        mellin (fun x : ℝ ↦
          hatIFunction expParams 1 (2 * x ^ (1 : ℝ)) *
            hatIFunction expParams (1 / 2) (z₂ * x ^ (1 : ℝ))) 1 := by
      rw [hm]
      simp only [div_one, one_div, Complex.ofReal_one, one_mul]
      rw [Complex.cpow_neg, Complex.cpow_one]
    rw [hmul_eq, mellin]
    have hcongr : EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((1 : ℂ) - 1) •
          (hatIFunction expParams 1 (2 * x ^ (1 : ℝ)) *
            hatIFunction expParams (1 / 2) (z₂ * x ^ (1 : ℝ))))
        (fun x : ℝ ↦ ((Real.exp (-((2 + z₂) * x)) : ℝ) : ℂ)) (Ioi 0) := by
      intro x hx
      have hx0 : 0 < x := hx
      dsimp only
      rw [sub_self, Complex.cpow_zero, one_smul, Real.rpow_one,
        hatIFunction_expParams zero_lt_one (by positivity),
        hatIFunction_expParams (by norm_num : (0 : ℝ) < 1 / 2) (by positivity),
        ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    simp only [← RCLike.ofReal_eq_complex_ofReal, _root_.integral_ofReal,
      integral_Ioi_exp_neg_mul (by linarith : (0 : ℝ) < 2 + z₂)]
  rw [hw_true_eq, hw_paper_eq, heval 1 zero_lt_one, heval 4 (by norm_num)]
  norm_num

end Counterexamples

end Papers.arxiv_2407_14554

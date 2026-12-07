module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ittetsu Uchiyama, Chihiro Tsutake, Keita
   Takahashi, Toshiaki Fujii, "Holographic Phase Retrieval via Wirtinger Flow: Cartesian Form
   with Auxiliary Amplitude", arXiv:2403.10560 (v3), https://arxiv.org/abs/2403.10560, DOI:
   https://doi.org/10.1364/OE.523855. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2403_10560.WirtingerGradient

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Geometrical Analysis, Gradient Bounds, and FFT Implementation of WFCF

This module formalizes Section 3.2, Algorithm 1, and Appendix B of Uchiyama, Tsutake, Takahashi,
and Fujii (`arXiv:2403.10560v3`):

1. **WFCF iteration (`\eqref{eq:WFCF}`)**: `wfcfStep` and `wfcfIter` defining
   $c_n[\tau+1] = c_n[\tau] - \alpha \frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c}[\tau])$.
2. **Orthogonality and phase theorem (`\label{t1}`, `\eqref{eq:thm1}`)**:
   - `cartGradExact_eq_real_mul_I_mul_self`: $\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})
     = \lambda_n \cdot i \cdot c_n$ for a real scalar $\lambda_n \in \mathbb{R}$.
   - `re_star_mul_cartGradExact`:
     $\mathrm{Re}(\bar{c}_n \frac{\partial L}{\partial \bar{c}_n}) = 0$ and
     `self_mul_star_grad_add_star_mul_grad` ($c_n \overline{\nabla_n} + \bar{c}_n \nabla_n = 0$).
   - `arg_cartGradExact_div_eq_pi_div_two` & `arg_cartGradExact_coe_angle`: for nonzero gradients
     ($\frac{\partial L}{\partial \bar{c}_n} \neq 0$ and $c_n \neq 0$),
     $\arg(\frac{\partial L / \partial \bar{c}_n}{c_n}) = \pm \frac{\pi}{2}$ in $\mathbb{R}$ and
     $\arg(\frac{\partial L}{\partial \bar{c}_n}) = \arg(c_n) \pm \frac{\pi}{2}$ in
     `Real.Angle` ($\mathbb{R} / 2\pi\mathbb{Z}$).
3. **Monotonicity, convergence, and non-degeneracy**:
   - `norm_sq_wfcfStep` and `norm_wfcfStep_ge`: $|c_n[\tau+1]|^2 = |c_n[\tau]|^2 +
     |\alpha \frac{\partial L}{\partial \bar{c}_n}|^2 \ge |c_n[\tau]|^2$, with equality iff
     $\alpha \frac{\partial L}{\partial \bar{c}_n} = 0$.
   - `norm_wfcfIter_mono` and `wfcfIter_ne_zero`: monotone amplitude growth and guarantee
     that $c_n[\tau] \neq 0$ for all $\tau \ge 0$ when $c_n[0] \neq 0$.
   - `tendsto_norm_wfcfIter_of_bddAbove`: convergence to a finite limit radius when bounded above.
4. **Far-field gradient upper bound (`\label{t2}`, `\eqref{eq:thm2}`, Appendix B `\label{a2}`)**:
   - Discrete Young inequalities (`norm_cyclicConv_le_l2_mul_l2`, `l2_norm_cyclicConv_le_l1_mul_l2`)
     and Wiener–Khinchin autocorrelation identity (`dft_autoCorr_eq_norm_sq`) on `ZMod N`.
   - `norm_cartGradExact_le_unitary_dft`: under $z = \infty$ modeled by the unitary DFT kernel
     $w_{mn} = N^{-1/2} e^{-2\pi i m n / N}$ (`M = N`, `[NeZero N]`) and exact target image
     factorization $|i_m|^2 = |p_m(\boldsymbol{C})|^2$,
     $\left|\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})\right| \le \frac{1}{2 N |c_n|}
     \le \frac{1}{|c_n|}$ (and the paper's factor-of-2 prefactor formula `cartGradPaper` satisfies
     $\le \frac{1}{N |c_n|} \le \frac{1}{|c_n|}$).
   - `norm_cartGradExact_le_unnormalized_dft`: under unnormalized DFT
     $w_{mn} = e^{-2\pi i m n / N}$, the bound scales as $\frac{N}{2 |c_n|}$ (which can exceed
     $\frac{1}{|c_n|}$ for $N \ge 3$).
5. **Algorithm 1**: `wfcfFftStep` using `ZMod.dft` and `ZMod.dft.symm` equals
   `wfcfStep` for normalized DFT propagation.

## Source correspondence

* `p.tex`:
  - `\eqref{eq:WFCF}`: `wfcfStep`, `wfcfIter`, `wfcfIter_zero`, `wfcfIter_succ`.
  - `\label{t1}`, `\eqref{eq:thm1}`: `cartGradExact_eq_real_mul_I_mul_self`,
    `re_star_mul_cartGradExact`, `arg_cartGradExact_div_eq_pi_div_two`,
    `arg_cartGradExact_coe_angle`.
  - `\label{c1}`, `\eqref{eq:mono}`, `\label{r4}`: `norm_sq_wfcfStep`,
    `norm_wfcfStep_ge`, `norm_wfcfStep_eq_iff`, `norm_wfcfIter_mono`, `wfcfIter_ne_zero`,
    `tendsto_norm_wfcfIter_of_bddAbove`.
  - `\label{t2}`, `\eqref{eq:thm2}`, `\label{a2}`: `norm_cyclicConv_le_l2_mul_l2`,
    `l2_norm_cyclicConv_le_l1_mul_l2`, `dft_autoCorr_eq_norm_sq`,
    `norm_cartGradExact_le_unitary_dft`, `norm_cartGradPaper_le_unitary_dft`,
    `norm_cartGradExact_le_unnormalized_dft`.
  - `\label{alg:WFPF}`: `wfcfFftGrad`, `wfcfFftStep`, `wfcfFftStep_eq_wfcfStep`.

## Formalization Notes

* `\label{t1}` (`\eqref{eq:thm1}`) omits the stationary degeneracy condition
  $\frac{\partial L}{\partial \bar{c}_n} \neq 0$ (when the gradient is $0$, $\arg(0) = 0$ need not
  equal $\arg(c_n) \pm \pi/2$); our theorems make the nonzero condition explicit.
* `\label{a2}` / `\label{t2}` (`\eqref{eq:thm2}`) requires a square ($M = N$) unitary DFT
  propagation matrix $w_{mn} = N^{-1/2} e^{-2\pi i m n / N}$ rather than an unnormalized DFT
  $e^{-2\pi i m n / N}$ (where `\eqref{eq:ac1}` and `\eqref{eq:g_abs3}` mismatch by $N^2$).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ZMod

namespace Papers.arxiv_2403_10560

/-! ### WFCF Iteration and Orthogonal Phase Theorem (Theorem 1) -/

section TheoremOne

variable {M N : ℕ}

/-- One step of Wirtinger flow in Cartesian form (WFCF) using the exact Wirtinger gradient
`cartGradExact`: $c_n[\tau + 1] = c_n[\tau] - \alpha \frac{\partial L}{\partial \bar{c}_n}
(\boldsymbol{c}[\tau])$. -/
noncomputable def wfcfStep (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  c n - (α : ℂ) * cartGradExact w i c n

/-- Definitional equation for `wfcfStep`. -/
theorem wfcfStep_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) :
    wfcfStep w i α c n = c n - (α : ℂ) * cartGradExact w i c n := rfl

/-- Multi-step WFCF trajectory $\tau \mapsto \boldsymbol{c}[\tau]$ starting from
$\boldsymbol{c}[0] = \boldsymbol{c}_0$. -/
noncomputable def wfcfIter (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c₀ : Fin N → ℂ) : ℕ → Fin N → ℂ
  | 0 => c₀
  | τ + 1 => wfcfStep w i α (wfcfIter w i α c₀ τ)

/-- Zero-th iterate of `wfcfIter`. -/
@[simp]
theorem wfcfIter_zero (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c₀ : Fin N → ℂ) :
    wfcfIter w i α c₀ 0 = c₀ := rfl

/-- Recurrence relation for `wfcfIter`. -/
@[simp]
theorem wfcfIter_succ (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c₀ : Fin N → ℂ) (τ : ℕ) :
    wfcfIter w i α c₀ (τ + 1) = wfcfStep w i α (wfcfIter w i α c₀ τ) := rfl

/-- Real scalar multiplier $\lambda_n(\boldsymbol{c}) \in \mathbb{R}$ such that
$\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c}) = \lambda_n \cdot i \cdot c_n$. -/
noncomputable def cartGradScalar (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) : ℝ :=
  (1 / (4 * (N : ℝ) ^ 2 * ‖c n‖ ^ 2)) *
    (∑ m : Fin M,
      ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate w (cartHologram c) m * star (w m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))).im

/-- Definitional equation for `cartGradScalar`. -/
theorem cartGradScalar_def (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradScalar w i c n =
      (1 / (4 * (N : ℝ) ^ 2 * ‖c n‖ ^ 2)) *
        (∑ m : Fin M,
          ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
            propagate w (cartHologram c) m * star (w m n) *
              (star (c n) / (‖star (c n)‖ : ℂ))).im := rfl

/-- Algebraic tangent-vector representation: unconditionally,
`cartGradExact w i c n = (cartGradScalar w i c n : ℂ) * Complex.I * c n`. -/
theorem cartGradExact_eq_real_mul_I_mul_self (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradExact w i c n = (cartGradScalar w i c n : ℂ) * Complex.I * c n := by
  rw [cartGradExact_def, cartGradScalar_def]
  push_cast
  ring

/-- The same tangent-vector representation holds for the paper's factor-of-2 gradient formula
`cartGradPaper`. -/
theorem cartGradPaper_eq_real_mul_I_mul_self (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    cartGradPaper w i c n = ((2 * cartGradScalar w i c n : ℝ) : ℂ) * Complex.I * c n := by
  rw [cartGradPaper_eq_two_mul_cartGradExact, cartGradExact_eq_real_mul_I_mul_self]
  push_cast
  ring

/-- Every WFCF gradient is orthogonal to the state coordinate $c_n$ in the real inner product:
$\mathrm{Re}(\bar{c}_n \, \frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})) = 0$. -/
theorem re_star_mul_cartGradExact (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    (star (c n) * cartGradExact w i c n).re = 0 := by
  rw [cartGradExact_eq_real_mul_I_mul_self]
  set r := cartGradScalar w i c n
  have hmul : star (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : star (c n) * ((r : ℂ) * Complex.I * c n) =
      ((r * ‖c n‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    calc
      star (c n) * ((r : ℂ) * Complex.I * c n)
          = (r : ℂ) * (star (c n) * c n) * Complex.I := by ring
      _ = (r : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) * Complex.I := by rw [hmul]
      _ = ((r * ‖c n‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hprod, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- Conjugate-sum orthogonality identity `\eqref{eq:proof_}`:
$c_n \overline{\alpha \nabla_n} + \bar{c}_n (\alpha \nabla_n) = 0$. -/
theorem self_mul_star_grad_add_star_mul_grad (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    (α : ℝ) (c : Fin N → ℂ) (n : Fin N) :
    c n * star ((α : ℂ) * cartGradExact w i c n) +
      star (c n) * ((α : ℂ) * cartGradExact w i c n) = 0 := by
  have hre : (star (c n) * ((α : ℂ) * cartGradExact w i c n)).re = 0 := by
    have hmul : star (c n) * ((α : ℂ) * cartGradExact w i c n) =
        (α : ℂ) * (star (c n) * cartGradExact w i c n) := by ring
    rw [hmul, Complex.re_ofReal_mul, re_star_mul_cartGradExact, mul_zero]
  set z := star (c n) * ((α : ℂ) * cartGradExact w i c n)
  have hz : star z = c n * star ((α : ℂ) * cartGradExact w i c n) := by
    simp [z, mul_comm]
  rw [← hz]
  have hadd : star z + z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hadd, hre, mul_zero, Complex.ofReal_zero]

/-- **Theorem 1, quotient-argument form**: whenever
`cartGradExact w i c n ≠ 0` (which also implies `c n ≠ 0`), the argument of the ratio
$\frac{\partial L / \partial \bar{c}_n}{c_n}$ is exact $\pm \pi/2$ in $\mathbb{R}$. -/
theorem arg_cartGradExact_div_eq_pi_div_two (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    {c : Fin N → ℂ} {n : Fin N} (hg : cartGradExact w i c n ≠ 0) :
    (cartGradExact w i c n / c n).arg = Real.pi / 2 ∨
      (cartGradExact w i c n / c n).arg = -(Real.pi / 2) := by
  have hcn : c n ≠ 0 := by
    intro h0
    apply hg
    rw [cartGradExact_eq_real_mul_I_mul_self, h0, mul_zero]
  have hr : cartGradScalar w i c n ≠ 0 := by
    intro h0
    apply hg
    rw [cartGradExact_eq_real_mul_I_mul_self, h0, Complex.ofReal_zero, zero_mul, zero_mul]
  have hdiv : cartGradExact w i c n / c n = (cartGradScalar w i c n : ℂ) * Complex.I := by
    rw [cartGradExact_eq_real_mul_I_mul_self, mul_div_cancel_right₀ _ hcn]
  rw [hdiv]
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · right
    have hmul : (cartGradScalar w i c n : ℂ) * Complex.I =
        ((-cartGradScalar w i c n : ℝ) : ℂ) * (-Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.arg_real_mul _ (neg_pos.mpr hneg), Complex.arg_neg_I]
  · left
    rw [Complex.arg_real_mul _ hpos, Complex.arg_I]

/-- **Theorem 1 (`\label{t1}`, `\eqref{eq:thm1}`), modular angle form**: whenever
`cartGradExact w i c n ≠ 0`,
$\arg\left(\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})\right) =
\arg(c_n) \pm \frac{\pi}{2}$ as elements of `Real.Angle` ($\mathbb{R} / 2\pi\mathbb{Z}$),
holding regardless of initialization or propagation matrix $w$. -/
theorem arg_cartGradExact_coe_angle (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ)
    {c : Fin N → ℂ} {n : Fin N} (hg : cartGradExact w i c n ≠ 0) :
    ((cartGradExact w i c n).arg : Real.Angle) = (c n).arg + (Real.pi / 2 : ℝ) ∨
      ((cartGradExact w i c n).arg : Real.Angle) = (c n).arg - (Real.pi / 2 : ℝ) := by
  have hcn : c n ≠ 0 := by
    intro h0
    apply hg
    rw [cartGradExact_eq_real_mul_I_mul_self, h0, mul_zero]
  have hdiv_arg := Complex.arg_div_coe_angle hg hcn
  rcases arg_cartGradExact_div_eq_pi_div_two w i hg with hpos | hneg
  · left
    have hsub : ((cartGradExact w i c n).arg : Real.Angle) - ((c n).arg : Real.Angle) =
        ((Real.pi / 2 : ℝ) : Real.Angle) := by
      rw [← hdiv_arg, hpos]
    exact eq_add_of_sub_eq' hsub
  · right
    have hsub : ((cartGradExact w i c n).arg : Real.Angle) - ((c n).arg : Real.Angle) =
        -((Real.pi / 2 : ℝ) : Real.Angle) := by
      rw [← hdiv_arg, hneg, Real.Angle.coe_neg]
    calc
      ((cartGradExact w i c n).arg : Real.Angle)
          = -((Real.pi / 2 : ℝ) : Real.Angle) + ((c n).arg : Real.Angle) :=
            sub_eq_iff_eq_add.mp hsub
      _ = ((c n).arg : Real.Angle) - ((Real.pi / 2 : ℝ) : Real.Angle) := by abel

end TheoremOne

/-! ### Monotonicity, Non-Degeneracy, and Limit Convergence (Corollary 1, Remarks 2 & 4) -/

section CorollaryOne

variable {M N : ℕ}

/-- **Pythagorean magnitude identity (`\eqref{eq:proof__}`)**:
$\|c_n[\tau + 1]\|^2 = \|c_n[\tau]\|^2 + \|\alpha \, \frac{\partial L}{\partial \bar{c}_n}
(\boldsymbol{c}[\tau])\|^2$. -/
theorem norm_sq_wfcfStep (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) :
    ‖wfcfStep w i α c n‖ ^ 2 =
      ‖c n‖ ^ 2 + ‖(α : ℂ) * cartGradExact w i c n‖ ^ 2 := by
  rw [wfcfStep_def]
  set g := (α : ℂ) * cartGradExact w i c n
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  have hcomplex : ((‖c n - g‖ ^ 2 : ℝ) : ℂ) =
      ((‖c n‖ ^ 2 + ‖g‖ ^ 2 : ℝ) : ℂ) := by
    have horth := self_mul_star_grad_add_star_mul_grad w i α c n
    change c n * star g + star (c n) * g = 0 at horth
    rw [Complex.ofReal_add, hn (c n - g), hn (c n), hn g]
    calc
      (c n - g) * star (c n - g)
          = c n * star (c n) - (c n * star g + star (c n) * g) + g * star g := by
            rw [star_sub]
            ring
      _ = c n * star (c n) + g * star g := by rw [horth, sub_zero]
  exact Complex.ofReal_injective hcomplex

/-- **Corollary 1 (`\label{c1}`, `\eqref{eq:mono}`)**: single-step amplitude monotonicity
$\|c_n[\tau + 1]\| \ge \|c_n[\tau]\|$. -/
theorem norm_wfcfStep_ge (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) :
    ‖c n‖ ≤ ‖wfcfStep w i α c n‖ := by
  have hsq : ‖c n‖ ^ 2 ≤ ‖wfcfStep w i α c n‖ ^ 2 := by
    rw [norm_sq_wfcfStep]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (c n), norm_nonneg (wfcfStep w i α c n)]

/-- **Corollary 1 equality characterization**: for $\alpha \neq 0$,
$\|c_n[\tau + 1]\| = \|c_n[\tau]\|$ if and only if $\frac{\partial L}{\partial \bar{c}_n}
(\boldsymbol{c}[\tau]) = 0$. -/
theorem norm_wfcfStep_eq_iff (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) {α : ℝ}
    (hα : α ≠ 0) (c : Fin N → ℂ) (n : Fin N) :
    ‖wfcfStep w i α c n‖ = ‖c n‖ ↔ cartGradExact w i c n = 0 := by
  constructor
  · intro heq
    have hsq : ‖wfcfStep w i α c n‖ ^ 2 = ‖c n‖ ^ 2 := by rw [heq]
    rw [norm_sq_wfcfStep] at hsq
    have h0 : ‖(α : ℂ) * cartGradExact w i c n‖ ^ 2 = 0 := by linarith
    have hn0 : (α : ℂ) * cartGradExact w i c n = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rcases mul_eq_zero.mp hn0 with hα0 | hg0
    · exact absurd (Complex.ofReal_eq_zero.mp hα0) hα
    · exact hg0
  · intro hg0
    rw [wfcfStep_def, hg0, mul_zero, sub_zero]

/-- **Corollary 1 trajectory monotonicity**: along any WFCF trajectory `wfcfIter`, the coordinate
magnitude $\tau \mapsto \|c_n[\tau]\|$ is monotone non-decreasing (`Monotone`). -/
theorem norm_wfcfIter_mono (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c₀ : Fin N → ℂ) (n : Fin N) :
    Monotone (fun τ : ℕ ↦ ‖wfcfIter w i α c₀ τ n‖) :=
  monotone_nat_of_le_succ fun τ ↦ norm_wfcfStep_ge w i α (wfcfIter w i α c₀ τ) n

/-- **Remark 4**: whenever the initial hologram has nonzero entries $c_n[0] \neq 0$,
every iterate satisfies $c_n[\tau] \neq 0$ for all $\tau \in \mathbb{N}$, preventing division by
zero in `cartHologram` regardless of step size $\alpha$ or propagation matrix $w$. -/
theorem wfcfIter_ne_zero (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    {c₀ : Fin N → ℂ} (hc₀ : ∀ n, c₀ n ≠ 0) (τ : ℕ) (n : Fin N) :
    wfcfIter w i α c₀ τ n ≠ 0 := by
  have hle : ‖c₀ n‖ ≤ ‖wfcfIter w i α c₀ τ n‖ :=
    norm_wfcfIter_mono w i α c₀ n (Nat.zero_le τ)
  have hpos : 0 < ‖wfcfIter w i α c₀ τ n‖ := lt_of_lt_of_le (norm_pos_iff.mpr (hc₀ n)) hle
  exact norm_pos_iff.mp hpos

/-- **Remark 2**: if the amplitude sequence $\tau \mapsto \|c_n[\tau]\|$ is bounded
above along a WFCF trajectory, it converges to its finite supremum limit $A_n[\infty]$. -/
theorem tendsto_norm_wfcfIter_of_bddAbove (w : Matrix (Fin M) (Fin N) ℂ) (i : Fin M → ℂ) (α : ℝ)
    (c₀ : Fin N → ℂ) (n : Fin N)
    (hbdd : BddAbove (Set.range fun τ : ℕ ↦ ‖wfcfIter w i α c₀ τ n‖)) :
    Filter.Tendsto (fun τ : ℕ ↦ ‖wfcfIter w i α c₀ τ n‖) Filter.atTop
      (nhds (⨆ τ : ℕ, ‖wfcfIter w i α c₀ τ n‖)) :=
  tendsto_atTop_ciSup (norm_wfcfIter_mono w i α c₀ n) hbdd

end CorollaryOne

/-! ### Discrete Young Inequalities, Wiener–Khinchin, and Theorem 2 (Appendix B) -/

section TheoremTwo

/-- Discrete Young $L^\infty \le L^2 \cdot L^2$ inequality for cyclic convolution on `ZMod N`:
$\|(f * g)(n)\| \le \left(\sum_{t} \|f(t)\|^2\right)^{1/2}
\left(\sum_{t} \|g(t)\|^2\right)^{1/2}$. -/
theorem norm_cyclicConv_le_l2_mul_l2 {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (n : ZMod N) :
    ‖ZMod.cyclicConv f g n‖ ≤
      Real.sqrt (∑ t : ZMod N, ‖f t‖ ^ 2) * Real.sqrt (∑ t : ZMod N, ‖g t‖ ^ 2) := by
  rw [ZMod.cyclicConv_apply]
  have htri : ‖∑ t : ZMod N, f t * g (n - t)‖ ≤ ∑ t : ZMod N, ‖f t‖ * ‖g (n - t)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun t _ ↦ norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
    (fun t ↦ ‖f t‖) (fun t ↦ ‖g (n - t)‖)
  have hg : ∑ t : ZMod N, ‖g (n - t)‖ ^ 2 = ∑ t : ZMod N, ‖g t‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.subLeft n) _ _ fun t ↦ rfl
  rw [hg] at hcs
  have hsqrt : ∑ t : ZMod N, ‖f t‖ * ‖g (n - t)‖ ≤
      Real.sqrt (∑ t : ZMod N, ‖f t‖ ^ 2) * Real.sqrt (∑ t : ZMod N, ‖g t‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact htri.trans hsqrt

/-- Discrete Young $L^2 \le L^1 \cdot L^2$ inequality for cyclic convolution on `ZMod N`:
$\left(\sum_{j} \|(f * g)(j)\|^2\right)^{1/2} \le
\left(\sum_{t} \|f(t)\|\right) \left(\sum_{s} \|g(s)\|^2\right)^{1/2}$. -/
theorem l2_norm_cyclicConv_le_l1_mul_l2 {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    Real.sqrt (∑ j : ZMod N, ‖ZMod.cyclicConv f g j‖ ^ 2) ≤
      (∑ t : ZMod N, ‖f t‖) * Real.sqrt (∑ s : ZMod N, ‖g s‖ ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpl : (N : ℝ) * ∑ j : ZMod N, ‖ZMod.cyclicConv f g j‖ ^ 2 =
      ∑ k : ZMod N, ‖ZMod.dft f k * ZMod.dft g k‖ ^ 2 := by
    have h := ZMod.sum_norm_dft_sq_eq (ZMod.cyclicConv f g)
    rw [ZMod.dft_cyclicConv] at h
    simpa [Pi.mul_apply] using h.symm
  have hbound_k : ∀ k : ZMod N, ‖ZMod.dft f k * ZMod.dft g k‖ ^ 2 ≤
      (∑ t : ZMod N, ‖f t‖) ^ 2 * ‖ZMod.dft g k‖ ^ 2 := by
    intro k
    rw [norm_mul, mul_pow]
    have hk := ZMod.norm_dft_le_sum_norm f k
    have hk_sq : ‖ZMod.dft f k‖ ^ 2 ≤ (∑ t : ZMod N, ‖f t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk 2
    exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)
  have hsum_bound : ∑ k : ZMod N, ‖ZMod.dft f k * ZMod.dft g k‖ ^ 2 ≤
      (∑ t : ZMod N, ‖f t‖) ^ 2 * ((N : ℝ) * ∑ s : ZMod N, ‖g s‖ ^ 2) := by
    calc
      ∑ k : ZMod N, ‖ZMod.dft f k * ZMod.dft g k‖ ^ 2
          ≤ ∑ k : ZMod N, (∑ t : ZMod N, ‖f t‖) ^ 2 * ‖ZMod.dft g k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hbound_k k
      _ = (∑ t : ZMod N, ‖f t‖) ^ 2 * ∑ k : ZMod N, ‖ZMod.dft g k‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (∑ t : ZMod N, ‖f t‖) ^ 2 * ((N : ℝ) * ∑ s : ZMod N, ‖g s‖ ^ 2) := by
            rw [ZMod.sum_norm_dft_sq_eq g]
  have hsq : ∑ j : ZMod N, ‖ZMod.cyclicConv f g j‖ ^ 2 ≤
      ((∑ t : ZMod N, ‖f t‖) * Real.sqrt (∑ s : ZMod N, ‖g s‖ ^ 2)) ^ 2 := by
    have hmul : (N : ℝ) * ∑ j : ZMod N, ‖ZMod.cyclicConv f g j‖ ^ 2 ≤
        (N : ℝ) * ((∑ t : ZMod N, ‖f t‖) ^ 2 * ∑ s : ZMod N, ‖g s‖ ^ 2) := by
      rw [hpl]
      exact hsum_bound.trans_eq (by ring)
    have hdiv := le_of_mul_le_mul_left hmul hN
    calc
      ∑ j : ZMod N, ‖ZMod.cyclicConv f g j‖ ^ 2
          ≤ (∑ t : ZMod N, ‖f t‖) ^ 2 * ∑ s : ZMod N, ‖g s‖ ^ 2 := hdiv
      _ = ((∑ t : ZMod N, ‖f t‖) * Real.sqrt (∑ s : ZMod N, ‖g s‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.sqrt_nonneg _), hsq⟩

/-- Reversed conjugate signal `autoRev f j = star (f (-j))` whose cyclic convolution with `f`
forms the autocorrelation sequence whose DFT is `k ↦ ‖𝓕 f k‖ ^ 2`. -/
def autoRev {N : ℕ} (f : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  star (f (-j))

/-- Definitional equation for `autoRev`. -/
theorem autoRev_def {N : ℕ} (f : ZMod N → ℂ) :
    autoRev f = fun j ↦ star (f (-j)) := rfl

/-- Pointwise evaluation of `autoRev`. -/
@[simp, grind =]
theorem autoRev_apply {N : ℕ} (f : ZMod N → ℂ) (j : ZMod N) :
    autoRev f j = star (f (-j)) := rfl

private lemma star_stdAddChar_neg {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
  have hnorm : ZMod.stdAddChar (-x) * star (ZMod.stdAddChar (-x)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      (ZMod.stdAddChar (N := N)).norm_apply, one_pow, Complex.ofReal_one]
  have hmul : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar (-x) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

/-- DFT of `autoRev f` equals the complex conjugate of `ZMod.dft f`. -/
theorem dft_autoRev {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (autoRev f) k = star (ZMod.dft f k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun j ↦ ?_
  simp only [Equiv.neg_apply, autoRev_apply, smul_eq_mul, star_mul']
  have hchar : ZMod.stdAddChar (-(j * k)) = star (ZMod.stdAddChar (-((-j) * k))) := by
    have harg : -((-j) * k) = -(-(j * k)) := by ring
    rw [harg, star_stdAddChar_neg]
  rw [hchar, mul_comm]

/-- **Discrete Wiener–Khinchin identity (`\eqref{eq:ac1}`)**:
`ZMod.dft (ZMod.cyclicConv (autoRev f) f) k = (‖ZMod.dft f k‖ ^ 2 : ℂ)`. -/
theorem dft_autoCorr_eq_norm_sq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (ZMod.cyclicConv (autoRev f) f) k = (‖ZMod.dft f k‖ ^ 2 : ℂ) := by
  rw [ZMod.dft_cyclicConv_apply, dft_autoRev, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Unitary discrete Fourier propagation kernel $w_{mn} = \frac{1}{\sqrt{N}}
\exp(-2\pi i m n / N)$ (square geometry $M = N$, representing $z = \infty$ in Theorem 2). -/
noncomputable def unitaryDftKernel (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-((n : ZMod N) * (m : ZMod N)))

/-- Definitional equation for `unitaryDftKernel`. -/
theorem unitaryDftKernel_apply (N : ℕ) [NeZero N] (m n : Fin N) :
    unitaryDftKernel N m n =
      (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-((n : ZMod N) * (m : ZMod N))) := rfl

/-- Unnormalized DFT propagation kernel $w_{mn} = \exp(-2\pi i m n / N)$. -/
noncomputable def unnormalizedDftKernel (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ ZMod.stdAddChar (-((n : ZMod N) * (m : ZMod N)))

/-- Definitional equation for `unnormalizedDftKernel`. -/
theorem unnormalizedDftKernel_apply (N : ℕ) [NeZero N] (m n : Fin N) :
    unnormalizedDftKernel N m n = ZMod.stdAddChar (-((n : ZMod N) * (m : ZMod N))) := rfl

/-- Canonical equivalence between `Fin N` and `ZMod N` via residue representatives. -/
noncomputable def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun n := (n : ZMod N)
  invFun t := ⟨t.val, ZMod.val_lt t⟩
  left_inv n := by
    ext
    exact ZMod.val_cast_of_lt n.isLt
  right_inv t := ZMod.natCast_zmod_val t

/-- Forward evaluation of `finEquivZMod`. -/
@[simp, grind =]
theorem finEquivZMod_apply {N : ℕ} [NeZero N] (n : Fin N) :
    finEquivZMod N n = (n : ZMod N) := rfl

/-- Inverse evaluation of `finEquivZMod`. -/
@[simp, grind =]
theorem finEquivZMod_symm_apply {N : ℕ} [NeZero N] (t : ZMod N) :
    (finEquivZMod N).symm t = ⟨t.val, ZMod.val_lt t⟩ := rfl

private lemma propagate_unnormalizedDft_eq_dft {N : ℕ} [NeZero N] (h : Fin N → ℂ) (m : Fin N) :
    propagate (unnormalizedDftKernel N) h m =
      ZMod.dft (fun t : ZMod N ↦ h ((finEquivZMod N).symm t)) (m : ZMod N) := by
  rw [propagate_apply, ZMod.dft_apply]
  refine Fintype.sum_equiv (finEquivZMod N) _ _ fun n ↦ ?_
  have hsymm : (finEquivZMod N).symm (finEquivZMod N n) = n :=
    (finEquivZMod N).symm_apply_apply n
  rw [unnormalizedDftKernel_apply, hsymm, finEquivZMod_apply, smul_eq_mul]

private lemma propagate_unitaryDft_eq_dft {N : ℕ} [NeZero N] (h : Fin N → ℂ) (m : Fin N) :
    propagate (unitaryDftKernel N) h m =
      (Real.sqrt N : ℂ)⁻¹ *
        ZMod.dft (fun t : ZMod N ↦ h ((finEquivZMod N).symm t)) (m : ZMod N) := by
  rw [propagate_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (finEquivZMod N) _ _ fun n ↦ ?_
  have hsymm : (finEquivZMod N).symm (finEquivZMod N n) = n :=
    (finEquivZMod N).symm_apply_apply n
  rw [unitaryDftKernel_apply, hsymm, finEquivZMod_apply, smul_eq_mul, mul_assoc]

/-- Spectral convolution identity for `cartGradExact` under the unnormalized DFT kernel:
$\sum_{m=0}^{N-1} (\|p_m(h)\|^2 - \|p_m(H)\|^2) p_m(h) \overline{w_{mn}} =
N \left( (\tilde{h} * h * h)_n - (\tilde{H} * H * h)_n \right)$. -/
private lemma spectral_sum_unnormalized {N : ℕ} [NeZero N] (h H : Fin N → ℂ) (n : Fin N) :
    (∑ m : Fin N,
      ((‖propagate (unnormalizedDftKernel N) h m‖ ^ 2 -
        ‖propagate (unnormalizedDftKernel N) H m‖ ^ 2 : ℝ) : ℂ) *
        propagate (unnormalizedDftKernel N) h m *
          star (unnormalizedDftKernel N m n)) =
      (N : ℂ) *
        (ZMod.cyclicConv (ZMod.cyclicConv (autoRev (fun t ↦ h ((finEquivZMod N).symm t)))
            (fun t ↦ h ((finEquivZMod N).symm t)))
          (fun t ↦ h ((finEquivZMod N).symm t)) (n : ZMod N) -
        ZMod.cyclicConv (ZMod.cyclicConv (autoRev (fun t ↦ H ((finEquivZMod N).symm t)))
            (fun t ↦ H ((finEquivZMod N).symm t)))
          (fun t ↦ h ((finEquivZMod N).symm t)) (n : ZMod N)) := by
  set hf := fun t : ZMod N ↦ h ((finEquivZMod N).symm t)
  set Hf := fun t : ZMod N ↦ H ((finEquivZMod N).symm t)
  have hstar : ∀ m : Fin N,
      star (unnormalizedDftKernel N m n) = ZMod.stdAddChar ((m : ZMod N) * (n : ZMod N)) := by
    intro m
    rw [unnormalizedDftKernel_apply, mul_comm (n : ZMod N) (m : ZMod N), star_stdAddChar_neg]
  have hterm : ∀ m : Fin N,
      ((‖propagate (unnormalizedDftKernel N) h m‖ ^ 2 -
        ‖propagate (unnormalizedDftKernel N) H m‖ ^ 2 : ℝ) : ℂ) *
        propagate (unnormalizedDftKernel N) h m *
          star (unnormalizedDftKernel N m n) =
      ZMod.stdAddChar ((m : ZMod N) * (n : ZMod N)) *
        (ZMod.dft (ZMod.cyclicConv (ZMod.cyclicConv (autoRev hf) hf) hf) (m : ZMod N) -
          ZMod.dft (ZMod.cyclicConv (ZMod.cyclicConv (autoRev Hf) Hf) hf) (m : ZMod N)) := by
    intro m
    rw [propagate_unnormalizedDft_eq_dft h m, propagate_unnormalizedDft_eq_dft H m, hstar]
    change (((‖ZMod.dft hf (m : ZMod N)‖ ^ 2 - ‖ZMod.dft Hf (m : ZMod N)‖ ^ 2 : ℝ) : ℂ) *
        ZMod.dft hf (m : ZMod N) * ZMod.stdAddChar ((m : ZMod N) * (n : ZMod N))) = _
    rw [ZMod.dft_cyclicConv_apply (ZMod.cyclicConv (autoRev hf) hf) hf,
      ZMod.dft_cyclicConv_apply (ZMod.cyclicConv (autoRev Hf) Hf) hf,
      dft_autoCorr_eq_norm_sq hf, dft_autoCorr_eq_norm_sq Hf]
    push_cast
    ring
  have hsum : (∑ m : Fin N,
      ((‖propagate (unnormalizedDftKernel N) h m‖ ^ 2 -
        ‖propagate (unnormalizedDftKernel N) H m‖ ^ 2 : ℝ) : ℂ) *
        propagate (unnormalizedDftKernel N) h m *
          star (unnormalizedDftKernel N m n)) =
      ∑ k : ZMod N,
        ZMod.stdAddChar (k * (n : ZMod N)) *
          (ZMod.dft (ZMod.cyclicConv (ZMod.cyclicConv (autoRev hf) hf) hf) k -
            ZMod.dft (ZMod.cyclicConv (ZMod.cyclicConv (autoRev Hf) Hf) hf) k) := by
    refine Fintype.sum_equiv (finEquivZMod N) _ _ fun m ↦ ?_
    rw [hterm m, finEquivZMod_apply]
  rw [hsum]
  have hinv : ∀ g : ZMod N → ℂ,
      (∑ k : ZMod N, ZMod.stdAddChar (k * (n : ZMod N)) * ZMod.dft g k) =
        (N : ℂ) * g (n : ZMod N) := by
    intro g
    have hin := congr_fun (ZMod.dft.symm_apply_apply g) (n : ZMod N)
    rw [ZMod.invDFT_apply] at hin
    simp only [smul_eq_mul] at hin
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    calc
      ∑ k : ZMod N, ZMod.stdAddChar (k * (n : ZMod N)) * ZMod.dft g k
          = (N : ℂ) * ((N : ℂ)⁻¹ *
              ∑ k : ZMod N, ZMod.stdAddChar (k * (n : ZMod N)) * ZMod.dft g k) := by
              rw [mul_inv_cancel_left₀ hN]
      _ = (N : ℂ) * g (n : ZMod N) := by rw [hin]
  simp only [mul_sub, Finset.sum_sub_distrib, hinv]

/-- Triple-convolution $L^\infty$ bound for unit-circle vectors (`\eqref{eq:norm1}`):
if every entry of `f` and `g` has norm `≤ 1`, then
`‖ZMod.cyclicConv (ZMod.cyclicConv (autoRev g) g) f n‖ ≤ (N : ℝ) ^ 2`. -/
private lemma norm_triple_conv_le_sq {N : ℕ} [NeZero N] {f g : ZMod N → ℂ}
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) (n : ZMod N) :
    ‖ZMod.cyclicConv (ZMod.cyclicConv (autoRev g) g) f n‖ ≤ (N : ℝ) ^ 2 := by
  have hy1 := norm_cyclicConv_le_l2_mul_l2 (ZMod.cyclicConv (autoRev g) g) f n
  have hy2 := l2_norm_cyclicConv_le_l1_mul_l2 (autoRev g) g
  have hf2 : Real.sqrt (∑ t : ZMod N, ‖f t‖ ^ 2) ≤ Real.sqrt N := by
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ t : ZMod N, ‖f t‖ ^ 2 ≤ ∑ _t : ZMod N, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ by
          nlinarith [norm_nonneg (f t), hf t]
      _ = N := by simp [ZMod.card]
  have hg2 : Real.sqrt (∑ t : ZMod N, ‖g t‖ ^ 2) ≤ Real.sqrt N := by
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ t : ZMod N, ‖g t‖ ^ 2 ≤ ∑ _t : ZMod N, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ by
          nlinarith [norm_nonneg (g t), hg t]
      _ = N := by simp [ZMod.card]
  have hg1 : ∑ t : ZMod N, ‖autoRev g t‖ ≤ N := by
    calc
      ∑ t : ZMod N, ‖autoRev g t‖ = ∑ t : ZMod N, ‖g (-t)‖ := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [autoRev_apply, norm_star]
      _ ≤ ∑ _t : ZMod N, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hg (-t)
      _ = N := by simp [ZMod.card]
  calc
    ‖ZMod.cyclicConv (ZMod.cyclicConv (autoRev g) g) f n‖
        ≤ Real.sqrt (∑ t : ZMod N, ‖ZMod.cyclicConv (autoRev g) g t‖ ^ 2) *
            Real.sqrt (∑ t : ZMod N, ‖f t‖ ^ 2) := hy1
    _ ≤ ((∑ t : ZMod N, ‖autoRev g t‖) * Real.sqrt (∑ t : ZMod N, ‖g t‖ ^ 2)) *
          Real.sqrt N := by
          gcongr
    _ ≤ ((N : ℝ) * Real.sqrt N) * Real.sqrt N := by gcongr
    _ = (N : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
    _ = (N : ℝ) ^ 2 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N), sq]

private lemma norm_cartHologram_le_one {N : ℕ} (c : Fin N → ℂ) (k : Fin N) :
    ‖cartHologram c k‖ ≤ 1 := by
  by_cases h0 : c k = 0
  · rw [cartHologram_apply, h0, zero_div, norm_zero]
    exact zero_le_one
  · rw [norm_cartHologram h0]

private lemma abs_im_mul_unit_le (z β : ℂ) (hz : z ≠ 0) :
    |(star z / (‖star z‖ : ℂ) * β).im| ≤ ‖β‖ := by
  have him : |(star z / (‖star z‖ : ℂ) * β).im| ≤ ‖star z / (‖star z‖ : ℂ) * β‖ :=
    Complex.abs_im_le_norm _
  have hunit : ‖star z / (‖star z‖ : ℂ)‖ = 1 := by
    have hsc : star z ≠ 0 := star_ne_zero.mpr hz
    have hn0 : ‖star z‖ ≠ 0 := norm_ne_zero_iff.mpr hsc
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self hn0]
  calc
    |(star z / (‖star z‖ : ℂ) * β).im| ≤ ‖star z / (‖star z‖ : ℂ) * β‖ := him
    _ = ‖star z / (‖star z‖ : ℂ)‖ * ‖β‖ := norm_mul _ _
    _ = ‖β‖ := by rw [hunit, one_mul]

/-- Norm bound for `cartGradExact` under the **unitary** DFT kernel `unitaryDftKernel N`:
assuming $|i_m|^2 = |p_m(\boldsymbol{C})|^2$ (for `C : Fin N → ℂ`),
$\left|\frac{\partial L}{\partial \bar{c}_n}(\boldsymbol{c})\right| \le \frac{1}{2 N |c_n|}
\le \frac{1}{|c_n|}$. -/
theorem norm_cartGradExact_le_unitary_dft {N : ℕ} [NeZero N] (i : Fin N → ℂ)
    {C : Fin N → ℂ}
    (hC_img : ∀ m, ‖i m‖ ^ 2 = ‖propagate (unitaryDftKernel N) (cartHologram C) m‖ ^ 2)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) (n : Fin N) :
    ‖cartGradExact (unitaryDftKernel N) i c n‖ ≤ 1 / (2 * (N : ℝ) * ‖c n‖) ∧
      ‖cartGradExact (unitaryDftKernel N) i c n‖ ≤ 1 / ‖c n‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hcn : 0 < ‖c n‖ := norm_pos_iff.mpr (hc n)
  have hunit_scale : ∀ (h : Fin N → ℂ) (m : Fin N),
      propagate (unitaryDftKernel N) h m =
        (Real.sqrt N : ℂ)⁻¹ * propagate (unnormalizedDftKernel N) h m := by
    intro h m
    rw [propagate_unitaryDft_eq_dft, propagate_unnormalizedDft_eq_dft]
  have hkernel_star : ∀ m : Fin N,
      star (unitaryDftKernel N m n) =
        (Real.sqrt N : ℂ)⁻¹ * star (unnormalizedDftKernel N m n) := by
    intro m
    rw [unitaryDftKernel_apply, unnormalizedDftKernel_apply, star_mul', star_inv₀]
    have hsr : star (Real.sqrt N : ℂ) = (Real.sqrt N : ℂ) := Complex.conj_ofReal _
    rw [hsr]
  have hsum_rel :
      (∑ m : Fin N,
        ((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
          propagate (unitaryDftKernel N) (cartHologram c) m *
            star (unitaryDftKernel N m n)) =
      ((N : ℝ) ^ 2 : ℂ)⁻¹ *
        ∑ m : Fin N,
          ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
            ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) *
            propagate (unnormalizedDftKernel N) (cartHologram c) m *
              star (unnormalizedDftKernel N m n) := by
    have hsqrt_inv : ((Real.sqrt N : ℂ)⁻¹) ^ 2 * (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ =
        ((N : ℝ) ^ 2 : ℂ)⁻¹ := by
      have hs : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (Nat.cast_nonneg N)
      calc
        ((Real.sqrt N : ℂ)⁻¹) ^ 2 * (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹
            = ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ))⁻¹ *
                ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ))⁻¹ := by ring
        _ = (N : ℂ)⁻¹ * (N : ℂ)⁻¹ := by rw [hs]
        _ = ((N : ℝ) ^ 2 : ℂ)⁻¹ := by push_cast; ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hC_img m, hunit_scale (cartHologram c) m, hunit_scale (cartHologram C) m,
      hkernel_star m, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    have hr1 : (((N : ℝ)⁻¹ * ‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
        (N : ℝ)⁻¹ * ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) =
        ((Real.sqrt N : ℂ)⁻¹) ^ 2 *
          ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
            ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) := by
      have hs : ((Real.sqrt N : ℂ)⁻¹) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
        have hsq : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
          norm_cast
          exact Real.sq_sqrt (Nat.cast_nonneg N)
        rw [inv_pow, hsq]
        push_cast
        rfl
      rw [hs]
      push_cast
      ring
    rw [hr1]
    calc
      ((Real.sqrt N : ℂ)⁻¹) ^ 2 *
          ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
            ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) *
          ((Real.sqrt N : ℂ)⁻¹ * propagate (unnormalizedDftKernel N) (cartHologram c) m) *
          ((Real.sqrt N : ℂ)⁻¹ * star (unnormalizedDftKernel N m n))
          = (((Real.sqrt N : ℂ)⁻¹) ^ 2 * (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
              (((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
                ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) *
                propagate (unnormalizedDftKernel N) (cartHologram c) m *
                  star (unnormalizedDftKernel N m n)) := by ring
      _ = ((N : ℝ) ^ 2 : ℂ)⁻¹ *
            (((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
              ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) *
              propagate (unnormalizedDftKernel N) (cartHologram c) m *
                star (unnormalizedDftKernel N m n)) := by rw [hsqrt_inv]
  set β := ∑ m : Fin N,
    ((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
      propagate (unitaryDftKernel N) (cartHologram c) m * star (unitaryDftKernel N m n)
  have hβ_norm : ‖β‖ ≤ 2 * (N : ℝ) := by
    have hsp := spectral_sum_unnormalized (cartHologram c) (cartHologram C) n
    have hβeq : β = ((N : ℝ) ^ 2 : ℂ)⁻¹ *
        ((N : ℂ) *
          (ZMod.cyclicConv (ZMod.cyclicConv
              (autoRev (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
              (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N) -
          ZMod.cyclicConv (ZMod.cyclicConv
              (autoRev (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
              (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N))) :=
      hsum_rel.trans (congrArg (((N : ℝ) ^ 2 : ℂ)⁻¹ * ·) hsp)
    have hfc : ∀ t : ZMod N, ‖cartHologram c ((finEquivZMod N).symm t)‖ ≤ 1 :=
      fun t ↦ norm_cartHologram_le_one c _
    have hfC : ∀ t : ZMod N, ‖cartHologram C ((finEquivZMod N).symm t)‖ ≤ 1 :=
      fun t ↦ norm_cartHologram_le_one C _
    have hb1 := norm_triple_conv_le_sq hfc hfc (n : ZMod N)
    have hb2 := norm_triple_conv_le_sq hfc hfC (n : ZMod N)
    have hnorm_inv : ‖((N : ℝ) ^ 2 : ℂ)⁻¹‖ = ((N : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg N)]
    rw [hβeq, norm_mul, norm_mul, hnorm_inv, Complex.norm_natCast]
    have hdiff : ‖ZMod.cyclicConv (ZMod.cyclicConv
            (autoRev (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N) -
        ZMod.cyclicConv (ZMod.cyclicConv
            (autoRev (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N)‖ ≤
        2 * (N : ℝ) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ‖_‖)
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (2 * (N : ℝ) ^ 2)) := by gcongr
      _ = 2 * (N : ℝ) := by field_simp [hN.ne']
  have him2 : |(star (c n) / (‖star (c n)‖ : ℂ) * β).im| ≤ 2 * (N : ℝ) :=
    (abs_im_mul_unit_le (c n) β (hc n)).trans hβ_norm
  have hunit_cn : ‖c n / (‖c n‖ : ℂ)‖ = 1 := norm_cartHologram (hc n)
  have hgrad_le : ‖cartGradExact (unitaryDftKernel N) i c n‖ ≤ 1 / (2 * (N : ℝ) * ‖c n‖) := by
    rw [cartGradExact_def]
    have hsum_eq : (∑ m : Fin N,
        ((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
          propagate (unitaryDftKernel N) (cartHologram c) m * star (unitaryDftKernel N m n) *
            (star (c n) / (‖star (c n)‖ : ℂ))) =
        star (c n) / (‖star (c n)‖ : ℂ) * β := by
      dsimp [β]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I, norm_mul,
      Complex.norm_ofNat, norm_pow, Complex.norm_natCast, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      hunit_cn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc
      1 / (4 * (N : ℝ) ^ 2) * (1 / ‖c n‖) *
          |(star (c n) / (‖star (c n)‖ : ℂ) * β).im|
          ≤ 1 / (4 * (N : ℝ) ^ 2) * (1 / ‖c n‖) * (2 * (N : ℝ)) := by gcongr
      _ = 1 / (2 * (N : ℝ) * ‖c n‖) := by field_simp [hN.ne', hcn.ne']; ring
  refine ⟨hgrad_le, hgrad_le.trans ?_⟩
  rw [one_div_le_one_div (by positivity) hcn]
  nlinarith

/-- For the paper's factor-of-2 prefactor formula `cartGradPaper` under `unitaryDftKernel N`,
the bound equals `1 / (N * ‖c n‖) ≤ 1 / ‖c n‖` (`\eqref{eq:thm2}`). -/
theorem norm_cartGradPaper_le_unitary_dft {N : ℕ} [NeZero N] (i : Fin N → ℂ)
    {C : Fin N → ℂ}
    (hC_img : ∀ m, ‖i m‖ ^ 2 = ‖propagate (unitaryDftKernel N) (cartHologram C) m‖ ^ 2)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) (n : Fin N) :
    ‖cartGradPaper (unitaryDftKernel N) i c n‖ ≤ 1 / ((N : ℝ) * ‖c n‖) ∧
      ‖cartGradPaper (unitaryDftKernel N) i c n‖ ≤ 1 / ‖c n‖ := by
  have h := (norm_cartGradExact_le_unitary_dft i hC_img hc n).1
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hcn : 0 < ‖c n‖ := norm_pos_iff.mpr (hc n)
  rw [cartGradPaper_eq_two_mul_cartGradExact, norm_mul, Complex.norm_ofNat]
  have hb1 : 2 * ‖cartGradExact (unitaryDftKernel N) i c n‖ ≤ 1 / ((N : ℝ) * ‖c n‖) := by
    calc
      2 * ‖cartGradExact (unitaryDftKernel N) i c n‖
          ≤ 2 * (1 / (2 * (N : ℝ) * ‖c n‖)) := by gcongr
      _ = 1 / ((N : ℝ) * ‖c n‖) := by field_simp [hN.ne', hcn.ne']
  refine ⟨hb1, hb1.trans ?_⟩
  rw [one_div_le_one_div (by positivity) hcn]
  nlinarith

/-- Norm bound under the **unnormalized** DFT kernel `unnormalizedDftKernel N`: the sharp factor
scales with `N / (2 * ‖c n‖)` rather than `1 / (2 * N * ‖c n‖)`. -/
theorem norm_cartGradExact_le_unnormalized_dft {N : ℕ} [NeZero N] (i : Fin N → ℂ)
    {C : Fin N → ℂ}
    (hC_img : ∀ m, ‖i m‖ ^ 2 = ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2)
    {c : Fin N → ℂ} (hc : ∀ k, c k ≠ 0) (n : Fin N) :
    ‖cartGradExact (unnormalizedDftKernel N) i c n‖ ≤ (N : ℝ) / (2 * ‖c n‖) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcn : 0 < ‖c n‖ := norm_pos_iff.mpr (hc n)
  have hsp := spectral_sum_unnormalized (cartHologram c) (cartHologram C) n
  have hfc : ∀ t : ZMod N, ‖cartHologram c ((finEquivZMod N).symm t)‖ ≤ 1 :=
    fun t ↦ norm_cartHologram_le_one c _
  have hfC : ∀ t : ZMod N, ‖cartHologram C ((finEquivZMod N).symm t)‖ ≤ 1 :=
    fun t ↦ norm_cartHologram_le_one C _
  have hb1 := norm_triple_conv_le_sq hfc hfc (n : ZMod N)
  have hb2 := norm_triple_conv_le_sq hfc hfC (n : ZMod N)
  set β := ∑ m : Fin N,
    ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
      ‖i m‖ ^ 2 : ℝ) : ℂ) *
      propagate (unnormalizedDftKernel N) (cartHologram c) m *
        star (unnormalizedDftKernel N m n)
  have hβ_eq : β = (N : ℂ) *
      (ZMod.cyclicConv (ZMod.cyclicConv
          (autoRev (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
        (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N) -
      ZMod.cyclicConv (ZMod.cyclicConv
          (autoRev (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
        (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N)) := by
    have hsum_img : β = ∑ m : Fin N,
        ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 -
          ‖propagate (unnormalizedDftKernel N) (cartHologram C) m‖ ^ 2 : ℝ) : ℂ) *
          propagate (unnormalizedDftKernel N) (cartHologram c) m *
            star (unnormalizedDftKernel N m n) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hC_img m]
    exact hsum_img.trans hsp
  have hβ_norm : ‖β‖ ≤ 2 * (N : ℝ) ^ 3 := by
    rw [hβ_eq, norm_mul, Complex.norm_natCast]
    have hdiff : ‖ZMod.cyclicConv (ZMod.cyclicConv
            (autoRev (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram c ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N) -
        ZMod.cyclicConv (ZMod.cyclicConv
            (autoRev (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
            (fun t ↦ cartHologram C ((finEquivZMod N).symm t)))
          (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (n : ZMod N)‖ ≤
        2 * (N : ℝ) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      (N : ℝ) * ‖_‖ ≤ (N : ℝ) * (2 * (N : ℝ) ^ 2) := by gcongr
      _ = 2 * (N : ℝ) ^ 3 := by ring
  have him2 : |(star (c n) / (‖star (c n)‖ : ℂ) * β).im| ≤ 2 * (N : ℝ) ^ 3 :=
    (abs_im_mul_unit_le (c n) β (hc n)).trans hβ_norm
  have hunit_cn : ‖c n / (‖c n‖ : ℂ)‖ = 1 := norm_cartHologram (hc n)
  rw [cartGradExact_def]
  have hsum_eq : (∑ m : Fin N,
      ((‖propagate (unnormalizedDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
        propagate (unnormalizedDftKernel N) (cartHologram c) m *
          star (unnormalizedDftKernel N m n) *
          (star (c n) / (‖star (c n)‖ : ℂ))) =
      star (c n) / (‖star (c n)‖ : ℂ) * β := by
    dsimp [β]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum_eq, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I, norm_mul,
    Complex.norm_ofNat, norm_pow, Complex.norm_natCast, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    hunit_cn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    1 / (4 * (N : ℝ) ^ 2) * (1 / ‖c n‖) *
        |(star (c n) / (‖star (c n)‖ : ℂ) * β).im|
        ≤ 1 / (4 * (N : ℝ) ^ 2) * (1 / ‖c n‖) * (2 * (N : ℝ) ^ 3) := by gcongr
    _ = (N : ℝ) / (2 * ‖c n‖) := by field_simp [hN.ne', hcn.ne']; ring

end TheoremTwo

/-! ### Algorithm 1: FFT-Based WFCF Implementation -/

section AlgorithmOne

/-- FFT-based Wirtinger gradient in Algorithm 1, written for the normalized
DFT propagation `unitaryDftKernel N`:
- $\mathsf{tmp1} = \mathrm{unitaryDFT}(\boldsymbol{h}(\boldsymbol{c}))$,
- $\mathsf{tmp2}_m = (|\mathsf{tmp1}_m|^2 - |i_m|^2) \, \mathsf{tmp1}_m$,
- $\mathsf{tmp3}_n = (\mathrm{unitaryDFT}^{-1}(\mathsf{tmp2}))_n \,
  \frac{\bar{c}_n}{\|\bar{c}_n\|}$,
- gradient $= \frac{i}{4 N^2 \|c_n\|} \frac{c_n}{\|c_n\|} \mathrm{Im}(\mathsf{tmp3}_n)$. -/
noncomputable def wfcfFftGrad {N : ℕ} [NeZero N] (i : Fin N → ℂ) (c : Fin N → ℂ)
    (n : Fin N) : ℂ :=
  let tmp1 : ZMod N → ℂ := fun m ↦
    (Real.sqrt N : ℂ)⁻¹ * ZMod.dft (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) m
  let tmp2 : ZMod N → ℂ := fun m ↦
    ((‖tmp1 m‖ ^ 2 - ‖i ((finEquivZMod N).symm m)‖ ^ 2 : ℝ) : ℂ) * tmp1 m
  let tmp3 : ℂ :=
    (Real.sqrt N : ℂ) * ZMod.dft.symm tmp2 (n : ZMod N) * (star (c n) / (‖star (c n)‖ : ℂ))
  (Complex.I / (4 * (N : ℂ) ^ 2)) * (1 / (‖c n‖ : ℂ)) * (c n / (‖c n‖ : ℂ)) * (tmp3.im : ℂ)

/-- One FFT-based WFCF update step from Algorithm 1. -/
noncomputable def wfcfFftStep {N : ℕ} [NeZero N] (i : Fin N → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  c n - (α : ℂ) * wfcfFftGrad i c n

/-- Algorithm 1 (`wfcfFftGrad`) agrees identically with the exact Wirtinger gradient
`cartGradExact (unitaryDftKernel N)`. -/
theorem wfcfFftGrad_eq_cartGradExact {N : ℕ} [NeZero N] (i : Fin N → ℂ)
    (c : Fin N → ℂ) (n : Fin N) :
    wfcfFftGrad i c n = cartGradExact (unitaryDftKernel N) i c n := by
  rw [wfcfFftGrad, cartGradExact_def]
  congr 2
  rw [ZMod.invDFT_apply]
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have htmp1 : ∀ m : Fin N,
      (Real.sqrt N : ℂ)⁻¹ *
          ZMod.dft (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) (m : ZMod N) =
        propagate (unitaryDftKernel N) (cartHologram c) m := fun m ↦
    (propagate_unitaryDft_eq_dft (cartHologram c) m).symm
  have hcoeff : ∀ k : ZMod N,
      (Real.sqrt N : ℂ) * (N : ℂ)⁻¹ * ZMod.stdAddChar (k * (n : ZMod N)) =
        star ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-((n : ZMod N) * k))) := by
    intro k
    have hs : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hratio : (Real.sqrt N : ℂ) * (N : ℂ)⁻¹ = (Real.sqrt N : ℂ)⁻¹ := by
      rw [← hs]
      field_simp [hsqrt]
    have hstar_char : star (ZMod.stdAddChar (-((n : ZMod N) * k))) =
        ZMod.stdAddChar (k * (n : ZMod N)) := by
      rw [mul_comm (n : ZMod N) k, star_stdAddChar_neg]
    have hsr : star (Real.sqrt N : ℂ) = (Real.sqrt N : ℂ) := Complex.conj_ofReal _
    rw [star_mul', star_inv₀, hsr, hstar_char, hratio, mul_comm]
  have hsum : (Real.sqrt N : ℂ) *
      ((N : ℂ)⁻¹ •
        ∑ k : ZMod N, ZMod.stdAddChar (k * (n : ZMod N)) •
          (((‖(Real.sqrt N : ℂ)⁻¹ *
                ZMod.dft (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) k‖ ^ 2 -
              ‖i ((finEquivZMod N).symm k)‖ ^ 2 : ℝ) : ℂ) *
            ((Real.sqrt N : ℂ)⁻¹ *
              ZMod.dft (fun t ↦ cartHologram c ((finEquivZMod N).symm t)) k))) *
      (star (c n) / (‖star (c n)‖ : ℂ)) =
      ∑ m : Fin N,
        ((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
          propagate (unitaryDftKernel N) (cartHologram c) m *
            star (unitaryDftKernel N m n) *
              (star (c n) / (‖star (c n)‖ : ℂ)) := by
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (finEquivZMod N).symm _ _ fun k ↦ ?_
    set m := (finEquivZMod N).symm k
    have hm : (m : ZMod N) = k := (finEquivZMod N).apply_symm_apply k
    rw [← hm, htmp1 m]
    have hc_m := hcoeff (m : ZMod N)
    rw [← unitaryDftKernel_apply N m n] at hc_m
    calc
      (Real.sqrt N : ℂ) *
          ((N : ℂ)⁻¹ *
            (ZMod.stdAddChar ((m : ZMod N) * (n : ZMod N)) *
              (((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
                propagate (unitaryDftKernel N) (cartHologram c) m))) *
          (star (c n) / (‖star (c n)‖ : ℂ))
          = ((Real.sqrt N : ℂ) * (N : ℂ)⁻¹ * ZMod.stdAddChar ((m : ZMod N) * (n : ZMod N))) *
              (((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
                propagate (unitaryDftKernel N) (cartHologram c) m) *
              (star (c n) / (‖star (c n)‖ : ℂ)) := by ring
      _ = star (unitaryDftKernel N m n) *
            (((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
              propagate (unitaryDftKernel N) (cartHologram c) m) *
            (star (c n) / (‖star (c n)‖ : ℂ)) := by rw [hc_m]
      _ = ((‖propagate (unitaryDftKernel N) (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
            propagate (unitaryDftKernel N) (cartHologram c) m *
              star (unitaryDftKernel N m n) * (star (c n) / (‖star (c n)‖ : ℂ)) := by ring
  rw [hsum]

/-- Algorithm 1 (`wfcfFftStep`) produces the exact same update as `wfcfStep` under unitary DFT
propagation. -/
theorem wfcfFftStep_eq_wfcfStep {N : ℕ} [NeZero N] (i : Fin N → ℂ) (α : ℝ)
    (c : Fin N → ℂ) (n : Fin N) :
    wfcfFftStep i α c n = wfcfStep (unitaryDftKernel N) i α c n := by
  rw [wfcfFftStep, wfcfStep_def, wfcfFftGrad_eq_cartGradExact]

end AlgorithmOne

end Papers.arxiv_2403_10560

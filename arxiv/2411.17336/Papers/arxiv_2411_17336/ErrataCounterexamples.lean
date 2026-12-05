module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2411_17336.BlockSpectra
public import Papers.arxiv_2411_17336.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Errata Counterexamples and Sharp Repairs for `arXiv:2411.17336`

This module formalizes compiling mathematical counterexamples and sharp repairs for the three
analytical discrepancies identified in Anwar, Ghosh, and O'Keeffe (`arXiv:2411.17336v1`,
compiled `main-v2.tex`):

1. **Erratum 1 (`main-v2.tex:370, 405`, `pinned_A1` and Eq. (14))**: the off-diagonal entries of
   the phase Jacobian block $M_1$ ($i \neq k$) at both the $p$-dimensional pinned and split-pinned
   equilibria are $(p : \mathbb{R}) K / N$ ($2K/N$ in 2D), rather than $K/N$. We prove the exact
   partial derivatives `pinned_phase_offdiag_deriv` and `splitPinned_phase_offdiag_deriv` and the
   $N = 2, K = 1, F = 0$ counterexamples `erratum_pinnedA1_offdiag_counterexample` and
   `erratum_eq14_offdiag_counterexample`.
2. **Erratum 2 (`main-v2.tex:418-425`, `524-529`, `568`)**: for equal clusters ($m_1 = m_2 = m$,
   $N = 2m$) and any $F \neq 0$, the quadratic factor $X^2 + p K X - F^2$ of
   `splitPinnedPhaseBlock p m K F` always has a strictly positive real root
   $\lambda_+ = \frac{-p K + \sqrt{p^2 K^2 + 4 F^2}}{2} > 0$
   (`erratum_equalSplitPinned_pos_eigenvalue`), refuting the claimed stability region $F < p K$
   for $K > 0$. The sharp repair `unequalSplitPinned_quotient_stable_iff` shows that unequal
   cluster sizes $m_1 \neq m_2$ ($\alpha = m_1 / N$) stabilize the $2 \times 2$ cluster-mean
   quotient iff $p K > 0$ and $F(p K (2\alpha - 1) - F) > 0$ (requiring $m_1 > m_2$ when $F > 0$).
3. **Erratum 3 (`main-v2.tex:450`, `553`, `570`)**: the claimed lower stability bound
   $-\frac{p K + 1}{\sqrt{2}} < F < -\frac{p K}{\sqrt{2}}$ for equal-cluster sync dots omits the
   determinant sign condition on the within-cluster coupled $(x_1, \theta)$ modes when
   $-1 < K < 0$. We exhibit the 2D $N = 4$ equilibrium $(K, F) = (-1/2, 1/(4\sqrt{2}))$ with
   $\Delta_1 = 2\pi/3$ (`erratum_syncDots_stability_counterexample`), proving both the exact
   12D directional derivative eigenvector with eigenvalue $1/4 > 0$ and the exact $2 \times 2$
   transverse block factorization, together with the sharp repair
   `syncDots_transverse_stable_iff`.

## Main declarations

- `Papers.arxiv_2411_17336.pinned_phase_offdiag_deriv`,
  `erratum_pinnedA1_offdiag_counterexample`
- `Papers.arxiv_2411_17336.splitPinned_phase_offdiag_deriv`,
  `erratum_eq14_offdiag_counterexample`
- `Papers.arxiv_2411_17336.erratum_equalSplitPinned_pos_eigenvalue`
- `Papers.arxiv_2411_17336.unequalSplitPinned_quotient_stable_iff`
- `Papers.arxiv_2411_17336.erratum_syncDots_stability_counterexample`
- `Papers.arxiv_2411_17336.syncDots_transverse_stable_iff`

## Source correspondence

- `main-v2.tex` Section IV.A.2 (lines 401–425), Section IV.A.3 (lines 439–452),
  Section IV.B.2 (lines 516–531), Section IV.B.3 (lines 542–555), and Table 2 (lines 564–574).
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix Polynomial

/-! ### Helper lemmas for quadratic polynomials and trigonometric evaluations -/

/-- Exact complex root characterization for a monic real quadratic $X^2 + b X + c$:
all complex roots have strictly negative real part iff $b > 0$ and $c > 0$. -/
private theorem real_monic_quadratic_hurwitz_iff (b c : ℝ) :
    (∀ μ : ℂ,
      ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).map
        (algebraMap ℝ ℂ)).eval μ = 0 → μ.re < 0) ↔
      0 < b ∧ 0 < c := by
  have hpoly : ∀ μ : ℂ,
      ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).map
        (algebraMap ℝ ℂ)).eval μ = μ ^ 2 + (b : ℂ) * μ + (c : ℂ) := by
    intro μ
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  simp_rw [hpoly]
  constructor
  · intro h
    by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
    · let r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
      let r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
      have hr₁_real : r₁ ^ 2 + b * r₁ + c = 0 := by
        dsimp [r₁]
        nlinarith [hsq]
      have hr₂_real : r₂ ^ 2 + b * r₂ + c = 0 := by
        dsimp [r₂]
        nlinarith [hsq]
      have hr₁_eq : (r₁ : ℂ) ^ 2 + (b : ℂ) * (r₁ : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hr₁_real
      have hr₂_eq : (r₂ : ℂ) ^ 2 + (b : ℂ) * (r₂ : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hr₂_real
      have hr₁_neg : r₁ < 0 := by simpa using h (r₁ : ℂ) hr₁_eq
      have hr₂_neg : r₂ < 0 := by simpa using h (r₂ : ℂ) hr₂_eq
      have hb_eq : b = -(r₁ + r₂) := by dsimp [r₁, r₂]; ring
      have hc_eq : c = r₁ * r₂ := by
        dsimp [r₁, r₂]
        nlinarith [hsq]
      exact ⟨by linarith, by rw [hc_eq]; exact mul_pos_of_neg_of_neg hr₁_neg hr₂_neg⟩
    · push Not at hdisc
      let μ : ℂ := ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩
      have hsq : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hμ_eq : μ ^ 2 + (b : ℂ) * μ + (c : ℂ) = 0 := by
        apply Complex.ext
        · simp only [μ, pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re]
          have hsq' : Real.sqrt (-b ^ 2 + c * 4) ^ 2 = 4 * c - b ^ 2 := by
            have heq : -b ^ 2 + c * 4 = 4 * c - b ^ 2 := by ring
            rw [heq]
            exact hsq
          ring_nf
          rw [hsq']
          ring
        · simp only [μ, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
          ring
      have hμ_re : μ.re < 0 := h μ hμ_eq
      have hb_pos : 0 < b := by
        have : -b / 2 < 0 := hμ_re
        linarith
      have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
      exact ⟨hb_pos, hc_pos⟩
  · rintro ⟨hb, hc⟩ μ hμ
    by_contra hge
    push Not at hge
    have hre : μ.re ^ 2 - μ.im ^ 2 + b * μ.re + c = 0 := by
      have h0 := congrArg Complex.re hμ
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at h0
      linarith
    have him : (2 * μ.re + b) * μ.im = 0 := by
      have h0 := congrArg Complex.im hμ
      simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at h0
      linarith
    rcases mul_eq_zero.mp him with h2 | him0
    · linarith
    · rw [him0] at hre
      nlinarith

private theorem hasDerivAt_sin_sub_const (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c - s)) (-Real.cos (c - x)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c - s) (-1) x := by
    simpa using (hasDerivAt_const x c).fun_sub (hasDerivAt_id x)
  convert hlin.sin using 1
  ring

private theorem hasDerivAt_sub_const_sin (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s - c)) (Real.cos (x - c)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s - c) 1 x := by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x c)
  convert hlin.sin using 1
  ring

/-! ### 1. Erratum 1: Off-diagonal $K/N$ vs $2K/N$ (`main-v2.tex:370, 405`) -/

/-- The purported 2D pinned-state phase Jacobian block $M_1$ printed in `pinned_A1`
(`main-v2.tex:370`), with off-diagonal entry $K/N$ instead of the true $2K/N$. -/
noncomputable def paperPinnedA1Block (N : ℕ) (K F : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  uniformCouplingMatrix N (-F - 2 * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))) (K / (N : ℝ))

theorem paperPinnedA1Block_def (N : ℕ) (K F : ℝ) :
    paperPinnedA1Block N K F =
      uniformCouplingMatrix N (-F - 2 * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))) (K / (N : ℝ)) := by
  unfold paperPinnedA1Block
  rfl

@[simp]
theorem paperPinnedA1Block_apply (N : ℕ) (K F : ℝ) (i j : Fin N) :
    paperPinnedA1Block N K F i j =
      if i = j then -F - 2 * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) else K / (N : ℝ) := by
  rw [paperPinnedA1Block_def, uniformCouplingMatrix_apply]

/-- The purported 2D split-pinned phase Jacobian block printed in Eq. (14) (`main-v2.tex:405`),
with off-diagonal entry $K/N$ instead of the true $2K/N$. -/
noncomputable def paperEq14PhaseBlock (m : ℕ) (K F : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let off : ℝ := K / ((m + m : ℕ) : ℝ)
  let diagBase : ℝ := 2 * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
  twoClusterCouplingMatrix m (-F - diagBase) (F - diagBase) off off

/-- **True off-diagonal derivative at the $p$-dimensional split-pinned equilibrium**:
differentiating $\dot{\theta}_i$ with respect to $\theta_k$ ($k \neq i$) at any split-pinned
configuration $(x_j, \theta_j) \in \{(C, 0), (C + \pi, \pi)\}$ yields $(p : \mathbb{R}) K / N$
(hence $2K/N$ in 2D and $3K/N$ in 3D), regardless of the cluster indicator `C : Fin N → Bool`. -/
theorem splitPinned_phase_offdiag_deriv {N p : ℕ} (K F : ℝ) (c : Fin p → ℝ) (C : Fin N → Bool)
    {i k : Fin N} (hki : k ≠ i) :
    let x : Fin N → Fin p → ℝ := fun j d ↦ if C j then c d else c d + Real.pi
    let θ : Fin N → ℝ := fun j ↦ if C j then 0 else Real.pi
    HasDerivAt (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ k s) i)
      ((p : ℝ) * K / (N : ℝ)) (θ k) := by
  intro x θ
  have hfn : (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ k s) i) =
      fun s : ℝ ↦
        -F * Real.sin (θ i) +
          (K / (N : ℝ)) *
            ∑ j : Fin N,
              Real.sin ((Function.update θ k s) j - θ i) *
                ∑ d : Fin p, Real.cos (x j d - x i d) := by
    ext s
    rw [normPeriodicPhaseRHS_def]
    simp only [Function.update_of_ne hki.symm]
  rw [hfn]
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦
          ∑ j : Fin N,
            Real.sin ((Function.update θ k s) j - θ i) *
              ∑ d : Fin p, Real.cos (x j d - x i d))
        (Real.cos (θ k - θ i) * ∑ d : Fin p, Real.cos (x k d - x i d)) (θ k) := by
    have hsplit : ∀ s : ℝ,
        (∑ j : Fin N,
          Real.sin ((Function.update θ k s) j - θ i) *
            ∑ d : Fin p, Real.cos (x j d - x i d)) =
          (Real.sin (s - θ i) * ∑ d : Fin p, Real.cos (x k d - x i d)) +
            ∑ j ∈ Finset.univ.erase k,
              Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d) := by
      intro s
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      rw [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [hsplit]
    have hterm := (hasDerivAt_sub_const_sin (θ i) (θ k)).mul_const
      (∑ d : Fin p, Real.cos (x k d - x i d))
    simpa using hterm.fun_add (hasDerivAt_const (θ k)
      (∑ j ∈ Finset.univ.erase k,
        Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)))
  have hfactor :
      Real.cos (θ k - θ i) * ∑ d : Fin p, Real.cos (x k d - x i d) = (p : ℝ) := by
    cases hCk : C k <;> cases hCi : C i <;>
      simp [x, θ, hCk, hCi, Real.cos_pi, Real.cos_neg]
  have htotal := (hasDerivAt_const (θ k) (-F * Real.sin (θ i))).fun_add
    (hsum.const_mul (K / (N : ℝ)))
  convert htotal using 1
  rw [hfactor]
  ring

/-- **True diagonal derivative at the $p$-dimensional split-pinned equilibrium**:
differentiating $\dot{\theta}_i$ with respect to $\theta_i$ yields
$-F - p K \frac{N-1}{N}$ on cluster `0` and $F - p K \frac{N-1}{N}$ on cluster `π`. -/
theorem splitPinned_phase_diag_deriv {N p : ℕ} (K F : ℝ) (c : Fin p → ℝ)
    (C : Fin N → Bool) (i : Fin N) :
    let x : Fin N → Fin p → ℝ := fun j d ↦ if C j then c d else c d + Real.pi
    let θ : Fin N → ℝ := fun j ↦ if C j then 0 else Real.pi
    HasDerivAt (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ i s) i)
      ((if C i then -F else F) - (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))) (θ i) := by
  intro x θ
  have hfn : (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ i s) i) =
      fun s : ℝ ↦
        -F * Real.sin s +
          (K / (N : ℝ)) *
            ∑ j ∈ Finset.univ.erase i,
              Real.sin (θ j - s) * ∑ d : Fin p, Real.cos (x j d - x i d) := by
    ext s
    rw [normPeriodicPhaseRHS_def, Function.update_self]
    congr 2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, sub_self,
      Real.sin_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hforce : HasDerivAt (fun s : ℝ ↦ -F * Real.sin s) (-F * Real.cos (θ i)) (θ i) :=
    (Real.hasDerivAt_sin (θ i)).const_mul (-F)
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦
          ∑ j ∈ Finset.univ.erase i,
            Real.sin (θ j - s) * ∑ d : Fin p, Real.cos (x j d - x i d))
        (∑ j ∈ Finset.univ.erase i,
          (-Real.cos (θ j - θ i)) * ∑ d : Fin p, Real.cos (x j d - x i d)) (θ i) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_sin_sub_const (θ j) (θ i)).mul_const _
  have hsum_val :
      (∑ j ∈ Finset.univ.erase i,
        (-Real.cos (θ j - θ i)) * ∑ d : Fin p, Real.cos (x j d - x i d)) =
      -(((N - 1 : ℕ) : ℝ) * (p : ℝ)) := by
    have hterm : ∀ j : Fin N,
        (-Real.cos (θ j - θ i)) * ∑ d : Fin p, Real.cos (x j d - x i d) = -(p : ℝ) := by
      intro j
      cases hCj : C j <;> cases hCi : C i <;>
        simp [x, θ, hCj, hCi, Real.cos_pi, Real.cos_neg]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have htotal := hforce.fun_add (hsum.const_mul (K / (N : ℝ)))
  convert htotal using 1
  rw [hsum_val]
  cases hCi : C i
  · simp [θ, hCi, Real.cos_pi]
    ring
  · simp [θ, hCi]
    ring

/-- **Counterexample for Erratum 1 (`main-v2.tex:405`, Eq. (14))**:
for $N = 2$ ($m = 1$), $K = 1$, $F = 0$ in 2D ($p = 2$), the matrix `paperEq14PhaseBlock 1 1 0` with
off-diagonal $K/N = 1/2$ has characteristic polynomial $X^2 + 2X + 3/4$ (whose evaluation at $0$ is
$3/4 \neq 0$, missing the zero eigenvalue), whereas the true Jacobian block
`splitPinnedPhaseBlock 2 1 1 0` with off-diagonal $2K/N = 1$ has characteristic polynomial
$X^2 + 2X$ and eigenvalues $0$ and $-2$ (matching Eq. (15)). -/
theorem erratum_eq14_offdiag_counterexample :
    (paperEq14PhaseBlock 1 1 0).charpoly =
      Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) ∧
    (paperEq14PhaseBlock 1 1 0).charpoly.eval 0 = (3 / 4 : ℝ) ∧
    (paperEq14PhaseBlock 1 1 0).charpoly.eval 0 ≠ 0 ∧
    (splitPinnedPhaseBlock 2 1 1 0).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X ∧
    (splitPinnedPhaseBlock 2 1 1 0).charpoly.IsRoot 0 ∧
    (splitPinnedPhaseBlock 2 1 1 0).charpoly.IsRoot (-2) := by
  have hpaper :
      (paperEq14PhaseBlock 1 1 0).charpoly =
        Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) := by
    unfold paperEq14PhaseBlock
    dsimp only
    rw [charpoly_twoClusterCouplingMatrix Nat.one_pos]
    have ha : (-0 - 2 * 1 * (((1 + 1 - 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) +
        ((1 - 1 : ℕ) : ℝ) * (1 / ((1 + 1 : ℕ) : ℝ))) = (-1 : ℝ) := by norm_num
    have hb : (0 - 2 * 1 * (((1 + 1 - 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) +
        ((1 - 1 : ℕ) : ℝ) * (1 / ((1 + 1 : ℕ) : ℝ))) = (-1 : ℝ) := by norm_num
    have hc : (1 / ((1 + 1 : ℕ) : ℝ)) * (1 / ((1 + 1 : ℕ) : ℝ)) *
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [ha, hb, hc]
    simp only [Nat.sub_self, pow_zero, mul_one, map_neg, map_one, sub_neg_eq_add]
    have hconst : (1 : ℝ[X]) - Polynomial.C (1 / 4 : ℝ) = Polynomial.C (3 / 4 : ℝ) := by
      rw [← Polynomial.C.map_one, ← map_sub]
      norm_num
    calc
      (Polynomial.X + 1) * (Polynomial.X + 1) - Polynomial.C (1 / 4 : ℝ)
        = Polynomial.X ^ 2 + 2 * Polynomial.X + ((1 : ℝ[X]) - Polynomial.C (1 / 4 : ℝ)) := by ring
      _ = Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) := by rw [hconst]
  have htrue : (splitPinnedPhaseBlock 2 1 1 0).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X := by
    rw [charpoly_splitPinnedPhaseBlock 2 Nat.one_pos 1 0]
    norm_num
    simp only [map_ofNat]
  refine ⟨hpaper, ?_, ?_, htrue, ?_, ?_⟩
  · rw [hpaper]
    simp
  · rw [hpaper]
    norm_num
  · rw [Polynomial.IsRoot.def, htrue]
    simp
  · rw [Polynomial.IsRoot.def, htrue]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    norm_num

/-- **True off-diagonal derivative at the $p$-dimensional pinned equilibrium**:
differentiating $\dot{\theta}_i$ with respect to $\theta_k$ ($k \neq i$) at any pinned
configuration $(x_j, \theta_j) = (c, 0)$ yields $(p : \mathbb{R}) K / N$ (hence $2K/N$ in 2D),
refuting the off-diagonal $K/N$ in `pinned_A1` (`main-v2.tex:370`). -/
theorem pinned_phase_offdiag_deriv {N p : ℕ} (K F : ℝ) (c : Fin p → ℝ)
    {i k : Fin N} (hki : k ≠ i) :
    let x : Fin N → Fin p → ℝ := fun _ d ↦ c d
    let θ : Fin N → ℝ := fun _ ↦ 0
    HasDerivAt (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ k s) i)
      ((p : ℝ) * K / (N : ℝ)) (θ k) := by
  simpa using splitPinned_phase_offdiag_deriv K F c (fun _ ↦ true) hki

/-- **Counterexample for `pinned_A1` (`main-v2.tex:370`)**:
for $N = 2$, $K = 1$, $F = 0$ in 2D ($p = 2$), the matrix `paperPinnedA1Block 2 1 0` with
off-diagonal $K/N = 1/2$ has characteristic polynomial $X^2 + 2X + 3/4$ (whose evaluation at $0$
is $3/4 \neq 0$, missing the zero eigenvalue $-F = 0$ as well as $-F - 2K = -2$), whereas the
true Jacobian block `pinnedPhaseBlock 2 2 1 0` with off-diagonal $2K/N = 1$ has characteristic
polynomial $X^2 + 2X$ and eigenvalues $0$ and $-2$ (matching `main-v2.tex:374`). -/
theorem erratum_pinnedA1_offdiag_counterexample :
    (paperPinnedA1Block 2 1 0).charpoly =
      Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) ∧
    (paperPinnedA1Block 2 1 0).charpoly.eval 0 = (3 / 4 : ℝ) ∧
    (paperPinnedA1Block 2 1 0).charpoly.eval 0 ≠ 0 ∧
    (paperPinnedA1Block 2 1 0).charpoly.eval (-2) ≠ 0 ∧
    (pinnedPhaseBlock 2 2 1 0).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X ∧
    (pinnedPhaseBlock 2 2 1 0).charpoly.IsRoot 0 ∧
    (pinnedPhaseBlock 2 2 1 0).charpoly.IsRoot (-2) := by
  have hpaper :
      (paperPinnedA1Block 2 1 0).charpoly =
        Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) := by
    rw [paperPinnedA1Block_def, charpoly_uniformCouplingMatrix (by decide : 0 < 2)]
    have ha :
        (-0 - 2 * 1 * (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) +
          ((2 - 1 : ℕ) : ℝ) * (1 / ((2 : ℕ) : ℝ))) = (-(1 / 2 : ℝ)) := by norm_num
    have hb :
        (-0 - 2 * 1 * (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) -
          (1 / ((2 : ℕ) : ℝ))) = (-(3 / 2 : ℝ)) := by norm_num
    rw [ha, hb]
    simp only [Nat.add_one_sub_one, pow_one, map_neg, sub_neg_eq_add]
    have h1 : (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (3 / 2 : ℝ)) = (2 : ℝ[X]) := by
      rw [← map_add]
      norm_num
      simp only [map_ofNat]
    have h2 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (3 / 2 : ℝ) =
        Polynomial.C (3 / 4 : ℝ) := by
      rw [← map_mul]
      norm_num
    calc
      (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X + Polynomial.C (3 / 2 : ℝ))
        = Polynomial.X ^ 2 +
            (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (3 / 2 : ℝ)) * Polynomial.X +
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (3 / 2 : ℝ) := by ring
      _ = Polynomial.X ^ 2 + 2 * Polynomial.X + Polynomial.C (3 / 4 : ℝ) := by rw [h1, h2]
  have htrue : (pinnedPhaseBlock 2 2 1 0).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X := by
    rw [charpoly_pinnedPhaseBlock 2 (by decide : 0 < 2) 1 0]
    norm_num
    simp only [map_ofNat]
    ring
  refine ⟨hpaper, ?_, ?_, ?_, htrue, ?_, ?_⟩
  · rw [hpaper]
    simp
  · rw [hpaper]
    norm_num
  · rw [hpaper]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_C]
    norm_num
  · rw [Polynomial.IsRoot.def, htrue]
    simp
  · rw [Polynomial.IsRoot.def, htrue]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    norm_num

/-! ### 2. Erratum 2: Instability of equal-cluster split-pinned state for $F \neq 0$ -/

/-- **Counterexample for Erratum 2 (`main-v2.tex:418-425, 524-529, 568`)**:
for EVERY $p \ge 1, m \ge 1, K \in \mathbb{R}$, and $F \neq 0$, the equal-cluster split-pinned phase
Jacobian `splitPinnedPhaseBlock p m K F` has a strictly positive real eigenvalue
$\lambda_+ = \frac{-p K + \sqrt{p^2 K^2 + 4 F^2}}{2} > 0$, directly refuting the claimed stability
condition $F < p K$ for $K > 0$ (even at $p = 2, m = 1, K = 1, F = 1$, where $0 < F < 2K$, yet
$\lambda_+ = \sqrt{2} - 1 > 0$). -/
theorem erratum_equalSplitPinned_pos_eigenvalue (p : ℕ) {m : ℕ} (hm : 0 < m)
    (K : ℝ) {F : ℝ} (hF : F ≠ 0) :
    let lamPlus : ℝ := (-(p : ℝ) * K + Real.sqrt (((p : ℝ) * K) ^ 2 + 4 * F ^ 2)) / 2
    0 < lamPlus ∧
      (splitPinnedPhaseBlock p m K F).charpoly.IsRoot lamPlus ∧
      Module.End.HasEigenvalue (splitPinnedPhaseBlock p m K F).toLin' lamPlus := by
  intro lamPlus
  have hrad_nonneg : 0 ≤ ((p : ℝ) * K) ^ 2 + 4 * F ^ 2 := by positivity
  have hsq : Real.sqrt (((p : ℝ) * K) ^ 2 + 4 * F ^ 2) ^ 2 = ((p : ℝ) * K) ^ 2 + 4 * F ^ 2 :=
    Real.sq_sqrt hrad_nonneg
  have hF2_pos : 0 < 4 * F ^ 2 := by positivity
  have hsqrt_gt : |(p : ℝ) * K| < Real.sqrt (((p : ℝ) * K) ^ 2 + 4 * F ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hlam_pos : 0 < lamPlus := by
    have hle : (p : ℝ) * K ≤ |(p : ℝ) * K| := le_abs_self _
    dsimp [lamPlus]
    linarith
  have hquad_zero : lamPlus ^ 2 + (p : ℝ) * K * lamPlus - F ^ 2 = 0 := by
    dsimp [lamPlus]
    nlinarith [hsq]
  have hroot : (splitPinnedPhaseBlock p m K F).charpoly.IsRoot lamPlus := by
    rw [Polynomial.IsRoot.def, charpoly_splitPinnedPhaseBlock p hm K F]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hquad_zero, zero_mul, zero_mul]
  have heig : Module.End.HasEigenvalue (splitPinnedPhaseBlock p m K F).toLin' lamPlus := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  exact ⟨hlam_pos, hroot, heig⟩

/-- Concrete 2D witness ($p = 2, m = 1, N = 2, K = 1, F = 1$) for Erratum 2: the configuration
satisfies $0 < F < 2K$ and `IsPeriodicEquilibrium 1 1 x θ`, yet `splitPinnedPhaseBlock 2 1 1 1`
has characteristic polynomial $X^2 + 2X - 1$ and positive eigenvalue $\sqrt{2} - 1 > 0$. -/
theorem erratum_equalSplitPinned_witness_2D :
    let x : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 0 else Real.pi
    let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else Real.pi
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 * (1 : ℝ) ∧ IsPeriodicEquilibrium 1 1 x θ ∧
      (splitPinnedPhaseBlock 2 1 1 1).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X - 1 ∧
      0 < (-1 + Real.sqrt 2 : ℝ) ∧
      (splitPinnedPhaseBlock 2 1 1 1).charpoly.IsRoot (-1 + Real.sqrt 2) ∧
      Module.End.HasEigenvalue (splitPinnedPhaseBlock 2 1 1 1).toLin' (-1 + Real.sqrt 2) := by
  intro x θ
  have heq : IsPeriodicEquilibrium 1 1 x θ := by
    rw [isPeriodicEquilibrium_iff]
    constructor
    · intro i d
      rw [normPeriodicSpatialRHS_def]
      fin_cases i <;> simp [x, θ, Fin.sum_univ_two, Real.sin_pi]
    · intro i
      rw [normPeriodicPhaseRHS_def]
      fin_cases i <;> simp [x, θ, Fin.sum_univ_two, Real.sin_pi]
  have hchar : (splitPinnedPhaseBlock 2 1 1 1).charpoly =
      Polynomial.X ^ 2 + 2 * Polynomial.X - 1 := by
    rw [charpoly_splitPinnedPhaseBlock 2 Nat.one_pos 1 1]
    norm_num
    simp only [map_ofNat]
  have hroot_pos : 0 < (-1 + Real.sqrt 2 : ℝ) := by
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hroot : (splitPinnedPhaseBlock 2 1 1 1).charpoly.IsRoot (-1 + Real.sqrt 2) := by
    rw [Polynomial.IsRoot.def, hchar]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have heig : Module.End.HasEigenvalue (splitPinnedPhaseBlock 2 1 1 1).toLin'
      (-1 + Real.sqrt 2) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  exact ⟨one_pos, by norm_num, heq, hchar, hroot_pos, hroot, heig⟩

/-- $2 \times 2$ cluster-mean phase Jacobian matrix at a split-pinned configuration with cluster-0
fraction $\alpha = m_1 / N \in [0, 1]$. -/
noncomputable def unequalSplitPinnedQuotient (p : ℕ) (K F α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-F - (p : ℝ) * K * (1 - α), (p : ℝ) * K * (1 - α);
     (p : ℝ) * K * α, F - (p : ℝ) * K * α]

/-- Exact $(m_1 + m_2) \times (m_1 + m_2)$ phase Jacobian block at an unequal split-pinned state
with cluster sizes $m_1, m_2$ ($N = m_1 + m_2$). -/
noncomputable def unequalSplitPinnedPhaseBlock (p m₁ m₂ : ℕ) (K F : ℝ) :
    Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ :=
  let off : ℝ := (p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)
  let diagBase : ℝ := (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))
  Matrix.fromBlocks
    (uniformCouplingMatrix m₁ (-F - diagBase) off)
    (off • Matrix.allOnes (Fin m₁) (Fin m₂) ℝ)
    (off • Matrix.allOnes (Fin m₂) (Fin m₁) ℝ)
    (uniformCouplingMatrix m₂ (F - diagBase) off)

/-- Characteristic polynomial of `unequalSplitPinnedQuotient p K F α`:
$\lambda^2 + p K \lambda + F(p K (2\alpha - 1) - F)$. -/
theorem charpoly_unequalSplitPinnedQuotient (p : ℕ) (K F α : ℝ) :
    (unequalSplitPinnedQuotient p K F α).charpoly =
      Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X +
        Polynomial.C (F * ((p : ℝ) * K * (2 * α - 1) - F)) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (unequalSplitPinnedQuotient p K F α).trace = -((p : ℝ) * K) := by
    simp only [unequalSplitPinnedQuotient, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet :
      (unequalSplitPinnedQuotient p K F α).det = F * ((p : ℝ) * K * (2 * α - 1) - F) := by
    rw [Matrix.det_fin_two]
    simp only [unequalSplitPinnedQuotient, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [htr, hdet, map_neg]
  ring

/-- Exact characteristic polynomial of the unequal-cluster $(m_1 + m_2) \times (m_1 + m_2)$
split-pinned phase Jacobian (`m₁, m₂ > 0`). -/
theorem charpoly_unequalSplitPinnedPhaseBlock (p : ℕ) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (K F : ℝ) :
    let α : ℝ := (m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)
    (unequalSplitPinnedPhaseBlock p m₁ m₂ K F).charpoly =
      (unequalSplitPinnedQuotient p K F α).charpoly *
        (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m₁ - 1) *
        (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m₂ - 1) := by
  intro α
  let _ : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp hm₁
  let _ : Nonempty (Fin m₂) := Fin.pos_iff_nonempty.mp hm₂
  have hN_ne : ((m₁ + m₂ : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁.ne'
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₂.ne'
  let off : ℝ := (p : ℝ) * K / ((k₁ + 1 + (k₂ + 1) : ℕ) : ℝ)
  let diagBase : ℝ :=
    (p : ℝ) * K * (((k₁ + 1 + (k₂ + 1) - 1 : ℕ) : ℝ) / ((k₁ + 1 + (k₂ + 1) : ℕ) : ℝ))
  let a₁ : ℝ := -F - diagBase
  let a₂ : ℝ := F - diagBase
  unfold unequalSplitPinnedPhaseBlock
  dsimp only
  have hblock :=
    Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes
      (isSymm_uniformCouplingMatrix (k₁ + 1) a₁ off)
      (isSymm_uniformCouplingMatrix (k₂ + 1) a₂ off)
      (hasConstRowSum_uniformCouplingMatrix hm₁ a₁ off)
      (hasConstRowSum_uniformCouplingMatrix hm₂ a₂ off)
      off off
      (charpoly_uniformCouplingMatrix hm₁ a₁ off)
      (charpoly_uniformCouplingMatrix hm₂ a₂ off)
  simp only [Fintype.card_fin] at hblock
  change
    (Matrix.fromBlocks (uniformCouplingMatrix (k₁ + 1) a₁ off)
        (off • Matrix.allOnes (Fin (k₁ + 1)) (Fin (k₂ + 1)) ℝ)
        (off • Matrix.allOnes (Fin (k₂ + 1)) (Fin (k₁ + 1)) ℝ)
        (uniformCouplingMatrix (k₂ + 1) a₂ off)).charpoly = _
  rw [hblock, charpoly_unequalSplitPinnedQuotient]
  have hdiagBase :
      diagBase = (p : ℝ) * K * (((k₁ + 1 + k₂ : ℕ) : ℝ) / ((k₁ + 1 + (k₂ + 1) : ℕ) : ℝ)) := by
    dsimp [diagBase]
  have hr1 : a₁ + ((k₁ + 1 - 1 : ℕ) : ℝ) * off = -F - (p : ℝ) * K * (1 - α) := by
    dsimp [a₁, off, α]
    rw [hdiagBase]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  have hr2 : a₂ + ((k₂ + 1 - 1 : ℕ) : ℝ) * off = F - (p : ℝ) * K * α := by
    dsimp [a₂, off, α]
    rw [hdiagBase]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  have hd1 : a₁ - off = -(F + (p : ℝ) * K) := by
    dsimp [a₁, off]
    rw [hdiagBase]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  have hd2 : a₂ - off = F - (p : ℝ) * K := by
    dsimp [a₂, off]
    rw [hdiagBase]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  have hc : off * off * ((k₁ + 1 : ℕ) : ℝ) * ((k₂ + 1 : ℕ) : ℝ) =
      ((p : ℝ) * K) ^ 2 * α * (1 - α) := by
    dsimp [off, α]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  rw [hr1, hr2, hd1, hd2, hc]
  have hsum_r : (-F - (p : ℝ) * K * (1 - α)) + (F - (p : ℝ) * K * α) = -((p : ℝ) * K) := by ring
  have hprod_r :
      (-F - (p : ℝ) * K * (1 - α)) * (F - (p : ℝ) * K * α) -
        ((p : ℝ) * K) ^ 2 * α * (1 - α) =
      F * ((p : ℝ) * K * (2 * α - 1) - F) := by ring
  have hquad :
      (Polynomial.X - Polynomial.C (-F - (p : ℝ) * K * (1 - α))) *
          (Polynomial.X - Polynomial.C (F - (p : ℝ) * K * α)) -
        Polynomial.C (((p : ℝ) * K) ^ 2 * α * (1 - α)) =
      Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X +
        Polynomial.C (F * ((p : ℝ) * K * (2 * α - 1) - F)) := by
    calc
      (Polynomial.X - Polynomial.C (-F - (p : ℝ) * K * (1 - α))) *
          (Polynomial.X - Polynomial.C (F - (p : ℝ) * K * α)) -
        Polynomial.C (((p : ℝ) * K) ^ 2 * α * (1 - α))
          = Polynomial.X ^ 2 -
              Polynomial.C ((-F - (p : ℝ) * K * (1 - α)) + (F - (p : ℝ) * K * α)) * Polynomial.X +
              Polynomial.C ((-F - (p : ℝ) * K * (1 - α)) * (F - (p : ℝ) * K * α) -
                ((p : ℝ) * K) ^ 2 * α * (1 - α)) := by
            simp only [map_sub, map_mul, map_add, map_neg, map_one, map_pow]
            ring
      _ = Polynomial.X ^ 2 - Polynomial.C (-((p : ℝ) * K)) * Polynomial.X +
            Polynomial.C (F * ((p : ℝ) * K * (2 * α - 1) - F)) := by rw [hsum_r, hprod_r]
      _ = Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X +
            Polynomial.C (F * ((p : ℝ) * K * (2 * α - 1) - F)) := by
            simp only [map_neg]
            ring
  rw [hquad]
  simp only [map_neg, sub_neg_eq_add]

/-- **Sharp repair for Erratum 2**: the $2 \times 2$ cluster-mean phase quotient
`unequalSplitPinnedQuotient p K F α` has all eigenvalues with strictly negative real part iff
$p K > 0$ and $F(p K (2\alpha - 1) - F) > 0$ (which for $F > 0, K > 0, p \ge 1$ holds iff
$F < p K (2\alpha - 1)$, requiring $\alpha > 1/2$, i.e., $m_1 > m_2$). -/
theorem unequalSplitPinned_quotient_stable_iff (p : ℕ) (K F α : ℝ) :
    (∀ μ : ℂ,
      ((unequalSplitPinnedQuotient p K F α).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 →
        μ.re < 0) ↔
      0 < (p : ℝ) * K ∧ 0 < F * ((p : ℝ) * K * (2 * α - 1) - F) := by
  rw [charpoly_unequalSplitPinnedQuotient]
  exact real_monic_quadratic_hurwitz_iff ((p : ℝ) * K) (F * ((p : ℝ) * K * (2 * α - 1) - F))

/-- Specialized sharp repair for $F > 0, p \ge 1, K > 0$: stability of the unequal split-pinned
cluster-mean quotient holds iff $F < p K (2\alpha - 1)$ (so equal clusters $\alpha = 1/2$ are
never stable). -/
theorem unequalSplitPinned_quotient_stable_of_pos {p : ℕ} (hp : 0 < p) {K F : ℝ}
    (hK : 0 < K) (hF : 0 < F) (α : ℝ) :
    (∀ μ : ℂ,
      ((unequalSplitPinnedQuotient p K F α).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 →
        μ.re < 0) ↔
      F < (p : ℝ) * K * (2 * α - 1) := by
  have hpK : 0 < (p : ℝ) * K := mul_pos (Nat.cast_pos.mpr hp) hK
  rw [unequalSplitPinned_quotient_stable_iff, and_iff_right hpK,
    mul_pos_iff_of_pos_left hF, sub_pos]

/-! ### 3. Erratum 3: Sync-dots lower stability bound for $-1 < K < 0$ -/

/-- The $2 \times 2$ coupled within-cluster (transverse) Jacobian block at the $p$-dimensional
equal-cluster sync-dots equilibrium with $\cos \Delta_1 = -(p - 1) - \frac{\sqrt{2} F}{K}$
and $\sin \Delta_1 = s$. -/
noncomputable def syncDotsTransverseBlock (p : ℕ) (K F s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 / 2 : ℝ), s / 2; K * s / 2, -F / Real.sqrt 2 - (p : ℝ) * K / 2]

theorem syncDotsTransverseBlock_def (p : ℕ) (K F s : ℝ) :
    syncDotsTransverseBlock p K F s =
      !![-(1 / 2 : ℝ), s / 2; K * s / 2, -F / Real.sqrt 2 - (p : ℝ) * K / 2] := by
  unfold syncDotsTransverseBlock
  rfl

/-- Exact characteristic polynomial of `syncDotsTransverseBlock p K F s` when
$s^2 = 1 - (-(p - 1) - \frac{\sqrt{2} F}{K})^2$ ($K \neq 0$):
$\lambda^2 + \frac{\sqrt{2} F + p K + 1}{2} \lambda +
\frac{(\sqrt{2} F + p K)(\sqrt{2} F + (p - 1) K)}{4 K}$. -/
theorem charpoly_syncDotsTransverseBlock (p : ℕ) {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-((p : ℝ) - 1) - Real.sqrt 2 * F / K) ^ 2) :
    (syncDotsTransverseBlock p K F s).charpoly =
      Polynomial.X ^ 2 +
        Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K + 1) / 2) * Polynomial.X +
        Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K) *
          (Real.sqrt 2 * F + ((p : ℝ) - 1) * K) / (4 * K)) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Matrix.charpoly_fin_two]
  have htr :
      (syncDotsTransverseBlock p K F s).trace = -((Real.sqrt 2 * F + (p : ℝ) * K + 1) / 2) := by
    simp only [syncDotsTransverseBlock, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsqrt2_ne]
    ring_nf
    rw [hsq2]
    ring
  have hdet :
      (syncDotsTransverseBlock p K F s).det =
        (Real.sqrt 2 * F + (p : ℝ) * K) * (Real.sqrt 2 * F + ((p : ℝ) - 1) * K) / (4 * K) := by
    rw [Matrix.det_fin_two]
    simp only [syncDotsTransverseBlock, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hraw :
        -(1 / 2 : ℝ) * (-F / Real.sqrt 2 - (p : ℝ) * K / 2) - s / 2 * (K * s / 2) =
          F / (2 * Real.sqrt 2) + (p : ℝ) * K / 4 - K / 4 * s ^ 2 := by ring
    rw [hraw, hs]
    field_simp [hK, hsqrt2_ne]
    ring_nf
    rw [hsq2]
    ring
  rw [htr, hdet, map_neg]
  ring

/-- **Sharp repair for Erratum 3**: for $K < 0$ and $p \ge 1$, the within-cluster transverse
quadratic factor of the equal-cluster sync-dots Jacobian has both complex roots in the open left
half-plane iff
$\max(-(p K + 1)/\sqrt{2}, -(p - 1) K/\sqrt{2}) < F < -p K/\sqrt{2}$.
When $-1 < K < 0$, the lower bound $-\frac{(p-1)K}{\sqrt{2}}$ exceeds Eqs. (19), (32), and
Table 2's claimed $-\frac{p K + 1}{\sqrt{2}}$. -/
theorem syncDots_transverse_stable_iff {p : ℕ} {K F : ℝ} (hK : K < 0) :
    (∀ μ : ℂ,
      ((Polynomial.X ^ 2 +
          Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K + 1) / 2) * Polynomial.X +
          Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K) *
            (Real.sqrt 2 * F + ((p : ℝ) - 1) * K) / (4 * K))).map
          (algebraMap ℝ ℂ)).eval μ = 0 → μ.re < 0) ↔
      max (-((p : ℝ) * K + 1) / Real.sqrt 2) (-(((p : ℝ) - 1) * K) / Real.sqrt 2) < F ∧
        F < -((p : ℝ) * K) / Real.sqrt 2 := by
  rw [real_monic_quadratic_hurwitz_iff]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h4K_neg : 4 * K < 0 := by linarith
  have hb :
      0 < (Real.sqrt 2 * F + (p : ℝ) * K + 1) / 2 ↔
        -((p : ℝ) * K + 1) / Real.sqrt 2 < F := by
    rw [div_pos_iff_of_pos_right (by norm_num)]
    constructor <;> intro h
    · rw [div_lt_iff₀ hsqrt2_pos]
      linarith
    · rw [div_lt_iff₀ hsqrt2_pos] at h
      linarith
  have hdiv4K : ∀ x : ℝ, 0 < x / (4 * K) ↔ x < 0 := by
    intro x
    rw [div_pos_iff]
    exact ⟨fun hx ↦ hx.elim (fun ⟨_, hpos⟩ ↦ absurd hpos (by linarith)) And.left,
      fun hx ↦ Or.inr ⟨hx, h4K_neg⟩⟩
  have hdiff : ((p : ℝ) - 1) * K = (p : ℝ) * K - K := by ring
  have hc :
      0 < (Real.sqrt 2 * F + (p : ℝ) * K) * (Real.sqrt 2 * F + ((p : ℝ) - 1) * K) / (4 * K) ↔
        -(((p : ℝ) - 1) * K) / Real.sqrt 2 < F ∧ F < -((p : ℝ) * K) / Real.sqrt 2 := by
    rw [hdiv4K, mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd hK (by linarith)
      · constructor
        · rw [div_lt_iff₀ hsqrt2_pos]; linarith
        · rw [lt_div_iff₀ hsqrt2_pos]; linarith
    · rintro ⟨hlo, hhi⟩
      rw [div_lt_iff₀ hsqrt2_pos] at hlo
      rw [lt_div_iff₀ hsqrt2_pos] at hhi
      right
      exact ⟨by linarith, by linarith⟩
  rw [hb, hc, max_lt_iff]
  tauto

/-- **Counterexample for Erratum 3 (`main-v2.tex:450, 553, 570`)**:
at $p = 2, m = 2$ ($N = 4$), $K = -1/2$, $F = 1/(4\sqrt{2})$, we have $K < 0$ and
$-K\sqrt{2} - 1/\sqrt{2} = 0 < F < 1/(2\sqrt{2}) = -K\sqrt{2}$ (strictly inside Eq. (19)), and the
equal-cluster configuration with $\Delta_1 = 2\pi/3, \Delta_2 = 0$ satisfies
`IsPeriodicEquilibrium K F x θ`, yet:
1. the $2 \times 2$ transverse block `syncDotsTransverseBlock 2 (-1/2) (1/(4*√2)) (√3/2)` has
   characteristic polynomial $X^2 + \frac{1}{8} X - \frac{3}{32} =
   (X - \frac{1}{4})(X + \frac{3}{8})$ and eigenvalue $\lambda = 1/4 > 0$; and
2. the explicit 12D within-cluster perturbation `(dx, dθ)` is a nonzero eigenvector of the full
   12D nonlinear vector field's derivative at `(x, θ)` with eigenvalue $1/4 > 0$. -/
theorem erratum_syncDots_stability_counterexample :
    let K : ℝ := -(1 / 2)
    let F : ℝ := 1 / (4 * Real.sqrt 2)
    let Δ : ℝ := 2 * Real.pi / 3
    let x : Fin 4 → Fin 2 → ℝ := fun i d ↦
      if i.val < 2 then 0 else if d = 0 then Δ else 0
    let θ : Fin 4 → ℝ := fun i ↦ if i.val < 2 then -(Real.pi / 4) else Real.pi / 4
    let dx : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 0], ![0, 0]]
    let dθ : Fin 4 → ℝ := ![Real.sqrt 3, -Real.sqrt 3, 0, 0]
    K < 0 ∧
      (-K * Real.sqrt 2 - 1 / Real.sqrt 2 < F ∧ F < -K * Real.sqrt 2) ∧
      Real.cos Δ = -1 - Real.sqrt 2 * F / K ∧
      IsPeriodicEquilibrium K F x θ ∧
      (syncDotsTransverseBlock 2 K F (Real.sin Δ)).charpoly =
        (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
          (Polynomial.X + Polynomial.C (3 / 8 : ℝ)) ∧
      (syncDotsTransverseBlock 2 K F (Real.sin Δ)).charpoly.IsRoot (1 / 4 : ℝ) ∧
      Module.End.HasEigenvalue (syncDotsTransverseBlock 2 K F (Real.sin Δ)).toLin' (1 / 4 : ℝ) ∧
      (∀ i d, HasDerivAt
        (fun t : ℝ ↦
          normPeriodicSpatialRHS (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i d)
        ((1 / 4 : ℝ) * dx i d) 0) ∧
      (∀ i, HasDerivAt
        (fun t : ℝ ↦
          normPeriodicPhaseRHS K F (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i)
        ((1 / 4 : ℝ) * dθ i) 0) := by
  intro K F Δ x θ dx dθ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hΔ_eq : Δ = Real.pi - Real.pi / 3 := by dsimp [Δ]; ring
  have hcosΔ : Real.cos Δ = -(1 / 2 : ℝ) := by
    rw [hΔ_eq, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsinΔ : Real.sin Δ = Real.sqrt 3 / 2 := by
    rw [hΔ_eq, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hpi2' : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
  have hpi2_add : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
  have hcosΔ_eq : Real.cos Δ = -1 - Real.sqrt 2 * F / K := by
    rw [hcosΔ]
    dsimp [K, F]
    field_simp [hsqrt2_ne]
    ring
  have hlow : -K * Real.sqrt 2 - 1 / Real.sqrt 2 = 0 := by
    dsimp [K]
    field_simp [hsqrt2_ne]
    ring_nf
    rw [hsq2]
    ring
  have hhigh : -K * Real.sqrt 2 = 1 / Real.sqrt 2 := by
    dsimp [K]
    field_simp [hsqrt2_ne]
    rw [hsq2]
  have hbounds : -K * Real.sqrt 2 - 1 / Real.sqrt 2 < F ∧ F < -K * Real.sqrt 2 := by
    rw [hlow, hhigh]
    constructor
    · dsimp [F]; positivity
    · dsimp [F]
      have hpos4 : 0 < 4 * Real.sqrt 2 := by positivity
      rw [div_lt_div_iff₀ hpos4 hsqrt2_pos]
      linarith
  have heq : IsPeriodicEquilibrium K F x θ := by
    rw [isPeriodicEquilibrium_iff]
    constructor
    · intro i d
      rw [normPeriodicSpatialRHS_def]
      fin_cases i <;> fin_cases d <;>
        simp [x, θ, Fin.sum_univ_four, hpi2_add, Real.cos_pi_div_two]
      · simp [hpi2', Real.cos_pi_div_two]
      · simp [hpi2', Real.cos_pi_div_two]
    · intro i
      rw [normPeriodicPhaseRHS_def]
      have hsin2_neg : Real.sin (-(Real.pi / 4) - Real.pi / 4) = -1 := by
        rw [hpi2', Real.sin_neg, Real.sin_pi_div_two]
      fin_cases i <;>
        simp [x, θ, K, F, Fin.sum_univ_four, Fin.sum_univ_two, hsin2_neg, hcosΔ,
          Real.sin_pi_div_four, hpi2_add, Real.sin_pi_div_two] <;>
        field_simp [hsqrt2_ne] <;>
        ring_nf
  have hchar :
      (syncDotsTransverseBlock 2 K F (Real.sin Δ)).charpoly =
        (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
          (Polynomial.X + Polynomial.C (3 / 8 : ℝ)) := by
    have hs2 :
        Real.sin Δ ^ 2 = 1 - (-((2 : ℝ) - 1) - Real.sqrt 2 * F / K) ^ 2 := by
      rw [hsinΔ]
      have hrhs : -((2 : ℝ) - 1) - Real.sqrt 2 * F / K = -(1 / 2 : ℝ) := by
        dsimp [K, F]
        field_simp [hsqrt2_ne]
        ring
      rw [hrhs, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [charpoly_syncDotsTransverseBlock 2 (by dsimp [K]; norm_num) F (Real.sin Δ) hs2]
    have hc1 : (Real.sqrt 2 * F + ((2 : ℕ) : ℝ) * K + 1) / 2 = (1 / 8 : ℝ) := by
      dsimp [K, F]
      field_simp [hsqrt2_ne]
      ring
    have hc0 :
        (Real.sqrt 2 * F + ((2 : ℕ) : ℝ) * K) *
          (Real.sqrt 2 * F + (((2 : ℕ) : ℝ) - 1) * K) / (4 * K) =
          -(3 / 32 : ℝ) := by
      dsimp [K, F]
      field_simp [hsqrt2_ne]
      ring
    rw [hc1, hc0, map_neg]
    have hcoeff1 : (Polynomial.C (1 / 8 : ℝ)) =
        Polynomial.C (3 / 8 : ℝ) - Polynomial.C (1 / 4 : ℝ) := by
      rw [← map_sub]
      norm_num
    have hcoeff0 : (Polynomial.C (3 / 32 : ℝ)) =
        Polynomial.C ((1 / 4 : ℝ) * (3 / 8 : ℝ)) := by
      norm_num
    rw [hcoeff1, hcoeff0, map_mul]
    ring
  have hroot : (syncDotsTransverseBlock 2 K F (Real.sin Δ)).charpoly.IsRoot (1 / 4 : ℝ) := by
    rw [Polynomial.IsRoot.def, hchar]
    simp
  have heig :
      Module.End.HasEigenvalue (syncDotsTransverseBlock 2 K F (Real.sin Δ)).toLin' (1 / 4 : ℝ) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hderiv_spatial : ∀ i d, HasDerivAt
      (fun t : ℝ ↦
        normPeriodicSpatialRHS (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i d)
      ((1 / 4 : ℝ) * dx i d) 0 := by
    intro i d
    have hx_lin : ∀ k e, HasDerivAt (fun t : ℝ ↦ x k e + t * dx k e) (dx k e) 0 := by
      intro k e
      simpa using HasDerivAt.const_add (x k e) (hasDerivAt_mul_const (dx k e))
    have hθ_lin : ∀ k, HasDerivAt (fun t : ℝ ↦ θ k + t * dθ k) (dθ k) 0 := by
      intro k
      simpa using HasDerivAt.const_add (θ k) (hasDerivAt_mul_const (dθ k))
    have hterm : ∀ j,
        HasDerivAt
          (fun t : ℝ ↦
            Real.sin ((x j d + t * dx j d) - (x i d + t * dx i d)) *
              Real.cos ((θ j + t * dθ j) - (θ i + t * dθ i)))
          (Real.cos (x j d - x i d) * (dx j d - dx i d) * Real.cos (θ j - θ i) +
            Real.sin (x j d - x i d) * (-Real.sin (θ j - θ i) * (dθ j - dθ i))) 0 := by
      intro j
      have hs := ((hx_lin j d).fun_sub (hx_lin i d)).sin
      have hc := ((hθ_lin j).fun_sub (hθ_lin i)).cos
      simpa [mul_assoc] using hs.fun_mul hc
    have hsum :
        HasDerivAt
          (fun t : ℝ ↦
            ((4 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin 4,
                Real.sin ((x j d + t * dx j d) - (x i d + t * dx i d)) *
                  Real.cos ((θ j + t * dθ j) - (θ i + t * dθ i)))
          (((4 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin 4,
              (Real.cos (x j d - x i d) * (dx j d - dx i d) * Real.cos (θ j - θ i) +
                Real.sin (x j d - x i d) * (-Real.sin (θ j - θ i) * (dθ j - dθ i)))) 0 :=
      (HasDerivAt.fun_sum fun j _ ↦ hterm j).const_mul _
    have hfn :
        (fun t : ℝ ↦
          normPeriodicSpatialRHS (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i d) =
        fun t : ℝ ↦
          ((4 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin 4,
              Real.sin ((x j d + t * dx j d) - (x i d + t * dx i d)) *
                Real.cos ((θ j + t * dθ j) - (θ i + t * dθ i)) := by
      ext t
      rw [normPeriodicSpatialRHS_def]
    rw [hfn]
    convert hsum using 1
    fin_cases i <;> fin_cases d <;>
      simp [x, θ, dx, dθ, Fin.sum_univ_four, hpi2_add, hpi2', hsinΔ,
        Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
      ring_nf <;>
      rw [hsq3] <;>
      ring
  have hderiv_phase : ∀ i, HasDerivAt
      (fun t : ℝ ↦
        normPeriodicPhaseRHS K F (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i)
      ((1 / 4 : ℝ) * dθ i) 0 := by
    intro i
    have hx_lin : ∀ k e, HasDerivAt (fun t : ℝ ↦ x k e + t * dx k e) (dx k e) 0 := by
      intro k e
      simpa using HasDerivAt.const_add (x k e) (hasDerivAt_mul_const (dx k e))
    have hθ_lin : ∀ k, HasDerivAt (fun t : ℝ ↦ θ k + t * dθ k) (dθ k) 0 := by
      intro k
      simpa using HasDerivAt.const_add (θ k) (hasDerivAt_mul_const (dθ k))
    have hforce :
        HasDerivAt (fun t : ℝ ↦ -F * Real.sin (θ i + t * dθ i))
          (-F * (Real.cos (θ i) * dθ i)) 0 := by
      simpa using ((hθ_lin i).sin).const_mul (-F)
    have hterm : ∀ j,
        HasDerivAt
          (fun t : ℝ ↦
            Real.sin ((θ j + t * dθ j) - (θ i + t * dθ i)) *
              ∑ d : Fin 2, Real.cos ((x j d + t * dx j d) - (x i d + t * dx i d)))
          (Real.cos (θ j - θ i) * (dθ j - dθ i) * ∑ d : Fin 2, Real.cos (x j d - x i d) +
            Real.sin (θ j - θ i) *
              ∑ d : Fin 2, (-Real.sin (x j d - x i d) * (dx j d - dx i d))) 0 := by
      intro j
      have hs := ((hθ_lin j).fun_sub (hθ_lin i)).sin
      have hc :
          HasDerivAt
            (fun t : ℝ ↦ ∑ d : Fin 2, Real.cos ((x j d + t * dx j d) - (x i d + t * dx i d)))
            (∑ d : Fin 2, (-Real.sin (x j d - x i d) * (dx j d - dx i d))) 0 := by
        refine HasDerivAt.fun_sum fun d _ ↦ ?_
        simpa using ((hx_lin j d).fun_sub (hx_lin i d)).cos
      simpa using hs.fun_mul hc
    have hsum :
        HasDerivAt
          (fun t : ℝ ↦
            -F * Real.sin (θ i + t * dθ i) +
              (K / ((4 : ℕ) : ℝ)) *
                ∑ j : Fin 4,
                  Real.sin ((θ j + t * dθ j) - (θ i + t * dθ i)) *
                    ∑ d : Fin 2, Real.cos ((x j d + t * dx j d) - (x i d + t * dx i d)))
          (-F * (Real.cos (θ i) * dθ i) +
            (K / ((4 : ℕ) : ℝ)) *
              ∑ j : Fin 4,
                (Real.cos (θ j - θ i) * (dθ j - dθ i) *
                    ∑ d : Fin 2, Real.cos (x j d - x i d) +
                  Real.sin (θ j - θ i) *
                    ∑ d : Fin 2, (-Real.sin (x j d - x i d) * (dx j d - dx i d)))) 0 :=
      hforce.fun_add ((HasDerivAt.fun_sum fun j _ ↦ hterm j).const_mul (K / ((4 : ℕ) : ℝ)))
    have hfn :
        (fun t : ℝ ↦
          normPeriodicPhaseRHS K F (fun k e ↦ x k e + t * dx k e) (fun k ↦ θ k + t * dθ k) i) =
        fun t : ℝ ↦
          -F * Real.sin (θ i + t * dθ i) +
            (K / ((4 : ℕ) : ℝ)) *
              ∑ j : Fin 4,
                Real.sin ((θ j + t * dθ j) - (θ i + t * dθ i)) *
                  ∑ d : Fin 2, Real.cos ((x j d + t * dx j d) - (x i d + t * dx i d)) := by
      ext t
      rw [normPeriodicPhaseRHS_def]
    rw [hfn]
    convert hsum using 1
    fin_cases i <;>
      simp [x, θ, dx, dθ, K, F, Fin.sum_univ_four, Fin.sum_univ_two, hpi2_add, hpi2',
        Real.cos_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two, hcosΔ, hsinΔ] <;>
      field_simp [hsqrt2_ne] <;>
      ring_nf
  exact ⟨by dsimp [K]; norm_num, hbounds, hcosΔ_eq, heq, hchar, hroot, heig,
    hderiv_spatial, hderiv_phase⟩

end Papers.arxiv_2411_17336

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik
   Ranjan Adhikary, Zilong Liu, "Oversampled Low Ambiguity Zone Sequences for Channel Estimation
   over Doubly Selective Channels", arXiv:2409.17707 (v1), https://arxiv.org/abs/2409.17707v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2409_17707.AmbiguityFunction

/-!
# Oversampled Ambiguity Function Matrix Representation and Projection onto $\Gamma_Z$

This module formalizes the first part of Section IV.B of Zhi Gu, Zhengchun Zhou, Pingzhi Fan,
Avik Ranjan Adhikary, and Zilong Liu, *Oversampled Low Ambiguity Zone Sequences for Channel
Estimation over Doubly Selective Channels* (`arXiv:2409.17707v1`). It covers the discretized
oversampled integrated sidelobe level (ISL) objective, periodic diagonal operators and periodic
diagonal sums, the block matrix representation of the oversampled periodic auto-ambiguity function
(O-PAAF), the alternating projection constraint sets $\Lambda$ and $\Gamma_Z$, and the closed-form
orthogonal projection onto $\Gamma_Z$ (Theorem 1).

## Main declarations

* `Papers.arxiv_2409_17707.discretizedIslOAF`, `discretizedIslOAF_nonneg`,
  `discretizedIslOAF_one_eq_islAF`: discretized oversampled ISL objective on the uniform Doppler
  grid $\mathcal{F} = \{0, \pm f_\delta, \ldots, \pm (M-1) f_\delta\}$ and its reduction to the
  traditional discrete ambiguity ISL $\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r)$ when
  $f_\delta = 1$ and $M = F_r + 1$.
* `Papers.arxiv_2409_17707.periodicDiag`, `periodicDiagSum`, `vecOuter`: $k$-th periodic diagonal
  $\mathrm{diag}(\mathbf{A}, k)$, periodic diagonal sum $\mathrm{DS}(\mathbf{A}, k)$, and rank-$1$
  outer product $\mathbf{x}\mathbf{y}^\mathrm{H}$.
* `Papers.arxiv_2409_17707.periodicDiagSum_hadamard_dopplerVec`,
  `periodicDiagSum_elemDiv_dopplerVec`, `norm_opaaf_eq_norm_periodicDiagSum_elemDiv_neg`,
  `erratum_eq23_neg_freq_counterexample`, `erratum_eq23_neg_freq_counterexample_three_quarters`:
  periodic diagonal sum identities for the O-PAAF and counterexamples to the literal
  negative-frequency branch of Equation (23).
* `Papers.arxiv_2409_17707.oaSubmatrix`, `oaSubmatrix_zero_right`, `oaSubmatrix_zero_left`,
  `oaSubmatrix_zero_zero`, `norm_opaaf_zero_eq_periodicDiagSum_oaSubmatrix`,
  `norm_opaaf_pos_eq_periodicDiagSum_oaSubmatrix`,
  `norm_opaaf_neg_eq_periodicDiagSum_oaSubmatrix`: submatrix blocks
  $\mathbf{A}_{i,j} = (\mathbf{a} \odot \mathbf{f}_i)(\mathbf{a} \oslash \mathbf{f}_j)^\mathrm{H}$
  and the three O-PAAF magnitude representation cases.
* `Papers.arxiv_2409_17707.oaVecX`, `oaVecY`, `oaBlockMatrix`, `InLambda`, `inConstrainedZone`,
  `InGammaZ`, `projBlockZeroDiag`, `projGammaZ`, `blockFrobNormSq`, `theorem_ITROX_1`,
  `theorem_ITROX_1_eq_iff`, `theorem_ITROX_1_of_inGammaZ`, `theorem_ITROX_1_oaBlockMatrix`: block
  representations $\mathbf{x}_{\mathbf{a}}$, $\mathbf{y}_{\mathbf{a}}$, $\mathbf{X}_{\mathbf{a}}$,
  constraint sets $\Lambda$ and $\Gamma_Z$, orthogonal projection onto $\Gamma_Z$, and Frobenius
  optimality and uniqueness of the projection.
* `Papers.arxiv_2409_17707.erratum_theorem1_caseIII_or_counterexample`,
  `erratum_theorem1_inLambda_proj_not_inGammaZ`: counterexamples to the literal Case III disjunction
  and arbitrary-$\Lambda$ membership claim in Theorem 1.

## Source correspondence

* Section IV.B, Equations (20)--(21) (`\label{Opt_OS_ISL}`, lines 734--745)
  and Remark 4 (lines 1026--1029): `discretizedIslOAF`, `discretizedIslOAF_nonneg`,
  `discretizedIslOAF_one_eq_islAF`.
* Section IV.B, Equations (22)--(24) (`\label{equation_DS}`, lines 748--816): `periodicDiag`,
  `periodicDiagSum`, `vecOuter`,
  `periodicDiagSum_hadamard_dopplerVec`, `periodicDiagSum_elemDiv_dopplerVec`,
  `norm_opaaf_eq_norm_periodicDiagSum_elemDiv_neg`,
  `norm_opaaf_of_neg_eq_norm_periodicDiagSum_elemDiv_abs`, `oaSubmatrix`, `oaSubmatrix_zero_right`,
  `oaSubmatrix_zero_left`, `oaSubmatrix_zero_zero`,
  `norm_opaaf_zero_eq_periodicDiagSum_oaSubmatrix`, `norm_opaaf_pos_eq_periodicDiagSum_oaSubmatrix`,
  `norm_opaaf_neg_eq_periodicDiagSum_oaSubmatrix`.
* Section IV.B, Equations (25)--(28) (`\label{equation_X_a}`, lines 819--892) and Theorem 1
  (`\label{theorem ITROX 1}`, lines 894--948): `oaVecX`, `oaVecY`, `oaBlockMatrix`,
  `oaBlockMatrix_apply_eq_vecOuter`, `InLambda`, `inConstrainedZone`, `InGammaZ`,
  `projBlockZeroDiag`, `projGammaZ`, `periodicDiag_projBlockZeroDiag_of_not_constrained`,
  `periodicDiagSum_projBlockZeroDiag_of_not_constrained`,
  `periodicDiag_projBlockZeroDiag_of_constrained`,
  `periodicDiagSum_projBlockZeroDiag_of_constrained`, `projGammaZ_of_ne_zero`,
  `projGammaZ_oaBlockMatrix_mem_gammaZ`, `zero_sum_diag_projection_pythagorean`,
  `zero_sum_diag_projection_le`, `zero_sum_diag_projection_eq_iff`,
  `sum_entry_norm_sq_eq_sum_periodicDiag`, `frob_projBlockZeroDiag_sub_le`,
  `frob_projBlockZeroDiag_sub_eq_iff`, `blockFrobNormSq`, `theorem_ITROX_1`,
  `theorem_ITROX_1_eq_iff`, `theorem_ITROX_1_of_inGammaZ`, `theorem_ITROX_1_oaBlockMatrix`.

## Formalization notes

* In Section IV.B, Equation (23) (`\label{equation_DS_OS}`, line 771), the paper writes
  $|\widetilde{AF}_{\mathbf{a}}(\tau, f)| = |\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash
  \mathbf{f})^\mathrm{H}, N - \tau)|$ for $f < 0$ where
  $\mathbf{f} = [1, \zeta_N^f, \ldots, \zeta_N^{f(N-1)}]^\mathrm{T}$. Expanding the periodic
  diagonal sum gives $\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(f))^\mathrm{H},
  N - \tau) = \widetilde{AF}_{\mathbf{a}}(\tau, -f)^*$ (`periodicDiagSum_elemDiv_dopplerVec`).
  Evaluating $\mathbf{f}$ at the signed negative frequency $f < 0$ therefore yields
  $|\widetilde{AF}_{\mathbf{a}}(\tau, -f)|$ rather than $|\widetilde{AF}_{\mathbf{a}}(\tau, f)|$
  (`erratum_eq23_neg_freq_counterexample` at $N = 3$, $\tau = 1$, $f = -1/2$;
  `erratum_eq23_neg_freq_counterexample_three_quarters` at $N = 3$, $\tau = 1$, $f = -3/4$). As
  confirmed by Case III on line 815, the steering vector must be evaluated at $-f = |f|$
  (`norm_opaaf_eq_norm_periodicDiagSum_elemDiv_neg`).
* In Section IV.B, Theorem 1, Case III (`\label{theorem ITROX 1}`, line 916), the paper writes
  "for $m \neq 0$ or $n \neq 0$, $\mathbf{Y}_{m,n} = \mathbf{X}_{m,n}$". This disjunction keeps the
  boundary blocks $\mathbf{Y}_{0,n}$ ($n \neq 0$) and $\mathbf{Y}_{m,0}$ ($m \neq 0$) unprojected,
  violating the constrained-zone zero-sum condition of $\Gamma_Z$
  (`erratum_theorem1_caseIII_or_counterexample` for $M = 2, N = 2, Z = 1, f_\delta = 0$,
  $\mathbf{a} = [1, 1]^\mathrm{T}$, where $\mathrm{DS}(\mathbf{Y}_{0,1}, 1) = 2 \neq 0$). Only
  interior blocks with $m \neq 0$ and $n \neq 0$ remain unchanged (`projGammaZ_of_ne_zero`).
* In Section IV.B, Theorem 1 (`\label{theorem ITROX 1}`, line 895), the paper states that Cases
  I--III construct the projection of an arbitrary $\mathbf{X} \in \Lambda$ onto $\Gamma_Z$. Because
  Case I preserves the $\tau = 0$ diagonal unmodified, the image `projGammaZ Z X` satisfies the
  $\tau = 0$ constraints of $\Gamma_Z$ when $\mathbf{X} = \mathbf{X}_{\mathbf{a}}$
  (`projGammaZ_oaBlockMatrix_mem_gammaZ`), but fails to lie in $\Gamma_Z$ for general
  $\mathbf{X} \in \Lambda$ (`erratum_theorem1_inLambda_proj_not_inGammaZ` at $M = 1, N = 2, Z = 0,
  f_\delta = 0$, $\mathbf{x}_0 = [1, 1]^\mathrm{T}$, $\mathbf{y}_0 = [1, -1]^\mathrm{T}$, where
  $\mathrm{DS}(\mathbf{X}_{0,0}, 0) = 0 \neq 2$).

All proofs in this module are complete and verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_17707

open scoped BigOperators Matrix

/-! ### Section IV.B: Discretized O-AF ISL Objective and Reduction at $f_\delta = 1$ -/

/-- The discretized oversampled integrated sidelobe level objective
$$\sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z f_\delta \sum_{m = -(M-1)}^{M-1}
|\widetilde{AF}_{\mathbf{a}}(\tau, m f_\delta)|^2$$
on the uniform Doppler grid $\mathcal{F} = \{0, \pm f_\delta, \ldots, \pm (M-1) f_\delta\}$. -/
noncomputable def discretizedIslOAF {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z M : ℕ)
    (f_delta : ℝ) : ℝ :=
  ∑ τ ∈ delayZone Z,
    f_delta *
      ∑ m ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        ‖opaaf a τ ((m : ℝ) * f_delta)‖ ^ 2

/-- Definitional unfolding of `discretizedIslOAF`. -/
theorem discretizedIslOAF_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z M : ℕ) (f_delta : ℝ) :
    discretizedIslOAF a Z M f_delta =
      ∑ τ ∈ delayZone Z,
        f_delta *
          ∑ m ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
            ‖opaaf a τ ((m : ℝ) * f_delta)‖ ^ 2 := by rfl

/-- Whenever the Doppler grid step satisfies $f_\delta \ge 0$, the discretized oversampled ISL
objective `discretizedIslOAF a Z M f_delta` is nonnegative. -/
theorem discretizedIslOAF_nonneg {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z M : ℕ)
    {f_delta : ℝ} (hf : 0 ≤ f_delta) :
    0 ≤ discretizedIslOAF a Z M f_delta := by
  rw [discretizedIslOAF_def]
  refine Finset.sum_nonneg fun τ _ ↦ mul_nonneg hf (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)

/-- For an integer frequency $f \in \mathbb{Z}$, evaluating $\zeta_N^{f \lfloor n \rfloor_N}$
coincides with $\zeta_N^{f n}$. -/
private theorem zetaPow_int_mul_cyclicIdx (N : ℕ) [NeZero N] (f n : ℤ) :
    zetaPow N ((f : ℝ) * (cyclicIdx N n : ℝ)) = zetaPow N ((f : ℝ) * (n : ℝ)) := by
  have hz : (((cyclicIdx N n : ℕ) : ℤ) : ZMod N) = (n : ZMod N) := by
    exact_mod_cast zmod_cast_cyclicIdx N n
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  rcases hz with ⟨c, hc⟩
  have hreal : ((cyclicIdx N n : ℕ) : ℝ) = (n : ℝ) + ((-c : ℤ) : ℝ) * (N : ℝ) := by
    exact_mod_cast (by linarith : ((cyclicIdx N n : ℕ) : ℤ) = n + (-c) * (N : ℤ))
  have hmul : (f : ℝ) * ((cyclicIdx N n : ℕ) : ℝ) =
      (f : ℝ) * (n : ℝ) + ((f * (-c) : ℤ) : ℝ) * (N : ℝ) := by rw [hreal]; push_cast; ring
  rw [hmul, zetaPow_add_int_mul_nat]

/-- Conjugate-delay symmetry of the discrete periodic auto-ambiguity function:
$AF_{\mathbf{a}}(-\tau, f) = \zeta_N^{f \tau} AF_{\mathbf{a}}(\tau, -f)^*$. -/
theorem paaf_neg_left {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ f : ℤ) :
    paaf a (-τ) f = zetaPow N ((f : ℝ) * (τ : ℝ)) * star (paaf a τ (-f)) := by
  rw [paaf_def, pcaf_def, paaf_def, pcaf_def, star_sum, Finset.mul_sum]
  rw [← (cyclicShiftEquiv N τ).sum_comp
    (fun k : Fin N ↦
      a k * star (a (cyclicIdx N ((k : ℤ) + -τ))) * zetaPow N ((f : ℝ) * (k : ℝ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cyclicShiftEquiv_apply]
  have hidx : cyclicIdx N ((cyclicIdx N ((j : ℤ) + τ) : ℤ) + -τ) = j := by
    rw [cyclicIdx_coe_add, add_neg_cancel_right, cyclicIdx_fin]
  have hzeta : zetaPow N ((f : ℝ) * (cyclicIdx N ((j : ℤ) + τ) : ℝ)) =
      zetaPow N ((f : ℝ) * (τ : ℝ)) * zetaPow N ((f : ℝ) * (j : ℝ)) := by
    rw [zetaPow_int_mul_cyclicIdx, ← zetaPow_add]; congr 1; push_cast; ring
  rw [hidx, hzeta]
  simp only [star_mul, star_star, star_zetaPow, Int.cast_neg, neg_mul, neg_neg]
  ring

/-- Magnitude reflection symmetry $|AF_{\mathbf{a}}(-\tau, f)| = |AF_{\mathbf{a}}(\tau, -f)|$ of
the discrete periodic auto-ambiguity function. -/
theorem norm_paaf_neg_left {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ f : ℤ) :
    ‖paaf a (-τ) f‖ = ‖paaf a τ (-f)‖ := by
  rw [paaf_neg_left, norm_mul, norm_zetaPow, one_mul, norm_star]

/-- Summing $g(m)$ over the symmetric integer interval $[-R, R]$ is invariant under
$m \mapsto -m$. -/
private theorem sum_Icc_neg_invariant (R : ℤ) (g : ℤ → ℝ) :
    (∑ m ∈ Finset.Icc (-R) R, g (-m)) = ∑ m ∈ Finset.Icc (-R) R, g m := by
  refine Finset.sum_bij (fun m _ ↦ -m)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ by linarith)
    (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
    (fun _ _ ↦ rfl)

/-- Partition of `delayZone Z` into positive delays $[1, Z]$ and negative delays $[-Z, -1]$. -/
private theorem sum_delayZone_eq_add {Z : ℕ} (g : ℤ → ℝ) :
    (∑ τ ∈ delayZone Z, g τ) =
      (∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g τ) +
        ∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g (-τ) := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (Z : ℤ)) (Finset.Icc (-(Z : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : delayZone Z = Finset.Icc (1 : ℤ) (Z : ℤ) ∪ Finset.Icc (-(Z : ℤ)) (-1 : ℤ) := by
    ext x; simp only [mem_delayZone_iff, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun τ _ ↦ -τ)
    (fun τ hτ ↦ by simp only [Finset.mem_Icc] at hτ ⊢; omega)
    (fun _ _ _ _ h ↦ by linarith)
    (fun τ hτ ↦ ⟨-τ, by simp only [Finset.mem_Icc] at hτ ⊢; omega, neg_neg τ⟩)
    (fun τ _ ↦ by rw [neg_neg])

/-- When the Doppler step is set to $f_\delta = 1$ with grid size $M = F_r + 1$ (so
$F_r = (M - 1) f_\delta$), the discretized oversampled ISL objective reduces to the traditional
discrete ambiguity ISL $\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r)$. -/
theorem discretizedIslOAF_one_eq_islAF {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) :
    discretizedIslOAF a Z (F_r + 1) 1 = islAF a Z F_r := by
  rw [discretizedIslOAF_def, islAF_def]
  rw [show (((F_r + 1 : ℕ) : ℤ) - 1) = (F_r : ℤ) by omega]
  have hinner : ∀ τ : ℤ,
      (1 : ℝ) * (∑ m ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖opaaf a τ ((m : ℝ) * 1)‖ ^ 2) =
        ∑ m ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a τ m‖ ^ 2 := fun τ ↦ by
    rw [one_mul]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_one, opaaf_intCast]
  simp_rw [hinner]
  rw [sum_delayZone_eq_add
    (fun τ : ℤ ↦ ∑ m ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a τ m‖ ^ 2)]
  have hneg : ∀ τ : ℤ, (∑ m ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a (-τ) m‖ ^ 2) =
      ∑ m ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a τ m‖ ^ 2 := fun τ ↦ by
    simp_rw [norm_paaf_neg_left]
    exact sum_Icc_neg_invariant (F_r : ℤ) (fun m : ℤ ↦ ‖paaf a τ m‖ ^ 2)
  simp_rw [hneg]; ring

/-! ### Section IV.B: Periodic Diagonals, Periodic Diagonal Sum, and Equations (22)--(24) -/

/-- The $k$-th periodic diagonal $\mathrm{diag}(\mathbf{A}, k)$ of an $N \times N$ complex matrix
$\mathbf{A}$, defined by
$[\mathrm{diag}(\mathbf{A}, k)]_i = [\mathbf{A}]_{i, \lfloor k + i \rfloor_N}$
for $i \in \mathrm{Fin}\,N$ and $k \in \mathbb{Z}$. -/
def periodicDiag {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : Fin N → ℂ :=
  fun i ↦ A i (cyclicIdx N (k + (i : ℤ)))

/-- Definitional unfolding of `periodicDiag`. -/
theorem periodicDiag_def {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) :
    periodicDiag A k = fun i : Fin N ↦ A i (cyclicIdx N (k + (i : ℤ))) := by rfl

/-- Componentwise evaluation of `periodicDiag`. -/
@[simp, grind =]
theorem periodicDiag_apply {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ)
    (i : Fin N) :
    periodicDiag A k i = A i (cyclicIdx N (k + (i : ℤ))) := by rfl

/-- The sum $\mathrm{DS}(\mathbf{A}, k) = \sum_{i=0}^{N-1} [\mathrm{diag}(\mathbf{A}, k)]_i$ of all
entries along the $k$-th periodic diagonal of an $N \times N$ matrix $\mathbf{A}$. -/
def periodicDiagSum {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : ℂ :=
  ∑ i : Fin N, periodicDiag A k i

/-- Definitional unfolding of `periodicDiagSum`. -/
theorem periodicDiagSum_def {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) :
    periodicDiagSum A k = ∑ i : Fin N, periodicDiag A k i := by rfl

/-- The $k$-th periodic diagonal depends only on the modular class $\lfloor k \rfloor_N$. -/
theorem periodicDiag_eq_of_cyclicIdx_eq {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) {k₁ k₂ : ℤ} (h : cyclicIdx N k₁ = cyclicIdx N k₂) :
    periodicDiag A k₁ = periodicDiag A k₂ := by
  ext i; simp only [periodicDiag_apply]
  rw [← cyclicIdx_coe_add N k₁ (i : ℤ), h, cyclicIdx_coe_add]

/-- The $k$-th periodic diagonal sum depends only on the modular class $\lfloor k \rfloor_N$. -/
theorem periodicDiagSum_eq_of_cyclicIdx_eq {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) {k₁ k₂ : ℤ} (h : cyclicIdx N k₁ = cyclicIdx N k₂) :
    periodicDiagSum A k₁ = periodicDiagSum A k₂ := by
  simp only [periodicDiagSum_def, periodicDiag_eq_of_cyclicIdx_eq A h]

/-- Rank-$1$ outer product $\mathbf{x}\mathbf{y}^\mathrm{H}$ of two complex vectors
$\mathbf{x} \in \mathbb{C}^m$ and $\mathbf{y} \in \mathbb{C}^n$, with $(i, j)$-entry
$x_i y_j^*$. -/
def vecOuter {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j ↦ x i * star (y j)

/-- Definitional unfolding of `vecOuter`. -/
theorem vecOuter_def {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) :
    vecOuter x y = fun i j ↦ x i * star (y j) := by rfl

/-- Entrywise evaluation of `vecOuter`. -/
@[simp, grind =]
theorem vecOuter_apply {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    vecOuter x y i j = x i * star (y j) := by rfl

/-- `vecOuter x y` coincides with Mathlib's outer product `Matrix.vecMulVec x (star y)`. -/
theorem vecOuter_eq_vecMulVec {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) :
    vecOuter x y = Matrix.vecMulVec x (star y) := by
  ext i j
  rfl

/-- The $\tau$-th periodic diagonal sum of the rank-$1$ matrix
$(\mathbf{a} \odot \mathbf{f}(f))\,\mathbf{a}^\mathrm{H}$ equals the oversampled periodic
auto-ambiguity function $\widetilde{AF}_{\mathbf{a}}(\tau, f)$ for every delay $\tau \in \mathbb{Z}$
and Doppler shift $f \in \mathbb{R}$. -/
theorem periodicDiagSum_hadamard_dopplerVec {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ)
    (f : ℝ) :
    periodicDiagSum (vecOuter (hadamardVec a (dopplerVec N f)) a) τ = opaaf a τ f := by
  rw [periodicDiagSum_def, opaaf_def, opcaf_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [periodicDiag_apply, vecOuter_apply, hadamardVec_apply, dopplerVec_apply]
  rw [add_comm τ (i : ℤ)]
  ring

/-- Magnitude representation $|\widetilde{AF}_{\mathbf{a}}(\tau, f)| =
|\mathrm{DS}((\mathbf{a} \odot \mathbf{f}(f))\,\mathbf{a}^\mathrm{H}, \tau)|$, valid for all
$f \in \mathbb{R}$ (and in particular for $f \ge 0$). -/
theorem norm_opaaf_eq_norm_periodicDiagSum_hadamard {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ)
    (f : ℝ) :
    ‖opaaf a τ f‖ = ‖periodicDiagSum (vecOuter (hadamardVec a (dopplerVec N f)) a) τ‖ := by
  rw [periodicDiagSum_hadamard_dopplerVec]

/-- The $(N - \tau)$-th periodic diagonal sum of the rank-$1$ matrix
$\mathbf{a}\,(\mathbf{a} \oslash \mathbf{f}(f))^\mathrm{H}$ equals the complex conjugate
$\widetilde{AF}_{\mathbf{a}}(\tau, -f)^*$ of the oversampled periodic auto-ambiguity function at the
opposite Doppler frequency $-f$. -/
theorem periodicDiagSum_elemDiv_dopplerVec {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ)
    (f : ℝ) :
    periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec N f))) ((N : ℤ) - τ) =
      star (opaaf a τ (-f)) := by
  rw [periodicDiagSum_def, opaaf_def, opcaf_def, star_sum]
  rw [← (cyclicShiftEquiv N τ).sum_comp
    (fun i : Fin N ↦ periodicDiag (vecOuter a (elemDivVec a (dopplerVec N f))) ((N : ℤ) - τ) i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cyclicShiftEquiv_apply, periodicDiag_apply, vecOuter_apply, elemDivVec_apply,
    dopplerVec_apply]
  have hidx :
      cyclicIdx N ((N : ℤ) - τ + (cyclicIdx N ((k : ℤ) + τ) : ℤ)) = k := by
    rw [cyclicIdx_add_coe]
    have hEq : (N : ℤ) - τ + ((k : ℤ) + τ) = (k : ℤ) + (N : ℤ) := by ring
    rw [hEq, cyclicIdx_add_nat, cyclicIdx_fin]
  rw [hidx]
  have hdiv :
      a k / zetaPow N (f * (k : ℝ)) = a k * zetaPow N (-(f * (k : ℝ))) := by
    rw [div_eq_mul_inv, ← zetaPow_neg]
  rw [hdiv]
  simp only [star_mul, star_star, star_zetaPow, neg_neg, neg_mul]
  ring

/-- Taking magnitudes in `periodicDiagSum_elemDiv_dopplerVec` yields
$|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(f))^\mathrm{H}, N - \tau)| =
|\widetilde{AF}_{\mathbf{a}}(\tau, -f)|$. -/
theorem norm_periodicDiagSum_elemDiv_dopplerVec {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ)
    (f : ℝ) :
    ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec N f))) ((N : ℤ) - τ)‖ =
      ‖opaaf a τ (-f)‖ := by
  rw [periodicDiagSum_elemDiv_dopplerVec, norm_star]

/-- Repaired negative-frequency magnitude representation: for any $f \in \mathbb{R}$,
$|\widetilde{AF}_{\mathbf{a}}(\tau, f)| =
|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(-f))^\mathrm{H}, N - \tau)|$. -/
theorem norm_opaaf_eq_norm_periodicDiagSum_elemDiv_neg {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    (τ : ℤ) (f : ℝ) :
    ‖opaaf a τ f‖ =
      ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec N (-f)))) ((N : ℤ) - τ)‖ := by
  rw [norm_periodicDiagSum_elemDiv_dopplerVec, neg_neg]

/-- When $f < 0$, $-f = |f|$, so $|\widetilde{AF}_{\mathbf{a}}(\tau, f)| =
|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(|f|))^\mathrm{H}, N - \tau)|$. -/
theorem norm_opaaf_of_neg_eq_norm_periodicDiagSum_elemDiv_abs {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (τ : ℤ) {f : ℝ} (hf : f < 0) :
    ‖opaaf a τ f‖ =
      ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec N |f|))) ((N : ℤ) - τ)‖ := by
  rw [abs_of_neg hf, norm_opaaf_eq_norm_periodicDiagSum_elemDiv_neg]

/-- Trigonometric expansion $\zeta_3^x = \cos(2\pi x / 3) + i \sin(2\pi x / 3)$ for $N = 3$. -/
private theorem zetaPow_three_eq (x : ℝ) :
    zetaPow 3 x =
      (Real.cos (2 * Real.pi * (x / 3)) : ℂ) +
        (Real.sin (2 * Real.pi * (x / 3)) : ℂ) * Complex.I := by
  simp only [zetaPow_def, Nat.cast_ofNat]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / ((3 : ℝ) : ℂ)) =
      ((2 * Real.pi * (x / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Closed-form evaluation of $\widetilde{AF}_{\mathbf{a}}(1, f)$ for a length-$3$ sequence. -/
private theorem opaaf_three_one (a : Fin 3 → ℂ) (f : ℝ) :
    opaaf a 1 f =
      a 0 * star (a 1) + a 1 * star (a 2) * zetaPow 3 f +
        a 2 * star (a 0) * zetaPow 3 (f * 2) := by
  have h0 : cyclicIdx 3 (((0 : Fin 3) : ℤ) + 1) = 1 := by decide
  have h1 : cyclicIdx 3 (((1 : Fin 3) : ℤ) + 1) = 2 := by decide
  have h2 : cyclicIdx 3 (((2 : Fin 3) : ℤ) + 1) = 0 := by decide
  rw [opaaf_def, opcaf_def, Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, mul_zero, zetaPow_zero,
    Nat.cast_one, mul_one, Nat.cast_ofNat]

/-- Counterexample showing that the literal negative-frequency branch of Equation (23),
$|\widetilde{AF}_{\mathbf{a}}(\tau, f)| =
|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(f))^\mathrm{H}, N - \tau)|$ for $f < 0$, fails
when $\mathbf{f}$ is evaluated at the signed negative frequency $f$ rather than $-f = |f|$:
at $N = 3$, $\tau = 1$, $f = -1/2 < 0$, the unimodular sequence $\mathbf{a} = [i, 1, 1]^\mathrm{T}$
satisfies $|\widetilde{AF}_{\mathbf{a}}(1, -1/2)| \neq
|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(-1/2))^\mathrm{H}, 3 - 1)|$. -/
theorem erratum_eq23_neg_freq_counterexample :
    let a : Fin 3 → ℂ := ![Complex.I, 1, 1]
    IsUnimodular a ∧
      (-1 / 2 : ℝ) < 0 ∧
      ‖opaaf a 1 (-1 / 2 : ℝ)‖ ≠
        ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec 3 (-1 / 2 : ℝ)))) (3 - 1)‖ := by
  dsimp only
  set a : Fin 3 → ℂ := ![Complex.I, 1, 1]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [a]
  refine ⟨ha, by norm_num, ?_⟩
  have hds := norm_periodicDiagSum_elemDiv_dopplerVec a 1 (-1 / 2 : ℝ)
  change ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec 3 (-1 / 2 : ℝ)))) (3 - 1)‖ =
    ‖opaaf a 1 (-(-1 / 2 : ℝ))‖ at hds
  rw [hds, show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num]
  intro hEq
  have hsq :
      Complex.normSq (opaaf a 1 (-1 / 2 : ℝ)) = Complex.normSq (opaaf a 1 (1 / 2 : ℝ)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hEq]
  have heval : ∀ f : ℝ,
      opaaf a 1 f = Complex.I + zetaPow 3 f - Complex.I * zetaPow 3 (f * 2) := by
    intro f; rw [opaaf_three_one]; simp [a]; ring
  have hre : ∀ f : ℝ, (opaaf a 1 f).re =
      Real.cos (2 * Real.pi * (f / 3)) + Real.sin (2 * Real.pi * (f * 2 / 3)) := by
    intro f; rw [heval f, zetaPow_three_eq, zetaPow_three_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf
  have him : ∀ f : ℝ, (opaaf a 1 f).im =
      1 + Real.sin (2 * Real.pi * (f / 3)) - Real.cos (2 * Real.pi * (f * 2 / 3)) := by
    intro f; rw [heval f, zetaPow_three_eq, zetaPow_three_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf
  have h1n : 2 * Real.pi * ((-1 / 2 : ℝ) / 3) = -(Real.pi / 3) := by ring
  have h2n : 2 * Real.pi * ((-1 / 2 : ℝ) * 2 / 3) = -(Real.pi - Real.pi / 3) := by ring
  have h1p : 2 * Real.pi * ((1 / 2 : ℝ) / 3) = Real.pi / 3 := by ring
  have h2p : 2 * Real.pi * ((1 / 2 : ℝ) * 2 / 3) = Real.pi - Real.pi / 3 := by ring
  have hre_neg : (opaaf a 1 (-1 / 2 : ℝ)).re = 1 / 2 - Real.sin (Real.pi / 3) := by
    rw [hre, h1n, h2n, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_sub]; ring
  have him_neg : (opaaf a 1 (-1 / 2 : ℝ)).im = 3 / 2 - Real.sin (Real.pi / 3) := by
    rw [him, h1n, h2n, Real.sin_neg, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hre_pos : (opaaf a 1 (1 / 2 : ℝ)).re = 1 / 2 + Real.sin (Real.pi / 3) := by
    rw [hre, h1p, h2p, Real.cos_pi_div_three, Real.sin_pi_sub]
  have him_pos : (opaaf a 1 (1 / 2 : ℝ)).im = 3 / 2 + Real.sin (Real.pi / 3) := by
    rw [him, h1p, h2p, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  rw [Complex.normSq_apply, Complex.normSq_apply, hre_neg, him_neg, hre_pos, him_pos] at hsq
  have hsin_pos : 0 < Real.sin (Real.pi / 3) := by rw [Real.sin_pi_div_three]; positivity
  linarith

/-- Second counterexample to the literal negative-frequency branch of Equation (23) using the
unimodular sequence $\mathbf{a} = [1, 1, i]^\mathrm{T}$ at $N = 3$, $\tau = 1$, $f = -3/4 < 0$:
$|\widetilde{AF}_{\mathbf{a}}(1, -3/4)| = 1$ whereas
$|\mathrm{DS}(\mathbf{a}(\mathbf{a} \oslash \mathbf{f}(-3/4))^\mathrm{H}, 3 - 1)| = \sqrt{5}$. -/
theorem erratum_eq23_neg_freq_counterexample_three_quarters :
    let a : Fin 3 → ℂ := ![1, 1, Complex.I]
    IsUnimodular a ∧
      (-3 / 4 : ℝ) < 0 ∧
      ‖opaaf a 1 (-3 / 4 : ℝ)‖ ≠
        ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec 3 (-3 / 4 : ℝ)))) (3 - 1)‖ := by
  dsimp only
  set a : Fin 3 → ℂ := ![1, 1, Complex.I]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [a]
  refine ⟨ha, by norm_num, ?_⟩
  have hds := norm_periodicDiagSum_elemDiv_dopplerVec a 1 (-3 / 4 : ℝ)
  change ‖periodicDiagSum (vecOuter a (elemDivVec a (dopplerVec 3 (-3 / 4 : ℝ)))) (3 - 1)‖ =
    ‖opaaf a 1 (-(-3 / 4 : ℝ))‖ at hds
  rw [hds, show -(-3 / 4 : ℝ) = (3 / 4 : ℝ) by norm_num]
  intro hEq
  have hsq :
      Complex.normSq (opaaf a 1 (-3 / 4 : ℝ)) = Complex.normSq (opaaf a 1 (3 / 4 : ℝ)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hEq]
  have heval : ∀ f : ℝ,
      opaaf a 1 f = 1 - Complex.I * zetaPow 3 f + Complex.I * zetaPow 3 (f * 2) := by
    intro f; rw [opaaf_three_one]; simp [a]; ring
  have h1n : 2 * Real.pi * ((-3 / 4 : ℝ) / 3) = -(Real.pi / 2) := by ring
  have h2n : 2 * Real.pi * ((-3 / 4 : ℝ) * 2 / 3) = -Real.pi := by ring
  have h1p : 2 * Real.pi * ((3 / 4 : ℝ) / 3) = Real.pi / 2 := by ring
  have h2p : 2 * Real.pi * ((3 / 4 : ℝ) * 2 / 3) = Real.pi := by ring
  have hval_neg : opaaf a 1 (-3 / 4 : ℝ) = -Complex.I := by
    rw [heval, zetaPow_three_eq, zetaPow_three_eq, h1n, h2n]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
  have hval_pos : opaaf a 1 (3 / 4 : ℝ) = 2 - Complex.I := by
    rw [heval, zetaPow_three_eq, zetaPow_three_eq, h1p, h2p]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    ring
  rw [hval_neg, hval_pos] at hsq
  revert hsq
  simp [Complex.normSq_apply]


/-- The $(i, j)$-th submatrix block
$\mathbf{A}_{i,j} = (\mathbf{a} \odot \mathbf{f}_i)(\mathbf{a} \oslash \mathbf{f}_j)^\mathrm{H}$
of the O-PAAF block matrix representation, where $\mathbf{f}_m = \mathbf{f}(m f_\delta)$. -/
noncomputable def oaSubmatrix {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) (i j : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  vecOuter
    (hadamardVec a (dopplerVec N ((i : ℝ) * f_delta)))
    (elemDivVec a (dopplerVec N ((j : ℝ) * f_delta)))

/-- Definitional unfolding of `oaSubmatrix`. -/
theorem oaSubmatrix_def {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) (i j : ℕ) :
    oaSubmatrix a f_delta i j =
      vecOuter
        (hadamardVec a (dopplerVec N ((i : ℝ) * f_delta)))
        (elemDivVec a (dopplerVec N ((j : ℝ) * f_delta))) := by
  rfl

/-- Entrywise evaluation of `oaSubmatrix`. -/
@[simp, grind =]
theorem oaSubmatrix_apply {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) (i j : ℕ) (r c : Fin N) :
    oaSubmatrix a f_delta i j r c =
      hadamardVec a (dopplerVec N ((i : ℝ) * f_delta)) r *
        star (elemDivVec a (dopplerVec N ((j : ℝ) * f_delta)) c) := by
  rfl

/-- In the first block column $j = 0$, $\mathbf{A}_{i,0} = (\mathbf{a} \odot \mathbf{f}_i)
\mathbf{a}^\mathrm{H}$. -/
theorem oaSubmatrix_zero_right {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) (i : ℕ) :
    oaSubmatrix a f_delta i 0 =
      vecOuter (hadamardVec a (dopplerVec N ((i : ℝ) * f_delta))) a := by
  ext r c
  simp [oaSubmatrix_apply, vecOuter_apply, elemDivVec_apply, dopplerVec_apply]

/-- In the first block row $i = 0$, $\mathbf{A}_{0,j} = \mathbf{a}
(\mathbf{a} \oslash \mathbf{f}_j)^\mathrm{H}$. -/
theorem oaSubmatrix_zero_left {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) (j : ℕ) :
    oaSubmatrix a f_delta 0 j =
      vecOuter a (elemDivVec a (dopplerVec N ((j : ℝ) * f_delta))) := by
  ext r c
  simp [oaSubmatrix_apply, vecOuter_apply, hadamardVec_apply, dopplerVec_apply]

/-- At $(i, j) = (0, 0)$, the submatrix block reduces to $\mathbf{A}_{0,0} =
\mathbf{a}\mathbf{a}^\mathrm{H}$. -/
theorem oaSubmatrix_zero_zero {N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ) :
    oaSubmatrix a f_delta 0 0 = vecOuter a a := by
  ext r c
  simp [oaSubmatrix_apply, vecOuter_apply, hadamardVec_apply, elemDivVec_apply, dopplerVec_apply]

/-- O-PAAF matrix representation Case I:
$|\widetilde{AF}_{\mathbf{a}}(\tau, 0)| = |\mathrm{DS}(\mathbf{A}_{0,0}, \tau)|$. -/
theorem norm_opaaf_zero_eq_periodicDiagSum_oaSubmatrix {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    (f_delta : ℝ) (τ : ℤ) :
    ‖opaaf a τ 0‖ = ‖periodicDiagSum (oaSubmatrix a f_delta 0 0) τ‖ := by
  have h := norm_opaaf_eq_norm_periodicDiagSum_hadamard a τ ((0 : ℕ) * f_delta)
  rw [Nat.cast_zero, zero_mul] at h
  rw [h, oaSubmatrix_zero_right]
  simp [zero_mul]

/-- O-PAAF matrix representation Case II:
$|\widetilde{AF}_{\mathbf{a}}(\tau, m f_\delta)| = |\mathrm{DS}(\mathbf{A}_{m,0}, \tau)|$. -/
theorem norm_opaaf_pos_eq_periodicDiagSum_oaSubmatrix {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    (f_delta : ℝ) (m : ℕ) (τ : ℤ) :
    ‖opaaf a τ ((m : ℝ) * f_delta)‖ =
      ‖periodicDiagSum (oaSubmatrix a f_delta m 0) τ‖ := by
  rw [oaSubmatrix_zero_right, ← norm_opaaf_eq_norm_periodicDiagSum_hadamard]

/-- O-PAAF matrix representation Case III:
$|\widetilde{AF}_{\mathbf{a}}(\tau, -m f_\delta)| = |\mathrm{DS}(\mathbf{A}_{0,m}, N - \tau)|$. -/
theorem norm_opaaf_neg_eq_periodicDiagSum_oaSubmatrix {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    (f_delta : ℝ) (m : ℕ) (τ : ℤ) :
    ‖opaaf a τ (-((m : ℝ) * f_delta))‖ =
      ‖periodicDiagSum (oaSubmatrix a f_delta 0 m) ((N : ℤ) - τ)‖ := by
  rw [oaSubmatrix_zero_left, norm_periodicDiagSum_elemDiv_dopplerVec]

/-! ### Section IV.B: Block Matrices, Sets $\Lambda$ and $\Gamma_Z$, and Projection -/

/-- Stacked block vector $\mathbf{x}_{\mathbf{a}} =
[\mathbf{a}; \mathbf{a} \odot \mathbf{f}_1; \ldots; \mathbf{a} \odot \mathbf{f}_{M-1}]$ of $M$
length-$N$ blocks. -/
noncomputable def oaVecX {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    Fin M → Fin N → ℂ :=
  fun m k ↦ hadamardVec a (dopplerVec N ((m : ℝ) * f_delta)) k

/-- Definitional unfolding of `oaVecX`. -/
theorem oaVecX_def {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    oaVecX M a f_delta =
      fun (m : Fin M) (k : Fin N) ↦ hadamardVec a (dopplerVec N ((m : ℝ) * f_delta)) k := by
  rfl

/-- Componentwise evaluation of `oaVecX`. -/
@[simp, grind =]
theorem oaVecX_apply {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) (m : Fin M) (k : Fin N) :
    oaVecX M a f_delta m k = a k * zetaPow N ((m : ℝ) * f_delta * (k : ℝ)) := by
  simp only [oaVecX_def, hadamardVec_apply, dopplerVec_apply]

/-- Stacked block vector $\mathbf{y}_{\mathbf{a}} =
[\mathbf{a}; \mathbf{a} \oslash \mathbf{f}_1; \ldots; \mathbf{a} \oslash \mathbf{f}_{M-1}]$ of $M$
length-$N$ blocks. -/
noncomputable def oaVecY {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    Fin M → Fin N → ℂ :=
  fun m k ↦ elemDivVec a (dopplerVec N ((m : ℝ) * f_delta)) k

/-- Definitional unfolding of `oaVecY`. -/
theorem oaVecY_def {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    oaVecY M a f_delta =
      fun (m : Fin M) (k : Fin N) ↦ elemDivVec a (dopplerVec N ((m : ℝ) * f_delta)) k := by
  rfl

/-- Componentwise evaluation of `oaVecY`. -/
@[simp, grind =]
theorem oaVecY_apply {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) (m : Fin M) (k : Fin N) :
    oaVecY M a f_delta m k = a k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ)) := by
  simp only [oaVecY_def, elemDivVec_apply, dopplerVec_apply]

/-- The $M \times M$ block matrix $\mathbf{X}_{\mathbf{a}} =
\mathbf{x}_{\mathbf{a}}\mathbf{y}_{\mathbf{a}}^\mathrm{H}$ whose $(m, n)$-th block of size
$N \times N$ is $\mathbf{A}_{m,n} = (\mathbf{a} \odot \mathbf{f}_m)
(\mathbf{a} \oslash \mathbf{f}_n)^\mathrm{H}$. -/
noncomputable def oaBlockMatrix {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ :=
  fun m n ↦ oaSubmatrix a f_delta m n

/-- Definitional unfolding of `oaBlockMatrix`. -/
theorem oaBlockMatrix_def {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) :
    oaBlockMatrix M a f_delta = fun m n : Fin M ↦ oaSubmatrix a f_delta m n := by rfl

/-- Block evaluation of `oaBlockMatrix`. -/
@[simp, grind =]
theorem oaBlockMatrix_apply {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ) (m n : Fin M) :
    oaBlockMatrix M a f_delta m n = oaSubmatrix a f_delta m n := by rfl

/-- Blockwise factorized representation $\mathbf{X}_{\mathbf{a}} =
\mathbf{x}_{\mathbf{a}}\mathbf{y}_{\mathbf{a}}^\mathrm{H}$: the $(i, j)$-entry of block $(m, n)$
equals $[\mathbf{x}_{\mathbf{a}}]_{m,i}\,[\mathbf{y}_{\mathbf{a}}]_{n,j}^*$. -/
theorem oaBlockMatrix_apply_eq_vecOuter {N : ℕ} (M : ℕ) (a : Fin N → ℂ) (f_delta : ℝ)
    (m n : Fin M) (i j : Fin N) :
    oaBlockMatrix M a f_delta m n i j =
      oaVecX M a f_delta m i * star (oaVecY M a f_delta n j) := by
  rw [oaBlockMatrix_apply, oaSubmatrix_apply, oaVecX_def, oaVecY_def]

/-- The set $\Lambda = \{\mathbf{X} \mid \mathbf{X} = \mathbf{x}\mathbf{y}^\mathrm{H}\}$ of
$M \times M$ block matrices of $N \times N$ blocks generated by outer products of unimodular block
vectors $\mathbf{x}, \mathbf{y}$ of total length $M N$. -/
def InLambda {M N : ℕ} (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ x y : Fin M → Fin N → ℂ,
    (∀ m : Fin M, IsUnimodular (x m)) ∧
    (∀ m : Fin M, IsUnimodular (y m)) ∧
    ∀ m n : Fin M, X m n = vecOuter (x m) (y n)

/-- Characterization of `InLambda`. -/
theorem inLambda_iff {M N : ℕ} (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    InLambda X ↔
      ∃ x y : Fin M → Fin N → ℂ,
        (∀ m : Fin M, IsUnimodular (x m)) ∧
        (∀ m : Fin M, IsUnimodular (y m)) ∧
        ∀ m n : Fin M, X m n = vecOuter (x m) (y n) := by
  rfl

/-- For any unimodular sequence $\mathbf{a}$, every block of $\mathbf{x}_{\mathbf{a}}$ is
unimodular. -/
theorem IsUnimodular.oaVecX {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a) (M : ℕ)
    (f_delta : ℝ) (m : Fin M) :
    IsUnimodular (Papers.arxiv_2409_17707.oaVecX M a f_delta m) := by
  rw [isUnimodular_iff]
  intro k
  rw [oaVecX_apply, norm_mul, (isUnimodular_iff a).mp ha k, norm_zetaPow, mul_one]

/-- For any unimodular sequence $\mathbf{a}$, every block of $\mathbf{y}_{\mathbf{a}}$ is
unimodular. -/
theorem IsUnimodular.oaVecY {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a) (M : ℕ)
    (f_delta : ℝ) (m : Fin M) :
    IsUnimodular (Papers.arxiv_2409_17707.oaVecY M a f_delta m) := by
  rw [isUnimodular_iff]
  intro k
  rw [oaVecY_apply, norm_div, (isUnimodular_iff a).mp ha k, norm_zetaPow, div_one]

/-- For any unimodular sequence $\mathbf{a}$, the generated block matrix $\mathbf{X}_{\mathbf{a}}$
belongs to $\Lambda$. -/
theorem IsUnimodular.oaBlockMatrix_inLambda {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a)
    (M : ℕ) (f_delta : ℝ) :
    InLambda (oaBlockMatrix M a f_delta) := by
  rw [inLambda_iff]
  refine ⟨Papers.arxiv_2409_17707.oaVecX M a f_delta,
    Papers.arxiv_2409_17707.oaVecY M a f_delta, ha.oaVecX M f_delta, ha.oaVecY M f_delta, ?_⟩
  intro m n
  ext i j
  rw [oaBlockMatrix_apply_eq_vecOuter, vecOuter_apply]

/-- Predicate identifying the constrained periodic diagonal indices
$\tau \in \{1, \ldots, Z\} \cup \{N - Z, \ldots, N - 1\}$ in $\mathrm{Fin}\,N$. -/
def inConstrainedZone (N Z : ℕ) (τ : Fin N) : Prop :=
  (1 ≤ (τ : ℕ) ∧ (τ : ℕ) ≤ Z) ∨ (N - Z ≤ (τ : ℕ) ∧ (τ : ℕ) < N)

/-- Definitional unfolding of `inConstrainedZone`. -/
@[simp, grind =]
theorem inConstrainedZone_iff (N Z : ℕ) (τ : Fin N) :
    inConstrainedZone N Z τ ↔
      (1 ≤ (τ : ℕ) ∧ (τ : ℕ) ≤ Z) ∨ (N - Z ≤ (τ : ℕ) ∧ (τ : ℕ) < N) := Iff.rfl

/-- Whenever $Z < N$, the main diagonal $\tau = 0$ is not in the constrained sidelobe delay zone. -/
theorem not_inConstrainedZone_zero {N Z : ℕ} [NeZero N] (hZN : Z < N) :
    ¬ inConstrainedZone N Z (0 : Fin N) := by
  rw [inConstrainedZone_iff, Fin.val_zero]
  omega

/-- The constraint set $\Gamma_Z$ of $M \times M$ block matrices $\mathbf{Y}$ of $N \times N$
blocks whose first block row and first block column have prescribed main-diagonal sums ($\tau = 0$)
and vanishing periodic diagonal sums across the constrained delay zone
$\tau \in \{1, \ldots, Z, N - Z, \ldots, N - 1\}$. -/
def InGammaZ {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  periodicDiagSum (Y 0 0) 0 = (N : ℂ) ∧
  (∀ m : Fin M,
    periodicDiagSum (Y m 0) 0 =
      ∑ n : Fin N, zetaPow N ((m : ℝ) * f_delta * (n : ℝ)) ∧
    periodicDiagSum (Y 0 m) 0 =
      ∑ n : Fin N, zetaPow N ((m : ℝ) * f_delta * (n : ℝ))) ∧
  (∀ m : Fin M, ∀ τ : Fin N, inConstrainedZone N Z τ →
    periodicDiagSum (Y m 0) τ = 0 ∧ periodicDiagSum (Y 0 m) τ = 0)

/-- Characterization of `InGammaZ`. -/
theorem inGammaZ_iff {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    InGammaZ Z f_delta Y ↔
      periodicDiagSum (Y 0 0) 0 = (N : ℂ) ∧
      (∀ m : Fin M,
        periodicDiagSum (Y m 0) 0 =
          ∑ n : Fin N, zetaPow N ((m : ℝ) * f_delta * (n : ℝ)) ∧
        periodicDiagSum (Y 0 m) 0 =
          ∑ n : Fin N, zetaPow N ((m : ℝ) * f_delta * (n : ℝ))) ∧
      (∀ m : Fin M, ∀ τ : Fin N, inConstrainedZone N Z τ →
        periodicDiagSum (Y m 0) τ = 0 ∧ periodicDiagSum (Y 0 m) τ = 0) := by
  rfl

/-- Single-block orthogonal projection subtracting the periodic diagonal mean
$\frac{1}{N} \mathrm{DS}(\mathbf{B}, \tau)$ from every entry along each constrained periodic
diagonal $\tau \in \{1, \ldots, Z, N - Z, \ldots, N - 1\}$ while leaving unconstrained periodic
diagonals unchanged. -/
noncomputable def projBlockZeroDiag {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ by
    classical
    exact if inConstrainedZone N Z (cyclicIdx N ((j : ℤ) - (i : ℤ))) then
      B i j - (1 / (N : ℂ)) * periodicDiagSum B ((j : ℤ) - (i : ℤ))
    else
      B i j

/-- Entrywise evaluation of `projBlockZeroDiag` on a constrained periodic diagonal. -/
theorem projBlockZeroDiag_apply_of_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {i j : Fin N}
    (h : inConstrainedZone N Z (cyclicIdx N ((j : ℤ) - (i : ℤ)))) :
    projBlockZeroDiag Z B i j =
      B i j - (1 / (N : ℂ)) * periodicDiagSum B ((j : ℤ) - (i : ℤ)) := by
  dsimp only [projBlockZeroDiag]
  split_ifs
  rfl

/-- Entrywise evaluation of `projBlockZeroDiag` on an unconstrained periodic diagonal. -/
theorem projBlockZeroDiag_apply_of_not_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {i j : Fin N}
    (h : ¬ inConstrainedZone N Z (cyclicIdx N ((j : ℤ) - (i : ℤ)))) :
    projBlockZeroDiag Z B i j = B i j := by
  dsimp only [projBlockZeroDiag]
  split_ifs
  rfl

/-- Block-matrix orthogonal projection $\mathbf{X}^\perp$ onto $\Gamma_Z$, applying
`projBlockZeroDiag Z` to the blocks $\mathbf{X}_{m,0}$ and $\mathbf{X}_{0,n}$ in the first block
column and first block row while keeping all interior blocks $\mathbf{X}_{m,n}$ ($m \neq 0$ and
$n \neq 0$) unchanged. -/
noncomputable def projGammaZ {M N : ℕ} [NeZero N] (Z : ℕ)
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ :=
  fun m n ↦ if (m : ℕ) = 0 ∨ (n : ℕ) = 0 then projBlockZeroDiag Z (X m n) else X m n

/-- Definitional unfolding of `projGammaZ`. -/
theorem projGammaZ_def {M N : ℕ} [NeZero N] (Z : ℕ)
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (m n : Fin M) :
    projGammaZ Z X m n =
      if (m : ℕ) = 0 ∨ (n : ℕ) = 0 then projBlockZeroDiag Z (X m n) else X m n := by rfl

/-- On the first block column $n = 0$, `projGammaZ` applies `projBlockZeroDiag Z`. -/
@[simp]
theorem projGammaZ_zero_right {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ)
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (m : Fin M) :
    projGammaZ Z X m 0 = projBlockZeroDiag Z (X m 0) := by
  rw [projGammaZ_def]; simp

/-- On the first block row $m = 0$, `projGammaZ` applies `projBlockZeroDiag Z`. -/
@[simp]
theorem projGammaZ_zero_left {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ)
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (n : Fin M) :
    projGammaZ Z X 0 n = projBlockZeroDiag Z (X 0 n) := by
  rw [projGammaZ_def]; simp

/-- Projection onto $\Gamma_Z$, Case I: for any unconstrained periodic diagonal
$\tau \notin \{1, \ldots, Z, N - Z, \ldots, N - 1\}$,
$\mathrm{diag}(\mathrm{projBlockZeroDiag}(Z, \mathbf{B}), \tau) =
\mathrm{diag}(\mathbf{B}, \tau)$. -/
theorem periodicDiag_projBlockZeroDiag_of_not_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {τ : Fin N} (hτ : ¬ inConstrainedZone N Z τ) :
    periodicDiag (projBlockZeroDiag Z B) τ = periodicDiag B τ := by
  ext i
  rw [periodicDiag_apply]
  have hidx : cyclicIdx N ((cyclicIdx N ((τ : ℤ) + (i : ℤ)) : ℤ) - (i : ℤ)) = τ := by
    rw [cyclicIdx_coe_sub, add_sub_cancel_right, cyclicIdx_fin]
  rw [projBlockZeroDiag_apply_of_not_constrained Z B (by rwa [hidx])]
  rfl

/-- For an unconstrained periodic diagonal $\tau$, `projBlockZeroDiag` preserves the periodic
diagonal sum $\mathrm{DS}(\mathbf{B}, \tau)$. -/
theorem periodicDiagSum_projBlockZeroDiag_of_not_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {τ : Fin N} (hτ : ¬ inConstrainedZone N Z τ) :
    periodicDiagSum (projBlockZeroDiag Z B) τ = periodicDiagSum B τ := by
  simp only [periodicDiagSum_def, periodicDiag_projBlockZeroDiag_of_not_constrained Z B hτ]

/-- Projection onto $\Gamma_Z$, Case II: for any constrained periodic diagonal
$\tau \in \{1, \ldots, Z, N - Z, \ldots, N - 1\}$,
$[\mathrm{diag}(\mathrm{projBlockZeroDiag}(Z, \mathbf{B}), \tau)]_i =
[\mathrm{diag}(\mathbf{B}, \tau)]_i - \frac{1}{N}\mathrm{DS}(\mathbf{B}, \tau)$. -/
theorem periodicDiag_projBlockZeroDiag_of_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {τ : Fin N} (hτ : inConstrainedZone N Z τ) (i : Fin N) :
    periodicDiag (projBlockZeroDiag Z B) τ i =
      periodicDiag B τ i - (1 / (N : ℂ)) * periodicDiagSum B τ := by
  rw [periodicDiag_apply]
  have hidx : cyclicIdx N ((cyclicIdx N ((τ : ℤ) + (i : ℤ)) : ℤ) - (i : ℤ)) = τ := by
    rw [cyclicIdx_coe_sub, add_sub_cancel_right, cyclicIdx_fin]
  have hds :
      periodicDiagSum B ((cyclicIdx N ((τ : ℤ) + (i : ℤ)) : ℤ) - (i : ℤ)) =
        periodicDiagSum B (τ : ℤ) :=
    periodicDiagSum_eq_of_cyclicIdx_eq B (by rw [hidx, cyclicIdx_fin])
  rw [projBlockZeroDiag_apply_of_constrained Z B (by rwa [hidx]), hds, periodicDiag_apply]

/-- Every constrained periodic diagonal of `projBlockZeroDiag Z B` has periodic diagonal sum equal
to $0$. -/
theorem periodicDiagSum_projBlockZeroDiag_of_constrained {N : ℕ} [NeZero N] (Z : ℕ)
    (B : Matrix (Fin N) (Fin N) ℂ) {τ : Fin N} (hτ : inConstrainedZone N Z τ) :
    periodicDiagSum (projBlockZeroDiag Z B) τ = 0 := by
  rw [periodicDiagSum_def]
  simp_rw [periodicDiag_projBlockZeroDiag_of_constrained Z B hτ]
  rw [Finset.sum_sub_distrib, ← periodicDiagSum_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← mul_assoc, mul_one_div_cancel hN, one_mul, sub_self]

/-- Projection onto $\Gamma_Z$, Case III: for any interior block $(m, n)$ with $m \neq 0$ and
$n \neq 0$, `projGammaZ Z X m n = X m n`. -/
theorem projGammaZ_of_ne_zero {M N : ℕ} [NeZero N] (Z : ℕ)
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) {m n : Fin M}
    (hm : (m : ℕ) ≠ 0) (hn : (n : ℕ) ≠ 0) :
    projGammaZ Z X m n = X m n := by
  rw [projGammaZ_def]; simp only [hm, hn, or_self, ↓reduceIte]

/-- For any unimodular sequence $\mathbf{a}$ and delay zone width $Z < N$, the projected block
matrix `projGammaZ Z (oaBlockMatrix M a f_delta)` belongs to $\Gamma_Z$. -/
theorem projGammaZ_oaBlockMatrix_mem_gammaZ {M N : ℕ} [NeZero M] [NeZero N] {Z : ℕ}
    (hZN : Z < N) {a : Fin N → ℂ} (ha : IsUnimodular a) (f_delta : ℝ) :
    InGammaZ Z f_delta (projGammaZ Z (oaBlockMatrix M a f_delta)) := by
  have hnot0 : ¬ inConstrainedZone N Z (0 : Fin N) := not_inConstrainedZone_zero hZN
  have h0_int : (((0 : Fin N) : ℕ) : ℤ) = 0 := by simp
  rw [inGammaZ_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [projGammaZ_zero_right, ← h0_int,
      periodicDiagSum_projBlockZeroDiag_of_not_constrained Z _ hnot0, h0_int,
      oaBlockMatrix_apply, Fin.val_zero, oaSubmatrix_zero_right,
      periodicDiagSum_hadamard_dopplerVec]
    simp [ha.opaaf_zero_left_zero]
  · intro m
    refine ⟨?_, ?_⟩
    · rw [projGammaZ_zero_right, ← h0_int,
        periodicDiagSum_projBlockZeroDiag_of_not_constrained Z _ hnot0, h0_int,
        oaBlockMatrix_apply, Fin.val_zero, oaSubmatrix_zero_right,
        periodicDiagSum_hadamard_dopplerVec, ha.opaaf_zero_left_eq_sum]
    · rw [projGammaZ_zero_left, ← h0_int,
        periodicDiagSum_projBlockZeroDiag_of_not_constrained Z _ hnot0, h0_int,
        oaBlockMatrix_apply, Fin.val_zero, oaSubmatrix_zero_left]
      have hN0 : ((N : ℤ) - 0) = 0 + 1 * (N : ℤ) := by ring
      have hcyc : cyclicIdx N ((N : ℤ) - 0) = cyclicIdx N 0 := by
        rw [hN0, cyclicIdx_add_mul_right]
      rw [← periodicDiagSum_eq_of_cyclicIdx_eq _ hcyc, periodicDiagSum_elemDiv_dopplerVec,
        ha.opaaf_zero_left_eq_sum, star_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_zetaPow]; congr 1; ring
  · intro m τ hτ
    refine ⟨?_, ?_⟩
    · rw [projGammaZ_zero_right]
      exact periodicDiagSum_projBlockZeroDiag_of_constrained Z _ hτ
    · rw [projGammaZ_zero_left]
      exact periodicDiagSum_projBlockZeroDiag_of_constrained Z _ hτ

/-- Pythagorean orthogonal decomposition for the zero-sum projection: for any $\mathbf{x},
\mathbf{y} \in \mathbb{C}^N$ with $\sum_{k=0}^{N-1} y_k = 0$ and mean
$\mu = \frac{1}{N}\sum_{j=0}^{N-1} x_j$,
$$\sum_{k=0}^{N-1} |y_k - x_k|^2 =
\sum_{k=0}^{N-1} |(x_k - \mu) - x_k|^2 + \sum_{k=0}^{N-1} |y_k - (x_k - \mu)|^2.$$ -/
theorem zero_sum_diag_projection_pythagorean {N : ℕ} [NeZero N] (x y : Fin N → ℂ)
    (hy : ∑ k : Fin N, y k = 0) :
    (∑ k : Fin N, ‖y k - x k‖ ^ 2) =
      (∑ k : Fin N, ‖(x k - (1 / (N : ℂ)) * ∑ j : Fin N, x j) - x k‖ ^ 2) +
        ∑ k : Fin N, ‖y k - (x k - (1 / (N : ℂ)) * ∑ j : Fin N, x j)‖ ^ 2 := by
  set μ : ℂ := (1 / (N : ℂ)) * ∑ j : Fin N, x j
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiff_sum : ∑ k : Fin N, (y k - (x k - μ)) = 0 := by
    simp_rw [sub_sub_eq_add_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hy, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]
    rw [← mul_assoc, mul_one_div_cancel hN, one_mul, sub_self]
  have hterm :
      ∀ k : Fin N,
        ‖y k - x k‖ ^ 2 =
          ‖(x k - μ) - x k‖ ^ 2 + ‖y k - (x k - μ)‖ ^ 2 -
            2 * (star (y k - (x k - μ)) * μ).re := by
    intro k
    have hsplit : y k - x k = (y k - (x k - μ)) - μ := by ring
    have hproj : (x k - μ) - x k = -μ := by ring
    rw [hsplit, hproj, norm_neg]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : ∑ k : Fin N, (star (y k - (x k - μ)) * μ).re = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← star_sum, hdiff_sum, star_zero, zero_mul,
      Complex.zero_re]
  rw [hcross, mul_zero, sub_zero]

/-- Zero-sum projection inequality (via Cauchy-Schwarz): among all vectors
$\mathbf{y} \in \mathbb{C}^N$ satisfying $\sum_{k=0}^{N-1} y_k = 0$, the squared Euclidean distance
$\sum_{k=0}^{N-1} |y_k - x_k|^2$ to a given vector $\mathbf{x} \in \mathbb{C}^N$ is minimized by
subtracting the mean $y_k = x_k - \frac{1}{N} \sum_{j=0}^{N-1} x_j$. -/
theorem zero_sum_diag_projection_le {N : ℕ} [NeZero N] (x y : Fin N → ℂ)
    (hy : ∑ k : Fin N, y k = 0) :
    (∑ k : Fin N, ‖(x k - (1 / (N : ℂ)) * ∑ j : Fin N, x j) - x k‖ ^ 2) ≤
      ∑ k : Fin N, ‖y k - x k‖ ^ 2 := by
  rw [zero_sum_diag_projection_pythagorean x y hy]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact equality characterization for the zero-sum projection (Theorem 1 proof): among vectors
$\mathbf{y} \in \mathbb{C}^N$ with $\sum_{k=0}^{N-1} y_k = 0$, the minimum squared distance is
attained if and only if $y_k = x_k - \frac{1}{N}\sum_{j=0}^{N-1} x_j$ for every $k$. -/
theorem zero_sum_diag_projection_eq_iff {N : ℕ} [NeZero N] (x y : Fin N → ℂ)
    (hy : ∑ k : Fin N, y k = 0) :
    (∑ k : Fin N, ‖y k - x k‖ ^ 2) =
        (∑ k : Fin N, ‖(x k - (1 / (N : ℂ)) * ∑ j : Fin N, x j) - x k‖ ^ 2) ↔
      ∀ k : Fin N, y k = x k - (1 / (N : ℂ)) * ∑ j : Fin N, x j := by
  rw [zero_sum_diag_projection_pythagorean x y hy, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h k
    have hk := h k (Finset.mem_univ k)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hk
    exact hk
  · intro h k _
    rw [h k, sub_self, norm_zero, sq, mul_zero]

/-- Frobenius norm decomposition of an $N \times N$ matrix along its $N$ periodic diagonals:
$\sum_{i=0}^{N-1} \sum_{j=0}^{N-1} |B_{i,j}|^2 =
\sum_{\tau=0}^{N-1} \sum_{i=0}^{N-1} |[\mathrm{diag}(\mathbf{B}, \tau)]_i|^2$. -/
theorem sum_entry_norm_sq_eq_sum_periodicDiag {N : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) =
      ∑ τ : Fin N, ∑ i : Fin N, ‖periodicDiag B τ i‖ ^ 2 := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun τ i : Fin N ↦ ‖periodicDiag B τ i‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : (∑ τ : Fin N, ‖periodicDiag B τ i‖ ^ 2) =
      ∑ τ : Fin N, ‖B i (cyclicShiftEquiv N (i : ℤ) τ)‖ ^ 2 :=
    Finset.sum_congr rfl fun τ _ ↦ by simp [periodicDiag_apply, cyclicShiftEquiv_apply]
  rw [hshift, (cyclicShiftEquiv N (i : ℤ)).sum_comp (fun j : Fin N ↦ ‖B i j‖ ^ 2)]

/-- Single-block Frobenius optimality of `projBlockZeroDiag`: for any matrix $\mathbf{W}$ whose
periodic diagonal sums vanish on all constrained delays $\tau$,
$\|\mathrm{projBlockZeroDiag}(Z, \mathbf{B}) - \mathbf{B}\|_F^2 \le
\|\mathbf{W} - \mathbf{B}\|_F^2$. -/
theorem frob_projBlockZeroDiag_sub_le {N : ℕ} [NeZero N] (Z : ℕ)
    (B W : Matrix (Fin N) (Fin N) ℂ)
    (hW : ∀ τ : Fin N, inConstrainedZone N Z τ → periodicDiagSum W τ = 0) :
    (∑ i : Fin N, ∑ j : Fin N, ‖(projBlockZeroDiag Z B - B) i j‖ ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, ‖(W - B) i j‖ ^ 2 := by
  rw [sum_entry_norm_sq_eq_sum_periodicDiag (projBlockZeroDiag Z B - B),
    sum_entry_norm_sq_eq_sum_periodicDiag (W - B)]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  by_cases hτ : inConstrainedZone N Z τ
  · have hlhs : (∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) =
        ∑ i : Fin N,
          ‖(periodicDiag B τ i - (1 / (N : ℂ)) * ∑ j : Fin N, periodicDiag B τ j) -
            periodicDiag B τ i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ i =
          periodicDiag (projBlockZeroDiag Z B) τ i - periodicDiag B τ i := by
        simp only [periodicDiag_apply, Matrix.sub_apply]
      rw [hsub, periodicDiag_projBlockZeroDiag_of_constrained Z B hτ i, periodicDiagSum_def]
    rw [hlhs]
    exact zero_sum_diag_projection_le (periodicDiag B τ) (periodicDiag W τ) (hW τ hτ)
  · have hlhs : (∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ i =
          periodicDiag (projBlockZeroDiag Z B) τ i - periodicDiag B τ i := by
        simp only [periodicDiag_apply, Matrix.sub_apply]
      rw [hsub, congrFun (periodicDiag_projBlockZeroDiag_of_not_constrained Z B hτ) i,
        sub_self, norm_zero, sq_eq_zero_iff]
    rw [hlhs]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Single-block uniqueness of `projBlockZeroDiag`: equality holds in
`frob_projBlockZeroDiag_sub_le` if and only if $\mathbf{W} = \mathrm{projBlockZeroDiag}(Z,
\mathbf{B})$. -/
theorem frob_projBlockZeroDiag_sub_eq_iff {N : ℕ} [NeZero N] (Z : ℕ)
    (B W : Matrix (Fin N) (Fin N) ℂ)
    (hW : ∀ τ : Fin N, inConstrainedZone N Z τ → periodicDiagSum W τ = 0) :
    (∑ i : Fin N, ∑ j : Fin N, ‖(W - B) i j‖ ^ 2) =
        (∑ i : Fin N, ∑ j : Fin N, ‖(projBlockZeroDiag Z B - B) i j‖ ^ 2) ↔
      W = projBlockZeroDiag Z B := by
  constructor
  · intro heq
    have hdiag_le :
        ∀ τ : Fin N,
          (∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) ≤
            ∑ i : Fin N, ‖periodicDiag (W - B) τ i‖ ^ 2 := by
      intro τ
      by_cases hτ : inConstrainedZone N Z τ
      · have hlhs : (∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) =
            ∑ i : Fin N,
              ‖(periodicDiag B τ i - (1 / (N : ℂ)) * ∑ j : Fin N, periodicDiag B τ j) -
                periodicDiag B τ i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ i =
              periodicDiag (projBlockZeroDiag Z B) τ i - periodicDiag B τ i := by
            simp only [periodicDiag_apply, Matrix.sub_apply]
          rw [hsub, periodicDiag_projBlockZeroDiag_of_constrained Z B hτ i, periodicDiagSum_def]
        rw [hlhs]
        exact zero_sum_diag_projection_le (periodicDiag B τ) (periodicDiag W τ) (hW τ hτ)
      · have hlhs : (∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ i =
              periodicDiag (projBlockZeroDiag Z B) τ i - periodicDiag B τ i := by
            simp only [periodicDiag_apply, Matrix.sub_apply]
          rw [hsub, congrFun (periodicDiag_projBlockZeroDiag_of_not_constrained Z B hτ) i,
            sub_self, norm_zero, sq_eq_zero_iff]
        rw [hlhs]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [sum_entry_norm_sq_eq_sum_periodicDiag (W - B),
      sum_entry_norm_sq_eq_sum_periodicDiag (projBlockZeroDiag Z B - B)] at heq
    have hdiag_eq :
        ∀ τ : Fin N,
          (∑ i : Fin N, ‖periodicDiag (W - B) τ i‖ ^ 2) =
            ∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2 := by
      have hdiff0 :
          ∑ τ : Fin N,
            ((∑ i : Fin N, ‖periodicDiag (W - B) τ i‖ ^ 2) -
              ∑ i : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ i‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, heq, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ sub_nonneg.mpr (hdiag_le τ)).mp
        hdiff0
      intro τ
      exact sub_eq_zero.mp (hall τ (Finset.mem_univ τ))
    ext i j
    set τ : Fin N := cyclicIdx N ((j : ℤ) - (i : ℤ))
    have hj_eq : cyclicIdx N ((τ : ℤ) + (i : ℤ)) = j := by
      dsimp [τ]; rw [cyclicIdx_coe_add, sub_add_cancel, cyclicIdx_fin]
    have hW_entry : W i j = periodicDiag W τ i := by rw [periodicDiag_apply, hj_eq]
    have hP_entry : projBlockZeroDiag Z B i j = periodicDiag (projBlockZeroDiag Z B) τ i := by
      rw [periodicDiag_apply, hj_eq]
    rw [hW_entry, hP_entry]
    by_cases hτ : inConstrainedZone N Z τ
    · have hτ_eq := hdiag_eq τ
      have hlhs :
          (∑ k : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ k‖ ^ 2) =
            ∑ k : Fin N,
              ‖(periodicDiag B τ k - (1 / (N : ℂ)) * ∑ r : Fin N, periodicDiag B τ r) -
                periodicDiag B τ k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ k =
            periodicDiag (projBlockZeroDiag Z B) τ k - periodicDiag B τ k := by
          simp only [periodicDiag_apply, Matrix.sub_apply]
        rw [hsub, periodicDiag_projBlockZeroDiag_of_constrained Z B hτ k, periodicDiagSum_def]
      have hrhs :
          (∑ k : Fin N, ‖periodicDiag (W - B) τ k‖ ^ 2) =
            ∑ k : Fin N, ‖periodicDiag W τ k - periodicDiag B τ k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [periodicDiag_apply, Matrix.sub_apply]
      rw [hlhs, hrhs] at hτ_eq
      have hi := (zero_sum_diag_projection_eq_iff (periodicDiag B τ) (periodicDiag W τ)
        (hW τ hτ)).mp hτ_eq i
      rw [periodicDiag_projBlockZeroDiag_of_constrained Z B hτ i, periodicDiagSum_def]
      exact hi
    · have hτ_eq := hdiag_eq τ
      have hlhs : (∑ k : Fin N, ‖periodicDiag (projBlockZeroDiag Z B - B) τ k‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hsub : periodicDiag (projBlockZeroDiag Z B - B) τ k =
            periodicDiag (projBlockZeroDiag Z B) τ k - periodicDiag B τ k := by
          simp only [periodicDiag_apply, Matrix.sub_apply]
        rw [hsub, congrFun (periodicDiag_projBlockZeroDiag_of_not_constrained Z B hτ) k,
          sub_self, norm_zero, sq_eq_zero_iff]
      rw [hlhs, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hτ_eq
      have hi := hτ_eq i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, norm_eq_zero, periodicDiag_apply, Matrix.sub_apply, sub_eq_zero] at hi
      rw [congrFun (periodicDiag_projBlockZeroDiag_of_not_constrained Z B hτ) i,
        periodicDiag_apply, periodicDiag_apply]
      exact hi
  · rintro rfl; rfl

/-- Squared Frobenius norm $\|\mathbf{Y}\|_F^2 =
\sum_{m=0}^{M-1}\sum_{n=0}^{M-1}\sum_{i=0}^{N-1}\sum_{j=0}^{N-1} |[\mathbf{Y}_{m,n}]_{i,j}|^2$
of an $M \times M$ block matrix of $N \times N$ blocks. -/
noncomputable def blockFrobNormSq {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖Y m n i j‖ ^ 2

/-- Definitional unfolding of `blockFrobNormSq`. -/
theorem blockFrobNormSq_def {M N : ℕ} (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    blockFrobNormSq Y =
      ∑ m : Fin M, ∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖Y m n i j‖ ^ 2 := by rfl

/-- Optimal orthogonal projection onto $\Gamma_Z$: for any $M \times M$ block matrix $\mathbf{X}$
and any candidate block matrix $\mathbf{Y}$ whose first block column and first block row have
vanishing periodic diagonal sums on the constrained delay zone, the projection
$\mathbf{X}^\perp = \mathrm{projGammaZ}(Z, \mathbf{X})$ minimizes the squared Frobenius distance
$\|\mathbf{Y} - \mathbf{X}\|_F^2$. -/
theorem theorem_ITROX_1 {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ)
    (X Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ)
    (hY : ∀ m : Fin M, ∀ τ : Fin N, inConstrainedZone N Z τ →
      periodicDiagSum (Y m 0) τ = 0 ∧ periodicDiagSum (Y 0 m) τ = 0) :
    blockFrobNormSq (fun m n ↦ projGammaZ Z X m n - X m n) ≤
      blockFrobNormSq (fun m n ↦ Y m n - X m n) := by
  rw [blockFrobNormSq_def, blockFrobNormSq_def]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hmn : (m : ℕ) = 0 ∨ (n : ℕ) = 0
  · rw [show projGammaZ Z X m n = projBlockZeroDiag Z (X m n) by
      rw [projGammaZ_def]; simp only [hmn, ↓reduceIte]]
    have hW : ∀ τ : Fin N, inConstrainedZone N Z τ → periodicDiagSum (Y m n) τ = 0 := by
      intro τ hτ
      rcases hmn with hm0 | hn0
      · obtain rfl : m = 0 := Fin.ext hm0; exact (hY n τ hτ).2
      · obtain rfl : n = 0 := Fin.ext hn0; exact (hY m τ hτ).1
    exact frob_projBlockZeroDiag_sub_le Z (X m n) (Y m n) hW
  · push Not at hmn
    rw [projGammaZ_of_ne_zero Z X hmn.1 hmn.2]
    simp only [sub_self, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Uniqueness characterization for Theorem 1: among block matrices $\mathbf{Y}$ whose first block
column and first block row have vanishing periodic diagonal sums on the constrained delay zone,
`projGammaZ Z X` is the unique minimizer of $\|\mathbf{Y} - \mathbf{X}\|_F^2$. -/
theorem theorem_ITROX_1_eq_iff {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ)
    (X Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ)
    (hY : ∀ m : Fin M, ∀ τ : Fin N, inConstrainedZone N Z τ →
      periodicDiagSum (Y m 0) τ = 0 ∧ periodicDiagSum (Y 0 m) τ = 0) :
    blockFrobNormSq (fun m n ↦ Y m n - X m n) =
        blockFrobNormSq (fun m n ↦ projGammaZ Z X m n - X m n) ↔
      Y = projGammaZ Z X := by
  constructor
  · intro heq
    have hblock_le :
        ∀ m n : Fin M,
          (∑ i : Fin N, ∑ j : Fin N, ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2) ≤
            ∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2 := by
      intro m n
      by_cases hmn : (m : ℕ) = 0 ∨ (n : ℕ) = 0
      · rw [show projGammaZ Z X m n = projBlockZeroDiag Z (X m n) by
          rw [projGammaZ_def]; simp only [hmn, ↓reduceIte]]
        have hW : ∀ τ : Fin N, inConstrainedZone N Z τ → periodicDiagSum (Y m n) τ = 0 := by
          intro τ hτ
          rcases hmn with hm0 | hn0
          · obtain rfl : m = 0 := Fin.ext hm0; exact (hY n τ hτ).2
          · obtain rfl : n = 0 := Fin.ext hn0; exact (hY m τ hτ).1
        exact frob_projBlockZeroDiag_sub_le Z (X m n) (Y m n) hW
      · push Not at hmn
        rw [projGammaZ_of_ne_zero Z X hmn.1 hmn.2]
        simp only [sub_self, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [blockFrobNormSq_def, blockFrobNormSq_def] at heq
    have hrow_le :
        ∀ m : Fin M,
          (∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2) ≤
            ∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2 :=
      fun m ↦ Finset.sum_le_sum fun n _ ↦ hblock_le m n
    have hrow_eq :
        ∀ m : Fin M,
          (∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2) =
            ∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2 := by
      have hdiff0 :
          ∑ m : Fin M,
            ((∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2) -
              ∑ n : Fin M, ∑ i : Fin N, ∑ j : Fin N,
                ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, heq, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr (hrow_le m)).mp
        hdiff0
      intro m; exact sub_eq_zero.mp (hall m (Finset.mem_univ m))
    have hblock_eq :
        ∀ m n : Fin M,
          (∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2) =
            ∑ i : Fin N, ∑ j : Fin N, ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2 := by
      intro m
      have hdiff0 :
          ∑ n : Fin M,
            ((∑ i : Fin N, ∑ j : Fin N, ‖(Y m n - X m n) i j‖ ^ 2) -
              ∑ i : Fin N, ∑ j : Fin N, ‖(projGammaZ Z X m n - X m n) i j‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, hrow_eq m, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sub_nonneg.mpr (hblock_le m n)).mp
        hdiff0
      intro n; exact sub_eq_zero.mp (hall n (Finset.mem_univ n))
    funext m n
    by_cases hmn : (m : ℕ) = 0 ∨ (n : ℕ) = 0
    · have hp : projGammaZ Z X m n = projBlockZeroDiag Z (X m n) := by
        rw [projGammaZ_def]; simp only [hmn, ↓reduceIte]
      have hW : ∀ τ : Fin N, inConstrainedZone N Z τ → periodicDiagSum (Y m n) τ = 0 := by
        intro τ hτ
        rcases hmn with hm0 | hn0
        · obtain rfl : m = 0 := Fin.ext hm0; exact (hY n τ hτ).2
        · obtain rfl : n = 0 := Fin.ext hn0; exact (hY m τ hτ).1
      have hbeq := hblock_eq m n
      rw [hp] at hbeq ⊢
      exact (frob_projBlockZeroDiag_sub_eq_iff Z (X m n) (Y m n) hW).mp hbeq
    · push Not at hmn
      have hp : projGammaZ Z X m n = X m n := projGammaZ_of_ne_zero Z X hmn.1 hmn.2
      have hbeq := hblock_eq m n
      rw [hp] at hbeq ⊢
      simp only [sub_self, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero] at hbeq
      have hall_i := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp hbeq
      ext i j
      have hall_j := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
        (hall_i i (Finset.mem_univ i))
      have hij := hall_j j (Finset.mem_univ j)
      rw [sq_eq_zero_iff, norm_eq_zero, Matrix.sub_apply, sub_eq_zero] at hij
      exact hij
  · rintro rfl; rfl

/-- Specialization of `theorem_ITROX_1` to any candidate block matrix $\mathbf{Y} \in \Gamma_Z$. -/
theorem theorem_ITROX_1_of_inGammaZ {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (X Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (hY : InGammaZ Z f_delta Y) :
    blockFrobNormSq (fun m n ↦ projGammaZ Z X m n - X m n) ≤
      blockFrobNormSq (fun m n ↦ Y m n - X m n) := by
  rw [inGammaZ_iff] at hY; exact theorem_ITROX_1 Z X Y hY.2.2

/-- Complete Theorem 1 statement for a sequence block matrix $\mathbf{X}_{\mathbf{a}}$: for any
unimodular sequence $\mathbf{a}$ and $Z < N$, `projGammaZ Z (oaBlockMatrix M a f_delta)` belongs
to $\Gamma_Z$ and is the unique minimizer of $\|\mathbf{Y} - \mathbf{X}_{\mathbf{a}}\|_F^2$ over
$\mathbf{Y} \in \Gamma_Z$. -/
theorem theorem_ITROX_1_oaBlockMatrix {M N : ℕ} [NeZero M] [NeZero N] {Z : ℕ}
    (hZN : Z < N) {a : Fin N → ℂ} (ha : IsUnimodular a) (f_delta : ℝ) :
    InGammaZ Z f_delta (projGammaZ Z (oaBlockMatrix M a f_delta)) ∧
      ∀ Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ, InGammaZ Z f_delta Y →
        blockFrobNormSq (fun m n ↦
            projGammaZ Z (oaBlockMatrix M a f_delta) m n - oaBlockMatrix M a f_delta m n) ≤
          blockFrobNormSq (fun m n ↦ Y m n - oaBlockMatrix M a f_delta m n) ∧
        (blockFrobNormSq (fun m n ↦ Y m n - oaBlockMatrix M a f_delta m n) =
            blockFrobNormSq (fun m n ↦
              projGammaZ Z (oaBlockMatrix M a f_delta) m n - oaBlockMatrix M a f_delta m n) ↔
          Y = projGammaZ Z (oaBlockMatrix M a f_delta)) := by
  refine ⟨projGammaZ_oaBlockMatrix_mem_gammaZ hZN ha f_delta, fun Y hY ↦ ?_⟩
  rw [inGammaZ_iff] at hY
  exact ⟨theorem_ITROX_1 Z _ Y hY.2.2, theorem_ITROX_1_eq_iff Z _ Y hY.2.2⟩

/-- Counterexample showing that Case III of Theorem 1 cannot keep blocks with $m \neq 0 \lor
n \neq 0$ unchanged: for $M = 2$, $N = 2$, $Z = 1$, $f_\delta = 0$, and $\mathbf{a} = [1, 1]$,
leaving $\mathbf{Y}_{0,1} = (\mathbf{X}_{\mathbf{a}})_{0,1}$ yields
$\mathrm{DS}(\mathbf{Y}_{0,1}, 1) = 2 \neq 0$, violating `InGammaZ`. -/
theorem erratum_theorem1_caseIII_or_counterexample :
    let a : Fin 2 → ℂ := ![1, 1]
    let X : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := oaBlockMatrix 2 a 0
    let Y : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun m n ↦ if (m : ℕ) ≠ 0 ∨ (n : ℕ) ≠ 0 then X m n else projBlockZeroDiag 1 (X m n)
    IsUnimodular a ∧ InLambda X ∧ inConstrainedZone 2 1 (1 : Fin 2) ∧ Y 0 1 = X 0 1 ∧
      periodicDiagSum (Y 0 1) 1 = 2 ∧ periodicDiagSum (Y 0 1) 1 ≠ 0 ∧ ¬ InGammaZ 1 0 Y := by
  dsimp only
  set a : Fin 2 → ℂ := ![1, 1]
  set X : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := oaBlockMatrix 2 a 0
  set Y : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun m n ↦ if (m : ℕ) ≠ 0 ∨ (n : ℕ) ≠ 0 then X m n else projBlockZeroDiag 1 (X m n)
  have ha : IsUnimodular a := by rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [a]
  have hX : InLambda X := ha.oaBlockMatrix_inLambda 2 0
  have hzone : inConstrainedZone 2 1 (1 : Fin 2) := by rw [inConstrainedZone_iff]; left; norm_num
  have hY01 : Y 0 1 = X 0 1 := by simp [Y]
  have hc0 : cyclicIdx 2 (1 + (((0 : Fin 2) : ℕ) : ℤ)) = 1 := by decide
  have hc1 : cyclicIdx 2 (1 + (((1 : Fin 2) : ℕ) : ℤ)) = 0 := by decide
  have hds : periodicDiagSum (Y 0 1) 1 = 2 := by
    rw [hY01, periodicDiagSum_def, Fin.sum_univ_two, periodicDiag_apply, periodicDiag_apply,
      hc0, hc1]
    simp [X, oaBlockMatrix_apply, oaSubmatrix_apply, hadamardVec_apply, elemDivVec_apply,
      dopplerVec_apply, a]
    norm_num
  have hne : periodicDiagSum (Y 0 1) 1 ≠ 0 := by rw [hds]; norm_num
  refine ⟨ha, hX, hzone, hY01, hds, hne, ?_⟩
  intro hGamma
  rw [inGammaZ_iff] at hGamma
  have h0 : periodicDiagSum (Y 0 1) (((1 : Fin 2) : ℕ) : ℤ) = 0 := (hGamma.2.2 1 1 hzone).2
  rw [show (((1 : Fin 2) : ℕ) : ℤ) = 1 by norm_num] at h0
  exact hne h0

/-- Counterexample showing that Theorem 1's Cases I--III do not map every $\mathbf{X} \in \Lambda$
into $\Gamma_Z$: for $M = 1$, $N = 2$, $Z = 0$, $f_\delta = 0$, $\mathbf{x}_0 = [1, 1]^\mathrm{T}$,
and $\mathbf{y}_0 = [1, -1]^\mathrm{T}$, the rank-$1$ matrix $\mathbf{X} =
\mathbf{x}\mathbf{y}^\mathrm{H}$ satisfies `InLambda X`, yet
$\mathrm{DS}((\mathrm{projGammaZ}(0, \mathbf{X}))_{0,0}, 0) = 0 \neq 2$, so
`¬ InGammaZ 0 0 (projGammaZ 0 X)`. -/
theorem erratum_theorem1_inLambda_proj_not_inGammaZ :
    let x : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 1]
    let y : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, -1]
    let X : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun m n ↦ vecOuter (x m) (y n)
    InLambda X ∧ periodicDiagSum (X 0 0) 0 = 0 ∧
      periodicDiagSum (projGammaZ 0 X 0 0) 0 = 0 ∧
      periodicDiagSum (projGammaZ 0 X 0 0) 0 ≠ (2 : ℂ) ∧ ¬ InGammaZ 0 0 (projGammaZ 0 X) := by
  dsimp only
  set x : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 1]
  set y : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, -1]
  set X : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun m n ↦ vecOuter (x m) (y n)
  have hx : ∀ m : Fin 1, IsUnimodular (x m) := by
    intro m; rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [x]
  have hy : ∀ m : Fin 1, IsUnimodular (y m) := by
    intro m; rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [y]
  have hX : InLambda X := by rw [inLambda_iff]; exact ⟨x, y, hx, hy, fun _ _ ↦ rfl⟩
  have hc0 : cyclicIdx 2 (0 + (((0 : Fin 2) : ℕ) : ℤ)) = 0 := by decide
  have hc1 : cyclicIdx 2 (0 + (((1 : Fin 2) : ℕ) : ℤ)) = 1 := by decide
  have hdsX : periodicDiagSum (X 0 0) 0 = 0 := by
    rw [periodicDiagSum_def, Fin.sum_univ_two, periodicDiag_apply, periodicDiag_apply, hc0, hc1]
    simp [X, vecOuter_apply, x, y]
  have hnot0 : ¬ inConstrainedZone 2 0 (0 : Fin 2) := not_inConstrainedZone_zero (by omega)
  have h0_int : (((0 : Fin 2) : ℕ) : ℤ) = 0 := by norm_num
  have hdsProj : periodicDiagSum (projGammaZ 0 X 0 0) 0 = 0 := by
    rw [projGammaZ_zero_right, ← h0_int,
      periodicDiagSum_projBlockZeroDiag_of_not_constrained 0 _ hnot0, h0_int, hdsX]
  have hne : periodicDiagSum (projGammaZ 0 X 0 0) 0 ≠ (2 : ℂ) := by rw [hdsProj]; norm_num
  refine ⟨hX, hdsX, hdsProj, hne, ?_⟩
  intro hGamma; rw [inGammaZ_iff] at hGamma; exact hne hGamma.1

end Papers.arxiv_2409_17707

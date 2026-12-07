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

public import Papers.arxiv_2403_10560.GeometryAndBounds

/-!
# Intended-Domain Non-Vacuity Witness and Errata Counterexamples

This module provides:
1. A concrete non-degenerate intended-domain witness (`joint_intended_domain_witness`) showing
   that the hypotheses of Theorem 1, Theorem 2, Corollary 1, and Remark 4 are jointly inhabited
   on a far-field unitary DFT
   system (`N = M = 2`) with nonzero gradient and strict amplitude growth.
2. Compiling counterexamples on genuine carriers for the three source discrepancies documented in
   `README.md#formalization-notes`:
   - `erratum_grad_prefactor_counterexample`: on `N = 2, M = 1`, `w = [1, 1]`, `i = [0]`, and
     `c = [1, I]`, the true Wirtinger derivative `coordConjWirtinger (cartLoss w i) c 0` equals
     `I / 8` (`cartGradExact w i c 0`), whereas the paper's prefactor formula
     `cartGradPaper w i c 0` in `\eqref{eq:grad}` evaluates to `I / 4`.
   - `erratum_thm1_stationary_counterexample`: on `N = M = 2` with `w = unitaryDftKernel 2`,
     `i = propagate w (cartHologram witnessTarget)`, and global minimizer `c = witnessTarget`,
     the gradient vanishes (`cartGradExact w i c 0 = 0`), so
     `Complex.arg (cartGradExact w i c 0) = 0 ≠ Complex.arg (c 0) ± π / 2` in both `ℝ` and
     `Real.Angle`.
   - `erratum_unnormalized_dft_bound_counterexample`: on `N = M = 16` with the unnormalized DFT
     kernel `unnormalizedDftKernel 16`, a realizable target intensity `|i_m|^2 = |p_m(C)|^2`
     (`C_k = 1`) and unit-modulus iterate `c_k ∈ {1, I}` yield
     `1 / ‖c 0‖ = 1 < ‖cartGradExact (unnormalizedDftKernel 16) i c 0‖`, confirming that Theorem 2
     requires the unitary DFT normalization `unitaryDftKernel N`.

## Main declarations

* `Papers.arxiv_2403_10560.joint_intended_domain_witness`: non-vacuity check jointly
  instantiating Theorems 1–2, Corollary 1, and Remark 4.
* `Papers.arxiv_2403_10560.erratum_grad_prefactor_counterexample`: counterexample to the
  `1 / (2 N^2)` prefactor in `\eqref{eq:g}` / `\eqref{eq:grad}`.
* `Papers.arxiv_2403_10560.erratum_thm1_stationary_counterexample`: counterexample to the
  unconditional phase equation in Theorem 1 (`\eqref{eq:thm1}`) at a stationary point.
* `Papers.arxiv_2403_10560.erratum_unnormalized_dft_bound_counterexample`: counterexample to
  Theorem 2 under the unnormalized DFT kernel `unnormalizedDftKernel 16`.

## Source correspondence

* `p.tex`:
  - `\label{t1}`, `\label{r4}`: `joint_intended_domain_witness`.
  - `\eqref{eq:g}`, `\eqref{eq:g'}`, `\eqref{eq:grad}`: `erratum_grad_prefactor_counterexample`.
  - `\label{t1}`, `\eqref{eq:thm1}`: `erratum_thm1_stationary_counterexample`.
  - `\label{t2}`, `\eqref{eq:thm2}`, `\label{a2}` (`\eqref{eq:ac1}`, `\eqref{eq:g_abs3}`):
    `erratum_unnormalized_dft_bound_counterexample`.

## Formalization Notes

* Formalizes the compiling counterexamples accompanying `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ZMod

namespace Papers.arxiv_2403_10560

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Target reference hologram $\boldsymbol{C} = (1, 1) \in \mathbb{C}^2$ for the `2 × 2`
unitary DFT non-vacuity witness. -/
def witnessTarget : Fin 2 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1

/-- Initial hologram $\boldsymbol{c}[0] = (1, i) \in \mathbb{C}^2$ for the `2 × 2` unitary DFT
non-vacuity witness. -/
noncomputable def witnessInit : Fin 2 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I

private lemma witnessTarget_ne_zero (k : Fin 2) : witnessTarget k ≠ 0 := by
  fin_cases k <;> simp [witnessTarget]

private lemma witnessInit_ne_zero (k : Fin 2) : witnessInit k ≠ 0 := by
  fin_cases k <;> simp [witnessInit]

private lemma witness_grad_zero_eq :
    cartGradExact (unitaryDftKernel 2)
      (propagate (unitaryDftKernel 2) (cartHologram witnessTarget)) witnessInit 0 =
      -Complex.I / 16 := by
  set w := unitaryDftKernel 2
  set i := propagate w (cartHologram witnessTarget)
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hchar1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    simpa using ZMod.stdAddChar_half_period (L := 2) (h := 1) rfl
  have hchar_neg1 : ZMod.stdAddChar (-(1 : ZMod 2)) = -1 := by
    have heq : -(1 : ZMod 2) = (1 : ZMod 2) := by decide
    rw [heq, hchar1]
  have hw00 : unitaryDftKernel 2 0 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [unitaryDftKernel_apply]
  have hw01 : unitaryDftKernel 2 0 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [unitaryDftKernel_apply]
  have hw10 : unitaryDftKernel 2 1 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [unitaryDftKernel_apply]
  have hw11 : unitaryDftKernel 2 1 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    have h1 : (((1 : Fin 2).val : ℕ) : ZMod 2) = 1 := rfl
    rw [unitaryDftKernel_apply, h1, mul_one, hchar_neg1]
    ring
  have hc0 : cartHologram witnessInit 0 = 1 := by
    simp [cartHologram_apply, witnessInit]
  have hc1 : cartHologram witnessInit 1 = Complex.I := by
    simp [cartHologram_apply, witnessInit]
  have hC0 : cartHologram witnessTarget 0 = 1 := by
    simp [cartHologram_apply, witnessTarget]
  have hC1 : cartHologram witnessTarget 1 = 1 := by
    simp [cartHologram_apply, witnessTarget]
  have hpc0 : propagate w (cartHologram witnessInit) 0 =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
    change propagate (unitaryDftKernel 2) (cartHologram witnessInit) 0 = _
    rw [propagate_apply, Fin.sum_univ_two, hw00, hw01, hc0, hc1]
    ring
  have hpc1 : propagate w (cartHologram witnessInit) 1 =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I) := by
    change propagate (unitaryDftKernel 2) (cartHologram witnessInit) 1 = _
    rw [propagate_apply, Fin.sum_univ_two, hw10, hw11, hc0, hc1]
    ring
  have hpC0 : propagate w (cartHologram witnessTarget) 0 = 2 * (Real.sqrt 2 : ℂ)⁻¹ := by
    change propagate (unitaryDftKernel 2) (cartHologram witnessTarget) 0 = _
    rw [propagate_apply, Fin.sum_univ_two, hw00, hw01, hC0, hC1]
    ring
  have hpC1 : propagate w (cartHologram witnessTarget) 1 = 0 := by
    change propagate (unitaryDftKernel 2) (cartHologram witnessTarget) 1 = 0
    rw [propagate_apply, Fin.sum_univ_two, hw10, hw11, hC0, hC1]
    ring
  have hnorm_pc0 : ‖propagate w (cartHologram witnessInit) 0‖ ^ 2 = 1 := by
    rw [hpc0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    have h1i : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [h1i]
    norm_num
  have hnorm_pc1 : ‖propagate w (cartHologram witnessInit) 1‖ ^ 2 = 1 := by
    rw [hpc1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    have h1i : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [h1i]
    norm_num
  have hnorm_i0 : ‖i 0‖ ^ 2 = 2 := by
    change ‖propagate w (cartHologram witnessTarget) 0‖ ^ 2 = 2
    rw [hpC0, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnorm_i1 : ‖i 1‖ ^ 2 = 0 := by
    change ‖propagate w (cartHologram witnessTarget) 1‖ ^ 2 = 0
    rw [hpC1, norm_zero, sq, mul_zero]
  have hstar_w00 : star (w 0 0) = (Real.sqrt 2 : ℂ)⁻¹ := by
    change star (unitaryDftKernel 2 0 0) = _
    rw [hw00, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstar_w10 : star (w 1 0) = (Real.sqrt 2 : ℂ)⁻¹ := by
    change star (unitaryDftKernel 2 1 0) = _
    rw [hw10, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstar_c0 : star (witnessInit 0) / (‖star (witnessInit 0)‖ : ℂ) = 1 := by
    simp [witnessInit]
  have hinit0 : witnessInit 0 = 1 := rfl
  rw [cartGradExact_def, Fin.sum_univ_two, hnorm_pc0, hnorm_pc1, hnorm_i0, hnorm_i1,
    hpc0, hpc1, hstar_w00, hstar_w10, hstar_c0, hinit0]
  have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← sq, inv_pow, hsqrt]
  have hterm0 : ((1 - 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)) *
      (Real.sqrt 2 : ℂ)⁻¹ * 1 = -(2 : ℂ)⁻¹ * (1 + Complex.I) := by
    have hdiff : ((1 - 2 : ℝ) : ℂ) = -1 := by norm_num
    rw [hdiff]
    calc
      (-1 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)) * (Real.sqrt 2 : ℂ)⁻¹ * 1
          = -(((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (1 + Complex.I) := by ring
      _ = -(2 : ℂ)⁻¹ * (1 + Complex.I) := by rw [hinv_sq]
  have hterm1 : ((1 - 0 : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I)) *
      (Real.sqrt 2 : ℂ)⁻¹ * 1 = (2 : ℂ)⁻¹ * (1 - Complex.I) := by
    have hdiff : ((1 - 0 : ℝ) : ℂ) = 1 := by norm_num
    rw [hdiff]
    calc
      (1 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I)) * (Real.sqrt 2 : ℂ)⁻¹ * 1
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (1 - Complex.I) := by ring
      _ = (2 : ℂ)⁻¹ * (1 - Complex.I) := by rw [hinv_sq]
  rw [hterm0, hterm1]
  have him_val : (-(2 : ℂ)⁻¹ * (1 + Complex.I) + (2 : ℂ)⁻¹ * (1 - Complex.I)).im = -1 := by
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im]
    norm_num
  rw [him_val]
  norm_num
  ring

/-- **Joint intended-domain non-vacuity witness**: on the far-field `2 × 2` unitary DFT
propagation `w = unitaryDftKernel 2`, with realizable target intensities
`i = propagate w (cartHologram witnessTarget)` and initial iterate `c₀ = witnessInit`, the
hypotheses of Theorem 1, Theorem 2, Corollary 1, and Remark 4 hold simultaneously with
non-vanishing gradient `cartGradExact w i c₀ 0 = -I / 16` and strict amplitude growth
`‖c₀ 0‖ < ‖wfcfStep w i (1 / 4) c₀ 0‖`. -/
theorem joint_intended_domain_witness :
    let w := unitaryDftKernel 2
    let i := propagate w (cartHologram witnessTarget)
    let c₀ := witnessInit
    (∀ τ n, wfcfIter w i (1 / 4) c₀ τ n ≠ 0) ∧
    (cartGradExact w i c₀ 0 ≠ 0) ∧
    ((cartGradExact w i c₀ 0 / c₀ 0).arg = Real.pi / 2 ∨
      (cartGradExact w i c₀ 0 / c₀ 0).arg = -(Real.pi / 2)) ∧
    (‖cartGradExact w i c₀ 0‖ ≤ 1 / (2 * (2 : ℝ) * ‖c₀ 0‖) ∧
      ‖cartGradExact w i c₀ 0‖ ≤ 1 / ‖c₀ 0‖) ∧
    (‖c₀ 0‖ < ‖wfcfStep w i (1 / 4) c₀ 0‖) := by
  dsimp only
  set w := unitaryDftKernel 2
  set i := propagate w (cartHologram witnessTarget)
  set c₀ := witnessInit
  have hgrad : cartGradExact w i c₀ 0 = -Complex.I / 16 := witness_grad_zero_eq
  have hgne : cartGradExact w i c₀ 0 ≠ 0 := by
    rw [hgrad]
    exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  have hne : ∀ τ n, wfcfIter w i (1 / 4) c₀ τ n ≠ 0 :=
    wfcfIter_ne_zero w i (1 / 4) witnessInit_ne_zero
  have harg := arg_cartGradExact_div_eq_pi_div_two w i hgne
  have hbnd := norm_cartGradExact_le_unitary_dft i (C := witnessTarget)
    (fun _ ↦ rfl) witnessInit_ne_zero 0
  have hstep_ne : ‖wfcfStep w i (1 / 4) c₀ 0‖ ≠ ‖c₀ 0‖ := by
    rw [ne_eq, norm_wfcfStep_eq_iff w i (by norm_num : (1 / 4 : ℝ) ≠ 0) c₀ 0]
    exact hgne
  have hstep_lt : ‖c₀ 0‖ < ‖wfcfStep w i (1 / 4) c₀ 0‖ :=
    lt_of_le_of_ne (norm_wfcfStep_ge w i (1 / 4) c₀ 0) hstep_ne.symm
  exact ⟨hne, hgne, harg, hbnd, hstep_lt⟩

end NonVacuity

/-! ### Erratum 1 Counterexample: Gradient Prefactor `1 / (2 N^2)` vs `1 / (4 N^2)` -/

section GradientPrefactorErratum

/-- `1 × 2` all-ones propagation kernel $w = (1, 1)$ used for the gradient prefactor
counterexample. -/
def prefactorKernel : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- Nonzero state $\boldsymbol{c} = (1, i) \in \mathbb{C}^2$ used for the gradient prefactor
counterexample. -/
def prefactorState : Fin 2 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I

private lemma prefactorState_ne_zero (k : Fin 2) : prefactorState k ≠ 0 := by
  fin_cases k <;> simp [prefactorState]

/-- **Counterexample to the `1 / (2 N^2)` prefactor in `\eqref{eq:g}` / `\eqref{eq:grad}`**:
for `N = 2`, `M = 1`, `w = [1, 1]`, `i = [0]`, and `c = [1, I]` (all entries nonzero), the true
Wirtinger derivative of `cartLoss w i` with respect to `\bar{c}_0` is `I / 8`
(`cartGradExact w i c 0`), whereas the paper's formula `cartGradPaper w i c 0` evaluates to
`I / 4`. -/
theorem erratum_grad_prefactor_counterexample :
    let w := prefactorKernel
    let i : Fin 1 → ℂ := 0
    let c := prefactorState
    (∀ k, c k ≠ 0) ∧
    coordConjWirtinger (fun x : Fin 2 → ℂ ↦ (cartLoss w i x : ℂ)) c 0 = Complex.I / 8 ∧
    cartGradExact w i c 0 = Complex.I / 8 ∧
    cartGradPaper w i c 0 = Complex.I / 4 ∧
    cartGradPaper w i c 0 ≠ coordConjWirtinger (fun x : Fin 2 → ℂ ↦ (cartLoss w i x : ℂ)) c 0 := by
  dsimp only
  set w := prefactorKernel
  set i : Fin 1 → ℂ := 0
  set c := prefactorState
  have hp0 : propagate w (cartHologram c) 0 = 1 + Complex.I := by
    rw [propagate_apply, Fin.sum_univ_two]
    simp [w, prefactorKernel, cartHologram_apply, c, prefactorState]
  have hnorm_p0 : ‖propagate w (cartHologram c) 0‖ ^ 2 = 2 := by
    rw [hp0, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hexact : cartGradExact w i c 0 = Complex.I / 8 := by
    rw [cartGradExact_def, Fin.sum_univ_one, hnorm_p0, hp0]
    have hw00 : w 0 0 = 1 := rfl
    have hc0 : c 0 = 1 := rfl
    rw [hw00, hc0]
    simp [i]
    ring
  have hpaper : cartGradPaper w i c 0 = Complex.I / 4 := by
    rw [cartGradPaper_eq_two_mul_cartGradExact, hexact]
    ring
  have hderiv : coordConjWirtinger (fun x : Fin 2 → ℂ ↦ (cartLoss w i x : ℂ)) c 0 =
      Complex.I / 8 := by
    rw [coordConjWirtinger_cartLoss w i prefactorState_ne_zero 0, hexact]
  have hne : Complex.I / 4 ≠ Complex.I / 8 := by
    intro heq
    have hmul : (8 : ℂ) * (Complex.I / 4) = (8 : ℂ) * (Complex.I / 8) :=
      congrArg ((8 : ℂ) * ·) heq
    have hI : (2 : ℂ) * Complex.I = Complex.I := by
      calc
        (2 : ℂ) * Complex.I = (8 : ℂ) * (Complex.I / 4) := by ring
        _ = (8 : ℂ) * (Complex.I / 8) := hmul
        _ = Complex.I := by ring
    have h1 : Complex.I = 0 := by
      calc
        Complex.I = (2 : ℂ) * Complex.I - Complex.I := by ring
        _ = Complex.I - Complex.I := by rw [hI]
        _ = 0 := sub_self _
    exact Complex.I_ne_zero h1
  refine ⟨prefactorState_ne_zero, hderiv, hexact, hpaper, ?_⟩
  rw [hpaper, hderiv]
  exact hne

end GradientPrefactorErratum

/-! ### Erratum 2 Counterexample: Stationary-Point Degeneracy in Theorem 1 (`\eqref{eq:thm1}`) -/

section StationaryPointErratum

/-- **Counterexample to unconditional phase equality in Theorem 1 (`\eqref{eq:thm1}`)**:
on `N = M = 2`, `w = unitaryDftKernel 2`, `i = propagate w (cartHologram witnessTarget)`, and the
global minimizer `c = witnessTarget` (`c = (1, 1)`), every coordinate is nonzero and
`cartLoss w i c = 0`, so `cartGradExact w i c 0 = 0` and `Complex.arg (cartGradExact w i c 0) = 0`,
which equals neither `Complex.arg (c 0) + Real.pi / 2` nor `Complex.arg (c 0) - Real.pi / 2` (in
either `ℝ` or `Real.Angle`). -/
theorem erratum_thm1_stationary_counterexample :
    let w := unitaryDftKernel 2
    let i := propagate w (cartHologram witnessTarget)
    let c := witnessTarget
    (∀ k, c k ≠ 0) ∧
    cartLoss w i c = 0 ∧
    cartGradExact w i c 0 = 0 ∧
    Complex.arg (cartGradExact w i c 0) ≠ Complex.arg (c 0) + Real.pi / 2 ∧
    Complex.arg (cartGradExact w i c 0) ≠ Complex.arg (c 0) - Real.pi / 2 ∧
    (Complex.arg (cartGradExact w i c 0) : Real.Angle) ≠
      ((Complex.arg (c 0) + Real.pi / 2 : ℝ) : Real.Angle) ∧
    (Complex.arg (cartGradExact w i c 0) : Real.Angle) ≠
      ((Complex.arg (c 0) - Real.pi / 2 : ℝ) : Real.Angle) := by
  dsimp only
  set w := unitaryDftKernel 2
  set i := propagate w (cartHologram witnessTarget)
  set c := witnessTarget
  have hloss : cartLoss w i c = 0 := by
    simp [cartLoss_def, i, c]
  have hgrad : cartGradExact w i c 0 = 0 := by
    simp [cartGradExact_def, i, c]
  have hc0 : c 0 = 1 := rfl
  have harg_g : Complex.arg (cartGradExact w i c 0) = 0 := by
    rw [hgrad, Complex.arg_zero]
  have harg_c : Complex.arg (c 0) = 0 := by
    rw [hc0, Complex.arg_one]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hang_pos : (0 : Real.Angle) ≠ ((Real.pi / 2 : ℝ) : Real.Angle) := by
    intro h
    rw [eq_comm, Real.Angle.coe_eq_zero_iff] at h
    rcases h with ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hmul : (4 : ℝ) * ((k : ℝ) * (2 * Real.pi)) = (4 : ℝ) * (Real.pi / 2) :=
      congrArg ((4 : ℝ) * ·) hk
    have h8k : (8 * k : ℤ) = 2 := by
      have hr : ((8 * k : ℤ) : ℝ) * Real.pi = (2 : ℝ) * Real.pi := by
        calc
          ((8 * k : ℤ) : ℝ) * Real.pi = 4 * ((k : ℝ) * (2 * Real.pi)) := by
            push_cast
            ring
          _ = 4 * (Real.pi / 2) := hmul
          _ = (2 : ℝ) * Real.pi := by ring
      exact_mod_cast mul_right_cancel₀ hpi_pos.ne' hr
    omega
  have hang_neg : (0 : Real.Angle) ≠ ((-(Real.pi / 2) : ℝ) : Real.Angle) := by
    intro h
    apply hang_pos
    have hneg := congrArg Neg.neg h
    simpa [Real.Angle.coe_neg] using hneg
  refine ⟨witnessTarget_ne_zero, hloss, hgrad, ?_, ?_, ?_, ?_⟩
  · rw [harg_g, harg_c]
    linarith
  · rw [harg_g, harg_c]
    linarith
  · rw [harg_g, harg_c, zero_add, Real.Angle.coe_zero]
    exact hang_pos
  · rw [harg_g, harg_c, zero_sub, Real.Angle.coe_zero]
    exact hang_neg

end StationaryPointErratum

/-! ### Erratum 3 Counterexample: Theorem 2 Under Unnormalized DFT (`N = 16`) -/

section UnnormalizedDftErratum

/-- Constant unit reference hologram $C_k = 1$ on `Fin 16`. -/
def unnormTarget : Fin 16 → ℂ := fun _ ↦ 1

/-- Piecewise unit-modulus state $c_k = 1$ for $k < 8$ and $c_k = i$ for $k \ge 8$ on `Fin 16`. -/
def unnormState : Fin 16 → ℂ := fun k ↦ if k.val < 8 then 1 else Complex.I

private lemma unnormState_ne_zero (k : Fin 16) : unnormState k ≠ 0 := by
  dsimp [unnormState]
  split_ifs
  · exact one_ne_zero
  · exact Complex.I_ne_zero

private lemma cartHologram_unnormTarget (k : Fin 16) :
    cartHologram unnormTarget k = 1 := by
  simp [cartHologram_apply, unnormTarget]

private lemma cartHologram_unnormState (k : Fin 16) :
    cartHologram unnormState k = if k.val < 8 then 1 else Complex.I := by
  rw [cartHologram_apply]
  dsimp [unnormState]
  split_ifs <;> simp

private lemma star_stdAddChar_neg16 (x : ZMod 16) :
    star (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
  have hnorm : ZMod.stdAddChar (-x) * star (ZMod.stdAddChar (-x)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      (ZMod.stdAddChar (N := 16)).norm_apply, one_pow, Complex.ofReal_one]
  have hmul : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar (-x) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

private lemma prop_unnormTarget_zero :
    propagate (unnormalizedDftKernel 16) (cartHologram unnormTarget) 0 = 16 := by
  rw [propagate_apply]
  have hterm : ∀ n : Fin 16,
      unnormalizedDftKernel 16 0 n * cartHologram unnormTarget n = 1 := by
    intro n
    rw [unnormalizedDftKernel_apply, cartHologram_unnormTarget]
    have h0 : (((0 : Fin 16).val : ℕ) : ZMod 16) = 0 := rfl
    rw [h0, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  simp_rw [hterm]
  simp

private lemma prop_unnormTarget_ne_zero {m : Fin 16} (hm : m ≠ 0) :
    propagate (unnormalizedDftKernel 16) (cartHologram unnormTarget) m = 0 := by
  rw [propagate_apply]
  have hterm : ∀ n : Fin 16,
      unnormalizedDftKernel 16 m n * cartHologram unnormTarget n =
        ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * ((n.val : ℕ) : ZMod 16))) := by
    intro n
    rw [unnormalizedDftKernel_apply, cartHologram_unnormTarget, mul_one, mul_comm]
  simp_rw [hterm]
  have hsum :
      (∑ n : Fin 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * ((n.val : ℕ) : ZMod 16)))) =
      ∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t)) :=
    Fintype.sum_equiv (finEquivZMod 16) _ _ fun _ ↦ rfl
  rw [hsum]
  have hmul_w : ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) *
      (∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t))) =
      ∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod 16)) _ _ fun t ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change -((m.val : ℕ) : ZMod 16) + -(((m.val : ℕ) : ZMod 16) * t) =
      -(((m.val : ℕ) : ZMod 16) * (1 + t))
    ring
  have hw_ne : ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) ≠ 1 := by
    intro h1
    have hhom : ZMod.stdAddCharHom (-((m.val : ℕ) : ZMod 16)) = 0 := by
      ext x
      rw [ZMod.stdAddCharHom_apply, AddChar.zero_apply]
      have hx : x = ((x.val : ℕ) : ZMod 16) := (ZMod.natCast_zmod_val x).symm
      have hpow :
          ZMod.stdAddChar (((x.val : ℕ) : ZMod 16) * (-((m.val : ℕ) : ZMod 16))) =
            ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) ^ x.val := by
        rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      rw [hx, hpow, h1, one_pow]
    have hinj := ZMod.stdAddCharHom_injective (L := 16)
      (hhom.trans ZMod.stdAddCharHom_zero.symm)
    have hm0 : ((m.val : ℕ) : ZMod 16) = 0 := neg_eq_zero.mp hinj
    apply hm
    ext
    have hval := congrArg ZMod.val hm0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt, ZMod.val_zero] at hval
    exact hval
  have hmul0 : (ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) - 1) *
      (∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t))) = 0 := by
    calc
      (ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) - 1) *
          (∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t)))
          = ZMod.stdAddChar (-((m.val : ℕ) : ZMod 16)) *
              (∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t))) -
            (∑ t : ZMod 16, ZMod.stdAddChar (-(((m.val : ℕ) : ZMod 16) * t))) := by ring
      _ = 0 := sub_eq_zero.mpr hmul_w
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hw_ne)

private lemma prop_unnormState_zero :
    propagate (unnormalizedDftKernel 16) (cartHologram unnormState) 0 = 8 + 8 * Complex.I := by
  rw [propagate_apply]
  have hterm : ∀ n : Fin 16,
      unnormalizedDftKernel 16 0 n * cartHologram unnormState n =
        if n.val < 8 then 1 else Complex.I := by
    intro n
    rw [unnormalizedDftKernel_apply, cartHologram_unnormState]
    have h0 : (((0 : Fin 16).val : ℕ) : ZMod 16) = 0 := rfl
    rw [h0, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
  simp_rw [hterm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  norm_num
  ring

private lemma stdAddChar_eight_mul_odd {m : Fin 16} (hm : Odd m.val) :
    ZMod.stdAddChar (-((8 : ZMod 16) * ((m.val : ℕ) : ZMod 16))) = -1 := by
  have hhalf : ZMod.stdAddChar (8 : ZMod 16) = -1 :=
    ZMod.stdAddChar_half_period (L := 16) (h := 8) rfl
  rcases hm with ⟨r, hr⟩
  have hcast : ((m.val : ℕ) : ZMod 16) = 2 * (r : ZMod 16) + 1 := by
    rw [hr]
    push_cast
    ring
  have harg : -((8 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) = (8 : ZMod 16) := by
    rw [hcast]
    have h16 : (16 : ZMod 16) = 0 := by decide
    calc
      -((8 : ZMod 16) * (2 * (r : ZMod 16) + 1))
          = -((16 : ZMod 16) * (r : ZMod 16)) - (8 : ZMod 16) := by ring
      _ = -(0 * (r : ZMod 16)) - (8 : ZMod 16) := by rw [h16]
      _ = -((8 : ZMod 16)) := by ring
      _ = (8 : ZMod 16) := by decide
  rw [harg, hhalf]

private lemma zmod16_neg_val (m : Fin 16) :
    (((-m).val : ℕ) : ZMod 16) = -((m.val : ℕ) : ZMod 16) := by
  rw [Fin.val_neg]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), Nat.cast_sub m.isLt.le]
    have h16 : ((16 : ℕ) : ZMod 16) = 0 := by decide
    rw [h16, zero_sub]

private lemma prop_unnormState_split {k : Fin 16} (hk : Odd k.val) :
    propagate (unnormalizedDftKernel 16) (cartHologram unnormState) k =
      (1 - Complex.I) *
        ∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((k.val : ℕ) : ZMod 16))) := by
  rw [propagate_apply]
  let e : Fin 8 ⊕ Fin 8 ≃ Fin 16 :=
    { toFun := Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨j.val + 8, by omega⟩)
      invFun := fun n ↦ if h : n.val < 8 then Sum.inl ⟨n.val, h⟩
        else Sum.inr ⟨n.val - 8, by omega⟩
      left_inv := by
        intro x
        rcases x with j | j <;> simp
      right_inv := by
        intro n
        by_cases h : n.val < 8
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext
          dsimp
          omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  have h1 : ∀ j : Fin 8,
      unnormalizedDftKernel 16 k (e (Sum.inl j)) *
        cartHologram unnormState (e (Sum.inl j)) =
        ZMod.stdAddChar (-((j.val : ZMod 16) * ((k.val : ℕ) : ZMod 16))) := by
    intro j
    simp [unnormalizedDftKernel_apply, unnormState, e, j.isLt]
  have h2 : ∀ j : Fin 8,
      unnormalizedDftKernel 16 k (e (Sum.inr j)) *
        cartHologram unnormState (e (Sum.inr j)) =
        (-Complex.I) * ZMod.stdAddChar (-((j.val : ZMod 16) * ((k.val : ℕ) : ZMod 16))) := by
    intro j
    rw [unnormalizedDftKernel_apply, cartHologram_unnormState]
    dsimp [e]
    have harg : -(((j.val + 8 : ℕ) : ZMod 16) * ((k.val : ℕ) : ZMod 16)) =
        (-((j.val : ZMod 16) * ((k.val : ℕ) : ZMod 16))) +
          (-((8 : ZMod 16) * ((k.val : ℕ) : ZMod 16))) := by
      push_cast
      ring
    rw [harg, AddChar.map_add_eq_mul, stdAddChar_eight_mul_odd hk]
    ring
  simp_rw [h1, h2]
  rw [← Finset.mul_sum]
  ring

private lemma odd_half_sum_re {m : Fin 16} (hm : Odd m.val) :
    (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))).re = 1 := by
  rw [Fin.sum_univ_eight]
  have h0 : (ZMod.stdAddChar (-(((0 : Fin 8).val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))).re =
      1 := by
    simp
  have h4 : (ZMod.stdAddChar (-(((4 : Fin 8).val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))).re =
      0 := by
    have harg : -(((4 : Fin 8).val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) =
        -((4 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := rfl
    rw [harg]
    rcases hm with ⟨r, hr⟩
    have hcast : ((m.val : ℕ) : ZMod 16) = 2 * (r : ZMod 16) + 1 := by
      rw [hr]
      push_cast
      ring
    have h4m : -((4 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) =
        (8 : ZMod 16) * (r : ZMod 16) + (12 : ZMod 16) := by
      rw [hcast]
      have h16 : (16 : ZMod 16) = 0 := by decide
      calc
        -((4 : ZMod 16) * (2 * (r : ZMod 16) + 1))
            = -((8 : ZMod 16) * (r : ZMod 16)) - (4 : ZMod 16) := by ring
        _ = (8 : ZMod 16) * (r : ZMod 16) - (16 : ZMod 16) * (r : ZMod 16) +
              (12 : ZMod 16) - (16 : ZMod 16) := by ring
        _ = (8 : ZMod 16) * (r : ZMod 16) + (12 : ZMod 16) := by rw [h16]; ring
    rw [h4m, AddChar.map_add_eq_mul]
    have h8r : ZMod.stdAddChar ((8 : ZMod 16) * (r : ZMod 16)) = 1 ∨
        ZMod.stdAddChar ((8 : ZMod 16) * (r : ZMod 16)) = -1 := by
      have hsq : ZMod.stdAddChar ((8 : ZMod 16) * (r : ZMod 16)) ^ 2 = 1 := by
        rw [sq, ← AddChar.map_add_eq_mul]
        have h16r : (8 : ZMod 16) * (r : ZMod 16) + (8 : ZMod 16) * (r : ZMod 16) = 0 := by
          have h16 : (16 : ZMod 16) = 0 := by decide
          calc
            (8 : ZMod 16) * (r : ZMod 16) + (8 : ZMod 16) * (r : ZMod 16)
                = (16 : ZMod 16) * (r : ZMod 16) := by ring
            _ = 0 := by rw [h16, zero_mul]
        rw [h16r, AddChar.map_zero_eq_one]
      exact sq_eq_one_iff.mp hsq
    have h12 : ZMod.stdAddChar (12 : ZMod 16) = -Complex.I := by
      have h8 : ZMod.stdAddChar (8 : ZMod 16) = -1 :=
        ZMod.stdAddChar_half_period (L := 16) (h := 8) rfl
      have h12_eq : ZMod.stdAddChar (12 : ZMod 16) = -ZMod.stdAddChar (4 : ZMod 16) := by
        have h12_sum : (12 : ZMod 16) = 8 + 4 := by decide
        rw [h12_sum, AddChar.map_add_eq_mul, h8, neg_one_mul]
      have h1_def : ZMod.stdAddChar (1 : ZMod 16) =
          Complex.exp (2 * Real.pi * Complex.I / 16) := by
        rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
        have hv1 : ZMod.val (1 : ZMod 16) = 1 := rfl
        rw [hv1]
        push_cast
        ring_nf
      have h4_pow : ZMod.stdAddChar (4 : ZMod 16) = ZMod.stdAddChar (1 : ZMod 16) ^ 4 := by
        have h4_1 : (4 : ZMod 16) = 1 + 1 + 1 + 1 := by decide
        rw [h4_1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      rw [h12_eq, h4_pow, h1_def, ← Complex.exp_nat_mul]
      have harg_pi : (4 : ℕ) * (2 * Real.pi * Complex.I / 16) = (Real.pi / 2 : ℝ) * Complex.I := by
        push_cast
        ring
      rw [harg_pi, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    rcases h8r with hpos | hneg
    · simp [hpos, h12]
    · simp [hneg, h12]
  have hpair : ∀ (a b : Fin 8), a.val + b.val = 8 →
      (ZMod.stdAddChar (-((a.val : ZMod 16) * ((m.val : ℕ) : ZMod 16))) +
        ZMod.stdAddChar (-((b.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))).re = 0 := by
    intro a b hab
    have hb_cast : (b.val : ZMod 16) = (8 : ZMod 16) - (a.val : ZMod 16) := by
      have h1 : ((a.val + b.val : ℕ) : ZMod 16) = (8 : ZMod 16) := by rw [hab]; rfl
      push_cast at h1
      exact eq_sub_of_add_eq' h1
    have harg_b : -((b.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) =
        (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) +
          ((a.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by
      rw [hb_cast]
      have h16 : (16 : ZMod 16) = 0 := by decide
      calc
        -(((8 : ZMod 16) - (a.val : ZMod 16)) * ((m.val : ℕ) : ZMod 16))
            = (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) -
                (16 : ZMod 16) * ((m.val : ℕ) : ZMod 16) +
                ((a.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by ring
        _ = (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) +
              ((a.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by rw [h16]; ring
    have h8m : ZMod.stdAddChar ((8 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) = -1 := by
      have heq : (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) =
          -((8 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by
        have h16 : (16 : ZMod 16) = 0 := by decide
        calc
          (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16)
              = (16 : ZMod 16) * ((m.val : ℕ) : ZMod 16) -
                  (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) := by ring
          _ = 0 - (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) := by rw [h16, zero_mul]
          _ = -((8 : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := zero_sub _
      rw [heq, stdAddChar_eight_mul_odd hm]
    rw [harg_b, AddChar.map_add_eq_mul, h8m, neg_one_mul, ← star_stdAddChar_neg16]
    simp
  simp only [Complex.add_re]
  have h17 := hpair 1 7 (by decide)
  have h26 := hpair 2 6 (by decide)
  have h35 := hpair 3 5 (by decide)
  simp only [Complex.add_re] at h17 h26 h35
  linarith

private lemma odd_neg_val {m : Fin 16} (hm : Odd m.val) : Odd (-m).val := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
  rcases hm with ⟨r, hr⟩
  refine ⟨7 - r, ?_⟩
  have hlt := m.isLt
  omega

private lemma norm_prop_unnormState_neg_odd {m : Fin 16} (hm : Odd m.val) :
    ‖propagate (unnormalizedDftKernel 16) (cartHologram unnormState) (-m)‖ =
      ‖propagate (unnormalizedDftKernel 16) (cartHologram unnormState) m‖ := by
  rw [prop_unnormState_split (odd_neg_val hm), prop_unnormState_split hm]
  have hconj_sum :
      (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * (((-m).val : ℕ) : ZMod 16)))) =
        star (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zmod16_neg_val, mul_neg, neg_neg, ← star_stdAddChar_neg16]
  rw [hconj_sum, norm_mul, norm_mul, norm_star]

private lemma prop_unnormState_odd_pair {m : Fin 16} (hm : Odd m.val) :
    (propagate (unnormalizedDftKernel 16) (cartHologram unnormState) m +
      propagate (unnormalizedDftKernel 16) (cartHologram unnormState) (-m)).im = -2 := by
  rw [prop_unnormState_split hm, prop_unnormState_split (odd_neg_val hm)]
  have hconj_sum :
      (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * (((-m).val : ℕ) : ZMod 16)))) =
        star (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zmod16_neg_val, mul_neg, neg_neg, ← star_stdAddChar_neg16]
  rw [hconj_sum]
  set S := ∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))
  have hsum_re : S + star S = ((2 * S.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hre_S : S.re = 1 := odd_half_sum_re hm
  have hprod : (1 - Complex.I) * S + (1 - Complex.I) * star S = (1 - Complex.I) * (S + star S) := by
    ring
  rw [hprod, hsum_re, hre_S]
  simp [Complex.sub_im, Complex.mul_im]

private lemma prop_unnormState_one_ne_zero :
    propagate (unnormalizedDftKernel 16) (cartHologram unnormState) 1 ≠ 0 := by
  have hodd : Odd (1 : Fin 16).val := ⟨0, rfl⟩
  rw [prop_unnormState_split hodd]
  set S := ∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * (((1 : Fin 16).val : ℕ) : ZMod 16)))
  have hre : S.re = 1 := odd_half_sum_re hodd
  have him_le : S.im ≤ 0 := by
    dsimp [S]
    rw [Complex.im_sum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hmul1 : -((j.val : ZMod 16) * ((1 : ℕ) : ZMod 16)) = -(j.val : ZMod 16) := by simp
    rw [hmul1, ← star_stdAddChar_neg16, Complex.star_def, Complex.conj_im, Left.neg_nonpos_iff]
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, neg_neg]
    have hval_j : ZMod.val (j.val : ZMod 16) = j.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j.val < 16)]
    rw [hval_j]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (16 : ℕ) =
        ((2 * Real.pi * (j.val : ℝ) / 16 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
    have hpi : 0 < Real.pi := Real.pi_pos
    refine Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * (j.val : ℝ) / 16)
      (div_nonneg (by positivity) (by norm_num)) ?_
    have hj7 : (j.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    nlinarith
  intro h0
  have him0 := congrArg Complex.im h0
  rw [Complex.zero_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, hre] at him0
  linarith

/-- **Counterexample to Theorem 2 (`\eqref{eq:thm2}`) under unnormalized DFT propagation**:
for `N = M = 16`, `w = unnormalizedDftKernel 16`, realizable target intensity
`i = propagate w (cartHologram unnormTarget)` (`unnormTarget _ = 1`), and unit-modulus iterate
`c = unnormState` (`c_k = 1` for `k < 8` and `c_k = I` for `k ≥ 8`), every coordinate satisfies
`‖c n‖ = 1` (`1 / ‖c 0‖ = 1`), yet `1 < ‖cartGradExact w i c 0‖`. -/
theorem erratum_unnormalized_dft_bound_counterexample :
    let w := unnormalizedDftKernel 16
    let i := propagate w (cartHologram unnormTarget)
    let c := unnormState
    (∀ k, c k ≠ 0) ∧
    (∀ m, ‖i m‖ ^ 2 = ‖propagate w (cartHologram unnormTarget) m‖ ^ 2) ∧
    (1 / ‖c 0‖ = 1) ∧
    (1 / ‖c 0‖ < ‖cartGradExact w i c 0‖) := by
  dsimp only
  set w := unnormalizedDftKernel 16
  set i := propagate w (cartHologram unnormTarget)
  set c := unnormState
  have hc0_norm : ‖c 0‖ = 1 := by simp [c, unnormState]
  have hdiv1 : 1 / ‖c 0‖ = 1 := by rw [hc0_norm, div_one]
  let f : Fin 16 → ℝ := fun m ↦
    (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) *
      (propagate w (cartHologram c) m * star (w m 0) *
        (star (c 0) / (‖star (c 0)‖ : ℂ))).im
  have hf_simpl : ∀ m : Fin 16,
      f m = (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) *
        (propagate w (cartHologram c) m).im := by
    intro m
    have hw0 : star (w m 0) = 1 := by
      change star (unnormalizedDftKernel 16 m 0) = 1
      rw [unnormalizedDftKernel_apply]
      have h0 : (((0 : Fin 16).val : ℕ) : ZMod 16) = 0 := rfl
      rw [h0, zero_mul, neg_zero, AddChar.map_zero_eq_one, star_one]
    have hc0 : star (c 0) / (‖star (c 0)‖ : ℂ) = 1 := by simp [c, unnormState]
    change (‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2) *
      (propagate w (cartHologram c) m * star (w m 0) *
        (star (c 0) / (‖star (c 0)‖ : ℂ))).im = _
    rw [hw0, hc0, mul_one, mul_one]
  have hf0 : f 0 = -1024 := by
    rw [hf_simpl 0, prop_unnormState_zero]
    change (‖8 + 8 * Complex.I‖ ^ 2 -
      ‖propagate (unnormalizedDftKernel 16) (cartHologram unnormTarget) 0‖ ^ 2) *
      (8 + 8 * Complex.I).im = -1024
    rw [prop_unnormTarget_zero]
    have hn1 : ‖8 + 8 * Complex.I‖ ^ 2 = 128 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    have hn2 : ‖(16 : ℂ)‖ ^ 2 = 256 := by norm_num
    rw [hn1, hn2]
    simp
    norm_num
  have hf_even_ne : ∀ m : Fin 16, m ≠ 0 → Even m.val → f m = 0 := by
    intro m hm hev
    rw [hf_simpl m]
    have hi0 : i m = 0 := prop_unnormTarget_ne_zero hm
    have hp0 : propagate w (cartHologram c) m = 0 := by
      change propagate (unnormalizedDftKernel 16) (cartHologram unnormState) m = 0
      rw [propagate_apply]
      let e : Fin 8 ⊕ Fin 8 ≃ Fin 16 :=
        { toFun := Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨j.val + 8, by omega⟩)
          invFun := fun n ↦ if h : n.val < 8 then Sum.inl ⟨n.val, h⟩
            else Sum.inr ⟨n.val - 8, by omega⟩
          left_inv := by
            intro x
            rcases x with j | j <;> simp
          right_inv := by
            intro n
            by_cases h : n.val < 8
            · simp [h]
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext
              dsimp
              omega }
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      rcases hev with ⟨r, hr⟩
      have h8m : (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) = 0 := by
        have hcast : ((m.val : ℕ) : ZMod 16) = 2 * (r : ZMod 16) := by
          rw [hr]
          push_cast
          ring
        have h16 : (16 : ZMod 16) = 0 := by decide
        rw [hcast]
        calc
          (8 : ZMod 16) * (2 * (r : ZMod 16)) = (16 : ZMod 16) * (r : ZMod 16) := by ring
          _ = 0 := by rw [h16, zero_mul]
      have h1 : ∀ j : Fin 8,
          unnormalizedDftKernel 16 m (e (Sum.inl j)) *
            cartHologram unnormState (e (Sum.inl j)) =
            ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16))) := by
        intro j
        simp [unnormalizedDftKernel_apply, unnormState, e, j.isLt]
      have h2 : ∀ j : Fin 8,
          unnormalizedDftKernel 16 m (e (Sum.inr j)) *
            cartHologram unnormState (e (Sum.inr j)) =
            Complex.I * ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16))) := by
        intro j
        rw [unnormalizedDftKernel_apply, cartHologram_unnormState]
        dsimp [e]
        have harg : -(((j.val + 8 : ℕ) : ZMod 16) * ((m.val : ℕ) : ZMod 16)) =
            -((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by
          push_cast
          calc
            -(((j.val : ZMod 16) + 8) * ((m.val : ℕ) : ZMod 16))
                = -((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) -
                    (8 : ZMod 16) * ((m.val : ℕ) : ZMod 16) := by ring
            _ = -((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)) := by rw [h8m, sub_zero]
        rw [harg, mul_comm]
      simp_rw [h1, h2]
      rw [← Finset.mul_sum]
      have hsum8 :
          (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) = 0 := by
        have hmul_w : ZMod.stdAddChar (-(2 * (r : ZMod 16))) *
            (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) =
            ∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16))) := by
          rw [Finset.mul_sum]
          have hcast : ((m.val : ℕ) : ZMod 16) = 2 * (r : ZMod 16) := by
            rw [hr]
            push_cast
            ring
          refine Fintype.sum_equiv (Equiv.addLeft (1 : Fin 8)) _ _ fun j ↦ ?_
          rw [← AddChar.map_add_eq_mul]
          congr 1
          have hj_step :
              (((Equiv.addLeft (1 : Fin 8) j).val : ℕ) : ZMod 16) * (2 * (r : ZMod 16)) =
                (2 * (r : ZMod 16)) + (j.val : ZMod 16) * (2 * (r : ZMod 16)) := by
            fin_cases j <;> (dsimp; push_cast; ring)
            have h16 : (16 : ZMod 16) = 0 := by decide
            rw [h16, mul_zero]
          rw [hcast, hj_step]
          ring
        have hw_ne : ZMod.stdAddChar (-(2 * (r : ZMod 16))) ≠ 1 := by
          intro h1
          have hhom : ZMod.stdAddCharHom (-(2 * (r : ZMod 16))) = 0 := by
            ext x
            rw [ZMod.stdAddCharHom_apply, AddChar.zero_apply]
            have hx : x = ((x.val : ℕ) : ZMod 16) := (ZMod.natCast_zmod_val x).symm
            have hpow :
                ZMod.stdAddChar (((x.val : ℕ) : ZMod 16) * (-(2 * (r : ZMod 16)))) =
                  ZMod.stdAddChar (-(2 * (r : ZMod 16))) ^ x.val := by
              rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
            rw [hx, hpow, h1, one_pow]
          have hinj := ZMod.stdAddCharHom_injective (L := 16)
            (hhom.trans ZMod.stdAddCharHom_zero.symm)
          have hr0 : 2 * (r : ZMod 16) = 0 := neg_eq_zero.mp hinj
          apply hm
          ext
          have hm0 : ((m.val : ℕ) : ZMod 16) = 0 := by
            rw [hr]
            push_cast
            rw [← two_mul]
            exact hr0
          have hval := congrArg ZMod.val hm0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt, ZMod.val_zero] at hval
          exact hval
        have hmul0 : (ZMod.stdAddChar (-(2 * (r : ZMod 16))) - 1) *
            (∑ j : Fin 8,
              ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) = 0 := by
          calc
            (ZMod.stdAddChar (-(2 * (r : ZMod 16))) - 1) *
                (∑ j : Fin 8, ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16))))
                = ZMod.stdAddChar (-(2 * (r : ZMod 16))) *
                    (∑ j : Fin 8,
                      ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) -
                  (∑ j : Fin 8,
                    ZMod.stdAddChar (-((j.val : ZMod 16) * ((m.val : ℕ) : ZMod 16)))) := by ring
            _ = 0 := sub_eq_zero.mpr hmul_w
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hw_ne)
      rw [hsum8, mul_zero, add_zero]
    rw [hp0, hi0]
    simp
  have hf_odd_pair : ∀ m : Fin 16, Odd m.val → f m + f (-m) ≤ 0 := by
    intro m hm
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      simp at hm
    have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm_ne
    rw [hf_simpl m, hf_simpl (-m)]
    have him_eq : i m = 0 := prop_unnormTarget_ne_zero hm_ne
    have hneg_im_eq : i (-m) = 0 := prop_unnormTarget_ne_zero hneg_ne
    rw [him_eq, hneg_im_eq]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    have hnorm_neg : ‖propagate w (cartHologram c) (-m)‖ ^ 2 =
        ‖propagate w (cartHologram c) m‖ ^ 2 := by
      rw [norm_prop_unnormState_neg_odd hm]
    rw [hnorm_neg]
    have him := prop_unnormState_odd_pair hm
    calc
      ‖propagate w (cartHologram c) m‖ ^ 2 * (propagate w (cartHologram c) m).im +
          ‖propagate w (cartHologram c) m‖ ^ 2 * (propagate w (cartHologram c) (-m)).im
          = ‖propagate w (cartHologram c) m‖ ^ 2 *
              ((propagate w (cartHologram c) m).im + (propagate w (cartHologram c) (-m)).im) := by
              ring
      _ = ‖propagate w (cartHologram c) m‖ ^ 2 * (-2) := by
            have hadd : (propagate w (cartHologram c) m).im +
                (propagate w (cartHologram c) (-m)).im = -2 := by
              simpa [Complex.add_im] using him
            rw [hadd]
      _ ≤ 0 := by nlinarith [sq_nonneg ‖propagate w (cartHologram c) m‖]
  have hf_pair_1_15 : f 1 + f 15 < 0 := by
    have hodd : Odd (1 : Fin 16).val := ⟨0, rfl⟩
    have h15 : -(1 : Fin 16) = 15 := by decide
    have hm_ne : (1 : Fin 16) ≠ 0 := by decide
    have hneg_ne : (15 : Fin 16) ≠ 0 := by decide
    rw [← h15, hf_simpl 1, hf_simpl (-(1 : Fin 16))]
    have hi1 : i 1 = 0 := prop_unnormTarget_ne_zero hm_ne
    have hi15 : i (-(1 : Fin 16)) = 0 := by
      rw [h15]
      exact prop_unnormTarget_ne_zero hneg_ne
    rw [hi1, hi15]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    have hnorm_neg : ‖propagate w (cartHologram c) (-(1 : Fin 16))‖ ^ 2 =
        ‖propagate w (cartHologram c) 1‖ ^ 2 := by
      rw [norm_prop_unnormState_neg_odd hodd]
    rw [hnorm_neg]
    have him := prop_unnormState_odd_pair hodd
    have hp1_pos : 0 < ‖propagate w (cartHologram c) 1‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr prop_unnormState_one_ne_zero) 2
    have hadd : (propagate w (cartHologram c) 1).im +
        (propagate w (cartHologram c) (-(1 : Fin 16))).im = -2 := by
      simpa [Complex.add_im] using him
    calc
      ‖propagate w (cartHologram c) 1‖ ^ 2 * (propagate w (cartHologram c) 1).im +
          ‖propagate w (cartHologram c) 1‖ ^ 2 *
            (propagate w (cartHologram c) (-(1 : Fin 16))).im
          = ‖propagate w (cartHologram c) 1‖ ^ 2 * (-2) := by rw [← mul_add, hadd]
      _ < 0 := by linarith
  have hsum_lt : (∑ m : Fin 16, f m) < -1024 := by
    have hsum_eq : (∑ m : Fin 16, f m) =
        f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
        (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, add_zero]
      rfl
    rw [hsum_eq]
    have he2 : f 2 = 0 := hf_even_ne 2 (by decide) ⟨1, rfl⟩
    have he4 : f 4 = 0 := hf_even_ne 4 (by decide) ⟨2, rfl⟩
    have he6 : f 6 = 0 := hf_even_ne 6 (by decide) ⟨3, rfl⟩
    have he8 : f 8 = 0 := hf_even_ne 8 (by decide) ⟨4, rfl⟩
    have he10 : f 10 = 0 := hf_even_ne 10 (by decide) ⟨5, rfl⟩
    have he12 : f 12 = 0 := hf_even_ne 12 (by decide) ⟨6, rfl⟩
    have he14 : f 14 = 0 := hf_even_ne 14 (by decide) ⟨7, rfl⟩
    have hp3_13 : f 3 + f 13 ≤ 0 := by
      simpa [show -(3 : Fin 16) = 13 by decide] using hf_odd_pair 3 ⟨1, rfl⟩
    have hp5_11 : f 5 + f 11 ≤ 0 := by
      simpa [show -(5 : Fin 16) = 11 by decide] using hf_odd_pair 5 ⟨2, rfl⟩
    have hp7_9 : f 7 + f 9 ≤ 0 := by
      simpa [show -(7 : Fin 16) = 9 by decide] using hf_odd_pair 7 ⟨3, rfl⟩
    linarith
  have hgrad_norm : 1 < ‖cartGradExact w i c 0‖ := by
    rw [cartGradExact_def]
    have him_eq : (∑ m : Fin 16,
        ((‖propagate w (cartHologram c) m‖ ^ 2 - ‖i m‖ ^ 2 : ℝ) : ℂ) *
          propagate w (cartHologram c) m * star (w m 0) *
            (star (c 0) / (‖star (c 0)‖ : ℂ))).im = ∑ m : Fin 16, f m := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [f]
      have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z ↦ by
        simp [Complex.mul_im]
      simp only [mul_assoc]
      rw [hr]
    rw [him_eq]
    have hunit_c0 : ‖c 0 / (‖c 0‖ : ℂ)‖ = 1 := norm_cartHologram (unnormState_ne_zero 0)
    rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I, norm_mul,
      Complex.norm_ofNat, norm_pow, Complex.norm_natCast, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      hunit_c0, hc0_norm, Complex.norm_real, Real.norm_eq_abs]
    simp only [one_div, inv_one, mul_one, Nat.cast_ofNat]
    have habs : 1024 < |∑ m : Fin 16, f m| := by
      rw [abs_of_neg (by linarith)]
      linarith
    linarith
  refine ⟨unnormState_ne_zero, fun _ ↦ rfl, hdiv1, ?_⟩
  rw [hdiv1]
  exact hgrad_norm

end UnnormalizedDftErratum

end Papers.arxiv_2403_10560

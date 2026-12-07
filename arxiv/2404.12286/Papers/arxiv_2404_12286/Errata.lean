module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.GalaponOperators
public import Papers.arxiv_2404_12286.PolynomialConjugates
public import Papers.arxiv_2404_12286.PolynomialLog
public import Papers.arxiv_2404_12286.UltraWeakTimeOperator
public import Papers.arxiv_2404_12286.UnitCircleOperators

import Mathlib.Analysis.PSeries

/-!
# Machine-Checked Counterexamples for Source Discrepancies in `arXiv:2404.12286v3`

Formal counterexamples on the paper's genuine Hilbert-space carriers (`L²(ℝ)` and `ℓ²(ℕ)`)
documenting the seven discrepancies found in the compiled LaTeX of Fumio Hiroshima and
Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`),
companion to `README.md#formalization-notes`.

## Main declarations

- `erratum_def44_sign_inconsistency`: Definition 4.4 (`CAOT2.tex` line 746) vs. Lemma 4.5
  (`\label{uag}`, line 798) and Theorem 4.9 (`\label{ang}`, lines 979, 988) — no single sign
  convention for `arctan(A)` satisfies both Lemma 4.5 and Theorem 4.9 simultaneously.
- `angleUWT1Paper`, `erratum_angleUWT1_not_sesquilinear`: the printed formula
  `𝒯_1[φ, ψ] = (1/2) {(S_1 φ, ψ) + (ψ, S_1 φ)}` (`CAOT2.tex` line 902; likewise `𝒯_{A1}` on
  line 922) fails `ℂ`-linearity in the second argument on `𝒩_1`.
- `kStepFactOpPaper`, `erratum_lemma416_kStepFactOp_annihilates_multiples`,
  `erratum_lemma416_te1_fails_literal`, `erratum_lemma417_te1_diverges_k2`,
  `erratum_lemma417_te3_diverges_k3`: in Lemma 4.17 (`\label{T7}`, `CAOT2.tex` lines 1343–1364),
  the literal `k`-step factorial product includes `f(0)` whenever `k ∣ n` (annihilating `ξ_{j k}`
  for `h_n = n`), and the hypothesis `α ∈ (0, 1)` omits the sharp convergence thresholds
  `k α < 1` for eqs. `\label{te1}`–`\label{te2}` (`k = 2, α = 1/2`) and `k α < 2` for eq.
  `\label{te3}` (`k = 3, α = 3/4`).
- `erratum_thm56_counterexample_const_two`: for `g_n = 2` (which satisfies `|g_n| > 0` for all
  `n ∈ ℕ`), the vacuum `ξ_0` lies in `D(N L_g) ∩ D(L_g N)` yet `[N, L_g] ξ_0 ≠ -i ξ_0`, refuting
  the literal statement of Theorem 5.9(1) (`\label{N_Lg}`, `CAOT2.tex` lines 1775–1780) without
  the divergence condition `∑_{n=0}^∞ |∏_{k < n} g_k|^{-2} = ∞`.
- `erratum_lemma511_eq_l2_missing_conj`: for `p(z) = (i/2) z`, Lemma 5.11 (`\label{tera1}`,
  eq. `\label{l2}`, `CAOT2.tex` line 1867) prints `-L* p'(L*) (Y_p*)⁻¹` without conjugating the
  coefficients of `p`, giving the opposite sign on `Y_p* ξ_0`.
- `erratum_thm62_counterexample_neg_half`: for `ω = -1/2 ∈ 𝔻 \ {0}` and any `m ≥ 1`,
  `D(ω - z^m, c) = {0}` for all `‖c‖ < m / 4`, refuting the literal statement of Theorem 6.2
  (`\label{Y2}`, `CAOT2.tex` lines 2019–2022) when the proof's condition `|ω - 1| < 1` is omitted.
- `erratum_cor74_xi_not_mem_domain`: for every `m ≥ 1` and `n ∈ ℕ`, the harmonic-oscillator
  eigenvector `ξ_n` does not lie in `D(log(-L^m)) = D(T_{0, m})`, showing that the evaluation
  step on `CAOT2.tex` lines 2270–2275 in the proof of Corollary 7.4 is not defined on `ξ_n`
  (while Corollary 7.4 itself holds by `opLog_neg_exp_leftShift_pow_ne`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

section Errata

/-! ### 1. Definition 4.4 / Lemma 4.5 / Theorem 4.9 Sign Inconsistency -/

/-- **Erratum 1 (`arXiv:2404.12286v3`, Def. 4.4 line 746, Lem. 4.5 line 798, Thm. 4.9 line 988)**:
On the nonzero vector `φ = e^{(1/4)(a*)²} Ω ∈ 𝒩_0` (with `f = U⁻¹ φ ∈ ℳ_0`), `S_0 φ = L_{A0} φ ≠ 0`,
so:
- with the standard `+` series `opArctan`, Lemma 4.5 (`U arctan(q⁻¹ p) U* φ = -S_0 φ`) holds while
  Theorem 4.9 (`U arctan(q⁻¹ p) U* φ = L_{A0} φ`) fails;
- with Definition 4.4's `-` series `opArctanPaper`, Theorem 4.9 (`U opH0 U* φ = L_{A0} φ`) holds
  while Lemma 4.5 (`U opH0 U* φ = -S_0 φ`) fails. -/
theorem erratum_def44_sign_inconsistency :
    ∃ φ : ell2, φ ∈ subspaceN0 ∧
      ∃ (hA : wienerItoU.symm φ ∈ (opArctan opQInvP).domain)
        (hP : wienerItoU.symm φ ∈ opH0.domain)
        (hS0 : φ ∈ opS0.domain) (hLA0 : φ ∈ opLA0.domain),
        opS0 ⟨φ, hS0⟩ = opLA0 ⟨φ, hLA0⟩ ∧
        opS0 ⟨φ, hS0⟩ ≠ 0 ∧
        wienerItoU (opArctan opQInvP ⟨wienerItoU.symm φ, hA⟩) = -opS0 ⟨φ, hS0⟩ ∧
        wienerItoU (opArctan opQInvP ⟨wienerItoU.symm φ, hA⟩) ≠ opLA0 ⟨φ, hLA0⟩ ∧
        wienerItoU (opH0 ⟨wienerItoU.symm φ, hP⟩) = opLA0 ⟨φ, hLA0⟩ ∧
        wienerItoU (opH0 ⟨wienerItoU.symm φ, hP⟩) ≠ -opS0 ⟨φ, hS0⟩ := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  let hβ := norm_ofReal_lt_one_of_mem_Ioo h0 h1
  let φ : ell2 := superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ
  have hN0 : φ ∈ subspaceN0 :=
    Submodule.subset_span ⟨0, 1 / 2, h0, h1, rfl⟩
  obtain ⟨hA, hS0, hEqA⟩ := wienerItoU_opArctan_qInvP_eq hN0
  obtain ⟨hP, hLA0, hEqP⟩ := wienerItoU_opH0_eq_opLA0 hN0
  have hS0_LA0 : opS0 ⟨φ, hS0⟩ = opLA0 ⟨φ, hLA0⟩ := opS0_eq_opLA0_on_N0 hN0
  obtain ⟨hB0, hLogB0⟩ := opLog_opB0_superCoherentVec h0 h1
  have hS0_eq : opS0 ⟨φ, hS0⟩ = ((Complex.I / 2) * (Real.log (1 / 2) : ℂ)) • φ := by
    change (Complex.I / 2) • opLog opB0 ⟨φ, hB0⟩ = _
    rw [hLogB0, smul_smul]
  have hS0_ne : opS0 ⟨φ, hS0⟩ ≠ 0 := by
    intro hzero
    have h0coord := congrArg (fun v : ell2 ↦ v 0) hzero
    rw [hS0_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at h0coord
    have hφ0 : φ 0 = 1 := by
      have h := superCoherentVec_apply_even ((1 / 2 : ℝ) : ℂ) hβ 0
      simpa [φ] using h
    rw [hφ0, mul_one] at h0coord
    have hI : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
    have hlog : Real.log (1 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h0 (by norm_num)
    exact mul_ne_zero hI (Complex.ofReal_ne_zero.mpr hlog) h0coord
  have hne_neg : -opS0 ⟨φ, hS0⟩ ≠ opS0 ⟨φ, hS0⟩ := by
    intro heq
    have h2 : (2 : ℂ) • opS0 ⟨φ, hS0⟩ = 0 := by
      rw [two_smul]
      have hadd := congrArg (fun v : ell2 ↦ v + opS0 ⟨φ, hS0⟩) heq
      simpa using hadd.symm
    exact hS0_ne ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  refine ⟨φ, hN0, hA, hP, hS0, hLA0, hS0_LA0, hS0_ne, hEqA, ?_, hEqP, ?_⟩
  · rw [hEqA, ← hS0_LA0]; exact hne_neg
  · rw [hEqP, ← hS0_LA0]; exact hne_neg.symm

/-! ### 2. Sesquilinear Slot Typo in `𝒯_1` and `𝒯_{A1}` (Lines 902 & 922) -/

/-- Literal printed formula for `𝒯_1` (`CAOT2.tex` line 902):
`𝒯_1^{paper}[φ, ψ] = (1/2) ((S_1 φ, ψ) + (ψ, S_1 φ))`. -/
@[expose]
def angleUWT1Paper (φ ψ : opS1.domain) : ℂ :=
  (2 : ℂ)⁻¹ * (⟪opS1 φ, (ψ : ell2)⟫_ℂ + ⟪(ψ : ell2), opS1 φ⟫_ℂ)

/-- **Erratum 2 (`arXiv:2404.12286v3`, lines 902 & 922)**: The printed formula
`𝒯_1[φ, ψ] = (1/2) {(S_1 φ, ψ) + (ψ, S_1 φ)}` fails `ℂ`-linearity in its second argument on `𝒩_1`
(specifically for `φ = a* e^{(1/4)(a*)²} Ω ∈ 𝒩_1` and `ψ = i φ`), violating Definition 4.6
(`\label{def-uwt}`, line 883). Replacing `(ψ, S_1 φ)` with `(φ, S_1 ψ)` yields `angleUWT1` and
restores Theorem 4.7 (`ultraWeakTimeOperator_angleUWT`, `ultraWeakTimeOperator_angleUWTL2`). -/
theorem erratum_angleUWT1_not_sesquilinear :
    ∃ φ : opS1.domain, (φ : ell2) ∈ subspaceN1 ∧
      angleUWT1Paper φ (Complex.I • φ) ≠ Complex.I * angleUWT1Paper φ φ := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  let hβ := norm_ofReal_lt_one_of_mem_Ioo h0 h1
  have hdom1 : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ ∈ (creatOp.pow 1).domain :=
    superCoherent_mem_creatOp_pow_domain ((1 / 2 : ℝ) : ℂ) hβ 1
  have hdomC : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ ∈ creatOp.domain := by
    rwa [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom1
  let v : ell2 := creatOp ⟨superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ, hdomC⟩
  have hvN1 : v ∈ subspaceN1 := by
    have heq : v = creatOp.pow 1 ⟨superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ, hdom1⟩ :=
      (linearPMap_pow_one_apply creatOp hdom1).symm
    exact Submodule.subset_span ⟨0, 1 / 2, h0, h1, heq⟩
  obtain ⟨hB1, hLogB1⟩ := opLog_opB1_creatOp_superCoherentVec h0 h1
  have hvS1 : v ∈ opS1.domain := hB1
  let φ : opS1.domain := ⟨v, hvS1⟩
  have hS1φ : opS1 φ = ((Complex.I / 2) * (Real.log (1 / 2) : ℂ)) • v := by
    change (Complex.I / 2) • opLog opB1 ⟨v, hB1⟩ = _
    rw [hLogB1, smul_smul]
  have hv_ne : v ≠ 0 := by
    intro hzero
    have h1coord := congrArg (fun x : ell2 ↦ x 1) hzero
    rw [lp.coeFn_zero, Pi.zero_apply] at h1coord
    have hcv : v 1 = (Real.sqrt 1 : ℂ) * superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ 0 := by
      dsimp only [v]; rw [creatOp_apply_succ]; simp
    have hsc0 : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ 0 = 1 := by
      have h := superCoherentVec_apply_even ((1 / 2 : ℝ) : ℂ) hβ 0
      simpa using h
    rw [hcv, hsc0, Real.sqrt_one, Complex.ofReal_one, one_mul] at h1coord
    exact one_ne_zero h1coord
  have hvv : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hdiag : angleUWT1Paper φ φ = 0 := by
    dsimp only [angleUWT1Paper]
    change (2 : ℂ)⁻¹ * (⟪opS1 φ, v⟫_ℂ + ⟪v, opS1 φ⟫_ℂ) = 0
    rw [hS1φ, inner_smul_left, inner_smul_right, hvv]
    simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    ring
  have hImag : angleUWT1Paper φ (Complex.I • φ) =
      ((Real.log (1 / 2) : ℂ) / 2) * (‖v‖ : ℂ) ^ 2 := by
    dsimp only [angleUWT1Paper]
    change (2 : ℂ)⁻¹ * (⟪opS1 φ, Complex.I • v⟫_ℂ + ⟪Complex.I • v, opS1 φ⟫_ℂ) = _
    rw [hS1φ, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hvv]
    simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((Real.log (1 / 2) : ℂ) * (‖v‖ : ℂ) ^ 2 / 2) * hI2
  refine ⟨φ, hvN1, ?_⟩
  rw [hdiag, mul_zero, hImag]
  have hlog : Real.log (1 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h0 (by norm_num)
  exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hlog) two_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hv_ne).ne'))

/-! ### 3. Lemma 4.17 (`\label{T7}`): Zero-Index Factor and `k α` Convergence Thresholds -/

/-- Literal printed definition of `f!_k(N)` (`CAOT2.tex` line 1343):
`f!_k(N) ξ_n = (∏_{m=0}^{⌊n/k⌋} f(n - k m)) ξ_n`, which includes the factor `f(0)` whenever
`k ∣ n`. -/
@[expose]
def kStepFactOpPaper (f : ℕ → ℂ) (k : ℕ) : ell2 →ₗ.[ℂ] ell2 :=
  diagOp (fun n ↦ ∏ m ∈ Finset.range (n / k + 1), f (n - k * m))

/-- **Erratum 3a (`arXiv:2404.12286v3`, Lemma 4.17 `\label{T7}`, lines 1343 & 1357–1363)**:
With the literal upper limit `m = ⌊n/k⌋` of line 1343, for `h_n = n` and every `k ≥ 1` and
`j : ℕ`, `h!_k(N) ξ_{j k} = 0`, so `h!_k(N)` annihilates the entire `k`-multiple subspace and
`h!_k(N)⁻¹` in eq. `\label{te2}` does not exist. -/
theorem erratum_lemma416_kStepFactOp_annihilates_multiples {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ∃ hmem : xi (j * k) ∈ (kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) k).domain,
      kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) k ⟨xi (j * k), hmem⟩ = 0 := by
  have hprod0 : (∏ m ∈ Finset.range ((j * k) / k + 1), ((j * k - k * m : ℕ) : ℂ)) = 0 := by
    refine Finset.prod_eq_zero (i := j) ?_ ?_
    · rw [Finset.mem_range, Nat.mul_div_cancel j (by omega : 0 < k)]; omega
    · rw [mul_comm k j, Nat.sub_self, Nat.cast_zero]
  have hmem : xi (j * k) ∈ (kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) k).domain := by
    rw [kStepFactOpPaper, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    refine summable_of_ne_finset_zero (s := {j * k}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [xi_apply, hn]
  refine ⟨hmem, ?_⟩
  ext n
  dsimp only [kStepFactOpPaper]
  rw [MeasureTheory.lpDiagonalOp_apply, lp.coeFn_zero, Pi.zero_apply, xi_apply]
  split_ifs with hn
  · subst hn; rw [hprod0, zero_mul]
  · rw [mul_zero]

private lemma smul_pow_apply {A : ell2 →ₗ.[ℂ] ell2} {c : ℂ} :
    ∀ (m : ℕ) (x : ell2) (h1 : x ∈ ((c • A).pow m).domain) (h2 : x ∈ (A.pow m).domain),
      (c • A).pow m ⟨x, h1⟩ = (c ^ m) • A.pow m ⟨x, h2⟩
  | 0, x, _, _ => by rw [pow_zero, one_smul]; rfl
  | m + 1, x, h1, h2 => by
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
    have hx1 : x ∈ (c • A).domain := LinearPMap.domainPow_succ_le_domain _ m h1
    have hx2 : x ∈ A.domain := LinearPMap.domainPow_succ_le_domain _ m h2
    have hstep : (c • A) ⟨x, hx1⟩ = c • A ⟨x, hx2⟩ := rfl
    have h2m : A ⟨x, hx2⟩ ∈ (A.pow m).domain := LinearPMap.apply_mem_domainPow h2
    have h2sm : (c • A) ⟨x, hx1⟩ ∈ (A.pow m).domain := by
      rw [hstep]; exact (A.pow m).domain.smul_mem c h2m
    rw [smul_pow_apply m _ (LinearPMap.apply_mem_domainPow h1) h2sm]
    have hsub : (⟨(c • A) ⟨x, hx1⟩, h2sm⟩ : (A.pow m).domain) = c • ⟨_, h2m⟩ :=
      Subtype.ext hstep
    rw [hsub, LinearPMap.map_smul, smul_smul, pow_succ]

private lemma prod_range_succ_mul_one :
    ∀ m : ℕ, (∏ r ∈ Finset.range m, (((r + 1) * 1 : ℕ) : ℂ)) = (m.factorial : ℂ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_range_succ_mul_one m, Nat.factorial_succ, mul_one,
      Nat.cast_mul, mul_comm]

/-- **Erratum 3b (`arXiv:2404.12286v3`, Lemma 4.17 `\label{T7}`, eq. `\label{te1}`, line 1359)**:
At `k = 1` and `α = 1/2 ∈ (0, 1)`, the literal operator `h!_1(N)` of line 1343 is identically
zero on `ℓ²(ℕ)`, so the RHS of eq. `\label{te1}` vanishes while the LHS `(log L) e^{(1/2) N L*} Ω`
is nonzero. Excluding the `0`-index factor (`kStepFactOp`) repairs `\label{te3}`, `\label{te1}`,
and `\label{te2}` (`lemma_4_16_te3`, `lemma_4_16_te1`, `lemma_4_16_te2`). -/
theorem erratum_lemma416_te1_fails_literal :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : ((1 : ℕ) : ℝ) * (1 / 2) < 1 := by norm_num
    let vh := opExp (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ 1).toLinearMap.toPMap ⊤))
      ⟨vacuum, opExp_numberOp_rightShift_mem (k := 1) le_rfl hα0 hα1⟩
    let v1 := opExp (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ 1).toLinearMap.toPMap ⊤))
      ⟨vacuum, opExp_one_rightShift_mem (k := 1) le_rfl ((1 / 2 : ℝ) : ℂ)⟩
    let L1 := (leftShift ^ 1).toLinearMap.toPMap ⊤
    let Ln1 := opComp (diagOp (fun n ↦ ((n + 1 : ℕ) : ℂ))) ((leftShift ^ 1).toLinearMap.toPMap ⊤)
    ∃ (hh : vh ∈ (opLog L1).domain) (h1 : v1 ∈ (opLog Ln1).domain)
      (hfact : opLog Ln1 ⟨v1, h1⟩ ∈ (kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) 1).domain),
      kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) 1 ⟨opLog Ln1 ⟨v1, h1⟩, hfact⟩ = 0 ∧
      opLog L1 ⟨vh, hh⟩ ≠ 0 := by
  intro hα0 hα1 vh v1 L1 Ln1
  obtain ⟨hh, h1, _, _⟩ := lemma_4_16_te1 (k := 1) le_rfl hα0 hα1
  have hzero_coeff : ∀ n : ℕ,
      (∏ m ∈ Finset.range (n / 1 + 1), ((n - 1 * m : ℕ) : ℂ)) = 0 := fun n ↦ by
    refine Finset.prod_eq_zero (i := n) ?_ ?_
    · rw [Finset.mem_range, Nat.div_one]; omega
    · simp
  have hfact : opLog Ln1 ⟨v1, h1⟩ ∈ (kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) 1).domain := by
    rw [kStepFactOpPaper, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    refine (summable_zero (α := ℝ)).congr fun n ↦ ?_
    rw [hzero_coeff n]; simp
  have hrhs0 : kStepFactOpPaper (fun n : ℕ ↦ (n : ℂ)) 1 ⟨opLog Ln1 ⟨v1, h1⟩, hfact⟩ = 0 := by
    ext n
    dsimp only [kStepFactOpPaper]
    rw [MeasureTheory.lpDiagonalOp_apply, hzero_coeff n, zero_mul, lp.coeFn_zero, Pi.zero_apply]
  have hcoord : ∀ m : ℕ, vh m = ((1 / 2 : ℝ) : ℂ) ^ m := fun m ↦ by
    dsimp only [vh]
    obtain ⟨hterms, L, hL⟩ := mem_opSeriesDomain_iff.mp
      (opExp_numberOp_rightShift_mem (k := 1) le_rfl hα0 hα1)
    have hvL : opExp (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
        ((rightShift ^ 1).toLinearMap.toPMap ⊤))
        ⟨vacuum, opExp_numberOp_rightShift_mem (k := 1) le_rfl hα0 hα1⟩ = L := hL.limUnder_eq
    rw [hvL]
    have hcont : Continuous (fun x : ell2 ↦ x m) :=
      (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply m x)
    have ht1 := (hcont.tendsto L).comp hL
    have hev : ∀ K ≥ m + 1, (∑ j ∈ Finset.range K,
        (((j.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
          ((rightShift ^ 1).toLinearMap.toPMap ⊤)).pow j) ⟨vacuum, hterms j⟩) m =
        ((1 / 2 : ℝ) : ℂ) ^ m := by
      intro K hK
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single m]
      · have hdom_m : vacuum ∈ (opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
            ((rightShift ^ 1).toLinearMap.toPMap ⊤)).domainPow m :=
          diagRightShift_pow_vacuum_mem (fun n : ℕ ↦ (n : ℂ)) 1 m
        change (((m.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) •
          opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
            ((rightShift ^ 1).toLinearMap.toPMap ⊤)).pow m ⟨vacuum, hterms m⟩) m = _
        rw [smul_pow_apply m vacuum (hterms m) hdom_m, diagRightShift_pow_vacuum_apply,
          lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, xi_apply,
          ite_eq_left rfl, mul_one, prod_range_succ_mul_one, ← mul_assoc,
          mul_comm ((m.factorial : ℂ)⁻¹), mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]
      · intro j _ hjm
        have hdom_j : vacuum ∈ (opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
            ((rightShift ^ 1).toLinearMap.toPMap ⊤)).domainPow j :=
          diagRightShift_pow_vacuum_mem (fun n : ℕ ↦ (n : ℂ)) 1 j
        change (((j.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) •
          opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
            ((rightShift ^ 1).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hterms j⟩) m = 0
        rw [smul_pow_apply j vacuum (hterms j) hdom_j, diagRightShift_pow_vacuum_apply,
          lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, xi_apply,
          ite_eq_right (by omega), mul_zero, mul_zero, mul_zero]
      · intro hm'; exact (hm' (Finset.mem_range.mpr hK)).elim
    exact tendsto_nhds_unique ht1
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun K hK ↦ (hev K hK).symm⟩))
  have hlhs_ne : opLog L1 ⟨vh, hh⟩ ≠ 0 := by
    have hL1_eig : L1 ⟨vh, by trivial⟩ = ((1 / 2 : ℝ) : ℂ) • vh := by
      change (leftShift ^ 1) vh = ((1 / 2 : ℝ) : ℂ) • vh
      ext n
      rw [pow_one, leftShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        hcoord (n + 1), hcoord n, pow_succ']
    obtain ⟨_, hlog_eq⟩ := opLog_eigenvector_real hα0 (by norm_num) (by trivial) hL1_eig
    rw [hlog_eq]
    intro hzero
    have h0' := congrArg (fun x : ell2 ↦ x 0) hzero
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hcoord 0, pow_zero, mul_one,
      lp.coeFn_zero, Pi.zero_apply] at h0'
    exact Real.log_ne_zero_of_pos_of_ne_one hα0 (by norm_num) (Complex.ofReal_eq_zero.mp h0')
  exact ⟨hh, h1, hfact, hrhs0, hlhs_ne⟩

/-- **Erratum 3c (`arXiv:2404.12286v3`, Lemma 4.17 `\label{T7}`, eqs. `\label{te1}`–`\label{te2}`,
lines 1351–1363)**:
Assuming only `α ∈ (0, 1)` does not ensure `Ω ∈ D(e^{α N (L*)^k})` when `k ≥ 2`: at `k = 2` and
`α = 1/2 ∈ (0, 1)`, the `j`-th term of `e^{(1/2) N (L*)^2} Ω` equals `ξ_{2 j}` (norm `1`), so the
series diverges in `ℓ²(ℕ)`. The sharp condition for eqs. `\label{te1}`–`\label{te2}` is
`0 < k α < 1` (`lemma_4_16_te1`, `lemma_4_16_te2`). -/
theorem erratum_lemma417_te1_diverges_k2 :
    vacuum ∉ (opExp (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ 2).toLinearMap.toPMap ⊤))).domain := by
  rintro ⟨hdom, L, hL⟩
  have hterm0 : Tendsto (fun j : ℕ ↦
      (((j.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
        ((rightShift ^ 2).toLinearMap.toPMap ⊤)).pow j) ⟨vacuum, hdom j⟩) atTop (𝓝 0) := by
    have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hprod : ∀ j : ℕ, (∏ r ∈ Finset.range j, (((r + 1) * 2 : ℕ) : ℂ)) =
      (j.factorial : ℂ) * (2 : ℂ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  have hnorm1 : ∀ j : ℕ, ‖((((j.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) •
      opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
        ((rightShift ^ 2).toLinearMap.toPMap ⊤)).pow j) ⟨vacuum, hdom j⟩ : ell2)‖ = 1 := fun j ↦ by
    have hdom_j := diagRightShift_pow_vacuum_mem (fun n : ℕ ↦ (n : ℂ)) 2 j
    change ‖((j.factorial : ℂ)⁻¹) • (((1 / 2 : ℝ) : ℂ) •
      opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
        ((rightShift ^ 2).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hdom j⟩‖ = 1
    rw [smul_pow_apply j vacuum (hdom j) hdom_j, diagRightShift_pow_vacuum_apply, hprod j,
      smul_smul, smul_smul]
    have hsc : (j.factorial : ℂ)⁻¹ * (((1 / 2 : ℝ) : ℂ) ^ j * ((j.factorial : ℂ) * 2 ^ j)) = 1 := by
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have h2 : (((1 / 2 : ℝ) : ℂ) * 2) ^ j = 1 := by norm_num
      calc (j.factorial : ℂ)⁻¹ * (((1 / 2 : ℝ) : ℂ) ^ j * ((j.factorial : ℂ) * 2 ^ j))
          = ((j.factorial : ℂ)⁻¹ * (j.factorial : ℂ)) * (((1 / 2 : ℝ) : ℂ) * 2) ^ j := by
              rw [mul_pow]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hjf, h2, mul_one]
    rw [mul_assoc, hsc, one_smul, norm_xi]
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun j ↦ (hnorm1 j).symm) (by simpa using hterm0.norm)
  norm_num at h01

/-- **Erratum 3d (`arXiv:2404.12286v3`, Lemma 4.17 `\label{T7}`, eq. `\label{te3}`,
lines 1351–1356)**:
For `k = 3`, `α = 3/4 ∈ (0, 1)`, `f_n = 1`, and `g_n = n` (satisfying `f_n g_n = n` and
`Ω ∈ D(e^{(3/4) (L*)^3})`), the vector `v_1 = e^{(3/4) (L*)^3} Ω` is a nonzero eigenvector of
`(N + 3 1) L^3` with eigenvalue `k α = 9/4 > 2`, so `‖1 - k α‖ = 5/4 > 1` and
`v_1 ∉ D(log((N + 3 1) L^3))`. The sharp condition for eq. `\label{te3}` is `0 < k α < 2`
(`lemma_4_16_te3`). -/
theorem erratum_lemma417_te3_diverges_k3 :
    let v1 := opExp (((3 / 4 : ℝ) : ℂ) • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ 3).toLinearMap.toPMap ⊤))
      ⟨vacuum, opExp_one_rightShift_mem (k := 3) (by omega) ((3 / 4 : ℝ) : ℂ)⟩
    let Lnk := opComp (diagOp (fun n ↦ ((n + 3 : ℕ) : ℂ))) ((leftShift ^ 3).toLinearMap.toPMap ⊤)
    v1 ∉ (opLog Lnk).domain := by
  intro v1 Lnk hmem
  obtain ⟨hdom, L, hL⟩ := mem_opSeriesDomain_iff.mp hmem
  have hv1_0 : v1 0 = 1 := by
    have h0 := (opExp_diagRightShift_coords (f := fun _ ↦ (1 : ℂ)) (k := 3) (by omega)
      (opExp_one_rightShift_mem (k := 3) (by omega) ((3 / 4 : ℝ) : ℂ))).1 0
    simpa only [Nat.zero_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.range_zero, Finset.prod_empty, mul_one] using h0
  obtain ⟨hLnk_dom, hLnk_ev⟩ := opExp_diagRightShift_eigenvec (f := fun _ ↦ (1 : ℂ))
    (g := fun n ↦ (n : ℂ)) (k := 3) (by omega) (fun n ↦ one_mul _)
    (opExp_one_rightShift_mem (k := 3) (by omega) ((3 / 4 : ℝ) : ℂ))
  have hpow_ev : ∀ m : ℕ, ∀ hm : v1 ∈ ((oneSubOp Lnk).pow m).domain,
      (oneSubOp Lnk).pow m ⟨v1, hm⟩ = ((-5 / 4 : ℝ) : ℂ) ^ m • v1 := by
    intro m
    induction m with
    | zero => intro _; rw [pow_zero, one_smul]; rfl
    | succ m ih =>
      intro hm
      rw [LinearPMap.pow_succ_apply]
      have h1 : oneSubOp Lnk ⟨v1, LinearPMap.domainPow_succ_le_domain _ m hm⟩ =
          ((-5 / 4 : ℝ) : ℂ) • v1 := by
        change v1 - Lnk ⟨v1, _⟩ = ((-5 / 4 : ℝ) : ℂ) • v1
        change v1 - Lnk ⟨v1, hLnk_dom⟩ = ((-5 / 4 : ℝ) : ℂ) • v1
        rw [hLnk_ev]
        change v1 - (((3 : ℕ) : ℂ) * ((3 / 4 : ℝ) : ℂ)) • v1 = ((-5 / 4 : ℝ) : ℂ) • v1
        have hsc : (1 : ℂ) - ((3 : ℕ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = ((-5 / 4 : ℝ) : ℂ) := by
          push_cast; norm_num
        conv_lhs => arg 1; rw [← one_smul ℂ v1]
        rw [← sub_smul, hsc]
      have hsub : (⟨oneSubOp Lnk ⟨v1, LinearPMap.domainPow_succ_le_domain _ m hm⟩,
          LinearPMap.apply_mem_domainPow hm⟩ : ((oneSubOp Lnk).pow m).domain) =
          ((-5 / 4 : ℝ) : ℂ) • ⟨v1, by
            have h' := LinearPMap.apply_mem_domainPow hm
            rw [h1] at h'
            have hne : ((-5 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
            have := ((oneSubOp Lnk).pow m).domain.smul_mem (((-5 / 4 : ℝ) : ℂ)⁻¹) h'
            rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this⟩ := Subtype.ext h1
      rw [hsub, LinearPMap.map_smul, ih, smul_smul, pow_succ']
  have hterm0 : Tendsto (fun m : ℕ ↦
      ((-(((m + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Lnk).pow (m + 1)) ⟨v1, hdom m⟩) atTop (𝓝 0) := by
    have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hcont : Continuous (fun x : ell2 ↦ x 0) :=
    (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply 0 x)
  have ht0 : Tendsto (fun m : ℕ ↦ ‖(((-(((m + 1 : ℕ) : ℂ)⁻¹)) •
      (oneSubOp Lnk).pow (m + 1)) ⟨v1, hdom m⟩ : ell2) 0‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, lp.coeFn_zero, Pi.zero_apply, norm_zero] using
      ((hcont.tendsto 0).comp hterm0).norm
  have hge : ∀ m : ℕ, (5 / 16 : ℝ) ≤ ‖(((-(((m + 1 : ℕ) : ℂ)⁻¹)) •
      (oneSubOp Lnk).pow (m + 1)) ⟨v1, hdom m⟩ : ell2) 0‖ := fun m ↦ by
    change (5 / 16 : ℝ) ≤ ‖((-(((m + 1 : ℕ) : ℂ)⁻¹)) •
      (oneSubOp Lnk).pow (m + 1) ⟨v1, hdom m⟩ : ell2) 0‖
    rw [hpow_ev (m + 1) (hdom m), smul_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv1_0,
      mul_one, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num]
    have hbern : 1 + (m : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ m := by
      have := one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) m
      rwa [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at this
    rw [pow_succ, ← div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast (show 0 < m + 1 by omega))]
    push_cast; nlinarith
  have hle0 : (5 / 16 : ℝ) ≤ 0 := ge_of_tendsto ht0 (Eventually.of_forall hge)
  norm_num at hle0

/-! ### 4. Missing Divergence Condition in Theorem 5.9(1) (`\label{N_Lg}`, Line 1775) -/

private lemma pmap_apply_eq {A B : ell2 →ₗ.[ℂ] ell2} (h : A = B) {x : ell2}
    (hx : x ∈ A.domain) (hx' : x ∈ B.domain) : A ⟨x, hx⟩ = B ⟨x, hx'⟩ := by
  subst h; rfl

/-- **Erratum 4 (`arXiv:2404.12286v3`, Theorem 5.9(1) `\label{N_Lg}`, lines 1772–1780)**:
The literal statement of Theorem 5.9(1) assumes only `|g_n| > 0` for all `n ∈ ℕ` and claims
`[N, L_g] = -i I` on `D(N L_g) ∩ D(L_g N)`. However, when `∑_{n=0}^∞ |∏_{k < n} g_k|^{-2} < ∞`,
the inclusion `D(N L_g) ∩ D(L_g N) ⊂ ℓ_1^2(g)` used on line 1790 fails. Specifically, for the
constant sequence `g_n = 2` (which satisfies `|g_n| = 2 > 0`), the vacuum `ξ_0` lies in
`D(N L_g) ∩ D(L_g N)` yet `[N, L_g] ξ_0 ≠ -i ξ_0` (its `0`-th coordinate is `0 ≠ -i`).
Adding `¬ Summable (fun n ↦ ‖∏ k ∈ Finset.range n, g k‖⁻¹ ^ 2)` yields the sharp repaired
statement `opComm_numberOp_genGalaponOp` (and on `ℓ_1^2(g)` directly,
`opComm_numberOp_genGalaponOp_of_tendsto_zero`). -/
theorem erratum_thm56_counterexample_const_two :
    let g : ℕ → ℂ := fun _ ↦ 2
    (∀ n : ℕ, 0 < ‖g n‖) ∧
      ∃ hmem : xi 0 ∈ (opComm numberOp (genGalaponOp g)).domain,
        opComm numberOp (genGalaponOp g) ⟨xi 0, hmem⟩ ≠ (-Complex.I) • xi 0 := by
  intro g
  refine ⟨fun _ ↦ by dsimp only [g]; norm_num, ?_⟩
  have hgL_zero : ∀ (k : ℕ), ∃ hk : xi 0 ∈ ((gShiftLeft g).pow (k + 1)).domain,
      (gShiftLeft g).pow (k + 1) ⟨xi 0, hk⟩ = 0 := by
    have h0_dom : xi 0 ∈ (gShiftLeft g).domain := by
      rw [gShiftLeft_def, opComp_domain, mem_opCompDomain_iff]
      refine ⟨trivial, ?_⟩
      rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
      simp [leftShift_xi_zero]
    have h0_val : gShiftLeft g ⟨xi 0, h0_dom⟩ = 0 := by
      ext n
      change g n * (leftShift (xi 0)) n = 0
      rw [leftShift_xi_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_one]; exact h0_dom, ?_⟩
      rw [LinearPMap.pow_succ_apply, LinearPMap.pow_zero_apply]; exact h0_val
    | succ k ih =>
      obtain ⟨hk, hk0⟩ := ih
      have hdom' : xi 0 ∈ ((gShiftLeft g).pow (k + 2)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        exact ⟨h0_dom, h0_val ▸ ((gShiftLeft g).pow (k + 1)).domain.zero_mem⟩
      refine ⟨hdom', ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have hsub : (⟨gShiftLeft g ⟨xi 0, LinearPMap.domainPow_succ_le_domain _ _ hdom'⟩,
          LinearPMap.apply_mem_domainPow hdom'⟩ : ((gShiftLeft g).pow (k + 1)).domain) = 0 :=
        Subtype.ext h0_val
      rw [hsub, ((gShiftLeft g).pow (k + 1)).map_zero]
  let TL : ℕ → ell2 →ₗ.[ℂ] ell2 := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (gShiftLeft g).pow (k + 1)
  have hL_dom : ∀ k : ℕ, xi 0 ∈ (TL k).domain := fun k ↦ (hgL_zero k).1
  have hL_tendsto : Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.range K, TL k ⟨xi 0, hL_dom k⟩) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun K ↦ ?_
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (gShiftLeft g).pow (k + 1) ⟨xi 0, (hgL_zero k).1⟩ = 0
    rw [(hgL_zero k).2, smul_zero]
  have hL_mem' : xi 0 ∈ (opSeries TL).domain :=
    mem_opSeriesDomain_iff.mpr ⟨hL_dom, 0, hL_tendsto⟩
  have hL_mem : xi 0 ∈ (opLog (oneSubOp (gShiftLeft g))).domain :=
    (opLog_oneSubOp (gShiftLeft g)).symm ▸ hL_mem'
  have hL_val : opLog (oneSubOp (gShiftLeft g)) ⟨xi 0, hL_mem⟩ = 0 := by
    rw [pmap_apply_eq (opLog_oneSubOp (gShiftLeft g)) hL_mem hL_mem']
    exact opSeries_apply_eq hL_dom hL_tendsto
  have hgR_step : ∀ (j : ℕ), ∃ hj : xi j ∈ (gShiftRight g).domain,
      gShiftRight g ⟨xi j, hj⟩ = ((2 : ℂ)⁻¹) • xi (j + 1) := fun j ↦ by
    have hj : xi j ∈ (gShiftRight g).domain := by
      rw [gShiftRight_def, opComp_domain, mem_opCompDomain_iff]
      refine ⟨?_, trivial⟩
      rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
      refine summable_of_ne_finset_zero (s := {j}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      simp [xi_apply, hn]
    refine ⟨hj, ?_⟩
    ext n
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (rightShift (diagOp (fun n ↦ (g n)⁻¹) ⟨xi j, (mem_opCompDomain_iff.mp hj).1⟩)) n =
      (2 : ℂ)⁻¹ * xi (j + 1) n
    cases n with
    | zero =>
      rw [rightShift_apply_zero, xi_apply, ite_eq_right (Nat.succ_ne_zero j).symm, mul_zero]
    | succ m =>
      rw [rightShift_apply_succ, MeasureTheory.lpDiagonalOp_apply, xi_apply, xi_apply]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · simp
  have hgR_pow : ∀ (m j : ℕ), ∃ hm : xi j ∈ ((gShiftRight g).pow m).domain,
      (gShiftRight g).pow m ⟨xi j, hm⟩ = (((2 : ℂ)⁻¹) ^ m) • xi (j + m) := by
    intro m
    induction m with
    | zero =>
      intro j
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
      rw [LinearPMap.pow_zero_apply, pow_zero, one_smul, add_zero]
    | succ m ihm =>
      intro j
      obtain ⟨hj, hj_val⟩ := hgR_step j
      obtain ⟨hm1, hm1_val⟩ := ihm (j + 1)
      have hdom' : xi j ∈ ((gShiftRight g).pow (m + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        refine ⟨hj, ?_⟩
        rw [hj_val]
        exact ((gShiftRight g).pow m).domain.smul_mem _ hm1
      refine ⟨hdom', ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have hsub : (⟨gShiftRight g ⟨xi j, LinearPMap.domainPow_succ_le_domain _ _ hdom'⟩,
          LinearPMap.apply_mem_domainPow hdom'⟩ : ((gShiftRight g).pow m).domain) =
          ((2 : ℂ)⁻¹) • ⟨xi (j + 1), hm1⟩ := Subtype.ext hj_val
      rw [hsub, ((gShiftRight g).pow m).map_smul, hm1_val, smul_smul, ← pow_succ',
        show j + 1 + m = j + (m + 1) by omega]
  have hR_summ : Summable fun k : ℕ ↦
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((2 : ℂ)⁻¹) ^ (k + 1)) • xi (k + 1) := by
    refine Summable.of_norm ?_
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_smul, norm_xi, mul_one, norm_mul, norm_neg, norm_inv, Complex.norm_natCast,
      norm_pow, norm_inv, Complex.norm_ofNat]
    have hinv : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hpow : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div, pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    calc (((k + 1 : ℕ) : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ (k + 1)
        ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul hinv hpow (by positivity) (by norm_num)
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  let v : ell2 := ∑' k : ℕ, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((2 : ℂ)⁻¹) ^ (k + 1)) • xi (k + 1)
  let TR : ℕ → ell2 →ₗ.[ℂ] ell2 := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (gShiftRight g).pow (k + 1)
  have hR_dom : ∀ k : ℕ, xi 0 ∈ (TR k).domain := fun k ↦ (hgR_pow (k + 1) 0).1
  have hR_tendsto : Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.range K, TR k ⟨xi 0, hR_dom k⟩) atTop (𝓝 v) := by
    refine hR_summ.hasSum.tendsto_sum_nat.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((2 : ℂ)⁻¹) ^ (k + 1)) • xi (k + 1) =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (gShiftRight g).pow (k + 1) ⟨xi 0, (hgR_pow (k + 1) 0).1⟩
    rw [(hgR_pow (k + 1) 0).2, zero_add, smul_smul]
  have hR_mem' : xi 0 ∈ (opSeries TR).domain :=
    mem_opSeriesDomain_iff.mpr ⟨hR_dom, v, hR_tendsto⟩
  have hR_mem : xi 0 ∈ (opLog (oneSubOp (gShiftRight g))).domain :=
    (opLog_oneSubOp (gShiftRight g)).symm ▸ hR_mem'
  have hR_val : opLog (oneSubOp (gShiftRight g)) ⟨xi 0, hR_mem⟩ = v := by
    rw [pmap_apply_eq (opLog_oneSubOp (gShiftRight g)) hR_mem hR_mem']
    exact opSeries_apply_eq hR_dom hR_tendsto
  have hv_coord : ∀ n : ℕ, v n = match n with
      | 0 => 0
      | k + 1 => (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((2 : ℂ)⁻¹) ^ (k + 1) := fun n ↦ by
    have hcont : Continuous (fun x : ell2 ↦ x n) :=
      (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
    have ht := (hcont.tendsto v).comp hR_summ.hasSum.tendsto_sum_nat
    cases n with
    | zero =>
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun K ↦ ?_)
      symm
      rw [Function.comp_apply, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply,
        ite_eq_right (Nat.succ_ne_zero k).symm, mul_zero]
    | succ m =>
      refine tendsto_nhds_unique ht
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun K hK ↦ ?_⟩))
      symm
      rw [Function.comp_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single m]
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, ite_eq_left rfl, mul_one]
      · intro k _ hkm
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply,
          ite_eq_right (by omega), mul_zero]
      · intro hm'; exact (hm' (Finset.mem_range.mpr hK)).elim
  have hLg_mem : xi 0 ∈ (genGalaponOp g).domain := ⟨hL_mem, hR_mem⟩
  have hLg_val : genGalaponOp g ⟨xi 0, hLg_mem⟩ = (-Complex.I) • v := by
    change Complex.I • (opLog (oneSubOp (gShiftLeft g)) ⟨xi 0, hL_mem⟩ -
      opLog (oneSubOp (gShiftRight g)) ⟨xi 0, hR_mem⟩) = (-Complex.I) • v
    rw [hL_val, hR_val, zero_sub, smul_neg, neg_smul]
  have hNLg_mem : genGalaponOp g ⟨xi 0, hLg_mem⟩ ∈ numberOp.domain := by
    rw [hLg_val, numberOp_def, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hgeom : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv_coord (k + 1)]
      dsimp only
      have hcancel : (((k + 1 : ℕ) : ℂ) * ((-Complex.I) *
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((2 : ℂ)⁻¹) ^ (k + 1)))) =
          Complex.I * ((2 : ℂ)⁻¹) ^ (k + 1) := by
        have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      rw [← mul_pow, ← norm_mul, hcancel, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_inv,
        Complex.norm_ofNat, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
  have hN0_mem : xi 0 ∈ numberOp.domain := xi_mem_numberOp_domain 0
  have hN0_val : numberOp ⟨xi 0, hN0_mem⟩ = 0 := by
    rw [numberOp_xi]; simp
  have hLgN_mem : numberOp ⟨xi 0, hN0_mem⟩ ∈ (genGalaponOp g).domain := by
    rw [hN0_val]; exact (genGalaponOp g).domain.zero_mem
  have hcomm_mem : xi 0 ∈ (opComm numberOp (genGalaponOp g)).domain :=
    mem_opComm_domain_iff.mpr ⟨⟨hLg_mem, hNLg_mem⟩, ⟨hN0_mem, hLgN_mem⟩⟩
  refine ⟨hcomm_mem, fun heq ↦ ?_⟩
  have h0 := congrArg (fun x : ell2 ↦ x 0) heq
  rw [opComm_apply hLg_mem hNLg_mem hN0_mem hLgN_mem, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, ite_eq_left rfl, mul_one] at h0
  have hterm1 : (numberOp ⟨genGalaponOp g ⟨xi 0, hLg_mem⟩, hNLg_mem⟩) 0 = 0 := by
    change ((0 : ℕ) : ℂ) * (genGalaponOp g ⟨xi 0, hLg_mem⟩) 0 = 0
    simp
  have hterm2 : (genGalaponOp g ⟨numberOp ⟨xi 0, hN0_mem⟩, hLgN_mem⟩) 0 = 0 := by
    have hsub : (⟨numberOp ⟨xi 0, hN0_mem⟩, hLgN_mem⟩ : (genGalaponOp g).domain) = 0 :=
      Subtype.ext hN0_val
    rw [hsub, (genGalaponOp g).map_zero, lp.coeFn_zero, Pi.zero_apply]
  rw [hterm1, hterm2, sub_zero] at h0
  exact Complex.I_ne_zero (neg_eq_zero.mp h0.symm)

/-! ### 5. Missing Condition `|ω - 1| < 1` in Theorem 6.2 (`\label{Y2}`, Line 2019) -/

/-- **Erratum 5 (`arXiv:2404.12286v3`, Theorem 6.2 `\label{Y2}`, lines 2017–2026)**:
The statement of Theorem 6.2 assumes only `ω ∈ 𝔻 \ {0}` (`0 < ‖ω‖ < 1`), omitting the condition
`‖1 - ω‖ < 1` used in the proof on line 2030. For `ω = -1/2 ∈ 𝔻 \ {0}` and any `m ≥ 1`, every
`c ∈ ℂ` with `‖c‖ < m / 4` satisfies `D(-1/2 - z^m, c) = {0}`. Adding `‖1 - ω‖ < 1` yields the
sharp repaired result `thm62_positive_repaired`. -/
theorem erratum_thm62_counterexample_neg_half {m : ℕ} (hm : 0 < m) :
    let ω : ℂ := -(1 / 2 : ℂ)
    ω ≠ 0 ∧ ‖ω‖ < 1 ∧
      ∀ c : ℂ, ‖c‖ < (m : ℝ) / 4 → ccrDomainOmega ω c m = ⊥ := by
  intro ω
  have hω_ne : ω ≠ 0 := by dsimp only [ω]; norm_num
  have hω_norm : ‖ω‖ = 1 / 2 := by
    have hrew : ω = -((1 / 2 : ℝ) : ℂ) := by dsimp only [ω]; push_cast; ring
    rw [hrew, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hω_ne, by linarith, fun c hc ↦ ?_⟩
  rw [eq_bot_iff, ccrDomainOmega_def, Submodule.span_le]
  rintro φ ⟨α, h1α, hαm, _⟩
  exfalso
  have hmc : (3 * (m : ℝ)) / 4 < ‖(m : ℂ) + c‖ := by
    have htri := norm_sub_norm_le (m : ℂ) (-c)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα_norm : ‖α ^ m‖ ≤ 1 / 6 := by
    rw [hαm, norm_mul, norm_mul, norm_inv, hω_norm]
    have hdiv : ‖c‖ * ‖(m : ℂ) + c‖⁻¹ ≤ ((m : ℝ) / 4) * ((3 * (m : ℝ)) / 4)⁻¹ := by
      refine mul_le_mul hc.le ?_ (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      exact inv_anti₀ (by positivity) hmc.le
    have hcalc : ((m : ℝ) / 4) * ((3 * (m : ℝ)) / 4)⁻¹ * (1 / 2) = 1 / 6 := by
      field_simp [hm_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1ω : ‖(1 : ℂ) - ω‖ = 3 / 2 := by
    have hrew : (1 : ℂ) - ω = ((3 / 2 : ℝ) : ℂ) := by dsimp only [ω]; push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have htri : ‖(1 : ℂ) - ω‖ - ‖α ^ m‖ ≤ ‖(1 : ℂ) - ω + α ^ m‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le ((1 : ℂ) - ω) (-(α ^ m))
  have hlt : ‖(1 : ℂ) - ω‖ - ‖α ^ m‖ < 1 := lt_of_le_of_lt htri h1α
  rw [h1ω] at hlt
  linarith [hlt, hα_norm]

/-! ### 6. Domain Gap in Proof of Corollary 7.4 (Lines 2270–2275) -/

/-- **Erratum 6 (`arXiv:2404.12286v3`, proof of Corollary 7.4, lines 2270–2275)**:
While Corollary 7.4 itself (`log(-e^{-i t m} L^m) ≠ log(e^{-i t m}) + log(-L^m)`) is true and
proved in `opLog_neg_exp_leftShift_pow_ne`, the proof on lines 2270–2275 evaluates
`T_{0, m} = (i / m) log(-L^m)` on an eigenvector `v_n = ξ_n` of `N`. However, for every `m ≥ 1`
and `n ∈ ℕ`, `ξ_n ∉ D(log(-L^m))` (and hence `ξ_n ∉ D(T_{0, m})`), because the `n`-th coordinate
of the partial sums equals `-∑_{k=1}^K 1/k → -∞`. -/
theorem erratum_cor74_xi_not_mem_domain {m : ℕ} (hm : 0 < m) (n : ℕ) :
    xi n ∉ (opLog (-(leftShift ^ m).toLinearMap.toPMap ⊤)).domain ∧
      xi n ∉ (opT 0 m).domain := by
  let B : ell2 →L[ℂ] ell2 := -(leftShift ^ m)
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  let Cclm : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 + leftShift ^ m
  have hCpow_supp : ∀ k : ℕ, ((Cclm ^ k) (xi n)) n = 1 ∧ ∀ r > n, ((Cclm ^ k) (xi n)) r = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [xi_apply], fun r hr ↦ ?_⟩
      simp [xi_apply, hr.ne']
    | succ k ih =>
      obtain ⟨ih_n, ih_gt⟩ := ih
      have hstep : ∀ r : ℕ, ((Cclm ^ (k + 1)) (xi n)) r =
          ((Cclm ^ k) (xi n)) r + ((Cclm ^ k) (xi n)) (r + m) := fun r ↦ by
        rw [pow_succ', mul_apply_eq_comp]
        change ((Cclm ^ k) (xi n) + (leftShift ^ m) ((Cclm ^ k) (xi n))) r = _
        rw [lp.coeFn_add, Pi.add_apply, leftShift_pow_apply]
      refine ⟨?_, fun r hr ↦ ?_⟩
      · rw [hstep n, ih_n, ih_gt (n + m) (by omega), add_zero]
      · rw [hstep r, ih_gt r hr, ih_gt (r + m) (by omega), add_zero]
  have hBpow_dom : ∀ (k : ℕ) (x : ell2), x ∈ ((oneSubOp Bpmap).pow k).domain := by
    intro k
    induction k with
    | zero =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨by simp [Bpmap], ih _⟩
  have hBpow_eq : ∀ (k : ℕ) (x : ell2),
      (oneSubOp Bpmap).pow k ⟨x, hBpow_dom k x⟩ = (Cclm ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [LinearPMap.pow_succ_apply, ih]
      have h1 : oneSubOp Bpmap ⟨x, by simp [Bpmap]⟩ = Cclm x := by
        change x - (-(leftShift ^ m) x) = x + (leftShift ^ m) x
        rw [sub_neg_eq_add]
      rw [h1, pow_succ, mul_apply_eq_comp]
  have hnotB : xi n ∉ (opLog Bpmap).domain := by
    rintro ⟨hdom, L, hL⟩
    have hcont : Continuous (fun x : ell2 ↦ x n) :=
      (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
    have ht1 : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨xi n, hdom k⟩) n)
        atTop (𝓝 (L n)) :=
      (hcont.tendsto L).comp hL
    have hcoord : ∀ K : ℕ,
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨xi n, hdom k⟩) n =
        -((∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) := fun K ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨xi n, hdom k⟩) n = _
      rw [hBpow_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, (hCpow_supp (k + 1)).1, mul_one]
      push_cast; ring
    have hreal : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (-(L n).re)) := by
      have hre := (Complex.continuous_re.tendsto (L n)).comp (ht1.congr hcoord)
      refine hre.neg.congr fun K ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Complex.neg_re, Complex.ofReal_re, neg_neg]
    have hsumm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹)) :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr hreal).summable
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsumm)
  have hP1 : -(leftShift ^ m).toLinearMap.toPMap ⊤ = Bpmap :=
    LinearPMap.ext (by rfl) fun _ _ _ ↦ rfl
  have hP2 : ((0 : ℂ) • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m).toLinearMap.toPMap ⊤ =
      Bpmap :=
    LinearPMap.ext (by rfl) fun x _ _ ↦ by
      change (0 : ℂ) • x - (leftShift ^ m) x = -(leftShift ^ m) x
      simp
  refine ⟨?_, ?_⟩
  · rw [hP1]; exact hnotB
  · change xi n ∉ (opLog (((0 : ℂ) • ContinuousLinearMap.id ℂ ell2 -
      leftShift ^ m).toLinearMap.toPMap ⊤)).domain
    rw [hP2]; exact hnotB

/-! ### 7. Missing Complex Conjugation in Lemma 5.11 (`\label{tera1}`, eq. `\label{l2}`) -/

/-- **Erratum 7 (`arXiv:2404.12286v3`, Lemma 5.11 `\label{tera1}`, eq. `\label{l2}`, line 1867)**:
For complex-coefficient polynomials `p`, eq. `\label{l2}` prints
`[N, log(Y_p*)] = -L* p'(L*) (Y_p*)⁻¹` without conjugating the coefficients of `p`.
For `p(z) = (i / 2) z`, all hypotheses of Lemma 5.11 hold (`Y_p = 1 - (i / 2) L` is injective and
`p(L)^k → 0` strongly), `φ = Y_p* ξ_0` lies in `D([N, log(Y_p*)])`, and
`[N, log(Y_p*)] φ = (i / 2) ξ_1` (matching the conjugated formula `lemma_5_8_right`), whereas the
literal un-conjugated RHS `-L* p'(L*) ξ_0` equals `-(i / 2) ξ_1 ≠ (i / 2) ξ_1`. -/
theorem erratum_lemma511_eq_l2_missing_conj :
    let p : Polynomial ℂ := Polynomial.C (Complex.I / 2) * Polynomial.X
    let φ : ell2 := opYpAdj p (xi 0)
    (∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0)) ∧
    Function.Injective (opYp p) ∧
    ∃ hcomm : φ ∈ (opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤))).domain,
      opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)) ⟨φ, hcomm⟩ =
        (Complex.I / 2) • xi 1 ∧
      -((rightShift * polyEvalR p.derivative) (xi 0)) = -(Complex.I / 2) • xi 1 ∧
      opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)) ⟨φ, hcomm⟩ ≠
        -((rightShift * polyEvalR p.derivative) (xi 0)) := by
  intro p φ
  have hpolyL : polyEvalL p = (Complex.I / 2) • leftShift := by
    simp only [polyEvalL_def, p, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hnorm_half : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hnorm_L : ∀ v : ell2, ‖leftShift v‖ ≤ ‖v‖ := fun v ↦ by
    have h1 := ell2_norm_sq_eq_tsum (leftShift v)
    have h2 := ell2_norm_sq_eq_tsum v
    have hle : ‖leftShift v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [h1, h2]
      have hsp := (ell2_summable_norm_sq v).sum_add_tsum_nat_add 1
      have hshift : (∑' n : ℕ, ‖leftShift v n‖ ^ 2) = ∑' n : ℕ, ‖v (n + 1)‖ ^ 2 :=
        tsum_congr fun n ↦ by rw [leftShift_apply]
      rw [hshift]
      linarith [Finset.sum_nonneg (s := Finset.range 1) (f := fun n ↦ ‖v n‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _)]
    nlinarith [norm_nonneg (leftShift v), norm_nonneg v]
  have hpowL_norm : ∀ (k : ℕ) (v : ell2), ‖(polyEvalL p ^ k) v‖ ≤ (1 / 2 : ℝ) ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp]
      set w := (polyEvalL p ^ k) v
      rw [hpolyL, FunLike.coe_smul, Pi.smul_apply, norm_smul, hnorm_half]
      calc (1 / 2 : ℝ) * ‖leftShift w‖
          ≤ (1 / 2 : ℝ) * ‖w‖ :=
            mul_le_mul_of_nonneg_left (hnorm_L _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ih v) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring
  have hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0) := fun v ↦ by
    refine squeeze_zero_norm (fun k ↦ hpowL_norm k v) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const ‖v‖
  have hinj : Function.Injective (opYp p) := opYp_injective_of_tendsto hlim
  have hconj : polyConj p = Polynomial.C (-(Complex.I / 2)) * Polynomial.X := by
    simp only [polyConj_def, p, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_div₀,
      Complex.conj_I, map_ofNat, neg_div]
  have hpolyR_conj : polyEvalR (polyConj p) = (-(Complex.I / 2)) • rightShift := by
    simp only [polyEvalR_def, hconj, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hYpAdj_eq : opYpAdj p = ContinuousLinearMap.id ℂ ell2 - polyEvalR (polyConj p) :=
    opYpAdj_eq p
  have h1sub_dom : (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).domain = ⊤ :=
    oneSubOp_domain _
  have h1sub : oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤) =
      ((-(Complex.I / 2)) • rightShift).toLinearMap.toPMap ⊤ := by
    refine LinearPMap.ext (by rw [h1sub_dom]; rfl) fun x _ _ ↦ ?_
    change x - opYpAdj p x = (-(Complex.I / 2)) • rightShift x
    rw [hYpAdj_eq, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      sub_sub_cancel, hpolyR_conj, FunLike.coe_smul, Pi.smul_apply]
  have hpow_dom : ∀ (k : ℕ) (x : ell2),
      x ∈ ((oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow k).domain := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨by rw [h1sub_dom]; exact Submodule.mem_top, ih _⟩
  have hpowR : ∀ (k : ℕ) (x : ell2)
      (hx : x ∈ ((oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow k).domain),
      (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow k ⟨x, hx⟩ =
        (-(Complex.I / 2)) ^ k • (rightShift ^ k) x := by
    intro k
    induction k with
    | zero => intro x _; simp; rfl
    | succ k ih =>
      intro x hx
      rw [LinearPMap.pow_succ_apply]
      have h1 : oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)
          ⟨x, LinearPMap.domainPow_succ_le_domain _ k hx⟩ = (-(Complex.I / 2)) • rightShift x := by
        rw [pmap_apply_eq h1sub _ Submodule.mem_top]; rfl
      have h2 := ih ((-(Complex.I / 2)) • rightShift x) (hpow_dom k _)
      have hsub : (⟨oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)
          ⟨x, LinearPMap.domainPow_succ_le_domain _ k hx⟩, LinearPMap.apply_mem_domainPow hx⟩ :
          ((oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow k).domain) =
          ⟨(-(Complex.I / 2)) • rightShift x, hpow_dom k _⟩ :=
        Subtype.ext h1
      rw [hsub, h2, map_smul, smul_smul, pow_succ, pow_succ, mul_apply_eq_comp]
  have hRxi : ∀ k m : ℕ, (rightShift ^ k) (xi m) = xi (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ', mul_apply_eq_comp, ih m, rightShift_xi, Nat.add_assoc]
  have hlog_all : ∀ x : ell2, x ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain := by
    intro x
    change x ∈ opSeriesDomain _
    rw [mem_opSeriesDomain_iff]
    refine ⟨fun k ↦ hpow_dom (k + 1) x, ?_⟩
    have hsumm : Summable fun k : ℕ ↦
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow (k + 1))
          ⟨x, hpow_dom (k + 1) x⟩ := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖x‖)
        (((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (1 / 2 : ℝ)).mul_right ‖x‖ |>.congr fun k ↦ by
            rw [pow_succ']) fun k ↦ ?_
      change ‖(-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow (k + 1) ⟨x, hpow_dom (k + 1) x⟩‖ ≤ _
      rw [hpowR, smul_smul, norm_smul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast,
        norm_pow, norm_neg, hnorm_half]
      have hinv_le : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k + 1 by omega))
      have hRnorm : ‖(rightShift ^ (k + 1)) x‖ = ‖x‖ := by
        induction k + 1 with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, norm_rightShift_apply, ihm]
      rw [hRnorm]
      calc (((k + 1 : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (k + 1)) * ‖x‖
          ≤ (1 * (1 / 2 : ℝ) ^ (k + 1)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (by positivity))
              (norm_nonneg x)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x‖ := by ring
    exact ⟨_, hsumm.hasSum.tendsto_sum_nat⟩
  have hφ_eq : φ = xi 0 + (Complex.I / 2) • xi 1 := by
    dsimp only [φ]
    rw [hYpAdj_eq, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      hpolyR_conj, FunLike.coe_smul, Pi.smul_apply, neg_smul, sub_neg_eq_add,
      rightShift_xi]
  have hφ_N : φ ∈ numberOp.domain := by
    rw [hφ_eq]
    exact numberOp.domain.add_mem (xi_mem_numberOp_domain 0)
      (numberOp.domain.smul_mem _ (xi_mem_numberOp_domain 1))
  have hlogφ_N : opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ, hlog_all φ⟩ ∈ numberOp.domain := by
    rw [numberOp_def, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hcoord_le : ∀ n : ℕ, ‖(opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ, hlog_all φ⟩) n‖ ≤
        2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
      obtain ⟨hterms, L, hL⟩ := mem_opSeriesDomain_iff.mp (hlog_all φ)
      have hval : opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ, hlog_all φ⟩ = L :=
        opSeries_apply_eq hterms hL
      rw [hval]
      have hcont : Continuous (fun x : ell2 ↦ x n) :=
        (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
      have ht := ((hcont.tendsto L).comp hL).norm
      refine le_of_tendsto ht (Eventually.of_forall fun K ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [lp.coeFn_sum, Finset.sum_apply]
      have hterm_coord : ∀ k : ℕ,
          (((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow (k + 1))
            ⟨φ, hterms k⟩) n =
          (-(((k + 1 : ℕ) : ℂ)⁻¹) * (-(Complex.I / 2)) ^ (k + 1)) *
            (xi (k + 1) n + (Complex.I / 2) * xi (k + 2) n) := fun k ↦ by
        change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp ((opYpAdj p).toLinearMap.toPMap ⊤)).pow (k + 1) ⟨φ, hterms k⟩) n = _
        rw [hpowR, smul_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ_eq, map_add, map_smul,
          hRxi, hRxi, zero_add, add_comm 1 (k + 1), lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul]
      simp_rw [hterm_coord]
      have htri : ‖∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹) * (-(Complex.I / 2)) ^ (k + 1)) *
          (xi (k + 1) n + (Complex.I / 2) * xi (k + 2) n)‖ ≤
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            ((if n = k + 1 then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * (if n = k + 2 then (1 : ℝ) else 0)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow, norm_neg,
          hnorm_half]
        have hinv_le : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k + 1 by omega))
        have hxi_le : ‖xi (k + 1) n + (Complex.I / 2) * xi (k + 2) n‖ ≤
            (if n = k + 1 then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * (if n = k + 2 then (1 : ℝ) else 0) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [xi_apply]; split_ifs <;> simp
          · rw [norm_mul, hnorm_half, xi_apply]; split_ifs <;> simp
        calc (((k + 1 : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (k + 1)) *
              ‖xi (k + 1) n + (Complex.I / 2) * xi (k + 2) n‖
            ≤ (1 * (1 / 2 : ℝ) ^ (k + 1)) *
              ((if n = k + 1 then (1 : ℝ) else 0) +
                (1 / 2 : ℝ) * (if n = k + 2 then (1 : ℝ) else 0)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (by positivity)) hxi_le
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine htri.trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * (if n = k + 1 then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ n := by
        cases n with
        | zero =>
          simp only [show ∀ k : ℕ, 0 ≠ k + 1 by omega, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
        | succ m =>
          by_cases hm : m ∈ Finset.range K
          · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by rw [ite_eq_right (by omega), mul_zero])
              (fun h ↦ (h hm).elim), ite_eq_left rfl, mul_one]
          · rw [Finset.sum_eq_zero fun k hk ↦ by
              rw [ite_eq_right (by intro heq; exact hm (by rwa [show m = k by omega])), mul_zero]]
            positivity
      have hs2 : ∑ k ∈ Finset.range K,
          (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) * (if n = k + 2 then (1 : ℝ) else 0)) ≤
          (1 / 2 : ℝ) ^ n := by
        match n with
        | 0 | 1 =>
          simp only [show ∀ k : ℕ, 0 ≠ k + 2 by omega, show ∀ k : ℕ, 1 ≠ k + 2 by omega,
            ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
        | m + 2 =>
          by_cases hm : m ∈ Finset.range K
          · rw [Finset.sum_eq_single m
              (fun k _ hkm ↦ by rw [ite_eq_right (by omega), mul_zero, mul_zero])
              (fun h ↦ (h hm).elim), ite_eq_left rfl, mul_one, ← pow_succ]
          · rw [Finset.sum_eq_zero fun k hk ↦ by
              rw [ite_eq_right (by intro heq; exact hm (by rwa [show m = k by omega])),
                mul_zero, mul_zero]]
            positivity
      linarith
    have hdom_summ : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2) * (4 * ((1 / 4 : ℝ) ^ n)) := by
      have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one (k := 2) (r := (1 / 4 : ℝ)) (by norm_num)
      exact (h1.mul_left 4).congr fun n ↦ by ring
    refine hdom_summ.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [Complex.norm_natCast]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hcoord_le n) 2
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hsq
    calc (n : ℝ) ^ 2 * ‖opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ, hlog_all φ⟩ n‖ ^ 2
        ≤ (n : ℝ) ^ 2 * (2 ^ 2 * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * (4 * (1 / 4 : ℝ) ^ n) := by norm_num
  have hcomm : φ ∈ (opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤))).domain :=
    mem_opComm_domain_iff.mpr ⟨⟨hlog_all φ, hlogφ_N⟩, ⟨hφ_N, hlog_all _⟩⟩
  have h1 : opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)) ⟨φ, hcomm⟩ =
      (Complex.I / 2) • xi 1 := by
    have hlhs := lemma_5_8_right hlim ⟨φ, hcomm⟩ (ψ := xi 0) rfl
    rw [hlhs, hconj, Polynomial.derivative_C_mul_X, polyEvalR_def, Polynomial.aeval_C,
      mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, Pi.smul_apply,
      one_apply_eq_self, map_smul, rightShift_xi, neg_smul, neg_neg]
  have h2 : -((rightShift * polyEvalR p.derivative) (xi 0)) = -(Complex.I / 2) • xi 1 := by
    rw [show p.derivative = Polynomial.C (Complex.I / 2) by
        simp only [p, Polynomial.derivative_C_mul_X],
      polyEvalR_def, Polynomial.aeval_C, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, Pi.smul_apply,
      one_apply_eq_self, map_smul, rightShift_xi, neg_smul]
  refine ⟨hlim, hinj, hcomm, h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hc := congrArg (fun x : ell2 ↦ x 1) heq
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    xi_apply, ite_eq_left rfl, mul_one, mul_one] at hc
  have : Complex.I = 0 := by linear_combination hc
  exact Complex.I_ne_zero this

end Errata

end Papers.arxiv_2404_12286

end

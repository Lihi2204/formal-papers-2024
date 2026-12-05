module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_13946.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runtime of Lindblad Master Equation Evolution (`Sec. II.A` & `Appendix E`)

This module formalizes the evolution-time bounds from Section II.A (`Eq. (mix)`) and Appendix E
(`Eqs. (l1)`–`(l11)` and `Eqs. (mix1)`–`(xxt)`) of Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- **Hermitian Liouvillian case (`Eqs. (l1)`–`(l11)`)**:
  For a Hermitian matrix `L` with nonpositive eigenvalues and spectral gap `Δ_l > 0` below `0`,
  we prove the spectral evolution formula `e^{tL} v₀` (`Eqs. (l1)`–`(l2)`), the initial overlap
  formula `ζ = √(Tr(ρ_ss²) / Tr(ρ₀²)) ≥ 2^{-n/2}` (`Eqs. (l3)`–`(l4)`, `Eq. (l10)`), the overlap
  lower bound `|⟨ρ_ss | ρ_t⟩| ≥ √(X / (X + Y e^{-2 Δ_l t}))` (`Eq. (l5)`), and the runtime bounds
  `t > Δ_l⁻¹ (ln(ε^{-1/2}) + ln(ζ⁻¹))` (`Eq. (l9)`) and
  `t > Δ_l⁻¹ ((ln 2 / 2) n + ln(ε^{-1/2}))` (`Eq. (l11)`).
- **General (non-Hermitian) mixing-time case (`Eqs. (mix1)`–`(xxt)`)**:
  We formalize `HasMixingTime`, prove the exact overlap decomposition (`main.tex:746-757`,
  `Eq. (xxxx)`), establish the sharp traceless Frobenius–trace-norm inequality
  `‖A‖_F² ≤ (1/2) ‖A‖₁² = 2 D(ρ, σ)²`, and deduce via the law of cosines the exact final runtime
  bound `t = k t_mix ≥ t_mix (n + log₂(ε⁻¹)) / 2 ⟹ |⟨ρ_ss | ρ_t⟩| ≥ 1 - ε` (`Eq. (xxt)`)
  without any loss of constant factor.
- **Formalization Notes (factor-of-2 discrepancy in intermediate `Eq. (xxxxx)`)**:
  We prove public counterexamples showing that `‖ρ₁ - ρ₂‖₁ ≤ 1` fails under standard trace norm
  (`= 2` for orthogonal pure states), `D(ρ₁, ρ₂) ≥ ‖ρ₁ - ρ₂‖_F` fails under trace distance
  (`1 < √2`), and intermediate `Eq. (xxxxx)` fails by a factor of `2` at `n = 1, t = t_mix`,
  paired with the sharp repair `c₁² ≤ 2 · 2^{-2k} / Tr(ρ_t²) ≤ 2^{n + 1 - 2k}`.

## Main definitions

* `Papers.arxiv_2401_13946.HasMixingTime`: semigroup mixing-time predicate (`Eq. (mix)` /
  `Eq. (mix1)`).

## Main results

* `Papers.arxiv_2401_13946.hermitian_lme_overlap_ge_of_time`,
  `hermitian_lme_runtime_nqubits`: `Eqs. (l5)`–`(l11)`.
* `Papers.arxiv_2401_13946.nonHermitian_overlap_decomp`,
  `nonHermitian_overlap_ge_of_c1_sq_le`: `main.tex:746-757` and `Eq. (xxxx)`.
* `Papers.arxiv_2401_13946.frobenius_norm_sq_le_half_traceNorm_sq_of_trace_zero`,
  `overlap_dmState_ge_one_sub_card_mul_traceDistance_sq`,
  `mixingTime_overlap_bound`: `Eq. (xxt)`.
* `Papers.arxiv_2401_13946.traceNorm_sub_density_witness_eq_two`,
  `eq_xxxxx_counterexample`, `eq_xxxxx_sharp_repair`: counterexamples and sharp repair for
  intermediate `Eq. (xxxxx)`.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Matrix.Norms.Frobenius

variable {ι : Type*}

/-! ### Hermitian Liouvillian evolution (`Appendix E Eqs. (l1)`–`(l11)`) -/

private theorem exp_hermitian_smul_eq_spectral [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℂ} (hH : L.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • L) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun a ↦ Complex.exp ((t * hH.eigenvalues a : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop)
  have hUunit : IsUnit U := by
    refine ⟨⟨U, Uᴴ, hU2, hU1⟩, rfl⟩
  have hUinv : U⁻¹ = Uᴴ := by
    rw [Matrix.inv_eq_right_inv hU2]
  have hL : (t : ℂ) • L =
      U * diagonal (fun a ↦ ((t * hH.eigenvalues a : ℝ) : ℂ)) * U⁻¹ := by
    have hspec : L = U * diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) * Uᴴ := by
      have hs := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_assoc,
        Function.comp_def] using hs
    calc (t : ℂ) • L
        = (t : ℂ) • (U * diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) * Uᴴ) :=
          congrArg ((t : ℂ) • ·) hspec
      _ = U * ((t : ℂ) • diagonal (fun a ↦ (hH.eigenvalues a : ℂ))) * U⁻¹ := by
          rw [hUinv, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * diagonal (fun a ↦ ((t * hH.eigenvalues a : ℝ) : ℂ)) * U⁻¹ := by
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp [Complex.ofReal_mul]
          · simp [hab]
  rw [hL, Matrix.exp_conj U _ hUunit, hUinv, Matrix.exp_diagonal]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab; simp [← Complex.exp_eq_exp_ℂ]
  · simp [hab]

/-- **Spectral evolution formula (`Appendix E Eqs. (l1)`–`(l2)`)**:
for Hermitian `L`, `exp(t L)` acts on any vector `v₀` by scaling each eigencomponent `a` by
`exp(t * λ_a)`. -/
theorem hermitian_exp_mulVec_inner [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℂ} (hH : L.IsHermitian) (t : ℝ) (v₀ : EuclideanSpace ℂ ι) (a : ι) :
    inner ℂ (hH.eigenvectorBasis a)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • L)) v₀) =
      Complex.exp ((t * hH.eigenvalues a : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis a) v₀ := by
  have hact : ∀ b : ι,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • L)) (hH.eigenvectorBasis b) =
        Complex.exp ((t * hH.eigenvalues b : ℝ) : ℂ) • hH.eigenvectorBasis b := by
    intro b
    have hexp := exp_hermitian_smul_eq_spectral hH t
    have hUb : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (hH.eigenvectorBasis b).ofLp =
        (ket b).ofLp := by
      ext c
      have hcol : ∀ x : ι, (hH.eigenvectorUnitary : Matrix ι ι ℂ) x c =
          (hH.eigenvectorBasis c).ofLp x := fun x ↦ by
        simp [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorBasis]
      simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, hcol, ket_apply]
      have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal c b
      rw [PiLp.inner_apply] at horth
      simpa [RCLike.inner_apply, Complex.star_def, mul_comm, eq_comm] using horth
    ext x
    rw [toEuclideanCLM_apply_ofLp, hexp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUb]
    have hDb : diagonal (fun a ↦ Complex.exp ((t * hH.eigenvalues a : ℝ) : ℂ)) *ᵥ (ket b).ofLp =
        Complex.exp ((t * hH.eigenvalues b : ℝ) : ℂ) • (ket b).ofLp := by
      ext c
      by_cases hcb : c = b <;> simp [Matrix.mulVec_diagonal, ket_apply, hcb]
    rw [hDb, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, ket_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcol : (hH.eigenvectorUnitary : Matrix ι ι ℂ) x b = (hH.eigenvectorBasis b).ofLp x := by
      simp [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorBasis]
    rw [hcol, PiLp.smul_apply, smul_eq_mul]
  have hdecomp : v₀ = ∑ b : ι, inner ℂ (hH.eigenvectorBasis b) v₀ • hH.eigenvectorBasis b :=
    (hH.eigenvectorBasis.sum_repr' v₀).symm
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, hact, inner_sum, inner_smul_right, smul_smul]
  rw [Finset.sum_eq_single a]
  · simp [hH.eigenvectorBasis.orthonormal.1 a, mul_comm]
  · intro b _ hba
    have h0 : inner ℂ (hH.eigenvectorBasis a) (hH.eigenvectorBasis b) = 0 :=
      (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal a b).trans (ite_eq_right hba.symm)
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Algebraic runtime sufficiency (`Appendix E Eqs. (l6)`–`(l9)`)**:
if `0 < ε < 1`, `0 < ζ ≤ 1`, `0 < Δ_l`, and `t > Δ_l⁻¹ * (ln(ε^{-1/2}) + ln(ζ⁻¹))`, then
`√(1 / (1 + ((1 - ζ²) / ζ²) e^{-2 Δ_l t})) > 1 - ε`. -/
theorem hermitian_algebraic_runtime_bound {Δ_l ζ ε t : ℝ}
    (hΔ : 0 < Δ_l) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : Δ_l⁻¹ * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹)) < t) :
    1 - ε < Real.sqrt (1 / (1 + (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t))) := by
  have hlog_eq : 2 * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹)) =
      Real.log (ε⁻¹ * ζ⁻¹ ^ 2) := by
    simp only [Real.log_rpow hε0, Real.log_mul (inv_ne_zero (ne_of_gt hε0))
      (pow_ne_zero 2 (inv_ne_zero (ne_of_gt hζ0))), Real.log_inv, Real.log_pow]
    ring
  have hexp_gt : ε⁻¹ * ζ⁻¹ ^ 2 < Real.exp (2 * Δ_l * t) := by
    have h2 : Real.log (ε⁻¹ * ζ⁻¹ ^ 2) < 2 * Δ_l * t := by
      have hmul := mul_lt_mul_of_pos_left ht (show 0 < 2 * Δ_l by positivity)
      have hcancel : 2 * Δ_l * (Δ_l⁻¹ * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹))) =
          2 * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹)) := by
        field_simp [ne_of_gt hΔ]
      rw [hcancel, hlog_eq] at hmul
      exact hmul
    have hpos : 0 < ε⁻¹ * ζ⁻¹ ^ 2 := by positivity
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr h2
  have hratio_lt : (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t) < ε / (1 - ε) := by
    have h1 : (1 - ζ ^ 2) / ζ ^ 2 ≤ ζ⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
      have hle : 1 - ζ ^ 2 ≤ 1 := by nlinarith
      calc (1 - ζ ^ 2) * (ζ ^ 2)⁻¹ ≤ 1 * (ζ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sq_nonneg ζ))
        _ = (ζ ^ 2)⁻¹ := one_mul _
    have h2 : Real.exp (-2 * Δ_l * t) < ε * ζ ^ 2 := by
      rw [show -2 * Δ_l * t = -(2 * Δ_l * t) by ring, Real.exp_neg]
      have hpos : 0 < ε⁻¹ * ζ⁻¹ ^ 2 := by positivity
      have hinv := inv_strictAnti₀ hpos hexp_gt
      have hsimp : (ε⁻¹ * ζ⁻¹ ^ 2)⁻¹ = ε * ζ ^ 2 := by
        field_simp [ne_of_gt hε0, ne_of_gt hζ0]
      rwa [hsimp] at hinv
    have h3 : (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t) < ε := by
      calc (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t)
          ≤ ζ⁻¹ ^ 2 * Real.exp (-2 * Δ_l * t) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ < ζ⁻¹ ^ 2 * (ε * ζ ^ 2) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε := by field_simp [ne_of_gt hζ0]
    have h4 : ε < ε / (1 - ε) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith
    exact lt_trans h3 h4
  have hden_pos : 0 < 1 + (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t) := by
    have : 0 ≤ (1 - ζ ^ 2) / ζ ^ 2 := div_nonneg (by nlinarith) (sq_nonneg _)
    positivity
  have hsq : (1 - ε) ^ 2 < 1 / (1 + (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t)) := by
    rw [lt_div_iff₀ hden_pos]
    have h1m : 0 < 1 - ε := by linarith
    have hlt2 : 1 + (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t) < 1 / (1 - ε) := by
      have : 1 + ε / (1 - ε) = 1 / (1 - ε) := by field_simp [ne_of_gt h1m]; ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt2 (sq_pos_of_pos h1m)
    have hsimp : (1 - ε) ^ 2 * (1 / (1 - ε)) = 1 - ε := by field_simp [ne_of_gt h1m]
    rw [hsimp] at hmul
    linarith
  have h1m_nonneg : 0 ≤ 1 - ε := by linarith
  rw [← Real.sqrt_sq h1m_nonneg]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- **Hermitian Liouvillian overlap and runtime bound (`Appendix E Eqs. (l5)`–`(l11)`)**:
for a Hermitian Liouvillian `L` on `ι × ι` with nonpositive spectrum and gap `Δ_l > 0`,
initial density matrix `ρ₀`, steady density matrix `ρ_ss` whose vectorization equals the
orthogonal projection of `vecRow ρ₀` onto `ker L`, and evolved vector `v_t = e^{tL} vecRow ρ₀`:
1. The initial overlap satisfies `ζ = ‖⟨ρ_ss | ρ₀⟩‖ = √(Tr(ρ_ss²) / Tr(ρ₀²))` (`Eq. (l10)`).
2. At every `t ≥ 0`, `‖⟨ρ_ss | v_t / ‖v_t‖⟩‖ ≥ √(X / (X + Y e^{-2 Δ_l t}))` (`Eq. (l5)`).
3. Whenever `0 < ε < 1` and `t > Δ_l⁻¹ (ln(ε^{-1/2}) + ln(ζ⁻¹))`, the overlap exceeds `1 - ε`
   (`Eq. (l9)`).
4. In particular, on an `n`-qubit system (`ι = Fin n → Bool`),
   `t > Δ_l⁻¹ ((ln 2 / 2) n + ln(ε^{-1/2}))` guarantees overlap `> 1 - ε` (`Eq. (l11)`). -/
theorem hermitian_lme_runtime_bound {n : ℕ}
    {L : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ}
    (hH : L.IsHermitian)
    {Δ_l : ℝ} (hΔ : 0 < Δ_l) (hgap : ∀ a, hH.eigenvalues a ≠ 0 → hH.eigenvalues a ≤ -Δ_l)
    {ρ₀ ρ_ss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ_ss : IsDensityMatrix ρ_ss)
    (hproj : ∀ a, inner ℂ (hH.eigenvectorBasis a) (vecRow ρ_ss) =
      if hH.eigenvalues a = 0 then inner ℂ (hH.eigenvectorBasis a) (vecRow ρ₀) else 0)
    {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht0 : 0 ≤ t) :
    let v_t := Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • L)) (vecRow ρ₀)
    let ζ := ‖inner ℂ (dmState ρ_ss) (dmState ρ₀)‖
    let X := purity ρ_ss
    let Y := purity ρ₀ - purity ρ_ss
    ζ = Real.sqrt (purity ρ_ss / purity ρ₀) ∧
    (2 : ℝ) ^ (-(n : ℤ)) ≤ purity ρ_ss / purity ρ₀ ∧
    Real.sqrt (X / (X + Y * Real.exp (-2 * Δ_l * t))) ≤
      ‖inner ℂ (dmState ρ_ss) (((‖v_t‖⁻¹ : ℝ) : ℂ) • v_t)‖ ∧
    (Δ_l⁻¹ * (Real.log 2 / 2 * (n : ℝ) + Real.log (ε ^ (-(1 / 2 : ℝ)))) < t →
      1 - ε < ‖inner ℂ (dmState ρ_ss) (((‖v_t‖⁻¹ : ℝ) : ℂ) • v_t)‖) := by
  intro v_t ζ X Y
  classical
  set c : (Fin n → Bool) × (Fin n → Bool) → ℂ := fun a ↦ inner ℂ (hH.eigenvectorBasis a) (vecRow ρ₀)
  have hX_pos : 0 < X := purity_pos_of_isDensityMatrix hρ_ss
  have hρ₀_pos : 0 < purity ρ₀ := purity_pos_of_isDensityMatrix hρ₀
  have hnorm_ss : ‖vecRow ρ_ss‖ = Real.sqrt X := by
    change ‖vecRow ρ_ss‖ = Real.sqrt (purity ρ_ss)
    rw [← norm_vecRow_sq_of_isHermitian hρ_ss.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_0 : ‖vecRow ρ₀‖ = Real.sqrt (purity ρ₀) := by
    rw [← norm_vecRow_sq_of_isHermitian hρ₀.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have hparseval_0 : purity ρ₀ = ∑ a, ‖c a‖ ^ 2 := by
    rw [← norm_vecRow_sq_of_isHermitian hρ₀.posSemidef.isHermitian]
    simpa [c] using (hH.eigenvectorBasis.sum_sq_norm_inner_right (vecRow ρ₀)).symm
  have hparseval_ss : X = ∑ a, if hH.eigenvalues a = 0 then ‖c a‖ ^ 2 else 0 := by
    have hp := (hH.eigenvectorBasis.sum_sq_norm_inner_right (vecRow ρ_ss)).symm
    rw [norm_vecRow_sq_of_isHermitian hρ_ss.posSemidef.isHermitian] at hp
    change purity ρ_ss = _
    rw [hp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hproj a]
    split_ifs <;> simp [c]
  have hY_eq : Y = ∑ a, if hH.eigenvalues a = 0 then 0 else ‖c a‖ ^ 2 := by
    have hYdef : Y = purity ρ₀ - X := rfl
    rw [hYdef, hparseval_0, hparseval_ss, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  have hY_nonneg : 0 ≤ Y := by
    rw [hY_eq]
    exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
  have hinner_ss_0 : inner ℂ (vecRow ρ_ss) (vecRow ρ₀) = (X : ℂ) := by
    have hb := hH.eigenvectorBasis.sum_inner_mul_inner (vecRow ρ_ss) (vecRow ρ₀)
    rw [← hb]
    have hterm : ∀ a, inner ℂ (vecRow ρ_ss) (hH.eigenvectorBasis a) *
        inner ℂ (hH.eigenvectorBasis a) (vecRow ρ₀) =
        if hH.eigenvalues a = 0 then ((‖c a‖ ^ 2 : ℝ) : ℂ) else 0 := fun a ↦ by
      rw [← inner_conj_symm, hproj a]
      split_ifs
      · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · simp
    simp_rw [hterm]
    rw [hparseval_ss]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  have hζ_eq : ζ = Real.sqrt (purity ρ_ss / purity ρ₀) := by
    simp only [ζ, dmState_eq_smul_vecRow, inner_smul_left, inner_smul_right, hinner_ss_0,
      hnorm_ss, hnorm_0, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (le_of_lt hX_pos)]
    rw [Real.sqrt_div (le_of_lt hX_pos)]
    have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
    field_simp [hsX]
    linarith
  have hratio_ge : (2 : ℝ) ^ (-(n : ℤ)) ≤ purity ρ_ss / purity ρ₀ := by
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool]
    have hlow : (2 : ℝ) ^ (-(n : ℤ)) ≤ purity ρ_ss := by
      have h1 := inv_card_le_purity hρ_ss
      rw [hcard, ← zpow_natCast, ← _root_.zpow_neg] at h1
      exact h1
    have hhigh : purity ρ₀ ≤ 1 := purity_le_one hρ₀
    rw [le_div_iff₀ hρ₀_pos]
    calc (2 : ℝ) ^ (-(n : ℤ)) * purity ρ₀ ≤ (2 : ℝ) ^ (-(n : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = (2 : ℝ) ^ (-(n : ℤ)) := mul_one _
      _ ≤ purity ρ_ss := hlow
  have hinner_ss_t : inner ℂ (vecRow ρ_ss) v_t = (X : ℂ) := by
    have hb := hH.eigenvectorBasis.sum_inner_mul_inner (vecRow ρ_ss) v_t
    rw [← hb]
    have hterm : ∀ a, inner ℂ (vecRow ρ_ss) (hH.eigenvectorBasis a) *
        inner ℂ (hH.eigenvectorBasis a) v_t =
        if hH.eigenvalues a = 0 then ((‖c a‖ ^ 2 : ℝ) : ℂ) else 0 := fun a ↦ by
      rw [← inner_conj_symm, hproj a, hermitian_exp_mulVec_inner hH t]
      split_ifs with h0
      · simp only [h0, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · simp
    simp_rw [hterm]
    rw [hparseval_ss]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  have hnorm_vt_sq : ‖v_t‖ ^ 2 ≤ X + Y * Real.exp (-2 * Δ_l * t) := by
    have hp := (hH.eigenvectorBasis.sum_sq_norm_inner_right v_t).symm
    rw [hp]
    have hterm : ∀ a, ‖inner ℂ (hH.eigenvectorBasis a) v_t‖ ^ 2 =
        ‖c a‖ ^ 2 * Real.exp (2 * t * hH.eigenvalues a) := fun a ↦ by
      rw [hermitian_exp_mulVec_inner hH t, norm_mul, Complex.norm_exp_ofReal, mul_pow,
        ← Real.exp_nat_mul]
      simp only [c, Nat.cast_ofNat]
      ring_nf
    simp_rw [hterm]
    have hsplit : ∑ a, ‖c a‖ ^ 2 * Real.exp (2 * t * hH.eigenvalues a) =
        (∑ a, if hH.eigenvalues a = 0 then ‖c a‖ ^ 2 else 0) +
          ∑ a, if hH.eigenvalues a = 0 then 0
            else ‖c a‖ ^ 2 * Real.exp (2 * t * hH.eigenvalues a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h0
      · simp [h0]
      · simp
    rw [hsplit, ← hparseval_ss, hY_eq, Finset.sum_mul]
    refine add_le_add (le_refl X) (Finset.sum_le_sum fun a _ ↦ ?_)
    split_ifs with h0
    · simp
    · have hle : 2 * t * hH.eigenvalues a ≤ -2 * Δ_l * t := by
        have hg := hgap a h0
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (sq_nonneg _)
  have hnorm_vt_pos : 0 < ‖v_t‖ := by
    by_contra hle
    push Not at hle
    have h0 : v_t = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [h0, inner_zero_right] at hinner_ss_t
    have : X = 0 := Complex.ofReal_eq_zero.mp hinner_ss_t.symm
    linarith
  have hoverlap_eq :
      ‖inner ℂ (dmState ρ_ss) (((‖v_t‖⁻¹ : ℝ) : ℂ) • v_t)‖ = Real.sqrt X / ‖v_t‖ := by
    rw [dmState_eq_smul_vecRow, inner_smul_left, inner_smul_right, hinner_ss_t, hnorm_ss,
      Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (le_of_lt hX_pos)]
    have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
    field_simp [hsX, ne_of_gt hnorm_vt_pos]
    linarith
  have hoverlap_ge :
      Real.sqrt (X / (X + Y * Real.exp (-2 * Δ_l * t))) ≤
        ‖inner ℂ (dmState ρ_ss) (((‖v_t‖⁻¹ : ℝ) : ℂ) • v_t)‖ := by
    rw [hoverlap_eq, Real.sqrt_div (le_of_lt hX_pos)]
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg X) hnorm_vt_pos ?_
    rw [← Real.sqrt_sq (le_of_lt hnorm_vt_pos)]
    exact Real.sqrt_le_sqrt hnorm_vt_sq
  refine ⟨hζ_eq, hratio_ge, hoverlap_ge, ?_⟩
  intro ht_n
  have hζ_pos : 0 < ζ := by rw [hζ_eq]; exact Real.sqrt_pos.mpr (div_pos hX_pos hρ₀_pos)
  have hζ_le1 : ζ ≤ 1 := by
    have hle := norm_inner_le_norm (𝕜 := ℂ) (dmState ρ_ss) (dmState ρ₀)
    rwa [norm_dmState_of_isDensityMatrix hρ_ss, norm_dmState_of_isDensityMatrix hρ₀, mul_one] at hle
  have hlogζ : Real.log (ζ⁻¹) ≤ Real.log 2 / 2 * (n : ℝ) := by
    have hζsq : (2 : ℝ) ^ (-(n : ℤ)) ≤ ζ ^ 2 := by
      rw [hζ_eq, Real.sq_sqrt (div_nonneg (le_of_lt hX_pos) (le_of_lt hρ₀_pos))]
      exact hratio_ge
    have hinv_le : ζ⁻¹ ^ 2 ≤ (2 : ℝ) ^ n := by
      have h1 := inv_anti₀ (show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) by positivity) hζsq
      rwa [← _root_.zpow_neg, neg_neg, zpow_natCast, ← inv_pow] at h1
    have hlog2 : Real.log (ζ⁻¹ ^ 2) ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log (by positivity) hinv_le
    rw [Real.log_pow, Real.log_pow] at hlog2
    linarith
  have ht_ζ : Δ_l⁻¹ * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹)) < t := by
    have hle : Δ_l⁻¹ * (Real.log (ε ^ (-(1 / 2 : ℝ))) + Real.log (ζ⁻¹)) ≤
        Δ_l⁻¹ * (Real.log 2 / 2 * (n : ℝ) + Real.log (ε ^ (-(1 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hΔ))
    exact lt_of_le_of_lt hle ht_n
  have halg := hermitian_algebraic_runtime_bound hΔ hζ_pos hζ_le1 hε0 hε1 ht_ζ
  have hrewrite : 1 / (1 + (1 - ζ ^ 2) / ζ ^ 2 * Real.exp (-2 * Δ_l * t)) =
      X / (X + Y * Real.exp (-2 * Δ_l * t)) := by
    have hζsq : ζ ^ 2 = X / purity ρ₀ := by
      rw [hζ_eq, Real.sq_sqrt (div_nonneg (le_of_lt hX_pos) (le_of_lt hρ₀_pos))]
    rw [hζsq]
    have hsub : (1 - X / purity ρ₀) / (X / purity ρ₀) = Y / X := by
      have hYdef : Y = purity ρ₀ - X := rfl
      rw [hYdef]
      field_simp [ne_of_gt hX_pos, ne_of_gt hρ₀_pos]
    rw [hsub]
    have hden : 0 < X + Y * Real.exp (-2 * Δ_l * t) := by positivity
    field_simp [ne_of_gt hX_pos, ne_of_gt hden]
  rw [hrewrite] at halg
  exact lt_of_lt_of_le halg hoverlap_ge

/-! ### General (non-Hermitian) mixing-time analysis (`Appendix E Eqs. (mix1)`–`(xxt)`) -/

/-- A one-parameter linear semigroup `Φ : ℝ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` has mixing time
`t_mix > 0` (`Eq. (mix)` / `Eq. (mix1)` of `arXiv:2401.13946`) if it preserves density matrices
and halves the trace norm `‖Φ(t_mix)(ρ₁ - ρ₂)‖₁ ≤ (1/2) ‖ρ₁ - ρ₂‖₁` for all density matrices
`ρ₁, ρ₂`. -/
structure HasMixingTime [Fintype ι] [DecidableEq ι]
    (Φ : ℝ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (t_mix : ℝ) : Prop where
  /-- Positivity of the mixing time. -/
  t_mix_pos : 0 < t_mix
  /-- Semigroup composition law `Φ(s + t) = Φ(s) ∘ Φ(t)` for `s, t ≥ 0`. -/
  map_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ ρ, Φ (s + t) ρ = Φ s (Φ t ρ)
  /-- Identity at `t = 0`. -/
  map_zero : ∀ ρ, Φ 0 ρ = ρ
  /-- Preservation of density matrices for `t ≥ 0`. -/
  preserves_density : ∀ t : ℝ, 0 ≤ t → ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Φ t ρ)
  /-- Contraction by `1/2` at time `t_mix` (`Eq. (mix1)`). -/
  contraction : ∀ ρ₁ ρ₂, IsDensityMatrix ρ₁ → IsDensityMatrix ρ₂ →
    (Φ t_mix (ρ₁ - ρ₂)).traceNorm ≤ (1 / 2 : ℝ) * (ρ₁ - ρ₂).traceNorm

/-- Iterating mixing-time contraction `k` times yields
`‖Φ(k t_mix)(ρ₁ - ρ₂)‖₁ ≤ 2^{-k} ‖ρ₁ - ρ₂‖₁`. -/
theorem HasMixingTime.traceNorm_le_pow [Fintype ι] [DecidableEq ι]
    {Φ : ℝ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {t_mix : ℝ} (hM : HasMixingTime Φ t_mix)
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) (k : ℕ) :
    (Φ ((k : ℝ) * t_mix) (ρ₁ - ρ₂)).traceNorm ≤ (2 : ℝ) ^ (-(k : ℤ)) * (ρ₁ - ρ₂).traceNorm := by
  induction k with
  | zero =>
    simp [hM.map_zero]
  | succ k ih =>
    have hk0 : 0 ≤ (k : ℝ) * t_mix := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hM.t_mix_pos)
    have hsplit : ((k + 1 : ℕ) : ℝ) * t_mix = t_mix + (k : ℝ) * t_mix := by push_cast; ring
    rw [hsplit, hM.map_add t_mix ((k : ℝ) * t_mix) (le_of_lt hM.t_mix_pos) hk0,
      map_sub (Φ ((k : ℝ) * t_mix))]
    have h1 := hM.preserves_density _ hk0 ρ₁ hρ₁
    have h2 := hM.preserves_density _ hk0 ρ₂ hρ₂
    calc (Φ t_mix (Φ ((k : ℝ) * t_mix) ρ₁ - Φ ((k : ℝ) * t_mix) ρ₂)).traceNorm
        ≤ (1 / 2 : ℝ) * (Φ ((k : ℝ) * t_mix) ρ₁ - Φ ((k : ℝ) * t_mix) ρ₂).traceNorm :=
          hM.contraction _ _ h1 h2
      _ = (1 / 2 : ℝ) * (Φ ((k : ℝ) * t_mix) (ρ₁ - ρ₂)).traceNorm := by rw [← map_sub]
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(k : ℤ)) * (ρ₁ - ρ₂).traceNorm) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (ρ₁ - ρ₂).traceNorm := by
          push_cast
          rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), _root_.zpow_neg_one]
          ring

/-- **Exact non-Hermitian overlap decomposition (`Appendix E main.tex:746-757`)**:
for any two distinct density matrices `ρ_t ≠ ρ_ss` on nonempty `ι`, setting
`r₀ = dmState ρ_ss`, `r₁ = dmState (ρ_t - ρ_ss)`, `c₀ = √(purity ρ_ss / purity ρ_t)`, and
`c₁ = ‖ρ_t - ρ_ss‖ / √(purity ρ_t)`:
1. `dmState ρ_t = c₀ r₀ + c₁ r₁`,
2. `c₀² + c₁² + c₀ c₁ (⟨r₀ | r₁⟩ + ⟨r₁ | r₀⟩) = 1`,
3. `|⟨r₀ | ρ_t⟩|² = 1 - c₁² (1 - |⟨r₁ | r₀⟩|²)`,
4. (`Eq. (xxxx)`) if `0 < ε ≤ 1` and `c₁² ≤ ε`, then `1 - ε ≤ |⟨r₀ | ρ_t⟩|`. -/
theorem nonHermitian_overlap_decomp [Fintype ι] [Nonempty ι]
    {ρ_t ρ_ss : Matrix ι ι ℂ} (hρt : IsDensityMatrix ρ_t) (hρss : IsDensityMatrix ρ_ss)
    (hne : ρ_t ≠ ρ_ss) :
    let r₀ := dmState ρ_ss
    let r₁ := dmState (ρ_t - ρ_ss)
    let c₀ := Real.sqrt (purity ρ_ss / purity ρ_t)
    let c₁ := ‖ρ_t - ρ_ss‖ / Real.sqrt (purity ρ_t)
    dmState ρ_t = (c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁ ∧
    c₀ ^ 2 + c₁ ^ 2 + c₀ * c₁ * (inner ℂ r₀ r₁ + inner ℂ r₁ r₀).re = 1 ∧
    ‖inner ℂ r₀ (dmState ρ_t)‖ ^ 2 = 1 - c₁ ^ 2 * (1 - ‖inner ℂ r₁ r₀‖ ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → c₁ ^ 2 ≤ ε → 1 - ε ≤ ‖inner ℂ r₀ (dmState ρ_t)‖) := by
  intro r₀ r₁ c₀ c₁
  have hpt : 0 < purity ρ_t := purity_pos_of_isDensityMatrix hρt
  have hpss : 0 < purity ρ_ss := purity_pos_of_isDensityMatrix hρss
  have hdiff_ne : ρ_t - ρ_ss ≠ 0 := sub_ne_zero.mpr hne
  have hnt : ‖vecRow ρ_t‖ = Real.sqrt (purity ρ_t) := by
    rw [← norm_vecRow_sq_of_isHermitian hρt.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have hnss : ‖vecRow ρ_ss‖ = Real.sqrt (purity ρ_ss) := by
    rw [← norm_vecRow_sq_of_isHermitian hρss.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have hndiff : ‖vecRow (ρ_t - ρ_ss)‖ = ‖ρ_t - ρ_ss‖ := norm_vecRow_eq_frobenius _
  have hndiff_pos : 0 < ‖ρ_t - ρ_ss‖ := by
    rw [← hndiff]
    exact norm_pos_iff.mpr ((vecRow_eq_zero_iff _).not.mpr hdiff_ne)
  have hdecomp : dmState ρ_t = (c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁ := by
    simp only [r₀, r₁, dmState_eq_smul_vecRow, hnt, hnss, hndiff, smul_smul, c₀, c₁,
      Real.sqrt_div (le_of_lt hpss)]
    have h1 : ((Real.sqrt (purity ρ_ss) / Real.sqrt (purity ρ_t) : ℝ) : ℂ) *
        ((Real.sqrt (purity ρ_ss))⁻¹ : ℝ) = ((Real.sqrt (purity ρ_t))⁻¹ : ℝ) := by
      have hs : Real.sqrt (purity ρ_ss) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpss)
      have hr : Real.sqrt (purity ρ_ss) / Real.sqrt (purity ρ_t) * (Real.sqrt (purity ρ_ss))⁻¹ =
          (Real.sqrt (purity ρ_t))⁻¹ := by field_simp [hs]
      simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hr
    have h2 : ((‖ρ_t - ρ_ss‖ / Real.sqrt (purity ρ_t) : ℝ) : ℂ) *
        (‖ρ_t - ρ_ss‖⁻¹ : ℝ) = ((Real.sqrt (purity ρ_t))⁻¹ : ℝ) := by
      have hr : ‖ρ_t - ρ_ss‖ / Real.sqrt (purity ρ_t) * ‖ρ_t - ρ_ss‖⁻¹ =
          (Real.sqrt (purity ρ_t))⁻¹ := by field_simp [ne_of_gt hndiff_pos]
      simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hr
    rw [h1, h2, ← smul_add, ← vecRow_add, add_sub_cancel]
  have hr₀_norm : ‖r₀‖ = 1 := norm_dmState_of_isDensityMatrix hρss
  have hr₁_norm : ‖r₁‖ = 1 := norm_dmState hdiff_ne
  have hnorm_id : c₀ ^ 2 + c₁ ^ 2 + c₀ * c₁ * (inner ℂ r₀ r₁ + inner ℂ r₁ r₀).re = 1 := by
    have h1 : ‖(c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁‖ ^ 2 = 1 := by
      rw [← hdecomp, norm_dmState_of_isDensityMatrix hρt, one_pow]
    have hexp : ‖(c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁‖ ^ 2 =
        c₀ ^ 2 + c₁ ^ 2 + c₀ * c₁ * (inner ℂ r₀ r₁ + inner ℂ r₁ r₀).re := by
      have hre : (inner ℂ ((c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁) ((c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁)).re =
          ‖(c₀ : ℂ) • r₀ + (c₁ : ℂ) • r₁‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← hre, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hr₀_norm, hr₁_norm]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_one, one_pow, Complex.one_re]
      ring
    linarith
  have hoverlap_sq :
      ‖inner ℂ r₀ (dmState ρ_t)‖ ^ 2 = 1 - c₁ ^ 2 * (1 - ‖inner ℂ r₁ r₀‖ ^ 2) := by
    have hlin : inner ℂ r₀ (dmState ρ_t) = (c₀ : ℂ) + (c₁ : ℂ) * inner ℂ r₀ r₁ := by
      rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hr₀_norm]
      simp
    have hsymm : inner ℂ r₁ r₀ = star (inner ℂ r₀ r₁) := by
      rw [← inner_conj_symm]; rfl
    have hnorm_symm : ‖inner ℂ r₁ r₀‖ = ‖inner ℂ r₀ r₁‖ := by rw [hsymm, norm_star]
    rw [hlin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnorm_symm,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hadd_re : (inner ℂ r₀ r₁ + inner ℂ r₁ r₀).re = 2 * (inner ℂ r₀ r₁).re := by
      rw [hsymm, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hadd_re] at hnorm_id
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, zero_add]
    nlinarith
  refine ⟨hdecomp, hnorm_id, hoverlap_sq, ?_⟩
  intro ε hε0 hε1 hc1
  have hcs : ‖inner ℂ r₁ r₀‖ ^ 2 ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) r₁ r₀
    rw [hr₁_norm, hr₀_norm, mul_one] at h
    nlinarith [norm_nonneg (inner ℂ r₁ r₀)]
  have hsq_ge : (1 - ε) ^ 2 ≤ ‖inner ℂ r₀ (dmState ρ_t)‖ ^ 2 := by
    rw [hoverlap_sq]
    have hnonneg : 0 ≤ 1 - ‖inner ℂ r₁ r₀‖ ^ 2 := by linarith
    have hle1 : 1 - ‖inner ℂ r₁ r₀‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖inner ℂ r₁ r₀‖]
    have hprod : c₁ ^ 2 * (1 - ‖inner ℂ r₁ r₀‖ ^ 2) ≤ ε := by
      calc c₁ ^ 2 * (1 - ‖inner ℂ r₁ r₀‖ ^ 2) ≤ c₁ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hle1 (sq_nonneg c₁)
        _ = c₁ ^ 2 := mul_one _
        _ ≤ ε := hc1
    nlinarith
  nlinarith [norm_nonneg (inner ℂ r₀ (dmState ρ_t))]

/-- **Sharp traceless Frobenius–trace-norm inequality**:
for every traceless Hermitian matrix `A`, `‖A‖_F² ≤ (1 / 2) * ‖A‖₁²`. -/
theorem frobenius_norm_sq_le_half_traceNorm_sq_of_trace_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (htr : A.trace = 0) :
    ‖A‖ ^ 2 ≤ (1 / 2 : ℝ) * A.traceNorm ^ 2 := by
  have hsum_zero : ∑ i : ι, hH.eigenvalues i = 0 := by
    set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
    have hAeq : A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_assoc] using
        hH.spectral_theorem
    have htr_c : A.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
      calc A.trace = (U * D * Uᴴ).trace := congrArg Matrix.trace hAeq
        _ = (Uᴴ * U * D).trace := by rw [trace_mul_comm (U * D) Uᴴ, ← mul_assoc]
        _ = D.trace := by rw [hU, one_mul]
        _ = ∑ i : ι, (hH.eigenvalues i : ℂ) := by simp [D, Matrix.trace]
    rw [htr] at htr_c
    exact_mod_cast htr_c.symm
  have hfrob : ‖A‖ ^ 2 = ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
    rw [frobenius_norm_sq_of_isHermitian hH, purity_eq_trace_sq_re]
    set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
    have hAeq : A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_assoc] using
        hH.spectral_theorem
    have hA2 : A * A = U * (D * (Uᴴ * U) * D) * Uᴴ := by
      rw [hAeq]; simp only [Matrix.mul_assoc]
    have htr2 : (A * A).trace = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by
      calc (A * A).trace = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := congrArg Matrix.trace hA2
        _ = (U * (D * D) * Uᴴ).trace := by rw [hU, mul_one]
        _ = (Uᴴ * U * (D * D)).trace := by rw [trace_mul_comm (U * (D * D)) Uᴴ, ← mul_assoc]
        _ = (D * D).trace := by rw [hU, one_mul]
        _ = (diagonal fun i ↦ (hH.eigenvalues i : ℂ) ^ 2).trace := by
              rw [diagonal_mul_diagonal]
              congr 1; ext i j; by_cases hij : i = j <;> simp [hij, pow_two]
        _ = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by simp [Matrix.trace]
    rw [htr2]
    norm_cast
  have htn : A.traceNorm = ∑ i : ι, |hH.eigenvalues i| :=
    hH.traceNorm_eq_sum_abs_eigenvalues
  set posPart : ι → ℝ := fun i ↦ max (hH.eigenvalues i) 0
  set negPart : ι → ℝ := fun i ↦ max (-hH.eigenvalues i) 0
  have hpos_nonneg : ∀ i, 0 ≤ posPart i := fun i ↦ le_max_right _ _
  have hneg_nonneg : ∀ i, 0 ≤ negPart i := fun i ↦ le_max_right _ _
  have hdecomp : ∀ i, hH.eigenvalues i = posPart i - negPart i := fun i ↦ by
    simp only [posPart, negPart]
    rcases le_total 0 (hH.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have habs : ∀ i, |hH.eigenvalues i| = posPart i + negPart i := fun i ↦ by
    simp only [posPart, negPart]
    rcases le_total 0 (hH.eigenvalues i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hsq_eq : ∀ i, (hH.eigenvalues i) ^ 2 = (posPart i) ^ 2 + (negPart i) ^ 2 := fun i ↦ by
    simp only [posPart, negPart]
    rcases le_total 0 (hH.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsum_eq : ∑ i, posPart i = ∑ i, negPart i := by
    have h0 : ∑ i, (posPart i - negPart i) = 0 := by
      simpa only [← hdecomp] using hsum_zero
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have htn_half : ∑ i, posPart i = A.traceNorm / 2 := by
    have h1 : A.traceNorm = ∑ i, posPart i + ∑ i, negPart i := by
      rw [htn, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ habs i
    linarith
  have hsum_sq_le : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ∑ i, (f i) ^ 2 ≤ (∑ i, f i) ^ 2 := by
    intro f hf
    have hsingle : ∀ i : ι, f i ≤ ∑ j, f j := fun i ↦
      Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)
    calc ∑ i, (f i) ^ 2
        = ∑ i, f i * f i := Finset.sum_congr rfl fun i _ ↦ pow_two _
      _ ≤ ∑ i, f i * ∑ j, f j :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsingle i) (hf i)
      _ = (∑ i, f i) ^ 2 := by rw [← Finset.sum_mul, pow_two]
  rw [hfrob]
  calc ∑ i : ι, (hH.eigenvalues i) ^ 2
      = ∑ i, (posPart i) ^ 2 + ∑ i, (negPart i) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hsq_eq i
    _ ≤ (∑ i, posPart i) ^ 2 + (∑ i, negPart i) ^ 2 :=
        add_le_add (hsum_sq_le posPart hpos_nonneg) (hsum_sq_le negPart hneg_nonneg)
    _ = (1 / 2 : ℝ) * A.traceNorm ^ 2 := by
        rw [← hsum_eq, htn_half]; ring

/-- **Law-of-cosines overlap lower bound**:
for any two density matrices `ρ, σ` on a nonempty finite space `ι`,
`1 - |ι| * traceDistance(ρ, σ)² ≤ ‖⟨dmState σ | dmState ρ⟩‖`. -/
theorem overlap_dmState_ge_one_sub_card_mul_traceDistance_sq [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    1 - (Fintype.card ι : ℝ) * (traceDistance ρ σ) ^ 2 ≤
      ‖inner ℂ (dmState σ) (dmState ρ)‖ := by
  have hpρ : 0 < purity ρ := purity_pos_of_isDensityMatrix hρ
  have hpσ : 0 < purity σ := purity_pos_of_isDensityMatrix hσ
  have hnρ : ‖vecRow ρ‖ = Real.sqrt (purity ρ) := by
    rw [← norm_vecRow_sq_of_isHermitian hρ.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have hnσ : ‖vecRow σ‖ = Real.sqrt (purity σ) := by
    rw [← norm_vecRow_sq_of_isHermitian hσ.posSemidef.isHermitian, Real.sqrt_sq (norm_nonneg _)]
  have htr_nonneg : 0 ≤ ((σ * ρ).trace).re := by
    have h := Matrix.PosSemidef.trace_mul_nonneg hσ.posSemidef hρ.posSemidef
    exact (Complex.le_def.mp h).1
  have hinner_eq : (inner ℂ (vecRow σ) (vecRow ρ)).re = ((σ * ρ).trace).re := by
    rw [inner_vecRow, hσ.posSemidef.isHermitian.eq]
  have hpolar : ‖ρ - σ‖ ^ 2 = purity ρ + purity σ - 2 * ((σ * ρ).trace).re := by
    have hdiffH : (ρ - σ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hρ.posSemidef.isHermitian.eq,
        hσ.posSemidef.isHermitian.eq]
    rw [frobenius_norm_sq_of_isHermitian hdiffH, purity_eq_trace_sq_re,
      show (ρ - σ) * (ρ - σ) = ρ * ρ + σ * σ - ρ * σ - σ * ρ by noncomm_ring,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm ρ σ]
    simp only [Complex.sub_re, Complex.add_re, purity_eq_trace_sq_re]
    ring
  have hfrob_le : ‖ρ - σ‖ ^ 2 ≤ 2 * (traceDistance ρ σ) ^ 2 := by
    have hdiffH : (ρ - σ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hρ.posSemidef.isHermitian.eq,
        hσ.posSemidef.isHermitian.eq]
    have hdiffTr : (ρ - σ).trace = 0 := by
      rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
    have h := frobenius_norm_sq_le_half_traceNorm_sq_of_trace_zero hdiffH hdiffTr
    have htd : traceDistance ρ σ = (ρ - σ).traceNorm / 2 := by rfl
    rw [htd]
    linarith
  have hre_ge : 1 - (Fintype.card ι : ℝ) * (traceDistance ρ σ) ^ 2 ≤
      (inner ℂ (dmState σ) (dmState ρ)).re := by
    have hden_pos : 0 < Real.sqrt (purity σ) * Real.sqrt (purity ρ) := by positivity
    have hinner_re : (inner ℂ (dmState σ) (dmState ρ)).re =
        ((σ * ρ).trace).re / (Real.sqrt (purity σ) * Real.sqrt (purity ρ)) := by
      rw [dmState_eq_smul_vecRow, dmState_eq_smul_vecRow, inner_smul_left, inner_smul_right,
        hnσ, hnρ, Complex.conj_ofReal, Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner_eq]
      ring
    have hprod_ge : (Fintype.card ι : ℝ)⁻¹ ≤ Real.sqrt (purity σ) * Real.sqrt (purity ρ) := by
      have h1 := inv_card_le_purity hσ
      have h2 := inv_card_le_purity hρ
      have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      rw [← Real.sqrt_mul (le_of_lt hpσ)]
      calc (Fintype.card ι : ℝ)⁻¹
          = Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) := by
            rw [Real.sqrt_mul_self (inv_nonneg.mpr (le_of_lt hcard_pos))]
        _ ≤ Real.sqrt (purity σ * purity ρ) :=
            Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (le_of_lt hpσ))
    have hamgm : 2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ)) ≤ purity ρ + purity σ := by
      have hsq1 : Real.sqrt (purity σ) ^ 2 = purity σ := Real.sq_sqrt (le_of_lt hpσ)
      have hsq2 : Real.sqrt (purity ρ) ^ 2 = purity ρ := Real.sq_sqrt (le_of_lt hpρ)
      nlinarith [sq_nonneg (Real.sqrt (purity σ) - Real.sqrt (purity ρ))]
    have hnum : 2 * ((σ * ρ).trace).re = purity ρ + purity σ - ‖ρ - σ‖ ^ 2 := by linarith
    have h1 : 1 - ‖ρ - σ‖ ^ 2 / (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ))) ≤
        ((σ * ρ).trace).re / (Real.sqrt (purity σ) * Real.sqrt (purity ρ)) := by
      rw [sub_le_iff_le_add]
      have hcomb : ((σ * ρ).trace).re / (Real.sqrt (purity σ) * Real.sqrt (purity ρ)) +
          ‖ρ - σ‖ ^ 2 / (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ))) =
          (2 * ((σ * ρ).trace).re + ‖ρ - σ‖ ^ 2) /
          (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ))) := by
        field_simp [ne_of_gt hden_pos]
      rw [hcomb, le_div_iff₀ (by positivity)]
      linarith
    have h2 : ‖ρ - σ‖ ^ 2 / (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ))) ≤
        (Fintype.card ι : ℝ) * (traceDistance ρ σ) ^ 2 := by
      have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      calc ‖ρ - σ‖ ^ 2 / (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ)))
          ≤ (2 * (traceDistance ρ σ) ^ 2) / (2 * (Real.sqrt (purity σ) * Real.sqrt (purity ρ))) :=
            div_le_div_of_nonneg_right hfrob_le (by positivity)
        _ = (traceDistance ρ σ) ^ 2 / (Real.sqrt (purity σ) * Real.sqrt (purity ρ)) := by
            field_simp [ne_of_gt hden_pos]
        _ ≤ (traceDistance ρ σ) ^ 2 / (Fintype.card ι : ℝ)⁻¹ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (inv_pos.mpr hcard_pos) hprod_ge
        _ = (Fintype.card ι : ℝ) * (traceDistance ρ σ) ^ 2 := by
            rw [div_inv_eq_mul, mul_comm]
    rw [hinner_re]
    linarith
  exact le_trans hre_ge (Complex.re_le_norm _)

/-- **Main non-Hermitian mixing-time runtime bound (`Sec. II.A` & `Appendix E Eq. (xxt)`)**:
for an `n`-qubit semigroup `Φ` with mixing time `t_mix` and steady density matrix `ρ_ss`,
at any `t = k * t_mix` satisfying `t ≥ t_mix * (n + log₂(ε⁻¹)) / 2` (for `0 < ε ≤ 1`),
the normalized overlap satisfies `|⟨ρ_ss | ρ_t⟩| ≥ 1 - ε`. -/
theorem mixingTime_overlap_bound {n : ℕ}
    {Φ : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {t_mix : ℝ} (hM : HasMixingTime Φ t_mix)
    {ρ₀ ρ_ss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρss : IsDensityMatrix ρ_ss)
    (hsteady : ∀ t : ℝ, 0 ≤ t → Φ t ρ_ss = ρ_ss)
    (k : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (ht : t_mix * ((n : ℝ) + Real.logb 2 ε⁻¹) / 2 ≤ (k : ℝ) * t_mix) :
    1 - ε ≤ ‖inner ℂ (dmState ρ_ss) (dmState (Φ ((k : ℝ) * t_mix) ρ₀))‖ := by
  have hk0 : 0 ≤ (k : ℝ) * t_mix := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hM.t_mix_pos)
  have hρt : IsDensityMatrix (Φ ((k : ℝ) * t_mix) ρ₀) := hM.preserves_density _ hk0 ρ₀ hρ₀
  have htd0 : traceDistance ρ₀ ρ_ss ≤ 1 := traceDistance_le_one hρ₀ hρss
  have htdk : traceDistance (Φ ((k : ℝ) * t_mix) ρ₀) ρ_ss ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    have hsub : Φ ((k : ℝ) * t_mix) ρ₀ - ρ_ss = Φ ((k : ℝ) * t_mix) (ρ₀ - ρ_ss) := by
      rw [map_sub, hsteady _ hk0]
    have hcontr := hM.traceNorm_le_pow hρ₀ hρss k
    have htd_def : ∀ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        traceDistance A B = (A - B).traceNorm / 2 := fun _ _ ↦ rfl
    rw [htd_def, hsub]
    calc (Φ ((k : ℝ) * t_mix) (ρ₀ - ρ_ss)).traceNorm / 2
        ≤ ((2 : ℝ) ^ (-(k : ℤ)) * (ρ₀ - ρ_ss).traceNorm) / 2 :=
          div_le_div_of_nonneg_right hcontr (by norm_num)
      _ = (2 : ℝ) ^ (-(k : ℤ)) * traceDistance ρ₀ ρ_ss := by rw [htd_def]; ring
      _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * 1 := mul_le_mul_of_nonneg_left htd0 (by positivity)
      _ = (2 : ℝ) ^ (-(k : ℤ)) := mul_one _
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have h2k : (n : ℝ) + Real.logb 2 ε⁻¹ ≤ 2 * (k : ℝ) := by
    have hmul : (n : ℝ) + Real.logb 2 ε⁻¹ ≤ 2 * ((k : ℝ) * t_mix) / t_mix := by
      rw [le_div_iff₀ hM.t_mix_pos]
      linarith
    have hsimp : 2 * ((k : ℝ) * t_mix) / t_mix = 2 * (k : ℝ) := by
      field_simp [ne_of_gt hM.t_mix_pos]
    linarith
  have hpow_le : (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 ≤ ε := by
    have hrpow : (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ)) := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_intCast 2 (-(k : ℤ)), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rw [hrpow]
    have hexp : (n : ℝ) - 2 * (k : ℝ) ≤ -Real.logb 2 ε⁻¹ := by linarith
    calc (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ))
        ≤ (2 : ℝ) ^ (-Real.logb 2 ε⁻¹) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ (Real.logb 2 ε⁻¹))⁻¹ := Real.rpow_neg (by norm_num) _
      _ = (ε⁻¹)⁻¹ := by rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε0)]
      _ = ε := inv_inv ε
  have hbase := overlap_dmState_ge_one_sub_card_mul_traceDistance_sq hρt hρss
  rw [hcard] at hbase
  have htd_sq : (traceDistance (Φ ((k : ℝ) * t_mix) ρ₀) ρ_ss) ^ 2 ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 :=
    pow_le_pow_left₀ (traceDistance_nonneg _ _) htdk 2
  have herr : (2 : ℝ) ^ n * (traceDistance (Φ ((k : ℝ) * t_mix) ρ₀) ρ_ss) ^ 2 ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_left htd_sq (by positivity)) hpow_le
  linarith

/-! ### Formalization Notes: Counterexamples & Sharp Repair for Intermediate `Eq. (xxxxx)` -/

/-- **Counterexample to literal `‖ρ₁ - ρ₂‖₁ ≤ 1` (`main.tex:760-762`) and `D(ρ₁, ρ₂) ≥ ‖ρ₁ - ρ₂‖₂`
(`main.tex:764`)**: for orthogonal 1-qubit pure states `ρ₀ = |0⟩⟨0|` and `ρ₁ = |1⟩⟨1|`, the trace
norm equals `2 > 1`, while the trace distance `D(ρ₀, ρ₁) = 1 < √2 = ‖ρ₀ - ρ₁‖_F`. -/
theorem traceNorm_sub_density_witness_eq_two :
    let ρ₀ : Matrix Bool Bool ℂ := pureState (ket false)
    let ρ₁ : Matrix Bool Bool ℂ := pureState (ket true)
    IsDensityMatrix ρ₀ ∧ IsDensityMatrix ρ₁ ∧
      (ρ₀ - ρ₁).traceNorm = 2 ∧
      traceDistance ρ₀ ρ₁ = 1 ∧
      ‖ρ₀ - ρ₁‖ = Real.sqrt 2 ∧
      traceDistance ρ₀ ρ₁ < ‖ρ₀ - ρ₁‖ := by
  intro ρ₀ ρ₁
  have hρ₀ : IsDensityMatrix ρ₀ := isDensityMatrix_pureState (norm_ket false)
  have hρ₁ : IsDensityMatrix ρ₁ := isDensityMatrix_pureState (norm_ket true)
  have hdiff : ρ₀ - ρ₁ = pauliZ := by
    ext a b; cases a <;> cases b <;> simp [ρ₀, ρ₁, pureState_apply, ket_apply, pauliZ_apply]
  have htn : (ρ₀ - ρ₁).traceNorm = 2 := by
    rw [hdiff]
    have hZ := pauliZ_isHermitian
    have hZ_unit : pauliZ ∈ unitaryGroup Bool ℂ := pauliZ_mem_unitaryGroup
    have hZ2 : pauliZᴴ * pauliZ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hZ_unit
    have hle : pauliZ.traceNorm ≤ 2 := by
      obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace pauliZ
      rw [← hmax]
      have htr : (Uᴴ * pauliZ).trace.re ≤ 2 := by
        have hsum : (Uᴴ * pauliZ).trace = Uᴴ false false - Uᴴ true true := by
          simp [Matrix.trace, Matrix.mul_apply, pauliZ_apply]
          ring
        rw [hsum, Complex.sub_re]
        have hcol : ∀ b : Bool, ‖U b b‖ ≤ 1 := fun b ↦ by
          have h1 : (Uᴴ * U) b b = 1 := by
            have := Matrix.mem_unitaryGroup_iff'.mp hU
            simpa [star_eq_conjTranspose] using congrFun (congrFun this b) b
          have hsq : ∑ c : Bool, ‖U c b‖ ^ 2 = 1 := by
            have hre := congrArg Complex.re h1
            rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring
          have hle1 : ‖U b b‖ ^ 2 ≤ 1 := by
            rw [← hsq]
            exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖U c b‖) (Finset.mem_univ b)
          nlinarith [norm_nonneg (U b b)]
        have hre_f : (Uᴴ false false).re ≤ 1 := by
          have := le_trans (Complex.re_le_norm (Uᴴ false false))
            (by simpa [Matrix.conjTranspose_apply] using hcol false)
          exact this
        have hre_t : -(Uᴴ true true).re ≤ 1 := by
          have h1 := le_trans (Complex.abs_re_le_norm (Uᴴ true true))
            (by simpa [Matrix.conjTranspose_apply] using hcol true)
          linarith [(abs_le.mp h1).1]
        linarith
      exact htr
    have hge : 2 ≤ pauliZ.traceNorm := by
      have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm pauliZ pauliZ hZ_unit
      rw [hZ2] at h
      simpa [Matrix.trace] using h
    linarith
  have htd : traceDistance ρ₀ ρ₁ = 1 := by
    change (ρ₀ - ρ₁).traceNorm / 2 = 1
    rw [htn]; norm_num
  have hfrob : ‖ρ₀ - ρ₁‖ = Real.sqrt 2 := by
    rw [hdiff]
    have hsq : ‖pauliZ‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_of_isHermitian pauliZ_isHermitian, purity_eq_trace_sq_re,
        pauliZ_mul_self]
      simp [Matrix.trace]
    rw [← Real.sqrt_sq (norm_nonneg pauliZ), hsq]
  have hlt : traceDistance ρ₀ ρ₁ < ‖ρ₀ - ρ₁‖ := by
    rw [htd, hfrob]
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by norm_num [Real.sq_sqrt]
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hρ₀, hρ₁, htn, htd, hfrob, hlt⟩

/-- **Counterexample to literal intermediate `Eq. (xxxxx)` (`main.tex:768`)**:
for the 1-qubit classical reset semigroup `Φ(t)(ρ) = e^{-t} ρ + (1 - e^{-t}) Tr(ρ) |1⟩⟨1|` with
exact mixing time `t_mix = ln 2`, starting from `ρ₀ = |0⟩⟨0|` at `t = t_mix` (`n = 1`),
`c₁² = ‖ρ_t - ρ_ss‖_F² / Tr(ρ_t²) = 1`, strictly exceeding `2^{-2 t / t_mix} / Tr(ρ_t²) = 1/2`
and `2^{n - 2 t / t_mix} = 1/2`. -/
theorem eq_xxxxx_counterexample :
    let Φ : ℝ → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ := fun t ↦
      { toFun := fun ρ ↦ (Real.exp (-t) : ℂ) • ρ +
          ((1 - Real.exp (-t) : ℝ) : ℂ) • (ρ.trace • pureState (ket true))
        map_add' := fun ρ σ ↦ by
          simp only [Matrix.trace_add, add_smul, smul_add]; abel
        map_smul' := fun c ρ ↦ by
          simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
          congr 1
          · congr 1; ring
          · congr 1; ring }
    let ρ₀ : Matrix Bool Bool ℂ := pureState (ket false)
    let ρ_ss : Matrix Bool Bool ℂ := pureState (ket true)
    let t_mix : ℝ := Real.log 2
    HasMixingTime Φ t_mix ∧
    IsDensityMatrix ρ₀ ∧ IsDensityMatrix ρ_ss ∧
    (∀ t : ℝ, 0 ≤ t → Φ t ρ_ss = ρ_ss) ∧
    let ρ_t := Φ t_mix ρ₀
    let c₁ := ‖ρ_t - ρ_ss‖ / Real.sqrt (purity ρ_t)
    c₁ ^ 2 = 1 ∧ (2 : ℝ) ^ (-(2 : ℤ)) / purity ρ_t = 1 / 2 ∧
      (2 : ℝ) ^ (-(2 : ℤ)) / purity ρ_t < c₁ ^ 2 := by
  intro Φ ρ₀ ρ_ss t_mix
  have hρ₀ : IsDensityMatrix ρ₀ := isDensityMatrix_pureState (norm_ket false)
  have hρss : IsDensityMatrix ρ_ss := isDensityMatrix_pureState (norm_ket true)
  have htr_true : (pureState (ket (true : Bool))).trace = 1 := hρss.trace_eq_one
  have ht_pos : 0 < t_mix := Real.log_pos (by norm_num)
  have hexp_mix : Real.exp (-t_mix) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hM : HasMixingTime Φ t_mix := by
    refine ⟨ht_pos, ?_, ?_, ?_, ?_⟩
    · intro s t _ _ ρ
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, htr_true, mul_one, smul_add, smul_smul,
        show -(s + t) = -s + -t by ring, Real.exp_add]
      have htr_id : ((Real.exp (-t) : ℂ) * ρ.trace + ((1 - Real.exp (-t) : ℝ) : ℂ) * ρ.trace) =
          ρ.trace := by push_cast; ring
      rw [htr_id, add_assoc, ← add_smul]
      congr 1
      · push_cast; rfl
      · congr 1; push_cast; ring
    · intro ρ
      simp [Φ]
    · intro t ht ρ hρ
      have he0 : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      refine ⟨?_, ?_⟩
      · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hρ.trace_eq_one, one_smul]
        have h1 : ((Real.exp (-t) : ℂ) • ρ).PosSemidef := by
          have : (0 : ℂ) ≤ (Real.exp (-t) : ℂ) := by exact_mod_cast he0
          exact hρ.posSemidef.smul this
        have h2 : (((1 - Real.exp (-t) : ℝ) : ℂ) • ρ_ss).PosSemidef := by
          have : (0 : ℂ) ≤ ((1 - Real.exp (-t) : ℝ) : ℂ) := by
            exact_mod_cast (show 0 ≤ 1 - Real.exp (-t) by linarith)
          exact hρss.posSemidef.smul this
        exact h1.add h2
      · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, hρ.trace_eq_one, htr_true, mul_one]
        push_cast; ring
    · intro ρ₁ ρ₂ hρ₁ hρ₂
      have hsub : Φ t_mix (ρ₁ - ρ₂) = ((1 / 2 : ℝ) : ℂ) • (ρ₁ - ρ₂) := by
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sub, hρ₁.trace_eq_one,
          hρ₂.trace_eq_one, sub_self, zero_smul, smul_zero, add_zero, hexp_mix]
      rw [hsub, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsteady : ∀ t : ℝ, 0 ≤ t → Φ t ρ_ss = ρ_ss := by
    intro t _
    change (Real.exp (-t) : ℂ) • ρ_ss +
      ((1 - Real.exp (-t) : ℝ) : ℂ) • (ρ_ss.trace • ρ_ss) = ρ_ss
    rw [hρss.trace_eq_one, one_smul, ← add_smul]
    have : (Real.exp (-t) : ℂ) + ((1 - Real.exp (-t) : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [this, one_smul]
  refine ⟨hM, hρ₀, hρss, hsteady, ?_⟩
  intro ρ_t c₁
  have hρt_eq : ρ_t = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext a b
    simp only [ρ_t, Φ, LinearMap.coe_mk, AddHom.coe_mk, hρ₀.trace_eq_one, one_smul, hexp_mix,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ρ₀, pureState_apply, ket_apply,
      Matrix.one_apply]
    cases a <;> cases b <;> norm_num
  have hpur : purity ρ_t = 1 / 2 := by
    rw [hρt_eq, purity_eq_trace_sq_re]
    simp [Matrix.trace]
  have hdiff : ρ_t - ρ_ss = ((1 / 2 : ℝ) : ℂ) • pauliZ := by
    rw [hρt_eq]
    ext a b; cases a <;> cases b <;>
      simp [ρ_ss, pureState_apply, ket_apply, pauliZ_apply]
    norm_num
  have hfrob : ‖ρ_t - ρ_ss‖ ^ 2 = 1 / 2 := by
    have hH : (ρ_t - ρ_ss).IsHermitian := by
      rw [hdiff, Matrix.IsHermitian, Matrix.conjTranspose_smul, pauliZ_isHermitian.eq]
      simp
    rw [frobenius_norm_sq_of_isHermitian hH, purity_eq_trace_sq_re, hdiff]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_mul_self, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
    norm_num
  have hc1_sq : c₁ ^ 2 = 1 := by
    simp only [c₁, div_pow, hfrob, hpur]
    norm_num
  have hbound : (2 : ℝ) ^ (-(2 : ℤ)) / purity ρ_t = 1 / 2 := by
    rw [hpur]; norm_num
  exact ⟨hc1_sq, hbound, by linarith⟩

/-- **Sharp repair of intermediate `Eq. (xxxxx)`**:
for any `n`-qubit semigroup `Φ` with mixing time `t_mix` and steady density matrix `ρ_ss`,
at `t = k * t_mix`, the coefficient `c₁ = ‖ρ_t - ρ_ss‖_F / √(Tr(ρ_t²))` satisfies
`c₁² ≤ 2 · 2^{-2k} / Tr(ρ_t²) ≤ 2^{n + 1 - 2k}`. -/
theorem eq_xxxxx_sharp_repair {n : ℕ}
    {Φ : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {t_mix : ℝ} (hM : HasMixingTime Φ t_mix)
    {ρ₀ ρ_ss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρss : IsDensityMatrix ρ_ss)
    (hsteady : ∀ t : ℝ, 0 ≤ t → Φ t ρ_ss = ρ_ss)
    (k : ℕ) :
    let ρ_t := Φ ((k : ℝ) * t_mix) ρ₀
    let c₁ := ‖ρ_t - ρ_ss‖ / Real.sqrt (purity ρ_t)
    c₁ ^ 2 ≤ 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / purity ρ_t ∧
    2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / purity ρ_t ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - 2 * (k : ℤ)) := by
  intro ρ_t c₁
  have hk0 : 0 ≤ (k : ℝ) * t_mix := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hM.t_mix_pos)
  have hρt : IsDensityMatrix ρ_t := hM.preserves_density _ hk0 ρ₀ hρ₀
  have hpt : 0 < purity ρ_t := purity_pos_of_isDensityMatrix hρt
  have hdiffH : (ρ_t - ρ_ss).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hρt.posSemidef.isHermitian.eq,
      hρss.posSemidef.isHermitian.eq]
  have hdiffTr : (ρ_t - ρ_ss).trace = 0 := by
    rw [Matrix.trace_sub, hρt.trace_eq_one, hρss.trace_eq_one, sub_self]
  have hsub : ρ_t - ρ_ss = Φ ((k : ℝ) * t_mix) (ρ₀ - ρ_ss) := by
    simp only [ρ_t, map_sub, hsteady _ hk0]
  have htn_le : (ρ_t - ρ_ss).traceNorm ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [hsub]
    have h1 := hM.traceNorm_le_pow hρ₀ hρss k
    have htd : (ρ₀ - ρ_ss).traceNorm ≤ 2 := by
      have h := traceDistance_le_one hρ₀ hρss
      change (ρ₀ - ρ_ss).traceNorm / 2 ≤ 1 at h
      linarith
    calc (Φ ((k : ℝ) * t_mix) (ρ₀ - ρ_ss)).traceNorm
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * (ρ₀ - ρ_ss).traceNorm := h1
      _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * 2 := mul_le_mul_of_nonneg_left htd (by positivity)
      _ = 2 * (2 : ℝ) ^ (-(k : ℤ)) := mul_comm _ _
  have hfrob : ‖ρ_t - ρ_ss‖ ^ 2 ≤ 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
    have h1 := frobenius_norm_sq_le_half_traceNorm_sq_of_trace_zero hdiffH hdiffTr
    have h2 : (ρ_t - ρ_ss).traceNorm ^ 2 ≤ (2 * (2 : ℝ) ^ (-(k : ℤ))) ^ 2 :=
      pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) htn_le 2
    have hpow : ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
      rw [← zpow_natCast _ 2, ← _root_.zpow_mul]
      congr 1; ring
    nlinarith
  have hfirst : c₁ ^ 2 ≤ 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / purity ρ_t := by
    simp only [c₁, div_pow, Real.sq_sqrt (le_of_lt hpt)]
    exact div_le_div_of_nonneg_right hfrob (le_of_lt hpt)
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have hinv : (2 : ℝ) ^ (-(n : ℤ)) ≤ purity ρ_t := by
    have h := inv_card_le_purity hρt
    rwa [hcard, ← zpow_natCast, ← _root_.zpow_neg] at h
  have hsecond : 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / purity ρ_t ≤
      (2 : ℝ) ^ ((n : ℤ) + 1 - 2 * (k : ℤ)) := by
    calc 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / purity ρ_t
        ≤ 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) / (2 : ℝ) ^ (-(n : ℤ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hinv
      _ = (2 : ℝ) ^ ((n : ℤ) + 1 - 2 * (k : ℤ)) := by
          rw [div_eq_mul_inv, ← _root_.zpow_neg, neg_neg]
          nth_rw 1 [← zpow_one (2 : ℝ)]
          rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          congr 1; ring
  exact ⟨hfirst, hsecond⟩

end Papers.arxiv_2401_13946

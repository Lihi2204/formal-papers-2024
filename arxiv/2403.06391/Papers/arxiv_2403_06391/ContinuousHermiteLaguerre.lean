module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.WightmanMoments
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuous Exactly Solvable Systems: Hermite and Laguerre

Formalizes Section 6.2 (`\label{sec:HerLag}`, `main.tex:1679-1718`) of Ryu Sasaki, *Towards
verifications of Krylov complexity* (`arXiv:2403.06391v2`), under standard Lean axioms:

1. **Hermite harmonic oscillator (`\eqref{Hmum}`)** on `L²(ℝ)` (`Lp ℂ 2 volume`):
   Schrödinger ODE `-ψₙ'' + (x^2 - 1) ψₙ = 2n ψₙ` for `TauCeti.hermiteFunction n`, exact
   tridiagonal position matrix elements of `η(x) = x` in `TauCeti.hermiteHilbertBasis ℂ`,
   closed-form Boltzmann partition function and trace norm, exact Wightman moments `μ_{2m} = 2^{2m}`
   and `μ_{2m-1} = 0` (`krylovMoment_hermite`), and the `main.tex:1686` stopping erratum
   (`hermite_erratum_stops_at_one`: `b₁ = 2`, `b₂ = 0`, `W₁ = 0`, `O₂ = 0`, stopping at `O₁`
   rather than `O₂`).
2. **Laguerre centrifugal harmonic oscillator (`\eqref{Lmu}`)** on `L²((0, ∞))`
   (`Lp ℂ 2 (volume.restrict (Ioi 0))`) for `g > 1`:
   orthonormal wavefunctions `laguerreWave g n x = √(2x) φₙ^{(g - 1/2)}(x^2)` and Hilbert
   basis `laguerreHilbertBasis` via change of variables `t = x^2` to
   `Polynomial.unitLaguerreHilbertBasis`,
   Schrödinger ODE `-ψₙ'' + (x^2 + g(g-1)/x^2 - (1 + 2g)) ψₙ = 4n ψₙ`, exact tridiagonal matrix
   elements of `η(x) = x^2`, closed-form Boltzmann sums, exact Wightman moments `\eqref{Lmu}`, and
   strict `0 < μ₂ < 16` establishing genuine Lanczos stopping at `O₂` (`krylovMoment_laguerre`).

## Source correspondence

- `main.tex` `\label{sec:HerLag}` (`main.tex:1679-1718`), `\eqref{Hmum}` and `\eqref{Lmu}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

- Remark at `main.tex:1686` states that the Krylov orthogonalisation for Hermite stops at `O₂`:
  because `μ_{2m} = 2^{2m}` satisfies `μ₂ = 4 = λ^2` (`λ = 2`), `b₂^2 = λ^2 - μ₂ = 0`, so Lanczos
  stops at `O₁` (`b₁ = 2`, `b₂ = 0`, `W₁ = 0`, `O₂ = 0`), not `O₂` (`hermite_erratum_stops_at_one`).
-/

noncomputable section

open Complex Finset Matrix MeasureTheory Polynomial Filter Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal Nat NNReal

namespace Papers.arxiv_2403_06391

public section

section SharedBoltzmannSums

private lemma summable_exp_neg_mul_nat_pow {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * (n : ℝ) ^ k := by
  have hhalf : 1 < Real.exp (β / 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hq : Real.exp (-β / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (Real.exp (β / 2)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k hhalf
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ htend.eventually_lt tendsto_const_nhds one_pos]
    with n hn
  have hle : (n : ℝ) ^ k ≤ (Real.exp (β / 2)) ^ n :=
    (div_le_one (pow_pos (Real.exp_pos _) n)).mp hn.le
  have hexp : Real.exp (-β * (n : ℝ)) * (Real.exp (β / 2)) ^ n = (Real.exp (-β / 2)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq hexp

private lemma hasSum_exp_neg_geom {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ))) (1 - Real.exp (-β))⁻¹ := by
  refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))).congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hasSum_exp_neg_mul_succ {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * ((n : ℝ) + 1))
      ((1 - Real.exp (-β)) ^ 2)⁻¹ := by
  have hg := hasSum_exp_neg_geom hβ
  have hg_norm : Summable fun n : ℕ ↦ ‖Real.exp (-β * (n : ℝ))‖ :=
    hg.summable.congr fun n ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm hg_norm
  rw [hg.tsum_eq, ← mul_inv, ← sq] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ range (n + 1),
      Real.exp (-β * (k : ℝ)) * Real.exp (-β * ((n - k : ℕ) : ℝ)) = Real.exp (-β * (n : ℝ)) :=
    fun k hk ↦ by
      rw [← Real.exp_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm]

private lemma hasSum_exp_neg_mul_succ_add_two {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (2 / (1 - Real.exp (-β)) ^ 3) := by
  have hg := hasSum_exp_neg_geom hβ
  have hs := hasSum_exp_neg_mul_succ hβ
  have hg_norm : Summable fun n : ℕ ↦ ‖Real.exp (-β * (n : ℝ))‖ :=
    hg.summable.congr fun n ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have hs_norm : Summable fun n : ℕ ↦ ‖Real.exp (-β * (n : ℝ)) * ((n : ℝ) + 1)‖ :=
    hs.summable.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs_norm hg_norm).mul_left 2
  rw [hs.tsum_eq, hg.tsum_eq] at hcauchy
  have hlim : 2 * (((1 - Real.exp (-β)) ^ 2)⁻¹ * (1 - Real.exp (-β))⁻¹) =
      2 / (1 - Real.exp (-β)) ^ 3 := by
    rw [div_eq_mul_inv]; congr 1; rw [← mul_inv, ← pow_succ]
  rw [hlim] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hsum_nat : ∑ k ∈ range (n + 1), ((k : ℝ) + 1) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hterm : ∀ k ∈ range (n + 1),
      Real.exp (-β * (k : ℝ)) * ((k : ℝ) + 1) * Real.exp (-β * ((n - k : ℕ) : ℝ)) =
        Real.exp (-β * (n : ℝ)) * ((k : ℝ) + 1) := fun k hk ↦ by
    rw [mul_right_comm, ← Real.exp_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_nat]; ring

private lemma tridiagVec_Lp_ae_eq {μ : Measure ℝ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) {wave : ℕ → ℝ → ℝ}
    (hcoe : ∀ k, ⇑(e k) =ᵐ[μ] fun x : ℝ ↦ ((wave k x : ℝ) : ℂ))
    (eta : ℝ → ℝ) (B off : ℕ → ℝ)
    (hmul : ∀ k x, eta x * wave k x = off k * wave (k + 1) x + B k * wave k x +
      if k = 0 then 0 else off (k - 1) * wave (k - 1) x) (n : ℕ) :
    ⇑(tridiagVec e B off n) =ᵐ[μ] fun x : ℝ ↦ ((eta x * wave n x : ℝ) : ℂ) := by
  rw [tridiagVec_def]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    filter_upwards [Lp.coeFn_add ((off n : ℂ) • e (n + 1) + (B n : ℂ) • e n)
        ((off (n - 1) : ℂ) • e (n - 1)),
      Lp.coeFn_add ((off n : ℂ) • e (n + 1)) ((B n : ℂ) • e n),
      Lp.coeFn_smul (off n : ℂ) (e (n + 1)), Lp.coeFn_smul (B n : ℂ) (e n),
      Lp.coeFn_smul (off (n - 1) : ℂ) (e (n - 1)), hcoe (n + 1), hcoe n, hcoe (n - 1)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    have hmul' := hmul n x
    simp only [show n ≠ 0 by omega, ↓reduceIte] at hmul'
    exact_mod_cast hmul'.symm
  · have hn0 : n = 0 := by omega
    subst hn0; simp only [hn, ↓reduceIte, add_zero]
    filter_upwards [Lp.coeFn_add ((off 0 : ℂ) • e 1) ((B 0 : ℂ) • e 0),
      Lp.coeFn_smul (off 0 : ℂ) (e 1), Lp.coeFn_smul (B 0 : ℂ) (e 0), hcoe 1, hcoe 0]
      with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5]
    have hmul' := hmul 0 x; simp only [↓reduceIte, add_zero] at hmul'
    exact_mod_cast hmul'.symm

end SharedBoltzmannSums

section HermiteSystem

/-- Hermite shifted harmonic-oscillator potential `U(x) = x^2 - 1`. -/
def hermiteU (x : ℝ) : ℝ := x ^ 2 - 1
lemma hermiteU_def (x : ℝ) : hermiteU x = x ^ 2 - 1 := by rfl

/-- Hermite sinusoidal coordinate `η(x) = x`. -/
def hermiteEta (x : ℝ) : ℝ := x
lemma hermiteEta_def (x : ℝ) : hermiteEta x = x := by rfl

/-- Hermite energy eigenvalue `E(n) = 2n`. -/
def hermiteE (n : ℕ) : ℝ := 2 * (n : ℝ)
lemma hermiteE_def (n : ℕ) : hermiteE n = 2 * (n : ℝ) := by rfl

/-- Hermite forward three-term coefficient `A_n = 1 / 2`. -/
def hermiteA (_ : ℕ) : ℝ := 1 / 2
lemma hermiteA_def (n : ℕ) : hermiteA n = 1 / 2 := by rfl

/-- Hermite diagonal three-term coefficient `B_n = 0`. -/
def hermiteB (_ : ℕ) : ℝ := 0
lemma hermiteB_def (n : ℕ) : hermiteB n = 0 := by rfl

/-- Hermite backward three-term coefficient `C_n = n`. -/
def hermiteC (n : ℕ) : ℝ := (n : ℝ)
lemma hermiteC_def (n : ℕ) : hermiteC n = (n : ℝ) := by rfl

/-- Symmetric off-diagonal matrix element `off_n = √((n + 1) / 2)` for Hermite. -/
def hermiteOff (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) / 2)
lemma hermiteOff_def (n : ℕ) : hermiteOff n = Real.sqrt (((n : ℝ) + 1) / 2) := by rfl

private lemma hermiteOff_sq (n : ℕ) : hermiteOff n ^ 2 = hermiteA n * hermiteC (n + 1) := by
  rw [hermiteOff_def, hermiteA_def, hermiteC_def, Real.sq_sqrt (by positivity)]
  push_cast; ring

/-- One-dimensional Hermite Schrödinger eigenvalue equation on `ℝ`:
`-ψₙ''(x) + (x^2 - 1) ψₙ(x) = 2n ψₙ(x)` for all `n : ℕ` and `x : ℝ`. -/
theorem hermiteFunction_schrodinger_ode (n : ℕ) (x : ℝ) :
    -deriv (deriv (TauCeti.hermiteFunction n)) x +
        (x ^ 2 - 1) * TauCeti.hermiteFunction n x =
      (2 * (n : ℝ)) * TauCeti.hermiteFunction n x := by
  have hderiv_fun : deriv (TauCeti.hermiteFunction n) = fun y : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y :=
    funext (TauCeti.deriv_hermiteFunction n)
  have hd2 : HasDerivAt (deriv (TauCeti.hermiteFunction n))
      (Real.sqrt ((n : ℝ) / 2) *
          (Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n - 1 - 1) x -
            Real.sqrt ((((n - 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n - 1 + 1) x) -
        Real.sqrt (((n : ℝ) + 1) / 2) *
          (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction n x -
            Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 2) x)) x := by
    rw [hderiv_fun]
    have h1 := (TauCeti.hasDerivAt_hermiteFunction (n - 1) x).const_mul (Real.sqrt ((n : ℝ) / 2))
    have h2 := (TauCeti.hasDerivAt_hermiteFunction (n + 1) x).const_mul
      (Real.sqrt (((n : ℝ) + 1) / 2))
    have hsub : HasDerivAt (fun y ↦
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y)
        (Real.sqrt ((n : ℝ) / 2) *
            (Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n - 1 - 1) x -
              Real.sqrt ((((n - 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n - 1 + 1) x) -
          Real.sqrt (((n : ℝ) + 1) / 2) *
            (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n + 1 - 1) x -
              Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) / 2) *
                TauCeti.hermiteFunction (n + 1 + 1) x)) x := h1.sub h2
    simpa only [Nat.add_sub_cancel] using hsub
  have hx2 : x ^ 2 * TauCeti.hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) *
          (Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 2) x +
            Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction n x) +
        Real.sqrt ((n : ℝ) / 2) *
          (Real.sqrt ((((n - 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n - 1 + 1) x +
            Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (n - 1 - 1) x) := by
    calc x ^ 2 * TauCeti.hermiteFunction n x = x * (x * TauCeti.hermiteFunction n x) := by ring
      _ = Real.sqrt (((n : ℝ) + 1) / 2) * (x * TauCeti.hermiteFunction (n + 1) x) +
            Real.sqrt ((n : ℝ) / 2) * (x * TauCeti.hermiteFunction (n - 1) x) := by
          rw [TauCeti.mul_hermiteFunction n x]; ring
      _ = _ := by
          rw [TauCeti.mul_hermiteFunction (n + 1) x, TauCeti.mul_hermiteFunction (n - 1) x,
            Nat.add_sub_cancel]
  rw [hd2.deriv]
  cases n with
  | zero =>
      simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, zero_add, Nat.cast_one]
        at hx2 ⊢
      have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by positivity)
      linear_combination hx2 + 2 * TauCeti.hermiteFunction 0 x * hsq
  | succ k =>
      have hk1 : k + 1 - 1 + 1 = k + 1 := by omega
      rw [hk1] at hx2 ⊢
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hx2 ⊢
      have hsq1 : Real.sqrt (((k : ℝ) + 1 + 1) / 2) * Real.sqrt (((k : ℝ) + 1 + 1) / 2) =
          ((k : ℝ) + 1 + 1) / 2 := Real.mul_self_sqrt (by positivity)
      have hsq0 : Real.sqrt (((k : ℝ) + 1) / 2) * Real.sqrt (((k : ℝ) + 1) / 2) =
          ((k : ℝ) + 1) / 2 := Real.mul_self_sqrt (by positivity)
      linear_combination hx2 + 2 * TauCeti.hermiteFunction (k + 1) x * hsq1 +
        2 * TauCeti.hermiteFunction (k + 1) x * hsq0

/-- Exact tridiagonal position matrix elements of `η(x) = x` for `TauCeti.hermiteFunction` on
`ℝ`. -/
theorem hermiteFunction_eta_matrix_element (m n : ℕ) :
    ∫ x : ℝ, TauCeti.hermiteFunction m x * (x * TauCeti.hermiteFunction n x) =
      if m = n + 1 then Real.sqrt (((n : ℝ) + 1) / 2)
      else if n = m + 1 then Real.sqrt ((n : ℝ) / 2)
      else 0 := by
  have hint1 : Integrable (fun x : ℝ ↦
      Real.sqrt (((n : ℝ) + 1) / 2) *
        (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n + 1) x)) :=
    ((TauCeti.memLp_two_hermiteFunction m).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n + 1))).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) *
        (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n - 1) x)) :=
    ((TauCeti.memLp_two_hermiteFunction m).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n - 1))).const_mul _
  have heq : (fun x : ℝ ↦ TauCeti.hermiteFunction m x * (x * TauCeti.hermiteFunction n x)) =
      fun x : ℝ ↦
        Real.sqrt (((n : ℝ) + 1) / 2) *
            (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n + 1) x) +
          Real.sqrt ((n : ℝ) / 2) *
            (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n - 1) x) :=
    funext fun x ↦ by rw [TauCeti.mul_hermiteFunction n x]; ring
  rw [heq, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m (n + 1),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m (n - 1)]
  by_cases h1 : m = n + 1
  · subst h1; simp [show n + 1 ≠ n - 1 by omega]
  · by_cases h2 : n = m + 1
    · subst h2; simp [h1]
    · simp only [h1, ↓reduceIte, h2, mul_zero, zero_add]
      cases n with
      | zero => simp
      | succ k =>
          have hne : m ≠ k := fun heq' ↦ h2 (by omega)
          simp [hne]

/-- Complex `L²(ℝ)` matrix-element correspondence between `x * ψₙ` in `TauCeti.hermiteHilbertBasis`
and `coreMat (tridiagCore hermiteB hermiteOff)`. -/
theorem hermite_eta_matrix_element_eq_coreMat (m n : ℕ) :
    (∫ x : ℝ, starRingEnd ℂ ((TauCeti.hermiteHilbertBasis ℂ m) x) *
        ((x : ℂ) * (TauCeti.hermiteHilbertBasis ℂ n) x)) =
      coreMat (tridiagCore hermiteB hermiteOff) m n := by
  have hae : (fun x : ℝ ↦ starRingEnd ℂ ((TauCeti.hermiteHilbertBasis ℂ m) x) *
        ((x : ℂ) * (TauCeti.hermiteHilbertBasis ℂ n) x)) =ᵐ[volume]
      fun x : ℝ ↦
        ((TauCeti.hermiteFunction m x * (x * TauCeti.hermiteFunction n x) : ℝ) : ℂ) := by
    have hm : ⇑(TauCeti.hermiteHilbertBasis ℂ m) =ᵐ[volume]
        fun x : ℝ ↦ ((TauCeti.hermiteFunction m x : ℝ) : ℂ) := by
      simpa [TauCeti.coe_hermiteHilbertBasis] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) m
    have hn : ⇑(TauCeti.hermiteHilbertBasis ℂ n) =ᵐ[volume]
        fun x : ℝ ↦ ((TauCeti.hermiteFunction n x : ℝ) : ℂ) := by
      simpa [TauCeti.coe_hermiteHilbertBasis] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n
    filter_upwards [hm, hn] with x hmx hnx
    rw [hmx, hnx, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, hermiteFunction_eta_matrix_element m n]
  obtain ⟨hd, hsub, hsup, hoff0⟩ :=
    (isTridiagCoreMat_iff (tridiagCore hermiteB hermiteOff) hermiteB hermiteOff).mp
      (tridiagCore_isTridiagCoreMat _ _)
  by_cases h1 : m = n + 1
  · subst h1; simp [hsub n, hermiteOff_def]
  · by_cases h2 : n = m + 1
    · subst h2; simp [h1, hsup m, hermiteOff_def, Nat.cast_add, Nat.cast_one]
    · by_cases h0 : m = n
      · subst h0; simp [hd m, hermiteB_def]
      · simp [h1, h2, hoff0 m n h0 h1 h2]

/-- Closed-form Hermite partition function `Z = (1 - e^{-2β})⁻¹` for `0 < β`. -/
theorem hermite_boltzmannZ_eq {β : ℝ} (hβ : 0 < β) :
    boltzmannZ β hermiteE = (1 - Real.exp (-2 * β))⁻¹ := by
  rw [boltzmannZ_def]
  have hs := (hasSum_exp_neg_geom (by positivity : 0 < 2 * β)).tsum_eq
  rw [show -(2 * β) = -2 * β by ring] at hs
  refine (tsum_congr fun n ↦ ?_).trans hs
  rw [hermiteE_def]; congr 1; ring

/-- Closed-form evaluation of the Hermite Boltzmann sum
`∑_{n=0}^∞ e^{-β(2n+1)} (n + 1) = e^{-β} / (1 - e^{-2β})^2`. -/
theorem hermite_boltzmannSum_eq {β : ℝ} (hβ : 0 < β) :
    ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) =
      Real.exp (-β) / (1 - Real.exp (-2 * β)) ^ 2 := by
  have hs := ((hasSum_exp_neg_mul_succ (by positivity : 0 < 2 * β)).mul_left
    (Real.exp (-β))).tsum_eq
  rw [← div_eq_mul_inv, show -(2 * β) = -2 * β by ring] at hs
  refine (tsum_congr fun n ↦ ?_).trans hs
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Exact Hermite Krylov moments (`\eqref{Hmum}`)** for `0 < β`:
`μ_{2m} = 2^{2m}` (independent of `β`) and `μ_{2m-1} = 0` for all `m ≥ 1`, wired to the physical
`L²(ℝ)` Schrödinger eigenbasis (`hermiteU`) and position observable (`hermiteEta`). -/
theorem krylovMoment_hermite {β : ℝ} (hβ : 0 < β) :
    let e := TauCeti.hermiteHilbertBasis ℂ
    let H_core := diagCore fun k ↦ (hermiteE k : ℂ)
    let η_core := tridiagCore hermiteB hermiteOff
    let η_phys := tridiagVec e hermiteB hermiteOff
    let Z := boltzmannZ β hermiteE
    Z = (1 - Real.exp (-2 * β))⁻¹ ∧ 0 < Z ∧
    (∀ n : ℕ, ∀ x : ℝ,
      -deriv (deriv (TauCeti.hermiteFunction n)) x + hermiteU x * TauCeti.hermiteFunction n x =
        hermiteE n * TauCeti.hermiteFunction n x) ∧
    (∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume]
      fun x : ℝ ↦ ((hermiteEta x * TauCeti.hermiteFunction n x : ℝ) : ℂ)) ∧
    (∀ m n : ℕ,
      (∫ x : ℝ, starRingEnd ℂ ((e m) x) * (((hermiteEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    Z * coreWightmanNormSq β hermiteE Z η_core =
      ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) ∧
    Z * coreWightmanNormSq β hermiteE Z η_core =
      Real.exp (-β) / (1 - Real.exp (-2 * β)) ^ 2 ∧
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core (C (4 : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β hermiteE Z H_core η_core (2 * m) = (2 : ℝ) ^ (2 * m) ∧
      coreWightmanMoment β hermiteE Z H_core η_core (2 * m - 1) = 0) ∧
    (∃ hM_eta : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (hermiteE p.1 + hermiteE p.2) / 2) * ‖coreMat η_core p.1 p.2‖ ^ 2,
      let D_eta := boltzmannMatrixHS e β hermiteE (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β hermiteE Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (hermiteE l + hermiteE n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) := by
  intro e H_core η_core η_phys Z
  have h2β : 0 < 2 * β := by positivity
  have hE_sum : Summable fun n : ℕ ↦ Real.exp (-β * hermiteE n) :=
    (hasSum_exp_neg_geom h2β).summable.congr fun n ↦ by rw [hermiteE_def]; congr 1; ring
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * hermiteE n) * hermiteB n ^ 2 := by
    simp [hermiteB_def]
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (hermiteE n + hermiteE (n + 1)) / 2) *
        (hermiteA n * hermiteC (n + 1)) * (2 : ℝ) ^ (2 * k) := fun k ↦ by
    refine (((summable_exp_neg_mul_nat_pow h2β 1).add
      (summable_exp_neg_mul_nat_pow h2β 0)).mul_left
      (Real.exp (-β) / 2 * (2 : ℝ) ^ (2 * k))).congr fun n ↦ ?_
    simp only [hermiteE_def, hermiteA_def, hermiteC_def, pow_zero, pow_one, mul_one]
    push_cast
    rw [show -β * (2 * (n : ℝ) + 2 * ((n : ℝ) + 1)) / 2 = -β + -(2 * β) * (n : ℝ) by ring,
      Real.exp_add]
    ring
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat η_core l n :=
    inner_basis_tridiagVec e hermiteB hermiteOff
  have hex := krylovMoment_wightman_exact e η_phys (E := hermiteE) (B := hermiteB)
    (off := hermiteOff) (A := hermiteA) (C := hermiteC) (ap := fun _ ↦ 2) (am := fun _ ↦ -2)
    (R0 := C 4) (R1 := 0) (Rm1 := 0) hη_phys ⟨0, Or.inr (by rw [hermiteOff_def]; positivity)⟩
    hermiteOff_sq (fun _ ↦ by simp) (fun _ ↦ by simp; norm_num)
    (fun n ↦ by simp only [hermiteE_def]; push_cast; ring)
    (fun n hn ↦ by simp only [hermiteE_def]; rw [Nat.cast_sub hn]; push_cast; ring)
    (fun _ ↦ by ring) (fun n ↦ by simp [hermiteB_def])
    hE_sum hB_sum hAC_sum
  rcases hex with ⟨hM_eta, _, hZ_pos, _, hD_hs, _, hD_phys, _, hL_all, ⟨hZ_tr, hZ_norm⟩,
    hmom_all⟩
  have htwocom : coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core (C (4 : ℝ)) := by
    have h := hL_all 2
    simp only [commPolyA_two, commPolyB_two, commPolyC_two, map_zero, LinearMap.comp_zero,
      add_zero] at h
    exact h
  have hnorm_sum : Z * coreWightmanNormSq β hermiteE Z η_core =
      ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) := by
    rw [hZ_norm]
    refine tsum_congr fun n ↦ ?_
    simp only [hermiteE_def, hermiteB_def, hermiteA_def, hermiteC_def]
    push_cast; ring_nf
  have hnorm_pos : 0 < Z * coreWightmanNormSq β hermiteE Z η_core := by
    rw [hnorm_sum, hermite_boltzmannSum_eq hβ]
    have h1q : 0 < 1 - Real.exp (-2 * β) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  have hode : ∀ n : ℕ, ∀ x : ℝ,
      -deriv (deriv (TauCeti.hermiteFunction n)) x + hermiteU x * TauCeti.hermiteFunction n x =
        hermiteE n * TauCeti.hermiteFunction n x := fun n x ↦ by
    rw [hermiteU_def, hermiteE_def]; exact hermiteFunction_schrodinger_ode n x
  have hη_ae : ∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume]
      fun x : ℝ ↦ ((hermiteEta x * TauCeti.hermiteFunction n x : ℝ) : ℂ) := by
    refine tridiagVec_Lp_ae_eq e (fun k ↦ by
        simpa [e, TauCeti.coe_hermiteHilbertBasis] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) k)
      hermiteEta hermiteB hermiteOff fun k x ↦ ?_
    rw [hermiteEta_def, hermiteOff_def, hermiteB_def, zero_mul, add_zero,
      TauCeti.mul_hermiteFunction k x]
    rcases k with _ | m
    · simp
    · simp [hermiteOff_def, Nat.cast_add, Nat.cast_one]
  have hη_mat : ∀ m n : ℕ,
      (∫ x : ℝ, starRingEnd ℂ ((e m) x) * (((hermiteEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n := fun m n ↦
    ⟨by simp only [hermiteEta_def]; rw [hermite_eta_matrix_element_eq_coreMat m n, hη_phys m n],
      hη_phys m n⟩
  refine ⟨hermite_boltzmannZ_eq hβ, hZ_pos, hode, hη_ae, hη_mat, hnorm_sum,
    hnorm_sum.trans (hermite_boltzmannSum_eq hβ), htwocom, fun m hm ↦ ?_,
    ⟨hM_eta, hD_hs, hZ_tr, hD_phys⟩⟩
  obtain ⟨_, heven, _, hodd⟩ := hmom_all m hm
  have hsum_even :
      ∑' n : ℕ, Real.exp (-β * (hermiteE n + hermiteE (n + 1)) / 2) *
          (hermiteA n * hermiteC (n + 1)) * (2 : ℝ) ^ (2 * m) =
        ((2 : ℝ) ^ (2 * m) / 2) * (Z * coreWightmanNormSq β hermiteE Z η_core) := by
    rw [hnorm_sum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hermiteE_def, hermiteA_def, hermiteC_def]
    push_cast; ring_nf
  have hcancel :
      (2 / (Z * coreWightmanNormSq β hermiteE Z η_core)) *
          (((2 : ℝ) ^ (2 * m) / 2) * (Z * coreWightmanNormSq β hermiteE Z η_core)) =
        (2 : ℝ) ^ (2 * m) := by
    rw [show (2 / (Z * coreWightmanNormSq β hermiteE Z η_core)) *
          (((2 : ℝ) ^ (2 * m) / 2) * (Z * coreWightmanNormSq β hermiteE Z η_core)) =
        (2 : ℝ) ^ (2 * m) * ((Z * coreWightmanNormSq β hermiteE Z η_core) /
          (Z * coreWightmanNormSq β hermiteE Z η_core)) by ring,
      div_self hnorm_pos.ne', mul_one]
  rw [heven, hsum_even, hcancel]
  exact ⟨rfl, hodd⟩

/-- **Hermite `main.tex:1686` stopping erratum**: because `μ_{2m} = 2^{2m}` satisfies
`μ₂ = 4 = λ^2` (`λ = 2`), `b₁ = 2` (`b₁^2 = 4`) and **`b₂ = 0`** (`W₁ = 0`, `O₂ = 0`), so
Hermite Lanczos orthogonalisation stops at `O₁`, NOT `O₂` (contrary to `main.tex:1686`),
wired directly to the physical `L²(ℝ)` eigenbasis (`hermiteU`, `hermiteEta`). -/
theorem hermite_erratum_stops_at_one {β : ℝ} (hβ : 0 < β) :
    let e := TauCeti.hermiteHilbertBasis ℂ
    let H_core := diagCore fun k ↦ (hermiteE k : ℂ)
    let η_core := tridiagCore hermiteB hermiteOff
    let η_phys := tridiagVec e hermiteB hermiteOff
    let Z := boltzmannZ β hermiteE
    let b := coreLanczosB β hermiteE Z H_core η_core
    let O := coreLanczosO β hermiteE Z H_core η_core
    let W := coreLanczosW β hermiteE Z H_core η_core
    (∀ n : ℕ, ∀ x : ℝ,
      -deriv (deriv (TauCeti.hermiteFunction n)) x + hermiteU x * TauCeti.hermiteFunction n x =
        hermiteE n * TauCeti.hermiteFunction n x) ∧
    (∀ m n : ℕ,
      (∫ x : ℝ, starRingEnd ℂ ((e m) x) * (((hermiteEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    b 1 ^ 2 = 4 ∧ b 1 = 2 ∧ 0 < b 1 ^ 2 ∧ b 2 = 0 ∧ b 2 ^ 2 = 0 ∧
    W 1 = 0 ∧ O 2 = 0 ∧
    (∃ hW1 : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (hermiteE p.1 + hermiteE p.2) / 2) * ‖coreMat (W 1) p.1 p.2‖ ^ 2,
      boltzmannMatrixHS e β hermiteE (coreMat (W 1)) hW1 = 0) ∧
    (∀ n ≥ 2, O n = 0 ∧ W n = 0 ∧ b (n + 1) = 0) ∧
    (∀ k : ℕ, coreWightmanInner β hermiteE Z (O k) (coreLiouville H_core (O k)) = 0) := by
  intro e H_core η_core η_phys Z b O W
  have h2β : 0 < 2 * β := by positivity
  rcases krylovMoment_hermite hβ with
    ⟨_, hZ_pos, hode, _, hη_mat, _, _, _, hmom, _⟩
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * hermiteE n) * hermiteB n ^ 2 := by
    simp [hermiteB_def]
  have hoff_sum : ∀ k ≤ 3, Summable fun n : ℕ ↦
      Real.exp (-β * (hermiteE n + hermiteE (n + 1)) / 2) * hermiteOff n ^ 2 *
        (hermiteE (n + 1) - hermiteE n) ^ (2 * k) := fun k _ ↦ by
    refine (((summable_exp_neg_mul_nat_pow h2β 1).add
      (summable_exp_neg_mul_nat_pow h2β 0)).mul_left
      (Real.exp (-β) / 2 * (2 : ℝ) ^ (2 * k))).congr fun n ↦ ?_
    simp only [hermiteOff_sq, hermiteE_def, hermiteA_def, hermiteC_def, pow_zero, pow_one, mul_one]
    push_cast
    rw [show -β * (2 * (n : ℝ) + 2 * ((n : ℝ) + 1)) / 2 = -β + -(2 * β) * (n : ℝ) by ring,
      Real.exp_add, show 2 * ((n : ℝ) + 1) - 2 * (n : ℝ) = 2 by ring]
    ring
  have hstop := wightman_geometric_stopping hZ_pos (lam := 2) (μ₂ := 4) two_pos hB_sum hoff_sum
    (fun m hm _ ↦ by
      rw [(hmom m hm).1]
      cases m with
      | zero => omega
      | succ k =>
          rw [Nat.add_sub_cancel, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
          congr 1)
    (fun m hm _ ↦ (hmom m hm).2)
    ⟨0, Or.inr (by rw [hermiteOff_def]; norm_num)⟩
  obtain ⟨_, _, hcase2⟩ := hstop
  obtain ⟨hb1_sq', hb1_pos, hb2_zero, hb2_sq, hW1_zero, hO2_zero, hstop2, hdiag0⟩ :=
    hcase2 (by norm_num)
  norm_num at hb1_sq'
  have hb1_eq : b 1 = 2 := by
    have hnn : 0 ≤ b 1 := coreLanczosB_nonneg _ _ _ _ _ 1
    nlinarith [sq_nonneg (b 1 - 2)]
  have hW1' : W 1 = 0 := hW1_zero
  have hW1_hs : ∃ hW1 : Summable fun p : ℕ × ℕ ↦
      Real.exp (-β * (hermiteE p.1 + hermiteE p.2) / 2) * ‖coreMat (W 1) p.1 p.2‖ ^ 2,
      boltzmannMatrixHS e β hermiteE (coreMat (W 1)) hW1 = 0 :=
    ⟨summable_zero.congr fun p ↦ by simp [hW1'],
      (boltzmannMatrixHS_eq_zero_iff e β hermiteE _ _).mpr fun _ _ ↦ by simp [hW1']⟩
  exact ⟨hode, hη_mat, hb1_sq', hb1_eq, hb1_pos, hb2_zero, hb2_sq, hW1_zero, hO2_zero, hW1_hs,
    hstop2, hdiag0⟩

end HermiteSystem

section LaguerreSystem

/-- Laguerre centrifugal harmonic-oscillator potential
`U(x) = x^2 + g(g - 1) / x^2 - (1 + 2g)`. -/
def laguerreU (g x : ℝ) : ℝ := x ^ 2 + g * (g - 1) / x ^ 2 - (1 + 2 * g)
lemma laguerreU_def (g x : ℝ) :
    laguerreU g x = x ^ 2 + g * (g - 1) / x ^ 2 - (1 + 2 * g) := by rfl

/-- Laguerre sinusoidal coordinate `η(x) = x^2`. -/
def laguerreEta (x : ℝ) : ℝ := x ^ 2
lemma laguerreEta_def (x : ℝ) : laguerreEta x = x ^ 2 := by rfl

/-- Laguerre energy eigenvalue `E(n) = 4n`. -/
def laguerreE (n : ℕ) : ℝ := 4 * (n : ℝ)
lemma laguerreE_def (n : ℕ) : laguerreE n = 4 * (n : ℝ) := by rfl

/-- Laguerre forward three-term coefficient `A_n = -(n + 1)`. -/
def laguerreA (n : ℕ) : ℝ := -((n : ℝ) + 1)
lemma laguerreA_def (n : ℕ) : laguerreA n = -((n : ℝ) + 1) := by rfl

/-- Laguerre diagonal three-term coefficient `B_n = 2n + g + 1 / 2`. -/
def laguerreB (g : ℝ) (n : ℕ) : ℝ := 2 * (n : ℝ) + g + 1 / 2
lemma laguerreB_def (g : ℝ) (n : ℕ) : laguerreB g n = 2 * (n : ℝ) + g + 1 / 2 := by rfl

/-- Laguerre backward three-term coefficient `C_n = -(n + g - 1 / 2)`. -/
def laguerreC (g : ℝ) (n : ℕ) : ℝ := -((n : ℝ) + g - 1 / 2)
lemma laguerreC_def (g : ℝ) (n : ℕ) : laguerreC g n = -((n : ℝ) + g - 1 / 2) := by rfl

/-- Symmetric off-diagonal matrix element `off_n = -√((n + 1)(n + g + 1/2))` for Laguerre. -/
def laguerreOff (g : ℝ) (n : ℕ) : ℝ := -Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2))
lemma laguerreOff_def (g : ℝ) (n : ℕ) :
    laguerreOff g n = -Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2)) := by rfl

private lemma laguerreOff_sq {g : ℝ} (hg : 1 < g) (n : ℕ) :
    laguerreOff g n ^ 2 = laguerreA n * laguerreC g (n + 1) := by
  rw [laguerreOff_def, neg_sq, Real.sq_sqrt (by positivity), laguerreA_def, laguerreC_def]
  push_cast; ring

/-- Laguerre radial eigenfunction `ψₙ(x) = √(2x) φₙ^{(g - 1/2)}(x^2)` on `(0, ∞)`. -/
def laguerreWave (g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * x) * Real.laguerreFun (g - 1 / 2) n (x ^ 2)
lemma laguerreWave_def (g : ℝ) (n : ℕ) (x : ℝ) :
    laguerreWave g n x = Real.sqrt (2 * x) * Real.laguerreFun (g - 1 / 2) n (x ^ 2) := by rfl

private lemma sq_image_Ioi : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact sq_pos_of_pos hx

private lemma sq_injOn_Ioi : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
  nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]

private lemma sq_hasDerivWithinAt_Ioi :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * x) (Ioi 0) x := fun x _ ↦ by
  simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt

private lemma integral_Ioi_sq_subst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    ∫ t in Ioi (0 : ℝ), f t = ∫ x in Ioi (0 : ℝ), (2 * x) • f (x ^ 2) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi sq_injOn_Ioi f
  rw [sq_image_Ioi] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hx))]

private lemma integrableOn_Ioi_sq_subst_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    IntegrableOn f (Ioi (0 : ℝ)) ↔ IntegrableOn (fun x ↦ (2 * x) • f (x ^ 2)) (Ioi (0 : ℝ)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi sq_injOn_Ioi f
  rw [sq_image_Ioi] at h
  refine h.trans (integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi)
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hx))]

private lemma continuousOn_laguerreWave (g : ℝ) (n : ℕ) :
    ContinuousOn (laguerreWave g n) (Ioi (0 : ℝ)) := by
  have hsq : MapsTo (fun x : ℝ ↦ x ^ 2) (Ioi 0) (Ioi 0) := fun x hx ↦ sq_pos_of_pos hx
  exact ((continuous_const.mul continuous_id).sqrt.continuousOn).mul
    ((Real.continuousOn_laguerreFun (g - 1 / 2) n).comp (continuous_pow 2).continuousOn hsq)

private lemma integrableOn_laguerreWave_mul_laguerreWave {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ laguerreWave g m x * laguerreWave g n x) (Ioi (0 : ℝ)) := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hint := integrableOn_poly_mul_laguerreWeight hα
    (unitLaguerrePoly (g - 1 / 2) m * unitLaguerrePoly (g - 1 / 2) n)
  have hint' : IntegrableOn (fun t : ℝ ↦
      Real.laguerreFun (g - 1 / 2) m t * Real.laguerreFun (g - 1 / 2) n t) (Ioi (0 : ℝ)) := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only
    rw [Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ ht0,
      Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ ht0, eval_mul]
    calc (unitLaguerrePoly (g - 1 / 2) m).eval t * (unitLaguerrePoly (g - 1 / 2) n).eval t *
          (t ^ (g - 1 / 2) * Real.exp (-t))
        = ((unitLaguerrePoly (g - 1 / 2) m).eval t *
              (unitLaguerrePoly (g - 1 / 2) n).eval t) *
            (Real.sqrt (laguerreWeight (g - 1 / 2) t) *
              Real.sqrt (laguerreWeight (g - 1 / 2) t)) := by
          rw [Real.mul_self_sqrt (laguerreWeight_pos _ ht0).le, laguerreWeight_def]
      _ = _ := by ring
  rw [integrableOn_Ioi_sq_subst_iff] at hint'
  refine hint'.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp only [smul_eq_mul, laguerreWave_def]
  have h2x_sq : Real.sqrt (2 * x) * Real.sqrt (2 * x) = 2 * x := Real.mul_self_sqrt (by positivity)
  linear_combination -(Real.laguerreFun (g - 1 / 2) m (x ^ 2) *
    Real.laguerreFun (g - 1 / 2) n (x ^ 2)) * h2x_sq

/-- Each Laguerre radial eigenfunction `laguerreWave g n` belongs to `L²((0, ∞))`. -/
theorem memLp_laguerreWave {g : ℝ} (hg : 1 < g) (n : ℕ) :
    MemLp (laguerreWave g n) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hae : AEStronglyMeasurable (laguerreWave g n) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuousOn_laguerreWave g n).aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq hae]
  exact (integrableOn_laguerreWave_mul_laguerreWave hg n n).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Ioi

/-- **Orthonormality of `laguerreWave g` on `(0, ∞)`** via change of variables `t = x^2`
to `Polynomial.integral_unitLaguerrePoly_mul_laguerreMeasure`. -/
theorem integral_laguerreWave_mul_laguerreWave {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), laguerreWave g m x * laguerreWave g n x = if m = n then 1 else 0 := by
  have hα : -1 < g - 1 / 2 := by linarith
  rw [← integral_unitLaguerrePoly_mul_laguerreMeasure hα m n,
    integral_laguerreMeasure_eq_setIntegral_Ioi hα]
  have hlag : ∫ t in Ioi (0 : ℝ), laguerreWeight (g - 1 / 2) t •
        ((unitLaguerrePoly (g - 1 / 2) m).eval t * (unitLaguerrePoly (g - 1 / 2) n).eval t) =
      ∫ t in Ioi (0 : ℝ),
        Real.laguerreFun (g - 1 / 2) m t * Real.laguerreFun (g - 1 / 2) n t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [smul_eq_mul, Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ ht0,
      Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ ht0]
    have hsq : Real.sqrt (laguerreWeight (g - 1 / 2) t) ^ 2 = laguerreWeight (g - 1 / 2) t :=
      Real.sq_sqrt (laguerreWeight_pos (g - 1 / 2) ht0).le
    calc laguerreWeight (g - 1 / 2) t *
          ((unitLaguerrePoly (g - 1 / 2) m).eval t * (unitLaguerrePoly (g - 1 / 2) n).eval t)
        = (Real.sqrt (laguerreWeight (g - 1 / 2) t) ^ 2) *
            ((unitLaguerrePoly (g - 1 / 2) m).eval t *
              (unitLaguerrePoly (g - 1 / 2) n).eval t) := by rw [hsq]
      _ = _ := by ring
  have hcov := integral_Ioi_sq_subst (fun t ↦
    Real.laguerreFun (g - 1 / 2) m t * Real.laguerreFun (g - 1 / 2) n t)
  rw [hlag, hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp only [smul_eq_mul, laguerreWave_def]
  have h2x_sq : Real.sqrt (2 * x) * Real.sqrt (2 * x) = 2 * x := Real.mul_self_sqrt (by positivity)
  linear_combination (Real.laguerreFun (g - 1 / 2) m (x ^ 2) *
    Real.laguerreFun (g - 1 / 2) n (x ^ 2)) * h2x_sq

/-- The `n`-th Laguerre radial wavefunction packaged in `L²((0, ∞); ℂ)`. -/
def laguerreWaveLp {g : ℝ} (hg : 1 < g) (n : ℕ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  ((memLp_laguerreWave hg n).ofReal (K := ℂ)).toLp _

lemma laguerreWaveLp_def {g : ℝ} (hg : 1 < g) (n : ℕ) :
    laguerreWaveLp hg n = ((memLp_laguerreWave hg n).ofReal (K := ℂ)).toLp _ := by rfl

lemma coeFn_laguerreWaveLp {g : ℝ} (hg : 1 < g) (n : ℕ) :
    ⇑(laguerreWaveLp hg n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ((laguerreWave g n x : ℝ) : ℂ) :=
  ((memLp_laguerreWave hg n).ofReal (K := ℂ)).coeFn_toLp

/-- Orthonormality of `laguerreWaveLp hg` in `Lp ℂ 2 (volume.restrict (Ioi 0))`. -/
theorem orthonormal_laguerreWaveLp {g : ℝ} (hg : 1 < g) :
    Orthonormal ℂ (laguerreWaveLp hg) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℂ (laguerreWaveLp hg m x) (laguerreWaveLp hg n x))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ ((laguerreWave g m x * laguerreWave g n x : ℝ) : ℂ) := by
    filter_upwards [coeFn_laguerreWaveLp hg m, coeFn_laguerreWaveLp hg n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal,
    integral_laguerreWave_mul_laguerreWave hg m n]
  split_ifs <;> simp

private lemma orthogonal_laguerreWaveLp_part_eq_zero {g : ℝ} (hg : 1 < g)
    {h : ℝ → ℝ} (hm : Measurable h) (hmem : MemLp h 2 (volume.restrict (Ioi (0 : ℝ))))
    (horth : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), laguerreWave g n x * h x = 0) :
    ∫ x in Ioi (0 : ℝ), h x ^ 2 = 0 := by
  have hα : -1 < g - 1 / 2 := by linarith
  let α : ℝ := g - 1 / 2
  let u : ℝ → ℝ := fun t ↦
    if 0 < t then h (Real.sqrt t) / Real.sqrt (laguerreWeight α t * (2 * Real.sqrt t)) else 0
  have hmeas_sqrt : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hu_meas : Measurable u := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (hm.comp hmeas_sqrt).div
      (((measurable_laguerreWeight α).mul (measurable_const.mul hmeas_sqrt)).sqrt)
  have hu_sq_eq : ∀ t ∈ Ioi (0 : ℝ), laguerreWeight α t * u t ^ 2 =
      (2 * Real.sqrt t)⁻¹ * h (Real.sqrt t) ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpos_w : 0 < laguerreWeight α t := laguerreWeight_pos α ht0
    have hpos_s : 0 < 2 * Real.sqrt t := mul_pos two_pos (Real.sqrt_pos.mpr ht0)
    simp only [u, ht0, ↓reduceIte, div_pow, Real.sq_sqrt (mul_pos hpos_w hpos_s).le]
    field_simp [hpos_w.ne', hpos_s.ne']
  have h_sq_int : IntegrableOn (fun x ↦ h x ^ 2) (Ioi (0 : ℝ)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hmem
  have hu_int_Ioi : IntegrableOn (fun t ↦ laguerreWeight α t * u t ^ 2) (Ioi (0 : ℝ)) := by
    refine (IntegrableOn.congr_fun ?_ (fun t ht ↦ (hu_sq_eq t ht).symm) measurableSet_Ioi)
    rw [integrableOn_Ioi_sq_subst_iff]
    refine h_sq_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    simp only [smul_eq_mul, Real.sqrt_sq hx0.le]
    field_simp [hx0.ne']
  have hu_mem : MemLp u 2 (laguerreMeasure α) := by
    rw [memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable, integrable_laguerreMeasure_iff hα]
    exact hu_int_Ioi.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  let uLp : Lp ℝ 2 (laguerreMeasure α) := hu_mem.toLp u
  have hu_inner : ∀ n : ℕ, inner ℝ (unitLaguerreHilbertBasis α hα n) uLp = 0 := fun n ↦ by
    have hae : (fun t ↦ inner ℝ ((unitLaguerreHilbertBasis α hα n) t) (uLp t))
        =ᵐ[laguerreMeasure α] fun t ↦ (unitLaguerrePoly α n).eval t * u t := by
      filter_upwards [coeFn_unitLaguerreHilbertBasis hα n, hu_mem.coeFn_toLp] with t hbt hut
      rw [hbt, hut, Real.inner_apply]
    rw [L2.inner_def, integral_congr_ae hae, integral_laguerreMeasure_eq_setIntegral_Ioi hα]
    have hpt : ∫ t in Ioi (0 : ℝ), laguerreWeight α t • ((unitLaguerrePoly α n).eval t * u t) =
        ∫ t in Ioi (0 : ℝ), Real.laguerreFun α n t *
          (h (Real.sqrt t) / Real.sqrt (2 * Real.sqrt t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpos_w : 0 < laguerreWeight α t := laguerreWeight_pos α ht0
      simp only [u, ht0, ↓reduceIte, smul_eq_mul]
      rw [Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight α n ht0, Real.sqrt_mul hpos_w.le]
      have hsqw : laguerreWeight α t =
          Real.sqrt (laguerreWeight α t) * Real.sqrt (laguerreWeight α t) :=
        (Real.mul_self_sqrt hpos_w.le).symm
      nth_rw 1 [hsqw]
      have hrtw : Real.sqrt (laguerreWeight α t) ≠ 0 := (Real.sqrt_pos.mpr hpos_w).ne'
      field_simp [hrtw]
    rw [hpt, integral_Ioi_sq_subst]
    refine (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans (horth n)
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hpos_2x : 0 < 2 * x := mul_pos two_pos hx0
    have hsq2x : Real.sqrt (2 * x) * Real.sqrt (2 * x) = 2 * x := Real.mul_self_sqrt hpos_2x.le
    have hrt2x : Real.sqrt (2 * x) ≠ 0 := (Real.sqrt_pos.mpr hpos_2x).ne'
    have h2x_div : (2 * x) / Real.sqrt (2 * x) = Real.sqrt (2 * x) :=
      (div_eq_iff hrt2x).mpr hsq2x.symm
    simp only [smul_eq_mul, Real.sqrt_sq hx0.le]
    calc (2 * x) * (Real.laguerreFun α n (x ^ 2) * (h x / Real.sqrt (2 * x)))
        = Real.laguerreFun α n (x ^ 2) * h x * ((2 * x) / Real.sqrt (2 * x)) := by ring
      _ = Real.laguerreFun α n (x ^ 2) * h x * Real.sqrt (2 * x) := by rw [h2x_div]
      _ = laguerreWave g n x * h x := by rw [laguerreWave_def]; ring
  have hu0 : uLp = 0 := (unitLaguerreHilbertBasis α hα).repr.injective <| by
    ext n; rw [HilbertBasis.repr_apply_apply, hu_inner n, map_zero]; rfl
  have hu_norm : inner ℝ uLp uLp = 0 := by rw [hu0, inner_zero_left]
  have hae2 : (fun t ↦ inner ℝ (uLp t) (uLp t)) =ᵐ[laguerreMeasure α] fun t ↦ u t ^ 2 := by
    filter_upwards [hu_mem.coeFn_toLp] with t hut
    rw [hut, Real.inner_apply, sq]
  rw [L2.inner_def, integral_congr_ae hae2, integral_laguerreMeasure_eq_setIntegral_Ioi hα]
    at hu_norm
  have htransfer : ∫ t in Ioi (0 : ℝ), laguerreWeight α t • u t ^ 2 =
      ∫ x in Ioi (0 : ℝ), h x ^ 2 := by
    calc ∫ t in Ioi (0 : ℝ), laguerreWeight α t • u t ^ 2
        = ∫ t in Ioi (0 : ℝ), (2 * Real.sqrt t)⁻¹ * h (Real.sqrt t) ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            simpa only [smul_eq_mul] using hu_sq_eq t ht
      _ = ∫ x in Ioi (0 : ℝ), h x ^ 2 := by
          rw [integral_Ioi_sq_subst]
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hx0 : 0 < x := mem_Ioi.mp hx
          simp only [smul_eq_mul, Real.sqrt_sq hx0.le]
          field_simp [hx0.ne']
  rw [← htransfer, hu_norm]

/-- **Completeness of `laguerreWaveLp` in `L²((0, ∞); ℂ)`**, lifted from
`Polynomial.unitLaguerreHilbertBasis` via real and imaginary parts. -/
theorem orthogonal_span_range_laguerreWaveLp_eq_bot {g : ℝ} (hg : 1 < g) :
    (Submodule.span ℂ (Set.range (laguerreWaveLp hg)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let h0 : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have h0_meas : Measurable h0 := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_ae : (f : ℝ → ℂ) =ᵐ[μ] h0 := (Lp.aestronglyMeasurable f).ae_eq_mk
  let h_re : ℝ → ℝ := fun x ↦ (h0 x).re
  let h_im : ℝ → ℝ := fun x ↦ (h0 x).im
  have hre_meas : Measurable h_re := Complex.continuous_re.measurable.comp h0_meas
  have him_meas : Measurable h_im := Complex.continuous_im.measurable.comp h0_meas
  have hh0_mem : MemLp h0 2 μ := (Lp.memLp f).ae_eq hf_ae
  have hre_mem : MemLp h_re 2 μ :=
    hh0_mem.norm.mono' hre_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ Complex.abs_re_le_norm (h0 x))
  have him_mem : MemLp h_im 2 μ :=
    hh0_mem.norm.mono' him_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ Complex.abs_im_le_norm (h0 x))
  have horth_re_im : ∀ n : ℕ,
      (∫ x in Ioi (0 : ℝ), laguerreWave g n x * h_re x = 0) ∧
        (∫ x in Ioi (0 : ℝ), laguerreWave g n x * h_im x = 0) := fun n ↦ by
    have h0_in : ⟪laguerreWaveLp hg n, f⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self n)) hf
    have hint_f : Integrable (fun x ↦ ((laguerreWave g n x : ℝ) : ℂ) * h0 x) μ :=
      ((memLp_laguerreWave hg n).ofReal (K := ℂ)).integrable_mul hh0_mem
    have hae_in : (fun x ↦ inner ℂ (laguerreWaveLp hg n x) (f x)) =ᵐ[μ]
        fun x ↦ ((laguerreWave g n x : ℝ) : ℂ) * h0 x := by
      filter_upwards [coeFn_laguerreWaveLp hg n, hf_ae] with x hnx hfx
      rw [hnx, hfx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [L2.inner_def, integral_congr_ae hae_in] at h0_in
    have hre_int := integral_re hint_f
    have him_int := integral_im hint_f
    rw [h0_in, map_zero] at hre_int him_int
    refine ⟨?_, ?_⟩
    · have hpt_re : ∀ x, RCLike.re (((laguerreWave g n x : ℝ) : ℂ) * h0 x) =
          laguerreWave g n x * h_re x := fun x ↦ by
        simp [RCLike.re_to_complex, h_re]
      simpa only [μ, hpt_re] using hre_int
    · have hpt_im : ∀ x, RCLike.im (((laguerreWave g n x : ℝ) : ℂ) * h0 x) =
          laguerreWave g n x * h_im x := fun x ↦ by
        simp [RCLike.im_to_complex, h_im]
      simpa only [μ, hpt_im] using him_int
  have hsq_re := orthogonal_laguerreWaveLp_part_eq_zero hg hre_meas hre_mem
    fun n ↦ (horth_re_im n).1
  have hsq_im := orthogonal_laguerreWaveLp_part_eq_zero hg him_meas him_mem
    fun n ↦ (horth_re_im n).2
  have hre_sq_int : Integrable (fun x ↦ h_re x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hre_meas.aestronglyMeasurable).mp hre_mem
  have him_sq_int : Integrable (fun x ↦ h_im x ^ 2) μ :=
    (memLp_two_iff_integrable_sq him_meas.aestronglyMeasurable).mp him_mem
  have hfn_norm : (⟪f, f⟫_ℂ).re = 0 := by
    have hae_ff : (fun x ↦ inner ℂ (f x) (f x)) =ᵐ[μ]
        fun x ↦ (((h_re x ^ 2 + h_im x ^ 2 : ℝ) : ℂ)) := by
      filter_upwards [hf_ae] with x hfx
      rw [hfx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_apply]
      simp only [h_re, h_im, sq, Complex.ofReal_add, Complex.ofReal_mul]
    rw [L2.inner_def, integral_congr_ae hae_ff, integral_complex_ofReal, Complex.ofReal_re,
      integral_add hre_sq_int him_sq_int, hsq_re, hsq_im, add_zero]
  have hnorm_sq : ‖f‖ ^ 2 = 0 := by
    have h1 : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by simp [← Complex.ofReal_pow]
    linarith [hfn_norm, h1]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- **Orthonormal Hilbert basis of `L²((0, ∞); ℂ)`** formed by the Laguerre centrifugal
oscillator eigenfunctions `laguerreWave g n` for `1 < g`. -/
def laguerreHilbertBasis {g : ℝ} (hg : 1 < g) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_laguerreWaveLp hg)
    (orthogonal_span_range_laguerreWaveLp_eq_bot hg)

lemma laguerreHilbertBasis_def {g : ℝ} (hg : 1 < g) :
    laguerreHilbertBasis hg = HilbertBasis.mkOfOrthogonalEqBot (orthonormal_laguerreWaveLp hg)
      (orthogonal_span_range_laguerreWaveLp_eq_bot hg) := by rfl

lemma coeFn_laguerreHilbertBasis {g : ℝ} (hg : 1 < g) (n : ℕ) :
    ⇑(laguerreHilbertBasis hg n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ((laguerreWave g n x : ℝ) : ℂ) := by
  have h : laguerreHilbertBasis hg n = laguerreWaveLp hg n := by
    rw [laguerreHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]; exact coeFn_laguerreWaveLp hg n

/-- **Laguerre Schrödinger eigenvalue equation** on `(0, ∞)`:
`-ψₙ''(x) + (x^2 + g(g - 1)/x^2 - (1 + 2g)) ψₙ(x) = 4n ψₙ(x)` for `0 < x`. -/
theorem laguerreWave_schrodinger_ode (g : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    -deriv (deriv (laguerreWave g n)) x +
        (x ^ 2 + g * (g - 1) / x ^ 2 - (1 + 2 * g)) * laguerreWave g n x =
      4 * (n : ℝ) * laguerreWave g n x := by
  let α : ℝ := g - 1 / 2
  let P := Polynomial.unitLaguerrePoly α n
  let phi : ℝ → ℝ := Real.laguerreFun α n
  let phi' : ℝ → ℝ := fun u ↦
    (α / (2 * u) - 1 / 2) * phi u + P.derivative.eval u * u ^ (α / 2) * Real.exp (-u / 2)
  let G : ℝ → ℝ := fun u ↦ u * phi' u
  have h1 : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (laguerreWave g n) ((phi (y ^ 2) + 4 * G (y ^ 2)) / Real.sqrt (2 * y)) y := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have h2y_pos : 0 < 2 * y := mul_pos two_pos hy0
    have hsq_pos : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hrt : HasDerivAt (fun z ↦ Real.sqrt (2 * z)) (1 / Real.sqrt (2 * y)) y := by
      have hd := ((hasDerivAt_id' y).const_mul 2).sqrt h2y_pos.ne'
      refine hd.congr_deriv ?_
      exact mul_div_mul_left 1 (Real.sqrt (2 * y)) two_ne_zero
    have hcomp : HasDerivAt (fun z ↦ phi (z ^ 2)) (2 * y * phi' (y ^ 2)) y := by
      have hg2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have hd := HasDerivAt.comp (h := fun z : ℝ ↦ z ^ 2) y
        (Real.hasDerivAt_laguerreFun α n hsq_pos) hg2
      refine hd.congr_deriv ?_; dsimp [phi']; ring
    refine (hrt.mul hcomp).congr_deriv ?_
    have hrt_sq : Real.sqrt (2 * y) * Real.sqrt (2 * y) = 2 * y := Real.mul_self_sqrt h2y_pos.le
    have hrt_ne : Real.sqrt (2 * y) ≠ 0 := (Real.sqrt_pos.mpr h2y_pos).ne'
    dsimp only [G]
    field_simp [hrt_ne]
    linear_combination (2 * y * phi' (y ^ 2)) * hrt_sq
  have hev : deriv (laguerreWave g n) =ᶠ[𝓝 x]
      fun y ↦ (phi (y ^ 2) + 4 * G (y ^ 2)) / Real.sqrt (2 * y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (h1 y hy).deriv
  have h2x_pos : 0 < 2 * x := mul_pos two_pos hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx
  have hphi_comp : HasDerivAt (fun y ↦ phi (y ^ 2)) (2 * x * phi' (x ^ 2)) x := by
    have hg2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd := HasDerivAt.comp (h := fun z : ℝ ↦ z ^ 2) x
      (Real.hasDerivAt_laguerreFun α n hx2_pos) hg2
    refine hd.congr_deriv ?_; dsimp [phi']; ring
  have hG_comp : HasDerivAt (fun y ↦ G (y ^ 2))
      (2 * x * (-((4 * (n : ℝ) + 2 * α + 2) / 4 - x ^ 2 / 4 - α ^ 2 / (4 * x ^ 2)) *
        phi (x ^ 2))) x := by
    have hg2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd := HasDerivAt.comp (h := fun z : ℝ ↦ z ^ 2) x
      (Real.laguerreFun_sturmLiouville_ode α n hx2_pos) hg2
    refine hd.congr_deriv ?_; ring
  have hrt : HasDerivAt (fun y ↦ Real.sqrt (2 * y)) (1 / Real.sqrt (2 * x)) x := by
    have hd := ((hasDerivAt_id' x).const_mul 2).sqrt h2x_pos.ne'
    refine hd.congr_deriv ?_
    exact mul_div_mul_left 1 (Real.sqrt (2 * x)) two_ne_zero
  have hquot := ((hphi_comp.add (hG_comp.const_mul 4)).div hrt
    (Real.sqrt_pos.mpr h2x_pos).ne').congr_of_eventuallyEq hev
  rw [hquot.deriv, laguerreWave_def]
  have hrt_ne : Real.sqrt (2 * x) ≠ 0 := (Real.sqrt_pos.mpr h2x_pos).ne'
  have hpi : ((fun y ↦ phi (y ^ 2)) + fun y ↦ 4 * G (y ^ 2)) x = phi (x ^ 2) + 4 * G (x ^ 2) := rfl
  have hphi_eq : Real.laguerreFun (g - 1 / 2) n (x ^ 2) = phi (x ^ 2) := rfl
  rw [hpi, hphi_eq]
  dsimp only [G, α]
  have hsq2 : Real.sqrt (2 * x) ^ 2 = 2 * x := Real.sq_sqrt h2x_pos.le
  have hinv_rt : 1 / Real.sqrt (2 * x) = Real.sqrt (2 * x) / (2 * x) := by
    rw [div_eq_div_iff hrt_ne h2x_pos.ne', one_mul, ← sq, hsq2]
  have hQ : 16 * x ^ 2 *
        (-((4 * (n : ℝ) + 2 * (g - 1 / 2) + 2) / 4 - x ^ 2 / 4 -
          (g - 1 / 2) ^ 2 / (4 * x ^ 2))) - 1 =
      4 * x ^ 2 * (x ^ 2 + g * (g - 1) / x ^ 2 - (1 + 2 * g) - 4 * (n : ℝ)) := by
    field_simp [hx.ne']; ring
  have hd2_eq :
      ((2 * x * phi' (x ^ 2) +
          4 * (2 * x * (-((4 * (n : ℝ) + 2 * (g - 1 / 2) + 2) / 4 - x ^ 2 / 4 -
            (g - 1 / 2) ^ 2 / (4 * x ^ 2)) * phi (x ^ 2)))) * Real.sqrt (2 * x) -
        (phi (x ^ 2) + 4 * (x ^ 2 * phi' (x ^ 2))) * (1 / Real.sqrt (2 * x))) /
        Real.sqrt (2 * x) ^ 2 =
      (x ^ 2 + g * (g - 1) / x ^ 2 - (1 + 2 * g) - 4 * (n : ℝ)) *
        (Real.sqrt (2 * x) * phi (x ^ 2)) := by
    rw [hinv_rt, hsq2]
    have hnum_eq :
        ((2 * x * phi' (x ^ 2) +
            4 * (2 * x * (-((4 * (n : ℝ) + 2 * (g - 1 / 2) + 2) / 4 - x ^ 2 / 4 -
              (g - 1 / 2) ^ 2 / (4 * x ^ 2)) * phi (x ^ 2)))) * Real.sqrt (2 * x) -
          (phi (x ^ 2) + 4 * (x ^ 2 * phi' (x ^ 2))) * (Real.sqrt (2 * x) / (2 * x))) /
          (2 * x) =
        Real.sqrt (2 * x) * phi (x ^ 2) *
          (16 * x ^ 2 * (-((4 * (n : ℝ) + 2 * (g - 1 / 2) + 2) / 4 - x ^ 2 / 4 -
            (g - 1 / 2) ^ 2 / (4 * x ^ 2))) - 1) / (4 * x ^ 2) := by
      field_simp [hx.ne']; ring
    rw [hnum_eq, hQ]
    field_simp [hx.ne']
  rw [hd2_eq]; ring

private lemma unitLaguerrePoly_threeTerm {α : ℝ} (hα : -1 < α) (n : ℕ) (t : ℝ) :
    t * (unitLaguerrePoly α n).eval t =
      -Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + α + 1)) * (unitLaguerrePoly α (n + 1)).eval t +
        (2 * (n : ℝ) + α + 1) * (unitLaguerrePoly α n).eval t +
        -Real.sqrt ((n : ℝ) * ((n : ℝ) + α)) * (unitLaguerrePoly α (n - 1)).eval t := by
  let c : ℕ → ℝ := fun k ↦ Real.sqrt ((k ! : ℝ) / Real.Gamma ((k : ℝ) + α + 1))
  have hc_step (k : ℕ) :
      c (k + 1) = Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) * c k := by
    have hk_pos : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓ := Real.Gamma_add_one hk_pos.ne'
    rw [← Real.sqrt_mul (div_nonneg (by positivity) hk_pos.le)]
    dsimp only [c]; congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    rw [show (k : ℝ) + 1 + α + 1 = (k : ℝ) + α + 1 + 1 by ring, hΓ]
    field_simp [hk_pos.ne']
  have hmul_next (k : ℕ) :
      Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) * c (k + 1) = ((k : ℝ) + 1) * c k := by
    have hk_pos : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hc_step k, ← mul_assoc, ← Real.sqrt_mul (mul_nonneg (by positivity) hk_pos.le)]
    rw [show (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) * (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) =
      ((k : ℝ) + 1) ^ 2 by field_simp [hk_pos.ne'], Real.sqrt_sq (by positivity)]
  have hmul_prev (k : ℕ) :
      ((k : ℝ) + α + 1) * c (k + 1) = Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) * c k := by
    have hk_pos : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) * ((k : ℝ) + α + 1) =
        Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) := by
      calc Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) * ((k : ℝ) + α + 1)
          = Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) *
              Real.sqrt (((k : ℝ) + α + 1) ^ 2) := by rw [Real.sqrt_sq hk_pos.le]
        _ = Real.sqrt ((((k : ℝ) + 1) / ((k : ℝ) + α + 1)) * ((k : ℝ) + α + 1) ^ 2) := by
            rw [← Real.sqrt_mul (div_nonneg (by positivity) hk_pos.le)]
        _ = Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) := by
            congr 1; field_simp [hk_pos.ne']
    calc ((k : ℝ) + α + 1) * c (k + 1)
        = (Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + α + 1)) * ((k : ℝ) + α + 1)) * c k := by
            rw [hc_step k]; ring
      _ = Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + α + 1)) * c k := by rw [h1]
  have heval_u (k : ℕ) : (unitLaguerrePoly α k).eval t = c k * (genLaguerre ℝ α k).eval t := by
    rw [unitLaguerrePoly_def, eval_mul, eval_C]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_add, zero_mul, Real.sqrt_zero, neg_zero, mul_zero, add_zero,
      Nat.zero_sub, heval_u, genLaguerre_zero, genLaguerre_one, eval_one, eval_sub, eval_C,
      eval_X]
    have h0 := hmul_next 0
    simp only [Nat.cast_zero, zero_add, one_mul] at h0
    calc t * (c 0 * 1) = -c 0 * (α + 1 - t) + (α + 1) * (c 0 * 1) := by ring
      _ = -(Real.sqrt (α + 1) * c 1) * (α + 1 - t) + (α + 1) * (c 0 * 1) := by rw [← h0]
      _ = _ := by ring
  · have hrec := congrArg (eval t) (genLaguerre_mul_succ_of_one_le ℝ α (Nat.succ_pos m))
    simp only [Nat.succ_eq_add_one, eval_mul, eval_sub, eval_C, eval_X, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one] at hrec
    rw [Nat.add_sub_cancel, heval_u (m + 1), heval_u (m + 2), heval_u m]
    have h1 := hmul_next (m + 1)
    have h2 := hmul_prev m
    push_cast at h1 h2 ⊢
    rw [show (m : ℝ) + 1 + α = (m : ℝ) + α + 1 by ring] at h1 ⊢
    linear_combination c (m + 1) * hrec + (genLaguerre ℝ α (m + 2)).eval t * h1 -
      (genLaguerre ℝ α m).eval t * h2

/-- Pointwise multiplication by `η(x) = x^2` on `laguerreWave g n` (`1 < g`). -/
theorem laguerreWave_eta_mul {g : ℝ} (hg : 1 < g) (n : ℕ) (x : ℝ) :
    x ^ 2 * laguerreWave g n x =
      laguerreOff g n * laguerreWave g (n + 1) x +
        laguerreB g n * laguerreWave g n x +
        (-Real.sqrt ((n : ℝ) * ((n : ℝ) + g - 1 / 2))) * laguerreWave g (n - 1) x := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hpoly := unitLaguerrePoly_threeTerm hα n (x ^ 2)
  simp only [laguerreWave_def, Real.laguerreFun_def, laguerreOff_def, laguerreB_def]
  have h1 : (n : ℝ) + (g - 1 / 2) + 1 = (n : ℝ) + g + 1 / 2 := by ring
  have h2 : 2 * (n : ℝ) + (g - 1 / 2) + 1 = 2 * (n : ℝ) + g + 1 / 2 := by ring
  have h3 : (n : ℝ) + (g - 1 / 2) = (n : ℝ) + g - 1 / 2 := by ring
  rw [h1, h2, h3] at hpoly
  linear_combination Real.sqrt (2 * x) * (x ^ 2) ^ ((g - 1 / 2) / 2) * Real.exp (-(x ^ 2) / 2) *
    hpoly

/-- Exact tridiagonal matrix elements of `η(x) = x^2` in the Laguerre basis on `(0, ∞)`. -/
theorem laguerreWave_eta_matrix_element {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), laguerreWave g m x * (x ^ 2 * laguerreWave g n x) =
      if m = n then 2 * (n : ℝ) + g + 1 / 2
      else if m = n + 1 then -Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2))
      else if n = m + 1 then -Real.sqrt ((n : ℝ) * ((n : ℝ) + g - 1 / 2))
      else 0 := by
  have h1 : IntegrableOn (fun x : ℝ ↦
      laguerreOff g n * (laguerreWave g m x * laguerreWave g (n + 1) x)) (Ioi 0) :=
    (integrableOn_laguerreWave_mul_laguerreWave hg m (n + 1)).const_mul _
  have h2 : IntegrableOn (fun x : ℝ ↦
      laguerreB g n * (laguerreWave g m x * laguerreWave g n x)) (Ioi 0) :=
    (integrableOn_laguerreWave_mul_laguerreWave hg m n).const_mul _
  have h3 : IntegrableOn (fun x : ℝ ↦
      (-Real.sqrt ((n : ℝ) * ((n : ℝ) + g - 1 / 2))) *
        (laguerreWave g m x * laguerreWave g (n - 1) x)) (Ioi 0) :=
    (integrableOn_laguerreWave_mul_laguerreWave hg m (n - 1)).const_mul _
  have h12 : IntegrableOn (fun x : ℝ ↦
      laguerreOff g n * (laguerreWave g m x * laguerreWave g (n + 1) x) +
        laguerreB g n * (laguerreWave g m x * laguerreWave g n x)) (Ioi 0) := h1.add h2
  have heq : (fun x : ℝ ↦ laguerreWave g m x * (x ^ 2 * laguerreWave g n x)) =
      fun x : ℝ ↦
        (laguerreOff g n * (laguerreWave g m x * laguerreWave g (n + 1) x) +
          laguerreB g n * (laguerreWave g m x * laguerreWave g n x)) +
          (-Real.sqrt ((n : ℝ) * ((n : ℝ) + g - 1 / 2))) *
            (laguerreWave g m x * laguerreWave g (n - 1) x) :=
    funext fun x ↦ by rw [laguerreWave_eta_mul hg n x]; ring
  rw [heq, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_laguerreWave_mul_laguerreWave hg m (n + 1),
    integral_laguerreWave_mul_laguerreWave hg m n,
    integral_laguerreWave_mul_laguerreWave hg m (n - 1)]
  by_cases h0 : m = n
  · subst h0; simp [laguerreB_def]
    cases m <;> simp
  · by_cases h1' : m = n + 1
    · subst h1'; simp [laguerreOff_def, show n + 1 ≠ n - 1 by omega]
    · by_cases h2' : n = m + 1
      · subst h2'; simp [h1']
      · simp only [h0, ↓reduceIte, h1', h2', mul_zero, zero_add, add_zero]
        cases n with
        | zero => simp
        | succ k =>
            have hne : m ≠ k := fun _ ↦ h2' (by omega)
            simp [hne]

/-- Complex `L²((0, ∞))` matrix-element correspondence between `x^2 * ψₙ` in
`laguerreHilbertBasis hg` and `coreMat (tridiagCore (laguerreB g) (laguerreOff g))`. -/
theorem laguerre_eta_matrix_element_eq_coreMat {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    (∫ x in Ioi (0 : ℝ), starRingEnd ℂ ((laguerreHilbertBasis hg m) x) *
        (((x ^ 2 : ℝ) : ℂ) * (laguerreHilbertBasis hg n) x)) =
      coreMat (tridiagCore (laguerreB g) (laguerreOff g)) m n := by
  have hae : (fun x : ℝ ↦ starRingEnd ℂ ((laguerreHilbertBasis hg m) x) *
        (((x ^ 2 : ℝ) : ℂ) * (laguerreHilbertBasis hg n) x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ((laguerreWave g m x * (x ^ 2 * laguerreWave g n x) : ℝ) : ℂ) := by
    filter_upwards [coeFn_laguerreHilbertBasis hg m, coeFn_laguerreHilbertBasis hg n]
      with x hmx hnx
    rw [hmx, hnx, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, laguerreWave_eta_matrix_element hg m n]
  obtain ⟨hd, hsub, hsup, hoff0⟩ :=
    (isTridiagCoreMat_iff (tridiagCore (laguerreB g) (laguerreOff g))
      (laguerreB g) (laguerreOff g)).mp (tridiagCore_isTridiagCoreMat _ _)
  by_cases h0 : m = n
  · subst h0; simp [hd m, laguerreB_def]
  · by_cases h1 : m = n + 1
    · subst h1; simp [hsub n, laguerreOff_def]
    · by_cases h2 : n = m + 1
      · subst h2; simp [h1, hsup m, laguerreOff_def, Nat.cast_add, Nat.cast_one]
        congr 2; ring
      · simp [h0, h1, h2, hoff0 m n h0 h1 h2]

/-- Closed-form Laguerre partition function `Z = (1 - e^{-4β})⁻¹` for `0 < β`. -/
theorem laguerre_boltzmannZ_eq {β : ℝ} (hβ : 0 < β) :
    boltzmannZ β laguerreE = (1 - Real.exp (-4 * β))⁻¹ := by
  rw [boltzmannZ_def]
  have hs := (hasSum_exp_neg_geom (by positivity : 0 < 4 * β)).tsum_eq
  rw [show -(4 * β) = -4 * β by ring] at hs
  refine (tsum_congr fun n ↦ ?_).trans hs
  rw [laguerreE_def]; congr 1; ring

/-- Closed-form evaluation of the Laguerre Boltzmann sum in `\eqref{Lmu}`:
`∑_{n=0}^∞ e^{-2β(2n+1)} (n + 1)(n + g + 1/2) =
  e^{-2β}(g + 1/2 + (3/2 - g) e^{-4β}) / (1 - e^{-4β})^3`. -/
theorem laguerre_boltzmannSum_eq {β : ℝ} (hβ : 0 < β) (g : ℝ) :
    ∑' n : ℕ, Real.exp (-2 * β * (2 * (n : ℝ) + 1)) *
        ((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2) =
      Real.exp (-2 * β) * (g + 1 / 2 + (3 / 2 - g) * Real.exp (-4 * β)) /
        (1 - Real.exp (-4 * β)) ^ 3 := by
  have h4β : 0 < 4 * β := by positivity
  have hcomb := ((hasSum_exp_neg_mul_succ_add_two h4β).add
    ((hasSum_exp_neg_mul_succ h4β).mul_left (g - 3 / 2))).mul_left (Real.exp (-2 * β))
  have h1q : 1 - Real.exp (-4 * β) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  rw [show -(4 * β) = -4 * β by ring] at hcomb
  rw [show Real.exp (-2 * β) * (2 / (1 - Real.exp (-4 * β)) ^ 3 +
      (g - 3 / 2) * ((1 - Real.exp (-4 * β)) ^ 2)⁻¹) =
      Real.exp (-2 * β) * (g + 1 / 2 + (3 / 2 - g) * Real.exp (-4 * β)) /
        (1 - Real.exp (-4 * β)) ^ 3 by field_simp [h1q]; ring] at hcomb
  refine (tsum_congr fun n ↦ ?_).trans hcomb.tsum_eq
  have hexp : Real.exp (-2 * β * (2 * (n : ℝ) + 1)) =
      Real.exp (-2 * β) * Real.exp (-4 * β * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- **Exact Laguerre Wightman Krylov moments (`\eqref{Lmu}`)**, closed-form Boltzmann evaluation,
strict `0 < μ₂ < 16`, and genuine Lanczos stopping at `O₂` (`b₁ ≠ 0`, `b₂ ≠ 0`, `b₃ = 0`) for
`1 < g` and `0 < β`, wired to `L²((0, ∞))` (`laguerreU`, `laguerreEta`). -/
theorem krylovMoment_laguerre {g β : ℝ} (hg : 1 < g) (hβ : 0 < β) :
    let e := laguerreHilbertBasis hg
    let H_core := diagCore fun k ↦ (laguerreE k : ℂ)
    let η_core := tridiagCore (laguerreB g) (laguerreOff g)
    let η_phys := tridiagVec e (laguerreB g) (laguerreOff g)
    let Z := boltzmannZ β laguerreE
    let μ₂ : ℝ := (2 ^ 5 / (Z * coreWightmanNormSq β laguerreE Z η_core)) *
      ∑' n : ℕ, Real.exp (-2 * β * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2)
    let lb := coreLanczosB β laguerreE Z H_core η_core
    let O := coreLanczosO β laguerreE Z H_core η_core
    let W := coreLanczosW β laguerreE Z H_core η_core
    Z = (1 - Real.exp (-4 * β))⁻¹ ∧ 0 < Z ∧
    (∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ),
      -deriv (deriv (laguerreWave g n)) x + laguerreU g x * laguerreWave g n x =
        laguerreE n * laguerreWave g n x) ∧
    (∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ((laguerreEta x * laguerreWave g n x : ℝ) : ℂ)) ∧
    (∀ m n : ℕ,
      (∫ x in Ioi (0 : ℝ), starRingEnd ℂ ((e m) x) * (((laguerreEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core (C (16 : ℝ)) +
        Polynomial.aeval H_core (C (-(16 * (g + 1 / 2))) - C 8 * X) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m) =
        (2 ^ (4 * m + 1) / (Z * coreWightmanNormSq β laguerreE Z η_core)) *
          ∑' n : ℕ, Real.exp (-2 * β * (2 * (n : ℝ) + 1)) *
            ((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2) ∧
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m) = (4 : ℝ) ^ (2 * (m - 1)) * μ₂ ∧
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m - 1) = 0) ∧
    μ₂ = (2 ^ 5 / (Z * coreWightmanNormSq β laguerreE Z η_core)) *
      (Real.exp (-2 * β) * (g + 1 / 2 + (3 / 2 - g) * Real.exp (-4 * β)) /
        (1 - Real.exp (-4 * β)) ^ 3) ∧
    (0 < μ₂ ∧ μ₂ < 16) ∧
    lb 1 ^ 2 = μ₂ ∧ lb 2 ^ 2 = 16 - μ₂ ∧ lb 1 ≠ 0 ∧ lb 2 ≠ 0 ∧ lb 3 = 0 ∧
    (∀ n ≥ 3, O n = 0 ∧ W n = 0 ∧ lb (n + 1) = 0) ∧
    (∀ k : ℕ, coreWightmanInner β laguerreE Z (O k) (coreLiouville H_core (O k)) = 0) ∧
    (∃ hM_eta : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (laguerreE p.1 + laguerreE p.2) / 2) * ‖coreMat η_core p.1 p.2‖ ^ 2,
      let D_eta := boltzmannMatrixHS e β laguerreE (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β laguerreE Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (laguerreE l + laguerreE n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) := by
  intro e H_core η_core η_phys Z μ₂ lb O W
  have h4β : 0 < 4 * β := by positivity
  have hE_sum : Summable fun n : ℕ ↦ Real.exp (-β * laguerreE n) :=
    (hasSum_exp_neg_geom h4β).summable.congr fun n ↦ by rw [laguerreE_def]; congr 1; ring
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * laguerreE n) * laguerreB g n ^ 2 := by
    refine ((((summable_exp_neg_mul_nat_pow h4β 2).mul_left 4).add
      ((summable_exp_neg_mul_nat_pow h4β 1).mul_left (4 * (g + 1 / 2)))).add
      ((summable_exp_neg_mul_nat_pow h4β 0).mul_left ((g + 1 / 2) ^ 2))).congr fun n ↦ ?_
    simp only [laguerreE_def, laguerreB_def, pow_zero, pow_one, mul_one]; ring
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
        (laguerreA n * laguerreC g (n + 1)) * (4 : ℝ) ^ (2 * k) := fun k ↦ by
    refine ((((summable_exp_neg_mul_nat_pow h4β 2).add
      ((summable_exp_neg_mul_nat_pow h4β 1).mul_left (g + 3 / 2))).add
      ((summable_exp_neg_mul_nat_pow h4β 0).mul_left (g + 1 / 2))).mul_left
      (Real.exp (-2 * β) * (4 : ℝ) ^ (2 * k))).congr fun n ↦ ?_
    simp only [laguerreE_def, laguerreA_def, laguerreC_def, pow_zero, pow_one, mul_one]
    push_cast
    rw [show -β * (4 * (n : ℝ) + 4 * ((n : ℝ) + 1)) / 2 = -2 * β + -(4 * β) * (n : ℝ) by ring,
      Real.exp_add]
    ring
  let Rm1 : ℝ[X] := C (-(16 * (g + 1 / 2))) - C 8 * X
  have hR_diag : ∀ n : ℕ, (C (16 : ℝ)).eval (laguerreE n) * laguerreB g n =
      -Rm1.eval (laguerreE n) := fun n ↦ by
    simp only [laguerreE_def, laguerreB_def, Rm1, eval_sub, eval_mul, eval_C, eval_X]
    ring
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat η_core l n :=
    inner_basis_tridiagVec e (laguerreB g) (laguerreOff g)
  have hex := krylovMoment_wightman_exact e η_phys (E := laguerreE) (B := laguerreB g)
    (off := laguerreOff g) (A := laguerreA) (C := laguerreC g)
    (ap := fun _ ↦ 4) (am := fun _ ↦ -4) (R0 := C 16) (R1 := 0) (Rm1 := Rm1)
    hη_phys ⟨0, Or.inl (by simp [laguerreB_def]; linarith)⟩ (laguerreOff_sq hg)
    (fun _ ↦ by simp) (fun _ ↦ by simp; norm_num)
    (fun n ↦ by simp only [laguerreE_def]; push_cast; ring)
    (fun n hn ↦ by simp only [laguerreE_def]; rw [Nat.cast_sub hn]; push_cast; ring)
    (fun _ ↦ by ring) hR_diag hE_sum hB_sum hAC_sum
  rcases hex with ⟨hM_eta, _, hZ_pos, _, hD_hs, _, hD_phys, _, hL_all, ⟨hZ_tr, hZ_norm⟩,
    hmom_all⟩
  have htwocom : coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core (C (16 : ℝ)) + Polynomial.aeval H_core Rm1 := by
    have h := hL_all 2
    rw [commPolyA_two, commPolyB_two, commPolyC_two, map_zero, LinearMap.comp_zero, add_zero]
      at h
    exact h
  let S : ℝ := ∑' n : ℕ, Real.exp (-2 * β * (2 * (n : ℝ) + 1)) *
    ((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2)
  have hS_pos : 0 < S := by
    dsimp only [S]; rw [laguerre_boltzmannSum_eq hβ g]
    have hq_pos : 0 < Real.exp (-4 * β) := Real.exp_pos _
    have hq_lt : Real.exp (-4 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1q : 0 < 1 - Real.exp (-4 * β) := sub_pos.mpr hq_lt
    have hlin : 0 < g + 1 / 2 + (3 / 2 - g) * Real.exp (-4 * β) := by nlinarith
    positivity
  have hAC_eq (n : ℕ) :
      Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
          (laguerreA n * laguerreC g (n + 1)) =
        Real.exp (-2 * β * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) * ((n : ℝ) + g + 1 / 2) := by
    simp only [laguerreE_def, laguerreA_def, laguerreC_def]; push_cast; ring_nf
  have hAC0 : Summable fun n : ℕ ↦
      Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
        (laguerreA n * laguerreC g (n + 1)) :=
    (hAC_sum 0).congr fun n ↦ by simp only [mul_zero, pow_zero, mul_one]
  have hZ_norm_split : Z * coreWightmanNormSq β laguerreE Z η_core =
      (∑' n : ℕ, Real.exp (-β * laguerreE n) * laguerreB g n ^ 2) + 2 * S := by
    rw [hZ_norm]
    have h2AC : (fun n : ℕ ↦
          Real.exp (-β * laguerreE n) * laguerreB g n ^ 2 +
            2 * Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
              (laguerreA n * laguerreC g (n + 1))) =
        fun n ↦ Real.exp (-β * laguerreE n) * laguerreB g n ^ 2 +
          2 * (Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
            (laguerreA n * laguerreC g (n + 1))) :=
      funext fun n ↦ by ring
    rw [h2AC, hB_sum.tsum_add (hAC0.mul_left 2), tsum_mul_left]
    congr 2; exact tsum_congr hAC_eq
  have hB_pos : 0 < ∑' n : ℕ, Real.exp (-β * laguerreE n) * laguerreB g n ^ 2 := by
    have h0 : 0 < Real.exp (-β * laguerreE 0) * laguerreB g 0 ^ 2 := by
      simp only [laguerreE_def, laguerreB_def, Nat.cast_zero, mul_zero, zero_add]; positivity
    exact lt_of_lt_of_le h0 (hB_sum.le_tsum 0 fun _ _ ↦ by positivity)
  have hden_pos : 0 < Z * coreWightmanNormSq β laguerreE Z η_core := by
    rw [hZ_norm_split]; linarith
  have hmom_m : ∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m) =
        (2 ^ (4 * m + 1) / (Z * coreWightmanNormSq β laguerreE Z η_core)) * S ∧
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m) = (4 : ℝ) ^ (2 * (m - 1)) * μ₂ ∧
      coreWightmanMoment β laguerreE Z H_core η_core (2 * m - 1) = 0 := fun m hm ↦ by
    obtain ⟨_, heven, _, hodd⟩ := hmom_all m hm
    have heven_eq : coreWightmanMoment β laguerreE Z H_core η_core (2 * m) =
        (2 ^ (4 * m + 1) / (Z * coreWightmanNormSq β laguerreE Z η_core)) * S := by
      rw [heven]
      have hts : ∑' n : ℕ, Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) *
            (laguerreA n * laguerreC g (n + 1)) * (4 : ℝ) ^ (2 * m) =
          (4 : ℝ) ^ (2 * m) * S := by
        simp_rw [hAC_eq, tsum_mul_right]; ring
      rw [hts, show (4 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (4 * m) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring]
      rw [pow_succ', div_mul_eq_mul_div, div_mul_eq_mul_div]; ring
    have hgeom : coreWightmanMoment β laguerreE Z H_core η_core (2 * m) =
        (4 : ℝ) ^ (2 * (m - 1)) * μ₂ := by
      rw [heven_eq]; dsimp only [μ₂]
      cases m with
      | zero => omega
      | succ k =>
          rw [Nat.add_sub_cancel, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          have hpow : (2 : ℝ) ^ (4 * (k + 1) + 1) = (2 : ℝ) ^ (2 * (2 * k)) * (2 : ℝ) ^ 5 := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; ring
    exact ⟨heven_eq, hgeom, hodd⟩
  have hμ_bnd : 0 < μ₂ ∧ μ₂ < 16 := by
    have hμ_eq : μ₂ = 16 * (2 * S / (Z * coreWightmanNormSq β laguerreE Z η_core)) := by
      dsimp only [μ₂, S]; ring
    rw [hμ_eq]
    refine ⟨mul_pos (by norm_num) (div_pos (mul_pos two_pos hS_pos) hden_pos), ?_⟩
    have hfrac_lt : 2 * S / (Z * coreWightmanNormSq β laguerreE Z η_core) < 1 := by
      rw [div_lt_one hden_pos, hZ_norm_split]; linarith
    linarith
  have hoff_sum : ∀ k ≤ 3, Summable fun n : ℕ ↦
      Real.exp (-β * (laguerreE n + laguerreE (n + 1)) / 2) * laguerreOff g n ^ 2 *
        (laguerreE (n + 1) - laguerreE n) ^ (2 * k) := fun k _ ↦
    (hAC_sum k).congr fun n ↦ by
      rw [laguerreOff_sq hg n, laguerreE_def, laguerreE_def]; push_cast; ring_nf
  have hstop := wightman_geometric_stopping hZ_pos (lam := 4) (μ₂ := μ₂) (by norm_num)
    hB_sum hoff_sum (fun m hm _ ↦ (hmom_m m hm).2.1) (fun m hm _ ↦ (hmom_m m hm).2.2)
    ⟨0, Or.inl (by simp [laguerreB_def]; linarith)⟩
  obtain ⟨hb1_sq, hcase1, _⟩ := hstop
  obtain ⟨hb1_pos, hb2_sq, hb2_pos, hb3_zero, _, _, hstop3, hdiag0⟩ :=
    hcase1 ⟨hμ_bnd.1, by simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using hμ_bnd.2⟩
  have hode : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ),
      -deriv (deriv (laguerreWave g n)) x + laguerreU g x * laguerreWave g n x =
        laguerreE n * laguerreWave g n x := fun n x hx ↦ by
    rw [laguerreU_def, laguerreE_def]; exact laguerreWave_schrodinger_ode g n (mem_Ioi.mp hx)
  have hη_ae : ∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ((laguerreEta x * laguerreWave g n x : ℝ) : ℂ) := by
    refine tridiagVec_Lp_ae_eq e (coeFn_laguerreHilbertBasis hg) laguerreEta
      (laguerreB g) (laguerreOff g) fun k x ↦ ?_
    rw [laguerreEta_def, laguerreWave_eta_mul hg k x]
    rcases k with _ | m
    · simp only [↓reduceIte, Nat.cast_zero, zero_mul, Real.sqrt_zero, neg_zero, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      simp only [laguerreOff_def, Nat.cast_add, Nat.cast_one]
      rw [show (m : ℝ) + 1 + g - 1 / 2 = (m : ℝ) + g + 1 / 2 by ring]
  have hη_mat : ∀ m n : ℕ,
      (∫ x in Ioi (0 : ℝ), starRingEnd ℂ ((e m) x) * (((laguerreEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n := fun m n ↦
    ⟨by simp only [laguerreEta_def]
        rw [laguerre_eta_matrix_element_eq_coreMat hg m n, hη_phys m n], hη_phys m n⟩
  refine ⟨laguerre_boltzmannZ_eq hβ, hZ_pos, hode, hη_ae, hη_mat, htwocom, hmom_m,
    by dsimp only [μ₂]; rw [laguerre_boltzmannSum_eq hβ g], hμ_bnd, hb1_sq,
    by simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using hb2_sq,
    sq_pos_iff.mp hb1_pos, sq_pos_iff.mp hb2_pos, hb3_zero, hstop3, hdiag0,
    ⟨hM_eta, hD_hs, hZ_tr, hD_phys⟩⟩

end LaguerreSystem

end

end Papers.arxiv_2403_06391

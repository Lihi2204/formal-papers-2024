module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested Resonance Integrals and Beat-Note Conditions (`arXiv:2404.17478`, Sec. III & Apps. A, C)

This module formalizes the time-ordered oscillating integrals and multi-photon resonance
conditions of Section III (`main.tex:263–383`), Appendix A (`main.tex:748–790`), and Appendix C
(`main.tex:856–884`) of `arXiv:2404.17478`:

## Main definitions

* `beatNote`, `beatNoteShaped`: integer beat-note indices `N(m, μ) = K m + L μ` (`main.tex:266`)
  and `N(M, m, μ) = M + K m + L μ` (`main.tex:759`).
* `oscPhase`: oscillating phase `exp(i (2π/T) N t)`.
* `dysonIter`, `dysonIntegral`: exact Dyson-ordered nested Bochner integrals
  `J_{N₁,…,N_k}(T) = ∫_0^T dt₁ ∫_0^{t₁} dt₂ ⋯ ∫_0^{t_{k-1}} dt_k exp(i (2π/T) ∑ N_j t_j)`
  matching `eq:Dyson terms` (`main.tex:106`).
* `reversedResonanceIntegral`: the index-reversed ordering `t_k ≥ ⋯ ≥ t₁` printed in
  `main.tex:279` (used to document the Case-1 ordering discrepancy against `eq:Int 2`).

## Main results

* `dysonIntegral_one` (`main.tex:298–303`, Eqs. `eq:Z1`, `eq:firstordercondition`).
* `dysonIntegral_two` (`main.tex:334–339`, Eq. `eq:Int 2`, all four cases verbatim).
* `dysonIntegral_three`: exact closed form for `J_{N₁,N₂,N₃}(T)` (`N_j ≠ 0`), repairing the
  sign on `δ_{N₂+N₃}/N₁` and restoring the three-body resonance term `δ_{N₁+N₂+N₃}/N₁` in
  `main.tex:378` (Eq. `eq:Int 3`).
* `dysonIntegral_four`: exact closed form for `J_{N₁,N₂,N₃,N₄}(T)` (`N_j ≠ 0`), enabling
  purely algebraic evaluation of `Z_4^{(m=1)}`.
* `reversedResonanceIntegral_counterexample`, `int3_printed_sign_counterexample`,
  `int3_three_body_counterexample`: Case-1 discrepancy witnesses for `main.tex:279, 378`.
* `no_spurious_resonance_of_detuning_bound`, `beatNote_ne_zero`, `two_photon_resonance_iff`,
  `three_photon_no_resonance`, `four_photon_resonance_iff`, `shaped_two_photon_resonance_iff`,
  and `benchmark_params_satisfy_order4` (Appendix C, `main.tex:856–884`).
-/

public section

noncomputable section

open Complex MeasureTheory intervalIntegral

namespace Papers.arxiv_2404_17478

/-! ### Beat-Note Frequencies and Nested Dyson Integrals -/

/-- Dimensionless beat-note index `N(m, μ) = K m + L μ` for a rectangular pulse
(`main.tex:266`, Eq. `eq:Nj`). -/
@[expose] def beatNote (K L m μ : ℤ) : ℤ := K * m + L * μ

/-- Generalized beat-note index `N(M, m, μ) = M + K m + L μ` for a Fourier-shaped pulse
(`main.tex:759`, Eq. `eq:N shaped`). -/
@[expose] def beatNoteShaped (K L M m μ : ℤ) : ℤ := M + K * m + L * μ

/-- Fundamental angular frequency `ω(T) = 2π i / T` of the gate interval `[0, T]`. -/
@[expose] def gateFreq (T : ℝ) : ℂ := Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ))

/-- Oscillating exponential `exp(i (2π/T) N t)` appearing in the interaction-picture
Hamiltonian (`main.tex:273, 279`). -/
@[expose] def oscPhase (T : ℝ) (N : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (gateFreq T * (N : ℂ) * (t : ℂ))

/-- Formula for the rectangular beat-note index `N(m, μ) = K m + L μ`. -/
theorem beatNote_eq (K L m μ : ℤ) : beatNote K L m μ = K * m + L * μ := rfl

/-- Odd parity of `beatNote` under simultaneous sign flip `(m, μ) ↦ (-m, -μ)`. -/
theorem beatNote_neg (K L m μ : ℤ) : beatNote K L (-m) (-μ) = -beatNote K L m μ := by
  unfold beatNote; ring

/-- Formula for the shaped beat-note index `N(M, m, μ) = M + K m + L μ`. -/
theorem beatNoteShaped_eq (K L M m μ : ℤ) :
    beatNoteShaped K L M m μ = M + K * m + L * μ := rfl

/-- Zero-harmonic shaped beat note reduces to the rectangular beat note. -/
theorem beatNoteShaped_zero_harmonic (K L m μ : ℤ) :
    beatNoteShaped K L 0 m μ = beatNote K L m μ := by
  unfold beatNoteShaped beatNote; ring

/-- Odd parity of `beatNoteShaped` under simultaneous sign flip `(M, m, μ) ↦ (-M, -m, -μ)`. -/
theorem beatNoteShaped_neg (K L M m μ : ℤ) :
    beatNoteShaped K L (-M) (-m) (-μ) = -beatNoteShaped K L M m μ := by
  unfold beatNoteShaped; ring

/-- Fundamental angular frequency formula `ω(T) = i (2π / T)`. -/
theorem gateFreq_eq (T : ℝ) : gateFreq T = Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ)) := rfl

/-- Explicit exponential formula for the oscillating phase `oscPhase T N t`. -/
theorem oscPhase_eq_exp (T : ℝ) (N : ℤ) (t : ℝ) :
    oscPhase T N t = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ)) * (N : ℂ) * (t : ℂ)) :=
  rfl

/-- Iterated Dyson-ordered integral `t ↦ ∫_0^t ds₁ e^{i(2π/T) N₁ s₁} ∫_0^{s₁} ⋯` over
`0 ≤ s_k ≤ ⋯ ≤ s₁ ≤ t` (`main.tex:106`). -/
def dysonIter (T : ℝ) : List ℤ → ℝ → ℂ
  | [], _ => 1
  | N :: Ns, t => ∫ s in (0 : ℝ)..t, oscPhase T N s * dysonIter T Ns s

/-- Full Dyson-ordered nested resonance integral `J_{N₁,…,N_k}(T)` over `[0, T]`
(`main.tex:106, 279`). -/
def dysonIntegral (T : ℝ) (Ns : List ℤ) : ℂ := dysonIter T Ns T

/-- The index-reversed nested integral `∫_0^T dt_k ⋯ ∫_0^{t_2} dt_1 exp(i (2π/T) ∑ N_j t_j)`
as literally written in `main.tex:279` (Eq. `eq:resonance integral`). -/
def reversedResonanceIntegral (T : ℝ) (Ns : List ℤ) : ℂ := dysonIntegral T Ns.reverse

/-! ### Elementary 1D Oscillating Integrals -/

private lemma gateFreq_ne_zero {T : ℝ} (hT : T ≠ 0) : gateFreq T ≠ 0 := by
  unfold gateFreq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  exact mul_ne_zero Complex.I_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hpi) hTc)

private lemma oscPhase_zero_int (T : ℝ) (t : ℝ) : oscPhase T 0 t = 1 := by
  simp [oscPhase]

private lemma oscPhase_at_zero (T : ℝ) (N : ℤ) : oscPhase T N 0 = 1 := by
  simp [oscPhase]

private lemma oscPhase_at_T {T : ℝ} (hT : T ≠ 0) (N : ℤ) : oscPhase T N T = 1 := by
  unfold oscPhase gateFreq
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have heq : Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ)) * (N : ℂ) * (T : ℂ) =
      (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hTc]
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I N

private lemma oscPhase_mul (T : ℝ) (N M : ℤ) (t : ℝ) :
    oscPhase T N t * oscPhase T M t = oscPhase T (N + M) t := by
  unfold oscPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_oscPhase (T : ℝ) (N : ℤ) : Continuous (oscPhase T N) := by
  unfold oscPhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma integral_oscPhase_on (T : ℝ) (hT : T ≠ 0) (N : ℤ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, oscPhase T N s =
      if N = 0 then (t : ℂ) else (oscPhase T N t - 1) / (gateFreq T * (N : ℂ)) := by
  split_ifs with hN
  · subst hN
    simp [oscPhase_zero_int]
  · have hωN : gateFreq T * (N : ℂ) ≠ 0 :=
      mul_ne_zero (gateFreq_ne_zero hT) (Int.cast_ne_zero.mpr hN)
    have hd : ∀ s : ℝ,
        HasDerivAt (fun x : ℝ ↦ oscPhase T N x / (gateFreq T * (N : ℂ))) (oscPhase T N s) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ ↦ gateFreq T * (N : ℂ) * (x : ℂ))
          (gateFreq T * (N : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (gateFreq T * (N : ℂ))
      have h2 := h1.cexp.div_const (gateFreq T * (N : ℂ))
      have hval : oscPhase T N s * (gateFreq T * (N : ℂ)) / (gateFreq T * (N : ℂ)) =
          oscPhase T N s := mul_div_cancel_right₀ _ hωN
      exact h2.congr_deriv hval
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_oscPhase T N).intervalIntegrable 0 t)
    rw [hftc, oscPhase_at_zero, ← sub_div]

private lemma integral_oscPhase_full {T : ℝ} (hT : T ≠ 0) (N : ℤ) :
    ∫ s in (0 : ℝ)..T, oscPhase T N s = if N = 0 then (T : ℂ) else 0 := by
  rw [integral_oscPhase_on T hT N T]
  split_ifs
  · rfl
  · rw [oscPhase_at_T hT, sub_self, zero_div]

private lemma integral_t_mul_oscPhase_on {T : ℝ} (hT : T ≠ 0) (N : ℤ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (s : ℂ) * oscPhase T N s =
      if N = 0 then (t : ℂ) ^ 2 / 2
      else (t : ℂ) * oscPhase T N t / (gateFreq T * (N : ℂ)) -
        (oscPhase T N t - 1) / (gateFreq T * (N : ℂ)) ^ 2 := by
  split_ifs with hN
  · subst hN
    simp only [oscPhase_zero_int, mul_one]
    have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 / 2) (s : ℂ) s := by
      intro s
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).div_const (2 : ℂ)
      have hval : (2 : ℂ) * (s : ℂ) ^ 1 * 1 / 2 = (s : ℂ) := by ring
      simpa [hval] using h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Complex.continuous_ofReal.intervalIntegrable 0 t)
    simpa using hftc
  · set a : ℂ := gateFreq T * (N : ℂ)
    have ha : a ≠ 0 := mul_ne_zero (gateFreq_ne_zero hT) (Int.cast_ne_zero.mpr hN)
    have hd : ∀ s : ℝ,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) * oscPhase T N x / a - oscPhase T N x / a ^ 2)
          ((s : ℂ) * oscPhase T N s) s := by
      intro s
      have hexp : HasDerivAt (fun x : ℝ ↦ oscPhase T N x) (oscPhase T N s * a) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
        simpa [oscPhase, a] using h1.cexp
      have hprod := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul hexp).div_const a
      have hsub := hprod.sub (hexp.div_const (a ^ 2))
      refine hsub.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
      field_simp [ha]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((Complex.continuous_ofReal.mul (continuous_oscPhase T N)).intervalIntegrable 0 t)
    rw [hftc, Complex.ofReal_zero, zero_mul, zero_div, oscPhase_at_zero]
    field_simp [ha]
    ring

private lemma integral_t_mul_oscPhase_full {T : ℝ} (hT : T ≠ 0) (N : ℤ) :
    ∫ s in (0 : ℝ)..T, (s : ℂ) * oscPhase T N s =
      if N = 0 then (T : ℂ) ^ 2 / 2 else (T : ℂ) / (gateFreq T * (N : ℂ)) := by
  rw [integral_t_mul_oscPhase_on hT N T]
  split_ifs
  · rfl
  · rw [oscPhase_at_T hT, mul_one, sub_self, zero_div, sub_zero]

/-! ### Exact Closed Forms for Orders 1, 2, 3, and 4 -/

/-- **First-order resonance integral (`main.tex:298–303`, Eqs. `eq:Z1`, `eq:firstordercondition`)**:
`I_{N₁}(T) = T` if `N₁ = 0`, and `I_{N₁}(T) = 0` for every nonzero integer `N₁ ∈ ℤ*`. -/
theorem dysonIntegral_one {T : ℝ} (hT : T ≠ 0) (N₁ : ℤ) :
    dysonIntegral T [N₁] = if N₁ = 0 then (T : ℂ) else 0 := by
  change ∫ s in (0 : ℝ)..T, oscPhase T N₁ s * 1 = _
  simp_rw [mul_one]
  exact integral_oscPhase_full hT N₁

/-- **Second-order resonance integral (`main.tex:334–339`, Eq. `eq:Int 2`)**:
under the Dyson ordering `t₁ ≥ t₂`, all four non-vanishing branches match Eq. `eq:Int 2`
verbatim:
* `T^2 / 2` when `N₁ = 0, N₂ = 0`;
* `i T^2 / (2π N₂)` when `N₁ = 0, N₂ ≠ 0`;
* `-i T^2 / (2π N₁)` when `N₁ ≠ 0, N₂ = 0`;
* `-i T^2 / (2π N₂)` when `N₁ ≠ 0, N₂ ≠ 0, N₁ + N₂ = 0`;
* `0` otherwise. -/
theorem dysonIntegral_two {T : ℝ} (hT : T ≠ 0) (N₁ N₂ : ℤ) :
    dysonIntegral T [N₁, N₂] =
      if N₁ = 0 ∧ N₂ = 0 then (T : ℂ) ^ 2 / 2
      else if N₁ = 0 ∧ N₂ ≠ 0 then Complex.I * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (N₂ : ℂ))
      else if N₁ ≠ 0 ∧ N₂ = 0 then -Complex.I * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (N₁ : ℂ))
      else if N₁ ≠ 0 ∧ N₂ ≠ 0 ∧ N₁ + N₂ = 0 then
        -Complex.I * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (N₂ : ℂ))
      else 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hinner : ∀ t : ℝ, dysonIter T [N₂] t =
      if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)) := by
    intro t
    simp only [dysonIter, mul_one]
    exact integral_oscPhase_on T hT N₂ t
  unfold dysonIntegral
  change ∫ t in (0 : ℝ)..T, oscPhase T N₁ t * dysonIter T [N₂] t = _
  simp_rw [hinner]
  by_cases h2 : N₂ = 0
  · subst h2
    simp only [↓reduceIte, mul_comm (oscPhase T N₁ _)]
    rw [integral_t_mul_oscPhase_full hT N₁]
    by_cases h1 : N₁ = 0
    · simp [h1]
    · have hN1 : (N₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h1
      split_ifs <;>
        first | tauto | omega | (unfold gateFreq; field_simp [hpi, hTc, hN1]; ring_nf; simp)
  · simp only [h2, ↓reduceIte]
    have hsplit : ∀ t : ℝ,
        oscPhase T N₁ t * ((oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ))) =
          (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T * (N₂ : ℂ)) := by
      intro t
      rw [mul_div_assoc', mul_sub, oscPhase_mul, mul_one]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((continuous_oscPhase T (N₁ + N₂)).intervalIntegrable 0 T)
        ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
      integral_oscPhase_full hT (N₁ + N₂), integral_oscPhase_full hT N₁]
    have hN2 : (N₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h2
    by_cases h1 : N₁ = 0
    · subst h1
      split_ifs <;>
        first | tauto | omega | (unfold gateFreq; field_simp [hpi, hTc, hN2]; ring_nf; simp)
    · by_cases h12 : N₁ + N₂ = 0
      · split_ifs <;>
          first | tauto | omega | (unfold gateFreq; field_simp [hpi, hTc, hN2]; ring_nf; simp)
      · split_ifs <;> first | tauto | omega | simp

/-- Convenience form of `dysonIntegral_two` when `N₁, N₂ ≠ 0`. -/
theorem dysonIntegral_two_of_ne_zero {T : ℝ} (hT : T ≠ 0) {N₁ N₂ : ℤ}
    (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) :
    dysonIntegral T [N₁, N₂] =
      if N₁ + N₂ = 0 then (T : ℂ) / (gateFreq T * (N₂ : ℂ)) else 0 := by
  rw [dysonIntegral_two hT N₁ N₂]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hN2 : (N₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h2
  split_ifs <;> first | omega | rfl | (unfold gateFreq; field_simp [hpi, hTc, hN2]; ring_nf; simp)

/-- Helper evaluation of `dysonIter T [N₂, N₃] t` for `N₂, N₃ ≠ 0`. -/
private lemma dysonIter_two_of_ne_zero {T : ℝ} (hT : T ≠ 0) {N₂ N₃ : ℤ}
    (h2 : N₂ ≠ 0) (h3 : N₃ ≠ 0) (t : ℝ) :
    dysonIter T [N₂, N₃] t =
      if N₂ + N₃ = 0 then
        (t : ℂ) / (gateFreq T * (N₃ : ℂ)) -
          (oscPhase T N₂ t - 1) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ))
      else
        (oscPhase T (N₂ + N₃) t - 1) / (gateFreq T ^ 2 * ((N₂ + N₃ : ℤ) : ℂ) * (N₃ : ℂ)) -
          (oscPhase T N₂ t - 1) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ)) := by
  have hinner : ∀ s : ℝ, dysonIter T [N₃] s =
      (oscPhase T N₃ s - 1) / (gateFreq T * (N₃ : ℂ)) := by
    intro s
    simp only [dysonIter, mul_one]
    rw [integral_oscPhase_on T hT N₃ s]
    simp only [h3, ↓reduceIte]
  change ∫ s in (0 : ℝ)..t, oscPhase T N₂ s * dysonIter T [N₃] s = _
  simp_rw [hinner]
  have hsplit : ∀ s : ℝ,
      oscPhase T N₂ s * ((oscPhase T N₃ s - 1) / (gateFreq T * (N₃ : ℂ))) =
        (oscPhase T (N₂ + N₃) s - oscPhase T N₂ s) / (gateFreq T * (N₃ : ℂ)) := by
    intro s
    rw [mul_div_assoc', mul_sub, oscPhase_mul, mul_one]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((continuous_oscPhase T (N₂ + N₃)).intervalIntegrable 0 t)
      ((continuous_oscPhase T N₂).intervalIntegrable 0 t),
    integral_oscPhase_on T hT (N₂ + N₃) t, integral_oscPhase_on T hT N₂ t]
  simp only [h2, ↓reduceIte]
  have hω : gateFreq T ≠ 0 := gateFreq_ne_zero hT
  have hN2 : (N₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h2
  have hN3 : (N₃ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h3
  split_ifs with h23
  · field_simp [hω, hN2, hN3]
  · have hN23 : ((N₂ + N₃ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h23
    field_simp [hω, hN2, hN3, hN23]

/-- **Third-order resonance integral (repaired `main.tex:378`, Eq. `eq:Int 3`)**:
for any nonzero integers `N₁, N₂, N₃ ∈ ℤ*`,
`J_{N₁,N₂,N₃}(T) = (T^3 / (4π^2 N₃)) * (δ_{N₁+N₂}/N₂ - δ_{N₂+N₃}/N₁ + δ_{N₁+N₂+N₃}/N₁)`.
Compared to the printed formula in `main.tex:378`, the sign of `δ_{N₂+N₃}/N₁` is negative and
the three-photon resonance `δ_{N₁+N₂+N₃}/N₁` is retained. -/
theorem dysonIntegral_three {T : ℝ} (hT : T ≠ 0) {N₁ N₂ N₃ : ℤ}
    (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) (h3 : N₃ ≠ 0) :
    dysonIntegral T [N₁, N₂, N₃] =
      ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * (N₃ : ℂ))) *
        ((if N₁ + N₂ = 0 then (1 : ℂ) / (N₂ : ℂ) else 0) -
         (if N₂ + N₃ = 0 then (1 : ℂ) / (N₁ : ℂ) else 0) +
         (if N₁ + N₂ + N₃ = 0 then (1 : ℂ) / (N₁ : ℂ) else 0)) := by
  have hω : gateFreq T ≠ 0 := gateFreq_ne_zero hT
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hN1 : (N₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h1
  have hN2 : (N₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h2
  have hN3 : (N₃ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h3
  have hωsq : gateFreq T ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 / (T : ℂ) ^ 2) := by
    unfold gateFreq
    field_simp [hTc]
    ring_nf
    simp
  unfold dysonIntegral
  change ∫ t in (0 : ℝ)..T, oscPhase T N₁ t * dysonIter T [N₂, N₃] t = _
  simp_rw [dysonIter_two_of_ne_zero hT h2 h3]
  by_cases h23 : N₂ + N₃ = 0
  · have h123 : N₁ + N₂ + N₃ ≠ 0 := by omega
    simp only [h23, h123, ↓reduceIte]
    have hsplit : ∀ t : ℝ,
        oscPhase T N₁ t *
          ((t : ℂ) / (gateFreq T * (N₃ : ℂ)) -
            (oscPhase T N₂ t - 1) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ))) =
        ((t : ℂ) * oscPhase T N₁ t) / (gateFreq T * (N₃ : ℂ)) -
          (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ)) := by
      intro t
      rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, oscPhase_mul, mul_one,
        mul_comm (oscPhase T N₁ t) (t : ℂ)]
    simp_rw [hsplit]
    have hcA : IntervalIntegrable
        (fun t : ℝ ↦ ((t : ℂ) * oscPhase T N₁ t) / (gateFreq T * (N₃ : ℂ))) volume 0 T :=
      ((Complex.continuous_ofReal.mul (continuous_oscPhase T N₁)).div_const _).intervalIntegrable
        0 T
    have hcB : IntervalIntegrable
        (fun t : ℝ ↦
          (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ)))
        volume 0 T :=
      (((continuous_oscPhase T (N₁ + N₂)).sub (continuous_oscPhase T N₁)).div_const
        _).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hcA hcB, intervalIntegral.integral_div,
      intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((continuous_oscPhase T (N₁ + N₂)).intervalIntegrable 0 T)
        ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
      integral_t_mul_oscPhase_full hT N₁, integral_oscPhase_full hT (N₁ + N₂),
      integral_oscPhase_full hT N₁]
    simp only [h1, ↓reduceIte, sub_zero]
    split_ifs with h12
    · field_simp [hω, hN1, hN2, hN3, hpi, hTc]
      rw [hωsq]
      field_simp [hpi, hTc, hN1, hN2, hN3]
      ring
    · field_simp [hω, hN1, hN2, hN3, hpi, hTc]
      rw [hωsq]
      field_simp [hpi, hTc, hN1, hN2, hN3]
      ring
  · simp only [h23, ↓reduceIte]
    have hN23 : ((N₂ + N₃ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h23
    have hsplit : ∀ t : ℝ,
        oscPhase T N₁ t *
          ((oscPhase T (N₂ + N₃) t - 1) / (gateFreq T ^ 2 * ((N₂ + N₃ : ℤ) : ℂ) * (N₃ : ℂ)) -
            (oscPhase T N₂ t - 1) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ))) =
        (oscPhase T (N₁ + N₂ + N₃) t - oscPhase T N₁ t) /
            (gateFreq T ^ 2 * ((N₂ + N₃ : ℤ) : ℂ) * (N₃ : ℂ)) -
          (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) /
            (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ)) := by
      intro t
      have hadd : N₁ + (N₂ + N₃) = N₁ + N₂ + N₃ := by omega
      rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, mul_sub, oscPhase_mul, oscPhase_mul,
        hadd, mul_one]
    simp_rw [hsplit]
    have hcA : IntervalIntegrable
        (fun t : ℝ ↦
          (oscPhase T (N₁ + N₂ + N₃) t - oscPhase T N₁ t) /
            (gateFreq T ^ 2 * ((N₂ + N₃ : ℤ) : ℂ) * (N₃ : ℂ))) volume 0 T :=
      (((continuous_oscPhase T (N₁ + N₂ + N₃)).sub (continuous_oscPhase T N₁)).div_const
        _).intervalIntegrable 0 T
    have hcB : IntervalIntegrable
        (fun t : ℝ ↦
          (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T ^ 2 * (N₂ : ℂ) * (N₃ : ℂ)))
        volume 0 T :=
      (((continuous_oscPhase T (N₁ + N₂)).sub (continuous_oscPhase T N₁)).div_const
        _).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hcA hcB, intervalIntegral.integral_div,
      intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((continuous_oscPhase T (N₁ + N₂ + N₃)).intervalIntegrable 0 T)
        ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
      intervalIntegral.integral_sub
        ((continuous_oscPhase T (N₁ + N₂)).intervalIntegrable 0 T)
        ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
      integral_oscPhase_full hT (N₁ + N₂ + N₃), integral_oscPhase_full hT (N₁ + N₂),
      integral_oscPhase_full hT N₁]
    simp only [h1, ↓reduceIte, sub_zero]
    by_cases h123 : N₁ + N₂ + N₃ = 0
    · have h12 : N₁ + N₂ ≠ 0 := by omega
      have hrel : ((N₂ + N₃ : ℤ) : ℂ) = -(N₁ : ℂ) := by
        have : N₂ + N₃ = -N₁ := by omega
        exact_mod_cast this
      simp only [h123, h12, ↓reduceIte, zero_div, sub_zero, zero_add]
      rw [hrel, hωsq]
      field_simp [hpi, hTc, hN1, hN3]
    · simp only [h123, ↓reduceIte, zero_div, zero_sub, add_zero]
      by_cases h12 : N₁ + N₂ = 0
      · simp only [h12, ↓reduceIte]
        rw [hωsq]
        field_simp [hpi, hTc, hN2, hN3]
      · simp [h12]

/-- **Fourth-order resonance integral (`J_{N₁,N₂,N₃,N₄}(T)`)**: exact closed-form evaluation
when all four beat-note frequencies `N₁, N₂, N₃, N₄` are nonzero integers. Expressed directly in
terms of `ω = 2π i / T` (`gateFreq T`), this feeds the purely algebraic evaluation of
`Z_4^{(m=1)}` (Table I rows 6–8). -/
theorem dysonIntegral_four {T : ℝ} (hT : T ≠ 0) {N₁ N₂ N₃ N₄ : ℤ}
    (h2 : N₂ ≠ 0) (h3 : N₃ ≠ 0) (h4 : N₄ ≠ 0) :
    dysonIntegral T [N₁, N₂, N₃, N₄] =
      let ω := gateFreq T
      let I_pair (M : ℤ) : ℂ := if M = 0 then (T : ℂ) else 0
      let K_e (A B : ℤ) : ℂ :=
        if B = 0 then
          if A = 0 then (T : ℂ) ^ 2 / 2 else (T : ℂ) / (ω * (A : ℂ))
        else
          (I_pair (A + B) - I_pair A) / (ω * (B : ℂ))
      if N₃ + N₄ = 0 then
        ((if N₁ + N₂ = 0 then (T : ℂ) ^ 2 / 2 else (T : ℂ) / (ω * ((N₁ + N₂ : ℤ) : ℂ))) /
            (ω * (N₂ : ℂ)) -
          (I_pair (N₁ + N₂) - I_pair N₁) / (ω ^ 2 * (N₂ : ℂ) ^ 2)) / (ω * (N₄ : ℂ)) -
        (K_e N₁ (N₂ + N₃) - K_e N₁ N₂) / (ω ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))
      else
        ((K_e N₁ (N₂ + N₃ + N₄) - K_e N₁ N₂) / (ω ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
          (K_e N₁ (N₂ + N₃) - K_e N₁ N₂) / (ω ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) := by
  have hω : gateFreq T ≠ 0 := gateFreq_ne_zero hT
  have hN2 : (N₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h2
  have hN3 : (N₃ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h3
  have hN4 : (N₄ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h4
  -- Auxiliary helper: `∫_0^T oscPhase N1 t * (∫_0^t oscPhase B s ds) dt = K_e N1 B`.
  have hKe : ∀ B : ℤ,
      (∫ t in (0 : ℝ)..T, oscPhase T N₁ t *
        (if B = 0 then (t : ℂ) else (oscPhase T B t - 1) / (gateFreq T * (B : ℂ)))) =
      if B = 0 then
        if N₁ = 0 then (T : ℂ) ^ 2 / 2 else (T : ℂ) / (gateFreq T * (N₁ : ℂ))
      else
        ((if N₁ + B = 0 then (T : ℂ) else 0) - (if N₁ = 0 then (T : ℂ) else 0)) /
          (gateFreq T * (B : ℂ)) := by
    intro B
    by_cases hB : B = 0
    · simp only [hB, ↓reduceIte, mul_comm (oscPhase T N₁ _)]
      exact integral_t_mul_oscPhase_full hT N₁
    · simp only [hB, ↓reduceIte]
      have hsp : ∀ t : ℝ,
          oscPhase T N₁ t * ((oscPhase T B t - 1) / (gateFreq T * (B : ℂ))) =
            (oscPhase T (N₁ + B) t - oscPhase T N₁ t) / (gateFreq T * (B : ℂ)) := by
        intro t; rw [mul_div_assoc', mul_sub, oscPhase_mul, mul_one]
      simp_rw [hsp]
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub
          ((continuous_oscPhase T (N₁ + B)).intervalIntegrable 0 T)
          ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
        integral_oscPhase_full hT (N₁ + B), integral_oscPhase_full hT N₁]
  -- Evaluate `dysonIter T [N₂, N₃, N₄] t` cleanly.
  have hiter3 : ∀ t : ℝ, dysonIter T [N₂, N₃, N₄] t =
      if N₃ + N₄ = 0 then
        ((t : ℂ) * oscPhase T N₂ t / (gateFreq T * (N₂ : ℂ)) -
          (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)) ^ 2) / (gateFreq T * (N₄ : ℂ)) -
        ((if N₂ + N₃ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃) t - 1) /
            (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
          (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
          (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))
      else
        (((if N₂ + N₃ + N₄ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃ + N₄) t - 1) /
            (gateFreq T * ((N₂ + N₃ + N₄ : ℤ) : ℂ))) -
          (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
            (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
         ((if N₂ + N₃ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃) t - 1) /
            (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
          (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
            (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) := by
    intro t
    change ∫ s in (0 : ℝ)..t, oscPhase T N₂ s * dysonIter T [N₃, N₄] s = _
    simp_rw [dysonIter_two_of_ne_zero hT h3 h4]
    by_cases h34 : N₃ + N₄ = 0
    · simp only [h34, ↓reduceIte]
      have hsp : ∀ s : ℝ,
          oscPhase T N₂ s *
            ((s : ℂ) / (gateFreq T * (N₄ : ℂ)) -
              (oscPhase T N₃ s - 1) / (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) =
          ((s : ℂ) * oscPhase T N₂ s) / (gateFreq T * (N₄ : ℂ)) -
            (oscPhase T (N₂ + N₃) s - oscPhase T N₂ s) /
              (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)) := by
        intro s
        rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, oscPhase_mul, mul_one,
          mul_comm (oscPhase T N₂ s) (s : ℂ)]
      simp_rw [hsp]
      have hc1 : IntervalIntegrable
          (fun s : ℝ ↦ ((s : ℂ) * oscPhase T N₂ s) / (gateFreq T * (N₄ : ℂ))) volume 0 t :=
        ((Complex.continuous_ofReal.mul (continuous_oscPhase T N₂)).div_const _).intervalIntegrable
          0 t
      have hc2 : IntervalIntegrable
          (fun s : ℝ ↦
            (oscPhase T (N₂ + N₃) s - oscPhase T N₂ s) / (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)))
          volume 0 t :=
        (((continuous_oscPhase T (N₂ + N₃)).sub (continuous_oscPhase T N₂)).div_const
          _).intervalIntegrable 0 t
      rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_div,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub
          ((continuous_oscPhase T (N₂ + N₃)).intervalIntegrable 0 t)
          ((continuous_oscPhase T N₂).intervalIntegrable 0 t),
        integral_t_mul_oscPhase_on hT N₂ t,
        integral_oscPhase_on T hT (N₂ + N₃) t, integral_oscPhase_on T hT N₂ t]
      simp only [h2, ↓reduceIte]
    · simp only [h34, ↓reduceIte]
      have hsp : ∀ s : ℝ,
          oscPhase T N₂ s *
            ((oscPhase T (N₃ + N₄) s - 1) / (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
              (oscPhase T N₃ s - 1) / (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) =
          (oscPhase T (N₂ + N₃ + N₄) s - oscPhase T N₂ s) /
              (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
            (oscPhase T (N₂ + N₃) s - oscPhase T N₂ s) /
              (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)) := by
        intro s
        have hadd : N₂ + (N₃ + N₄) = N₂ + N₃ + N₄ := by omega
        rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, mul_sub, oscPhase_mul, oscPhase_mul,
          hadd, mul_one]
      simp_rw [hsp]
      have hc1 : IntervalIntegrable
          (fun s : ℝ ↦
            (oscPhase T (N₂ + N₃ + N₄) s - oscPhase T N₂ s) /
              (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ))) volume 0 t :=
        (((continuous_oscPhase T (N₂ + N₃ + N₄)).sub (continuous_oscPhase T N₂)).div_const
          _).intervalIntegrable 0 t
      have hc2 : IntervalIntegrable
          (fun s : ℝ ↦
            (oscPhase T (N₂ + N₃) s - oscPhase T N₂ s) / (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)))
          volume 0 t :=
        (((continuous_oscPhase T (N₂ + N₃)).sub (continuous_oscPhase T N₂)).div_const
          _).intervalIntegrable 0 t
      rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_div,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub
          ((continuous_oscPhase T (N₂ + N₃ + N₄)).intervalIntegrable 0 t)
          ((continuous_oscPhase T N₂).intervalIntegrable 0 t),
        intervalIntegral.integral_sub
          ((continuous_oscPhase T (N₂ + N₃)).intervalIntegrable 0 t)
          ((continuous_oscPhase T N₂).intervalIntegrable 0 t),
        integral_oscPhase_on T hT (N₂ + N₃ + N₄) t,
        integral_oscPhase_on T hT (N₂ + N₃) t,
        integral_oscPhase_on T hT N₂ t]
  -- Now perform the outermost integral against `oscPhase T N₁ t` over `[0, T]`.
  have hcont_Je : ∀ B : ℤ, Continuous
      (fun t : ℝ ↦ if B = 0 then (t : ℂ) else (oscPhase T B t - 1) / (gateFreq T * (B : ℂ))) := by
    intro B
    by_cases hB : B = 0
    · simp only [hB, ↓reduceIte]; exact Complex.continuous_ofReal
    · simp only [hB, ↓reduceIte]; exact ((continuous_oscPhase T B).sub continuous_const).div_const _
  unfold dysonIntegral
  change ∫ t in (0 : ℝ)..T, oscPhase T N₁ t * dysonIter T [N₂, N₃, N₄] t = _
  simp_rw [hiter3]
  by_cases h34 : N₃ + N₄ = 0
  · simp only [h34, ↓reduceIte]
    have hsp : ∀ t : ℝ,
        oscPhase T N₁ t *
          (((t : ℂ) * oscPhase T N₂ t / (gateFreq T * (N₂ : ℂ)) -
              (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)) ^ 2) / (gateFreq T * (N₄ : ℂ)) -
            ((if N₂ + N₃ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃) t - 1) /
                (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
              (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
              (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) =
        (((t : ℂ) * oscPhase T (N₁ + N₂) t) / (gateFreq T * (N₂ : ℂ)) -
            (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T ^ 2 * (N₂ : ℂ) ^ 2)) /
            (gateFreq T * (N₄ : ℂ)) -
        (oscPhase T N₁ t * (if N₂ + N₃ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃) t - 1) /
            (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
          oscPhase T N₁ t * (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) /
            (gateFreq T * (N₂ : ℂ)))) / (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)) := by
      intro t
      rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, mul_sub, mul_div_assoc', mul_div_assoc',
        mul_sub, oscPhase_mul, mul_one, mul_pow]
      congr 2
      congr 2
      rw [← mul_assoc, mul_comm (oscPhase T N₁ t) (t : ℂ), mul_assoc, oscPhase_mul]
    simp_rw [hsp]
    have hcA1 : IntervalIntegrable
        (fun t : ℝ ↦ ((t : ℂ) * oscPhase T (N₁ + N₂) t) / (gateFreq T * (N₂ : ℂ))) volume 0 T :=
      ((Complex.continuous_ofReal.mul (continuous_oscPhase T (N₁ + N₂))).div_const
        _).intervalIntegrable 0 T
    have hcA2 : IntervalIntegrable
        (fun t : ℝ ↦ (oscPhase T (N₁ + N₂) t - oscPhase T N₁ t) / (gateFreq T ^ 2 * (N₂ : ℂ) ^ 2))
        volume 0 T :=
      (((continuous_oscPhase T (N₁ + N₂)).sub (continuous_oscPhase T N₁)).div_const
        _).intervalIntegrable 0 T
    have hcB1 : IntervalIntegrable
        (fun t : ℝ ↦ oscPhase T N₁ t * (if N₂ + N₃ = 0 then (t : ℂ) else
          (oscPhase T (N₂ + N₃) t - 1) / (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ)))) volume 0 T :=
      ((continuous_oscPhase T N₁).mul (hcont_Je (N₂ + N₃))).intervalIntegrable 0 T
    have hcB2 : IntervalIntegrable
        (fun t : ℝ ↦ oscPhase T N₁ t * (if N₂ = 0 then (t : ℂ) else
          (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) volume 0 T :=
      ((continuous_oscPhase T N₁).mul (hcont_Je N₂)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub
        ((hcA1.sub hcA2).div_const _) ((hcB1.sub hcB2).div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hcA1 hcA2, intervalIntegral.integral_sub hcB1 hcB2,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((continuous_oscPhase T (N₁ + N₂)).intervalIntegrable 0 T)
        ((continuous_oscPhase T N₁).intervalIntegrable 0 T),
      integral_t_mul_oscPhase_full hT (N₁ + N₂),
      integral_oscPhase_full hT (N₁ + N₂), integral_oscPhase_full hT N₁,
      hKe (N₂ + N₃), hKe N₂]
  · simp only [h34, ↓reduceIte]
    have hsp : ∀ t : ℝ,
        oscPhase T N₁ t *
          (((if N₂ + N₃ + N₄ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃ + N₄) t - 1) /
                (gateFreq T * ((N₂ + N₃ + N₄ : ℤ) : ℂ))) -
              (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
                (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
            ((if N₂ + N₃ = 0 then (t : ℂ) else (oscPhase T (N₂ + N₃) t - 1) /
                (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
              (if N₂ = 0 then (t : ℂ) else (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
                (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ))) =
        (oscPhase T N₁ t * (if N₂ + N₃ + N₄ = 0 then (t : ℂ) else
              (oscPhase T (N₂ + N₃ + N₄) t - 1) / (gateFreq T * ((N₂ + N₃ + N₄ : ℤ) : ℂ))) -
          oscPhase T N₁ t * (if N₂ = 0 then (t : ℂ) else
              (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
            (gateFreq T ^ 2 * ((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
        (oscPhase T N₁ t * (if N₂ + N₃ = 0 then (t : ℂ) else
              (oscPhase T (N₂ + N₃) t - 1) / (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ))) -
          oscPhase T N₁ t * (if N₂ = 0 then (t : ℂ) else
              (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) /
            (gateFreq T ^ 2 * (N₃ : ℂ) * (N₄ : ℂ)) := by
      intro t
      rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_sub, mul_sub]
    simp_rw [hsp]
    have hc1 : IntervalIntegrable
        (fun t : ℝ ↦ oscPhase T N₁ t * (if N₂ + N₃ + N₄ = 0 then (t : ℂ) else
          (oscPhase T (N₂ + N₃ + N₄) t - 1) / (gateFreq T * ((N₂ + N₃ + N₄ : ℤ) : ℂ))))
        volume 0 T :=
      ((continuous_oscPhase T N₁).mul (hcont_Je (N₂ + N₃ + N₄))).intervalIntegrable 0 T
    have hc2 : IntervalIntegrable
        (fun t : ℝ ↦ oscPhase T N₁ t * (if N₂ = 0 then (t : ℂ) else
          (oscPhase T N₂ t - 1) / (gateFreq T * (N₂ : ℂ)))) volume 0 T :=
      ((continuous_oscPhase T N₁).mul (hcont_Je N₂)).intervalIntegrable 0 T
    have hc3 : IntervalIntegrable
        (fun t : ℝ ↦ oscPhase T N₁ t * (if N₂ + N₃ = 0 then (t : ℂ) else
          (oscPhase T (N₂ + N₃) t - 1) / (gateFreq T * ((N₂ + N₃ : ℤ) : ℂ)))) volume 0 T :=
      ((continuous_oscPhase T N₁).mul (hcont_Je (N₂ + N₃))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub
        ((hc1.sub hc2).div_const _) ((hc3.sub hc2).div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_sub hc3 hc2,
      hKe (N₂ + N₃ + N₄), hKe (N₂ + N₃), hKe N₂]

/-! ### Case-1 Witnesses for `eq:resonance integral` (`main.tex:279`) and `eq:Int 3` (`378`) -/

/-- Counterexample showing that the reversed integration order printed in `eq:resonance integral`
(`main.tex:279`) negates the `N₁ = 0, N₂ ≠ 0` branch of `eq:Int 2` (`main.tex:336`). -/
theorem reversedResonanceIntegral_counterexample :
    reversedResonanceIntegral 1 [0, 1] ≠
      Complex.I * (1 : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (1 : ℂ)) := by
  unfold reversedResonanceIntegral
  rw [List.reverse_cons, List.reverse_singleton, List.singleton_append,
    dysonIntegral_two one_ne_zero 1 0]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, false_and, and_self, ↓reduceIte,
    Complex.ofReal_one, one_pow, mul_one, Int.cast_one]
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (-1 : ℂ) = 1 := by
    have := congrArg (· * (2 * (Real.pi : ℂ))) h
    field_simp [hpi] at this
    exact this
  norm_num at h2

/-- Counterexample showing that the literal sign `+ δ_{N₂+N₃}/N₁` printed in `eq:Int 3`
(`main.tex:378`) fails for `(N₁, N₂, N₃) = (5, 2, -2)` (giving the opposite sign). -/
theorem int3_printed_sign_counterexample :
    dysonIntegral 1 [5, 2, -2] ≠
      ((1 : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * ((-2 : ℤ) : ℂ))) *
        ((if (5 : ℤ) + 2 = 0 then (1 : ℂ) / (2 : ℂ) else 0) +
         (if (2 : ℤ) + (-2) = 0 then (1 : ℂ) / (5 : ℂ) else 0)) := by
  rw [dysonIntegral_three one_ne_zero (by omega) (by omega) (by omega)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  norm_num
  intro h
  have h0 : (1 : ℂ) / (20 * (Real.pi : ℂ) ^ 2) = 0 := by
    have : (1 : ℂ) / (40 * (Real.pi : ℂ) ^ 2) = -(1 : ℂ) / (40 * (Real.pi : ℂ) ^ 2) := by
      ring_nf at h ⊢
      exact h
    have hsum : (1 : ℂ) / (40 * (Real.pi : ℂ) ^ 2) + (1 : ℂ) / (40 * (Real.pi : ℂ) ^ 2) = 0 := by
      linear_combination this
    convert hsum using 1
    field_simp [hpi]
    ring
  exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) h0

/-- Counterexample showing that `eq:Int 3` (`main.tex:378`) omits the three-body resonance term
`δ_{N₁+N₂+N₃}/N₁`: for `(N₁, N₂, N₃) = (1, 2, -3)`, both `N₁+N₂ ≠ 0` and `N₂+N₃ ≠ 0`, yet
`J_{1, 2, -3}(1) = -1 / (12 π^2) ≠ 0`. -/
theorem int3_three_body_counterexample :
    dysonIntegral 1 [1, 2, -3] = -(1 : ℂ) / (12 * (Real.pi : ℂ) ^ 2) ∧
    dysonIntegral 1 [1, 2, -3] ≠ 0 := by
  rw [dysonIntegral_three one_ne_zero (by omega) (by omega) (by omega)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval :
      (((1 : ℝ) : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * ((-3 : ℤ) : ℂ))) *
        ((if (1 : ℤ) + 2 = 0 then (1 : ℂ) / ((2 : ℤ) : ℂ) else 0) -
         (if (2 : ℤ) + (-3) = 0 then (1 : ℂ) / ((1 : ℤ) : ℂ) else 0) +
         (if (1 : ℤ) + 2 + (-3) = 0 then (1 : ℂ) / ((1 : ℤ) : ℂ) else 0)) =
      -(1 : ℂ) / (12 * (Real.pi : ℂ) ^ 2) := by
    norm_num
    field_simp [hpi]
    ring
  rw [hval]
  refine ⟨rfl, div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))⟩

/-! ### Appendix C: Non-Degeneracy and Multi-Photon Resonance Conditions (`main.tex:856–884`) -/

/-- **General Appendix C non-degeneracy bound (`main.tex:877–883`)**:
if `0 < K`, `L < K`, and `k * (K - L) < K`, then no integers `j, l` with `1 ≤ |l| ≤ k` can
satisfy `j K = l L`. -/
theorem no_spurious_resonance_of_detuning_bound {K L : ℤ} {k : ℤ}
    (hK : 0 < K) (hLK : L < K) (hbound : k * (K - L) < K)
    {j l : ℤ} (hl_pos : 1 ≤ |l|) (hl_le : |l| ≤ k) :
    j * K ≠ l * L := by
  intro heq
  have hdiff : (l - j) * K = l * (K - L) := by linarith
  have habs_eq : |l - j| * K = |l| * (K - L) := by
    have h1 := congrArg abs hdiff
    rw [abs_mul, abs_mul, abs_of_pos hK, abs_of_pos (by omega : 0 < K - L)] at h1
    exact h1
  have hpos : 0 < |l| * (K - L) := mul_pos (by omega) (by omega)
  have hlj_pos : 1 ≤ |l - j| := by
    have hne : |l - j| ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at habs_eq
      linarith
    have hnn : 0 ≤ |l - j| := abs_nonneg _
    omega
  have h1 : K ≤ |l - j| * K := le_mul_of_one_le_left hK.le hlj_pos
  have h2 : |l| * (K - L) ≤ k * (K - L) :=
    mul_le_mul_of_nonneg_right hl_le (by omega)
  linarith

/-- **First-order resonance suppression (`main.tex:301–305`, Eq. `eq:firstordercondition`)**:
if `0 < L < K`, then `N(m, μ) = K m + L μ ≠ 0` for all `m ∈ ℤ` and `μ ∈ {-1, 1}`. -/
theorem beatNote_ne_zero {K L : ℤ} (hL : 0 < L) (hLK : L < K) (m : ℤ)
    {μ : ℤ} (hμ : μ = 1 ∨ μ = -1) :
    beatNote K L m μ ≠ 0 := by
  unfold beatNote
  have hno := no_spurious_resonance_of_detuning_bound (K := K) (L := L) (k := 1)
    (by omega) hLK (by omega) (j := -m) (l := μ)
    (by rcases hμ with rfl | rfl <;> decide) (by rcases hμ with rfl | rfl <;> decide)
  intro h
  apply hno
  linarith

/-- **Two-photon resonance equivalence (`main.tex:349, 860–874`, Eq.
`eq:multipartite resonance condition`)**: under `0 < K`, `L < K`, and `2 * (K - L) < K`
(i.e. `K / 2 < L < K`), `N(m₁, μ₁) + N(m₂, μ₂) = 0 ↔ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0`. -/
theorem two_photon_resonance_iff {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (hbound : 2 * (K - L) < K) (m₁ m₂ : ℤ)
    {μ₁ μ₂ : ℤ} (hμ₁ : μ₁ = 1 ∨ μ₁ = -1) (hμ₂ : μ₂ = 1 ∨ μ₂ = -1) :
    beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ = 0 ↔ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 := by
  constructor
  · intro h
    have hsum : (m₁ + m₂) * K + (μ₁ + μ₂) * L = 0 := by unfold beatNote at h; linarith
    have hμ_zero : μ₁ + μ₂ = 0 := by
      by_contra hne
      have habs_ge : 1 ≤ |μ₁ + μ₂| := by
        have hnn : 0 ≤ |μ₁ + μ₂| := abs_nonneg _
        have : |μ₁ + μ₂| ≠ 0 := abs_ne_zero.mpr hne
        omega
      have habs_le : |μ₁ + μ₂| ≤ 2 := by
        rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> decide
      have hno := no_spurious_resonance_of_detuning_bound hK hLK hbound
        (j := -(m₁ + m₂)) (l := μ₁ + μ₂) habs_ge habs_le
      apply hno
      linarith
    rw [hμ_zero, zero_mul, add_zero] at hsum
    have hm_zero : m₁ + m₂ = 0 := by
      rcases mul_eq_zero.mp hsum with hm | hK0
      · exact hm
      · omega
    exact ⟨hm_zero, hμ_zero⟩
  · rintro ⟨hm, hμ⟩
    unfold beatNote
    have : K * m₁ + L * μ₁ + (K * m₂ + L * μ₂) = K * (m₁ + m₂) + L * (μ₁ + μ₂) := by ring
    rw [this, hm, hμ]
    ring

/-- **Absence of three-photon resonances (`main.tex:381, 877–883`)**:
under `0 < K`, `L < K`, and `3 * (K - L) < K`, no triple `(m₁, m₂, m₃)` and `μ_j ∈ {-1, 1}`
satisfies `N₁ + N₂ + N₃ = 0`. -/
theorem three_photon_no_resonance {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (hbound : 3 * (K - L) < K) (m₁ m₂ m₃ : ℤ)
    {μ₁ μ₂ μ₃ : ℤ} (hμ₁ : μ₁ = 1 ∨ μ₁ = -1) (hμ₂ : μ₂ = 1 ∨ μ₂ = -1)
    (hμ₃ : μ₃ = 1 ∨ μ₃ = -1) :
    beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ ≠ 0 := by
  intro h
  have habs_ge : 1 ≤ |μ₁ + μ₂ + μ₃| := by
    rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> rcases hμ₃ with rfl | rfl <;>
      decide
  have habs_le : |μ₁ + μ₂ + μ₃| ≤ 3 := by
    rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> rcases hμ₃ with rfl | rfl <;>
      decide
  have hno := no_spurious_resonance_of_detuning_bound hK hLK hbound
    (j := -(m₁ + m₂ + m₃)) (l := μ₁ + μ₂ + μ₃) habs_ge habs_le
  apply hno
  unfold beatNote at h
  linarith

/-- **Four-photon resonance characterization (`main.tex:877–883`)**:
under `0 < K`, `L < K`, and `4 * (K - L) < K`,
`N₁ + N₂ + N₃ + N₄ = 0 ↔ m₁ + m₂ + m₃ + m₄ = 0 ∧ μ₁ + μ₂ + μ₃ + μ₄ = 0`. -/
theorem four_photon_resonance_iff {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (hbound : 4 * (K - L) < K) (m₁ m₂ m₃ m₄ : ℤ)
    {μ₁ μ₂ μ₃ μ₄ : ℤ} (hμ₁ : μ₁ = 1 ∨ μ₁ = -1) (hμ₂ : μ₂ = 1 ∨ μ₂ = -1)
    (hμ₃ : μ₃ = 1 ∨ μ₃ = -1) (hμ₄ : μ₄ = 1 ∨ μ₄ = -1) :
    beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ = 0 ↔
      m₁ + m₂ + m₃ + m₄ = 0 ∧ μ₁ + μ₂ + μ₃ + μ₄ = 0 := by
  constructor
  · intro h
    have hsum : (m₁ + m₂ + m₃ + m₄) * K + (μ₁ + μ₂ + μ₃ + μ₄) * L = 0 := by
      unfold beatNote at h; linarith
    have hμ_zero : μ₁ + μ₂ + μ₃ + μ₄ = 0 := by
      by_contra hne
      have habs_ge : 1 ≤ |μ₁ + μ₂ + μ₃ + μ₄| := by
        have hnn : 0 ≤ |μ₁ + μ₂ + μ₃ + μ₄| := abs_nonneg _
        have : |μ₁ + μ₂ + μ₃ + μ₄| ≠ 0 := abs_ne_zero.mpr hne
        omega
      have habs_le : |μ₁ + μ₂ + μ₃ + μ₄| ≤ 4 := by
        rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;>
          rcases hμ₃ with rfl | rfl <;> rcases hμ₄ with rfl | rfl <;> decide
      have hno := no_spurious_resonance_of_detuning_bound hK hLK hbound
        (j := -(m₁ + m₂ + m₃ + m₄)) (l := μ₁ + μ₂ + μ₃ + μ₄) habs_ge habs_le
      apply hno
      linarith
    rw [hμ_zero, zero_mul, add_zero] at hsum
    have hm_zero : m₁ + m₂ + m₃ + m₄ = 0 := by
      rcases mul_eq_zero.mp hsum with hm | hK0
      · exact hm
      · omega
    exact ⟨hm_zero, hμ_zero⟩
  · rintro ⟨hm, hμ⟩
    unfold beatNote
    have : K * m₁ + L * μ₁ + (K * m₂ + L * μ₂) + (K * m₃ + L * μ₃) + (K * m₄ + L * μ₄) =
        K * (m₁ + m₂ + m₃ + m₄) + L * (μ₁ + μ₂ + μ₃ + μ₄) := by ring
    rw [this, hm, hμ]
    ring

/-- **Shaped-pulse two-photon resonance equivalence (Appendix A, `main.tex:777–778`, Eq.
`eq:multipartite resonance condition shaped`)**: for bandwidth-limited pulses `|M_j| ≤ Mmax`
satisfying `2 * Mmax < K - L` and `2 * (K - L) + 2 * Mmax < K`,
`N(M₁, m₁, μ₁) + N(M₂, m₂, μ₂) = 0 ↔ M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0`. -/
theorem shaped_two_photon_resonance_iff {K L Mmax : ℤ}
    (hMmax : 0 ≤ Mmax) (hKL : 2 * Mmax < K - L) (hbound : 2 * (K - L) + 2 * Mmax < K)
    {M₁ M₂ m₁ m₂ μ₁ μ₂ : ℤ} (hM₁ : |M₁| ≤ Mmax) (hM₂ : |M₂| ≤ Mmax)
    (hμ₁ : μ₁ = 1 ∨ μ₁ = -1) (hμ₂ : μ₂ = 1 ∨ μ₂ = -1) :
    beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
      M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 := by
  constructor
  · intro h
    have hK : 0 < K := by omega
    have hMsum : |M₁ + M₂| ≤ 2 * Mmax := by
      calc |M₁ + M₂| ≤ |M₁| + |M₂| := abs_add_le M₁ M₂
        _ ≤ Mmax + Mmax := add_le_add hM₁ hM₂
        _ = 2 * Mmax := by ring
    have heq : (M₁ + M₂) + (m₁ + m₂) * K + (μ₁ + μ₂) * L = 0 := by
      unfold beatNoteShaped at h; linarith
    have hμ_zero : μ₁ + μ₂ = 0 := by
      rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl
      · -- `μ₁ + μ₂ = 2`: `(m₁ + m₂ + 2) * K = 2*(K - L) - (M₁ + M₂) ∈ (0, K)`!
        have hpos : 0 < 2 * (K - L) - (M₁ + M₂) := by
          have : M₁ + M₂ ≤ 2 * Mmax := le_trans (le_abs_self _) hMsum
          omega
        have hlt : 2 * (K - L) - (M₁ + M₂) < K := by
          have : -(2 * Mmax) ≤ M₁ + M₂ := by
            have := neg_le_of_abs_le hMsum; linarith
          omega
        have hmul : (m₁ + m₂ + 2) * K = 2 * (K - L) - (M₁ + M₂) := by linarith
        have hgt0 : 0 < m₁ + m₂ + 2 := by nlinarith
        have hge1 : 1 ≤ m₁ + m₂ + 2 := by omega
        nlinarith
      · norm_num
      · norm_num
      · -- `μ₁ + μ₂ = -2`: `(2 - (m₁ + m₂)) * K = 2*(K - L) + (M₁ + M₂) ∈ (0, K)`!
        have hpos : 0 < 2 * (K - L) + (M₁ + M₂) := by
          have : -(2 * Mmax) ≤ M₁ + M₂ := by
            have := neg_le_of_abs_le hMsum; linarith
          omega
        have hlt : 2 * (K - L) + (M₁ + M₂) < K := by
          have : M₁ + M₂ ≤ 2 * Mmax := le_trans (le_abs_self _) hMsum
          omega
        have hmul : (2 - (m₁ + m₂)) * K = 2 * (K - L) + (M₁ + M₂) := by linarith
        have hgt0 : 0 < 2 - (m₁ + m₂) := by nlinarith
        have hge1 : 1 ≤ 2 - (m₁ + m₂) := by omega
        nlinarith
    rw [hμ_zero, zero_mul, add_zero] at heq
    have hm_zero : m₁ + m₂ = 0 := by
      by_contra hne
      have habs : 1 ≤ |m₁ + m₂| := by
        have hnn : 0 ≤ |m₁ + m₂| := abs_nonneg _
        have : |m₁ + m₂| ≠ 0 := abs_ne_zero.mpr hne
        omega
      have hgeK : K ≤ |(m₁ + m₂) * K| := by
        rw [abs_mul, abs_of_pos hK]
        exact le_mul_of_one_le_left hK.le habs
      have hltK : |(m₁ + m₂) * K| < K := by
        have : (m₁ + m₂) * K = -(M₁ + M₂) := by linarith
        rw [this, abs_neg]
        omega
      linarith
    rw [hm_zero, zero_mul, add_zero] at heq
    exact ⟨heq, hm_zero, hμ_zero⟩
  · rintro ⟨hM, hm, hμ⟩
    unfold beatNoteShaped
    have : M₁ + K * m₁ + L * μ₁ + (M₂ + K * m₂ + L * μ₂) =
        (M₁ + M₂) + K * (m₁ + m₂) + L * (μ₁ + μ₂) := by ring
    rw [this, hM, hm, hμ]
    ring

/-- Verification that the paper's benchmark parameters `K = 28, L = 25` (`K - L = 3`,
`main.tex:602–603, 883`) satisfy all order-`≤ 4` non-degeneracy conditions. -/
theorem benchmark_params_satisfy_order4 :
    (0 : ℤ) < 28 ∧ (0 : ℤ) < 25 ∧ (25 : ℤ) < 28 ∧ 4 * ((28 : ℤ) - 25) < 28 := by
  omega

end Papers.arxiv_2404_17478

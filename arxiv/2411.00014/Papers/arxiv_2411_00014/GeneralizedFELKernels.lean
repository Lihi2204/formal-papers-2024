module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteWright
public import Papers.arxiv_2411_00014.Errata
public import Papers.arxiv_2411_00014.PowerPrabhakarOperators

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Free Electron Laser Basis Functions, Resolvent Kernel, and Specializations

Formalizes the solution basis functions $y_r(\mu)$, resolvent kernel $\aleph(t)$, series
representations `(2.3)`–`(2.7)` and `(2.17)`–`(2.21)`, homogeneous fractional differential
identities, boundary/initial traces, Fox–Wright reductions at $x = 0$ and $k = 1$, and
classical unsaturated FEL kernel specializations `(1.1)`–`(1.11)` from Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`, Section 2).

## Main declarations

- `Papers.«arxiv-2411.00014».rlFELBasis`: Riemann–Liouville basis function $y_r^{\mathrm{RL}}(\mu)$
  (`(2.4)`) with unfolding lemma `rlFELBasis_def`.
- `Papers.«arxiv-2411.00014».felResolventKernel`: generalized FEL resolvent kernel $\aleph(t)$
  (`(2.6)` and `(2.20)`) with unfolding lemma `felResolventKernel_def`.
- `Papers.«arxiv-2411.00014».caputoFELBasis`: Caputo basis function $y_r^{\mathrm{C}}(\mu)$
  (`(2.18)`) with unfolding lemma `caputoFELBasis_def`.
- `Papers.«arxiv-2411.00014».rlFELSolution`, `Papers.«arxiv-2411.00014».caputoFELSolution`:
  series-integral solution formulas `(2.3)` and `(2.17)`.
- `Papers.«arxiv-2411.00014».rlDeriv_rlFELBasis_eq_conv`,
  `Papers.«arxiv-2411.00014».tendsto_rlInitTrace_rlFELBasis`: homogeneous equation and initial
  traces for $y_r^{\mathrm{RL}}$.
- `Papers.«arxiv-2411.00014».caputoDeriv_caputoFELBasis_eq_conv`,
  `Papers.«arxiv-2411.00014».tendsto_iteratedDeriv_caputoFELBasis_zero`: homogeneous equation and
  initial derivatives for $y_r^{\mathrm{C}}$.
- `Papers.«arxiv-2411.00014».rlFELBasis_eq_foxWright_zero_right`,
  `Papers.«arxiv-2411.00014».felResolventKernel_eq_foxWright_zero_right`,
  `Papers.«arxiv-2411.00014».caputoFELBasis_eq_foxWright_zero_right`: repaired Fox–Wright series
  representations corresponding to `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)` at $x = 0$.
- `Papers.«arxiv-2411.00014».felKernel_two_one_one_zero`,
  `Papers.«arxiv-2411.00014».felKernel_one_one_one_zero`: classical FEL kernel reductions.

## Source correspondence

- Equations `(1.1)`, `(1.9)`–`(1.11)`, `(2.3)`–`(2.7)`, and `(2.17)`–`(2.21)` in
  `Sintu_1980_=+.tex`.

## Formalization Notes

- Equations `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)` hold at $x = 0$ for all $k \ge 1$ (and for
  $k = 1$ at all $x \ge 0$), while the $k = 0$ term in the series is
  $\mu^{\gamma}/\Gamma(\gamma + 1)$. See `README.md#formalization-notes`, Item 1.
- Equation `(2.16)` has initial-condition index range $r = 0, \dots, n - 1$ on $h^{(r)}(0^+)$ as
  used in `(2.17)`–`(2.18)`. See `README.md#formalization-notes`, Item 2.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Basis Functions, Resolvent Kernel, and Solution Formulas (`(2.3)`–`(2.6)`,
`(2.17)`–`(2.20)`) -/

/-- Riemann–Liouville basis function $y_r(\mu)$ in equation `(2.4)` (`Sintu_1980_=+.tex`, line
191): $y_r(\mu) = \sum_{k=0}^\infty \omega^k \mu^{a + (a + b)k - r}
E_{\rho,\, 1 + a + (a + b)k - r}^{[c; x]\star k}(i\zeta \mu^\rho)$. -/
noncomputable def rlFELBasis (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) : ℂ :=
  powCauchyPrabhakar ((a : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ μ

/-- Definitional series expansion of `rlFELBasis` matching equation `(2.4)`. -/
theorem rlFELBasis_def (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) :
    rlFELBasis a b c «ω» ρ x ζ r μ =
      ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ ((a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - (r : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ)
          (1 + (a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - (r : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  rw [rlFELBasis, powCauchyPrabhakar_def]
  refine tsum_congr fun k ↦ ?_
  have h1 : (a : ℂ) - (r : ℂ) + ((a : ℂ) + b) * (k : ℂ) =
      (a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - (r : ℂ) := by ring
  have h2 : (a : ℂ) - (r : ℂ) + 1 + ((a : ℂ) + b) * (k : ℂ) =
      1 + (a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - (r : ℂ) := by ring
  rw [h1, h2]

/-- Resolvent kernel $\aleph(t)$ in equations `(2.6)` and `(2.20)` (`Sintu_1980_=+.tex`, lines 197
and 297): $\aleph(t) = \sum_{k=0}^\infty \omega^k t^{a + (a + b)k - 1}
E_{\rho,\, a + (a + b)k}^{[c; x]\star k}(i\zeta t^\rho)$. -/
noncomputable def felResolventKernel (a : ℝ) (b c «ω» : ℂ) (ρ x ζ t : ℝ) : ℂ :=
  powCauchyPrabhakar ((a : ℂ) - 1) ((a : ℂ) + b) c «ω» ρ x ζ t

/-- Definitional series expansion of `felResolventKernel` matching equations `(2.6)` and
`(2.20)`. -/
theorem felResolventKernel_def (a : ℝ) (b c «ω» : ℂ) (ρ x ζ t : ℝ) :
    felResolventKernel a b c «ω» ρ x ζ t =
      ∑' k : ℕ, «ω» ^ k * (t : ℂ) ^ ((a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - 1) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) ((a : ℂ) + ((a : ℂ) + b) * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) := by
  rw [felResolventKernel, powCauchyPrabhakar_def]
  refine tsum_congr fun k ↦ ?_
  have h1 : (a : ℂ) - 1 + ((a : ℂ) + b) * (k : ℂ) =
      (a : ℂ) + ((a : ℂ) + b) * (k : ℂ) - 1 := by ring
  have h2 : (a : ℂ) - 1 + 1 + ((a : ℂ) + b) * (k : ℂ) =
      (a : ℂ) + ((a : ℂ) + b) * (k : ℂ) := by ring
  rw [h1, h2]

/-- Caputo basis function $y_r(\mu)$ in equation `(2.18)` (`Sintu_1980_=+.tex`, line 291):
$y_r(\mu) = \sum_{k=0}^\infty \omega^k \mu^{r + (a + b)k}
E_{\rho,\, 1 + (a + b)k + r}^{[c; x]\star k}(i\zeta \mu^\rho)$. -/
noncomputable def caputoFELBasis (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) : ℂ :=
  powCauchyPrabhakar (r : ℂ) ((a : ℂ) + b) c «ω» ρ x ζ μ

/-- Definitional series expansion of `caputoFELBasis` matching equation `(2.18)`. -/
theorem caputoFELBasis_def (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) :
    caputoFELBasis a b c «ω» ρ x ζ r μ =
      ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ ((r : ℂ) + ((a : ℂ) + b) * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ)
          (1 + ((a : ℂ) + b) * (k : ℂ) + (r : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  rw [caputoFELBasis, powCauchyPrabhakar_def]
  refine tsum_congr fun k ↦ ?_
  have h2 : (r : ℂ) + 1 + ((a : ℂ) + b) * (k : ℂ) =
      1 + ((a : ℂ) + b) * (k : ℂ) + (r : ℂ) := by ring
  rw [h2]

lemma rlFELBasis_eq_powCauchyPrabhakar (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) :
    rlFELBasis a b c «ω» ρ x ζ r μ =
      powCauchyPrabhakar ((a : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ μ := rfl

lemma felResolventKernel_eq_powCauchyPrabhakar (a : ℝ) (b c «ω» : ℂ) (ρ x ζ t : ℝ) :
    felResolventKernel a b c «ω» ρ x ζ t =
      powCauchyPrabhakar ((a : ℂ) - 1) ((a : ℂ) + b) c «ω» ρ x ζ t := rfl

lemma caputoFELBasis_eq_powCauchyPrabhakar (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ) (r : ℕ) (μ : ℝ) :
    caputoFELBasis a b c «ω» ρ x ζ r μ =
      powCauchyPrabhakar (r : ℂ) ((a : ℂ) + b) c «ω» ρ x ζ μ := rfl

/-- Closed-form solution representation `(2.3)` for the Riemann–Liouville generalized FEL
initial-value problem `(2.1)`–`(2.2)`. -/
noncomputable def rlFELSolution (n : ℕ) (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ)
    (bCoeff : ℕ → ℂ) («δ» : ℂ) (g : ℝ → ℂ) (μ : ℝ) : ℂ :=
  (∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r μ) +
    «δ» * ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t

/-- Definitional unfolding of `rlFELSolution` matching equation `(2.3)`. -/
lemma rlFELSolution_def (n : ℕ) (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ)
    (bCoeff : ℕ → ℂ) («δ» : ℂ) (g : ℝ → ℂ) (μ : ℝ) :
    rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g μ =
      (∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r μ) +
        «δ» * ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t := rfl

/-- Closed-form solution representation `(2.17)` for the Caputo generalized FEL initial-value
problem `(2.15)`–`(2.16)`. -/
noncomputable def caputoFELSolution (n : ℕ) (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ)
    (aCoeff : ℕ → ℂ) («δ» : ℂ) (g : ℝ → ℂ) (μ : ℝ) : ℂ :=
  (∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r μ) +
    «δ» * ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t

/-- Definitional unfolding of `caputoFELSolution` matching equation `(2.17)`. -/
lemma caputoFELSolution_def (n : ℕ) (a : ℝ) (b c «ω» : ℂ) (ρ x ζ : ℝ)
    (aCoeff : ℕ → ℂ) («δ» : ℂ) (g : ℝ → ℂ) (μ : ℝ) :
    caputoFELSolution n a b c «ω» ρ x ζ aCoeff «δ» g μ =
      (∑ r ∈ Finset.range n, aCoeff r * caputoFELBasis a b c «ω» ρ x ζ r μ) +
        «δ» * ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t := rfl

/-! ### Index-Shift, Origin Evaluation, and Continuity Helpers -/

private lemma powCauchyPrabhakar_shift_of_neg_nat {m : ℕ} {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    powCauchyPrabhakar (-((m + 1 : ℕ) : ℂ)) σ c «ω» ρ x ζ μ =
      «ω» * powCauchyPrabhakarSucc (-((m + 1 : ℕ) : ℂ) + σ) σ c «ω» ρ x ζ μ := by
  have hs := summable_powCauchyPrabhakar_term (γ := -((m + 1 : ℕ) : ℂ)) hσ hc «ω» hρ hx ζ hμ
  rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add]
  have h0 : «ω» ^ 0 * (μ : ℂ) ^ (-((m + 1 : ℕ) : ℂ) + σ * (0 : ℕ)) *
      Complex.cauchyConvPrabhakar (ρ : ℂ) (-((m + 1 : ℕ) : ℂ) + 1 + σ * (0 : ℕ)) c x 0
        (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) = 0 := by
    rw [Complex.cauchyConvPrabhakar_zero_order]
    have hpole : -((m + 1 : ℕ) : ℂ) + 1 + σ * (0 : ℕ) = -(m : ℂ) := by push_cast; ring
    rw [hpole, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  rw [h0, zero_add, powCauchyPrabhakarSucc_def]
  have hs' :=
    summable_powCauchyPrabhakarSucc_term (γ := -((m + 1 : ℕ) : ℂ) + σ) hσ hc «ω» hρ hx ζ hμ
  rw [← hs'.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hexp1 : -((m + 1 : ℕ) : ℂ) + σ * ((k + 1 : ℕ) : ℂ) =
      -((m + 1 : ℕ) : ℂ) + σ + σ * (k : ℂ) := by push_cast; ring
  have hexp2 : -((m + 1 : ℕ) : ℂ) + 1 + σ * ((k + 1 : ℕ) : ℂ) =
      -((m + 1 : ℕ) : ℂ) + σ + 1 + σ * (k : ℂ) := by push_cast; ring
  rw [pow_succ', hexp1, hexp2]
  ring

private lemma powCauchyPrabhakar_zero_of_zero {σ c : ℂ} (hσ : 0 < σ.re) («ω» : ℂ) (ρ x ζ : ℝ) :
    powCauchyPrabhakar 0 σ c «ω» ρ x ζ 0 = 1 := by
  rw [powCauchyPrabhakar_def, tsum_eq_single 0]
  · simp [Complex.cauchyConvPrabhakar_zero_order, Complex.Gamma_one]
  · intro k hk
    have hpos : 0 < ((0 : ℂ) + σ * (k : ℂ)).re := by
      rw [zero_add]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      nlinarith
    rw [Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos), mul_zero, zero_mul]

private lemma powCauchyPrabhakar_zero_of_re_pos {γ σ c : ℂ} (hγ : 0 < γ.re) (hσ : 0 < σ.re)
    («ω» : ℂ) (ρ x ζ : ℝ) :
    powCauchyPrabhakar γ σ c «ω» ρ x ζ 0 = 0 := by
  rw [powCauchyPrabhakar_def]
  have hzero : (fun k : ℕ ↦ «ω» ^ k * ((0 : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
      Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
        (((ζ : ℂ) * Complex.I) * ((0 : ℝ) : ℂ) ^ (ρ : ℂ))) = 0 := by
    ext k
    have hpos : 0 < (γ + σ * (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
        sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Pi.zero_apply, Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos),
      mul_zero, zero_mul]
  rw [hzero]
  convert tsum_zero

private lemma tendsto_nhdsGT_zero_of_continuousOn_Icc {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩
  exact (hf 0 ⟨le_rfl, hT.le⟩).mono_left hle

/-! ### Homogeneous Equation and Initial Traces for `rlFELBasis` -/

/-- Continuity of `rlFELBasis` on $(0, \infty)$. -/
theorem continuousOn_rlFELBasis_Ioi {a : ℝ} {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (ha : 0 < a) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (r : ℕ) :
    ContinuousOn (rlFELBasis a b c «ω» ρ x ζ r) (Ioi 0) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  exact continuousOn_powCauchyPrabhakar_Ioi _ hσ hc «ω» hρ hx ζ

/-- Homogeneous Volterra fractional differential identity for `rlFELBasis`: for $n - 1 < a \le n$,
$1 \le r \le n$, $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
`rlDeriv n a (rlFELBasis ... r) μ =
  ω * ∫ t in 0..μ, felKernel b c ρ x ζ t * rlFELBasis ... r (μ - t)`. -/
theorem rlDeriv_rlFELBasis_eq_conv {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {μ : ℝ} (hμ : 0 < μ) :
    rlDeriv n a (rlFELBasis a b c «ω» ρ x ζ r) μ =
      «ω» * ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t) := by
  have ha_pos : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hγ : -1 < ((a : ℂ) - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
    have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    linarith
  unfold rlFELBasis
  rw [rlDeriv_powCauchyPrabhakar hhi hγ hσ hc «ω» hρ hx ζ hμ,
    felKernel_conv_powCauchyPrabhakar hb hc hγ hσ «ω» hρ hx ζ hμ]
  have hsub : (a : ℂ) - (r : ℂ) - (a : ℂ) = -(((r - 1) + 1 : ℕ) : ℂ) := by
    rw [Nat.sub_add_cancel hr1]; ring
  rw [hsub, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ hμ]
  congr 2
  rw [Nat.sub_add_cancel hr1]
  ring

/-- Kronecker-delta Riemann–Liouville initial trace for `rlFELBasis` as $\mu \to 0^+$: for
$1 \le j, r \le n$, `rlDeriv n (a - j) (rlFELBasis ... r) μ → if j = r then 1 else 0`. -/
theorem tendsto_rlInitTrace_rlFELBasis {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {j r : ℕ} (hj1 : 1 ≤ j) (_hjn : j ≤ n)
    (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    Tendsto (rlDeriv n (a - (j : ℝ)) (rlFELBasis a b c «ω» ρ x ζ r)) (𝓝[>] 0)
      (𝓝 (if j = r then 1 else 0)) := by
  have ha_pos : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hγ : -1 < ((a : ℂ) - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
    have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hj_hi : a - (j : ℝ) ≤ (n : ℝ) := by
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have hev : rlDeriv n (a - (j : ℝ)) (rlFELBasis a b c «ω» ρ x ζ r) =ᶠ[𝓝[>] 0]
      powCauchyPrabhakar ((j : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    unfold rlFELBasis
    rw [rlDeriv_powCauchyPrabhakar hj_hi hγ hσ hc «ω» hρ hx ζ hμ]
    congr 1; push_cast; ring
  refine Tendsto.congr' hev.symm ?_
  rcases lt_trichotomy j r with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    let m : ℕ := r - j - 1
    have hjr : (j : ℂ) - (r : ℂ) = -((m + 1 : ℕ) : ℂ) := by
      have hm : m + 1 = r - j := by omega
      rw [hm, Nat.cast_sub hlt.le]; ring
    have hev2 : powCauchyPrabhakar ((j : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ =ᶠ[𝓝[>] 0]
        fun μ ↦ «ω» * powCauchyPrabhakarSucc (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b))
          ((a : ℂ) + b) c «ω» ρ x ζ μ := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      rw [hjr, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ hμ]
    refine Tendsto.congr' hev2.symm ?_
    have hre_pos : 0 < (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)).re := by
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : m + 1 ≤ n - 1 := by omega
        exact_mod_cast this
      linarith
    have hcont := continuousOn_powCauchyPrabhakarSucc_Icc hre_pos hσ hc «ω» hρ hx ζ
      (T := 1) zero_le_one
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rw [powCauchyPrabhakarSucc_zero_of_re_pos hre_pos hσ «ω» ρ x ζ] at hlim
    simpa only [mul_zero] using hlim.const_mul «ω»
  · simp only [↓reduceIte, sub_self]
    have hcont := continuousOn_powCauchyPrabhakar_Icc (Or.inl rfl) hσ hc «ω» hρ hx ζ 1
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rwa [powCauchyPrabhakar_zero_of_zero hσ «ω» ρ x ζ] at hlim
  · simp only [hgt.ne', ↓reduceIte]
    have hre_pos : 0 < ((j : ℂ) - (r : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re]
      have : (r : ℝ) < (j : ℝ) := by exact_mod_cast hgt
      linarith
    have hcont := continuousOn_powCauchyPrabhakar_Icc (Or.inr hre_pos) hσ hc «ω» hρ hx ζ 1
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rwa [powCauchyPrabhakar_zero_of_re_pos hre_pos hσ «ω» ρ x ζ] at hlim

/-! ### Regularity, Initial Derivatives, and Homogeneous Equation for `caputoFELBasis` -/

/-- Continuity of `caputoFELBasis` on $[0, T]$. -/
theorem continuousOn_caputoFELBasis_Icc {a : ℝ} {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (ha : 0 < a) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (r : ℕ)
    (T : ℝ) :
    ContinuousOn (caputoFELBasis a b c «ω» ρ x ζ r) (Icc 0 T) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  unfold caputoFELBasis
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero]
    exact continuousOn_powCauchyPrabhakar_Icc (Or.inl rfl) hσ hc «ω» hρ hx ζ T
  · have hpos : 0 < ((r : ℂ)).re := by
      simp only [Complex.natCast_re, Nat.cast_pos]
      exact hr
    exact continuousOn_powCauchyPrabhakar_Icc (Or.inr hpos) hσ hc «ω» hρ hx ζ T

/-- $C^\infty$-smoothness of `caputoFELBasis` on $(0, \infty)$. -/
theorem contDiffOn_caputoFELBasis_Ioi (m : ℕ) {a : ℝ} {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (ha : 0 < a) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (r : ℕ) :
    ContDiffOn ℝ m (caputoFELBasis a b c «ω» ρ x ζ r) (Ioi 0) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  exact contDiffOn_powCauchyPrabhakar_Ioi m (r : ℂ) hσ hc «ω» hρ hx ζ

/-- Kronecker-delta initial derivatives for `caputoFELBasis` as $\mu \to 0^+$: for $0 \le j, r < n$,
`iteratedDeriv j (caputoFELBasis ... r) μ → if j = r then 1 else 0`. -/
theorem tendsto_iteratedDeriv_caputoFELBasis_zero {n : ℕ} {a : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < a) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {j r : ℕ} (hjn : j < n) (_hrn : r < n) :
    Tendsto (iteratedDeriv j (caputoFELBasis a b c «ω» ρ x ζ r)) (𝓝[>] 0)
      (𝓝 (if j = r then 1 else 0)) := by
  have ha_pos : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hev : iteratedDeriv j (caputoFELBasis a b c «ω» ρ x ζ r) =ᶠ[𝓝[>] 0]
      powCauchyPrabhakar ((r : ℂ) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    unfold caputoFELBasis
    rw [iteratedDeriv_powCauchyPrabhakar j (r : ℂ) hσ hc «ω» hρ hx ζ hμ]
  refine Tendsto.congr' hev.symm ?_
  rcases lt_trichotomy r j with hlt | rfl | hgt
  · simp only [hlt.ne', ↓reduceIte]
    let m : ℕ := j - r - 1
    have hrj : (r : ℂ) - (j : ℂ) = -((m + 1 : ℕ) : ℂ) := by
      have hm : m + 1 = j - r := by omega
      rw [hm, Nat.cast_sub hlt.le]; ring
    have hev2 : powCauchyPrabhakar ((r : ℂ) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ =ᶠ[𝓝[>] 0]
        fun μ ↦ «ω» * powCauchyPrabhakarSucc (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b))
          ((a : ℂ) + b) c «ω» ρ x ζ μ := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      rw [hrj, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ hμ]
    refine Tendsto.congr' hev2.symm ?_
    have hre_pos : 0 < (-((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)).re := by
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : m + 1 ≤ n - 1 := by omega
        exact_mod_cast this
      linarith
    have hcont := continuousOn_powCauchyPrabhakarSucc_Icc hre_pos hσ hc «ω» hρ hx ζ
      (T := 1) zero_le_one
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rw [powCauchyPrabhakarSucc_zero_of_re_pos hre_pos hσ «ω» ρ x ζ] at hlim
    simpa only [mul_zero] using hlim.const_mul «ω»
  · simp only [↓reduceIte, sub_self]
    have hcont := continuousOn_powCauchyPrabhakar_Icc (Or.inl rfl) hσ hc «ω» hρ hx ζ 1
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rwa [powCauchyPrabhakar_zero_of_zero hσ «ω» ρ x ζ] at hlim
  · simp only [hgt.ne, ↓reduceIte]
    have hre_pos : 0 < ((r : ℂ) - (j : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re]
      have : (j : ℝ) < (r : ℝ) := by exact_mod_cast hgt
      linarith
    have hcont := continuousOn_powCauchyPrabhakar_Icc (Or.inr hre_pos) hσ hc «ω» hρ hx ζ 1
    have hlim := tendsto_nhdsGT_zero_of_continuousOn_Icc zero_lt_one hcont
    rwa [powCauchyPrabhakar_zero_of_re_pos hre_pos hσ «ω» ρ x ζ] at hlim

/-- Integrability of `iteratedDeriv n (caputoFELBasis ... r)` on $(0, T)$ for $0 \le r < n$. -/
theorem integrableOn_iteratedDeriv_caputoFELBasis {n : ℕ} {a : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < a) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {r : ℕ} (hrn : r < n)
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn (iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) (Ioo 0 T) := by
  have ha_pos : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let m : ℕ := n - r - 1
  have hrn_eq : (r : ℂ) - (n : ℂ) = -((m + 1 : ℕ) : ℂ) := by
    have hm : m + 1 = n - r := by omega
    rw [hm, Nat.cast_sub hrn.le]; ring
  let γ₁ : ℂ := -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)
  have hγ₁ : -1 < γ₁.re := by
    dsimp only [γ₁]
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : m + 1 ≤ n := by omega
      exact_mod_cast this
    linarith
  let R : ℝ := |ζ| * T ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ₁ + 1 - ((a : ℂ) + b)) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base : ℝ := max 1 T
  have hbase : 1 ≤ base := le_max_left _ _
  let M : ℝ := ‖«ω»‖ * (C₀ * B * ∑' k : ℕ, (‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
    ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ))
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ γ₁.re) (Ioo 0 T) := by
    have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := T) (α := γ₁.re) (β := 0) hγ₁ (by norm_num : (-1 : ℝ) < 0)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp (hb0.congr fun t ht ↦ ?_)
    rw [uIoc_of_le hT.le] at ht
    rw [sub_zero, abs_of_pos ht.1, Real.rpow_zero, mul_one]
  have hbase_int : IntegrableOn (fun t : ℝ ↦ M * t ^ γ₁.re) (Ioo 0 T) := hrpow_int.const_mul M
  refine hbase_int.mono' ?_ ?_
  · have hcont_w : ContinuousOn
        (iteratedDerivWithin n (caputoFELBasis a b c «ω» ρ x ζ r) (Ioi 0)) (Ioi 0) :=
      (contDiffOn_caputoFELBasis_Ioi n hb hc ha_pos «ω» hρ hx ζ r).continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Ioi 0)
    have hcont : ContinuousOn (iteratedDeriv n (caputoFELBasis a b c «ω» ρ x ζ r)) (Ioo 0 T) :=
      (hcont_w.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
        ((contDiffOn_caputoFELBasis_Ioi n hb hc ha_pos «ω» hρ hx ζ r).contDiffAt
          (isOpen_Ioi.mem_nhds ht)) ht).symm).mono
        Ioo_subset_Ioi_self
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold caputoFELBasis
    rw [iteratedDeriv_powCauchyPrabhakar n (r : ℂ) hσ hc «ω» hρ hx ζ ht.1,
      hrn_eq, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ ht.1,
      powCauchyPrabhakarSucc_def, norm_mul]
    have hsum_raw : Summable fun k : ℕ ↦ (‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
        ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ) := by
      have hs := summable_pow_div_floor_factorial (α := (γ₁ + 1).re) hσ
        (‖«ω»‖ * base ^ ((a : ℂ) + b).re * B)
      refine hs.congr fun k ↦ ?_
      rw [abs_of_nonneg (by positivity)]
    have hsum_term : Summable fun k : ℕ ↦ (t ^ γ₁.re * (C₀ * B)) *
        ((‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
          ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ)) :=
      hsum_raw.mul_left _
    have hterm_le : ∀ k : ℕ,
        ‖«ω» ^ k * (t : ℂ) ^ (γ₁ + ((a : ℂ) + b) * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ)) c x (k + 1)
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖ ≤
        (t ^ γ₁.re * (C₀ * B)) * ((‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
          ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ)) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      have hre_k : (γ₁ + ((a : ℂ) + b) * (k : ℂ)).re = γ₁.re + ((a : ℂ) + b).re * (k : ℝ) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          mul_zero, sub_zero]
      have hpow_σ : t ^ (((a : ℂ) + b).re * (k : ℝ)) ≤ (base ^ ((a : ℂ) + b).re) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase)]
        exact Real.rpow_le_rpow ht.1.le (ht.2.le.trans (le_max_right _ _)) (by positivity)
      have hz_norm : ‖((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le hρ.le) (abs_nonneg _)
      have h1 := hbound (k + 1) _ hz_norm
      have hc1 : γ₁ + 1 - ((a : ℂ) + b) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
          γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ) := by push_cast; ring
      have hr1 : (γ₁ + 1 - ((a : ℂ) + b)).re + ((a : ℂ) + b).re * ((k + 1 : ℕ) : ℝ) =
          (γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ) := by
        simp only [Complex.sub_re]; push_cast; ring
      rw [hc1, hr1, pow_succ'] at h1
      rw [hre_k, Real.rpow_add ht.1]
      calc ‖«ω»‖ ^ k * (t ^ γ₁.re * t ^ (((a : ℂ) + b).re * (k : ℝ))) *
              ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ)) c x
                (k + 1) (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖
          ≤ ‖«ω»‖ ^ k * (t ^ γ₁.re * (base ^ ((a : ℂ) + b).re) ^ k) *
              (C₀ * (B * B ^ k /
                ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ))) := by
            refine mul_le_mul ?_ h1 (norm_nonneg _)
              (mul_nonneg (pow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg ht.1.le _)
                  (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _) _)))
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
              (Real.rpow_nonneg ht.1.le _)) (pow_nonneg (norm_nonneg _) _)
        _ = (t ^ γ₁.re * (C₀ * B)) * ((‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
              ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ)) := by
            rw [mul_pow, mul_pow]; ring
    have hnorm_sum : Summable fun k : ℕ ↦
        ‖«ω» ^ k * (t : ℂ) ^ (γ₁ + ((a : ℂ) + b) * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ)) c x (k + 1)
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖ :=
      hsum_term.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have htsum_le : ‖∑' k : ℕ, «ω» ^ k * (t : ℂ) ^ (γ₁ + ((a : ℂ) + b) * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ)) c x (k + 1)
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖ ≤
        t ^ γ₁.re * (C₀ * B * ∑' k : ℕ, (‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
          ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ)) := by
      rw [← mul_assoc, ← hsum_raw.tsum_mul_left]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        (Summable.tsum_le_tsum hterm_le hnorm_sum hsum_term)
    calc ‖«ω»‖ * ‖∑' k : ℕ, «ω» ^ k * (t : ℂ) ^ (γ₁ + ((a : ℂ) + b) * (k : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (γ₁ + 1 + ((a : ℂ) + b) * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖
        ≤ ‖«ω»‖ * (t ^ γ₁.re * (C₀ * B * ∑' k : ℕ, (‖«ω»‖ * base ^ ((a : ℂ) + b).re * B) ^ k /
            ((Nat.floor ((γ₁ + 1).re + ((a : ℂ) + b).re * (k : ℝ))).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)
      _ = M * t ^ γ₁.re := by dsimp only [M]; ring

/-- Homogeneous Caputo fractional differential identity for `caputoFELBasis`: for $n - 1 < a \le n$,
$0 \le r < n$, $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
`caputoDeriv n a (caputoFELBasis ... r) μ =
  ω * ∫ t in 0..μ, felKernel b c ρ x ζ t * caputoFELBasis ... r (μ - t)`. -/
theorem caputoDeriv_caputoFELBasis_eq_conv {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {r : ℕ} (hrn : r < n) {μ : ℝ} (hμ : 0 < μ) :
    caputoDeriv n a (caputoFELBasis a b c «ω» ρ x ζ r) μ =
      «ω» * ∫ t in (0 : ℝ)..μ,
        felKernel b c ρ x ζ t * caputoFELBasis a b c «ω» ρ x ζ r (μ - t) := by
  have ha_pos : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let m : ℕ := n - r - 1
  have hrn_eq : (r : ℂ) - (n : ℂ) = -((m + 1 : ℕ) : ℂ) := by
    have hm : m + 1 = n - r := by omega
    rw [hm, Nat.cast_sub hrn.le]; ring
  let γ₁ : ℂ := -((m + 1 : ℕ) : ℂ) + ((a : ℂ) + b)
  have hγ₁ : -1 < γ₁.re := by
    dsimp only [γ₁]
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : m + 1 ≤ n := by omega
      exact_mod_cast this
    linarith
  have hγr : -1 < ((r : ℂ)).re := by
    simp only [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  unfold caputoFELBasis
  rw [felKernel_conv_powCauchyPrabhakar hb hc hγr hσ «ω» hρ hx ζ hμ]
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [caputoDeriv_of_eq,
      iteratedDeriv_powCauchyPrabhakar n (r : ℂ) hσ hc «ω» hρ hx ζ hμ,
      hrn_eq, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ hμ]
    congr 2
    rw [← hrn_eq]
    push_cast
    ring
  · rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
    have heq : EqOn (iteratedDeriv n (powCauchyPrabhakar (r : ℂ) ((a : ℂ) + b) c «ω» ρ x ζ))
        (fun t ↦ «ω» * powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ t) (Ioo 0 μ) :=
      fun t ht ↦ by
        rw [iteratedDeriv_powCauchyPrabhakar n (r : ℂ) hσ hc «ω» hρ hx ζ ht.1,
          hrn_eq, powCauchyPrabhakar_shift_of_neg_nat hσ hc «ω» hρ hx ζ ht.1]
    have hpull : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (fun t ↦ «ω» * powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ t) μ =
        «ω» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (powCauchyPrabhakarSucc γ₁ ((a : ℂ) + b) c «ω» ρ x ζ) μ := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def,
        MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul]; ring
    rw [MeasureTheory.riemannLiouvilleIntegral_congr heq, hpull,
      riemannLiouvilleIntegral_powCauchyPrabhakarSucc (sub_pos.mpr hlt) hγ₁ hσ hc «ω» hρ hx ζ hμ]
    congr 2
    dsimp only [γ₁]
    rw [← hrn_eq]
    push_cast
    ring

/-! ### Fox–Wright Reductions (`(2.5)`, `(2.7)`, `(2.19)`, `(2.21)` at $x = 0$) and Classical FEL
(`(1.1)`) -/

private lemma powCauchyPrabhakar_zero_right_eq_foxWright (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    powCauchyPrabhakar γ σ c «ω» ρ 0 ζ μ =
      (μ : ℂ) ^ γ / Complex.Gamma (γ + 1) +
        ∑' k : ℕ, «ω» ^ (k + 1) * (μ : ℂ) ^ (γ + σ * ((k + 1 : ℕ) : ℂ)) *
          ((Complex.Gamma (c * ((k + 1 : ℕ) : ℂ)))⁻¹ *
            Complex.foxWrightUpper ![(c * ((k + 1 : ℕ) : ℂ), 1)]
              ![(γ + 1 + σ * ((k + 1 : ℕ) : ℂ), ρ)] ![some 0] ![none]
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))) := by
  have hs := summable_powCauchyPrabhakar_term (γ := γ) hσ hc «ω» hρ le_rfl ζ hμ
  rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add]
  congr 1
  · simp [Complex.cauchyConvPrabhakar_zero_order, div_eq_mul_inv]
  · refine tsum_congr fun k ↦ ?_
    rw [erratum_foxWright_cauchyConv_repaired_zero_right hc hρ (Nat.succ_pos k)]

/-- Repaired Fox–Wright series representation `(2.5)` at $x = 0$ for `rlFELBasis`. -/
theorem rlFELBasis_eq_foxWright_zero_right {a : ℝ} (ha : 0 < a) {b c : ℂ} (hb : 0 < b.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℝ) (r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    rlFELBasis a b c «ω» ρ 0 ζ r μ =
      (μ : ℂ) ^ ((a : ℂ) - (r : ℂ)) / Complex.Gamma ((a : ℂ) - (r : ℂ) + 1) +
        ∑' k : ℕ, «ω» ^ (k + 1) *
          (μ : ℂ) ^ ((a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) - (r : ℂ)) *
          ((Complex.Gamma (c * ((k + 1 : ℕ) : ℂ)))⁻¹ *
            Complex.foxWrightUpper ![(c * ((k + 1 : ℕ) : ℂ), 1)]
              ![(1 + (a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) - (r : ℂ), ρ)]
              ![some 0] ![none] (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  rw [rlFELBasis, powCauchyPrabhakar_zero_right_eq_foxWright _ hσ hc «ω» hρ ζ hμ]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h1 : (a : ℂ) - (r : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
      (a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) - (r : ℂ) := by ring
  have h2 : (a : ℂ) - (r : ℂ) + 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
      1 + (a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) - (r : ℂ) := by ring
  rw [h1, h2]

/-- Repaired Fox–Wright series representation `(2.7)` / `(2.21)` at $x = 0$ for
`felResolventKernel`. -/
theorem felResolventKernel_eq_foxWright_zero_right {a : ℝ} (ha : 0 < a) {b c : ℂ} (hb : 0 < b.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℝ) {t : ℝ} (ht : 0 < t) :
    felResolventKernel a b c «ω» ρ 0 ζ t =
      (t : ℂ) ^ ((a : ℂ) - 1) / Complex.Gamma (a : ℂ) +
        ∑' k : ℕ, «ω» ^ (k + 1) *
          (t : ℂ) ^ ((a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) - 1) *
          ((Complex.Gamma (c * ((k + 1 : ℕ) : ℂ)))⁻¹ *
            Complex.foxWrightUpper ![(c * ((k + 1 : ℕ) : ℂ), 1)]
              ![((a : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ), ρ)]
              ![some 0] ![none] (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  rw [felResolventKernel, powCauchyPrabhakar_zero_right_eq_foxWright _ hσ hc «ω» hρ ζ ht]
  have ha1 : (a : ℂ) - 1 + 1 = (a : ℂ) := by ring
  rw [ha1]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 2
  congr 1; ring

/-- Repaired Fox–Wright series representation `(2.19)` at $x = 0$ for `caputoFELBasis`. -/
theorem caputoFELBasis_eq_foxWright_zero_right {a : ℝ} (ha : 0 < a) {b c : ℂ} (hb : 0 < b.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℝ) (r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    caputoFELBasis a b c «ω» ρ 0 ζ r μ =
      (μ : ℂ) ^ (r : ℂ) / Complex.Gamma ((r : ℂ) + 1) +
        ∑' k : ℕ, «ω» ^ (k + 1) *
          (μ : ℂ) ^ ((r : ℂ) + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ)) *
          ((Complex.Gamma (c * ((k + 1 : ℕ) : ℂ)))⁻¹ *
            Complex.foxWrightUpper ![(c * ((k + 1 : ℕ) : ℂ), 1)]
              ![(1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) + (r : ℂ), ρ)]
              ![some 0] ![none] (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))) := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  rw [caputoFELBasis, powCauchyPrabhakar_zero_right_eq_foxWright _ hσ hc «ω» hρ ζ hμ]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h2 : (r : ℂ) + 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
      1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) + (r : ℂ) := by ring
  rw [h2]

/-- Classical unsaturated FEL exponential kernel specialization (`(1.9)`–`(1.10)`): when $b = 1$,
$c = 1$, $\rho = 1$, $x = 0$, and $\zeta = \nu$, `felKernel 1 1 1 0 ν t = exp (i ν t)`. -/
theorem felKernel_one_one_one_zero (ν t : ℝ) :
    felKernel 1 1 1 0 ν t = Complex.exp (((ν : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [felKernel_def, sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_one, Complex.cpow_one,
    Complex.upperIncompleteMittagLeffler_zero_right 1 1 (by simp)]
  have h111 := Complex.prabhakarKernel_one_one_one (((ν : ℂ) * Complex.I) * (t : ℂ)) 1
  rw [Complex.prabhakarKernel_def] at h111
  simp only [Complex.ofReal_one, sub_self, Complex.cpow_zero, one_mul, Complex.cpow_one,
    mul_one] at h111
  exact h111

/-- Classical unsaturated FEL confluent-hypergeometric kernel specialization (`(1.1)` and `(1.11)`):
when $b = 2$, $c = 1$, $\rho = 1$, $x = 0$, and $\zeta = \nu$,
`felKernel 2 1 1 0 ν t = t * E_{1, 2}^1(i ν t)`. -/
theorem felKernel_two_one_one_zero (ν t : ℝ) :
    felKernel 2 1 1 0 ν t =
      (t : ℂ) * Complex.prabhakar 1 2 1 (((ν : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [felKernel_def, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, Complex.ofReal_one,
    Complex.cpow_one, Complex.upperIncompleteMittagLeffler_zero_right 1 2 (by simp)]

end Papers.arxiv_2411_00014

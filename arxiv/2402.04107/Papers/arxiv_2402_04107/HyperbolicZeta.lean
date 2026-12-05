module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04107.GeodesicHeatKernelSum
public import Papers.arxiv_2402_04107.AsymptoticSeries
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Single-Geodesic Hyperbolic Spectral Zeta Function, Mellin Transform, and Polylogarithm Resummation

This module formalizes the single-geodesic and weighted hyperbolic spectral zeta functions from
Section 4 (and the Casimir prefactor at `s = -1 / 2` used in Sections 5–6) of J. S. Dowker,
*"Casimir energy of hyperbolic elements"* (`arXiv:2402.04107v1`), proved unconditionally under
standard Lean axioms:

1. **Gamma prefactor and single-geodesic `csch` series (`(hypzet2)`)**: defines
   `hyperbolicGammaPrefactor`, `hyperbolicCschTerm`, `hyperbolicCschSum`, and
   `hyperbolicZetaCsch`, proving absolute convergence and entire holomorphicity in `s : ℂ` for
   every primitive geodesic length `l > 0`.
2. **Mellin transform derivation (`(hypzet2)`)**: proves termwise Mellin integrability and
   evaluation for `hyperbolicHeatKernelTerm`, justifies Fubini term-by-term integration over
   `ℕ × Ioi 0`, and establishes both `mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s =
   completedHyperbolicZeta s l` and the `Γ(s)⁻¹` normalized form on `s.re < 1 / 2`.
3. **Analytic continuation and pole structure**: defines `entireHyperbolicKernel` and
   `completedHyperbolicZeta`, proving simple-pole failure of continuity of `Γ(s) ζ_h(s, l)` and
   `ζ_h(s, l)` at every positive half-integer `s = k + 1 / 2` (`k : ℕ`), analyticity of both
   away from positive half-integers (and on the left half-plane `s.re < 1 / 2`, including all
   negative reals and nonpositive integers).
4. **Polylogarithm resummation (`(hypzet)`)**: defines `hyperbolicPolylogSum` and
   `hyperbolicZetaPolylog`, proving `hyperbolicCschSum s l = 2 * hyperbolicPolylogSum s l` and
   `hyperbolicZetaCsch s l = hyperbolicZetaPolylog s l` for all `s : ℂ` and `l > 0` via double-sum
   interchange, together with entire holomorphicity of `hyperbolicPolylogSum`.
5. **Weighted total hyperbolic zeta and Casimir prefactor (`(thypzet)`, `(aygs)`)**: defines
   `hyperbolicWeightTerm` and `totalHyperbolicZetaFormal`, proves the Casimir-point prefactor
   evaluation `-(1 / π)` at `s = -1 / 2`, bridges to `AsymptoticSeries.polylogPathTerm`, and
   instantiates all results on a primitive geodesic of the genus-`2` hyperbolic surface group.

## Source correspondence

- `main.tex`, §4, lines 2423–2460 (`(hypzet2)`, `(hypzet)`,
  `(thypzet)`, `(aygs)`) and §§5–6 (Casimir evaluation at `s = -1 / 2`).
-/

public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Set Topology
open TauCeti.Fuchsian
open scoped NNReal ENNReal

/-! ### 1. Gamma Prefactor and Single-Geodesic Csch Series -/

/-- The Gamma prefactor `Γ(1/2 - s) / (2^(2s + 1) √π Γ(s))` occurring in `(hypzet2)`. -/
noncomputable def hyperbolicGammaPrefactor (s : ℂ) : ℂ :=
  Complex.Gamma (1 / 2 - s) / ((2 : ℂ) ^ (2 * s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)

/-- Unapplied definitional equality for `hyperbolicGammaPrefactor`. -/
theorem hyperbolicGammaPrefactor_def :
    hyperbolicGammaPrefactor = fun s : ℂ ↦
      Complex.Gamma (1 / 2 - s) /
        ((2 : ℂ) ^ (2 * s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s) := by
  funext s
  rw [hyperbolicGammaPrefactor]

/-- Pointwise evaluation of `hyperbolicGammaPrefactor`. -/
@[simp]
theorem hyperbolicGammaPrefactor_apply (s : ℂ) :
    hyperbolicGammaPrefactor s =
      Complex.Gamma (1 / 2 - s) /
        ((2 : ℂ) ^ (2 * s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s) := by
  rw [hyperbolicGammaPrefactor]

/-- Single `(n + 1)`-st term `cosech((n + 1) l / 2) / (n + 1)^(1 - 2s)` in the hyperbolic zeta
series `(hypzet2)`. -/
noncomputable def hyperbolicCschTerm (s : ℂ) (l : ℝ) (n : ℕ) : ℂ :=
  ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s))

/-- Unapplied definitional equality for `hyperbolicCschTerm`. -/
theorem hyperbolicCschTerm_def :
    hyperbolicCschTerm = fun (s : ℂ) (l : ℝ) (n : ℕ) ↦
      ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s)) := by
  funext s l n
  rw [hyperbolicCschTerm]

/-- Pointwise evaluation of `hyperbolicCschTerm`. -/
@[simp]
theorem hyperbolicCschTerm_apply (s : ℂ) (l : ℝ) (n : ℕ) :
    hyperbolicCschTerm s l n =
      ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s)) := by
  rw [hyperbolicCschTerm]

/-- The single-geodesic hyperbolic `cosech` series `∑_{n=1}^∞ cosech(n l / 2) / n^(1 - 2s)`. -/
noncomputable def hyperbolicCschSum (s : ℂ) (l : ℝ) : ℂ :=
  ∑' n : ℕ, ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s))

/-- Unapplied definitional equality for `hyperbolicCschSum`. -/
theorem hyperbolicCschSum_def :
    hyperbolicCschSum = fun (s : ℂ) (l : ℝ) ↦
      ∑' n : ℕ, ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s)) := by
  funext s l
  rw [hyperbolicCschSum]

/-- Pointwise evaluation of `hyperbolicCschSum`. -/
@[simp]
theorem hyperbolicCschSum_apply (s : ℂ) (l : ℝ) :
    hyperbolicCschSum s l =
      ∑' n : ℕ, ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) / ((n + 1 : ℂ) ^ (1 - 2 * s)) := by
  rw [hyperbolicCschSum]

/-- Expresses `hyperbolicCschSum` as the `tsum` of `hyperbolicCschTerm`. -/
theorem hyperbolicCschSum_eq_tsum_term (s : ℂ) (l : ℝ) :
    hyperbolicCschSum s l = ∑' n : ℕ, hyperbolicCschTerm s l n := by
  simp only [hyperbolicCschSum_apply, hyperbolicCschTerm_apply]

/-- The single-geodesic hyperbolic spectral zeta function `ζ_h(s, l)` in its `cosech`-series
representation `(hypzet2)`. -/
noncomputable def hyperbolicZetaCsch (s : ℂ) (l : ℝ) : ℂ :=
  hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s) * hyperbolicCschSum s l

/-- Unapplied definitional equality for `hyperbolicZetaCsch`. -/
theorem hyperbolicZetaCsch_def :
    hyperbolicZetaCsch = fun (s : ℂ) (l : ℝ) ↦
      hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s) * hyperbolicCschSum s l := by
  funext s l
  rw [hyperbolicZetaCsch]

/-- Pointwise evaluation of `hyperbolicZetaCsch`. -/
@[simp]
theorem hyperbolicZetaCsch_apply (s : ℂ) (l : ℝ) :
    hyperbolicZetaCsch s l =
      hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s) * hyperbolicCschSum s l := by
  rw [hyperbolicZetaCsch]

private lemma inv_sinh_le_exp {l : ℝ} (hl : 0 < l) (n : ℕ) :
    (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ ≤
      (2 / (1 - Real.exp (-l))) * (Real.exp (-l / 2)) ^ (n + 1) := by
  set u : ℝ := ((n + 1 : ℝ) * l) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hl_le : l ≤ 2 * u := by
    dsimp [u]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hexp_le : Real.exp (-2 * u) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
  have h1_pos : 0 < 1 - Real.exp (-l) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsinh_eq : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]
      ring_nf
    linarith [h1]
  have hlow : (1 - Real.exp (-l)) * Real.exp u ≤ 2 * Real.sinh u := by
    rw [hsinh_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_le 1) (Real.exp_pos u).le
  have hlow_pos : 0 < (1 - Real.exp (-l)) * Real.exp u := mul_pos h1_pos (Real.exp_pos u)
  have hinv : (2 * Real.sinh u)⁻¹ ≤ ((1 - Real.exp (-l)) * Real.exp u)⁻¹ :=
    inv_anti₀ hlow_pos hlow
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hexp_pow : Real.exp (-u) = (Real.exp (-l / 2)) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    push_cast
    ring
  calc
    (Real.sinh u)⁻¹ = 2 * (2 * Real.sinh u)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    _ ≤ 2 * ((1 - Real.exp (-l)) * Real.exp u)⁻¹ := by gcongr
    _ = (2 / (1 - Real.exp (-l))) * Real.exp (-u) := by
      rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]
      ring
    _ = (2 / (1 - Real.exp (-l))) * (Real.exp (-l / 2)) ^ (n + 1) := by rw [hexp_pow]

private lemma norm_hyperbolicCschTerm_eq (s : ℂ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ‖hyperbolicCschTerm s l n‖ =
      (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ * (n + 1 : ℝ) ^ (2 * s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsinh_pos : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have hcast : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hyperbolicCschTerm_apply, norm_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hsinh_pos.le, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hre : -((1 - 2 * s).re) = 2 * s.re - 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    ring
  rw [hre]

private lemma norm_hyperbolicCschTerm_le {l : ℝ} (hl : 0 < l) (k : ℕ) {s : ℂ}
    (hs : 2 * s.re - 1 ≤ (k : ℝ)) (n : ℕ) :
    ‖hyperbolicCschTerm s l n‖ ≤
      (2 / (1 - Real.exp (-l))) * ((n + 1 : ℝ) ^ k * (Real.exp (-l / 2)) ^ (n + 1)) := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h1 : 0 < 1 - Real.exp (-l) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hrpow : (n + 1 : ℝ) ^ (2 * s.re - 1) ≤ (n + 1 : ℝ) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le hn1 hs).trans_eq (Real.rpow_natCast _ k)
  rw [norm_hyperbolicCschTerm_eq s hl n]
  calc
    (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ * (n + 1 : ℝ) ^ (2 * s.re - 1)
        ≤ ((2 / (1 - Real.exp (-l))) * (Real.exp (-l / 2)) ^ (n + 1)) * (n + 1 : ℝ) ^ k :=
          mul_le_mul (inv_sinh_le_exp hl n) hrpow (Real.rpow_nonneg hn_pos.le _) (by positivity)
    _ = (2 / (1 - Real.exp (-l))) * ((n + 1 : ℝ) ^ k * (Real.exp (-l / 2)) ^ (n + 1)) := by
          ring

private lemma summable_majorant_exp {l : ℝ} (hl : 0 < l) (k : ℕ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ k * (Real.exp (-l / 2)) ^ (n + 1) := by
  have hnorm : ‖Real.exp (-l / 2)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * (Real.exp (-l / 2)) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k hnorm
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase

/-- For `0 < l` and all `s : ℂ`, the `cosech` series `hyperbolicCschTerm s l` is absolutely
summable. -/
theorem summable_norm_hyperbolicCschTerm {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Summable fun n : ℕ ↦ ‖hyperbolicCschTerm s l n‖ := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * s.re - 1)
  exact ((summable_majorant_exp hl k).mul_left (2 / (1 - Real.exp (-l)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_hyperbolicCschTerm_le hl k hk)

/-- For `0 < l` and all `s : ℂ`, `hyperbolicCschTerm s l` is summable in `ℂ`. -/
theorem summable_hyperbolicCschTerm {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Summable (hyperbolicCschTerm s l) :=
  (summable_norm_hyperbolicCschTerm hl s).of_norm

/-- For fixed `0 < l`, the single-geodesic `cosech` series `s ↦ hyperbolicCschSum s l` is
entire (complex-differentiable everywhere on `ℂ`). -/
theorem differentiable_hyperbolicCschSum {l : ℝ} (hl : 0 < l) :
    Differentiable ℂ (fun s ↦ hyperbolicCschSum s l) := by
  intro s₀
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (s₀.re + 1) - 1)
  let u : ℕ → ℝ := fun n ↦
    (2 / (1 - Real.exp (-l))) * ((n + 1 : ℝ) ^ k * (Real.exp (-l / 2)) ^ (n + 1))
  have hu : Summable u := (summable_majorant_exp hl k).mul_left (2 / (1 - Real.exp (-l)))
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun s ↦ hyperbolicCschTerm s l n)
      (Metric.ball s₀ 1) := by
    intro n
    have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h_entire : Differentiable ℂ (fun s ↦ hyperbolicCschTerm s l n) := by
      intro s
      simp_rw [hyperbolicCschTerm_apply]
      have hpow : DifferentiableAt ℂ (fun s ↦ (n + 1 : ℂ) ^ (1 - 2 * s)) s :=
        ((differentiableAt_const (1 : ℂ)).sub
          (differentiableAt_id.const_mul (2 : ℂ))).const_cpow (Or.inl hn_ne)
      exact (differentiableAt_const _).div hpow (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
    exact h_entire.differentiableOn
  have hle : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball s₀ 1 → ‖hyperbolicCschTerm z l n‖ ≤ u n := by
    intro n z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre_sub : |z.re - s₀.re| < 1 := by
      have h := (Complex.abs_re_le_norm (z - s₀)).trans_lt hz
      simpa only [Complex.sub_re] using h
    have hz_re : z.re ≤ s₀.re + 1 := by linarith [(abs_lt.mp hre_sub).2]
    exact norm_hyperbolicCschTerm_le hl k (by linarith) n
  have hdiff_on := Complex.differentiableOn_tsum_of_summable_norm hu hterm_diff
    Metric.isOpen_ball hle
  have hcongr : (fun z ↦ ∑' n : ℕ, hyperbolicCschTerm z l n) = fun s ↦ hyperbolicCschSum s l :=
    funext fun s ↦ (hyperbolicCschSum_eq_tsum_term s l).symm
  rw [hcongr] at hdiff_on
  exact hdiff_on.differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)

/-! ### 2. Mellin Transform Derivation of `(hypzet2)` -/

/-- The holomorphic kernel `(2^(-(2s+1)) / √π) * l^(2s) * hyperbolicCschSum s l` multiplying
`Γ(1/2 - s)` in the analytic continuation of `Γ(s) ζ_h(s, l)`. -/
noncomputable def entireHyperbolicKernel (s : ℂ) (l : ℝ) : ℂ :=
  (2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) * hyperbolicCschSum s l

/-- Unapplied definitional equality for `entireHyperbolicKernel`. -/
theorem entireHyperbolicKernel_def :
    entireHyperbolicKernel = fun (s : ℂ) (l : ℝ) ↦
      (2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
        hyperbolicCschSum s l := by
  funext s l
  rw [entireHyperbolicKernel]

/-- Pointwise evaluation of `entireHyperbolicKernel`. -/
@[simp]
theorem entireHyperbolicKernel_apply (s : ℂ) (l : ℝ) :
    entireHyperbolicKernel s l =
      (2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
        hyperbolicCschSum s l := by
  rw [entireHyperbolicKernel]

/-- Completed single-geodesic hyperbolic spectral zeta function `Γ(s) ζ_h(s, l)` extended
meromorphically across the whole complex plane as `Γ(1/2 - s) * entireHyperbolicKernel s l`. -/
noncomputable def completedHyperbolicZeta (s : ℂ) (l : ℝ) : ℂ :=
  Complex.Gamma (1 / 2 - s) *
    ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
      hyperbolicCschSum s l)

/-- Unapplied definitional equality for `completedHyperbolicZeta`. -/
theorem completedHyperbolicZeta_def :
    completedHyperbolicZeta = fun (s : ℂ) (l : ℝ) ↦
      Complex.Gamma (1 / 2 - s) *
        ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
          hyperbolicCschSum s l) := by
  funext s l
  rw [completedHyperbolicZeta]

/-- Pointwise evaluation of `completedHyperbolicZeta`. -/
@[simp]
theorem completedHyperbolicZeta_apply (s : ℂ) (l : ℝ) :
    completedHyperbolicZeta s l =
      Complex.Gamma (1 / 2 - s) *
        ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
          hyperbolicCschSum s l) := by
  rw [completedHyperbolicZeta]

/-- Factors `completedHyperbolicZeta` as `Γ(1/2 - s) * entireHyperbolicKernel s l`. -/
theorem completedHyperbolicZeta_eq_gamma_mul_kernel (s : ℂ) (l : ℝ) :
    completedHyperbolicZeta s l = Complex.Gamma (1 / 2 - s) * entireHyperbolicKernel s l := by
  rw [completedHyperbolicZeta_apply, entireHyperbolicKernel_apply]

private lemma sqrt_four_pi_mul (t : ℝ) :
    Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * t ^ (1 / 2 : ℝ) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [mul_assoc, Real.sqrt_mul (by norm_num), h4, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_eq_rpow t]
  ring

private lemma hyperbolicHeatKernelTerm_coe_eq {t l : ℝ} (ht : 0 < t) (n : ℕ) :
    (hyperbolicHeatKernelTerm t l n : ℂ) =
      ((l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2)) : ℝ) : ℂ) *
        ((t : ℂ) ^ (-1 / 2 : ℂ) *
          (Real.exp (-((((n + 1 : ℝ) * l) ^ 2 / 4) * t⁻¹)) : ℂ)) := by
  have htrpow : (t : ℂ) ^ (-1 / 2 : ℂ) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht.le]
  have harg : -(((n + 1 : ℝ) * l) ^ 2 / (4 * t)) = -((((n + 1 : ℝ) * l) ^ 2 / 4) * t⁻¹) := by
    ring
  rw [htrpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [hyperbolicHeatKernelTerm_apply, sqrt_four_pi_mul t, harg, Real.rpow_neg ht.le]
  ring

private lemma mellin_term_const_algebra {l : ℝ} (hl : 0 < l) (s : ℂ) (n : ℕ) :
    ((l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2)) : ℝ) : ℂ) *
        ((1 / ((((n + 1 : ℝ) * l) ^ 2 / 4 : ℝ) : ℂ)) ^ (1 / 2 - s) *
          Complex.Gamma (1 / 2 - s)) =
      Complex.Gamma (1 / 2 - s) *
        ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
          hyperbolicCschTerm s l n) := by
  set x : ℝ := ((n + 1 : ℝ) * l) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hx_sq : ((n + 1 : ℝ) * l) ^ 2 / 4 = x ^ 2 := by dsimp [x]; ring
  have hpow_inv : (1 / (x ^ 2 : ℝ) : ℝ) = x ^ (-2 : ℝ) := by
    rw [one_div, Real.rpow_neg hx.le, Real.rpow_two]
  have hcpow_r : (1 / (((((n + 1 : ℝ) * l) ^ 2 / 4 : ℝ) : ℂ))) ^ (1 / 2 - s) =
      (x : ℂ) ^ (2 * s - 1) := by
    rw [hx_sq, show (1 : ℂ) / ((x ^ 2 : ℝ) : ℂ) = ((1 / (x ^ 2 : ℝ) : ℝ) : ℂ) by
      simp only [Complex.ofReal_div, Complex.ofReal_one], hpow_inv,
      ← Complex.cpow_mul_ofReal_nonneg hx.le (-2 : ℝ) (1 / 2 - s)]
    congr 1
    push_cast
    ring
  have hx_split : (x : ℂ) ^ (2 * s - 1) =
      (n + 1 : ℂ) ^ (2 * s - 1) * (l : ℂ) ^ (2 * s - 1) * (2 : ℂ) ^ (1 - 2 * s) := by
    have hx_eq : x = ((n + 1 : ℝ) * l) * 2⁻¹ := by dsimp [x]; ring
    have hmul1 : (((n + 1 : ℝ) * l : ℝ) : ℂ) ^ (2 * s - 1) =
        (n + 1 : ℂ) ^ (2 * s - 1) * (l : ℂ) ^ (2 * s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hl.le]
      push_cast
      rfl
    have htwo_inv : ((2⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) = (2 : ℂ) ^ (1 - 2 * s) := by
      rw [show ((2⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.cpow_mul_ofReal_nonneg zero_le_two (-1 : ℝ) (2 * s - 1),
        Complex.ofReal_ofNat]
      congr 1
      push_cast
      ring
    calc
      (x : ℂ) ^ (2 * s - 1)
          = ((((n + 1 : ℝ) * l) * 2⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) := by rw [hx_eq]
      _ = (((n + 1 : ℝ) * l : ℝ) : ℂ) ^ (2 * s - 1) * ((2⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) := by
          rw [Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg (mul_pos hn_pos hl).le (inv_nonneg.mpr zero_le_two)]
      _ = (n + 1 : ℂ) ^ (2 * s - 1) * (l : ℂ) ^ (2 * s - 1) * (2 : ℂ) ^ (1 - 2 * s) := by
          rw [hmul1, htwo_inv]
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hl_combine : (l : ℂ) * (l : ℂ) ^ (2 * s - 1) = (l : ℂ) ^ (2 * s) := by
    nth_rewrite 1 [← Complex.cpow_one (l : ℂ)]
    rw [← Complex.cpow_add _ _ hl_ne]
    congr 1
    ring
  have hn_inv : (n + 1 : ℂ) ^ (2 * s - 1) = ((n + 1 : ℂ) ^ (1 - 2 * s))⁻¹ := by
    rw [← Complex.cpow_neg (n + 1 : ℂ) (1 - 2 * s)]
    congr 1
    ring
  have htwo_combine : (2 : ℂ) ^ (1 - 2 * s) / (4 : ℂ) = (2 : ℂ) ^ (-(2 * s + 1)) := by
    have h4 : (4 : ℂ) = (2 : ℂ) ^ (2 : ℂ) := by norm_num
    rw [h4, ← Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    ring
  rw [hcpow_r, hx_split, hyperbolicCschTerm_apply]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    (l : ℂ) / (4 * (Real.sqrt Real.pi : ℂ) * (Real.sinh (((n + 1 : ℝ) * l) / 2) : ℂ)) *
        ((n + 1 : ℂ) ^ (2 * s - 1) * (l : ℂ) ^ (2 * s - 1) * (2 : ℂ) ^ (1 - 2 * s) *
          Complex.Gamma (1 / 2 - s))
        = Complex.Gamma (1 / 2 - s) *
            (((2 : ℂ) ^ (1 - 2 * s) / 4) / (Real.sqrt Real.pi : ℂ) *
              ((l : ℂ) * (l : ℂ) ^ (2 * s - 1)) *
              ((Real.sinh (((n + 1 : ℝ) * l) / 2) : ℂ)⁻¹ * (n + 1 : ℂ) ^ (2 * s - 1))) := by
          ring
    _ = Complex.Gamma (1 / 2 - s) *
          ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
            ((Real.sinh (((n + 1 : ℝ) * l) / 2) : ℂ)⁻¹ / (n + 1 : ℂ) ^ (1 - 2 * s))) := by
          rw [htwo_combine, hl_combine, hn_inv, ← div_eq_mul_inv]

/-- Each `(n + 1)`-st heat-kernel summand has convergent Mellin transform on `s.re < 1 / 2`. -/
theorem mellinConvergent_hyperbolicHeatKernelTerm {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) (n : ℕ) :
    MellinConvergent (fun t ↦ (hyperbolicHeatKernelTerm t l n : ℂ)) s := by
  have ha : 0 < 1 / 2 - s.re := sub_pos.mpr hs
  have hr : 0 < ((n + 1 : ℝ) * l) ^ 2 / 4 := by positivity
  have hbase : IntegrableOn
      (fun t : ℝ ↦ (l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2))) *
        (t ^ (-(1 / 2 - s.re + 1)) * Real.exp (-((((n + 1 : ℝ) * l) ^ 2 / 4) / t)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr).const_mul _
  have hcont : ContinuousOn (fun t : ℝ ↦ (hyperbolicHeatKernelTerm t l n : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_hyperbolicHeatKernelTerm hl n)
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    (hcont.aestronglyMeasurable measurableSet_Ioi)]
  refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hpos_term : 0 < hyperbolicHeatKernelTerm t l n := hyperbolicHeatKernelTerm_pos ht0 hl n
  have hpow_t : t ^ (s.re - 1) = t ^ (-(1 / 2 - s.re + 1)) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hsinh : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hr_eq : (((n + 1 : ℝ) * l) ^ 2 / (4 * t)) = (((n + 1 : ℝ) * l) ^ 2 / 4) / t := by ring
  rw [Complex.norm_real, Real.norm_of_nonneg hpos_term.le, hyperbolicHeatKernelTerm_apply,
    sqrt_four_pi_mul t, hpow_t, hr_eq]
  field_simp [(Real.rpow_pos_of_pos ht0 (1 / 2)).ne', hsqrt_pi.ne', hsinh.ne']
  ring

/-- Single-term Mellin transform formula: for `0 < l` and `s.re < 1 / 2`, the Mellin transform
of `hyperbolicHeatKernelTerm t l n` matches the `(n + 1)`-st summand of `(hypzet2)`. -/
theorem mellin_hyperbolicHeatKernelTerm {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < 1 / 2)
    (n : ℕ) :
    mellin (fun t ↦ (hyperbolicHeatKernelTerm t l n : ℂ)) s =
      Complex.Gamma (1 / 2 - s) *
        ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
          hyperbolicCschTerm s l n) := by
  set c : ℂ := ((l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2)) : ℝ) : ℂ)
  set r : ℝ := ((n + 1 : ℝ) * l) ^ 2 / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : 0 < (1 / 2 - s).re := by
    rw [Complex.sub_re]
    norm_num
    exact hs
  have h1 :
      mellin (fun t ↦ (hyperbolicHeatKernelTerm t l n : ℂ)) s =
        c * mellin (fun t ↦ (t : ℂ) ^ (-1 / 2 : ℂ) * (Real.exp (-(r * t⁻¹)) : ℂ)) s := by
    rw [mellin, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul]
    rw [hyperbolicHeatKernelTerm_coe_eq ht n]
    ring
  have h2 :
      mellin (fun t ↦ (t : ℂ) ^ (-1 / 2 : ℂ) * (Real.exp (-(r * t⁻¹)) : ℂ)) s =
        mellin (fun u ↦ (Real.exp (-(r * u)) : ℂ)) (1 / 2 - s) := by
    have hsmul := mellin_cpow_smul (fun t ↦ (Real.exp (-(r * t⁻¹)) : ℂ)) s (-1 / 2)
    have hinv := mellin_comp_inv (fun u ↦ (Real.exp (-(r * u)) : ℂ)) (s + (-1 / 2 : ℂ))
    have hsub : -(s + (-1 / 2 : ℂ)) = 1 / 2 - s := by ring
    simpa only [smul_eq_mul, hsub] using hsmul.trans hinv
  have h3 :
      mellin (fun u ↦ (Real.exp (-(r * u)) : ℂ)) (1 / 2 - s) =
        (1 / (r : ℂ)) ^ (1 / 2 - s) * Complex.Gamma (1 / 2 - s) := by
    have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
    rw [mellin, ← hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  rw [h1, h2, h3]
  exact mellin_term_const_algebra hl s n

private lemma integral_norm_hyperbolicHeatKernelTerm_eq {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelTerm t l n : ℂ)‖ =
      Real.Gamma (1 / 2 - s.re) / (2 ^ (2 * s.re + 1) * Real.sqrt Real.pi) * l ^ (2 * s.re) *
        ‖hyperbolicCschTerm s l n‖ := by
  have ha : 0 < 1 / 2 - s.re := sub_pos.mpr hs
  have hr : 0 < ((n + 1 : ℝ) * l) ^ 2 / 4 := by positivity
  have hint :
      ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelTerm t l n : ℂ)‖ =
        (l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2))) *
          ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 - s.re + 1)) *
            Real.exp (-((((n + 1 : ℝ) * l) ^ 2 / 4) / t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpos : 0 < hyperbolicHeatKernelTerm t l n := hyperbolicHeatKernelTerm_pos ht hl n
    have hpow_t : t ^ (s.re - 1) = t ^ (-(1 / 2 - s.re + 1)) * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have hsinh : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hr_eq : (((n + 1 : ℝ) * l) ^ 2 / (4 * t)) = (((n + 1 : ℝ) * l) ^ 2 / 4) / t := by ring
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, hyperbolicHeatKernelTerm_apply,
      sqrt_four_pi_mul t, hpow_t, hr_eq]
    field_simp [(Real.rpow_pos_of_pos ht (1 / 2)).ne', hsqrt_pi.ne', hsinh.ne']
    ring
  rw [hint, TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr, norm_hyperbolicCschTerm_eq s hl n]
  set x : ℝ := ((n + 1 : ℝ) * l) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hx_sq : ((n + 1 : ℝ) * l) ^ 2 / 4 = x ^ 2 := by dsimp [x]; ring
  have hrpow : (1 / (((n + 1 : ℝ) * l) ^ 2 / 4)) ^ (1 / 2 - s.re) = x ^ (2 * s.re - 1) := by
    rw [hx_sq, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (sq_nonneg x)]
    have hpow2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    rw [← hpow2, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have hx_split : x ^ (2 * s.re - 1) =
      (n + 1 : ℝ) ^ (2 * s.re - 1) * l ^ (2 * s.re - 1) * (2 : ℝ) ^ (1 - 2 * s.re) := by
    have hx_eq : x = ((n + 1 : ℝ) * l) * 2⁻¹ := by dsimp [x]; ring
    rw [hx_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hn_pos.le hl.le, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    congr 2
    ring
  have hl_comb : l * l ^ (2 * s.re - 1) = l ^ (2 * s.re) := by
    nth_rewrite 1 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]
    congr 1
    ring
  have htwo_comb : (2 : ℝ) ^ (1 - 2 * s.re) / 4 = (2 ^ (2 * s.re + 1))⁻¹ := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_sub zero_lt_two, ← Real.rpow_neg zero_le_two]
    congr 1
    ring
  rw [hrpow, hx_split]
  calc
    l / (4 * Real.sqrt Real.pi * Real.sinh (((n + 1 : ℝ) * l) / 2)) *
        ((n + 1 : ℝ) ^ (2 * s.re - 1) * l ^ (2 * s.re - 1) * (2 : ℝ) ^ (1 - 2 * s.re) *
          Real.Gamma (1 / 2 - s.re))
        = Real.Gamma (1 / 2 - s.re) * ((2 : ℝ) ^ (1 - 2 * s.re) / 4) / Real.sqrt Real.pi *
            (l * l ^ (2 * s.re - 1)) *
            ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ * (n + 1 : ℝ) ^ (2 * s.re - 1)) := by
          ring
    _ = Real.Gamma (1 / 2 - s.re) / (2 ^ (2 * s.re + 1) * Real.sqrt Real.pi) * l ^ (2 * s.re) *
          ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ * (n + 1 : ℝ) ^ (2 * s.re - 1)) := by
          rw [htwo_comb, hl_comb]
          ring

/-- The total single-geodesic conformal heat kernel `t ↦ hyperbolicHeatKernelGeodesic t l` has
convergent Mellin transform for `0 < l` and `s.re < 1 / 2`. -/
theorem mellinConvergent_hyperbolicHeatKernelGeodesic {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    MellinConvergent (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelTerm t l n : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ mellinConvergent_hyperbolicHeatKernelTerm hl hs n
  have hF_sum : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ := by
    have hconst : Summable fun n : ℕ ↦
        Real.Gamma (1 / 2 - s.re) / (2 ^ (2 * s.re + 1) * Real.sqrt Real.pi) * l ^ (2 * s.re) *
          ‖hyperbolicCschTerm s l n‖ :=
      (summable_norm_hyperbolicCschTerm hl s).mul_left _
    refine hconst.congr fun n ↦ ?_
    exact (integral_norm_hyperbolicHeatKernelTerm_eq hl hs n).symm
  have htsum_enorm : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ ∂μ) ≠ ∞ := by
    have hnorm_eq : ∀ n : ℕ, ∫⁻ t, ‖F n t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖F n t‖ ∂μ) := fun n ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    simp_rw [hnorm_eq]
    exact hF_sum.tsum_ofReal_ne_top
  have hlim_ae : ∀ᵐ t ∂μ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, F n t) atTop
        (𝓝 ((t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelGeodesic t l : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_real := (summable_hyperbolicHeatKernelTerm ht hl).hasSum
    have hsum_c := (Complex.ofRealCLM.hasSum hsum_real).mul_left ((t : ℂ) ^ (s - 1))
    rw [← hyperbolicHeatKernelGeodesic_eq_tsum] at hsum_c
    exact hsum_c.tendsto_sum_nat
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelGeodesic t l : ℂ)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t ↦ ∑ n ∈ Finset.range N, F n t)
      (fun N ↦ by
        simp_rw [← Finset.sum_apply]
        exact Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦
          (hF_int n).aestronglyMeasurable)
      hlim_ae
  have hfin : HasFiniteIntegral
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelGeodesic t l : ℂ)) μ := by
    have hbound : ∀ᵐ (t : ℝ) ∂μ,
        ‖(t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelGeodesic t l : ℂ)‖ₑ ≤ ∑' n : ℕ, ‖F n t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hsum_real := (summable_hyperbolicHeatKernelTerm ht hl).hasSum
      have hsum_c := (Complex.ofRealCLM.hasSum hsum_real).mul_left ((t : ℂ) ^ (s - 1))
      have heq : (t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelGeodesic t l : ℂ) = ∑' n : ℕ, F n t := by
        rw [hyperbolicHeatKernelGeodesic_eq_tsum]
        exact hsum_c.tsum_eq.symm
      rw [heq]
      exact eNorm_tsum_le_tsum_eNorm
    have hlin : (∫⁻ t, ∑' n : ℕ, ‖F n t‖ₑ ∂μ) < ∞ := by
      rw [lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm]
      exact lt_top_iff_ne_top.mpr htsum_enorm
    exact lt_of_le_of_lt (lintegral_mono_ae hbound) hlin
  exact ⟨hmeas, hfin⟩

/-- **Mellin transform identity (un-divided `(hypzet2)`)**: for `0 < l` and `s.re < 1 / 2`,
`mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s = completedHyperbolicZeta s l`. This
form remains non-vacuous at negative integers `s = -k` where `Complex.Gamma s = 0`. -/
theorem mellin_hyperbolicHeatKernelGeodesic {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < 1 / 2) :
    mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s = completedHyperbolicZeta s l := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (hyperbolicHeatKernelTerm t l n : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ mellinConvergent_hyperbolicHeatKernelTerm hl hs n
  have hF_sum : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ := by
    have hconst : Summable fun n : ℕ ↦
        Real.Gamma (1 / 2 - s.re) / (2 ^ (2 * s.re + 1) * Real.sqrt Real.pi) * l ^ (2 * s.re) *
          ‖hyperbolicCschTerm s l n‖ :=
      (summable_norm_hyperbolicCschTerm hl s).mul_left _
    refine hconst.congr fun n ↦ ?_
    exact (integral_norm_hyperbolicHeatKernelTerm_eq hl hs n).symm
  have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hint_eq :
      mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s = ∫ t, ∑' n : ℕ, F n t ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsum_real := (summable_hyperbolicHeatKernelTerm ht hl).hasSum
    have hsum_c := (Complex.ofRealCLM.hasSum hsum_real).mul_left ((t : ℂ) ^ (s - 1))
    dsimp only
    rw [smul_eq_mul, hyperbolicHeatKernelGeodesic_eq_tsum]
    exact hsum_c.tsum_eq.symm
  rw [hint_eq, hswap]
  have hterm : ∀ n : ℕ, ∫ t, F n t ∂μ =
      Complex.Gamma (1 / 2 - s) *
        ((2 : ℂ) ^ (-(2 * s + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * s) *
          hyperbolicCschTerm s l n) := fun n ↦ by
    simpa only [F, mellin, smul_eq_mul] using mellin_hyperbolicHeatKernelTerm hl hs n
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_mul_left, ← hyperbolicCschSum_eq_tsum_term, completedHyperbolicZeta_apply]

/-- `HasMellin` package for the single-geodesic conformal hyperbolic heat kernel on
`s.re < 1 / 2`. -/
theorem hasMellin_hyperbolicHeatKernelGeodesic {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < 1 / 2) :
    HasMellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s (completedHyperbolicZeta s l) :=
  ⟨mellinConvergent_hyperbolicHeatKernelGeodesic hl hs,
    mellin_hyperbolicHeatKernelGeodesic hl hs⟩

/-- **Mellin transform derivation of `(hypzet2)`**: for `0 < l` and `s.re < 1 / 2`,
`(Γ(s))⁻¹ * mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s = hyperbolicZetaCsch s l`. -/
theorem inv_gamma_mul_mellin_hyperbolicHeatKernelGeodesic {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    (Complex.Gamma s)⁻¹ * mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s =
      hyperbolicZetaCsch s l := by
  rw [mellin_hyperbolicHeatKernelGeodesic hl hs, completedHyperbolicZeta_apply,
    hyperbolicZetaCsch_apply, hyperbolicGammaPrefactor_apply,
    Complex.cpow_neg (2 : ℂ) (2 * s + 1)]
  ring

/-! ### 3. Analytic Continuation and Pole Structure -/

/-- For fixed `0 < l`, the holomorphic multiplier `entireHyperbolicKernel s l` is entire. -/
theorem differentiable_entireHyperbolicKernel {l : ℝ} (hl : 0 < l) :
    Differentiable ℂ (fun s ↦ entireHyperbolicKernel s l) := by
  intro s
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-(2 * z + 1))) s :=
    (((differentiableAt_id.const_mul 2).add_const 1).neg).const_cpow (Or.inl h2_ne)
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (l : ℂ) ^ (2 * z)) s :=
    (differentiableAt_id.const_mul 2).const_cpow (Or.inl hl_ne)
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ hyperbolicCschSum z l) s :=
    (differentiable_hyperbolicCschSum hl) s
  have h12 : DifferentiableAt ℂ
      (fun z : ℂ ↦ (2 : ℂ) ^ (-(2 * z + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * z)) s :=
    (h1.div_const _).mul h2
  have h123 : DifferentiableAt ℂ
      (fun z : ℂ ↦
        (2 : ℂ) ^ (-(2 * z + 1)) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (2 * z) *
          hyperbolicCschSum z l) s :=
    h12.mul h3
  exact h123.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ entireHyperbolicKernel_apply z l)

/-- For `0 < l` and every real `x : ℝ`, `entireHyperbolicKernel (x : ℂ) l` has strictly positive
real part (and zero imaginary part). -/
theorem entireHyperbolicKernel_ofReal_re_pos {l : ℝ} (hl : 0 < l) (x : ℝ) :
    0 < (entireHyperbolicKernel (x : ℂ) l).re := by
  have hterm : ∀ n : ℕ,
      hyperbolicCschTerm (x : ℂ) l n =
        (((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ / (n + 1 : ℝ) ^ (1 - 2 * x) : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [hyperbolicCschTerm_apply, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - 2 * (x : ℂ)) = ((1 - 2 * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hn, ← Complex.ofReal_inv, ← Complex.ofReal_div]
  have hsum_real : Summable fun n : ℕ ↦
      (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ / (n + 1 : ℝ) ^ (1 - 2 * x) := by
    have h := Complex.reCLM.summable (summable_hyperbolicCschTerm hl (x : ℂ))
    refine h.congr fun n ↦ ?_
    rw [hterm n, Complex.reCLM_apply, Complex.ofReal_re]
  have hsum_pos : 0 < ∑' n : ℕ,
      (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ / (n + 1 : ℝ) ^ (1 - 2 * x) := by
    have h0 : 0 < (Real.sinh ((((0 : ℕ) + 1 : ℝ) * l) / 2))⁻¹ /
        ((0 : ℕ) + 1 : ℝ) ^ (1 - 2 * x) := by
      have hsinh : 0 < Real.sinh ((((0 : ℕ) + 1 : ℝ) * l) / 2) :=
        Real.sinh_pos_iff.mpr (by positivity)
      have hrpow0 : 0 < ((0 : ℕ) + 1 : ℝ) ^ (1 - 2 * x) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    exact hsum_real.tsum_pos (fun n ↦ by
      have hsinh : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) :=
        Real.sinh_pos_iff.mpr (by positivity)
      have hrpow_n : 0 < (n + 1 : ℝ) ^ (1 - 2 * x) := Real.rpow_pos_of_pos (by positivity) _
      positivity) 0 h0
  have hcsch_eq : hyperbolicCschSum (x : ℂ) l =
      ((∑' n : ℕ, (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ / (n + 1 : ℝ) ^ (1 - 2 * x) : ℝ) :
        ℂ) := by
    rw [hyperbolicCschSum_eq_tsum_term]
    simp_rw [hterm]
    exact (Complex.ofReal_tsum _).symm
  have hker_eq : entireHyperbolicKernel (x : ℂ) l =
      ((2 ^ (-(2 * x + 1)) / Real.sqrt Real.pi * l ^ (2 * x) *
        ∑' n : ℕ, (Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ / (n + 1 : ℝ) ^ (1 - 2 * x) : ℝ) :
        ℂ) := by
    rw [entireHyperbolicKernel_apply, hcsch_eq,
      show -(2 * (x : ℂ) + 1) = ((-(2 * x + 1) : ℝ) : ℂ) by push_cast; rfl,
      show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow zero_le_two, ← Complex.ofReal_cpow hl.le,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [hker_eq, Complex.ofReal_re]
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrpow1 : 0 < (2 : ℝ) ^ (-(2 * x + 1)) := Real.rpow_pos_of_pos zero_lt_two _
  have hrpow2 : 0 < l ^ (2 * x) := Real.rpow_pos_of_pos hl _
  positivity

/-- For `0 < l` and every real `x : ℝ`, `entireHyperbolicKernel (x : ℂ) l` is nonzero. -/
theorem entireHyperbolicKernel_ofReal_ne_zero {l : ℝ} (hl : 0 < l) (x : ℝ) :
    entireHyperbolicKernel (x : ℂ) l ≠ 0 := by
  intro h
  have hpos := entireHyperbolicKernel_ofReal_re_pos hl x
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional factorization `hyperbolicZetaCsch s l = (Γ(s))⁻¹ * completedHyperbolicZeta s l`
for all `s : ℂ` and `l : ℝ`. -/
theorem hyperbolicZetaCsch_eq_inv_gamma_mul_completed (s : ℂ) (l : ℝ) :
    hyperbolicZetaCsch s l = (Complex.Gamma s)⁻¹ * completedHyperbolicZeta s l := by
  rw [hyperbolicZetaCsch_apply, hyperbolicGammaPrefactor_apply, completedHyperbolicZeta_apply,
    Complex.cpow_neg (2 : ℂ) (2 * s + 1)]
  ring

/-- Away from the nonpositive integer poles of `Γ(s)`, `Γ(s) * hyperbolicZetaCsch s l` coincides
with `completedHyperbolicZeta s l`. -/
theorem gamma_mul_hyperbolicZetaCsch_eq {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) (l : ℝ) :
    Complex.Gamma s * hyperbolicZetaCsch s l = completedHyperbolicZeta s l := by
  rw [hyperbolicZetaCsch_eq_inv_gamma_mul_completed, ← mul_assoc,
    mul_inv_cancel₀ (Complex.Gamma_ne_zero hs), one_mul]

/-- **Poles at positive half-integers**: for `0 < l` and every `k : ℕ`,
`completedHyperbolicZeta (·) l` fails to be continuous at `s = k + 1 / 2`. -/
theorem not_continuousAt_completedHyperbolicZeta_half_add_nat {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ¬ ContinuousAt (fun z ↦ completedHyperbolicZeta z l) ((k : ℂ) + 1 / 2) := by
  intro hcont
  have hker_ne : entireHyperbolicKernel ((k : ℂ) + 1 / 2) l ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using entireHyperbolicKernel_ofReal_ne_zero hl ((k : ℝ) + 1 / 2)
  have hker_cont : ContinuousAt (fun z ↦ entireHyperbolicKernel z l) ((k : ℂ) + 1 / 2) :=
    ((differentiable_entireHyperbolicKernel hl) ((k : ℂ) + 1 / 2)).continuousAt
  have hinv_cont :
      ContinuousAt (fun z ↦ (entireHyperbolicKernel z l)⁻¹) ((k : ℂ) + 1 / 2) :=
    hker_cont.inv₀ hker_ne
  have hprod_cont :
      ContinuousAt (fun z ↦ completedHyperbolicZeta z l * (entireHyperbolicKernel z l)⁻¹)
        ((k : ℂ) + 1 / 2) :=
    hcont.mul hinv_cont
  have hgamma_sub_cont :
      ContinuousAt (fun z ↦ Complex.Gamma (1 / 2 - z)) ((k : ℂ) + 1 / 2) := by
    refine hprod_cont.congr ?_
    filter_upwards [hker_cont.eventually_ne hker_ne] with z hz
    rw [completedHyperbolicZeta_eq_gamma_mul_kernel, mul_inv_cancel_right₀ hz]
  have hshift :
      ContinuousAt (fun w : ℂ ↦ Complex.Gamma (1 / 2 - (1 / 2 - w))) (-(k : ℂ)) := by
    have harg : (1 / 2 : ℂ) - (-(k : ℂ)) = (k : ℂ) + 1 / 2 := by ring
    rw [← harg] at hgamma_sub_cont
    exact hgamma_sub_cont.comp (f := fun w : ℂ ↦ 1 / 2 - w)
      (continuous_const.sub continuous_id).continuousAt
  have hgamma_cont : ContinuousAt Complex.Gamma (-(k : ℂ)) := by
    simpa only [sub_sub_cancel] using hshift
  exact Complex.not_continuousAt_Gamma_neg_nat k hgamma_cont

/-- Equivalently, for `0 < l` and every `k : ℕ`, `z ↦ Γ(z) * ζ_h(z, l)` has a singularity at
`z = k + 1 / 2`. -/
theorem not_continuousAt_gamma_mul_hyperbolicZetaCsch_half_add_nat {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ¬ ContinuousAt (fun z ↦ Complex.Gamma z * hyperbolicZetaCsch z l) ((k : ℂ) + 1 / 2) := by
  intro hcont
  apply not_continuousAt_completedHyperbolicZeta_half_add_nat hl k
  refine hcont.congr ?_
  have hmem : Metric.ball ((k : ℂ) + 1 / 2) (1 / 2) ∈ 𝓝 ((k : ℂ) + 1 / 2) :=
    Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hmem] with z hz
  have hre : 0 < z.re := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h := (Complex.abs_re_le_norm (z - ((k : ℂ) + 1 / 2))).trans_lt hz
    have hsub : (z - ((k : ℂ) + 1 / 2)).re = z.re - ((k : ℝ) + 1 / 2) := by
      simp [Complex.sub_re, Complex.add_re]
    rw [hsub, abs_lt] at h
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  refine gamma_mul_hyperbolicZetaCsch_eq (fun m hm ↦ ?_) l
  have hre_eq := congrArg Complex.re hm
  rw [Complex.neg_re, Complex.natCast_re] at hre_eq
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Full meromorphic domain of `completedHyperbolicZeta`**: `completedHyperbolicZeta (·) l` is
complex-differentiable at every `s : ℂ` avoiding the positive half-integers `k + 1 / 2`. -/
theorem differentiableAt_completedHyperbolicZeta_of_ne_half_add_nat {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ (k : ℂ) + 1 / 2) :
    DifferentiableAt ℂ (fun z ↦ completedHyperbolicZeta z l) s := by
  have h_no_neg : ∀ m : ℕ, 1 / 2 - s ≠ -(m : ℂ) := by
    intro m hm
    apply hs m
    linear_combination -hm
  have hG : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 / 2 - z)) s :=
    (Complex.differentiableAt_Gamma (1 / 2 - s) h_no_neg).comp s
      (differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id)
  have hK : DifferentiableAt ℂ (fun z ↦ entireHyperbolicKernel z l) s :=
    (differentiable_entireHyperbolicKernel hl) s
  have heq : (fun z ↦ completedHyperbolicZeta z l) =
      fun z ↦ Complex.Gamma (1 / 2 - z) * entireHyperbolicKernel z l :=
    funext fun z ↦ completedHyperbolicZeta_eq_gamma_mul_kernel z l
  rw [heq]
  exact hG.mul hK

/-- Because `(Complex.Gamma ·)⁻¹` is entire, `hyperbolicZetaCsch (·) l` continues analytically to
every `s : ℂ` avoiding the positive half-integers `k + 1 / 2` (including all nonpositive integers
and `Re(s) ≥ 1 / 2` away from `1 / 2 + ℕ`). -/
theorem differentiableAt_hyperbolicZetaCsch_of_ne_half_add_nat {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ (k : ℂ) + 1 / 2) :
    DifferentiableAt ℂ (fun z ↦ hyperbolicZetaCsch z l) s := by
  have heq : (fun z ↦ hyperbolicZetaCsch z l) =
      fun z ↦ (Complex.Gamma z)⁻¹ * completedHyperbolicZeta z l :=
    funext fun z ↦ hyperbolicZetaCsch_eq_inv_gamma_mul_completed z l
  rw [heq]
  exact (Complex.differentiable_one_div_Gamma s).mul
    (differentiableAt_completedHyperbolicZeta_of_ne_half_add_nat hl hs)

/-- Away from positive half-integers and nonpositive integers, `z ↦ Γ(z) * ζ_h(z, l)` is
analytic everywhere on `ℂ \ ((1 / 2 + ℕ) ∪ (-ℕ))`. -/
theorem differentiableAt_gamma_mul_hyperbolicZetaCsch_of_ne {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs_half : ∀ k : ℕ, s ≠ (k : ℂ) + 1 / 2) (hs_neg : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (fun z ↦ Complex.Gamma z * hyperbolicZetaCsch z l) s :=
  (differentiableAt_completedHyperbolicZeta_of_ne_half_add_nat hl hs_half).congr_of_eventuallyEq
    ((Complex.differentiableAt_Gamma s hs_neg).continuousAt.eventually_ne
      (Complex.Gamma_ne_zero hs_neg) |>.mono fun z hz ↦ by
        dsimp only
        rw [hyperbolicZetaCsch_eq_inv_gamma_mul_completed, ← mul_assoc, mul_inv_cancel₀ hz,
          one_mul])

/-- Every positive half-integer `s = k + 1 / 2` (`k : ℕ`) is a pole (failure of continuity) of
`hyperbolicZetaCsch (·) l` itself for `0 < l`. -/
theorem not_continuousAt_hyperbolicZetaCsch_half_add_nat {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ¬ ContinuousAt (fun z ↦ hyperbolicZetaCsch z l) ((k : ℂ) + 1 / 2) := by
  intro hcont
  apply not_continuousAt_gamma_mul_hyperbolicZetaCsch_half_add_nat hl k
  have hneg : ∀ m : ℕ, ((k : ℂ) + 1 / 2) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    rw [Complex.add_re, Complex.natCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  exact ((Complex.differentiableAt_Gamma _ hneg).continuousAt).mul hcont

/-- **Holomorphicity on `s.re < 1 / 2`**: `completedHyperbolicZeta (·) l` has no poles on the
left half-plane `s.re < 1 / 2` (in particular for negative real `s`). -/
theorem differentiableAt_completedHyperbolicZeta_of_re_lt_half {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    DifferentiableAt ℂ (fun z ↦ completedHyperbolicZeta z l) s := by
  refine differentiableAt_completedHyperbolicZeta_of_ne_half_add_nat hl fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  rw [Complex.add_re, Complex.natCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Because `(Complex.Gamma ·)⁻¹` is entire, `hyperbolicZetaCsch (·) l` is analytic at every
`s : ℂ` with `s.re < 1 / 2` (including negative integers). -/
theorem differentiableAt_hyperbolicZetaCsch_of_re_lt_half {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    DifferentiableAt ℂ (fun z ↦ hyperbolicZetaCsch z l) s := by
  refine differentiableAt_hyperbolicZetaCsch_of_ne_half_add_nat hl fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  rw [Complex.add_re, Complex.natCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Away from nonpositive integers, `z ↦ Γ(z) * ζ_h(z, l)` is also directly analytic on
`s.re < 1 / 2`. -/
theorem differentiableAt_gamma_mul_hyperbolicZetaCsch_of_re_lt_half {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs_re : s.re < 1 / 2) (hs_neg : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (fun z ↦ Complex.Gamma z * hyperbolicZetaCsch z l) s :=
  (differentiableAt_completedHyperbolicZeta_of_re_lt_half hl hs_re).congr_of_eventuallyEq
    ((Complex.differentiableAt_Gamma s hs_neg).continuousAt.eventually_ne
      (Complex.Gamma_ne_zero hs_neg) |>.mono fun z hz ↦ by
        dsimp only
        rw [hyperbolicZetaCsch_eq_inv_gamma_mul_completed, ← mul_assoc, mul_inv_cancel₀ hz,
          one_mul])

/-- At nonpositive integers `s = -k`, `z ↦ Γ(z) * ζ_h(z, l)` has a removable singularity with
limit `completedHyperbolicZeta (-k) l`. -/
theorem tendsto_gamma_mul_hyperbolicZetaCsch_neg_nat {l : ℝ} (hl : 0 < l) (k : ℕ) :
    Tendsto (fun z ↦ Complex.Gamma z * hyperbolicZetaCsch z l) (𝓝[≠] (-(k : ℂ)))
      (𝓝 (completedHyperbolicZeta (-(k : ℂ)) l)) := by
  have hre : (-(k : ℂ)).re < 1 / 2 := by
    rw [Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont := (differentiableAt_completedHyperbolicZeta_of_re_lt_half hl hre).continuousAt.tendsto
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmem : Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)} ∈ 𝓝[≠] (-(k : ℂ)) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ (by norm_num)) _
  filter_upwards [hmem] with z ⟨hz_ball, hz_ne⟩
  rw [Set.mem_singleton_iff] at hz_ne
  refine (gamma_mul_hyperbolicZetaCsch_eq (fun m hm ↦ ?_) l).symm
  rw [Metric.mem_ball, Complex.dist_eq] at hz_ball
  have hre_sub : |z.re - (-(k : ℂ)).re| < 1 / 2 :=
    (Complex.abs_re_le_norm (z - (-(k : ℂ)))).trans_lt hz_ball
  rw [hm, Complex.neg_re, Complex.natCast_re, Complex.neg_re, Complex.natCast_re, sub_neg_eq_add,
    abs_lt] at hre_sub
  have hkm : k = m := by
    have hk_le : (k : ℝ) - (m : ℝ) < 1 / 2 := by linarith [hre_sub.2]
    have hm_le : (m : ℝ) - (k : ℝ) < 1 / 2 := by linarith [hre_sub.1]
    have hlt1 : (k : ℤ) < (m : ℤ) + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (m : ℝ) + 1)
    have hlt2 : (m : ℤ) < (k : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (k : ℝ) + 1)
    omega
  subst hkm
  exact hz_ne hm

/-! ### 4. Polylogarithm Resummation (`(hypzet)`) -/

/-- The single-geodesic polylogarithm series `∑_{m=0}^∞ Li_{1 - 2s}(e^{-(m + 1/2) l})` occurring
in `(hypzet)`. -/
noncomputable def hyperbolicPolylogSum (s : ℂ) (l : ℝ) : ℂ :=
  ∑' m : ℕ, Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ)

/-- Unapplied definitional equality for `hyperbolicPolylogSum`. -/
theorem hyperbolicPolylogSum_def :
    hyperbolicPolylogSum = fun (s : ℂ) (l : ℝ) ↦
      ∑' m : ℕ, Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ) := by
  funext s l
  rw [hyperbolicPolylogSum]

/-- Pointwise evaluation of `hyperbolicPolylogSum`. -/
@[simp]
theorem hyperbolicPolylogSum_apply (s : ℂ) (l : ℝ) :
    hyperbolicPolylogSum s l =
      ∑' m : ℕ, Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ) := by
  rw [hyperbolicPolylogSum]

/-- The single-geodesic hyperbolic spectral zeta function `ζ_h(s, l)` in its polylogarithm
resummation form `(hypzet)`. -/
noncomputable def hyperbolicZetaPolylog (s : ℂ) (l : ℝ) : ℂ :=
  (Complex.Gamma (1 / 2 - s) /
      ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
    (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l

/-- Unapplied definitional equality for `hyperbolicZetaPolylog`. -/
theorem hyperbolicZetaPolylog_def :
    hyperbolicZetaPolylog = fun (s : ℂ) (l : ℝ) ↦
      (Complex.Gamma (1 / 2 - s) /
          ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
        (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l := by
  funext s l
  rw [hyperbolicZetaPolylog]

/-- Pointwise evaluation of `hyperbolicZetaPolylog`. -/
@[simp]
theorem hyperbolicZetaPolylog_apply (s : ℂ) (l : ℝ) :
    hyperbolicZetaPolylog s l =
      (Complex.Gamma (1 / 2 - s) /
          ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
        (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l := by
  rw [hyperbolicZetaPolylog]

private lemma inv_two_mul_sinh_eq_tsum_exp {x : ℝ} (hx : 0 < x) :
    (2 * Real.sinh x)⁻¹ = ∑' m : ℕ, Real.exp (-(2 * (m : ℝ) + 1) * x) := by
  have hgeom_nonneg : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
  have hgeom_lt : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one hgeom_nonneg hgeom_lt).mul_left (Real.exp (-x))
  have hsinh : 2 * Real.sinh x = Real.exp x * (1 - Real.exp (-2 * x)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    linarith [h1]
  have heq : (2 * Real.sinh x)⁻¹ = Real.exp (-x) * (1 - Real.exp (-2 * x))⁻¹ := by
    rw [hsinh, mul_inv, Real.exp_neg, mul_comm]
  rw [heq, hsum.tsum_eq.symm]
  refine tsum_congr fun m ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private lemma prod_summable_norm_resum (s : ℂ) {l : ℝ} (hl : 0 < l) :
    Summable fun p : ℕ × ℕ ↦
      ‖((Real.exp (-((p.2 : ℝ) + 1 / 2) * ((p.1 + 1 : ℝ) * l)) : ℝ) : ℂ) /
        ((p.1 + 1 : ℂ) ^ (1 - 2 * s))‖ := by
  have hnonneg :
      (0 : ℕ × ℕ → ℝ) ≤ fun p ↦
        ‖((Real.exp (-((p.2 : ℝ) + 1 / 2) * ((p.1 + 1 : ℝ) * l)) : ℝ) : ℂ) /
          ((p.1 + 1 : ℂ) ^ (1 - 2 * s))‖ := fun _ ↦ norm_nonneg _
  rw [summable_prod_of_nonneg hnonneg]
  have h_inner_eq : ∀ n m : ℕ,
      ‖((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
          ((n + 1 : ℂ) ^ (1 - 2 * s))‖ =
        Real.exp (-(2 * (m : ℝ) + 1) * (((n + 1 : ℝ) * l) / 2)) *
          (n + 1 : ℝ) ^ (2 * s.re - 1) := by
    intro n m
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hcast : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hcast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    have hre : -((1 - 2 * s).re) = 2 * s.re - 1 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
      ring
    rw [hre]
    congr 2
    ring
  have h1 : ∀ n : ℕ, Summable fun m : ℕ ↦
      ‖((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
        ((n + 1 : ℂ) ^ (1 - 2 * s))‖ := by
    intro n
    simp_rw [h_inner_eq n]
    have hq_nonneg : 0 ≤ Real.exp (-((n + 1 : ℝ) * l)) := (Real.exp_pos _).le
    have hq_lt : Real.exp (-((n + 1 : ℝ) * l)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hgeom := ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left
      (Real.exp (-(((n + 1 : ℝ) * l) / 2)))).mul_right ((n + 1 : ℝ) ^ (2 * s.re - 1))
    refine hgeom.congr fun m ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  refine ⟨h1, ?_⟩
  have houter_eq : ∀ n : ℕ,
      (∑' m : ℕ,
        ‖((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
          ((n + 1 : ℂ) ^ (1 - 2 * s))‖) =
        (1 / 2 : ℝ) * ‖hyperbolicCschTerm s l n‖ := by
    intro n
    simp_rw [h_inner_eq n]
    rw [tsum_mul_right, ← inv_two_mul_sinh_eq_tsum_exp (by positivity),
      norm_hyperbolicCschTerm_eq s hl n, mul_inv]
    ring
  simp_rw [houter_eq]
  exact (summable_norm_hyperbolicCschTerm hl s).mul_left (1 / 2)

private lemma prod_summable_resum (s : ℂ) {l : ℝ} (hl : 0 < l) :
    Summable fun p : ℕ × ℕ ↦
      ((Real.exp (-((p.2 : ℝ) + 1 / 2) * ((p.1 + 1 : ℝ) * l)) : ℝ) : ℂ) /
        ((p.1 + 1 : ℂ) ^ (1 - 2 * s)) :=
  (prod_summable_norm_resum s hl).of_norm

/-- For `0 < l` and all `s : ℂ`, the polylogarithm series in `hyperbolicPolylogSum s l` is
absolutely summable. -/
theorem summable_norm_hyperbolicPolylogTerm {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Summable fun m : ℕ ↦
      ‖Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ)‖ := by
  have hprod_norm := (prod_summable_norm_resum s hl).prod_symm.prod
  refine hprod_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hpoly :
      Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ) =
        ∑' n : ℕ,
          ((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
            ((n + 1 : ℂ) ^ (1 - 2 * s)) := by
    rw [Complex.polylog_def]
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hpoly]
  have hsum_n : Summable fun n : ℕ ↦
      ‖((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
        ((n + 1 : ℂ) ^ (1 - 2 * s))‖ :=
    (prod_summable_norm_resum s hl).prod_symm.prod_factor m
  exact norm_tsum_le_tsum_norm hsum_n

/-- For `0 < l` and all `s : ℂ`, the polylogarithm series in `hyperbolicPolylogSum s l` is
summable in `ℂ`. -/
theorem summable_hyperbolicPolylogTerm {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Summable fun m : ℕ ↦
      Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ) :=
  (summable_norm_hyperbolicPolylogTerm hl s).of_norm

/-- **Csch-to-polylog resummation identity**: for all `s : ℂ` and `0 < l`,
`hyperbolicCschSum s l = 2 * hyperbolicPolylogSum s l`. -/
theorem hyperbolicCschSum_eq_two_mul_hyperbolicPolylogSum (s : ℂ) {l : ℝ} (hl : 0 < l) :
    hyperbolicCschSum s l = 2 * hyperbolicPolylogSum s l := by
  let F : ℕ → ℕ → ℂ := fun n m ↦
    ((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) /
      ((n + 1 : ℂ) ^ (1 - 2 * s))
  have hprod : Summable (Function.uncurry F) := prod_summable_resum s hl
  have hrow : ∀ n : ℕ, hyperbolicCschTerm s l n = 2 * ∑' m : ℕ, F n m := by
    intro n
    have hinv := inv_two_mul_sinh_eq_tsum_exp (by positivity : 0 < ((n + 1 : ℝ) * l) / 2)
    have hinv_c : ((2 * Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) =
        ∑' m : ℕ, ((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) := by
      have hexp_eq : ∀ m : ℕ,
          Real.exp (-(2 * (m : ℝ) + 1) * (((n + 1 : ℝ) * l) / 2)) =
            Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) := by
        intro m
        congr 1
        ring
      simp_rw [hexp_eq] at hinv
      rw [← Complex.ofReal_tsum]
      simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hinv
    have hsinh_c : ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) =
        2 * ∑' m : ℕ, ((Real.exp (-((m : ℝ) + 1 / 2) * ((n + 1 : ℝ) * l)) : ℝ) : ℂ) := by
      have h2 : ((Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) =
          2 * ((2 * Real.sinh (((n + 1 : ℝ) * l) / 2))⁻¹ : ℂ) := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      exact h2.trans (congrArg (2 * ·) hinv_c)
    rw [hyperbolicCschTerm_apply, hsinh_c]
    simp_rw [F, div_eq_mul_inv, tsum_mul_right]
    ring
  have hcol : ∀ m : ℕ, ∑' n : ℕ, F n m =
      Complex.polylog (1 - 2 * s) ((Real.exp (-((m : ℝ) + 1 / 2) * l) : ℝ) : ℂ) := by
    intro m
    rw [Complex.polylog_def]
    refine tsum_congr fun n ↦ ?_
    dsimp [F]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hyperbolicCschSum_eq_tsum_term]
  simp_rw [hrow]
  rw [tsum_mul_left, ← hprod.tsum_comm]
  simp_rw [hcol, hyperbolicPolylogSum_apply]

/-- **Equivalence of `(hypzet2)` and `(hypzet)`**: for all `s : ℂ` and `0 < l`,
`hyperbolicZetaCsch s l = hyperbolicZetaPolylog s l`. -/
theorem hyperbolicZetaCsch_eq_hyperbolicZetaPolylog (s : ℂ) {l : ℝ} (hl : 0 < l) :
    hyperbolicZetaCsch s l = hyperbolicZetaPolylog s l := by
  have h2_pow : (2 : ℂ) ^ (2 * s + 1) = (2 : ℂ) ^ (2 * s) * 2 := by
    rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [hyperbolicZetaCsch_apply, hyperbolicGammaPrefactor_apply,
    hyperbolicCschSum_eq_two_mul_hyperbolicPolylogSum s hl, hyperbolicZetaPolylog_apply, h2_pow]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2ne]

/-- For fixed `0 < l`, `s ↦ hyperbolicPolylogSum s l` is entire on `ℂ`. -/
theorem differentiable_hyperbolicPolylogSum {l : ℝ} (hl : 0 < l) :
    Differentiable ℂ (fun s ↦ hyperbolicPolylogSum s l) := by
  have hfun : (fun s ↦ hyperbolicPolylogSum s l) = fun s ↦ (1 / 2 : ℂ) * hyperbolicCschSum s l := by
    funext s
    rw [hyperbolicCschSum_eq_two_mul_hyperbolicPolylogSum s hl]
    ring
  rw [hfun]
  exact (differentiable_hyperbolicCschSum hl).const_mul (1 / 2 : ℂ)

/-- Mellin transform in polylogarithmic form `(hypzet)` on `s.re < 1 / 2`. -/
theorem mellin_hyperbolicHeatKernelGeodesic_eq_polylog {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    (Complex.Gamma s)⁻¹ * mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t l : ℂ)) s =
      hyperbolicZetaPolylog s l :=
  (inv_gamma_mul_mellin_hyperbolicHeatKernelGeodesic hl hs).trans
    (hyperbolicZetaCsch_eq_hyperbolicZetaPolylog s hl)

/-! ### 5. Weighted Total Hyperbolic Zeta and Casimir Prefactor -/

/-- Single primitive-geodesic weighted polylogarithm term
`A(s, γ) = d(γ) * l(γ)^(2s) * ∑_{m=0}^∞ Li_{1-2s}(e^{-(m+1/2)l(γ)})` from `(aygs)`. -/
noncomputable def hyperbolicWeightTerm (d s : ℂ) (l : ℝ) : ℂ :=
  d * (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l

/-- Unapplied definitional equality for `hyperbolicWeightTerm`. -/
theorem hyperbolicWeightTerm_def :
    hyperbolicWeightTerm = fun (d s : ℂ) (l : ℝ) ↦
      d * (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l := by
  funext d s l
  rw [hyperbolicWeightTerm]

/-- Pointwise evaluation of `hyperbolicWeightTerm`. -/
@[simp]
theorem hyperbolicWeightTerm_apply (d s : ℂ) (l : ℝ) :
    hyperbolicWeightTerm d s l = d * (l : ℂ) ^ (2 * s) * hyperbolicPolylogSum s l := by
  rw [hyperbolicWeightTerm]

/-- Formal total hyperbolic spectral zeta sum `(thypzet)`:
`ζ_h(s) = (Γ(1/2 - s) / (2^(2s) √π Γ(s))) * ∑' γ, A(s, γ)`. -/
noncomputable def totalHyperbolicZetaFormal {α : Type*} (d : α → ℂ) (l : α → ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma (1 / 2 - s) /
      ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
    ∑' γ : α, hyperbolicWeightTerm (d γ) s (l γ)

/-- Unapplied definitional equality for `totalHyperbolicZetaFormal`. -/
theorem totalHyperbolicZetaFormal_def {α : Type*} (d : α → ℂ) (l : α → ℝ) :
    totalHyperbolicZetaFormal d l = fun s : ℂ ↦
      (Complex.Gamma (1 / 2 - s) /
          ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
        ∑' γ : α, hyperbolicWeightTerm (d γ) s (l γ) := by
  funext s
  rw [totalHyperbolicZetaFormal]

/-- Pointwise evaluation of `totalHyperbolicZetaFormal`. -/
@[simp]
theorem totalHyperbolicZetaFormal_apply {α : Type*} (d : α → ℂ) (l : α → ℝ) (s : ℂ) :
    totalHyperbolicZetaFormal d l s =
      (Complex.Gamma (1 / 2 - s) /
          ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) *
        ∑' γ : α, hyperbolicWeightTerm (d γ) s (l γ) := by
  rw [totalHyperbolicZetaFormal]

/-- Bridges `hyperbolicWeightTerm` directly to `AsymptoticSeries.polylogPathTerm`. -/
theorem hyperbolicWeightTerm_eq_mul_tsum_polylogPathTerm (d s : ℂ) {l : ℝ} (hl : 0 < l) :
    hyperbolicWeightTerm d s l = d * ∑' m : ℕ, polylogPathTerm s l m := by
  rw [hyperbolicWeightTerm_apply, hyperbolicPolylogSum_apply, mul_assoc]
  congr 1
  rw [← (summable_hyperbolicPolylogTerm hl s).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [polylogPathTerm_apply, show -l * ((m : ℝ) + 1 / 2) = -((m : ℝ) + 1 / 2) * l by ring]

/-- For fixed `0 < l` and degeneracy `d : ℂ`, `s ↦ hyperbolicWeightTerm d s l` is entire on `ℂ`,
formalizing the single-geodesic convergence and analyticity of `A(s, γ)`. -/
theorem differentiable_hyperbolicWeightTerm (d : ℂ) {l : ℝ} (hl : 0 < l) :
    Differentiable ℂ (fun s ↦ hyperbolicWeightTerm d s l) := by
  intro s
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (l : ℂ) ^ (2 * z)) s :=
    (differentiableAt_id.const_mul 2).const_cpow (Or.inl hl_ne)
  have hsum : DifferentiableAt ℂ (fun z : ℂ ↦ hyperbolicPolylogSum z l) s :=
    (differentiable_hyperbolicPolylogSum hl) s
  have h12 : DifferentiableAt ℂ (fun z : ℂ ↦ d * (l : ℂ) ^ (2 * z)) s :=
    (differentiableAt_const d).mul hpow
  have h123 : DifferentiableAt ℂ (fun z : ℂ ↦ d * (l : ℂ) ^ (2 * z) * hyperbolicPolylogSum z l) s :=
    h12.mul hsum
  exact h123.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hyperbolicWeightTerm_apply d z l)

/-- On a single geodesic (`α = Unit`, multiplicity `1`), `totalHyperbolicZetaFormal` reduces to
`hyperbolicZetaPolylog`. -/
theorem totalHyperbolicZetaFormal_unit (s : ℂ) (l : ℝ) :
    totalHyperbolicZetaFormal (fun _ : Unit ↦ (1 : ℂ)) (fun _ : Unit ↦ l) s =
      hyperbolicZetaPolylog s l := by
  rw [totalHyperbolicZetaFormal_apply, hyperbolicZetaPolylog_apply, tsum_fintype,
    Fintype.sum_unique, hyperbolicWeightTerm_apply, one_mul]
  ring

/-- Exact Casimir-point (`s = -1 / 2`) evaluation of the hyperbolic zeta prefactor:
`Γ(1) / (2^(-1) √π Γ(-1/2)) = -(1 / π)`. -/
theorem hyperbolicZetaPrefactor_neg_half :
    Complex.Gamma (1 / 2 - (-1 / 2 : ℂ)) /
        ((2 : ℂ) ^ (2 * (-1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-1 / 2 : ℂ)) =
      -(1 / (Real.pi : ℂ)) := by
  have h1 : (1 / 2 : ℂ) - (-1 / 2 : ℂ) = 1 := by norm_num
  have h2 : (2 : ℂ) * (-1 / 2 : ℂ) = -1 := by norm_num
  have hgamma_half : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hgamma_neg_half : Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt Real.pi : ℂ) := by
    have hrec := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num, hgamma_half] at hrec
    calc
      Complex.Gamma (-1 / 2 : ℂ) = (-2 : ℂ) * ((-1 / 2 : ℂ) * Complex.Gamma (-1 / 2 : ℂ)) := by
        ring
      _ = (-2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by rw [← hrec]
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [h1, Complex.Gamma_one, h2, Complex.cpow_neg_one, hgamma_neg_half]
  calc
    (1 : ℂ) / ((2 : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ) * (-2 * (Real.sqrt Real.pi : ℂ)))
        = 1 / -(((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (2⁻¹ * 2)) := by ring
    _ = 1 / -(Real.pi : ℂ) := by rw [hsqrt_sq, inv_mul_cancel₀ (by norm_num), mul_one]
    _ = -(1 / (Real.pi : ℂ)) := by ring

/-- Casimir-point (`s = -1 / 2`) specialization of `totalHyperbolicZetaFormal`. -/
theorem totalHyperbolicZetaFormal_neg_half {α : Type*} (d : α → ℂ) (l : α → ℝ) :
    totalHyperbolicZetaFormal d l (-1 / 2) =
      -(1 / (Real.pi : ℂ)) * ∑' γ : α, hyperbolicWeightTerm (d γ) (-1 / 2) (l γ) := by
  rw [totalHyperbolicZetaFormal_apply, hyperbolicZetaPrefactor_neg_half]

/-- **Intended-domain instantiation on the explicit genus-`2` hyperbolic surface group**:
demonstrates joint satisfiability of the Mellin transform formula, `csch`-to-polylog resummation,
regularity at `s = -1 / 2`, positive half-integer poles of `completedHyperbolicZeta`, and the
Casimir prefactor `-(1 / π)` on a genuine primitive closed geodesic `P` of `Γ₂ \ ℍ`. -/
theorem genusTwoSurface_hyperbolicZeta_nonvacuity :
    let Γ₂ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    ∃ P : PrimitiveGeodesic Γ₂,
      0 < P.length ∧
      mellin (fun t ↦ (hyperbolicHeatKernelGeodesic t P.length : ℂ)) (-1 / 2) =
        completedHyperbolicZeta (-1 / 2) P.length ∧
      hyperbolicZetaCsch (-1 / 2) P.length = hyperbolicZetaPolylog (-1 / 2) P.length ∧
      DifferentiableAt ℂ (fun z ↦ hyperbolicZetaCsch z P.length) (-1 / 2) ∧
      (∀ k : ℕ, ¬ ContinuousAt (fun z ↦ completedHyperbolicZeta z P.length) ((k : ℂ) + 1 / 2)) ∧
      totalHyperbolicZetaFormal (fun _ : Unit ↦ (1 : ℂ)) (fun _ : Unit ↦ P.length) (-1 / 2) =
        -(1 / (Real.pi : ℂ)) * hyperbolicWeightTerm 1 (-1 / 2) P.length := by
  let Γ₂ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
  obtain ⟨P⟩ := PrimitiveGeodesic.nonempty (Γ := Γ₂)
  have hP : 0 < P.length := P.length_pos
  have hre : (-1 / 2 : ℂ).re < 1 / 2 := by norm_num
  refine ⟨P, hP, mellin_hyperbolicHeatKernelGeodesic hP hre,
    hyperbolicZetaCsch_eq_hyperbolicZetaPolylog (-1 / 2) hP,
    differentiableAt_hyperbolicZetaCsch_of_re_lt_half hP hre,
    fun k ↦ not_continuousAt_completedHyperbolicZeta_half_add_nat hP k, ?_⟩
  rw [totalHyperbolicZetaFormal_neg_half, tsum_fintype, Fintype.sum_unique]

end Papers.arxiv_2402_04107

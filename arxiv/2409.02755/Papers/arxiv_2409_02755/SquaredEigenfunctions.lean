module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02755.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared-Eigenfunction Relation and Lax-to-Stability Bridge for Standing Waves

Symmetries of $P(\lambda)$, Lax gauge separation, $4\Omega^2 + P(\lambda) = 0$, stationary
zero-curvature $\widetilde{M}' = [L, \widetilde{M}]$, linearized MTM normal modes, the Kaup–Lakoba
map ($\Lambda = 2\Omega$), and spectral instability when $P(\lambda) \notin [0, \infty)$.

## Main declarations
- `characteristicP_neg`, `characteristicP_inv`, `characteristicP_conj`,
  `characteristicP_root_symmetries`: symmetries of $P(\lambda)$ and its roots.
- `IsSeparatedLaxEigenpair`, `gaugeSeparatedSpinor`, `IsSpacetimeLaxSolution`,
  `laxPair_gaugeSeparation_iff`, `isSeparatedLaxEigenpair_neg`, `isSeparatedLaxEigenpair_conj`,
  `isSeparatedLaxEigenpair_inv`: Lax gauge separation and discrete symmetries.
- `det_sub_laxMatrixMTilde_eq_characteristicPRaw`, `det_sub_laxMatrixMTilde_eq_characteristicP`,
  `laxMatrixMTilde_sq`, `exists_eigenvector_laxMatrixMTilde_iff`,
  `characteristic_eq_of_isSeparatedLaxEigenpair`, `deriv_laxMatrixMTilde_eq_commutator`,
  `exists_bounded_separatedLaxEigenpair_of_isInLaxSpectrum`: characteristic equation & commutator.
- `IsTimeDependentLinearizedMTM`, `isTimeDependentLinearizedMTM_normalMode_iff`, `squaredEigenU1`,
  `squaredEigenU2`, `squaredEigenV1`, `squaredEigenV2`, `squaredEigenfunction_eigenvalue_sq`,
  `squaredEigenfunction_isLinearizedMTMSolution`, `squaredEigenfunction_isBoundedPerturbation`,
  `squaredEigenfunction_nontrivial`, `isSpectrallyUnstable_of_isInLaxSpectrum`: Kaup–Lakoba bridge.

## Source correspondence
- `arXiv:2409.02755v1`, Section 1 eq. `(polynomial-P)` triple symmetry; Section 3 (`sec_modu`):
  eqs. `(trans_1)`, `(eig_1)`, Proposition `pro_omega_1` / eq. `(omega_1)`,
  eqs. `(line_10)`–`(line_11)`, Proposition `prop-squared` / eq. `(Lambda-Omega)`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2409_02755
open Complex

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') x := by
  simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf
private lemma hasDerivAt_normSq_coe {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (Complex.normSq (f s) : ℂ))
      (f' * starRingEnd ℂ (f x) + f x * starRingEnd ℂ f') x := by
  have hmul : HasDerivAt (fun s ↦ f s * starRingEnd ℂ (f s)) _ x := hf.mul (hasDerivAt_conj hf)
  simpa only [Complex.mul_conj] using hmul
private lemma hasDerivAt_sq_fn {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (f' * f x + f x * f') x := by
  have hmul : HasDerivAt (fun s ↦ f s * f s) _ x := hf.mul hf; simpa only [sq] using hmul
private lemma hasDerivAt_cexp_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm] using (by simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c :
    HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t).cexp
private lemma standingWaveODE_deriv_U {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    deriv U x = I * ((omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x) := by
  obtain ⟨_, _, heqU, _⟩ := (isStandingWaveODE_def omega U V).mp hode x
  calc deriv U x = deriv U x + I * (I * deriv U x + (omega : ℂ) * U x + V x +
        (Complex.normSq (V x) : ℂ) * U x) := by rw [heqU, mul_zero, add_zero]
    _ = _ := by ring_nf; rw [Complex.I_sq]; ring
private lemma standingWaveODE_deriv_V {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    deriv V x = -I * ((omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x) := by
  obtain ⟨_, _, _, heqV⟩ := (isStandingWaveODE_def omega U V).mp hode x
  calc deriv V x = deriv V x - I * (-I * deriv V x + (omega : ℂ) * V x + U x +
        (Complex.normSq (U x) : ℂ) * V x) := by rw [heqV, mul_zero, sub_zero]
    _ = _ := by ring_nf; rw [Complex.I_sq]; ring
private lemma normSq_standingWaveField (omega : ℝ) (U : ℝ → ℂ) (x t : ℝ) :
    Complex.normSq (standingWaveField omega U x t) = Complex.normSq (U x) := by
  rw [standingWaveField_apply, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
    show -I * (omega : ℂ) * (t : ℂ) = (((-omega * t : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]; norm_num
private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set r := ‖z‖; set a := z.re; set b := z.im
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have habs := abs_le.mp (Complex.abs_re_le_norm z)
  have hra_add : 0 ≤ (r + a) / 2 := by linarith
  have hra_sub : 0 ≤ (r - a) / 2 := by linarith
  set u := Real.sqrt ((r + a) / 2)
  set v := if 0 ≤ b then Real.sqrt ((r - a) / 2) else -Real.sqrt ((r - a) / 2)
  have hu2 : u ^ 2 = (r + a) / 2 := Real.sq_sqrt hra_add
  have hv2 : v ^ 2 = (r - a) / 2 := by
    dsimp [v]; split_ifs
    · exact Real.sq_sqrt hra_sub
    · rw [neg_sq]; exact Real.sq_sqrt hra_sub
  have huv_prod : Real.sqrt ((r + a) / 2) * Real.sqrt ((r - a) / 2) = |b| / 2 := by
    rw [← Real.sqrt_mul hra_add, show (r + a) / 2 * ((r - a) / 2) = (b / 2) ^ 2 by
      rw [show (r + a) / 2 * ((r - a) / 2) = (r ^ 2 - a ^ 2) / 4 by ring, hr2]; ring,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2uv : 2 * u * v = b := by
    dsimp [u, v]; split_ifs with hb
    · rw [mul_assoc, huv_prod, abs_of_nonneg hb]; ring
    · push Not at hb; rw [mul_neg, mul_assoc, huv_prod, abs_of_neg hb]; ring
  refine ⟨(u : ℂ) + I * (v : ℂ), Complex.ext ?_ ?_⟩ <;>
    simp only [sq, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  · nlinarith [hu2, hv2]
  · linarith [h2uv]

/-! ### 1. Triple Reflection Symmetry of `characteristicP` -/
/-- Evenness of `P(\lambda)` under negation `\lambda \mapsto -\lambda`. -/
theorem characteristicP_neg (omega b : ℝ) (lam : ℂ) :
    characteristicP omega b (-lam) = characteristicP omega b lam := by simp [characteristicP_def]
/-- Invariance of `P(\lambda)` under multiplicative inversion `\lambda \mapsto \lambda^{-1}`. -/
theorem characteristicP_inv (omega b : ℝ) (lam : ℂ) :
    characteristicP omega b lam⁻¹ = characteristicP omega b lam := by
  simp only [characteristicP_def, one_div, inv_pow, inv_inv]; ring
/-- Conjugation equivariance `P(\bar{\lambda}) = \overline{P(\lambda)}` for real `\omega, b`. -/
theorem characteristicP_conj (omega b : ℝ) (lam : ℂ) :
    characteristicP omega b (starRingEnd ℂ lam) = starRingEnd ℂ (characteristicP omega b lam) := by
  simp only [characteristicP_def, map_sub, map_mul, map_div₀, map_one, map_ofNat, map_pow,
    map_add, Complex.conj_ofReal]
/-- Triple reflection symmetry of roots of `P(\lambda)` under negation, inversion, conjugation. -/
theorem characteristicP_root_symmetries {omega b : ℝ} {lam : ℂ}
    (h : characteristicP omega b lam = 0) : characteristicP omega b (-lam) = 0 ∧
    characteristicP omega b lam⁻¹ = 0 ∧ characteristicP omega b (starRingEnd ℂ lam) = 0 ∧
    characteristicP omega b (-starRingEnd ℂ lam) = 0 ∧
    characteristicP omega b (starRingEnd ℂ lam)⁻¹ = 0 := by
  have hc := characteristicP_conj omega b lam; rw [h, map_zero] at hc
  exact ⟨by rw [characteristicP_neg, h], by rw [characteristicP_inv, h], hc,
    by rw [characteristicP_neg, hc], by rw [characteristicP_inv, hc]⟩

/-! ### 2. Gauge Separation of Variables in the Lax Pair -/
/-- Separated eigenpair `(p, q)` solving `\Psi' = L\Psi` and `\widetilde{M}\Psi = \Omega\Psi`. -/
def IsSeparatedLaxEigenpair (omega : ℝ) (U V : ℝ → ℂ) (lam Omega : ℂ) (p q : ℝ → ℂ) : Prop :=
  IsLaxSpectralSolution U V lam p q ∧ ∀ x : ℝ,
    laxMatrixMTilde omega (U x) (V x) lam 0 0 * p x +
      laxMatrixMTilde omega (U x) (V x) lam 0 1 * q x = Omega * p x ∧
    laxMatrixMTilde omega (U x) (V x) lam 1 0 * p x +
      laxMatrixMTilde omega (U x) (V x) lam 1 1 * q x = Omega * q x
/-- Definitional characterization of `IsSeparatedLaxEigenpair`. -/
theorem isSeparatedLaxEigenpair_def (omega : ℝ) (U V : ℝ → ℂ) (lam Omega : ℂ) (p q : ℝ → ℂ) :
    IsSeparatedLaxEigenpair omega U V lam Omega p q ↔ IsLaxSpectralSolution U V lam p q ∧ ∀ x : ℝ,
      laxMatrixMTilde omega (U x) (V x) lam 0 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 0 1 * q x = Omega * p x ∧
      laxMatrixMTilde omega (U x) (V x) lam 1 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 1 1 * q x = Omega * q x := Iff.rfl
/-- Gauge-separated spinor `\psi(x, t) = e^{\frac{i}{2}\omega t\sigma_3 + \Omega t}\Psi(x)`. -/
def gaugeSeparatedSpinor (omega : ℝ) (Omega : ℂ) (p q : ℝ → ℂ) (x t : ℝ) : ℂ × ℂ :=
  (Complex.exp ((I / 2 * (omega : ℂ) + Omega) * (t : ℂ)) * p x,
   Complex.exp ((-I / 2 * (omega : ℂ) + Omega) * (t : ℂ)) * q x)
/-- First component of `gaugeSeparatedSpinor`. -/
@[simp] theorem gaugeSeparatedSpinor_fst (omega : ℝ) (Omega : ℂ) (p q : ℝ → ℂ) (x t : ℝ) :
    (gaugeSeparatedSpinor omega Omega p q x t).1 =
      Complex.exp ((I / 2 * (omega : ℂ) + Omega) * (t : ℂ)) * p x := rfl
/-- Second component of `gaugeSeparatedSpinor`. -/
@[simp] theorem gaugeSeparatedSpinor_snd (omega : ℝ) (Omega : ℂ) (p q : ℝ → ℂ) (x t : ℝ) :
    (gaugeSeparatedSpinor omega Omega p q x t).2 =
      Complex.exp ((-I / 2 * (omega : ℂ) + Omega) * (t : ℂ)) * q x := rfl
/-- Spacetime Lax solution `(\psi_1, \psi_2)` satisfying `\psi_x = L\psi` and `\psi_t = M\psi`. -/
def IsSpacetimeLaxSolution (u v : ℝ → ℝ → ℂ) (lam : ℂ) (psi1 psi2 : ℝ → ℝ → ℂ) : Prop := ∀ x t : ℝ,
  DifferentiableAt ℝ (fun x' ↦ psi1 x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ psi1 x t') t ∧
  DifferentiableAt ℝ (fun x' ↦ psi2 x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ psi2 x t') t ∧
  deriv (fun x' ↦ psi1 x' t) x = laxMatrixL (u x t) (v x t) lam 0 0 * psi1 x t +
    laxMatrixL (u x t) (v x t) lam 0 1 * psi2 x t ∧
  deriv (fun x' ↦ psi2 x' t) x = laxMatrixL (u x t) (v x t) lam 1 0 * psi1 x t +
    laxMatrixL (u x t) (v x t) lam 1 1 * psi2 x t ∧
  deriv (fun t' ↦ psi1 x t') t = laxMatrixM (u x t) (v x t) lam 0 0 * psi1 x t +
    laxMatrixM (u x t) (v x t) lam 0 1 * psi2 x t ∧
  deriv (fun t' ↦ psi2 x t') t = laxMatrixM (u x t) (v x t) lam 1 0 * psi1 x t +
    laxMatrixM (u x t) (v x t) lam 1 1 * psi2 x t
/-- Definitional characterization of `IsSpacetimeLaxSolution`. -/
theorem isSpacetimeLaxSolution_def (u v : ℝ → ℝ → ℂ) (lam : ℂ) (psi1 psi2 : ℝ → ℝ → ℂ) :
    IsSpacetimeLaxSolution u v lam psi1 psi2 ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun x' ↦ psi1 x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ psi1 x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ psi2 x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ psi2 x t') t ∧
      deriv (fun x' ↦ psi1 x' t) x = laxMatrixL (u x t) (v x t) lam 0 0 * psi1 x t +
        laxMatrixL (u x t) (v x t) lam 0 1 * psi2 x t ∧
      deriv (fun x' ↦ psi2 x' t) x = laxMatrixL (u x t) (v x t) lam 1 0 * psi1 x t +
        laxMatrixL (u x t) (v x t) lam 1 1 * psi2 x t ∧
      deriv (fun t' ↦ psi1 x t') t = laxMatrixM (u x t) (v x t) lam 0 0 * psi1 x t +
        laxMatrixM (u x t) (v x t) lam 0 1 * psi2 x t ∧
      deriv (fun t' ↦ psi2 x t') t = laxMatrixM (u x t) (v x t) lam 1 0 * psi1 x t +
        laxMatrixM (u x t) (v x t) lam 1 1 * psi2 x t := Iff.rfl
/-- Equivalence between gauge-separated spacetime Lax solutions and separated Lax eigenpairs. -/
theorem laxPair_gaugeSeparation_iff (omega : ℝ) (U V : ℝ → ℂ) (lam Omega : ℂ) (p q : ℝ → ℂ) :
    IsSpacetimeLaxSolution (standingWaveField omega U) (standingWaveField omega V) lam
      (fun x t ↦ (gaugeSeparatedSpinor omega Omega p q x t).1)
      (fun x t ↦ (gaugeSeparatedSpinor omega Omega p q x t).2) ↔
      IsSeparatedLaxEigenpair omega U V lam Omega p q := by
  rw [isSpacetimeLaxSolution_def, isSeparatedLaxEigenpair_def, isLaxSpectralSolution_def]
  have hexp_conj (t : ℝ) : starRingEnd ℂ (Complex.exp (-I * (omega : ℂ) * (t : ℂ))) =
      Complex.exp (I * (omega : ℂ) * (t : ℂ)) := by rw [← Complex.exp_conj]; simp
  constructor
  · intro h; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hdx1, _, hdx2, _, hx1, hx2, _, _⟩ := h x 0
      simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd, ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, standingWaveField_apply, mul_one] at hdx1 hdx2 hx1 hx2
      exact ⟨hdx1, hdx2, hx1, hx2⟩
    · obtain ⟨_, _, _, _, _, _, ht1, ht2⟩ := h x 0
      have hdt (c w : ℂ) : deriv (fun t' : ℝ ↦ Complex.exp (c * (t' : ℂ)) * w) 0 = c * w := by
        simpa using ((hasDerivAt_cexp_linear c 0).mul_const w).deriv
      simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd] at ht1 ht2; rw [hdt] at ht1 ht2
      simp only [standingWaveField_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one,
        laxMatrixM_00, laxMatrixM_01, laxMatrixM_10, laxMatrixM_11] at ht1 ht2
      simp only [laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11]
      exact ⟨by linear_combination -ht1, by linear_combination -ht2⟩
  · rintro ⟨hlax, hM⟩ x t; obtain ⟨hdp, hdq, hp', hq'⟩ := hlax x; obtain ⟨hM1, hM2⟩ := hM x
    set e1 := Complex.exp ((I / 2 * (omega : ℂ) + Omega) * (t : ℂ))
    set e2 := Complex.exp ((-I / 2 * (omega : ℂ) + Omega) * (t : ℂ))
    have hdx1 := hdp.hasDerivAt.const_mul e1; have hdx2 := hdq.hasDerivAt.const_mul e2
    have hdt1 := (hasDerivAt_cexp_linear (I / 2 * (omega : ℂ) + Omega) t).mul_const (p x)
    have hdt2 := (hasDerivAt_cexp_linear (-I / 2 * (omega : ℂ) + Omega) t).mul_const (q x)
    have he1_eq : Complex.exp (I * (omega : ℂ) * (t : ℂ)) * e2 = e1 := by
      dsimp [e1, e2]; rw [← Complex.exp_add]; congr 1; ring
    have he2_eq : Complex.exp (-I * (omega : ℂ) * (t : ℂ)) * e1 = e2 := by
      dsimp [e1, e2]; rw [← Complex.exp_add]; congr 1; ring
    have hnU := normSq_standingWaveField omega U x t
    have hnV := normSq_standingWaveField omega V x t
    refine ⟨hdx1.differentiableAt, hdt1.differentiableAt, hdx2.differentiableAt,
      hdt2.differentiableAt, ?_, ?_, ?_, ?_⟩
    · simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd]; rw [hdx1.deriv, hp']
      simp only [laxMatrixL_00, laxMatrixL_01]; rw [hnU, hnV]
      simp only [standingWaveField_apply, map_mul, hexp_conj]
      linear_combination (-(I * lam / 2) * starRingEnd ℂ (V x) +
        (I / (2 * lam)) * starRingEnd ℂ (U x)) * q x * he1_eq.symm
    · simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd]; rw [hdx2.deriv, hq']
      simp only [laxMatrixL_10, laxMatrixL_11]; rw [hnU, hnV]; simp only [standingWaveField_apply]
      linear_combination (-(I * lam / 2) * V x + (I / (2 * lam)) * U x) * p x * he2_eq.symm
    · simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd, laxMatrixM_00, laxMatrixM_01]
      rw [hdt1.deriv, hnU, hnV]; simp only [standingWaveField_apply, map_mul, hexp_conj]
      simp only [laxMatrixMTilde_00, laxMatrixMTilde_01] at hM1
      linear_combination -e1 * hM1 + (-(I * lam / 2) * starRingEnd ℂ (V x) -
        (I / (2 * lam)) * starRingEnd ℂ (U x)) * q x * he1_eq.symm
    · simp only [gaugeSeparatedSpinor_fst, gaugeSeparatedSpinor_snd, laxMatrixM_10, laxMatrixM_11]
      rw [hdt2.deriv, hnU, hnV]; simp only [standingWaveField_apply]
      simp only [laxMatrixMTilde_10, laxMatrixMTilde_11] at hM2
      linear_combination -e2 * hM2 + (-(I * lam / 2) * V x -
        (I / (2 * lam)) * U x) * p x * he2_eq.symm
/-- Negation symmetry: `(p, q)` at `(\lambda, \Omega)` maps to `(p, -q)` at `(-\lambda, \Omega)`. -/
theorem isSeparatedLaxEigenpair_neg {omega : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ} {p q : ℝ → ℂ}
    (h : IsSeparatedLaxEigenpair omega U V lam Omega p q) :
    IsSeparatedLaxEigenpair omega U V (-lam) Omega p (-q) := by
  rcases h with ⟨hlax, hM⟩; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hp, hq, hdp, hdq⟩ := hlax x
    exact ⟨hp, hq.neg, by rw [hdp]; simp only [laxMatrixL_00, laxMatrixL_01, Pi.neg_apply]; ring,
      by rw [hq.hasDerivAt.neg.deriv, hdq];
         simp only [laxMatrixL_10, laxMatrixL_11, Pi.neg_apply]; ring⟩
  · obtain ⟨hM1, hM2⟩ := hM x
    simp only [laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11,
      Pi.neg_apply] at hM1 hM2 ⊢
    exact ⟨by linear_combination hM1, by linear_combination -hM2⟩
/-- Conjugation symmetry to `(\bar{q}, -\bar{p})` at parameters `(\bar{\lambda}, \bar{\Omega})`. -/
theorem isSeparatedLaxEigenpair_conj {omega : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ} {p q : ℝ → ℂ}
    (h : IsSeparatedLaxEigenpair omega U V lam Omega p q) :
    IsSeparatedLaxEigenpair omega U V (starRingEnd ℂ lam) (starRingEnd ℂ Omega)
      (starRingEnd ℂ ∘ q) (-(starRingEnd ℂ ∘ p)) := by
  rcases h with ⟨hlax, hM⟩; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hp, hq, hdp, hdq⟩ := hlax x
    have hdq' : HasDerivAt (starRingEnd ℂ ∘ q) _ x := hasDerivAt_conj hq.hasDerivAt
    have hdp' : HasDerivAt (-(starRingEnd ℂ ∘ p)) _ x := (hasDerivAt_conj hp.hasDerivAt).neg
    have hc1 := congrArg (starRingEnd ℂ) hdq; have hc2 := congrArg (starRingEnd ℂ) hdp
    refine ⟨hdq'.differentiableAt, hdp'.differentiableAt, ?_, ?_⟩
    · rw [hdq'.deriv]; simp only [map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, map_one,
        map_ofNat, Complex.conj_I, laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
        Function.comp_apply, Pi.neg_apply, Complex.conj_ofReal] at hc1 ⊢; linear_combination hc1
    · rw [hdp'.deriv]; simp only [map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, map_one,
        map_ofNat, Complex.conj_I, starRingEnd_self_apply, laxMatrixL_00, laxMatrixL_01,
        laxMatrixL_10, laxMatrixL_11, Function.comp_apply, Pi.neg_apply,
        Complex.conj_ofReal] at hc2 ⊢; linear_combination -hc2
  · obtain ⟨hM1, hM2⟩ := hM x
    have hc1 := congrArg (starRingEnd ℂ) hM1; have hc2 := congrArg (starRingEnd ℂ) hM2
    simp only [map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, map_one, map_ofNat,
      Complex.conj_I, starRingEnd_self_apply, laxMatrixMTilde_00, laxMatrixMTilde_01,
      laxMatrixMTilde_10, laxMatrixMTilde_11, Function.comp_apply, Pi.neg_apply,
      Complex.conj_ofReal] at hc1 hc2 ⊢
    exact ⟨by linear_combination hc2, by linear_combination -hc1⟩
private lemma isSeparatedLaxEigenpair_inv_phase {omega : ℝ} {U V : ℝ → ℂ} {alpha lam Omega : ℂ}
    {p q : ℝ → ℂ} (halpha : alpha * starRingEnd ℂ alpha = 1)
    (hV : ∀ x, V x = alpha * starRingEnd ℂ (U x)) (hlam : lam ≠ 0)
    (h : IsSeparatedLaxEigenpair omega U V lam Omega p q) :
    IsSeparatedLaxEigenpair omega U V lam⁻¹ (-Omega) q (fun x ↦ -alpha * p x) := by
  have ha_ne : alpha ≠ 0 := left_ne_zero_of_mul_eq_one halpha
  have hbar : starRingEnd ℂ alpha = alpha⁻¹ := eq_inv_of_mul_eq_one_right halpha
  have hnorm (x : ℝ) : Complex.normSq (V x) = Complex.normSq (U x) := by
    have hc := congrArg Complex.re halpha; rw [Complex.mul_conj, Complex.ofReal_re, one_re] at hc
    rw [hV x, map_mul, hc, one_mul, Complex.normSq_conj]
  rcases h with ⟨hlax, hM⟩; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hp, hq, hdp, hdq⟩ := hlax x; have hdp_a := hp.hasDerivAt.const_mul (-alpha)
    refine ⟨hq, hdp_a.differentiableAt, ?_, ?_⟩
    · rw [hdq]; simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11]; rw [hnorm x]
      simp only [hV x, map_mul, starRingEnd_self_apply, hbar]; field_simp [hlam, ha_ne]; ring
    · rw [hdp_a.deriv, hdp]; simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11]
      rw [hnorm x]; simp only [hV x, map_mul, starRingEnd_self_apply, hbar]
      field_simp [hlam, ha_ne]; ring
  · obtain ⟨hM1, hM2⟩ := hM x; refine ⟨?_, ?_⟩
    · have hsum : (laxMatrixMTilde omega (U x) (V x) lam⁻¹ 0 0 * q x +
          laxMatrixMTilde omega (U x) (V x) lam⁻¹ 0 1 * (-alpha * p x)) +
          (laxMatrixMTilde omega (U x) (V x) lam 1 0 * p x +
          laxMatrixMTilde omega (U x) (V x) lam 1 1 * q x) = 0 := by
        simp only [laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11]
        rw [hnorm x]; simp only [hV x, map_mul, starRingEnd_self_apply, hbar]
        field_simp [hlam, ha_ne]; ring
      linear_combination hsum - hM2
    · have hsum : (laxMatrixMTilde omega (U x) (V x) lam⁻¹ 1 0 * q x +
          laxMatrixMTilde omega (U x) (V x) lam⁻¹ 1 1 * (-alpha * p x)) -
          alpha * (laxMatrixMTilde omega (U x) (V x) lam 0 0 * p x +
          laxMatrixMTilde omega (U x) (V x) lam 0 1 * q x) = 0 := by
        simp only [laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11]
        rw [hnorm x]; simp only [hV x, map_mul, starRingEnd_self_apply, hbar]
        field_simp [hlam, ha_ne]; ring
      linear_combination hsum + alpha * hM1
/-- Inversion symmetry (`V = \bar{U}`, `\lambda \neq 0`): `(q, -p)` at `\lambda^{-1}, -\Omega`. -/
theorem isSeparatedLaxEigenpair_inv {omega : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ} {p q : ℝ → ℂ}
    (hV : V = starRingEnd ℂ ∘ U) (hlam : lam ≠ 0)
    (h : IsSeparatedLaxEigenpair omega U V lam Omega p q) :
    IsSeparatedLaxEigenpair omega U V lam⁻¹ (-Omega) q (-p) := by
  simpa [Pi.neg_def] using isSeparatedLaxEigenpair_inv_phase (alpha := 1) (by simp)
    (fun x ↦ by simpa [Function.comp_apply] using congrFun hV x) hlam h

/-! ### 3. Characteristic Equation for `\Omega` and Stationary Zero-Curvature -/
/-- Unreduced determinant identity `4\det(\Omega I_2 - \widetilde{M}) = 4\Omega^2 + P_{U,V}`. -/
theorem det_sub_laxMatrixMTilde_eq_characteristicPRaw (omega : ℝ) (U V : ℂ) {lam : ℂ}
    (hlam : lam ≠ 0) (Omega : ℂ) :
    4 * Matrix.det (Omega • (1 : Matrix (Fin 2) (Fin 2) ℂ) - laxMatrixMTilde omega U V lam) =
      4 * Omega ^ 2 + characteristicPRaw omega U V lam := by
  rw [Matrix.det_fin_two, characteristicPRaw_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one,
    mul_zero, zero_sub, laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10,
    laxMatrixMTilde_11]; field_simp [hlam]; ring_nf; rw [Complex.I_sq]; ring
/-- Determinant `4\det(\Omega I_2 - \widetilde{M}) = 4\Omega^2 + P(\lambda)` for `H = b, F = 0`. -/
theorem det_sub_laxMatrixMTilde_eq_characteristicP {omega b : ℝ} {U V lam : ℂ} (hlam : lam ≠ 0)
    (hH : spatialHamiltonian omega U V = b) (hF : spatialMomentum U V = 0) (Omega : ℂ) :
    4 * Matrix.det (Omega • (1 : Matrix (Fin 2) (Fin 2) ℂ) - laxMatrixMTilde omega U V lam) =
      4 * Omega ^ 2 + characteristicP omega b lam := by
  rw [det_sub_laxMatrixMTilde_eq_characteristicPRaw omega U V hlam Omega,
    characteristicPRaw_eq_characteristicP hlam hH hF]
/-- Square `\widetilde{M}^2 = -\frac{1}{4}P(\lambda)I_2` for `H = b, F = 0, \lambda \neq 0`. -/
theorem laxMatrixMTilde_sq {omega b : ℝ} {U V lam : ℂ}
    (hlam : lam ≠ 0) (hH : spatialHamiltonian omega U V = b) (hF : spatialMomentum U V = 0) :
    laxMatrixMTilde omega U V lam * laxMatrixMTilde omega U V lam =
      (-(1 / 4 : ℂ) * characteristicP omega b lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← characteristicPRaw_eq_characteristicP hlam hH hF, characteristicPRaw_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, laxMatrixMTilde_00,
      laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11]
  · field_simp [hlam]; ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · field_simp [hlam]; ring_nf; rw [Complex.I_sq]; ring
private lemma exists_nonzero_ker_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ pq : ℂ × ℂ, (pq.1 ≠ 0 ∨ pq.2 ≠ 0) ∧
      A 0 0 * pq.1 + A 0 1 * pq.2 = 0 ∧ A 1 0 * pq.1 + A 1 1 * pq.2 = 0) ↔ Matrix.det A = 0 := by
  rw [Matrix.det_fin_two]; constructor
  · rintro ⟨⟨p, q⟩, hpq, h0, h1⟩; rcases hpq with hp | hq
    · exact (mul_eq_zero.mp (by linear_combination A 1 1 * h0 - A 0 1 * h1 :
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * p = 0)).resolve_right hp
    · exact (mul_eq_zero.mp (by linear_combination A 0 0 * h1 - A 1 0 * h0 :
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * q = 0)).resolve_right hq
  · intro hdet; by_cases h01 : A 0 1 ≠ 0
    · exact ⟨(A 0 1, -A 0 0), Or.inl h01, by ring, by linear_combination -hdet⟩
    · push Not at h01
      rcases mul_eq_zero.mp (by linear_combination hdet + A 1 0 * h01 : A 0 0 * A 1 1 = 0)
        with h00 | h11
      · by_cases h10 : A 1 0 ≠ 0
        · exact ⟨(-A 1 1, A 1 0), Or.inr h10, by simp [h00, h01], by ring⟩
        · push Not at h10; exact ⟨(1, 0), Or.inl one_ne_zero, by simp [h00, h01], by simp [h10]⟩
      · exact ⟨(0, 1), Or.inr one_ne_zero, by simp [h01], by simp [h11]⟩
/-- Nonzero `\Omega`-eigenvector of `\widetilde{M}` exists iff `4\Omega^2 + P(\lambda) = 0`. -/
theorem exists_eigenvector_laxMatrixMTilde_iff {omega b : ℝ} {U V lam : ℂ} (hlam : lam ≠ 0)
    (hH : spatialHamiltonian omega U V = b) (hF : spatialMomentum U V = 0) (Omega : ℂ) :
    (∃ pq : ℂ × ℂ, (pq.1 ≠ 0 ∨ pq.2 ≠ 0) ∧
      laxMatrixMTilde omega U V lam 0 0 * pq.1 +
        laxMatrixMTilde omega U V lam 0 1 * pq.2 = Omega * pq.1 ∧
      laxMatrixMTilde omega U V lam 1 0 * pq.1 +
        laxMatrixMTilde omega U V lam 1 1 * pq.2 = Omega * pq.2) ↔
      4 * Omega ^ 2 + characteristicP omega b lam = 0 := by
  let A := Omega • (1 : Matrix (Fin 2) (Fin 2) ℂ) - laxMatrixMTilde omega U V lam
  refine (exists_congr fun pq ↦ and_congr_right fun _ ↦ ?_).trans ((exists_nonzero_ker_fin_two_iff
    A).trans ?_)
  · simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one,
      mul_zero, zero_sub]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2⟩⟩
  · rw [← det_sub_laxMatrixMTilde_eq_characteristicP hlam hH hF Omega]
    exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num)⟩
/-- Characteristic equation `4\Omega^2 + P(\lambda) = 0` for nontrivial separated eigenpairs. -/
theorem characteristic_eq_of_isSeparatedLaxEigenpair {omega b : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ}
    {p q : ℝ → ℂ} (hlam : lam ≠ 0) (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0)
    (heig : IsSeparatedLaxEigenpair omega U V lam Omega p q) (hne : ∃ x0, p x0 ≠ 0 ∨ q x0 ≠ 0) :
    4 * Omega ^ 2 + characteristicP omega b lam = 0 := by
  rcases hne with ⟨x0, hx0⟩
  exact (exists_eigenvector_laxMatrixMTilde_iff hlam (hH x0) (hF x0) Omega).mp
    ⟨(p x0, q x0), hx0, (heig.2 x0).1, (heig.2 x0).2⟩
private lemma hasDerivAt_laxMatrixMTilde_of_standingWaveODE {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) {lam : ℂ} (hlam : lam ≠ 0) (x : ℝ) (i j : Fin 2) :
    HasDerivAt (fun x' ↦ laxMatrixMTilde omega (U x') (V x') lam i j)
      ((laxMatrixL (U x) (V x) lam * laxMatrixMTilde omega (U x) (V x) lam -
        laxMatrixMTilde omega (U x) (V x) lam * laxMatrixL (U x) (V x) lam) i j) x := by
  obtain ⟨hU, hV, _, _⟩ := (isStandingWaveODE_def omega U V).mp hode x
  have hdU := standingWaveODE_deriv_U hode x; have hdV := standingWaveODE_deriv_V hode x
  have hUc := hasDerivAt_conj hU.hasDerivAt; have hVc := hasDerivAt_conj hV.hasDerivAt
  have hUn := hasDerivAt_normSq_coe hU.hasDerivAt; have hVn := hasDerivAt_normSq_coe hV.hasDerivAt
  have hUVn := (Complex.mul_conj (U x)).symm; have hVVn := (Complex.mul_conj (V x)).symm
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · refine (by simp only [laxMatrixMTilde_00]; exact (((hasDerivAt_const x
        (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ))).sub (hUn.add hVn)).const_mul (I / 4)) :
        HasDerivAt _ _ x).congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, laxMatrixL_00,
      laxMatrixL_01, laxMatrixL_10, laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10,
      hdU, hdV, map_mul, map_add, map_neg, starRingEnd_self_apply, Complex.conj_I,
      Complex.conj_ofReal, hUVn, hVVn]; field_simp [hlam]; ring
  · refine (by simp only [laxMatrixMTilde_01]; exact ((hVc.const_mul (-(I * lam / 2))).sub
        (hUc.const_mul (I / (2 * lam)))) : HasDerivAt _ _ x).congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, laxMatrixL_00,
      laxMatrixL_01, laxMatrixL_11, laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_11,
      hdU, hdV, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hlam]; ring
  · refine (by simp only [laxMatrixMTilde_10]; exact ((hV.hasDerivAt.const_mul
        (-(I * lam / 2))).sub (hU.hasDerivAt.const_mul (I / (2 * lam)))) :
        HasDerivAt _ _ x).congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, laxMatrixL_00,
      laxMatrixL_10, laxMatrixL_11, laxMatrixMTilde_00, laxMatrixMTilde_10, laxMatrixMTilde_11,
      hdU, hdV]; field_simp [hlam]; ring
  · refine (by simp only [laxMatrixMTilde_11]; exact (((hasDerivAt_const x
        (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ))).sub (hUn.add hVn)).const_mul (-(I / 4))) :
        HasDerivAt _ _ x).congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, laxMatrixL_01,
      laxMatrixL_10, laxMatrixL_11, laxMatrixMTilde_01, laxMatrixMTilde_10, laxMatrixMTilde_11,
      hdU, hdV, map_mul, map_add, map_neg, starRingEnd_self_apply, Complex.conj_I,
      Complex.conj_ofReal, hUVn, hVVn]; field_simp [hlam]; ring
/-- Stationary zero-curvature `\widetilde{M}' = [L, \widetilde{M}]` along `IsStandingWaveODE`. -/
theorem deriv_laxMatrixMTilde_eq_commutator {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) {lam : ℂ} (hlam : lam ≠ 0) (x : ℝ) (i j : Fin 2) :
    deriv (fun x' ↦ laxMatrixMTilde omega (U x') (V x') lam i j) x =
      (laxMatrixL (U x) (V x) lam * laxMatrixMTilde omega (U x) (V x) lam -
        laxMatrixMTilde omega (U x) (V x) lam * laxMatrixL (U x) (V x) lam) i j :=
  (hasDerivAt_laxMatrixMTilde_of_standingWaveODE hode hlam x i j).deriv
private lemma isLaxSpectralSolution_apply_laxMatrixMTilde {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) {lam : ℂ} (hlam : lam ≠ 0)
    {p q : ℝ → ℂ} (hlax : IsLaxSpectralSolution U V lam p q) :
    IsLaxSpectralSolution U V lam
      (fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 0 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 0 1 * q x)
      (fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 1 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 1 1 * q x) := by
  intro x; obtain ⟨hp, hq, hdp, hdq⟩ := hlax x
  have hm := hasDerivAt_laxMatrixMTilde_of_standingWaveODE hode hlam x
  have hd1 : HasDerivAt (fun s ↦ laxMatrixMTilde omega (U s) (V s) lam 0 0 * p s +
      laxMatrixMTilde omega (U s) (V s) lam 0 1 * q s) _ x :=
    ((hm 0 0).mul hp.hasDerivAt).add ((hm 0 1).mul hq.hasDerivAt)
  have hd2 : HasDerivAt (fun s ↦ laxMatrixMTilde omega (U s) (V s) lam 1 0 * p s +
      laxMatrixMTilde omega (U s) (V s) lam 1 1 * q s) _ x :=
    ((hm 1 0).mul hp.hasDerivAt).add ((hm 1 1).mul hq.hasDerivAt)
  exact ⟨hd1.differentiableAt, hd2.differentiableAt,
    by rw [hd1.deriv, hdp, hdq];
       simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring,
    by rw [hd2.deriv, hdp, hdq];
       simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring⟩
private lemma isBoundedSpinor_apply_laxMatrixMTilde (omega : ℝ) {U V : ℝ → ℂ}
    (hbUV : IsBoundedSpinor U V) (lam : ℂ) {p q : ℝ → ℂ} (hbpq : IsBoundedSpinor p q) :
    IsBoundedSpinor
      (fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 0 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 0 1 * q x)
      (fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 1 0 * p x +
        laxMatrixMTilde omega (U x) (V x) lam 1 1 * q x) := by
  rcases hbUV with ⟨CU, hCU⟩; rcases hbpq with ⟨Cp, hCp⟩
  set CU0 := max CU 0; set Cp0 := max Cp 0
  set Kd := (1 / 4 : ℝ) * (‖lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ)‖ + 2 * CU0 ^ 2)
  set Ko := (‖lam‖ / 2 + 1 / (2 * ‖lam‖)) * CU0
  refine ⟨(Kd + Ko) * Cp0, fun x ↦ ?_⟩
  have hUx := (hCU x).1.trans (le_max_left CU 0); have hVx := (hCU x).2.trans (le_max_left CU 0)
  have hpx := (hCp x).1.trans (le_max_left Cp 0); have hqx := (hCp x).2.trans (le_max_left Cp 0)
  have hnormSq_le : ‖(Complex.normSq (U x) : ℂ) + (Complex.normSq (V x) : ℂ)‖ ≤ 2 * CU0 ^ 2 := by
    have h1 : Complex.normSq (U x) ≤ CU0 ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hUx 2
    have h2 : Complex.normSq (V x) ≤ CU0 ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hVx 2
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]; linarith
  have hm00 : ‖laxMatrixMTilde omega (U x) (V x) lam 0 0‖ ≤ Kd := by
    rw [laxMatrixMTilde_00, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hsub := norm_sub_le (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ))
      ((Complex.normSq (U x) : ℂ) + (Complex.normSq (V x) : ℂ)); dsimp [Kd]; linarith
  have hm11 : ‖laxMatrixMTilde omega (U x) (V x) lam 1 1‖ ≤ Kd := by
    rwa [show laxMatrixMTilde omega (U x) (V x) lam 1 1 =
      -laxMatrixMTilde omega (U x) (V x) lam 0 0 by
      simp only [laxMatrixMTilde_00, laxMatrixMTilde_11]; ring, norm_neg]
  have hm01 : ‖laxMatrixMTilde omega (U x) (V x) lam 0 1‖ ≤ Ko := by
    rw [laxMatrixMTilde_01]
    calc ‖-(I * lam / 2) * starRingEnd ℂ (V x) - (I / (2 * lam)) * starRingEnd ℂ (U x)‖
        ≤ ‖-(I * lam / 2) * starRingEnd ℂ (V x)‖ + ‖(I / (2 * lam)) * starRingEnd ℂ (U x)‖ :=
          norm_sub_le _ _
      _ = (‖lam‖ / 2) * ‖V x‖ + (1 / (2 * ‖lam‖)) * ‖U x‖ := by simp
      _ ≤ (‖lam‖ / 2) * CU0 + (1 / (2 * ‖lam‖)) * CU0 := by gcongr
      _ = Ko := by dsimp [Ko]; ring
  have hm10 : ‖laxMatrixMTilde omega (U x) (V x) lam 1 0‖ ≤ Ko := by
    rw [laxMatrixMTilde_10]
    calc ‖-(I * lam / 2) * V x - (I / (2 * lam)) * U x‖
        ≤ ‖-(I * lam / 2) * V x‖ + ‖(I / (2 * lam)) * U x‖ := norm_sub_le _ _
      _ = (‖lam‖ / 2) * ‖V x‖ + (1 / (2 * ‖lam‖)) * ‖U x‖ := by simp
      _ ≤ (‖lam‖ / 2) * CU0 + (1 / (2 * ‖lam‖)) * CU0 := by gcongr
      _ = Ko := by dsimp [Ko]; ring
  have hKd : 0 ≤ Kd := (norm_nonneg _).trans hm00; have hKo : 0 ≤ Ko := (norm_nonneg _).trans hm01
  refine ⟨(norm_add_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩ <;> rw [norm_mul, norm_mul]
  · exact (add_le_add (mul_le_mul hm00 hpx (norm_nonneg _) hKd)
      (mul_le_mul hm01 hqx (norm_nonneg _) hKo)).trans_eq (by ring)
  · exact (add_le_add (mul_le_mul hm10 hpx (norm_nonneg _) hKo)
      (mul_le_mul hm11 hqx (norm_nonneg _) hKd)).trans_eq (by ring)
/-- Bounded nontrivial separated Lax eigenpair exists at any `\lambda` in `IsInLaxSpectrum`. -/
theorem exists_bounded_separatedLaxEigenpair_of_isInLaxSpectrum {omega b : ℝ} {U V : ℝ → ℂ}
    {lam : ℂ} (hode : IsStandingWaveODE omega U V) (hbUV : IsBoundedSpinor U V)
    (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0) (hLax : IsInLaxSpectrum U V lam) :
    ∃ (Omega : ℂ) (p q : ℝ → ℂ), 4 * Omega ^ 2 + characteristicP omega b lam = 0 ∧
      IsSeparatedLaxEigenpair omega U V lam Omega p q ∧
      IsBoundedSpinor p q ∧ (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) := by
  rcases hLax with ⟨hlam, p0, q0, hlax0, hb0, x0, hx0⟩
  obtain ⟨Omega, hOmega_sq⟩ := exists_sq_eq_complex (-(1 / 4 : ℂ) * characteristicP omega b lam)
  have hchar : 4 * Omega ^ 2 + characteristicP omega b lam = 0 := by rw [hOmega_sq]; ring
  set p1 : ℝ → ℂ := fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 0 0 * p0 x +
    laxMatrixMTilde omega (U x) (V x) lam 0 1 * q0 x
  set q1 : ℝ → ℂ := fun x ↦ laxMatrixMTilde omega (U x) (V x) lam 1 0 * p0 x +
    laxMatrixMTilde omega (U x) (V x) lam 1 1 * q0 x
  have hlax1 := isLaxSpectralSolution_apply_laxMatrixMTilde hode hlam hlax0
  have hb1 := isBoundedSpinor_apply_laxMatrixMTilde omega hbUV lam hb0
  have hMsq (x : ℝ) : laxMatrixMTilde omega (U x) (V x) lam 0 0 * p1 x +
        laxMatrixMTilde omega (U x) (V x) lam 0 1 * q1 x = Omega ^ 2 * p0 x ∧
      laxMatrixMTilde omega (U x) (V x) lam 1 0 * p1 x +
        laxMatrixMTilde omega (U x) (V x) lam 1 1 * q1 x = Omega ^ 2 * q0 x := by
    have hsq := laxMatrixMTilde_sq hlam (hH x) (hF x); rw [← hOmega_sq] at hsq
    have h00 := congrFun (congrFun hsq 0) 0; have h01 := congrFun (congrFun hsq 0) 1
    have h10 := congrFun (congrFun hsq 1) 0; have h11 := congrFun (congrFun hsq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, smul_eq_mul, mul_one, mul_zero] at h00 h01 h10 h11
    exact ⟨by dsimp [p1, q1]; linear_combination p0 x * h00 + q0 x * h01,
      by dsimp [p1, q1]; linear_combination p0 x * h10 + q0 x * h11⟩
  have hlin (c : ℂ) (hc : c ^ 2 = Omega ^ 2) : IsSeparatedLaxEigenpair omega U V lam c
      (fun x ↦ p1 x + c * p0 x) (fun x ↦ q1 x + c * q0 x) ∧
      IsBoundedSpinor (fun x ↦ p1 x + c * p0 x) (fun x ↦ q1 x + c * q0 x) := by
    refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩
    · obtain ⟨hp0, hq0, hdp0, hdq0⟩ := hlax0 x; obtain ⟨hp1, hq1, hdp1, hdq1⟩ := hlax1 x
      have hdp : HasDerivAt (fun s ↦ p1 s + c * p0 s) _ x :=
        hp1.hasDerivAt.add (hp0.hasDerivAt.const_mul c)
      have hdq : HasDerivAt (fun s ↦ q1 s + c * q0 s) _ x :=
        hq1.hasDerivAt.add (hq0.hasDerivAt.const_mul c)
      exact ⟨hdp.differentiableAt, hdq.differentiableAt,
        by rw [hdp.deriv, hdp1, hdp0]; ring, by rw [hdq.deriv, hdq1, hdq0]; ring⟩
    · obtain ⟨hms1, hms2⟩ := hMsq x; rw [← hc] at hms1 hms2; dsimp [p1, q1]
      exact ⟨by linear_combination hms1, by linear_combination hms2⟩
    · rcases hb0 with ⟨C0, hC0⟩; rcases hb1 with ⟨C1, hC1⟩
      refine ⟨C1 + ‖c‖ * max C0 0, fun x ↦ ⟨(norm_add_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩⟩
      · rw [norm_mul]; exact add_le_add (hC1 x).1
          (mul_le_mul_of_nonneg_left ((hC0 x).1.trans (le_max_left C0 0)) (norm_nonneg c))
      · rw [norm_mul]; exact add_le_add (hC1 x).2
          (mul_le_mul_of_nonneg_left ((hC0 x).2.trans (le_max_left C0 0)) (norm_nonneg c))
  by_cases hOm : Omega = 0
  · subst hOm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hchar hMsq
    by_cases h1ne : ∃ x1 : ℝ, p1 x1 ≠ 0 ∨ q1 x1 ≠ 0
    · exact ⟨0, p1, q1, by simpa using hchar, ⟨hlax1, fun x ↦ by simpa using hMsq x⟩, hb1, h1ne⟩
    · push Not at h1ne; exact ⟨0, p0, q0, by simpa using hchar,
        ⟨hlax0, fun x ↦ ⟨by simpa [p1] using (h1ne x).1, by simpa [q1] using (h1ne x).2⟩⟩,
        hb0, ⟨x0, hx0⟩⟩
  · by_cases hplus : (p1 x0 + Omega * p0 x0 ≠ 0) ∨ (q1 x0 + Omega * q0 x0 ≠ 0)
    · exact ⟨Omega, _, _, hchar, (hlin Omega rfl).1, (hlin Omega rfl).2, ⟨x0, hplus⟩⟩
    · push Not at hplus
      have hminus : (p1 x0 + (-Omega) * p0 x0 ≠ 0) ∨ (q1 x0 + (-Omega) * q0 x0 ≠ 0) :=
        hx0.elim (fun hp0_ne ↦ Or.inl fun h0 ↦ hp0_ne ((mul_eq_zero.mp
          (by linear_combination hplus.1 - h0 : 2 * Omega * p0 x0 = 0)).resolve_left
          (mul_ne_zero two_ne_zero hOm)))
          (fun hq0_ne ↦ Or.inr fun h0 ↦ hq0_ne ((mul_eq_zero.mp
          (by linear_combination hplus.2 - h0 : 2 * Omega * q0 x0 = 0)).resolve_left
          (mul_ne_zero two_ne_zero hOm)))
      exact ⟨-Omega, _, _, by rw [neg_sq]; exact hchar, (hlin (-Omega) (neg_sq Omega)).1,
        (hlin (-Omega) (neg_sq Omega)).2, ⟨x0, hminus⟩⟩

/-! ### 4. Time-Dependent Linearized MTM and Normal-Mode Separation -/
/-- Time-dependent linearized MTM PDE system around `(U, V)` at frequency `\omega`. -/
def IsTimeDependentLinearizedMTM (omega : ℝ) (U V : ℝ → ℂ) (fu fuBar fv fvBar : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, DifferentiableAt ℝ (fun x' ↦ fu x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fu x t') t ∧
  DifferentiableAt ℝ (fun x' ↦ fuBar x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fuBar x t') t ∧
  DifferentiableAt ℝ (fun x' ↦ fv x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fv x t') t ∧
  DifferentiableAt ℝ (fun x' ↦ fvBar x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fvBar x t') t ∧
  I * deriv (fun t' ↦ fu x t') t + I * deriv (fun x' ↦ fu x' t) x + ((omega : ℂ) +
    (normSq (V x) : ℂ)) * fu x t + (1 + U x * starRingEnd ℂ (V x)) * fv x t +
    U x * V x * fvBar x t = 0 ∧
  -I * deriv (fun t' ↦ fuBar x t') t - I * deriv (fun x' ↦ fuBar x' t) x + ((omega : ℂ) +
    (normSq (V x) : ℂ)) * fuBar x t + (1 + starRingEnd ℂ (U x) * V x) * fvBar x t +
    starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * fv x t = 0 ∧
  I * deriv (fun t' ↦ fv x t') t - I * deriv (fun x' ↦ fv x' t) x + ((omega : ℂ) +
    (normSq (U x) : ℂ)) * fv x t + (1 + starRingEnd ℂ (U x) * V x) * fu x t +
    U x * V x * fuBar x t = 0 ∧
  -I * deriv (fun t' ↦ fvBar x t') t + I * deriv (fun x' ↦ fvBar x' t) x + ((omega : ℂ) +
    (normSq (U x) : ℂ)) * fvBar x t + (1 + U x * starRingEnd ℂ (V x)) * fuBar x t +
    starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * fu x t = 0
/-- Definitional characterization of `IsTimeDependentLinearizedMTM`. -/
theorem isTimeDependentLinearizedMTM_def (omega : ℝ) (U V : ℝ → ℂ) (fu fuBar fv fvBar : ℝ → ℝ → ℂ) :
    IsTimeDependentLinearizedMTM omega U V fu fuBar fv fvBar ↔
      ∀ x t : ℝ, DifferentiableAt ℝ (fun x' ↦ fu x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fu x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ fuBar x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fuBar x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ fv x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fv x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ fvBar x' t) x ∧ DifferentiableAt ℝ (fun t' ↦ fvBar x t') t ∧
      I * deriv (fun t' ↦ fu x t') t + I * deriv (fun x' ↦ fu x' t) x + ((omega : ℂ) +
        (normSq (V x) : ℂ)) * fu x t + (1 + U x * starRingEnd ℂ (V x)) * fv x t +
        U x * V x * fvBar x t = 0 ∧
      -I * deriv (fun t' ↦ fuBar x t') t - I * deriv (fun x' ↦ fuBar x' t) x + ((omega : ℂ) +
        (normSq (V x) : ℂ)) * fuBar x t + (1 + starRingEnd ℂ (U x) * V x) * fvBar x t +
        starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * fv x t = 0 ∧
      I * deriv (fun t' ↦ fv x t') t - I * deriv (fun x' ↦ fv x' t) x + ((omega : ℂ) +
        (normSq (U x) : ℂ)) * fv x t + (1 + starRingEnd ℂ (U x) * V x) * fu x t +
        U x * V x * fuBar x t = 0 ∧
      -I * deriv (fun t' ↦ fvBar x t') t + I * deriv (fun x' ↦ fvBar x' t) x + ((omega : ℂ) +
        (normSq (U x) : ℂ)) * fvBar x t + (1 + U x * starRingEnd ℂ (V x)) * fuBar x t +
        starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * fu x t = 0 := Iff.rfl
/-- Normal mode `e^{\Lambda t}(u_1, u_2, v_1, v_2)` solves PDE iff `IsLinearizedMTMSolution`. -/
theorem isTimeDependentLinearizedMTM_normalMode_iff (omega : ℝ) (U V : ℝ → ℂ) (Lambda : ℂ)
    (u1 u2 v1 v2 : ℝ → ℂ) :
    IsTimeDependentLinearizedMTM omega U V (fun x t ↦ Complex.exp (Lambda * (t : ℂ)) * u1 x)
      (fun x t ↦ Complex.exp (Lambda * (t : ℂ)) * u2 x)
      (fun x t ↦ Complex.exp (Lambda * (t : ℂ)) * v1 x)
      (fun x t ↦ Complex.exp (Lambda * (t : ℂ)) * v2 x) ↔
      IsLinearizedMTMSolution omega U V Lambda u1 u2 v1 v2 := by
  rw [isTimeDependentLinearizedMTM_def, isLinearizedMTMSolution_def]; constructor
  · intro h x; obtain ⟨hdu1, _, hdu2, _, hdv1, _, hdv2, _, heq1, heq2, heq3, heq4⟩ := h x 0
    have hdt (w : ℂ) : deriv (fun t' : ℝ ↦ Complex.exp (Lambda * (t' : ℂ)) * w) 0 = Lambda * w := by
      simpa using ((hasDerivAt_cexp_linear Lambda 0).mul_const w).deriv
    rw [hdt] at heq1 heq2 heq3 heq4
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hdu1 hdu2 hdv1 hdv2
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq1 heq2 heq3 heq4
    exact ⟨hdu1, hdu2, hdv1, hdv2, by linear_combination heq1, by linear_combination heq2,
      by linear_combination heq3, by linear_combination heq4⟩
  · intro h x t; obtain ⟨hdu1, hdu2, hdv1, hdv2, heq1, heq2, heq3, heq4⟩ := h x
    set e := Complex.exp (Lambda * (t : ℂ)); have ht := hasDerivAt_cexp_linear Lambda t
    have hxu1 := hdu1.hasDerivAt.const_mul e; have hxu2 := hdu2.hasDerivAt.const_mul e
    have hxv1 := hdv1.hasDerivAt.const_mul e; have hxv2 := hdv2.hasDerivAt.const_mul e
    have htu1 := ht.mul_const (u1 x); have htu2 := ht.mul_const (u2 x)
    have htv1 := ht.mul_const (v1 x); have htv2 := ht.mul_const (v2 x)
    exact ⟨hxu1.differentiableAt, htu1.differentiableAt, hxu2.differentiableAt,
      htu2.differentiableAt, hxv1.differentiableAt, htv1.differentiableAt,
      hxv2.differentiableAt, htv2.differentiableAt,
      by rw [htu1.deriv, hxu1.deriv]; linear_combination e * heq1,
      by rw [htu2.deriv, hxu2.deriv]; linear_combination e * heq2,
      by rw [htv1.deriv, hxv1.deriv]; linear_combination e * heq3,
      by rw [htv2.deriv, hxv2.deriv]; linear_combination e * heq4⟩

/-! ### 5. Kaup–Lakoba Squared-Eigenfunction Relation and Instability Bridge -/
/-- First Kaup–Lakoba squared-eigenfunction component `u_1 = q^2 / \lambda + U p q`. -/
def squaredEigenU1 (U : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) : ℂ :=
  q x ^ 2 / lam + U x * p x * q x
/-- Second Kaup–Lakoba squared-eigenfunction component `u_2 = p^2 / \lambda - \bar{U} p q`. -/
def squaredEigenU2 (U : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) : ℂ :=
  p x ^ 2 / lam - starRingEnd ℂ (U x) * p x * q x
/-- Third Kaup–Lakoba squared-eigenfunction component `v_1 = -\lambda q^2 - V p q`. -/
def squaredEigenV1 (V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) : ℂ :=
  -lam * q x ^ 2 - V x * p x * q x
/-- Fourth Kaup–Lakoba squared-eigenfunction component `v_2 = -\lambda p^2 + \bar{V} p q`. -/
def squaredEigenV2 (V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) : ℂ :=
  -lam * p x ^ 2 + starRingEnd ℂ (V x) * p x * q x
/-- Pointwise evaluation of `squaredEigenU1`. -/
@[simp] theorem squaredEigenU1_apply (U : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    squaredEigenU1 U lam p q x = q x ^ 2 / lam + U x * p x * q x := rfl
/-- Pointwise evaluation of `squaredEigenU2`. -/
@[simp] theorem squaredEigenU2_apply (U : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    squaredEigenU2 U lam p q x = p x ^ 2 / lam - starRingEnd ℂ (U x) * p x * q x := rfl
/-- Pointwise evaluation of `squaredEigenV1`. -/
@[simp] theorem squaredEigenV1_apply (V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    squaredEigenV1 V lam p q x = -lam * q x ^ 2 - V x * p x * q x := rfl
/-- Pointwise evaluation of `squaredEigenV2`. -/
@[simp] theorem squaredEigenV2_apply (V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    squaredEigenV2 V lam p q x = -lam * p x ^ 2 + starRingEnd ℂ (V x) * p x * q x := rfl
/-- Kaup–Lakoba map sends `IsSeparatedLaxEigenpair` to `IsLinearizedMTMSolution` at `2\Omega`. -/
theorem squaredEigenfunction_isLinearizedMTMSolution {omega : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ}
    {p q : ℝ → ℂ} (hode : IsStandingWaveODE omega U V) (hlam : lam ≠ 0)
    (heig : IsSeparatedLaxEigenpair omega U V lam Omega p q) :
    IsLinearizedMTMSolution omega U V (2 * Omega) (squaredEigenU1 U lam p q)
      (squaredEigenU2 U lam p q) (squaredEigenV1 V lam p q) (squaredEigenV2 V lam p q) := by
  rw [isLinearizedMTMSolution_def]; intro x
  obtain ⟨hU, hV, _, _⟩ := (isStandingWaveODE_def omega U V).mp hode x
  obtain ⟨hp, hq, hdp, hdq⟩ := heig.1 x; obtain ⟨hM1, hM2⟩ := heig.2 x
  have hdU := standingWaveODE_deriv_U hode x; have hdV := standingWaveODE_deriv_V hode x
  have hpsq := hasDerivAt_sq_fn hp.hasDerivAt; have hqsq := hasDerivAt_sq_fn hq.hasDerivAt
  have hpq : HasDerivAt (fun s ↦ p s * q s) _ x := hp.hasDerivAt.mul hq.hasDerivAt
  have hu1d : HasDerivAt (squaredEigenU1 U lam p q) ((deriv q x * q x + q x * deriv q x) / lam +
      (deriv U x * (p x * q x) + U x * (deriv p x * q x + p x * deriv q x))) x := by
    have h := (hqsq.div_const lam).add (hU.hasDerivAt.mul hpq)
    rwa [show ((fun s ↦ q s ^ 2 / lam) + U * fun s ↦ p s * q s) = squaredEigenU1 U lam p q by
      ext s; simp [squaredEigenU1_apply, mul_assoc]] at h
  have hu2d : HasDerivAt (squaredEigenU2 U lam p q)
      ((deriv p x * p x + p x * deriv p x) / lam - (starRingEnd ℂ (deriv U x) * (p x * q x) +
        starRingEnd ℂ (U x) * (deriv p x * q x + p x * deriv q x))) x := by
    have h := (hpsq.div_const lam).sub ((hasDerivAt_conj hU.hasDerivAt).mul hpq)
    rwa [show ((fun s ↦ p s ^ 2 / lam) - (fun s ↦ starRingEnd ℂ (U s)) * fun s ↦ p s * q s) =
      squaredEigenU2 U lam p q by ext s; simp [squaredEigenU2_apply, mul_assoc]] at h
  have hv1d : HasDerivAt (squaredEigenV1 V lam p q) (-lam * (deriv q x * q x + q x * deriv q x) -
      (deriv V x * (p x * q x) + V x * (deriv p x * q x + p x * deriv q x))) x := by
    have h := (hqsq.const_mul (-lam)).sub (hV.hasDerivAt.mul hpq)
    rwa [show ((fun s ↦ -lam * q s ^ 2) - V * fun s ↦ p s * q s) = squaredEigenV1 V lam p q by
      ext s; simp [squaredEigenV1_apply, mul_assoc]] at h
  have hv2d : HasDerivAt (squaredEigenV2 V lam p q)
      (-lam * (deriv p x * p x + p x * deriv p x) + (starRingEnd ℂ (deriv V x) * (p x * q x) +
        starRingEnd ℂ (V x) * (deriv p x * q x + p x * deriv q x))) x := by
    have h := (hpsq.const_mul (-lam)).add ((hasDerivAt_conj hV.hasDerivAt).mul hpq)
    rwa [show ((fun s ↦ -lam * p s ^ 2) + (fun s ↦ starRingEnd ℂ (V s)) * fun s ↦ p s * q s) =
      squaredEigenV2 V lam p q by ext s; simp [squaredEigenV2_apply, mul_assoc]] at h
  have hUVn := (Complex.mul_conj (U x)).symm; have hVVn := (Complex.mul_conj (V x)).symm
  simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11] at hdp hdq
  simp only [laxMatrixMTilde_00, laxMatrixMTilde_01, laxMatrixMTilde_10,
    laxMatrixMTilde_11] at hM1 hM2
  refine ⟨hu1d.differentiableAt, hu2d.differentiableAt, hv1d.differentiableAt,
    hv2d.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hu1d.deriv, squaredEigenU1_apply, squaredEigenV1_apply, squaredEigenV2_apply,
      show -I * (2 * Omega) * (q x ^ 2 / lam + U x * p x * q x) =
        -I * (2 * q x * (Omega * q x) / lam + U x * ((Omega * p x) * q x + p x * (Omega * q x)))
        by ring, ← hM1, ← hM2, hdp, hdq, hdU, hUVn, hVVn]
    field_simp [hlam]; ring_nf; rw [I_sq]; ring
  · rw [hu2d.deriv, squaredEigenU2_apply, squaredEigenV1_apply, squaredEigenV2_apply,
      show I * (2 * Omega) * (p x ^ 2 / lam - starRingEnd ℂ (U x) * p x * q x) =
        I * (2 * p x * (Omega * p x) / lam -
          starRingEnd ℂ (U x) * ((Omega * p x) * q x + p x * (Omega * q x))) by ring,
      ← hM1, ← hM2, hdp, hdq, hdU]
    simp only [map_mul, map_add, starRingEnd_self_apply, Complex.conj_I, Complex.conj_ofReal,
      hUVn, hVVn]; field_simp [hlam]; ring_nf; rw [Complex.I_sq]; ring
  · rw [hv1d.deriv, squaredEigenV1_apply, squaredEigenU1_apply, squaredEigenU2_apply,
      show -I * (2 * Omega) * (-lam * q x ^ 2 - V x * p x * q x) =
        -I * (-2 * lam * q x * (Omega * q x) - V x * ((Omega * p x) * q x + p x * (Omega * q x)))
        by ring, ← hM1, ← hM2, hdp, hdq, hdV, hUVn, hVVn]
    field_simp [hlam]; ring_nf; rw [I_sq]; ring
  · rw [hv2d.deriv, squaredEigenV2_apply, squaredEigenU1_apply, squaredEigenU2_apply,
      show I * (2 * Omega) * (-lam * p x ^ 2 + starRingEnd ℂ (V x) * p x * q x) =
        I * (-2 * lam * p x * (Omega * p x) +
          starRingEnd ℂ (V x) * ((Omega * p x) * q x + p x * (Omega * q x))) by ring,
      ← hM1, ← hM2, hdp, hdq, hdV]
    simp only [map_mul, map_add, map_neg, starRingEnd_self_apply, Complex.conj_I,
      Complex.conj_ofReal, hUVn, hVVn]; field_simp [hlam]; ring_nf; rw [Complex.I_sq]; ring
/-- Dispersion relation `(2\Omega)^2 = -P(\lambda)` when `H(U, V) = b` and `F(U, V) = 0`. -/
theorem squaredEigenfunction_eigenvalue_sq {omega b : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ}
    {p q : ℝ → ℂ} (hlam : lam ≠ 0) (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0)
    (heig : IsSeparatedLaxEigenpair omega U V lam Omega p q) (hne : ∃ x0, p x0 ≠ 0 ∨ q x0 ≠ 0) :
    (2 * Omega) ^ 2 = -characteristicP omega b lam := by
  linear_combination characteristic_eq_of_isSeparatedLaxEigenpair hlam hH hF heig hne
/-- Global `L^\infty(\mathbb{R}, \mathbb{C}^4)` boundedness of `(u_1, u_2, v_1, v_2)`. -/
theorem squaredEigenfunction_isBoundedPerturbation {U V : ℝ → ℂ} (lam : ℂ) {p q : ℝ → ℂ}
    (hbUV : IsBoundedSpinor U V) (hbpq : IsBoundedSpinor p q) :
    IsBoundedPerturbation (squaredEigenU1 U lam p q) (squaredEigenU2 U lam p q)
      (squaredEigenV1 V lam p q) (squaredEigenV2 V lam p q) := by
  rcases hbUV with ⟨CU, hCU⟩; rcases hbpq with ⟨Cp, hCp⟩
  set CU0 := max CU 0; set Cp0 := max Cp 0
  have hCU0 : 0 ≤ CU0 := le_max_right CU 0; have hCp0 : 0 ≤ Cp0 := le_max_right Cp 0
  refine ⟨(1 / ‖lam‖ + ‖lam‖ + CU0) * Cp0 ^ 2, fun x ↦ ?_⟩
  have hUx := (hCU x).1.trans (le_max_left CU 0); have hVx := (hCU x).2.trans (le_max_left CU 0)
  have hpx := (hCp x).1.trans (le_max_left Cp 0); have hqx := (hCp x).2.trans (le_max_left Cp 0)
  have hp2 : ‖p x‖ ^ 2 ≤ Cp0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpx 2
  have hq2 : ‖q x‖ ^ 2 ≤ Cp0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqx 2
  have hpq : ‖p x‖ * ‖q x‖ ≤ Cp0 ^ 2 := by simpa [sq] using mul_le_mul hpx hqx (norm_nonneg _) hCp0
  have hinv : 0 ≤ 1 / ‖lam‖ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squaredEigenU1_apply]; refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, norm_mul, norm_mul, mul_assoc]
    refine (add_le_add (div_le_div_of_nonneg_right hq2 (norm_nonneg lam))
      (mul_le_mul hUx hpq (by positivity) hCU0)).trans ?_
    rw [div_eq_mul_inv]; nlinarith [norm_nonneg lam, sq_nonneg Cp0, one_div ‖lam‖]
  · rw [squaredEigenU2_apply]; refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    refine (add_le_add (div_le_div_of_nonneg_right hp2 (norm_nonneg lam))
      (mul_le_mul hUx hpq (by positivity) hCU0)).trans ?_
    rw [div_eq_mul_inv]; nlinarith [norm_nonneg lam, sq_nonneg Cp0, one_div ‖lam‖]
  · rw [squaredEigenV1_apply]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_pow, norm_mul, norm_mul, mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hq2 (norm_nonneg lam))
      (mul_le_mul hVx hpq (by positivity) hCU0)).trans (by nlinarith [sq_nonneg Cp0, hinv])
  · rw [squaredEigenV2_apply]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_pow, norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp2 (norm_nonneg lam))
      (mul_le_mul hVx hpq (by positivity) hCU0)).trans (by nlinarith [sq_nonneg Cp0, hinv])
/-- Pointwise nontriviality of `(u_1, u_2, v_1, v_2)` at `x_0` for `\lambda, \Omega \neq 0`. -/
theorem squaredEigenfunction_nontrivial {omega : ℝ} {U V : ℝ → ℂ} {lam Omega : ℂ} {p q : ℝ → ℂ}
    (hlam : lam ≠ 0) (hOmega : Omega ≠ 0) (heig : IsSeparatedLaxEigenpair omega U V lam Omega p q)
    {x0 : ℝ} (hpq : p x0 ≠ 0 ∨ q x0 ≠ 0) :
    squaredEigenU1 U lam p q x0 ≠ 0 ∨ squaredEigenU2 U lam p q x0 ≠ 0 ∨
      squaredEigenV1 V lam p q x0 ≠ 0 ∨ squaredEigenV2 V lam p q x0 ≠ 0 := by
  by_contra hzero; push Not at hzero; rcases hzero with ⟨hu1, hu2, hv1, hv2⟩
  rw [squaredEigenU1_apply] at hu1; rw [squaredEigenU2_apply] at hu2
  rw [squaredEigenV1_apply] at hv1; rw [squaredEigenV2_apply] at hv2
  have hp0 : p x0 ≠ 0 := fun hp0 ↦ hpq.elim (· hp0) fun hq_ne ↦ hq_ne ((div_eq_zero_iff.mp
    (by simpa [hp0] using hu1 : q x0 ^ 2 / lam = 0)).elim sq_eq_zero_iff.mp (False.elim ∘ hlam))
  have hq0 : q x0 ≠ 0 := fun hq0 ↦ hpq.symm.elim (· hq0) fun hp_ne ↦ hp_ne ((div_eq_zero_iff.mp
    (by simpa [hq0] using hu2 : p x0 ^ 2 / lam = 0)).elim sq_eq_zero_iff.mp (False.elim ∘ hlam))
  have hUp : U x0 * p x0 = -q x0 / lam := eq_of_sub_eq_zero ((mul_eq_zero.mp
    (by linear_combination hu1 : (U x0 * p x0 - (-q x0 / lam)) * q x0 = 0)).resolve_right hq0)
  have hUbp : starRingEnd ℂ (U x0) * q x0 = p x0 / lam := eq_of_sub_eq_zero ((mul_eq_zero.mp
    (by linear_combination -hu2 : (starRingEnd ℂ (U x0) * q x0 - p x0 / lam) * p x0 = 0)
    ).resolve_right hp0)
  have hVp : V x0 * p x0 = -lam * q x0 := eq_of_sub_eq_zero ((mul_eq_zero.mp
    (by linear_combination -hv1 : (V x0 * p x0 - (-lam * q x0)) * q x0 = 0)).resolve_right hq0)
  have hVbp : starRingEnd ℂ (V x0) * q x0 = lam * p x0 := eq_of_sub_eq_zero ((mul_eq_zero.mp
    (by linear_combination hv2 : (starRingEnd ℂ (V x0) * q x0 - lam * p x0) * p x0 = 0)
    ).resolve_right hp0)
  have hnU : (Complex.normSq (U x0) : ℂ) = -1 / lam ^ 2 := mul_right_cancel₀ (mul_ne_zero hp0 hq0)
    (by rw [← Complex.mul_conj (U x0), show U x0 * starRingEnd ℂ (U x0) * (p x0 * q x0) =
          (-q x0 / lam) * (p x0 / lam) by rw [← hUp, ← hUbp]; ring]; field_simp [hlam])
  have hnV : (Complex.normSq (V x0) : ℂ) = -lam ^ 2 := mul_right_cancel₀ (mul_ne_zero hp0 hq0)
    (by rw [← Complex.mul_conj (V x0), show V x0 * starRingEnd ℂ (V x0) * (p x0 * q x0) =
          (-lam * q x0) * (lam * p x0) by rw [← hVp, ← hVbp]; ring]; ring)
  obtain ⟨hM1, hM2⟩ := heig.2 x0; simp only [laxMatrixMTilde_00, laxMatrixMTilde_01,
    laxMatrixMTilde_10, laxMatrixMTilde_11, hnU, hnV] at hM1 hM2
  have hOm1 : Omega = -(I / 2) * (omega : ℂ) := mul_right_cancel₀ hp0 (by
    calc Omega * p x0 = (I / 4) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ) -
            (-1 / lam ^ 2 + -lam ^ 2)) * p x0 + (-(I * lam / 2) * (starRingEnd ℂ (V x0) * q x0) -
            (I / (2 * lam)) * (starRingEnd ℂ (U x0) * q x0)) := by linear_combination -hM1
      _ = -(I / 2) * (omega : ℂ) * p x0 := by rw [hVbp, hUbp]; field_simp [hlam]; ring)
  have hOm2 : Omega = (I / 2) * (omega : ℂ) := mul_right_cancel₀ hq0 (by
    calc Omega * q x0 = (-(I * lam / 2) * (V x0 * p x0) - (I / (2 * lam)) * (U x0 * p x0)) +
          (-(I / 4) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ) - (-1 / lam ^ 2 + -lam ^ 2))) *
            q x0 := by linear_combination -hM2
      _ = (I / 2) * (omega : ℂ) * q x0 := by rw [hVp, hUp]; field_simp [hlam]; ring)
  exact hOmega (mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hOm1 + hOm2))
private lemma exists_unit_phase_of_standingWaveODE_zero_momentum {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (hF : ∀ x, spatialMomentum (U x) (V x) = 0) :
    ∃ alpha : ℂ, alpha * starRingEnd ℂ alpha = 1 ∧ ∀ x, V x = alpha * starRingEnd ℂ (U x) := by
  have hnorm (x : ℝ) : Complex.normSq (U x) = Complex.normSq (V x) := by
    have := hF x; rw [spatialMomentum_def] at this; linarith
  have hnorm_eq (x : ℝ) : ‖V x‖ = ‖U x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [Complex.normSq_eq_norm_sq] using (hnorm x).symm)
  set g : ℝ → ℝ := fun x ↦ Complex.normSq (U x)
  have hgd (x : ℝ) : HasDerivAt g
      (I * (V x * starRingEnd ℂ (U x) - starRingEnd ℂ (V x) * U x)).re x := by
    obtain ⟨hU, _, _, _⟩ := (isStandingWaveODE_def omega U V).mp hode x
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_normSq_coe hU.hasDerivAt)
    rw [show (Complex.reCLM ∘ fun s ↦ (Complex.normSq (U s) : ℂ)) = g by ext s; simp [g]] at hc
    refine hc.congr_deriv ?_
    change (deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)).re = _
    congr 1; rw [standingWaveODE_deriv_U hode x]
    simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
  have hg_bound (x : ℝ) : |deriv g x| ≤ 2 * g x := by
    rw [(hgd x).deriv]; refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_sub_le _ _).trans_eq (by
      simp only [norm_mul, Complex.norm_conj, hnorm_eq x, g, Complex.normSq_eq_norm_sq]; ring)
  by_cases hzero : ∃ x0 : ℝ, U x0 = 0
  · rcases hzero with ⟨x0, hx0⟩; have hgx0 : g x0 = 0 := by simp [g, hx0]
    have hf (c x : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s) * g s)
        (Real.exp (c * x) * (deriv g x + c * g x)) x := by
      have he : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
      exact (he.mul (hgd x).differentiableAt.hasDerivAt).congr_deriv (by ring)
    have hanti : Antitone (fun s ↦ Real.exp (-2 * s) * g s) :=
      antitone_of_deriv_nonpos (fun x ↦ (hf (-2) x).differentiableAt) fun x ↦ by
        rw [(hf (-2) x).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [(abs_le.mp (hg_bound x)).2])
    have hmono : Monotone (fun s ↦ Real.exp (2 * s) * g s) :=
      monotone_of_deriv_nonneg (fun x ↦ (hf 2 x).differentiableAt) fun x ↦ by
        rw [(hf 2 x).deriv]; exact mul_nonneg (Real.exp_pos _).le
          (by linarith [(abs_le.mp (hg_bound x)).1])
    refine ⟨1, by simp, fun x ↦ ?_⟩
    have hgx : g x = 0 := (le_total x0 x).elim
      (fun hle ↦ by have h1 := hanti hle; dsimp only at h1; rw [hgx0, mul_zero] at h1
                    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _))
                      (normSq_nonneg _))
      (fun hle ↦ by have h1 := hmono hle; dsimp only at h1; rw [hgx0, mul_zero] at h1
                    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _))
                      (normSq_nonneg _))
    simp [Complex.normSq_eq_zero.mp hgx, Complex.normSq_eq_zero.mp (by linarith [hnorm x] :
      Complex.normSq (V x) = 0)]
  · push Not at hzero
    have hUb_ne (x : ℝ) : starRingEnd ℂ (U x) ≠ 0 := (map_ne_zero _).mpr (hzero x)
    set qf : ℝ → ℂ := fun x ↦ V x / starRingEnd ℂ (U x)
    have hqd (x : ℝ) : HasDerivAt qf 0 x := by
      obtain ⟨hU, hV, _, _⟩ := (isStandingWaveODE_def omega U V).mp hode x
      refine (hV.hasDerivAt.div (hasDerivAt_conj hU.hasDerivAt) (hUb_ne x)).congr_deriv ?_
      rw [div_eq_zero_iff]; left
      rw [standingWaveODE_deriv_U hode x, standingWaveODE_deriv_V hode x, ← hnorm x]
      simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
      have h1 := Complex.mul_conj (U x); have h2 := Complex.mul_conj (V x); rw [← hnorm x] at h2
      linear_combination -I * h1 + I * h2
    have hq_const (x : ℝ) : qf x = qf 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hqd s).differentiableAt) (fun s ↦ (hqd s).deriv) x 0
    refine ⟨qf 0, ?_, fun x ↦ ?_⟩
    · dsimp [qf]; rw [map_div₀, starRingEnd_self_apply, div_mul_div_comm, Complex.mul_conj,
        mul_comm (starRingEnd ℂ (U 0)), Complex.mul_conj, ← hnorm 0,
        div_self (by exact_mod_cast mt Complex.normSq_eq_zero.mp (hzero 0))]
    · rw [← hq_const x]; dsimp [qf]; exact (div_mul_cancel₀ _ (hUb_ne x)).symm
/-- Master Lax-to-instability bridge: if a bounded standing wave `(U, V)` with `H = b, F = 0` has
`\lambda` in the Lax spectrum with `P(\lambda) \notin [0, \infty)`, it is spectrally unstable. -/
theorem isSpectrallyUnstable_of_isInLaxSpectrum {omega b : ℝ} {U V : ℝ → ℂ} {lam : ℂ}
    (hode : IsStandingWaveODE omega U V) (hbUV : IsBoundedSpinor U V)
    (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0) (hLax : IsInLaxSpectrum U V lam)
    (hP : ¬ (0 ≤ (characteristicP omega b lam).re ∧ (characteristicP omega b lam).im = 0)) :
    IsSpectrallyUnstable omega U V := by
  have hlam : lam ≠ 0 := hLax.1
  obtain ⟨Omega, p, q, hchar, heig, hbpq, x0, hx0⟩ :=
    exists_bounded_separatedLaxEigenpair_of_isInLaxSpectrum hode hbUV hH hF hLax
  have hOm_re : Omega.re ≠ 0 := fun hre0 ↦ hP (by
    set y : ℝ := Omega.im
    have hPeq : characteristicP omega b lam = ((4 * y ^ 2 : ℝ) : ℂ) := by
      have hO : Omega = I * (y : ℂ) := Complex.ext (by simp [hre0]) (by simp [y])
      have hc : characteristicP omega b lam = -4 * Omega ^ 2 := by linear_combination hchar
      rw [hc, hO]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hPeq, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩)
  have hOm_ne : Omega ≠ 0 := fun h0 ↦ hOm_re (by simp [h0])
  rcases lt_or_gt_of_ne hOm_re with hlt | hgt
  · obtain ⟨alpha, halpha, hV⟩ := exists_unit_phase_of_standingWaveODE_zero_momentum hode hF
    have hna : ‖alpha‖ = 1 := by
      have hc := congrArg re halpha; rw [mul_conj, ofReal_re, one_re, normSq_eq_norm_sq] at hc
      nlinarith [norm_nonneg alpha]
    have ha_ne : alpha ≠ 0 := fun h0 ↦ by simp [h0] at hna
    have heig' := isSeparatedLaxEigenpair_inv_phase halpha hV hlam heig
    have hbpq' : IsBoundedSpinor q (fun x ↦ -alpha * p x) := by rcases hbpq with ⟨C, hC⟩; exact
      ⟨C, fun x ↦ ⟨(hC x).2, by rw [norm_mul, norm_neg, hna, one_mul]; exact (hC x).1⟩⟩
    have hx0' : q x0 ≠ 0 ∨ -alpha * p x0 ≠ 0 :=
      hx0.elim (fun hp0 ↦ Or.inr (mul_ne_zero (neg_ne_zero.mpr ha_ne) hp0)) Or.inl
    refine ⟨2 * (-Omega), ⟨_, _, _, _,
      squaredEigenfunction_isLinearizedMTMSolution hode (inv_ne_zero hlam) heig',
      squaredEigenfunction_isBoundedPerturbation lam⁻¹ hbUV hbpq',
      ⟨x0, squaredEigenfunction_nontrivial (inv_ne_zero hlam) (neg_ne_zero.mpr hOm_ne)
        heig' hx0'⟩⟩, ?_⟩
    simp only [mul_neg, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  · refine ⟨2 * Omega, ⟨_, _, _, _,
      squaredEigenfunction_isLinearizedMTMSolution hode hlam heig,
      squaredEigenfunction_isBoundedPerturbation lam hbUV hbpq,
      ⟨x0, squaredEigenfunction_nontrivial hlam hOm_ne heig hx0⟩⟩, ?_⟩
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
end Papers.arxiv_2409_02755
end

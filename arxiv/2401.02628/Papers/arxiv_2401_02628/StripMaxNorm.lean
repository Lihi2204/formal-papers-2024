module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.Spaces

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex-Strip Supremum Norms and Analytic-Sobolev Norm Equivalence

This module formalizes the pointwise real-torus supremum bound on `BeamAngleSpace` and
the two-sided comparison between the analytic-Sobolev norm $\|\cdot\|_{\varphi,\rho,s}$ and the
cumulative multi-index strip maximum norm $|\cdot|_{\varphi,\rho,s}$ on `beamStrip`
(`arXiv:2401.02628v3`, Section 3.1 and Appendix A).

## Main declarations

- `ofRealVec`, `ofRealVecCLM`, `twoPiLatticeComplex`,
  `IsTwoPiPeriodicOnC`, `IsRealOnReal`
- `torusSupConst`, `torusSupConst_pos`, `abs_evalAngle_le_norm`
- `complexTorusExp`, `norm_complexTorusExp_le_of_mem_beamStrip`,
  `evalAngleStrip`, `evalAngleStrip_ofRealVec_re`,
  `evalAngleStrip_ofRealVec_im`
- `coordStripDeriv`, `coordStripDeriv_eq_complexDeriv`,
  `iteratedCoordDeriv`, `iteratedCoordDeriv_complexTorusExp`,
  `multiIndicesOfOrder`
- `stripSupNorm`, `stripOrderMaxNorm`, `stripMaxNorm`,
  `stripMaxNorm_evalAngleStrip_le`
- `torusLift`, `torusRestriction`, `fourierCoeffStrip`,
  `fourierCoeffStrip_eq_shifted`, `norm_fourierCoeffStrip_le`,
  `fourierCoeffStrip_iteratedCoordDeriv`, `holomorphicToBeamAngle`,
  `norm_holomorphicToBeamAngle_le_stripMaxNorm`,
  `fourierCoeffStrip_cos_coord_zero`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 3.1 (line 465): $\max_{\varphi \in \mathbb{T}^\nu} |b(\varphi)| \le C
  \|b\|_{\varphi,\rho,s}$ (`abs_evalAngle_le_norm`).
- Appendix A, `\eqref{N:max}` (lines 1167–1170): strip maximum norms `stripOrderMaxNorm`
  and `stripMaxNorm`.
- Appendix A, Lemma A.2, `\eqref{2}` (lines 1174–1216): Sobolev–strip-maximum norm equivalence
  (`stripMaxNorm_evalAngleStrip_le`,
  `norm_holomorphicToBeamAngle_le_stripMaxNorm`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Part 1 — Pointwise real-torus supremum bound -/

section RealTorusSupBound

private lemma rpow_sq_eq {x y : ℝ} (hx : 0 ≤ x) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx]; push_cast; ring_nf

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hb0 : ∀ i, 0 ≤ b i) (ha2 : Summable fun i ↦ a i ^ 2) (hb2 : Summable fun i ↦ b i ^ 2) :
    (Summable fun i ↦ a i * b i) ∧
      (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab := Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i))
    (fun i ↦ by nlinarith [sq_nonneg (a i - b i)]) ((ha2.add hb2).div_const 2)
  refine ⟨hab, Summable.tsum_le_of_sum_le hab fun s ↦
    (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt (Summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) ha2))
    (Real.sqrt_le_sqrt (Summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) hb2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Explicit Sobolev-to-supremum constant
$(\sum_{k \in \mathbb{Z}^\nu} \langle k \rangle^{-2s})^{1/2}$ on $\mathbb{T}^\nu$. -/
noncomputable def torusSupConst (ν : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (∑' k : Fin ν → ℤ, angleBracket k ^ (-(2 * s)))

lemma torusSupConst_def (ν : ℕ) (s : ℝ) :
    torusSupConst ν s = Real.sqrt (∑' k : Fin ν → ℤ, angleBracket k ^ (-(2 * s))) := rfl

/-- Strict positivity $0 < \mathrm{torusSupConst}\,\nu\,s$ for $s > \nu / 2$. -/
theorem torusSupConst_pos {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) : 0 < torusSupConst ν s := by
  rw [torusSupConst_def]
  have hle : (1 : ℝ) ≤ ∑' k : Fin ν → ℤ, angleBracket k ^ (-(2 * s)) := by
    simpa using Summable.le_tsum (summable_angleBracket_rpow_neg hs) (0 : Fin ν → ℤ)
      fun k _ ↦ Real.rpow_nonneg (angleBracket_pos k).le _
  exact zero_lt_one.trans_le ((Real.le_sqrt zero_le_one (zero_le_one.trans hle)).mpr (by linarith))

private lemma weighted_coeff_tsum_le {ν : ℕ} {ρ m s₁ : ℝ} (hs₁ : (ν : ℝ) / 2 < s₁)
    (u : BeamAngleSpace ν ρ (m + s₁)) :
    (Summable fun k : Fin ν → ℤ ↦
      ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ m) ∧
    (∑' k : Fin ν → ℤ, ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ m) ≤
      torusSupConst ν s₁ * ‖u‖ := by
  let a : (Fin ν → ℤ) → ℝ := fun k ↦ angleBracket k ^ (-s₁)
  let b : (Fin ν → ℤ) → ℝ := fun k ↦
    ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m + s₁)
  have ha2 : (fun k ↦ a k ^ 2) = fun k ↦ angleBracket k ^ (-(2 * s₁)) := by
    ext k; dsimp [a]; rw [rpow_sq_eq (angleBracket_pos k).le]; ring_nf
  have hb2 : (fun k ↦ b k ^ 2) = fun k ↦ ‖u.coeff k‖ ^ 2 *
      Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (m + s₁)) := by
    ext k; dsimp [b]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul, rpow_sq_eq (angleBracket_pos k).le]
    push_cast; rw [← mul_assoc 2 ρ]
  have hprod : (fun k ↦ a k * b k) = fun k ↦
      ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ m := by
    ext k; dsimp [a, b]
    have hbr : angleBracket k ^ (-s₁) * angleBracket k ^ (m + s₁) = angleBracket k ^ m := by
      rw [← Real.rpow_add (angleBracket_pos k)]; ring_nf
    rw [← hbr]; ring
  obtain ⟨hsum, hle⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun k ↦ Real.rpow_nonneg (angleBracket_pos k).le _)
    (fun k ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (angleBracket_pos k).le _))
    (ha2 ▸ summable_angleBracket_rpow_neg hs₁) (hb2 ▸ u.summable_norm_sq)
  rw [hprod] at hsum hle
  exact ⟨hsum, hle.trans_eq (by
    rw [ha2, hb2, ← torusSupConst_def, ← u.norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg u)])⟩

/-- Pointwise real-torus supremum bound: for $\rho \ge 0$ and $s > \nu / 2$, every
$u \in H^{\rho,s}_\varphi$ satisfies $|u(\varphi)| \le \mathrm{torusSupConst}\,\nu\,s \cdot
\|u\|_{\varphi,\rho,s}$ at all $\varphi \in \mathbb{T}^\nu$. -/
theorem abs_evalAngle_le_norm {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u : BeamAngleSpace ν ρ s) (φ : TwoPiTorus ν) :
    |evalAngle u φ| ≤ torusSupConst ν s * ‖u‖ := by
  let u0 : BeamAngleSpace ν ρ (0 + s) := inclusionAngle (le_refl ρ) (by linarith) u
  obtain ⟨hsum_w, hle_w⟩ := weighted_coeff_tsum_le hs u0
  have hle_t : ∀ k : Fin ν → ℤ, ‖u.coeff k * torusFourier k φ‖ ≤
      ‖u0.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (0 : ℝ) := fun k ↦ by
    rw [norm_mul, norm_torusFourier, mul_one, Real.rpow_zero, mul_one, coeff_inclusionAngle]
    simpa using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg _))) (norm_nonneg (u.coeff k))
  have hsum_n := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_t hsum_w
  rw [evalAngle_def]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsum_n).trans
    ((Summable.tsum_le_tsum hle_t hsum_n hsum_w).trans (hle_w.trans
      (mul_le_mul_of_nonneg_left (norm_inclusionAngle_le (le_refl ρ) (by linarith) u)
        (torusSupConst_pos hs).le))))

end RealTorusSupBound

/-! ### Part 2 — Complex strip evaluation, horizontal derivatives, and multi-index max norms -/

section StripMaxNormDefs

/-- Coordinatewise real-to-complex embedding $\mathbb{R}^\iota \to \mathbb{C}^\iota$. -/
def ofRealVec {ι : Type*} (x : ι → ℝ) : ι → ℂ := fun i ↦ (x i : ℂ)

lemma ofRealVec_def {ι : Type*} (x : ι → ℝ) : ofRealVec x = fun i ↦ (x i : ℂ) := rfl

@[simp, grind =] lemma ofRealVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    ofRealVec x i = (x i : ℂ) := rfl

/-- `ofRealVec` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def ofRealVecCLM (ι : Type*) : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] lemma ofRealVecCLM_apply {ι : Type*} (x : ι → ℝ) :
    ofRealVecCLM ι x = ofRealVec x := rfl

/-- Complex $2\pi\mathbb{Z}^\iota$-lattice shift vector in $\mathbb{C}^\iota$. -/
noncomputable def twoPiLatticeComplex {ι : Type*} (k : ι → ℤ) : ι → ℂ :=
  fun i ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)

lemma twoPiLatticeComplex_def {ι : Type*} (k : ι → ℤ) :
    twoPiLatticeComplex k = fun i ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) := rfl

@[simp, grind =] lemma twoPiLatticeComplex_apply {ι : Type*} (k : ι → ℤ) (i : ι) :
    twoPiLatticeComplex k i = ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) := rfl

/-- $2\pi\mathbb{Z}^\iota$-periodicity of a function on a complex domain $U \subseteq
\mathbb{C}^\iota$. -/
def IsTwoPiPeriodicOnC {ι α : Type*} (g : (ι → ℂ) → α) (U : Set (ι → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z

lemma isTwoPiPeriodicOnC_def {ι α : Type*} (g : (ι → ℂ) → α) (U : Set (ι → ℂ)) :
    IsTwoPiPeriodicOnC g U =
      (∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z) := rfl

@[simp, grind =] lemma isTwoPiPeriodicOnC_iff {ι α : Type*} {g : (ι → ℂ) → α}
    {U : Set (ι → ℂ)} :
    IsTwoPiPeriodicOnC g U ↔
      ∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z := Iff.rfl

/-- Reality on the real slice: `(g (ofRealVec x)).im = 0` for all $x \in \mathbb{R}^\iota$. -/
def IsRealOnReal {ι : Type*} (g : (ι → ℂ) → ℂ) : Prop :=
  ∀ x : ι → ℝ, (g (ofRealVec x)).im = 0

lemma isRealOnReal_def {ι : Type*} (g : (ι → ℂ) → ℂ) :
    IsRealOnReal g = (∀ x : ι → ℝ, (g (ofRealVec x)).im = 0) := rfl

@[simp, grind =] lemma isRealOnReal_iff {ι : Type*} {g : (ι → ℂ) → ℂ} :
    IsRealOnReal g ↔ ∀ x : ι → ℝ, (g (ofRealVec x)).im = 0 := Iff.rfl

/-- Complex Fourier character $z \mapsto \exp(\mathrm{i} \sum_j k_j z_j)$ on $\mathbb{C}^n$. -/
noncomputable def complexTorusExp {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ i : Fin n, (k i : ℂ) * z i)

lemma complexTorusExp_def {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) :
    complexTorusExp k z = Complex.exp (Complex.I * ∑ i : Fin n, (k i : ℂ) * z i) := rfl

@[simp, grind =] lemma complexTorusExp_zero_left {n : ℕ} (z : Fin n → ℂ) :
    complexTorusExp (0 : Fin n → ℤ) z = 1 := by simp [complexTorusExp_def]

@[simp, grind =] lemma complexTorusExp_zero_right {n : ℕ} (k : Fin n → ℤ) :
    complexTorusExp k (0 : Fin n → ℂ) = 1 := by simp [complexTorusExp_def]

private lemma differentiable_complexTorusExp {n : ℕ} (k : Fin n → ℤ) :
    Differentiable ℂ (complexTorusExp k) := fun z ↦
  ((DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i z).const_mul _).const_mul _).cexp

/-- Exact norm formula $\|e^{\mathrm{i} k \cdot z}\| = e^{-\sum_i k_i \mathrm{Im}(z_i)}$. -/
lemma norm_complexTorusExp {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) :
    ‖complexTorusExp k z‖ = Real.exp (-∑ i : Fin n, (k i : ℝ) * (z i).im) := by
  rw [complexTorusExp_def, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]

/-- On `beamStrip n ρ`, $\|e^{\mathrm{i} k \cdot z}\| \le e^{\rho |k|_1}$. -/
theorem norm_complexTorusExp_le_of_mem_beamStrip {n : ℕ} {ρ : ℝ} {k : Fin n → ℤ}
    {z : Fin n → ℂ} (hz : z ∈ beamStrip n ρ) :
    ‖complexTorusExp k z‖ ≤ Real.exp (ρ * (intL1Norm k : ℝ)) := by
  rw [norm_complexTorusExp]
  refine Real.exp_le_exp.mpr ?_
  rw [cast_intL1Norm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : -((k i : ℝ) * (z i).im) ≤ |(k i : ℝ) * (z i).im| := neg_le_abs _
  rw [abs_mul] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (mem_beamStrip_iff.mp hz i)
    (abs_nonneg _)).trans_eq (mul_comm _ _))

/-- $2\pi\mathbb{Z}^n$-periodicity of `complexTorusExp k`. -/
lemma complexTorusExp_add_twoPiLatticeComplex {n : ℕ} (k l : Fin n → ℤ) (z : Fin n → ℂ) :
    complexTorusExp k (z + twoPiLatticeComplex l) = complexTorusExp k z := by
  have hadd : complexTorusExp k (z + twoPiLatticeComplex l) =
      complexTorusExp k z * complexTorusExp k (twoPiLatticeComplex l) := by
    simp only [complexTorusExp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.exp_add]
  have hexp : complexTorusExp k (twoPiLatticeComplex l) = 1 := by
    rw [complexTorusExp_def]
    have hsum : Complex.I * ∑ i : Fin n, (k i : ℂ) * twoPiLatticeComplex l i =
        ((∑ i : Fin n, k i * l i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [twoPiLatticeComplex_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [hsum]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hadd, hexp, mul_one]

private lemma complexTorusExp_ofRealVec_eq_torusFourier {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    complexTorusExp k (ofRealVec x.ofLp) = torusFourier k (toTwoPiTorus x) := by
  rw [torusFourier_toTwoPiTorus, complexTorusExp_def, freqPairing_def]; congr 2
  simp [ofRealVec_apply]

/-- Holomorphic complex-strip evaluation $u(z) = \sum_{k \in \mathbb{Z}^n} u_k e^{\mathrm{i} k
\cdot z}$ of `u : BeamAngleSpace n ρ s`. -/
noncomputable def evalAngleStrip {n : ℕ} {ρ s : ℝ} (u : BeamAngleSpace n ρ s) (z : Fin n → ℂ) : ℂ :=
  ∑' k : Fin n → ℤ, u.coeff k * complexTorusExp k z

lemma evalAngleStrip_def {n : ℕ} {ρ s : ℝ} (u : BeamAngleSpace n ρ s) (z : Fin n → ℂ) :
    evalAngleStrip u z = ∑' k : Fin n → ℤ, u.coeff k * complexTorusExp k z := rfl

@[simp, grind =] lemma evalAngleStrip_zero {n : ℕ} {ρ s : ℝ} (z : Fin n → ℂ) :
    evalAngleStrip (0 : BeamAngleSpace n ρ s) z = 0 := by simp [evalAngleStrip_def]

/-- On real vectors $x \in \mathbb{R}^n$, `(evalAngleStrip u (ofRealVec x.ofLp)).re` equals
`evalAngle u (toTwoPiTorus x)`. -/
@[simp, grind =]
theorem evalAngleStrip_ofRealVec_re {n : ℕ} {ρ s : ℝ} (u : BeamAngleSpace n ρ s)
    (x : EuclideanSpace ℝ (Fin n)) :
    (evalAngleStrip u (ofRealVec x.ofLp)).re = evalAngle u (toTwoPiTorus x) := by
  rw [evalAngleStrip_def, evalAngle_def]; simp_rw [complexTorusExp_ofRealVec_eq_torusFourier]

/-- Under absolute Fourier summability, `evalAngleStrip` has zero imaginary part on real
vectors. -/
theorem evalAngleStrip_ofRealVec_im {n : ℕ} {ρ s : ℝ} (u : BeamAngleSpace n ρ s)
    (hreg : (0 ≤ ρ ∧ (n : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) (x : EuclideanSpace ℝ (Fin n)) :
    (evalAngleStrip u (ofRealVec x.ofLp)).im = 0 := by
  rw [evalAngleStrip_def]; simp_rw [complexTorusExp_ofRealVec_eq_torusFourier]
  exact evalAngle_series_im_eq_zero u hreg (toTwoPiTorus x)

private lemma continuous_update_comp {X : Type*} [TopologicalSpace X] {n : ℕ} (z : Fin n → ℂ)
    (j : Fin n) {f : X → ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ Function.update z j (f x)) :=
  continuous_pi fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact hf
    · simp only [Function.update_of_ne hi]; exact continuous_const

private lemma hasDerivAt_update_id {n : ℕ} (z : Fin n → ℂ) (j : Fin n) (ζ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Function.update z j w) (Pi.single j 1) ζ :=
  hasDerivAt_pi.mpr fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id' ζ
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]; exact hasDerivAt_const ζ _

private lemma hasDerivAt_update_ofReal {n : ℕ} (z : Fin n → ℂ) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update z j (s : ℂ)) (Pi.single j 1) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self, Pi.single_eq_same]
      exact (hasDerivAt_id' (t : ℂ)).comp_ofReal
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]; exact hasDerivAt_const t _

/-- Horizontal coordinate strip derivative
$(\partial_{\varphi_i} F)(z) = \frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} F(z + t e_i)$ on
$\mathbb{C}^n$. -/
noncomputable def coordStripDeriv {n : ℕ} (i : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ F (Function.update z i (z i + (t : ℂ)))) 0

lemma coordStripDeriv_def {n : ℕ} (i : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordStripDeriv i F z = deriv (fun t : ℝ ↦ F (Function.update z i (z i + (t : ℂ)))) 0 := rfl

/-- Wherever $F$ is complex differentiable in coordinate $i$, `coordStripDeriv` agrees
with the complex partial derivative $\partial_{z_i} F(z)$. -/
theorem coordStripDeriv_eq_complexDeriv {n : ℕ} (i : Fin n) {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℂ (fun ζ ↦ F (Function.update z i ζ)) (z i)) :
    coordStripDeriv i F z = deriv (fun ζ : ℂ ↦ F (Function.update z i ζ)) (z i) := by
  have hadd : HasDerivAt (fun w : ℂ ↦ z i + w) 1 ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact (hasDerivAt_id' (0 : ℂ)).const_add (z i)
  have hF0 : HasDerivAt (fun ζ ↦ F (Function.update z i ζ))
      (deriv (fun ζ : ℂ ↦ F (Function.update z i ζ)) (z i)) (z i + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hF.hasDerivAt
  exact (mul_one (deriv (fun ζ : ℂ ↦ F (Function.update z i ζ)) (z i)) ▸
    hF0.comp ((0 : ℝ) : ℂ) hadd).comp_ofReal.deriv

private lemma coordStripDeriv_eq_fderiv {n : ℕ} (i : Fin n) {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℂ F z) : coordStripDeriv i F z = fderiv ℂ F z (Pi.single i 1) := by
  have hF' : HasFDerivAt F (fderiv ℂ F z) (Function.update z i (z i)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  have hslice : HasDerivAt (fun ζ : ℂ ↦ F (Function.update z i ζ))
      (fderiv ℂ F z (Pi.single i 1)) (z i) :=
    hF'.comp_hasDerivAt (z i) (hasDerivAt_update_id z i (z i))
  rw [coordStripDeriv_eq_complexDeriv i hslice.differentiableAt, hslice.deriv]

private lemma hasDerivAt_complexTorusExp_line {n : ℕ} (i : Fin n) (k : Fin n → ℤ)
    (z : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ complexTorusExp k (Function.update z i (z i + (s : ℂ))))
      ((Complex.I * (k i : ℂ)) * complexTorusExp k (Function.update z i (z i + (t : ℂ)))) t := by
  have hterm : ∀ j : Fin n, HasDerivAt
      (fun s : ℝ ↦ (k j : ℂ) * Function.update z i (z i + (s : ℂ)) j)
      (if j = i then (k i : ℂ) else 0) t := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, ↓reduceIte]
      simpa using (((hasDerivAt_id' (t : ℂ)).comp_ofReal).const_add (z j)).const_mul (k j : ℂ)
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; exact hasDerivAt_const t _
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦ hterm j
  simpa [complexTorusExp_def, mul_comm, mul_assoc] using (hsum.const_mul Complex.I).cexp

/-- Horizontal coordinate derivative of `complexTorusExp`. -/
@[simp, grind =]
theorem coordStripDeriv_complexTorusExp {n : ℕ} (i : Fin n) (k : Fin n → ℤ) (z : Fin n → ℂ) :
    coordStripDeriv i (complexTorusExp k) z = (Complex.I * (k i : ℂ)) * complexTorusExp k z := by
  simpa [coordStripDeriv_def, Function.update_self] using
    (hasDerivAt_complexTorusExp_line i k z 0).deriv

private lemma coordStripDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℂ) (F : (Fin n → ℂ) → ℂ) :
    coordStripDeriv i (fun z ↦ c * F z) = fun z ↦ c * coordStripDeriv i F z := by
  ext z; rw [coordStripDeriv_def, coordStripDeriv_def]
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update z i (z i + (t : ℂ)))) 0
    · exact (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
    · have hnd : ¬ DifferentiableAt ℝ
          (fun t : ℝ ↦ c * F (Function.update z i (z i + (t : ℂ)))) 0 := fun hcd ↦ by
        let Linv : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ c⁻¹).restrictScalars ℝ
        exact hd (by simpa [Function.comp_def, Linv, inv_mul_cancel_left₀ hc] using
          Linv.differentiableAt.comp (0 : ℝ) hcd)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Multi-index horizontal derivative $\mathrm{D}^\alpha F$ iterating
`(coordStripDeriv i)^[α i]` across $i \in \mathrm{Fin}\,n$. -/
noncomputable def iteratedCoordDeriv {n : ℕ} (α : Fin n → ℕ) (F : (Fin n → ℂ) → ℂ) :
    (Fin n → ℂ) → ℂ :=
  (List.finRange n).foldr (fun i G ↦ (coordStripDeriv i)^[α i] G) F

lemma iteratedCoordDeriv_def {n : ℕ} (α : Fin n → ℕ) (F : (Fin n → ℂ) → ℂ) :
    iteratedCoordDeriv α F = (List.finRange n).foldr (fun i G ↦ (coordStripDeriv i)^[α i] G) F :=
  rfl

private lemma iteratedCoordDeriv_preserve {n : ℕ} (P : ((Fin n → ℂ) → ℂ) → Prop)
    (hstep : ∀ (i : Fin n) (G : (Fin n → ℂ) → ℂ), P G → P (coordStripDeriv i G))
    {F : (Fin n → ℂ) → ℂ} (hF : P F) (α : Fin n → ℕ) : P (iteratedCoordDeriv α F) := by
  have hiter : ∀ (i : Fin n) (r : ℕ) (G : (Fin n → ℂ) → ℂ), P G → P ((coordStripDeriv i)^[r] G) :=
    fun i r ↦ Nat.rec (fun _ hG ↦ hG)
      (fun r ih G hG ↦ Function.iterate_succ_apply' _ r _ ▸ hstep i _ (ih G hG)) r
  rw [iteratedCoordDeriv_def]
  have hfold : ∀ L : List (Fin n), P (L.foldr (fun i H ↦ (coordStripDeriv i)^[α i] H) F) := by
    intro L; induction L with
    | nil => exact hF
    | cons i L ih => exact hiter i (α i) _ ih
  exact hfold (List.finRange n)

@[simp, grind =] lemma iteratedCoordDeriv_zero {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    iteratedCoordDeriv (0 : Fin n → ℕ) F = F := by
  rw [iteratedCoordDeriv_def]
  exact List.rec rfl (fun i _ ih ↦ by rw [List.foldr_cons, Pi.zero_apply,
    Function.iterate_zero_apply, ih]) (List.finRange n)

/-- Exact multi-index horizontal derivative of `complexTorusExp`. -/
theorem iteratedCoordDeriv_complexTorusExp {n : ℕ} (α : Fin n → ℕ) (k : Fin n → ℤ)
    (z : Fin n → ℂ) :
    iteratedCoordDeriv α (complexTorusExp k) z =
      (∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)) * complexTorusExp k z := by
  have hiter : ∀ (i : Fin n) (m : ℕ) (c : ℂ),
      (coordStripDeriv i)^[m] (fun w ↦ c * complexTorusExp k w) =
        fun w ↦ (c * (Complex.I * (k i : ℂ)) ^ m) * complexTorusExp k w := fun i m ↦ by
    induction m with
    | zero => intro c; simp
    | succ m ih =>
        intro c; rw [Function.iterate_succ_apply', ih c, coordStripDeriv_const_mul]
        ext w; rw [coordStripDeriv_complexTorusExp, pow_succ]; ring
  have hfold : ∀ (L : List (Fin n)) (c : ℂ),
      L.foldr (fun i G ↦ (coordStripDeriv i)^[α i] G) (fun w ↦ c * complexTorusExp k w) =
        fun w ↦ (c * (L.map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod) *
          complexTorusExp k w := fun L ↦ by
    induction L with
    | nil => intro c; simp
    | cons i L ih =>
        intro c; simp only [List.foldr_cons, List.map_cons, List.prod_cons]
        rw [ih c, hiter]; ext w; ring
  simpa [iteratedCoordDeriv_def, Fin.prod_univ_def] using congr_fun (hfold (List.finRange n) 1) z

/-- Finite set of multi-indices $\alpha \in \mathbb{N}^n$ of total order $\sum_i \alpha_i = l$. -/
def multiIndicesOfOrder (n l : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (l + 1)).filter fun α ↦ ∑ i : Fin n, α i = l

lemma multiIndicesOfOrder_def (n l : ℕ) :
    multiIndicesOfOrder n l = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (l + 1)).filter
      fun α ↦ ∑ i : Fin n, α i = l := rfl

@[simp, grind =] lemma mem_multiIndicesOfOrder_iff {n l : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesOfOrder n l ↔ ∑ i : Fin n, α i = l := by
  rw [multiIndicesOfOrder_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i); omega

@[simp] private lemma multiIndicesOfOrder_zero (n : ℕ) :
    multiIndicesOfOrder n 0 = {(0 : Fin n → ℕ)} := by
  ext α; simp [Finset.sum_eq_zero_iff, funext_iff]

private lemma zero_mem_beamStrip {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : Fin n → ℂ) ∈ beamStrip n ρ :=
  fun _ ↦ by simp [hρ]

/-- Supremum norm $|F|_{\varphi,\rho} = \sup_{z \in \mathbb{T}^n_\rho} \|F(z)\|$ on
`beamStrip n ρ`. -/
noncomputable def stripSupNorm (n : ℕ) (ρ : ℝ) (F : (Fin n → ℂ) → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖F z‖) '' beamStrip n ρ)

lemma stripSupNorm_def (n : ℕ) (ρ : ℝ) (F : (Fin n → ℂ) → ℂ) :
    stripSupNorm n ρ F = sSup ((fun z ↦ ‖F z‖) '' beamStrip n ρ) := rfl

/-- Pointwise bound $\|F(z)\| \le |F|_{\varphi,\rho}$ under explicit `BddAbove`. -/
theorem norm_le_stripSupNorm {n : ℕ} {ρ : ℝ} {F : (Fin n → ℂ) → ℂ}
    (hbdd : BddAbove ((fun z ↦ ‖F z‖) '' beamStrip n ρ)) {z : Fin n → ℂ} (hz : z ∈ beamStrip n ρ) :
    ‖F z‖ ≤ stripSupNorm n ρ F := le_csSup hbdd ⟨z, hz, rfl⟩

/-- Least-upper-bound inequality $|F|_{\varphi,\rho} \le M$ for $\rho \ge 0$. -/
theorem stripSupNorm_le {n : ℕ} {ρ M : ℝ} (hρ : 0 ≤ ρ) {F : (Fin n → ℂ) → ℂ}
    (hF : ∀ z ∈ beamStrip n ρ, ‖F z‖ ≤ M) : stripSupNorm n ρ F ≤ M :=
  csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_beamStrip hρ⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact hF z hz)

/-- Nonnegativity $0 \le |F|_{\varphi,\rho}$ for $\rho \ge 0$ under explicit `BddAbove`. -/
theorem stripSupNorm_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {F : (Fin n → ℂ) → ℂ}
    (hbdd : BddAbove ((fun z ↦ ‖F z‖) '' beamStrip n ρ)) : 0 ≤ stripSupNorm n ρ F :=
  (norm_nonneg (F 0)).trans (norm_le_stripSupNorm hbdd (zero_mem_beamStrip hρ))

/-- Homogeneous order-$l$ strip maximum norm
$|\mathrm{D}^l F|_{\varphi,\rho} = \sum_{|\alpha| = l} |\mathrm{D}^\alpha F|_{\varphi,\rho}$. -/
noncomputable def stripOrderMaxNorm (n : ℕ) (ρ : ℝ) (l : ℕ) (F : (Fin n → ℂ) → ℂ) : ℝ :=
  ∑ α ∈ multiIndicesOfOrder n l, stripSupNorm n ρ (iteratedCoordDeriv α F)

lemma stripOrderMaxNorm_def (n : ℕ) (ρ : ℝ) (l : ℕ) (F : (Fin n → ℂ) → ℂ) :
    stripOrderMaxNorm n ρ l F =
      ∑ α ∈ multiIndicesOfOrder n l, stripSupNorm n ρ (iteratedCoordDeriv α F) := rfl

@[simp, grind =] lemma stripOrderMaxNorm_zero (n : ℕ) (ρ : ℝ) (F : (Fin n → ℂ) → ℂ) :
    stripOrderMaxNorm n ρ 0 F = stripSupNorm n ρ F := by simp [stripOrderMaxNorm_def]

/-- Cumulative order-$m$ strip maximum norm
$|F|_{\varphi,\rho,m} = \sum_{l = 0}^m |\mathrm{D}^l F|_{\varphi,\rho}$. -/
noncomputable def stripMaxNorm (n : ℕ) (ρ : ℝ) (m : ℕ) (F : (Fin n → ℂ) → ℂ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), stripOrderMaxNorm n ρ l F

lemma stripMaxNorm_def (n : ℕ) (ρ : ℝ) (m : ℕ) (F : (Fin n → ℂ) → ℂ) :
    stripMaxNorm n ρ m F = ∑ l ∈ Finset.range (m + 1), stripOrderMaxNorm n ρ l F := rfl

@[simp, grind =] lemma stripMaxNorm_zero (n : ℕ) (ρ : ℝ) (F : (Fin n → ℂ) → ℂ) :
    stripMaxNorm n ρ 0 F = stripSupNorm n ρ F := by simp [stripMaxNorm_def]

/-- Monotonicity $|\mathrm{D}^l F|_{\varphi,\rho} \le |F|_{\varphi,\rho,m}$ for $l \le m$ when all
derivatives up to order $m$ are bounded on the strip. -/
theorem stripOrderMaxNorm_le_stripMaxNorm {n l m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : l ≤ m)
    {F : (Fin n → ℂ) → ℂ} (hbdd : ∀ k ≤ m, ∀ α ∈ multiIndicesOfOrder n k,
      BddAbove ((fun z ↦ ‖iteratedCoordDeriv α F z‖) '' beamStrip n ρ)) :
    stripOrderMaxNorm n ρ l F ≤ stripMaxNorm n ρ m F :=
  Finset.single_le_sum (f := fun k ↦ stripOrderMaxNorm n ρ k F)
    (fun k hk ↦ Finset.sum_nonneg fun α hα ↦
      stripSupNorm_nonneg hρ (hbdd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) α hα))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

end StripMaxNormDefs

/-! ### Part 3 — First inequality: strip maximum norm bounded by analytic-Sobolev norm -/

section FirstInequality

private lemma update_add_ofReal_mem_beamStrip {n : ℕ} {ρ : ℝ} {z : Fin n → ℂ}
    (hz : z ∈ beamStrip n ρ) (i : Fin n) (t : ℝ) :
    Function.update z i (z i + (t : ℂ)) ∈ beamStrip n ρ := by
  rw [mem_beamStrip_iff] at hz ⊢; intro j
  by_cases hj : j = i <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]

private lemma coordStripDeriv_tsum_step {n m : ℕ} {ρ s₁ : ℝ} (hs₁ : (n : ℝ) / 2 < s₁)
    (u : BeamAngleSpace n ρ ((m : ℝ) + s₁)) (i : Fin n) {r : ℕ} (hr : r < m)
    {c : (Fin n → ℤ) → ℂ} (hc : ∀ k, ‖c k‖ ≤ ‖u.coeff k‖ * angleBracket k ^ (r : ℝ))
    {F : (Fin n → ℂ) → ℂ}
    (hF : Set.EqOn F (fun z ↦ ∑' k : Fin n → ℤ, c k * complexTorusExp k z) (beamStrip n ρ)) :
    (∀ k, ‖c k * (Complex.I * (k i : ℂ))‖ ≤ ‖u.coeff k‖ * angleBracket k ^ ((r + 1 : ℕ) : ℝ)) ∧
      Set.EqOn (coordStripDeriv i F)
        (fun z ↦ ∑' k : Fin n → ℤ, (c k * (Complex.I * (k i : ℂ))) * complexTorusExp k z)
        (beamStrip n ρ) := by
  have hc' : ∀ k, ‖c k * (Complex.I * (k i : ℂ))‖ ≤
      ‖u.coeff k‖ * angleBracket k ^ ((r + 1 : ℕ) : ℝ) := fun k ↦ by
    have h1 : |(k i : ℝ)| ≤ (intL1Norm k : ℝ) := by
      rw [cast_intL1Norm]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j : ℝ)) (Finset.mem_univ i)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Nat.cast_add,
      Nat.cast_one, Real.rpow_add (angleBracket_pos k), Real.rpow_one, ← mul_assoc]
    exact mul_le_mul (hc k) (h1.trans (intL1Norm_le_angleBracket k)) (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (angleBracket_pos k).le _))
  refine ⟨hc', fun z hz ↦ ?_⟩
  obtain ⟨hsum_m, _⟩ := weighted_coeff_tsum_le hs₁ u
  have hfun := funext fun t : ℝ ↦ hF (update_add_ofReal_mem_beamStrip hz i t)
  let g : (Fin n → ℤ) → ℝ → ℂ := fun k t ↦
    c k * complexTorusExp k (Function.update z i (z i + (t : ℂ)))
  let g' : (Fin n → ℤ) → ℝ → ℂ := fun k t ↦
    (c k * (Complex.I * (k i : ℂ))) * complexTorusExp k (Function.update z i (z i + (t : ℂ)))
  have hg_d : ∀ k t, HasDerivAt (g k) (g' k t) t := fun k t ↦ by
    simpa [g, g', mul_assoc] using (hasDerivAt_complexTorusExp_line i k z t).const_mul (c k)
  have hbd : ∀ {d : ℕ} {a : (Fin n → ℤ) → ℂ}, d ≤ m →
      (∀ k, ‖a k‖ ≤ ‖u.coeff k‖ * angleBracket k ^ (d : ℝ)) → ∀ k (t : ℝ),
      ‖a k * complexTorusExp k (Function.update z i (z i + (t : ℂ)))‖ ≤
        ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ) :=
    fun {d a} hdm ha k t ↦ by
      have hbr := (ha k).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket k) (Nat.cast_le.mpr hdm))
        (norm_nonneg _))
      rw [norm_mul]
      exact (mul_le_mul hbr
        (norm_complexTorusExp_le_of_mem_beamStrip (update_add_ofReal_mem_beamStrip hz i t))
        (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (angleBracket_pos k).le _))).trans_eq (by ring)
  have hg0 : Summable fun k ↦ g k 0 := .of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbd hr.le hc k 0) hsum_m
  rw [coordStripDeriv_def, hfun]
  simpa [g, g', Function.update_self] using
    (hasDerivAt_tsum hsum_m hg_d (hbd (Nat.succ_le_of_lt hr) hc') hg0 0).deriv

private lemma evalAngleStrip_deriv_spec {n m : ℕ} {ρ s₁ : ℝ} (hs₁ : (n : ℝ) / 2 < s₁)
    (u : BeamAngleSpace n ρ ((m : ℝ) + s₁)) {α : Fin n → ℕ} (hα : ∑ i : Fin n, α i ≤ m) :
    (∀ k, ‖u.coeff k * ∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)‖ ≤
      ‖u.coeff k‖ * angleBracket k ^ (m : ℝ)) ∧
    Set.EqOn (iteratedCoordDeriv α (evalAngleStrip u))
      (fun z ↦ ∑' k : Fin n → ℤ,
        u.coeff k * (∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)) * complexTorusExp k z)
      (beamStrip n ρ) := by
  have hiter : ∀ (i : Fin n) (s r₀ : ℕ), r₀ + s ≤ m →
      ∀ {c : (Fin n → ℤ) → ℂ} {F : (Fin n → ℂ) → ℂ},
        (∀ k, ‖c k‖ ≤ ‖u.coeff k‖ * angleBracket k ^ (r₀ : ℝ)) →
        Set.EqOn F (fun w ↦ ∑' k : Fin n → ℤ, c k * complexTorusExp k w) (beamStrip n ρ) →
        (∀ k, ‖c k * (Complex.I * (k i : ℂ)) ^ s‖ ≤
          ‖u.coeff k‖ * angleBracket k ^ ((r₀ + s : ℕ) : ℝ)) ∧
        Set.EqOn ((coordStripDeriv i)^[s] F)
          (fun w ↦ ∑' k : Fin n → ℤ, (c k * (Complex.I * (k i : ℂ)) ^ s) * complexTorusExp k w)
          (beamStrip n ρ) := fun i s ↦ by
    induction s with
    | zero =>
        intro r₀ _ c F hc hF
        simp only [Nat.add_zero, pow_zero, mul_one, Function.iterate_zero_apply]; exact ⟨hc, hF⟩
    | succ s ih =>
        intro r₀ hrs c F hc hF; obtain ⟨hc1, hF1⟩ := ih r₀ (by omega) hc hF
        obtain ⟨hc2, hF2⟩ := coordStripDeriv_tsum_step hs₁ u i (r := r₀ + s) (by omega) hc1 hF1
        refine ⟨fun k ↦ by simpa [pow_succ, mul_assoc, Nat.add_assoc] using hc2 k, ?_⟩
        rw [Function.iterate_succ_apply']
        exact hF2.trans fun _ _ ↦ tsum_congr fun k ↦ by rw [pow_succ]; ring
  have hfold : ∀ L : List (Fin n), (L.map α).sum ≤ m →
      (∀ k, ‖u.coeff k * (L.map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod‖ ≤
        ‖u.coeff k‖ * angleBracket k ^ (((L.map α).sum : ℕ) : ℝ)) ∧
      Set.EqOn (L.foldr (fun i G ↦ (coordStripDeriv i)^[α i] G) (evalAngleStrip u))
        (fun w ↦ ∑' k : Fin n → ℤ,
          (u.coeff k * (L.map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod) *
            complexTorusExp k w) (beamStrip n ρ) := fun L ↦ by
    induction L with
    | nil => intro _; exact ⟨fun k ↦ by simp, fun _ _ ↦ by simp [evalAngleStrip_def]⟩
    | cons i L ih =>
        intro hL; simp only [List.map_cons, List.sum_cons] at hL
        obtain ⟨hcL, hFL⟩ := ih (by omega)
        obtain ⟨hcS, hFS⟩ := hiter i (α i) (L.map α).sum (by omega) hcL hFL
        refine ⟨fun k ↦ ?_, fun _ hz ↦ (hFS hz).trans (tsum_congr fun _ ↦ by
          simp only [List.map_cons, List.prod_cons]; ring)⟩
        have heq1 : u.coeff k * (List.map (fun j ↦ (Complex.I * (k j : ℂ)) ^ (α j)) (i :: L)).prod =
            (u.coeff k * (L.map fun j ↦ (Complex.I * (k j : ℂ)) ^ (α j)).prod) *
              (Complex.I * (k i : ℂ)) ^ (α i) := by simp only [List.map_cons, List.prod_cons]; ring
        rw [heq1, show (List.map α (i :: L)).sum = (L.map α).sum + α i by
          simp [List.map_cons, List.sum_cons, add_comm]]
        exact hcS k
  have hL_eq : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := (Fin.sum_univ_def α).symm
  obtain ⟨hc, hF⟩ := hfold (List.finRange n) (hL_eq.trans_le hα)
  refine ⟨fun k ↦ ?_, by simpa [iteratedCoordDeriv_def, Fin.prod_univ_def] using hF⟩
  have hc' := hc k; rw [hL_eq, ← Fin.prod_univ_def] at hc'
  exact hc'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket k) (Nat.cast_le.mpr hα)) (norm_nonneg _))

/-- Term-by-term multi-index horizontal differentiation of `evalAngleStrip` everywhere on
`beamStrip n ρ` for $u \in H^{\rho, m + s_1}_\varphi$ with $s_1 > n / 2$ and
$|\alpha| \le m$. -/
theorem iteratedCoordDeriv_evalAngleStrip {n m : ℕ} {ρ s₁ : ℝ} (hs₁ : (n : ℝ) / 2 < s₁)
    (u : BeamAngleSpace n ρ ((m : ℝ) + s₁)) {α : Fin n → ℕ} (hα : ∑ i : Fin n, α i ≤ m)
    {z : Fin n → ℂ} (hz : z ∈ beamStrip n ρ) :
    iteratedCoordDeriv α (evalAngleStrip u) z =
      ∑' k : Fin n → ℤ,
        u.coeff k * (∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)) * complexTorusExp k z :=
  (evalAngleStrip_deriv_spec hs₁ u hα).2 hz

private lemma norm_iteratedCoordDeriv_evalAngleStrip_le {n m : ℕ} {ρ s₁ : ℝ}
    (hs₁ : (n : ℝ) / 2 < s₁) (u : BeamAngleSpace n ρ ((m : ℝ) + s₁))
    {α : Fin n → ℕ} (hα : ∑ i : Fin n, α i ≤ m) {z : Fin n → ℂ} (hz : z ∈ beamStrip n ρ) :
    ‖iteratedCoordDeriv α (evalAngleStrip u) z‖ ≤ torusSupConst n s₁ * ‖u‖ := by
  obtain ⟨hc, hF⟩ := evalAngleStrip_deriv_spec hs₁ u hα
  obtain ⟨hsum_m, hle_m⟩ := weighted_coeff_tsum_le hs₁ u
  have hterm : ∀ k : Fin n → ℤ,
      ‖u.coeff k * (∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)) * complexTorusExp k z‖ ≤
        ‖u.coeff k‖ * Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ) := fun k ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hc k) (norm_complexTorusExp_le_of_mem_beamStrip hz) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (angleBracket_pos k).le _))).trans_eq (by ring)
  have hsum_t := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_m
  rw [hF hz]
  exact (norm_tsum_le_tsum_norm hsum_t).trans
    ((Summable.tsum_le_tsum hterm hsum_t hsum_m).trans hle_m)

/-- Explicit `BddAbove` witness for `‖iteratedCoordDeriv α (evalAngleStrip u) ·‖` on
`beamStrip n ρ` when $|\alpha| \le m$ and $s_1 > n / 2$. -/
theorem bddAbove_norm_iteratedCoordDeriv_evalAngleStrip {n m : ℕ} {ρ s₁ : ℝ}
    (hs₁ : (n : ℝ) / 2 < s₁) (u : BeamAngleSpace n ρ ((m : ℝ) + s₁))
    {α : Fin n → ℕ} (hα : ∑ i : Fin n, α i ≤ m) :
    BddAbove ((fun z ↦ ‖iteratedCoordDeriv α (evalAngleStrip u) z‖) '' beamStrip n ρ) :=
  ⟨torusSupConst n s₁ * ‖u‖, by
    rintro _ ⟨z, hz, rfl⟩; exact norm_iteratedCoordDeriv_evalAngleStrip_le hs₁ u hα hz⟩

/-- First inequality of the Sobolev–strip-maximum norm comparison: for $\rho \ge 0$, $m \in
\mathbb{N}$, and $s_1 > n / 2$, there exists $C > 0$ such that
$|u|_{\varphi,\rho,m} \le C \|u\|_{\varphi,\rho,m+s_1}$ for all $u \in H^{\rho,m+s_1}_\varphi$. -/
theorem stripMaxNorm_evalAngleStrip_le {n m : ℕ} {ρ s₁ : ℝ} (hρ : 0 ≤ ρ)
    (hs₁ : (n : ℝ) / 2 < s₁) :
    ∃ C > 0, ∀ u : BeamAngleSpace n ρ ((m : ℝ) + s₁),
      stripMaxNorm n ρ m (evalAngleStrip u) ≤ C * ‖u‖ := by
  set N : ℕ := ∑ l ∈ Finset.range (m + 1), (multiIndicesOfOrder n l).card
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le (by simp : 0 < (multiIndicesOfOrder n 0).card)
    (Finset.single_le_sum (f := fun l ↦ (multiIndicesOfOrder n l).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  refine ⟨(N : ℝ) * torusSupConst n s₁,
    mul_pos (Nat.cast_pos.mpr hN_pos) (torusSupConst_pos hs₁), fun u ↦ ?_⟩
  rw [stripMaxNorm_def]
  calc ∑ l ∈ Finset.range (m + 1), stripOrderMaxNorm n ρ l (evalAngleStrip u)
      ≤ ∑ l ∈ Finset.range (m + 1),
          ((multiIndicesOfOrder n l).card : ℝ) * (torusSupConst n s₁ * ‖u‖) :=
        Finset.sum_le_sum fun l hl ↦ (Finset.sum_le_sum fun α hα ↦ stripSupNorm_le hρ fun _ hz ↦
          norm_iteratedCoordDeriv_evalAngleStrip_le hs₁ u
            (by
              rw [mem_multiIndicesOfOrder_iff.mp hα]
              exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hz).trans_eq (by simp)
    _ = ((N : ℝ) * torusSupConst n s₁) * ‖u‖ := by rw [← Finset.sum_mul, ← Nat.cast_sum]; ring

end FirstInequality

/-! ### Part 4 — Torus restriction, contour-shift decay, and second inequality -/

section SecondInequality

/-- Coordinatewise lift $\mathbb{T}^n \to [0, 2\pi)^n \subset \mathbb{R}^n$ via
`AddCircle.equivIco (2 * Real.pi) 0`. -/
noncomputable def torusLift {n : ℕ} (φ : TwoPiTorus n) : Fin n → ℝ :=
  fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (φ i) : ℝ)

lemma torusLift_def {n : ℕ} (φ : TwoPiTorus n) :
    torusLift φ = fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (φ i) : ℝ) := rfl

@[simp, grind =] lemma torusLift_apply {n : ℕ} (φ : TwoPiTorus n) (i : Fin n) :
    torusLift φ i = (AddCircle.equivIco (2 * Real.pi) 0 (φ i) : ℝ) := rfl

private lemma ofRealVec_eq_torusLift_add_lattice {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ m : Fin n → ℤ,
      ofRealVec x.ofLp = ofRealVec (torusLift (toTwoPiTorus x)) + twoPiLatticeComplex m := by
  refine ⟨fun i ↦ ⌊x.ofLp i / (2 * Real.pi)⌋, ?_⟩
  ext i; simp only [ofRealVec_apply, Pi.add_apply, twoPiLatticeComplex_apply, torusLift_apply,
    toTwoPiTorus_apply]
  have hfract := AddCircle.coe_equivIco_mk_apply (p := 2 * Real.pi) (x.ofLp i)
  have hreal : (AddCircle.equivIco (2 * Real.pi) 0 (x.ofLp i : AddCircle (2 * Real.pi)) : ℝ) +
      2 * Real.pi * (⌊x.ofLp i / (2 * Real.pi)⌋ : ℝ) = x.ofLp i := by
    change (AddCircle.equivIco (2 * Real.pi) 0 (QuotientAddGroup.mk (x.ofLp i)) : ℝ) + _ = _
    rw [hfract, Int.fract]; field_simp [Real.two_pi_pos.ne']; ring
  exact_mod_cast hreal.symm

/-- Restriction of $F : \mathbb{C}^n \to \mathbb{C}$ to $\mathbb{T}^n$ via `torusLift`. -/
noncomputable def torusRestriction {n : ℕ} (F : (Fin n → ℂ) → ℂ) (φ : TwoPiTorus n) : ℂ :=
  F (ofRealVec (torusLift φ))

lemma torusRestriction_def {n : ℕ} (F : (Fin n → ℂ) → ℂ) (φ : TwoPiTorus n) :
    torusRestriction F φ = F (ofRealVec (torusLift φ)) := rfl

@[simp, grind =] lemma torusRestriction_apply {n : ℕ} (F : (Fin n → ℂ) → ℂ) (φ : TwoPiTorus n) :
    torusRestriction F φ = F (ofRealVec (torusLift φ)) := rfl

/-- Agreement `torusRestriction F (toTwoPiTorus x) = F (ofRealVec x.ofLp)` under
$2\pi\mathbb{Z}^n$-periodicity on $U \supseteq \mathbb{T}^n_\rho$ ($\rho \ge 0$). -/
theorem torusRestriction_toTwoPiTorus {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    (hρ : 0 ≤ ρ) (hU_sub : beamStrip n ρ ⊆ U) (hper : IsTwoPiPeriodicOnC F U)
    (x : EuclideanSpace ℝ (Fin n)) :
    torusRestriction F (toTwoPiTorus x) = F (ofRealVec x.ofLp) := by
  obtain ⟨m, hm⟩ := ofRealVec_eq_torusLift_add_lattice x
  have hmem : ofRealVec (torusLift (toTwoPiTorus x)) ∈ U :=
    hU_sub (mem_beamStrip_iff.mpr fun _ ↦ by simp [ofRealVec_apply, hρ])
  rw [torusRestriction_def, hm, isTwoPiPeriodicOnC_iff.mp hper _ hmem m]

/-- Continuity of `torusRestriction F` on $\mathbb{T}^n$. -/
theorem continuous_torusRestriction {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    (hρ : 0 ≤ ρ) (hU_sub : beamStrip n ρ ⊆ U) (hcont : ContinuousOn F U)
    (hper : IsTwoPiPeriodicOnC F U) : Continuous (torusRestriction F) := by
  rw [continuous_iff_continuousAt]; intro φ₀
  let a : Fin n → ℝ := fun i ↦ torusLift φ₀ i + Real.pi
  let liftA : TwoPiTorus n → (Fin n → ℝ) :=
    fun φ i ↦ (AddCircle.equivIco (2 * Real.pi) (a i) (φ i) : ℝ)
  have hne : ∀ i : Fin n, φ₀ i ≠ (a i : AddCircle (2 * Real.pi)) := fun i heq ↦ by
    have hcoe0 : (torusLift φ₀ i : AddCircle (2 * Real.pi)) = φ₀ i := AddCircle.coe_equivIco
    have hadd : ((a i : ℝ) : AddCircle (2 * Real.pi)) =
        φ₀ i + (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [show a i = torusLift φ₀ i + Real.pi from rfl,
        QuotientAddGroup.mk_add (AddSubgroup.zmultiples (2 * Real.pi)), hcoe0]
    have hpi0 : (Real.pi : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa using add_left_cancel ((heq.trans hadd).symm.trans (add_zero (φ₀ i)).symm)
    exact Real.pi_ne_zero ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := (0 : ℝ)) ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hpi0)
  have hcont_liftA : ContinuousAt liftA φ₀ := continuousAt_pi.mpr fun i ↦
    (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco (2 * Real.pi) (a i) (hne i))).comp_of_eq
      ((continuous_apply i).continuousAt (x := φ₀)) rfl
  have heq_fn : torusRestriction F = fun φ ↦ F (ofRealVec (liftA φ)) := by
    ext φ
    have hto : toTwoPiTorus (WithLp.toLp 2 (liftA φ)) = φ := by
      ext i; simp only [toTwoPiTorus_apply, liftA]; exact AddCircle.coe_equivIco
    simpa [hto] using torusRestriction_toTwoPiTorus hρ hU_sub hper (WithLp.toLp 2 (liftA φ))
  rw [heq_fn]
  have hmem_all : ∀ φ : TwoPiTorus n, ofRealVec (liftA φ) ∈ U := fun _ ↦
    hU_sub (mem_beamStrip_iff.mpr fun _ ↦ by simp [ofRealVec_apply, hρ])
  exact (hcont _ (hmem_all φ₀)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((ofRealVecCLM (Fin n)).continuous.continuousAt.comp hcont_liftA)
      (Eventually.of_forall hmem_all))

/-- Automatic boundedness of $\|F\|$ on `beamStrip n ρ` for any continuous
$2\pi\mathbb{Z}^n$-periodic function on $U \supseteq \mathbb{T}^n_\rho$. -/
theorem bddAbove_norm_beamStrip_of_periodic {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_sub : beamStrip n ρ ⊆ U) (hcont : ContinuousOn F U)
    (hper : IsTwoPiPeriodicOnC F U) : BddAbove ((fun z ↦ ‖F z‖) '' beamStrip n ρ) := by
  let box : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.univ.pi fun _ : Fin n ↦ Set.Icc 0 (2 * Real.pi)) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-ρ) ρ)
  let emb : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℂ) :=
    fun p i ↦ (p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I
  have hemb_cont : Continuous emb := continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
        continuous_const)
  have hK_comp : IsCompact (emb '' box) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image hemb_cont
  have hK_sub : emb '' box ⊆ U := by
    rintro _ ⟨⟨_, y⟩, ⟨_, hy⟩, rfl⟩
    exact hU_sub (mem_beamStrip_iff.mpr fun i ↦ by simpa [emb, abs_le] using hy i (Set.mem_univ i))
  refine (hK_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hcont.mono hK_sub))).bddAbove.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  let m : Fin n → ℤ := fun i ↦ ⌊(z i).re / (2 * Real.pi)⌋
  let x₀ : Fin n → ℝ := fun i ↦ (z i).re - 2 * Real.pi * (m i : ℝ)
  let y₀ : Fin n → ℝ := fun i ↦ (z i).im
  have hx₀ : ∀ i : Fin n, x₀ i ∈ Set.Icc 0 (2 * Real.pi) := fun i ↦ by
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le ((z i).re / (2 * Real.pi))) hpi.le
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((z i).re / (2 * Real.pi))) hpi
    rw [mul_div_cancel₀ _ hpi.ne'] at h1 h2
    exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hw_mem : emb (x₀, y₀) ∈ emb '' box :=
    ⟨(x₀, y₀), ⟨fun i _ ↦ hx₀ i, fun i _ ↦ abs_le.mp (mem_beamStrip_iff.mp hz i)⟩, rfl⟩
  have hz_eq : z = emb (x₀, y₀) + twoPiLatticeComplex m := by
    ext i; apply Complex.ext <;> simp [emb, x₀, y₀, twoPiLatticeComplex_apply]
  exact ⟨emb (x₀, y₀), hw_mem, by
    change ‖F (emb (x₀, y₀))‖ = ‖F z‖
    rw [hz_eq, isTwoPiPeriodicOnC_iff.mp hper _ (hK_sub hw_mem) m]⟩

/-- Normalized Haar Fourier coefficient
$F_k = (2\pi)^{-n} \int_{\mathbb{T}^n} F(\varphi) \overline{e^{\mathrm{i} k \cdot \varphi}}
\,\mathrm{d}\varphi$. -/
noncomputable def fourierCoeffStrip {n : ℕ} (F : (Fin n → ℂ) → ℂ) (k : Fin n → ℤ) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℂ) *
    ∫ φ : TwoPiTorus n, torusRestriction F φ * star (torusFourier k φ)

lemma fourierCoeffStrip_def {n : ℕ} (F : (Fin n → ℂ) → ℂ) (k : Fin n → ℤ) :
    fourierCoeffStrip F k = (((2 * Real.pi) ^ n)⁻¹ : ℂ) *
      ∫ φ : TwoPiTorus n, torusRestriction F φ * star (torusFourier k φ) := rfl

private lemma star_torusFourier_eq_complexTorusExp_neg {n : ℕ} (k : Fin n → ℤ)
    (φ : TwoPiTorus n) :
    star (torusFourier k φ) = complexTorusExp (-k) (ofRealVec (torusLift φ)) := by
  have hcoe : toTwoPiTorus (WithLp.toLp 2 (torusLift φ)) = φ := by
    ext i; simp only [toTwoPiTorus_apply, torusLift_apply]; exact AddCircle.coe_equivIco
  have h1 := complexTorusExp_ofRealVec_eq_torusFourier (-k) (WithLp.toLp 2 (torusLift φ))
  rw [WithLp.ofLp_toLp, hcoe, torusFourier_neg] at h1; exact h1.symm

private lemma integral_torusRestriction_shift_split {m : ℕ} {ρ : ℝ}
    {U : Set (Fin (m + 1) → ℂ)} {G : (Fin (m + 1) → ℂ) → ℂ}
    (hU_sub : beamStrip (m + 1) ρ ⊆ U) (hcont : ContinuousOn G U) (hper : IsTwoPiPeriodicOnC G U)
    {p : Fin (m + 1) → ℂ} (hp : p ∈ beamStrip (m + 1) ρ) (j : Fin (m + 1)) :
    (∫ φ : TwoPiTorus (m + 1), torusRestriction (fun z ↦ G (z + p)) φ) =
      ∫ ψ : TwoPiTorus m, ∫ t in (0 : ℝ)..(2 * Real.pi),
        G (Function.update (ofRealVec (j.insertNth 0 (torusLift ψ)) + p) j ((t : ℂ) + p j)) := by
  have hsub : beamStrip (m + 1) 0 ⊆ {z | z + p ∈ U} := fun z hz ↦
    hU_sub (mem_beamStrip_iff.mpr fun i ↦ by
      simpa [abs_nonpos_iff.mp (mem_beamStrip_iff.mp hz i)] using mem_beamStrip_iff.mp hp i)
  have hper_p : IsTwoPiPeriodicOnC (fun z ↦ G (z + p)) {z | z + p ∈ U} :=
    isTwoPiPeriodicOnC_iff.mpr fun z hz l ↦ by
      rw [show (z + twoPiLatticeComplex l) + p = (z + p) + twoPiLatticeComplex l by abel]
      exact isTwoPiPeriodicOnC_iff.mp hper _ hz l
  have hH : Continuous (torusRestriction (fun z ↦ G (z + p))) :=
    continuous_torusRestriction le_rfl hsub
      (hcont.comp (continuous_id.add continuous_const).continuousOn fun _ hz ↦ hz) hper_p
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ (volume : Measure (AddCircle (2 * Real.pi)))) j).symm
  have hcont_ins : Continuous (fun q : AddCircle (2 * Real.pi) × TwoPiTorus m ↦
      torusRestriction (fun z ↦ G (z + p)) (j.insertNth q.1 q.2)) :=
    hH.comp (continuous_pi fun i ↦ j.succAboveCases
      (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
      (fun r ↦ by
        simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply r).comp continuous_snd)
      i)
  have hint : Integrable (fun q : AddCircle (2 * Real.pi) × TwoPiTorus m ↦
      torusRestriction (fun z ↦ G (z + p)) (j.insertNth q.1 q.2))
      ((volume : Measure (AddCircle (2 * Real.pi))).prod (volume : Measure (TwoPiTorus m))) :=
    hcont_ins.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (hmp.integral_comp' _).symm.trans ((MeasureTheory.integral_prod_symm _ hint).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
  have hpre : (∫ θ : AddCircle (2 * Real.pi),
      torusRestriction (fun z ↦ G (z + p)) (j.insertNth θ ψ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        torusRestriction (fun z ↦ G (z + p)) (j.insertNth (t : AddCircle (2 * Real.pi)) ψ) := by
    simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ torusRestriction (fun z ↦ G (z + p)) (j.insertNth θ ψ))).symm
  refine hpre.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hto : j.insertNth (t : AddCircle (2 * Real.pi)) ψ =
      toTwoPiTorus (WithLp.toLp 2 (j.insertNth t (torusLift ψ))) := by
    ext i; refine j.succAboveCases (by simp [toTwoPiTorus_apply]) (fun r ↦ ?_) i
    simp only [Fin.insertNth_apply_succAbove, toTwoPiTorus_apply, torusLift_apply]
    exact AddCircle.coe_equivIco.symm
  rw [hto, torusRestriction_toTwoPiTorus le_rfl hsub hper_p]; dsimp only [WithLp.ofLp_toLp]
  congr 1; ext i; by_cases hi : i = j
  · subst hi; simp [ofRealVec_apply]
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hi; subst hr; simp [ofRealVec_apply]

private lemma update_add_twoPi_eq_add_lattice {n : ℕ} (z : Fin n → ℂ) (j : Fin n) (ζ : ℂ) :
    Function.update z j (ζ + (2 * Real.pi : ℂ)) =
      Function.update z j ζ + twoPiLatticeComplex (Pi.single j 1) := by
  ext i; by_cases hi : i = j <;> [subst hi; skip] <;>
    simp [Function.update_of_ne, twoPiLatticeComplex_apply, Pi.single_eq_of_ne, *]

private lemma abs_le_of_mem_uIcc_zero {b y : ℝ} (hy : y ∈ Set.uIcc (0 : ℝ) b) : |y| ≤ |b| := by
  rcases le_total 0 b with h0 | h0
  · rw [Set.uIcc_of_le h0] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h0]; exact hy.2
  · rw [Set.uIcc_of_ge h0] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos h0]; linarith [hy.1]

private lemma intervalIntegral_shift_im_twoPi {ρ η : ℝ} (hη : |η| ≤ ρ) {V : Set ℂ}
    (hV_open : IsOpen V) (hV_sub : {ζ : ℂ | |ζ.im| ≤ ρ} ⊆ V) {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ V) (hΦ_per : ∀ ζ ∈ V, Φ (ζ + (2 * Real.pi : ℂ)) = Φ ζ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Φ (t : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Φ ((t : ℂ) + (η : ℂ) * Complex.I) := by
  let w : ℂ := ((2 * Real.pi : ℝ) : ℂ) + (η : ℂ) * Complex.I
  have hw_re : w.re = 2 * Real.pi := by simp [w]
  have hw_im : w.im = η := by simp [w]
  have hrect_diff : DifferentiableOn ℂ Φ (Set.uIcc (0 : ℂ).re w.re ×ℂ Set.uIcc (0 : ℂ).im w.im) :=
    fun ζ hζ ↦ (hΦ_diff.differentiableAt (hV_open.mem_nhds (hV_sub <|
      (abs_le_of_mem_uIcc_zero (by simpa [hw_im] using hζ.2)).trans hη))).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ 0 w hrect_diff
  have hvert : (∫ s in (0 : ℝ)..w.im, Φ ((w.re : ℂ) + (s : ℂ) * Complex.I)) =
      ∫ s in (0 : ℝ)..w.im, Φ (((0 : ℂ).re : ℂ) + (s : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [hw_im] at hs
      have hmem : (s : ℂ) * Complex.I ∈ V :=
        hV_sub (by simpa using (abs_le_of_mem_uIcc_zero hs).trans hη)
      have hcast : ((w.re : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by rw [hw_re]; push_cast; rfl
      simpa [hcast, add_comm ((2 * Real.pi : ℂ))] using hΦ_per _ hmem
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero,
    zero_add] at hrect hvert
  rw [hvert, add_sub_cancel_right] at hrect; simpa [hw_re, hw_im] using sub_eq_zero.mp hrect

private lemma integral_shifted_torusLift_step {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)}
    {G : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ G U) (hper : IsTwoPiPeriodicOnC G U)
    {q : Fin n → ℂ} (hq : q ∈ beamStrip n ρ) (j : Fin n) (hqj : q j = 0) {η : ℝ} (hη : |η| ≤ ρ) :
    (∫ φ : TwoPiTorus n, torusRestriction (fun z ↦ G (z + q)) φ) =
      ∫ φ : TwoPiTorus n,
        torusRestriction (fun z ↦ G (z + Function.update q j ((η : ℂ) * Complex.I))) φ := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
      have hq' : Function.update q j ((η : ℂ) * Complex.I) ∈ beamStrip (m + 1) ρ := by
        rw [mem_beamStrip_iff] at hq ⊢; intro i
        by_cases hi : i = j <;> [subst hi; skip] <;>
          [simpa using hη; simpa [Function.update_of_ne hi] using hq i]
      rw [integral_torusRestriction_shift_split hU_sub hdiff.continuousOn hper hq j,
        integral_torusRestriction_shift_split hU_sub hdiff.continuousOn hper hq' j]
      refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
      let zBase : Fin (m + 1) → ℂ := ofRealVec (j.insertNth 0 (torusLift ψ)) + q
      let V : Set ℂ := {ζ : ℂ | Function.update zBase j ζ ∈ U}
      have hV_open : IsOpen V := hU_open.preimage (continuous_update_comp zBase j continuous_id')
      have hV_sub : {ζ : ℂ | |ζ.im| ≤ ρ} ⊆ V := fun ζ hζ ↦ hU_sub (mem_beamStrip_iff.mpr fun i ↦ by
        by_cases hi : i = j
        · subst hi; simpa using hζ
        · simpa [Function.update_of_ne hi, zBase, ofRealVec_apply] using mem_beamStrip_iff.mp hq i)
      have hΦ_diff : DifferentiableOn ℂ (fun ζ ↦ G (Function.update zBase j ζ)) V := fun ζ hζ ↦
        ((hdiff.differentiableAt (hU_open.mem_nhds hζ)).comp ζ
          (hasDerivAt_update_id zBase j ζ).differentiableAt).differentiableWithinAt
      have hΦ_per : ∀ ζ ∈ V, G (Function.update zBase j (ζ + (2 * Real.pi : ℂ))) =
          G (Function.update zBase j ζ) := fun ζ hζ ↦ by
        rw [update_add_twoPi_eq_add_lattice, isTwoPiPeriodicOnC_iff.mp hper _ hζ (Pi.single j 1)]
      refine Eq.trans ?_
        ((intervalIntegral_shift_im_twoPi hη hV_open hV_sub hΦ_diff hΦ_per).trans ?_)
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_; rw [hqj, add_zero]
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 1; ext i; by_cases hi : i = j <;> [subst hi; skip] <;>
          simp [zBase, Function.update_of_ne, *]

/-- Contour-shift invariance of `fourierCoeffStrip` under shifting by $\mathrm{i} y$
with $|y_i| \le \rho$. -/
theorem fourierCoeffStrip_eq_shifted {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (k : Fin n → ℤ)
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, |y i| ≤ ρ) :
    fourierCoeffStrip F k = (((2 * Real.pi) ^ n)⁻¹ : ℂ) * ∫ φ : TwoPiTorus n,
      F (ofRealVec (torusLift φ) + fun i ↦ (y i : ℂ) * Complex.I) *
        complexTorusExp (-k) (ofRealVec (torusLift φ) + fun i ↦ (y i : ℂ) * Complex.I) := by
  classical
  let G : (Fin n → ℂ) → ℂ := fun z ↦ F z * complexTorusExp (-k) z
  have hG_diff : DifferentiableOn ℂ G U :=
    hdiff.mul (differentiable_complexTorusExp (-k)).differentiableOn
  have hG_per : IsTwoPiPeriodicOnC G U := isTwoPiPeriodicOnC_iff.mpr fun z hz m ↦ by
    simp only [G, isTwoPiPeriodicOnC_iff.mp hper z hz m]
    exact congr_arg (F z * ·) (complexTorusExp_add_twoPiLatticeComplex (-k) m z)
  let qSet : Finset (Fin n) → (Fin n → ℂ) := fun S i ↦ if i ∈ S then (y i : ℂ) * Complex.I else 0
  have hq_mem : ∀ S, qSet S ∈ beamStrip n ρ := fun S ↦ mem_beamStrip_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S <;> [simpa [qSet, hi] using hy i; simpa [qSet, hi] using hρ]
  have hS : ∀ S : Finset (Fin n), (∫ φ : TwoPiTorus n, torusRestriction (fun z ↦ G (z + 0)) φ) =
      ∫ φ : TwoPiTorus n, torusRestriction (fun z ↦ G (z + qSet S)) φ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert j S hj ih =>
        rw [ih]
        have hupd : Function.update (qSet S) j ((y j : ℂ) * Complex.I) = qSet (insert j S) := by
          ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [qSet, *]
        rw [← hupd]
        exact integral_shifted_torusLift_step hU_open hU_sub hG_diff hG_per (hq_mem S) j
          (by simp [qSet, hj]) (hy j)
  rw [fourierCoeffStrip_def]; congr 1
  have h0 : (fun φ : TwoPiTorus n ↦ torusRestriction F φ * star (torusFourier k φ)) =
      torusRestriction (fun z ↦ G (z + 0)) := by
    ext φ; simp [G, star_torusFourier_eq_complexTorusExp_neg]
  rw [h0, hS Finset.univ]; congr 1; ext φ; simp [G, qSet]

/-- Exponential Fourier decay $\|F_k\| \le |F|_{\varphi,\rho} e^{-\rho |k|_1}$ for $\rho \ge 0$. -/
theorem norm_fourierCoeffStrip_le {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (k : Fin n → ℤ) :
    ‖fourierCoeffStrip F k‖ ≤ stripSupNorm n ρ F * Real.exp (-ρ * (intL1Norm k : ℝ)) := by
  let y : Fin n → ℝ := fun i ↦ if 0 ≤ k i then -ρ else ρ
  have hy : ∀ i : Fin n, |y i| ≤ ρ := fun i ↦ by
    by_cases hi : 0 ≤ k i <;> simp [y, hi, abs_of_nonneg hρ]
  have hbdd := bddAbove_norm_beamStrip_of_periodic hU_sub hdiff.continuousOn hper
  rw [fourierCoeffStrip_eq_shifted hρ hU_open hU_sub hdiff hper k hy, norm_mul]
  have h2pi_pos : 0 < (2 * Real.pi) ^ n := pow_pos Real.two_pi_pos n
  rw [show (((2 * Real.pi) ^ n)⁻¹ : ℂ) = ((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
  have hpt : ∀ φ : TwoPiTorus n,
      ‖F (ofRealVec (torusLift φ) + fun i ↦ (y i : ℂ) * Complex.I) *
        complexTorusExp (-k) (ofRealVec (torusLift φ) + fun i ↦ (y i : ℂ) * Complex.I)‖ ≤
        stripSupNorm n ρ F * Real.exp (-ρ * (intL1Norm k : ℝ)) := fun φ ↦ by
    set z : Fin n → ℂ := ofRealVec (torusLift φ) + fun i ↦ (y i : ℂ) * Complex.I
    have hz_mem : z ∈ beamStrip n ρ :=
      mem_beamStrip_iff.mpr fun i ↦ by simpa [z, ofRealVec_apply] using hy i
    have hexp_eq : ‖complexTorusExp (-k) z‖ = Real.exp (-ρ * (intL1Norm k : ℝ)) := by
      rw [norm_complexTorusExp]; congr 1
      rw [cast_intL1Norm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have him : (z i).im = y i := by simp [z, ofRealVec_apply]
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_neg, him]
      by_cases hi : 0 ≤ k i
      · have hi' : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi
        simp only [y, hi, ↓reduceIte, abs_of_nonneg hi']; ring
      · have hi' : (k i : ℝ) < 0 := by exact_mod_cast not_le.mp hi
        simp only [y, hi, ↓reduceIte, abs_of_neg hi']; ring
    rw [norm_mul, hexp_eq]
    exact mul_le_mul_of_nonneg_right (norm_le_stripSupNorm hbdd hz_mem) (Real.exp_nonneg _)
  have hint_le := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (TwoPiTorus n))) (Eventually.of_forall hpt)
  rw [measureReal_twoPiTorus_univ] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)).trans_eq
    (by field_simp [h2pi_pos.ne'])

private lemma differentiableOn_coordStripDeriv {n : ℕ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hdiff : DifferentiableOn ℂ F U) (i : Fin n) :
    DifferentiableOn ℂ (coordStripDeriv i F) U := by
  have hcd : ContDiffOn ℂ 2 F U := hdiff.contDiffOn_of_finiteDimensional (n := 2) hU_open
  have hfderiv := (hcd.fderiv_of_isOpen hU_open
    (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ) : Fin n → ℂ)).differentiable.comp_differentiableOn hfderiv).congr
    fun z hz ↦ coordStripDeriv_eq_fderiv i (hdiff.differentiableAt (hU_open.mem_nhds hz))

private lemma isTwoPiPeriodicOnC_coordStripDeriv {n : ℕ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hper : IsTwoPiPeriodicOnC F U) (i : Fin n) :
    IsTwoPiPeriodicOnC (coordStripDeriv i F) U := by
  rw [isTwoPiPeriodicOnC_iff] at hper ⊢; intro z hz m
  have hcont_line := continuous_update_comp z i (f := fun t : ℝ ↦ z i + (t : ℂ))
    (continuous_const.add Complex.continuous_ofReal)
  have hnhds : {t : ℝ | Function.update z i (z i + (t : ℂ)) ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hcont_line.tendsto 0 (hU_open.mem_nhds (by simpa [Function.update_self] using hz))
  have hev : (fun t : ℝ ↦ F (Function.update (z + twoPiLatticeComplex m) i
        ((z + twoPiLatticeComplex m) i + (t : ℂ)))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ F (Function.update z i (z i + (t : ℂ))) := by
    filter_upwards [hnhds] with t ht
    have hshift : Function.update (z + twoPiLatticeComplex m) i
        ((z + twoPiLatticeComplex m) i + (t : ℂ)) =
        Function.update z i (z i + (t : ℂ)) + twoPiLatticeComplex m := by
      ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring
    rw [hshift, hper _ ht m]
  exact hev.deriv_eq

private lemma differentiableOn_iteratedCoordDeriv {n : ℕ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hdiff : DifferentiableOn ℂ F U) (α : Fin n → ℕ) :
    DifferentiableOn ℂ (iteratedCoordDeriv α F) U :=
  iteratedCoordDeriv_preserve (fun G ↦ DifferentiableOn ℂ G U)
    (fun i _ hG ↦ differentiableOn_coordStripDeriv hU_open hG i) hdiff α

private lemma isTwoPiPeriodicOnC_iteratedCoordDeriv {n : ℕ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hper : IsTwoPiPeriodicOnC F U) (α : Fin n → ℕ) :
    IsTwoPiPeriodicOnC (iteratedCoordDeriv α F) U :=
  iteratedCoordDeriv_preserve (fun G ↦ IsTwoPiPeriodicOnC G U)
    (fun i _ hG ↦ isTwoPiPeriodicOnC_coordStripDeriv hU_open hG i) hper α

private lemma integral_torusRestriction_coordStripDeriv_eq_zero {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set (Fin n → ℂ)} {G : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ G U) (hper : IsTwoPiPeriodicOnC G U) (j : Fin n) :
    (∫ φ : TwoPiTorus n, torusRestriction (coordStripDeriv j G) φ) = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
      have hd_diff := differentiableOn_coordStripDeriv hU_open hdiff j
      have hd_per := isTwoPiPeriodicOnC_coordStripDeriv hU_open hper j
      have h0 : torusRestriction (coordStripDeriv j G) =
          torusRestriction (fun z ↦ coordStripDeriv j G (z + 0)) := by ext φ; simp
      rw [h0, integral_torusRestriction_shift_split hU_sub hd_diff.continuousOn hd_per
        (zero_mem_beamStrip hρ) j]
      have hzero : ∀ ψ : TwoPiTorus m, (∫ t in (0 : ℝ)..(2 * Real.pi),
          coordStripDeriv j G
            (Function.update (ofRealVec (j.insertNth 0 (torusLift ψ)) + 0) j
              ((t : ℂ) + (0 : Fin (m + 1) → ℂ) j))) = 0 := fun ψ ↦ by
        let zBase : Fin (m + 1) → ℂ := ofRealVec (j.insertNth 0 (torusLift ψ))
        let g : ℝ → ℂ := fun t ↦ G (Function.update zBase j (t : ℂ))
        let g' : ℝ → ℂ := fun t ↦ coordStripDeriv j G (Function.update zBase j (t : ℂ))
        have hmem_line : ∀ t : ℝ, Function.update zBase j (t : ℂ) ∈ U := fun _ ↦
          hU_sub (mem_beamStrip_iff.mpr fun i ↦ by
            by_cases hi : i = j <;> [subst hi; skip] <;>
              [simpa using hρ; simpa [zBase, ofRealVec_apply, hi] using hρ])
        have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' t) t := fun t _ ↦ by
          have hG_at := hdiff.differentiableAt (hU_open.mem_nhds (hmem_line t))
          have hcomp := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
            (hasDerivAt_update_ofReal zBase j t)
          change HasDerivAt g (fderiv ℂ G (Function.update zBase j (t : ℂ)) (Pi.single j 1)) t
            at hcomp
          rwa [← coordStripDeriv_eq_fderiv j hG_at] at hcomp
        have hg'_cont : Continuous g' := hd_diff.continuousOn.comp_continuous
          (continuous_update_comp zBase j Complex.continuous_ofReal) hmem_line
        simp only [add_zero, Pi.zero_apply]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
          (hg'_cont.intervalIntegrable _ _)]
        have hlat : Function.update zBase j ((2 * Real.pi : ℝ) : ℂ) =
            Function.update zBase j ((0 : ℝ) : ℂ) + twoPiLatticeComplex (Pi.single j 1) := by
          simpa using update_add_twoPi_eq_add_lattice zBase j 0
        exact sub_eq_zero.mpr (by
          change G (Function.update zBase j ((2 * Real.pi : ℝ) : ℂ)) =
            G (Function.update zBase j ((0 : ℝ) : ℂ))
          rw [hlat, isTwoPiPeriodicOnC_iff.mp hper _ (hmem_line 0) (Pi.single j 1)])
      simp_rw [hzero]; simp

private lemma fourierCoeffStrip_coordStripDeriv {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (j : Fin n) (k : Fin n → ℤ) :
    fourierCoeffStrip (coordStripDeriv j F) k =
      (Complex.I * (k j : ℂ)) * fourierCoeffStrip F k := by
  let G : (Fin n → ℂ) → ℂ := fun z ↦ F z * complexTorusExp (-k) z
  have hexp_diff := differentiable_complexTorusExp (-k)
  have hG_diff : DifferentiableOn ℂ G U := hdiff.mul hexp_diff.differentiableOn
  have hG_per : IsTwoPiPeriodicOnC G U := isTwoPiPeriodicOnC_iff.mpr fun z hz m ↦ by
    simp only [G, isTwoPiPeriodicOnC_iff.mp hper z hz m]
    exact congr_arg (F z * ·) (complexTorusExp_add_twoPiLatticeComplex (-k) m z)
  have hleib : ∀ φ : TwoPiTorus n, torusRestriction (coordStripDeriv j G) φ =
      torusRestriction (coordStripDeriv j F) φ * star (torusFourier k φ) -
        (Complex.I * (k j : ℂ)) * (torusRestriction F φ * star (torusFourier k φ)) := fun φ ↦ by
    set z := ofRealVec (torusLift φ)
    have hz : z ∈ U := hU_sub (mem_beamStrip_iff.mpr fun _ ↦ by simp [z, ofRealVec_apply, hρ])
    have hF_at := hdiff.differentiableAt (hU_open.mem_nhds hz)
    have hG_fd : HasFDerivAt G (F z • fderiv ℂ (complexTorusExp (-k)) z +
        complexTorusExp (-k) z • fderiv ℂ F z) z := hF_at.hasFDerivAt.mul (hexp_diff z).hasFDerivAt
    have happ := congr_arg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1)) hG_fd.fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    rw [torusRestriction_def, torusRestriction_def, torusRestriction_def,
      star_torusFourier_eq_complexTorusExp_neg, coordStripDeriv_eq_fderiv j hG_fd.differentiableAt,
      happ, ← coordStripDeriv_eq_fderiv j hF_at,
      (coordStripDeriv_eq_fderiv j (hexp_diff z)).symm.trans
        (coordStripDeriv_complexTorusExp j (-k) z)]
    simp only [Pi.neg_apply, Int.cast_neg]; ring
  have hzero := integral_torusRestriction_coordStripDeriv_eq_zero hρ hU_open hU_sub hG_diff
    hG_per j
  simp_rw [hleib] at hzero
  have hint : ∀ {H : (Fin n → ℂ) → ℂ}, ContinuousOn H U → IsTwoPiPeriodicOnC H U →
      Integrable (fun φ : TwoPiTorus n ↦ torusRestriction H φ * star (torusFourier k φ)) :=
    fun hHc hHp ↦ ((continuous_torusRestriction hρ hU_sub hHc hHp).mul
      (continuous_star.comp (torusFourier k).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hint (differentiableOn_coordStripDeriv hU_open hdiff j).continuousOn
      (isTwoPiPeriodicOnC_coordStripDeriv hU_open hper j))
      ((hint hdiff.continuousOn hper).const_mul _),
    integral_const_mul, sub_eq_zero] at hzero
  rw [fourierCoeffStrip_def, fourierCoeffStrip_def, hzero]; ring

/-- Integration-by-parts Fourier multiplier identity
$(\mathrm{D}^\alpha F)_k = (\prod_i (\mathrm{i} k_i)^{\alpha_i}) F_k$. -/
theorem fourierCoeffStrip_iteratedCoordDeriv {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (α : Fin n → ℕ)
    (k : Fin n → ℤ) :
    fourierCoeffStrip (iteratedCoordDeriv α F) k =
      (∏ i : Fin n, (Complex.I * (k i : ℂ)) ^ (α i)) * fourierCoeffStrip F k := by
  have hiter : ∀ (i : Fin n) (r : ℕ) (G : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ G U → IsTwoPiPeriodicOnC G U →
      DifferentiableOn ℂ ((coordStripDeriv i)^[r] G) U ∧
      IsTwoPiPeriodicOnC ((coordStripDeriv i)^[r] G) U ∧
      fourierCoeffStrip ((coordStripDeriv i)^[r] G) k =
        (Complex.I * (k i : ℂ)) ^ r * fourierCoeffStrip G k := fun i r ↦ by
    induction r with
    | zero => exact fun _ hGd hGp ↦ ⟨hGd, hGp, by simp⟩
    | succ r ih =>
        intro G hGd hGp; obtain ⟨hDr, hPr, hFr⟩ := ih G hGd hGp; rw [Function.iterate_succ_apply']
        exact ⟨differentiableOn_coordStripDeriv hU_open hDr i,
          isTwoPiPeriodicOnC_coordStripDeriv hU_open hPr i, by
            rw [fourierCoeffStrip_coordStripDeriv hρ hU_open hU_sub hDr hPr i k, hFr, pow_succ]
            ring⟩
  have hfold : ∀ L : List (Fin n),
      DifferentiableOn ℂ (L.foldr (fun i H ↦ (coordStripDeriv i)^[α i] H) F) U ∧
      IsTwoPiPeriodicOnC (L.foldr (fun i H ↦ (coordStripDeriv i)^[α i] H) F) U ∧
      fourierCoeffStrip (L.foldr (fun i H ↦ (coordStripDeriv i)^[α i] H) F) k =
        (L.map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod * fourierCoeffStrip F k := fun L ↦ by
    induction L with
    | nil => exact ⟨hdiff, hper, by simp⟩
    | cons i L ih =>
        obtain ⟨hdL, hpL, hfcL⟩ := ih; obtain ⟨hdS, hpS, hfcS⟩ := hiter i (α i) _ hdL hpL
        exact ⟨hdS, hpS,
          by simp only [List.foldr_cons, List.map_cons, List.prod_cons]; rw [hfcS, hfcL]; ring⟩
  simpa [iteratedCoordDeriv_def, Fin.prod_univ_def] using (hfold (List.finRange n)).2.2

/-- Reality symmetry $F_{-k} = \overline{F_k}$ for functions satisfying `IsRealOnReal`. -/
theorem fourierCoeffStrip_neg_of_isRealOnReal {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hreal : IsRealOnReal F) (k : Fin n → ℤ) :
    fourierCoeffStrip F (-k) = star (fourierCoeffStrip F k) := by
  have hpt : ∀ φ : TwoPiTorus n, torusRestriction F φ * star (torusFourier (-k) φ) =
      star (torusRestriction F φ * star (torusFourier k φ)) := fun φ ↦ by
    have hF_star : star (torusRestriction F φ) = torusRestriction F φ := by
      rw [Complex.star_def, torusRestriction_def]
      exact Complex.conj_eq_iff_im.mpr (isRealOnReal_iff.mp hreal (torusLift φ))
    rw [torusFourier_neg, star_star, star_mul, star_star, hF_star, mul_comm]
  rw [fourierCoeffStrip_def, fourierCoeffStrip_def, star_mul]
  have h2pi_conj : star (((2 * Real.pi) ^ n)⁻¹ : ℂ) = (((2 * Real.pi) ^ n)⁻¹ : ℂ) := by
    rw [show (((2 * Real.pi) ^ n)⁻¹ : ℂ) = ((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.star_def, Complex.conj_ofReal]
  rw [h2pi_conj, mul_comm]; congr 1; simp_rw [hpt, Complex.star_def]
  exact integral_conj (𝕜 := ℂ) (f := fun φ ↦ torusRestriction F φ * star (torusFourier k φ))

private lemma intL1Norm_pow_le_sum_multiIndicesOfOrder {n M : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) :
    (intL1Norm k : ℝ) ^ M ≤ (n : ℝ) ^ M * ∑ α ∈ multiIndicesOfOrder n M,
      ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α j)‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hk (funext fun i ↦ False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |(k i : ℝ)|) hne
  have hl1_le : (intL1Norm k : ℝ) ≤ (n : ℝ) * |(k i₀ : ℝ)| := by
    rw [cast_intL1Norm]
    exact (Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)).trans_eq (by simp)
  let α₀ : Fin n → ℕ := Pi.single i₀ M
  have hα₀_mem : α₀ ∈ multiIndicesOfOrder n M := by rw [mem_multiIndicesOfOrder_iff]; simp [α₀]
  have hα₀_prod : ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α₀ j)‖ = |(k i₀ : ℝ)| ^ M := by
    rw [norm_prod]
    exact (Finset.prod_congr (g := fun j ↦ if j = i₀ then |(k i₀ : ℝ)| ^ M else 1) rfl fun j _ ↦ by
      by_cases hj : j = i₀ <;> [subst hj; skip] <;>
        simp [α₀, Pi.single_eq_of_ne, norm_pow, *]).trans (by simp)
  calc (intL1Norm k : ℝ) ^ M ≤ ((n : ℝ) * |(k i₀ : ℝ)|) ^ M :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hl1_le M
    _ = (n : ℝ) ^ M * ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α₀ j)‖ := by rw [mul_pow, hα₀_prod]
    _ ≤ (n : ℝ) ^ M * ∑ α ∈ multiIndicesOfOrder n M,
          ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α j)‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun α ↦ ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α j)‖)
            (fun _ _ ↦ norm_nonneg _) hα₀_mem) (by positivity)

private lemma norm_fourierCoeffStrip_mul_weight_le {n : ℕ} (m s₁ : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) {k : Fin n → ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffStrip F k‖ * (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ)) ≤
      ((n : ℝ) ^ (m + s₁) * stripOrderMaxNorm n ρ (m + s₁) F) * angleBracket k ^ (-(s₁ : ℝ)) := by
  have hk_one : (1 : ℝ) ≤ (intL1Norm k : ℝ) := by exact_mod_cast one_le_intL1Norm_iff.mpr hk
  have hmain : ‖fourierCoeffStrip F k‖ * (intL1Norm k : ℝ) ^ (m + s₁) ≤
      (n : ℝ) ^ (m + s₁) * stripOrderMaxNorm n ρ (m + s₁) F *
        Real.exp (-ρ * (intL1Norm k : ℝ)) := by
    calc ‖fourierCoeffStrip F k‖ * (intL1Norm k : ℝ) ^ (m + s₁)
        ≤ ‖fourierCoeffStrip F k‖ * ((n : ℝ) ^ (m + s₁) * ∑ α ∈ multiIndicesOfOrder n (m + s₁),
            ‖∏ j : Fin n, (Complex.I * (k j : ℂ)) ^ (α j)‖) :=
          mul_le_mul_of_nonneg_left (intL1Norm_pow_le_sum_multiIndicesOfOrder hk) (norm_nonneg _)
      _ = (n : ℝ) ^ (m + s₁) * ∑ α ∈ multiIndicesOfOrder n (m + s₁),
            ‖fourierCoeffStrip (iteratedCoordDeriv α F) k‖ := by
          rw [← mul_assoc, mul_comm ‖fourierCoeffStrip F k‖, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [fourierCoeffStrip_iteratedCoordDeriv hρ hU_open hU_sub hdiff hper α k, norm_mul,
            mul_comm]
      _ ≤ (n : ℝ) ^ (m + s₁) * ∑ α ∈ multiIndicesOfOrder n (m + s₁),
            stripSupNorm n ρ (iteratedCoordDeriv α F) * Real.exp (-ρ * (intL1Norm k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦
            norm_fourierCoeffStrip_le hρ hU_open hU_sub
              (differentiableOn_iteratedCoordDeriv hU_open hdiff α)
              (isTwoPiPeriodicOnC_iteratedCoordDeriv hU_open hper α) k) (by positivity)
      _ = (n : ℝ) ^ (m + s₁) * stripOrderMaxNorm n ρ (m + s₁) F *
            Real.exp (-ρ * (intL1Norm k : ℝ)) := by
          rw [← Finset.sum_mul, ← stripOrderMaxNorm_def, mul_assoc]
  have hexp_cancel : Real.exp (-ρ * (intL1Norm k : ℝ)) * Real.exp (ρ * (intL1Norm k : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hrpow_split : angleBracket k ^ (m : ℝ) =
      (intL1Norm k : ℝ) ^ (m + s₁) * angleBracket k ^ (-(s₁ : ℝ)) := by
    rw [angleBracket_def, max_eq_right hk_one, ← Real.rpow_natCast (intL1Norm k : ℝ) (m + s₁),
      ← Real.rpow_add (zero_lt_one.trans_le hk_one)]; push_cast; ring_nf
  calc ‖fourierCoeffStrip F k‖ * (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ))
      = (‖fourierCoeffStrip F k‖ * (intL1Norm k : ℝ) ^ (m + s₁)) *
          (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (-(s₁ : ℝ))) := by
        rw [hrpow_split]; ring
    _ ≤ ((n : ℝ) ^ (m + s₁) * stripOrderMaxNorm n ρ (m + s₁) F *
          Real.exp (-ρ * (intL1Norm k : ℝ))) *
          (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (-(s₁ : ℝ))) :=
        mul_le_mul_of_nonneg_right hmain
          (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (angleBracket_pos k).le _))
    _ = ((n : ℝ) ^ (m + s₁) * stripOrderMaxNorm n ρ (m + s₁) F) * angleBracket k ^ (-(s₁ : ℝ)) := by
        rw [← mul_assoc ((n : ℝ) ^ (m + s₁) * _ * _), mul_assoc ((n : ℝ) ^ (m + s₁) * _),
          hexp_cancel, mul_one]

private lemma sq_fourierCoeffStrip_weight_le {n m s : ℕ} {ρ K : ℝ} (hK : 0 ≤ K)
    {F : (Fin n → ℂ) → ℂ} {k : Fin n → ℤ}
    (hle : ‖fourierCoeffStrip F k‖ * (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ)) ≤
      K * angleBracket k ^ (-(s : ℝ))) :
    ‖fourierCoeffStrip F k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
      angleBracket k ^ (2 * (m : ℝ)) ≤ K ^ 2 * angleBracket k ^ (-(2 * (s : ℝ))) := by
  have hbp := angleBracket_pos k
  have hw_nn := mul_nonneg (Real.exp_nonneg (ρ * (intL1Norm k : ℝ)))
    (Real.rpow_nonneg hbp.le (m : ℝ))
  have hw_eq : ‖fourierCoeffStrip F k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
      angleBracket k ^ (2 * (m : ℝ)) =
      (‖fourierCoeffStrip F k‖ *
        (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, rpow_sq_eq hbp.le]
    push_cast; rw [← mul_assoc 2 ρ]; ring
  rw [hw_eq]
  refine ((sq_le_sq₀ (mul_nonneg (norm_nonneg _) hw_nn)
    (mul_nonneg hK (Real.rpow_nonneg hbp.le _))).mpr hle).trans_eq ?_
  rw [mul_pow, rpow_sq_eq hbp.le]; ring_nf

/-- Canonical element of `BeamAngleSpace n ρ (m : ℝ)` attached to a real-on-real,
$2\pi\mathbb{Z}^n$-periodic holomorphic function $F$ on an open neighborhood $U \supseteq
\mathbb{T}^n_\rho$ ($\rho > 0$). -/
noncomputable def holomorphicToBeamAngle {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (m : ℕ) (hρ : 0 < ρ) (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (hreal : IsRealOnReal F) :
    BeamAngleSpace n ρ (m : ℝ) where
  coeff := fourierCoeffStrip F
  conj_symm k := fourierCoeffStrip_neg_of_isRealOnReal hreal k
  mem_weighted_l2 := by
    apply memℓp_gen; rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    let s₀ : ℕ := beamCriticalOrder n 0
    have hs₀ : (n : ℝ) / 2 < (s₀ : ℝ) := half_nu_lt_beamCriticalOrder n 0
    set K : ℝ := max ‖fourierCoeffStrip F 0‖
      ((n : ℝ) ^ (m + s₀) * stripOrderMaxNorm n ρ (m + s₀) F)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun k ↦ ?_)
      ((summable_angleBracket_rpow_neg hs₀).mul_left (K ^ 2))
    have hbp := angleBracket_pos k
    have hw_nn := mul_nonneg (Real.exp_nonneg (ρ * (intL1Norm k : ℝ)))
      (Real.rpow_nonneg hbp.le (m : ℝ))
    rw [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
    have hle_k : ‖fourierCoeffStrip F k‖ *
        (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (m : ℝ)) ≤
        K * angleBracket k ^ (-(s₀ : ℝ)) := by
      by_cases hk : k = 0
      · subst hk; simp only [intL1Norm_zero, CharP.cast_eq_zero, mul_zero, Real.exp_zero,
          angleBracket_zero, Real.one_rpow, mul_one]; exact le_max_left _ _
      · exact (norm_fourierCoeffStrip_mul_weight_le m s₀ hρ.le hU_open hU_sub hdiff hper hk).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hbp.le _))
    refine ((sq_le_sq₀ (mul_nonneg (norm_nonneg _) hw_nn)
      (mul_nonneg hK0 (Real.rpow_nonneg hbp.le _))).mpr hle_k).trans_eq ?_
    rw [mul_pow, rpow_sq_eq hbp.le]; ring_nf

@[simp, grind =] lemma coeff_holomorphicToBeamAngle {n : ℕ} {ρ : ℝ} {U : Set (Fin n → ℂ)}
    {F : (Fin n → ℂ) → ℂ} (m : ℕ) (hρ : 0 < ρ) (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
    (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (hreal : IsRealOnReal F)
    (k : Fin n → ℤ) :
    (holomorphicToBeamAngle m hρ hU_open hU_sub hdiff hper hreal).coeff k =
      fourierCoeffStrip F k := rfl

/-- Second inequality of the Sobolev–strip-maximum norm comparison: for $m, s_1 \in \mathbb{N}$
with $s_1 > n / 2$, there exists a constant $C > 0$ (depending only on $n, m, s_1$) such that for
every $\rho > 0$ and every real-on-real, $2\pi\mathbb{Z}^n$-periodic holomorphic function $F$ on an
open neighborhood $U \supseteq \mathbb{T}^n_\rho$ with zero torus mean ($F_0 = 0$),
$\|F\|_{\varphi,\rho,m} \le C |F|_{\varphi,\rho,m+s_1}$. -/
theorem norm_holomorphicToBeamAngle_le_stripMaxNorm {n m s₁ : ℕ} (hs₁ : (n : ℝ) / 2 < (s₁ : ℝ)) :
    ∃ C > 0, ∀ {ρ : ℝ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
      (hρ : 0 < ρ) (hU_open : IsOpen U) (hU_sub : beamStrip n ρ ⊆ U)
      (hdiff : DifferentiableOn ℂ F U) (hper : IsTwoPiPeriodicOnC F U) (hreal : IsRealOnReal F),
      fourierCoeffStrip F 0 = 0 →
      ‖holomorphicToBeamAngle m hρ hU_open hU_sub hdiff hper hreal‖ ≤
        C * stripMaxNorm n ρ (m + s₁) F := by
  let C : ℝ := max 1 ((n : ℝ) ^ (m + s₁)) * torusSupConst n (s₁ : ℝ)
  have hC_pos : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_left 1 _)) (torusSupConst_pos hs₁)
  refine ⟨C, hC_pos, fun {ρ U F} hρ hU_open hU_sub hdiff hper hreal hzero ↦ ?_⟩
  have hbdd_all : ∀ k ≤ m + s₁, ∀ α ∈ multiIndicesOfOrder n k,
      BddAbove ((fun z ↦ ‖iteratedCoordDeriv α F z‖) '' beamStrip n ρ) := fun _ _ α _ ↦
    bddAbove_norm_beamStrip_of_periodic hU_sub
      (differentiableOn_iteratedCoordDeriv hU_open hdiff α).continuousOn
      (isTwoPiPeriodicOnC_iteratedCoordDeriv hU_open hper α)
  have hmax_nn : 0 ≤ stripMaxNorm n ρ (m + s₁) F := by
    have h0_le := stripOrderMaxNorm_le_stripMaxNorm hρ.le (Nat.zero_le (m + s₁)) hbdd_all
    rw [stripOrderMaxNorm_zero] at h0_le
    exact (stripSupNorm_nonneg hρ.le
      (bddAbove_norm_beamStrip_of_periodic hU_sub hdiff.continuousOn hper)).trans h0_le
  set K : ℝ := max 1 ((n : ℝ) ^ (m + s₁)) * stripMaxNorm n ρ (m + s₁) F
  have hK_nn : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_left 1 _)) hmax_nn
  refine BeamAngleSpace.norm_le_of_tsum_le (mul_nonneg hC_pos.le hmax_nn) ?_
  have hterm_le : ∀ k : Fin n → ℤ,
      ‖(holomorphicToBeamAngle m hρ hU_open hU_sub hdiff hper hreal).coeff k‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (m : ℝ)) ≤
        K ^ 2 * angleBracket k ^ (-(2 * (s₁ : ℝ))) := fun k ↦ by
    rw [coeff_holomorphicToBeamAngle]
    by_cases hk : k = 0
    · subst hk; rw [hzero, norm_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
      exact mul_nonneg (sq_nonneg K) (Real.rpow_nonneg (angleBracket_pos 0).le _)
    · have hord_le := stripOrderMaxNorm_le_stripMaxNorm hρ.le le_rfl hbdd_all
      have hord_nn : 0 ≤ stripOrderMaxNorm n ρ (m + s₁) F :=
        Finset.sum_nonneg fun α hα ↦ stripSupNorm_nonneg hρ.le (hbdd_all (m + s₁) le_rfl α hα)
      exact sq_fourierCoeffStrip_weight_le hK_nn
        ((norm_fourierCoeffStrip_mul_weight_le m s₁ hρ.le hU_open hU_sub hdiff hper hk).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right 1 _) hord_le hord_nn (zero_le_one.trans (le_max_left 1 _)))
            (Real.rpow_nonneg (angleBracket_pos k).le _)))
  have hsum_lhs := (holomorphicToBeamAngle m hρ hU_open hU_sub hdiff hper hreal).summable_norm_sq
  have hsum_rhs := (summable_angleBracket_rpow_neg hs₁).mul_left (K ^ 2)
  calc (∑' k : Fin n → ℤ,
          ‖(holomorphicToBeamAngle m hρ hU_open hU_sub hdiff hper hreal).coeff k‖ ^ 2 *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (m : ℝ)))
      ≤ K ^ 2 * ∑' k : Fin n → ℤ, angleBracket k ^ (-(2 * (s₁ : ℝ))) :=
        (Summable.tsum_le_tsum hterm_le hsum_lhs hsum_rhs).trans_eq tsum_mul_left
    _ = (C * stripMaxNorm n ρ (m + s₁) F) ^ 2 := by
        have hsq : torusSupConst n (s₁ : ℝ) ^ 2 =
            ∑' k : Fin n → ℤ, angleBracket k ^ (-(2 * (s₁ : ℝ))) := by
          rw [torusSupConst_def,
            Real.sq_sqrt (tsum_nonneg fun k ↦ Real.rpow_nonneg (angleBracket_pos k).le _)]
        dsimp [C, K]; rw [← hsq]; ring

/-- Concrete intended-domain witness: for any coordinate $i \in \mathrm{Fin}\,n$, $z \mapsto
\cos(z_i)$ is holomorphic on $\mathbb{C}^n$, $2\pi\mathbb{Z}^n$-periodic, real-valued on
$\mathbb{R}^n$, and has zero torus mean. -/
theorem fourierCoeffStrip_cos_coord_zero {n : ℕ} (i : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ Complex.cos (z i)) Set.univ ∧
      IsTwoPiPeriodicOnC (fun z : Fin n → ℂ ↦ Complex.cos (z i)) Set.univ ∧
      IsRealOnReal (fun z : Fin n → ℂ ↦ Complex.cos (z i)) ∧
      fourierCoeffStrip (fun z : Fin n → ℂ ↦ Complex.cos (z i)) 0 = 0 := by
  let S : (Fin n → ℂ) → ℂ := fun z ↦ Complex.sin (z i)
  have hS_diff : DifferentiableOn ℂ S Set.univ :=
    (Complex.differentiable_sin.comp (differentiable_apply i)).differentiableOn
  have hS_per : IsTwoPiPeriodicOnC S Set.univ := isTwoPiPeriodicOnC_iff.mpr fun z _ m ↦ by
    dsimp only [S]; rw [Pi.add_apply, twoPiLatticeComplex_apply]; push_cast
    rw [show z i + 2 * ↑Real.pi * ↑(m i) = z i + ↑(m i) * (2 * ↑Real.pi) by ring]
    exact Complex.sin_add_int_mul_two_pi (z i) (m i)
  have hcos_eq : (fun z : Fin n → ℂ ↦ Complex.cos (z i)) = coordStripDeriv i S := by
    ext z
    have hslice : HasDerivAt (fun ζ : ℂ ↦ S (Function.update z i ζ)) (Complex.cos (z i)) (z i) := by
      have hfun : (fun ζ : ℂ ↦ S (Function.update z i ζ)) = Complex.sin := by ext ζ; simp [S]
      rw [hfun]; exact Complex.hasDerivAt_sin (z i)
    rw [coordStripDeriv_eq_complexDeriv i hslice.differentiableAt, hslice.deriv]
  refine ⟨(Complex.differentiable_cos.comp (differentiable_apply i)).differentiableOn,
    isTwoPiPeriodicOnC_iff.mpr fun z _ m ↦ ?_,
    isRealOnReal_iff.mpr fun x ↦ by simp [ofRealVec_apply, ← Complex.ofReal_cos], ?_⟩
  · rw [Pi.add_apply, twoPiLatticeComplex_apply]; push_cast
    rw [show z i + 2 * ↑Real.pi * ↑(m i) = z i + ↑(m i) * (2 * ↑Real.pi) by ring]
    exact Complex.cos_add_int_mul_two_pi (z i) (m i)
  · rw [hcos_eq, fourierCoeffStrip_def]
    have h1 : (fun φ : TwoPiTorus n ↦ torusRestriction (coordStripDeriv i S) φ *
        star (torusFourier 0 φ)) = torusRestriction (coordStripDeriv i S) := by
      ext φ; simp
    rw [h1, integral_torusRestriction_coordStripDeriv_eq_zero le_rfl isOpen_univ
      (Set.subset_univ (beamStrip n 0)) hS_diff hS_per i, mul_zero]

end SecondInequality

end Papers.arxiv_2401_02628

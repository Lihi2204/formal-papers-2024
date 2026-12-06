module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457v1, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.AveragedIntegrals
public import Papers.arxiv_2412_12457.Equations

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Conservation Laws and Failure of Quasiperiodic Gagliardo–Nirenberg

This module formalizes Section 5 of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16):

1. Equivalence between averaged spatial integrals and zeroth Fourier modes / $L^2_{qp}$ inner
   products for quasiperiodic Sobolev functions with non-resonant frequencies.
2. Remark 31: the mean-value $\mathcal{L}^p$ functional `meanLpNorm`, the physical homogeneous
   fractional derivative `QPSobolev.physFracDeriv`, rescaling invariance, and the failure of the
   quasiperiodic Gagliardo–Nirenberg inequality (`not_quasiperiodic_gagliardo_nirenberg`).
3. Definitions, continuity, Fourier-series representations, and averaged-integral representations
   of the first four Benjamin–Ono conservation laws: mass (`cqMass`, (25)), momentum
   (`cqMomentum`, (26)), energy (`cqEnergy`, (27)), and the fourth conservation
   law in both its repaired `+2 u_x^2` form (`cqH1Repaired`, `L2006`) and its printed
   `-3/2 u_x^2` form (`cqH1Stated`, (28)).
4. Conservation proofs (`cqMass`, `cqMomentum`, `cqEnergy`, `cqH1Repaired`) and the explicit
   three-mode counterexample refuting the printed `-3/2 u_x^2` form (`cqH1Stated`) are carried
   out in `ConservationProofs.lean` (and extended to all `s > N/2 + 1` in
   `ConservationExtensions.lean`).

## Source correspondence

Formalizes definitions, Remark 31 (`L1887–1901`), Lemma 32 (`L1909–1914`),
and averaged-integral identities for (23) and (25)–(28) from
Section 5 (`L1809–2060`) of `arxiv-copy-BO-QP.tex`
(`arXiv:2412.12457v1`). Conservation proofs are in `ConservationProofs.lean`.

## Formalization Notes

In equations `(24)` (`L1831`) and (28) (`L1877–1880`) of `arXiv:2412.12457v1`, the fourth
conservation law is printed with coefficient $-\frac{3}{2} u_x^2$, whereas the authors' own proof
in `L2006–2058` differentiates the functional with $+\,2 u_x^2$ (`cqH1Repaired`). Both functionals
are defined in this module; in `ConservationProofs.lean`, along any smooth solution from
`sinThreeModeWitness s` ($u_0(x) = \sin x + \sin(\sqrt{2}\,x) + \sin((1+\sqrt{2})\,x)$) with
$\alpha = (1, \sqrt{2})$, `cqH1Stated` is proved to have strictly negative initial derivative
(`hasDerivWithinAt_cqH1Stated_sinThreeModeWitness_neg`) and fail to be conserved on $[0, T]$ for
every $T > 0$ (`cqH1Stated_not_conserved`), while `cqH1Repaired` is conserved
(`cqH1Repaired_conserved_smooth`).
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Section 1: Averaged Integrals of Quasiperiodic Sobolev Functions -/

namespace QPSobolev

variable {N : ℕ}

@[simp] lemma evalComplex_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂)
    (x : ℝ) : (castLE h u).evalComplex α x = u.evalComplex α x := by
  simp [evalComplex_def, castLE_coeff]

@[simp] lemma eval_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂)
    (x : ℝ) : (castLE h u).eval α x = u.eval α x := by
  rw [eval_def, evalComplex_castLE h α u x, ← eval_def]

@[simp] lemma toL2_castLE {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) (u : QPSobolev N s₂) :
    toL2 hs₁ (castLE h u) = toL2 (hs₁.trans h) u := by
  ext k; simp [toL2_coeff, castLE_coeff]

@[simp] lemma eval_zero {s : ℝ} (α : Fin N → ℝ) (x : ℝ) :
    (0 : QPSobolev N s).eval α x = 0 := by
  simp [eval_def, evalComplex_def, QPSobolev.zero_coeff]

@[simp] lemma eval_smul {s : ℝ} (α : Fin N → ℝ) (c : ℝ) (u : QPSobolev N s) (x : ℝ) :
    (c • u).eval α x = c * u.eval α x := by
  rw [eval_def, evalComplex_def, eval_def, evalComplex_def]
  simp_rw [smul_coeff, mul_assoc]
  rw [tsum_mul_left, Complex.re_ofReal_mul]

@[simp] lemma eval_neg {s : ℝ} (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    (-u).eval α x = -u.eval α x := by
  rw [← neg_one_smul ℝ u, eval_smul, neg_one_mul]

private lemma summable_eval_term {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) (x : ℝ) :
    Summable (fun k : Fin N → ℤ ↦
      u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) :=
  Summable.of_norm_bounded (summable_norm_coeff hs u) fun k ↦ by
    have hexp : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
        ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma eval_add {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (u v : QPSobolev N s) (x : ℝ) :
    (u + v).eval α x = u.eval α x + v.eval α x := by
  rw [eval_def, evalComplex_def, eval_def, evalComplex_def, eval_def, evalComplex_def,
    ← Complex.add_re, ← (summable_eval_term hs α u x).tsum_add (summable_eval_term hs α v x)]
  congr 1; exact tsum_congr fun k ↦ by rw [add_coeff, add_mul]

lemma eval_sub {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (u v : QPSobolev N s) (x : ℝ) :
    (u - v).eval α x = u.eval α x - v.eval α x := by
  rw [sub_eq_add_neg, eval_add hs, eval_neg, sub_eq_add_neg]

lemma coeff_zero_im {s : ℝ} (u : QPSobolev N s) : (u.coeff 0).im = 0 := by
  have h0 := u.hermitian 0
  rw [neg_zero, Complex.star_def] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.conj_im] at him
  linarith

lemma coeff_zero_eq_re {s : ℝ} (u : QPSobolev N s) : u.coeff 0 = ((u.coeff 0).re : ℂ) :=
  Complex.ext rfl (by simp [coeff_zero_im u])

/-- Complex averaged integral of the Fourier evaluation of $u \in H^s_{qp}$ ($s > N/2$) for
non-resonant $\alpha$: it equals the zeroth Fourier coefficient $\hat{u}(0)$. -/
theorem hasAveragedIntegralC_evalComplex {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegralC (u.evalComplex α) (u.coeff 0) :=
  (hasAveragedIntegralC_tsum_exp (freqDot_zero α) ((isNonresonant_iff α).mp hα)
    (summable_norm_coeff hs u)).congr fun x ↦ (u.evalComplex_def α x).symm

end QPSobolev

/-- For $s > N/2$, non-resonant $\alpha$, and $u \in H^s_{qp}$, the pointwise evaluation
$u(\cdot)$ has averaged integral $\mathrm{Re}\,\hat{u}(0)$. -/
theorem hasAveragedIntegral_eval {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral (u.eval α) (u.coeff 0).re := by
  have hc : Continuous (u.evalComplex α) := by
    have heq : u.evalComplex α = fun x ↦ (u.eval α x : ℂ) :=
      funext fun x ↦ QPSobolev.evalComplex_eq_ofReal α u x (QPSobolev.summable_norm_coeff hs u)
    rw [heq]
    exact Complex.continuous_ofReal.comp (QPSobolev.continuous_eval hs α u)
  exact ((QPSobolev.hasAveragedIntegralC_evalComplex hs hα u).re
    fun R ↦ hc.intervalIntegrable (-R) R).congr fun x ↦ (u.eval_def α x).symm

/-- For $s > N/2$, non-resonant $\alpha$, and $u \in H^s_{qp}$, the averaged integral of
$u(\cdot)$ equals $\mathrm{Re}\,\hat{u}(0)$. -/
theorem averagedIntegral_eval {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    averagedIntegral (u.eval α) = (u.coeff 0).re :=
  (hasAveragedIntegral_eval hs hα u).averagedIntegral_eq

/-- Parseval identity for averaged integrals: for $s > N/2$, non-resonant $\alpha$, and
$u, v \in H^s_{qp}$, the pointwise product $u(x) v(x)$ has averaged integral
$\langle u, v \rangle_{L^2_{qp}}$. -/
theorem hasAveragedIntegral_eval_mul {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u v : QPSobolev N s) :
    HasAveragedIntegral (fun x ↦ u.eval α x * v.eval α x)
      ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) u,
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) v⟫_ℝ := by
  let hs_nn := QPSobolev.nonneg_of_div_two_lt hs
  have havg := hasAveragedIntegral_eval hs hα (QPSobolev.algebraMul hs u v)
  have h0 : ((QPSobolev.algebraMul hs u v).coeff 0).re =
      ⟪QPSobolev.toL2 hs_nn u, QPSobolev.toL2 hs_nn v⟫_ℝ := by
    have hc : (QPSobolev.algebraMul hs u v).coeff 0 =
        (⟪QPSobolev.toL2 hs_nn u, QPSobolev.toL2 hs_nn v⟫_ℝ : ℂ) := by
      rw [QPSobolev.algebraMul_coeff, ← QPSobolev.tsum_coeff_mul_neg_zero]
      exact tsum_congr fun j ↦ by simp
    rw [hc, Complex.ofReal_re]
  rw [h0] at havg
  exact havg.congr fun x ↦ QPSobolev.eval_algebraMul hs α u v x

/-- Averaged integral value of a pointwise product $u(x) v(x)$ for $s > N/2$ and non-resonant
$\alpha$. -/
theorem averagedIntegral_eval_mul {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u v : QPSobolev N s) :
    averagedIntegral (fun x ↦ u.eval α x * v.eval α x) =
      ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) u,
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) v⟫_ℝ :=
  (hasAveragedIntegral_eval_mul hs hα u v).averagedIntegral_eq

private def polyEvalQPSobolev {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s)
    (P : Polynomial ℝ) : QPSobolev N s :=
  ∑ i ∈ P.support, P.coeff i • QPSobolev.algebraPow hs u i

private lemma eval_polyEvalQPSobolev {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) (P : Polynomial ℝ) (x : ℝ) :
    (polyEvalQPSobolev hs u P).eval α x = P.eval (u.eval α x) := by
  classical
  have hfin : ∀ F : Finset ℕ, (∑ i ∈ F, P.coeff i • QPSobolev.algebraPow hs u i).eval α x =
      ∑ i ∈ F, P.coeff i * (u.eval α x) ^ i := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, QPSobolev.eval_add hs, QPSobolev.eval_smul,
        QPSobolev.eval_algebraPow, ih, Finset.sum_insert ha]
  rw [polyEvalQPSobolev, hfin P.support, Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- Every continuous function composed with $u(\cdot)$ ($u \in H^s_{qp}$, $s > N/2$, $\alpha$
non-resonant) admits an averaged integral, proved via Weierstrass polynomial approximation on the
compact range $[-M, M]$ of $u$. -/
theorem exists_hasAveragedIntegral_comp_continuous {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    ∃ L : ℝ, HasAveragedIntegral (fun x ↦ Φ (u.eval α x)) L := by
  let M : ℝ := sobolevConst N s * ‖u‖
  have hmem : ∀ x : ℝ, u.eval α x ∈ Set.Icc (-M) M := fun x ↦
    abs_le.mp (QPSobolev.abs_eval_le hs α u x)
  have happrox : ∀ n : ℕ, ∃ P : Polynomial ℝ,
      ∀ y ∈ Set.Icc (-M) M, |P.eval y - Φ y| < 1 / ((n : ℝ) + 1) := fun n ↦
    exists_polynomial_near_of_continuousOn (-M) M Φ hΦ.continuousOn _ (by positivity)
  choose P hP using happrox
  let fn : ℕ → ℝ → ℝ := fun n x ↦ (polyEvalQPSobolev hs u (P n)).eval α x
  have hunif : TendstoUniformly fn (fun x ↦ Φ (u.eval α x)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N₀] with n hn x
    rw [Real.dist_eq]
    dsimp only [fn]
    rw [eval_polyEvalQPSobolev, abs_sub_comm]
    refine (hP n (u.eval α x) (hmem x)).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN₀' : 1 / ε < (n : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (one_div_lt hn_pos hε).mpr hN₀'
  have hcont_g : Continuous (fun x ↦ Φ (u.eval α x)) := hΦ.comp (QPSobolev.continuous_eval hs α u)
  obtain ⟨L, hL, _⟩ := exists_hasAveragedIntegral_of_tendstoUniformly hunif
    (fun n R ↦ (QPSobolev.continuous_eval hs α _).intervalIntegrable (-R) R)
    (fun R ↦ hcont_g.intervalIntegrable (-R) R)
    (fun n ↦ hasAveragedIntegral_eval hs hα (polyEvalQPSobolev hs u (P n)))
  exact ⟨L, hL⟩

/-- For $p \ge 0$, $s > N/2$, non-resonant $\alpha$, and $u \in H^s_{qp}$, the function
$x \mapsto |u(x)|^p$ admits an averaged integral. -/
theorem exists_hasAveragedIntegral_abs_rpow {N : ℕ} {s p : ℝ} (hp : 0 ≤ p)
    (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    ∃ L : ℝ, HasAveragedIntegral (fun x ↦ |u.eval α x| ^ p) L :=
  exists_hasAveragedIntegral_comp_continuous hs hα u
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp)

/-! ### Helper Predicates for Nonnegative Real Fourier Coefficients -/

private def HasNonnegRealCoeff {N : ℕ} {s : ℝ} (u : QPSobolev N s) : Prop :=
  ∀ k : Fin N → ℤ, (u.coeff k).im = 0 ∧ 0 ≤ (u.coeff k).re

private lemma hasNonnegRealCoeff_constOne {N : ℕ} (s : ℝ) :
    HasNonnegRealCoeff (QPSobolev.constOne (N := N) s) := fun k ↦ by
  simp only [QPSobolev.constOne_coeff]; split_ifs <;> norm_num

private lemma hasNonnegRealCoeff_algebraMul {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {u v : QPSobolev N s} (hu : HasNonnegRealCoeff u) (hv : HasNonnegRealCoeff v) :
    HasNonnegRealCoeff (QPSobolev.algebraMul hs u v) := fun k ↦ by
  have hsum := summable_conv_term u.coeff v.coeff
    (QPSobolev.summable_norm_coeff hs u)
    (QPSobolev.summable_norm_sq_of_nonneg (QPSobolev.nonneg_of_div_two_lt hs) v) k
  have hterm : ∀ j : Fin N → ℤ, (u.coeff j * v.coeff (k - j)).im = 0 ∧
      0 ≤ (u.coeff j * v.coeff (k - j)).re := fun j ↦ by
    rw [Complex.mul_im, (hu j).1, (hv (k - j)).1, mul_zero, zero_mul, add_zero,
      Complex.mul_re, (hu j).1, (hv (k - j)).1, mul_zero, sub_zero]
    exact ⟨rfl, mul_nonneg (hu j).2 (hv (k - j)).2⟩
  rw [QPSobolev.algebraMul_coeff]
  have him : (∑' j, u.coeff j * v.coeff (k - j)).im = 0 := by
    have h := Complex.imCLM.map_tsum hsum
    simp only [Complex.imCLM_apply] at h
    rw [h]; simp [(hterm _).1]
  have hre : 0 ≤ (∑' j, u.coeff j * v.coeff (k - j)).re := by
    have h := Complex.reCLM.map_tsum hsum
    simp only [Complex.reCLM_apply] at h
    rw [h]; exact tsum_nonneg fun j ↦ (hterm j).2
  exact ⟨him, hre⟩

private lemma le_re_algebraMul_coeff {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {u v : QPSobolev N s} (hu : HasNonnegRealCoeff u) (hv : HasNonnegRealCoeff v)
    (k j₀ : Fin N → ℤ) :
    (u.coeff j₀).re * (v.coeff (k - j₀)).re ≤
      ((QPSobolev.algebraMul hs u v).coeff k).re := by
  have hsum := summable_conv_term u.coeff v.coeff
    (QPSobolev.summable_norm_coeff hs u)
    (QPSobolev.summable_norm_sq_of_nonneg (QPSobolev.nonneg_of_div_two_lt hs) v) k
  have hre_map := Complex.reCLM.map_tsum hsum
  simp only [Complex.reCLM_apply] at hre_map
  rw [QPSobolev.algebraMul_coeff, hre_map]
  have hsum_re : Summable (fun j : Fin N → ℤ ↦ (u.coeff j * v.coeff (k - j)).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hsum
  have hle := hsum_re.le_tsum j₀ fun j _ ↦ by
    rw [Complex.mul_re, (hu j).1, (hv (k - j)).1, mul_zero, sub_zero]
    exact mul_nonneg (hu j).2 (hv (k - j)).2
  simpa only [Complex.mul_re, (hu j₀).1, (hv (k - j₀)).1, mul_zero, sub_zero] using hle

private lemma hasNonnegRealCoeff_algebraPow {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {u : QPSobolev N s} (hu : HasNonnegRealCoeff u) :
    ∀ n : ℕ, HasNonnegRealCoeff (QPSobolev.algebraPow hs u n)
  | 0 => by simpa using hasNonnegRealCoeff_constOne (N := N) s
  | n + 1 => by
      rw [QPSobolev.algebraPow_succ]
      exact hasNonnegRealCoeff_algebraMul hs (hasNonnegRealCoeff_algebraPow hs hu n) hu

/-! ### Section 2: Remark 31 — Failure of Quasiperiodic Gagliardo–Nirenberg (`L1887–1901`) -/

/-- Mean-value $\mathcal{L}^p$ functional (`L1889–1890`):
$\|f\|_{\mathcal{L}^p} = \left(\lim_{R \to \infty} \frac{1}{2R}
\int_{-R}^R |f(x)|^p\, dx\right)^{1/p}$. -/
def meanLpNorm (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (averagedIntegral (fun x ↦ |f x| ^ p)) ^ (1 / p)

lemma meanLpNorm_def (p : ℝ) (f : ℝ → ℝ) :
    meanLpNorm p f = (averagedIntegral (fun x ↦ |f x| ^ p)) ^ (1 / p) := by rfl

private lemma nonneg_of_hasAveragedIntegral_abs_rpow {p L : ℝ} {f : ℝ → ℝ}
    (hf : HasAveragedIntegral (fun x ↦ |f x| ^ p) L) : 0 ≤ L := by
  refine ge_of_tendsto (hasAveragedIntegral_def.mp hf) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine mul_nonneg (by positivity) ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p

lemma meanLpNorm_nonneg_of_exists {p : ℝ} {f : ℝ → ℝ}
    (hf : ∃ L, HasAveragedIntegral (fun x ↦ |f x| ^ p) L) : 0 ≤ meanLpNorm p f := by
  obtain ⟨L, hL⟩ := hf
  rw [meanLpNorm_def, hL.averagedIntegral_eq]
  exact Real.rpow_nonneg (nonneg_of_hasAveragedIntegral_abs_rpow hL) _

/-- Rescaling invariance of `meanLpNorm` (`L1892`): $\|f(\cdot / r)\|_{\mathcal{L}^p} =
\|f\|_{\mathcal{L}^p}$ for every $r > 0$ whenever $|f|^p$ admits an averaged integral. -/
theorem meanLpNorm_comp_div {p r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ∃ L, HasAveragedIntegral (fun x ↦ |f x| ^ p) L) :
    meanLpNorm p (fun x ↦ f (x / r)) = meanLpNorm p f := by
  obtain ⟨L, hL⟩ := hf
  rw [meanLpNorm_def, meanLpNorm_def, (hasAveragedIntegral_comp_div hr hL).averagedIntegral_eq,
    hL.averagedIntegral_eq]

/-- Positive homogeneity of `meanLpNorm` for $p > 0$:
$\|c f\|_{\mathcal{L}^p} = |c| \|f\|_{\mathcal{L}^p}$. -/
theorem meanLpNorm_const_mul {p : ℝ} (hp : 0 < p) (c : ℝ) {f : ℝ → ℝ}
    (hf : ∃ L, HasAveragedIntegral (fun x ↦ |f x| ^ p) L) :
    meanLpNorm p (fun x ↦ c * f x) = |c| * meanLpNorm p f := by
  obtain ⟨L, hL⟩ := hf
  have hL_nn : 0 ≤ L := nonneg_of_hasAveragedIntegral_abs_rpow hL
  have hmul : HasAveragedIntegral (fun x ↦ |c * f x| ^ p) (|c| ^ p * L) :=
    (hL.const_mul (|c| ^ p)).congr fun x ↦ by
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x))]
  rw [meanLpNorm_def, meanLpNorm_def, hmul.averagedIntegral_eq, hL.averagedIntegral_eq,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hL_nn,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

namespace QPSobolev

variable {N : ℕ}

/-- Physical homogeneous fractional derivative $|\partial_x|^r : H^s_{qp} \to H^{s - r}_{qp}$
($r \ge 0$) associated with frequency vector $\alpha$, acting on Fourier mode $k$ by multiplier
$|\alpha \cdot k|^r$ (`L1893`). -/
def physFracDeriv {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    QPSobolev N s →L[ℝ] QPSobolev N (s - r) :=
  ofMultiplier (fun k ↦ ((|freqDot α k| ^ r : ℝ) : ℂ)) (freqNorm α ^ r)
    (Real.rpow_nonneg (freqNorm_nonneg α) r)
    (fun k ↦ by simp [Complex.conj_ofReal])
    (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      have h1 : |freqDot α k| ≤ freqNorm α * jpBracket k :=
        (abs_freqDot_le α k).trans
          (mul_le_mul_of_nonneg_left (latticeNorm_le_jpBracket k) (freqNorm_nonneg α))
      have h2 : |freqDot α k| ^ r ≤ freqNorm α ^ r * jpBracket k ^ r :=
        (Real.rpow_le_rpow (abs_nonneg _) h1 hr).trans_eq
          (Real.mul_rpow (freqNorm_nonneg α) (jpBracket_pos k).le)
      calc jpBracket k ^ (s - r) * |freqDot α k| ^ r
          ≤ jpBracket k ^ (s - r) * (freqNorm α ^ r * jpBracket k ^ r) :=
            mul_le_mul_of_nonneg_left h2 (jpBracket_rpow_pos k (s - r)).le
        _ = freqNorm α ^ r * (jpBracket k ^ (s - r) * jpBracket k ^ r) := by ring
        _ = freqNorm α ^ r * jpBracket k ^ s := by
            rw [← Real.rpow_add (jpBracket_pos k), sub_add_cancel])

@[simp] lemma physFracDeriv_coeff {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (u : QPSobolev N s) (k : Fin N → ℤ) :
    (physFracDeriv α r hr u).coeff k = ((|freqDot α k| ^ r : ℝ) : ℂ) * u.coeff k := by
  simp only [physFracDeriv, ofMultiplier_coeff]

lemma opNorm_physFracDeriv_le {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ‖physFracDeriv (N := N) (s := s) α r hr‖ ≤ freqNorm α ^ r :=
  opNorm_ofMultiplier_le _ _ _ _ _

lemma norm_physFracDeriv_le {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r) (u : QPSobolev N s) :
    ‖physFracDeriv α r hr u‖ ≤ freqNorm α ^ r * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_physFracDeriv_le (N := N) (s := s) α r hr)
      (norm_nonneg u))

/-- Rescaling the frequency vector by $\lambda^{-1}$ ($\lambda \neq 0$) rescales spatial
evaluation as $u_\lambda(x) = u(x / \lambda)$ (`L1892`). -/
theorem eval_inv_smul {s : ℝ} (α : Fin N → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : QPSobolev N s) (x : ℝ) :
    u.eval (lam⁻¹ • α) x = u.eval α (x / lam) := by
  rw [eval_def (lam⁻¹ • α) u x, evalComplex_def, eval_def α u (x / lam), evalComplex_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hdot : freqDot (lam⁻¹ • α) k = lam⁻¹ * freqDot α k := by
    simp only [freqDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hdot]; congr 2
  push_cast; field_simp [hlam]

/-- Fourier-space scaling of `physFracDeriv` under $\alpha \mapsto \lambda^{-1} \alpha$
(`L1893`): $|\partial_x|^r_{\lambda^{-1}\alpha} u = \lambda^{-r} |\partial_x|^r_\alpha u$ for
$\lambda > 0$. -/
theorem physFracDeriv_inv_smul {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r) {lam : ℝ}
    (hlam : 0 < lam) (u : QPSobolev N s) :
    physFracDeriv (lam⁻¹ • α) r hr u = (lam ^ (-r)) • physFracDeriv α r hr u := by
  ext k
  simp only [physFracDeriv_coeff, smul_coeff]
  have hdot : |freqDot (lam⁻¹ • α) k| = lam⁻¹ * |freqDot α k| := by
    have h1 : freqDot (lam⁻¹ • α) k = lam⁻¹ * freqDot α k := by
      simp only [freqDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
  rw [hdot, Real.mul_rpow (inv_nonneg.mpr hlam.le) (abs_nonneg _), Real.inv_rpow hlam.le,
    ← Real.rpow_neg hlam.le]
  push_cast; ring

/-- Pointwise scaling of `physFracDeriv` (`L1893`):
$(D^r_x u_\lambda)(x) = \lambda^{-r} (D^r_x u)(x / \lambda)$ for $\lambda > 0$. -/
theorem eval_physFracDeriv_inv_smul {s : ℝ} (α : Fin N → ℝ) (r : ℝ) (hr : 0 ≤ r) {lam : ℝ}
    (hlam : 0 < lam) (u : QPSobolev N s) (x : ℝ) :
    (physFracDeriv (lam⁻¹ • α) r hr u).eval (lam⁻¹ • α) x =
      lam ^ (-r) * (physFracDeriv α r hr u).eval α (x / lam) := by
  rw [physFracDeriv_inv_smul α r hr hlam u, eval_smul, eval_inv_smul α hlam.ne']

end QPSobolev

/-- Scaling of the $\mathcal{L}^p$ mean norm of `physFracDeriv` (`L1894`): for $p > 0$, $r \ge 0$,
$s - r > N/2$, non-resonant $\alpha$, and $\lambda > 0$,
$\|D^r_x u_\lambda\|_{\mathcal{L}^p} = \lambda^{-r} \|D^r_x u\|_{\mathcal{L}^p}$. -/
theorem meanLpNorm_physFracDeriv_inv_smul {N : ℕ} {s r p lam : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hs : (N : ℝ) / 2 < s - r) {α : Fin N → ℝ} (hα : IsNonresonant α) (hlam : 0 < lam)
    (u : QPSobolev N s) :
    meanLpNorm p ((QPSobolev.physFracDeriv (lam⁻¹ • α) r hr u).eval (lam⁻¹ • α)) =
      lam ^ (-r) * meanLpNorm p ((QPSobolev.physFracDeriv α r hr u).eval α) := by
  have havg := exists_hasAveragedIntegral_abs_rpow hp.le hs hα (QPSobolev.physFracDeriv α r hr u)
  have hdiv : ∃ L, HasAveragedIntegral
      (fun x ↦ |(QPSobolev.physFracDeriv α r hr u).eval α (x / lam)| ^ p) L := by
    obtain ⟨L, hL⟩ := havg
    exact ⟨L, hasAveragedIntegral_comp_div hlam hL⟩
  have hfun : (QPSobolev.physFracDeriv (lam⁻¹ • α) r hr u).eval (lam⁻¹ • α) =
      fun x ↦ lam ^ (-r) * (QPSobolev.physFracDeriv α r hr u).eval α (x / lam) :=
    funext (QPSobolev.eval_physFracDeriv_inv_smul α r hr hlam u)
  rw [hfun, meanLpNorm_const_mul hp (lam ^ (-r)) hdiv,
    abs_of_pos (Real.rpow_pos_of_pos hlam (-r)), meanLpNorm_comp_div hlam havg]

/-- General scaling refutation of the quasiperiodic Gagliardo–Nirenberg inequality (`L1895–1900`):
if a single witness $u \in H^s_{qp}$ at a non-resonant frequency $\alpha$ admits averaged integrals
for $|u|^q$, $|u|^r$, and $|D^{s_{\mathrm{d}}}_x u|^p$ with $\|u\|_{\mathcal{L}^q} > 0$, then for
$s_{\mathrm{d}} > 0$, $p > 0$, and $\theta > 0$ there is no uniform constant $C$ valid across
non-resonant frequencies. -/
theorem not_quasiperiodic_gagliardo_nirenberg_of_witness {N : ℕ}
    {s s_deriv p q r_exp θ : ℝ} (hs_deriv : 0 < s_deriv) (hp : 0 < p) (hθ : 0 < θ)
    {α : Fin N → ℝ} (hα : IsNonresonant α) {u : QPSobolev N s}
    (hq_avg : ∃ L, HasAveragedIntegral (fun x ↦ |u.eval α x| ^ q) L)
    (hr_avg : ∃ L, HasAveragedIntegral (fun x ↦ |u.eval α x| ^ r_exp) L)
    (hp_avg : ∃ L, HasAveragedIntegral
      (fun x ↦ |(QPSobolev.physFracDeriv α s_deriv hs_deriv.le u).eval α x| ^ p) L)
    (hq_pos : 0 < meanLpNorm q (u.eval α)) :
    ¬ ∃ C : ℝ, ∀ (β : Fin N → ℝ), IsNonresonant β → ∀ v : QPSobolev N s,
      meanLpNorm q (v.eval β) ≤
        C * meanLpNorm r_exp (v.eval β) ^ (1 - θ) *
          meanLpNorm p ((QPSobolev.physFracDeriv β s_deriv hs_deriv.le v).eval β) ^ θ := by
  rintro ⟨C, hC⟩
  let Mr : ℝ := meanLpNorm r_exp (u.eval α)
  let Mp : ℝ := meanLpNorm p ((QPSobolev.physFracDeriv α s_deriv hs_deriv.le u).eval α)
  have hMp_nn : 0 ≤ Mp := meanLpNorm_nonneg_of_exists hp_avg
  let K : ℝ := C * Mr ^ (1 - θ) * Mp ^ θ
  have hbound : ∀ lam : ℝ, 0 < lam →
      meanLpNorm q (u.eval α) ≤ K * lam ^ (-(s_deriv * θ)) := by
    intro lam hlam
    have hβ : IsNonresonant (lam⁻¹ • α) := hα.smul_ne_zero (inv_ne_zero hlam.ne')
    have hineq := hC (lam⁻¹ • α) hβ u
    have hfun_u : u.eval (lam⁻¹ • α) = fun x ↦ u.eval α (x / lam) :=
      funext (QPSobolev.eval_inv_smul α hlam.ne' u)
    have hq_eq : meanLpNorm q (u.eval (lam⁻¹ • α)) = meanLpNorm q (u.eval α) := by
      rw [hfun_u]; exact meanLpNorm_comp_div hlam hq_avg
    have hr_eq : meanLpNorm r_exp (u.eval (lam⁻¹ • α)) = Mr := by
      rw [hfun_u]; exact meanLpNorm_comp_div hlam hr_avg
    have hp_div : ∃ L, HasAveragedIntegral
        (fun x ↦ |(QPSobolev.physFracDeriv α s_deriv hs_deriv.le u).eval α (x / lam)| ^ p) L := by
      obtain ⟨L, hL⟩ := hp_avg
      exact ⟨L, hasAveragedIntegral_comp_div hlam hL⟩
    have hp_eq : meanLpNorm p
        ((QPSobolev.physFracDeriv (lam⁻¹ • α) s_deriv hs_deriv.le u).eval (lam⁻¹ • α)) =
        lam ^ (-s_deriv) * Mp := by
      have hfun_d := funext (QPSobolev.eval_physFracDeriv_inv_smul α s_deriv hs_deriv.le hlam u)
      rw [hfun_d, meanLpNorm_const_mul hp (lam ^ (-s_deriv)) hp_div,
        abs_of_pos (Real.rpow_pos_of_pos hlam (-s_deriv)), meanLpNorm_comp_div hlam hp_avg]
    rw [hq_eq, hr_eq, hp_eq,
      Real.mul_rpow (Real.rpow_nonneg hlam.le (-s_deriv)) hMp_nn,
      ← Real.rpow_mul hlam.le, neg_mul] at hineq
    exact hineq.trans_eq (by dsimp [K]; ring)
  have htend : Tendsto (fun lam : ℝ ↦ K * lam ^ (-(s_deriv * θ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (mul_pos hs_deriv hθ)).const_mul K
  have hle0 : meanLpNorm q (u.eval α) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam using hbound lam hlam
  linarith

private lemma meanLpNorm_cosOnePlusCosSqrtTwo_pos {s q : ℝ} (hs : (2 : ℝ) / 2 < s) (hq : 0 < q) :
    0 < meanLpNorm q ((QPSobolev.cosOnePlusCosSqrtTwo s).eval sqrtTwoFreq) := by
  let u := QPSobolev.cosOnePlusCosSqrtTwo s
  let f := u.eval sqrtTwoFreq
  have hu_nn : HasNonnegRealCoeff u := fun k ↦ by
    simp only [u, QPSobolev.cosOnePlusCosSqrtTwo_coeff]; split_ifs <;> norm_num
  have hf_le : ∀ x : ℝ, |f x| ≤ 2 := fun x ↦ by
    have hev : f x = Real.cos x + Real.cos (Real.sqrt 2 * x) :=
      QPSobolev.eval_cosOnePlusCosSqrtTwo s x
    rw [hev]
    linarith [(abs_add_le (Real.cos x) (Real.cos (Real.sqrt 2 * x))).trans
      (add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one _))]
  let m : ℕ := Nat.ceil (q / 2) + 1
  have hqm : q ≤ (2 * m : ℕ) := by
    have hceil : q / 2 ≤ Nat.ceil (q / 2) := Nat.le_ceil _
    push_cast [m]; linarith
  have hpt : ∀ x : ℝ, (2 : ℝ) ^ (q - (2 * m : ℕ)) * (f x) ^ (2 * m) ≤ |f x| ^ q := fun x ↦ by
    by_cases hfx : f x = 0
    · simp [hfx, Real.zero_rpow hq.ne', zero_pow (by positivity : 2 * m ≠ 0)]
    · have habs_pos : 0 < |f x| := abs_pos.mpr hfx
      have hdiv_le : |f x| / 2 ≤ 1 := (div_le_one zero_lt_two).mpr (hf_le x)
      have hrpow_le : (|f x| / 2) ^ ((2 * m : ℕ) : ℝ) ≤ (|f x| / 2) ^ q :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos habs_pos zero_lt_two) hdiv_le hqm
      rw [Real.div_rpow habs_pos.le zero_le_two, Real.div_rpow habs_pos.le zero_le_two,
        Real.rpow_natCast] at hrpow_le
      have hf_even : |f x| ^ (2 * m) = (f x) ^ (2 * m) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [hf_even] at hrpow_le
      have h2pos1 : 0 < (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
      have h2pos2 : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos zero_lt_two q
      rw [div_le_div_iff₀ h2pos1 h2pos2] at hrpow_le
      rw [Real.rpow_sub zero_lt_two, div_mul_eq_mul_div, div_le_iff₀ h2pos1]
      linarith
  obtain ⟨Lq, hLq⟩ := exists_hasAveragedIntegral_abs_rpow hq.le hs isNonresonant_sqrtTwoFreq u
  have hpow_avg : HasAveragedIntegral (fun x ↦ (f x) ^ (2 * m))
      ((QPSobolev.algebraPow hs u (2 * m)).coeff 0).re :=
    (hasAveragedIntegral_eval hs isNonresonant_sqrtTwoFreq
      (QPSobolev.algebraPow hs u (2 * m))).congr
      fun x ↦ QPSobolev.eval_algebraPow hs sqrtTwoFreq u (2 * m) x
  have hlow_avg := hpow_avg.const_mul ((2 : ℝ) ^ (q - (2 * m : ℕ)))
  have hcont_low : Continuous (fun x ↦ (2 : ℝ) ^ (q - (2 * m : ℕ)) * (f x) ^ (2 * m)) :=
    continuous_const.mul ((QPSobolev.continuous_eval hs sqrtTwoFreq u).pow (2 * m))
  have hcont_hi : Continuous (fun x ↦ |f x| ^ q) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le).comp
      (QPSobolev.continuous_eval hs sqrtTwoFreq u)
  have hmono := hlow_avg.mono hLq (fun R ↦ hcont_low.intervalIntegrable (-R) R)
    (fun R ↦ hcont_hi.intervalIntegrable (-R) R) hpt
  have hcoeff_pos : 0 < ((QPSobolev.algebraPow hs u (2 * m)).coeff 0).re := by
    let e1 : Fin 2 → ℤ := ![1, 0]
    have hu_e1 : (u.coeff e1).re = 1 / 2 := by simp [u, e1]
    have hu_ne1 : (u.coeff (-e1)).re = 1 / 2 := by simp [u, e1]
    have hind : ∀ r : ℕ, (1 / 2 : ℝ) ^ (2 * r) ≤
        ((QPSobolev.algebraPow hs u (2 * r)).coeff 0).re := by
      intro r
      induction r with
      | zero => simp [QPSobolev.algebraPow_zero, QPSobolev.constOne_coeff]
      | succ r ih =>
        let v := QPSobolev.algebraPow hs u (2 * r)
        let w := QPSobolev.algebraMul hs v u
        have hv_nn := hasNonnegRealCoeff_algebraPow hs hu_nn (2 * r)
        have hw_nn := hasNonnegRealCoeff_algebraMul hs hv_nn hu_nn
        have hstep1 := le_re_algebraMul_coeff hs hv_nn hu_nn e1 0
        rw [sub_zero, hu_e1] at hstep1
        have hstep2 := le_re_algebraMul_coeff hs hw_nn hu_nn 0 e1
        rw [zero_sub, hu_ne1] at hstep2
        have hv2_eq : QPSobolev.algebraPow hs u (2 * (r + 1)) = QPSobolev.algebraMul hs w u := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, QPSobolev.algebraPow_succ,
            QPSobolev.algebraPow_succ]
        rw [hv2_eq]
        calc (1 / 2 : ℝ) ^ (2 * (r + 1))
            = (1 / 2 : ℝ) ^ (2 * r) * (1 / 2) * (1 / 2) := by
              rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
          _ ≤ (w.coeff e1).re * (1 / 2) := by linarith [ih, hstep1]
          _ ≤ ((QPSobolev.algebraMul hs w u).coeff 0).re := hstep2
    exact lt_of_lt_of_le (by positivity) (hind m)
  have hLq_pos : 0 < Lq := lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hcoeff_pos) hmono
  rw [meanLpNorm_def, hLq.averagedIntegral_eq]
  exact Real.rpow_pos_of_pos hLq_pos (1 / q)

/-- Unconditional failure of the quasiperiodic Gagliardo–Nirenberg inequality (Remark 31,
`L1895–1900`): for $N = 2$, any fractional derivative order $s_{\mathrm{d}} > 0$, any Sobolev
index $s > 1 + s_{\mathrm{d}}$, and any exponents $p > 0$, $q > 0$, $r \ge 0$, $\theta > 0$,
there exists no constant $C$ such that
$\|v\|_{\mathcal{L}^q} \le C \|v\|_{\mathcal{L}^r}^{1 - \theta}
\|D^{s_{\mathrm{d}}}_x v\|_{\mathcal{L}^p}^\theta$ holds for all non-resonant frequencies
$\beta \in \mathbb{R}^2$ and all $v \in H^s_{qp}$. -/
theorem not_quasiperiodic_gagliardo_nirenberg {s s_deriv p q r_exp θ : ℝ}
    (hs_deriv : 0 < s_deriv) (hs : (2 : ℝ) / 2 + s_deriv < s)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r_exp) (hθ : 0 < θ) :
    ¬ ∃ C : ℝ, ∀ (β : Fin 2 → ℝ), IsNonresonant β → ∀ v : QPSobolev 2 s,
      meanLpNorm q (v.eval β) ≤
        C * meanLpNorm r_exp (v.eval β) ^ (1 - θ) *
          meanLpNorm p ((QPSobolev.physFracDeriv β s_deriv hs_deriv.le v).eval β) ^ θ := by
  have hs₀ : (2 : ℝ) / 2 < s := by linarith
  have hs_sub : (2 : ℝ) / 2 < s - s_deriv := by linarith
  exact not_quasiperiodic_gagliardo_nirenberg_of_witness hs_deriv hp hθ isNonresonant_sqrtTwoFreq
    (exists_hasAveragedIntegral_abs_rpow hq.le hs₀ isNonresonant_sqrtTwoFreq _)
    (exists_hasAveragedIntegral_abs_rpow hr hs₀ isNonresonant_sqrtTwoFreq _)
    (exists_hasAveragedIntegral_abs_rpow hp.le hs_sub isNonresonant_sqrtTwoFreq _)
    (meanLpNorm_cosOnePlusCosSqrtTwo_pos hs₀ hq)

/-- Concrete instance of Remark 31 (`L1896–1900`) at exponents $(p, q, r, \theta) =
(2, 4, 2, 1/2)$, satisfying the exact Gagliardo–Nirenberg scaling relation
$\frac{1}{q} = \theta(\frac{1}{p} - \frac{1}{2}) + (1 - \theta)\frac{1}{r}$ displayed in `L1896`
and refuting the inequality for every $s_{\mathrm{d}} > 0$ and $s > 1 + s_{\mathrm{d}}$. -/
theorem exists_gagliardo_nirenberg_scaling_counterexample {s s_deriv : ℝ}
    (hs_deriv : 0 < s_deriv) (hs : (2 : ℝ) / 2 + s_deriv < s) :
    ∃ p q r_exp θ : ℝ,
      1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r_exp ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / q = θ * (1 / p - 1 / 2) + (1 - θ) * (1 / r_exp) ∧
      ¬ ∃ C : ℝ, ∀ (β : Fin 2 → ℝ), IsNonresonant β → ∀ v : QPSobolev 2 s,
        meanLpNorm q (v.eval β) ≤
          C * meanLpNorm r_exp (v.eval β) ^ (1 - θ) *
            meanLpNorm p ((QPSobolev.physFracDeriv β s_deriv hs_deriv.le v).eval β) ^ θ :=
  ⟨2, 4, 2, 1 / 2, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, not_quasiperiodic_gagliardo_nirenberg hs_deriv hs
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Section 3: Conserved Quantities `CQ1`–`CQ4` and Fourier / Averaged Equivalences -/

private lemma summable_coeff_mul_neg_zero {N : ℕ} (a b : QPSobolev N 0) :
    Summable (fun k : Fin N → ℤ ↦ a.coeff k * b.coeff (-k)) := by
  have ha := QPSobolev.summable_norm_sq_of_nonneg le_rfl a
  have hb := QPSobolev.summable_norm_sq_of_nonneg le_rfl b
  refine Summable.of_norm_bounded ((ha.add hb).mul_left (1 / 2 : ℝ)) fun k ↦ ?_
  rw [norm_mul, b.hermitian, norm_star]
  nlinarith [sq_nonneg (‖a.coeff k‖ - ‖b.coeff k‖)]

/-- First Benjamin–Ono conserved quantity ((25), `L1863–1865`): the mass
$\mathrm{Re}\,\hat{u}(0)$. -/
def cqMass {N : ℕ} {s : ℝ} (u : QPSobolev N s) : ℝ := (u.coeff 0).re

lemma cqMass_def {N : ℕ} {s : ℝ} (u : QPSobolev N s) : cqMass u = (u.coeff 0).re := by rfl

@[simp] lemma cqMass_castLE {N : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : QPSobolev N s₂) :
    cqMass (QPSobolev.castLE h u) = cqMass u := by
  simp [cqMass_def, QPSobolev.castLE_coeff]

/-- Because $u$ is Hermitian-symmetric, the zeroth Fourier coefficient $\hat{u}(0)$ in (25)
is purely real and equals `(cqMass u : ℂ)`. -/
theorem coeff_zero_eq_ofReal_cqMass {N : ℕ} {s : ℝ} (u : QPSobolev N s) :
    u.coeff 0 = (cqMass u : ℂ) := QPSobolev.coeff_zero_eq_re u

/-- Continuity of `cqMass` on `QPSobolev N s`. -/
theorem continuous_cqMass {N : ℕ} {s : ℝ} : Continuous (cqMass (N := N) (s := s)) := by
  have h : cqMass (N := N) (s := s) = fun u ↦ Complex.reCLM (QPSobolev.coeffCLM 0 u) :=
    funext fun _ ↦ by simp [cqMass_def]
  rw [h]; exact Complex.reCLM.continuous.comp (QPSobolev.coeffCLM 0).continuous

/-- `HasAveragedIntegral` form of (25) (`L1864`). -/
theorem hasAveragedIntegral_cqMass {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral (u.eval α) (cqMass u) := hasAveragedIntegral_eval hs hα u

/-- Averaged-integral equivalence for (25) (`L1864`). -/
theorem cqMass_eq_averagedIntegral {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    cqMass u = averagedIntegral (u.eval α) := (averagedIntegral_eval hs hα u).symm

/-- Second Benjamin–Ono conserved quantity ((26), `L1867–1869`): the momentum
$\|u\|_{L^2_{qp}}^2$. -/
def cqMomentum {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) : ℝ :=
  ‖QPSobolev.toL2 hs u‖ ^ 2

lemma cqMomentum_def {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) :
    cqMomentum hs u = ‖QPSobolev.toL2 hs u‖ ^ 2 := by rfl

lemma cqMomentum_castLE {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) (u : QPSobolev N s₂) :
    cqMomentum hs₁ (QPSobolev.castLE h u) = cqMomentum (hs₁.trans h) u := by
  simp [cqMomentum_def, QPSobolev.toL2_castLE hs₁ h u]

/-- Continuity of `cqMomentum` on `QPSobolev N s`. -/
theorem continuous_cqMomentum {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Continuous (cqMomentum (N := N) hs) := ((QPSobolev.toL2 hs).continuous.norm).pow 2

/-- Fourier-series representation of (26) (`L1868`). -/
theorem cqMomentum_eq_tsum {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : QPSobolev N s) :
    cqMomentum hs u = (∑' k : Fin N → ℤ, u.coeff k * u.coeff (-k)).re := by
  have hc : ∑' k : Fin N → ℤ, u.coeff k * u.coeff (-k) =
      (⟪QPSobolev.toL2 hs u, QPSobolev.toL2 hs u⟫_ℝ : ℂ) := by
    simpa using QPSobolev.tsum_coeff_mul_neg_zero (QPSobolev.toL2 hs u) (QPSobolev.toL2 hs u)
  rw [hc, Complex.ofReal_re, real_inner_self_eq_norm_sq, cqMomentum_def]

/-- `HasAveragedIntegral` form of (26) (`L1868`). -/
theorem hasAveragedIntegral_cqMomentum {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral (fun x ↦ (u.eval α x) ^ 2)
      (cqMomentum (QPSobolev.nonneg_of_div_two_lt hs) u) := by
  rw [cqMomentum_def, ← real_inner_self_eq_norm_sq]
  exact (hasAveragedIntegral_eval_mul hs hα u u).congr fun x ↦ (sq (u.eval α x)).symm

/-- Averaged-integral equivalence for (26) (`L1868`). -/
theorem cqMomentum_eq_averagedIntegral {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (u : QPSobolev N s) :
    cqMomentum (QPSobolev.nonneg_of_div_two_lt hs) u =
      averagedIntegral (fun x ↦ (u.eval α x) ^ 2) :=
  (hasAveragedIntegral_cqMomentum hs hα u).averagedIntegral_eq.symm

/-- Third Benjamin–Ono conserved quantity ((27), `L1871–1874`): the energy
$\frac{1}{3} \langle u^2, u \rangle_{L^2_{qp}} + \langle H u_x, u \rangle_{L^2_{qp}}$ for
$s > N/2 + 1$. -/
def cqEnergy {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s) : ℝ :=
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  (1 / 3 : ℝ) * ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u), QPSobolev.toL2 hs_nn u⟫_ℝ +
    ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)),
      QPSobolev.toL2 hs_nn u⟫_ℝ

lemma cqEnergy_def {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqEnergy hs α u =
      (1 / 3 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u⟫_ℝ +
      ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u⟫_ℝ := by
  show cqEnergy hs α u = _
  rfl

lemma cqEnergy_castLE {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁)
    (hs₂ : (N : ℝ) / 2 + 1 < s₂) (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    cqEnergy hs₁ α (QPSobolev.castLE h u) = cqEnergy hs₂ α u := by
  have h1 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₁))
      (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs₁)
        (QPSobolev.castLE h u) (QPSobolev.castLE h u)) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₂))
        (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs₂) u u) := by ext k; simp
  have h2 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₁))
      (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (QPSobolev.castLE h u))) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₂))
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)) := by ext k; simp
  rw [cqEnergy_def, cqEnergy_def, h1, h2, QPSobolev.toL2_castLE]

private lemma continuous_algebraMul_diag {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    Continuous (fun u : QPSobolev N s ↦ QPSobolev.algebraMul hs u u) := by
  have h : (fun u : QPSobolev N s ↦ QPSobolev.algebraMul hs u u) =
      fun u ↦ QPSobolev.mulCLM hs u u := funext fun u ↦ (QPSobolev.mulCLM_apply hs u u).symm
  rw [h]; exact ((QPSobolev.mulCLM hs).continuous.comp continuous_id).clm_apply continuous_id

private lemma continuous_algebraPow {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    ∀ n : ℕ, Continuous (fun u : QPSobolev N s ↦ QPSobolev.algebraPow hs u n)
  | 0 => by simpa [QPSobolev.algebraPow_zero] using continuous_const
  | n + 1 => by
      have h : (fun u : QPSobolev N s ↦ QPSobolev.algebraPow hs u (n + 1)) =
          fun u ↦ QPSobolev.mulCLM hs (QPSobolev.algebraPow hs u n) u :=
        funext fun u ↦ by rw [QPSobolev.algebraPow_succ, QPSobolev.mulCLM_apply]
      rw [h]
      exact ((QPSobolev.mulCLM hs).continuous.comp
        (continuous_algebraPow hs n)).clm_apply continuous_id

/-- Continuity of `cqEnergy hs α` on `QPSobolev N s` ($s > N/2 + 1$). -/
theorem continuous_cqEnergy {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) :
    Continuous (cqEnergy (N := N) hs α) := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  exact (continuous_const.mul (Continuous.inner
    ((QPSobolev.toL2 hs_nn).continuous.comp (continuous_algebraMul_diag hs₀))
    (QPSobolev.toL2 hs_nn).continuous)).add (Continuous.inner
    ((QPSobolev.toL2 hs₁_nn).continuous.comp
      ((QPSobolev.hilbertTransform α).continuous.comp (QPSobolev.derivOp α).continuous))
    (QPSobolev.toL2 hs_nn).continuous)

/-- Fourier-series representation of (27) (`L1873`). -/
theorem cqEnergy_eq_tsum {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqEnergy hs α u =
      (∑' k : Fin N → ℤ,
        ((1 / 3 : ℂ) * (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u).coeff k *
            u.coeff (-k) +
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff k * u.coeff (-k))).re := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  let u2 := QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u)
  let u0 := QPSobolev.toL2 hs_nn u
  let hu_x := QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))
  have hs1 := (summable_coeff_mul_neg_zero u2 u0).mul_left (1 / 3 : ℂ)
  have hs2 := summable_coeff_mul_neg_zero hu_x u0
  have hcongr : (∑' k : Fin N → ℤ,
      ((1 / 3 : ℂ) * (QPSobolev.algebraMul hs₀ u u).coeff k * u.coeff (-k) +
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff k * u.coeff (-k))) =
      ∑' k : Fin N → ℤ, ((1 / 3 : ℂ) * (u2.coeff k * u0.coeff (-k)) +
        hu_x.coeff k * u0.coeff (-k)) :=
    tsum_congr fun k ↦ by simp only [u2, u0, hu_x, QPSobolev.toL2_coeff, mul_assoc]
  rw [hcongr, hs1.tsum_add hs2, tsum_mul_left, QPSobolev.tsum_coeff_mul_neg_zero,
    QPSobolev.tsum_coeff_mul_neg_zero]
  simp [cqEnergy_def, u2, u0, hu_x]

/-- `HasAveragedIntegral` form of (27) (`L1872`). -/
theorem hasAveragedIntegral_cqEnergy {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral
      (fun x ↦ (u.eval α x) ^ 3 / 3 +
        u.eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x)
      (cqEnergy hs α u) := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have h1 : HasAveragedIntegral (fun x ↦ (u.eval α x) ^ 3 / 3)
      ((1 / 3 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀)
          (QPSobolev.algebraMul hs₀ u u),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀) u⟫_ℝ) :=
    ((hasAveragedIntegral_eval_mul hs₀ hα (QPSobolev.algebraMul hs₀ u u) u).const_mul
      (1 / 3 : ℝ)).congr fun x ↦ by rw [QPSobolev.eval_algebraMul]; ring
  have h2 : HasAveragedIntegral
      (fun x ↦ u.eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x)
      ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₁)
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀) u⟫_ℝ := by
    have hmul := hasAveragedIntegral_eval_mul hs₁ hα
      (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)) (QPSobolev.castLE hle u)
    rw [QPSobolev.toL2_castLE] at hmul
    exact hmul.congr fun x ↦ by rw [QPSobolev.eval_castLE, mul_comm]
  rw [cqEnergy_def]
  exact h1.add h2
    (fun R ↦ (((QPSobolev.continuous_eval hs₀ α u).pow 3).div_const 3).intervalIntegrable (-R) R)
    (fun R ↦ ((QPSobolev.continuous_eval hs₀ α u).mul
      (QPSobolev.continuous_eval hs₁ α _)).intervalIntegrable (-R) R)

/-- Averaged-integral equivalence for (27) (`L1872`). -/
theorem cqEnergy_eq_averagedIntegral {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    cqEnergy hs α u =
      averagedIntegral (fun x ↦ (u.eval α x) ^ 3 / 3 +
        u.eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x) :=
  (hasAveragedIntegral_cqEnergy hs hα u).averagedIntegral_eq.symm

/-- Repaired fourth Benjamin–Ono conserved quantity (`L2006`), carrying the $+\,2 u_x^2$ kinetic
coefficient differentiated in `L2006–2058`:
$\frac{1}{4} \langle u^3, u \rangle_{L^2_{qp}} + \frac{3}{2} \langle u^2, H u_x \rangle_{L^2_{qp}}
+ 2 \|u_x\|_{L^2_{qp}}^2$. -/
def cqH1Repaired {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) : ℝ :=
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  (1 / 4 : ℝ) * ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 3), QPSobolev.toL2 hs_nn u⟫_ℝ +
    (3 / 2 : ℝ) * ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u),
      QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))⟫_ℝ +
    2 * ‖QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α u)‖ ^ 2

lemma cqH1Repaired_def {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqH1Repaired hs α u =
      (1 / 4 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs) u 3),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u⟫_ℝ +
      (3 / 2 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))⟫_ℝ +
      2 * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.derivOp α u)‖ ^ 2 := by
  show cqH1Repaired hs α u = _
  rfl

/-- Printed fourth functional ((28), `L1831` & `L1877–1880`), carrying the erroneous
$-\frac{3}{2} u_x^2$ coefficient. -/
def cqH1Stated {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) : ℝ :=
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  (1 / 4 : ℝ) * ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 3), QPSobolev.toL2 hs_nn u⟫_ℝ +
    (3 / 2 : ℝ) * ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u),
      QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))⟫_ℝ -
    (3 / 2 : ℝ) * ‖QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α u)‖ ^ 2

lemma cqH1Stated_def {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqH1Stated hs α u =
      (1 / 4 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs) u 3),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u⟫_ℝ +
      (3 / 2 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))⟫_ℝ -
      (3 / 2 : ℝ) * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.derivOp α u)‖ ^ 2 := by
  show cqH1Stated hs α u = _
  rfl

/-- Exact discrepancy between `cqH1Stated` ((28)) and `cqH1Repaired` (`L2006`):
$\mathrm{cqH1Stated}(u) = \mathrm{cqH1Repaired}(u) - \frac{7}{2} \|u_x\|_{L^2_{qp}}^2$. -/
theorem cqH1Stated_eq_sub {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqH1Stated hs α u =
      cqH1Repaired hs α u -
        (7 / 2 : ℝ) * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (QPSobolev.derivOp α u)‖ ^ 2 := by
  rw [cqH1Stated_def hs α u, cqH1Repaired_def hs α u]; ring

lemma cqH1Repaired_castLE {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁)
    (hs₂ : (N : ℝ) / 2 + 1 < s₂) (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    cqH1Repaired hs₁ α (QPSobolev.castLE h u) = cqH1Repaired hs₂ α u := by
  have h1 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₁))
      (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs₁) (QPSobolev.castLE h u) 3) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₂))
        (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs₂) u 3) := by
    rw [← QPSobolev.castLE_algebraPow (lt_trans (lt_add_one _) hs₁)
      (lt_trans (lt_add_one _) hs₂) h u 3, QPSobolev.toL2_castLE]
  have h2 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₁))
      (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs₁)
        (QPSobolev.castLE h u) (QPSobolev.castLE h u)) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs₂))
        (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs₂) u u) := by ext k; simp
  have h3 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₁))
      (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (QPSobolev.castLE h u))) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₂))
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)) := by ext k; simp
  have h4 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₁))
      (QPSobolev.derivOp α (QPSobolev.castLE h u)) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₂))
        (QPSobolev.derivOp α u) := by ext k; simp
  rw [cqH1Repaired_def, cqH1Repaired_def, h1, h2, h3, h4, QPSobolev.toL2_castLE]

lemma cqH1Stated_castLE {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁)
    (hs₂ : (N : ℝ) / 2 + 1 < s₂) (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    cqH1Stated hs₁ α (QPSobolev.castLE h u) = cqH1Stated hs₂ α u := by
  have h4 : QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₁))
      (QPSobolev.derivOp α (QPSobolev.castLE h u)) =
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs₂))
        (QPSobolev.derivOp α u) := by ext k; simp
  rw [cqH1Stated_eq_sub, cqH1Stated_eq_sub, cqH1Repaired_castLE hs₁ hs₂ h, h4]

/-- Continuity of `cqH1Repaired hs α` on `QPSobolev N s` ($s > N/2 + 1$). -/
theorem continuous_cqH1Repaired {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) :
    Continuous (cqH1Repaired (N := N) hs α) := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  exact ((continuous_const.mul (Continuous.inner
    ((QPSobolev.toL2 hs_nn).continuous.comp (continuous_algebraPow hs₀ 3))
    (QPSobolev.toL2 hs_nn).continuous)).add (continuous_const.mul (Continuous.inner
    ((QPSobolev.toL2 hs_nn).continuous.comp (continuous_algebraMul_diag hs₀))
    ((QPSobolev.toL2 hs₁_nn).continuous.comp
      ((QPSobolev.hilbertTransform α).continuous.comp (QPSobolev.derivOp α).continuous))))).add
    (continuous_const.mul
      ((((QPSobolev.toL2 hs₁_nn).continuous.comp (QPSobolev.derivOp α).continuous).norm).pow 2))

/-- Continuity of `cqH1Stated hs α` on `QPSobolev N s` ($s > N/2 + 1$). -/
theorem continuous_cqH1Stated {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) :
    Continuous (cqH1Stated (N := N) hs α) := by
  have heq : cqH1Stated (N := N) hs α = fun u ↦ cqH1Repaired hs α u -
      (7 / 2 : ℝ) * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
        (QPSobolev.derivOp α u)‖ ^ 2 := funext (cqH1Stated_eq_sub hs α)
  rw [heq]
  exact (continuous_cqH1Repaired hs α).sub (continuous_const.mul
    ((((QPSobolev.toL2 _).continuous.comp (QPSobolev.derivOp α).continuous).norm).pow 2))

/-- Fourier-series representation of `cqH1Repaired` ((28) with $+\,2 u_x^2`). -/
theorem cqH1Repaired_eq_tsum {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqH1Repaired hs α u =
      (∑' k : Fin N → ℤ,
        ((1 / 4 : ℂ) * (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs) u 3).coeff k *
            u.coeff (-k) +
          (3 / 2 : ℂ) * (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u).coeff k *
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) +
          (2 : ℂ) * (QPSobolev.derivOp α u).coeff k *
            (QPSobolev.derivOp α u).coeff (-k))).re := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  let u3 := QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 3)
  let u2 := QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u)
  let u0 := QPSobolev.toL2 hs_nn u
  let hux := QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))
  let ux := QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α u)
  have hs1 := (summable_coeff_mul_neg_zero u3 u0).mul_left (1 / 4 : ℂ)
  have hs2 := (summable_coeff_mul_neg_zero u2 hux).mul_left (3 / 2 : ℂ)
  have hs3 := (summable_coeff_mul_neg_zero ux ux).mul_left (2 : ℂ)
  have hcongr : (∑' k : Fin N → ℤ,
      ((1 / 4 : ℂ) * (QPSobolev.algebraPow hs₀ u 3).coeff k * u.coeff (-k) +
        (3 / 2 : ℂ) * (QPSobolev.algebraMul hs₀ u u).coeff k *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) +
        (2 : ℂ) * (QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k))) =
      ∑' k : Fin N → ℤ, (((1 / 4 : ℂ) * (u3.coeff k * u0.coeff (-k)) +
        (3 / 2 : ℂ) * (u2.coeff k * hux.coeff (-k))) +
        (2 : ℂ) * (ux.coeff k * ux.coeff (-k))) :=
    tsum_congr fun k ↦ by simp only [u3, u2, u0, hux, ux, QPSobolev.toL2_coeff, mul_assoc]
  rw [hcongr, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, QPSobolev.tsum_coeff_mul_neg_zero, QPSobolev.tsum_coeff_mul_neg_zero,
    QPSobolev.tsum_coeff_mul_neg_zero, real_inner_self_eq_norm_sq, cqH1Repaired_def]
  simp [u3, u2, u0, hux, ux, -Complex.ofReal_pow]

/-- Fourier-series representation of `cqH1Stated` ((28), `L1879`). -/
theorem cqH1Stated_eq_tsum {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    cqH1Stated hs α u =
      (∑' k : Fin N → ℤ,
        ((1 / 4 : ℂ) * (QPSobolev.algebraPow (lt_trans (lt_add_one _) hs) u 3).coeff k *
            u.coeff (-k) +
          (3 / 2 : ℂ) * (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs) u u).coeff k *
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) -
          (3 / 2 : ℂ) * (QPSobolev.derivOp α u).coeff k *
            (QPSobolev.derivOp α u).coeff (-k))).re := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  let hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  let u3 := QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 3)
  let u2 := QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u)
  let u0 := QPSobolev.toL2 hs_nn u
  let hux := QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))
  let ux := QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α u)
  have hsum_rep : Summable (fun k : Fin N → ℤ ↦
      (1 / 4 : ℂ) * (QPSobolev.algebraPow hs₀ u 3).coeff k * u.coeff (-k) +
        (3 / 2 : ℂ) * (QPSobolev.algebraMul hs₀ u u).coeff k *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) +
        (2 : ℂ) * (QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k)) :=
    (((summable_coeff_mul_neg_zero u3 u0).mul_left (1 / 4 : ℂ)).add
      ((summable_coeff_mul_neg_zero u2 hux).mul_left (3 / 2 : ℂ))).add
      ((summable_coeff_mul_neg_zero ux ux).mul_left (2 : ℂ)) |>.congr fun k ↦ by
        simp only [u3, u2, u0, hux, ux, QPSobolev.toL2_coeff, mul_assoc]
  have hsum_ux : Summable (fun k : Fin N → ℤ ↦
      (7 / 2 : ℂ) * ((QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k))) :=
    ((summable_coeff_mul_neg_zero ux ux).mul_left (7 / 2 : ℂ)).congr fun k ↦ by
      simp [ux]
  have hsplit : (∑' k : Fin N → ℤ,
      ((1 / 4 : ℂ) * (QPSobolev.algebraPow hs₀ u 3).coeff k * u.coeff (-k) +
        (3 / 2 : ℂ) * (QPSobolev.algebraMul hs₀ u u).coeff k *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) -
        (3 / 2 : ℂ) * (QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k))) =
      (∑' k : Fin N → ℤ,
        ((1 / 4 : ℂ) * (QPSobolev.algebraPow hs₀ u 3).coeff k * u.coeff (-k) +
          (3 / 2 : ℂ) * (QPSobolev.algebraMul hs₀ u u).coeff k *
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).coeff (-k) +
          (2 : ℂ) * (QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k))) -
      ∑' k : Fin N → ℤ,
        (7 / 2 : ℂ) * ((QPSobolev.derivOp α u).coeff k * (QPSobolev.derivOp α u).coeff (-k)) := by
    rw [← hsum_rep.tsum_sub hsum_ux]
    exact tsum_congr fun k ↦ by ring
  have hux_val : (∑' k : Fin N → ℤ,
      (7 / 2 : ℂ) * ((QPSobolev.derivOp α u).coeff k *
        (QPSobolev.derivOp α u).coeff (-k))).re = (7 / 2 : ℝ) * ‖ux‖ ^ 2 := by
    have h1 : (∑' k : Fin N → ℤ, (QPSobolev.derivOp α u).coeff k *
        (QPSobolev.derivOp α u).coeff (-k)) = (⟪ux, ux⟫_ℝ : ℂ) := by
      simpa [ux] using QPSobolev.tsum_coeff_mul_neg_zero ux ux
    rw [tsum_mul_left, h1, real_inner_self_eq_norm_sq]
    simp [-Complex.ofReal_pow]
  rw [hsplit, Complex.sub_re, ← cqH1Repaired_eq_tsum hs α u, hux_val, cqH1Stated_eq_sub]

/-- `HasAveragedIntegral` form of `cqH1Repaired` (`L2006`). -/
theorem hasAveragedIntegral_cqH1Repaired {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral
      (fun x ↦ (u.eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x +
        2 * ((QPSobolev.derivOp α u).eval α x) ^ 2)
      (cqH1Repaired hs α u) := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have h1 : HasAveragedIntegral (fun x ↦ (u.eval α x) ^ 4 / 4)
      ((1 / 4 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀)
          (QPSobolev.algebraPow hs₀ u 3),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀) u⟫_ℝ) :=
    ((hasAveragedIntegral_eval_mul hs₀ hα (QPSobolev.algebraPow hs₀ u 3) u).const_mul
      (1 / 4 : ℝ)).congr fun x ↦ by rw [QPSobolev.eval_algebraPow]; ring
  have h2 : HasAveragedIntegral
      (fun x ↦ (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x)
      ((3 / 2 : ℝ) * ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₀)
          (QPSobolev.algebraMul hs₀ u u),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₁)
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))⟫_ℝ) := by
    have hmul := (hasAveragedIntegral_eval_mul hs₁ hα
      (QPSobolev.castLE hle (QPSobolev.algebraMul hs₀ u u))
      (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))).const_mul (3 / 2 : ℝ)
    rw [QPSobolev.toL2_castLE] at hmul
    exact hmul.congr fun x ↦ by rw [QPSobolev.eval_castLE, QPSobolev.eval_algebraMul]; ring
  have h3 : HasAveragedIntegral (fun x ↦ 2 * ((QPSobolev.derivOp α u).eval α x) ^ 2)
      (2 * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₁) (QPSobolev.derivOp α u)‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((hasAveragedIntegral_eval_mul hs₁ hα (QPSobolev.derivOp α u)
      (QPSobolev.derivOp α u)).const_mul 2).congr fun x ↦ by ring
  have hc1 : Continuous (fun x ↦ (u.eval α x) ^ 4 / 4) :=
    ((QPSobolev.continuous_eval hs₀ α u).pow 4).div_const 4
  have hc2 : Continuous (fun x ↦ (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
      (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x) :=
    (continuous_const.mul ((QPSobolev.continuous_eval hs₀ α u).pow 2)).mul
      (QPSobolev.continuous_eval hs₁ α _)
  have hc3 : Continuous (fun x ↦ 2 * ((QPSobolev.derivOp α u).eval α x) ^ 2) :=
    continuous_const.mul ((QPSobolev.continuous_eval hs₁ α _).pow 2)
  rw [cqH1Repaired_def]
  exact (h1.add h2 (fun R ↦ hc1.intervalIntegrable (-R) R)
    (fun R ↦ hc2.intervalIntegrable (-R) R)).add h3
    (fun R ↦ (hc1.add hc2).intervalIntegrable (-R) R) (fun R ↦ hc3.intervalIntegrable (-R) R)

/-- Averaged-integral equivalence for `cqH1Repaired` (`L2006`). -/
theorem cqH1Repaired_eq_averagedIntegral {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    cqH1Repaired hs α u =
      averagedIntegral (fun x ↦ (u.eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x +
        2 * ((QPSobolev.derivOp α u).eval α x) ^ 2) :=
  (hasAveragedIntegral_cqH1Repaired hs hα u).averagedIntegral_eq.symm

/-- `HasAveragedIntegral` form of `cqH1Stated` ((28), `L1877`). -/
theorem hasAveragedIntegral_cqH1Stated {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    HasAveragedIntegral
      (fun x ↦ (u.eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x -
        (3 / 2 : ℝ) * ((QPSobolev.derivOp α u).eval α x) ^ 2)
      (cqH1Stated hs α u) := by
  let hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hrep := hasAveragedIntegral_cqH1Repaired hs hα u
  have hsub : HasAveragedIntegral
      (fun x ↦ (7 / 2 : ℝ) * ((QPSobolev.derivOp α u).eval α x) ^ 2)
      ((7 / 2 : ℝ) * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs₁)
        (QPSobolev.derivOp α u)‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((hasAveragedIntegral_eval_mul hs₁ hα (QPSobolev.derivOp α u)
      (QPSobolev.derivOp α u)).const_mul (7 / 2 : ℝ)).congr fun x ↦ by ring
  have hcrep : Continuous (fun x ↦ (u.eval α x) ^ 4 / 4 +
      (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x +
      2 * ((QPSobolev.derivOp α u).eval α x) ^ 2) :=
    ((((QPSobolev.continuous_eval hs₀ α u).pow 4).div_const 4).add
      ((continuous_const.mul ((QPSobolev.continuous_eval hs₀ α u).pow 2)).mul
        (QPSobolev.continuous_eval hs₁ α _))).add
      (continuous_const.mul ((QPSobolev.continuous_eval hs₁ α _).pow 2))
  have hcsub : Continuous (fun x ↦ (7 / 2 : ℝ) * ((QPSobolev.derivOp α u).eval α x) ^ 2) :=
    continuous_const.mul ((QPSobolev.continuous_eval hs₁ α _).pow 2)
  rw [cqH1Stated_eq_sub]
  exact (hrep.sub hsub (fun R ↦ hcrep.intervalIntegrable (-R) R)
    (fun R ↦ hcsub.intervalIntegrable (-R) R)).congr fun x ↦ by ring

/-- Averaged-integral equivalence for `cqH1Stated` ((28), `L1877`). -/
theorem cqH1Stated_eq_averagedIntegral {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    cqH1Stated hs α u =
      averagedIntegral (fun x ↦ (u.eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * (u.eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).eval α x -
        (3 / 2 : ℝ) * ((QPSobolev.derivOp α u).eval α x) ^ 2) :=
  (hasAveragedIntegral_cqH1Stated hs hα u).averagedIntegral_eq.symm

end Papers.arxiv_2412_12457

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2404_18295.PointSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Riesz Basis of the Stabilization Subspace $\mathcal{H}_{p,\alpha}$
Sec. 4 (`main.tex` L978–1090) of `arXiv:2404.18295v1`:
- Symmetry properties of $z_n(\alpha)$ and $(u_{1,n}, u_{2,n})$ (Remark 4.1, `\label{symetry}`).
- Exact norm $\|U_n(\alpha)\|_{\mathcal{H}}^2 = \frac{\alpha}{\omega_\alpha} |z_n(\alpha)|^2$ and
  exact Gram matrix $\langle \Psi_n, \Psi_m \rangle_{\mathcal{H}} = \frac{\overline{z_n}}{|z_n|}
  \frac{z_m}{|z_m|} \frac{\omega_\alpha}{\omega_\alpha + i \frac{\pi}{L}(n - m)}$ for all
  $n, m \in \mathbb{Z}$ (Proposition 4.2 + genuine-carrier errata counterexamples).
- **Theorem 4.3 (`\label{rieszbasis}`)**: For $\alpha \in (1, 3) \cup (3, \infty)$, the normalized
  discrete eigenfunctions $(\Psi_n)_{n \in \mathbb{Z}}$ form a Riesz basis of
  $\mathcal{H}_{p,\alpha} = \overline{\mathrm{span}}\{\Psi_n : n \in \mathbb{Z}\}$ with
  exact sharp Riesz bounds
  $A_\alpha = \frac{2\omega_\alpha L e^{-2\omega_\alpha L}}{1 - e^{-2\omega_\alpha L}}$ and
  $B_\alpha = \frac{2\omega_\alpha L}{1 - e^{-2\omega_\alpha L}}$, giving condition number
  $\sqrt{B_\alpha / A_\alpha} = e^{\omega_\alpha L} = \frac{1+\alpha}{|3-\alpha|}$.
Uses standard Lean axioms. Source discrepancies: Prop. 4.2 (`main.tex` L1017, L1039–1042) prints
$(\nu/\omega_\alpha)^2 n^2$ instead of $(\nu^2/\omega_\alpha) n^2$ in $C_n^{-2}$ and misprints the
denominator and $n=-m$ case of `(4.2)`; both are refuted below on genuine eigenvectors and
replaced by the exact formulas. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Topology

/-! ### 1. Remark 4.1 (`\label{symetry}`): Conjugate Symmetry -/

theorem zPAlpha_conj_symm {α L : ℝ} (h3 : α < 3) (n : ℤ) :
    zPAlpha α L (-n) = starRingEnd ℂ (zPAlpha α L n) := by
  rw [zPAlpha_lt_three h3, zPAlpha_lt_three h3]
  simp only [Int.cast_neg, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem eigenvectorSigmaPAlphaFun1_conj_symm {α L : ℝ} (h3 : α < 3) (n : ℤ) (x : ℝ) :
    eigenvectorSigmaPAlphaFun1 α L (-n) x =
      starRingEnd ℂ (eigenvectorSigmaPAlphaFun1 α L n x) := by
  rw [eigenvectorSigmaPAlphaFun1_def, eigenvectorSigmaPAlphaFun1_def, zPAlpha_conj_symm h3 n,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem eigenvectorSigmaPAlphaFun2_conj_symm {α L : ℝ} (h3 : α < 3) (n : ℤ) (x : ℝ) :
    eigenvectorSigmaPAlphaFun2 α L (-n) x =
      starRingEnd ℂ (eigenvectorSigmaPAlphaFun2 α L n x) := by
  rw [eigenvectorSigmaPAlphaFun2_def, eigenvectorSigmaPAlphaFun2_def, zPAlpha_conj_symm h3 n]
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg]

/-! ### 2. Exact Normalization and Gram Matrix (Proposition 4.2) -/

private theorem zPAlpha_conj_add (α L : ℝ) (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    starRingEnd ℂ (zPAlpha α L n) + zPAlpha α L m =
      -2 * ((decayRate α L : ℂ) +
        ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
  by_cases h3 : α < 3
  · rw [zPAlpha_lt_three h3, zPAlpha_lt_three h3]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · have h3gt : 3 < α := lt_of_le_of_ne (not_lt.1 h3) hα.2.symm
    rw [zPAlpha_gt_three h3gt, zPAlpha_gt_three h3gt]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

private theorem zPAlpha_conj_add_re {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    (starRingEnd ℂ (zPAlpha α L n) + zPAlpha α L m).re < 0 := by
  rw [zPAlpha_conj_add α L hα n m]
  have hω := decayRate_pos hL hα.1 hα.2
  simp [Complex.mul_re]
  linarith

private theorem zPAlpha_conj_add_ne_zero {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    starRingEnd ℂ (zPAlpha α L n) + zPAlpha α L m ≠ 0 := fun h0 ↦ by
  have hre := zPAlpha_conj_add_re hL hα n m
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private theorem cexp_zPAlpha_conj_add_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    Complex.exp ((starRingEnd ℂ (zPAlpha α L n) + zPAlpha α L m) * L) =
      ((3 - (α : ℂ)) / (1 + (α : ℂ))) ^ 2 := by
  have h1 : Complex.exp (starRingEnd ℂ (zPAlpha α L n) * L) =
      (3 - (α : ℂ)) / (1 + (α : ℂ)) := by
    rw [show starRingEnd ℂ (zPAlpha α L n) * (L : ℂ) = starRingEnd ℂ (zPAlpha α L n * L) by simp,
      Complex.exp_conj, exp_zPAlpha_mul_L hL hα n]
    simp only [map_div₀, map_sub, map_add, map_one, map_ofNat, Complex.conj_ofReal]
  rw [add_mul, Complex.exp_add, h1, exp_zPAlpha_mul_L hL hα m, sq]

private theorem cexp_neg_zPAlpha_conj_add_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (n m : ℤ) :
    Complex.exp (-(starRingEnd ℂ (zPAlpha α L n) + zPAlpha α L m) * L) =
      ((1 + (α : ℂ)) / (3 - (α : ℂ))) ^ 2 := by
  rw [neg_mul, Complex.exp_neg, cexp_zPAlpha_conj_add_L hL hα n m, ← inv_pow, inv_div]

private theorem exp_decayRate_mul_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    Real.exp (decayRate α L * L) = (1 + α) / |3 - α| := by
  have habs : 0 < |3 - α| := abs_pos.2 (sub_ne_zero.2 hα.2.symm)
  have hpos : 0 < (1 + α) / |3 - α| := div_pos (by linarith [hα.1]) habs
  rw [decayRate_def, show (1 / L) * Real.log ((1 + α) / |3 - α|) * L =
      Real.log ((1 + α) / |3 - α|) by field_simp [hL.ne'], Real.exp_log hpos]

private theorem exp_two_decayRate_mul_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    Real.exp (2 * decayRate α L * L) = ((1 + α) / |3 - α|) ^ 2 := by
  rw [show 2 * decayRate α L * L = (2 : ℕ) * (decayRate α L * L) by push_cast; ring,
    Real.exp_nat_mul, exp_decayRate_mul_L hL hα]

private theorem exp_neg_two_decayRate_mul_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    Real.exp (-(2 * decayRate α L * L)) = (|3 - α| / (1 + α)) ^ 2 := by
  rw [Real.exp_neg, exp_two_decayRate_mul_L hL hα, ← inv_pow, inv_div]

/-- Exact unnormalized inner product of discrete eigenvectors $U_n(\alpha)$ and $U_m(\alpha)$
for all $n, m \in \mathbb{Z}$ and $\alpha \in (1, 3) \cup (3, \infty)$:
$$\langle U_n(\alpha), U_m(\alpha) \rangle_{\mathcal{H}} =
  \frac{\alpha\, \overline{z_n(\alpha)}\, z_m(\alpha)}{\omega_\alpha + i\frac{\pi}{L}(n - m)}.$$ -/
theorem inner_eigenvectorSigmaPAlpha {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (eigenvectorSigmaPAlpha α L hα m : EnergySpace L)⟫_ℂ =
      (α : ℂ) * starRingEnd ℂ (zPAlpha α L n) * zPAlpha α L m /
        ((decayRate α L : ℂ) + ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
  have hL : 0 < L := Fact.out
  let zn := zPAlpha α L n
  let zm := zPAlpha α L m
  let zn' := starRingEnd ℂ zn
  let w := zn' + zm
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  have hw_re : w.re < 0 := zPAlpha_conj_add_re hL hα n m
  have hw_ne : w ≠ 0 := zPAlpha_conj_add_ne_zero hL hα n m
  have hsplit : ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (eigenvectorSigmaPAlpha α L hα m : EnergySpace L)⟫_ℂ =
      2 * ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge1,
           (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge1⟫_ℂ +
      (⟪(HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge2,
        (HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).first).edge2⟫_ℂ +
       ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge2,
        (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge2⟫_ℂ) := by
    rw [EnergySpace.inner_eq, HatH1Graph.inner_eq, L2Graph.inner_eq, L2Graph.inner_eq,
      eigenvectorSigmaPAlpha_edge1_deriv_eq, eigenvectorSigmaPAlpha_edge1_deriv_eq]
    ring
  have hR1 : ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge1,
      (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge1⟫_ℂ =
      -(zn' * zm / w) := by
    rw [L2.inner_def]
    have hcongr : ∫ x in Ioi (0 : ℝ),
        ⟪((eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge1 : ℝ → ℂ) x,
         ((eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge1 : ℝ → ℂ) x⟫_ℂ =
        ∫ x in Ioi (0 : ℝ), (zn' * zm) * Complex.exp (w * x) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1
          (eigenvectorSigmaPAlpha_edge1_val_ae α L hα n),
        (ae_restrict_iff' measurableSet_Ioi).1
          (eigenvectorSigmaPAlpha_edge1_val_ae α L hα m)] with x h1 h2 hx
      rw [h1 hx, h2 hx, RCLike.inner_apply, eigenvectorSigmaPAlphaFun1_def,
        eigenvectorSigmaPAlphaFun1_def, map_mul, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal]
      have hexp : Complex.exp (zm * x) * Complex.exp (zn' * x) = Complex.exp (w * x) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring
      linear_combination (zn' * zm) * hexp
    rw [hcongr, MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi hw_re 0]
    simp; ring
  have hi1 := L2.integrable_inner (𝕜 := ℂ)
    (HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge2
    (HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).first).edge2
  have hi2 := L2.integrable_inner (𝕜 := ℂ)
    (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge2
    (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge2
  have hR2 : ⟪(HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge2,
      (HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).first).edge2⟫_ℂ +
      ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge2,
       (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge2⟫_ℂ =
      2 * (zn' * zm) *
        (a ^ 2 * (Complex.exp (-w * L) - 1) / (-w) + b ^ 2 * (Complex.exp (w * L) - 1) / w) := by
    rw [L2.inner_def, L2.inner_def, ← integral_add hi1 hi2]
    have hcongr : ∫ x in Ioo 0 L,
        (⟪((HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge2 :
            ℝ → ℂ) x,
          ((HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα m : EnergySpace L).first).edge2 :
            ℝ → ℂ) x⟫_ℂ +
         ⟪((eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge2 : ℝ → ℂ) x,
          ((eigenvectorSigmaPAlpha α L hα m : EnergySpace L).second.edge2 : ℝ → ℂ) x⟫_ℂ) =
        ∫ x in Ioo 0 L, (2 * (zn' * zm) * a ^ 2 * Complex.exp (-w * x) +
          2 * (zn' * zm) * b ^ 2 * Complex.exp (w * x)) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
          (eigenvectorSigmaPAlpha_edge2_deriv_ae α L hα n),
        (ae_restrict_iff' measurableSet_Ioo).1
          (eigenvectorSigmaPAlpha_edge2_deriv_ae α L hα m),
        (ae_restrict_iff' measurableSet_Ioo).1
          (eigenvectorSigmaPAlpha_edge2_val_ae α L hα n),
        (ae_restrict_iff' measurableSet_Ioo).1
          (eigenvectorSigmaPAlpha_edge2_val_ae α L hα m)] with x hd1 hd2 hv1 hv2 hx
      rw [hd1 hx, hd2 hx, hv1 hx, hv2 hx, eigenvectorSigmaPAlphaFun2_def,
        eigenvectorSigmaPAlphaFun2_def, RCLike.inner_apply, RCLike.inner_apply]
      simp only [map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat, ← Complex.exp_conj,
        map_neg, Complex.conj_ofReal]
      have he1 : Complex.exp (zm * x) * Complex.exp (zn' * x) = Complex.exp (w * x) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring
      have he2 : Complex.exp (-zm * x) * Complex.exp (-zn' * x) = Complex.exp (-w * x) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring
      linear_combination (2 * zn' * zm * a ^ 2) * he2 + (2 * zn' * zm * b ^ 2) * he1
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ 2 * (zn' * zm) * a ^ 2 * Complex.exp (-w * x))
        volume 0 L := Continuous.intervalIntegrable (by fun_prop) 0 L
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ 2 * (zn' * zm) * b ^ 2 * Complex.exp (w * x))
        volume 0 L := Continuous.intervalIntegrable (by fun_prop) 0 L
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.2 hw_ne),
      integral_exp_mul_complex hw_ne]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  rw [hsplit, hR1, hR2, cexp_zPAlpha_conj_add_L hL hα n m, cexp_neg_zPAlpha_conj_add_L hL hα n m]
  have h1a : (1 + (α : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
  have h3a : (3 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
  have hweq : w = -2 * ((decayRate α L : ℂ) +
      ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I) := zPAlpha_conj_add α L hα n m
  have hden_ne : (decayRate α L : ℂ) +
      ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 ↦
    hw_ne (by rw [hweq, h0, mul_zero])
  dsimp only [a, b, zn', zn, zm]
  rw [hweq]
  field_simp [h1a, h3a, hden_ne]
  ring

/-- Exact squared norm of the unnormalized discrete eigenvector $U_n(\alpha)$:
$$\|U_n(\alpha)\|_{\mathcal{H}}^2 = \frac{\alpha}{\omega_\alpha} |z_n(\alpha)|^2.$$ -/
theorem norm_sq_eigenvectorSigmaPAlpha {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    ‖(eigenvectorSigmaPAlpha α L hα n : EnergySpace L)‖ ^ 2 =
      (α / decayRate α L) * ‖zPAlpha α L n‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_eigenvectorSigmaPAlpha (L := L) hα n n)
  have hnorm : (⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (eigenvectorSigmaPAlpha α L hα n : EnergySpace L)⟫_ℂ).re =
      ‖(eigenvectorSigmaPAlpha α L hα n : EnergySpace L)‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [← hnorm, hre]
  have hzz : starRingEnd ℂ (zPAlpha α L n) * zPAlpha α L n =
      ((‖zPAlpha α L n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  rw [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
    mul_assoc, hzz, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

/-- Exact positive normalizing constant $C_n(\alpha) = \|U_n(\alpha)\|_{\mathcal{H}}^{-1}
= \sqrt{\omega_\alpha / \alpha}\, |z_n(\alpha)|^{-1}$. -/
def normConstSigmaPAlpha (α L : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (decayRate α L / α) / ‖zPAlpha α L n‖

theorem normConstSigmaPAlpha_pos {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    0 < normConstSigmaPAlpha α L n := by
  have hω := decayRate_pos hL hα.1 hα.2
  have ha : 0 < α := by linarith [hα.1]
  have hz : 0 < ‖zPAlpha α L n‖ := norm_pos_iff.2 (zPAlpha_ne_zero hL hα n)
  exact div_pos (Real.sqrt_pos.2 (div_pos hω ha)) hz

theorem inv_normConstSigmaPAlpha_sq {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (normConstSigmaPAlpha α L n)⁻¹ ^ 2 = (α / decayRate α L) * ‖zPAlpha α L n‖ ^ 2 := by
  have hω := decayRate_pos hL hα.1 hα.2
  have ha : 0 < α := by linarith [hα.1]
  rw [normConstSigmaPAlpha, inv_div, div_pow, Real.sq_sqrt (div_pos hω ha).le]
  field_simp [hω.ne', ha.ne']

/-- Normalized discrete eigenvector $\Psi_n = C_n U_n(\alpha) \in \mathcal{D}(\mathcal{A}_\alpha)$
with $\|\Psi_n\|_{\mathcal{H}} = 1$. -/
def eigenvectorSigmaPAlphaNorm (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (tadpoleOp α L).domain :=
  ((normConstSigmaPAlpha α L n : ℝ) : ℂ) • eigenvectorSigmaPAlpha α L hα n

theorem tadpoleOp_eigenvectorSigmaPAlphaNorm {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    tadpoleOp α L (eigenvectorSigmaPAlphaNorm α L hα n) =
      zPAlpha α L n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L) := by
  rw [eigenvectorSigmaPAlphaNorm, (tadpoleOp α L).map_smul, tadpoleOp_eigenvectorSigmaPAlpha,
    Submodule.coe_smul, smul_comm]

theorem norm_eigenvectorSigmaPAlphaNorm {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    ‖(eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)‖ = 1 := by
  have hL : 0 < L := Fact.out
  have hC := normConstSigmaPAlpha_pos hL hα n
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [eigenvectorSigmaPAlphaNorm, Submodule.coe_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hC.le, mul_pow, norm_sq_eigenvectorSigmaPAlpha hα n, one_pow,
    ← inv_normConstSigmaPAlpha_sq hL hα n, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hC.ne')]

/-- **Proposition 4.2 (repaired exact Gram matrix `(4.2)`)**: For all $\alpha \in (1, 3) \cup
(3, \infty)$ and all $n, m \in \mathbb{Z}$ (including $n = -m$),
$$\langle \Psi_n, \Psi_m \rangle_{\mathcal{H}} =
  \frac{\overline{z_n(\alpha)}}{|z_n(\alpha)|} \frac{z_m(\alpha)}{|z_m(\alpha)|}
  \frac{\omega_\alpha}{\omega_\alpha + i \frac{\pi}{L}(n - m)}.$$ -/
theorem inner_eigenvectorSigmaPAlphaNorm {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n m : ℤ) :
    ⟪(eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L),
      (eigenvectorSigmaPAlphaNorm α L hα m : EnergySpace L)⟫_ℂ =
      (starRingEnd ℂ (zPAlpha α L n) / (‖zPAlpha α L n‖ : ℂ)) *
        (zPAlpha α L m / (‖zPAlpha α L m‖ : ℂ)) *
        ((decayRate α L : ℂ) /
          ((decayRate α L : ℂ) +
            ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by
  have hL : 0 < L := Fact.out
  have hω := decayRate_pos hL hα.1 hα.2
  have ha : 0 < α := by linarith [hα.1]
  rw [eigenvectorSigmaPAlphaNorm, eigenvectorSigmaPAlphaNorm, Submodule.coe_smul,
    Submodule.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_eigenvectorSigmaPAlpha hα n m]
  have hCmul : ((normConstSigmaPAlpha α L n : ℝ) : ℂ) * ((normConstSigmaPAlpha α L m : ℝ) : ℂ) =
      ((decayRate α L / α : ℝ) : ℂ) /
        ((‖zPAlpha α L n‖ : ℂ) * (‖zPAlpha α L m‖ : ℂ)) := by
    rw [normConstSigmaPAlpha, normConstSigmaPAlpha, ← Complex.ofReal_mul, div_mul_div_comm,
      Real.mul_self_sqrt (div_pos hω ha).le, Complex.ofReal_div, Complex.ofReal_mul]
  have hden_ne : (decayRate α L : ℂ) +
      ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have ha_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hzn_ne : (‖zPAlpha α L n‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα n))
  have hzm_ne : (‖zPAlpha α L m‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα m))
  calc
    (normConstSigmaPAlpha α L n : ℂ) * ((normConstSigmaPAlpha α L m : ℂ) *
        ((α : ℂ) * starRingEnd ℂ (zPAlpha α L n) * zPAlpha α L m /
          ((decayRate α L : ℂ) + ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)))
        = ((normConstSigmaPAlpha α L n : ℂ) * (normConstSigmaPAlpha α L m : ℂ)) *
          ((α : ℂ) * starRingEnd ℂ (zPAlpha α L n) * zPAlpha α L m /
            ((decayRate α L : ℂ) +
              ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (((decayRate α L / α : ℝ) : ℂ) / ((‖zPAlpha α L n‖ : ℂ) * (‖zPAlpha α L m‖ : ℂ))) *
          ((α : ℂ) * starRingEnd ℂ (zPAlpha α L n) * zPAlpha α L m /
            ((decayRate α L : ℂ) +
              ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by rw [hCmul]
    _ = (starRingEnd ℂ (zPAlpha α L n) / (‖zPAlpha α L n‖ : ℂ)) *
          (zPAlpha α L m / (‖zPAlpha α L m‖ : ℂ)) *
          ((decayRate α L : ℂ) /
            ((decayRate α L : ℂ) +
              ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_div]
        field_simp [ha_ne, hzn_ne, hzm_ne, hden_ne]

/-- **Proposition 4.2 (decay bound)**: $|\langle \Psi_n, \Psi_m \rangle_{\mathcal{H}}| \le
\frac{\omega_\alpha L}{\pi |n - m|}$ for all $n \neq m \in \mathbb{Z}$. -/
theorem norm_inner_eigenvectorSigmaPAlphaNorm_le {α L : ℝ} [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) {n m : ℤ} (hnm : n ≠ m) :
    ‖⟪(eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L),
      (eigenvectorSigmaPAlphaNorm α L hα m : EnergySpace L)⟫_ℂ‖ ≤
      (decayRate α L * L / Real.pi) / |(n - m : ℝ)| := by
  have hL : 0 < L := Fact.out
  have hω := decayRate_pos hL hα.1 hα.2
  have hzn := norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα n)
  have hzm := norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα m)
  rw [inner_eigenvectorSigmaPAlphaNorm hα n m, norm_mul, norm_mul, norm_div, norm_div, norm_div,
    Complex.norm_conj, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg hω.le, div_self hzn, div_self hzm, one_mul, one_mul]
  have him : Real.pi * |(n - m : ℝ)| / L ≤
      ‖(decayRate α L : ℂ) + ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I‖ := by
    have h1 := Complex.abs_im_le_norm ((decayRate α L : ℂ) +
      ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)
    have him_eq : ((decayRate α L : ℂ) +
        ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I).im =
        Real.pi * ((n - m : ℤ) : ℝ) / L := by simp
    rw [him_eq, abs_div, abs_of_pos hL, abs_mul, abs_of_pos Real.pi_pos] at h1
    simpa only [Int.cast_sub] using h1
  have hpos : 0 < Real.pi * |(n - m : ℝ)| / L :=
    div_pos (mul_pos Real.pi_pos (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hnm)))) hL
  refine (div_le_div_of_nonneg_left hω.le hpos him).trans_eq ?_
  field_simp [hL.ne', Real.pi_ne_zero, (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hnm))).ne']

/-! ### 3. Theorem 4.3 (`\label{rieszbasis}`): Sharp Riesz Basis on $\mathcal{H}_{p,\alpha}$ -/

/-- Exact lower Riesz bound $A_\alpha = \frac{2\omega_\alpha L e^{-2\omega_\alpha L}}
{1 - e^{-2\omega_\alpha L}}$. -/
def rieszLowerBound (α L : ℝ) : ℝ :=
  2 * decayRate α L * L * Real.exp (-(2 * decayRate α L * L)) /
    (1 - Real.exp (-(2 * decayRate α L * L)))

/-- Exact upper Riesz bound $B_\alpha = \frac{2\omega_\alpha L}{1 - e^{-2\omega_\alpha L}}$. -/
def rieszUpperBound (α L : ℝ) : ℝ :=
  2 * decayRate α L * L / (1 - Real.exp (-(2 * decayRate α L * L)))

theorem rieszLowerBound_pos {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    0 < rieszLowerBound α L := by
  have hω := decayRate_pos hL hα.1 hα.2
  have h1 : 0 < 1 - Real.exp (-(2 * decayRate α L * L)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  exact div_pos (by positivity) h1

theorem rieszLowerBound_le_rieszUpperBound {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    rieszLowerBound α L ≤ rieszUpperBound α L := by
  have hω := decayRate_pos hL hα.1 hα.2
  have h1 : 0 < 1 - Real.exp (-(2 * decayRate α L * L)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  have he : Real.exp (-(2 * decayRate α L * L)) ≤ 1 :=
    (Real.exp_lt_one_iff.2 (by nlinarith)).le
  rw [rieszLowerBound, rieszUpperBound]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) he) h1.le

/-- Ratio of sharp Riesz bounds: $B_\alpha / A_\alpha = e^{2\omega_\alpha L} =
\left(\frac{1+\alpha}{|3-\alpha|}\right)^2$. -/
theorem rieszUpperBound_div_rieszLowerBound {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) :
    rieszUpperBound α L / rieszLowerBound α L = ((1 + α) / |3 - α|) ^ 2 := by
  have hω := decayRate_pos hL hα.1 hα.2
  have h1 : 1 - Real.exp (-(2 * decayRate α L * L)) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))).ne'
  rw [rieszUpperBound, rieszLowerBound, div_div_div_cancel_right₀ h1,
    div_mul_eq_div_div, div_self (by positivity : 2 * decayRate α L * L ≠ 0), one_div,
    Real.exp_neg, inv_inv, exp_two_decayRate_mul_L hL hα]

/-- Stabilization subspace $\mathcal{H}_{p,\alpha} = \overline{\mathrm{span}}
\{\Psi_n : n \in \mathbb{Z}\} \subset \mathcal{H}$. -/
def discreteSpectralSubspace (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) :
    Submodule ℂ (EnergySpace L) :=
  (Submodule.span ℂ (Set.range fun n : ℤ ↦
    (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L))).topologicalClosure

theorem discreteSpectralSubspace_def (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) :
    discreteSpectralSubspace α L hα =
      (Submodule.span ℂ (Set.range fun n : ℤ ↦
        (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L))).topologicalClosure := by
  unfold discreteSpectralSubspace; rfl

theorem eigenvectorSigmaPAlphaNorm_mem_discreteSpectralSubspace (α L : ℝ) [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L) ∈ discreteSpectralSubspace α L hα := by
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Normalized eigenvector $\Psi_n$ regarded as an element of $\mathcal{H}_{p,\alpha}$. -/
def discreteBasisVec (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    discreteSpectralSubspace α L hα :=
  ⟨(eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩

private theorem continuous_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrest : Continuous fun t ↦ ∑ i ∈ s, f i t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add hrest

private theorem intervalIntegrable_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | insert y u hy ihu =>
    have hfun : (fun t' ↦ ∑ i ∈ insert y u, f i t') =
        fun t' ↦ f y t' + ∑ i ∈ u, f i t' := by
      ext t'; exact Finset.sum_insert hy
    rw [hfun]
    exact (hf y (Finset.mem_insert_self y u)).add
      (ihu fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x u hx ih =>
    have hrest : ∀ i ∈ u, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := intervalIntegrable_finset_sum_local u hrest
    have hfun : (fun t ↦ ∑ i ∈ insert x u, f i t) = fun t ↦ f x t + ∑ i ∈ u, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x u)) hsum_int,
      ih hrest, Finset.sum_insert hx]

private theorem gram_integral_identity {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (n m : ℤ) :
    ((decayRate α L : ℂ) /
        ((decayRate α L : ℂ) +
          ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) =
      (((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * L),
          ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t) := by
  have hω := decayRate_pos hL hα.1 hα.2
  let k : ℂ := -((decayRate α L : ℂ) +
    ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp [k] at hre
    linarith
  have hfun : (fun t : ℝ ↦ ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) =
      fun t : ℝ ↦ (decayRate α L : ℂ) * Complex.exp (k * t) := by
    ext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [k]; push_cast; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hk_ne]
  have hexp2L : Complex.exp (k * ((2 * L : ℝ) : ℂ)) =
      ((Real.exp (-(2 * decayRate α L * L)) : ℝ) : ℂ) := by
    have harg : k * ((2 * L : ℝ) : ℂ) =
        ((-(2 * decayRate α L * L) : ℝ) : ℂ) + (((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      dsimp only [k]; push_cast; field_simp [hL.ne']; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]
  rw [hexp2L]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1e : (1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ)) ≠ 0 := by
    have hpos : 0 < 1 - Real.exp (-(2 * decayRate α L * L)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
    exact_mod_cast hpos.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only [k]
  have hsub_eq : (Real.exp (-(2 * decayRate α L * L)) : ℂ) - 1 =
      -(1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ)) := by ring
  rw [hsub_eq, div_neg, neg_div, neg_neg]
  have hcancel : (1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ))⁻¹ *
      ((decayRate α L : ℂ) * ((1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ)) /
        ((decayRate α L : ℂ) +
          ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I))) =
      ((1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ))⁻¹ *
        (1 - (Real.exp (-(2 * decayRate α L * L)) : ℂ))) *
      ((decayRate α L : ℂ) /
        ((decayRate α L : ℂ) +
          ((Real.pi * ((n - m : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hcancel, inv_mul_cancel₀ h1e, one_mul]

private theorem fourier_orth_integral {L : ℝ} (hL : 0 < L) (n m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * L),
      Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t) =
      if n = m then ((2 * L : ℝ) : ℂ) else 0 := by
  split_ifs with hnm
  · subst hnm
    simp [sub_self]
  · let w : ℂ := ((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero
        (Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hnm)))) hL.ne'
    rw [integral_exp_mul_complex hw_ne]
    have h2L : w * ((2 * L : ℝ) : ℂ) = (((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      dsimp only [w]; push_cast; field_simp [hL.ne']
    rw [h2L, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem riesz_quadratic_integral_eq {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    let d : ℤ → ℂ := fun n ↦ c n * (zPAlpha α L n / (‖zPAlpha α L n‖ : ℂ))
    let F : ℝ → ℂ := fun t ↦ ∑ n ∈ s, d n *
      Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)
    ‖∑ n ∈ s, c n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)‖ ^ 2 =
      (decayRate α L / (1 - Real.exp (-(2 * decayRate α L * L)))) *
        ∫ t in (0 : ℝ)..(2 * L), Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 := by
  have hL : 0 < L := Fact.out
  intro d F
  have hF_cont : Continuous F :=
    continuous_finset_sum_local s fun n _ ↦ continuous_const.mul (by fun_prop)
  have hinner_eq :
      ((‖∑ n ∈ s, c n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)‖ ^ 2 : ℝ) : ℂ) =
      (((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * L),
          ((decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_inner :
        ((‖∑ n ∈ s, c n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ n ∈ s, c n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L),
          ∑ n ∈ s, c n • (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hnorm_inner, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right,
      inner_eigenvectorSigmaPAlphaNorm hα, gram_integral_identity hL hα]
    have hterm : ∀ n m : ℤ,
        starRingEnd ℂ (c n) * (c m *
          ((starRingEnd ℂ (zPAlpha α L n) / (‖zPAlpha α L n‖ : ℂ)) *
            (zPAlpha α L m / (‖zPAlpha α L m‖ : ℂ)) *
            ((((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
              ∫ t in (0 : ℝ)..(2 * L),
                ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
                  Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t)))) =
        (((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(2 * L),
            ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
              (starRingEnd ℂ (d n *
                  Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
                (d m * Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t))) := by
      intro n m
      have hd_prod : starRingEnd ℂ (c n) * (c m *
          ((starRingEnd ℂ (zPAlpha α L n) / (‖zPAlpha α L n‖ : ℂ)) *
            (zPAlpha α L m / (‖zPAlpha α L m‖ : ℂ)) *
            ((((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
              ∫ t in (0 : ℝ)..(2 * L),
                ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
                  Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t)))) =
          (((1 - Real.exp (-(2 * decayRate α L * L)))⁻¹ : ℝ) : ℂ) *
            ((starRingEnd ℂ (d n) * d m) *
              ∫ t in (0 : ℝ)..(2 * L),
                ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
                  Complex.exp
                    (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) := by
        dsimp only [d]
        simp only [map_mul, map_div₀, Complex.conj_ofReal]
        ring
      rw [hd_prod, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hconj_prod : starRingEnd ℂ (d n *
          Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) =
          starRingEnd ℂ (d n) *
            Complex.exp (starRingEnd ℂ (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) := by
        rw [map_mul, Complex.exp_conj]
      rw [hconj_prod]
      have hexp : Complex.exp (starRingEnd ℂ
            (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
          Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t) =
          Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      linear_combination ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
        starRingEnd ℂ (d n) * d m * hexp.symm
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hcont : ∀ n m : ℤ, IntervalIntegrable
        (fun t : ℝ ↦ ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
          (starRingEnd ℂ (d n *
              Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
            (d m * Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t))))
        volume 0 (2 * L) := fun n m ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * L)
    calc
      ∑ n ∈ s, ∑ m ∈ s, ∫ t in (0 : ℝ)..(2 * L),
            ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
              (starRingEnd ℂ (d n *
                  Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
                (d m * Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t)))
          = ∑ n ∈ s, ∫ t in (0 : ℝ)..(2 * L), ∑ m ∈ s,
              ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
                (starRingEnd ℂ (d n *
                    Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
                  (d m * Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            exact (intervalIntegral_finset_sum_local s fun m _ ↦ hcont n m).symm
      _ = ∫ t in (0 : ℝ)..(2 * L), ∑ n ∈ s, ∑ m ∈ s,
            ((decayRate α L * Real.exp (-(decayRate α L) * t) : ℝ) : ℂ) *
              (starRingEnd ℂ (d n *
                  Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
                (d m * Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t))) := by
            refine (intervalIntegral_finset_sum_local s fun n _ ↦ ?_).symm
            exact Continuous.intervalIntegrable
              (continuous_finset_sum_local s fun m _ ↦ by fun_prop) 0 (2 * L)
      _ = ∫ t in (0 : ℝ)..(2 * L),
            ((decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 : ℝ) : ℂ) := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            have hFsq : ((‖F t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (F t) * F t := by
              rw [Complex.conj_mul']; push_cast; rfl
            rw [Complex.ofReal_mul (decayRate α L * Real.exp (-(decayRate α L) * t)), hFsq]
            dsimp only [F]
            rw [map_sum, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
  have hre := congrArg Complex.re hinner_eq
  rw [Complex.ofReal_re] at hre
  have hcont_real : Continuous fun t : ℝ ↦
      decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 :=
    (continuous_const.mul (by fun_prop)).mul (hF_cont.norm.pow 2)
  have hint_real : (∫ t in (0 : ℝ)..(2 * L),
      ((decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..(2 * L),
        decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_real.intervalIntegrable 0 (2 * L))
  rw [hint_real, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [hre]
  have hpull : ∫ t in (0 : ℝ)..(2 * L),
        decayRate α L * Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 =
      decayRate α L * ∫ t in (0 : ℝ)..(2 * L), Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull]
  ring

private theorem parseval_F_integral_eq {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    let d : ℤ → ℂ := fun n ↦ c n * (zPAlpha α L n / (‖zPAlpha α L n‖ : ℂ))
    let F : ℝ → ℂ := fun t ↦ ∑ n ∈ s, d n *
      Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)
    ∫ t in (0 : ℝ)..(2 * L), ‖F t‖ ^ 2 = (2 * L) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  intro d F
  have hF_cont : Continuous F :=
    continuous_finset_sum_local s fun n _ ↦ continuous_const.mul (by fun_prop)
  have hnorm_d : ∀ n : ℤ, ‖d n‖ ^ 2 = ‖c n‖ ^ 2 := fun n ↦ by
    dsimp only [d]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα n)), mul_one]
  have hcomplex : ((∫ t in (0 : ℝ)..(2 * L), ‖F t‖ ^ 2 : ℝ) : ℂ) =
      ((2 * L : ℝ) : ℂ) * ∑ n ∈ s, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hcomm : (∫ t in (0 : ℝ)..(2 * L), ((‖F t‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ t in (0 : ℝ)..(2 * L), ‖F t‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm
        ((hF_cont.norm.pow 2).intervalIntegrable 0 (2 * L))
    rw [← hcomm]
    have hcont : ∀ n m : ℤ, IntervalIntegrable
        (fun t : ℝ ↦ starRingEnd ℂ (d n) * d m *
          Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t))
        volume 0 (2 * L) := fun n m ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * L)
    have hexpand : ∫ t in (0 : ℝ)..(2 * L), ((‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..(2 * L), ∑ n ∈ s, ∑ m ∈ s,
          starRingEnd ℂ (d n) * d m *
            Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hFsq : ((‖F t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (F t) * F t := by
        rw [Complex.conj_mul']; push_cast; rfl
      rw [hFsq]
      dsimp only [F]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      have hexp : Complex.exp (starRingEnd ℂ
            (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) *
          Complex.exp (((Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I * t) =
          Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      linear_combination starRingEnd ℂ (d n) * d m * hexp
    rw [hexpand, intervalIntegral_finset_sum_local s fun n _ ↦
      Continuous.intervalIntegrable
        (continuous_finset_sum_local s fun m _ ↦ by fun_prop) 0 (2 * L)]
    have hinner : ∀ n ∈ s, (∫ t in (0 : ℝ)..(2 * L), ∑ m ∈ s,
          starRingEnd ℂ (d n) * d m *
            Complex.exp (((Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I * t)) =
        ((2 * L : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      intro n hn
      rw [intervalIntegral_finset_sum_local s fun m _ ↦ hcont n m]
      simp_rw [intervalIntegral.integral_const_mul, fourier_orth_integral hL]
      rw [Finset.sum_eq_single n]
      · simp only [ite_true]
        rw [Complex.conj_mul', ← hnorm_d n]
        push_cast; ring
      · intro m _ hmn; simp [Ne.symm hmn]
      · intro hnot; exact absurd hn hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- **Theorem 4.3 (`\label{rieszbasis}`, Riesz sequence with exact sharp bounds)**:
For $\alpha \in (1, 3) \cup (3, \infty)$, the normalized discrete eigenfunctions
$(\Psi_n)_{n \in \mathbb{Z}}$ form a Riesz sequence in $\mathcal{H}$ with sharp bounds
$A_\alpha$ and $B_\alpha$. -/
theorem isRieszSequence_eigenvectorSigmaPAlphaNorm {α L : ℝ} [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) :
    InnerProductSpace.IsRieszSequence ℂ
      (fun n : ℤ ↦ (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L))
      (rieszLowerBound α L) (rieszUpperBound α L) := by
  have hL : 0 < L := Fact.out
  have hω := decayRate_pos hL hα.1 hα.2
  have h1e : 0 < 1 - Real.exp (-(2 * decayRate α L * L)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  rw [InnerProductSpace.isRieszSequence_iff_finset]
  refine ⟨rieszLowerBound_pos hL hα, rieszLowerBound_le_rieszUpperBound hL hα, fun s c ↦ ?_⟩
  let d : ℤ → ℂ := fun n ↦ c n * (zPAlpha α L n / (‖zPAlpha α L n‖ : ℂ))
  let F : ℝ → ℂ := fun t ↦ ∑ n ∈ s, d n *
    Complex.exp (((Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * t)
  have hquad := riesz_quadratic_integral_eq (L := L) hα s c
  have hpars := parseval_F_integral_eq hL hα s c
  have hF_cont : Continuous F :=
    continuous_finset_sum_local s fun n _ ↦ continuous_const.mul (by fun_prop)
  have hFcont : Continuous fun t : ℝ ↦ ‖F t‖ ^ 2 := hF_cont.norm.pow 2
  have hlow_int : Real.exp (-(2 * decayRate α L * L)) * ∫ t in (0 : ℝ)..(2 * L), ‖F t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(2 * L), Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_const.mul hFcont).intervalIntegrable 0 (2 * L))
      (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(decayRate α L) * t)).mul hFcont
        ).intervalIntegrable 0 (2 * L)) fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    nlinarith [ht.2]
  have hupp_int : ∫ t in (0 : ℝ)..(2 * L), Real.exp (-(decayRate α L) * t) * ‖F t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(2 * L), ‖F t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(decayRate α L) * t)).mul hFcont
        ).intervalIntegrable 0 (2 * L))
      (hFcont.intervalIntegrable 0 (2 * L)) fun t ht ↦ ?_
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
  constructor
  · rw [hquad]
    have hmul := mul_le_mul_of_nonneg_left hlow_int (div_pos hω h1e).le
    rw [hpars] at hmul
    refine le_trans ?_ hmul
    rw [rieszLowerBound]; ring_nf; exact le_rfl
  · rw [hquad]
    have hmul := mul_le_mul_of_nonneg_left hupp_int (div_pos hω h1e).le
    rw [hpars] at hmul
    refine hmul.trans ?_
    rw [rieszUpperBound]; ring_nf; exact le_rfl

/-- **Theorem 4.3 (`\label{rieszbasis}`)**: For $\alpha \in (1, 3) \cup (3, \infty)$, the
normalized discrete eigenfunctions $(\Psi_n)_{n \in \mathbb{Z}}$ form a Riesz basis of
$\mathcal{H}_{p,\alpha}$ with sharp bounds $A_\alpha$ and $B_\alpha$. -/
theorem isRieszBasis_discreteSpectralSubspace {α L : ℝ} [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) :
    InnerProductSpace.IsRieszBasis ℂ (discreteBasisVec α L hα)
      (rieszLowerBound α L) (rieszUpperBound α L) := by
  have hseq_H := isRieszSequence_eigenvectorSigmaPAlphaNorm (L := L) hα
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨?_, ?_⟩
  · rw [InnerProductSpace.isRieszSequence_iff_finset] at hseq_H ⊢
    refine ⟨hseq_H.1, hseq_H.2.1, fun s c ↦ ?_⟩
    have hcoe : ‖∑ i ∈ s, c i • discreteBasisVec α L hα i‖ =
        ‖∑ i ∈ s, c i • (eigenvectorSigmaPAlphaNorm α L hα i : EnergySpace L)‖ := by
      have heq : ((∑ i ∈ s, c i • discreteBasisVec α L hα i :
            discreteSpectralSubspace α L hα) : EnergySpace L) =
          ∑ i ∈ s, c i • (eigenvectorSigmaPAlphaNorm α L hα i : EnergySpace L) := by
        simp [discreteBasisVec]
      rw [← Submodule.norm_coe, heq]
    rw [hcoe]
    exact hseq_H.2.2 s c
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro x _
    have hx_cl : (x : EnergySpace L) ∈
        closure (Submodule.span ℂ (Set.range fun n : ℤ ↦
          (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)) : Set (EnergySpace L)) := x.2
    rw [Metric.mem_closure_iff] at hx_cl
    change x ∈ closure (Submodule.span ℂ (Set.range (discreteBasisVec α L hα)) :
      Set (discreteSpectralSubspace α L hα))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy_span, hy_dist⟩ := hx_cl ε hε
    have hy_mem : y ∈ discreteSpectralSubspace α L hα :=
      Submodule.le_topologicalClosure _ hy_span
    refine ⟨⟨y, hy_mem⟩, ?_, hy_dist⟩
    have hmap : Submodule.span ℂ (Set.range fun n : ℤ ↦
          (eigenvectorSigmaPAlphaNorm α L hα n : EnergySpace L)) =
        (Submodule.span ℂ (Set.range (discreteBasisVec α L hα))).map
          (discreteSpectralSubspace α L hα).subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hy_map : y ∈ (Submodule.span ℂ (Set.range (discreteBasisVec α L hα))).map
        (discreteSpectralSubspace α L hα).subtype := hmap ▸ hy_span
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 hy_map
    have hzeq : z = ⟨y, hy_mem⟩ := Subtype.ext hzy
    exact hzeq ▸ hz

/-! ### 4. Source Discrepancy Counterexamples for Proposition 4.2 (`main.tex` L1017, L1039–1042) -/

/-- **Erratum counterexample for Prop. 4.2 (`main.tex` L1017)**: the printed normalization formula
$C_n^{-2} = (\omega_\alpha + (\nu/\omega_\alpha)^2 n^2)(1 + K)$ differs from the true squared
norm $\|U_n(\alpha)\|_{\mathcal{H}}^2 = \frac{\alpha}{\omega_\alpha}(\omega_\alpha^2 + \nu^2 n^2)$
on the genuine eigenvector $U_1(2)$ for $L = 1, \alpha = 2$. -/
theorem erratum_prop42_normConst_counterexample :
    let α : ℝ := 2
    let L : ℝ := 1
    let hα : 1 < α ∧ α ≠ 3 := ⟨by norm_num, by norm_num⟩
    let ω := decayRate α L
    let ν := 2 * Real.pi / L
    let K := ((3 - α) / 4) ^ 2 * (Real.exp (2 * ω * L) - 1) +
      ((1 + α) / 4) ^ 2 * (1 - Real.exp (-(2 * ω * L)))
    (ω + (ν / ω) ^ 2 * (1 : ℝ) ^ 2) * (1 + K) ≠
      ‖(eigenvectorSigmaPAlpha α 1 hα 1 : EnergySpace 1)‖ ^ 2 := by
  intro α L hα ω ν K heq
  have hL : (0 : ℝ) < L := zero_lt_one
  have hω_pos : 0 < ω := decayRate_pos hL hα.1 hα.2
  have hω_val : ω = Real.log 3 := by
    dsimp only [ω, α, L]; rw [decayRate_def]; norm_num
  have hω_ne1 : ω ≠ 1 := by
    rw [hω_val]
    intro h1
    have h3 : Real.exp 1 = 3 := by rw [← h1, Real.exp_log (by norm_num)]
    have hlt : Real.exp 1 < 3 := by
      have hexp := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [abs_le] at hexp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
        one_pow, zero_add] at hexp
      norm_num at hexp
      linarith
    linarith
  have hK : 1 + K = α := by
    dsimp only [K]
    rw [exp_two_decayRate_mul_L hL hα, exp_neg_two_decayRate_mul_L hL hα]
    dsimp only [α]; norm_num
  have hzn : ‖zPAlpha α 1 1‖ ^ 2 = ω ^ 2 + ν ^ 2 := by
    rw [zPAlpha_lt_three (by norm_num : α < 3) 1, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [ω, ν, L]
    simp; ring
  rw [norm_sq_eigenvectorSigmaPAlpha (L := (1 : ℝ)) hα 1, hK, hzn] at heq
  have hnu_pos : 0 < ν ^ 2 := by dsimp only [ν, L]; positivity
  have hdiff : (1 - ω) * ν ^ 2 = 0 := by
    have hαne : α ≠ 0 := by norm_num
    have h0 : ((ω + (ν / ω) ^ 2 * (1 : ℝ) ^ 2) * α - (α / ω) * (ω ^ 2 + ν ^ 2)) *
        (ω ^ 2 / α) = 0 := by rw [heq, sub_self, zero_mul]
    have halg : ((ω + (ν / ω) ^ 2 * (1 : ℝ) ^ 2) * α - (α / ω) * (ω ^ 2 + ν ^ 2)) *
        (ω ^ 2 / α) = (1 - ω) * ν ^ 2 := by
      field_simp [hω_pos.ne', hαne]; ring
    exact halg ▸ h0
  exact hω_ne1 (sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hnu_pos.ne')).symm

/-- **Erratum counterexample for Prop. 4.2 (`main.tex` L1039–1042, eq. `(4.2)`)**:
at $L = 1, \alpha = 2, n = 1, m = 0$, the true inner product norm is
$\frac{\omega_\alpha}{\sqrt{\omega_\alpha^2 + \pi^2}}$ whereas the printed denominator
$\omega_\alpha + i(n-m)\nu = \omega_\alpha + 2\pi i$ gives
$\frac{\omega_\alpha}{\sqrt{\omega_\alpha^2 + 4\pi^2}} \ne$ true value. -/
theorem erratum_prop42_gram_counterexample :
    let α : ℝ := 2
    let L : ℝ := 1
    let hα : 1 < α ∧ α ≠ 3 := ⟨by norm_num, by norm_num⟩
    let ω := decayRate α L
    let ν := 2 * Real.pi / L
    ‖⟪(eigenvectorSigmaPAlphaNorm α 1 hα 1 : EnergySpace 1),
      (eigenvectorSigmaPAlphaNorm α 1 hα 0 : EnergySpace 1)⟫_ℂ‖ ≠
      ‖(ω : ℂ) / ((ω : ℂ) + (ν : ℂ) * Complex.I)‖ := by
  intro α L hα ω ν heq
  have hL : (0 : ℝ) < L := zero_lt_one
  have hω_pos : 0 < ω := decayRate_pos hL hα.1 hα.2
  have hzn1 := norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα 1)
  have hzn0 := norm_ne_zero_iff.2 (zPAlpha_ne_zero hL hα 0)
  rw [inner_eigenvectorSigmaPAlphaNorm (L := (1 : ℝ)) hα 1 0, norm_mul, norm_mul, norm_div,
    norm_div, norm_div, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg hω_pos.le, div_self hzn1, div_self hzn0, one_mul, one_mul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hω_pos.le] at heq
  have hden_eq : ‖(ω : ℂ) + ((Real.pi * ((1 - 0 : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I‖ =
      ‖(ω : ℂ) + (ν : ℂ) * Complex.I‖ := by
    have hmul : ω * ‖(ω : ℂ) + ((Real.pi * ((1 - 0 : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I‖⁻¹ =
        ω * ‖(ω : ℂ) + (ν : ℂ) * Complex.I‖⁻¹ := by
      simpa only [div_eq_mul_inv] using heq
    exact inv_inj.1 (mul_left_cancel₀ hω_pos.ne' hmul)
  have hsq := congrArg (· ^ 2) hden_eq
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  dsimp only [ν, L] at hsq
  simp at hsq
  nlinarith [Real.pi_pos]

end Papers.arxiv_2404_18295

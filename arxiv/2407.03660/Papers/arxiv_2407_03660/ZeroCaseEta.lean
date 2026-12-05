module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2407_03660.DedekindZetaTools
public import Papers.arxiv_2407_03660.SteenSeries
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Papers.arxiv_2407_03660.ContourShift
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Number Field Analogue of the Dedekind Eta Transformation (`k = 0`)

This module formalizes the `k = 0` (`\ell = 1`) modular transformation formula for the
Dedekind–Steen series $\mathfrak{F}_{K, 1}(z)$ over an arbitrary number field $K$, its closed-form
specialization to totally real number fields, the resulting class-number / Euler–Kronecker
relation at $z = i$, and the specialization over $\mathbb{Q}$ recovering the modular inversion law
for the Dedekind eta function $\eta(-1/z) = (-i z)^{1/2} \eta(z)$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.03660».resTermZeroAtZero`: residual contribution $\mathfrak{R}_0(z)$ at
  $s = 0$ of order $r_2 + 2$, together with `resTermZeroAtZero_def`,
  `resTermZeroAtZero_eq_residue`, and `tendsto_resTermZeroAtZero`.
* `Papers.«arxiv-2407.03660».resTermOneAtZero` and
  `Papers.«arxiv-2407.03660».transformedSeriesZero`: simple-pole contribution $\mathfrak{R}_1(z)$
  at $s = 1$ and pole-subtracted series $\mathfrak{T}_K(z) = \mathfrak{F}_{K, 1}(z) -
  \mathfrak{R}_1(z)$, together with `resTermOneAtZero_eq_residue` and
  `transformedSeriesZero_modular_relation`.
* `Papers.«arxiv-2407.03660».zetaZeroNextCoeff`,
  `Papers.«arxiv-2407.03660».resTermZeroAtZero_of_isTotallyReal`, and
  `Papers.«arxiv-2407.03660».dedekindSteenSeries_one_sub_totallyReal`: next Taylor coefficient
  $a_1 = \zeta_K^{(r_1 + r_2)}(0) / (r_1 + r_2)!$ and explicit evaluation of $\mathfrak{R}_0(z)$
  and $\mathfrak{F}_{K, 1}(z) - \mathfrak{F}_{K, 1}(-1/z)$ for totally real fields.
* `Papers.«arxiv-2407.03660».zetaZeroLeadCoeff_mul_kronecker_totallyReal` and
  `Papers.«arxiv-2407.03660».zetaZeroLeadCoeff_eq_div_totallyReal`: identity at $z = i$ linking
  $C_K$, $a_1$, and the Euler–Kronecker constant $\gamma_K$.
* `Papers.«arxiv-2407.03660».grosswaldSeries_one_sub_neg_one_div`,
  `Papers.«arxiv-2407.03660».tsum_sigma_div_exp_sub_neg_one_div`,
  `Papers.«arxiv-2407.03660».eta_eq_exp_sub_grosswaldSeries_one`, and
  `Papers.«arxiv-2407.03660».eta_neg_one_div`: rational specialization and logarithmic bridge to
  canonical `ModularForm.eta`.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`), Subsection 2.3 (lines 647–700)
  and Section 4 proofs (lines 1240–1401):
  * `\label{k=0 case}` (lines 651–665, proof lines 1240–1320): `resTermZeroAtZero`,
    `resTermOneAtZero`, `transformedSeriesZero`, `transformedSeriesZero_modular_relation`.
  * `\label{k=0 totally real field}` (lines 667–676, proof lines 1323–1359): `zetaZeroNextCoeff`,
    `resTermZeroAtZero_of_isTotallyReal`, `dedekindSteenSeries_one_sub_totallyReal`.
  * Remark on `\eqref{another formula for class number}` (lines 678–688):
    `zetaZeroLeadCoeff_mul_kronecker_totallyReal`, `zetaZeroLeadCoeff_eq_div_totallyReal`.
  * `\label{eta identity}` and `\eqref{Equivalent eta identity}` (lines 690–700, proof lines
    1365–1401): `grosswaldSeries_one_sub_neg_one_div`, `tsum_sigma_div_exp_sub_neg_one_div`,
    `eta_eq_exp_sub_grosswaldSeries_one`, `eta_neg_one_div`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set MeasureTheory NumberField NumberField.InfinitePlace TauCeti.LFunctions
open UpperHalfPlane hiding I
open scoped BigOperators Topology

/-! ### Residual terms and the `k = 0` modular transformation for general number fields -/

/-- Residual term $\mathfrak{R}_0(z)$ at $s = 0$ for the $k = 0$ transformation of the
Dedekind–Steen series over a number field $K$, defined by the order-$(r_2 + 2)$ iterated-derivative
punctured limit of $w^{r_2 + 2} \Lambda_{K, 0}(w) (-i z)^{-w}$. -/
def resTermZeroAtZero (K : Type*) [Field K] [NumberField K] (z : ℂ) : ℂ :=
  ((nrComplexPlaces K + 1).factorial : ℂ)⁻¹ *
    limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
      iteratedDeriv (nrComplexPlaces K + 1)
        (fun w ↦ w ^ (nrComplexPlaces K + 2) * (lambdaProd K 0 w * (-Complex.I * z) ^ (-w))) s)

/-- Definitional unfolding of `resTermZeroAtZero`. -/
theorem resTermZeroAtZero_def (K : Type*) [Field K] [NumberField K] (z : ℂ) :
    resTermZeroAtZero K z =
      ((nrComplexPlaces K + 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
          iteratedDeriv (nrComplexPlaces K + 1)
            (fun w ↦
              w ^ (nrComplexPlaces K + 2) * (lambdaProd K 0 w * (-Complex.I * z) ^ (-w))) s) := by
  rfl

/-- Simple-pole residual term $\mathfrak{R}_1(z) = H_K \zeta_K(2) \frac{i |D_K|}{(2\pi)^d z}$ at
$s = 1$ for the $k = 0$ transformation of the Dedekind–Steen series over $K$. -/
def resTermOneAtZero (K : Type*) [Field K] [NumberField K] (z : ℂ) : ℂ :=
  (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 2 *
    (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
      ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * z))

/-- Definitional unfolding of `resTermOneAtZero`. -/
theorem resTermOneAtZero_def (K : Type*) [Field K] [NumberField K] (z : ℂ) :
    resTermOneAtZero K z =
      (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 2 *
        (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
          ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * z)) := by
  rfl

/-- Pole-subtracted Dedekind–Steen series $\mathfrak{T}_K(z) = \mathfrak{F}_{K, 1}(z) -
\mathfrak{R}_1(z)$ for the $k = 0$ modular transformation over $K$. -/
def transformedSeriesZero (K : Type*) [Field K] [NumberField K] (z : ℂ) : ℂ :=
  dedekindSteenSeries K 1 z - resTermOneAtZero K z

/-- Definitional unfolding of `transformedSeriesZero`. -/
theorem transformedSeriesZero_def (K : Type*) [Field K] [NumberField K] (z : ℂ) :
    transformedSeriesZero K z = dedekindSteenSeries K 1 z - resTermOneAtZero K z := by
  rfl

private lemma neg_I_mul_re {z : ℂ} : (-Complex.I * z).re = z.im := by
  simp

private lemma neg_I_mul_ne_zero {z : ℂ} (hz : 0 < z.im) : -Complex.I * z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_I_mul_re, zero_re] at hre
  linarith

private lemma neg_one_div_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private lemma analyticAt_cpow_neg_of_re_pos {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ w ^ (-u)) s :=
  analyticAt_const.cpow analyticAt_id.neg (Or.inl hw)

private lemma meromorphicAt_lambdaProd_mul_cpow (K : Type*) [Field K] [NumberField K]
    {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    MeromorphicAt (fun u : ℂ ↦ lambdaProd K 0 u * w ^ (-u)) s :=
  (meromorphicNFOn_lambdaProd K 0 (Set.mem_univ s)).meromorphicAt.mul
    (analyticAt_cpow_neg_of_re_pos hw s).meromorphicAt

private lemma meromorphicOrderAt_lambdaProd_zero_mul_cpow (K : Type*) [Field K] [NumberField K]
    {w : ℂ} (hw : 0 < w.re) :
    (-(nrComplexPlaces K + 2 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun u : ℂ ↦ lambdaProd K 0 u * w ^ (-u)) 0 := by
  have hcomm : (fun u : ℂ ↦ lambdaProd K 0 u * w ^ (-u)) =
      (fun u : ℂ ↦ w ^ (-u)) * lambdaProd K 0 := by
    ext u; simp [mul_comm]
  rw [hcomm, meromorphicOrderAt_mul_of_ne_zero (analyticAt_cpow_neg_of_re_pos hw 0) (by simp)]
  simpa using meromorphicOrderAt_lambdaProd_ge_neg K 0 0

/-- For `0 < z.im`, `resTermZeroAtZero K z` equals the Cauchy residue at `s = 0` of
`s ↦ lambdaProd K 0 s * (-I * z) ^ (-s)`. -/
theorem resTermZeroAtZero_eq_residue (K : Type*) [Field K] [NumberField K] {z : ℂ}
    (hz : 0 < z.im) :
    resTermZeroAtZero K z =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K 0 s * (-Complex.I * z) ^ (-s)) 0 := by
  have hw : 0 < (-Complex.I * z).re := by simpa using hz
  have hres := residue_eq_limUnder_iteratedDeriv_pow_mul
    (g := fun s ↦ lambdaProd K 0 s * (-Complex.I * z) ^ (-s)) (s₀ := 0)
    (m := nrComplexPlaces K + 2) (by omega)
    (meromorphicAt_lambdaProd_mul_cpow K hw 0)
    (by exact_mod_cast meromorphicOrderAt_lambdaProd_zero_mul_cpow K hw)
  simpa [resTermZeroAtZero_def] using hres.symm

/-- For `0 < z.im`, the normalized `(r₂ + 1)`-st derivative of
`w ^ (r₂ + 2) * (lambdaProd K 0 w * (-I * z) ^ (-w))` converges to `resTermZeroAtZero K z` on the
punctured neighborhood `𝓝[≠] 0`. -/
theorem tendsto_resTermZeroAtZero (K : Type*) [Field K] [NumberField K] {z : ℂ}
    (hz : 0 < z.im) :
    Tendsto
      (fun s ↦ ((nrComplexPlaces K + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (nrComplexPlaces K + 1)
          (fun w ↦ w ^ (nrComplexPlaces K + 2) * (lambdaProd K 0 w * (-Complex.I * z) ^ (-w))) s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (resTermZeroAtZero K z)) := by
  have hw : 0 < (-Complex.I * z).re := by simpa using hz
  rw [resTermZeroAtZero_eq_residue K hz]
  simpa using tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt
    (g := fun s ↦ lambdaProd K 0 s * (-Complex.I * z) ^ (-s)) (s₀ := 0)
    (m := nrComplexPlaces K + 2) (by omega)
    (meromorphicAt_lambdaProd_mul_cpow K hw 0)
    (by exact_mod_cast meromorphicOrderAt_lambdaProd_zero_mul_cpow K hw)

private lemma iteratedDeriv_cexp_zero : ∀ j : ℕ, iteratedDeriv j Complex.exp 0 = 1
  | 0 => by simp
  | j + 1 => by
      rw [iteratedDeriv_succ', Complex.deriv_exp]
      exact iteratedDeriv_cexp_zero j

private lemma analyticOnNhd_resTermZeroAtZero (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (resTermZeroAtZero K) {z : ℂ | 0 < z.im} := by
  set m : ℕ := nrComplexPlaces K + 2
  have hm : 1 ≤ m := by omega
  have hmero : MeromorphicAt (lambdaProd K 0) 0 :=
    (meromorphicNFOn_lambdaProd K 0 (Set.mem_univ 0)).meromorphicAt
  have hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (lambdaProd K 0) 0 := by
    simpa [m] using meromorphicOrderAt_lambdaProd_ge_neg K 0 0
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hmero hord
  let P : ℂ → ℂ := fun z ↦
    ((m - 1).factorial : ℂ)⁻¹ *
      ∑ i ∈ Finset.range m,
        ((m - 1).choose i : ℂ) * iteratedDeriv i Φ 0 *
          (-Complex.log (-Complex.I * z)) ^ (m - 1 - i)
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hP_an : AnalyticOnNhd ℂ P {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have hw_slit : -Complex.I * z ∈ Complex.slitPlane := Or.inl (by simpa using hz)
    have hlog : AnalyticAt ℂ (fun u : ℂ ↦ -Complex.log (-Complex.I * u)) z :=
      (AnalyticAt.clog (analyticAt_const.mul analyticAt_id) hw_slit).neg
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
    exact (analyticAt_const.mul analyticAt_const).mul (hlog.pow _)
  have hP_eq : ∀ z : ℂ, 0 < z.im → resTermZeroAtZero K z = P z := fun z hz ↦ by
    have hw0 : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
    let ψ : ℂ → ℂ := fun w ↦ Complex.exp ((-Complex.log (-Complex.I * z)) * w)
    have hψ_an : AnalyticAt ℂ ψ 0 := (analyticAt_const.mul analyticAt_id).cexp
    have heq : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (w - 0) ^ m * (lambdaProd K 0 w * (-Complex.I * z) ^ (-w)) = (Φ * ψ) w := by
      filter_upwards [hΦ_eq, self_mem_nhdsWithin] with w hw hne
      simp only [sub_zero, Pi.mul_apply, ψ]
      rw [hw, smul_eq_mul, zpow_neg, zpow_natCast, sub_zero, ← mul_assoc,
        mul_inv_cancel_left₀ (pow_ne_zero m hne), Complex.cpow_def_of_ne_zero hw0]
      congr 2; ring
    rw [resTermZeroAtZero_eq_residue K hz,
      residue_eq_of_pow_mul_eventuallyEq_analyticAt hm (hΦ.mul hψ_an) heq,
      iteratedDeriv_mul (hΦ.contDiffAt.of_le le_top) (hψ_an.contDiffAt.of_le le_top),
      show m - 1 + 1 = m by omega]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hψ_deriv : iteratedDeriv (m - 1 - i) ψ 0 =
        (-Complex.log (-Complex.I * z)) ^ (m - 1 - i) := by
      have h := congrFun (iteratedDeriv_comp_const_mul (n := m - 1 - i)
        (Complex.contDiff_exp.of_le le_top) (-Complex.log (-Complex.I * z))) 0
      simpa [ψ, iteratedDeriv_cexp_zero] using h
    rw [hψ_deriv]
  exact fun z hz ↦ (hP_an z hz).congr
    (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) fun w hw ↦ (hP_eq w hw).symm)

/-- For `0 < z.im`, `resTermOneAtZero K z` equals the Cauchy residue at `s = 1` of
`s ↦ lambdaProd K 0 s * (-I * z) ^ (-s)`. -/
theorem resTermOneAtZero_eq_residue (K : Type*) [Field K] [NumberField K] {z : ℂ}
    (hz : 0 < z.im) :
    resTermOneAtZero K z =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K 0 s * (-Complex.I * z) ^ (-s)) 1 := by
  set d := Module.finrank ℚ K
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hD_ne : ((NumberField.discr K).natAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw_re : 0 < (-Complex.I * z).re := by simpa using hz
  have hw_ne : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  set B : ℝ := (2 * Real.pi) ^ d / ((NumberField.discr K).natAbs : ℝ)
  have hB_pos : 0 < B := by positivity
  have hAn : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      AnalyticAt ℂ (fun u ↦ lambdaProd K 0 u * (-Complex.I * z) ^ (-u)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hs1
    rw [Metric.mem_ball] at hball
    have hnot_int : ∀ n : ℤ, s ≠ (n : ℂ) := fun n hn ↦ by
      have hdist : |(n : ℝ) - 1| < 1 / 2 := by
        simpa [hn, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_intCast,
          ← Complex.ofReal_sub] using hball
      have hn1 : n = 1 := by
        rw [abs_lt] at hdist
        have h1 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
        have h2 : n < (2 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 2)
        omega
      exact hs1 (by simp [hn, hn1])
    exact (analyticAt_lambdaProd_of_not_int K 0 hnot_int).mul
      (analyticAt_cpow_neg_of_re_pos hw_re s)
  let hrest : ℂ → ℂ := fun s ↦
    Complex.Gamma s ^ d * dedekindZetaC K (s + 1) * (B : ℂ) ^ (-s) * (-Complex.I * z) ^ (-s)
  have hrest_cont : ContinuousAt hrest 1 := by
    have hG : ContinuousAt (fun s : ℂ ↦ Complex.Gamma s ^ d) 1 :=
      (Complex.analyticAt_Gamma fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith).continuousAt.pow d
    have hζ2 : ContinuousAt (fun s : ℂ ↦ dedekindZetaC K (s + 1)) 1 :=
      ContinuousAt.comp (g := dedekindZetaC K) (f := fun s : ℂ ↦ s + 1)
        (analyticOnNhd_dedekindZetaC_compl_one (K := K) ((1 : ℂ) + 1) (by norm_num)).continuousAt
        (continuousAt_id.add continuousAt_const)
    have hB_c : ContinuousAt (fun s : ℂ ↦ (B : ℂ) ^ (-s)) 1 :=
      (analyticAt_cpow_neg_of_re_pos (by simpa using hB_pos) 1).continuousAt
    have hw_c : ContinuousAt (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) 1 :=
      (analyticAt_cpow_neg_of_re_pos hw_re 1).continuousAt
    exact ((hG.mul hζ2).mul hB_c).mul hw_c
  have hlim_prod := (tendsto_sub_one_mul_dedekindZetaC K).mul
    (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hval : (NumberField.dedekindZeta_residue K : ℂ) * hrest 1 = resTermOneAtZero K z := by
    simp only [hrest, Complex.Gamma_one, one_pow, one_mul, show (1 : ℂ) + 1 = 2 by norm_num,
      cpow_neg_one, resTermOneAtZero_def, B]
    push_cast
    field_simp [hD_ne, h2pi_ne, hz_ne, hw_ne]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hval] at hlim_prod
  refine (residue_eq_of_tendsto_mul_sub hAn (hlim_prod.congr' ?_)).symm
  filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with s hball hs1
  rw [Metric.mem_ball, Complex.dist_eq] at hball
  have hre : 1 / 2 < s.re := by
    have := (Complex.abs_re_le_norm (s - 1)).trans_lt hball
    simp only [sub_re, one_re, abs_lt] at this
    linarith
  have hs0 : s + 2 * ((0 : ℤ) : ℂ) + 1 ≠ 1 := fun h ↦ by
    have : s = 0 := by linear_combination h
    simp [this] at hre; linarith
  have hΓ : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [lambdaProd_eq_of_ne_poles K 0 hs1 hs0 hΓ]
  simp only [hrest, Int.cast_zero, mul_zero, add_zero]
  ring

private lemma ofReal_inv_cpow_eq_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ s = (y : ℂ) ^ (-s) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hyi_ne : ((y⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hy).ne'
  rw [Complex.cpow_def_of_ne_zero hyi_ne, Complex.cpow_def_of_ne_zero hy_ne,
    ← Complex.ofReal_log (inv_pos.mpr hy).le, Real.log_inv, Complex.ofReal_neg,
    Complex.ofReal_log hy.le]
  congr 1; ring

private lemma norm_ofReal_cpow_strip_le {y : ℝ} (hy : 0 < y) {σ₁ σ₂ σ : ℝ}
    (hσ : σ ∈ Set.Icc σ₁ σ₂) (t : ℝ) :
    ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ max (y ^ (-σ₁)) (y ^ (-σ₂)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp]
  rcases le_or_gt 1 y with hy1 | hy1
  · exact (Real.rpow_le_rpow_of_exponent_le hy1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (neg_le_neg hσ.2)).trans (le_max_right _ _)

private lemma dedekindSteenSeries_mul_I_eq_integral_lambdaProd (K : Type*) [Field K]
    [NumberField K] {y : ℝ} (hy : 0 < y) :
    dedekindSteenSeries K 1 (Complex.I * (y : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, lambdaProd K 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set d := Module.finrank ℚ K
  set B : ℝ := (2 * Real.pi) ^ d / ((NumberField.discr K).natAbs : ℝ)
  have hB : 0 < B := by positivity
  rw [dedekindSteenSeries_mul_I_eq_vertical_integral K 1 (c := 3 / 2) (by norm_num) hy]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 3 / 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s + 1).re := by simp [hs_re]
  have hne1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re; norm_num at hs_re
  have hne0 : s + 2 * ((0 : ℤ) : ℂ) + 1 ≠ 1 := fun h ↦ by
    have : s = 0 := by linear_combination h
    simp [this] at hs_re; norm_num at hs_re
  have hΓ : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; simp [hs_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [lambdaProd_eq_of_ne_poles K 0 hne1 hne0 hΓ, Int.cast_zero, mul_zero, add_zero,
    dedekindZetaC_eq_dedekindZeta hs1, dedekindZetaC_eq_dedekindZeta hs2,
    show (((2 * Real.pi) ^ d * y / ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) =
      ((B * y : ℝ) : ℂ) by dsimp [B]; congr 1; ring,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hB.le hy.le]
  ring

private lemma transformedSeriesZero_modular_mul_I (K : Type*) [Field K] [NumberField K]
    {y : ℝ} (hy : 0 < y) :
    transformedSeriesZero K (Complex.I * (y : ℂ)) =
      (-1 : ℂ) ^ nrComplexPlaces K *
        transformedSeriesZero K (-1 / (Complex.I * (y : ℂ))) +
        resTermZeroAtZero K (Complex.I * (y : ℂ)) := by
  let g : ℝ → ℂ → ℂ := fun u s ↦ lambdaProd K 0 s * (u : ℂ) ^ (-s)
  have hyi : 0 < y⁻¹ := inv_pos.mpr hy
  have hfe : ∀ s : ℂ, g y s = (-1 : ℂ) ^ nrComplexPlaces K * g y⁻¹ (-s - (0 : ℂ)) := fun s ↦ by
    simp only [g, lambdaProd_functional_equation K 0 s, Int.cast_zero, mul_zero, zero_mul,
      zero_add, zpow_natCast, sub_zero, neg_neg]
    rw [ofReal_inv_cpow_eq_cpow_neg hy s]
    ring
  let S : Finset ℂ := {-1, 0, 1}
  have hS : ∀ p ∈ S, (-3 / 2 : ℝ) < p.re ∧ p.re < (3 / 2 : ℝ) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> norm_num
  have hDiff : DifferentiableOn ℂ (g y)
      ({s : ℂ | (-2 : ℝ) < s.re ∧ s.re < (2 : ℝ)} \ (S : Set ℂ)) := by
    intro s hs
    have hnot_int : ∀ n : ℤ, s ≠ (n : ℂ) := fun n hn ↦ by
      have hre1 : (-2 : ℝ) < (n : ℝ) := by simpa [hn] using hs.1.1
      have hre2 : (n : ℝ) < (2 : ℝ) := by simpa [hn] using hs.1.2
      have h1 : (-2 : ℤ) < n := by exact_mod_cast hre1
      have h2 : n < (2 : ℤ) := by exact_mod_cast hre2
      have hmem : s ∈ (S : Set ℂ) := by
        have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp [S, hn]
      exact hs.2 hmem
    exact ((analyticAt_lambdaProd_of_not_int K 0 hnot_int).mul
      (analyticAt_cpow_neg_of_re_pos (by simpa using hy) s)).differentiableAt.differentiableWithinAt
  have hMero : ∀ p ∈ S, MeromorphicAt (g y) p := fun p _ ↦
    meromorphicAt_lambdaProd_mul_cpow K (by simpa using hy) p
  set d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_pi : 0 < (d : ℝ) * Real.pi := by positivity
  set θ₀ : ℝ := (d : ℝ) * Real.pi / 4
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt : θ₀ < (d : ℝ) * Real.pi / 2 := by dsimp [θ₀]; linarith
  obtain ⟨M₁, hM₁, hbd⟩ := exists_norm_lambdaProd_le_exp_strip K 0
    (σ₁ := -3 / 2) (σ₂ := 3 / 2) (by norm_num) hθ₀_lt
  set MY : ℝ := max (y ^ (-(-3 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ)))
  have hMY_pos : 0 < MY := lt_max_of_lt_left (Real.rpow_pos_of_pos hy _)
  have hDecay : ∃ M > (0 : ℝ), ∃ η > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ),
      ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), ∀ t : ℝ, T₀ ≤ |t| →
        ‖g y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-η * |t|) := by
    refine ⟨M₁ * MY, by positivity, θ₀, hθ₀_pos, 1, le_rfl, fun σ hσ t ht ↦ ?_⟩
    dsimp [g]
    rw [norm_mul]
    calc ‖lambdaProd K 0 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (M₁ * Real.exp (-θ₀ * |t|)) * MY :=
          mul_le_mul (hbd σ hσ t ht) (norm_ofReal_cpow_strip_le hy hσ t)
            (norm_nonneg _) (by positivity)
      _ = M₁ * MY * Real.exp (-θ₀ * |t|) := by ring
  obtain ⟨_, _, hshift⟩ := vertical_contour_shift_open_strip
    (α₁ := -2) (α := -3 / 2) (c := 3 / 2) (c₁ := 2) (S := S)
    (by norm_num) (by norm_num) (by norm_num) hS hDiff hMero hDecay
  have hrefl := integral_vertical_of_eq_on_re (f := g y) (h := g y⁻¹)
    (α := -3 / 2) (b := 0) (a := (-1 : ℂ) ^ nrComplexPlaces K) (fun s _ ↦ hfe s)
  simp only [sub_zero, show -(-3 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num] at hrefl
  have hIy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have hIyi_im : 0 < (Complex.I * ((y⁻¹ : ℝ) : ℂ)).im := by simpa using hyi
  have hneg_I_Iy : -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hneg_I_Iyi : -Complex.I * (Complex.I * ((y⁻¹ : ℝ) : ℂ)) = ((y⁻¹ : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hinv_eq : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp [hy0, Complex.I_ne_zero]
    simp [Complex.I_sq]
  have hres0 : TauCeti.Contour.residue (g y) 0 = resTermZeroAtZero K (Complex.I * (y : ℂ)) := by
    have hr0 := (resTermZeroAtZero_eq_residue K hIy_im).symm
    rwa [hneg_I_Iy] at hr0
  have hres1 : TauCeti.Contour.residue (g y) 1 = resTermOneAtZero K (Complex.I * (y : ℂ)) := by
    have hr1 := (resTermOneAtZero_eq_residue K hIy_im).symm
    rwa [hneg_I_Iy] at hr1
  have hres_neg1 : TauCeti.Contour.residue (g y) (-1) =
      -(-1 : ℂ) ^ nrComplexPlaces K * resTermOneAtZero K (-1 / (Complex.I * (y : ℂ))) := by
    rw [residue_eq_of_eventuallyEq_const_mul_comp_neg_sub
      (Filter.Eventually.of_forall hfe)]
    simp only [neg_neg, sub_zero, hinv_eq]
    congr 1
    have hr1 := (resTermOneAtZero_eq_residue K hIyi_im).symm
    rwa [hneg_I_Iyi] at hr1
  have hsum_S : ∑ p ∈ S, TauCeti.Contour.residue (g y) p =
      TauCeti.Contour.residue (g y) (-1) + TauCeti.Contour.residue (g y) 0 +
        TauCeti.Contour.residue (g y) 1 := by
    simp only [S]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
      add_assoc]
  have hint_c : (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g y (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      dedekindSteenSeries K 1 (Complex.I * (y : ℂ)) :=
    (dedekindSteenSeries_mul_I_eq_integral_lambdaProd K hy).symm
  have hint_a : (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g y (((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ nrComplexPlaces K * dedekindSteenSeries K 1 (-1 / (Complex.I * (y : ℂ))) := by
    rw [hrefl, ← mul_assoc, mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc, hinv_eq,
      ← dedekindSteenSeries_mul_I_eq_integral_lambdaProd K hyi]
  rw [hint_c, hint_a, hsum_S, hres_neg1, hres0, hres1] at hshift
  rw [transformedSeriesZero_def, transformedSeriesZero_def]
  linear_combination hshift

/-- Modular transformation relation for the pole-subtracted Dedekind–Steen series
`transformedSeriesZero K` over any number field `K` on the upper half-plane (`0 < z.im`). -/
theorem transformedSeriesZero_modular_relation (K : Type*) [Field K] [NumberField K] {z : ℂ}
    (hz : 0 < z.im) :
    transformedSeriesZero K z =
      (-1 : ℂ) ^ nrComplexPlaces K * transformedSeriesZero K (-1 / z) +
        resTermZeroAtZero K z := by
  have hT_an : AnalyticOnNhd ℂ (transformedSeriesZero K) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [funext (transformedSeriesZero_def K)]
    refine (analyticOnNhd_dedekindSteenSeries K 1 w hw).sub ?_
    rw [funext (resTermOneAtZero_def K)]
    exact analyticAt_const.mul
      (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hw0))
  let F : ℂ → ℂ := fun u ↦ transformedSeriesZero K (Complex.I * u)
  let G : ℂ → ℂ := fun u ↦
    (-1 : ℂ) ^ nrComplexPlaces K * transformedSeriesZero K (-1 / (Complex.I * u)) +
      resTermZeroAtZero K (Complex.I * u)
  have hF_an : AnalyticOnNhd ℂ F {u : ℂ | 0 < u.re} := fun u hu ↦
    AnalyticAt.comp (g := transformedSeriesZero K) (f := fun v ↦ Complex.I * v)
      (hT_an _ (by simpa using hu)) (analyticAt_const.mul analyticAt_id)
  have hG_an : AnalyticOnNhd ℂ G {u : ℂ | 0 < u.re} := fun u hu ↦ by
    have hu_im : 0 < (Complex.I * u).im := by simpa using hu
    have hIu_ne : Complex.I * u ≠ 0 := fun h ↦ by simp [h] at hu_im
    have hinv_an : AnalyticAt ℂ (fun v : ℂ ↦ -1 / (Complex.I * v)) u :=
      analyticAt_const.div (analyticAt_const.mul analyticAt_id) hIu_ne
    exact (analyticAt_const.mul
      (AnalyticAt.comp (g := transformedSeriesZero K) (f := fun v ↦ -1 / (Complex.I * v))
        (hT_an _ (neg_one_div_im_pos hu_im)) hinv_an)).add
      (AnalyticAt.comp (g := resTermZeroAtZero K) (f := fun v ↦ Complex.I * v)
        (analyticOnNhd_resTermZeroAtZero K (Complex.I * u) hu_im)
        (analyticAt_const.mul analyticAt_id))
  have heq := eqOn_rightHalfPlane_of_eqOn_pos hF_an hG_an
    (fun y hy ↦ transformedSeriesZero_modular_mul_I K hy) (show 0 < (-Complex.I * z).re by simpa)
  have hIz : Complex.I * (-Complex.I * z) = z := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  simpa only [F, G, hIz] using heq

/-! ### Totally real number fields and the Euler–Kronecker / class-number relation -/

/-- Next Taylor coefficient $a_1 = \zeta_K^{(r_1 + r_2)}(0) / (r_1 + r_2)!$ in the expansion of
$\zeta_K(s)$ at $s = 0$. -/
def zetaZeroNextCoeff (K : Type*) [Field K] [NumberField K] : ℂ :=
  iteratedDeriv (nrRealPlaces K + nrComplexPlaces K) (dedekindZetaC K) 0 /
    ((nrRealPlaces K + nrComplexPlaces K).factorial : ℂ)

/-- Definitional unfolding of `zetaZeroNextCoeff`. -/
theorem zetaZeroNextCoeff_def (K : Type*) [Field K] [NumberField K] :
    zetaZeroNextCoeff K =
      iteratedDeriv (nrRealPlaces K + nrComplexPlaces K) (dedekindZetaC K) 0 /
        ((nrRealPlaces K + nrComplexPlaces K).factorial : ℂ) := by
  rfl

/-- For a totally real number field `K`, `zetaZeroNextCoeff K` simplifies to
`ζ_K^{(r₁)}(0) / r₁!`. -/
@[simp]
theorem zetaZeroNextCoeff_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    zetaZeroNextCoeff K =
      iteratedDeriv (nrRealPlaces K) (dedekindZetaC K) 0 / ((nrRealPlaces K).factorial : ℂ) := by
  rw [zetaZeroNextCoeff_def, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

private lemma clog_ofReal_pos_mul {b : ℝ} (hb : 0 < b) {u : ℂ} (hu : u ≠ 0) :
    Complex.log ((b : ℂ) * u) = (Real.log b : ℂ) + Complex.log u := by
  rw [Complex.log, Complex.log, norm_mul, Complex.norm_of_nonneg hb.le,
    Real.log_mul hb.ne' (norm_ne_zero_iff.mpr hu), Complex.arg_real_mul u hb, Complex.ofReal_add]
  ring

private lemma ofReal_pos_mul_cpow {b : ℝ} (hb : 0 < b) {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ((b : ℂ) * u) ^ s = (b : ℂ) ^ s * u ^ s := by
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hb_ne hu), Complex.cpow_def_of_ne_zero hb_ne,
    Complex.cpow_def_of_ne_zero hu, clog_ofReal_pos_mul hb hu, Complex.ofReal_log hb.le, add_mul,
    Complex.exp_add]

/-- Explicit closed-form evaluation of `resTermZeroAtZero K z` for a totally real number field `K`
on the upper half-plane (`0 < z.im`) in terms of `zetaZeroLeadCoeff K`, `zetaZeroNextCoeff K`,
`dedekindZeta_residue K`, and `zetaEulerConst K`. -/
theorem resTermZeroAtZero_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {z : ℂ} (hz : 0 < z.im) :
    resTermZeroAtZero K z =
      (zetaZeroLeadCoeff K : ℂ) * zetaEulerConst K -
        (zetaZeroLeadCoeff K : ℂ) * (NumberField.dedekindZeta_residue K : ℂ) *
          ((nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) +
            Complex.log (-(2 * (Real.pi : ℂ)) ^ nrRealPlaces K * Complex.I * z /
              ((NumberField.discr K).natAbs : ℂ))) +
        zetaZeroNextCoeff K * (NumberField.dedekindZeta_residue K : ℂ) := by
  set r₁ := nrRealPlaces K
  have hr₂ : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hfin : Module.finrank ℚ K = r₁ := NumberField.IsTotallyReal.finrank K
  have hr₁_pos : 1 ≤ r₁ := hfin ▸ Module.finrank_pos
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set B : ℝ := (2 * Real.pi) ^ r₁ / ((NumberField.discr K).natAbs : ℝ)
  have hB : 0 < B := by positivity
  set w : ℂ := -(2 * (Real.pi : ℂ)) ^ r₁ * Complex.I * z / ((NumberField.discr K).natAbs : ℂ)
  have hw_eq : w = (B : ℂ) * (-Complex.I * z) := by
    dsimp [w, B]; push_cast; ring
  have hw_re : 0 < w.re := by
    rw [hw_eq, Complex.re_ofReal_mul, neg_I_mul_re]
    exact mul_pos hB hz
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  let g₁ : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 1) ^ r₁
  have hg₁_an : AnalyticAt ℂ g₁ 0 :=
    (AnalyticAt.comp (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 1)
      (Complex.analyticAt_Gamma fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith)
      (analyticAt_id.add analyticAt_const)).pow r₁
  have hg₁_zero : g₁ 0 = 1 := by simp [g₁, Complex.Gamma_one]
  have hd₁ : HasDerivAt g₁ (-(r₁ : ℂ) * (Real.eulerMascheroniConstant : ℂ)) 0 := by
    have hG_at1 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
      simpa using Complex.hasDerivAt_Gamma_one
    have hG1 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s + 1))
        (-(Real.eulerMascheroniConstant : ℂ) * 1) 0 :=
      hG_at1.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))
    convert hG1.pow r₁ using 1
    simp [Complex.Gamma_one]
  have hζ_an : AnalyticAt ℂ (dedekindZetaC K) 0 :=
    analyticOnNhd_dedekindZetaC_compl_one (K := K) 0 zero_ne_one
  have hord_le : ((r₁ - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (dedekindZetaC K) 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hζ_an).mpr fun j hj ↦
      iteratedDeriv_dedekindZetaC_zero_eq_zero K (by simpa [r₁, hr₂] using hj)
  obtain ⟨g₂, hg₂_an, hζ_eq⟩ := (natCast_le_analyticOrderAt hζ_an).mp hord_le
  simp_rw [smul_eq_mul] at hζ_eq
  have hg₂_zero : g₂ 0 = (zetaZeroLeadCoeff K : ℂ) := by
    have h0 := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (p := r₁ - 1) (i := 0)
      (a := (0 : ℂ)) (hg₂_an.contDiffAt.of_le le_top)
    simp only [add_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, smul_eq_mul, one_mul] at h0
    rw [← h0, ← Filter.EventuallyEq.iteratedDeriv_eq (r₁ - 1) hζ_eq, ← div_eq_inv_mul]
    simpa [r₁, hr₂] using iteratedDeriv_dedekindZetaC_zero_div_factorial K
  have hd₂ : HasDerivAt g₂ (zetaZeroNextCoeff K) 0 := by
    have h1 := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (p := r₁ - 1) (i := 1)
      (a := (0 : ℂ)) (hg₂_an.contDiffAt.of_le le_top)
    simp only [show r₁ - 1 + 1 = r₁ by omega, Nat.factorial_one, Nat.cast_one, inv_one,
      iteratedDeriv_one, smul_eq_mul, one_mul] at h1
    have hderiv_eq : deriv g₂ 0 = zetaZeroNextCoeff K := by
      rw [← h1, ← Filter.EventuallyEq.iteratedDeriv_eq r₁ hζ_eq,
        zetaZeroNextCoeff_of_isTotallyReal, div_eq_inv_mul]
    exact hderiv_eq ▸ hg₂_an.differentiableAt.hasDerivAt
  let g₃ : ℂ → ℂ := fun s ↦
    if s = 0 then (NumberField.dedekindZeta_residue K : ℂ) else s * dedekindZetaC K (s + 1)
  obtain ⟨hg₃_an_raw, hg₃_zero_raw, hd₃_raw⟩ := hasDerivAt_mul_dedekindZetaC_add_one K
  have hg₃_an : AnalyticAt ℂ g₃ 0 := hg₃_an_raw
  have hg₃_zero : g₃ 0 = (NumberField.dedekindZeta_residue K : ℂ) := hg₃_zero_raw
  have hd₃ : HasDerivAt g₃ (zetaEulerConst K) 0 := hd₃_raw
  let g₄ : ℂ → ℂ := fun s ↦ w ^ (-s)
  have hg₄_an : AnalyticAt ℂ g₄ 0 := analyticAt_cpow_neg_of_re_pos hw_re 0
  have hg₄_zero : g₄ 0 = 1 := by simp [g₄]
  have hd₄ : HasDerivAt g₄ (-Complex.log w) 0 := by
    have hg₄_eq : g₄ = fun s ↦ Complex.exp (Complex.log w * (-s)) := by
      ext s; simp [g₄, Complex.cpow_def_of_ne_zero hw_ne]
    rw [hg₄_eq]
    simpa using (((hasDerivAt_id (0 : ℂ)).neg).const_mul (Complex.log w)).cexp
  let φ : ℂ → ℂ := fun s ↦ g₁ s * g₂ s * g₃ s * g₄ s
  have hφ_an : AnalyticAt ℂ φ 0 := ((hg₁_an.mul hg₂_an).mul hg₃_an).mul hg₄_an
  have heq : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (s - 0) ^ (1 + 1) * (lambdaProd K 0 s * (-Complex.I * z) ^ (-s)) = φ s := by
    filter_upwards [nhdsWithin_le_nhds hζ_eq,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hs_ζ hball (hs0 : s ≠ 0)
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hball; norm_num at hball
    have hs2 : s + 2 * ((0 : ℤ) : ℂ) + 1 ≠ 1 := fun h ↦ hs0 (by linear_combination h)
    have hΓ : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
      rcases m with _ | m
      · exact hs0 (by simpa using hm)
      · have hre := (Complex.abs_re_le_norm s).trans_lt hball
        have := congrArg Complex.re hm; simp at this
        rw [abs_lt] at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [lambdaProd_eq_of_ne_poles K 0 hs1 hs2 hΓ, hfin]
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, φ, g₁, g₃, g₄,
      ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
    rw [Complex.Gamma_add_one s hs0, mul_pow s (Complex.Gamma s) r₁, hs_ζ, sub_zero,
      hw_eq, ofReal_pos_mul_cpow hB (neg_I_mul_ne_zero hz) (-s)]
    have hpow : s ^ r₁ * g₂ s = s * (s ^ (r₁ - 1) * g₂ s) := by
      rw [← mul_assoc, ← pow_succ', show r₁ - 1 + 1 = r₁ by omega]
    dsimp [B]
    linear_combination (Complex.Gamma s ^ r₁ * (s * dedekindZetaC K (s + 1)) *
      ((B : ℂ) ^ (-s) * (-Complex.I * z) ^ (-s))) * hpow.symm
  rw [resTermZeroAtZero_eq_residue K hz,
    residue_eq_of_pow_succ_mul_eventuallyEq_analyticAt 1 hφ_an heq]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
  have hdφ_has := ((hd₁.mul hd₂).mul hd₃).mul hd₄
  change HasDerivAt φ _ 0 at hdφ_has
  rw [hdφ_has.deriv]
  simp only [Pi.mul_apply, hg₁_zero, hg₂_zero, hg₃_zero, hg₄_zero]
  ring

/-- Modular transformation identity for `dedekindSteenSeries K 1` over a totally real number field
`K` on the upper half-plane (`0 < z.im`). -/
theorem dedekindSteenSeries_one_sub_totallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {z : ℂ} (hz : 0 < z.im) :
    dedekindSteenSeries K 1 z - dedekindSteenSeries K 1 (-1 / z) =
      (zetaZeroLeadCoeff K : ℂ) * zetaEulerConst K -
        (zetaZeroLeadCoeff K : ℂ) * (NumberField.dedekindZeta_residue K : ℂ) *
          ((nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) +
            Complex.log (-(2 * (Real.pi : ℂ)) ^ nrRealPlaces K * Complex.I * z /
              ((NumberField.discr K).natAbs : ℂ))) +
        zetaZeroNextCoeff K * (NumberField.dedekindZeta_residue K : ℂ) +
        resTermOneAtZero K z - resTermOneAtZero K (-1 / z) := by
  have hmod := transformedSeriesZero_modular_relation K hz
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul,
    transformedSeriesZero_def, transformedSeriesZero_def,
    resTermZeroAtZero_of_isTotallyReal K hz] at hmod
  linear_combination hmod

/-- Unconditional multiplicative identity over a totally real number field `K` obtained by
evaluating the `k = 0` Dedekind–Steen modular relation at the self-dual point `z = i`, connecting
`zetaZeroLeadCoeff K`, `zetaZeroNextCoeff K`, and the Euler–Kronecker constant
`zetaEulerConst K`. -/
theorem zetaZeroLeadCoeff_mul_kronecker_totallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    (zetaZeroLeadCoeff K : ℂ) *
        ((nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) +
          (Real.log ((2 * Real.pi) ^ nrRealPlaces K /
            ((NumberField.discr K).natAbs : ℝ)) : ℂ)) =
      zetaZeroNextCoeff K -
        ((Real.sqrt |(NumberField.discr K : ℝ)| /
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) : ℝ) : ℂ) *
          zetaEulerConst K := by
  have hI_im : 0 < Complex.I.im := by simp
  have hneg_inv_I : (-1 : ℂ) / Complex.I = Complex.I := by
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
  have hspec := dedekindSteenSeries_one_sub_totallyReal K hI_im
  rw [hneg_inv_I, sub_self, add_sub_cancel_right] at hspec
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set B : ℝ := (2 * Real.pi) ^ nrRealPlaces K / ((NumberField.discr K).natAbs : ℝ)
  have hB : 0 < B := by positivity
  have hlog : Complex.log (-(2 * (Real.pi : ℂ)) ^ nrRealPlaces K * Complex.I * Complex.I /
      ((NumberField.discr K).natAbs : ℂ)) = (Real.log B : ℂ) := by
    have harg : -(2 * (Real.pi : ℂ)) ^ nrRealPlaces K * Complex.I * Complex.I /
        ((NumberField.discr K).natAbs : ℂ) = (B : ℂ) := by
      dsimp [B]; push_cast; rw [mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]; ring
    rw [harg, Complex.ofReal_log hB.le]
  rw [hlog] at hspec
  set A : ℝ := Real.sqrt |(NumberField.discr K : ℝ)| /
    ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)
  have hA_rel : (zetaZeroLeadCoeff K : ℂ) =
      -((A : ℝ) : ℂ) * (NumberField.dedekindZeta_residue K : ℂ) := by
    have hden_pos : 0 < (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K := by
      positivity
    have hreal : zetaZeroLeadCoeff K = -A * NumberField.dedekindZeta_residue K := by
      dsimp [A]
      have h := sqrt_discr_mul_dedekindZeta_residue K
      field_simp [hden_pos.ne']
      linarith
    exact_mod_cast hreal
  have hH_ne : (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  have hprod : (NumberField.dedekindZeta_residue K : ℂ) *
      ((zetaZeroLeadCoeff K : ℂ) *
        ((nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) + (Real.log B : ℂ)) -
      (zetaZeroNextCoeff K - ((A : ℝ) : ℂ) * zetaEulerConst K)) = 0 := by
    have hlead_prod : (zetaZeroLeadCoeff K : ℂ) * zetaEulerConst K =
        -((A : ℝ) : ℂ) * (NumberField.dedekindZeta_residue K : ℂ) * zetaEulerConst K := by
      rw [hA_rel]
    linear_combination hspec + hlead_prod
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hH_ne)

/-- Divided form of the Kronecker–class-number identity for a totally real number field `K` under
the non-vanishing hypothesis on `r₁ * γ + log ((2π)^{r₁} / |D_K|)`. -/
theorem zetaZeroLeadCoeff_eq_div_totallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K]
    (hden : (nrRealPlaces K : ℝ) * Real.eulerMascheroniConstant +
      Real.log ((2 * Real.pi) ^ nrRealPlaces K / ((NumberField.discr K).natAbs : ℝ)) ≠ 0) :
    (zetaZeroLeadCoeff K : ℂ) =
      (zetaZeroNextCoeff K -
        ((Real.sqrt |(NumberField.discr K : ℝ)| /
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) : ℝ) : ℂ) *
          zetaEulerConst K) /
        ((nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) +
          (Real.log ((2 * Real.pi) ^ nrRealPlaces K /
            ((NumberField.discr K).natAbs : ℝ)) : ℂ)) := by
  have hden_c : (nrRealPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ) +
      (Real.log ((2 * Real.pi) ^ nrRealPlaces K /
        ((NumberField.discr K).natAbs : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hden
  exact eq_div_iff hden_c |>.mpr (zetaZeroLeadCoeff_mul_kronecker_totallyReal K)

/-! ### Rational specialization (`K = ℚ`) and the Dedekind eta transformation -/

private lemma sum_divisors_cpow_neg_one_eq_sigma_div (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, (d : ℂ) ^ (-(1 : ℂ))) =
      (ArithmeticFunction.sigma 1 m : ℂ) / (m : ℂ) := by
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, eq_div_iff hm_c, Finset.sum_mul]
  symm
  refine Finset.sum_nbij (fun d ↦ m / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
  · intro d₁ hd₁ d₂ hd₂ hdiv
    dsimp only at hdiv
    have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hm
    have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hm
    rw [← h1, hdiv, h2]
  · intro d hd
    exact ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm⟩
  · intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdiv_pos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hd_pos
    have hdiv_c : ((m / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
    have hmul : ((m / d : ℕ) : ℂ) * (d : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [pow_one, cpow_neg_one, ← hmul]
    field_simp [hdiv_c]

/-- Modular transformation law for `grosswaldSeries 1` on the upper half-plane (`0 < z.im`),
obtained by specializing the totally real number field transformation to `K = ℚ`. -/
theorem grosswaldSeries_one_sub_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries 1 z - grosswaldSeries 1 (-1 / z) =
      (Complex.I * (Real.pi : ℂ) * z ^ 2 + Complex.I * (Real.pi : ℂ)) / (12 * z) +
        1 / 2 * Complex.log (-Complex.I * z) := by
  have hz_inv : 0 < (-1 / z).im := neg_one_div_im_pos hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr₁_rat : nrRealPlaces ℚ = 1 :=
    (NumberField.IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
  have hdiscr_rat : (NumberField.discr ℚ).natAbs = 1 := by
    rw [Rat.numberField_discr]; rfl
  have ha₁_rat : zetaZeroNextCoeff ℚ = -1 / 2 * (Real.log (2 * Real.pi) : ℂ) := by
    rw [zetaZeroNextCoeff_of_isTotallyReal, hr₁_rat, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_one, deriv_dedekindZetaC_rat_zero]
  have hζ2_rat : dedekindZetaC ℚ 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [dedekindZetaC_rat_eq_riemannZeta (by norm_num), riemannZeta_two]
  have hR1 : ∀ w : ℂ, w ≠ 0 → resTermOneAtZero ℚ w = Complex.I * (Real.pi : ℂ) / (12 * w) := by
    intro w hw
    rw [resTermOneAtZero_def, dedekindZeta_residue_rat, hζ2_rat, hdiscr_rat,
      Module.finrank_self ℚ, pow_one, Complex.ofReal_one, Nat.cast_one]
    field_simp [hw, hpi_ne]
    ring
  have hlog : Complex.log (-(2 * (Real.pi : ℂ)) ^ 1 * Complex.I * z / (1 : ℂ)) =
      (Real.log (2 * Real.pi) : ℂ) + Complex.log (-Complex.I * z) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [pow_one, div_one,
      show -(2 * (Real.pi : ℂ)) * Complex.I * z =
        ((2 * Real.pi : ℝ) : ℂ) * (-Complex.I * z) by push_cast; ring,
      clog_ofReal_pos_mul h2pi_pos (neg_I_mul_ne_zero hz)]
  have h := dedekindSteenSeries_one_sub_totallyReal ℚ hz
  rw [dedekindSteenSeries_rat 1 hz, dedekindSteenSeries_rat 1 hz_inv,
    zetaZeroLeadCoeff_rat, zetaEulerConst_rat, dedekindZeta_residue_rat, ha₁_rat, hr₁_rat,
    hdiscr_rat, Nat.cast_one, Complex.ofReal_one, hlog, hR1 z hz_ne,
    hR1 (-1 / z) (div_ne_zero (by norm_num) hz_ne)] at h
  rw [h]
  push_cast
  field_simp [hz_ne]
  ring

/-- Series transformation identity for $\sum_{n=1}^\infty \frac{\sigma_1(n)}{n} e^{2\pi i n z}$
under $z \mapsto -1/z$ on the upper half-plane (`0 < z.im`). -/
theorem tsum_sigma_div_exp_sub_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) -
      (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) =
      (Complex.I * (Real.pi : ℂ) * z ^ 2 + Complex.I * (Real.pi : ℂ)) / (12 * z) +
        1 / 2 * Complex.log (-Complex.I * z) := by
  have hg1 : grosswaldSeries 1 z =
      ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
    rw [grosswaldSeries_def]
    refine tsum_congr fun n ↦ ?_
    rw [sum_divisors_cpow_neg_one_eq_sigma_div (n + 1) (Nat.succ_ne_zero n)]
  have hg2 : grosswaldSeries 1 (-1 / z) =
      ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / z) := by
    rw [grosswaldSeries_def]
    refine tsum_congr fun n ↦ ?_
    rw [sum_divisors_cpow_neg_one_eq_sigma_div (n + 1) (Nat.succ_ne_zero n)]
    congr 2; ring
  rw [← hg1, ← hg2]
  exact grosswaldSeries_one_sub_neg_one_div hz

private lemma hasDerivAt_grosswaldSeries_one {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (grosswaldSeries 1)
      (2 * (Real.pi : ℂ) * Complex.I *
        ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) z := by
  set ε : ℝ := z.im / 2
  have hε_pos : 0 < ε := half_pos hz
  set U : Set ℂ := {w : ℂ | ε < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := half_lt_self hz
  let F : ℕ → ℂ → ℂ := fun n w ↦
    (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(1 : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * w)
  have hu : Summable (fun n : ℕ ↦ ‖F n (Complex.I * (ε : ℂ))‖) :=
    (summable_grosswaldSeriesTerm 1 (by simpa using hε_pos)).norm
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦
    ((differentiable_id.const_mul _).cexp.const_mul _).differentiableOn
  have hF_le : ∀ n : ℕ, ∀ w ∈ U, ‖F n w‖ ≤ ‖F n (Complex.I * (ε : ℂ))‖ := by
    intro n w hw
    have hw_im : ε < w.im := hw
    have hre : ∀ v : ℂ, (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * v).re =
        ((n + 1 : ℕ) : ℝ) * -(2 * Real.pi * v.im) := fun v ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * v =
        (((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (Complex.I * v) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre w, hre (Complex.I * (ε : ℂ)),
      show (Complex.I * (ε : ℂ)).im = ε by simp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hpi : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
    nlinarith
  have hsum_deriv := Complex.hasSum_deriv_of_summable_norm hu hF_diff hU hF_le hzU
  have hterm : ∀ n : ℕ, deriv (F n) z =
      2 * (Real.pi : ℂ) * Complex.I *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) := fun n ↦ by
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hd : HasDerivAt (F n)
        ((∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(1 : ℂ))) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z) *
            (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ)))) z := by
      simpa [F] using (((hasDerivAt_id z).const_mul
        (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ))).cexp).const_mul
        (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(1 : ℂ)))
    rw [hd.deriv, sum_divisors_cpow_neg_one_eq_sigma_div (n + 1) (Nat.succ_ne_zero n)]
    field_simp [hn_ne]
  have hg_diff : DifferentiableAt ℂ (grosswaldSeries 1) z :=
    (analyticOnNhd_grosswaldSeries 1 z hz).differentiableAt
  have hderiv_eq : deriv (grosswaldSeries 1) z =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
    have htsum := hsum_deriv.tsum_eq
    rw [← funext (grosswaldSeries_def 1)] at htsum
    rw [← htsum]
    simp_rw [hterm]
    rw [tsum_mul_left]
  exact hderiv_eq ▸ hg_diff.hasDerivAt

/-- Exponential representation of the canonical Dedekind eta function `ModularForm.eta` on the
upper half-plane (`0 < z.im`) in terms of `grosswaldSeries 1`:
$\eta(z) = \exp(\pi i z / 12 - F_1(z))$. -/
theorem eta_eq_exp_sub_grosswaldSeries_one {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta z =
      Complex.exp ((Real.pi : ℂ) * Complex.I * z / 12 - grosswaldSeries 1 z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, Set.mem_ofPred_eq, add_im, real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  let H : ℂ → ℂ := fun w ↦ (Real.pi : ℂ) * Complex.I * w / 12 - grosswaldSeries 1 w
  let Q : ℂ → ℂ := fun w ↦ ModularForm.eta w * Complex.exp (-H w)
  have hQ_deriv : ∀ w ∈ U, HasDerivAt Q 0 w := by
    intro w hw
    have hw_mem : w ∈ upperHalfPlaneSet := hw
    have heta_diff := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw_mem
    have heta_ne := ModularForm.eta_ne_zero hw_mem
    have hlog_eta := ModularForm.logDeriv_eta_eq_E2 ⟨w, hw_mem⟩
    rw [logDeriv_apply, EisensteinSeries.E2_eq_tsum_cexp,
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) ^ n)] at hlog_eta
    have hexp_pow : (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) ^ (n + 1)) =
        ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * w) := by
      refine tsum_congr fun n ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 2; ring
    rw [hexp_pow] at hlog_eta
    have hd_eta : deriv ModularForm.eta w =
        ((Real.pi : ℂ) * Complex.I / 12 -
          2 * (Real.pi : ℂ) * Complex.I *
            ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * w)) *
          ModularForm.eta w := by
      rw [div_eq_iff heta_ne] at hlog_eta
      linear_combination hlog_eta
    have hdH : HasDerivAt H
        ((Real.pi : ℂ) * Complex.I / 12 -
          2 * (Real.pi : ℂ) * Complex.I *
            ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * w)) w := by
      have hlin : HasDerivAt (fun v : ℂ ↦ (Real.pi : ℂ) * Complex.I * v / 12)
          ((Real.pi : ℂ) * Complex.I / 12) w := by
        simpa [mul_div_right_comm, mul_one] using
          ((hasDerivAt_id w).const_mul ((Real.pi : ℂ) * Complex.I)).div_const 12
      exact hlin.sub (hasDerivAt_grosswaldSeries_one hw)
    have hdQ := (hd_eta ▸ heta_diff.hasDerivAt).mul hdH.neg.cexp
    convert hdQ using 1
    ring
  have hQ_diffOn : DifferentiableOn ℂ Q U := fun w hw ↦
    (hQ_deriv w hw).differentiableAt.differentiableWithinAt
  have hQ_const : ∀ w ∈ U, Q w = Q z := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_conv.isPreconnected hQ_diffOn
      (fun v hv ↦ (hQ_deriv v hv).deriv) hw hz
  have hq24 : ∀ v : ℂ, Function.Periodic.qParam 24 v =
      Complex.exp ((Real.pi : ℂ) * Complex.I * v / 12) := fun v ↦ by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    ring
  have hQ_simp : ∀ y : ℝ, 0 < y → Q (Complex.I * (y : ℂ)) =
      ((fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1)))
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))))) *
        Complex.exp (dedekindSteenSeries ℚ 1 (Complex.I * (y : ℂ))) := by
    intro y hy
    have hIy : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
    simp only [Q, H, ModularForm.eta, hq24, ModularForm.eta_q_eq_pow,
      ← dedekindSteenSeries_rat 1 hIy]
    rw [mul_comm (Complex.exp _) (∏' n : ℕ, _), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hq_lim : Tendsto
      (fun y : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))))
      atTop (𝓝 (0 : ℂ)) := by
    have hexp_eq : (fun y : ℝ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)))) =
        fun y : ℝ ↦ ((Real.exp (-(2 * Real.pi) * y) : ℝ) : ℂ) := by
      ext y
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      rw [← mul_assoc, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]
      ring
    rw [hexp_eq, ← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])))
  have hprod_cont : ContinuousAt (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) 0 :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))).continuousAt
  have hprod_zero : (∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1))) = 1 := by simp
  have hlim_Q : Tendsto (fun y : ℝ ↦ Q (Complex.I * (y : ℂ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1)))
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))))) atTop (𝓝 1) :=
      (hprod_zero ▸ hprod_cont.tendsto).comp hq_lim
    have h2 : Tendsto (fun y : ℝ ↦ Complex.exp (dedekindSteenSeries ℚ 1 (Complex.I * (y : ℂ))))
        atTop (𝓝 1) := by
      have hc : Tendsto Complex.exp (𝓝 0) (𝓝 1) := by
        simpa using Complex.continuous_exp.tendsto 0
      exact hc.comp (tendsto_dedekindSteenSeries_mul_I_atTop ℚ 1)
    refine (by simpa using h1.mul h2 : Tendsto _ atTop (𝓝 (1 : ℂ))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hQ_simp y hy).symm
  have hlim_const : Tendsto (fun y : ℝ ↦ Q (Complex.I * (y : ℂ))) atTop (𝓝 (Q z)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      exact (hQ_const _ (show Complex.I * (y : ℂ) ∈ U by simpa [U] using hy)).symm)
  have hQz : Q z = 1 := tendsto_nhds_unique hlim_const hlim_Q
  dsimp [Q] at hQz
  calc ModularForm.eta z
      = ModularForm.eta z * Complex.exp (-H z) * Complex.exp (H z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (H z) := by rw [hQz, one_mul]

/-- Modular inversion formula for the canonical Dedekind eta function on the upper half-plane
(`0 < z.im`): $\eta(-1/z) = (-i z)^{1/2} \eta(z)$. -/
theorem eta_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z := by
  have hz_inv : 0 < (-1 / z).im := neg_one_div_im_pos hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [eta_eq_exp_sub_grosswaldSeries_one hz_inv, eta_eq_exp_sub_grosswaldSeries_one hz,
    Complex.cpow_def_of_ne_zero (neg_I_mul_ne_zero hz), ← Complex.exp_add]
  congr 1
  have hdiff := grosswaldSeries_one_sub_neg_one_div hz
  have halg : (Real.pi : ℂ) * Complex.I * (-1 / z) / 12 - (Real.pi : ℂ) * Complex.I * z / 12 +
      (Complex.I * (Real.pi : ℂ) * z ^ 2 + Complex.I * (Real.pi : ℂ)) / (12 * z) = 0 := by
    field_simp [hz_ne]
    ring
  linear_combination halg + hdiff

end Papers.arxiv_2407_03660

end

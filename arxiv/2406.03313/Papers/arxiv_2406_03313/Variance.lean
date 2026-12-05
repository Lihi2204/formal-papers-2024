module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Esser, Claire Launay, Laurent
   Loosveldt, Béatrice Vedel, "Weighted tensorized fractional Brownian textures",
   arXiv:2406.03313v2, https://arxiv.org/abs/2406.03313v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03313.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Tensorized Fractional Brownian Fields: Variance of Rectangular Increments

Exact spectral second-moment identities, sharp upper bounds on the variance of rectangular
increments, divergence analysis of the candidate integral constant, and sharp counterexamples in
the critical, supercritical, and boundary regimes for weighted tensorized fractional Brownian
fields (WTFBF) from `WTFBT_Gretsi.tex` (`arXiv:2406.03313`).

## Main declarations

* Spectral second-moment identities for rectangular increments
  (`integral_rectIncrement_sq_eq_norm_sq`, `integral_rectIncrement_sq_eq_spectral`,
  `integral_rectIncrement_sq_eq_spectral_changeVar`) and integrability of the spectral integrands
  (`integrable_kernel_norm_sq`, `integrable_rectIncrement_spectral`,
  `integrable_rectIncrement_spectral_changeVar`).
* Divergence of the candidate constant integral (`constanteIntegrand`,
  `lintegral_constanteIntegrand_eq_top`, `not_integrable_constanteIntegrand`) for every
  $\alpha \in [0, 1]$ and $H \in (0, 1)$.
* One-dimensional fractional Brownian spectral constant `oneDimSpectralConst` and sharp upper
  bound `variance_rectIncrement_le` with explicit positive constant `rectVarianceConst` for
  $\alpha \in [0, 1)$ and $(1 + \alpha) H < 1$.
* Predicate `PropVarianceRectBound`, counterexamples in all excluded regimes ($\alpha = 1$,
  $(1 + \alpha) H > 1$, and $(1 + \alpha) H = 1$), canonical instantiations on
  `canonicalSpectralIntegral` under `canonicalSpectralLaw`, and the sharp characterization
  `exists_variance_rectIncrement_bound_iff`.
* Universal repaired variance bound `variance_rectIncrement_superCritical_le` with constant
  `superCriticalVarianceConst` in the supercritical regime $\alpha \in [0, 1)$ and
  $(1 + \alpha) H > 1$.

## Source correspondence

* `WTFBT_Gretsi.tex`:
  * Section 4 (displays around `prop:variancerect`): `integral_rectIncrement_sq_eq_spectral`,
    `integral_rectIncrement_sq_eq_spectral_changeVar`.
  * Section 4 (`eq:Constante`): `constanteIntegrand`, `lintegral_constanteIntegrand_eq_top`,
    `not_integrable_constanteIntegrand`.
  * Section 4 (`prop:variancerect`): `PropVarianceRectBound`, `variance_rectIncrement_le`,
    `exists_variance_rectIncrement_bound_iff`, `variance_rectIncrement_superCritical_le`.

## Formalization notes

Two statement discrepancies occur in Section 4 (`prop:variancerect` and `eq:Constante`) of
`arXiv:2406.03313` (staged source dated 2025-04-09):

1. For every $\alpha \in [0, 1]$ and $H \in (0, 1)$, the integral in `eq:Constante` diverges
   (`lintegral_constanteIntegrand_eq_top`) because its denominator uses
   $\min(|\eta_1|, |\eta_2|)^{2 H_\alpha^- + 1} |\eta_2|^{2 H_\alpha^+ + 1}$, which loses decay
   as $|\eta_1| \to \infty$ with $|\eta_2| \in [1, 2]$. Using the symmetric lower bound
   $\phi_{\alpha, H}(\xi_1, \xi_2) \ge |\xi_1|^{H_\alpha^- + 1/2} |\xi_2|^{H_\alpha^+ + 1/2}$
   recovers the finite constant `rectVarianceConst` whenever $\alpha < 1$ and $(1 + \alpha) H < 1$.
2. The variance bound in `prop:variancerect` is stated for all $\alpha \in [0, 1]$ and
   $H \in (0, 1)$, whereas it holds if and only if $\alpha < 1$ and $(1 + \alpha) H < 1$
   (`exists_variance_rectIncrement_bound_iff`). When $\alpha = 1$, $(1 + \alpha) H = 1$, or
   $(1 + \alpha) H > 1$, the stated upper bound fails (`not_propVarianceRectBound_of_alpha_eq_one`,
   `not_propVarianceRectBound_of_hurstPlus_eq_one`,
   `not_propVarianceRectBound_of_one_lt_hurstPlus`). For $\alpha \in [0, 1)$ and
   $(1 + \alpha) H > 1$, the rectangular increment variance instead satisfies the bound
   `c₁ * (max |h₁| |h₂| ^ (4 * H - 2) * min |h₁| |h₂| ^ 2)`
   (`variance_rectIncrement_superCritical_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_03313

/-! ### 1. Exact spectral second-moment identity and change of variables -/

section SpectralSecondMoment

private lemma norm_exp_I_mul_sub_one_sq_eq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  have hsub : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hsub, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma norm_exp_I_mul_sub_one_sq_le_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
  rw [norm_exp_I_mul_sub_one_sq_eq]; linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

private lemma norm_exp_I_mul_sub_one_sq_le_four (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
  rw [norm_exp_I_mul_sub_one_sq_eq]; linarith [Real.neg_one_le_cos θ]

private lemma norm_exp_I_mul_abs_eq (c ξ : ℝ) :
    ‖Complex.exp (Complex.I * ((|c| : ℝ) : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 =
      ‖Complex.exp (Complex.I * (c : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 := by
  rw [show Complex.I * ((|c| : ℝ) : ℂ) * (ξ : ℂ) = Complex.I * ((|c| * ξ : ℝ) : ℂ) by
      push_cast; ring,
    show Complex.I * (c : ℂ) * (ξ : ℂ) = Complex.I * ((c * ξ : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_sub_one_sq_eq, norm_exp_I_mul_sub_one_sq_eq]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]

private lemma norm_exp_I_mul_sub_one_sq_ge_two_of_Icc {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ Icc (2 * Real.pi * (k : ℝ) + Real.pi / 2)
      (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2)) :
    2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 := by
  let u : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hcos : Real.cos θ ≤ 0 := by
    rw [show θ = u + (k : ℕ) * (2 * Real.pi) by dsimp only [u]; ring, Real.cos_add_nat_mul_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp only [u]; linarith [hθ.1])
      (by dsimp only [u]; linarith [hθ.2])
  rw [norm_exp_I_mul_sub_one_sq_eq]; linarith

private lemma two_mul_one_sub_cos_one_pos : 0 < 2 * (1 - Real.cos 1) := by
  have hlt : Real.cos 1 < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
  rw [Real.cos_zero] at hlt; linarith

private lemma norm_exp_I_mul_sub_one_sq_ge_of_Icc_one_two {θ : ℝ} (hθ : θ ∈ Icc (1 : ℝ) 2) :
    2 * (1 - Real.cos 1) ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (hθ.2.trans Real.two_le_pi) hθ.1
  rw [norm_exp_I_mul_sub_one_sq_eq]; linarith

private lemma norm_exp_I_mul_sub_one_sq_ge_sq_of_abs_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    4 / Real.pi ^ 2 * θ ^ 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ; rw [norm_exp_I_mul_sub_one_sq_eq]
  linarith [show 4 / Real.pi ^ 2 * θ ^ 2 = 2 * (2 / Real.pi ^ 2 * θ ^ 2) by ring]

private lemma norm_exp_I_mul_sub_eq (a b ξ : ℝ) :
    ‖Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * (ξ : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ))‖ ^ 2 =
      ‖Complex.exp (Complex.I * (b : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 := by
  have hfac : Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * (ξ : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) *
        (Complex.exp (Complex.I * (b : ℂ) * (ξ : ℂ)) - 1) := by
    rw [show Complex.I * ((a + b : ℝ) : ℂ) * (ξ : ℂ) =
      Complex.I * (a : ℂ) * (ξ : ℂ) + Complex.I * (b : ℂ) * (ξ : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  rw [hfac, norm_mul, show Complex.I * (a : ℂ) * (ξ : ℂ) = ((a * ξ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma kernel_norm_sq_eq (α H : ℝ) (h ξ : ℝ × ℝ) :
    ‖kernel α H h ξ‖ ^ 2 =
      (‖Complex.exp (Complex.I * (h.1 : ℂ) * (ξ.1 : ℂ)) - 1‖ ^ 2 *
        ‖Complex.exp (Complex.I * (h.2 : ℂ) * (ξ.2 : ℂ)) - 1‖ ^ 2) / phi α H ξ ^ 2 := by
  rw [kernel_apply, norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private lemma integral_kernel_norm_sq_swap (α H : ℝ) (h : ℝ × ℝ) :
    ∫ ξ : ℝ × ℝ, ‖kernel α H h ξ‖ ^ 2 = ∫ ξ : ℝ × ℝ, ‖kernel α H h.swap ξ‖ ^ 2 := by
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [kernel_norm_sq_eq, kernel_norm_sq_eq, phi_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]

private lemma phi_sq_of_pos_le {α H u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) :
    phi α H (u, v) ^ 2 = u ^ (2 * hurstMinus α H + 1) * v ^ (2 * hurstPlus α H + 1) := by
  rw [phi_apply, abs_of_nonneg hu, abs_of_nonneg hv, min_eq_left huv, max_eq_right huv, mul_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hu, ← Real.rpow_mul hv]
  congr 2 <;> ring

private lemma phi_sq_of_pos_ge {α H u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    phi α H (u, v) ^ 2 = v ^ (2 * hurstMinus α H + 1) * u ^ (2 * hurstPlus α H + 1) := by
  rw [← phi_swap α H (u, v), Prod.swap_prod_mk]; exact phi_sq_of_pos_le hv hu hvu

private lemma phi_sq_le_two_pow {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {ξ : ℝ × ℝ} (h1 : ξ.1 ∈ Icc (1 : ℝ) 2) (h2 : ξ.2 ∈ Icc (1 : ℝ) 2) :
    phi α H ξ ^ 2 ≤ 2 ^ (4 * H + 2) := by
  have hmin_nn : 0 ≤ min |ξ.1| |ξ.2| := le_min (abs_nonneg _) (abs_nonneg _)
  have hmax_nn : 0 ≤ max |ξ.1| |ξ.2| := le_max_of_le_left (abs_nonneg _)
  have hmin_le : min |ξ.1| |ξ.2| ≤ 2 := by
    rw [abs_of_pos (by linarith [h1.1]), abs_of_pos (by linarith [h2.1])]
    exact (min_le_left _ _).trans h1.2
  have hmax_le : max |ξ.1| |ξ.2| ≤ 2 := by
    rw [abs_of_pos (by linarith [h1.1]), abs_of_pos (by linarith [h2.1])]
    exact max_le h1.2 h2.2
  rw [phi_apply, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hmin_nn, ← Real.rpow_mul hmax_nn]
  simp only [Nat.cast_ofNat]
  rw [show (hurstMinus α H + 1 / 2) * 2 = 2 * hurstMinus α H + 1 by ring,
    show (hurstPlus α H + 1 / 2) * 2 = 2 * hurstPlus α H + 1 by ring]
  calc
    min |ξ.1| |ξ.2| ^ (2 * hurstMinus α H + 1) * max |ξ.1| |ξ.2| ^ (2 * hurstPlus α H + 1)
      ≤ 2 ^ (2 * hurstMinus α H + 1) * 2 ^ (2 * hurstPlus α H + 1) :=
        mul_le_mul (Real.rpow_le_rpow hmin_nn hmin_le
          (by linarith [hurstMinus_nonneg hα.2 hH.1.le]))
          (Real.rpow_le_rpow hmax_nn hmax_le (by linarith [hurstPlus_pos hα.1 hH.1]))
          (Real.rpow_nonneg hmax_nn _) (Real.rpow_nonneg (by norm_num) _)
    _ = 2 ^ (4 * H + 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; linarith [hurstPlus_add_hurstMinus α H]

private lemma integral_unit_box_le {f : ℝ × ℝ → ℝ} (hf : Integrable f)
    (hf_nn : ∀ η : ℝ × ℝ, 0 ≤ f η) {c : ℝ}
    (hc : ∀ η ∈ Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2, c ≤ f η) :
    c ≤ ∫ η : ℝ × ℝ, f η := by
  have hfin : (volume : Measure (ℝ × ℝ)) (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hvol : volume.real (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) = 1 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  calc
    c = ∫ _η in Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2, c := by
        rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
    _ ≤ ∫ η in Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2, f η := setIntegral_mono_on
        (integrableOn_const hfin) hf.integrableOn (measurableSet_Icc.prod measurableSet_Icc) hc
    _ ≤ ∫ η : ℝ × ℝ, f η := setIntegral_le_integral hf (.of_forall hf_nn)

private lemma sum_setIntegral_le_integral {f : ℝ × ℝ → ℝ} (hf : Integrable f)
    (hf_nn : ∀ ξ : ℝ × ℝ, 0 ≤ f ξ) {N : ℕ} {S : ℕ → Set (ℝ × ℝ)}
    (hmeas : ∀ k, MeasurableSet (S k)) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hfin : ∀ k ∈ Finset.range N, volume (S k) ≠ ⊤) {c : ℕ → ℝ}
    (hc : ∀ k ∈ Finset.range N, ∀ ξ ∈ S k, c k ≤ f ξ) :
    ∑ k ∈ Finset.range N, c k * volume.real (S k) ≤ ∫ ξ : ℝ × ℝ, f ξ := by
  calc
    ∑ k ∈ Finset.range N, c k * volume.real (S k)
      = ∑ k ∈ Finset.range N, ∫ _ξ in S k, c k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range N, ∫ ξ in S k, f ξ := Finset.sum_le_sum fun k hk ↦
        setIntegral_mono_on (integrableOn_const (hfin k hk)) hf.integrableOn (hmeas k) (hc k hk)
    _ = ∫ ξ in ⋃ k ∈ Finset.range N, S k, f ξ := by
        rw [integral_biUnion_finset (Finset.range N) (fun k _ ↦ hmeas k)
          (fun _ _ _ _ hne ↦ hdisj hne) (fun k _ ↦ hf.integrableOn)]
    _ ≤ ∫ ξ : ℝ × ℝ, f ξ := setIntegral_le_integral hf (.of_forall hf_nn)

private lemma integrableOn_rpow_Ioc_zero_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_mul_prod {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g t) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦ f ξ.1 * g ξ.2) (s ×ˢ t) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hf.mul_prod hg

private lemma integrableOn_quadrant {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioi 0 ×ˢ Ioi 0))
    (φ ψ : ℝ ≃ᵐ ℝ) (hφ : MeasurePreserving φ volume volume)
    (hψ : MeasurePreserving ψ volume volume) (s t : Set ℝ) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hpre : (φ.prodCongr ψ) ⁻¹' (Ioi 0 ×ˢ Ioi 0) = s ×ˢ t)
    (heq : EqOn (fun ξ : ℝ × ℝ ↦ F (φ.prodCongr ψ ξ))
      (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) (s ×ˢ t)) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) (s ×ˢ t) := by
  have he : MeasurePreserving (φ.prodCongr ψ) volume volume := by
    rw [Measure.volume_eq_prod]; exact hφ.prod hψ
  have hcomp := (he.integrableOn_comp_preimage (φ.prodCongr ψ).measurableEmbedding
    (s := Ioi 0 ×ˢ Ioi 0)).mpr hF
  rw [hpre] at hcomp; exact hcomp.congr_fun heq (hs.prod ht)

private lemma integrable_abs_of_integrableOn_pos {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Ioi 0 ×ˢ Ioi 0)) : Integrable (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hid := MeasurePreserving.id (volume : Measure ℝ)
  let mNeg := MeasurableEquiv.neg ℝ; let mRef := MeasurableEquiv.refl ℝ
  have hq1 : IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) (Ioi 0 ×ˢ Ioi 0) :=
    hF.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos hξ.1, abs_of_pos hξ.2])
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have hq2 := integrableOn_quadrant hF mNeg mRef hneg hid (Iio 0) (Ioi 0) measurableSet_Iio
    measurableSet_Ioi (by ext ⟨u, v⟩; change (0 < -u ∧ 0 < v) ↔ (u < 0 ∧ 0 < v); simp)
    (fun ξ hξ ↦ by change F (-ξ.1, ξ.2) = F (|ξ.1|, |ξ.2|); rw [abs_of_neg hξ.1, abs_of_pos hξ.2])
  have hq3 := integrableOn_quadrant hF mRef mNeg hid hneg (Ioi 0) (Iio 0) measurableSet_Ioi
    measurableSet_Iio (by ext ⟨u, v⟩; change (0 < u ∧ 0 < -v) ↔ (0 < u ∧ v < 0); simp)
    (fun ξ hξ ↦ by change F (ξ.1, -ξ.2) = F (|ξ.1|, |ξ.2|); rw [abs_of_pos hξ.1, abs_of_neg hξ.2])
  have hq4 := integrableOn_quadrant hF mNeg mNeg hneg hneg (Iio 0) (Iio 0) measurableSet_Iio
    measurableSet_Iio (by ext ⟨u, v⟩; change (0 < -u ∧ 0 < -v) ↔ (u < 0 ∧ v < 0); simp)
    (fun ξ hξ ↦ by change F (-ξ.1, -ξ.2) = F (|ξ.1|, |ξ.2|); rw [abs_of_neg hξ.1, abs_of_neg hξ.2])
  have hunion : IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|))
      ((Iio 0 ∪ Ioi 0) ×ˢ (Iio 0 ∪ Ioi 0)) := by
    rw [Set.union_prod, Set.prod_union, Set.prod_union]; exact (hq4.union hq2).union (hq3.union hq1)
  have hae : ((Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ×ˢ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) : Set (ℝ × ℝ)) =ᵐ[volume]
      (Set.univ : Set (ℝ × ℝ)) := by
    have hc : (((Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ×ˢ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)))ᶜ : Set (ℝ × ℝ)) =
        (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
      ext ⟨u, v⟩; simp only [mem_compl_iff, mem_prod, mem_union, mem_Iio, mem_Ioi,
        mem_singleton_iff, mem_univ, and_true, true_and, not_and_or, not_or, not_lt]
      exact ⟨fun h ↦ by rcases h with h | h <;> [left; right] <;> linarith [h.1, h.2],
        fun h ↦ by rcases h with rfl | rfl <;> [left; right] <;> exact ⟨le_rfl, le_rfl⟩⟩
    rw [ae_eq_univ, hc, measure_union_null_iff, Measure.volume_eq_prod,
      Measure.prod_prod, Measure.prod_prod]; simp
  rw [← integrableOn_univ]; exact hunion.congr_set_ae hae.symm

private lemma map_mulProd_volume {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    Measure.map ((Homeomorph.mulLeft₀ h₁ hh₁).toMeasurableEquiv.prodCongr
      (Homeomorph.mulLeft₀ h₂ hh₂).toMeasurableEquiv) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (|h₁| * |h₂|)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  have hfn : ⇑((Homeomorph.mulLeft₀ h₁ hh₁).toMeasurableEquiv.prodCongr
      (Homeomorph.mulLeft₀ h₂ hh₂).toMeasurableEquiv) = Prod.map (h₁ * ·) (h₂ * ·) := by
    ext ξ <;> rfl
  rw [hfn, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume (measurable_const_mul h₁)
    (measurable_const_mul h₂), Real.map_volume_mul_left hh₁, Real.map_volume_mul_left hh₂,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, abs_inv, ← mul_inv]

private lemma integrable_comp_mul_prod_iff {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (F : ℝ × ℝ → ℝ) : Integrable (fun ξ : ℝ × ℝ ↦ F (h₁ * ξ.1, h₂ * ξ.2)) ↔ Integrable F := by
  let e := (Homeomorph.mulLeft₀ h₁ hh₁).toMeasurableEquiv.prodCongr
    (Homeomorph.mulLeft₀ h₂ hh₂).toMeasurableEquiv
  have hc0 : ENNReal.ofReal (|h₁| * |h₂|)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (mul_pos (abs_pos.mpr hh₁) (abs_pos.mpr hh₂)))
  simpa only [Function.comp_def, show ∀ ξ : ℝ × ℝ, e ξ = (h₁ * ξ.1, h₂ * ξ.2) from fun _ ↦ rfl]
    using (integrable_map_equiv e F).symm.trans
      (by rw [map_mulProd_volume hh₁ hh₂]; exact integrable_smul_measure hc0 ENNReal.ofReal_ne_top)

private lemma integral_comp_mul_prod {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (F : ℝ × ℝ → ℝ) :
    ∫ ξ : ℝ × ℝ, F (h₁ * ξ.1, h₂ * ξ.2) = (|h₁| * |h₂|)⁻¹ * ∫ η : ℝ × ℝ, F η := by
  let e := (Homeomorph.mulLeft₀ h₁ hh₁).toMeasurableEquiv.prodCongr
    (Homeomorph.mulLeft₀ h₂ hh₂).toMeasurableEquiv
  rw [show ∫ ξ : ℝ × ℝ, F (h₁ * ξ.1, h₂ * ξ.2) = ∫ η : ℝ × ℝ, F η ∂Measure.map e volume from
      (integral_map_equiv e F).symm,
    map_mulProd_volume hh₁ hh₂, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg (abs_nonneg _) (abs_nonneg _))), smul_eq_mul]

private lemma norm_sq_Lp_eq_integral (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ‖g‖ ^ 2 = ∫ ξ : ℝ × ℝ, ‖g ξ‖ ^ 2 := by
  rw [← re_inner_Lp_self g, re_inner_Lp_eq_integral]
  exact integral_congr_ae (.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g ξ))

private lemma rectIncrement_ae_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x h : ℝ × ℝ) :
    (fun ω ↦ I (kernelLp hα hH (h.1 + x.1, h.2 + x.2)) ω -
        I (kernelLp hα hH (x.1, h.2 + x.2)) ω -
        I (kernelLp hα hH (h.1 + x.1, x.2)) ω + I (kernelLp hα hH x) ω) =ᵐ[P]
      I (kernelLp hα hH (h.1 + x.1, h.2 + x.2) - kernelLp hα hH (x.1, h.2 + x.2) -
        kernelLp hα hH (h.1 + x.1, x.2) + kernelLp hα hH x) := by
  let f₁ := kernelLp hα hH (h.1 + x.1, h.2 + x.2); let f₂ := kernelLp hα hH (x.1, h.2 + x.2)
  let f₃ := kernelLp hα hH (h.1 + x.1, x.2); let f₄ := kernelLp hα hH x
  filter_upwards [hI.ae_sub f₁ f₂, hI.ae_sub (f₁ - f₂) f₃, hI.ae_add (f₁ - f₂ - f₃) f₄] with
    ω hω12 hω123 hω1234
  simp only [Pi.sub_apply, Pi.add_apply] at hω12 hω123 hω1234; rw [hω1234, hω123, hω12]

/-- Integrability of `‖kernel α H h ξ‖ ^ 2` on `ℝ × ℝ` for `α ∈ [0, 1]` and `H ∈ (0, 1)`. -/
theorem integrable_kernel_norm_sq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (h : ℝ × ℝ) :
    Integrable (fun ξ : ℝ × ℝ ↦ ‖kernel α H h ξ‖ ^ 2) (volume : Measure (ℝ × ℝ)) :=
  (memLp_two_iff_integrable_sq_norm (memLp_kernel_two hα hH h).aestronglyMeasurable).mp
    (memLp_kernel_two hα hH h)

/-- Integrability of the expanded spectral integrand for rectangular increments. -/
theorem integrable_rectIncrement_spectral {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x h : ℝ × ℝ) :
    Integrable (fun ξ : ℝ × ℝ ↦
      ‖Complex.exp (Complex.I * (x.1 + h.1) * ξ.1) -
          Complex.exp (Complex.I * x.1 * ξ.1)‖ ^ 2 *
        ‖Complex.exp (Complex.I * (x.2 + h.2) * ξ.2) -
          Complex.exp (Complex.I * x.2 * ξ.2)‖ ^ 2 /
        phi α H ξ ^ 2) (volume : Measure (ℝ × ℝ)) := by
  refine (integrable_kernel_norm_sq hα hH h).congr (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [kernel_norm_sq_eq]; simp only [← Complex.ofReal_add, norm_exp_I_mul_sub_eq]

private lemma kernel_norm_sq_changeVar_eq {α H : ℝ} {h : ℝ × ℝ} (hh₁ : h.1 ≠ 0) (hh₂ : h.2 ≠ 0)
    (ξ : ℝ × ℝ) :
    (‖Complex.exp (Complex.I * (h.1 * ξ.1 : ℝ)) - 1‖ ^ 2 *
        ‖Complex.exp (Complex.I * (h.2 * ξ.2 : ℝ)) - 1‖ ^ 2) /
      phi α H (h.1 * ξ.1 / h.1, h.2 * ξ.2 / h.2) ^ 2 = ‖kernel α H h ξ‖ ^ 2 := by
  rw [kernel_norm_sq_eq, mul_div_cancel_left₀ _ hh₁, mul_div_cancel_left₀ _ hh₂,
    show Complex.I * (h.1 : ℂ) * (ξ.1 : ℂ) = Complex.I * ((h.1 * ξ.1 : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * (h.2 : ℂ) * (ξ.2 : ℂ) = Complex.I * ((h.2 * ξ.2 : ℝ) : ℂ) by push_cast; ring]

/-- Integrability of the rescaled spectral integrand `η ↦ |e^{i η₁} - 1|² |e^{i η₂} - 1|² /
φ_{α,H}(η₁/h₁, η₂/h₂)²` when `h₁ ≠ 0` and `h₂ ≠ 0`. -/
theorem integrable_rectIncrement_spectral_changeVar {α H : ℝ} (hα : α ∈ Icc 0 1)
    (hH : H ∈ Ioo 0 1) {h : ℝ × ℝ} (hh₁ : h.1 ≠ 0) (hh₂ : h.2 ≠ 0) :
    Integrable (fun η : ℝ × ℝ ↦
      (‖Complex.exp (Complex.I * η.1) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * η.2) - 1‖ ^ 2) /
        phi α H (η.1 / h.1, η.2 / h.2) ^ 2) (volume : Measure (ℝ × ℝ)) := by
  rw [← integrable_comp_mul_prod_iff hh₁ hh₂]
  exact (integrable_kernel_norm_sq hα hH h).congr
    (.of_forall fun ξ ↦ (kernel_norm_sq_changeVar_eq hh₁ hh₂ ξ).symm)

/-- Exact spectral `L²` norm identity for the second moment of a rectangular increment:
`E[(Δ X_{h; x})²] = ∫ ξ, ‖kernel α H h ξ‖² dξ`. -/
theorem integral_rectIncrement_sq_eq_norm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P =
      ∫ ξ : ℝ × ℝ, ‖kernel α H h ξ‖ ^ 2 := by
  let Δk := kernelLp hα hH (h.1 + x.1, h.2 + x.2) - kernelLp hα hH (x.1, h.2 + x.2) -
    kernelLp hα hH (h.1 + x.1, x.2) + kernelLp hα hH x
  have hae_P : (fun ω ↦ (rectIncrement (wtfbf hα hH I) h x ω) ^ 2) =ᵐ[P]
      fun ω ↦ (I Δk ω) ^ 2 := by
    filter_upwards [rectIncrement_ae_eq_integral hI hα hH x h] with ω hω
    simpa only [rectIncrement_apply, wtfbf_apply] using congrArg (· ^ 2) hω
  rw [integral_congr_ae hae_P, hI.integral_sq Δk, norm_sq_Lp_eq_integral Δk]
  refine integral_congr_ae ?_; filter_upwards [kernelLp_rect_increment hα hH h x] with ξ hξ
  rw [hξ, norm_mul, show Complex.I * ((x.1 : ℂ) * (ξ.1 : ℂ) + (x.2 : ℂ) * (ξ.2 : ℂ)) =
    ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Spectral second-moment identity for rectangular increments of a WTFBF. -/
theorem integral_rectIncrement_sq_eq_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P =
      ∫ ξ : ℝ × ℝ,
        ‖Complex.exp (Complex.I * (x.1 + h.1) * ξ.1) - Complex.exp (Complex.I * x.1 * ξ.1)‖ ^ 2 *
          ‖Complex.exp (Complex.I * (x.2 + h.2) * ξ.2) - Complex.exp (Complex.I * x.2 * ξ.2)‖ ^ 2 /
          phi α H ξ ^ 2 := by
  rw [integral_rectIncrement_sq_eq_norm_sq hI hα hH x h]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [kernel_norm_sq_eq]; simp only [← Complex.ofReal_add, norm_exp_I_mul_sub_eq]

/-- Rescaled spectral second-moment identity after substituting `η = (h₁ ξ₁, h₂ ξ₂)` for
nonzero increment coordinates `h₁ ≠ 0` and `h₂ ≠ 0`. -/
theorem integral_rectIncrement_sq_eq_spectral_changeVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) {h : ℝ × ℝ}
    (hh₁ : h.1 ≠ 0) (hh₂ : h.2 ≠ 0) :
    ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P =
      (|h.1| * |h.2|)⁻¹ * ∫ η : ℝ × ℝ,
        (‖Complex.exp (Complex.I * η.1) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * η.2) - 1‖ ^ 2) /
          phi α H (η.1 / h.1, η.2 / h.2) ^ 2 := by
  rw [integral_rectIncrement_sq_eq_norm_sq hI hα hH x h, ← integral_comp_mul_prod hh₁ hh₂]
  exact integral_congr_ae (.of_forall fun ξ ↦ (kernel_norm_sq_changeVar_eq hh₁ hh₂ ξ).symm)

end SpectralSecondMoment

/-! ### 2. Divergence of the candidate constant integrand -/

section CandidateConstantDivergence

/-- Candidate integrand `(‖exp(i η₁) - 1‖² ‖exp(i η₂) - 1‖²) /
(min(|η₁|, |η₂|)^{2 H_α^- + 1} |η₂|^{2 H_α^+ + 1})` appearing in the rescaled bound. -/
def constanteIntegrand (α H : ℝ) (η : ℝ × ℝ) : ℝ :=
  (‖Complex.exp (Complex.I * η.1) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * η.2) - 1‖ ^ 2) /
    (min |η.1| |η.2| ^ (2 * hurstMinus α H + 1) * |η.2| ^ (2 * hurstPlus α H + 1))

/-- Definitional unfolding of `constanteIntegrand`. -/
theorem constanteIntegrand_def :
    constanteIntegrand = fun α H η ↦
      (‖Complex.exp (Complex.I * η.1) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * η.2) - 1‖ ^ 2) /
        (min |η.1| |η.2| ^ (2 * hurstMinus α H + 1) * |η.2| ^ (2 * hurstPlus α H + 1)) := rfl

/-- Evaluation formula for `constanteIntegrand`. -/
@[simp, grind =]
theorem constanteIntegrand_apply (α H : ℝ) (η : ℝ × ℝ) :
    constanteIntegrand α H η =
      (‖Complex.exp (Complex.I * η.1) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * η.2) - 1‖ ^ 2) /
        (min |η.1| |η.2| ^ (2 * hurstMinus α H + 1) * |η.2| ^ (2 * hurstPlus α H + 1)) := rfl

/-- Nonnegativity of `constanteIntegrand` everywhere on `ℝ × ℝ`. -/
theorem constanteIntegrand_nonneg (α H : ℝ) (η : ℝ × ℝ) : 0 ≤ constanteIntegrand α H η :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg
    (Real.rpow_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) _) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma ennreal_eq_top_of_nat_mul_le {δ L : ℝ≥0∞} (hδ : 0 < δ)
    (hbound : ∀ N : ℕ, (N : ℝ≥0∞) * δ ≤ L) : L = ⊤ := by
  by_contra hne
  rcases eq_or_ne δ ⊤ with rfl | hδ_ne
  · have := hbound 1; simp only [Nat.cast_one, one_mul, top_le_iff] at this; exact hne this
  obtain ⟨N, hN⟩ := exists_nat_gt (L.toReal / δ.toReal)
  have hle : (N : ℝ) * δ.toReal ≤ L.toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hne (hbound N)
  linarith [(div_lt_iff₀ (ENNReal.toReal_pos hδ.ne' hδ_ne)).mp hN]

/-- For every `α ∈ [0, 1]` and `H ∈ (0, 1)`, the Lebesgue integral of `constanteIntegrand α H`
over `ℝ × ℝ` equals `⊤`. -/
theorem lintegral_constanteIntegrand_eq_top {α H : ℝ} (_hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (constanteIntegrand α H η) = ⊤ := by
  let B : ℕ → Set (ℝ × ℝ) := fun k ↦
    Icc (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)
      (2 * Real.pi * ((k : ℝ) + 1) + 3 * Real.pi / 2) ×ˢ Icc (1 : ℝ) 2
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun _ ↦ measurableSet_Icc.prod measurableSet_Icc
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]; intro η hη1 hη2
    have hk : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [hη1.1.2, hη2.1.1, Real.pi_pos]
  have hB_vol : ∀ k : ℕ, volume (B k) = ENNReal.ofReal Real.pi := fun k ↦ by
    dsimp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      show (2 * Real.pi * ((k : ℝ) + 1) + 3 * Real.pi / 2) -
        (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2) = Real.pi by ring,
      show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one, mul_one]
  let c₀ : ℝ := (2 * (2 * (1 - Real.cos 1))) / 2 ^ (4 * H + 2)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos (by norm_num) two_mul_one_sub_cos_one_pos)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hB_lb : ∀ k : ℕ, ∀ η ∈ B k, c₀ ≤ constanteIntegrand α H η := by
    intro k η hη
    have hpi := Real.two_le_pi
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    have hη1_ge : 2 ≤ η.1 := by nlinarith [hη.1.1]
    have hη2_pos : 0 < η.2 := by linarith [hη.2.1]
    have hmin_eq : min |η.1| |η.2| = η.2 := by
      rw [abs_of_pos (by linarith), abs_of_pos hη2_pos]; exact min_eq_right (by linarith [hη.2.2])
    have hden_eq : min |η.1| |η.2| ^ (2 * hurstMinus α H + 1) *
        |η.2| ^ (2 * hurstPlus α H + 1) = η.2 ^ (4 * H + 2) := by
      rw [hmin_eq, abs_of_pos hη2_pos, ← Real.rpow_add hη2_pos]
      congr 1; linarith [hurstPlus_add_hurstMinus α H]
    have hden_pos : 0 < η.2 ^ (4 * H + 2) := Real.rpow_pos_of_pos hη2_pos _
    have hnum_le : 2 * (2 * (1 - Real.cos 1)) ≤ ‖Complex.exp (Complex.I * (η.1 : ℂ)) - 1‖ ^ 2 *
        ‖Complex.exp (Complex.I * (η.2 : ℂ)) - 1‖ ^ 2 := mul_le_mul
      (norm_exp_I_mul_sub_one_sq_ge_two_of_Icc (k := k + 1) (by simpa [Nat.cast_add] using hη.1))
      (norm_exp_I_mul_sub_one_sq_ge_of_Icc_one_two hη.2)
      two_mul_one_sub_cos_one_pos.le (sq_nonneg _)
    rw [constanteIntegrand_apply, hden_eq]
    calc
      c₀ ≤ (2 * (2 * (1 - Real.cos 1))) / η.2 ^ (4 * H + 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) two_mul_one_sub_cos_one_pos.le)
            hden_pos (Real.rpow_le_rpow hη2_pos.le hη.2.2 (by linarith [hH.1]))
      _ ≤ _ := div_le_div_of_nonneg_right hnum_le hden_pos.le
  refine ennreal_eq_top_of_nat_mul_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne') fun N ↦ ?_
  calc
    (N : ℝ≥0∞) * (ENNReal.ofReal c₀ * ENNReal.ofReal Real.pi)
      = ∑ _k ∈ Finset.range N, (ENNReal.ofReal c₀ * ENNReal.ofReal Real.pi) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range N, ∫⁻ _η in B k, ENNReal.ofReal c₀ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [setLIntegral_const, hB_vol k]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ η in B k, ENNReal.ofReal (constanteIntegrand α H η) :=
        Finset.sum_le_sum fun k _ ↦
          setLIntegral_mono' (hB_meas k) fun η hη ↦ ENNReal.ofReal_le_ofReal (hB_lb k η hη)
    _ = ∫⁻ η in ⋃ k ∈ Finset.range N, B k, ENNReal.ofReal (constanteIntegrand α H η) := by
        rw [lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hB_disj hne) (fun k _ ↦ hB_meas k)]
    _ ≤ ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (constanteIntegrand α H η) := setLIntegral_le_lintegral _ _

/-- For every `α ∈ [0, 1]` and `H ∈ (0, 1)`, `constanteIntegrand α H` is not Lebesgue
integrable on `ℝ × ℝ`. -/
theorem not_integrable_constanteIntegrand {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    ¬ Integrable (constanteIntegrand α H) (volume : Measure (ℝ × ℝ)) := by
  intro hint
  have hfin : (∫⁻ η : ℝ × ℝ, ‖constanteIntegrand α H η‖ₑ) < ⊤ := hint.hasFiniteIntegral
  rw [show (fun η : ℝ × ℝ ↦ ‖constanteIntegrand α H η‖ₑ) =
      fun η : ℝ × ℝ ↦ ENNReal.ofReal (constanteIntegrand α H η) from
      funext fun η ↦ Real.eNorm_of_nonneg (constanteIntegrand_nonneg α H η),
    lintegral_constanteIntegrand_eq_top hα hH] at hfin
  exact (lt_irrefl ⊤) hfin

end CandidateConstantDivergence

/-! ### 3. Sharp repaired variance bound for `α ∈ [0, 1)` and `(1 + α) * H < 1` -/

section RepairedVarianceBound

/-- One-dimensional harmonizable fBm spectral constant
`∫_ℝ |e^{i η} - 1|² / |η|^{2 γ + 1} dη` for `γ ∈ (0, 1)`. -/
def oneDimSpectralConst (γ : ℝ) : ℝ :=
  ∫ η : ℝ, ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1)

/-- Definitional unfolding of `oneDimSpectralConst`. -/
theorem oneDimSpectralConst_def : oneDimSpectralConst = fun γ ↦
    ∫ η : ℝ, ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1) := rfl

/-- Evaluation formula for `oneDimSpectralConst`. -/
@[simp, grind =]
theorem oneDimSpectralConst_apply (γ : ℝ) : oneDimSpectralConst γ =
    ∫ η : ℝ, ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1) := rfl

private lemma measurable_oneDimSpectralIntegrand (γ : ℝ) :
    Measurable fun η : ℝ ↦ ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1) :=
  (Continuous.measurable (by fun_prop)).div (continuous_abs.measurable.pow_const _)

/-- Integrability of the one-dimensional harmonizable fBm spectral integrand for `γ ∈ (0, 1)`. -/
theorem integrable_oneDimSpectralIntegrand {γ : ℝ} (hγ : γ ∈ Ioo 0 1) :
    Integrable (fun η : ℝ ↦ ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1)) := by
  let F : ℝ → ℝ := fun t ↦ min (t ^ 2) 4 / t ^ (2 * γ + 1)
  have hF_meas : Measurable F :=
    ((continuous_pow 2).measurable.min measurable_const).div (measurable_id.pow_const _)
  have hF_pos : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_rpow_Ioc_zero_one (p := 1 - 2 * γ) (by linarith [hγ.2])).mono'
        hF_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hden : 0 < t ^ (2 * γ + 1) := Real.rpow_pos_of_pos ht.1 _
      rw [Real.norm_of_nonneg (div_nonneg (le_min (sq_nonneg _) (by norm_num)) hden.le)]
      refine (div_le_div_of_nonneg_right (min_le_left (t ^ 2) 4) hden.le).trans_eq ?_
      rw [← Real.rpow_two t, ← Real.rpow_sub ht.1]; congr 1; ring
    · refine ((integrableOn_Ioi_rpow_of_lt (a := -(2 * γ + 1)) (by linarith [hγ.1])
        zero_lt_one).const_mul 4).mono' hF_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hden : 0 < t ^ (2 * γ + 1) := Real.rpow_pos_of_pos ht_pos _
      rw [Real.norm_of_nonneg (div_nonneg (le_min (sq_nonneg _) (by norm_num)) hden.le)]
      refine (div_le_div_of_nonneg_right (min_le_right _ _) hden.le).trans_eq ?_
      rw [div_eq_mul_inv, Real.rpow_neg ht_pos.le]
  have hF_neg : IntegrableOn (fun t : ℝ ↦ F |t|) (Iio 0) := by
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)).mpr hF_pos
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 by ext t; simp] at hcomp
    exact hcomp.congr_fun
      (fun t ht ↦ by change F (-t) = F |t|; rw [abs_of_neg ht]) measurableSet_Iio
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
    have hc : ((Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ : Set ℝ) = {0} := by
      ext t; simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff,
        not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩⟩
    rw [ae_eq_univ, hc, Real.volume_singleton]
  have hF_abs : Integrable (fun t : ℝ ↦ F |t|) := by
    rw [← integrableOn_univ]; exact (hF_neg.union (hF_pos.congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi)).congr_set_ae hae.symm
  refine hF_abs.mono (measurable_oneDimSpectralIntegrand γ).aestronglyMeasurable
    (.of_forall fun η ↦ ?_)
  have hnum : ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 ≤ min (|η| ^ 2) 4 :=
    le_min (by simpa [sq_abs] using norm_exp_I_mul_sub_one_sq_le_sq η)
      (norm_exp_I_mul_sub_one_sq_le_four η)
  have hden : 0 ≤ |η| ^ (2 * γ + 1) := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden),
    Real.norm_of_nonneg (div_nonneg (le_min (sq_nonneg _) (by norm_num)) hden)]
  exact div_le_div_of_nonneg_right hnum hden

/-- Strict positivity of `oneDimSpectralConst γ` for `γ ∈ (0, 1)`. -/
theorem oneDimSpectralConst_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 1) : 0 < oneDimSpectralConst γ := by
  let f : ℝ → ℝ := fun η ↦ ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1)
  let c₀ : ℝ := (2 * (1 - Real.cos 1)) / 2 ^ (2 * γ + 1)
  have hc₀_pos : 0 < c₀ :=
    div_pos two_mul_one_sub_cos_one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hf_int := integrable_oneDimSpectralIntegrand hγ
  have hset_le : c₀ ≤ ∫ η in Icc (1 : ℝ) 2, f η := by
    rw [show c₀ = ∫ _η in Icc (1 : ℝ) 2, c₀ by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]; norm_num]
    refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      hf_int.integrableOn measurableSet_Icc fun η hη ↦ ?_
    have hη_pos : 0 < η := by linarith [hη.1]
    have hden : 0 < |η| ^ (2 * γ + 1) := Real.rpow_pos_of_pos (abs_pos.mpr hη_pos.ne') _
    calc
      c₀ ≤ (2 * (1 - Real.cos 1)) / |η| ^ (2 * γ + 1) := div_le_div_of_nonneg_left
          two_mul_one_sub_cos_one_pos.le hden
          (by rw [abs_of_pos hη_pos]; exact Real.rpow_le_rpow hη_pos.le hη.2 (by linarith [hγ.1]))
      _ ≤ f η := div_le_div_of_nonneg_right (norm_exp_I_mul_sub_one_sq_ge_of_Icc_one_two hη) hden.le
  have hle_tot := setIntegral_le_integral (s := Icc (1 : ℝ) 2) hf_int
    (.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  rw [oneDimSpectralConst_apply]; linarith

/-- Integrability of the scaled one-dimensional fBm spectral integrand for `γ ∈ (0, 1)`. -/
theorem integrable_oneDimSpectralIntegrand_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 1) (a : ℝ) :
    Integrable (fun ξ : ℝ ↦
      ‖Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 / |ξ| ^ (2 * γ + 1)) := by
  by_cases ha : a = 0
  · subst ha; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact integrable_zero _ _ _
  let g : ℝ → ℝ := fun η ↦ ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1)
  refine (((integrable_oneDimSpectralIntegrand hγ).comp_mul_left' ha).const_mul
    (|a| ^ (2 * γ + 1))).congr (.of_forall fun ξ ↦ ?_)
  dsimp only [g]; have ha_pos : 0 < |a| := abs_pos.mpr ha
  rw [show Complex.I * (a : ℂ) * (ξ : ℂ) = Complex.I * ((a * ξ : ℝ) : ℂ) by push_cast; ring,
    abs_mul, Real.mul_rpow ha_pos.le (abs_nonneg _)]
  field_simp [(Real.rpow_pos_of_pos ha_pos _).ne']

/-- Exact scaling formula for the one-dimensional fBm spectral integral when `γ ∈ (0, 1)`. -/
theorem integral_oneDimSpectralIntegrand_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 1) (a : ℝ) :
    ∫ ξ : ℝ, ‖Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 / |ξ| ^ (2 * γ + 1) =
      oneDimSpectralConst γ * |a| ^ (2 * γ) := by
  by_cases ha : a = 0
  · subst ha; simp [abs_zero, Real.zero_rpow (by linarith [hγ.1] : 2 * γ ≠ 0)]
  let g : ℝ → ℝ := fun η ↦ ‖Complex.exp (Complex.I * (η : ℂ)) - 1‖ ^ 2 / |η| ^ (2 * γ + 1)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have heq : (fun ξ : ℝ ↦
        ‖Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) - 1‖ ^ 2 / |ξ| ^ (2 * γ + 1)) =
      fun ξ : ℝ ↦ |a| ^ (2 * γ + 1) * g (a * ξ) := by
    ext ξ; dsimp only [g]
    rw [show Complex.I * (a : ℂ) * (ξ : ℂ) = Complex.I * ((a * ξ : ℝ) : ℂ) by push_cast; ring,
      abs_mul, Real.mul_rpow ha_pos.le (abs_nonneg _)]
    field_simp [(Real.rpow_pos_of_pos ha_pos _).ne']
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left g a, smul_eq_mul, abs_inv]
  have hpow : |a| ^ (2 * γ + 1) * |a|⁻¹ = |a| ^ (2 * γ) := by
    rw [Real.rpow_add ha_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
  rw [← mul_assoc, hpow, mul_comm]; rfl

/-- Pointwise lower bound on the spectral symbol `phi α H` for `0 ≤ α` and `0 ≤ H`:
`|ξ₁|^{H_α^- + 1/2} |ξ₂|^{H_α^+ + 1/2} ≤ φ_{α, H}(ξ₁, ξ₂)`. -/
theorem phi_ge_fst_hurstMinus_mul_snd_hurstPlus {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (ξ : ℝ × ℝ) :
    |ξ.1| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (hurstPlus α H + 1 / 2) ≤ phi α H ξ := by
  rw [phi_apply]
  rcases le_total |ξ.1| |ξ.2| with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle]
    by_cases h2 : ξ.2 = 0
    · have hexp : hurstPlus α H + 1 / 2 ≠ 0 := by
        have := mul_nonneg (by linarith : 0 ≤ 1 + α) hH; rw [hurstPlus_apply]; linarith
      rw [h2, abs_zero, Real.zero_rpow hexp, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (abs_nonneg _) _)
    have h2_pos : 0 < |ξ.2| := abs_pos.mpr h2
    have h1_pos : 0 < |ξ.1| := lt_of_lt_of_le h2_pos hle
    have hdiff : hurstPlus α H + 1 / 2 = (hurstMinus α H + 1 / 2) + 2 * α * H := by
      rw [hurstPlus_apply, hurstMinus_apply]; ring
    have hrpow_le : |ξ.2| ^ (2 * α * H) ≤ |ξ.1| ^ (2 * α * H) :=
      Real.rpow_le_rpow h2_pos.le hle (by positivity)
    calc
      |ξ.1| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (hurstPlus α H + 1 / 2)
        = |ξ.1| ^ (hurstMinus α H + 1 / 2) *
            (|ξ.2| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (2 * α * H)) := by
            rw [hdiff, Real.rpow_add h2_pos]
      _ ≤ |ξ.1| ^ (hurstMinus α H + 1 / 2) *
            (|ξ.2| ^ (hurstMinus α H + 1 / 2) * |ξ.1| ^ (2 * α * H)) := by gcongr
      _ = |ξ.2| ^ (hurstMinus α H + 1 / 2) * |ξ.1| ^ (hurstPlus α H + 1 / 2) := by
          rw [← mul_assoc, mul_comm (|ξ.1| ^ _), mul_assoc, ← Real.rpow_add h1_pos, ← hdiff]

/-- Symmetric lower bound on the spectral symbol `phi α H` for `0 ≤ α` and `0 ≤ H`:
`|ξ₁|^{H_α^+ + 1/2} |ξ₂|^{H_α^- + 1/2} ≤ φ_{α, H}(ξ₁, ξ₂)`. -/
theorem phi_ge_fst_hurstPlus_mul_snd_hurstMinus {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (ξ : ℝ × ℝ) :
    |ξ.1| ^ (hurstPlus α H + 1 / 2) * |ξ.2| ^ (hurstMinus α H + 1 / 2) ≤ phi α H ξ := by
  have h := phi_ge_fst_hurstMinus_mul_snd_hurstPlus hα hH ξ.swap
  rw [phi_swap] at h; simpa [mul_comm] using h

private lemma kernel_norm_sq_le_prod_ordered {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (h ξ : ℝ × ℝ) :
    ‖kernel α H h ξ‖ ^ 2 ≤
      (‖Complex.exp (Complex.I * (h.1 : ℂ) * (ξ.1 : ℂ)) - 1‖ ^ 2 /
          |ξ.1| ^ (2 * hurstMinus α H + 1)) *
        (‖Complex.exp (Complex.I * (h.2 : ℂ) * (ξ.2 : ℂ)) - 1‖ ^ 2 /
          |ξ.2| ^ (2 * hurstPlus α H + 1)) := by
  by_cases hξ1 : ξ.1 = 0
  · simp [hξ1]
  by_cases hξ2 : ξ.2 = 0
  · simp [hξ2]
  have h1_pos : 0 < |ξ.1| := abs_pos.mpr hξ1
  have h2_pos : 0 < |ξ.2| := abs_pos.mpr hξ2
  have hphi_lb := phi_ge_fst_hurstMinus_mul_snd_hurstPlus hα.1 hH.1.le ξ
  have hprod_nn : 0 ≤ |ξ.1| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (hurstPlus α H + 1 / 2) :=
    mul_nonneg (Real.rpow_nonneg h1_pos.le _) (Real.rpow_nonneg h2_pos.le _)
  have hsq_le : (|ξ.1| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (hurstPlus α H + 1 / 2)) ^ 2 ≤
      phi α H ξ ^ 2 := by nlinarith
  have hden_eq : (|ξ.1| ^ (hurstMinus α H + 1 / 2) * |ξ.2| ^ (hurstPlus α H + 1 / 2)) ^ 2 =
      |ξ.1| ^ (2 * hurstMinus α H + 1) * |ξ.2| ^ (2 * hurstPlus α H + 1) := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul h1_pos.le, ← Real.rpow_mul h2_pos.le]; congr 2 <;> ring
  rw [hden_eq] at hsq_le; rw [kernel_norm_sq_eq, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (Real.rpow_pos_of_pos h1_pos _) (Real.rpow_pos_of_pos h2_pos _)) hsq_le

/-- Explicit finite positive constant `c₁ = oneDimSpectralConst (H_α^-) *
oneDimSpectralConst (H_α^+)` in the repaired rectangular increment variance bound for
`α ∈ [0, 1)` and `(1 + α) * H < 1`. -/
def rectVarianceConst (α H : ℝ) : ℝ :=
  oneDimSpectralConst (hurstMinus α H) * oneDimSpectralConst (hurstPlus α H)

/-- Definitional unfolding of `rectVarianceConst`. -/
theorem rectVarianceConst_def :
    rectVarianceConst = fun α H ↦
      oneDimSpectralConst (hurstMinus α H) * oneDimSpectralConst (hurstPlus α H) := rfl

/-- Evaluation formula for `rectVarianceConst`. -/
@[simp, grind =]
theorem rectVarianceConst_apply (α H : ℝ) :
    rectVarianceConst α H =
      oneDimSpectralConst (hurstMinus α H) * oneDimSpectralConst (hurstPlus α H) := rfl

/-- Strict positivity of `rectVarianceConst α H` when `α ∈ [0, 1)`, `H ∈ (0, 1)`, and
`(1 + α) * H < 1`. -/
theorem rectVarianceConst_pos {α H : ℝ} (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1)
    (hcrit : (1 + α) * H < 1) : 0 < rectVarianceConst α H := by
  have hm_pos : 0 < hurstMinus α H := mul_pos (sub_pos.mpr hα.2) hH.1
  have hm_lt : hurstMinus α H < 1 := hurstMinus_lt_one ⟨hα.1, hα.2.le⟩ hH
  rw [rectVarianceConst_apply]
  exact mul_pos (oneDimSpectralConst_pos ⟨hm_pos, hm_lt⟩)
    (oneDimSpectralConst_pos ⟨hurstPlus_pos hα.1 hH.1, hcrit⟩)

/-- Predicate asserting the rectangular increment variance upper bound with exponent
`2 * H` and anisotropy weights `(1 - α, 1 + α)` for a WTFBF `X = wtfbf hα hH I`. -/
def PropVarianceRectBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ c₁ > 0, ∀ x h : ℝ × ℝ,
    ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P ≤
      c₁ * (max |h.1| |h.2| ^ (1 - α) * min |h.1| |h.2| ^ (1 + α)) ^ (2 * H)

/-- Definitional unfolding of `PropVarianceRectBound`. -/
theorem propVarianceRectBound_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) :
    PropVarianceRectBound hα hH I P =
      ∃ c₁ > 0, ∀ x h : ℝ × ℝ,
        ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P ≤
          c₁ * (max |h.1| |h.2| ^ (1 - α) * min |h.1| |h.2| ^ (1 + α)) ^ (2 * H) := rfl

/-- Characterization of `PropVarianceRectBound`. -/
@[simp, grind =]
theorem propVarianceRectBound_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) :
    PropVarianceRectBound hα hH I P ↔
      ∃ c₁ > 0, ∀ x h : ℝ × ℝ,
        ∫ ω, (rectIncrement (wtfbf hα hH I) h x ω) ^ 2 ∂P ≤
          c₁ * (max |h.1| |h.2| ^ (1 - α) * min |h.1| |h.2| ^ (1 + α)) ^ (2 * H) := Iff.rfl

private lemma max_min_rpow_eq_of_le {α H a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    (max a b ^ (1 - α) * min a b ^ (1 + α)) ^ (2 * H) =
      a ^ (2 * hurstMinus α H) * b ^ (2 * hurstPlus α H) := by
  rw [max_eq_left hab, min_eq_right hab, Real.mul_rpow (Real.rpow_nonneg ha _)
    (Real.rpow_nonneg hb _), ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  congr 2 <;> [rw [hurstMinus_apply]; rw [hurstPlus_apply]] <;> ring

private lemma integral_kernel_norm_sq_le_ordered {α H : ℝ} (hα : α ∈ Ico 0 1)
    (hH : H ∈ Ioo 0 1) (hcrit : (1 + α) * H < 1) (h : ℝ × ℝ) :
    ∫ ξ : ℝ × ℝ, ‖kernel α H h ξ‖ ^ 2 ≤
      rectVarianceConst α H * (|h.1| ^ (2 * hurstMinus α H) * |h.2| ^ (2 * hurstPlus α H)) := by
  have hm : hurstMinus α H ∈ Ioo 0 1 :=
    ⟨mul_pos (sub_pos.mpr hα.2) hH.1, hurstMinus_lt_one ⟨hα.1, hα.2.le⟩ hH⟩
  have hp : hurstPlus α H ∈ Ioo 0 1 := ⟨hurstPlus_pos hα.1 hH.1, hcrit⟩
  have hα' : α ∈ Icc 0 1 := ⟨hα.1, hα.2.le⟩
  let f₁ : ℝ → ℝ := fun u ↦
    ‖Complex.exp (Complex.I * (h.1 : ℂ) * (u : ℂ)) - 1‖ ^ 2 / |u| ^ (2 * hurstMinus α H + 1)
  let f₂ : ℝ → ℝ := fun v ↦
    ‖Complex.exp (Complex.I * (h.2 : ℂ) * (v : ℂ)) - 1‖ ^ 2 / |v| ^ (2 * hurstPlus α H + 1)
  have hprod_int : Integrable (fun ξ : ℝ × ℝ ↦ f₁ ξ.1 * f₂ ξ.2) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_oneDimSpectralIntegrand_scale hm h.1).mul_prod
      (integrable_oneDimSpectralIntegrand_scale hp h.2)
  refine (integral_mono (integrable_kernel_norm_sq hα' hH h) hprod_int
    (kernel_norm_sq_le_prod_ordered hα' hH h)).trans_eq ?_
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_oneDimSpectralIntegrand_scale hm h.1,
    integral_oneDimSpectralIntegrand_scale hp h.2, rectVarianceConst_apply]; ring

/-- **Sharp repaired rectangular increment variance bound**: when `α ∈ [0, 1)`, `H ∈ (0, 1)`, and
`(1 + α) * H < 1`, the rectangular increment variance is bounded by `rectVarianceConst α H` times
`(max |h₁| |h₂|^{1 - α} min |h₁| |h₂|^{1 + α})^{2 H}` for all `x, h ∈ ℝ²`. -/
theorem variance_rectIncrement_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1) (hcrit : (1 + α) * H < 1) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (wtfbf ⟨hα.1, hα.2.le⟩ hH I) h x ω) ^ 2 ∂P ≤
      rectVarianceConst α H *
        (max |h.1| |h.2| ^ (1 - α) * min |h.1| |h.2| ^ (1 + α)) ^ (2 * H) := by
  rw [integral_rectIncrement_sq_eq_norm_sq hI ⟨hα.1, hα.2.le⟩ hH x h]
  rcases le_total |h.2| |h.1| with hle | hle
  · rw [max_min_rpow_eq_of_le (abs_nonneg _) (abs_nonneg _) hle]
    exact integral_kernel_norm_sq_le_ordered hα hH hcrit h
  · rw [integral_kernel_norm_sq_swap, max_comm |h.1| |h.2|, min_comm |h.1| |h.2|,
      max_min_rpow_eq_of_le (abs_nonneg _) (abs_nonneg _) hle]
    exact integral_kernel_norm_sq_le_ordered hα hH hcrit h.swap

/-- Canonical specialization of `variance_rectIncrement_le` on `canonicalWtfbf`. -/
theorem variance_rectIncrement_canonicalWtfbf_le {α H : ℝ} (hα : α ∈ Ico 0 1)
    (hH : H ∈ Ioo 0 1) (hcrit : (1 + α) * H < 1) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (canonicalWtfbf ⟨hα.1, hα.2.le⟩ hH) h x ω) ^ 2 ∂canonicalSpectralLaw ≤
      rectVarianceConst α H *
        (max |h.1| |h.2| ^ (1 - α) * min |h.1| |h.2| ^ (1 + α)) ^ (2 * H) :=
  variance_rectIncrement_le isHermitianSpectralGaussianIntegral_canonical hα hH hcrit x h

/-- Existential form of the repaired rectangular increment variance bound for `α ∈ [0, 1)`,
`H ∈ (0, 1)`, and `(1 + α) * H < 1`. -/
theorem exists_variance_rectIncrement_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1) (hcrit : (1 + α) * H < 1) :
    PropVarianceRectBound ⟨hα.1, hα.2.le⟩ hH I P :=
  ⟨rectVarianceConst α H, rectVarianceConst_pos hα hH hcrit,
    variance_rectIncrement_le hI hα hH hcrit⟩

end RepairedVarianceBound

/-! ### 4. Counterexamples in excluded regimes and sharp characterization -/

section CounterexamplesAndIff

private lemma kernel_norm_sq_one_eps_lb {α H ε M a : ℝ} (hε : 0 < ε) (_hM : 0 < M)
    (ha : 0 ≤ a) {ξ : ℝ × ℝ} (hξ1 : ξ.1 ∈ Icc (1 : ℝ) 2) (hξ2_pos : 0 < ξ.2)
    (ha_le : a ≤ ξ.2) (hεξ : ε * ξ.2 ≤ 1) (hphi_ub : phi α H ξ ^ 2 ≤ M) :
    ((2 * (1 - Real.cos 1)) * (4 / Real.pi ^ 2) * ε ^ 2 * a ^ 2) / M ≤
      ‖kernel α H (1, ε) ξ‖ ^ 2 := by
  have hphi_pos : 0 < phi α H ξ ^ 2 := pow_pos (phi_pos α H (by linarith [hξ1.1]) hξ2_pos.ne') 2
  have hnum1 : 2 * (1 - Real.cos 1) ≤
      ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (ξ.1 : ℂ)) - 1‖ ^ 2 := by
    rw [show Complex.I * ((1 : ℝ) : ℂ) * (ξ.1 : ℂ) = Complex.I * (ξ.1 : ℂ) by push_cast; ring]
    exact norm_exp_I_mul_sub_one_sq_ge_of_Icc_one_two hξ1
  have hnum2 : 4 / Real.pi ^ 2 * ε ^ 2 * a ^ 2 ≤
      ‖Complex.exp (Complex.I * (ε : ℂ) * (ξ.2 : ℂ)) - 1‖ ^ 2 := by
    have hεξ_abs : |ε * ξ.2| ≤ Real.pi := by
      rw [abs_of_pos (mul_pos hε hξ2_pos)]; linarith [Real.two_le_pi]
    have hsq : ε ^ 2 * a ^ 2 ≤ (ε * ξ.2) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hε.le ha)
        (mul_le_mul_of_nonneg_left ha_le hε.le) 2
    rw [show Complex.I * (ε : ℂ) * (ξ.2 : ℂ) = Complex.I * ((ε * ξ.2 : ℝ) : ℂ) by push_cast; ring]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (norm_exp_I_mul_sub_one_sq_ge_sq_of_abs_le_pi hεξ_abs) |>.trans_eq' (by ring)
  have hnum_lb : (2 * (1 - Real.cos 1)) * (4 / Real.pi ^ 2) * ε ^ 2 * a ^ 2 ≤
      ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (ξ.1 : ℂ)) - 1‖ ^ 2 *
        ‖Complex.exp (Complex.I * (ε : ℂ) * (ξ.2 : ℂ)) - 1‖ ^ 2 := by
    have := mul_le_mul hnum1 hnum2 (by positivity) (sq_nonneg _); linarith
  rw [kernel_norm_sq_eq]
  exact (div_le_div_of_nonneg_left (by positivity [two_mul_one_sub_cos_one_pos]) hphi_pos
    hphi_ub).trans (div_le_div_of_nonneg_right hnum_lb hphi_pos.le)

/-- Counterexample in the regime `α = 1` (for any `H ∈ (0, 1)`): taking `x = 0` and
`h = (2 π (N + 1), 1)` keeps the right-hand side constant while the spectral integral grows like
`∑_{k < N} (k + 1)⁻¹ → +∞`. -/
theorem not_propVarianceRectBound_of_alpha_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (hα1 : α = 1) :
    ¬ PropVarianceRectBound hα hH I P := by
  subst hα1; rintro ⟨c₁, _hc₁_pos, hbound⟩
  let K₁ : ℝ := (2 * (1 - Real.cos 1)) / 2 ^ (4 * H + 1)
  have hK₁_pos : 0 < K₁ :=
    div_pos two_mul_one_sub_cos_one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (c₁ / K₁))).exists
  let R : ℝ := 2 * Real.pi * ((N : ℝ) + 1)
  have hR_pos : 0 < R := by positivity [Real.pi_pos]
  have hR_ge_one : 1 ≤ R := by
    have := Real.two_le_pi; have : (1 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_pos N
    dsimp only [R]; nlinarith
  have hle_c₁ : ∫ ξ : ℝ × ℝ, ‖kernel 1 H (R, 1) ξ‖ ^ 2 ≤ c₁ := by
    have hb := hbound (0, 0) (R, 1)
    rw [integral_rectIncrement_sq_eq_norm_sq hI hα hH (0, 0) (R, 1)] at hb
    rwa [show c₁ * (max |R| |(1 : ℝ)| ^ (1 - (1 : ℝ)) *
        min |R| |(1 : ℝ)| ^ (1 + (1 : ℝ))) ^ (2 * H) = c₁ by
      rw [abs_of_pos hR_pos, abs_one, max_eq_left hR_ge_one, min_eq_right hR_ge_one]
      norm_num] at hb
  let A : ℕ → Set (ℝ × ℝ) := fun k ↦ Icc ((2 * Real.pi * (k : ℝ) + Real.pi / 2) / R)
    ((2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) / R) ×ˢ Icc (1 : ℝ) 2
  have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) := by
    intro k₁ k₂ hne; wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]; intro ξ hξ1 hξ2
    have hk : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [(le_div_iff₀ hR_pos).mp hξ1.1.2, (div_le_iff₀ hR_pos).mp hξ2.1.1, Real.pi_pos]
  have hA_vol : ∀ k : ℕ, volume.real (A k) = Real.pi / R := fun k ↦ by
    dsimp only [A]
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, show (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) / R -
        (2 * Real.pi * (k : ℝ) + Real.pi / 2) / R = Real.pi / R by ring,
      show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one, mul_one,
      ENNReal.toReal_ofReal (div_pos Real.pi_pos hR_pos).le]
  have hA_lb : ∀ k ∈ Finset.range N, ∀ ξ ∈ A k,
      (R / (Real.pi * ((k : ℝ) + 1))) * K₁ ≤ ‖kernel 1 H (R, 1) ξ‖ ^ 2 := by
    intro k hk ξ hξ
    have hk_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    have hξ1_pos : 0 < ξ.1 := lt_of_lt_of_le (div_pos (by positivity [Real.pi_pos]) hR_pos) hξ.1.1
    have hξ1_ub : ξ.1 ≤ (2 * Real.pi * ((k : ℝ) + 1)) / R :=
      hξ.1.2.trans (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hR_pos.le)
    have hξ1_le_one : ξ.1 ≤ 1 :=
      hξ1_ub.trans ((div_le_one hR_pos).mpr (by dsimp only [R]; nlinarith [Real.pi_pos]))
    have hξ2_pos : 0 < ξ.2 := by linarith [hξ.2.1]
    have hphi_eq : phi 1 H ξ ^ 2 = ξ.1 * ξ.2 ^ (4 * H + 1) := by
      rw [phi_sq_of_pos_le hξ1_pos.le hξ2_pos.le (hξ1_le_one.trans hξ.2.1),
        hurstMinus_one, hurstPlus_one, mul_zero, zero_add, Real.rpow_one]; congr 2; ring
    have hphi_pos : 0 < phi 1 H ξ ^ 2 := by
      rw [hphi_eq]; exact mul_pos hξ1_pos (Real.rpow_pos_of_pos hξ2_pos _)
    have hphi_ub : phi 1 H ξ ^ 2 ≤ ((2 * Real.pi * ((k : ℝ) + 1)) / R) * 2 ^ (4 * H + 1) := by
      rw [hphi_eq]; exact mul_le_mul hξ1_ub (Real.rpow_le_rpow hξ2_pos.le hξ.2.2
        (by linarith [hH.1])) (Real.rpow_nonneg hξ2_pos.le _) (by positivity [Real.pi_pos])
    have hnum_lb : 2 * (2 * (1 - Real.cos 1)) ≤
        ‖Complex.exp (Complex.I * (R : ℂ) * (ξ.1 : ℂ)) - 1‖ ^ 2 *
          ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (ξ.2 : ℂ)) - 1‖ ^ 2 := by
      refine mul_le_mul ?_ ?_ two_mul_one_sub_cos_one_pos.le (sq_nonneg _)
      · rw [show Complex.I * (R : ℂ) * (ξ.1 : ℂ) = Complex.I * ((R * ξ.1 : ℝ) : ℂ) by
          push_cast; ring]
        exact norm_exp_I_mul_sub_one_sq_ge_two_of_Icc
          ⟨(div_le_iff₀' hR_pos).mp hξ.1.1, (le_div_iff₀' hR_pos).mp hξ.1.2⟩
      · rw [show Complex.I * ((1 : ℝ) : ℂ) * (ξ.2 : ℂ) = Complex.I * (ξ.2 : ℂ) by push_cast; ring]
        exact norm_exp_I_mul_sub_one_sq_ge_of_Icc_one_two hξ.2
    rw [kernel_norm_sq_eq, show (R / (Real.pi * ((k : ℝ) + 1))) * K₁ =
        (2 * (2 * (1 - Real.cos 1))) / (((2 * Real.pi * ((k : ℝ) + 1)) / R) * 2 ^ (4 * H + 1)) by
        dsimp only [K₁]; field_simp [Real.pi_ne_zero, hR_pos.ne', hk1_pos.ne']]
    calc
      (2 * (2 * (1 - Real.cos 1))) / (((2 * Real.pi * ((k : ℝ) + 1)) / R) * 2 ^ (4 * H + 1))
        ≤ (2 * (2 * (1 - Real.cos 1))) / phi 1 H ξ ^ 2 := div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) two_mul_one_sub_cos_one_pos.le) hphi_pos hphi_ub
      _ ≤ _ := div_le_div_of_nonneg_right hnum_lb hphi_pos.le
  have hsum_lb := sum_setIntegral_le_integral (integrable_kernel_norm_sq hα hH (R, 1))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ measurableSet_Icc.prod measurableSet_Icc) hA_disj
    (fun k _ ↦ (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) hA_lb
  have hsum_eq : ∑ k ∈ Finset.range N, ((R / (Real.pi * ((k : ℝ) + 1))) * K₁) * volume.real (A k) =
      K₁ * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA_vol k]; field_simp [Real.pi_ne_zero, hR_pos.ne', (by positivity : (0 : ℝ) < k + 1).ne']
  have hstrict : c₁ < K₁ * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
    simpa [mul_div_cancel₀ _ hK₁_pos.ne'] using mul_lt_mul_of_pos_left hN hK₁_pos
  linarith

/-- Counterexample in the supercritical regime `1 < (1 + α) * H` (for `α ∈ [0, 1]` and
`H ∈ (0, 1)`): taking `x = 0` and `h = (1, ε)` with `ε → 0⁺` shows the spectral integral is
bounded below by `K₂ * ε²` on `[1, 2]²`, contradicting `≤ c₁ * ε^{2 (1 + α) H}`. -/
theorem not_propVarianceRectBound_of_one_lt_hurstPlus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (hcrit : 1 < (1 + α) * H) :
    ¬ PropVarianceRectBound hα hH I P := by
  rintro ⟨c₁, hc₁_pos, hbound⟩
  let K₂ : ℝ := ((2 * (1 - Real.cos 1)) * (4 / Real.pi ^ 2)) / 2 ^ (4 * H + 2)
  have hK₂_pos : 0 < K₂ := div_pos (mul_pos two_mul_one_sub_cos_one_pos
    (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))) (Real.rpow_pos_of_pos (by norm_num) _)
  let p : ℝ := 2 * ((1 + α) * H - 1)
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let ε : ℝ := min (1 / 2) ((K₂ / (2 * c₁)) ^ (1 / p))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hK₂_pos (by linarith)) _)
  have hε_le_one : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hK₂_le : K₂ * ε ^ 2 ≤ ∫ η : ℝ × ℝ, ‖kernel α H (1, ε) η‖ ^ 2 :=
    integral_unit_box_le (integrable_kernel_norm_sq hα hH (1, ε)) (fun _ ↦ sq_nonneg _)
      fun ξ hξ ↦ le_trans (le_of_eq (by dsimp only [K₂]; ring)) (kernel_norm_sq_one_eps_lb hε_pos
        (Real.rpow_pos_of_pos (by norm_num) _) zero_le_one hξ.1 (by linarith [hξ.2.1]) hξ.2.1
        (by nlinarith [hξ.2.2, min_le_left (1 / 2 : ℝ) ((K₂ / (2 * c₁)) ^ (1 / p))])
        (phi_sq_le_two_pow hα hH hξ.1 hξ.2))
  have hb := hbound (0, 0) (1, ε)
  rw [integral_rectIncrement_sq_eq_norm_sq hI hα hH (0, 0) (1, ε),
    show (max |(1 : ℝ)| |ε| ^ (1 - α) * min |(1 : ℝ)| |ε| ^ (1 + α)) ^ (2 * H) =
      ε ^ (2 * (1 + α) * H) by
      rw [abs_one, abs_of_pos hε_pos, max_eq_left hε_le_one, min_eq_right hε_le_one,
        Real.one_rpow, one_mul, ← Real.rpow_mul hε_pos.le]; congr 1; ring] at hb
  have hε_split : ε ^ (2 * (1 + α) * H) = ε ^ 2 * ε ^ p := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε_pos]; congr 1; dsimp only [p]; ring
  have hK₂_le_p : K₂ ≤ c₁ * ε ^ p := le_of_mul_le_mul_right (by
    calc K₂ * ε ^ 2 ≤ c₁ * ε ^ (2 * (1 + α) * H) := hK₂_le.trans hb
      _ = (c₁ * ε ^ p) * ε ^ 2 := by rw [hε_split]; ring) (sq_pos_of_pos hε_pos)
  have hpow_le : ε ^ p ≤ K₂ / (2 * c₁) := by
    have h1 := Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp_pos.le
    rwa [← Real.rpow_mul (div_pos hK₂_pos (by linarith)).le, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one] at h1
  have hcontra : c₁ * ε ^ p ≤ K₂ / 2 :=
    (mul_le_mul_of_nonneg_left hpow_le hc₁_pos.le).trans_eq (by field_simp [hc₁_pos.ne'])
  linarith

/-- Counterexample in the critical boundary regime `(1 + α) * H = 1` (for `α ∈ [0, 1]` and
`H ∈ (0, 1)`): taking `x = 0` and `h = (1, 2^{-(N+1)})` and integrating over `N` disjoint dyadic
shells `[1, 2] × [2^{k+1}, 2^{k+2})` yields `N * δ * ε² ≤ c₁ * ε²`, contradicting large `N`. -/
theorem not_propVarianceRectBound_of_hurstPlus_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (hcrit : (1 + α) * H = 1) :
    ¬ PropVarianceRectBound hα hH I P := by
  rintro ⟨c₁, _hc₁_pos, hbound⟩
  let δ : ℝ := ((2 * (1 - Real.cos 1)) * (4 / Real.pi ^ 2)) / (2 ^ (2 * hurstMinus α H + 1) * 8)
  have hδ_pos : 0 < δ := div_pos (mul_pos two_mul_one_sub_cos_one_pos
    (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (c₁ / δ)
  let ε : ℝ := 1 / (2 : ℝ) ^ (N + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  let J : ℕ → Set (ℝ × ℝ) := fun k ↦ Icc (1 : ℝ) 2 ×ˢ Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))
  have hJ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (J k₁) (J k₂) := by
    intro k₁ k₂ hne; wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]; intro ξ hξ1 hξ2
    have hpow : (2 : ℝ) ^ (k₁ + 2) ≤ (2 : ℝ) ^ (k₂ + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt))
    linarith [hξ1.2.2, hξ2.2.1]
  have hJ_vol : ∀ k : ℕ, volume.real (J k) = (2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [J]
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Ico, show (2 : ℝ) - 1 = 1 by ring,
      show (2 : ℝ) ^ (k + 2) - (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring,
      ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hJ_fin : ∀ k ∈ Finset.range N, volume (J k) ≠ ⊤ := fun k _ ↦
    (lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hJ_lb : ∀ k ∈ Finset.range N, ∀ ξ ∈ J k,
      (δ * ε ^ 2) / (2 : ℝ) ^ (k + 1) ≤ ‖kernel α H (1, ε) ξ‖ ^ 2 := by
    intro k hk ξ hξ
    have hk_le : k + 2 ≤ N + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hξ1_pos : 0 < ξ.1 := by linarith [hξ.1.1]
    have hξ2_pos : 0 < ξ.2 := lt_of_lt_of_le h2k_pos hξ.2.1
    have h2_le_2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k))
    have hphi_ub : phi α H ξ ^ 2 ≤
        (2 ^ (2 * hurstMinus α H + 1) * 8) * ((2 : ℝ) ^ (k + 1)) ^ 3 := by
      rw [phi_sq_of_pos_le hξ1_pos.le hξ2_pos.le (hξ.1.2.trans (h2_le_2k.trans hξ.2.1)),
        show hurstPlus α H = 1 by rw [hurstPlus_apply, hcrit],
        show 2 * (1 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : ξ.1 ^ (2 * hurstMinus α H + 1) ≤ 2 ^ (2 * hurstMinus α H + 1) :=
        Real.rpow_le_rpow hξ1_pos.le hξ.1.2 (by linarith [hurstMinus_nonneg hα.2 hH.1.le])
      have h2 : ξ.2 ^ 3 ≤ 8 * ((2 : ℝ) ^ (k + 1)) ^ 3 := (pow_le_pow_left₀ hξ2_pos.le hξ.2.2.le 3
        ).trans_eq (by rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring)
      calc
        ξ.1 ^ (2 * hurstMinus α H + 1) * ξ.2 ^ 3
          ≤ 2 ^ (2 * hurstMinus α H + 1) * (8 * ((2 : ℝ) ^ (k + 1)) ^ 3) :=
            mul_le_mul h1 h2 (pow_nonneg hξ2_pos.le 3) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 ^ (2 * hurstMinus α H + 1) * 8) * ((2 : ℝ) ^ (k + 1)) ^ 3 := by ring
    have hεξ_le_one : ε * ξ.2 ≤ 1 := by
      dsimp only [ε]; rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      linarith [hξ.2.2, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le]
    have hid : (δ * ε ^ 2) / (2 : ℝ) ^ (k + 1) =
        ((2 * (1 - Real.cos 1)) * (4 / Real.pi ^ 2) * ε ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2) /
          ((2 ^ (2 * hurstMinus α H + 1) * 8) * ((2 : ℝ) ^ (k + 1)) ^ 3) := by
      dsimp only [δ]; field_simp [h2k_pos.ne']
    exact hid.symm ▸ kernel_norm_sq_one_eps_lb hε_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) (pow_pos h2k_pos 3))
      h2k_pos.le hξ.1 hξ2_pos hξ.2.1 hεξ_le_one hphi_ub
  have hsum_lb := sum_setIntegral_le_integral (integrable_kernel_norm_sq hα hH (1, ε))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ measurableSet_Icc.prod measurableSet_Ico) hJ_disj hJ_fin hJ_lb
  have hsum_eq : ∑ k ∈ Finset.range N, ((δ * ε ^ 2) / (2 : ℝ) ^ (k + 1)) * volume.real (J k) =
      (N : ℝ) * (δ * ε ^ 2) := by
    trans ∑ _k ∈ Finset.range N, (δ * ε ^ 2)
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hJ_vol k, div_mul_cancel₀ _ (by positivity)]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hb := hbound (0, 0) (1, ε)
  rw [integral_rectIncrement_sq_eq_norm_sq hI hα hH (0, 0) (1, ε),
    show (max |(1 : ℝ)| |ε| ^ (1 - α) * min |(1 : ℝ)| |ε| ^ (1 + α)) ^ (2 * H) = ε ^ 2 by
      rw [abs_one, abs_of_pos hε_pos, max_eq_left hε_le_one, min_eq_right hε_le_one,
        Real.one_rpow, one_mul, ← Real.rpow_mul hε_pos.le,
        show (1 + α) * (2 * H) = ((2 : ℕ) : ℝ) by norm_num; linarith, Real.rpow_natCast]] at hb
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ_pos).mp hN) (sq_pos_of_pos hε_pos)]

/-- Concrete canonical counterexample at `α = 1, H = 1/2` on `canonicalSpectralIntegral` under
`canonicalSpectralLaw`. -/
theorem not_propVarianceRectBound_canonical_alpha_one :
    ¬ PropVarianceRectBound (α := 1) (H := 1 / 2) ⟨by norm_num, le_rfl⟩
      ⟨by norm_num, by norm_num⟩ canonicalSpectralIntegral canonicalSpectralLaw :=
  not_propVarianceRectBound_of_alpha_eq_one isHermitianSpectralGaussianIntegral_canonical
    ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ rfl

/-- Concrete canonical counterexample at `α = 1/2, H = 4/5` (`(1 + α) * H = 6/5 > 1`) on
`canonicalSpectralIntegral` under `canonicalSpectralLaw`. -/
theorem not_propVarianceRectBound_canonical_supercritical :
    ¬ PropVarianceRectBound (α := 1 / 2) (H := 4 / 5) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ canonicalSpectralIntegral canonicalSpectralLaw :=
  not_propVarianceRectBound_of_one_lt_hurstPlus isHermitianSpectralGaussianIntegral_canonical
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Concrete canonical counterexample at `α = 1/2, H = 2/3` (`(1 + α) * H = 1`) on
`canonicalSpectralIntegral` under `canonicalSpectralLaw`. -/
theorem not_propVarianceRectBound_canonical_critical :
    ¬ PropVarianceRectBound (α := 1 / 2) (H := 2 / 3) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ canonicalSpectralIntegral canonicalSpectralLaw :=
  not_propVarianceRectBound_of_hurstPlus_eq_one isHermitianSpectralGaussianIntegral_canonical
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- **Sharp characterization of the rectangular increment variance bound**: for any Hermitian
spectral Gaussian integral `I` under `P`, `α ∈ [0, 1]`, and `H ∈ (0, 1)`, the bound
`PropVarianceRectBound` holds if and only if `α < 1` and `(1 + α) * H < 1`. -/
theorem exists_variance_rectIncrement_bound_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    PropVarianceRectBound hα hH I P ↔ α < 1 ∧ (1 + α) * H < 1 := by
  constructor
  · intro hb; by_contra hnot
    rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · exact not_propVarianceRectBound_of_alpha_eq_one hI hα hH rfl hb
    · have hge : 1 ≤ (1 + α) * H := by by_contra hlt; exact hnot ⟨hα_lt, not_le.mp hlt⟩
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact not_propVarianceRectBound_of_hurstPlus_eq_one hI hα hH heq.symm hb
      · exact not_propVarianceRectBound_of_one_lt_hurstPlus hI hα hH hgt hb
  · rintro ⟨hα_lt, hcrit⟩
    exact exists_variance_rectIncrement_le hI ⟨hα.1, hα_lt⟩ hH hcrit

/-- Unconditional canonical specialization of the sharp characterization on
`canonicalSpectralIntegral` under `canonicalSpectralLaw`. -/
theorem exists_variance_rectIncrement_bound_canonical_iff {α H : ℝ}
    (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    PropVarianceRectBound hα hH canonicalSpectralIntegral canonicalSpectralLaw ↔
      α < 1 ∧ (1 + α) * H < 1 :=
  exists_variance_rectIncrement_bound_iff isHermitianSpectralGaussianIntegral_canonical hα hH

end CounterexamplesAndIff

/-! ### 5. Universal variance bound in the supercritical regime -/

section SuperCriticalBound

/-- Dominating integrand `min(η₁², 4) * η₂² / φ_{α,H}(η)²` governing the supercritical regime
`α ∈ [0, 1)`, `H ∈ (0, 1)`, and `1 < (1 + α) * H`. -/
def superCriticalDominator (α H : ℝ) (η : ℝ × ℝ) : ℝ :=
  (min (η.1 ^ 2) 4 * η.2 ^ 2) / phi α H η ^ 2

/-- Definitional unfolding of `superCriticalDominator`. -/
theorem superCriticalDominator_def :
    superCriticalDominator = fun α H η ↦ (min (η.1 ^ 2) 4 * η.2 ^ 2) / phi α H η ^ 2 := rfl

/-- Evaluation formula for `superCriticalDominator`. -/
@[simp, grind =]
theorem superCriticalDominator_apply (α H : ℝ) (η : ℝ × ℝ) :
    superCriticalDominator α H η = (min (η.1 ^ 2) 4 * η.2 ^ 2) / phi α H η ^ 2 := rfl

/-- Nonnegativity of `superCriticalDominator` everywhere on `ℝ × ℝ`. -/
theorem superCriticalDominator_nonneg (α H : ℝ) (η : ℝ × ℝ) :
    0 ≤ superCriticalDominator α H η :=
  div_nonneg (mul_nonneg (le_min (sq_nonneg _) (by norm_num)) (sq_nonneg _)) (sq_nonneg _)

private lemma measurable_superCriticalDominator (α H : ℝ) :
    Measurable (superCriticalDominator α H) := by
  have hphi : Measurable (phi α H) := by
    rw [show phi α H = fun ξ : ℝ × ℝ ↦
        min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
          max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2) by ext ξ; exact phi_apply α H ξ]
    have h1 : Measurable fun ξ : ℝ × ℝ ↦ |ξ.1| :=
      continuous_abs.measurable.comp continuous_fst.measurable
    have h2 : Measurable fun ξ : ℝ × ℝ ↦ |ξ.2| :=
      continuous_abs.measurable.comp continuous_snd.measurable
    exact ((h1.min h2).pow_const _).mul ((h1.max h2).pow_const _)
  exact (((continuous_fst.measurable.pow_const 2).min measurable_const).mul
    (continuous_snd.measurable.pow_const 2)).div (hphi.pow_const 2)

private lemma sq_mul_sq_div_rpow {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u ^ 2 * v ^ 2) / (u ^ (2 * a + 1) * v ^ (2 * b + 1)) = u ^ (1 - 2 * a) * v ^ (1 - 2 * b) := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_natCast v 2, ← div_mul_div_comm,
    ← Real.rpow_sub hu, ← Real.rpow_sub hv]; congr 2 <;> ring

private lemma four_mul_sq_div_rpow {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (4 * v ^ 2) / (u ^ (2 * a + 1) * v ^ (2 * b + 1)) =
      4 * (u ^ (-(2 * a + 1)) * v ^ (1 - 2 * b)) := by
  have hv1 : v ^ (2 : ℝ) / v ^ (2 * b + 1) = v ^ (1 - 2 * b) := by
    rw [← Real.rpow_sub hv]; congr 1; ring
  rw [← Real.rpow_two v, Real.rpow_neg hu.le, ← hv1]; field_simp [(Real.rpow_pos_of_pos hu _).ne']

private lemma rpow_pair_shift_le {u v a b s : ℝ} (hu : 0 < u) (huv : u ≤ v) (hs : 0 ≤ s) :
    u ^ a * v ^ b ≤ u ^ (a - s) * v ^ (b + s) := by
  have hshift : 1 ≤ u ^ (-s) * v ^ s := by
    rw [Real.rpow_neg hu.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hu _)]
    exact Real.rpow_le_rpow hu.le huv hs
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h1 := mul_le_mul_of_nonneg_left hshift
    (mul_nonneg (Real.rpow_nonneg hu.le a) (Real.rpow_nonneg hv.le b))
  rw [mul_one, mul_mul_mul_comm, ← Real.rpow_add hu, ← Real.rpow_add hv] at h1
  simpa [sub_eq_add_neg] using h1

private lemma integrableOn_superCriticalDominator_pos {α H : ℝ} (hα : α ∈ Ico 0 1)
    (hH : H ∈ Ioo 0 1) (hcrit : 1 < (1 + α) * H) :
    IntegrableOn (superCriticalDominator α H) (Ioi 0 ×ˢ Ioi 0) := by
  have hmeas : AEStronglyMeasurable (superCriticalDominator α H) volume :=
    (measurable_superCriticalDominator α H).aestronglyMeasurable
  have hm_pos : 0 < hurstMinus α H := mul_pos (sub_pos.mpr hα.2) hH.1
  have hm_lt : hurstMinus α H < 1 := hurstMinus_lt_one ⟨hα.1, hα.2.le⟩ hH
  have hp_gt : 1 < hurstPlus α H := by rw [hurstPlus_apply]; exact hcrit
  have _hhalf_lt_H : 1 / 2 < H := by nlinarith [hα.2, hH.1, hcrit]
  have _hsum : hurstMinus α H + hurstPlus α H = 2 * H := by
    rw [add_comm]; exact hurstPlus_add_hurstMinus α H
  rw [show (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = ((Ioc 0 1 ×ˢ Ioc 0 1) ∪ (Ioc 0 1 ×ˢ Ioi 1)) ∪
    ((Ioi 1 ×ˢ Ioc 0 1) ∪ (Ioi 1 ×ˢ Ioi 1)) by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, Set.union_prod, Set.prod_union, Set.prod_union]]
  refine IntegrableOn.union (IntegrableOn.union ?_ ?_) (IntegrableOn.union ?_ ?_)
  · let s₁ : ℝ := (max 0 (2 * hurstPlus α H - 2) + (2 - 2 * hurstMinus α H)) / 2
    have hab₁ : max 0 (2 * hurstPlus α H - 2) < 2 - 2 * hurstMinus α H :=
      max_lt (by linarith) (by linarith [hH.2])
    have hs₁_nn : 0 ≤ s₁ := by
      have : 0 ≤ max 0 (2 * hurstPlus α H - 2) := le_max_left _ _; dsimp only [s₁]; linarith
    have hs₁_gt : 2 * hurstPlus α H - 2 < s₁ := by
      have : 2 * hurstPlus α H - 2 ≤ max 0 (2 * hurstPlus α H - 2) := le_max_right _ _
      dsimp only [s₁]; linarith
    have hs₁_lt : s₁ < 2 - 2 * hurstMinus α H := by dsimp only [s₁]; linarith
    let g₁ : ℝ × ℝ → ℝ := fun η ↦
      η.1 ^ (1 - 2 * hurstMinus α H - s₁) * η.2 ^ (1 - 2 * hurstPlus α H + s₁)
    have hg₁ : IntegrableOn g₁ (Ioc 0 1 ×ˢ Ioc 0 1) := integrableOn_mul_prod
      (integrableOn_rpow_Ioc_zero_one (by linarith)) (integrableOn_rpow_Ioc_zero_one (by linarith))
    refine (hg₁.add (by rw [IntegrableOn, Measure.volume_eq_prod]; exact hg₁.swap)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with η hη
    have hη1 : 0 < η.1 := hη.1.1; have hη2 : 0 < η.2 := hη.2.1
    have hphi : 0 < phi α H η ^ 2 := pow_pos (phi_pos α H hη1.ne' hη2.ne') 2
    have hnum : superCriticalDominator α H η ≤ (η.1 ^ 2 * η.2 ^ 2) / phi α H η ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        hphi.le
    rw [Real.norm_of_nonneg (superCriticalDominator_nonneg _ _ _)]
    rcases le_total η.1 η.2 with hle | hle
    · refine hnum.trans (le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg (Real.rpow_nonneg hη2.le _) (Real.rpow_nonneg hη1.le _))))
      rw [phi_sq_of_pos_le hη1.le hη2.le hle, sq_mul_sq_div_rpow hη1 hη2]
      exact rpow_pair_shift_le hη1 hle hs₁_nn
    · refine hnum.trans (le_trans ?_ (le_add_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg hη1.le _) (Real.rpow_nonneg hη2.le _))))
      rw [phi_sq_of_pos_ge hη1.le hη2.le hle, mul_comm (η.1 ^ 2), sq_mul_sq_div_rpow hη2 hη1]
      exact rpow_pair_shift_le hη2 hle hs₁_nn
  · refine (integrableOn_mul_prod
      (integrableOn_rpow_Ioc_zero_one (by linarith : -1 < 1 - 2 * hurstMinus α H))
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * hurstPlus α H < -1)
        zero_lt_one)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with η hη
    have hη1 : 0 < η.1 := hη.1.1; have hη2 : 0 < η.2 := zero_lt_one.trans hη.2
    have hphi : 0 < phi α H η ^ 2 := pow_pos (phi_pos α H hη1.ne' hη2.ne') 2
    rw [Real.norm_of_nonneg (superCriticalDominator_nonneg _ _ _)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sq_nonneg _)) hphi.le).trans_eq ?_
    rw [phi_sq_of_pos_le hη1.le hη2.le (hη.1.2.trans hη.2.le), sq_mul_sq_div_rpow hη1 hη2]
  · refine ((integrableOn_mul_prod
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * hurstPlus α H + 1) < -1) zero_lt_one)
      (integrableOn_rpow_Ioc_zero_one (by linarith : -1 < 1 - 2 * hurstMinus α H))).const_mul
      4).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with η hη
    have hη1 : 0 < η.1 := zero_lt_one.trans hη.1; have hη2 : 0 < η.2 := hη.2.1
    have hphi : 0 < phi α H η ^ 2 := pow_pos (phi_pos α H hη1.ne' hη2.ne') 2
    rw [Real.norm_of_nonneg (superCriticalDominator_nonneg _ _ _)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (sq_nonneg _)) hphi.le).trans_eq ?_
    rw [phi_sq_of_pos_ge hη1.le hη2.le (hη.2.2.trans hη.1.le),
      mul_comm (η.2 ^ (2 * hurstMinus α H + 1)), four_mul_sq_div_rpow hη1 hη2]
  · let s₂ : ℝ := ((2 - 2 * hurstMinus α H) + 2 * hurstPlus α H) / 2
    have hs₂_gt : 2 - 2 * hurstMinus α H < s₂ := by dsimp only [s₂]; linarith
    have hs₂_lt : s₂ < 2 * hurstPlus α H := by dsimp only [s₂]; linarith
    have hs₂_nn : 0 ≤ s₂ := by linarith
    let h₁ : ℝ × ℝ → ℝ := fun η ↦
      4 * (η.1 ^ (-(2 * hurstMinus α H + 1)) * η.2 ^ (1 - 2 * hurstPlus α H))
    let h₂ : ℝ × ℝ → ℝ := fun η ↦
      4 * (η.1 ^ (-(2 * hurstPlus α H + 1) + s₂) * η.2 ^ (1 - 2 * hurstMinus α H - s₂))
    have hh₁ : IntegrableOn h₁ (Ioi 1 ×ˢ Ioi 1) := (integrableOn_mul_prod
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * hurstMinus α H + 1) < -1) zero_lt_one)
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * hurstPlus α H < -1)
        zero_lt_one)).const_mul 4
    have hh₂ : IntegrableOn h₂ (Ioi 1 ×ˢ Ioi 1) := (integrableOn_mul_prod
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * hurstPlus α H + 1) + s₂ < -1) zero_lt_one)
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * hurstMinus α H - s₂ < -1)
        zero_lt_one)).const_mul 4
    refine (hh₁.add hh₂).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with η hη
    have hη1 : 0 < η.1 := zero_lt_one.trans hη.1; have hη2 : 0 < η.2 := zero_lt_one.trans hη.2
    have hphi : 0 < phi α H η ^ 2 := pow_pos (phi_pos α H hη1.ne' hη2.ne') 2
    have hnum : superCriticalDominator α H η ≤ (4 * η.2 ^ 2) / phi α H η ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        hphi.le
    rw [Real.norm_of_nonneg (superCriticalDominator_nonneg _ _ _)]
    rcases le_total η.1 η.2 with hle | hle
    · refine hnum.trans ?_; rw [phi_sq_of_pos_le hη1.le hη2.le hle, four_mul_sq_div_rpow hη1 hη2]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg hη1.le _) (Real.rpow_nonneg hη2.le _)))
    · have hs := rpow_pair_shift_le (a := 1 - 2 * hurstMinus α H)
        (b := -(2 * hurstPlus α H + 1)) hη2 hle hs₂_nn
      rw [mul_comm (η.2 ^ (1 - 2 * hurstMinus α H - s₂))] at hs
      refine hnum.trans (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg hη1.le _) (Real.rpow_nonneg hη2.le _)))))
      rw [phi_sq_of_pos_ge hη1.le hη2.le hle, mul_comm (η.2 ^ (2 * hurstMinus α H + 1)),
        four_mul_sq_div_rpow hη1 hη2, mul_comm (η.1 ^ _)]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Global `L¹` integrability of `superCriticalDominator α H` on `ℝ × ℝ` when `α ∈ [0, 1)`,
`H ∈ (0, 1)`, and `1 < (1 + α) * H`. -/
theorem integrable_superCriticalDominator {α H : ℝ} (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1)
    (hcrit : 1 < (1 + α) * H) :
    Integrable (superCriticalDominator α H) (volume : Measure (ℝ × ℝ)) := by
  refine (integrable_abs_of_integrableOn_pos
    (integrableOn_superCriticalDominator_pos hα hH hcrit)).congr (.of_forall fun η ↦ ?_)
  dsimp only; rw [superCriticalDominator_apply, superCriticalDominator_apply, sq_abs, sq_abs,
    phi_apply, phi_apply, abs_abs, abs_abs]

/-- Explicit finite positive constant `∫_{ℝ²} superCriticalDominator α H η dη` in the
supercritical variance bound for `α ∈ [0, 1)`, `H ∈ (0, 1)`, and `1 < (1 + α) * H`. -/
def superCriticalVarianceConst (α H : ℝ) : ℝ :=
  ∫ η : ℝ × ℝ, superCriticalDominator α H η

/-- Definitional unfolding of `superCriticalVarianceConst`. -/
theorem superCriticalVarianceConst_def :
    superCriticalVarianceConst = fun α H ↦ ∫ η : ℝ × ℝ, superCriticalDominator α H η := rfl

/-- Evaluation formula for `superCriticalVarianceConst`. -/
@[simp, grind =]
theorem superCriticalVarianceConst_apply (α H : ℝ) :
    superCriticalVarianceConst α H = ∫ η : ℝ × ℝ, superCriticalDominator α H η := rfl

/-- Strict positivity of `superCriticalVarianceConst α H` when `α ∈ [0, 1)`, `H ∈ (0, 1)`, and
`1 < (1 + α) * H`. -/
theorem superCriticalVarianceConst_pos {α H : ℝ} (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1)
    (hcrit : 1 < (1 + α) * H) : 0 < superCriticalVarianceConst α H := by
  let c₀ : ℝ := 1 / 2 ^ (4 * H + 2)
  have hc₀_pos : 0 < c₀ := div_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  rw [superCriticalVarianceConst_apply]
  refine lt_of_lt_of_le hc₀_pos (integral_unit_box_le
    (integrable_superCriticalDominator hα hH hcrit) (superCriticalDominator_nonneg α H)
    fun η hη ↦ ?_)
  have hphi : 0 < phi α H η ^ 2 :=
    pow_pos (phi_pos α H (by linarith [hη.1.1]) (by linarith [hη.2.1])) 2
  calc
    c₀ ≤ 1 / phi α H η ^ 2 := div_le_div_of_nonneg_left zero_le_one hphi
        (phi_sq_le_two_pow ⟨hα.1, hα.2.le⟩ hH hη.1 hη.2)
    _ ≤ _ := div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le
        (le_min (by nlinarith [hη.1.1]) (by norm_num)) (by nlinarith [hη.2.1])) hphi.le

private lemma kernel_norm_sq_integral_scale {α H : ℝ} {a : ℝ} (ha : 0 < a) (y : ℝ × ℝ) :
    ∫ ξ : ℝ × ℝ, ‖kernel α H (a • y) ξ‖ ^ 2 = a ^ (4 * H) * ∫ η : ℝ × ℝ, ‖kernel α H y η‖ ^ 2 := by
  have heq : (fun ξ : ℝ × ℝ ↦ ‖kernel α H (a • y) ξ‖ ^ 2) =
      fun ξ : ℝ × ℝ ↦ a ^ (4 * H + 2) * ‖kernel α H y (a * ξ.1, a * ξ.2)‖ ^ 2 := by
    ext ξ; rw [kernel_smul_left α H ha y ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ha _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le,
      show (2 * H + 1) * ((2 : ℕ) : ℝ) = 4 * H + 2 by norm_num; ring]; rfl
  rw [heq, integral_const_mul,
    integral_comp_mul_prod ha.ne' ha.ne' (fun η : ℝ × ℝ ↦ ‖kernel α H y η‖ ^ 2),
    abs_of_pos ha, ← mul_assoc]
  congr 1; rw [show (a * a)⁻¹ = a ^ (-((2 : ℕ) : ℝ)) by
    rw [← sq, ← Real.rpow_natCast a 2, ← Real.rpow_neg ha.le], ← Real.rpow_add ha]
  congr 1; norm_num

private lemma kernel_norm_sq_le_ordered_unit {α H : ℝ} (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1)
    (hcrit : 1 < (1 + α) * H) {h : ℝ × ℝ} (hh1 : h.1 ≠ 0) :
    ∫ ξ : ℝ × ℝ, ‖kernel α H h ξ‖ ^ 2 ≤
      superCriticalVarianceConst α H * (|h.1| ^ (4 * H - 2) * |h.2| ^ 2) := by
  let a : ℝ := |h.1|; have ha : 0 < a := abs_pos.mpr hh1
  let r : ℝ := |h.2| / a; let y : ℝ × ℝ := (h.1 / a, h.2 / a)
  have hy_smul : a • y = h := by ext <;> simp [y, mul_div_cancel₀ _ ha.ne']
  have hy1_abs : |y.1| = 1 := by dsimp only [y, a]; rw [abs_div, abs_abs, div_self ha.ne']
  have hy2_abs : |y.2| = r := by dsimp only [y, r, a]; rw [abs_div, abs_abs]
  have hker_eq : (fun η : ℝ × ℝ ↦ ‖kernel α H y η‖ ^ 2) =
      fun η : ℝ × ℝ ↦ ‖kernel α H (1, r) η‖ ^ 2 := by
    ext η; rw [kernel_norm_sq_eq, kernel_norm_sq_eq]; congr 1; congr 1
    · rw [← norm_exp_I_mul_abs_eq y.1 η.1, hy1_abs, Complex.ofReal_one]
    · rw [← norm_exp_I_mul_abs_eq y.2 η.2, hy2_abs]
  have hdom : ∀ η : ℝ × ℝ, ‖kernel α H (1, r) η‖ ^ 2 ≤ r ^ 2 * superCriticalDominator α H η := by
    intro η
    have hb1 : ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (η.1 : ℂ)) - 1‖ ^ 2 ≤ min (η.1 ^ 2) 4 := by
      rw [show Complex.I * ((1 : ℝ) : ℂ) * (η.1 : ℂ) = Complex.I * (η.1 : ℂ) by push_cast; ring]
      exact le_min (norm_exp_I_mul_sub_one_sq_le_sq η.1) (norm_exp_I_mul_sub_one_sq_le_four η.1)
    have hb2 : ‖Complex.exp (Complex.I * (r : ℂ) * (η.2 : ℂ)) - 1‖ ^ 2 ≤ r ^ 2 * η.2 ^ 2 := by
      rw [show Complex.I * (r : ℂ) * (η.2 : ℂ) = Complex.I * ((r * η.2 : ℝ) : ℂ) by push_cast; ring]
      exact (norm_exp_I_mul_sub_one_sq_le_sq (r * η.2)).trans_eq (mul_pow r η.2 2)
    rw [kernel_norm_sq_eq, superCriticalDominator_apply, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by
      have := mul_le_mul hb1 hb2 (sq_nonneg _) (le_min (sq_nonneg _) (by norm_num)); linarith)
      (sq_nonneg _)
  have hunit_le : ∫ η : ℝ × ℝ, ‖kernel α H y η‖ ^ 2 ≤ r ^ 2 * superCriticalVarianceConst α H := by
    rw [hker_eq]; refine (integral_mono (integrable_kernel_norm_sq ⟨hα.1, hα.2.le⟩ hH (1, r))
      ((integrable_superCriticalDominator hα hH hcrit).const_mul (r ^ 2)) hdom).trans_eq ?_
    rw [integral_const_mul, superCriticalVarianceConst_apply]
  have har : a ^ (4 * H) * r ^ 2 = a ^ (4 * H - 2) * |h.2| ^ 2 := by
    dsimp only [r]; rw [div_pow, ← Real.rpow_natCast a 2,
      show (4 : ℝ) * H - 2 = 4 * H - ((2 : ℕ) : ℝ) by norm_num, Real.rpow_sub ha,
      Real.rpow_natCast]; ring
  calc
    ∫ ξ : ℝ × ℝ, ‖kernel α H h ξ‖ ^ 2 = ∫ ξ : ℝ × ℝ, ‖kernel α H (a • y) ξ‖ ^ 2 := by rw [hy_smul]
    _ = a ^ (4 * H) * ∫ η : ℝ × ℝ, ‖kernel α H y η‖ ^ 2 := kernel_norm_sq_integral_scale ha y
    _ ≤ a ^ (4 * H) * (r ^ 2 * superCriticalVarianceConst α H) :=
        mul_le_mul_of_nonneg_left hunit_le (Real.rpow_nonneg ha.le _)
    _ = superCriticalVarianceConst α H * (a ^ (4 * H - 2) * |h.2| ^ 2) := by
        rw [← mul_assoc, har, mul_comm _ (superCriticalVarianceConst α H)]

/-- **Universal variance bound in the supercritical regime**: when `α ∈ [0, 1)`, `H ∈ (0, 1)`, and
`1 < (1 + α) * H`, the rectangular increment variance is bounded by `superCriticalVarianceConst α H`
times `max |h₁| |h₂|^{4 H - 2} * min |h₁| |h₂|²` for all `x, h ∈ ℝ²`. -/
theorem variance_rectIncrement_superCritical_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1) (hcrit : 1 < (1 + α) * H) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (wtfbf ⟨hα.1, hα.2.le⟩ hH I) h x ω) ^ 2 ∂P ≤
      superCriticalVarianceConst α H * (max |h.1| |h.2| ^ (4 * H - 2) * min |h.1| |h.2| ^ 2) := by
  rw [integral_rectIncrement_sq_eq_norm_sq hI ⟨hα.1, hα.2.le⟩ hH x h]
  by_cases hh1 : h.1 = 0
  · simp [hh1]
  by_cases hh2 : h.2 = 0
  · simp [hh2]
  rcases le_total |h.2| |h.1| with hle | hle
  · rw [max_eq_left hle, min_eq_right hle]; exact kernel_norm_sq_le_ordered_unit hα hH hcrit hh1
  · rw [integral_kernel_norm_sq_swap, max_eq_right hle, min_eq_left hle]
    exact kernel_norm_sq_le_ordered_unit hα hH hcrit hh2

/-- Canonical specialization of `variance_rectIncrement_superCritical_le` on `canonicalWtfbf`. -/
theorem variance_rectIncrement_canonicalWtfbf_superCritical_le {α H : ℝ} (hα : α ∈ Ico 0 1)
    (hH : H ∈ Ioo 0 1) (hcrit : 1 < (1 + α) * H) (x h : ℝ × ℝ) :
    ∫ ω, (rectIncrement (canonicalWtfbf ⟨hα.1, hα.2.le⟩ hH) h x ω) ^ 2 ∂canonicalSpectralLaw ≤
      superCriticalVarianceConst α H * (max |h.1| |h.2| ^ (4 * H - 2) * min |h.1| |h.2| ^ 2) :=
  variance_rectIncrement_superCritical_le isHermitianSpectralGaussianIntegral_canonical
    hα hH hcrit x h

/-- Existential form of the universal variance bound in the supercritical regime `α ∈ [0, 1)`,
`H ∈ (0, 1)`, and `1 < (1 + α) * H`. -/
theorem exists_variance_rectIncrement_superCritical_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P) {α H : ℝ}
    (hα : α ∈ Ico 0 1) (hH : H ∈ Ioo 0 1) (hcrit : 1 < (1 + α) * H) :
    ∃ c₁ > 0, ∀ x h : ℝ × ℝ,
      ∫ ω, (rectIncrement (wtfbf ⟨hα.1, hα.2.le⟩ hH I) h x ω) ^ 2 ∂P ≤
        c₁ * (max |h.1| |h.2| ^ (4 * H - 2) * min |h.1| |h.2| ^ 2) :=
  ⟨superCriticalVarianceConst α H, superCriticalVarianceConst_pos hα hH hcrit,
    variance_rectIncrement_superCritical_le hI hα hH hcrit⟩

end SuperCriticalBound

end Papers.arxiv_2406_03313

end

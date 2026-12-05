module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17563.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2409_17563.BlaschkeCondition
import Papers.arxiv_2409_17563.LuxemburgKorevaar
import Papers.arxiv_2409_17563.MeasureConvolution
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Müntz–Zalik Completeness Characterization for Polynomial–Gaussian Translates

This module proves the Müntz-type completeness characterization for discrete translates of
products of nonzero polynomials with centered Gaussians on compact real intervals, extending
Zalik's theorem from pure Gaussians to arbitrary polynomial-Gaussian products in both `C(I)` and
`L^p(I)` (`1 ≤ p < ∞`).

1. **Sufficiency (`¬ Summable (1 / |λ|) ⟹ Complete`)**: splitting `{x ∈ Λ | x ≠ 0}` into positive
   and negative subsets, introducing the entire Gaussian-modified measure transform `F`, combining
   compact-interval exponential-polynomial growth bounds on the open right half-plane with the
   Cayley biholomorphism and Blaschke uniqueness principle, and concluding vanishing of any
   annihilating complex Borel measure via non-mean-periodicity of `polyGaussian`.
2. **Necessity (`Summable (1 / |λ|) ⟹ Incomplete` on `[α, β]` with `α < β`)**: constructing a
   multiplicity-repeated imaginary-axis zero sequence from `Λ`, applying the Luxemburg–Korevaar
   theorem to obtain a nonzero smooth function supported in `[α, β]`, differentiating its
   Fourier–Laplace transform under the integral sign to annihilate all shifts of `polyGaussian` on
   `L^p([α, β])`, and deducing incompleteness in `L^p([α, β])` and `C([α, β], ℂ)`.
3. **Equivalence theorems, arithmetic progressions, and concrete benchmarks**: both sequence-indexed
   and set-indexed characterizations in `C([α, β], ℂ)` and `L^p([α, β])`, reciprocal divergence and
   completeness along arbitrary non-degenerate arithmetic progressions `aℤ + b` (`a ≠ 0`), and
   explicit completeness vs. incompleteness benchmarks for `n + 1` and `(n + 1)^2` on `[0, 1]`.

## Main declarations

- `TranslateCompleteness.isCompleteInContinuous_polyGaussian_of_not_summable` and
  `TranslateCompleteness.isCompleteInLp_polyGaussian_of_not_summable`: sufficiency of reciprocal
  divergence for completeness of `polyGaussian q c` translates in `C(Set.Icc α β, ℂ)` and `L^p`.
- `TranslateCompleteness.not_isCompleteInLp_polyGaussian_of_summable` and
  `TranslateCompleteness.not_isCompleteInContinuous_polyGaussian_of_summable`: necessity of
  reciprocal divergence on non-degenerate intervals `α < β`.
- `TranslateCompleteness.polyGaussian_completeness_continuous_set_iff` and
  `TranslateCompleteness.polyGaussian_completeness_lp_set_iff`: set-indexed completeness
  characterizations in `C(Set.Icc α β, ℂ)` and `L^p`.
- `TranslateCompleteness.polyGaussian_completeness_continuous_iff` and
  `TranslateCompleteness.polyGaussian_completeness_lp_iff`: sequence-indexed completeness
  characterizations for injective real sequences `Λ : ℕ → ℝ`.
- `TranslateCompleteness.not_summable_inv_abs_arithProg`,
  `TranslateCompleteness.isCompleteInContinuous_polyGaussian_arithProg`, and
  `TranslateCompleteness.isCompleteInLp_polyGaussian_arithProg`: reciprocal divergence and
  completeness along non-degenerate arithmetic progressions `arithProg a b`.
- `TranslateCompleteness.isCompleteInContinuous_polyGaussian_nat_add_one`,
  `TranslateCompleteness.isCompleteInLp_polyGaussian_nat_add_one`,
  `TranslateCompleteness.not_isCompleteInContinuous_polyGaussian_nat_add_one_sq`, and
  `TranslateCompleteness.not_isCompleteInLp_polyGaussian_nat_add_one_sq`: concrete completeness and
  incompleteness benchmarks on `[0, 1]`.

## Source correspondence

- `main.tex` (`arXiv:2409.17563v1`):
  - Section 1, `\label{thm:1}` (lines 102–111):
    `TranslateCompleteness.polyGaussian_completeness_continuous_iff`,
    `TranslateCompleteness.polyGaussian_completeness_lp_iff`,
    `TranslateCompleteness.polyGaussian_completeness_continuous_set_iff`,
    `TranslateCompleteness.polyGaussian_completeness_lp_set_iff`.
  - Section 2, Step 1 of proof of `\label{thm:1}` (lines 176–221):
    `TranslateCompleteness.isCompleteInContinuous_polyGaussian_of_not_summable`,
    `TranslateCompleteness.isCompleteInLp_polyGaussian_of_not_summable`.
  - Section 2, Step 2 of proof of `\label{thm:1}` (lines 222–266):
    `TranslateCompleteness.not_isCompleteInLp_polyGaussian_of_summable`,
    `TranslateCompleteness.not_isCompleteInContinuous_polyGaussian_of_summable`.

## Formalization notes

- In `\label{thm:1}`, the compact interval $I = [\alpha, \beta]$ is implicitly assumed to be
  non-degenerate ($\alpha < \beta$): on a singleton interval $\{\alpha\}$, $L^p(\{\alpha\})$ is
  trivial and a single shift $\lambda_1$ with $q(\alpha - \lambda_1) \neq 0$ already spans
  $C(\{\alpha\}, \mathbb{C}) \cong \mathbb{C}$. Necessity and the equivalence therefore assume
  `α < β`, while sufficiency holds for all `α β : ℝ`.
- In Step 2 of the proof of `\label{thm:1}`, line 227 writes $\Gamma \subseteq \mathbb{R}$ for the
  auxiliary sequence $\Gamma \subseteq i\mathbb{R} \subseteq \mathbb{C}$, and lines 246–247 write
  $t^j$ and $(-i)^{-j} (d^j / dz^j G)(2icz)$ in the inner binomial sum in place of $t^k$ and
  $(-i)^{-k} (d^k / dz^k G)(2icz)$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Polynomial Topology

namespace TranslateCompleteness

/-! ### 1. Summability splitting and uniqueness for exponential-polynomial entire functions -/

private lemma summable_nonzero_of_pos_neg {Λ : Set ℝ}
    (hpos : Summable (fun x : {x : ℝ // x ∈ Λ ∧ 0 < x} ↦ 1 / x.1))
    (hneg : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x < 0} ↦ 1 / (-x.1))) :
    Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|) := by
  let T := {x : ℝ // x ∈ Λ ∧ x ≠ 0}
  let f₁ : T → ℝ := fun x ↦ if 0 < x.1 then 1 / |x.1| else 0
  let f₂ : T → ℝ := fun x ↦ if x.1 < 0 then 1 / |x.1| else 0
  let ι₁ : {x : ℝ // x ∈ Λ ∧ 0 < x} → T := fun y ↦ ⟨y.1, y.2.1, y.2.2.ne'⟩
  let ι₂ : {x : ℝ // x ∈ Λ ∧ x < 0} → T := fun y ↦ ⟨y.1, y.2.1, y.2.2.ne⟩
  have hι₁ : Injective ι₁ := fun a b h ↦ Subtype.ext (congrArg (Subtype.val : T → ℝ) h)
  have hι₂ : Injective ι₂ := fun a b h ↦ Subtype.ext (congrArg (Subtype.val : T → ℝ) h)
  have hf₁_sum : Summable f₁ := by
    refine (hι₁.summable_iff ?_).mp (hpos.congr fun y ↦ ?_)
    · intro x hx
      have hnot : ¬ 0 < x.1 := fun hgt ↦ hx ⟨⟨x.1, x.2.1, hgt⟩, rfl⟩
      simp [f₁, hnot]
    · simp [f₁, ι₁, y.2.2, abs_of_pos y.2.2]
  have hf₂_sum : Summable f₂ := by
    refine (hι₂.summable_iff ?_).mp (hneg.congr fun y ↦ ?_)
    · intro x hx
      have hnot : ¬ x.1 < 0 := fun hlt ↦ hx ⟨⟨x.1, x.2.1, hlt⟩, rfl⟩
      simp [f₂, hnot]
    · simp [f₂, ι₂, y.2.2, abs_of_neg y.2.2]
  refine (hf₁_sum.add hf₂_sum).congr fun x ↦ ?_
  rcases lt_trichotomy x.1 0 with hlt | heq | hgt
  · have hn : ¬ 0 < x.1 := not_lt.mpr hlt.le
    simp [f₁, f₂, hlt, hn]
  · exact absurd heq x.2.2
  · have hn : ¬ x.1 < 0 := not_lt.mpr hgt.le
    simp [f₁, f₂, hgt, hn]

private lemma not_summable_pos_or_neg_image {Λ : Set ℝ}
    (hdiv : ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ 0 < x} ↦ 1 / x.1) ∨
      ¬ Summable (fun y : {y : ℝ // y ∈ (fun x : ℝ ↦ -x) '' {x ∈ Λ | x < 0}} ↦ 1 / y.1) := by
  by_contra! hboth
  rcases hboth with ⟨hpos, hneg_img⟩
  have hneg : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x < 0} ↦ 1 / (-x.1)) := by
    let g : {x : ℝ // x ∈ Λ ∧ x < 0} →
        {y : ℝ // y ∈ (fun x : ℝ ↦ -x) '' {x ∈ Λ | x < 0}} :=
      fun x ↦ ⟨-x.1, x.1, x.2, rfl⟩
    have hg_inj : Injective g := fun a b hab ↦
      Subtype.ext (neg_injective (congrArg Subtype.val hab))
    simpa only [Function.comp_def, g] using hneg_img.comp_injective hg_inj
  exact hdiv (summable_nonzero_of_pos_neg hpos hneg)

private lemma not_summable_inter_Ioi_one_of_finite_Ioc {S : Set ℝ}
    (hS_pos : ∀ x ∈ S, 0 < x) (hfin : (S ∩ Set.Ioc 0 1).Finite)
    (hdiv : ¬ Summable (fun x : S ↦ 1 / x.1)) :
    ¬ Summable (fun x : ↑(S ∩ Set.Ioi 1) ↦ 1 / x.1) := by
  intro hsum_gt
  let f₁ : S → ℝ := fun x ↦ if x.1 ≤ 1 then 1 / x.1 else 0
  let f₂ : S → ℝ := fun x ↦ if 1 < x.1 then 1 / x.1 else 0
  have hf₁_fin : (support f₁).Finite := by
    let proj : S → ℝ := Subtype.val
    refine hfin.preimage Subtype.val_injective.injOn |>.subset fun x hx ↦ ?_
    have hle : x.1 ≤ 1 := by
      by_contra hgt
      exact hx (by simp [f₁, hgt])
    exact ⟨x.2, hS_pos x.1 x.2, hle⟩
  classical
  have hf₁_sum : Summable f₁ :=
    summable_of_ne_finset_zero (s := hf₁_fin.toFinset) fun x hx ↦
      notMem_support.mp fun hm ↦ hx (hf₁_fin.mem_toFinset.mpr hm)
  let ι₂ : ↑(S ∩ Set.Ioi 1) → S := fun y ↦ ⟨y.1, y.2.1⟩
  have hι₂_inj : Injective ι₂ := fun a b h ↦ Subtype.ext (congrArg (Subtype.val : S → ℝ) h)
  have hf₂_sum : Summable f₂ := by
    refine (hι₂_inj.summable_iff ?_).mp (hsum_gt.congr fun y ↦ ?_)
    · intro x hx
      have hnot : ¬ 1 < x.1 := fun hgt ↦ hx ⟨⟨x.1, x.2, hgt⟩, rfl⟩
      simp [f₂, hnot]
    · have hy : 1 < y.1 := y.2.2
      simp [f₂, ι₂, hy]
  refine hdiv ((hf₁_sum.add hf₂_sum).congr fun x ↦ ?_)
  by_cases hle : x.1 ≤ 1
  · have hnot : ¬ 1 < x.1 := not_lt.mpr hle
    simp [f₁, f₂, hle, hnot]
  · have hgt : 1 < x.1 := lt_of_not_ge hle
    simp [f₁, f₂, hle, hgt]

private lemma add_one_ne_zero_of_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    z + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [mem_rightHalfPlane_iff.mp hz]

private lemma one_le_norm_add_one_of_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    1 ≤ ‖z + 1‖ := by
  have hz_re : 0 < z.re := mem_rightHalfPlane_iff.mp hz
  have hre : 1 ≤ (z + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  exact hre.trans (Complex.re_le_norm (z + 1))

private lemma eq_zero_of_entire_rightHalfPlane_bound_of_not_summable
    {E : ℂ → ℂ} (hE : Differentiable ℂ E) {d : ℕ} {M C : ℝ}
    (hbound : ∀ z ∈ rightHalfPlane, ‖E z‖ ≤ C * Real.exp (M * z.re) * ‖z + 1‖ ^ (d + 1))
    {S : Set ℝ} (hS_pos : ∀ x ∈ S, 0 < x) (hS_zero : ∀ x ∈ S, E (x : ℂ) = 0)
    (hS_div : ¬ Summable (fun x : S ↦ 1 / x.1)) :
    ∀ z : ℂ, E z = 0 := by
  have hE_anal : AnalyticOnNhd ℂ E Set.univ :=
    hE.differentiableOn.analyticOnNhd isOpen_univ
  by_cases hinf : (S ∩ Set.Ioc 0 1).Infinite
  · let Z₀ : Set ℂ := Complex.ofReal '' (S ∩ Set.Ioc 0 1)
    let K₀ : Set ℂ := Complex.ofReal '' Set.Icc 0 1
    have hZ₀_inf : Z₀.Infinite := hinf.image Complex.ofReal_injective.injOn
    have hK₀_comp : IsCompact K₀ := isCompact_Icc.image Complex.continuous_ofReal
    have hZ₀_sub : Z₀ ⊆ K₀ :=
      Set.image_mono (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self)
    obtain ⟨z₀, -, hz₀_acc⟩ := hZ₀_inf.exists_accPt_of_subset_isCompact hK₀_comp hZ₀_sub
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, E z = 0 := by
      refine (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun z hz ↦ ?_
      rcases hz with ⟨x, hx, rfl⟩
      exact hS_zero x hx.1
    exact fun z ↦ hE_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ z₀) hfreq (Set.mem_univ z)
  · have hfin : (S ∩ Set.Ioc 0 1).Finite := Set.not_infinite.mp hinf
    have hS'_div := not_summable_inter_Ioi_one_of_finite_Ioc hS_pos hfin hS_div
    let S' : Set ℝ := S ∩ Set.Ioi 1
    let G : ℂ → ℂ := fun z ↦ Complex.exp (-(M : ℂ) * z) / (z + 1) ^ (d + 1) * E z
    let G_disk : ℂ → ℂ := fun w ↦ G (cayleyPhiInv w)
    have hexp_diff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-(M : ℂ) * z)) rightHalfPlane :=
      fun z _ ↦ ((differentiableAt_id.const_mul (-(M : ℂ))).cexp).differentiableWithinAt
    have hG_diff : DifferentiableOn ℂ G rightHalfPlane :=
      (hexp_diff.div ((differentiableOn_id.add (differentiableOn_const 1)).pow (d + 1))
        (fun z hz ↦ pow_ne_zero (d + 1) (add_one_ne_zero_of_rightHalfPlane hz))).mul
        hE.differentiableOn
    have hGd_diff : DifferentiableOn ℂ G_disk (Metric.ball 0 1) :=
      hG_diff.comp differentiableOn_cayleyPhiInv mapsTo_cayleyPhiInv
    have hGd_bdd : ∃ B : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖G_disk w‖ ≤ B := by
      refine ⟨C, fun w hw ↦ ?_⟩
      set z : ℂ := cayleyPhiInv w
      have hz : z ∈ rightHalfPlane := mapsTo_cayleyPhiInv hw
      have hpow_pos : 0 < ‖z + 1‖ ^ (d + 1) :=
        pow_pos (norm_pos_iff.mpr (add_one_ne_zero_of_rightHalfPlane hz)) (d + 1)
      have hexp_norm : ‖Complex.exp (-(M : ℂ) * z)‖ = Real.exp (-M * z.re) := by
        rw [Complex.norm_exp]
        congr 1
        simp
      calc ‖G_disk w‖
          = Real.exp (-M * z.re) / ‖z + 1‖ ^ (d + 1) * ‖E z‖ := by
            dsimp [G_disk, G, z]
            rw [norm_mul, norm_div, hexp_norm, norm_pow]
        _ ≤ Real.exp (-M * z.re) / ‖z + 1‖ ^ (d + 1) *
              (C * Real.exp (M * z.re) * ‖z + 1‖ ^ (d + 1)) := by
            gcongr
            exact hbound z hz
        _ = C * (Real.exp (-M * z.re) * Real.exp (M * z.re)) *
              (‖z + 1‖ ^ (d + 1) / ‖z + 1‖ ^ (d + 1)) := by ring
        _ = C := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, div_self hpow_pos.ne',
              mul_one, mul_one]
    let Z : Set ℂ := (fun x : ℝ ↦ cayleyPhi (x : ℂ)) '' S'
    have hZ_sub : Z ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact mapsTo_cayleyPhi (mem_rightHalfPlane_ofReal_iff.mpr (zero_lt_one.trans hx.2))
    have hZ_zero : ∀ w ∈ Z, G_disk w = 0 := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_rhp : (x : ℂ) ∈ rightHalfPlane :=
        mem_rightHalfPlane_ofReal_iff.mpr (zero_lt_one.trans hx.2)
      dsimp [G_disk, G]
      rw [cayleyPhiInv_cayleyPhi hx_rhp, hS_zero x hx.1, mul_zero]
    have hZ_div : ¬ Summable (fun w : Z ↦ 1 - ‖w.1‖) := by
      intro hZ_sum
      let ι : S' → Z := fun x ↦ ⟨cayleyPhi (x.1 : ℂ), x.1, x.2, rfl⟩
      have hι_inj : Injective ι := by
        intro a b hab
        have ha_rhp : (a.1 : ℂ) ∈ rightHalfPlane :=
          mem_rightHalfPlane_ofReal_iff.mpr (zero_lt_one.trans a.2.2)
        have hb_rhp : (b.1 : ℂ) ∈ rightHalfPlane :=
          mem_rightHalfPlane_ofReal_iff.mpr (zero_lt_one.trans b.2.2)
        have heq : cayleyPhi (a.1 : ℂ) = cayleyPhi (b.1 : ℂ) := congrArg Subtype.val hab
        exact Subtype.ext (Complex.ofReal_injective (injOn_cayleyPhi ha_rhp hb_rhp heq))
      have hpull : Summable (fun x : S' ↦ 1 - ‖cayleyPhi (x.1 : ℂ)‖) := by
        simpa only [Function.comp_def, ι] using hZ_sum.comp_injective hι_inj
      refine hS'_div (Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hpull)
      · have hx0 : 0 < x.1 := zero_lt_one.trans x.2.2
        positivity
      · exact inv_le_one_sub_norm_cayleyPhi x.2.2
    have hGd_zero :=
      eqOn_zero_ball_of_not_summable_one_sub_norm hGd_diff hGd_bdd hZ_sub hZ_zero hZ_div
    have hE_rhp : ∀ z ∈ rightHalfPlane, E z = 0 := by
      intro z hz
      have hGz : G z = 0 := by
        have h0 := hGd_zero (cayleyPhi z) (mapsTo_cayleyPhi hz)
        dsimp [G_disk] at h0
        rwa [cayleyPhiInv_cayleyPhi hz] at h0
      have hfactor_ne : Complex.exp (-(M : ℂ) * z) / (z + 1) ^ (d + 1) ≠ 0 :=
        div_ne_zero (Complex.exp_ne_zero _)
          (pow_ne_zero (d + 1) (add_one_ne_zero_of_rightHalfPlane hz))
      exact (mul_eq_zero.mp hGz).resolve_left hfactor_ne
    have hrhp_open : IsOpen rightHalfPlane := by
      rw [rightHalfPlane_def]
      exact isOpen_lt continuous_const Complex.continuous_re
    have h1_mem : (1 : ℂ) ∈ rightHalfPlane := by simp [mem_rightHalfPlane_iff]
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), E z = 0 :=
      nhdsWithin_le_nhds ((hrhp_open.mem_nhds h1_mem) |> Eventually.mono <| hE_rhp)
    exact fun z ↦ hE_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) hev.frequently (Set.mem_univ z)

/-! ### 2. Entire Gaussian-measure transform and sufficiency -/

private noncomputable def polyGaussianKernel (q : Polynomial ℂ) (c : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  q.eval ((x : ℂ) - z) * Complex.exp (2 * (c : ℂ) * (x : ℂ) * z) * gaussian c x

private noncomputable def polyGaussianKernelDeriv (q : Polynomial ℂ) (c : ℝ) (z : ℂ)
    (x : ℝ) : ℂ :=
  (-q.derivative.eval ((x : ℂ) - z) + q.eval ((x : ℂ) - z) * (2 * (c : ℂ) * (x : ℂ))) *
    Complex.exp (2 * (c : ℂ) * (x : ℂ) * z) * gaussian c x

private noncomputable def polyGaussianMeasureTransform {α β : ℝ} (q : Polynomial ℂ) (c : ℝ)
    (μ : ComplexMeasure (Set.Icc α β)) (z : ℂ) : ℂ :=
  ∫ᵛ t, polyGaussianKernel q c z t.1 ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

private lemma integral_complexMeasure_eq_variation_icc {α β : ℝ}
    (μ : ComplexMeasure (Set.Icc α β)) (g : Set.Icc α β → ℂ) :
    ∫ᵛ t, g t ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ t, g t * VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation := by
  conv_lhs =>
    rw [← VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation
      Measure.AbsolutelyContinuous.rfl]
  exact VectorMeasure.integral_mul_withDensityᵥ (VectorMeasure.integrable_scalarRNDeriv μ _)

private lemma continuous_poly_eval (p : Polynomial ℂ) : Continuous (fun z : ℂ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.eval_add]
    exact hp₁.add hp₂
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

private lemma hasDerivAt_poly_eval (p : Polynomial ℂ) (w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ p.eval u) (p.derivative.eval w) w := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    exact hp₁.add hp₂
  | monomial k a =>
    rcases k with _ | k
    · simp only [Polynomial.eval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero, mul_zero, Polynomial.monomial_zero_right, Polynomial.eval_zero]
      exact hasDerivAt_const w a
    · simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel]
      refine ((hasDerivAt_pow (k + 1) w).const_mul a).congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

private lemma continuous_poly_eval_sub (p : Polynomial ℂ) :
    Continuous (fun pair : ℂ × ℝ ↦ p.eval ((pair.2 : ℂ) - pair.1)) :=
  (continuous_poly_eval p).comp ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_fst)

private lemma hasDerivAt_polyGaussianKernel (q : Polynomial ℂ) (c x : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ polyGaussianKernel q c w x) (polyGaussianKernelDeriv q c z x) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ (x : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (x : ℂ)
  have hq_deriv : HasDerivAt (fun w : ℂ ↦ q.eval ((x : ℂ) - w))
      (-q.derivative.eval ((x : ℂ) - z)) z := by
    refine ((hasDerivAt_poly_eval q ((x : ℂ) - z)).comp z hsub).congr_deriv ?_
    ring
  have hexp_deriv : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * (c : ℂ) * (x : ℂ) * w))
      (Complex.exp (2 * (c : ℂ) * (x : ℂ) * z) * (2 * (c : ℂ) * (x : ℂ))) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (2 * (c : ℂ) * (x : ℂ)) * w)
        (2 * (c : ℂ) * (x : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (c : ℂ) * (x : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  refine ((hq_deriv.mul hexp_deriv).mul_const (gaussian c x)).congr_deriv ?_
  dsimp [polyGaussianKernelDeriv]
  ring

private lemma differentiable_polyGaussianMeasureTransform {α β : ℝ} (q : Polynomial ℂ) (c : ℝ)
    (μ : ComplexMeasure (Set.Icc α β)) :
    Differentiable ℂ (polyGaussianMeasureTransform q c μ) := by
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  have hfun_eq : polyGaussianMeasureTransform q c μ =
      fun z ↦ ∫ t : Set.Icc α β, polyGaussianKernel q c z t.1 * u t ∂ρ :=
    funext fun z ↦ integral_complexMeasure_eq_variation_icc μ _
  rw [hfun_eq]
  intro z₀
  have hK'_cont : Continuous (fun pair : ℂ × ℝ ↦ ‖polyGaussianKernelDeriv q c pair.1 pair.2‖) := by
    refine Continuous.norm ?_
    dsimp [polyGaussianKernelDeriv]
    have h1 := continuous_poly_eval_sub q.derivative
    have h2 := continuous_poly_eval_sub q
    have h3 : Continuous (fun pair : ℂ × ℝ ↦ 2 * (c : ℂ) * (pair.2 : ℂ)) := by fun_prop
    have h4 : Continuous
        (fun pair : ℂ × ℝ ↦ Complex.exp (2 * (c : ℂ) * (pair.2 : ℂ) * pair.1)) := by fun_prop
    have h5 : Continuous (fun pair : ℂ × ℝ ↦ gaussian c pair.2) :=
      (continuous_gaussian c).comp continuous_snd
    exact ((h1.neg.add (h2.mul h3)).mul h4).mul h5
  have hcomp : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc α β) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.bddAbove_image hK'_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hK_cont : ∀ z : ℂ, Continuous (fun t : Set.Icc α β ↦ polyGaussianKernel q c z t.1) := by
    intro z
    dsimp [polyGaussianKernel]
    have hq_z : Continuous (fun t : Set.Icc α β ↦ q.eval ((t.1 : ℂ) - z)) :=
      (continuous_poly_eval q).comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const)
    have hexp_z : Continuous
        (fun t : Set.Icc α β ↦ Complex.exp (2 * (c : ℂ) * (t.1 : ℂ) * z)) := by fun_prop
    exact (hq_z.mul hexp_z).mul ((continuous_gaussian c).comp continuous_subtype_val)
  have hK'_z₀_cont : Continuous (fun t : Set.Icc α β ↦ polyGaussianKernelDeriv q c z₀ t.1) := by
    have hpair : Continuous (fun t : Set.Icc α β ↦ (z₀, t.1)) :=
      continuous_const.prodMk continuous_subtype_val
    dsimp [polyGaussianKernelDeriv]
    have h1 := (continuous_poly_eval_sub q.derivative).comp hpair
    have h2 := (continuous_poly_eval_sub q).comp hpair
    have h3 : Continuous (fun t : Set.Icc α β ↦ 2 * (c : ℂ) * (t.1 : ℂ)) := by fun_prop
    have h4 : Continuous
        (fun t : Set.Icc α β ↦ Complex.exp (2 * (c : ℂ) * (t.1 : ℂ) * z₀)) := by fun_prop
    have h5 : Continuous (fun t : Set.Icc α β ↦ gaussian c t.1) :=
      (continuous_gaussian c).comp continuous_subtype_val
    exact ((h1.neg.add (h2.mul h3)).mul h4).mul h5
  have hu_meas : Measurable u := VectorMeasure.measurable_scalarRNDeriv μ ρ
  obtain ⟨hK_z₀_max, hK_z₀_bdd⟩ :=
    isCompact_Icc.bddAbove_image
      (show Continuous (fun x : ℝ ↦ ‖polyGaussianKernel q c z₀ x‖) from by
        dsimp [polyGaussianKernel]
        have hq0 : Continuous (fun x : ℝ ↦ q.eval ((x : ℂ) - z₀)) :=
          (continuous_poly_eval q).comp (Complex.continuous_ofReal.sub continuous_const)
        exact ((hq0.mul (by fun_prop)).mul (continuous_gaussian c)).norm).continuousOn
  have hF_int : Integrable (fun t : Set.Icc α β ↦ polyGaussianKernel q c z₀ t.1 * u t) ρ := by
    refine (integrable_const (max hK_z₀_max 0)).mono'
      (((hK_cont z₀).measurable.mul hu_meas).aestronglyMeasurable) ?_
    filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t hu1
    rw [norm_mul, hu1, mul_one]
    exact (hK_z₀_bdd ⟨t.1, t.2, rfl⟩).trans (le_max_left _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (s := Metric.ball z₀ 1)
    (F := fun z t ↦ polyGaussianKernel q c z t.1 * u t)
    (F' := fun z t ↦ polyGaussianKernelDeriv q c z t.1 * u t)
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (((hK_cont z).measurable.mul hu_meas).aestronglyMeasurable))
    hF_int ((hK'_z₀_cont.measurable.mul hu_meas).aestronglyMeasurable) ?_
    (integrable_const B) ?_).2.differentiableAt
  · filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t hu1 z hz
    rw [norm_mul, hu1, mul_one]
    have hmem : (z, t.1) ∈ Metric.closedBall z₀ 1 ×ˢ Set.Icc α β :=
      ⟨Metric.ball_subset_closedBall hz, t.2⟩
    exact (hB₀ ⟨(z, t.1), hmem, rfl⟩).trans (le_max_left _ _)
  · exact Eventually.of_forall fun t z _ ↦ (hasDerivAt_polyGaussianKernel q c t.1 z).mul_const (u t)

private lemma norm_poly_eval_le (q : Polynomial ℂ) (w : ℂ) :
    ‖q.eval w‖ ≤
      (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * max 1 ‖w‖ ^ q.natDegree := by
  rw [q.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc ‖w‖ ^ i
      ≤ max 1 ‖w‖ ^ i := pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) i
    _ ≤ max 1 ‖w‖ ^ q.natDegree := pow_le_pow_right₀ (le_max_left 1 ‖w‖) hi_le

private lemma norm_polyGaussianMeasureTransform_le {α β : ℝ} (q : Polynomial ℂ) {c : ℝ}
    (hc : 0 < c) (μ : ComplexMeasure (Set.Icc α β)) :
    ∃ C M : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖polyGaussianMeasureTransform q c μ z‖ ≤
        C * Real.exp (M * |z.re|) * (1 + ‖z‖) ^ q.natDegree := by
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  let R : ℝ := max |α| |β|
  let C_q : ℝ := ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖
  let C₀ : ℝ := C_q * (R + 1) ^ q.natDegree
  let M : ℝ := 2 * c * R
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg α) (le_max_left _ _)
  have hCq_nn : 0 ≤ C_q := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨ρ.real Set.univ * C₀, M, by positivity, fun z ↦ ?_⟩
  rw [polyGaussianMeasureTransform, integral_complexMeasure_eq_variation_icc]
  let Bz : ℝ := C₀ * Real.exp (M * |z.re|) * (1 + ‖z‖) ^ q.natDegree
  have hBz_nn : 0 ≤ Bz := by positivity
  have hpt : ∀ᵐ t ∂ρ, ‖polyGaussianKernel q c z t.1 * u t‖ ≤ Bz := by
    filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t hu1
    have ht_abs : |t.1| ≤ R := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hα : -R ≤ α := neg_le.mp ((le_abs_self (-α)).trans
          (by simpa only [abs_neg] using le_max_left |α| |β|))
        exact hα.trans t.2.1
      · exact t.2.2.trans ((le_abs_self β).trans (le_max_right |α| |β|))
    have hw_le : max 1 ‖(t.1 : ℂ) - z‖ ≤ (R + 1) * (1 + ‖z‖) := by
      refine max_le ?_ ?_
      · nlinarith [norm_nonneg z]
      · calc ‖(t.1 : ℂ) - z‖
            ≤ ‖(t.1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ = |t.1| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ R + ‖z‖ := by linarith
          _ ≤ (R + 1) * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    have hq_le : ‖q.eval ((t.1 : ℂ) - z)‖ ≤ C₀ * (1 + ‖z‖) ^ q.natDegree := by
      calc ‖q.eval ((t.1 : ℂ) - z)‖
          ≤ C_q * max 1 ‖(t.1 : ℂ) - z‖ ^ q.natDegree := norm_poly_eval_le q _
        _ ≤ C_q * ((R + 1) * (1 + ‖z‖)) ^ q.natDegree := by gcongr
        _ = C₀ * (1 + ‖z‖) ^ q.natDegree := by
            dsimp [C₀]
            rw [mul_pow, mul_assoc]
    have hexp_le : ‖Complex.exp (2 * (c : ℂ) * (t.1 : ℂ) * z)‖ ≤ Real.exp (M * |z.re|) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (2 * (c : ℂ) * (t.1 : ℂ) * z).re = 2 * c * t.1 * z.re := by
        have hcast : 2 * (c : ℂ) * (t.1 : ℂ) = ((2 * c * t.1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      calc 2 * c * t.1 * z.re
          ≤ |2 * c * t.1 * z.re| := le_abs_self _
        _ = 2 * c * |t.1| * |z.re| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
        _ ≤ 2 * c * R * |z.re| := by gcongr
        _ = M * |z.re| := rfl
    have hgauss_le : ‖gaussian c t.1‖ ≤ 1 := by
      rw [norm_gaussian]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t.1])
    dsimp [polyGaussianKernel, Bz]
    rw [norm_mul, norm_mul, norm_mul, hu1, mul_one]
    calc ‖q.eval ((t.1 : ℂ) - z)‖ * ‖Complex.exp (2 * (c : ℂ) * (t.1 : ℂ) * z)‖ * ‖gaussian c t.1‖
        ≤ (C₀ * (1 + ‖z‖) ^ q.natDegree) * Real.exp (M * |z.re|) * 1 :=
          mul_le_mul (mul_le_mul hq_le hexp_le (norm_nonneg _) (by positivity))
            hgauss_le (norm_nonneg _) (by positivity)
      _ = C₀ * Real.exp (M * |z.re|) * (1 + ‖z‖) ^ q.natDegree := by ring
  have hK_meas : AEStronglyMeasurable
      (fun t : Set.Icc α β ↦ polyGaussianKernel q c z t.1 * u t) ρ := by
    have hKz_cont : Continuous (fun t : Set.Icc α β ↦ polyGaussianKernel q c z t.1) := by
      dsimp [polyGaussianKernel]
      have hq_z : Continuous (fun t : Set.Icc α β ↦ q.eval ((t.1 : ℂ) - z)) :=
        (continuous_poly_eval q).comp
          ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const)
      exact (hq_z.mul (by fun_prop)).mul ((continuous_gaussian c).comp continuous_subtype_val)
    exact (hKz_cont.measurable.mul
      (VectorMeasure.measurable_scalarRNDeriv μ ρ)).aestronglyMeasurable
  have hint_norm : Integrable
      (fun t : Set.Icc α β ↦ ‖polyGaussianKernel q c z t.1 * u t‖) ρ :=
    ((integrable_const Bz).mono' hK_meas hpt).norm
  calc ‖∫ t : Set.Icc α β, polyGaussianKernel q c z t.1 * u t ∂ρ‖
      ≤ ∫ t : Set.Icc α β, ‖polyGaussianKernel q c z t.1 * u t‖ ∂ρ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t : Set.Icc α β, Bz ∂ρ := integral_mono_ae hint_norm (integrable_const Bz) hpt
    _ = ρ.real Set.univ * Bz := by rw [integral_const, smul_eq_mul]
    _ = ρ.real Set.univ * C₀ * Real.exp (M * |z.re|) * (1 + ‖z‖) ^ q.natDegree := by
        dsimp [Bz]
        ring

private lemma rightHalfPlane_bound_of_global_bound {F : ℂ → ℂ} {d : ℕ} {C M : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (M * |z.re|) * (1 + ‖z‖) ^ d)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ z ∈ rightHalfPlane,
      ‖F ((s : ℂ) * z)‖ ≤ (C * 3 ^ d) * Real.exp (M * z.re) * ‖z + 1‖ ^ (d + 1) := by
  intro z hz
  have hz_re : 0 < z.re := mem_rightHalfPlane_iff.mp hz
  have h1_le : 1 ≤ ‖z + 1‖ := one_le_norm_add_one_of_rightHalfPlane hz
  have hs_norm : ‖(s : ℂ)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have habs_re : |((s : ℂ) * z).re| = z.re := by
    rcases hs with rfl | rfl
    · simp [abs_of_pos hz_re]
    · simp [abs_of_pos hz_re]
  have hnorm_sz : 1 + ‖(s : ℂ) * z‖ ≤ 3 * ‖z + 1‖ := by
    rw [norm_mul, hs_norm, one_mul]
    have hz_le : ‖z‖ ≤ ‖z + 1‖ + 1 := by
      simpa only [add_sub_cancel_right, norm_one] using norm_sub_le (z + 1) (1 : ℂ)
    linarith
  have hpow : (1 + ‖(s : ℂ) * z‖) ^ d ≤ 3 ^ d * ‖z + 1‖ ^ (d + 1) := by
    calc (1 + ‖(s : ℂ) * z‖) ^ d
        ≤ (3 * ‖z + 1‖) ^ d := pow_le_pow_left₀ (by positivity) hnorm_sz d
      _ = 3 ^ d * ‖z + 1‖ ^ d := mul_pow 3 ‖z + 1‖ d
      _ ≤ 3 ^ d * ‖z + 1‖ ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1_le (Nat.le_succ d)) (by positivity)
  calc ‖F ((s : ℂ) * z)‖
      ≤ C * Real.exp (M * |((s : ℂ) * z).re|) * (1 + ‖(s : ℂ) * z‖) ^ d := hF ((s : ℂ) * z)
    _ = C * Real.exp (M * z.re) * (1 + ‖(s : ℂ) * z‖) ^ d := by rw [habs_re]
    _ ≤ C * Real.exp (M * z.re) * (3 ^ d * ‖z + 1‖ ^ (d + 1)) := by gcongr
    _ = (C * 3 ^ d) * Real.exp (M * z.re) * ‖z + 1‖ ^ (d + 1) := by ring

private lemma integral_polyGaussian_sub_eq_gaussian_mul_transform {α β : ℝ} (q : Polynomial ℂ)
    (c : ℝ) (μ : ComplexMeasure (Set.Icc α β)) (s : ℝ) :
    ∫ᵛ t, polyGaussian q c (t.1 - s) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      gaussian c s * polyGaussianMeasureTransform q c μ (s : ℂ) := by
  rw [integral_complexMeasure_eq_variation_icc, polyGaussianMeasureTransform,
    integral_complexMeasure_eq_variation_icc, ← MeasureTheory.integral_const_mul]
  congr 1 with t
  rw [polyGaussian_apply, Complex.ofReal_sub, gaussian_sub]
  dsimp [polyGaussianKernel]
  ring

/-- **Sufficiency in `C(Set.Icc α β, ℂ)`**: if `q` is a nonzero polynomial, `c > 0`, and the
reciprocal series `∑_{x ∈ Λ, x ≠ 0} 1 / |x|` diverges, then the `Λ`-translates of
`polyGaussian q c` are complete in `C(Set.Icc α β, ℂ)`. -/
theorem isCompleteInContinuous_polyGaussian_of_not_summable {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) (α β : ℝ) {Λ : Set ℝ}
    (hdiv : ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c) Λ := by
  rw [isCompleteInContinuous_iff, topologicalClosure_eq_top_iff_forall_complexMeasure]
  intro μ hμ
  let F : ℂ → ℂ := polyGaussianMeasureTransform q c μ
  have hF_diff : Differentiable ℂ F := differentiable_polyGaussianMeasureTransform q c μ
  obtain ⟨C, M, hC, hF_global⟩ := norm_polyGaussianMeasureTransform_le q hc μ
  have hF_zero_on_Λ : ∀ s ∈ Λ, F (s : ℂ) = 0 := by
    intro s hs
    let gs : C(Set.Icc α β, ℂ) :=
      restrictContinuousMap α β (Continuous.translate (continuous_polyGaussian q c) s)
    have hgs_mem : gs ∈ Submodule.span ℂ
        (translateContinuousSet α β (polyGaussian q c) (continuous_polyGaussian q c) Λ) :=
      Submodule.subset_span (mem_translateContinuousSet_iff.mpr ⟨s, hs, rfl⟩)
    have hvan : ∫ᵛ t, polyGaussian q c (t.1 - s) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
      simpa only [gs, restrictContinuousMap_apply, translate_apply] using hμ gs hgs_mem
    rw [integral_polyGaussian_sub_eq_gaussian_mul_transform] at hvan
    have hg_ne : gaussian c s ≠ 0 := by
      rw [gaussian_apply]
      exact Complex.exp_ne_zero _
    exact (mul_eq_zero.mp hvan).resolve_left hg_ne
  have hF_all_zero : ∀ z : ℂ, F z = 0 := by
    rcases not_summable_pos_or_neg_image hdiv with hpos_div | hneg_div
    · exact eq_zero_of_entire_rightHalfPlane_bound_of_not_summable hF_diff
        (fun z hz ↦ by
          simpa using rightHalfPlane_bound_of_global_bound hC hF_global (Or.inl rfl) z hz)
        (S := {x ∈ Λ | 0 < x}) (fun x hx ↦ hx.2) (fun x hx ↦ hF_zero_on_Λ x hx.1) hpos_div
    · let E : ℂ → ℂ := fun z ↦ F (-z)
      have hE_diff : Differentiable ℂ E := hF_diff.comp differentiable_neg
      have hE_zero : ∀ z : ℂ, E z = 0 :=
        eq_zero_of_entire_rightHalfPlane_bound_of_not_summable hE_diff
          (fun z hz ↦ by
            simpa [E] using rightHalfPlane_bound_of_global_bound hC hF_global (Or.inr rfl) z hz)
          (S := (fun x : ℝ ↦ -x) '' {x ∈ Λ | x < 0})
          (by rintro _ ⟨x, hx, rfl⟩; linarith [hx.2])
          (by rintro _ ⟨x, hx, rfl⟩; simp [E, hF_zero_on_Λ x hx.1])
          hneg_div
      intro z
      simpa [E] using hE_zero (-z)
  let f_rev : ℝ → ℂ := fun y ↦ polyGaussian q c (-y)
  have hf_rev_eq : f_rev = polyGaussian (q.comp (-Polynomial.X)) c := by
    ext y
    simp [f_rev, polyGaussian_apply, gaussian_apply]
  have hf_rev_cont : Continuous f_rev := (continuous_polyGaussian q c).comp continuous_neg
  have hf_rev_int : Integrable f_rev volume :=
    hf_rev_eq ▸ integrable_polyGaussian hc (q.comp (-Polynomial.X))
  have hf_rev_ne : f_rev ≠ 0 := by
    intro h0
    apply polyGaussian_ne_zero hq c
    ext y
    simpa [f_rev] using congr_fun h0 (-y)
  have hconv : ∀ x : ℝ, complexMeasureConv f_rev (pushforwardIccMeasure μ) x = 0 := by
    intro x
    rw [complexMeasureConv_pushforwardIccMeasure]
    have hneg_sub : (fun t : Set.Icc α β ↦ f_rev (x - t.1)) =
        fun t : Set.Icc α β ↦ polyGaussian q c (t.1 - x) := by
      ext t
      dsimp [f_rev]
      rw [neg_sub]
    rw [hneg_sub, integral_polyGaussian_sub_eq_gaussian_mul_transform]
    change gaussian c x * F (x : ℂ) = 0
    rw [hF_all_zero (x : ℂ), mul_zero]
  exact (pushforwardIccMeasure_eq_zero_iff μ).mp
    (eq_zero_of_complexMeasureConv_eq_zero hf_rev_cont hf_rev_int hf_rev_ne
      (isCompact_support_variation_pushforwardIccMeasure μ) hconv)

/-- **Sufficiency in `L^p(Set.Icc α β)`**: for `1 ≤ p < ∞`, if `q` is a nonzero polynomial,
`c > 0`, and `∑_{x ∈ Λ, x ≠ 0} 1 / |x|` diverges, then the `Λ`-translates of `polyGaussian q c`
are complete in `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
theorem isCompleteInLp_polyGaussian_of_not_summable {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {Λ : Set ℝ}
    (hdiv : ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) Λ :=
  (isCompleteInContinuous_polyGaussian_of_not_summable hq hc α β hdiv).isCompleteInLp p hp

/-! ### 3. Auxiliary zero sequence, Luxemburg–Korevaar annihilator, and necessity -/

private lemma exists_multiplicity_zero_seq {c : ℝ} (hc : c ≠ 0) (m : ℕ) {Λ : Set ℝ}
    (hsum : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    ∃ Γ : ℕ → ℂ, {n : ℕ | Γ n = 0}.Finite ∧
      Summable (fun n : {n : ℕ // Γ n ≠ 0} ↦ 1 / ‖Γ n.1‖) ∧
      ∀ x ∈ Λ, (m : ENat) ≤ {n : ℕ | Γ n = 2 * Complex.I * (c : ℂ) * (x : ℂ)}.encard := by
  classical
  let S_nz := {x : ℝ // x ∈ Λ ∧ x ≠ 0}
  have hsupp_univ : support (fun x : S_nz ↦ 1 / |x.1|) = Set.univ := by
    ext x
    simp [x.2.2]
  have hcount_Snz : Countable S_nz :=
    Set.countable_univ_iff.mp (hsupp_univ ▸ hsum.countable_support)
  let T := (Unit ⊕ S_nz) × Fin m
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat T
  let valT : T → ℂ := fun u ↦
    match u.1 with
    | Sum.inl () => 0
    | Sum.inr x => 2 * Complex.I * (c : ℂ) * (x.1 : ℂ)
  let Γ : ℕ → ℂ := Function.extend ι valT (fun n ↦ (2 : ℂ) ^ n)
  have hΓ_apply : ∀ u : T, Γ (ι u) = valT u := fun u ↦ hι.extend_apply valT _ u
  have hΓ_zero : {n : ℕ | Γ n = 0}.Finite := by
    refine ((Set.finite_univ (α := Fin m)).image fun j ↦ ι (Sum.inl (), j)).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    by_cases hmem : ∃ u : T, ι u = n
    · rcases hmem with ⟨⟨u1, j⟩, rfl⟩
      cases u1 with
      | inl u0 =>
        cases u0
        exact ⟨j, Set.mem_univ j, rfl⟩
      | inr x =>
        rw [hΓ_apply] at hn
        dsimp [valT] at hn
        have hne : 2 * Complex.I * (c : ℂ) * (x.1 : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hc)) (Complex.ofReal_ne_zero.mpr x.2.2)
        exact absurd hn hne
    · dsimp only [Γ] at hn
      rw [Function.extend_apply' _ _ _ hmem] at hn
      exact absurd hn (pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0))
  have hΓ_sum_all : Summable (fun n : ℕ ↦ 1 / ‖Γ n‖) := by
    let ej : Fin m → S_nz → ℕ := fun j x ↦ ι (Sum.inr x, j)
    let aj : Fin m → ℕ → ℝ := fun j ↦
      Function.extend (ej j) (fun x : S_nz ↦ (2 * |c|)⁻¹ * (1 / |x.1|)) 0
    have haj_sum : ∀ j : Fin m, Summable (aj j) := by
      intro j
      have hej_inj : Injective (ej j) := fun a b h ↦ by
        have hpair := hι h
        exact Sum.inr.inj (congrArg Prod.fst hpair)
      refine (hej_inj.summable_iff ?_).mp ?_
      · intro n hn
        exact Function.extend_apply' _ _ _ hn
      · refine (hsum.mul_left (2 * |c|)⁻¹).congr fun x ↦ ?_
        dsimp only [Function.comp_apply, aj]
        rw [hej_inj.extend_apply]
    have haj_nn : ∀ j : Fin m, ∀ n : ℕ, 0 ≤ aj j n := by
      intro j n
      by_cases hmem : ∃ x : S_nz, ej j x = n
      · rcases hmem with ⟨x, rfl⟩
        have hej_inj : Injective (ej j) := fun a b h ↦
          Sum.inr.inj (congrArg Prod.fst (hι h))
        dsimp only [aj]
        rw [hej_inj.extend_apply]
        positivity
      · dsimp only [aj]
        rw [Function.extend_apply' _ _ _ hmem, Pi.zero_apply]
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmaj : Summable (fun n : ℕ ↦ (∑ j : Fin m, aj j n) + (1 / 2 : ℝ) ^ n) :=
      (summable_sum fun j _ ↦ haj_sum j).add hgeom
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hmaj
    by_cases hmem : ∃ u : T, ι u = n
    · rcases hmem with ⟨⟨u1, j₀⟩, rfl⟩
      cases u1 with
      | inl u0 =>
        cases u0
        rw [hΓ_apply]
        dsimp [valT]
        rw [norm_zero, div_zero]
        exact add_nonneg (Finset.sum_nonneg fun j _ ↦ haj_nn j _) (by positivity)
      | inr x =>
        rw [hΓ_apply]
        dsimp [valT]
        have hnorm : ‖2 * Complex.I * (c : ℂ) * (x.1 : ℂ)‖ = 2 * |c| * |x.1| := by
          simp [Complex.norm_real]
        have hej_inj : Injective (ej j₀) := fun a b h ↦
          Sum.inr.inj (congrArg Prod.fst (hι h))
        have haj_eq : aj j₀ (ι (Sum.inr x, j₀)) = 1 / ‖2 * Complex.I * (c : ℂ) * (x.1 : ℂ)‖ := by
          change Function.extend (ej j₀) _ 0 (ej j₀ x) = _
          rw [hej_inj.extend_apply, hnorm]
          ring
        rw [← haj_eq]
        have hle_sum : aj j₀ (ι (Sum.inr x, j₀)) ≤
            ∑ j : Fin m, aj j (ι (Sum.inr x, j₀)) :=
          Finset.single_le_sum (fun j _ ↦ haj_nn j _) (Finset.mem_univ j₀)
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ι (Sum.inr x, j₀))]
    · dsimp only [Γ]
      rw [Function.extend_apply' _ _ _ hmem]
      have hnorm : ‖(2 : ℂ) ^ n‖ = (2 : ℝ) ^ n := by norm_num [norm_pow]
      have hdiv : 1 / ((2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n := by rw [one_div, ← inv_pow, ← one_div]
      rw [hnorm, hdiv]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ haj_nn j n]
  have hΓ_sum : Summable (fun n : {n : ℕ // Γ n ≠ 0} ↦ 1 / ‖Γ n.1‖) :=
    hΓ_sum_all.comp_injective Subtype.val_injective
  refine ⟨Γ, hΓ_zero, hΓ_sum, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    let f₀ : Fin m → ℕ := fun j ↦ ι (Sum.inl (), j)
    have hf₀_inj : Injective f₀ := fun a b h ↦ congrArg Prod.snd (hι h)
    have hf₀_sub : f₀ '' Set.univ ⊆ {n : ℕ | Γ n = 2 * Complex.I * (c : ℂ) * ((0 : ℝ) : ℂ)} := by
      rintro _ ⟨j, -, rfl⟩
      rw [Set.mem_ofPred_eq]
      simpa [f₀, valT] using hΓ_apply (Sum.inl (), j)
    calc (m : ENat)
        = (Set.univ : Set (Fin m)).encard := by simp
      _ = (f₀ '' Set.univ).encard := (hf₀_inj.injOn.encard_image).symm
      _ ≤ {n : ℕ | Γ n = 2 * Complex.I * (c : ℂ) * ((0 : ℝ) : ℂ)}.encard :=
          Set.encard_le_encard hf₀_sub
  · let x_nz : S_nz := ⟨x, hx, hx0⟩
    let fx : Fin m → ℕ := fun j ↦ ι (Sum.inr x_nz, j)
    have hfx_inj : Injective fx := fun a b h ↦ congrArg Prod.snd (hι h)
    have hfx_sub : fx '' Set.univ ⊆ {n : ℕ | Γ n = 2 * Complex.I * (c : ℂ) * (x : ℂ)} := by
      rintro _ ⟨j, -, rfl⟩
      rw [Set.mem_ofPred_eq]
      simpa [fx, valT, x_nz] using hΓ_apply (Sum.inr x_nz, j)
    calc (m : ENat)
        = (Set.univ : Set (Fin m)).encard := by simp
      _ = (fx '' Set.univ).encard := (hfx_inj.injOn.encard_image).symm
      _ ≤ {n : ℕ | Γ n = 2 * Complex.I * (c : ℂ) * (x : ℂ)}.encard :=
          Set.encard_le_encard hfx_sub

private lemma setIntegral_norm_sq_pos_of_ne_zero {α β : ℝ} (hαβ : α < β) {g w : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_ne : g ≠ 0) (hg_supp : tsupport g ⊆ Set.Icc α β)
    (hw_cont : Continuous w) (hw_ne : ∀ t, g t ≠ 0 → w t ≠ 0) :
    0 < ∫ t in Set.Icc α β, ‖w t‖ ^ 2 := by
  have hex_ioo : ∃ t₀ ∈ Set.Ioo α β, g t₀ ≠ 0 := by
    by_contra! hall
    apply hg_ne
    ext t
    by_cases ht_icc : t ∈ Set.Icc α β
    · have hcl : Set.Icc α β ⊆ {s : ℝ | g s = 0} := by
        rw [← closure_Ioo hαβ.ne]
        exact closure_minimal (fun s hs ↦ hall s hs) (isClosed_eq hg_cont continuous_const)
      exact hcl ht_icc
    · exact image_eq_zero_of_notMem_tsupport (fun hm ↦ ht_icc (hg_supp hm))
  rcases hex_ioo with ⟨t₀, ht₀, hgt₀⟩
  have hwt₀_pos : 0 < ‖w t₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw_ne t₀ hgt₀))
  have hsq_cont : Continuous (fun t : ℝ ↦ ‖w t‖ ^ 2) := hw_cont.norm.pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hsq_cont.continuousAt
    (‖w t₀‖ ^ 2 / 2) (half_pos hwt₀_pos)
  let a₁ : ℝ := max α (t₀ - δ / 2)
  let b₁ : ℝ := min β (t₀ + δ / 2)
  have ha₁_lt_b₁ : a₁ < b₁ := by
    dsimp [a₁, b₁]
    exact max_lt (lt_min hαβ (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hsub_icc : Set.Icc a₁ b₁ ⊆ Set.Icc α β := fun t ht ↦
    ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hlow : ∀ t ∈ Set.Icc a₁ b₁, ‖w t₀‖ ^ 2 / 2 ≤ ‖w t‖ ^ 2 := by
    intro t ht
    have ht_lo : t₀ - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
    have ht_hi : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hnear := hδ hdist
    rw [Real.dist_eq, abs_lt] at hnear
    linarith [hnear.1]
  have hint_sq : IntegrableOn (fun t : ℝ ↦ ‖w t‖ ^ 2) (Set.Icc α β) volume :=
    hsq_cont.integrableOn_Icc
  calc 0
      < (b₁ - a₁) * (‖w t₀‖ ^ 2 / 2) := mul_pos (sub_pos.mpr ha₁_lt_b₁) (half_pos hwt₀_pos)
    _ = ∫ _t in Set.Icc a₁ b₁, (‖w t₀‖ ^ 2 / 2) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le ha₁_lt_b₁.le, smul_eq_mul]
    _ ≤ ∫ t in Set.Icc a₁ b₁, ‖w t‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
            (hint_sq.mono_set hsub_icc) measurableSet_Icc hlow
    _ ≤ ∫ t in Set.Icc α β, ‖w t‖ ^ 2 :=
          setIntegral_mono_set hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub_icc)

private lemma exists_continuous_annihilator_of_summable (q : Polynomial ℂ) {c : ℝ} (hc : c ≠ 0)
    {α β : ℝ} (hαβ : α < β) {Λ : Set ℝ}
    (hsum : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    ∃ w : ℝ → ℂ, Continuous w ∧
      (∫ t in Set.Icc α β, star (w t) * w t ≠ 0) ∧
      ∀ x ∈ Λ, ∫ t in Set.Icc α β, polyGaussian q c (t - x) * w t = 0 := by
  obtain ⟨Γ, hΓ_zero, hΓ_sum, hΓ_mult⟩ :=
    exists_multiplicity_zero_seq hc (q.natDegree + 1) hsum
  obtain ⟨g, hg_cd, hg_ne, hg_supp, hg_deriv⟩ :=
    exists_contDiff_tsupport_subset_Icc_iteratedDeriv_eq_zero Γ hΓ_zero hαβ hΓ_sum
  have hg_cont : Continuous g := hg_cd.continuous
  have hmom_zero : ∀ x ∈ Λ, ∀ j ≤ q.natDegree,
      ∫ t in Set.Icc α β, (t : ℂ) ^ j * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t =
        0 := by
    intro x hx j hj
    have h0 := hg_deriv (2 * Complex.I * (c : ℂ) * (x : ℂ)) (q.natDegree + 1) (hΓ_mult x hx) j
      (Nat.lt_succ_of_le hj)
    rw [iteratedDeriv_intervalFourierLaplace hg_cont j] at h0
    have hpull :
        (∫ t in Set.Icc α β,
          (-Complex.I * (t : ℂ)) ^ j *
            Complex.exp (-Complex.I * (2 * Complex.I * (c : ℂ) * (x : ℂ)) * (t : ℂ)) * g t) =
        (-Complex.I) ^ j *
          ∫ t in Set.Icc α β,
            (t : ℂ) ^ j * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1 with t
      have hexp_arg : -Complex.I * (2 * Complex.I * (c : ℂ) * (x : ℂ)) * (t : ℂ) =
          2 * (c : ℂ) * (t : ℂ) * (x : ℂ) := by
        linear_combination -(2 * (c : ℂ) * (x : ℂ) * (t : ℂ)) * Complex.I_sq
      rw [hexp_arg, mul_pow]
      ring
    rw [hpull] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero j (neg_ne_zero.mpr Complex.I_ne_zero))
  let w : ℝ → ℂ := fun t ↦ Complex.exp ((c : ℂ) * (t : ℂ) ^ 2) * g t
  have hw_cont : Continuous w := by
    dsimp [w]
    fun_prop
  have hw_star_ne : ∫ t in Set.Icc α β, star (w t) * w t ≠ 0 := by
    have hint_eq : (∫ t in Set.Icc α β, star (w t) * w t) =
        ((∫ t in Set.Icc α β, ‖w t‖ ^ 2 : ℝ) : ℂ) := by
      have hfun : (fun t : ℝ ↦ star (w t) * w t) = fun t : ℝ ↦ ((‖w t‖ ^ 2 : ℝ) : ℂ) := by
        ext t
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfun]
      exact integral_ofReal
    rw [hint_eq]
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    exact setIntegral_norm_sq_pos_of_ne_zero hαβ hg_cont hg_ne hg_supp hw_cont
      fun t hgt ↦ mul_ne_zero (Complex.exp_ne_zero _) hgt
  refine ⟨w, hw_cont, hw_star_ne, fun x hx ↦ ?_⟩
  let qx : Polynomial ℂ := q.comp (Polynomial.X - Polynomial.C (x : ℂ))
  have hqx_deg : qx.natDegree < q.natDegree + 1 := by
    have hle : qx.natDegree ≤ q.natDegree := by
      dsimp [qx]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.lt_succ_of_le hle
  have hfactor : (fun t : ℝ ↦ polyGaussian q c (t - x) * w t) =
      fun t : ℝ ↦ gaussian c x *
        (qx.eval (t : ℂ) * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t) := by
    ext t
    have hq_eval : qx.eval (t : ℂ) = q.eval ((t : ℂ) - (x : ℂ)) := by
      simp [qx]
    have hg_cancel : gaussian c t * Complex.exp ((c : ℂ) * (t : ℂ) ^ 2) = 1 := by
      rw [gaussian_apply, ← Complex.exp_add]
      simp
    rw [polyGaussian_apply, Complex.ofReal_sub, gaussian_sub, hq_eval]
    dsimp [w]
    calc q.eval ((t : ℂ) - (x : ℂ)) *
            (gaussian c t * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * gaussian c x) *
            (Complex.exp ((c : ℂ) * (t : ℂ) ^ 2) * g t)
        = (gaussian c t * Complex.exp ((c : ℂ) * (t : ℂ) ^ 2)) *
            (gaussian c x *
              (q.eval ((t : ℂ) - (x : ℂ)) * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) *
                g t)) := by ring
      _ = gaussian c x *
            (q.eval ((t : ℂ) - (x : ℂ)) * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) *
              g t) := by rw [hg_cancel, one_mul]
  rw [hfactor, MeasureTheory.integral_const_mul]
  suffices hsum_zero :
      (∫ t in Set.Icc α β,
        qx.eval (t : ℂ) * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t) = 0 by
    rw [hsum_zero, mul_zero]
  have hexpand :
      (fun t : ℝ ↦ qx.eval (t : ℂ) * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
        qx.coeff j * ((t : ℂ) ^ j * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (x : ℂ)) * g t) := by
    ext t
    rw [qx.eval_eq_sum_range' hqx_deg, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun j _ ↦
    Continuous.integrableOn_Icc (by fun_prop)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    hmom_zero x hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero]

private lemma integrable_lp_mul_continuous {α β : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℝ → ℂ}
    (hw_cont : Continuous w) (h : Lp ℂ p (volume.restrict (Set.Icc α β))) :
    Integrable (fun t : ℝ ↦ (h : ℝ → ℂ) t * w t) (volume.restrict (Set.Icc α β)) := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc α β)
  have hfin : IsFiniteMeasure μ_I :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hw_cont.norm.continuousOn
  let Mw : ℝ := max B₀ 0
  have hh_int : Integrable h μ_I := (Lp.memLp h).integrable (Fact.out : 1 ≤ p)
  refine (hh_int.norm.const_mul Mw).mono'
    ((Lp.aestronglyMeasurable h).mul hw_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, mul_comm Mw]
  exact mul_le_mul_of_nonneg_left ((hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)

private lemma norm_integral_lp_mul_continuous_le {α β : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℝ → ℂ}
    (hw_cont : Continuous w) (h : Lp ℂ p (volume.restrict (Set.Icc α β))) :
    ‖∫ t in Set.Icc α β, (h : ℝ → ℂ) t * w t‖ ≤
      (max (sSup ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc α β)) 0 *
        ((volume.restrict (Set.Icc α β)) Set.univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal) * ‖h‖ := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc α β)
  have hfin : IsFiniteMeasure μ_I :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let Mw : ℝ := max (sSup ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc α β)) 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hw_cont.norm.continuousOn
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc α β) := ⟨B₀, hB₀⟩
  have hw_le : ∀ᵐ t ∂μ_I, ‖w t‖ ≤ Mw := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let rpowFactor : ℝ := (μ_I Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  have hh_int : Integrable h μ_I := (Lp.memLp h).integrable (Fact.out : 1 ≤ p)
  have hp_le : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · rw [one_div, inv_le_one₀ (ENNReal.toReal_pos (zero_lt_one.trans_le hp_le).ne' hp_top)]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp_le
  have hrpow_lt : μ_I Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hexp_nn (measure_ne_top μ_I Set.univ)
  have heLp_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ_I) hp_le
    (Lp.aestronglyMeasurable h)
  have hrhs_ne_top :
      (eLpNorm h p μ_I * μ_I Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top h).ne hrpow_lt.ne
  have htoReal_le : (eLpNorm h 1 μ_I).toReal ≤ ‖h‖ * rpowFactor := by
    have hm := ENNReal.toReal_mono hrhs_ne_top heLp_le
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at hm
    exact hm
  have hint_norm_eq : ∫ t, ‖(h : ℝ → ℂ) t‖ ∂μ_I = (eLpNorm h 1 μ_I).toReal := by
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
      ← eLpNorm_one_eq_lintegral_eNorm]
    exact Lp.aestronglyMeasurable h
  calc ‖∫ t, (h : ℝ → ℂ) t * w t ∂μ_I‖
      ≤ ∫ t, ‖(h : ℝ → ℂ) t * w t‖ ∂μ_I := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Mw * ‖(h : ℝ → ℂ) t‖ ∂μ_I := by
        refine integral_mono_ae (integrable_lp_mul_continuous p hw_cont h).norm
          (hh_int.norm.const_mul Mw) ?_
        filter_upwards [hw_le] with t hwt
        rw [norm_mul, mul_comm Mw]
        exact mul_le_mul_of_nonneg_left hwt (norm_nonneg _)
    _ = Mw * ∫ t, ‖(h : ℝ → ℂ) t‖ ∂μ_I := integral_const_mul Mw _
    _ = Mw * (eLpNorm h 1 μ_I).toReal := by rw [hint_norm_eq]
    _ ≤ Mw * (‖h‖ * rpowFactor) := mul_le_mul_of_nonneg_left htoReal_le hMw_nn
    _ = (Mw * rpowFactor) * ‖h‖ := by ring

private noncomputable def lpPairingCLM {α β : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℝ → ℂ}
    (hw_cont : Continuous w) :
    Lp ℂ p (volume.restrict (Set.Icc α β)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ t in Set.Icc α β, (h : ℝ → ℂ) t * w t
      map_add' := fun h₁ h₂ ↦ by
        have hae : (fun t : ℝ ↦
            ((h₁ + h₂ : Lp ℂ p (volume.restrict (Set.Icc α β))) : ℝ → ℂ) t * w t) =ᵐ[
              volume.restrict (Set.Icc α β)]
            fun t : ℝ ↦ (h₁ : ℝ → ℂ) t * w t + (h₂ : ℝ → ℂ) t * w t := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with t ht
          rw [ht, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae,
          integral_add (integrable_lp_mul_continuous p hw_cont h₁)
            (integrable_lp_mul_continuous p hw_cont h₂)]
      map_smul' := fun a h ↦ by
        have hae : (fun t : ℝ ↦
            ((a • h : Lp ℂ p (volume.restrict (Set.Icc α β))) : ℝ → ℂ) t * w t) =ᵐ[
              volume.restrict (Set.Icc α β)]
            fun t : ℝ ↦ a * ((h : ℝ → ℂ) t * w t) := by
          filter_upwards [Lp.coeFn_smul a h] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
    (max (sSup ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc α β)) 0 *
      ((volume.restrict (Set.Icc α β)) Set.univ ^
        (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal)
    (norm_integral_lp_mul_continuous_le p hw_cont)

private lemma lpPairingCLM_apply {α β : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℝ → ℂ}
    (hw_cont : Continuous w) (h : Lp ℂ p (volume.restrict (Set.Icc α β))) :
    lpPairingCLM p hw_cont h = ∫ t in Set.Icc α β, (h : ℝ → ℂ) t * w t := by
  rfl

/-- **Necessity in `L^p(Set.Icc α β)`**: on a non-degenerate compact interval `α < β`, if `c ≠ 0`
and `∑_{x ∈ Λ, x ≠ 0} 1 / |x| < ∞`, then for every polynomial `q` and every `p ≥ 1`, the
`Λ`-translates of `polyGaussian q c` are incomplete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
theorem not_isCompleteInLp_polyGaussian_of_summable (q : Polynomial ℂ) {c : ℝ} (hc : c ≠ 0)
    {α β : ℝ} (hαβ : α < β) (p : ℝ≥0∞) [Fact (1 ≤ p)] {Λ : Set ℝ}
    (hsum : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    ¬ IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) Λ := by
  intro hcomp
  rw [isCompleteInLp_iff] at hcomp
  obtain ⟨w, hw_cont, hw_star_ne, hw_ann⟩ :=
    exists_continuous_annihilator_of_summable q hc hαβ hsum
  let L := lpPairingCLM (α := α) (β := β) p hw_cont
  have hsub : (translateLpSet α β p (polyGaussian q c) (continuous_polyGaussian q c) Λ) ⊆
      (LinearMap.ker L.toLinearMap : Set (Lp ℂ p (volume.restrict (Set.Icc α β)))) := by
    intro v hv
    rcases mem_translateLpSet_iff.mp hv with ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpPairingCLM_apply]
    have hae :
        (fun t : ℝ ↦
          (restrictLp α β p (Continuous.translate (continuous_polyGaussian q c) x) : ℝ → ℂ) t *
            w t) =ᵐ[volume.restrict (Set.Icc α β)]
        fun t : ℝ ↦ polyGaussian q c (t - x) * w t := by
      filter_upwards [coeFn_restrictLp α β p
        (Continuous.translate (continuous_polyGaussian q c) x)] with t ht
      rw [ht, translate_apply]
    rw [integral_congr_ae hae, hw_ann x hx]
  have hspan_le :
      Submodule.span ℂ
        (translateLpSet α β p (polyGaussian q c) (continuous_polyGaussian q c) Λ) ≤
      LinearMap.ker L.toLinearMap := Submodule.span_le.mpr hsub
  have hker_closed : IsClosed
      (LinearMap.ker L.toLinearMap : Set (Lp ℂ p (volume.restrict (Set.Icc α β)))) :=
    isClosed_eq L.continuous continuous_const
  have hcl_sub :
      ((Submodule.span ℂ
        (translateLpSet α β p (polyGaussian q c)
          (continuous_polyGaussian q c) Λ)).topologicalClosure :
        Set (Lp ℂ p (volume.restrict (Set.Icc α β)))) ⊆
      (LinearMap.ker L.toLinearMap : Set (Lp ℂ p (volume.restrict (Set.Icc α β)))) := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hspan_le hker_closed
  let v₀ := restrictLp α β p (continuous_star.comp hw_cont)
  have hv₀_mem : v₀ ∈ (Submodule.span ℂ
      (translateLpSet α β p (polyGaussian q c)
        (continuous_polyGaussian q c) Λ)).topologicalClosure := by
    rw [hcomp]
    exact Submodule.mem_top
  have hLv₀ : L v₀ = 0 := hcl_sub hv₀_mem
  rw [lpPairingCLM_apply] at hLv₀
  have hae₀ : (fun t : ℝ ↦ (v₀ : ℝ → ℂ) t * w t) =ᵐ[volume.restrict (Set.Icc α β)]
      fun t : ℝ ↦ star (w t) * w t := by
    filter_upwards [coeFn_restrictLp α β p (continuous_star.comp hw_cont)] with t ht
    rw [ht, Function.comp_apply]
  rw [integral_congr_ae hae₀] at hLv₀
  exact hw_star_ne hLv₀

/-- **Necessity in `C(Set.Icc α β, ℂ)`**: on a non-degenerate compact interval `α < β`, if `c ≠ 0`
and `∑_{x ∈ Λ, x ≠ 0} 1 / |x| < ∞`, then for every polynomial `q`, the `Λ`-translates of
`polyGaussian q c` are incomplete in `C(Set.Icc α β, ℂ)`. -/
theorem not_isCompleteInContinuous_polyGaussian_of_summable (q : Polynomial ℂ) {c : ℝ}
    (hc : c ≠ 0) {α β : ℝ} (hαβ : α < β) {Λ : Set ℝ}
    (hsum : Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|)) :
    ¬ IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c) Λ :=
  fun hcomp ↦ not_isCompleteInLp_polyGaussian_of_summable q hc hαβ 1 hsum
    (hcomp.isCompleteInLp 1 ENNReal.one_ne_top)

/-! ### 4. Equivalence characterizations (set and sequence forms) -/

/-- **Set-Indexed Polynomial–Gaussian Completeness Criterion in `C(Set.Icc α β, ℂ)`**: for a
nonzero complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate compact interval
`[α, β]` (`α < β`), and translation set `Λ : Set ℝ`, the `Λ`-translates of `polyGaussian q c` are
complete in `C(Set.Icc α β, ℂ)` if and only if `fun x : {x // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|` is not
summable. -/
theorem polyGaussian_completeness_continuous_set_iff {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {α β : ℝ} (hαβ : α < β) (Λ : Set ℝ) :
    IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c) Λ ↔
      ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|) :=
  ⟨fun hcomp hsum ↦ not_isCompleteInContinuous_polyGaussian_of_summable q hc.ne' hαβ hsum hcomp,
    isCompleteInContinuous_polyGaussian_of_not_summable hq hc α β⟩

/-- **Set-Indexed Polynomial–Gaussian Completeness Criterion in `L^p(Set.Icc α β)`**: for a nonzero
complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate compact interval `[α, β]`
(`α < β`), exponent `1 ≤ p < ∞`, and translation set `Λ : Set ℝ`, the `Λ`-translates of
`polyGaussian q c` are complete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` if and only if
`fun x : {x // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|` is not summable. -/
theorem polyGaussian_completeness_lp_set_iff {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {α β : ℝ} (hαβ : α < β)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (Λ : Set ℝ) :
    IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) Λ ↔
      ¬ Summable (fun x : {x : ℝ // x ∈ Λ ∧ x ≠ 0} ↦ 1 / |x.1|) :=
  ⟨fun hcomp hsum ↦ not_isCompleteInLp_polyGaussian_of_summable q hc.ne' hαβ p hsum hcomp,
    isCompleteInLp_polyGaussian_of_not_summable hq hc α β p hp⟩

private lemma summable_range_iff_of_injective {Λ : ℕ → ℝ} (hΛ : Injective Λ) :
    Summable (fun x : {x : ℝ // x ∈ Set.range Λ ∧ x ≠ 0} ↦ 1 / |x.1|) ↔
      Summable (fun n : {n : ℕ // Λ n ≠ 0} ↦ 1 / |Λ n.1|) := by
  let f : {n : ℕ // Λ n ≠ 0} → {x : ℝ // x ∈ Set.range Λ ∧ x ≠ 0} :=
    fun n ↦ ⟨Λ n.1, ⟨n.1, rfl⟩, n.2⟩
  have hf_bij : Bijective f := by
    refine ⟨fun a b hab ↦ Subtype.ext (hΛ (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨x, ⟨⟨n, rfl⟩, hne⟩⟩
    exact ⟨⟨n, hne⟩, rfl⟩
  exact (Equiv.ofBijective f hf_bij).summable_iff.symm

/-- **Polynomial–Gaussian Completeness Characterization in `C(Set.Icc α β, ℂ)`**: for a nonzero
complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate compact interval `[α, β]`
(`α < β`), and injective sequence `Λ : ℕ → ℝ` of distinct real shifts, the translates of
`polyGaussian q c` along `Set.range Λ` are complete in `C(Set.Icc α β, ℂ)` if and only if the
reciprocal series `∑_{Λ n ≠ 0} 1 / |Λ n|` diverges. -/
theorem polyGaussian_completeness_continuous_iff {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {α β : ℝ} (hαβ : α < β) {Λ : ℕ → ℝ} (hΛ : Injective Λ) :
    IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c) (Set.range Λ) ↔
      ¬ Summable (fun n : {n : ℕ // Λ n ≠ 0} ↦ 1 / |Λ n.1|) := by
  rw [polyGaussian_completeness_continuous_set_iff hq hc hαβ, summable_range_iff_of_injective hΛ]

/-- **Polynomial–Gaussian Completeness Characterization in `L^p(Set.Icc α β)`**: for a nonzero
complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate compact interval `[α, β]`
(`α < β`), exponent `1 ≤ p < ∞`, and injective sequence `Λ : ℕ → ℝ` of distinct real shifts, the
translates of `polyGaussian q c` along `Set.range Λ` are complete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` if and only if the reciprocal
series `∑_{Λ n ≠ 0} 1 / |Λ n|` diverges. -/
theorem polyGaussian_completeness_lp_iff {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {α β : ℝ} (hαβ : α < β)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {Λ : ℕ → ℝ} (hΛ : Injective Λ) :
    IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) (Set.range Λ) ↔
      ¬ Summable (fun n : {n : ℕ // Λ n ≠ 0} ↦ 1 / |Λ n.1|) := by
  rw [polyGaussian_completeness_lp_set_iff hq hc hαβ p hp, summable_range_iff_of_injective hΛ]

/-! ### 5. Arithmetic progressions and concrete benchmarks -/

/-- The series of reciprocals of nonzero elements of any non-degenerate arithmetic progression
`arithProg a b` (`a ≠ 0`) diverges. -/
theorem not_summable_inv_abs_arithProg {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ Summable (fun x : {x : ℝ // x ∈ arithProg a b ∧ x ≠ 0} ↦ 1 / |x.1|) := by
  intro hsum
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let N₀ : ℕ := Nat.ceil (|b| / |a|) + 1
  have hN₀_pos : 1 ≤ N₀ := Nat.le_add_left 1 _
  have hb_lt : |b| < |a| * (N₀ : ℝ) := by
    have hle : |b| / |a| ≤ (Nat.ceil (|b| / |a|) : ℝ) := Nat.le_ceil _
    have hlt : |b| / |a| < (N₀ : ℝ) := by
      dsimp [N₀]
      push_cast
      linarith
    linarith [(div_lt_iff₀ ha_pos).mp hlt]
  let xSeq : ℕ → {x : ℝ // x ∈ arithProg a b ∧ x ≠ 0} := fun n ↦
    ⟨a * (((n + N₀ : ℕ) : ℝ)) + b,
      mem_arithProg_iff.mpr ⟨(n + N₀ : ℕ), by push_cast; rfl⟩,
      fun h0 ↦ by
        have habs_eq : |a * (((n + N₀ : ℕ) : ℝ))| = |b| := by
          have heq : a * (((n + N₀ : ℕ) : ℝ)) = -b := eq_neg_of_add_eq_zero_left h0
          rw [heq, abs_neg]
        rw [abs_mul, Nat.abs_cast] at habs_eq
        have hge : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
        nlinarith⟩
  have hx_inj : Injective xSeq := by
    intro m n hmn
    have hval : a * (((m + N₀ : ℕ) : ℝ)) + b = a * (((n + N₀ : ℕ) : ℝ)) + b :=
      congrArg Subtype.val hmn
    have hmul : a * (((m + N₀ : ℕ) : ℝ)) = a * (((n + N₀ : ℕ) : ℝ)) := add_right_cancel hval
    have hcast := mul_left_cancel₀ ha hmul
    exact Nat.add_right_cancel (Nat.cast_injective hcast)
  have hpull : Summable (fun n : ℕ ↦ 1 / |(xSeq n).1|) := by
    simpa only [Function.comp_def] using hsum.comp_injective hx_inj
  have hminor : Summable (fun n : ℕ ↦ |a|⁻¹ * (((n + 2 * N₀ : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hpull
    have hden_pos : 0 < |(xSeq n).1| := abs_pos.mpr (xSeq n).2.2
    have hden_le : |(xSeq n).1| ≤ |a| * (((n + 2 * N₀ : ℕ) : ℝ)) := by
      dsimp [xSeq]
      calc |a * (((n + N₀ : ℕ) : ℝ)) + b|
          ≤ |a * (((n + N₀ : ℕ) : ℝ))| + |b| := abs_add_le _ _
        _ = |a| * (((n + N₀ : ℕ) : ℝ)) + |b| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ |a| * (((n + N₀ : ℕ) : ℝ)) + |a| * (N₀ : ℝ) := by linarith
        _ = |a| * (((n + 2 * N₀ : ℕ) : ℝ)) := by push_cast; ring
    calc |a|⁻¹ * (((n + 2 * N₀ : ℕ) : ℝ))⁻¹
        = 1 / (|a| * (((n + 2 * N₀ : ℕ) : ℝ))) := by rw [one_div, mul_inv]
      _ ≤ 1 / |(xSeq n).1| := one_div_le_one_div_of_le hden_pos hden_le
  have hharm_shift : Summable (fun n : ℕ ↦ (((n + 2 * N₀ : ℕ) : ℝ))⁻¹) :=
    (summable_mul_left_iff (inv_ne_zero ha_pos.ne')).mp hminor
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (2 * N₀)).mp hharm_shift)

/-- Translates of `polyGaussian q c` (`q ≠ 0`, `c > 0`) along any non-degenerate arithmetic
progression `arithProg a b` (`a ≠ 0`) are complete in `C(Set.Icc α β, ℂ)`. -/
theorem isCompleteInContinuous_polyGaussian_arithProg {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) (α β : ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c)
      (arithProg a b) :=
  isCompleteInContinuous_polyGaussian_of_not_summable hq hc α β
    (not_summable_inv_abs_arithProg ha b)

/-- Translates of `polyGaussian q c` (`q ≠ 0`, `c > 0`) along any non-degenerate arithmetic
progression `arithProg a b` (`a ≠ 0`) are complete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` for all `1 ≤ p < ∞`. -/
theorem isCompleteInLp_polyGaussian_arithProg {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) (arithProg a b) :=
  isCompleteInLp_polyGaussian_of_not_summable hq hc α β p hp
    (not_summable_inv_abs_arithProg ha b)

/-- Concrete benchmark on `[0, 1]`: translates of `polyGaussian q c` (`q ≠ 0`, `c > 0`) along the
positive integers `n ↦ (n : ℝ) + 1` are complete in `C(Set.Icc 0 1, ℂ)`. -/
theorem isCompleteInContinuous_polyGaussian_nat_add_one {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    IsCompleteInContinuous 0 1 (polyGaussian q c) (continuous_polyGaussian q c)
      (Set.range fun n : ℕ ↦ (n : ℝ) + 1) := by
  have hinj : Injective (fun n : ℕ ↦ (n : ℝ) + 1) := fun m n hmn ↦
    Nat.cast_injective (add_right_cancel hmn)
  rw [polyGaussian_completeness_continuous_iff hq hc zero_lt_one hinj]
  intro hsum
  let ι : ℕ → {n : ℕ // (n : ℝ) + 1 ≠ 0} := fun n ↦ ⟨n, by positivity⟩
  have hι : Injective ι := fun m n h ↦ congrArg Subtype.val h
  have hpull : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) := by
    refine (hsum.comp_injective hι).congr fun n ↦ ?_
    dsimp [ι]
    rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1), one_div, Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hpull)

/-- Concrete benchmark on `[0, 1]`: translates of `polyGaussian q c` (`q ≠ 0`, `c > 0`) along
`n ↦ (n : ℝ) + 1` are complete in `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict
(Set.Icc 0 1))` for all `1 ≤ p < ∞`. -/
theorem isCompleteInLp_polyGaussian_nat_add_one {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsCompleteInLp 0 1 p (polyGaussian q c) (continuous_polyGaussian q c)
      (Set.range fun n : ℕ ↦ (n : ℝ) + 1) :=
  (isCompleteInContinuous_polyGaussian_nat_add_one hq hc).isCompleteInLp p hp

private lemma summable_inv_abs_range_nat_add_one_sq :
    Summable
      (fun x : {x : ℝ // x ∈ Set.range (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) ∧ x ≠ 0} ↦ 1 / |x.1|) := by
  have hinj : Injective (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) := by
    intro m n hmn
    have hsq : (m : ℝ) + 1 = (n : ℝ) + 1 := (sq_eq_sq₀ (by positivity) (by positivity)).mp hmn
    exact Nat.cast_injective (add_right_cancel hsq)
  rw [summable_range_iff_of_injective hinj]
  have hsq_sum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine (hsq_sum.comp_injective Subtype.val_injective).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [abs_of_pos (by positivity : 0 < ((n.1 : ℝ) + 1) ^ 2), one_div, Nat.cast_add, Nat.cast_one]

/-- Concrete benchmark on `[0, 1]`: translates of `polyGaussian q c` (`c ≠ 0`) along the positive
squares `n ↦ ((n : ℝ) + 1) ^ 2` are incomplete in `C(Set.Icc 0 1, ℂ)`. -/
theorem not_isCompleteInContinuous_polyGaussian_nat_add_one_sq (q : Polynomial ℂ)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ IsCompleteInContinuous 0 1 (polyGaussian q c) (continuous_polyGaussian q c)
      (Set.range fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) :=
  not_isCompleteInContinuous_polyGaussian_of_summable q hc zero_lt_one
    summable_inv_abs_range_nat_add_one_sq

/-- Concrete benchmark on `[0, 1]`: translates of `polyGaussian q c` (`c ≠ 0`) along the positive
squares `n ↦ ((n : ℝ) + 1) ^ 2` are incomplete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc 0 1))` for all `p ≥ 1`. -/
theorem not_isCompleteInLp_polyGaussian_nat_add_one_sq (q : Polynomial ℂ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsCompleteInLp 0 1 p (polyGaussian q c) (continuous_polyGaussian q c)
      (Set.range fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) :=
  not_isCompleteInLp_polyGaussian_of_summable q hc zero_lt_one p
    summable_inv_abs_range_nat_add_one_sq

end TranslateCompleteness

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.Defs
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Examples of Bounded Gradient Growth and Stochastic Problem Reformulation

Verification of the composite bounded-gradient examples and the stochastic reformulation theory for
*Mini-batch stochastic subgradient for functional constrained optimization* (`arXiv:2401.10616v1`)
under standard Lean axioms:
- Nonsmooth Lipschitz composite example (`example1_lipschitz_satisfies_boundedObjGrad`) and smooth
  Lipschitz-gradient composite example (`example2_smooth_satisfies_boundedObjGrad`) via Nesterov
  gradient co-coercivity.
- Equivalence between the deterministic constrained problem and its arbitrary-sampling stochastic
  reformulation (`stochastic_reformulation_equiv`).
- Stochastic subgradient growth (`stochObj_bounded_grad`), optimal-point subgradient norm bound
  (`optPoint_grad_norm_sq_le`), Danskin stochastic constraint subgradient bound
  (`stochConstr_bounded_subgrad`), and stochastic Hölderian error bound
  (`stochConstr_holderian_growth`, `stochConstr_holderian_growth_idempotent`).
- Explicit reformulation constants for uniform partition sampling and `τ`-nice sampling
  (`sampling_cases_constants`, `partition_sampling_constants`, `nice_sampling_constants`).

## Source correspondence

- `minibatch_subgradient2022.tex`, lines 120–370: Example 1,
  Example 2, Lemma 3.1, Lemma 3.2, `\eqref{as:main1_spg2}`, Lemma 3.3, Lemma 3.4, and Theorem 3.5.

## Formalization Notes

- For general nonnegative constraint weights `ξ_j ≥ 0` not restricted to `{0, 1}`, pulling `ξ_j`
  out of `(ξ_j h_j(y))_+^2` yields the second-moment denominator `⨅ j, 𝔼[(ξ_j)^2]`
  (`stochConstr_holderian_growth`); when `(ξ_j)^2 = ξ_j` (in particular for indicator subset
  sampling `\eqref{samplingVector2}` used in Theorem 3.5), this coincides with the un-squared
  expectation denominator `⨅ j, 𝔼[ξ_j]` (`stochConstr_holderian_growth_idempotent`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal NNReal Pointwise Gradient

public section

/-! ### 1. Finite-Dimensional Convex Subdifferential & Co-coercivity Helpers -/

private lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ s, b j ^ 2) - 2 * ((a i * b i) * (∑ j ∈ s, a j * b j)) +
          b i ^ 2 * (∑ j ∈ s, a j ^ 2) := fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 - (2 * (a i * b i)) * (a j * b j) + b i ^ 2 * a j ^ 2 by ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma norm_add_sq_le_two_mul_add_sq {n : ℕ} (u v : Vec n) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {s : Finset α} (hne : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Exact Moreau–Rockafellar sum rule for two globally convex real-valued functions on `Vec n`. -/
theorem hilbertSubdiff_add_eq {n : ℕ} {φ ψ : Vec n → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hψ : ConvexOn ℝ Set.univ ψ) (x : Vec n) :
    Optimization.hilbertSubdiff (fun z ↦ φ z + ψ z) x =
      Optimization.hilbertSubdiff φ x + Optimization.hilbertSubdiff ψ x := by
  rw [Optimization.hilbertSubdiff_def, Optimization.hilbertSubdiff_def,
    Optimization.hilbertSubdiff_def]
  have hconv_φ : Convex ℝ {p : Vec n × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    simpa [EReal.coe_le_coe_iff] using hφ.convex_epigraph
  have hconv_ψ : Convex ℝ {p : Vec n × ℝ | (ψ p.1 : EReal) ≤ p.2} := by
    simpa [EReal.coe_le_coe_iff] using hψ.convex_epigraph
  have hcont : ContinuousAt ψ x := hψ.locallyLipschitz.continuous.continuousAt
  have hqual : ∃ z₀ : Vec n, (φ z₀ : EReal) ≠ ⊤ ∧ (ψ z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in nhds z₀, (ψ w : EReal) ≤ M :=
    ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, ψ x + 1,
      (hcont.eventually (isOpen_Iio.mem_nhds (lt_add_one (ψ x)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  rw [show (fun z ↦ ((φ z + ψ z : ℝ) : EReal)) =
    (fun z ↦ (φ z : EReal)) + (fun z ↦ (ψ z : EReal)) from funext fun z ↦ EReal.coe_add _ _]
  exact TauCeti.subdifferential_innerₗ_add_eq hconv_φ hconv_ψ
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x

/-- Decomposition of subgradients of a nonnegatively weighted composite sum on `Vec n`. -/
theorem mem_hilbertSubdiff_weighted_comp_sum {n N : ℕ} {f g : Fin N → Vec n → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) {x s : Vec n}
    (hs : s ∈ Optimization.hilbertSubdiff (fun z ↦ ∑ i : Fin N, w i * (f i z + g i z)) x) :
    ∃ df dg : Fin N → Vec n, (∀ i, df i ∈ Optimization.hilbertSubdiff (f i) x) ∧
      (∀ i, dg i ∈ Optimization.hilbertSubdiff (g i) x) ∧
      s = ∑ i : Fin N, w i • (df i + dg i) := by
  rw [Optimization.hilbertSubdiff_def,
    Optimization.subdifferential_innerₗ_sum_mul_of_finiteDimensional
      (f := fun i z ↦ f i z + g i z) hw (fun i ↦ (hf i).add (hg i)) x] at hs
  rcases hs with ⟨ξ, hξ, rfl⟩
  have hdecomp : ∀ i : Fin N, ∃ p : Vec n × Vec n, p.1 ∈ Optimization.hilbertSubdiff (f i) x ∧
      p.2 ∈ Optimization.hilbertSubdiff (g i) x ∧ ξ i = p.1 + p.2 := fun i ↦ by
    have hi : ξ i ∈ Optimization.hilbertSubdiff (fun z ↦ f i z + g i z) x := hξ i
    rw [hilbertSubdiff_add_eq (hf i) (hg i) x, Set.mem_add] at hi
    rcases hi with ⟨u, hu, v, hv, huv⟩; exact ⟨(u, v), hu, hv, huv.symm⟩
  choose p hp₁ hp₂ hp_eq using hdecomp
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, hp₁, hp₂, Finset.sum_congr rfl fun i _ ↦ by rw [hp_eq i]⟩

/-- For a globally convex differentiable function on `Vec n`, `∂φ(x) = {∇φ(x)}`. -/
theorem hilbertSubdiff_eq_singleton_gradient {n : ℕ} {φ : Vec n → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) (x : Vec n) :
    Optimization.hilbertSubdiff φ x = {∇ φ x} := by
  have hd : ∀ z : Vec n, HasFDerivAt φ (innerSL ℝ (∇ φ z)) z := fun z ↦ by
    have hg := (hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt)
    convert hg using 1; ext w; simp
  ext s; rw [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ Optimization.mem_hilbertSubdiff_iff.mpr
    (hconv.add_inner_le_of_hasFDerivAt (hd x))⟩
  have hmin := (Optimization.mem_hilbertSubdiff_iff_isMinOn_sub.mp hs).isLocalMin Filter.univ_mem
  have heval := DFunLike.congr_fun
    (hmin.hasFDerivAt_eq_zero ((hd x).sub (innerSL ℝ s).hasFDerivAt)) (∇ φ x - s)
  simp only [sub_apply, innerSL_apply_apply, zero_apply, ← inner_sub_left,
    real_inner_self_eq_norm_sq] at heval
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (∇ φ x - s)]))).symm

/-- Zero Lipschitz gradient constant implies constant gradient. -/
theorem gradient_eq_of_lipschitz_zero {n : ℕ} {φ : Vec n → ℝ}
    (hlip : ∀ x y : Vec n, ‖∇ φ x - ∇ φ y‖ ≤ 0 * ‖x - y‖) (x y : Vec n) :
    ∇ φ x = ∇ φ y := by
  have hle := hlip x y; rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Nesterov gradient co-coercivity for a globally convex function on `Vec n` with `L`-Lipschitz
gradient (`0 < L`). -/
theorem cocoercive_of_convex_lipschitz_grad {n : ℕ} {φ : Vec n → ℝ} {L : ℝ}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hlip : ∀ x y : Vec n, ‖∇ φ x - ∇ φ y‖ ≤ L * ‖x - y‖) (x y : Vec n) :
    1 / (2 * L) * ‖∇ φ x - ∇ φ y‖ ^ 2 ≤ φ x - φ y - ⟪∇ φ y, x - y⟫_ℝ := by
  have hd : ∀ z : Vec n, HasFDerivAt φ (innerSL ℝ (∇ φ z)) z := fun z ↦ by
    have hg := hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt
    convert hg using 1; ext w; simp
  have hsmooth : TauCeti.HasLipschitzGrad L φ (∇ φ) := ⟨hL.le, hd, hlip⟩
  exact TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hd
    hsmooth.apply_le_add_inner_add_div_norm_sq y x

/-! ### 2. Examples Satisfying Bounded Objective Gradient Growth (Examples 1 and 2) -/

/-- Nonsmooth Lipschitz composite functions satisfy `HasBoundedObjGrad` with `L = 0` and
`B^2 = (2 / N) * ∑ i, (B_f i ^ 2 + B_g i ^ 2)`. -/
theorem example1_lipschitz_satisfies_boundedObjGrad {n N : ℕ} {Y : Set (Vec n)}
    {f g : Fin N → Vec n → ℝ} {B_f B_g : Fin N → ℝ} {Fstar B : ℝ}
    (hBf : ∀ i, Optimization.HasBoundedSubgradOn Y (f i) (B_f i))
    (hBg : ∀ i, Optimization.HasBoundedSubgradOn Y (g i) (B_g i))
    (hB₀ : 0 ≤ B) (hB : B ^ 2 = (2 / (N : ℝ)) * ∑ i : Fin N, (B_f i ^ 2 + B_g i ^ 2)) :
    HasBoundedObjGrad Y f g Fstar B 0 := by
  rw [hasBoundedObjGrad_def]
  refine ⟨hB₀, le_rfl, fun x hx df dg hdf hdg ↦ ?_⟩
  rw [zero_mul, add_zero, hB]
  have hterm : ∀ i : Fin N, ‖df i + dg i‖ ^ 2 ≤ 2 * (B_f i ^ 2 + B_g i ^ 2) := fun i ↦ by
    have hdf_sq := pow_le_pow_left₀ (norm_nonneg _) (hBf i x hx (df i) (hdf i)) 2
    have hdg_sq := pow_le_pow_left₀ (norm_nonneg _) (hBg i x hx (dg i) (hdg i)) 2
    linarith [norm_add_sq_le_two_mul_add_sq (df i) (dg i)]
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i) (by positivity : (0 : ℝ) ≤ 1 / N)
  rw [← Finset.mul_sum] at hmul
  exact hmul.trans_eq (by ring)

/-- Smooth plus nonsmooth composite functions satisfy `HasBoundedObjGrad` on a bounded domain `Y`
with `L = 4 * (⨆ i, L_fi i)` and
`B^2 = 4 * B_g^2 + 4 * ((1 / N) * ∑ i, ‖∇(f i) xBar‖^2 + D * L_f * ‖sBar‖)`. -/
theorem example2_smooth_satisfies_boundedObjGrad {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {L_fi : Fin N → ℝ} {B_g D Fstar : ℝ} {xBar sBar : Vec n} {B L : ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    (hLfi : ∀ i, 0 ≤ L_fi i) (hf_lip : ∀ i x y, ‖∇ (f i) x - ∇ (f i) y‖ ≤ L_fi i * ‖x - y‖)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hBg : ∀ i, Optimization.HasBoundedSubgradOn Y (g i) B_g)
    (hD : ∀ x ∈ Y, ∀ y ∈ Y, ‖x - y‖ ≤ D)
    (hxBar : xBar ∈ optimalSet Y f g h Fstar)
    (hsBar : sBar ∈ Optimization.hilbertSubdiff (objFun f g) xBar)
    (hB₀ : 0 ≤ B) (hL : L = 4 * (⨆ i : Fin N, L_fi i))
    (hB : B ^ 2 = 4 * B_g ^ 2 + 4 * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
      D * (⨆ i : Fin N, L_fi i) * ‖sBar‖)) :
    HasBoundedObjGrad Y f g Fstar B L := by
  set L_f : ℝ := ⨆ i : Fin N, L_fi i
  have hLf_ge : ∀ i : Fin N, L_fi i ≤ L_f := le_ciSup (Finite.bddAbove_range L_fi)
  have hLf_nn : 0 ≤ L_f := (hLfi 0).trans (hLf_ge 0)
  have hxBar_Y : xBar ∈ Y := ((mem_optimalSet_iff.mp hxBar).1).1
  have hF_xBar : objFun f g xBar = Fstar := (mem_optimalSet_iff.mp hxBar).2.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hobj_eq : objFun f g = fun z ↦ ∑ i : Fin N, (1 / (N : ℝ)) * (f i z + g i z) :=
    funext fun z ↦ by rw [objFun_apply, Finset.mul_sum]
  rw [hobj_eq] at hsBar
  obtain ⟨dfBar, dgBar, hdfBar, hdgBar, hsBar_eq⟩ :=
    mem_hilbertSubdiff_weighted_comp_sum hf_conv hg_conv (fun _ ↦ by positivity) hsBar
  have hdfBar_eq : ∀ i, dfBar i = ∇ (f i) xBar := fun i ↦ by
    simpa [hilbertSubdiff_eq_singleton_gradient (hf_conv i) (hf_diff i) xBar] using hdfBar i
  rw [hasBoundedObjGrad_def]
  refine ⟨hB₀, by rw [hL]; positivity, fun x hx df dg hdf hdg ↦ ?_⟩
  have hdf_eq : ∀ i, df i = ∇ (f i) x := fun i ↦ by
    simpa [hilbertSubdiff_eq_singleton_gradient (hf_conv i) (hf_diff i) x] using hdf i
  have hgrad_diff : ∀ i : Fin N, ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2 ≤
      2 * L_f * (f i x + g i x - (f i xBar + g i xBar) - ⟪dfBar i + dgBar i, x - xBar⟫_ℝ) := by
    intro i
    have hg_sub : 0 ≤ g i x - g i xBar - ⟪dgBar i, x - xBar⟫_ℝ := by
      linarith [Optimization.mem_hilbertSubdiff_iff.mp (hdgBar i) x]
    have hf_sub : 0 ≤ f i x - f i xBar - ⟪∇ (f i) xBar, x - xBar⟫_ℝ := by
      have hmem : ∇ (f i) xBar ∈ Optimization.hilbertSubdiff (f i) xBar := by
        rw [hilbertSubdiff_eq_singleton_gradient (hf_conv i) (hf_diff i) xBar]; rfl
      linarith [Optimization.mem_hilbertSubdiff_iff.mp hmem x]
    have hf_coco : ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2 ≤
        2 * L_f * (f i x - f i xBar - ⟪∇ (f i) xBar, x - xBar⟫_ℝ) := by
      rcases eq_or_lt_of_le (hLfi i) with h0 | hpos
      · rw [gradient_eq_of_lipschitz_zero (fun u v ↦ h0 ▸ hf_lip i u v) x xBar, sub_self,
          norm_zero, sq, zero_mul]
        exact mul_nonneg (by positivity) hf_sub
      · have hc := mul_le_mul_of_nonneg_left (cocoercive_of_convex_lipschitz_grad hpos
          (hf_conv i) (hf_diff i) (hf_lip i) x xBar) (by positivity : 0 ≤ 2 * L_fi i)
        have hleft : 2 * L_fi i * (1 / (2 * L_fi i) * ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2) =
            ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2 := by field_simp [hpos.ne']
        exact (hleft ▸ hc).trans (mul_le_mul_of_nonneg_right (by linarith [hLf_ge i]) hf_sub)
    rw [hdfBar_eq i, inner_add_left]; nlinarith
  have hsum_diff : (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2 ≤
      2 * L_f * (objFun f g x - Fstar) + 2 * D * L_f * ‖sBar‖ := by
    have hmul := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hgrad_diff i)
      (by positivity : 0 ≤ 1 / (N : ℝ))
    have hrhs : (1 / (N : ℝ)) * ∑ i : Fin N,
        2 * L_f * (f i x + g i x - (f i xBar + g i xBar) - ⟪dfBar i + dgBar i, x - xBar⟫_ℝ) =
        2 * L_f * (objFun f g x - objFun f g xBar - ⟪sBar, x - xBar⟫_ℝ) := by
      rw [← Finset.mul_sum, mul_left_comm (1 / (N : ℝ)) (2 * L_f)]; congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub, mul_sub,
        ← objFun_apply, ← objFun_apply, hsBar_eq]; congr 1
      rw [Finset.mul_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hrhs, hF_xBar] at hmul
    have hcs : -⟪sBar, x - xBar⟫_ℝ ≤ D * ‖sBar‖ :=
      calc -⟪sBar, x - xBar⟫_ℝ = ⟪-sBar, x - xBar⟫_ℝ := (inner_neg_left _ _).symm
        _ ≤ ‖-sBar‖ * ‖x - xBar‖ := real_inner_le_norm (-sBar) (x - xBar)
        _ = ‖sBar‖ * ‖x - xBar‖ := by rw [norm_neg]
        _ ≤ ‖sBar‖ * D := mul_le_mul_of_nonneg_left (hD x hx xBar hxBar_Y) (norm_nonneg _)
        _ = D * ‖sBar‖ := mul_comm _ _
    nlinarith
  have hpointwise : ∀ i : Fin N, ‖df i + dg i‖ ^ 2 ≤
      2 * ‖∇ (f i) x - ∇ (f i) xBar‖ ^ 2 + 4 * B_g ^ 2 + 4 * ‖∇ (f i) xBar‖ ^ 2 := fun i ↦ by
    rw [hdf_eq i, show ∇ (f i) x + dg i = (∇ (f i) x - ∇ (f i) xBar) + (dg i + ∇ (f i) xBar) by
      abel]
    linarith [norm_add_sq_le_two_mul_add_sq (∇ (f i) x - ∇ (f i) xBar) (dg i + ∇ (f i) xBar),
      norm_add_sq_le_two_mul_add_sq (dg i) (∇ (f i) xBar),
      pow_le_pow_left₀ (norm_nonneg _) (hBg i x hx (dg i) (hdg i)) 2]
  have hsum_all := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpointwise i) (by positivity : 0 ≤ 1 / (N : ℝ))
  have hconst_avg : (1 / (N : ℝ)) * ∑ _ : Fin N, (4 * B_g ^ 2) = 4 * B_g ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, hconst_avg,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  rw [hB, hL]
  change _ ≤ 4 * B_g ^ 2 + 4 * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
      D * L_f * ‖sBar‖) + 4 * L_f * (objFun f g x - Fstar)
  linarith

/-- Supremum-over-`optimalSet` smooth-plus-nonsmooth bounded gradient growth bound: when
`optimalSet Y f g h Fstar` is nonempty and `(1 / N) ∑ i, ‖∇(f i) xBar‖^2 + D * L_f * ‖sBar‖` is
bounded above over pairs `(xBar, sBar)` with `xBar ∈ optimalSet Y f g h Fstar` and
`sBar ∈ ∂F(xBar)`, `HasBoundedObjGrad` holds with `L = 4 * (⨆ i, L_fi i)` and
`(4 / N) ∑ i, B_g^2 + 4 * sSup S`. -/
theorem example2_smooth_satisfies_boundedObjGrad_sSup {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {L_fi : Fin N → ℝ} {B_g D Fstar B L : ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    (hLfi : ∀ i, 0 ≤ L_fi i) (hf_lip : ∀ i x y, ‖∇ (f i) x - ∇ (f i) y‖ ≤ L_fi i * ‖x - y‖)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hBg : ∀ i, Optimization.HasBoundedSubgradOn Y (g i) B_g)
    (hD : ∀ x ∈ Y, ∀ y ∈ Y, ‖x - y‖ ≤ D)
    (hopt_ne : (optimalSet Y f g h Fstar).Nonempty)
    (hbdd_sup : BddAbove {r : ℝ | ∃ xBar ∈ optimalSet Y f g h Fstar,
      ∃ sBar ∈ Optimization.hilbertSubdiff (objFun f g) xBar,
        r = (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
          D * (⨆ i : Fin N, L_fi i) * ‖sBar‖})
    (hB₀ : 0 ≤ B) (hL : L = 4 * (⨆ i : Fin N, L_fi i))
    (hB : B ^ 2 = (4 / (N : ℝ)) * (∑ _ : Fin N, B_g ^ 2) +
      4 * sSup {r : ℝ | ∃ xBar ∈ optimalSet Y f g h Fstar,
        ∃ sBar ∈ Optimization.hilbertSubdiff (objFun f g) xBar,
          r = (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
            D * (⨆ i : Fin N, L_fi i) * ‖sBar‖}) :
    HasBoundedObjGrad Y f g Fstar B L := by
  obtain ⟨xBar, hxBar⟩ := hopt_ne
  have hF_conv : ConvexOn ℝ Set.univ (objFun f g) := by
    have hsum := Optimization.convexOn_finset_sum_mul convex_univ Finset.univ
      (fun _ _ ↦ zero_le_one) (fun i _ ↦ (hf_conv i).add (hg_conv i))
    convert hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) using 1
    ext x; simp [objFun_apply]
  set sBar := canonicalSubgrad (objFun f g) xBar
  have hsBar : sBar ∈ Optimization.hilbertSubdiff (objFun f g) xBar :=
    canonicalSubgrad_mem_hilbertSubdiff hF_conv xBar
  set r₀ : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
    D * (⨆ i : Fin N, L_fi i) * ‖sBar‖
  have hD_nn : 0 ≤ D := by
    have hxY : xBar ∈ Y := ((mem_optimalSet_iff.mp hxBar).1).1
    simpa using hD xBar hxY xBar hxY
  have hLf_nn : 0 ≤ ⨆ i : Fin N, L_fi i :=
    (hLfi 0).trans (le_ciSup (Finite.bddAbove_range L_fi) 0)
  have hr₀_nn : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  set B₀ : ℝ := Real.sqrt (4 * B_g ^ 2 + 4 * r₀)
  have hbase := example2_smooth_satisfies_boundedObjGrad hf_conv hf_diff hLfi hf_lip hg_conv hBg
    hD hxBar hsBar (Real.sqrt_nonneg _) hL (Real.sq_sqrt (by positivity))
  rw [hasBoundedObjGrad_def] at hbase ⊢
  refine ⟨hB₀, hbase.2.1, fun x hx df dg hdf hdg ↦ (hbase.2.2 x hx df dg hdf hdg).trans ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hconst : (4 / (N : ℝ)) * (∑ _ : Fin N, B_g ^ 2) = 4 * B_g ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hle_sup : r₀ ≤ sSup {r : ℝ | ∃ xBar ∈ optimalSet Y f g h Fstar,
      ∃ sBar ∈ Optimization.hilbertSubdiff (objFun f g) xBar,
        r = (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) xBar‖ ^ 2 +
          D * (⨆ i : Fin N, L_fi i) * ‖sBar‖} :=
    le_csSup hbdd_sup ⟨xBar, hxBar, sBar, hsBar, rfl⟩
  rw [Real.sq_sqrt (by positivity), hB, hconst]
  linarith

/-! ### 3. Stochastic Reformulation Equivalence (Lemma 3.1) -/

/-- Unbiasedness of each stochastic component `stochComponent φ (zeta ω₁) x`. -/
theorem integral_stochComponent {n N : ℕ} {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    (hzeta : ∀ i : Fin N, ∫ ω₁, zeta ω₁ i ∂P₁ = 1) (φ : Fin N → Vec n → ℝ) (x : Vec n) :
    ∫ ω₁, stochComponent φ (zeta ω₁) x ∂P₁ = (1 / (N : ℝ)) * ∑ i : Fin N, φ i x := by
  simp only [stochComponent_apply]
  rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, hzeta i, one_mul])

/-- Unbiasedness of the stochastic composite objective `stochObj f g (zeta ω₁) x`. -/
theorem integral_stochObj {n N : ℕ} {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    (hzeta : ∀ i : Fin N, ∫ ω₁, zeta ω₁ i ∂P₁ = 1) (f g : Fin N → Vec n → ℝ) (x : Vec n) :
    ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁ = objFun f g x := by
  simp only [stochObj_apply]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_stochComponent hzeta f x,
    integral_stochComponent hzeta g x, ← mul_add, ← Finset.sum_add_distrib, objFun_apply]

/-- Integrating a samplewise subgradient of `stochObj` yields a subgradient of `objFun`. -/
theorem integral_stochObj_subgrad_mem_hilbertSubdiff {n N : ℕ} {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    (hzeta : IsUnbiasedObjSample P₁ zeta) {f g : Fin N → Vec n → ℝ} {x : Vec n} {s : Ω₁ → Vec n}
    (hs : ∀ ω₁, s ω₁ ∈ Optimization.hilbertSubdiff (stochObj f g (zeta ω₁)) x) :
    (∫ ω₁, s ω₁ ∂P₁) ∈ Optimization.hilbertSubdiff (objFun f g) x := by
  rw [isUnbiasedObjSample_def] at hzeta
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  have hint := integral_mono (Integrable.of_finite : Integrable _ P₁) Integrable.of_finite
    (fun ω₁ ↦ Optimization.mem_hilbertSubdiff_iff.mp (hs ω₁) y)
  have hinner : ∫ ω₁, ⟪s ω₁, y - x⟫_ℝ ∂P₁ = ⟪∫ ω₁, s ω₁ ∂P₁, y - x⟫_ℝ := by
    rw [show (fun ω₁ ↦ ⟪s ω₁, y - x⟫_ℝ) = fun ω₁ ↦ (innerSL ℝ (y - x)) (s ω₁) from
      funext fun _ ↦ by rw [innerSL_apply_apply, real_inner_comm],
      (innerSL ℝ (y - x)).integral_comp_comm Integrable.of_finite,
      innerSL_apply_apply, real_inner_comm]
  rwa [integral_add Integrable.of_finite Integrable.of_finite, integral_stochObj hzeta.2 f g x,
    integral_stochObj hzeta.2 f g y, hinner] at hint

private lemma ae_iff_forall_measureReal_pos {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p : Ω → Prop} :
    (∀ᵐ ω ∂P, p ω) ↔ ∀ ω, 0 < P.real {ω} → p ω := by
  rw [ae_iff_of_countable]
  refine forall_congr' fun ω ↦ ?_
  rw [show (0 < P.real {ω} ↔ P {ω} ≠ 0) from by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, measure_lt_top P {ω}⟩⟩]

/-- Equivalence between deterministic constraints and `P₂`-a.e. stochastic constraints. -/
theorem forall_constr_le_zero_iff_ae_stochConstr {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₂ : Measure Ω₂} [IsFiniteMeasure P₂] {xi : Ω₂ → Fin m → ℝ}
    (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j) (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂)
    (h : Fin m → Vec n → ℝ) (x : Vec n) :
    (∀ j : Fin m, h j x ≤ 0) ↔ (∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0) := by
  refine ⟨fun hx ↦ Filter.Eventually.of_forall fun ω₂ ↦
    stochConstr_le_iff.mpr fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hxi_nn ω₂ j) (hx j),
    fun hae j ↦ ?_⟩
  have hint : ∫ ω₂, xi ω₂ j * h j x ∂P₂ ≤ ∫ _ : Ω₂, (0 : ℝ) ∂P₂ :=
    integral_mono_ae Integrable.of_finite (integrable_zero _ _ _)
      (hae.mono fun ω₂ hω₂ ↦ (le_stochConstr h (xi ω₂) x j).trans hω₂)
  rw [integral_mul_const, integral_zero] at hint
  by_contra hgt; push Not at hgt; linarith [mul_pos (hxi_pos j) hgt]

/-- Pointwise support characterization of deterministic feasibility on `{ω₂ | 0 < P₂.real {ω₂}}`. -/
theorem forall_constr_le_zero_iff_pos_stochConstr {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₂ : Measure Ω₂} [IsFiniteMeasure P₂] {xi : Ω₂ → Fin m → ℝ}
    (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j) (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂)
    (h : Fin m → Vec n → ℝ) (x : Vec n) :
    (∀ j : Fin m, h j x ≤ 0) ↔ ∀ ω₂, 0 < P₂.real {ω₂} → stochConstr h (xi ω₂) x ≤ 0 := by
  rw [forall_constr_le_zero_iff_ae_stochConstr hxi_nn hxi_pos h x, ae_iff_forall_measureReal_pos]

/-- Equivalence between deterministic and stochastic expectations, feasibility (`P₂`-a.e. and
on `{ω₂ | 0 < P₂.real {ω₂}}`), feasible sets, optimal values, and optimal solution sets. -/
theorem stochastic_reformulation_equiv {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {zeta : Ω₁ → Fin N → ℝ} {xi : Ω₂ → Fin m → ℝ}
    (hzeta : ∀ i : Fin N, ∫ ω₁, zeta ω₁ i ∂P₁ = 1)
    (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j) (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂)
    (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ) :
    (∀ x : Vec n, ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁ = objFun f g x) ∧
    (∀ x : Vec n, (∀ j, h j x ≤ 0) ↔ (∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0)) ∧
    (∀ x : Vec n, (∀ j, h j x ≤ 0) ↔
      (∀ ω₂, 0 < P₂.real {ω₂} → stochConstr h (xi ω₂) x ≤ 0)) ∧
    ({x ∈ Y | ∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0} = feasibleSet Y h) ∧
    (sInf ((fun x ↦ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁) ''
        {x ∈ Y | ∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0}) =
      sInf (objFun f g '' feasibleSet Y h)) ∧
    (∀ Fstar : ℝ,
      {xStar ∈ Y | (∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) xStar ≤ 0) ∧
        ∫ ω₁, stochObj f g (zeta ω₁) xStar ∂P₁ = Fstar ∧
        ∀ x ∈ Y, (∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0) →
          Fstar ≤ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁} =
      optimalSet Y f g h Fstar) := by
  have hobj := integral_stochObj hzeta f g
  have hfeas_ae := forall_constr_le_zero_iff_ae_stochConstr hxi_nn hxi_pos h
  have hset : {x ∈ Y | ∀ᵐ ω₂ ∂P₂, stochConstr h (xi ω₂) x ≤ 0} = feasibleSet Y h := by
    ext x; rw [Set.mem_ofPred_eq, mem_feasibleSet_iff, hfeas_ae x]
  refine ⟨hobj, hfeas_ae, forall_constr_le_zero_iff_pos_stochConstr hxi_nn hxi_pos h, hset, ?_,
    fun Fstar ↦ ?_⟩
  · rw [hset, show (fun x ↦ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁) = objFun f g from funext hobj]
  · ext xStar
    simp only [Set.mem_ofPred_eq, mem_optimalSet_iff, isOptimalSol_iff, mem_feasibleSet_iff, hobj,
      ← hfeas_ae]; tauto

/-! ### 4. Properties of the Stochastic Problem (Lemmas 3.2–3.4 and Optimal Subgradient Bound) -/

/-- Pointwise squared-norm bound for any subgradient of `stochObj f g zeta` at `x ∈ Y`. -/
theorem stochObj_subgrad_norm_sq_le {n N : ℕ} {Y : Set (Vec n)}
    {f g : Fin N → Vec n → ℝ} {Fstar B L : ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) {zeta : Fin N → ℝ} (hzeta_nn : ∀ i, 0 ≤ zeta i)
    {x : Vec n} (hx : x ∈ Y) {s : Vec n}
    (hs : s ∈ Optimization.hilbertSubdiff (stochObj f g zeta) x) :
    ‖s‖ ^ 2 ≤ ((∑ i : Fin N, (zeta i) ^ 2) / (N : ℝ)) *
      (B ^ 2 + L * (objFun f g x - Fstar)) := by
  rw [hasBoundedObjGrad_def] at hbdd
  have hstoch_eq : stochObj f g zeta =
      fun z ↦ ∑ i : Fin N, ((1 / (N : ℝ)) * zeta i) * (f i z + g i z) := funext fun z ↦ by
    rw [stochObj_apply, stochComponent_apply, stochComponent_apply, ← mul_add,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hstoch_eq] at hs
  obtain ⟨df, dg, hdf, hdg, rfl⟩ := mem_hilbertSubdiff_weighted_comp_sum hf hg
    (fun i ↦ mul_nonneg (by positivity) (hzeta_nn i)) hs
  have htri : ‖∑ i : Fin N, ((1 / (N : ℝ)) * zeta i) • (df i + dg i)‖ ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, zeta i * ‖df i + dg i‖ := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (hzeta_nn i)), mul_assoc]
  have hsq1 : ‖∑ i : Fin N, ((1 / (N : ℝ)) * zeta i) • (df i + dg i)‖ ^ 2 ≤
      ((∑ i : Fin N, (zeta i) ^ 2) / (N : ℝ)) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, ‖df i + dg i‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2; rw [mul_pow] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (sum_mul_sq_le_sq_mul_sq Finset.univ zeta (fun i ↦ ‖df i + dg i‖)) (sq_nonneg _))).trans_eq
      (by ring)
  exact hsq1.trans (mul_le_mul_of_nonneg_left (hbdd.2.2 x hx df dg hdf hdg)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)))

/-- Stochastic bounded gradient growth: for every `x ∈ Y` and `s(ω₁) ∈ ∂_x F(x, ζ(ω₁))`,
`𝔼[‖s(ω₁)‖^2] ≤ B_cal^2 + L_cal * (F(x) - F^*)`. -/
theorem stochObj_bounded_grad {n N : ℕ} {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {Fstar B L : ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hzeta : IsUnbiasedObjSample P₁ zeta)
    {x : Vec n} (hx : x ∈ Y) {s : Ω₁ → Vec n}
    (hs : ∀ ω₁, s ω₁ ∈ Optimization.hilbertSubdiff (stochObj f g (zeta ω₁)) x) :
    ∫ ω₁, ‖s ω₁‖ ^ 2 ∂P₁ ≤
      (((∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) / (N : ℝ)) * B ^ 2) +
      (((∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) / (N : ℝ)) * L) * (objFun f g x - Fstar) := by
  rw [isUnbiasedObjSample_def] at hzeta
  have hint := integral_mono (Integrable.of_finite : Integrable _ P₁) Integrable.of_finite
    (fun ω₁ ↦ stochObj_subgrad_norm_sq_le hf hg hbdd (hzeta.1 ω₁) hx (hs ω₁))
  rw [integral_mul_const, integral_div] at hint; linarith

/-- Optimal-point subgradient norm bound: for `xStar ∈ optimalSet Y f g h Fstar` and
`sStar ∈ ∂F(xStar)`, `‖sStar‖ ^ 2 ≤ B ^ 2`. -/
theorem optPoint_grad_norm_sq_le {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L : ℝ} {xStar sStar : Vec n}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hsStar : sStar ∈ Optimization.hilbertSubdiff (objFun f g) xStar) :
    ‖sStar‖ ^ 2 ≤ B ^ 2 := by
  rw [hasBoundedObjGrad_def] at hbdd
  have hxStar_Y : xStar ∈ Y := ((mem_optimalSet_iff.mp hxStar).1).1
  have hF_xStar : objFun f g xStar = Fstar := (mem_optimalSet_iff.mp hxStar).2.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [show objFun f g = fun z ↦ ∑ i : Fin N, (1 / (N : ℝ)) * (f i z + g i z) from
    funext fun z ↦ by rw [objFun_apply, Finset.mul_sum]] at hsStar
  obtain ⟨df, dg, hdf, hdg, rfl⟩ := mem_hilbertSubdiff_weighted_comp_sum hf hg
    (fun _ ↦ by positivity) hsStar
  have htri : ‖∑ i : Fin N, (1 / (N : ℝ)) • (df i + dg i)‖ ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, 1 * ‖df i + dg i‖ := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
  have hsq : ‖∑ i : Fin N, (1 / (N : ℝ)) • (df i + dg i)‖ ^ 2 ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖df i + dg i‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2; rw [mul_pow] at h1
    have hcs := sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
      (fun i ↦ ‖df i + dg i‖)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    exact (h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))).trans_eq
      (by field_simp [hN_pos.ne'])
  have hb := hbdd.2.2 xStar hxStar_Y df dg hdf hdg
  rw [hF_xStar, sub_self, mul_zero, add_zero] at hb
  exact hsq.trans hb

/-- Norm bound on optimal subgradients `‖sStar‖ ≤ B`. -/
theorem optPoint_grad_norm_le {n N m : ℕ} [NeZero N]
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L : ℝ} {xStar sStar : Vec n}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hsStar : sStar ∈ Optimization.hilbertSubdiff (objFun f g) xStar) :
    ‖sStar‖ ≤ B := by
  have hB₀ : 0 ≤ B := (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).1
  nlinarith [optPoint_grad_norm_sq_le hf hg hbdd hxStar hsStar, norm_nonneg sStar]

/-- Preservation of subgradient `μ`-strong convexity on the expected stochastic objective: if
`objFun f g` satisfies `HasStrongConvexSubgradOn Y μ` and `∀ i, ∫ ω₁, zeta ω₁ i ∂P₁ = 1`, then
`fun x ↦ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁` satisfies `HasStrongConvexSubgradOn Y μ` with the
same modulus `μ`. -/
theorem stochObj_expectation_strongConvex {n N : ℕ} {Ω₁ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {zeta : Ω₁ → Fin N → ℝ}
    (hzeta : ∀ i : Fin N, ∫ ω₁, zeta ω₁ i ∂P₁ = 1) {Y : Set (Vec n)} {μ : ℝ}
    {f g : Fin N → Vec n → ℝ} :
    HasStrongConvexSubgradOn Y μ (fun x ↦ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁) ↔
      HasStrongConvexSubgradOn Y μ (objFun f g) := by
  rw [show (fun x ↦ ∫ ω₁, stochObj f g (zeta ω₁) x ∂P₁) = objFun f g from
    funext (integral_stochObj hzeta f g)]

/-- Pointwise supremum representation of `stochConstr` via `Optimization.supEnvelope`. -/
theorem stochConstr_eq_supEnvelope {n m : ℕ} (h : Fin m → Vec n → ℝ) (xi : Fin m → ℝ) :
    stochConstr h xi =
      Optimization.supEnvelope (Set.univ : Set (Fin m)) (fun j x ↦ xi j * h j x) := by
  ext x; rw [stochConstr_apply, Optimization.supEnvelope_def, Set.image_univ, sSup_range]

/-- Bounded subgradients of `stochConstr h xi` on `Y` via the compact Danskin theorem. -/
theorem stochConstr_bounded_subgrad {n m : ℕ} [NeZero m]
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} {B_h xi : Fin m → ℝ} {xiBar : ℝ}
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j)) (hBh : HasBoundedConstrSubgrad Y h B_h)
    (hxi : ∀ j, 0 ≤ xi j ∧ xi j ≤ xiBar) {x : Vec n} (hx : x ∈ Y) {s : Vec n}
    (hs : s ∈ Optimization.hilbertSubdiff (stochConstr h xi) x) :
    ‖s‖ ≤ xiBar * (⨆ j : Fin m, B_h j) := by
  rw [hasBoundedConstrSubgrad_def] at hBh
  have hP_ne : (Set.univ : Set (Fin m)).Nonempty := ⟨0, Set.mem_univ 0⟩
  have hconv_Φ : ∀ j ∈ (Set.univ : Set (Fin m)), ConvexOn ℝ Set.univ (fun z ↦ xi j * h j z) :=
    fun j _ ↦ by simpa only [smul_eq_mul] using (hh_conv j).smul (hxi j).1
  rw [stochConstr_eq_supEnvelope, Optimization.hilbertSubdiff_def,
    Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne isCompact_univ hconv_Φ
      (fun _ ↦ continuous_of_discreteTopology.continuousOn) x] at hs
  set M : ℝ := xiBar * (⨆ j : Fin m, B_h j)
  have hmem_ball : s ∈ Metric.closedBall (0 : Vec n) M := by
    refine convexHull_min ?_ (convex_closedBall (0 : Vec n) M) hs
    intro g hg; obtain ⟨j, _, hgj⟩ := Set.mem_iUnion₂.1 hg
    rw [Optimization.subdifferential_innerₗ_const_mul (hxi j).1 (hh_conv j)
      (hh_conv j).locallyLipschitz.continuous.continuousAt] at hgj
    rcases hgj with ⟨dh, hdh, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hxi j).1]
    have hxiBar_nn : 0 ≤ xiBar := (hxi 0).1.trans (hxi 0).2
    exact (mul_le_mul (hxi j).2 ((hBh j).2 x hx dh hdh) (norm_nonneg _) hxiBar_nn).trans
      (mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range B_h) j) hxiBar_nn)
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem_ball

/-- Strict positivity of `⨅ j, ∫ ω₂, (xi ω₂ j)^2 ∂P₂` under nonnegative weights with strictly
positive expectations `∀ j, 0 < ∫ ω₂, xi ω₂ j ∂P₂`. -/
theorem iInf_secondMoment_constrSample_pos {m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {xi : Ω₂ → Fin m → ℝ}
    (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂) :
    0 < ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂ := by
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin m ↦ ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂)
  rw [← hj₀]
  have hpos_int : 0 < ∫ ω₂, xi ω₂ j₀ ∂P₂ := hxi_pos j₀
  rw [integral_fintype Integrable.of_finite] at hpos_int
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul] at hpos_int ⊢
  by_contra hle; push Not at hle
  have hall_zero : ∀ ω₂ : Ω₂, P₂.real {ω₂} * (xi ω₂ j₀) ^ 2 = 0 := fun ω₂ ↦ by
    have hnn : ∀ ω : Ω₂, 0 ≤ P₂.real {ω} * (xi ω j₀) ^ 2 :=
      fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
    exact le_antisymm ((Finset.single_le_sum (fun ω _ ↦ hnn ω) (Finset.mem_univ ω₂)).trans hle)
      (hnn ω₂)
  have hsum_zero : ∑ ω₂ : Ω₂, P₂.real {ω₂} * xi ω₂ j₀ = 0 := Finset.sum_eq_zero fun ω₂ _ ↦ by
    rcases mul_eq_zero.mp (hall_zero ω₂) with hp0 | hsq0
    · rw [hp0, zero_mul]
    · rw [sq_eq_zero_iff.mp hsq0, mul_zero]
  linarith

/-- Stochastic Hölderian growth condition for general nonnegative weights `ξ ≥ 0` with
`∀ j, 0 < 𝔼[ξ^j]`, with constant `c = cbar / (⨅ j, ∫ ω₂, (xi ω₂ j)^2 ∂P₂)`. -/
theorem stochConstr_holderian_growth {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {xi : Ω₂ → Fin m → ℝ}
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} {cbar q : ℝ}
    (hhg : HasHolderianGrowth Y h cbar q)
    (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j) (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂)
    {y : Vec n} (hy : y ∈ Y) :
    (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      (cbar / (⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂)) *
        ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ := by
  have hden_pos := iInf_secondMoment_constrSample_pos hxi_pos
  rw [hasHolderianGrowth_def] at hhg
  obtain ⟨jStar, hjStar⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin m ↦ h j y)
  have hpt : ∀ ω₂ : Ω₂,
      (xi ω₂ jStar) ^ 2 * (max 0 (maxConstr h y)) ^ 2 ≤
        (max 0 (stochConstr h (xi ω₂) y)) ^ 2 := fun ω₂ ↦ by
    rw [maxConstr_def, ← hjStar]
    have hnn : 0 ≤ xi ω₂ jStar := hxi_nn ω₂ jStar
    have h1 : xi ω₂ jStar * max 0 (h jStar y) = max 0 (xi ω₂ jStar * h jStar y) := by
      simpa [mul_zero] using mul_max_of_nonneg (0 : ℝ) (h jStar y) hnn
    have h2 := h1.trans_le (max_le_max_left 0 (le_stochConstr h (xi ω₂) y jStar))
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hnn (le_max_left 0 _)) h2 2
  have hint := integral_mono (Integrable.of_finite : Integrable _ P₂) Integrable.of_finite hpt
  rw [integral_mul_const] at hint
  have hlow := (mul_le_mul_of_nonneg_right
    (ciInf_le (Finite.bddBelow_range (fun j : Fin m ↦ ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂)) jStar)
    (sq_nonneg _)).trans hint
  have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg hhg.1.le hden_pos.le)
  have hcancel : (cbar / (⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂)) *
      ((⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂) * (max 0 (maxConstr h y)) ^ 2) =
      cbar * (max 0 (maxConstr h y)) ^ 2 := by field_simp [hden_pos.ne']
  exact (hhg.2.2 y hy).trans (hcancel ▸ hmul)

/-- Stochastic Hölderian growth condition for `{0, 1}`-valued constraint weights
`(xi ω₂ j)^2 = xi ω₂ j`, giving `c = cbar / (⨅ j, ∫ ω₂, xi ω₂ j ∂P₂)`. -/
theorem stochConstr_holderian_growth_idempotent {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {xi : Ω₂ → Fin m → ℝ}
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} {cbar q : ℝ}
    (hhg : HasHolderianGrowth Y h cbar q)
    (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j) (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂)
    (hidemp : ∀ ω₂ j, (xi ω₂ j) ^ 2 = xi ω₂ j) {y : Vec n} (hy : y ∈ Y) :
    (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      (cbar / (⨅ j : Fin m, ∫ ω₂, xi ω₂ j ∂P₂)) *
        ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ := by
  have heq : (fun j : Fin m ↦ ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂) = fun j ↦ ∫ ω₂, xi ω₂ j ∂P₂ :=
    funext fun j ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ hidemp ω₂ j)
  simpa only [heq] using stochConstr_holderian_growth hhg hxi_nn hxi_pos hy

/-! ### 5. Proper Subset Samplings, Partition Sampling & Nice Sampling (Theorem 3.5) -/

/-- Any proper subset sampling (`∀ i, 0 < subsetInclusionProb P i`) defines an admissible objective
sampling vector `objSamplingVec P`. -/
theorem isUnbiasedObjSample_objSamplingVec {N : ℕ} {P : Measure (Finset (Fin N))}
    [IsFiniteMeasure P] (hp : ∀ i : Fin N, 0 < subsetInclusionProb P i) :
    IsUnbiasedObjSample P (objSamplingVec P) := by
  rw [isUnbiasedObjSample_def]
  refine ⟨fun I i ↦ ?_, fun i ↦ ?_⟩
  · rw [objSamplingVec_def]; split_ifs with h
    · exact inv_nonneg.mpr (hp i).le
    · exact le_rfl
  · rw [integral_fintype Integrable.of_finite]
    simp only [objSamplingVec_def, smul_eq_mul, mul_ite, mul_zero, ← Finset.sum_filter,
      ← Finset.sum_mul, ← subsetInclusionProb_def]
    exact mul_inv_cancel₀ (hp i).ne'

/-- Expected squared norm `𝔼[‖ζ‖^2] = ∑ i, (subsetInclusionProb P i)⁻¹` for a proper objective
subset sampling. -/
theorem integral_sum_sq_objSamplingVec {N : ℕ} {P : Measure (Finset (Fin N))}
    [IsFiniteMeasure P] (hp : ∀ i : Fin N, 0 < subsetInclusionProb P i) :
    ∫ I, ∑ i : Fin N, (objSamplingVec P I i) ^ 2 ∂P =
      ∑ i : Fin N, (subsetInclusionProb P i)⁻¹ := by
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_fintype Integrable.of_finite]
  have hite : ∀ I : Finset (Fin N), P.real {I} • (objSamplingVec P I i) ^ 2 =
      if i ∈ I then P.real {I} * ((subsetInclusionProb P i)⁻¹) ^ 2 else 0 := fun I ↦ by
    rw [objSamplingVec_def, smul_eq_mul]; split_ifs <;> ring
  simp only [hite, ← Finset.sum_filter, ← Finset.sum_mul, ← subsetInclusionProb_def]
  have hpos := (hp i).ne'; field_simp [hpos]

/-- Idempotence `(constrSamplingVec I j)^2 = constrSamplingVec I j`. -/
theorem constrSamplingVec_sq {m : ℕ} (I : Finset (Fin m)) (j : Fin m) :
    (constrSamplingVec I j) ^ 2 = constrSamplingVec I j := by
  rw [constrSamplingVec_def]; split_ifs <;> norm_num

/-- Expectation `𝔼[ξ_j] = subsetInclusionProb P j` for `constrSamplingVec`. -/
theorem integral_constrSamplingVec {m : ℕ} (P : Measure (Finset (Fin m))) [IsFiniteMeasure P]
    (j : Fin m) : ∫ I, constrSamplingVec I j ∂P = subsetInclusionProb P j := by
  rw [integral_fintype Integrable.of_finite]
  simp only [constrSamplingVec_def, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, subsetInclusionProb_def]

/-- Any proper subset sampling defines an admissible constraint sampling vector with `xiBar = 1`. -/
theorem isPositiveConstrSample_constrSamplingVec {m : ℕ} {P : Measure (Finset (Fin m))}
    [IsFiniteMeasure P] (hp : ∀ j : Fin m, 0 < subsetInclusionProb P j) :
    IsPositiveConstrSample P constrSamplingVec 1 := by
  rw [isPositiveConstrSample_def]
  refine ⟨fun I j ↦ ?_, fun j ↦ integral_constrSamplingVec P j ▸ hp j⟩
  rw [constrSamplingVec_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- `partitionSamplingMeasure P` is a probability measure whenever `[NeZero d]`. -/
theorem isProbabilityMeasure_partitionSamplingMeasure {d : ℕ} [NeZero d]
    (P : Finpartition (Finset.univ : Finset (Fin d))) :
    IsProbabilityMeasure (partitionSamplingMeasure P) := by
  rw [partitionSamplingMeasure_def]
  obtain ⟨I, hI, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin d))
  exact isProbabilityMeasure_uniformOfFinset ⟨I, hI⟩

/-- Uniform partition sampling with parts of size `τ ≥ 1` has inclusion probability `τ / d`. -/
theorem subsetInclusionProb_partitionSamplingMeasure {d τ : ℕ} [NeZero d]
    (P : Finpartition (Finset.univ : Finset (Fin d)))
    (hτ : 1 ≤ τ) (hcard : ∀ I ∈ P.parts, I.card = τ) (i : Fin d) :
    subsetInclusionProb (partitionSamplingMeasure P) i = (τ : ℝ) / (d : ℝ) := by
  obtain ⟨I₀, hI₀_mem, hI₀_uniq⟩ := P.existsUnique_mem (Finset.mem_univ i)
  have hd_eq : d = P.parts.card * τ :=
    calc d = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
      _ = (P.parts.sup id).card := by rw [P.sup_parts]
      _ = P.parts.card * τ := by
        rw [Finset.sup_eq_biUnion, Finset.card_biUnion P.supIndep.pairwiseDisjoint]
        dsimp only [id]; rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hcast : (d : ℝ) = (P.parts.card : ℝ) * (τ : ℝ) := by exact_mod_cast hd_eq
  have hparts_pos : (0 : ℝ) < (P.parts.card : ℝ) := by nlinarith
  rw [subsetInclusionProb_def, partitionSamplingMeasure_def]
  have hterm : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ i ∈ I),
      (Measure.uniformOfFinset P.parts).real {I} =
        if I = I₀ then (P.parts.card : ℝ)⁻¹ else 0 := fun I hI ↦ by
    rw [Finset.mem_filter] at hI; rw [measureReal_def]
    by_cases hmem : I ∈ P.parts
    · rw [Measure.uniformOfFinset_apply_singleton_of_mem hmem, ENNReal.toReal_inv,
        ENNReal.toReal_natCast,
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (hI₀_uniq I ⟨hmem, hI.2⟩))]
    · have hne : I ≠ I₀ := fun h ↦ hmem (h ▸ hI₀_mem.1)
      rw [Measure.uniformOfFinset_apply_singleton_of_notMem hmem, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ I₀, hI₀_mem.2⟩)), hcast]
  field_simp [hparts_pos.ne', hτ_pos.ne']

/-- `niceSamplingMeasure d τ` is a probability measure whenever `τ ≤ d`. -/
theorem isProbabilityMeasure_niceSamplingMeasure {d τ : ℕ} (hτd : τ ≤ d) :
    IsProbabilityMeasure (niceSamplingMeasure d τ) := by
  rw [niceSamplingMeasure_def]
  have hcard : ((Finset.univ : Finset (Fin d)).powersetCard τ).card = Nat.choose d τ := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact isProbabilityMeasure_uniformOfFinset (Finset.card_pos.mp (hcard ▸ Nat.choose_pos hτd))

/-- `τ`-nice sampling (`1 ≤ τ ≤ d`) has constant inclusion probability `τ / d`. -/
theorem subsetInclusionProb_niceSamplingMeasure {d τ : ℕ}
    (hτ : 1 ≤ τ) (hτd : τ ≤ d) (i : Fin d) :
    subsetInclusionProb (niceSamplingMeasure d τ) i = (τ : ℝ) / (d : ℝ) := by
  have hprob : IsProbabilityMeasure (niceSamplingMeasure d τ) :=
    isProbabilityMeasure_niceSamplingMeasure hτd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hτ hτd)
  have hsymm : ∀ j : Fin d, subsetInclusionProb (niceSamplingMeasure d τ) j =
      subsetInclusionProb (niceSamplingMeasure d τ) i := fun j ↦ by
    let σ : Fin d ≃ Fin d := Equiv.swap i j
    let Φ : Finset (Fin d) ≃ Finset (Fin d) :=
      { toFun := Finset.map σ.toEmbedding, invFun := Finset.map σ.symm.toEmbedding,
        left_inv := fun I ↦ by ext x; simp [σ]
        right_inv := fun I ↦ by ext x; simp [σ] }
    rw [subsetInclusionProb_def, subsetInclusionProb_def, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp Φ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hmem_iff : j ∈ Φ I ↔ i ∈ I := by
      change j ∈ Finset.map σ.toEmbedding I ↔ i ∈ I; rw [Finset.mem_map_equiv]; simp [σ]
    have hmeas_eq : (niceSamplingMeasure d τ).real {Φ I} = (niceSamplingMeasure d τ).real {I} := by
      rw [niceSamplingMeasure_def, measureReal_def, measureReal_def,
        Measure.uniformOfFinset_apply_singleton, Measure.uniformOfFinset_apply_singleton]
      have hcard_eq : (Φ I).card = I.card := Finset.card_map _
      simp [Finset.mem_powersetCard, hcard_eq]
    simp only [hmem_iff, hmeas_eq]
  have hsum_prob : ∑ j : Fin d, subsetInclusionProb (niceSamplingMeasure d τ) j = (τ : ℝ) := by
    simp_rw [fun j : Fin d ↦ show subsetInclusionProb (niceSamplingMeasure d τ) j =
      ∑ I : Finset (Fin d), if j ∈ I then (niceSamplingMeasure d τ).real {I} else 0 by
      rw [subsetInclusionProb_def, Finset.sum_filter]]
    rw [Finset.sum_comm]
    let S := (Finset.univ : Finset (Fin d)).powersetCard τ
    have hzero_out : ∀ {I : Finset (Fin d)}, I ∉ S → (niceSamplingMeasure d τ).real {I} = 0 :=
      fun hIS ↦ by rw [niceSamplingMeasure_def, measureReal_def,
        Measure.uniformOfFinset_apply_singleton_of_notMem hIS, ENNReal.toReal_zero]
    have hinner : ∀ I : Finset (Fin d),
        (∑ j : Fin d, if j ∈ I then (niceSamplingMeasure d τ).real {I} else 0) =
          if I ∈ S then (niceSamplingMeasure d τ).real {I} * (τ : ℝ) else 0 := fun I ↦ by
      have hfilt : Finset.univ.filter (fun j : Fin d ↦ j ∈ I) = I := by ext j; simp
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      by_cases hIS : I ∈ S
      · simp [hIS, (Finset.mem_powersetCard.mp hIS).2]
      · simp [hIS, hzero_out hIS]
    simp_rw [hinner]
    have hfiltS : Finset.univ.filter (fun I : Finset (Fin d) ↦ I ∈ S) = S := by ext I; simp
    rw [← Finset.sum_filter, ← Finset.sum_mul, hfiltS]
    have htot : ∑ I ∈ S, (niceSamplingMeasure d τ).real {I} = 1 := by
      have hi := integral_const (1 : ℝ) (μ := niceSamplingMeasure d τ)
      rw [probReal_univ, one_smul, integral_fintype Integrable.of_finite] at hi
      simp only [smul_eq_mul, mul_one] at hi
      rw [← hi, ← hfiltS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hIS : I ∈ S
      · simp [hIS]
      · simp [hIS, hzero_out hIS]
    rw [htot, one_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hsymm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_prob
  exact eq_div_of_mul_eq hd_pos.ne' (by linarith)

/-- Explicit reformulation constants and stochastic bounds for both uniform partition sampling
(with batch sizes `τ₁, τ₂ ≥ 1`) and `τ₁`-, `τ₂`-nice sampling: `IsUnbiasedObjSample`,
`IsPositiveConstrSample` with `xiBar = 1`, `B_cal^2 = (N / τ₁) * B^2`, `L_cal = (N / τ₁) * L`,
`B_h_cal = ⨆ j, B_h j`, and `c = cbar * m / τ₂`. -/
theorem sampling_cases_constants {n N m τ₁ τ₂ : ℕ} [NeZero N] [NeZero m]
    {P₁ : Measure (Finset (Fin N))} {P₂ : Measure (Finset (Fin m))}
    (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)),
        (∀ I ∈ P.parts, I.card = τ₁) ∧ P₁ = partitionSamplingMeasure P) ∨
      (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        (∀ J ∈ P.parts, J.card = τ₂) ∧ P₂ = partitionSamplingMeasure P) ∨
      (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hh : ∀ j, ConvexOn ℝ Set.univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar q) :
    (IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂) ∧
    (IsUnbiasedObjSample P₁ (objSamplingVec P₁) ∧
      IsPositiveConstrSample P₂ constrSamplingVec 1) ∧
    (((∫ I, ∑ i : Fin N, (objSamplingVec P₁ I i) ^ 2 ∂P₁) / (N : ℝ)) * B ^ 2 =
        ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2 ∧
      ((∫ I, ∑ i : Fin N, (objSamplingVec P₁ I i) ^ 2 ∂P₁) / (N : ℝ)) * L =
        ((N : ℝ) / (τ₁ : ℝ)) * L ∧
      1 * (⨆ j : Fin m, B_h j) = (⨆ j : Fin m, B_h j) ∧
      cbar / (⨅ j : Fin m, ∫ J, constrSamplingVec J j ∂P₂) = cbar * (m : ℝ) / (τ₂ : ℝ)) ∧
    (∀ x ∈ Y, ∀ s : Finset (Fin N) → Vec n,
      (∀ I, s I ∈ Optimization.hilbertSubdiff (stochObj f g (objSamplingVec P₁ I)) x) →
      ∫ I, ‖s I‖ ^ 2 ∂P₁ ≤
        ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2 + (((N : ℝ) / (τ₁ : ℝ)) * L) * (objFun f g x - Fstar)) ∧
    (∀ I : Finset (Fin m), ∀ x ∈ Y,
      ∀ s ∈ Optimization.hilbertSubdiff (stochConstr h (constrSamplingVec I)) x,
      ‖s‖ ≤ ⨆ j : Fin m, B_h j) ∧
    (∀ y ∈ Y, (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      (cbar * (m : ℝ) / (τ₂ : ℝ)) *
        ∫ J, (max 0 (stochConstr h (constrSamplingVec J) y)) ^ 2 ∂P₂) := by
  have hP₁ : IsProbabilityMeasure P₁ ∧ ∀ i : Fin N, subsetInclusionProb P₁ i = τ₁ / N := by
    rcases hS₁ with ⟨P, hcard, rfl⟩ | ⟨hτ₁N, rfl⟩
    · exact ⟨isProbabilityMeasure_partitionSamplingMeasure P,
        subsetInclusionProb_partitionSamplingMeasure P hτ₁ hcard⟩
    · exact ⟨isProbabilityMeasure_niceSamplingMeasure hτ₁N,
        subsetInclusionProb_niceSamplingMeasure hτ₁ hτ₁N⟩
  have hP₂ : IsProbabilityMeasure P₂ ∧ ∀ j : Fin m, subsetInclusionProb P₂ j = τ₂ / m := by
    rcases hS₂ with ⟨P, hcard, rfl⟩ | ⟨hτ₂m, rfl⟩
    · exact ⟨isProbabilityMeasure_partitionSamplingMeasure P,
        subsetInclusionProb_partitionSamplingMeasure P hτ₂ hcard⟩
    · exact ⟨isProbabilityMeasure_niceSamplingMeasure hτ₂m,
        subsetInclusionProb_niceSamplingMeasure hτ₂ hτ₂m⟩
  have hprob₁ : IsProbabilityMeasure P₁ := hP₁.1
  have hprob₂ : IsProbabilityMeasure P₂ := hP₂.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  have hp₁_pos : ∀ i : Fin N, 0 < subsetInclusionProb P₁ i := fun i ↦ by rw [hP₁.2 i]; positivity
  have hp₂_pos : ∀ j : Fin m, 0 < subsetInclusionProb P₂ j := fun j ↦ by rw [hP₂.2 j]; positivity
  have hvalid₁ := isUnbiasedObjSample_objSamplingVec hp₁_pos
  have hvalid₂ := isPositiveConstrSample_constrSamplingVec hp₂_pos
  have hmom₁ : (∫ I, ∑ i : Fin N, (objSamplingVec P₁ I i) ^ 2 ∂P₁) / (N : ℝ) = N / τ₁ := by
    rw [integral_sum_sq_objSamplingVec hp₁_pos, Finset.sum_congr rfl fun i _ ↦ by rw [hP₁.2 i],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hτ₁_pos.ne']
  have hc_eq : cbar / (⨅ j : Fin m, ∫ J, constrSamplingVec J j ∂P₂) = cbar * m / τ₂ := by
    rw [show (fun j : Fin m ↦ ∫ J, constrSamplingVec J j ∂P₂) = fun _ ↦ (τ₂ : ℝ) / m from
      funext fun j ↦ by rw [integral_constrSamplingVec, hP₂.2 j], ciInf_const]
    field_simp [hm_pos.ne', hτ₂_pos.ne']
  refine ⟨⟨hP₁.1, hP₂.1⟩, ⟨hvalid₁, hvalid₂⟩,
    ⟨by rw [hmom₁], by rw [hmom₁], one_mul _, hc_eq⟩, ?_, ?_, ?_⟩
  · intro x hx s hs; have hb := stochObj_bounded_grad hf hg hbdd hvalid₁ hx hs; rwa [hmom₁] at hb
  · intro I x hx s hs
    have hb := stochConstr_bounded_subgrad hh hBh
      ((isPositiveConstrSample_def P₂ constrSamplingVec 1 ▸ hvalid₂).1 I) hx hs; rwa [one_mul] at hb
  · intro y hy
    have hvalid₂' := isPositiveConstrSample_def P₂ constrSamplingVec 1 ▸ hvalid₂
    have hg_id := stochConstr_holderian_growth_idempotent hhg
      (fun I j ↦ (hvalid₂'.1 I j).1) hvalid₂'.2 constrSamplingVec_sq hy
    rwa [hc_eq] at hg_id

/-- Specialization of `sampling_cases_constants` to uniform partition sampling. -/
theorem partition_sampling_constants {n N m τ₁ τ₂ : ℕ} [NeZero N] [NeZero m]
    (P_obj : Finpartition (Finset.univ : Finset (Fin N)))
    (P_constr : Finpartition (Finset.univ : Finset (Fin m))) (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hcard₁ : ∀ I ∈ P_obj.parts, I.card = τ₁) (hcard₂ : ∀ J ∈ P_constr.parts, J.card = τ₂)
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hh : ∀ j, ConvexOn ℝ Set.univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar q) :
    let P₁ := partitionSamplingMeasure P_obj; let P₂ := partitionSamplingMeasure P_constr
    IsUnbiasedObjSample P₁ (objSamplingVec P₁) ∧ IsPositiveConstrSample P₂ constrSamplingVec 1 ∧
    (∀ x ∈ Y, ∀ s : Finset (Fin N) → Vec n,
      (∀ I, s I ∈ Optimization.hilbertSubdiff (stochObj f g (objSamplingVec P₁ I)) x) →
      ∫ I, ‖s I‖ ^ 2 ∂P₁ ≤ ((N : ℝ) / τ₁) * B ^ 2 + (((N : ℝ) / τ₁) * L) * (objFun f g x - Fstar)) ∧
    (∀ I : Finset (Fin m), ∀ x ∈ Y,
      ∀ s ∈ Optimization.hilbertSubdiff (stochConstr h (constrSamplingVec I)) x, ‖s‖ ≤ ⨆ j, B_h j) ∧
    (∀ y ∈ Y, (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      (cbar * m / τ₂) * ∫ J, (max 0 (stochConstr h (constrSamplingVec J) y)) ^ 2 ∂P₂) := by
  have hm := sampling_cases_constants hτ₁ hτ₂ (Or.inl ⟨P_obj, hcard₁, rfl⟩)
    (Or.inl ⟨P_constr, hcard₂, rfl⟩) hf hg hh hbdd hBh hhg
  exact ⟨hm.2.1.1, hm.2.1.2, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩

/-- Specialization of `sampling_cases_constants` to `τ₁`- and `τ₂`-nice sampling. -/
theorem nice_sampling_constants {n N m τ₁ τ₂ : ℕ}
    (hτ₁ : 1 ≤ τ₁) (hτ₁N : τ₁ ≤ N) (hτ₂ : 1 ≤ τ₂) (hτ₂m : τ₂ ≤ m)
    {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hh : ∀ j, ConvexOn ℝ Set.univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar q) :
    let P₁ := niceSamplingMeasure N τ₁; let P₂ := niceSamplingMeasure m τ₂
    IsUnbiasedObjSample P₁ (objSamplingVec P₁) ∧ IsPositiveConstrSample P₂ constrSamplingVec 1 ∧
    (∀ x ∈ Y, ∀ s : Finset (Fin N) → Vec n,
      (∀ I, s I ∈ Optimization.hilbertSubdiff (stochObj f g (objSamplingVec P₁ I)) x) →
      ∫ I, ‖s I‖ ^ 2 ∂P₁ ≤ ((N : ℝ) / τ₁) * B ^ 2 + (((N : ℝ) / τ₁) * L) * (objFun f g x - Fstar)) ∧
    (∀ I : Finset (Fin m), ∀ x ∈ Y,
      ∀ s ∈ Optimization.hilbertSubdiff (stochConstr h (constrSamplingVec I)) x, ‖s‖ ≤ ⨆ j, B_h j) ∧
    (∀ y ∈ Y, (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      (cbar * m / τ₂) * ∫ J, (max 0 (stochConstr h (constrSamplingVec J) y)) ^ 2 ∂P₂) := by
  have hN : NeZero N := ⟨(lt_of_lt_of_le hτ₁ hτ₁N).ne'⟩
  have hm : NeZero m := ⟨(lt_of_lt_of_le hτ₂ hτ₂m).ne'⟩
  have hmain := sampling_cases_constants hτ₁ hτ₂ (Or.inr ⟨hτ₁N, rfl⟩) (Or.inr ⟨hτ₂m, rfl⟩)
    hf hg hh hbdd hBh hhg
  exact ⟨hmain.2.1.1, hmain.2.1.2, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

end

end Papers.arxiv_2401_10616

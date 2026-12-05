module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.Defs

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Taylor–Hendrickx–Glineur Function Interpolation Theorem

Formalization of `Thm:func-interp` (Theorem 1 / Taylor, Hendrickx, and Glineur 2017) across all
extended parameter regimes `(μ, L) ∈ ℝ≥0∞ × ℝ≥0∞` (finite `0 ≤ μ ≤ L < ∞` and limiting cases
`0, ∞`) in an arbitrary complete real inner product space `E` and arbitrary index type `ι`.

## Main declarations

- `Papers.arxiv_2410_14811.le_of_isFuncInterpolable_of_nontrivial`: automatic `μ ≤ L`
  constraint whenever `E` is nontrivial.
- `Papers.arxiv_2410_14811.funcInterp_iff`: complete equivalence between `IsFuncInterpolable μ L`
  and pairwise quadratic conditions `funcInterpCond μ L` for all `μ ≤ L`.
- `Papers.arxiv_2410_14811.funcInterp_iff_of_nontrivial_nonempty`: unconditional equivalence
  on nontrivial spaces with nonempty observations.
- `Papers.arxiv_2410_14811.funcInterp_zero_lt_iff`: real-parameter specialization for smooth
  convex functions (`0 < L`).

## Source correspondence

- `Preliminaries.tex`:
  `\label{Thm:func-interp}` and `\label{Eqn:func-interp-constraint}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_14811

section Helpers

private lemma isProperPotential_coe {E : Type*} [Zero E] (g : E → ℝ) :
    VariationalAnalysis.IsProperPotential (fun z ↦ (g z : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {g : E → ℝ} (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous fun z ↦ f z + (g z : EReal) :=
  hf.add' (continuous_coe_real_ereal.comp hg).lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

private lemma isProperPotential_charIndicator_add {E : Type*} (x₀ : E) (c : ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun z ↦ VariationalAnalysis.charIndicator {x₀} z + (c : EReal)) :=
  ⟨fun z ↦ EReal.add_ne_bot_iff.2
    ⟨VariationalAnalysis.charIndicator_ne_bot {x₀} z, EReal.coe_ne_bot _⟩,
   x₀, by simp⟩

private lemma lowerSemicontinuous_charIndicator_add {E : Type*} [TopologicalSpace E] [T1Space E]
    (x₀ : E) (c : ℝ) :
    LowerSemicontinuous (fun z : E ↦ VariationalAnalysis.charIndicator {x₀} z + (c : EReal)) :=
  lowerSemicontinuous_add_coe
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_singleton)
    continuous_const

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isEpsConvex_top_charIndicator_add (x₀ : E) (c : ℝ) :
    VariationalAnalysis.IsEpsConvex ⊤
      (fun z ↦ VariationalAnalysis.charIndicator {x₀} z + (c : EReal)) := by
  rw [VariationalAnalysis.isEpsConvex_top_iff]
  intro a ha b hb
  have hmem : ∀ z : E,
      VariationalAnalysis.charIndicator {x₀} z + (c : EReal) ≠ ⊤ → z = x₀ := by
    intro z hz
    by_contra hne
    have htop : VariationalAnalysis.charIndicator {x₀} z = ⊤ :=
      VariationalAnalysis.charIndicator_of_notMem hne
    rw [htop, EReal.top_add_coe] at hz
    exact hz rfl
  exact (hmem a ha).trans (hmem b hb).symm

private lemma convex_epigraph_coe_iff {g : E → ℝ} :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} ↔ ConvexOn ℝ univ g := by
  rw [← VariationalAnalysis.isStronglyConvexWith_zero_iff (f := fun z ↦ (g z : EReal)),
    VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_zero]

private lemma convex_epigraph_affine (g : E) (c : ℝ) :
    Convex ℝ {p : E × ℝ | ((⟪g, p.1⟫_ℝ + c : ℝ) : EReal) ≤ p.2} := by
  rw [convex_epigraph_coe_iff (g := fun z ↦ ⟪g, z⟫_ℝ + c)]
  exact (((innerSL ℝ g).toLinearMap.convexOn convex_univ).add (convexOn_const c convex_univ))

private lemma convex_epigraph_iSup {ι : Type*} (h : ι → E → ℝ)
    (hconv : ∀ j : ι, Convex ℝ {p : E × ℝ | (h j p.1 : EReal) ≤ p.2}) :
    Convex ℝ {p : E × ℝ | (⨆ j : ι, (h j p.1 : EReal)) ≤ p.2} := by
  have heq : {p : E × ℝ | (⨆ j : ι, (h j p.1 : EReal)) ≤ p.2} =
      ⋂ j : ι, {p : E × ℝ | (h j p.1 : EReal) ≤ p.2} := by
    ext p; simp [iSup_le_iff]
  rw [heq]
  exact convex_iInter hconv

private lemma hasFDerivAt_quad_const (μ : ℝ) (c : E) (x : E) :
    HasFDerivAt (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2 + ⟪c, z⟫_ℝ)
      (innerSL ℝ (μ • x + c)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) ((μ / 2) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (μ / 2)
  have h2 : HasFDerivAt (fun z : E ↦ ⟪c, z⟫_ℝ) (innerSL ℝ c) x := (innerSL ℝ c).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    inner_add_left, real_inner_smul_left]
  ring

private lemma hasFDerivAt_quad_shifted (μ : ℝ) (x₀ g₀ : E) (f₀ : ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ f₀ + ⟪g₀, z - x₀⟫_ℝ + (μ / 2) * ‖z - x₀‖ ^ 2)
      (innerSL ℝ (g₀ + μ • (x - x₀))) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hlin : HasFDerivAt (fun z : E ↦ f₀ + ⟪g₀, z - x₀⟫_ℝ) (innerSL ℝ g₀) x := by
    refine (((innerSL ℝ g₀).hasFDerivAt.comp x hsub).const_add f₀).congr_fderiv ?_
    ext v; simp
  have hq : HasFDerivAt (fun z : E ↦ (μ / 2) * ‖z - x₀‖ ^ 2)
      ((μ / 2) • ((2 • innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ E))) x :=
    (((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub).const_smul (μ / 2))
  refine (hlin.add hq).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    inner_add_left, real_inner_smul_left]
  ring

private lemma subdifferential_inner_coe_eq_of_hasFDerivAt {f : E → ℝ} {v x y : E}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ v) x) :
    y ∈ Optimization.erealSubdifferential (fun z ↦ (f z : EReal)) x ↔ y = v := by
  rw [Optimization.erealSubdifferential_def]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ v) hf hd

private lemma hasLipschitzGrad_quad_shift_sub {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμL : μ < L) (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (L - μ) (fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2) (fun z ↦ g z - μ • z) := by
  let φ : E → ℝ := fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2
  let h : E → E := fun z ↦ g z - μ • z
  have hφ_conv : ConvexOn ℝ univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt z)
  have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhu : ⟪h u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      dsimp only [h]; rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hhu]
    linarith
  refine ⟨sub_nonneg.2 hμL.le, hφ_deriv, fun u v ↦ ?_⟩
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound (sub_pos.2 hμL)
    hφ_conv hφ_deriv hφ_ub u v
  have hcs := hbh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm (h u - h v) (u - v))
    (sub_nonneg.2 hμL.le))
  by_cases huv : ‖h u - h v‖ = 0
  · rw [huv]; exact mul_nonneg (sub_nonneg.2 hμL.le) (norm_nonneg _)
  · have hpos : 0 < ‖h u - h v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv)
    exact le_of_mul_le_mul_left (by nlinarith [sq (‖h u - h v‖)]) hpos

private lemma isEpsSmooth_of_hasLipschitzGrad {L : ℝ} (hL : 0 ≤ L) {φ : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g) :
    VariationalAnalysis.IsEpsSmooth (ENNReal.ofReal L)⁻¹ (fun z ↦ (φ z : EReal)) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp only [ENNReal.ofReal_zero, ENNReal.inv_zero]
    refine (VariationalAnalysis.isEpsSmooth_top_iff).2
      ⟨convex_epigraph_coe_iff.2 hconv,
       (VariationalAnalysis.isStronglySmoothWith_iff_strongConcaveOn).2
        ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩⟩
    rw [neg_zero, strongConcaveOn_zero]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx : φ y ≤ φ x + ⟪g x, y - x⟫_ℝ := by
      have h := hLip.apply_le_add_inner_add_div_norm_sq x y
      rwa [zero_div, zero_mul, add_zero] at h
    have hc1 := hconv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt x) y
    have hgx : ⟪g x, y - x⟫_ℝ = φ y - φ x := by linarith
    set m : E := a • x + b • y
    have hm1 := hconv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt x) m
    have hcomb : m - x = b • (y - x) := by
      dsimp only [m]
      calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
        _ = b • (y - x) := by module
    rw [hcomb, real_inner_smul_right, hgx] at hm1
    have hcomb_val : a * φ x + b * φ y = φ x + b * (φ y - φ x) := by
      linear_combination (φ x) * hab
    simp only [smul_eq_mul, EReal.toReal_coe] at hm1 ⊢
    linarith
  · rw [← ENNReal.ofReal_inv_of_pos hLpos,
      VariationalAnalysis.isEpsSmooth_ofReal_iff (inv_pos.2 hLpos), inv_inv]
    refine ⟨convex_epigraph_coe_iff.2 hconv,
      VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad (g := g)
        (fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) ?_⟩
    simpa [EReal.toReal_coe] using hLip

end Helpers

section ParameterBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a nontrivial complete inner product space, `F_{μ, L}`-interpolability of any
observation family forces `μ ≤ L`. -/
theorem le_of_isFuncInterpolable_of_nontrivial [Nontrivial E]
    {ι : Type*} {μ L : ℝ≥0∞} {x g : ι → E} {f : ι → ℝ}
    (h : IsFuncInterpolable μ L x g f) : μ ≤ L := by
  rw [isFuncInterpolable_iff] at h
  simp only [inFuncClass_iff] at h
  rcases h with ⟨φ, ⟨hprop, hlsc, hsc, hsm⟩, _⟩
  by_cases hLt : L = ⊤
  · subst hLt; exact le_top
  have hLi0 : L⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hLt
  have hsmL : VariationalAnalysis.IsStronglySmoothWith L.toReal φ := by
    have h2 := hsm.2.resolve_left hLi0
    rwa [inv_inv] at h2
  have hreg : ∀ z : E, φ z ≠ ⊥ ∧ φ z ≠ ⊤ := hsmL.1
  by_cases hμt : μ = ⊤
  · subst hμt
    have hsub := (VariationalAnalysis.isEpsConvex_top_iff).1 hsc
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact False.elim (hv (hsub (hreg v).2 (hreg 0).2))
  have hsc' : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
    simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc
  have hstrong : StrongConvexOn univ μ.toReal (fun z ↦ (φ z).toReal) := by
    have hdom : {z : E | φ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hreg z).2
    rwa [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom] at hsc'
  have hLt0 : (0 : ℝ) ≤ L.toReal := ENNReal.toReal_nonneg
  have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop
    hsm.1 hlsc hLt0).out 1 2).1 hsmL
  rcases hgrad.2 with ⟨gφ, hLip⟩
  have hle : μ.toReal ≤ L.toReal := hstrong.le_of_hasLipschitzGrad hLip
  exact (ENNReal.toReal_le_toReal hμt hLt).1 hle

end ParameterBound

section Regimes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem funcInterp_top_iff {ι : Type*} {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable ⊤ ⊤ x g f ↔ ∀ i j : ι, x i = x j ∧ f i = f j := by
  rw [isFuncInterpolable_iff]
  simp only [inFuncClass_iff]
  constructor
  · rintro ⟨φ, ⟨-, -, hsc, -⟩, hint⟩ i j
    have hsub : {z : E | φ z ≠ ⊤}.Subsingleton :=
      (VariationalAnalysis.isEpsConvex_top_iff).1 hsc
    have hxi : φ (x i) ≠ ⊤ := by rw [(hint i).1]; exact EReal.coe_ne_top _
    have hxj : φ (x j) ≠ ⊤ := by rw [(hint j).1]; exact EReal.coe_ne_top _
    have hxij : x i = x j := hsub hxi hxj
    have hfij : (f i : EReal) = (f j : EReal) := by
      rw [← (hint i).1, ← (hint j).1, hxij]
    exact ⟨hxij, EReal.coe_eq_coe_iff.1 hfij⟩
  · intro h
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let φ : E → EReal := fun z ↦ VariationalAnalysis.charIndicator {x i₀} z + (f i₀ : EReal)
      have hsc : VariationalAnalysis.IsEpsConvex ⊤ φ := isEpsConvex_top_charIndicator_add _ _
      refine ⟨φ, ⟨isProperPotential_charIndicator_add _ _,
        lowerSemicontinuous_charIndicator_add _ _, hsc,
        by rw [ENNReal.inv_top, VariationalAnalysis.isEpsSmooth_zero_iff]
           exact hsc.convex_epigraph⟩, fun i ↦ ?_⟩
      obtain ⟨hxi, hfi⟩ := h i i₀
      refine ⟨by simp [φ, hxi, hfi], ?_⟩
      rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff]
      refine ⟨isProperPotential_charIndicator_add _ _ |>.ne_bot _,
        by simp [φ, hxi], fun y ↦ ?_⟩
      by_cases hy : y = x i₀
      · simp [φ, hxi, hy]
      · have htop : VariationalAnalysis.charIndicator {x i₀} y = ⊤ :=
          VariationalAnalysis.charIndicator_of_notMem hy
        simp only [φ, htop, EReal.top_add_coe, le_top]
    · let φ : E → EReal := fun z ↦ VariationalAnalysis.charIndicator {(0 : E)} z + (0 : EReal)
      have hsc : VariationalAnalysis.IsEpsConvex ⊤ φ := isEpsConvex_top_charIndicator_add _ _
      refine ⟨φ, ⟨isProperPotential_charIndicator_add _ _,
        lowerSemicontinuous_charIndicator_add _ _, hsc,
        by rw [ENNReal.inv_top, VariationalAnalysis.isEpsSmooth_zero_iff]
           exact hsc.convex_epigraph⟩, fun i ↦ False.elim (hne ⟨i⟩)⟩

omit [CompleteSpace E] in
private theorem funcInterp_of_ne_top_top {ι : Type*} {μ : ℝ≥0∞} (hμt : μ ≠ ⊤)
    {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ ⊤ x g f ↔
      ∀ i j : ι, f i - f j + ⟪g i, x j - x i⟫_ℝ + (μ.toReal / 2) * ‖x i - x j‖ ^ 2 ≤ 0 := by
  rw [isFuncInterpolable_iff]
  simp only [inFuncClass_iff]
  constructor
  · rintro ⟨φ, ⟨-, -, hsc, -⟩, hint⟩ i j
    have hsc' : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
      simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc
    have hgi : g i ∈ TauCeti.subdifferential (innerₗ E) φ (x i) := by
      simpa [Optimization.erealSubdifferential_def] using (hint i).2
    have hxj : φ (x j) ≠ ⊤ := by rw [(hint j).1]; exact EReal.coe_ne_top _
    have hle := hsc'.toReal_add_inner_add_sq_le hgi hxj
    rw [(hint i).1, (hint j).1, EReal.toReal_coe, EReal.toReal_coe, real_inner_comm,
      norm_sub_rev (x j) (x i)] at hle
    linarith
  · intro hcond
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let q : ι → E → ℝ := fun j z ↦
        f j + ⟪g j, z - x j⟫_ℝ + (μ.toReal / 2) * ‖z - x j‖ ^ 2
      let φ : E → EReal := fun z ↦ ⨆ j : ι, (q j z : EReal)
      have hq_cont : ∀ j : ι, Continuous (q j) := fun j ↦ by
        dsimp only [q]
        exact (continuous_const.add (continuous_const.inner
          (continuous_id.sub continuous_const))).add
          (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
      have hq_shift : ∀ j : ι, ∃ (c : E) (d : ℝ), ∀ z : E,
          q j z - (μ.toReal / 2) * ‖z‖ ^ 2 = ⟪c, z⟫_ℝ + d := fun j ↦ by
        refine ⟨g j - μ.toReal • x j,
          f j - ⟪g j, x j⟫_ℝ + (μ.toReal / 2) * ‖x j‖ ^ 2, fun z ↦ ?_⟩
        dsimp only [q]
        have hns : ‖z - x j‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪x j, z⟫_ℝ + ‖x j‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm z (x j)]
        rw [hns, inner_sub_right, inner_sub_left, real_inner_smul_left]
        ring
      have hsc : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
        rw [VariationalAnalysis.isStronglyConvexWith_iff]
        have heq : {p : E × ℝ | φ p.1 - (((μ.toReal / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
            ⋂ j : ι, {p : E × ℝ |
              ((q j p.1 - (μ.toReal / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
          ext p
          simp only [mem_ofPred_eq, mem_iInter, φ]
          rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
            ← EReal.coe_add, iSup_le_iff]
          refine forall_congr' fun j ↦ ?_
          rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
          exact sub_le_iff_le_add.symm
        rw [heq]
        refine convex_iInter fun j ↦ ?_
        obtain ⟨c, d, hcd⟩ := hq_shift j
        simpa only [hcd] using convex_epigraph_affine c d
      have hφ_bot : ∀ z : E, φ z ≠ ⊥ := fun z hbot ↦ by
        have hle : (q i₀ z : EReal) ≤ φ z := le_iSup (fun j ↦ (q j z : EReal)) i₀
        rw [hbot] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.1 hle)
      have hφ_val : ∀ i : ι, φ (x i) = (f i : EReal) := fun i ↦ by
        refine le_antisymm (iSup_le fun j ↦ ?_) ?_
        · rw [EReal.coe_le_coe_iff]
          have hc := hcond j i
          rw [norm_sub_rev (x j) (x i)] at hc
          dsimp only [q]; linarith
        · have hle : (q i (x i) : EReal) ≤ φ (x i) := le_iSup (fun j ↦ (q j (x i) : EReal)) i
          simpa [q] using hle
      have hsc_eps : VariationalAnalysis.IsEpsConvex μ φ := by
        simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc
      refine ⟨φ, ⟨⟨hφ_bot, x i₀, by rw [hφ_val i₀]; exact EReal.coe_ne_top _⟩,
        lowerSemicontinuous_iSup fun j ↦
          (continuous_coe_real_ereal.comp (hq_cont j)).lowerSemicontinuous,
        hsc_eps, by rw [ENNReal.inv_top, VariationalAnalysis.isEpsSmooth_zero_iff]
                    exact hsc.convex_epigraph ENNReal.toReal_nonneg⟩, fun i ↦ ?_⟩
      refine ⟨hφ_val i, ?_⟩
      rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff]
      refine ⟨hφ_bot (x i), by rw [hφ_val i]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
      rw [hφ_val i, innerₗ_apply_apply, real_inner_comm]
      have hqle : f i + ⟪g i, z - x i⟫_ℝ ≤ q i z := by
        dsimp only [q]
        have hnn : 0 ≤ (μ.toReal / 2) * ‖z - x i‖ ^ 2 :=
          mul_nonneg (div_nonneg ENNReal.toReal_nonneg zero_le_two) (sq_nonneg _)
        linarith
      exact (EReal.coe_add _ _ ▸ EReal.coe_le_coe_iff.2 hqle).trans
        (le_iSup (fun j ↦ (q j z : EReal)) i)
    · let φ : E → EReal := fun z ↦ (((μ.toReal / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
      have hsc : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ :=
        VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq μ.toReal
      refine ⟨φ, ⟨isProperPotential_coe _,
        (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous,
        by simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc,
        by rw [ENNReal.inv_top, VariationalAnalysis.isEpsSmooth_zero_iff]
           exact hsc.convex_epigraph ENNReal.toReal_nonneg⟩,
        fun i ↦ False.elim (hne ⟨i⟩)⟩

private theorem funcInterp_zero_zero_iff {ι : Type*} {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable 0 0 x g f ↔
      ∀ i j : ι, g i = g j ∧ f j - f i = ⟪g i, x j - x i⟫_ℝ := by
  rw [isFuncInterpolable_iff]
  simp only [inFuncClass_iff]
  constructor
  · rintro ⟨φ, ⟨hprop, hlsc, hsc, hsm⟩, hint⟩ i j
    have hsm0 : VariationalAnalysis.IsStronglySmoothWith 0 φ := by
      rw [ENNReal.inv_zero] at hsm
      exact (VariationalAnalysis.isEpsSmooth_top_iff.1 hsm).2
    have hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
      VariationalAnalysis.isEpsConvex_zero_iff.1 hsc
    obtain ⟨c, d, haff⟩ := (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
      hprop hconv hlsc).1 hsm0
    have hφ_eq : φ = fun z ↦ ((⟪c, z⟫_ℝ + d : ℝ) : EReal) := funext haff
    have hcv : ConvexOn ℝ univ (fun z : E ↦ ⟪c, z⟫_ℝ + d) :=
      ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
    have hgd : ∀ z : E, HasFDerivAt (fun w : E ↦ ⟪c, w⟫_ℝ + d) (innerSL ℝ c) z := fun _ ↦ by
      simpa using (innerSL ℝ c).hasFDerivAt.add_const d
    have hg_eq : ∀ k : ι, g k = c := fun k ↦ by
      have hk := (hint k).2
      rw [hφ_eq] at hk
      exact (subdifferential_inner_coe_eq_of_hasFDerivAt hcv (hgd (x k))).1 hk
    have hf_eq : ∀ k : ι, f k = ⟪c, x k⟫_ℝ + d := fun k ↦ by
      have hk := (hint k).1
      rw [haff] at hk
      exact (EReal.coe_eq_coe_iff.1 hk).symm
    refine ⟨(hg_eq i).trans (hg_eq j).symm, ?_⟩
    rw [hf_eq j, hf_eq i, hg_eq i, inner_sub_right]
    ring
  · intro hcond
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let c : E := g i₀
      let d : ℝ := f i₀ - ⟪g i₀, x i₀⟫_ℝ
      let φ : E → EReal := fun z ↦ ((⟪c, z⟫_ℝ + d : ℝ) : EReal)
      have hcv : ConvexOn ℝ univ (fun z : E ↦ ⟪c, z⟫_ℝ + d) :=
        ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
      have hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} := convex_epigraph_coe_iff.2 hcv
      have hlsc : LowerSemicontinuous φ :=
        (continuous_coe_real_ereal.comp
          ((innerSL ℝ c).continuous.add continuous_const)).lowerSemicontinuous
      have hsm0 : VariationalAnalysis.IsStronglySmoothWith 0 φ :=
        (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
          (isProperPotential_coe _) hconv hlsc).2 ⟨c, d, fun _ ↦ rfl⟩
      refine ⟨φ, ⟨isProperPotential_coe _, hlsc,
        (VariationalAnalysis.isEpsConvex_zero_iff).2 hconv,
        by rw [ENNReal.inv_zero]; exact VariationalAnalysis.isEpsSmooth_top_iff.2 ⟨hconv, hsm0⟩⟩,
        fun i ↦ ?_⟩
      obtain ⟨hgi, hfi⟩ := hcond i₀ i
      have hfval : ⟪c, x i⟫_ℝ + d = f i := by
        dsimp only [c, d]
        rw [inner_sub_right] at hfi
        linarith
      refine ⟨by dsimp only [φ]; rw [hfval], ?_⟩
      have hgd : HasFDerivAt (fun z : E ↦ ⟪c, z⟫_ℝ + d) (innerSL ℝ c) (x i) := by
        simpa using (innerSL ℝ c).hasFDerivAt.add_const d
      rw [subdifferential_inner_coe_eq_of_hasFDerivAt hcv hgd]
      exact hgi.symm
    · let φ : E → EReal := fun _ ↦ (0 : EReal)
      have hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
        convex_epigraph_coe_iff.2 (convexOn_const 0 convex_univ)
      have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_const
      have hsm0 : VariationalAnalysis.IsStronglySmoothWith 0 φ :=
        (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
          (isProperPotential_coe _) hconv hlsc).2 ⟨0, 0, fun _ ↦ by simp⟩
      refine ⟨φ, ⟨isProperPotential_coe _, hlsc,
        (VariationalAnalysis.isEpsConvex_zero_iff).2 hconv,
        by rw [ENNReal.inv_zero]; exact VariationalAnalysis.isEpsSmooth_top_iff.2 ⟨hconv, hsm0⟩⟩,
        fun i ↦ False.elim (hne ⟨i⟩)⟩

private theorem funcInterp_diag_pos_iff {ι : Type*} {μ : ℝ≥0∞} (hμ0 : μ ≠ 0) (hμt : μ ≠ ⊤)
    {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ μ x g f ↔
      ∀ i j : ι, g i - g j = μ.toReal • (x i - x j) ∧
        f j - f i - ⟪g i, x j - x i⟫_ℝ = (μ.toReal / 2) * ‖x j - x i‖ ^ 2 := by
  have hμpos : 0 < μ.toReal := ENNReal.toReal_pos hμ0 hμt
  rw [isFuncInterpolable_iff]
  simp only [inFuncClass_iff]
  constructor
  · rintro ⟨φ, ⟨hprop, hlsc, hsc, hsm⟩, hint⟩ i j
    have hsc' : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
      simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc
    have hsm' : VariationalAnalysis.IsStronglySmoothWith μ.toReal φ := by
      have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 hμt)
      rwa [inv_inv] at h2
    have hfin : ∀ z : E, φ z ≠ ⊥ ∧ φ z ≠ ⊤ := hsm'.1
    have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
      hμpos.le).out 1 2).1 hsm'
    rcases hgrad.2 with ⟨gφ, hLip⟩
    have hψ_cv : ConvexOn ℝ univ (fun z : E ↦ (φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2) := by
      have hdom : {z : E | φ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
      rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom,
        strongConvexOn_iff_convex] at hsc'
      exact hsc'
    have hψ_conc : ConcaveOn ℝ univ (fun z : E ↦ (φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2) := by
      rw [VariationalAnalysis.isStronglySmoothWith_iff_strongConcaveOn,
        strongConcaveOn_iff_convex, ← neg_convexOn_iff] at hsm'
      have hcv_neg :
          ConvexOn ℝ univ (-(fun z : E ↦ (φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2)) := by
        convert hsm'.2 using 1
        ext z; simp only [Pi.neg_apply]; ring
      exact neg_convexOn_iff.1 hcv_neg
    let ψ : E → EReal := fun z ↦ (((φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have hψ_conv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} := convex_epigraph_coe_iff.2 hψ_cv
    have hψ_cont : Continuous fun z : E ↦ (φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2 :=
      hLip.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
    have hψ_lsc : LowerSemicontinuous ψ :=
      (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous
    have hψ_sm0 : VariationalAnalysis.IsStronglySmoothWith 0 ψ :=
      (VariationalAnalysis.isStronglySmoothWith_zero_iff).2
        ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
         by convert hψ_conc using 1; ext z; dsimp only [ψ]; exact EReal.toReal_coe _⟩
    obtain ⟨c, d, haff⟩ := (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
      (isProperPotential_coe _) hψ_conv hψ_lsc).1 hψ_sm0
    have hφ_eq : ∀ z : E, (φ z).toReal = (μ.toReal / 2) * ‖z‖ ^ 2 + ⟪c, z⟫_ℝ + d := fun z ↦ by
      have hz := congrArg EReal.toReal (haff z)
      simp only [EReal.toReal_coe] at hz
      linarith
    have hφ_ereal : φ = fun z ↦ (((μ.toReal / 2) * ‖z‖ ^ 2 + ⟪c, z⟫_ℝ + d : ℝ) : EReal) := by
      ext z; rw [← EReal.coe_toReal (hfin z).2 (hfin z).1, hφ_eq z]
    have hφ_cv : ConvexOn ℝ univ (fun z : E ↦ (μ.toReal / 2) * ‖z‖ ^ 2 + ⟪c, z⟫_ℝ + d) :=
      ((TauCeti.convexOn_half_mul_norm_sq hμpos.le).add
        ((innerSL ℝ c).toLinearMap.convexOn convex_univ)).add (convexOn_const d convex_univ)
    have hφ_deriv : ∀ z : E,
        HasFDerivAt (fun w : E ↦ (μ.toReal / 2) * ‖w‖ ^ 2 + ⟪c, w⟫_ℝ + d)
          (innerSL ℝ (μ.toReal • z + c)) z := fun z ↦ by
      simpa using (hasFDerivAt_quad_const μ.toReal c z).add_const d
    have hg_eq : ∀ k : ι, g k = μ.toReal • x k + c := fun k ↦ by
      have hk := (hint k).2
      rw [hφ_ereal] at hk
      exact (subdifferential_inner_coe_eq_of_hasFDerivAt hφ_cv (hφ_deriv (x k))).1 hk
    have hf_eq : ∀ k : ι, f k = (μ.toReal / 2) * ‖x k‖ ^ 2 + ⟪c, x k⟫_ℝ + d := fun k ↦ by
      have hk := (hint k).1
      rw [hφ_ereal] at hk
      exact (EReal.coe_eq_coe_iff.1 hk).symm
    refine ⟨?_, ?_⟩
    · rw [hg_eq i, hg_eq j]; module
    · rw [hf_eq j, hf_eq i, hg_eq i]
      have hns : ‖x j - x i‖ ^ 2 = ‖x j‖ ^ 2 - 2 * ⟪x i, x j⟫_ℝ + ‖x i‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm (x j) (x i)]
      rw [hns]
      simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
  · intro hcond
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let q : E → ℝ := fun z ↦ f i₀ + ⟪g i₀, z - x i₀⟫_ℝ + (μ.toReal / 2) * ‖z - x i₀‖ ^ 2
      let φ : E → EReal := fun z ↦ (q z : EReal)
      have hq_shift : q = fun z ↦
          (μ.toReal / 2) * ‖z‖ ^ 2 + ⟪g i₀ - μ.toReal • x i₀, z⟫_ℝ +
            (f i₀ - ⟪g i₀, x i₀⟫_ℝ + (μ.toReal / 2) * ‖x i₀‖ ^ 2) := by
        ext z; dsimp only [q]
        have hns : ‖z - x i₀‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪x i₀, z⟫_ℝ + ‖x i₀‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm z (x i₀)]
        rw [hns, inner_sub_right, inner_sub_left, real_inner_smul_left]; ring
      have hq_cv : ConvexOn ℝ univ q := by
        rw [hq_shift]
        exact ((TauCeti.convexOn_half_mul_norm_sq hμpos.le).add
          ((innerSL ℝ (g i₀ - μ.toReal • x i₀)).toLinearMap.convexOn convex_univ)).add
          (convexOn_const _ convex_univ)
      have hq_Lip :
          TauCeti.HasLipschitzGrad μ.toReal q (fun z ↦ g i₀ + μ.toReal • (z - x i₀)) := by
        refine ⟨hμpos.le, fun z ↦ hasFDerivAt_quad_shifted μ.toReal (x i₀) (g i₀) (f i₀) z,
          fun u v ↦ ?_⟩
        rw [show g i₀ + μ.toReal • (u - x i₀) - (g i₀ + μ.toReal • (v - x i₀)) =
            μ.toReal • (u - v) by module, norm_smul, Real.norm_of_nonneg hμpos.le]
      have hsc : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
        rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
        have heq : (fun z : E ↦ q z - μ.toReal / 2 * ‖z‖ ^ 2) =
            fun z : E ↦ ⟪g i₀ - μ.toReal • x i₀, z⟫_ℝ +
              (f i₀ - ⟪g i₀, x i₀⟫_ℝ + (μ.toReal / 2) * ‖x i₀‖ ^ 2) := by
          ext z; rw [hq_shift]; ring
        rw [heq]
        exact ((innerSL ℝ (g i₀ - μ.toReal • x i₀)).toLinearMap.convexOn convex_univ).add
          (convexOn_const _ convex_univ)
      have hsm : VariationalAnalysis.IsEpsSmooth μ⁻¹ φ := by
        rw [← ENNReal.ofReal_toReal hμt]
        exact isEpsSmooth_of_hasLipschitzGrad hμpos.le hq_cv hq_Lip
      have hq_lsc : LowerSemicontinuous φ :=
        (continuous_coe_real_ereal.comp hq_Lip.continuous).lowerSemicontinuous
      refine ⟨φ, ⟨isProperPotential_coe q, hq_lsc,
        by simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc, hsm⟩,
        fun i ↦ ?_⟩
      obtain ⟨hgi, hfi⟩ := hcond i₀ i
      have hfval : q (x i) = f i := by dsimp only [q]; linarith
      have hgval : g i₀ + μ.toReal • (x i - x i₀) = g i := by
        rw [show x i - x i₀ = -(x i₀ - x i) by abel, smul_neg, ← hgi]; abel
      refine ⟨by dsimp only [φ]; rw [hfval], ?_⟩
      rw [subdifferential_inner_coe_eq_of_hasFDerivAt hq_cv (hq_Lip.hasFDerivAt (x i)), hgval]
    · let φ : E → EReal := fun z ↦ (((μ.toReal / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
      have hsc : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ :=
        VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq μ.toReal
      have hsm : VariationalAnalysis.IsEpsSmooth μ⁻¹ φ := by
        rw [← ENNReal.ofReal_toReal hμt]
        exact isEpsSmooth_of_hasLipschitzGrad hμpos.le
          (TauCeti.convexOn_half_mul_norm_sq hμpos.le)
          (TauCeti.hasLipschitzGrad_half_mul_norm_sq hμpos.le)
      refine ⟨φ, ⟨isProperPotential_coe _,
        (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous,
        by simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc, hsm⟩,
        fun i ↦ False.elim (hne ⟨i⟩)⟩

private theorem funcInterp_zero_lt_top_iff {ι : Type*} {L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ ⊤)
    {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable 0 L x g f ↔
      ∀ i j : ι, 0 ≤ qHatFunc 0 L.toReal (x i) (g i) (f i) (x j) (g j) (f j) := by
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos hL0 hLt
  rw [isFuncInterpolable_iff]
  simp only [inFuncClass_iff]
  constructor
  · rintro ⟨φ, ⟨hprop, hlsc, hsc, hsm⟩, hint⟩ i j
    have hsmL : VariationalAnalysis.IsStronglySmoothWith L.toReal φ := by
      have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 hLt)
      rwa [inv_inv] at h2
    have hfin : ∀ z : E, φ z ≠ ⊥ ∧ φ z ≠ ⊤ := hsmL.1
    have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
      hLpos.le).out 1 2).1 hsmL
    rcases hgrad.2 with ⟨gφ, hLip⟩
    have hconv : ConvexOn ℝ univ (fun z : E ↦ (φ z).toReal) := by
      have hdom : {z : E | φ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
      have h0 := VariationalAnalysis.isEpsConvex_zero_iff.1 hsc
      rw [← VariationalAnalysis.isStronglyConvexWith_zero_iff,
        VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom,
        strongConvexOn_zero] at h0
      exact h0
    have hφ_eq : φ = fun z ↦ ((φ z).toReal : EReal) :=
      funext fun z ↦ (EReal.coe_toReal (hfin z).2 (hfin z).1).symm
    have hg_eq : ∀ k : ι, g k = gφ (x k) := fun k ↦ by
      have hk := (hint k).2
      rw [hφ_eq] at hk
      exact (subdifferential_inner_coe_eq_of_hasFDerivAt hconv (hLip.hasFDerivAt (x k))).1 hk
    have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos hconv hLip.hasFDerivAt
      hLip.apply_le_add_inner_add_div_norm_sq (x i) (x j)
    rw [← hg_eq i, ← hg_eq j, (hint i).1, (hint j).1, EReal.toReal_coe, EReal.toReal_coe,
      norm_sub_rev (g j) (g i)] at hbreg
    rw [qHatFunc_zero]
    linarith
  · intro hcond
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let Lr : ℝ := L.toReal
      let xtilde : ι → E := fun j ↦ x j - Lr⁻¹ • g j
      let ftilde : ι → ℝ := fun j ↦ f j - (1 / (2 * Lr)) * ‖g j‖ ^ 2
      have haff_step : ∀ i j : ι, ftilde j + ⟪g j, xtilde i - xtilde j⟫_ℝ ≤ ftilde i := by
        intro i j
        have hq := hcond j i
        rw [qHatFunc_zero] at hq
        have hident : ftilde j + ⟪g j, xtilde i - xtilde j⟫_ℝ - ftilde i =
            -(f i - f j - ⟪g j, x i - x j⟫_ℝ - (1 / (2 * Lr)) * ‖g j - g i‖ ^ 2) := by
          dsimp only [ftilde, xtilde]
          have hns : ‖g j - g i‖ ^ 2 = ‖g j‖ ^ 2 - 2 * ⟪g j, g i⟫_ℝ + ‖g i‖ ^ 2 :=
            norm_sub_sq_real (g j) (g i)
          have hsub : (x i - Lr⁻¹ • g i) - (x j - Lr⁻¹ • g j) =
              (x i - x j) - Lr⁻¹ • (g i - g j) := by module
          rw [hsub, inner_sub_right (g j) (x i - x j), real_inner_smul_right,
            inner_sub_right (g j) (g i) (g j), real_inner_self_eq_norm_sq, hns]
          field_simp [hLpos.ne']; ring
        linarith
      let h : E → EReal := fun z ↦ ⨆ j : ι, ((ftilde j + ⟪g j, z - xtilde j⟫_ℝ : ℝ) : EReal)
      have hh_cont : ∀ j : ι, Continuous fun z : E ↦ ftilde j + ⟪g j, z - xtilde j⟫_ℝ :=
        fun j ↦ continuous_const.add
          (continuous_const.inner (continuous_id.sub continuous_const))
      have hh_lsc : LowerSemicontinuous h := lowerSemicontinuous_iSup fun j ↦
        (continuous_coe_real_ereal.comp (hh_cont j)).lowerSemicontinuous
      have hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := by
        refine convex_epigraph_iSup (fun j z ↦ ftilde j + ⟪g j, z - xtilde j⟫_ℝ) fun j ↦ ?_
        have heq :
            {p : E × ℝ | ((ftilde j + ⟪g j, p.1 - xtilde j⟫_ℝ : ℝ) : EReal) ≤ p.2} =
              {p : E × ℝ |
                ((⟪g j, p.1⟫_ℝ + (ftilde j - ⟪g j, xtilde j⟫_ℝ) : ℝ) : EReal) ≤ p.2} := by
          ext p
          simp only [mem_ofPred_eq, inner_sub_right]
          ring_nf
        rw [heq]
        exact convex_epigraph_affine (g j) (ftilde j - ⟪g j, xtilde j⟫_ℝ)
      have hh_bot : ∀ z : E, h z ≠ ⊥ := fun z hbot ↦ by
        have hle : ((ftilde i₀ + ⟪g i₀, z - xtilde i₀⟫_ℝ : ℝ) : EReal) ≤ h z :=
          le_iSup (fun j ↦ ((ftilde j + ⟪g j, z - xtilde j⟫_ℝ : ℝ) : EReal)) i₀
        rw [hbot] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.1 hle)
      have hh_val : ∀ i : ι, h (xtilde i) = (ftilde i : EReal) := fun i ↦ by
        refine le_antisymm (iSup_le fun j ↦ EReal.coe_le_coe_iff.2 (haff_step i j)) ?_
        have hle := le_iSup (fun j ↦ ((ftilde j + ⟪g j, xtilde i - xtilde j⟫_ℝ : ℝ) : EReal)) i
        simpa only [sub_self, inner_zero_right, add_zero] using hle
      have hh_prop : VariationalAnalysis.IsProperPotential h :=
        ⟨hh_bot, xtilde i₀, by rw [hh_val i₀]; exact EReal.coe_ne_top _⟩
      have hh_sub : ∀ i : ι, g i ∈ TauCeti.subdifferential (innerₗ E) h (xtilde i) := fun i ↦ by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨hh_bot (xtilde i), by rw [hh_val i]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
        rw [hh_val i, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add]
        exact le_iSup (fun j ↦ ((ftilde j + ⟪g j, z - xtilde j⟫_ℝ : ℝ) : EReal)) i
      let hstar : E → EReal := TauCeti.fenchelConjugate (innerₗ E) h
      have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hh_prop hh_conv hh_lsc
      have hhstar_sub : ∀ i : ι, xtilde i ∈ TauCeti.subdifferential (innerₗ E) hstar (g i) :=
        fun i ↦ by
          simpa only [flip_innerₗ] using
            TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
              (innerₗ E) (hh_sub i)
      have hhstar_val : ∀ i : ι, hstar (g i) = ((⟪xtilde i, g i⟫_ℝ - ftilde i : ℝ) : EReal) :=
        fun i ↦ by
          have heq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) (hh_sub i)
          rw [hh_val i, innerₗ_apply_apply, ← EReal.coe_sub] at heq
          exact heq
      let ψ : E → EReal := fun y ↦ hstar y + (((Lr⁻¹ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
      have hψ_prop : VariationalAnalysis.IsProperPotential ψ :=
        ⟨fun y ↦ EReal.add_ne_bot_iff.2 ⟨hreg.1.ne_bot y, EReal.coe_ne_bot _⟩,
         g i₀, by dsimp only [ψ]; rw [hhstar_val i₀, ← EReal.coe_add]; exact EReal.coe_ne_top _⟩
      have hψ_lsc : LowerSemicontinuous ψ :=
        lowerSemicontinuous_add_coe hreg.2.2 (continuous_const.mul (continuous_norm.pow 2))
      have hψ_sc : VariationalAnalysis.IsStronglyConvexWith Lr⁻¹ ψ := by
        rw [VariationalAnalysis.isStronglyConvexWith_iff]
        have heq : {p : E × ℝ | ψ p.1 - (((Lr⁻¹ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
            {p : E × ℝ | hstar p.1 ≤ p.2} := by
          ext p
          simp only [mem_ofPred_eq, ψ]
          rw [EReal.add_sub_cancel_right]
        rw [heq]; exact hreg.2.1
      have hψ_conv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} :=
        hψ_sc.convex_epigraph (inv_nonneg.2 hLpos.le)
      have hψ_sub : ∀ i : ι, x i ∈ TauCeti.subdifferential (innerₗ E) ψ (g i) := fun i ↦ by
        rw [TauCeti.mem_subdifferential_iff]
        have hbot_gi : ψ (g i) ≠ ⊥ := hψ_prop.ne_bot (g i)
        have htop_gi : ψ (g i) ≠ ⊤ := by
          dsimp only [ψ]; rw [hhstar_val i, ← EReal.coe_add]; exact EReal.coe_ne_top _
        refine ⟨hbot_gi, htop_gi, fun y ↦ ?_⟩
        have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hhstar_sub i) y
        have h2 : (Lr⁻¹ / 2) * ‖g i‖ ^ 2 + ⟪Lr⁻¹ • g i, y - g i⟫_ℝ ≤ (Lr⁻¹ / 2) * ‖y‖ ^ 2 := by
          have hexp : ‖y‖ ^ 2 = ‖g i‖ ^ 2 + 2 * ⟪g i, y - g i⟫_ℝ + ‖y - g i‖ ^ 2 := by
            simpa only [add_sub_cancel] using norm_add_sq_real (g i) (y - g i)
          rw [hexp, real_inner_smul_left]
          have hnn : 0 ≤ (Lr⁻¹ / 2) * ‖y - g i‖ ^ 2 :=
            mul_nonneg (div_nonneg (inv_nonneg.2 hLpos.le) zero_le_two) (sq_nonneg _)
          linarith
        have hsplit : ⟪y - g i, x i⟫_ℝ = ⟪y - g i, xtilde i⟫_ℝ + ⟪Lr⁻¹ • g i, y - g i⟫_ℝ := by
          have hxsplit : x i = xtilde i + Lr⁻¹ • g i := by dsimp only [xtilde]; abel
          rw [hxsplit, inner_add_right, real_inner_comm (y - g i) (Lr⁻¹ • g i)]
        calc ψ (g i) + ((innerₗ E) (y - g i) (x i) : EReal)
            = (hstar (g i) + (⟪y - g i, xtilde i⟫_ℝ : EReal)) +
              (((Lr⁻¹ / 2) * ‖g i‖ ^ 2 + ⟪Lr⁻¹ • g i, y - g i⟫_ℝ : ℝ) : EReal) := by
                dsimp only [ψ]
                rw [innerₗ_apply_apply, hsplit, EReal.coe_add, EReal.coe_add]
                ac_rfl
          _ ≤ hstar y + (((Lr⁻¹ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
                refine add_le_add ?_ (EReal.coe_le_coe_iff.2 h2)
                simpa only [innerₗ_apply_apply] using h1
      let φ : E → EReal := TauCeti.fenchelConjugate (innerₗ E) ψ
      have hφ_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hψ_prop hψ_conv hψ_lsc
      have hdual := ((VariationalAnalysis.tfae_isStronglyConvexWith_pos hψ_prop hψ_conv hψ_lsc
        (inv_pos.2 hLpos)).out 1 3).1 hψ_sc
      rw [inv_inv] at hdual
      have hφ_sm : VariationalAnalysis.IsEpsSmooth L⁻¹ φ := by
        rw [← ENNReal.ofReal_toReal hLt, ← ENNReal.ofReal_inv_of_pos hLpos,
          VariationalAnalysis.isEpsSmooth_ofReal_iff (inv_pos.2 hLpos), inv_inv]
        exact ⟨hφ_reg.2.1, hdual⟩
      refine ⟨φ, ⟨hφ_reg.1, hφ_reg.2.2, (VariationalAnalysis.isEpsConvex_zero_iff).2 hφ_reg.2.1,
        hφ_sm⟩, fun i ↦ ?_⟩
      have hφ_gi : g i ∈ Optimization.erealSubdifferential φ (x i) := by
        rw [Optimization.erealSubdifferential_def]
        simpa only [flip_innerₗ] using
          TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) (hψ_sub i)
      have hfy := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).1 (hψ_sub i)
      have hψ_val : ψ (g i) = ((⟪x i, g i⟫_ℝ - f i : ℝ) : EReal) := by
        dsimp only [ψ]; rw [hhstar_val i, ← EReal.coe_add]; congr 1
        dsimp only [xtilde, ftilde]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hLpos.ne']; ring
      have hφ_val : φ (x i) = (f i : EReal) := by
        change ψ (g i) + φ (x i) = (⟪g i, x i⟫_ℝ : EReal) at hfy
        rw [hψ_val] at hfy
        have hadd := congrArg (· - ((⟪x i, g i⟫_ℝ - f i : ℝ) : EReal)) hfy
        rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, real_inner_comm (g i) (x i)] at hadd
        simpa [sub_sub_cancel] using hadd
      exact ⟨hφ_val, hφ_gi⟩
    · let φ : E → EReal := fun _ ↦ (0 : EReal)
      have hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
        convex_epigraph_coe_iff.2 (convexOn_const 0 convex_univ)
      have hsm : VariationalAnalysis.IsEpsSmooth L⁻¹ φ := by
        rw [← ENNReal.ofReal_toReal hLt]
        exact isEpsSmooth_of_hasLipschitzGrad hLpos.le (convexOn_const 0 convex_univ)
          (g := fun _ ↦ (0 : E))
          ⟨hLpos.le, fun x ↦ by simpa [map_zero] using hasFDerivAt_const (0 : ℝ) x,
           fun u v ↦ by
             simpa only [sub_self, norm_zero] using mul_nonneg hLpos.le (norm_nonneg (u - v))⟩
      refine ⟨φ, ⟨isProperPotential_coe _, lowerSemicontinuous_const,
        (VariationalAnalysis.isEpsConvex_zero_iff).2 hconv, hsm⟩,
        fun i ↦ False.elim (hne ⟨i⟩)⟩

omit [CompleteSpace E] in
private lemma qHatFunc_shift_eq {ι : Type*} {μ L : ℝ} (hL : L ≠ 0) (hμL : μ ≠ L)
    (x g : ι → E) (f : ι → ℝ) (i j : ι) :
    qHatFunc 0 (L - μ) (x i) (g i - μ • x i) (f i - (μ / 2) * ‖x i‖ ^ 2)
      (x j) (g j - μ • x j) (f j - (μ / 2) * ‖x j‖ ^ 2) =
      qHatFunc μ L (x i) (g i) (f i) (x j) (g j) (f j) := by
  have hsub : L - μ ≠ 0 := sub_ne_zero.2 hμL.symm
  rw [qHatFunc_zero, qHatFunc_def]
  have hns : ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - 2 * ⟪x i, x j⟫_ℝ + ‖x j‖ ^ 2 :=
    norm_sub_sq_real (x i) (x j)
  have h1 : ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2 =
      ‖g i - g j‖ ^ 2 - 2 * μ * ⟪g i - g j, x i - x j⟫_ℝ + μ ^ 2 * ‖x i - x j‖ ^ 2 := by
    rw [show (g i - μ • x i) - (g j - μ • x j) = (g i - g j) - μ • (x i - x j) by module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, hns]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hL, hsub]; ring

private theorem funcInterp_pos_lt_iff {ι : Type*} {μ L : ℝ≥0∞}
    (hμ0 : μ ≠ 0) (hμL : μ < L) (hLt : L ≠ ⊤) {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ L x g f ↔
      ∀ i j : ι, 0 ≤ qHatFunc μ.toReal L.toReal (x i) (g i) (f i) (x j) (g j) (f j) := by
  have hμt : μ ≠ ⊤ := ne_top_of_lt hμL
  have hμpos : 0 < μ.toReal := ENNReal.toReal_pos hμ0 hμt
  have hμLr : μ.toReal < L.toReal := (ENNReal.toReal_lt_toReal hμt hLt).2 hμL
  let L' : ℝ≥0∞ := L - μ
  have hL'0 : L' ≠ 0 := (tsub_pos_iff_lt.2 hμL).ne'
  have hL't : L' ≠ ⊤ := ne_top_of_le_ne_top hLt tsub_le_self
  have hL'r : L'.toReal = L.toReal - μ.toReal := ENNReal.toReal_sub_of_le hμL.le hLt
  let f' : ι → ℝ := fun i ↦ f i - (μ.toReal / 2) * ‖x i‖ ^ 2
  let g' : ι → E := fun i ↦ g i - μ.toReal • x i
  have hbridge : IsFuncInterpolable μ L x g f ↔ IsFuncInterpolable 0 L' x g' f' := by
    simp only [isFuncInterpolable_iff, inFuncClass_iff]
    constructor
    · rintro ⟨φ, ⟨hprop, hlsc, hsc, hsm⟩, hint⟩
      have hsc' : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
        simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc
      have hsm' : VariationalAnalysis.IsStronglySmoothWith L.toReal φ := by
        have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 hLt)
        rwa [inv_inv] at h2
      have hfin : ∀ z : E, φ z ≠ ⊥ ∧ φ z ≠ ⊤ := hsm'.1
      have hdom : {z : E | φ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
      have hstr : StrongConvexOn univ μ.toReal (fun z ↦ (φ z).toReal) := by
        rwa [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom] at hsc'
      have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
        (hμpos.trans hμLr).le).out 1 2).1 hsm'
      rcases hgrad.2 with ⟨gφ, hLip⟩
      have hLip' := hasLipschitzGrad_quad_shift_sub hμLr hstr hLip
      let φ₀r : E → ℝ := fun z ↦ (φ z).toReal - (μ.toReal / 2) * ‖z‖ ^ 2
      let φ₀ : E → EReal := fun z ↦ (φ₀r z : EReal)
      have hφ₀_cv : ConvexOn ℝ univ φ₀r := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hstr
      have hsm0 : VariationalAnalysis.IsEpsSmooth L'⁻¹ φ₀ := by
        rw [← ENNReal.ofReal_toReal hL't, hL'r]
        exact isEpsSmooth_of_hasLipschitzGrad (sub_pos.2 hμLr).le hφ₀_cv hLip'
      refine ⟨φ₀, ⟨isProperPotential_coe φ₀r,
        (continuous_coe_real_ereal.comp hLip'.continuous).lowerSemicontinuous,
        (VariationalAnalysis.isEpsConvex_zero_iff).2 (convex_epigraph_coe_iff.2 hφ₀_cv), hsm0⟩,
        fun i ↦ ?_⟩
      have hφ_eq : φ = fun z ↦ ((φ z).toReal : EReal) :=
        funext fun z ↦ (EReal.coe_toReal (hfin z).2 (hfin z).1).symm
      have hcv : ConvexOn ℝ univ (fun z ↦ (φ z).toReal) :=
        strongConvexOn_zero.1 (hstr.mono hμpos.le)
      have hgi : g i = gφ (x i) := by
        have hk := (hint i).2
        rw [hφ_eq] at hk
        exact (subdifferential_inner_coe_eq_of_hasFDerivAt hcv (hLip.hasFDerivAt (x i))).1 hk
      have hfval : φ₀ (x i) = (f' i : EReal) := by
        simp only [φ₀, φ₀r, f', (hint i).1, EReal.toReal_coe]
      refine ⟨hfval, ?_⟩
      have hd0 : HasFDerivAt φ₀r (innerSL ℝ (gφ (x i) - μ.toReal • x i)) (x i) :=
        hLip'.hasFDerivAt (x i)
      rw [subdifferential_inner_coe_eq_of_hasFDerivAt hφ₀_cv hd0]
      simp only [g', hgi]
    · rintro ⟨φ₀, ⟨hprop, hlsc, hsc, hsm⟩, hint⟩
      have hsm' : VariationalAnalysis.IsStronglySmoothWith L'.toReal φ₀ := by
        have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 hL't)
        rwa [inv_inv] at h2
      have hfin : ∀ z : E, φ₀ z ≠ ⊥ ∧ φ₀ z ≠ ⊤ := hsm'.1
      have hdom : {z : E | φ₀ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
      have hcv₀ : ConvexOn ℝ univ (fun z ↦ (φ₀ z).toReal) := by
        have h0 := VariationalAnalysis.isEpsConvex_zero_iff.1 hsc
        rwa [← VariationalAnalysis.isStronglyConvexWith_zero_iff,
          VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom,
          strongConvexOn_zero] at h0
      have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
        ENNReal.toReal_nonneg).out 1 2).1 hsm'
      rcases hgrad.2 with ⟨g₀, hLip₀⟩
      let φr : E → ℝ := fun z ↦ (φ₀ z).toReal + (μ.toReal / 2) * ‖z‖ ^ 2
      let φ : E → EReal := fun z ↦ (φr z : EReal)
      have hLip : TauCeti.HasLipschitzGrad L.toReal φr (fun z ↦ g₀ z + μ.toReal • z) := by
        refine ⟨(hμpos.trans hμLr).le, fun z ↦ ?_, fun u v ↦ ?_⟩
        · have hq : HasFDerivAt (fun w : E ↦ (μ.toReal / 2) * ‖w‖ ^ 2)
              (innerSL ℝ (μ.toReal • z)) z := by
            simpa using hasFDerivAt_quad_const μ.toReal 0 z
          have hsum : HasFDerivAt φr (innerSL ℝ (g₀ z) + innerSL ℝ (μ.toReal • z)) z :=
            (hLip₀.hasFDerivAt z).add hq
          refine hsum.congr_fderiv ?_
          ext v; simp
        · rw [show g₀ u + μ.toReal • u - (g₀ v + μ.toReal • v) =
              (g₀ u - g₀ v) + μ.toReal • (u - v) by module]
          calc ‖(g₀ u - g₀ v) + μ.toReal • (u - v)‖
              ≤ ‖g₀ u - g₀ v‖ + ‖μ.toReal • (u - v)‖ := norm_add_le _ _
            _ ≤ L'.toReal * ‖u - v‖ + μ.toReal * ‖u - v‖ := by
                refine add_le_add (hLip₀.lipschitz u v) ?_
                rw [norm_smul, Real.norm_of_nonneg hμpos.le]
            _ = L.toReal * ‖u - v‖ := by rw [hL'r]; ring
      have hcv : ConvexOn ℝ univ φr := hcv₀.add (TauCeti.convexOn_half_mul_norm_sq hμpos.le)
      have hsc_φ : VariationalAnalysis.IsStronglyConvexWith μ.toReal φ := by
        rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
        convert hcv₀ using 1
        ext z; dsimp only [φr]; ring
      have hsm_φ : VariationalAnalysis.IsEpsSmooth L⁻¹ φ := by
        rw [← ENNReal.ofReal_toReal hLt]
        exact isEpsSmooth_of_hasLipschitzGrad (hμpos.trans hμLr).le hcv hLip
      refine ⟨φ, ⟨isProperPotential_coe φr,
        (continuous_coe_real_ereal.comp hLip.continuous).lowerSemicontinuous,
        by simpa only [VariationalAnalysis.isEpsConvex_iff, hμt, ↓reduceIte] using hsc_φ,
        hsm_φ⟩, fun i ↦ ?_⟩
      have hφ₀_eq : φ₀ = fun z ↦ ((φ₀ z).toReal : EReal) :=
        funext fun z ↦ (EReal.coe_toReal (hfin z).2 (hfin z).1).symm
      have hg0 : g' i = g₀ (x i) := by
        have hk := (hint i).2
        rw [hφ₀_eq] at hk
        exact (subdifferential_inner_coe_eq_of_hasFDerivAt hcv₀ (hLip₀.hasFDerivAt (x i))).1 hk
      have hfval : φ (x i) = (f i : EReal) := by
        simp only [φ, φr, (hint i).1, EReal.toReal_coe, f']
        congr 1; ring
      refine ⟨hfval, ?_⟩
      rw [subdifferential_inner_coe_eq_of_hasFDerivAt hcv (hLip.hasFDerivAt (x i)), ← hg0]
      dsimp only [g']; module
  rw [hbridge, funcInterp_zero_lt_top_iff hL'0 hL't]
  refine forall₂_congr fun i j ↦ ?_
  rw [qHatFunc_zero, hL'r, ← qHatFunc_zero, qHatFunc_shift_eq (hμpos.trans hμLr).ne' hμLr.ne]

end Regimes

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Taylor–Hendrickx–Glineur Function Interpolation Theorem** (`Thm:func-interp`):
for `μ ≤ L` in `[0, ∞]`, observation data `{(x_i, g_i, f_i)}_{i ∈ ι}` is `F_{μ, L}`-interpolable
in a Hilbert space `E` if and only if the quadratic condition `funcInterpCond μ L` holds for every
pair `(i, j)`. -/
theorem funcInterp_iff {ι : Type*} {μ L : ℝ≥0∞} (hμL : μ ≤ L) {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ L x g f ↔
      ∀ i j : ι, funcInterpCond μ L (x i) (g i) (f i) (x j) (g j) (f j) := by
  by_cases hμt : μ = ⊤
  · have hLt : L = ⊤ := top_unique (hμt ▸ hμL)
    subst hμt hLt
    rw [funcInterp_top_iff]
    refine forall₂_congr fun i j ↦ ?_
    simp [funcInterpCond_def]
  by_cases hLt : L = ⊤
  · subst hLt
    rw [funcInterp_of_ne_top_top hμt]
    refine forall₂_congr fun i j ↦ ?_
    simp [funcInterpCond_top hμt]
  rcases hμL.eq_or_lt with rfl | hlt
  · by_cases hμ0 : μ = 0
    · subst hμ0
      rw [funcInterp_zero_zero_iff]
      refine forall₂_congr fun i j ↦ ?_
      simp [funcInterpCond_def, sub_eq_zero]
    · rw [funcInterp_diag_pos_iff hμ0 hμt]
      refine forall₂_congr fun i j ↦ ?_
      simp [funcInterpCond_def, hμt]
  · simp only [funcInterpCond_of_lt hlt hLt]
    by_cases hμ0 : μ = 0
    · subst hμ0
      exact funcInterp_zero_lt_top_iff hlt.ne' hLt
    · exact funcInterp_pos_lt_iff hμ0 hlt hLt

/-- **Unconditional Function Interpolation Equivalence** on nontrivial spaces with nonempty
observation sets (`μ ≤ L` follows automatically from `F_{μ, L}`-interpolability). -/
theorem funcInterp_iff_of_nontrivial_nonempty [Nontrivial E] {ι : Type*} [Nonempty ι]
    {μ L : ℝ≥0∞} {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ L x g f ↔
      ∀ i j : ι, funcInterpCond μ L (x i) (g i) (f i) (x j) (g j) (f j) := by
  by_cases hμL : μ ≤ L
  · exact funcInterp_iff hμL
  · have hgt : L < μ := lt_of_not_ge hμL
    refine ⟨fun h ↦ False.elim (hμL (le_of_isFuncInterpolable_of_nontrivial h)),
      fun h ↦ ?_⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := h i₀ i₀
    simp [funcInterpCond_def, hgt] at h0

/-- Smooth convex function interpolation (`0 < L < ∞`): `F_{0, L}`-interpolability holds iff
`1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ f j - f i - ⟪g i, x j - x i⟫_ℝ` for all `i, j`. -/
theorem funcInterp_zero_lt_iff {ι : Type*} {L : ℝ} (hL : 0 < L)
    {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable 0 (ENNReal.ofReal L) x g f ↔
      ∀ i j : ι, (1 / (2 * L)) * ‖g i - g j‖ ^ 2 ≤ f j - f i - ⟪g i, x j - x i⟫_ℝ := by
  rw [funcInterp_iff zero_le]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal L := ENNReal.ofReal_pos.2 hL
  refine forall₂_congr fun i j ↦ ?_
  rw [funcInterpCond_of_lt hpos ENNReal.ofReal_ne_top, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal hL.le, qHatFunc_zero]
  exact sub_nonneg

end MainTheorems

end Papers.arxiv_2410_14811

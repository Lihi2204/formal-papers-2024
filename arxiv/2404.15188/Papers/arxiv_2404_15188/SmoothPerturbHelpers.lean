module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_15188.SphericalParseval

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.Convex.Tomography.SphericalAverage

/-!
# Analytic Helpers for Smooth Axial Perturbations on the Sphere

Formalizes four self-contained analytic building blocks used in the smooth axial perturbation
construction of `arXiv:2404.15188`, proved entirely under standard Lean axioms:

1. **Smooth odd Hadamard division** (`hadamardDivAxis`): dividing a smooth even rotationally
   invariant function vanishing on `e⊥` by `⟪x, e⟫_ℝ` yields a smooth odd rotationally invariant
   function on `ℝⁿ \ {0}`.
2. **Smooth cap-supported bump** (`bumpG`): an explicit smooth, even, `(-1)`-homogeneous,
   rotationally invariant bump supported on punctured spherical caps around `±e`, together with the
   negative-integral sign lemma (`exists_bumpG_integral_neg`).
3. **Positive axial comparison function** (`funcH`): `‖x‖⁻¹ - ‖2x - ⟪x, e⟫_ℝ e‖⁻¹`, its explicit
   homogeneous Fourier transform (`homogFourier_funcH`), nonnegativity and pole positivity, and the
   Parseval positivity lemma (`integral_homogFourier_mul_funcH_pos`).
4. **Exact third-order odd-power Taylor remainder** (`oddPowerRemainder`): integral remainder
   formula and smoothness on `(-1, 1)` for `(1 + u)^γ - (1 - u)^γ = 2γu + u^3 R_γ(u)`.

## Main declarations

- `Papers.arxiv_2404_15188.hadamardDivAxis`, `contDiffOn_hadamardDivAxis`
- `Papers.arxiv_2404_15188.bumpG`, `contDiffOn_bumpG`, `exists_bumpG_integral_neg`
- `Papers.arxiv_2404_15188.stretchPerpMap`, `funcH`, `homogFourier_funcH`,
  `integral_homogFourier_mul_funcH_pos`
- `Papers.arxiv_2404_15188.oddPowerRemainder`, `contDiffOn_oddPowerRemainder`,
  `oddPower_taylor_identity`

## Source correspondence

`main.tex`, Section 4 (`Proof of Theorem 3`):
- Lines 245–255 (`\label{IntG}`): `bumpG`, `contDiffOn_bumpG`, `exists_bumpG_integral_neg`
- Lines 256–270 (`\label{IntH}`): `stretchPerpMap`, `funcH`, `homogFourier_funcH`,
  `integral_homogFourier_mul_funcH_pos`
- Lines 280–292: `hadamardDivAxis`, `contDiffOn_hadamardDivAxis`
- Lines 322–328: `oddPowerRemainder`, `contDiffOn_oddPowerRemainder`, `oddPower_taylor_identity`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2404_15188

/-! ### Private geometric helpers -/

/-- Extending a unit vector `e` in `ℝⁿ` (`n ≥ 1`) to an orthonormal basis with `b 0 = e`. -/
private lemma exists_orthonormalBasis_zero_eq {n : ℕ} (hn : 1 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b ⟨0, by omega⟩ = e := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ e)) := by
    refine ⟨fun i ↦ he, ?_⟩
    intro i j hij
    exfalso
    apply hij
    apply Subtype.ext
    have hi : i.1 = i₀ := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = i₀ := Set.mem_singleton_iff.mp j.2
    exact hi.trans hj.symm
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb i₀ (Set.mem_singleton i₀)⟩

/-- Reflection across the line `ℝ ∙ e` for a unit vector `e`: fixes `e` and negates `e⊥`. -/
private def reflectAxis {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ -v + (2 * ⟪v, e⟫_ℝ) • e
      map_add' := fun u v ↦ by
        rw [inner_add_left, mul_add, add_smul, neg_add]; abel
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_neg, smul_add, smul_smul]
        congr 2; ring }
  have hinv : ∀ v, f (f v) = v := fun v ↦ by
    change -(-v + (2 * ⟪v, e⟫_ℝ) • e) +
        (2 * ⟪-v + (2 * ⟪v, e⟫_ℝ) • e, e⟫_ℝ) • e = v
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hee, mul_one]
    have hcoeff : 2 * (-⟪v, e⟫_ℝ + 2 * ⟪v, e⟫_ℝ) = 2 * ⟪v, e⟫_ℝ := by ring
    rw [hcoeff, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]
  have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      change ‖-v + (2 * ⟪v, e⟫_ℝ) • e‖ ^ 2 = ‖v‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
        inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm e v, hee]
      ring
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  ⟨LinearEquiv.ofInvolutive f hinv, hnorm⟩

/-! ### 1. Smooth odd Hadamard division by `⟪x, e⟫_ℝ` -/

/-- Smooth odd division of a function `F : ℝⁿ → ℝ` by the axis coordinate `⟪x, e⟫_ℝ`, extended by
`0` on the equatorial hyperplane `e⊥`. -/
def hadamardDivAxis {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ⟪x, e⟫_ℝ = 0 then 0 else F x / ⟪x, e⟫_ℝ

/-- Definitional unfolding of `hadamardDivAxis`. -/
theorem hadamardDivAxis_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hadamardDivAxis e F x = if ⟪x, e⟫_ℝ = 0 then 0 else F x / ⟪x, e⟫_ℝ := by
  unfold hadamardDivAxis; rfl

/-- On the hyperplane `⟪x, e⟫_ℝ = 0`, `hadamardDivAxis e F x` vanishes. -/
@[simp]
theorem hadamardDivAxis_of_inner_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ⟪x, e⟫_ℝ = 0) :
    hadamardDivAxis e F x = 0 := by
  rw [hadamardDivAxis_def, ite_eq_left_iff.mpr (fun hne ↦ (hne h).elim)]

/-- Away from the hyperplane `⟪x, e⟫_ℝ = 0`, `hadamardDivAxis e F x = F x / ⟪x, e⟫_ℝ`. -/
theorem hadamardDivAxis_of_inner_ne_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ⟪x, e⟫_ℝ ≠ 0) :
    hadamardDivAxis e F x = F x / ⟪x, e⟫_ℝ := by
  rw [hadamardDivAxis_def, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]

/-- Multiplying `hadamardDivAxis e F x` by `⟪x, e⟫_ℝ` recovers `F x` on `ℝⁿ \ {0}` whenever `F`
vanishes on `e⊥ \ {0}`. -/
theorem inner_mul_hadamardDivAxis {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF0 : ∀ x ≠ 0, ⟪x, e⟫_ℝ = 0 → F x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪x, e⟫_ℝ * hadamardDivAxis e F x = F x := by
  by_cases h : ⟪x, e⟫_ℝ = 0
  · rw [hadamardDivAxis_of_inner_eq_zero h, mul_zero, hF0 x hx h]
  · rw [hadamardDivAxis_of_inner_ne_zero h, mul_div_cancel₀ _ h]

/-- If `F` is even, then `hadamardDivAxis e F` is odd. -/
theorem hadamardDivAxis_neg_of_even {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hFeven : ∀ x, F (-x) = F x)
    (x : EuclideanSpace ℝ (Fin n)) :
    hadamardDivAxis e F (-x) = -hadamardDivAxis e F x := by
  by_cases h : ⟪x, e⟫_ℝ = 0
  · have hneg : ⟪-x, e⟫_ℝ = 0 := by rw [inner_neg_left, h, neg_zero]
    rw [hadamardDivAxis_of_inner_eq_zero h, hadamardDivAxis_of_inner_eq_zero hneg, neg_zero]
  · have hneg : ⟪-x, e⟫_ℝ ≠ 0 := by rw [inner_neg_left, neg_ne_zero]; exact h
    rw [hadamardDivAxis_of_inner_ne_zero h, hadamardDivAxis_of_inner_ne_zero hneg,
      inner_neg_left, hFeven, div_neg]

/-- Rotational invariance about `e` is preserved by `hadamardDivAxis`. -/
theorem hadamardDivAxis_rot_inv {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (hFrot : ∀ x, F (T x) = F x)
    (x : EuclideanSpace ℝ (Fin n)) :
    hadamardDivAxis e F (T x) = hadamardDivAxis e F x := by
  have hin : ⟪T x, e⟫_ℝ = ⟪x, e⟫_ℝ := by
    calc ⟪T x, e⟫_ℝ = ⟪T x, T e⟫_ℝ := by rw [hTe]
      _ = ⟪x, e⟫_ℝ := T.inner_map_map x e
  by_cases h : ⟪x, e⟫_ℝ = 0
  · have hT : ⟪T x, e⟫_ℝ = 0 := hin.trans h
    rw [hadamardDivAxis_of_inner_eq_zero hT, hadamardDivAxis_of_inner_eq_zero h]
  · have hT : ⟪T x, e⟫_ℝ ≠ 0 := by rwa [hin]
    rw [hadamardDivAxis_of_inner_ne_zero hT, hadamardDivAxis_of_inner_ne_zero h, hin, hFrot]

/-- Linearity of `hadamardDivAxis` in the function argument. -/
theorem hadamardDivAxis_linear_comb {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (a b : ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hadamardDivAxis e (fun y ↦ a * F₁ y + b * F₂ y) x =
      a * hadamardDivAxis e F₁ x + b * hadamardDivAxis e F₂ x := by
  rw [hadamardDivAxis_def, hadamardDivAxis_def, hadamardDivAxis_def]
  split_ifs
  · ring
  · ring

/-- Homogeneity of `hadamardDivAxis`: dividing an `α`-homogeneous function by `⟪x, e⟫_ℝ` lowers the
homogeneity degree by `1`. -/
theorem hadamardDivAxis_smul_pos {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, F (t • x) = t ^ α * F x)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    hadamardDivAxis e F (t • x) = t ^ (α - 1) * hadamardDivAxis e F x := by
  by_cases h : ⟪x, e⟫_ℝ = 0
  · have ht0 : ⟪t • x, e⟫_ℝ = 0 := by rw [real_inner_smul_left, h, mul_zero]
    rw [hadamardDivAxis_of_inner_eq_zero ht0, hadamardDivAxis_of_inner_eq_zero h, mul_zero]
  · have ht0 : ⟪t • x, e⟫_ℝ ≠ 0 := by rw [real_inner_smul_left]; exact mul_ne_zero ht.ne' h
    rw [hadamardDivAxis_of_inner_ne_zero ht0, hadamardDivAxis_of_inner_ne_zero h,
      real_inner_smul_left, hFhom t ht x hx, Real.rpow_sub ht, Real.rpow_one]
    field_simp [ht.ne', h]

/-- **Smooth Hadamard division theorem**: if `F` is smooth on `ℝⁿ \ {0}`, even, invariant under all
orthogonal transformations fixing the unit vector `e`, and vanishes on `e⊥ \ {0}`, then
`hadamardDivAxis e F` is smooth on `ℝⁿ \ {0}`. -/
theorem contDiffOn_hadamardDivAxis {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hF_even : ∀ x, F (-x) = F x)
    (hF_rot : ∀ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      T e = e → ∀ x, F (T x) = F x)
    (hF_zero : ∀ x ≠ 0, ⟪x, e⟫_ℝ = 0 → F x = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hadamardDivAxis e F) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪x, e⟫_ℝ ≠ 0}
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := {x | x - ⟪x, e⟫_ℝ • e ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    isOpen_ne.preimage (continuous_id.inner continuous_const)
  have hU₂_open : IsOpen U₂ := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) :=
      continuous_id.inner continuous_const
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - ⟪x, e⟫_ℝ • e) :=
      continuous_id.sub (h1.smul continuous_const)
    exact isOpen_ne.preimage hcont
  have hU₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) (hadamardDivAxis e F) U₁ := by
    have hU₁_sub : U₁ ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := fun x hx h0 ↦ by
      subst h0; exact hx (inner_zero_left e)
    have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ F x / ⟪x, e⟫_ℝ) U₁ :=
      (hF_smooth.mono hU₁_sub).div (contDiff_id.inner ℝ contDiff_const).contDiffOn
        (fun x hx ↦ hx)
    exact hdiv.congr fun x hx ↦ hadamardDivAxis_of_inner_ne_zero hx
  let γ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x t ↦ (x - ⟪x, e⟫_ℝ • e) + (t * ⟪x, e⟫_ℝ) • e
  let H : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∫ t in (0 : ℝ)..1, (fderiv ℝ F (γ x t)) e
  have hγ_ne : ∀ x ∈ U₂, ∀ t : ℝ, γ x t ≠ 0 := by
    intro x hx t h0
    apply hx
    have hin : ⟪γ x t, e⟫_ℝ = t * ⟪x, e⟫_ℝ := by
      dsimp only [γ]
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hee]
      ring
    have hproj : γ x t - ⟪γ x t, e⟫_ℝ • e = x - ⟪x, e⟫_ℝ • e := by
      rw [hin]; dsimp only [γ]; abel
    rw [← hproj, h0, inner_zero_left, zero_smul, sub_zero]
  have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) H U₂ := by
    have hfderiv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (fderiv ℝ F z) e)
        {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
      (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn
        (hF_smooth.fderiv_of_isOpen isOpen_compl_singleton (by simp))
    have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry γ) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (p.1 - ⟪p.1, e⟫_ℝ • e) + (p.2 * ⟪p.1, e⟫_ℝ) • e)
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪p.1, e⟫_ℝ) :=
        contDiff_fst.inner ℝ contDiff_const
      exact (contDiff_fst.sub (h1.smul contDiff_const)).add
        ((contDiff_snd.mul h1).smul contDiff_const)
    have hint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun x t ↦ (fderiv ℝ F (γ x t)) e) (U₂ ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hfderiv_cd.comp hγ_cd.contDiffOn fun p hp ↦ hγ_ne p.1 hp.1 p.2
    exact hint_cd.parametric_intervalIntegral hU₂_open
  have hU₂_eq : ∀ x ∈ U₂, hadamardDivAxis e F x = H x := by
    intro x hx
    by_cases hxe : ⟪x, e⟫_ℝ = 0
    · rw [hadamardDivAxis_of_inner_eq_zero hxe]
      have hγ_const : ∀ t : ℝ, γ x t = x := fun t ↦ by
        dsimp only [γ]; rw [hxe, mul_zero, zero_smul, sub_zero, add_zero]
      have hHx : H x = (fderiv ℝ F x) e := by
        dsimp only [H]
        simp [hγ_const]
      rw [hHx]
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        apply hx; rw [h0, inner_zero_left, zero_smul, sub_zero]
      have hdiff : DifferentiableAt ℝ F x :=
        (hF_smooth.differentiableOn (by simp)).differentiableAt
          (isOpen_compl_singleton.mem_nhds hx_ne)
      let R := reflectAxis e he
      have hRe : R e = e := by
        change -e + (2 * ⟪e, e⟫_ℝ) • e = e
        rw [hee, mul_one, two_smul, neg_add_cancel_left]
      have hsym : (fun s : ℝ ↦ F (x + s • e)) = fun s : ℝ ↦ F (x - s • e) := by
        ext s
        have hR_val : R (x + s • e) = -(x - s • e) := by
          change -(x + s • e) + (2 * ⟪x + s • e, e⟫_ℝ) • e = -(x - s • e)
          rw [inner_add_left, hxe, zero_add, real_inner_smul_left, hee, mul_one,
            neg_add, neg_sub]
          have h2s : (2 * s) • e = s • e + s • e := by rw [← add_smul]; ring_nf
          rw [h2s, add_assoc, neg_add_cancel_left]
          abel
        calc F (x + s • e) = F (R (x + s • e)) := (hF_rot R hRe (x + s • e)).symm
          _ = F (-(x - s • e)) := by rw [hR_val]
          _ = F (x - s • e) := hF_even _
      have hd_plus : HasDerivAt (fun s : ℝ ↦ F (x + s • e)) ((fderiv ℝ F x) e) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
        have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e) := by
          simpa [zero_smul, add_zero] using hdiff.hasFDerivAt
        exact hF0.comp_hasDerivAt 0 hlin
      have hd_minus : HasDerivAt (fun s : ℝ ↦ F (x - s • e)) (-((fderiv ℝ F x) e)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x - s • e) (-e) 0 := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub x
        have hF0 : HasFDerivAt F (fderiv ℝ F x) (x - (0 : ℝ) • e) := by
          simpa [zero_smul, sub_zero] using hdiff.hasFDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ F (x - s • e)) ((fderiv ℝ F x) (-e)) 0 :=
          hF0.comp_hasDerivAt 0 hlin
        rwa [map_neg] at hcomp
      rw [← hsym] at hd_minus
      have heq := hd_plus.unique hd_minus
      linarith
    · rw [hadamardDivAxis_of_inner_ne_zero hxe]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ F (γ x s)) (⟪x, e⟫_ℝ * (fderiv ℝ F (γ x t)) e) t := by
        intro t _
        have hdiff : DifferentiableAt ℝ F (γ x t) :=
          (hF_smooth.differentiableOn (by simp)).differentiableAt
            (isOpen_compl_singleton.mem_nhds (hγ_ne x hx t))
        have hγd : HasDerivAt (γ x) (⟪x, e⟫_ℝ • e) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪x, e⟫_ℝ) ⟪x, e⟫_ℝ t := by
            simpa using (hasDerivAt_id t).mul_const ⟪x, e⟫_ℝ
          exact (h1.smul_const e).const_add (x - ⟪x, e⟫_ℝ • e)
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hγd
        simpa [Function.comp_def, map_smul, smul_eq_mul] using hcomp
      have hcont : ContinuousOn (fun t : ℝ ↦ ⟪x, e⟫_ℝ * (fderiv ℝ F (γ x t)) e)
          (Set.uIcc (0 : ℝ) 1) := by
        have hfderiv_cont : ContinuousOn (fun z ↦ (fderiv ℝ F z) e)
            {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
          ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
            (hF_smooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)))
        have hγ_cont : Continuous (γ x) := by
          dsimp only [γ]
          exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
        exact continuousOn_const.mul
          (hfderiv_cont.comp hγ_cont.continuousOn fun t _ ↦ hγ_ne x hx t)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hftc
      have hγ1 : γ x 1 = x := by
        dsimp only [γ]; rw [one_mul, sub_add_cancel]
      have hγ0 : γ x 0 = x - ⟪x, e⟫_ℝ • e := by
        dsimp only [γ]; rw [zero_mul, zero_smul, add_zero]
      have hFγ0 : F (x - ⟪x, e⟫_ℝ • e) = 0 := by
        refine hF_zero (x - ⟪x, e⟫_ℝ • e) hx ?_
        rw [inner_sub_left, real_inner_smul_left, hee, mul_one, sub_self]
      rw [hγ1, hγ0, hFγ0, sub_zero] at hftc
      exact (div_eq_iff hxe).mpr (by rw [mul_comm]; exact hftc.symm)
  have hU₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) (hadamardDivAxis e F) U₂ :=
    hH_cd.congr hU₂_eq
  intro x hx
  by_cases hxe : ⟪x, e⟫_ℝ = 0
  · have hx₂ : x ∈ U₂ := by
      change x - ⟪x, e⟫_ℝ • e ≠ 0
      rw [hxe, zero_smul, sub_zero]
      exact hx
    exact (hU₂_cd.contDiffAt (hU₂_open.mem_nhds hx₂)).contDiffWithinAt
  · exact (hU₁_cd.contDiffAt (hU₁_open.mem_nhds hxe)).contDiffWithinAt

/-! ### 2. Smooth rotationally invariant cap-supported bump `bumpG` -/

/-- Smooth, even, `(-1)`-homogeneous, rotationally invariant bump function supported on the
punctured spherical caps `{c < ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 < 1}`. -/
def bumpG {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else
    ‖x‖⁻¹ * (expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c) *
      expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2))

/-- Definitional unfolding of `bumpG`. -/
theorem bumpG_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bumpG e c x = if x = 0 then 0 else
      ‖x‖⁻¹ * (expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c) *
        expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2)) := by
  unfold bumpG; rfl

/-- Value of `bumpG` at the origin. -/
@[simp]
theorem bumpG_zero {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    bumpG e c 0 = 0 := by
  rw [bumpG_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Value of `bumpG` away from the origin. -/
theorem bumpG_of_ne_zero {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bumpG e c x = ‖x‖⁻¹ * (expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c) *
      expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2)) := by
  rw [bumpG_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

/-- Nonnegativity of `bumpG` everywhere on `ℝⁿ`. -/
theorem bumpG_nonneg {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bumpG e c x := by
  rw [bumpG_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg x))
      (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- Exact positivity locus of `bumpG` away from the origin. -/
theorem bumpG_pos_iff {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < bumpG e c x ↔ c < ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 ∧ ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 < 1 := by
  rw [bumpG_of_ne_zero e c hx]
  have hnorm_inv : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  constructor
  · intro hpos
    have hprod : 0 < expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c) *
        expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2) :=
      pos_of_mul_pos_right hpos hnorm_inv.le
    have h1 : expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have h2 : expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
    rw [ne_eq, expNegInvGlue.zero_iff_nonpos, not_le] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact mul_pos hnorm_inv
      (mul_pos (expNegInvGlue.pos_of_pos (by linarith))
        (expNegInvGlue.pos_of_pos (by linarith)))

/-- Evenness of `bumpG`. -/
theorem bumpG_neg {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bumpG e c (-x) = bumpG e c x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [bumpG_of_ne_zero e c hnx, bumpG_of_ne_zero e c hx,
      norm_neg, inner_neg_left, neg_sq]

/-- `bumpG` vanishes at the positive pole `e` for any unit vector `e`. -/
theorem bumpG_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (c : ℝ) :
    bumpG e c e = 0 := by
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; norm_num at he
  rw [bumpG_of_ne_zero e c he_ne, real_inner_self_eq_norm_sq, he]
  simp [expNegInvGlue.zero]

/-- `bumpG` vanishes at the negative pole `-e` for any unit vector `e`. -/
theorem bumpG_neg_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (c : ℝ) :
    bumpG e c (-e) = 0 := by
  rw [bumpG_neg, bumpG_pole_eq_zero he]

/-- `bumpG` vanishes whenever `⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 ≤ c`. -/
theorem bumpG_eq_zero_of_sq_le {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (h : ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 ≤ c) :
    bumpG e c x = 0 := by
  rw [bumpG_def]
  split_ifs
  · rfl
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul, mul_zero]

/-- Positive `(-1)`-homogeneity of `bumpG`. -/
theorem bumpG_smul_pos {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bumpG e c (t • x) = t ^ (-1 : ℝ) * bumpG e c x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  rw [bumpG_of_ne_zero e c htx, bumpG_of_ne_zero e c hx,
    norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_left, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne'), mul_inv, Real.rpow_neg_one, mul_assoc]

/-- Rotational invariance of `bumpG` under linear isometries fixing `e`. -/
theorem bumpG_rot_inv {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (c : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    bumpG e c (T x) = bumpG e c x := by
  have hin : ⟪T x, e⟫_ℝ = ⟪x, e⟫_ℝ := by
    calc ⟪T x, e⟫_ℝ = ⟪T x, T e⟫_ℝ := by rw [hTe]
      _ = ⟪x, e⟫_ℝ := T.inner_map_map x e
  by_cases hx : x = 0
  · subst hx; simp
  · have hTx : T x ≠ 0 := fun h0 ↦ hx (T.injective (by simpa using h0))
    rw [bumpG_of_ne_zero e c hTx, bumpG_of_ne_zero e c hx, hin, T.norm_map]

/-- Smoothness of `bumpG e c` on `ℝⁿ \ {0}`. -/
theorem contDiffOn_bumpG {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bumpG e c) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have hnorm_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_norm_rpow (-1 : ℝ)).congr fun x _ ↦ (Real.rpow_neg_one ‖x‖).symm
  have hnorm_sq : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
    have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, x⟫_ℝ) :=
      contDiff_id.inner ℝ contDiff_id
    exact hsq.contDiffOn.congr fun x _ ↦ (real_inner_self_eq_norm_sq x).symm
  have hquot : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (((contDiff_id.inner ℝ contDiff_const).pow 2).contDiffOn).div hnorm_sq
      fun x (hx : x ≠ 0) ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hglue1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ expNegInvGlue (⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2 - c))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    expNegInvGlue.contDiff.comp_contDiffOn (hquot.sub contDiffOn_const)
  have hglue2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ expNegInvGlue (1 - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 2))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    expNegInvGlue.contDiff.comp_contDiffOn (contDiffOn_const.sub hquot)
  exact (hnorm_inv.mul (hglue1.mul hglue2)).congr fun x (hx : x ≠ 0) ↦ bumpG_of_ne_zero e c hx

/-- Any continuous even function `w` on the unit sphere `S^{n-1}` (`n ≥ 2`) that is strictly
negative at a unit vector `e` has strictly negative spherical pairing with `bumpG e c` for a
suitable cap threshold `c ∈ (0, 1)`. -/
theorem exists_bumpG_integral_neg {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hw_cont : Continuous w)
    (hw_even : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      w ⟨-ξ.1, by simp⟩ = w ξ)
    (hw_neg : w ⟨e, mem_sphere_zero_iff_norm.mpr he⟩ < 0) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        w ξ * bumpG e c ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) < 0 := by
  let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt (x := eSph))
    (-w eSph) (neg_pos.mpr hw_neg)
  let c : ℝ := max (1 / 2 : ℝ) (1 - min (δ ^ 2 / 4) (1 / 4))
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    exact max_lt (by norm_num) (by
      have hmin_pos : 0 < min (δ ^ 2 / 4) (1 / 4) := lt_min (by positivity) (by norm_num)
      linarith)
  have hw_neg_on_cap : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      c < ⟪ξ.1, e⟫_ℝ ^ 2 → w ξ < 0 := by
    intro ξ hξc
    have hξ_norm : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hcs : |⟪ξ.1, e⟫_ℝ| ≤ 1 := by
      simpa [hξ_norm, he] using abs_real_inner_le_norm ξ.1 e
    have hone_sub : 1 - |⟪ξ.1, e⟫_ℝ| < δ ^ 2 / 4 := by
      have hsq_le : ⟪ξ.1, e⟫_ℝ ^ 2 ≤ |⟪ξ.1, e⟫_ℝ| := by
        rw [← sq_abs]; nlinarith [abs_nonneg ⟪ξ.1, e⟫_ℝ]
      have hc_ge : 1 - min (δ ^ 2 / 4) (1 / 4) ≤ c := le_max_right _ _
      have hmin_le : min (δ ^ 2 / 4) (1 / 4) ≤ δ ^ 2 / 4 := min_le_left _ _
      linarith
    have hnear : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        1 - ⟪u.1, e⟫_ℝ < δ ^ 2 / 4 → w u < 0 := by
      intro u hu
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hdist_sq : dist u eSph ^ 2 < δ ^ 2 := by
        have hcalc : dist u eSph ^ 2 = 2 * (1 - ⟪u.1, e⟫_ℝ) := by
          change dist u.1 e ^ 2 = 2 * (1 - ⟪u.1, e⟫_ℝ)
          rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
            inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hu_norm, he, real_inner_comm e u.1]
          ring
        rw [hcalc]
        nlinarith [sq_pos_of_pos hδ_pos]
      have hdist : dist u eSph < δ := by nlinarith [dist_nonneg (x := u) (y := eSph)]
      have hdiff := hδ hdist
      rw [Real.dist_eq] at hdiff
      linarith [(abs_lt.mp hdiff).2]
    rcases le_or_gt 0 ⟪ξ.1, e⟫_ℝ with hnn | hneg
    · rw [abs_of_nonneg hnn] at hone_sub
      exact hnear ξ hone_sub
    · rw [abs_of_neg hneg] at hone_sub
      have hneg_w := hnear ⟨-ξ.1, by simp⟩ (by simpa [inner_neg_left] using hone_sub)
      rwa [hw_even ξ] at hneg_w
  refine ⟨c, hc_mem, ?_⟩
  have hcont_prod : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      w ξ * bumpG e c ξ.1) := by
    refine hw_cont.mul ((contDiffOn_bumpG e c).continuousOn.comp_continuous
      continuous_subtype_val fun ξ ↦ ?_)
    intro h0
    have h1 := mem_sphere_zero_iff_norm.mp ξ.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hle : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      w ξ * bumpG e c ξ.1 ≤ (0 : ℝ) := by
    intro ξ
    have hξ_norm : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    rcases lt_or_ge c (⟪ξ.1, e⟫_ℝ ^ 2) with hgt | hle_c
    · exact mul_nonpos_of_nonpos_of_nonneg (hw_neg_on_cap ξ hgt).le (bumpG_nonneg e c ξ.1)
    · rw [bumpG_eq_zero_of_sq_le e c (by simpa [hξ_norm] using hle_c), mul_zero]
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq (by omega : 1 ≤ n) he
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₁ ≠ i₀ := by
    intro h
    have hval : i₁.1 = i₀.1 := congrArg Fin.val h
    change 1 = 0 at hval
    omega
  let v : EuclideanSpace ℝ (Fin n) := b i₁
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i₁
  have hv_orth : ⟪v, e⟫_ℝ = 0 := by
    rw [← hb0]; exact b.orthonormal.2 hi_ne
  let t : ℝ := Real.sqrt ((1 + c) / 2)
  let s : ℝ := Real.sqrt ((1 - c) / 2)
  let ξ₀ : EuclideanSpace ℝ (Fin n) := t • e + s • v
  have ht_sq : t ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith [hc_mem.1])
  have hs_sq : s ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith [hc_mem.2])
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    have hsq : ‖ξ₀‖ ^ 2 = 1 := by
      dsimp only [ξ₀]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm e v, real_inner_comm v e, hv_orth, he, hv_norm]
      nlinarith [ht_sq, hs_sq]
    nlinarith [norm_nonneg ξ₀]
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀_norm; norm_num at hξ₀_norm
  have hξ₀_in : ⟪ξ₀, e⟫_ℝ = t := by
    dsimp only [ξ₀]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hv_orth]
    ring
  have hξ₀_in_sq : ⟪ξ₀, e⟫_ℝ ^ 2 = (1 + c) / 2 := by rw [hξ₀_in, ht_sq]
  let ξ₀Sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨ξ₀, mem_sphere_zero_iff_norm.mpr hξ₀_norm⟩
  have hlt : ∃ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      w ξ * bumpG e c ξ.1 < (0 : ℝ) := by
    refine ⟨ξ₀Sph, mul_neg_of_neg_of_pos ?_ ?_⟩
    · exact hw_neg_on_cap ξ₀Sph (by rw [hξ₀_in_sq]; linarith [hc_mem.2])
    · rw [bumpG_pos_iff e c hξ₀_ne, hξ₀_norm, one_pow, div_one, hξ₀_in_sq]
      exact ⟨by linarith [hc_mem.2], by linarith [hc_mem.2]⟩
  have hlt_int := Convex.integral_toSphere_lt_of_continuous
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hcont_prod continuous_const hle hlt
  simpa using hlt_int

/-! ### 3. Function `funcH` and positive Parseval pairing -/

/-- Invertible linear map scaling `e⊥` by `2` while fixing the unit axis vector `e`:
`x ↦ 2 • x - ⟪x, e⟫_ℝ • e`. -/
def stretchPerpMap {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ (2 : ℝ) • x - ⟪x, e⟫_ℝ • e
      map_add' := fun x y ↦ by rw [smul_add, inner_add_left, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
        congr 1; ring_nf }
    { toFun := fun x ↦ (1 / 2 : ℝ) • x + ((1 / 2 : ℝ) * ⟪x, e⟫_ℝ) • e
      map_add' := fun x y ↦ by
        rw [smul_add, inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_add, smul_smul]
        rw [mul_left_comm, mul_comm r (1 / 2 : ℝ)] }
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hee]
      have h1 : (1 / 2 : ℝ) * ⟪x, e⟫_ℝ + (1 / 2 : ℝ) * ⟪x, e⟫_ℝ * 1 = ⟪x, e⟫_ℝ := by ring
      rw [h1, smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        show (2 : ℝ) * ((1 / 2 : ℝ) * ⟪x, e⟫_ℝ) = ⟪x, e⟫_ℝ by ring]
      abel_nf)
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hee]
      have h1 : 2 * ⟪x, e⟫_ℝ - ⟪x, e⟫_ℝ * 1 = ⟪x, e⟫_ℝ := by ring
      rw [h1, smul_sub, smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
        show (1 / 2 : ℝ) * ⟪x, e⟫_ℝ = ⟪x, e⟫_ℝ * (1 / 2 : ℝ) by ring]
      abel_nf)

/-- Forward action of `stretchPerpMap`. -/
@[simp]
theorem stretchPerpMap_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    stretchPerpMap e he x = (2 : ℝ) • x - ⟪x, e⟫_ℝ • e := by
  unfold stretchPerpMap; rfl

/-- Inverse action of `stretchPerpMap`. -/
@[simp]
theorem stretchPerpMap_symm_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (stretchPerpMap e he).symm x = (1 / 2 : ℝ) • x + ((1 / 2 : ℝ) * ⟪x, e⟫_ℝ) • e := by
  unfold stretchPerpMap; rfl

/-- Squared norm of `stretchPerpMap e he x`: `4 ‖x‖² - 3 ⟪x, e⟫²`. -/
theorem norm_sq_stretchPerpMap {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖stretchPerpMap e he x‖ ^ 2 = 4 * ‖x‖ ^ 2 - 3 * ⟪x, e⟫_ℝ ^ 2 := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [stretchPerpMap_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e x, hee]
  ring

/-- Squared norm of `(stretchPerpMap e he).symm x`: `(1 / 4) * (‖x‖² + 3 ⟪x, e⟫²)`. -/
theorem norm_sq_stretchPerpMap_symm {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(stretchPerpMap e he).symm x‖ ^ 2 = (1 / 4 : ℝ) * (‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [stretchPerpMap_symm_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e x, hee]
  ring

/-- Determinant of `stretchPerpMap e he` is `2 ^ (n - 1)` for `n ≥ 1`. -/
private lemma det_stretchPerpMap {n : ℕ} (hn : 1 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    LinearMap.det (stretchPerpMap e he :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hn he
  let i₀ : Fin n := ⟨0, by omega⟩
  let d : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 2
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis
      (stretchPerpMap e he : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hTj : (stretchPerpMap e he : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) (b.toBasis j) =
        d j • b.toBasis j := by
      change (2 : ℝ) • b j - ⟪b j, e⟫_ℝ • e = d j • b j
      rw [← hb0]
      by_cases hj : j = i₀
      · subst hj
        have h1 : ⟪b i₀, b i₀⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
        have hd0 : d i₀ = 1 := ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
        rw [hd0, h1, one_smul, two_smul, add_sub_cancel_right]
      · have h0 : ⟪b j, b i₀⟫_ℝ = 0 := b.orthonormal.2 hj
        have hdj : d j = 2 := ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)
        rw [hdj, h0, zero_smul, sub_zero]
    rw [hTj, map_smul, Finsupp.smul_apply, smul_eq_mul, b.toBasis.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix b.toBasis, hdiag, Matrix.det_diagonal]
  have hprod := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)
  rw [← hprod]
  have hd0 : d i₀ = 1 := ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
  have herase : ∏ i ∈ Finset.univ.erase i₀, d i = (2 : ℝ) ^ (n - 1) := by
    have hcongr : ∀ i ∈ Finset.univ.erase i₀, d i = 2 := fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hi).1 h).elim
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hd0, one_mul, herase]

/-- Self-adjointness of `(stretchPerpMap e he).symm` as a continuous linear map. -/
private lemma adjoint_stretchPerpMap_symm {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.adjoint
        ((stretchPerpMap e he).toContinuousLinearEquiv.symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x =
      (stretchPerpMap e he).symm x := by
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stretchPerpMap e he).toContinuousLinearEquiv.symm :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hall : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪y, ContinuousLinearMap.adjoint S x - (stretchPerpMap e he).symm x⟫_ℝ = 0 := by
    intro y
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(stretchPerpMap e he).symm y, x⟫_ℝ - ⟪y, (stretchPerpMap e he).symm x⟫_ℝ = 0
    rw [stretchPerpMap_symm_apply, stretchPerpMap_symm_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm e x]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))

/-- The smooth, even, `(-1)`-homogeneous, rotationally invariant comparison function
`H(x) = ‖x‖⁻¹ - ‖2 • x - ⟪x, e⟫_ℝ • e‖⁻¹` (extended by `0` at the origin). -/
def funcH {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else ‖x‖⁻¹ - ‖(2 : ℝ) • x - ⟪x, e⟫_ℝ • e‖⁻¹

/-- Definitional unfolding of `funcH`. -/
theorem funcH_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    funcH e x = if x = 0 then 0 else ‖x‖⁻¹ - ‖(2 : ℝ) • x - ⟪x, e⟫_ℝ • e‖⁻¹ := by
  unfold funcH; rfl

/-- Value of `funcH` at the origin. -/
@[simp]
theorem funcH_zero {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) : funcH e 0 = 0 := by
  rw [funcH_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Value of `funcH` away from the origin. -/
theorem funcH_of_ne_zero {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    funcH e x = ‖x‖⁻¹ - ‖(2 : ℝ) • x - ⟪x, e⟫_ℝ • e‖⁻¹ := by
  rw [funcH_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

/-- Nonnegativity of `funcH e` for any unit vector `e`. -/
theorem funcH_nonneg {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ funcH e x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [funcH_of_ne_zero e hx, sub_nonneg]
    have hcs : ⟪x, e⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : |⟪x, e⟫_ℝ| ≤ ‖x‖ := by simpa [he] using abs_real_inner_le_norm x e
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪x, e⟫_ℝ]
    have hsq : ‖x‖ ^ 2 ≤ ‖stretchPerpMap e he x‖ ^ 2 := by
      rw [norm_sq_stretchPerpMap he]; linarith
    have hle : ‖x‖ ≤ ‖(2 : ℝ) • x - ⟪x, e⟫_ℝ • e‖ := by
      change ‖x‖ ≤ ‖stretchPerpMap e he x‖
      nlinarith [norm_nonneg x, norm_nonneg (stretchPerpMap e he x)]
    exact inv_anti₀ (norm_pos_iff.mpr hx) hle

/-- Evenness of `funcH`. -/
theorem funcH_neg {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    funcH e (-x) = funcH e x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [funcH_of_ne_zero e hnx, funcH_of_ne_zero e hx, norm_neg, inner_neg_left]
    have h1 : (2 : ℝ) • (-x) - (-⟪x, e⟫_ℝ) • e = -((2 : ℝ) • x - ⟪x, e⟫_ℝ • e) := by
      rw [smul_neg, neg_smul, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
    rw [h1, norm_neg]

/-- `funcH e` vanishes at the positive pole `e` for any unit vector `e`. -/
theorem funcH_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    funcH e e = 0 := by
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; norm_num at he
  rw [funcH_of_ne_zero e he_ne, real_inner_self_eq_norm_sq, he, one_pow, one_smul, two_smul,
    add_sub_cancel_right, he, sub_self]

/-- `funcH e` vanishes at the negative pole `-e` for any unit vector `e`. -/
theorem funcH_neg_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    funcH e (-e) = 0 := by
  rw [funcH_neg, funcH_pole_eq_zero he]

/-- Strict positivity of `funcH e` on `S^{n-1} \ {±e}`. -/
theorem funcH_pos_of_ne_poles {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hne : x ≠ e) (hneg : x ≠ -e) :
    0 < funcH e x := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  rw [funcH_of_ne_zero e hx_ne, sub_pos]
  have hcs : |⟪x, e⟫_ℝ| ≤ 1 := by simpa [hx_norm, he] using abs_real_inner_le_norm x e
  have hin_sq_lt : ⟪x, e⟫_ℝ ^ 2 < 1 := by
    have hle : ⟪x, e⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪x, e⟫_ℝ]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases sq_eq_one_iff.mp heq with h1 | hm1
    · apply hne
      have h0 : ‖x - e‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx_norm, he,
          real_inner_comm x e, h1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · apply hneg
      have h0 : ‖x + e‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx_norm, he,
          real_inner_comm x e, hm1]
        ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hsq_lt : ‖x‖ ^ 2 < ‖stretchPerpMap e he x‖ ^ 2 := by
    rw [norm_sq_stretchPerpMap he, hx_norm]; linarith
  have hlt : ‖x‖ < ‖(2 : ℝ) • x - ⟪x, e⟫_ℝ • e‖ := by
    change ‖x‖ < ‖stretchPerpMap e he x‖
    nlinarith [norm_nonneg x, norm_nonneg (stretchPerpMap e he x)]
  exact inv_strictAnti₀ (norm_pos_iff.mpr hx_ne) hlt

/-- Positive `(-1)`-homogeneity of `funcH`. -/
theorem funcH_smul_pos {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    funcH e (t • x) = t ^ (-1 : ℝ) * funcH e x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  rw [funcH_of_ne_zero e htx, funcH_of_ne_zero e hx, real_inner_smul_left]
  have hlin : (2 : ℝ) • (t • x) - (t * ⟪x, e⟫_ℝ) • e = t • ((2 : ℝ) • x - ⟪x, e⟫_ℝ • e) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_comm (2 : ℝ) t]
  rw [hlin, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, mul_inv,
    Real.rpow_neg_one]
  ring

/-- Rotational invariance of `funcH` under linear isometries fixing `e`. -/
theorem funcH_rot_inv {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    funcH e (T x) = funcH e x := by
  have hin : ⟪T x, e⟫_ℝ = ⟪x, e⟫_ℝ := by
    calc ⟪T x, e⟫_ℝ = ⟪T x, T e⟫_ℝ := by rw [hTe]
      _ = ⟪x, e⟫_ℝ := T.inner_map_map x e
  by_cases hx : x = 0
  · subst hx; simp
  · have hTx : T x ≠ 0 := fun h0 ↦ hx (T.injective (by simpa using h0))
    have hmap : (2 : ℝ) • T x - ⟪T x, e⟫_ℝ • e = T ((2 : ℝ) • x - ⟪x, e⟫_ℝ • e) := by
      rw [hin, map_sub, map_smul, map_smul, hTe]
    rw [funcH_of_ne_zero e hTx, funcH_of_ne_zero e hx, hmap, T.norm_map, T.norm_map]

/-- Smoothness of `funcH e` on `ℝⁿ \ {0}` for any unit vector `e`. -/
theorem contDiffOn_funcH {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (funcH e) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  let T := (stretchPerpMap e he).toContinuousLinearEquiv
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_norm_rpow (-1 : ℝ)).congr fun x _ ↦ (Real.rpow_neg_one ‖x‖).symm
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖T x‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hinv_cd.comp T.contDiff.contDiffOn fun x (hx : x ≠ 0) h0 ↦
      hx (T.injective (by simpa using h0))
  exact (hinv_cd.sub hT_cd).congr fun x (hx : x ≠ 0) ↦ funcH_of_ne_zero e hx

/-- Explicit homogeneous Fourier transform of `funcH e` in dimensions `n ≥ 2`:
`homogFourier (funcH e) x = c_n (‖x‖^{-n+1} - (‖x‖² + 3 ⟪x, e⟫²)^{(-n+1)/2})`. -/
theorem homogFourier_funcH {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    homogFourier (funcH e) x =
      paperConstC n *
        (‖x‖ ^ (-(n : ℝ) + 1) - (‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) ^ ((-(n : ℝ) + 1) / 2)) := by
  have : NeZero n := ⟨by omega⟩
  let T := (stretchPerpMap e he).toContinuousLinearEquiv
  have hfun : funcH e = fun y ↦ ‖y‖⁻¹ - ‖T y‖⁻¹ := by
    ext y
    by_cases hy : y = 0
    · subst hy; simp
    · exact funcH_of_ne_zero e hy
  have hα : -(n : ℝ) < (-1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_norm_rpow (-1 : ℝ)).congr fun y _ ↦ (Real.rpow_neg_one ‖y‖).symm
  have hinv_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      ‖t • y‖⁻¹ = t ^ (-1 : ℝ) * ‖y‖⁻¹ := fun t ht y _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖T y‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hinv_cd.comp T.contDiff.contDiffOn fun y (hy : y ≠ 0) h0 ↦
      hy (T.injective (by simpa using h0))
  have hT_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      ‖T (t • y)‖⁻¹ = t ^ (-1 : ℝ) * ‖T y‖⁻¹ := fun t ht y _ ↦ by
    rw [T.map_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  rw [hfun, homogFourier_sub hα hinv_cd hinv_hom hT_cd hT_hom x,
    homogFourier_inv_norm hn hx, homogFourier_inv_norm_comp_linearEquiv hn T hx]
  have hdet : |LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| =
      (2 : ℝ) ^ (n - 1) := by
    have hd := det_stretchPerpMap (by omega : 1 ≤ n) he
    have heq : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (stretchPerpMap e he : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := rfl
    rw [heq, hd, abs_of_pos (by positivity)]
  have hadj : ContinuousLinearMap.adjoint
      (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x =
      (stretchPerpMap e he).symm x := adjoint_stretchPerpMap_symm he x
  have hnorm_symm : ‖(stretchPerpMap e he).symm x‖ =
      (1 / 2 : ℝ) * (‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ ‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2 := by positivity
    have hsq : ‖(stretchPerpMap e he).symm x‖ ^ 2 =
        ((1 / 2 : ℝ) * (‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [norm_sq_stretchPerpMap_symm he, mul_pow,
        ← Real.rpow_two ((‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hnn]
      norm_num
    nlinarith [norm_nonneg ((stretchPerpMap e he).symm x),
      Real.rpow_nonneg hnn (1 / 2 : ℝ)]
  have hterm : ((2 : ℝ) ^ (n - 1))⁻¹ *
      ‖(stretchPerpMap e he).symm x‖ ^ (-(n : ℝ) + 1) =
      (‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2) ^ ((-(n : ℝ) + 1) / 2) := by
    have hnn : 0 ≤ ‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2 := by positivity
    rw [hnorm_symm, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnn _),
      ← Real.rpow_mul hnn, show (1 / 2 : ℝ) * (-(n : ℝ) + 1) = (-(n : ℝ) + 1) / 2 by ring]
    have hpow2 : ((2 : ℝ) ^ (n - 1))⁻¹ * (1 / 2 : ℝ) ^ (-(n : ℝ) + 1) = 1 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(n : ℝ) + 1) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring,
        Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    rw [← mul_assoc, hpow2, one_mul]
  rw [hdet, hadj, mul_assoc, hterm]
  ring

/-- Nonnegativity of `homogFourier (funcH e)` on `ℝⁿ \ {0}` (`n ≥ 2`). -/
theorem homogFourier_funcH_nonneg {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 ≤ homogFourier (funcH e) x := by
  rw [homogFourier_funcH hn he hx]
  refine mul_nonneg (paperConstC_pos hn).le (sub_nonneg.mpr ?_)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_neg : (-(n : ℝ) + 1) / 2 ≤ 0 := by linarith
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hle : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + 3 * ⟪x, e⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ⟪x, e⟫_ℝ]
  have hpow := Real.rpow_le_rpow_of_nonpos hx_sq_pos hle hexp_neg
  have hrew : (‖x‖ ^ 2) ^ ((-(n : ℝ) + 1) / 2) = ‖x‖ ^ (-(n : ℝ) + 1) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    congr 1; ring
  rwa [hrew] at hpow

/-- Strict positivity of `homogFourier (funcH e)` at the unit pole `e` (`n ≥ 2`). -/
theorem homogFourier_funcH_pole_pos {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    0 < homogFourier (funcH e) e := by
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; norm_num at he
  rw [homogFourier_funcH hn he he_ne, real_inner_self_eq_norm_sq, he]
  refine mul_pos (paperConstC_pos hn) (sub_pos.mpr ?_)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_neg : (-(n : ℝ) + 1) / 2 < 0 := by linarith
  have h4 : (1 : ℝ) ^ 2 + 3 * ((1 : ℝ) ^ 2) ^ 2 = 4 := by norm_num
  rw [h4, Real.one_rpow]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg

/-- Spherical Parseval identity and strict positivity for pairing `homogFourier q` with `funcH e`
for any smooth, even, `(-1)`-homogeneous function `q` that is strictly positive on `S^{n-1}`. -/
theorem integral_homogFourier_mul_funcH_pos {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_smooth : ContDiffOn ℝ (⊤ : ℕ∞) q {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hq_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, q (t • x) = t ^ (-1 : ℝ) * q x)
    (hq_even : ∀ x, q (-x) = q x)
    (hq_pos : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < q ξ.1) :
    ((∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier q ξ.1 * funcH e ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        q ξ.1 * homogFourier (funcH e) ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
    0 < ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      homogFourier q ξ.1 * funcH e ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hparseval :
      (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier q ξ.1 * funcH e ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        q ξ.1 * homogFourier (funcH e) ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    spherical_parseval_same_deg (k := 1) zero_lt_one (by linarith)
      hq_smooth hq_hom hq_even (contDiffOn_funcH he)
      (fun t ht x hx ↦ funcH_smul_pos e ht hx) (funcH_neg e)
  refine ⟨hparseval, ?_⟩
  rw [hparseval]
  have hH_hat_cd : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (funcH e))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (α := -1) (by linarith) (contDiffOn_funcH he)
      (fun t ht x hx ↦ funcH_smul_pos e ht hx)
  have hcont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      q ξ.1 * homogFourier (funcH e) ξ.1) := by
    have hval_ne : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ξ.1 ∈ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
      intro ξ h0
      have h1 := mem_sphere_zero_iff_norm.mp ξ.2
      have h0' : ξ.1 = 0 := h0
      rw [h0', norm_zero] at h1
      norm_num at h1
    exact (hq_smooth.continuousOn.comp_continuous continuous_subtype_val hval_ne).mul
      (hH_hat_cd.continuousOn.comp_continuous continuous_subtype_val hval_ne)
  have hle : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (0 : ℝ) ≤ q ξ.1 * homogFourier (funcH e) ξ.1 := by
    intro ξ
    have hξ_ne : ξ.1 ≠ 0 := fun h0 ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp ξ.2
      rw [h0, norm_zero] at h1; norm_num at h1
    exact mul_nonneg (hq_pos ξ).le (homogFourier_funcH_nonneg hn he hξ_ne)
  let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  have hlt : ∃ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (0 : ℝ) < q ξ.1 * homogFourier (funcH e) ξ.1 :=
    ⟨eSph, mul_pos (hq_pos eSph) (homogFourier_funcH_pole_pos hn he)⟩
  have hlt_int := Convex.integral_toSphere_lt_of_continuous
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    continuous_const hcont hle hlt
  simpa using hlt_int

/-! ### 4. Exact third-order odd-power Taylor remainder -/

/-- Exact third-order integral remainder in the odd-power expansion
`(1 + u)^γ - (1 - u)^γ = 2 * γ * u + u ^ 3 * oddPowerRemainder γ u` on `(-1, 1)`. -/
def oddPowerRemainder (γ u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * γ * (γ - 1) * (γ - 2) *
    ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ((1 + t * u) ^ (γ - 3) + (1 - t * u) ^ (γ - 3))

/-- Definitional unfolding of `oddPowerRemainder`. -/
theorem oddPowerRemainder_def (γ u : ℝ) :
    oddPowerRemainder γ u =
      (1 / 2 : ℝ) * γ * (γ - 1) * (γ - 2) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ((1 + t * u) ^ (γ - 3) + (1 - t * u) ^ (γ - 3)) := by
  unfold oddPowerRemainder; rfl

/-- Evenness of `oddPowerRemainder γ` in `u`. -/
theorem oddPowerRemainder_neg (γ u : ℝ) :
    oddPowerRemainder γ (-u) = oddPowerRemainder γ u := by
  rw [oddPowerRemainder_def, oddPowerRemainder_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- Smoothness of `oddPowerRemainder γ` on `(-1, 1)`. -/
theorem contDiffOn_oddPowerRemainder (γ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (oddPowerRemainder γ) (Set.Ioo (-1 : ℝ) 1) := by
  have hpos_plus : ∀ p : ℝ × ℝ, p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1 →
      0 < 1 + p.2 * p.1 := by
    rintro ⟨u, t⟩ ⟨⟨hu1, hu2⟩, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2]
  have hpos_minus : ∀ p : ℝ × ℝ, p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1 →
      0 < 1 - p.2 * p.1 := by
    rintro ⟨u, t⟩ ⟨⟨hu1, hu2⟩, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2]
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 + p.2 * p.1) ^ (γ - 3))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (contDiff_const.add (contDiff_snd.mul contDiff_fst)).contDiffOn.rpow_const_of_ne
      fun p hp ↦ (hpos_plus p hp).ne'
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.2 * p.1) ^ (γ - 3))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (contDiff_const.sub (contDiff_snd.mul contDiff_fst)).contDiffOn.rpow_const_of_ne
      fun p hp ↦ (hpos_minus p hp).ne'
  have hint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun u t : ℝ ↦
        (1 - t) ^ 2 * ((1 + t * u) ^ (γ - 3) + (1 - t * u) ^ (γ - 3)))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) :=
    ((contDiff_const.sub contDiff_snd).pow 2).contDiffOn.mul (h1.add h2)
  have hpar := hint_cd.parametric_intervalIntegral (μ := volume) isOpen_Ioo
  exact contDiffOn_const.mul hpar

/-- Single-sided third-order integral Taylor expansion of `(1 + u)^γ` on `(-1, 1)`. -/
private lemma one_add_rpow_taylor_three (γ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + u) ^ γ - (1 + γ * u + (1 / 2 : ℝ) * γ * (γ - 1) * u ^ 2) =
      (1 / 2 : ℝ) * u ^ 3 * γ * (γ - 1) * (γ - 2) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 + t * u) ^ (γ - 3) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + t * u := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    nlinarith [hu.1, hu.2, ht.1, ht.2]
  let P : ℝ → ℝ := fun t ↦
    (1 + t * u) ^ γ +
      (1 - t) * (u * γ * (1 + t * u) ^ (γ - 1)) +
      (1 / 2 : ℝ) * (1 - t) ^ 2 * (u ^ 2 * γ * (γ - 1) * (1 + t * u) ^ (γ - 2))
  have hP_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P
        ((1 / 2 : ℝ) * u ^ 3 * γ * (γ - 1) * (γ - 2) *
          ((1 - t) ^ 2 * (1 + t * u) ^ (γ - 3))) t := by
    intro t ht
    have htp : 0 < 1 + t * u := hpos t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * u) u t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const u).const_add (1 : ℝ)
    have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1mt2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have h := h1mt.pow 2
      convert h using 1; ring
    have hr0 : HasDerivAt (fun s : ℝ ↦ (1 + s * u) ^ γ)
        (u * γ * (1 + t * u) ^ (γ - 1)) t :=
      hlin.rpow_const (Or.inl htp.ne')
    have hr1 : HasDerivAt (fun s : ℝ ↦ (1 + s * u) ^ (γ - 1))
        (u * (γ - 1) * (1 + t * u) ^ (γ - 2)) t := by
      have h := hlin.rpow_const (p := γ - 1) (Or.inl htp.ne')
      rwa [show γ - 1 - 1 = γ - 2 by ring] at h
    have hr2 : HasDerivAt (fun s : ℝ ↦ (1 + s * u) ^ (γ - 2))
        (u * (γ - 2) * (1 + t * u) ^ (γ - 3)) t := by
      have h := hlin.rpow_const (p := γ - 2) (Or.inl htp.ne')
      rwa [show γ - 2 - 1 = γ - 3 by ring] at h
    have hterm1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (u * γ * (1 + s * u) ^ (γ - 1)))
        ((-1) * (u * γ * (1 + t * u) ^ (γ - 1)) +
          (1 - t) * (u * γ * (u * (γ - 1) * (1 + t * u) ^ (γ - 2)))) t :=
      h1mt.mul (hr1.const_mul (u * γ))
    have hterm2 : HasDerivAt
        (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s) ^ 2 *
          (u ^ 2 * γ * (γ - 1) * (1 + s * u) ^ (γ - 2)))
        (((1 / 2 : ℝ) * (-2 * (1 - t))) * (u ^ 2 * γ * (γ - 1) * (1 + t * u) ^ (γ - 2)) +
          ((1 / 2 : ℝ) * (1 - t) ^ 2) *
            (u ^ 2 * γ * (γ - 1) * (u * (γ - 2) * (1 + t * u) ^ (γ - 3)))) t :=
      (h1mt2.const_mul (1 / 2 : ℝ)).mul (hr2.const_mul (u ^ 2 * γ * (γ - 1)))
    have hsum := (hr0.add hterm1).add hterm2
    convert hsum using 1
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦
      (1 / 2 : ℝ) * u ^ 3 * γ * (γ - 1) * (γ - 2) *
        ((1 - t) ^ 2 * (1 + t * u) ^ (γ - 3))) (Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow 2).mul ?_)
    exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).rpow_const
      fun t ht ↦ Or.inl (hpos t ht).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hP1 : P 1 = (1 + u) ^ γ := by simp [P]
  have hP0 : P 0 = 1 + γ * u + (1 / 2 : ℝ) * γ * (γ - 1) * u ^ 2 := by
    simp only [P, zero_mul, add_zero, Real.one_rpow, sub_zero, one_pow, mul_one]
    ring
  rw [hP1, hP0] at hftc
  exact hftc.symm

/-- **Exact third-order odd-power Taylor identity**: for all `γ : ℝ` and `u ∈ (-1, 1)`,
`(1 + u)^γ - (1 - u)^γ = 2 * γ * u + u ^ 3 * oddPowerRemainder γ u`. -/
theorem oddPower_taylor_identity (γ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + u) ^ γ - (1 - u) ^ γ = 2 * γ * u + u ^ 3 * oddPowerRemainder γ u := by
  have hu_neg : -u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h1 := one_add_rpow_taylor_three γ hu
  have h2 := one_add_rpow_taylor_three γ hu_neg
  have hpos_plus : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + t * u := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; nlinarith [hu.1, hu.2, ht.1, ht.2]
  have hpos_minus : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - t * u := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; nlinarith [hu.1, hu.2, ht.1, ht.2]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + t * u) ^ (γ - 3)) volume 0 1 :=
    (((continuousOn_const.sub continuousOn_id).pow 2).mul
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).rpow_const
        fun t ht ↦ Or.inl (hpos_plus t ht).ne')).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2 * (1 - t * u) ^ (γ - 3)) volume 0 1 :=
    (((continuousOn_const.sub continuousOn_id).pow 2).mul
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
        fun t ht ↦ Or.inl (hpos_minus t ht).ne')).intervalIntegrable
  have h2' : (1 - u) ^ γ - (1 - γ * u + (1 / 2 : ℝ) * γ * (γ - 1) * u ^ 2) =
      -((1 / 2 : ℝ) * u ^ 3 * γ * (γ - 1) * (γ - 2) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 - t * u) ^ (γ - 3)) := by
    have hsub : (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + t * (-u)) ^ (γ - 3)) =
        fun t : ℝ ↦ (1 - t) ^ 2 * (1 - t * u) ^ (γ - 3) := by
      ext t; rw [mul_neg, ← sub_eq_add_neg]
    rw [hsub] at h2
    have h1' : 1 + -u = 1 - u := by ring
    rw [h1'] at h2
    linarith [show (1 / 2 : ℝ) * (-u) ^ 3 * γ * (γ - 1) * (γ - 2) =
      -((1 / 2 : ℝ) * u ^ 3 * γ * (γ - 1) * (γ - 2)) by ring,
      show 1 + γ * -u + (1 / 2 : ℝ) * γ * (γ - 1) * (-u) ^ 2 =
        1 - γ * u + (1 / 2 : ℝ) * γ * (γ - 1) * u ^ 2 by ring]
  have hadd : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 * ((1 + t * u) ^ (γ - 3) + (1 - t * u) ^ (γ - 3))) =
      (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 + t * u) ^ (γ - 3)) +
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 - t * u) ^ (γ - 3) := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add hi1 hi2
  rw [oddPowerRemainder_def, hadd]
  linarith

end Papers.arxiv_2404_15188

end

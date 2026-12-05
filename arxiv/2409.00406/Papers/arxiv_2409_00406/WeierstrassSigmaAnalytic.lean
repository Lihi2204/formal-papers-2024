module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.AnalyticSigma
public import TauCeti.Analysis.Complex.PartialDeriv
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Joint Complex Analyticity of Weierstrass Sigma and Dual-Number Extension

Complete formalization under standard Lean axioms of the joint complex analyticity of
`\sigma(z; g_2, g_3)` on the smooth elliptic locus `\{g_2^3 - 27 g_3^2 ≠ 0\}` and its
first-order Taylor extension to `DualNumber ℂ` (`S5shadows.tex:460–495`), supporting Section 3
Proposition 3.2 of Harrow and Hone, *Casting more light in the shadows: dual Somos-5 sequences*
(`arXiv:2409.00406v1`).

## Main declarations

* `weierstrassSigmaInvariants`, `weierstrassZetaInvariants`: Weierstrass `\sigma(z; g_2, g_3)` and
  `\zeta(z; g_2, g_3)` parameterized directly by `![z, g₂, g₃] : Fin 3 → ℂ`.
* `analyticAt_weierstrassSigmaInvariants`: joint complex analyticity of `weierstrassSigmaInvariants`
  on `{g₂^3 - 27 g₃^2 ≠ 0}` via the Ramanujan modular Jacobian and the holomorphic implicit
  function theorem.
* `partialDeriv_zero_weierstrassSigmaInvariants`: `\partial_z \sigma = \zeta \sigma`.
* `evalDual3`, `jetAtZero`, `sigmaDual`, `sigmaDual_riemann_addition`: first-order Taylor
  extension to `DualNumber ℂ` and Riemann's three-term addition relation for `sigmaDual`.

## Source correspondence

* `S5shadows.tex` `\label{dualExpansion}`, `\label{DualSomosSolutionProp}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_00406

open Complex DualNumber Filter PeriodPair Set Topology TrivSqZeroExt
open scoped Manifold Real UpperHalfPlane

/-! ### 1. Weierstrass sigma and zeta in invariants `(z, g₂, g₃)` -/

/-- Weierstrass `\sigma(z; g_2, g_3)` on `![z, g₂, g₃] : Fin 3 → ℂ`, independent of period-pair
choice on `{g₂^3 - 27 g₃^2 ≠ 0}`. -/
def weierstrassSigmaInvariants (p : Fin 3 → ℂ) : ℂ :=
  if h : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 then
    (PeriodPair.exists_g₂_g₃_eq h).choose.weierstrassSigma (p 0)
  else 0

theorem weierstrassSigmaInvariants_def (p : Fin 3 → ℂ) :
    weierstrassSigmaInvariants p =
      if h : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 then
        (PeriodPair.exists_g₂_g₃_eq h).choose.weierstrassSigma (p 0)
      else 0 := by rfl

/-- Evaluation of `weierstrassSigmaInvariants` on any `PeriodPair` with matching `(g₂, g₃)`. -/
theorem weierstrassSigmaInvariants_eq_of_g₂_g₃ (L : PeriodPair) {p : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p 1) (hg₃ : L.g₃ = p 2) :
    weierstrassSigmaInvariants p = L.weierstrassSigma (p 0) := by
  have hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 := by
    rw [← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]; exact L.weierstrassCurve_Δ_ne_zero
  rw [weierstrassSigmaInvariants_def, dite_eq_left hΔ]
  obtain ⟨h₁, h₂⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
  exact congr_fun (PeriodPair.weierstrassSigma_eq_of_lattice_eq
    (PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr ⟨h₁.trans hg₂.symm, h₂.trans hg₃.symm⟩)) (p 0)

@[simp, grind =]
theorem weierstrassSigmaInvariants_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassSigmaInvariants ![z, L.g₂, L.g₃] = L.weierstrassSigma z :=
  weierstrassSigmaInvariants_eq_of_g₂_g₃ L rfl rfl

/-- Weierstrass `\zeta(z; g_2, g_3)` on `![z, g₂, g₃] : Fin 3 → ℂ`. -/
def weierstrassZetaInvariants (p : Fin 3 → ℂ) : ℂ :=
  if h : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 then
    (PeriodPair.exists_g₂_g₃_eq h).choose.weierstrassZeta (p 0)
  else 0

theorem weierstrassZetaInvariants_def (p : Fin 3 → ℂ) :
    weierstrassZetaInvariants p =
      if h : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 then
        (PeriodPair.exists_g₂_g₃_eq h).choose.weierstrassZeta (p 0)
      else 0 := by rfl

/-- Evaluation of `weierstrassZetaInvariants` on any `PeriodPair` with matching `(g₂, g₃)`. -/
theorem weierstrassZetaInvariants_eq_of_g₂_g₃ (L : PeriodPair) {p : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p 1) (hg₃ : L.g₃ = p 2) :
    weierstrassZetaInvariants p = L.weierstrassZeta (p 0) := by
  have hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 := by
    rw [← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]; exact L.weierstrassCurve_Δ_ne_zero
  rw [weierstrassZetaInvariants_def, dite_eq_left hΔ]
  obtain ⟨h₁, h₂⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
  exact congr_fun (PeriodPair.weierstrassZeta_eq_of_lattice_eq
    (PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr ⟨h₁.trans hg₂.symm, h₂.trans hg₃.symm⟩)) (p 0)

@[simp, grind =]
theorem weierstrassZetaInvariants_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassZetaInvariants ![z, L.g₂, L.g₃] = L.weierstrassZeta z :=
  weierstrassZetaInvariants_eq_of_g₂_g₃ L rfl rfl

/-! ### 2. Joint complex analyticity on `{g₂^3 - 27 g₃^2 ≠ 0}` -/

private lemma analyticAt_pair {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y ↦ (f y, g y)) x :=
  hf.prod hg

private def oddTheta2 (q : ℂ × ℂ) : ℂ :=
  cexp (↑Real.pi * I * q.2 / 4 + ↑Real.pi * I * (q.1 + 1 / 2)) *
    jacobiTheta₂ (q.1 + (1 + q.2) / 2) q.2

private lemma analyticAt_oddTheta2 {q : ℂ × ℂ} (hq : 0 < q.2.im) :
    AnalyticAt ℂ oddTheta2 q := by
  have hopen : IsOpen {r : ℂ × ℂ | 0 < r.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  refine DifferentiableOn.analyticAt_of_finiteDimensional (fun r hr ↦ ?_) (hopen.mem_nhds hq)
  have hlin : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ (s.1 + (1 + s.2) / 2, s.2)) r := by fun_prop
  have hexp : DifferentiableAt ℂ
      (fun s : ℂ × ℂ ↦ cexp (↑Real.pi * I * s.2 / 4 + ↑Real.pi * I * (s.1 + 1 / 2))) r := by
    fun_prop
  exact (hexp.mul ((hasFDerivAt_jacobiTheta₂ _ hr).differentiableAt.comp r hlin))
    |>.differentiableWithinAt

private lemma deriv_jacobiOddTheta_ofComplex_eq {w : ℂ} (hw : 0 < w.im) :
    deriv (UpperHalfPlane.ofComplex w).jacobiOddTheta 0 = fderiv ℂ oddTheta2 (0, w) (1, 0) := by
  have heq : (UpperHalfPlane.ofComplex w).jacobiOddTheta = fun u ↦ oddTheta2 (u, w) := by
    ext u; rw [UpperHalfPlane.jacobiOddTheta_def, UpperHalfPlane.ofComplex_apply_of_im_pos hw]; rfl
  rw [heq]
  have hd_in : HasDerivAt (fun u : ℂ ↦ (u, w)) (1, 0) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℂ)).hasFDerivAt.prodMk (hasFDerivAt_const w (0 : ℂ))).hasDerivAt
  exact ((analyticAt_oddTheta2 (q := (0, w)) hw).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    hd_in).deriv

private lemma smul_periodPair_sigma_eq (τ : ℍ) (c : ℂˣ) (z : ℂ) :
    (c • τ.periodPair).weierstrassSigma z =
      (c : ℂ) * cexp (τ.periodPair.weierstrassZeta (1 / 2) * (z / c) ^ 2) *
        τ.jacobiOddTheta (z / c) / deriv τ.jacobiOddTheta 0 := by
  conv_lhs => rw [← mul_div_cancel₀ z c.ne_zero]
  rw [PeriodPair.weierstrassSigma_smul, PeriodPair.weierstrassSigma_eq_of_orientedArea_pos
    τ.periodPair (by rw [PeriodPair.orientedArea_periodPair]; exact τ.im_pos) (z / c)]
  have hτ_eq : ∀ hpos, ({ coe := τ.periodPair.ω₁ / τ.periodPair.ω₂, coe_im_pos := hpos } : ℍ) =
      τ := fun _ ↦ by ext; simp [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
  rw [hτ_eq]
  simp only [PeriodPair.quasiPeriod_eq_two_mul_weierstrassZeta, UpperHalfPlane.periodPair_ω₂,
    div_one]
  have hexp : 2 * τ.periodPair.weierstrassZeta (1 / 2) / (2 * 1) =
      τ.periodPair.weierstrassZeta (1 / 2) := by ring
  rw [hexp]; ring

private lemma isInvertible_clm_2x2 {a₁₁ a₁₂ a₂₁ a₂₂ : ℂ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    ((a₁₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₁₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (a₂₁ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        a₂₂ • ContinuousLinearMap.snd ℂ ℂ ℂ)).IsInvertible := by
  set det := a₁₁ * a₂₂ - a₁₂ * a₂₁
  let g : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (((a₂₂ / det) • ContinuousLinearMap.fst ℂ ℂ ℂ -
        (a₁₂ / det) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      ((-(a₂₁ / det)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (a₁₁ / det) • ContinuousLinearMap.snd ℂ ℂ ℂ))
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · apply ContinuousLinearMap.ext; intro q
    simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
    ext <;> field_simp [hdet] <;> dsimp [det] <;> ring
  · apply ContinuousLinearMap.ext; intro q
    simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
    ext <;> field_simp [hdet] <;> dsimp [det] <;> ring

private lemma analyticAt_weierstrassSigmaInvariants_aux {p : Fin 3 → ℂ}
    (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) :
    AnalyticAt ℂ weierstrassSigmaInvariants p := by
  set L₀ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose
  obtain ⟨hL₀g₂, hL₀g₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
  obtain ⟨c₀, τ₀, hlat₀⟩ := PeriodPair.exists_lattice_eq_smul_periodPair L₀
  obtain ⟨hcg₂, hcg₃⟩ := PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mp hlat₀
  set w₀ : ℂ := (τ₀ : ℂ); set u₀ : ℂ := (c₀ : ℂ)
  have hw₀ : 0 < w₀.im := τ₀.im_pos; have hu₀ : u₀ ≠ 0 := c₀.ne_zero
  let e₄ : ℂ → ℂ := ⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex
  let e₆ : ℂ → ℂ := ⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex
  set k₄ : ℂ := 4 * (Real.pi : ℂ) ^ 4 / 3; set k₆ : ℂ := 8 * (Real.pi : ℂ) ^ 6 / 27
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦ (k₄ * e₄ q.1 * (q.2 ^ (-4 : ℤ)), k₆ * e₆ q.1 * (q.2 ^ (-6 : ℤ)))
  have hτ₀_of : UpperHalfPlane.ofComplex w₀ = τ₀ := UpperHalfPlane.ofComplex_apply_of_im_pos hw₀
  have hΦ_val : Φ (w₀, u₀) = (p 1, p 2) := by
    dsimp [Φ, e₄, e₆, k₄, k₆]
    rw [hτ₀_of, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, ← div_eq_mul_inv,
      ← UpperHalfPlane.g₂_periodPair, ← UpperHalfPlane.g₃_periodPair,
      ← PeriodPair.g₂_smul, ← PeriodPair.g₃_smul, ← hcg₂, ← hcg₃, hL₀g₂, hL₀g₃]
  have hW_open : IsOpen {q : ℂ × ℂ | 0 < q.1.im ∧ q.2 ≠ 0} :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hΦ_diff : ∀ q : ℂ × ℂ, 0 < q.1.im ∧ q.2 ≠ 0 → DifferentiableAt ℂ Φ q := fun q ⟨hq1, hq2⟩ ↦ by
    have he₄q := (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' hq1)
      |>.differentiableAt.comp q differentiableAt_fst
    have he₆q := (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₆.holo' hq1)
      |>.differentiableAt.comp q differentiableAt_fst
    have hz4 := (hasDerivAt_zpow (-4) q.2 (Or.inl hq2)).differentiableAt.comp q differentiableAt_snd
    have hz6 := (hasDerivAt_zpow (-6) q.2 (Or.inl hq2)).differentiableAt.comp q differentiableAt_snd
    exact (((differentiableAt_const k₄).mul he₄q).mul hz4).prodMk
      (((differentiableAt_const k₆).mul he₆q).mul hz6)
  set d₄ := deriv e₄ w₀; set d₆ := deriv e₆ w₀
  have hd₄ : HasDerivAt e₄ d₄ w₀ :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' hw₀)
      |>.differentiableAt.hasDerivAt
  have hd₆ : HasDerivAt e₆ d₆ w₀ :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₆.holo' hw₀)
      |>.differentiableAt.hasDerivAt
  have hf_e₄ : HasFDerivAt (fun q : ℂ × ℂ ↦ k₄ * e₄ q.1)
      ((k₄ * d₄) • ContinuousLinearMap.fst ℂ ℂ ℂ) (w₀, u₀) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun w ↦ k₄ * e₄ w) (f := Prod.fst) (w₀, u₀)
      (hd₄.const_mul k₄) (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hf_e₆ : HasFDerivAt (fun q : ℂ × ℂ ↦ k₆ * e₆ q.1)
      ((k₆ * d₆) • ContinuousLinearMap.fst ℂ ℂ ℂ) (w₀, u₀) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun w ↦ k₆ * e₆ w) (f := Prod.fst) (w₀, u₀)
      (hd₆.const_mul k₆) (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hf_z4 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ (-4 : ℤ))
      (((-4 : ℤ) * u₀ ^ (-5 : ℤ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (w₀, u₀) := by
    have hz := HasDerivAt.comp_hasFDerivAt (h₂ := fun u : ℂ ↦ u ^ (-4 : ℤ)) (f := Prod.snd)
      (w₀, u₀) (hasDerivAt_zpow (-4) u₀ (Or.inl hu₀))
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    rwa [show (-4 : ℤ) - 1 = -5 by norm_num] at hz
  have hf_z6 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ (-6 : ℤ))
      (((-6 : ℤ) * u₀ ^ (-7 : ℤ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (w₀, u₀) := by
    have hz := HasDerivAt.comp_hasFDerivAt (h₂ := fun u : ℂ ↦ u ^ (-6 : ℤ)) (f := Prod.snd)
      (w₀, u₀) (hasDerivAt_zpow (-6) u₀ (Or.inl hu₀))
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    rwa [show (-6 : ℤ) - 1 = -7 by norm_num] at hz
  set a₁₁ := u₀ ^ (-4 : ℤ) * (k₄ * d₄); set a₁₂ := k₄ * e₄ w₀ * ((-4 : ℤ) * u₀ ^ (-5 : ℤ))
  set a₂₁ := u₀ ^ (-6 : ℤ) * (k₆ * d₆); set a₂₂ := k₆ * e₆ w₀ * ((-6 : ℤ) * u₀ ^ (-7 : ℤ))
  have hfΦ : HasFDerivAt Φ
      ((a₁₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₁₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        (a₂₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₂₂ • ContinuousLinearMap.snd ℂ ℂ ℂ))
      (w₀, u₀) := by
    refine ((hf_e₄.mul hf_z4).prodMk (hf_e₆.mul hf_z6)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, a₁₁, a₁₂, a₂₁, a₂₂, Prod.mk.injEq]
    constructor <;> ring
  have hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 := by
    have hr₄ : (2 * ↑Real.pi * I)⁻¹ * d₄ =
        3⁻¹ * (EisensteinSeries.E2 τ₀ * ModularForm.E₄ τ₀ - ModularForm.E₆ τ₀) :=
      congr_fun Derivative.normalizedDerivOfComplex_E₄ τ₀
    have hr₆ : (2 * ↑Real.pi * I)⁻¹ * d₆ =
        2⁻¹ * (EisensteinSeries.E2 τ₀ * ModularForm.E₆ τ₀ - ModularForm.E₄ τ₀ ^ 2) :=
      congr_fun Derivative.normalizedDerivOfComplex_E₆ τ₀
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * ↑Real.pi * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
    have hram : -6 * d₄ * e₆ w₀ + 4 * e₄ w₀ * d₆ =
        -(2 * ↑Real.pi * I) * 3456 * ModularForm.discriminant τ₀ := by
      dsimp [e₄, e₆]; rw [hτ₀_of, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
      apply mul_left_cancel₀ (inv_ne_zero h2piI)
      calc (2 * ↑Real.pi * I)⁻¹ * (-6 * d₄ * ModularForm.E₆ τ₀ + 4 * ModularForm.E₄ τ₀ * d₆)
          = -6 * ((2 * ↑Real.pi * I)⁻¹ * d₄) * ModularForm.E₆ τ₀ +
              4 * ModularForm.E₄ τ₀ * ((2 * ↑Real.pi * I)⁻¹ * d₆) := by ring
        _ = _ := by rw [hr₄, hr₆]; field_simp [h2piI]; ring
    have hdet_eq : a₁₁ * a₂₂ - a₁₂ * a₂₁ =
        k₄ * k₆ * u₀ ^ (-11 : ℤ) * (-6 * d₄ * e₆ w₀ + 4 * e₄ w₀ * d₆) := by
      dsimp [a₁₁, a₁₂, a₂₁, a₂₂]
      simp only [zpow_neg, zpow_ofNat, Int.cast_neg, Int.cast_ofNat]
      field_simp [hu₀]; ring
    rw [hdet_eq, hram]
    have hk₄ : k₄ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hpi)) (by norm_num)
    have hk₆ : k₆ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hpi)) (by norm_num)
    have hc1 : k₄ * k₆ * u₀ ^ (-11 : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk₄ hk₆) (zpow_ne_zero _ hu₀)
    have hc2 : -(2 * ↑Real.pi * I) * 3456 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h2piI) (by norm_num)
    exact mul_ne_zero hc1 (mul_ne_zero hc2 (ModularForm.discriminant_ne_zero τ₀))
  let G : ℂ × (ℂ × ℂ) → ℂ × ℂ := fun r ↦ Φ r.2
  have hG_ev : ∀ᶠ r in 𝓝 ((0 : ℂ), (w₀, u₀)), DifferentiableAt ℂ G r := by
    filter_upwards [(continuous_snd.tendsto ((0 : ℂ), (w₀, u₀))).eventually
      (hW_open.mem_nhds ⟨hw₀, hu₀⟩)] with r hr
    exact (hΦ_diff r.2 hr).comp r differentiableAt_snd
  have hfG : fderiv ℂ G ((0 : ℂ), (w₀, u₀)) ∘L ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ) =
      (a₁₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₁₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        (a₂₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₂₂ • ContinuousLinearMap.snd ℂ ℂ ℂ) := by
    have hdG : HasFDerivAt G
        (((a₁₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₁₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
          (a₂₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + a₂₂ • ContinuousLinearMap.snd ℂ ℂ ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) ((0 : ℂ), (w₀, u₀)) :=
      hfΦ.comp ((0 : ℂ), (w₀, u₀)) (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).hasFDerivAt
    rw [hdG.fderiv]; apply ContinuousLinearMap.ext; intro q; simp
  obtain ⟨ψ, hψ_ana_ev, hψ_val, hψ_inv_ev, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_ev
      (hfG ▸ isInvertible_clm_2x2 hdet)
  dsimp only [G] at hψ_ana_ev hψ_val hψ_inv_ev
  rw [hΦ_val] at hψ_ana_ev hψ_val hψ_inv_ev
  have hψ_ana₀ : AnalyticAt ℂ ψ ((0 : ℂ), (p 1, p 2)) := hψ_ana_ev.self_of_nhds
  let proj12 : (Fin 3 → ℂ) → ℂ × (ℂ × ℂ) := fun q ↦ (0, (q 1, q 2))
  have hproj_ana : ∀ q, AnalyticAt ℂ proj12 q := fun q ↦
    analyticAt_pair analyticAt_const
      (analyticAt_pair ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).analyticAt q)
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).analyticAt q))
  have hψ_comp : AnalyticAt ℂ (fun q ↦ ψ (proj12 q)) p :=
    AnalyticAt.comp (g := ψ) (f := proj12) hψ_ana₀ (hproj_ana p)
  let W_fn : (Fin 3 → ℂ) → ℂ := fun q ↦ (ψ (proj12 q)).1
  let U_fn : (Fin 3 → ℂ) → ℂ := fun q ↦ (ψ (proj12 q)).2
  have hW_ana : AnalyticAt ℂ W_fn p :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hψ_comp
  have hU_ana : AnalyticAt ℂ U_fn p :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hψ_comp
  have hWU_p : (W_fn p, U_fn p) = (w₀, u₀) := by simp [W_fn, U_fn, proj12, hψ_val]
  have hW_p : W_fn p = w₀ := congr_arg Prod.fst hWU_p
  have hU_p : U_fn p = u₀ := congr_arg Prod.snd hWU_p
  let η_half : ℂ → ℂ := fun w ↦ (UpperHalfPlane.ofComplex w).periodPair.weierstrassZeta (1 / 2)
  have hη_mdiff : MDiff (fun τ : ℍ ↦ τ.periodPair.weierstrassZeta (1 / 2)) := by
    convert TauCeti.UpperHalfPlane.mdifferentiable_weierstrassZeta_periodPair_div 2 ![0, 1]
      using 2 with τ
    simp
  have hη_ana : AnalyticAt ℂ η_half w₀ :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hη_mdiff hw₀
  let dΘ₀ : ℂ → ℂ := fun w ↦ fderiv ℂ oddTheta2 (0, w) (1, 0)
  have hdΘ_ana : AnalyticAt ℂ dΘ₀ w₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
      ((analyticAt_oddTheta2 (q := (0, w₀)) hw₀).fderiv.comp
        (analyticAt_pair analyticAt_const analyticAt_id))
  have hdΘ_ne : dΘ₀ w₀ ≠ 0 := by
    dsimp [dΘ₀]; rw [← deriv_jacobiOddTheta_ofComplex_eq hw₀, hτ₀_of]
    exact UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ₀
  have hZ_ana : AnalyticAt ℂ (fun q : Fin 3 → ℂ ↦ q 0) p :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt p
  have hquot_ana : AnalyticAt ℂ (fun q : Fin 3 → ℂ ↦ q 0 / U_fn q) p :=
    hZ_ana.div hU_ana (hU_p ▸ hu₀)
  let F_loc : (Fin 3 → ℂ) → ℂ := fun q ↦
    U_fn q * cexp (η_half (W_fn q) * (q 0 / U_fn q) ^ 2) *
      oddTheta2 (q 0 / U_fn q, W_fn q) / dΘ₀ (W_fn q)
  have hpair_ana : AnalyticAt ℂ (fun q : Fin 3 → ℂ ↦ (q 0 / U_fn q, W_fn q)) p :=
    analyticAt_pair hquot_ana hW_ana
  have hodd_base : AnalyticAt ℂ oddTheta2 (p 0 / U_fn p, W_fn p) :=
    analyticAt_oddTheta2 (by simp [hW_p, hw₀])
  have hodd_ana : AnalyticAt ℂ (fun q ↦ oddTheta2 (q 0 / U_fn q, W_fn q)) p :=
    AnalyticAt.fun_comp (g := oddTheta2) (f := fun q : Fin 3 → ℂ ↦ (q 0 / U_fn q, W_fn q))
      hodd_base hpair_ana
  have hF_ana : AnalyticAt ℂ F_loc p :=
    ((hU_ana.mul (((hη_ana.fun_comp_of_eq hW_ana hW_p).mul (hquot_ana.pow 2)).cexp)).mul
      hodd_ana).div (hdΘ_ana.fun_comp_of_eq hW_ana hW_p) (hW_p ▸ hdΘ_ne)
  refine hF_ana.congr ?_
  have hcont_proj : ContinuousAt proj12 p := (hproj_ana p).continuousAt
  have h_in_W : ∀ᶠ q in 𝓝 p, (W_fn q, U_fn q) ∈ {r : ℂ × ℂ | 0 < r.1.im ∧ r.2 ≠ 0} := by
    refine hψ_comp.continuousAt.eventually ?_
    change {r : ℂ × ℂ | 0 < r.1.im ∧ r.2 ≠ 0} ∈ 𝓝 (ψ (proj12 p))
    rw [show ψ (proj12 p) = (w₀, u₀) from hWU_p]
    exact hW_open.mem_nhds ⟨hw₀, hu₀⟩
  filter_upwards [hcont_proj.eventually hψ_inv_ev, h_in_W] with q hq_inv ⟨hqW, hqU⟩
  set τq := UpperHalfPlane.ofComplex (W_fn q)
  set cq := Units.mk0 (U_fn q) hqU
  have hΦq : ((cq • τq.periodPair).g₂, (cq • τq.periodPair).g₃) = (q 1, q 2) := by
    rw [PeriodPair.g₂_smul, PeriodPair.g₃_smul, UpperHalfPlane.g₂_periodPair,
      UpperHalfPlane.g₃_periodPair]
    simpa [Φ, e₄, e₆, k₄, k₆, W_fn, U_fn, proj12, cq, τq, div_eq_mul_inv, zpow_neg, zpow_ofNat]
      using hq_inv
  rw [weierstrassSigmaInvariants_eq_of_g₂_g₃ (cq • τq.periodPair)
    (congr_arg Prod.fst hΦq) (congr_arg Prod.snd hΦq),
    smul_periodPair_sigma_eq τq cq (q 0), deriv_jacobiOddTheta_ofComplex_eq hqW]
  have hθq : τq.jacobiOddTheta (q 0 / cq) = oddTheta2 (q 0 / U_fn q, W_fn q) := by
    dsimp [τq, cq]; rw [UpperHalfPlane.jacobiOddTheta_def,
      UpperHalfPlane.ofComplex_apply_of_im_pos hqW]; rfl
  rw [hθq]; rfl

/-- **Joint complex analyticity of `\sigma(z; g_2, g_3)`**: `weierstrassSigmaInvariants` is
complex-analytic at every point `p = ![z, g₂, g₃]` with `g₂^3 - 27 g₃^2 ≠ 0`. -/
theorem analyticAt_weierstrassSigmaInvariants {p : Fin 3 → ℂ}
    (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) :
    AnalyticAt ℂ weierstrassSigmaInvariants p :=
  analyticAt_weierstrassSigmaInvariants_aux hΔ

/-- Differentiability of `weierstrassSigmaInvariants` at any invariant triple matching a
`PeriodPair`. -/
theorem weierstrassSigmaInvariants_diff_at (L : PeriodPair) {p₀ : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p₀ 1) (hg₃ : L.g₃ = p₀ 2) :
    DifferentiableAt ℂ weierstrassSigmaInvariants p₀ := by
  have hΔ : p₀ 1 ^ 3 - 27 * p₀ 2 ^ 2 ≠ 0 := by
    rw [← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]; exact L.weierstrassCurve_Δ_ne_zero
  exact (analyticAt_weierstrassSigmaInvariants hΔ).differentiableAt

/-- Logarithmic partial derivative of `weierstrassSigmaInvariants` with respect to `z`:
`\partial_z \sigma(z; g_2, g_3) = \zeta(z; g_2, g_3) \sigma(z; g_2, g_3)`. -/
theorem partialDeriv_zero_weierstrassSigmaInvariants {p : Fin 3 → ℂ}
    (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) (hσ : weierstrassSigmaInvariants p ≠ 0) :
    TauCeti.partialDeriv 0 weierstrassSigmaInvariants p =
      weierstrassZetaInvariants p * weierstrassSigmaInvariants p := by
  set L := (PeriodPair.exists_g₂_g₃_eq hΔ).choose
  obtain ⟨hg₂, hg₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
  have hσL : weierstrassSigmaInvariants p = L.weierstrassSigma (p 0) :=
    weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hζL : weierstrassZetaInvariants p = L.weierstrassZeta (p 0) :=
    weierstrassZetaInvariants_eq_of_g₂_g₃ L hg₂ hg₃
  have hp0 : p 0 ∉ L.lattice := mt (L.weierstrassSigma_eq_zero_iff _).mpr (hσL ▸ hσ)
  rw [TauCeti.partialDeriv_eq_deriv_update
    (analyticAt_weierstrassSigmaInvariants hΔ).differentiableAt 0, hσL, hζL]
  have hupd : (fun z ↦ weierstrassSigmaInvariants (Function.update p 0 z)) =
      L.weierstrassSigma := by
    ext z
    exact weierstrassSigmaInvariants_eq_of_g₂_g₃ L
      (by simp only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]; exact hg₂)
      (by simp only [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; exact hg₃)
  rw [hupd, (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hp0).deriv]

/-! ### 3. Dual-number extension `sigmaDual` and Riemann addition -/

/-- First-order Taylor extension of `f : (Fin 3 → ℂ) → ℂ` to
`Fin 3 → DualNumber ℂ`. -/
def evalDual3 (f : (Fin 3 → ℂ) → ℂ) (P : Fin 3 → DualNumber ℂ) : DualNumber ℂ :=
  inl (f (fun i ↦ (P i).fst)) +
    inr (∑ i : Fin 3, (P i).snd * TauCeti.partialDeriv i f (fun j ↦ (P j).fst))

theorem evalDual3_def (f : (Fin 3 → ℂ) → ℂ) (P : Fin 3 → DualNumber ℂ) :
    evalDual3 f P = inl (f (fun i ↦ (P i).fst)) +
      inr (∑ i : Fin 3, (P i).snd * TauCeti.partialDeriv i f (fun j ↦ (P j).fst)) := by rfl

@[simp, grind =]
theorem evalDual3_fst (f : (Fin 3 → ℂ) → ℂ) (P : Fin 3 → DualNumber ℂ) :
    (evalDual3 f P).fst = f (fun i ↦ (P i).fst) := by simp [evalDual3_def]

@[simp, grind =]
theorem evalDual3_snd (f : (Fin 3 → ℂ) → ℂ) (P : Fin 3 → DualNumber ℂ) :
    (evalDual3 f P).snd =
      ∑ i : Fin 3, (P i).snd * TauCeti.partialDeriv i f (fun j ↦ (P j).fst) := by
  simp [evalDual3_def]

/-- First-order jet `g(0) + ε g'(0)` of a scalar function `g : ℂ → ℂ` at `0`. -/
def jetAtZero (g : ℂ → ℂ) : DualNumber ℂ := inl (g 0) + inr (deriv g 0)

theorem jetAtZero_def (g : ℂ → ℂ) :
    jetAtZero g = inl (g 0) + inr (deriv g 0) := by rfl

@[simp, grind =]
theorem jetAtZero_fst (g : ℂ → ℂ) : (jetAtZero g).fst = g 0 := by
  simp [jetAtZero_def]

@[simp, grind =]
theorem jetAtZero_snd (g : ℂ → ℂ) : (jetAtZero g).snd = deriv g 0 := by
  simp [jetAtZero_def]

/-- Characterization of `evalDual3 f P` as the first-order jet of `t ↦ f (P.fst + t P.snd)`. -/
theorem evalDual3_eq_jetAtZero {f : (Fin 3 → ℂ) → ℂ} (P : Fin 3 → DualNumber ℂ)
    (hf : DifferentiableAt ℂ f (fun i ↦ (P i).fst)) :
    evalDual3 f P = jetAtZero (fun t : ℂ ↦ f (fun i ↦ (P i).fst + t * (P i).snd)) := by
  set p₀ : Fin 3 → ℂ := fun i ↦ (P i).fst
  set p₁ : Fin 3 → ℂ := fun i ↦ (P i).snd
  have hray : HasDerivAt (fun t : ℂ ↦ fun i ↦ p₀ i + t * p₁ i) p₁ 0 :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (p₁ i)).const_add (p₀ i)
  have hd : deriv (fun t : ℂ ↦ f (fun i ↦ p₀ i + t * p₁ i)) 0 = fderiv ℂ f p₀ p₁ := by
    have h0 : (fun i ↦ p₀ i + 0 * p₁ i) = p₀ := by ext i; simp
    have hf0 : HasFDerivAt f (fderiv ℂ f p₀) (fun i ↦ p₀ i + 0 * p₁ i) := by
      rw [h0]; exact hf.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hray).deriv
  have hp₁ : p₁ = ∑ i : Fin 3, p₁ i • Pi.single i (1 : ℂ) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hsum : fderiv ℂ f p₀ p₁ = ∑ i : Fin 3, p₁ i * TauCeti.partialDeriv i f p₀ := by
    conv_lhs => rw [hp₁]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, TauCeti.partialDeriv_apply]
  ext <;> simp [evalDual3_def, jetAtZero_def, p₀, p₁, hd, hsum]

/-- Multiplicativity of `jetAtZero` on differentiable functions. -/
theorem jetAtZero_mul {g₁ g₂ : ℂ → ℂ}
    (h₁ : DifferentiableAt ℂ g₁ 0) (h₂ : DifferentiableAt ℂ g₂ 0) :
    jetAtZero (fun t ↦ g₁ t * g₂ t) = jetAtZero g₁ * jetAtZero g₂ := by
  have hd := (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv
  change deriv (fun t ↦ g₁ t * g₂ t) 0 = deriv g₁ 0 * g₂ 0 + g₁ 0 * deriv g₂ 0 at hd
  ext
  · simp [jetAtZero_fst]
  · simp only [DualNumber.snd_mul, jetAtZero_fst, jetAtZero_snd]; rw [hd]; ring

/-- Additivity of `jetAtZero` on differentiable functions. -/
theorem jetAtZero_add {g₁ g₂ : ℂ → ℂ}
    (h₁ : DifferentiableAt ℂ g₁ 0) (h₂ : DifferentiableAt ℂ g₂ 0) :
    jetAtZero (fun t ↦ g₁ t + g₂ t) = jetAtZero g₁ + jetAtZero g₂ := by
  have hd := (h₁.hasDerivAt.add h₂.hasDerivAt).deriv
  change deriv (fun t ↦ g₁ t + g₂ t) 0 = deriv g₁ 0 + deriv g₂ 0 at hd
  ext
  · simp [jetAtZero_fst]
  · simp only [TrivSqZeroExt.snd_add, jetAtZero_snd]; exact hd

/-- Subtractivity of `jetAtZero` on differentiable functions. -/
theorem jetAtZero_sub {g₁ g₂ : ℂ → ℂ}
    (h₁ : DifferentiableAt ℂ g₁ 0) (h₂ : DifferentiableAt ℂ g₂ 0) :
    jetAtZero (fun t ↦ g₁ t - g₂ t) = jetAtZero g₁ - jetAtZero g₂ := by
  have hd := (h₁.hasDerivAt.sub h₂.hasDerivAt).deriv
  change deriv (fun t ↦ g₁ t - g₂ t) 0 = deriv g₁ 0 - deriv g₂ 0 at hd
  ext
  · simp [jetAtZero_fst]
  · simp only [TrivSqZeroExt.snd_sub, jetAtZero_snd]; exact hd

/-- Dual-number Weierstrass sigma function `\sigma(Z; G_2, G_3)`.
-/
def sigmaDual (Z G₂ G₃ : DualNumber ℂ) : DualNumber ℂ :=
  evalDual3 weierstrassSigmaInvariants ![Z, G₂, G₃]

theorem sigmaDual_def (Z G₂ G₃ : DualNumber ℂ) :
    sigmaDual Z G₂ G₃ = evalDual3 weierstrassSigmaInvariants ![Z, G₂, G₃] := by rfl

@[simp, grind =]
theorem sigmaDual_fst (Z G₂ G₃ : DualNumber ℂ) :
    (sigmaDual Z G₂ G₃).fst = weierstrassSigmaInvariants ![Z.fst, G₂.fst, G₃.fst] := by
  rw [sigmaDual_def, evalDual3_fst]; congr 1; ext i; fin_cases i <;> rfl

/-- **Riemann's three-term addition relation for `sigmaDual` over `DualNumber ℂ`**
(`S5shadows.tex:490–492`): holds whenever `G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0`. -/
theorem sigmaDual_riemann_addition {G₂ G₃ : DualNumber ℂ}
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0) (U V W Z : DualNumber ℂ) :
    sigmaDual (U + V) G₂ G₃ * sigmaDual (U - V) G₂ G₃ *
        sigmaDual (W + Z) G₂ G₃ * sigmaDual (W - Z) G₂ G₃ -
      sigmaDual (U + W) G₂ G₃ * sigmaDual (U - W) G₂ G₃ *
        sigmaDual (V + Z) G₂ G₃ * sigmaDual (V - Z) G₂ G₃ +
      sigmaDual (U + Z) G₂ G₃ * sigmaDual (U - Z) G₂ G₃ *
        sigmaDual (V + W) G₂ G₃ * sigmaDual (V - W) G₂ G₃ = 0 := by
  let S (A : DualNumber ℂ) (t : ℂ) : ℂ :=
    weierstrassSigmaInvariants ![A.fst + t * A.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]
  have hS_jet : ∀ A : DualNumber ℂ, sigmaDual A G₂ G₃ = jetAtZero (S A) ∧
      DifferentiableAt ℂ (S A) 0 := fun A ↦ by
    have hp : (fun i : Fin 3 ↦ (![A, G₂, G₃] i).fst) = ![A.fst, G₂.fst, G₃.fst] := by
      ext i; fin_cases i <;> rfl
    have hdiff_p :
        DifferentiableAt ℂ weierstrassSigmaInvariants (fun i ↦ (![A, G₂, G₃] i).fst) := by
      rw [hp]; exact (analyticAt_weierstrassSigmaInvariants hΔ).differentiableAt
    have hjet := evalDual3_eq_jetAtZero ![A, G₂, G₃] hdiff_p
    have hfun : (fun t : ℂ ↦ weierstrassSigmaInvariants
        (fun i ↦ (![A, G₂, G₃] i).fst + t * (![A, G₂, G₃] i).snd)) = S A := by
      ext t; congr 1; ext i; fin_cases i <;> rfl
    have hlin : DifferentiableAt ℂ
        (fun t : ℂ ↦ ![A.fst + t * A.snd, G₂.fst + t * G₂.snd, G₃.fst + t * G₃.snd]) 0 :=
      differentiableAt_pi.mpr fun i ↦ by
        fin_cases i <;> exact (differentiableAt_const _).add
          (differentiableAt_id.mul (differentiableAt_const _))
    have hΔ0 : ![A.fst + 0 * A.snd, G₂.fst + 0 * G₂.snd, G₃.fst + 0 * G₃.snd] 1 ^ 3 -
        27 * ![A.fst + 0 * A.snd, G₂.fst + 0 * G₂.snd, G₃.fst + 0 * G₃.snd] 2 ^ 2 ≠ 0 := by
      simpa using hΔ
    refine ⟨by rw [sigmaDual_def, hjet, hfun], ?_⟩
    exact (analyticAt_weierstrassSigmaInvariants hΔ0).differentiableAt.comp (0 : ℂ) hlin
  have prod4 : ∀ A B C D : DualNumber ℂ,
      sigmaDual A G₂ G₃ * sigmaDual B G₂ G₃ * sigmaDual C G₂ G₃ * sigmaDual D G₂ G₃ =
        jetAtZero (fun t ↦ S A t * S B t * S C t * S D t) ∧
      DifferentiableAt ℂ (fun t ↦ S A t * S B t * S C t * S D t) 0 := fun A B C D ↦ by
    obtain ⟨jA, dA⟩ := hS_jet A; obtain ⟨jB, dB⟩ := hS_jet B
    obtain ⟨jC, dC⟩ := hS_jet C; obtain ⟨jD, dD⟩ := hS_jet D
    refine ⟨?_, ((dA.mul dB).mul dC).mul dD⟩
    have hm1 : jetAtZero (S A) * jetAtZero (S B) = jetAtZero (fun t ↦ S A t * S B t) :=
      (jetAtZero_mul dA dB).symm
    have hm2 : jetAtZero (fun t ↦ S A t * S B t) * jetAtZero (S C) =
        jetAtZero (fun t ↦ S A t * S B t * S C t) := (jetAtZero_mul (dA.mul dB) dC).symm
    have hm3 : jetAtZero (fun t ↦ S A t * S B t * S C t) * jetAtZero (S D) =
        jetAtZero (fun t ↦ S A t * S B t * S C t * S D t) :=
      (jetAtZero_mul ((dA.mul dB).mul dC) dD).symm
    rw [jA, jB, jC, jD, hm1, hm2, hm3]
  obtain ⟨j1, d1⟩ := prod4 (U + V) (U - V) (W + Z) (W - Z)
  obtain ⟨j2, d2⟩ := prod4 (U + W) (U - W) (V + Z) (V - Z)
  obtain ⟨j3, d3⟩ := prod4 (U + Z) (U - Z) (V + W) (V - W)
  have hs12 : jetAtZero (fun t ↦ S (U + V) t * S (U - V) t * S (W + Z) t * S (W - Z) t) -
      jetAtZero (fun t ↦ S (U + W) t * S (U - W) t * S (V + Z) t * S (V - Z) t) =
      jetAtZero (fun t ↦ S (U + V) t * S (U - V) t * S (W + Z) t * S (W - Z) t -
        S (U + W) t * S (U - W) t * S (V + Z) t * S (V - Z) t) := (jetAtZero_sub d1 d2).symm
  have hs123 : jetAtZero (fun t ↦ S (U + V) t * S (U - V) t * S (W + Z) t * S (W - Z) t -
        S (U + W) t * S (U - W) t * S (V + Z) t * S (V - Z) t) +
      jetAtZero (fun t ↦ S (U + Z) t * S (U - Z) t * S (V + W) t * S (V - W) t) =
      jetAtZero (fun t ↦
        (S (U + V) t * S (U - V) t * S (W + Z) t * S (W - Z) t -
          S (U + W) t * S (U - W) t * S (V + Z) t * S (V - Z) t) +
          S (U + Z) t * S (U - Z) t * S (V + W) t * S (V - W) t) :=
    (jetAtZero_add (d1.sub d2) d3).symm
  rw [j1, j2, j3, hs12, hs123]
  have hcont : Continuous fun t : ℂ ↦ (G₂.fst + t * G₂.snd) ^ 3 - 27 * (G₃.fst + t * G₃.snd) ^ 2 :=
    by continuity
  have hev : (fun t : ℂ ↦
      (S (U + V) t * S (U - V) t * S (W + Z) t * S (W - Z) t -
        S (U + W) t * S (U - W) t * S (V + Z) t * S (V - Z) t) +
        S (U + Z) t * S (U - Z) t * S (V + W) t * S (V - W) t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hcont.continuousAt.eventually_ne (by simpa using hΔ)] with t ht
    set Lt := (PeriodPair.exists_g₂_g₃_eq ht).choose
    obtain ⟨ht2, ht3⟩ := (PeriodPair.exists_g₂_g₃_eq ht).choose_spec
    have hSt : ∀ A : DualNumber ℂ, S A t = Lt.weierstrassSigma (A.fst + t * A.snd) := fun A ↦
      weierstrassSigmaInvariants_eq_of_g₂_g₃ Lt ht2 ht3
    simp only [hSt, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.snd_sub, Pi.zero_apply]
    have hr := Lt.weierstrassSigma_riemann_addition
      (U.fst + t * U.snd) (V.fst + t * V.snd) (W.fst + t * W.snd) (Z.fst + t * Z.snd)
    convert hr using 2 <;> congr 2 <;> ring_nf
  ext
  · simpa [jetAtZero_fst] using hev.self_of_nhds
  · simpa [jetAtZero_snd] using hev.deriv_eq

end Papers.arxiv_2409_00406

end

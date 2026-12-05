module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Papers.arxiv_2405_20087.MainTheorem

/-!
# Sharpness of the Main Theorem, Non-Degenerate Witnesses, and Comparison on `ℝ × G`

Formalization of Remark 4.1 (`\label{re1}`, `main.tex:942-1019`), non-degenerate intended-domain
witnesses, and Theorem 4.2 (`[Rima, Theorem 3.1]`, `main.tex:1024-1044`) from Gennadiy Feldman,
*Characterization of probability distributions on some locally compact Abelian groups containing an
element of order 2* (`arXiv:2405.20087`), proved unconditionally under standard Lean axioms:

1. **Sharpness / Converse of Theorem 3.1 (`\label{re1}`, `main.tex:942-1019`)**:
   `remark_sharpness_ne_neg_one` (`a ≠ -1`) and `remark_sharpness_eq_neg_one` (`a = -1`).
2. **Non-degeneracy and joint intended-domain witnesses**:
   `exists_inClassTheta_not_gaussian_conv_zmodTwo` (`Θ \ (Γ(ℝ) * M¹(ℤ(2)))`) and
   `main_heyde_theorem_nontrivial_witness` (`ℝ × ZMod 2 × ZMod 3`, `a = -1 / 2`).
3. **Comparison theorem on `ℝ × G` (`[Rima, Theorem 3.1]`, `main.tex:1024-1044`)**:
   `realGroupAut`, `adjointAut_realGroupAut_apply`, `exists_realGroupAut_of_aut`, and
   `heyde_real_prod_odd_finiteAbelian`.

## Main declarations

* `Papers.«arxiv-2405.20087».remark_sharpness_ne_neg_one`,
  `Papers.«arxiv-2405.20087».remark_sharpness_eq_neg_one`
* `Papers.«arxiv-2405.20087».exists_inClassTheta_not_gaussian_conv_zmodTwo`,
  `Papers.«arxiv-2405.20087».main_heyde_theorem_nontrivial_witness`
* `Papers.«arxiv-2405.20087».realGroupAut`, `Papers.«arxiv-2405.20087».realGroupAut_def`,
  `Papers.«arxiv-2405.20087».realGroupAut_apply`,
  `Papers.«arxiv-2405.20087».realGroupAut_symm_apply`,
  `Papers.«arxiv-2405.20087».adjointAut_realGroupAut_apply`,
  `Papers.«arxiv-2405.20087».exists_realGroupAut_of_aut`
* `Papers.«arxiv-2405.20087».heyde_real_prod_odd_finiteAbelian`
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2405_20087

private lemma zmodTwo_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma isProb_map_embedRealZModTwo (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    (γ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (γ.map (embedRealZModTwo G)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_embedRealZModTwo G).aemeasurable).mpr
    inferInstance

/-! ### Part 1: Remark 4.1 (`\label{re1}`) — Converse / Sharpness of Theorem 3.1 -/

section RemarkSharpness

private lemma heydeEq_conv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X) {μ₁ μ₂ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hμ : heydeEq α μ₁ μ₂) (hν : heydeEq α ν₁ ν₂) :
    heydeEq α (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) := by
  rw [heydeEq_def] at hμ hν ⊢; intro u v
  simp only [Measure.pontryaginCharFun_conv]
  linear_combination
    ν₁.pontryaginCharFun (u * v) * ν₂.pontryaginCharFun (u * adjointAut α v) * hμ u v +
      μ₁.pontryaginCharFun (u * v⁻¹) * μ₂.pontryaginCharFun (u * (adjointAut α v)⁻¹) * hν u v

private lemma heydeEq_dirac {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (α : X ≃ₜ+ X) {x₁ x₂ : X} (hx : x₁ + α x₂ = 0) :
    heydeEq α (Measure.dirac x₁) (Measure.dirac x₂) := by
  rw [heydeEq_def]; intro u v
  simp only [Measure.pontryaginCharFun_dirac, PontryaginDual.mul_apply,
    PontryaginDual.inv_apply, adjointAut_apply, Circle.coe_mul, Circle.coe_inv]
  have hv_bal : (v (Multiplicative.ofAdd x₁) : ℂ) * (v (Multiplicative.ofAdd (α x₂)) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, ← ofAdd_add, hx, ofAdd_zero, map_one, Circle.coe_one]
  have hinv : (v (Multiplicative.ofAdd x₁) : ℂ)⁻¹ *
      (v (Multiplicative.ofAdd (α x₂)) : ℂ)⁻¹ = 1 := by rw [← mul_inv, hv_bal, inv_one]
  linear_combination
    (u (Multiplicative.ofAdd x₁) : ℂ) * (u (Multiplicative.ofAdd x₂) : ℂ) * (hv_bal - hinv)

private lemma heydeEq_phiGaussianZModTwo_map {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G) {γ₁ γ₂ : Measure (ℝ × ZMod 2)}
    {σ₁ σ₁' m₁ m₁' κ₁ σ₂ σ₂' m₂ m₂' κ₂ : ℝ}
    (hγ₁_char : ∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ₁ σ₁' m₁ m₁' κ₁ s n)
    (hγ₂_char : ∀ s n, γ₂.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ₂ σ₂' m₂ m₂' κ₂ s n)
    (hσ_bal : σ₁ + a * σ₂ = 0) (hσ'_bal : σ₁' + a * σ₂' = 0)
    (hm_bal : m₁ + a * m₂ = 0) (hm'_bal : m₁' + a * m₂' = 0) :
    heydeEq (realZModTwoGroupAut a ha0 α_G)
      (γ₁.map (embedRealZModTwo G)) (γ₂.map (embedRealZModTwo G)) := by
  have hexp_bal : ∀ {s₁ s₂ r₁ r₂ l₁ l₂ : ℝ}, r₁ + a * r₂ = 0 → l₁ + a * l₂ = 0 →
      Complex.exp (-(r₁ : ℂ) * ((s₁ + s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (l₁ : ℂ) * ((s₁ + s₂ : ℝ) : ℂ)) *
        Complex.exp (-(r₂ : ℂ) * ((s₁ + a * s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (l₂ : ℂ) * ((s₁ + a * s₂ : ℝ) : ℂ)) =
      Complex.exp (-(r₁ : ℂ) * ((s₁ - s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (l₁ : ℂ) * ((s₁ - s₂ : ℝ) : ℂ)) *
        Complex.exp (-(r₂ : ℂ) * ((s₁ - a * s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (l₂ : ℂ) * ((s₁ - a * s₂ : ℝ) : ℂ)) := by
    intro s₁ s₂ r₁ r₂ l₁ l₂ hr hl; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hrc : (r₁ : ℂ) + (a : ℂ) * (r₂ : ℂ) = 0 := by exact_mod_cast hr
    have hlc : (l₁ : ℂ) + (a : ℂ) * (l₂ : ℂ) = 0 := by exact_mod_cast hl
    push_cast; linear_combination -4 * (s₁ : ℂ) * (s₂ : ℂ) * hrc + 2 * Complex.I * (s₂ : ℂ) * hlc
  rw [heydeEq_def]; intro u v
  obtain ⟨⟨s₁, n₁, h₁⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar u
  obtain ⟨⟨s₂, n₂, h₂⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar v
  dsimp only
  simp only [adjointAut_realZModTwoGroupAut_apply, realZModTwoGroupChar_inv,
    ← realZModTwoGroupChar_mul, ← sub_eq_add_neg, pontryaginCharFun_map_embedRealZModTwo,
    hγ₁_char, hγ₂_char]
  rcases zmodTwo_cases (n₁ + n₂) with h0 | h1
  · simp only [h0, phiGaussianZModTwo_zero]; exact hexp_bal hσ_bal hm_bal
  · simp only [h1, phiGaussianZModTwo_one]
    linear_combination (κ₁ : ℂ) * (κ₂ : ℂ) * hexp_bal (s₁ := s₁) (s₂ := s₂) hσ'_bal hm'_bal

private lemma pontryaginCharFun_adjointAut_of_ae_aut_eq_neg
    {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (α : X ≃ₜ+ X) {ω : Measure X} (hω : ∀ᵐ p ∂ω, α p = -p)
    (u v : PontryaginDual (Multiplicative X)) :
    ω.pontryaginCharFun (u * adjointAut α v) = ω.pontryaginCharFun (u * v⁻¹) ∧
      ω.pontryaginCharFun (u * (adjointAut α v)⁻¹) = ω.pontryaginCharFun (u * v) := by
  refine ⟨?_, ?_⟩ <;>
    exact (Measure.pontryaginCharFun_apply _ _).trans <|
      (integral_congr_ae (hω.mono fun p hp ↦ by
        simp [PontryaginDual.mul_apply, PontryaginDual.inv_apply, adjointAut_apply, hp,
          ofAdd_neg])).trans (Measure.pontryaginCharFun_apply _ _).symm

private lemma heydeEq_omega_of_ae_aut_eq_neg {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G) {ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)}
    [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    (hω₁_neg : ∀ᵐ p ∂ω₁, realZModTwoGroupAut a ha0 α_G p = -p)
    (hω₂_neg : ∀ᵐ p ∂ω₂, realZModTwoGroupAut a ha0 α_G p = -p)
    (hω_rel :
      (∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) :
    heydeEq (realZModTwoGroupAut a ha0 α_G) ω₁ ω₂ := by
  rw [heydeEq_def]; intro u v
  obtain ⟨⟨s₁, n₁, h₁⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar u
  obtain ⟨⟨s₂, n₂, h₂⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar v
  dsimp only
  have hϑ_z : ∀ (ϑ : Measure (ZMod 2)) (s : ℝ) (h : PontryaginDual (Multiplicative G)),
      (ϑ.map (embedZModTwo G)).pontryaginCharFun (realZModTwoGroupChar s (n₁ + n₂) h) =
        ϑ.pontryaginCharFun (zmodTwoChar (n₁ + n₂)) := fun ϑ s h ↦
    pontryaginCharFun_map_embedZModTwo ϑ s (n₁ + n₂) h
  rcases hω_rel with ⟨ϑ₂, _, rfl⟩ | ⟨ϑ₁, _, rfl⟩
  · have hae := pontryaginCharFun_adjointAut_of_ae_aut_eq_neg (realZModTwoGroupAut a ha0 α_G)
      hω₂_neg (realZModTwoGroupChar s₁ n₁ h₁) (realZModTwoGroupChar s₂ n₂ h₂)
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv, hae.1, hae.2]
    simp only [realZModTwoGroupChar_inv, ← realZModTwoGroupChar_mul, ← sub_eq_add_neg, hϑ_z]
    ring
  · have hae := pontryaginCharFun_adjointAut_of_ae_aut_eq_neg (realZModTwoGroupAut a ha0 α_G)
      hω₁_neg (realZModTwoGroupChar s₁ n₁ h₁) (realZModTwoGroupChar s₂ n₂ h₂)
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv, hae.1, hae.2]
    simp only [adjointAut_realZModTwoGroupAut_apply, realZModTwoGroupChar_inv,
      ← realZModTwoGroupChar_mul, ← sub_eq_add_neg, hϑ_z]
    ring

private lemma phiGaussianZModTwo_ne_zero {σ σ' m m' κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) (n : ZMod 2) :
    phiGaussianZModTwo σ σ' m m' κ s n ≠ 0 := by
  rcases zmodTwo_cases n with rfl | rfl
  · rw [phiGaussianZModTwo_zero]; exact Complex.exp_ne_zero _
  · rw [phiGaussianZModTwo_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ) (Complex.exp_ne_zero _)

private lemma conv_dirac_charFun_ne {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (x : X) (hne : ∀ y, μ.pontryaginCharFun y ≠ 0)
    (y : PontryaginDual (Multiplicative X)) :
    (μ ∗ Measure.dirac x).pontryaginCharFun y ≠ 0 := by
  rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac]
  exact mul_ne_zero (hne y) (Circle.coe_ne_zero _)

private lemma isCondSymm_of_heydeEq_of_law {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {α : X ≃ₜ+ X} {μ₁ μ₂ : Measure X}
    (hheyde : heydeEq α μ₁ μ₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (h1 : P.map ξ₁ = μ₁) (h2 : P.map ξ₂ = μ₂) :
    IsCondSymm (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P := by
  rw [isCondSymm_iff_heydeEq α hξ₁ hξ₂ hindep, h1, h2]; exact hheyde

/-- **Sharpness converse in the case `a ≠ -1`**: any `μ_j = γ_j ∗ ω_j ∗ dirac x_j` formed from
class-`Θ` distributions with nonvanishing characteristic functions satisfying the variance and mean
balance relations, distributions `ω_j` on `{0} × ZMod 2 × kerOneAdd α_G` differing by a `ZMod 2`
factor, and shifts `x₁ + α x₂ = 0` yields nonvanishing characteristic functions, `heydeEq`, and
conditional symmetry `IsCondSymm`. -/
theorem remark_sharpness_ne_neg_one {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G)
    {γ₁ γ₂ : Measure (ℝ × ZMod 2)} (hγ₁ : InClassTheta γ₁) (hγ₂ : InClassTheta γ₂)
    {σ₁ σ₁' m₁ m₁' κ₁ σ₂ σ₂' m₂ m₂' κ₂ : ℝ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hγ₁_char : ∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ₁ σ₁' m₁ m₁' κ₁ s n)
    (hγ₂_char : ∀ s n, γ₂.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ₂ σ₂' m₂ m₂' κ₂ s n)
    (hσ_bal : σ₁ + a * σ₂ = 0) (hσ'_bal : σ₁' + a * σ₂' = 0)
    (hm_bal : m₁ + a * m₂ = 0) (hm'_bal : m₁' + a * m₂' = 0)
    {ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    (hω₁_supp : ω₁ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
    (hω₂_supp : ω₂ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
    (hω₁_ne : ∀ y, ω₁.pontryaginCharFun y ≠ 0) (hω₂_ne : ∀ y, ω₂.pontryaginCharFun y ≠ 0)
    (hω_rel :
      (∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G)))
    {x₁ x₂ : ℝ × ZMod 2 × G} (hx_bal : x₁ + realZModTwoGroupAut a ha0 α_G x₂ = 0) :
    let μ₁ := γ₁.map (embedRealZModTwo G) ∗ ω₁ ∗ Measure.dirac x₁
    let μ₂ := γ₂.map (embedRealZModTwo G) ∗ ω₂ ∗ Measure.dirac x₂
    ((∀ y, μ₁.pontryaginCharFun y ≠ 0) ∧ (∀ y, μ₂.pontryaginCharFun y ≠ 0)) ∧
      heydeEq (realZModTwoGroupAut a ha0 α_G) μ₁ μ₂ ∧
      ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ₁ ξ₂ : Ω → ℝ × ZMod 2 × G}, Measurable ξ₁ → Measurable ξ₂ → IndepFun ξ₁ ξ₂ P →
        P.map ξ₁ = μ₁ → P.map ξ₂ = μ₂ →
        IsCondSymm (fun ω ↦ ξ₁ ω + realZModTwoGroupAut a ha0 α_G (ξ₂ ω))
          (fun ω ↦ ξ₁ ω + ξ₂ ω) P := by
  have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁).1
  have : IsProbabilityMeasure γ₂ := ((inClassTheta_iff γ₂).mp hγ₂).1
  have _ := isProb_map_embedRealZModTwo G γ₁; have _ := isProb_map_embedRealZModTwo G γ₂
  have hconv_ne : ∀ (γ : Measure (ℝ × ZMod 2)) {σ σ' m m' κ : ℝ},
      IsProbabilityMeasure (γ.map (embedRealZModTwo G)) → κ ≠ 0 →
      (∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) = phiGaussianZModTwo σ σ' m m' κ s n) →
      ∀ (ω : Measure (ℝ × ZMod 2 × G)), IsProbabilityMeasure ω →
        (∀ y, ω.pontryaginCharFun y ≠ 0) →
        ∀ x y, (γ.map (embedRealZModTwo G) ∗ ω ∗ Measure.dirac x).pontryaginCharFun y ≠ 0 := by
    intro γ σ σ' m m' κ _ hκ hγ_c ω _ hω_ne x y
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_dirac]
    obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar y; dsimp only
    rw [pontryaginCharFun_map_embedRealZModTwo, hγ_c]
    exact mul_ne_zero (phiGaussianZModTwo_ne_zero hκ s n)
      (mul_ne_zero (hω_ne _) (Circle.coe_ne_zero _))
  have hae_neg : ∀ ω : Measure (ℝ × ZMod 2 × G), ω {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 →
      ∀ᵐ p ∂ω, realZModTwoGroupAut a ha0 α_G p = -p := fun ω hs ↦ by
    filter_upwards [mem_ae_iff.mpr hs] with ⟨t, m, g⟩ ⟨ht, hg⟩
    ext <;> simp [show t = 0 from ht, eq_neg_of_add_eq_zero_right ((mem_kerOneAdd_iff α_G).mp hg)]
  have hheyde : heydeEq (realZModTwoGroupAut a ha0 α_G)
      (γ₁.map (embedRealZModTwo G) ∗ ω₁ ∗ Measure.dirac x₁)
      (γ₂.map (embedRealZModTwo G) ∗ ω₂ ∗ Measure.dirac x₂) :=
    heydeEq_conv _
      (heydeEq_phiGaussianZModTwo_map ha0 α_G hγ₁_char hγ₂_char hσ_bal hσ'_bal hm_bal hm'_bal)
      (heydeEq_conv _
        (heydeEq_omega_of_ae_aut_eq_neg ha0 α_G (hae_neg ω₁ hω₁_supp) (hae_neg ω₂ hω₂_supp)
          hω_rel)
        (heydeEq_dirac _ hx_bal))
  exact ⟨⟨hconv_ne γ₁ inferInstance hκ₁ hγ₁_char ω₁ inferInstance hω₁_ne x₁,
    hconv_ne γ₂ inferInstance hκ₂ hγ₂_char ω₂ inferInstance hω₂_ne x₂⟩, hheyde,
    fun hξ₁ hξ₂ hindep h1 h2 ↦ isCondSymm_of_heydeEq_of_law hheyde hξ₁ hξ₂ hindep h1 h2⟩

/-- **Sharpness converse in the case `a = -1`**: any `μ_j = ω_j ∗ dirac x_j` with `ω_j` supported
on `ℝ × ZMod 2 × kerOneAdd α_G`, nonvanishing characteristic functions differing by a `ZMod 2`
factor, and `x₁ + realZModTwoGroupAut (-1) _ α_G x₂ = 0` yields `heydeEq` and `IsCondSymm`. -/
theorem remark_sharpness_eq_neg_one {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (α_G : G ≃+ G) {ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)}
    [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    (hω₁_supp : ω₁ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
    (hω₂_supp : ω₂ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
    (hω₁_ne : ∀ y, ω₁.pontryaginCharFun y ≠ 0) (hω₂_ne : ∀ y, ω₂.pontryaginCharFun y ≠ 0)
    (hω_rel :
      (∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G)))
    {x₁ x₂ : ℝ × ZMod 2 × G}
    (hx_bal : x₁ + realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G x₂ = 0) :
    let μ₁ := ω₁ ∗ Measure.dirac x₁
    let μ₂ := ω₂ ∗ Measure.dirac x₂
    ((∀ y, μ₁.pontryaginCharFun y ≠ 0) ∧ (∀ y, μ₂.pontryaginCharFun y ≠ 0)) ∧
      heydeEq (realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G) μ₁ μ₂ ∧
      ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ₁ ξ₂ : Ω → ℝ × ZMod 2 × G}, Measurable ξ₁ → Measurable ξ₂ → IndepFun ξ₁ ξ₂ P →
        P.map ξ₁ = μ₁ → P.map ξ₂ = μ₂ →
        IsCondSymm
          (fun ω ↦ ξ₁ ω + realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G (ξ₂ ω))
          (fun ω ↦ ξ₁ ω + ξ₂ ω) P := by
  have hae_neg : ∀ ω : Measure (ℝ × ZMod 2 × G), ω {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 →
      ∀ᵐ p ∂ω, realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G p = -p := fun ω hs ↦ by
    filter_upwards [mem_ae_iff.mpr hs] with ⟨t, m, g⟩ hg
    ext <;> simp [eq_neg_of_add_eq_zero_right ((mem_kerOneAdd_iff α_G).mp hg)]
  have hheyde : heydeEq (realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G)
      (ω₁ ∗ Measure.dirac x₁) (ω₂ ∗ Measure.dirac x₂) :=
    heydeEq_conv _
      (heydeEq_omega_of_ae_aut_eq_neg (neg_ne_zero.mpr one_ne_zero) α_G
        (hae_neg ω₁ hω₁_supp) (hae_neg ω₂ hω₂_supp) hω_rel)
      (heydeEq_dirac _ hx_bal)
  exact ⟨⟨conv_dirac_charFun_ne x₁ hω₁_ne, conv_dirac_charFun_ne x₂ hω₂_ne⟩, hheyde,
    fun hξ₁ hξ₂ hindep h1 h2 ↦ isCondSymm_of_heydeEq_of_law hheyde hξ₁ hξ₂ hindep h1 h2⟩

end RemarkSharpness

/-! ### Part 2: Non-Degeneracy and Joint Intended-Domain Witnesses -/

section Witnesses

private lemma charFun_inl_realZModTwo (ν : Measure ℝ) (s : ℝ) (n : ZMod 2) :
    (ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2))).pontryaginCharFun (realZModTwoChar s n) =
      ν.pontryaginCharFun (PontryaginDual.realChar s) := by
  rw [Measure.pontryaginCharFun_map]; congr 1
  refine PontryaginDual.ext fun t ↦ ?_
  rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply]; simp [ContinuousAddMonoidHom.inl]

private lemma charFun_inr_realZModTwo (δ : Measure (ZMod 2)) (s : ℝ) (n : ZMod 2) :
    (δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2))).pontryaginCharFun (realZModTwoChar s n) =
      δ.pontryaginCharFun (zmodTwoChar n) := by
  rw [Measure.pontryaginCharFun_map]; congr 1
  refine PontryaginDual.ext fun m ↦ ?_
  rw [← ofAdd_toAdd m, zmodTwoChar_apply]; simp [ContinuousAddMonoidHom.inr]

private lemma norm_exp_quad (r l t : ℝ) :
    ‖Complex.exp (-(r : ℂ) * (t : ℂ) ^ 2 + Complex.I * (l : ℂ) * (t : ℂ))‖ =
      Real.exp (-r * t ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow]

private lemma strict_inClassTheta_witness_bounds {σ σ' κ : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ)
    (hκ_pos : 0 < |κ|) (hκ_le : |κ| ≤ Real.sqrt (σ' / σ)) :
    ∃ γ : Measure (ℝ × ZMod 2), InClassTheta γ ∧
      (∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) = phiGaussianZModTwo σ σ' 0 0 κ s n) ∧
      (∀ y, γ.pontryaginCharFun y ≠ 0) := by
  have hle : |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-(((0 : ℝ) - 0) ^ 2 / (4 * (σ - σ')))) := by
    simpa using hκ_le
  obtain ⟨γ, _, hγ_th, hγ_signed⟩ := exists_inClassTheta_of_strict hσ' hσ'σ hκ_pos hle
  have hchar : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' 0 0 κ s n := fun s n ↦ by
    rw [← Measure.pontryaginCharFun_toSignedMeasure, hγ_signed,
      realZModTwoGaussianMix_pontryaginCharFun (hσ'.trans hσ'σ).le hσ'.le 0 0 κ s n]
  exact ⟨γ, hγ_th, hchar, fun y ↦ by
    obtain ⟨⟨s, n⟩, rfl, -⟩ := existsUnique_realZModTwoChar y
    dsimp only; rw [hchar]; exact phiGaussianZModTwo_ne_zero (abs_pos.mp hκ_pos) s n⟩

private lemma gaussian_conv_norm_contra {σ σ' κ σ₀ : ℝ} {c : ZMod 2 → ℝ} (hσσ' : σ ≠ σ')
    (hκ : κ ≠ 0)
    (h : ∀ s n, ‖phiGaussianZModTwo σ σ' 0 0 κ s n‖ = Real.exp (-σ₀ * s ^ 2) * c n) :
    False := by
  have h0 : ∀ s : ℝ, Real.exp (-σ * s ^ 2) = Real.exp (-σ₀ * s ^ 2) * c 0 := fun s ↦ by
    have hs := h s 0; rwa [phiGaussianZModTwo_zero, norm_exp_quad] at hs
  have hc0 : c 0 = 1 := by simpa using (h0 0).symm
  have hσσ₀ : σ = σ₀ := by
    have hs := h0 1; rw [hc0, mul_one] at hs
    exact neg_injective (Real.exp_injective (by simpa using hs))
  have h1 : ∀ s : ℝ, |κ| * Real.exp (-σ' * s ^ 2) = Real.exp (-σ₀ * s ^ 2) * c 1 := fun s ↦ by
    have hs := h s 1
    rwa [phiGaussianZModTwo_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_quad] at hs
  have hc1 : c 1 = |κ| := by simpa using (h1 0).symm
  have hs := h1 1; rw [hc1, ← hσσ₀, mul_comm (Real.exp _)] at hs
  exact hσσ' (neg_injective (Real.exp_injective
    (mul_left_cancel₀ (abs_pos.mpr hκ).ne' (by simpa using hs)))).symm

private lemma not_eq_gaussian_conv_zmodTwo_of_charFun {σ σ' κ : ℝ} (hσσ' : σ ≠ σ') (hκ : κ ≠ 0)
    {γ : Measure (ℝ × ZMod 2)}
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) = phiGaussianZModTwo σ σ' 0 0 κ s n)
    {ν : Measure ℝ} (hν : IsGaussianReal ν) {δ : Measure (ZMod 2)} [IsProbabilityMeasure δ] :
    γ ≠ ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
      δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)) := by
  intro hEq; rw [isGaussianReal_iff] at hν; rcases hν with ⟨σ₀, hσ₀, m₀, rfl⟩
  refine gaussian_conv_norm_contra (σ₀ := σ₀)
    (c := fun n ↦ ‖δ.pontryaginCharFun (zmodTwoChar n)‖) hσσ' hκ fun s n ↦ ?_
  have h := congrArg (fun m : Measure (ℝ × ZMod 2) ↦ ‖m.pontryaginCharFun (realZModTwoChar s n)‖)
    hEq
  rwa [hγ s n, Measure.pontryaginCharFun_conv, charFun_inl_realZModTwo, charFun_inr_realZModTwo,
    feldmanGaussian_pontryaginCharFun hσ₀ m₀ s, norm_mul, norm_exp_quad] at h

/-- **Strictness of `Θ`**: `(σ, σ', m, m', κ) = (2, 1, 0, 0, 1 / 2)` gives a distribution in
`InClassTheta` with everywhere nonvanishing characteristic function outside
`Γ(ℝ) ∗ M¹(ZMod 2)`. -/
theorem exists_inClassTheta_not_gaussian_conv_zmodTwo :
    ∃ γ : Measure (ℝ × ZMod 2), InClassTheta γ ∧ (∀ y, γ.pontryaginCharFun y ≠ 0) ∧
      ∀ (ν : Measure ℝ) (δ : Measure (ZMod 2)),
        IsGaussianReal ν → IsProbabilityMeasure δ →
        γ ≠ ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
          δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)) := by
  have hsq : |(1 / 2 : ℝ)| ≤ Real.sqrt ((1 : ℝ) / 2) := by
    rw [abs_of_pos (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨γ, hγ_th, hγ_char, hγ_ne⟩ := strict_inClassTheta_witness_bounds (σ := 2) (σ' := 1)
    (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hsq
  exact ⟨γ, hγ_th, hγ_ne, fun ν δ hν _ ↦
    not_eq_gaussian_conv_zmodTwo_of_charFun (by norm_num) (by norm_num) hγ_char hν⟩

/-- **Joint intended-domain non-vacuity witness for `main_heyde_theorem`**:
realizes all hypotheses of `main_heyde_theorem` simultaneously on `X = ℝ × ZMod 2 × ZMod 3` with
`a = -1 / 2`, `α_G = AddEquiv.neg (ZMod 3)`, strictly non-Gaussian `InClassTheta` factors `γ₁, γ₂`,
and a non-Dirac `ZMod 3` probability distribution `ω` with strictly positive characteristic
function, while ruling out reduction to `Γ(ℝ) ∗ M¹(ZMod 2)` or `γ ∗ dirac x`. -/
theorem main_heyde_theorem_nontrivial_witness :
    ∃ (μ₁ μ₂ : Measure (ℝ × ZMod 2 × ZMod 3))
      (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂),
      (∀ g : ZMod 3, g + g = 0 → g = 0) ∧ (-1 / 2 : ℝ) ≠ 0 ∧ (-1 / 2 : ℝ) ≠ -1 ∧
      kerOneAdd (AddEquiv.neg (ZMod 3)) = ⊤ ∧
      Measurable (Prod.fst : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) → _) ∧
      Measurable (Prod.snd : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) → _) ∧
      IndepFun (Prod.fst : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) → _) Prod.snd
        (μ₁.prod μ₂) ∧
      (∀ y, ((μ₁.prod μ₂).map Prod.fst).pontryaginCharFun y ≠ 0) ∧
      (∀ y, ((μ₁.prod μ₂).map Prod.snd).pontryaginCharFun y ≠ 0) ∧
      IsCondSymm
        (fun p : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) ↦
          p.1 + realZModTwoGroupAut (-1 / 2) (by norm_num) (AddEquiv.neg (ZMod 3)) p.2)
        (fun p : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) ↦ p.1 + p.2) (μ₁.prod μ₂) ∧
      (∀ (ν : Measure ℝ) (δ : Measure (ZMod 2)) (ω' : Measure (ℝ × ZMod 2 × ZMod 3))
        (g : ZMod 3), IsGaussianReal ν → IsProbabilityMeasure δ → IsProbabilityMeasure ω' →
        ω' {p | p.1 = 0}ᶜ = 0 →
        μ₁ ≠ (ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
            δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2))).map
          (embedRealZModTwo (ZMod 3)) ∗ ω' ∗ Measure.dirac (0, 0, g)) ∧
      (∀ (ν : Measure ℝ) (δ : Measure (ZMod 2)) (ω' : Measure (ℝ × ZMod 2 × ZMod 3))
        (g : ZMod 3), IsGaussianReal ν → IsProbabilityMeasure δ → IsProbabilityMeasure ω' →
        ω' {p | p.1 = 0}ᶜ = 0 →
        μ₂ ≠ (ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
            δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2))).map
          (embedRealZModTwo (ZMod 3)) ∗ ω' ∗ Measure.dirac (0, 0, g)) ∧
      (∀ x : ℝ × ZMod 2 × ZMod 3, ∀ γ : Measure (ℝ × ZMod 2),
        IsProbabilityMeasure γ → μ₁ ≠ γ.map (embedRealZModTwo (ZMod 3)) ∗ Measure.dirac x) := by
  have hsq : |(1 / 2 : ℝ)| ≤ Real.sqrt ((1 : ℝ) / 2) := by
    rw [abs_of_pos (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨γ₁, hγ₁_th, hγ₁_char, _⟩ := strict_inClassTheta_witness_bounds (σ := 1) (σ' := 1 / 2)
    (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by simpa using hsq)
  obtain ⟨γ₂, hγ₂_th, hγ₂_char, _⟩ := strict_inClassTheta_witness_bounds (σ := 2) (σ' := 1)
    (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hsq
  have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁_th).1
  have : IsProbabilityMeasure γ₂ := ((inClassTheta_iff γ₂).mp hγ₂_th).1
  let ω : Measure (ℝ × ZMod 2 × ZMod 3) :=
    (1 / 2 : ℝ≥0) • Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : ZMod 3)) +
      ((1 / 4 : ℝ≥0) • Measure.dirac ((0 : ℝ), (0 : ZMod 2), (1 : ZMod 3)) +
       (1 / 4 : ℝ≥0) • Measure.dirac ((0 : ℝ), (0 : ZMod 2), (2 : ZMod 3)))
  have hω_prob : IsProbabilityMeasure ω := ⟨by
    simp only [ω, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]; congr 1; norm_num⟩
  have hker_top : kerOneAdd (AddEquiv.neg (ZMod 3)) = ⊤ := by ext g; simp [mem_kerOneAdd_iff]
  have hω_supp : ω {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd (AddEquiv.neg (ZMod 3))}ᶜ = 0 := by
    simp [ω, hker_top]
  have hω_char : ∀ s n (h : PontryaginDual (Multiplicative (ZMod 3))),
      ω.pontryaginCharFun (realZModTwoGroupChar s n h) =
        (1 / 2 : ℂ) + (1 / 4 : ℂ) * (h (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) +
          (1 / 4 : ℂ) * (h (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) := fun s n h ↦ by
    simp only [ω, Measure.pontryaginCharFun_add, Measure.pontryaginCharFun_nnreal_smul,
      Measure.pontryaginCharFun_dirac, realZModTwoGroupChar_coe_apply, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, ZMod.val_zero, pow_zero, one_mul, ofAdd_zero, map_one,
      Circle.coe_one, mul_one, NNReal.smul_def, Complex.real_smul]
    push_cast; ring
  have hω_nontriv : ∀ h : PontryaginDual (Multiplicative (ZMod 3)),
      (h (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) ≠ 1 →
      ∀ s n, ω.pontryaginCharFun (realZModTwoGroupChar s n h) = (1 / 4 : ℂ) := fun h hh s n ↦ by
    rw [hω_char]; set ζ : ℂ := (h (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ)
    have h2 : (h (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = ζ ^ 2 := by
      rw [show (2 : ZMod 3) = 1 + 1 by decide, ofAdd_add, map_mul, Circle.coe_mul, sq]
    have hcube : ζ ^ 3 = 1 := by
      have h0 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
      rw [show ζ ^ 3 = (h (Multiplicative.ofAdd ((1 : ZMod 3) + 1 + 1)) : ℂ) by
        simp only [ofAdd_add, map_mul, Circle.coe_mul, ζ]; ring,
        h0, ofAdd_zero, map_one, Circle.coe_one]
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hcube
    have hsum : ζ + ζ ^ 2 = -1 := by
      linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hh)
    rw [h2]; linear_combination (1 / 4 : ℂ) * hsum
  have hω_ne : ∀ y, ω.pontryaginCharFun y ≠ 0 := fun y ↦ by
    obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar y; dsimp only
    by_cases hh : (h (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) = 1
    · rw [hω_char, show (h (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = 1 by
        rw [show (2 : ZMod 3) = 1 + 1 by decide, ofAdd_add, map_mul, Circle.coe_mul, hh, mul_one],
        hh]; norm_num
    · rw [hω_nontriv h hh]; norm_num
  let x₁ : ℝ × ZMod 2 × ZMod 3 := (0, 0, 1); let x₂ : ℝ × ZMod 2 × ZMod 3 := (0, 0, 1)
  have hrem := remark_sharpness_ne_neg_one (a := -1 / 2) (by norm_num) (AddEquiv.neg (ZMod 3))
    hγ₁_th hγ₂_th (σ₁ := 1) (σ₁' := 1 / 2) (m₁ := 0) (m₁' := 0) (κ₁ := 1 / 2)
    (σ₂ := 2) (σ₂' := 1) (m₂ := 0) (m₂' := 0) (κ₂ := 1 / 2)
    (by norm_num) (by norm_num) hγ₁_char hγ₂_char (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hω_supp hω_supp hω_ne hω_ne (x₁ := x₁) (x₂ := x₂)
    (Or.inl ⟨Measure.dirac (0 : ZMod 2), inferInstance, by
      rw [Measure.map_dirac' (measurable_embedZModTwo _) 0, map_zero, Measure.conv_dirac_zero]⟩)
    (by ext <;> simp [x₁, x₂])
  dsimp only at hrem
  let μ₁ := γ₁.map (embedRealZModTwo (ZMod 3)) ∗ ω ∗ Measure.dirac x₁
  let μ₂ := γ₂.map (embedRealZModTwo (ZMod 3)) ∗ ω ∗ Measure.dirac x₂
  have _ := isProb_map_embedRealZModTwo (ZMod 3) γ₁
  have _ := isProb_map_embedRealZModTwo (ZMod 3) γ₂
  have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstance
  have hμ₂_prob : IsProbabilityMeasure μ₂ := inferInstance
  have hindep : IndepFun (Prod.fst : (ℝ × ZMod 2 × ZMod 3) × (ℝ × ZMod 2 × ZMod 3) → _)
      Prod.snd (μ₁.prod μ₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp)
  have hfst_map : (μ₁.prod μ₂).map Prod.fst = μ₁ := by simp
  have hsnd_map : (μ₁.prod μ₂).map Prod.snd = μ₂ := by simp
  have hcn : ∀ z : Circle, ‖(z : ℂ)‖ = 1 := fun z ↦ by simp
  have hno_gauss : ∀ (σ σ' κ : ℝ) (μ : Measure (ℝ × ZMod 2 × ZMod 3))
      (γ : Measure (ℝ × ZMod 2)) (x : ℝ × ZMod 2 × ZMod 3),
      IsProbabilityMeasure γ → σ ≠ σ' → κ ≠ 0 →
      (∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) = phiGaussianZModTwo σ σ' 0 0 κ s n) →
      μ = γ.map (embedRealZModTwo (ZMod 3)) ∗ ω ∗ Measure.dirac x →
      ∀ (ν : Measure ℝ) (δ : Measure (ZMod 2)) (ω' : Measure (ℝ × ZMod 2 × ZMod 3))
        (g : ZMod 3), IsGaussianReal ν → IsProbabilityMeasure δ → IsProbabilityMeasure ω' →
        ω' {p | p.1 = 0}ᶜ = 0 →
        μ ≠ (ν.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
            δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2))).map
          (embedRealZModTwo (ZMod 3)) ∗ ω' ∗ Measure.dirac (0, 0, g) := by
    intro σ σ' κ μ γ x _ hσσ' hκ hγ_c rfl ν δ ω' g hν _ _ hω'_supp hEq
    rw [isGaussianReal_iff] at hν; rcases hν with ⟨σ₀, hσ₀, m₀, rfl⟩
    have _ := isProb_map_embedRealZModTwo (ZMod 3) γ
    have _ := isProb_map_embedRealZModTwo (ZMod 3)
      ((feldmanGaussian σ₀ m₀).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)) ∗
        δ.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)))
    have hω_at1 : ∀ s n, ω.pontryaginCharFun (realZModTwoGroupChar s n 1) = 1 := fun s n ↦ by
      rw [hω_char]; simp only [PontryaginDual.one_apply, Circle.coe_one]; norm_num
    have hω'_const : ∀ s n, ω'.pontryaginCharFun (realZModTwoGroupChar s n 1) =
        ω'.pontryaginCharFun (realZModTwoGroupChar 0 n 1) := fun s n ↦ by
      rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr hω'_supp] with ⟨t, m, h⟩ ht; simp [show t = 0 from ht]
    refine gaussian_conv_norm_contra (σ₀ := σ₀) (c := fun n ↦
        ‖δ.pontryaginCharFun (zmodTwoChar n)‖ * ‖ω'.pontryaginCharFun (realZModTwoGroupChar 0 n 1)‖)
      hσσ' hκ fun s n ↦ ?_
    have h := congrArg (fun m : Measure (ℝ × ZMod 2 × ZMod 3) ↦
      ‖m.pontryaginCharFun (realZModTwoGroupChar s n 1)‖) hEq
    rwa [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      pontryaginCharFun_map_embedRealZModTwo, pontryaginCharFun_map_embedRealZModTwo,
      hγ_c, hω_at1, one_mul, Measure.pontryaginCharFun_conv, charFun_inl_realZModTwo,
      charFun_inr_realZModTwo, hω'_const, Measure.pontryaginCharFun_dirac,
      Measure.pontryaginCharFun_dirac, norm_mul, norm_mul, norm_mul, norm_mul, hcn, hcn,
      mul_one, mul_one, feldmanGaussian_pontryaginCharFun hσ₀ m₀ s, norm_exp_quad, mul_assoc] at h
  have hno_dirac : ∀ x : ℝ × ZMod 2 × ZMod 3, ∀ γ : Measure (ℝ × ZMod 2),
      IsProbabilityMeasure γ → μ₁ ≠ γ.map (embedRealZModTwo (ZMod 3)) ∗ Measure.dirac x := by
    intro x γ _ hEq
    obtain ⟨h, hh⟩ := PontryaginDual.exists_ne_one_of_ne_zero (by decide : (1 : ZMod 3) ≠ 0)
    have hγ_one : ∀ (γ₀ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure γ₀],
        (γ₀.map (embedRealZModTwo (ZMod 3))).pontryaginCharFun (realZModTwoGroupChar 0 0 h) = 1 :=
      fun γ₀ _ ↦ by
        rw [pontryaginCharFun_map_embedRealZModTwo, realZModTwoChar_zero,
          Measure.pontryaginCharFun_one, probReal_univ, Complex.ofReal_one]
    have hnorm := congrArg (fun m : Measure (ℝ × ZMod 2 × ZMod 3) ↦
      ‖m.pontryaginCharFun (realZModTwoGroupChar 0 0 h)‖) hEq
    have _ := isProb_map_embedRealZModTwo (ZMod 3) γ
    dsimp only [μ₁] at hnorm
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac,
      Measure.pontryaginCharFun_dirac, hγ_one γ₁, hγ_one γ,
      hω_nontriv h (Subtype.coe_injective.ne hh), one_mul, one_mul, norm_mul, hcn, hcn, mul_one]
      at hnorm
    norm_num at hnorm
  exact ⟨μ₁, μ₂, hμ₁_prob, hμ₂_prob, by decide, by norm_num, by norm_num, hker_top,
    measurable_fst, measurable_snd, hindep,
    fun y ↦ by rw [hfst_map]; exact hrem.1.1 y,
    fun y ↦ by rw [hsnd_map]; exact hrem.1.2 y,
    hrem.2.2 measurable_fst measurable_snd hindep hfst_map hsnd_map,
    hno_gauss 1 (1 / 2) (1 / 2) μ₁ γ₁ x₁ inferInstance (by norm_num) (by norm_num) hγ₁_char rfl,
    hno_gauss 2 1 (1 / 2) μ₂ γ₂ x₂ inferInstance (by norm_num) (by norm_num) hγ₂_char rfl,
    hno_dirac⟩

end Witnesses

/-! ### Part 3: Theorem 4.2 (`[Rima, Theorem 3.1]`, `main.tex:1024-1044`) — Heyde on `ℝ × G` -/

section RealProdOddAbelian

section RealGroupAut

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- The topological automorphism `(t, g) ↦ (a * t, α_G g)` of `ℝ × G` for `a ≠ 0` and an
automorphism `α_G : G ≃+ G` of a discrete Abelian group `G`. -/
def realGroupAut (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) : (ℝ × G) ≃ₜ+ (ℝ × G) where
  toFun p := (a * p.1, α_G p.2)
  invFun p := (a⁻¹ * p.1, α_G.symm p.2)
  left_inv p := by ext <;> simp [ha]
  right_inv p := by ext <;> simp [ha]
  map_add' p q := by ext <;> simp [mul_add, map_add]
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk
    (continuous_of_discreteTopology.comp continuous_snd)
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk
    (continuous_of_discreteTopology.comp continuous_snd)

/-- Definitional expansion of `realGroupAut`. -/
theorem realGroupAut_def (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × G) :
    realGroupAut a ha α_G p = (a * p.1, α_G p.2) := by rfl

/-- Evaluation of `realGroupAut a ha α_G` at `p : ℝ × G`. -/
@[simp]
theorem realGroupAut_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × G) :
    realGroupAut a ha α_G p = (a * p.1, α_G p.2) := by rfl

/-- Evaluation of `(realGroupAut a ha α_G).symm` at `p : ℝ × G`. -/
@[simp]
theorem realGroupAut_symm_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × G) :
    (realGroupAut a ha α_G).symm p = (a⁻¹ * p.1, α_G.symm p.2) := by rfl

/-- Action of the Pontryagin adjoint of `realGroupAut a ha α_G` on product characters
`realGroupChar s h`. -/
@[simp]
theorem adjointAut_realGroupAut_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (s : ℝ)
    (h : PontryaginDual (Multiplicative G)) :
    adjointAut (realGroupAut a ha α_G) (realGroupChar s h) =
      realGroupChar (a * s) (adjointAut (discreteContinuousAddEquiv α_G) h) :=
  PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, g⟩
    rw [adjointAut_apply, realGroupAut_apply, realGroupChar_apply, realGroupChar_apply,
      adjointAut_apply, discreteContinuousAddEquiv_apply]
    congr 2; ring

end RealGroupAut

/-- **Classification of `Aut(ℝ × G)`**: for any finite discrete Abelian group `G`, every
topological automorphism of `ℝ × G` has the form `(t, g) ↦ (a * t, α_G g)` for some `a ≠ 0` and
`α_G : G ≃+ G`. -/
theorem exists_realGroupAut_of_aut {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (α : (ℝ × G) ≃ₜ+ (ℝ × G)) :
    ∃ (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G), α = realGroupAut a ha α_G := by
  let _ : Fintype G := Fintype.ofFinite G
  have hreal_snd : ∀ t : ℝ, (α (t, (0 : G))).2 = 0 := fun t ↦ by
    rcases isClopen_iff.mp ((isClopen_discrete {(0 : G)}).preimage <| continuous_snd.comp
        ((map_continuous α).comp (continuous_id.prodMk continuous_const))) with h | h
    · exact False.elim ((Set.mem_empty_iff_false (0 : ℝ)).mp <| h ▸ show (α 0).2 = 0 by simp)
    · exact (Set.eq_univ_iff_forall.mp h) t
  have hG_fst : ∀ (β : (ℝ × G) ≃ₜ+ (ℝ × G)) (g : G), (β ((0 : ℝ), g)).1 = 0 := fun β g ↦ by
    have hk : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
    have h1 := congrArg Prod.fst (by rw [← map_nsmul,
      show addOrderOf g • ((0 : ℝ), g) = 0 by ext <;> simp, map_zero] :
      addOrderOf g • β ((0 : ℝ), g) = 0)
    simp only [Prod.smul_fst, nsmul_eq_mul, Prod.fst_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  let f : ℝ →+ ℝ :=
    { toFun := fun t ↦ (α (t, (0 : G))).1, map_zero' := by change (α 0).1 = 0; simp
      map_add' := fun t₁ t₂ ↦ by
        rw [show (t₁ + t₂, (0 : G)) = (t₁, 0) + (t₂, 0) by ext <;> simp, map_add, Prod.fst_add] }
  have hf_mul : ∀ t : ℝ, f t = f 1 * t := fun t ↦ by
    have hc : Continuous f :=
      continuous_fst.comp ((map_continuous α).comp (continuous_id.prodMk continuous_const))
    simpa [smul_eq_mul, mul_comm] using (f.toRealLinearMap hc).map_smul t (1 : ℝ)
  have ha0 : f 1 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.fst
    (α.injective ((Prod.ext h0 (hreal_snd 1)).trans (map_zero α).symm)))
  let α_G : G ≃+ G :=
    { toFun := fun g ↦ (α ((0 : ℝ), g)).2, invFun := fun g ↦ (α.symm ((0 : ℝ), g)).2
      left_inv := fun g ↦ by
        dsimp only
        rw [show ((0 : ℝ), (α ((0 : ℝ), g)).2) = α (0, g) from Prod.ext (hG_fst α g).symm rfl,
          α.symm_apply_apply]
      right_inv := fun g ↦ by
        dsimp only
        rw [show ((0 : ℝ), (α.symm ((0 : ℝ), g)).2) = α.symm (0, g) from
          Prod.ext (hG_fst α.symm g).symm rfl, α.apply_symm_apply]
      map_add' := fun g₁ g₂ ↦ by
        rw [show ((0 : ℝ), g₁ + g₂) = (0, g₁) + (0, g₂) by ext <;> simp, map_add, Prod.snd_add] }
  refine ⟨f 1, ha0, α_G, ?_⟩
  ext ⟨t, g⟩ <;> rw [show (t, g) = (t, (0 : G)) + ((0 : ℝ), g) by ext <;> simp, map_add]
  · simp only [Prod.fst_add, realGroupAut_apply]; change f t + (α ((0 : ℝ), g)).1 = _
    simp [hf_mul t, hG_fst α g]
  · simp [hreal_snd t, α_G]

/-- **Heyde's characterization theorem on `ℝ × G`**: for a finite discrete Abelian group `G`
containing no elements of order `2` and `α = realGroupAut a ha0 α_G`, conditional symmetry of
`ξ₁ + α ∘ ξ₂` given `ξ₁ + ξ₂` for independent random variables with nonvanishing characteristic
functions forces `μ_j = γ_j ∗ ω ∗ dirac x_j` with `γ_j` Gaussian on `ℝ` and `ω` on `kerOneAdd α_G`
when `a ≠ -1`, and `μ_j = ω ∗ dirac x_j` with `ω` on `ℝ × kerOneAdd α_G` when `a = -1`. -/
theorem heyde_real_prod_odd_finiteAbelian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G)
    {ξ₁ ξ₂ : Ω → ℝ × G} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hμ₁_ne : ∀ y, (P.map ξ₁).pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, (P.map ξ₂).pontryaginCharFun y ≠ 0)
    (hsymm : IsCondSymm (fun ω ↦ ξ₁ ω + realGroupAut a ha0 α_G (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    (a ≠ -1 →
      ∃ (γ₁ γ₂ : Measure ℝ) (ω : Measure (ℝ × G)) (x₁ x₂ : ℝ × G),
        IsGaussianReal γ₁ ∧ IsGaussianReal γ₂ ∧ IsProbabilityMeasure ω ∧
        ω {p | p.1 = 0 ∧ p.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        P.map ξ₁ = γ₁.map (ContinuousAddMonoidHom.inl ℝ G) ∗ ω ∗ Measure.dirac x₁ ∧
        P.map ξ₂ = γ₂.map (ContinuousAddMonoidHom.inl ℝ G) ∗ ω ∗ Measure.dirac x₂) ∧
    (a = -1 →
      ∃ (ω : Measure (ℝ × G)) (x₁ x₂ : ℝ × G),
        IsProbabilityMeasure ω ∧ ω {p | p.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        P.map ξ₁ = ω ∗ Measure.dirac x₁ ∧ P.map ξ₂ = ω ∗ Measure.dirac x₂) := by
  let ι : (ℝ × G) →ₜ+ (ℝ × ZMod 2 × G) :=
    { toFun := fun p ↦ (p.1, 0, p.2), map_zero' := by simp, map_add' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.prodMk continuous_snd) }
  let π : (ℝ × ZMod 2 × G) →ₜ+ (ℝ × G) :=
    { toFun := fun p ↦ (p.1, p.2.2), map_zero' := by simp, map_add' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.comp continuous_snd) }
  have hι_meas : Measurable ι := (map_continuous ι).measurable
  have hπ_meas : Measurable π := (map_continuous π).measurable
  let η₁ := ι ∘ ξ₁; let η₂ := ι ∘ ξ₂
  have hη₁ : Measurable η₁ := hι_meas.comp hξ₁; have hη₂ : Measurable η₂ := hι_meas.comp hξ₂
  have hindep_η : IndepFun η₁ η₂ P := hindep.comp hι_meas hι_meas
  have hmap_η₁ : P.map η₁ = (P.map ξ₁).map ι := (Measure.map_map hι_meas hξ₁).symm
  have hmap_η₂ : P.map η₂ = (P.map ξ₂).map ι := (Measure.map_map hι_meas hξ₂).symm
  have hι_char : ∀ (μ : Measure (ℝ × G)) (s : ℝ) (n : ZMod 2)
      (h : PontryaginDual (Multiplicative G)),
      (μ.map ι).pontryaginCharFun (realZModTwoGroupChar s n h) =
        μ.pontryaginCharFun (realGroupChar s h) := fun μ s n h ↦ by
    rw [Measure.pontryaginCharFun_map]; congr 1; refine PontryaginDual.ext fun x ↦ ?_
    rw [← ofAdd_toAdd x, PontryaginDual.map_apply,
      ContinuousAddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
    rcases x.toAdd with ⟨t, g⟩
    change (realZModTwoGroupChar s n h) (Multiplicative.ofAdd (t, (0 : ZMod 2), g)) = _; simp
  have hη_ne : ∀ (η : Ω → ℝ × ZMod 2 × G) (ξ : Ω → ℝ × G), P.map η = (P.map ξ).map ι →
      (∀ y, (P.map ξ).pontryaginCharFun y ≠ 0) → ∀ y, (P.map η).pontryaginCharFun y ≠ 0 :=
    fun η ξ hm hne y ↦ by
      obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar y
      dsimp only; rw [hm, hι_char]; exact hne _
  have hheyde_η : heydeEq (realZModTwoGroupAut a ha0 α_G) (P.map η₁) (P.map η₂) := by
    have hξ := (isCondSymm_iff_heydeEq (realGroupAut a ha0 α_G) hξ₁ hξ₂ hindep).mp hsymm
    rw [heydeEq_def]; intro u v
    obtain ⟨⟨s₁, n₁, h₁⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar u
    obtain ⟨⟨s₂, n₂, h₂⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar v; dsimp only
    simp only [adjointAut_realZModTwoGroupAut_apply, realZModTwoGroupChar_inv,
      ← realZModTwoGroupChar_mul, ← sub_eq_add_neg, hmap_η₁, hmap_η₂, hι_char]
    simpa only [adjointAut_realGroupAut_apply, realGroupChar_inv, ← realGroupChar_mul,
      ← sub_eq_add_neg] using (heydeEq_def _ _ _).mp hξ (realGroupChar s₁ h₁) (realGroupChar s₂ h₂)
  obtain ⟨hmain₁, hmain₂⟩ := main_heyde_theorem hno2 ha0 α_G hη₁ hη₂ hindep_η
    (hη_ne η₁ ξ₁ hmap_η₁ hμ₁_ne) (hη_ne η₂ ξ₂ hmap_η₂ hμ₂_ne)
    ((isCondSymm_iff_heydeEq (realZModTwoGroupAut a ha0 α_G) hη₁ hη₂ hindep_η).mpr hheyde_η)
  have hmap_π_η : ∀ j : Measure (ℝ × G), (j.map ι).map π = j := fun j ↦ by
    rw [Measure.map_map hπ_meas hι_meas, show (π ∘ ι) = id from funext fun ⟨_, _⟩ ↦ rfl,
      Measure.map_id]
  have hmap_conv : ∀ (μ ν : Measure (ℝ × ZMod 2 × G)) [SFinite ν],
      (μ ∗ ν).map π = μ.map π ∗ ν.map π := fun μ ν _ ↦
    Measure.map_conv_addMonoidHom (π : (ℝ × ZMod 2 × G) →+ (ℝ × G)) hπ_meas
  have hω_rel_π : ∀ {ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)},
      IsProbabilityMeasure ω₁ → IsProbabilityMeasure ω₂ →
      ((∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
        (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) →
      ω₁.map π = ω₂.map π := fun _ _ hrel ↦ by
    have hϑ_π : ∀ (ϑ : Measure (ZMod 2)), IsProbabilityMeasure ϑ →
        (ϑ.map (embedZModTwo G)).map π = Measure.dirac (0 : ℝ × G) := fun ϑ _ ↦ by
      rw [Measure.map_map hπ_meas (measurable_embedZModTwo G),
        show (π ∘ embedZModTwo G) = fun _ : ZMod 2 ↦ (0 : ℝ × G) from
          funext fun m ↦ by rw [Function.comp_apply, embedZModTwo_apply]; rfl,
        Measure.map_const, measure_univ, one_smul]
    rcases hrel with ⟨ϑ₂, _, rfl⟩ | ⟨ϑ₁, _, rfl⟩ <;>
      rw [hmap_conv, hϑ_π _ ‹_›, Measure.conv_dirac_zero]
  have hγ_π : ∀ {γ : Measure (ℝ × ZMod 2)}, InClassTheta γ →
      ∃ γ₀ : Measure ℝ, IsGaussianReal γ₀ ∧
        (γ.map (embedRealZModTwo G)).map π = γ₀.map (ContinuousAddMonoidHom.inl ℝ G) := by
    intro γ hγ; obtain ⟨_, σ, _, m, _, _, hσ, _, hγ_char, _⟩ := (inClassTheta_iff γ).mp hγ
    have hfst : γ.map (ContinuousAddMonoidHom.fst ℝ (ZMod 2)) = feldmanGaussian σ m :=
      Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ by
        obtain ⟨s, rfl, -⟩ := existsUnique_realChar χ
        rw [Measure.pontryaginCharFun_map, feldmanGaussian_pontryaginCharFun hσ m s,
          show PontryaginDual.map (ContinuousAddMonoidHom.fst ℝ (ZMod 2)).toMultiplicative
              (PontryaginDual.realChar s) = realZModTwoChar s 0 from PontryaginDual.ext fun x ↦ by
            rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, k⟩
            simp [ContinuousAddMonoidHom.toMultiplicative_apply_apply],
          hγ_char s 0, phiGaussianZModTwo_zero]
    refine ⟨feldmanGaussian σ m, feldmanGaussian_isGaussianReal hσ m, ?_⟩
    rw [← hfst, Measure.map_map hπ_meas (measurable_embedRealZModTwo G),
      Measure.map_map (map_continuous (ContinuousAddMonoidHom.inl ℝ G)).measurable
        (map_continuous (ContinuousAddMonoidHom.fst ℝ (ZMod 2))).measurable]
    congr 1; funext ⟨t, m⟩
    rw [Function.comp_apply, Function.comp_apply, embedRealZModTwo_apply]; rfl
  refine ⟨fun han1 ↦ ?_, fun ha1 ↦ ?_⟩
  · obtain ⟨γ₁, γ₂, ω₁, ω₂, g₁, g₂, hγ₁, hγ₂, hω₁_p, hω₂_p, hω₁_s, _, hrel, hEq₁, hEq₂⟩ :=
      hmain₁ han1
    obtain ⟨γ₁₀, hγ₁₀, hγ₁_eq⟩ := hγ_π hγ₁; obtain ⟨γ₂₀, hγ₂₀, hγ₂_eq⟩ := hγ_π hγ₂
    have hω_eq := hω_rel_π hω₁_p hω₂_p hrel
    have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁).1
    have : IsProbabilityMeasure γ₂ := ((inClassTheta_iff γ₂).mp hγ₂).1
    have _ := isProb_map_embedRealZModTwo G γ₁; have _ := isProb_map_embedRealZModTwo G γ₂
    have hm : MeasurableSet {p : ℝ × G | p.1 = 0 ∧ p.2 ∈ kerOneAdd α_G}ᶜ :=
      (((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).inter
        ((isOpen_discrete _).measurableSet.preimage measurable_snd)).compl
    exact ⟨γ₁₀, γ₂₀, ω₁.map π, (0, g₁), (0, g₂), hγ₁₀, hγ₂₀, inferInstance,
      by rw [Measure.map_apply hπ_meas hm]; exact hω₁_s,
      by have h := congrArg (Measure.map π) hEq₁
         rwa [hmap_η₁, hmap_π_η, hmap_conv, hmap_conv, hγ₁_eq, Measure.map_dirac' hπ_meas _] at h,
      by have h := congrArg (Measure.map π) hEq₂
         rwa [hmap_η₂, hmap_π_η, hmap_conv, hmap_conv, hγ₂_eq, ← hω_eq,
           Measure.map_dirac' hπ_meas _] at h⟩
  · obtain ⟨ω₁, ω₂, g₁, g₂, hω₁_p, hω₂_p, hω₁_s, _, hrel, hEq₁, hEq₂⟩ := hmain₂ ha1
    have hω_eq := hω_rel_π hω₁_p hω₂_p hrel
    have hm : MeasurableSet {p : ℝ × G | p.2 ∈ kerOneAdd α_G}ᶜ :=
      ((isOpen_discrete _).measurableSet.preimage measurable_snd).compl
    exact ⟨ω₁.map π, (0, g₁), (0, g₂), inferInstance,
      by rw [Measure.map_apply hπ_meas hm]; exact hω₁_s,
      by have h := congrArg (Measure.map π) hEq₁
         rwa [hmap_η₁, hmap_π_η, hmap_conv, Measure.map_dirac' hπ_meas _] at h,
      by have h := congrArg (Measure.map π) hEq₂
         rwa [hmap_η₂, hmap_π_η, hmap_conv, ← hω_eq, Measure.map_dirac' hπ_meas _] at h⟩

end RealProdOddAbelian

end Papers.arxiv_2405_20087

end

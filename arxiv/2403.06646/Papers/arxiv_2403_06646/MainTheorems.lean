module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Unisolvence of random Kansa collocation by Thin-Plate Splines for the
   Poisson equation", arXiv:2403.06646 (v2), https://arxiv.org/abs/2403.06646v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_06646.Defs
public import Papers.arxiv_2403_06646.InductiveStep
public import Papers.arxiv_2403_06646.Witnesses

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Random TPS-Kansa Invertibility and Unisolvence (Main Theorems)

This module completes the proof of almost-sure nonsingularity and unisolvence of unsymmetric
Thin-Plate Spline (TPS) Kansa collocation matrices for the 2D Poisson equation with Dirichlet
boundary conditions on planar domains with real-analytic boundary (`arXiv:2403.06646v2`),
building on the inductive zero-measure theorems `volume_singularConfigSet_succ_left`,
`volume_singularConfigSet_succ_right`, and `volume_singularConfigSet_eq_zero` proved in
`Papers/arxiv_2403_06646/InductiveStep.lean`:

1. **Main Theorems 1 and 2 (almost-sure invertibility and collocation unisolvence)**:
   - `KansaSample`, `instMeasurableSpaceKansaSample`, and `kansaPiEquivProd`: dependent sample
     space over `Fin n ⊕ Fin m` and its measurable equivalence with
     $(\mathbb{R}^2)^n \times \mathbb{R}^m$.
   - `kansaMatrix_ae_nonsingular_of_absolutelyContinuous` and
     `kansaMatrix_ae_isUnit_of_absolutelyContinuous`: general almost-sure nonsingularity and
     invertibility for independent random variables whose laws are absolutely continuous with
     respect to the restricted Lebesgue measures on $D.\Omega$ and $(D.a, D.b)$.
   - `kansaMatrix_ae_nonsingular_of_density` and `kansaMatrix_ae_isUnit_of_density` (Theorem 2):
     almost-sure nonsingularity and invertibility for independent sampling from probability
     densities $\sigma \in L^1_+(D.\Omega)$ and $w \in L^1_+(D.a, D.b)$ (assuming nonnegativity
     only almost everywhere on $D.\Omega$ and $(D.a, D.b)$).
   - `kansaMatrix_ae_nonsingular_uniform` and `kansaMatrix_ae_isUnit_uniform` (Theorem 1):
     almost-sure nonsingularity and invertibility for independent uniform interior nodes on
     $D.\Omega$ and arclength-distributed boundary nodes on $\partial D.\Omega$.
   - Product-measure versions (`kansaMatrix_prod_ae_nonsingular_uniform`,
     `kansaMatrix_prod_ae_nonsingular_of_density`), concrete domain instantiations
     (`unitDiskDomain_kansaMatrix_ae_isUnit_uniform`,
     `ellipseDomain_kansaMatrix_ae_isUnit_uniform`), almost-sure unique solvability corollaries
     (`kansaCollocation_ae_existsUnique_uniform`, `kansaCollocation_ae_existsUnique_of_density`,
     `kansaCollocation_ae_existsUnique_uniform_fun`,
     `kansaCollocation_ae_existsUnique_of_density_fun`), and unconditional non-degenerate
     joint-hypothesis non-vacuity witnesses
     (`witness_kansaCollocation_ae_existsUnique_uniform`,
     `witness_kansaCollocation_ae_existsUnique_of_density`).

## Main declarations

* `Papers.arxiv_2403_06646.KansaSample`,
  `Papers.arxiv_2403_06646.instMeasurableSpaceKansaSample`,
  `Papers.arxiv_2403_06646.kansaPiEquivProd`
* `Papers.arxiv_2403_06646.kansaMatrix_ae_nonsingular_of_absolutelyContinuous`,
  `Papers.arxiv_2403_06646.kansaMatrix_ae_isUnit_of_absolutelyContinuous`
* `Papers.arxiv_2403_06646.kansaMatrix_ae_nonsingular_of_density`,
  `Papers.arxiv_2403_06646.kansaMatrix_ae_isUnit_of_density`
* `Papers.arxiv_2403_06646.kansaMatrix_ae_nonsingular_uniform`,
  `Papers.arxiv_2403_06646.kansaMatrix_ae_isUnit_uniform`
* `Papers.arxiv_2403_06646.kansaMatrix_prod_ae_nonsingular_uniform`,
  `Papers.arxiv_2403_06646.kansaMatrix_prod_ae_nonsingular_of_density`
* `Papers.arxiv_2403_06646.unitDiskDomain_kansaMatrix_ae_isUnit_uniform`,
  `Papers.arxiv_2403_06646.ellipseDomain_kansaMatrix_ae_isUnit_uniform`
* `Papers.arxiv_2403_06646.kansaCollocation_ae_existsUnique_uniform`,
  `Papers.arxiv_2403_06646.kansaCollocation_ae_existsUnique_of_density`,
  `Papers.arxiv_2403_06646.kansaCollocation_ae_existsUnique_uniform_fun`,
  `Papers.arxiv_2403_06646.kansaCollocation_ae_existsUnique_of_density_fun`
* `Papers.arxiv_2403_06646.witness_kansaCollocation_ae_existsUnique_uniform`,
  `Papers.arxiv_2403_06646.witness_kansaCollocation_ae_existsUnique_of_density`

## Source correspondence

`main.tex` (`arXiv:2403.06646v2`, Section 2):
* Inductive step ($N \to N + 1$, interior and boundary node branches) and complete induction
  for Theorem 1 are proved in `Papers/arxiv_2403_06646/InductiveStep.lean`
  (`volume_singularConfigSet_succ_left`, `volume_singularConfigSet_succ_right`,
  `volume_singularConfigSet_eq_zero`).
* Main Theorem 1 (uniform interior and arclength boundary random collocation):
  `kansaMatrix_ae_nonsingular_uniform`, `kansaMatrix_ae_isUnit_uniform`,
  `kansaMatrix_prod_ae_nonsingular_uniform`, `unitDiskDomain_kansaMatrix_ae_isUnit_uniform`,
  `ellipseDomain_kansaMatrix_ae_isUnit_uniform`, `kansaCollocation_ae_existsUnique_uniform`,
  `kansaCollocation_ae_existsUnique_uniform_fun`.
* Main Theorem 2 (general probability densities $\sigma \in L^1_+(\Omega)$ and
  $w \in L^1_+(a, b)$): `kansaMatrix_ae_nonsingular_of_absolutelyContinuous`,
  `kansaMatrix_ae_nonsingular_of_density`, `kansaMatrix_ae_isUnit_of_density`,
  `kansaMatrix_prod_ae_nonsingular_of_density`, `kansaCollocation_ae_existsUnique_of_density`,
  `kansaCollocation_ae_existsUnique_of_density_fun`.

## Formalization Notes

See `Papers/arxiv_2403_06646/Witnesses.lean` and `Papers/arxiv_2403_06646/README.md` for
machine-checked counterexamples showing why the inductive step requires $N \ge 3$ (since
$\det(K_1) = 0$ identically at $N = 2$) and why the $(1, 1)$ base case requires unit-circle
handling ($\|P_1 - Q_1\|_2 = 1$). Both base cases ($N = 2$ and $N = 3$) are established
unconditionally in `Papers/arxiv_2403_06646/BaseCases.lean`, and the inductive step is proved
in `Papers/arxiv_2403_06646/InductiveStep.lean` exclusively for $N \ge 3$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian Matrix

namespace Papers.arxiv_2403_06646

private lemma pi_eval_compl_restrict_eq_zero {α : Type*} [MeasureSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    {U : Set α} (hU : MeasurableSet U) (hμ : μ ≪ MeasureTheory.volume.restrict U)
    (k : ℕ) (i : Fin k) :
    (MeasureTheory.Measure.pi fun _ : Fin k ↦ μ)
      ((fun x : Fin k → α ↦ x i) ⁻¹' Uᶜ) = 0 := by
  refine MeasureTheory.Measure.pi_eval_preimage_null (fun _ : Fin k ↦ μ) (i := i) (hμ ?_)
  rw [MeasureTheory.Measure.restrict_apply' hU, Set.compl_inter_self, measure_empty]

/-! ### 1. Main Theorems 1 and 2: Random TPS-Kansa Invertibility and Unisolvence -/

/-- Coordinate sample space indexed by `Fin n ⊕ Fin m`: interior nodes in $\mathbb{R}^2$ on
`Sum.inl` and boundary parameter abscissas in $\mathbb{R}$ on `Sum.inr`. -/
@[reducible]
def KansaSample (n m : ℕ) : Fin n ⊕ Fin m → Type
  | Sum.inl _ => EuclideanSpace ℝ (Fin 2)
  | Sum.inr _ => ℝ

/-- Definitional evaluation of `KansaSample` on `Sum.inl`. -/
theorem kansaSample_inl (n m : ℕ) (i : Fin n) :
    KansaSample n m (Sum.inl i) = EuclideanSpace ℝ (Fin 2) := rfl

/-- Definitional evaluation of `KansaSample` on `Sum.inr`. -/
theorem kansaSample_inr (n m : ℕ) (h : Fin m) :
    KansaSample n m (Sum.inr h) = ℝ := rfl

/-- Measurable space instance on fibers of `KansaSample`. -/
@[reducible]
instance instMeasurableSpaceKansaSample (n m : ℕ) (k : Fin n ⊕ Fin m) :
    MeasurableSpace (KansaSample n m k) :=
  match k with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Measurable equivalence splitting a dependent sample configuration over `Fin n ⊕ Fin m` into
interior node coordinates in $(\mathbb{R}^2)^n$ and boundary parameter abscissas in
$\mathbb{R}^m$. -/
def kansaPiEquivProd (n m : ℕ) :
    ((k : Fin n ⊕ Fin m) → KansaSample n m k) ≃ᵐ
      ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ)) :=
  MeasurableEquiv.sumPiEquivProdPi (KansaSample n m)

private lemma kansaPiEquivProd_def (n m : ℕ) :
    kansaPiEquivProd n m = MeasurableEquiv.sumPiEquivProdPi (KansaSample n m) := rfl

/-- Evaluation formula for `kansaPiEquivProd`. -/
@[simp]
theorem kansaPiEquivProd_apply (n m : ℕ) (f : (k : Fin n ⊕ Fin m) → KansaSample n m k) :
    kansaPiEquivProd n m f = (fun i ↦ f (Sum.inl i), fun h ↦ f (Sum.inr h)) := rfl

/-- Evaluation formula for `(kansaPiEquivProd n m).symm`. -/
@[simp]
theorem kansaPiEquivProd_symm_apply (n m : ℕ)
    (pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ)) :
    (kansaPiEquivProd n m).symm pt = Sum.rec pt.1 pt.2 := rfl

private lemma aemeasurable_of_map_eq_restrict
    {Ω₀ α : Type*} [MeasurableSpace Ω₀] [MeasureSpace α]
    [NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure α)]
    {ℙ : MeasureTheory.Measure Ω₀} [MeasureTheory.IsProbabilityMeasure ℙ]
    {μ : MeasureTheory.Measure α} {U : Set α}
    (hμ : μ ≪ MeasureTheory.volume.restrict U)
    {f : Ω₀ → α} (hf : ℙ.map f = μ) :
    AEMeasurable f ℙ := by
  by_contra hnot
  have : Nonempty α := MeasureTheory.Measure.nonempty_of_not_aemeasurable hnot
  have hmap := MeasureTheory.Measure.map_of_not_aemeasurable_of_ne_zero hnot
    (MeasureTheory.IsProbabilityMeasure.ne_zero ℙ)
  rw [hf] at hmap
  have hx : μ {Classical.ofNonempty} = 0 := hμ (nonpos_iff_eq_zero.mp
    ((MeasureTheory.Measure.restrict_apply_le _ _).trans (measure_singleton _).le))
  rw [hmap, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hx
  exact one_ne_zero hx

private lemma ae_isUnit_of_det_eq_zero
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι] [DecidableEq ι]
    {ℙ : MeasureTheory.Measure Ω₀} {M : Ω₀ → Matrix ι ι ℝ}
    (hdet : ℙ {ω | (M ω).det = 0} = 0) : ∀ᵐ ω ∂ℙ, IsUnit (M ω) := by
  rw [MeasureTheory.ae_iff,
    show {ω | ¬ IsUnit (M ω)} = {ω | (M ω).det = 0} by
      ext ω; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]]
  exact hdet

private lemma isProbabilityMeasure_withDensity_ofReal
    {α : Type*} [MeasurableSpace α] (ν : MeasureTheory.Measure α)
    {f : α → ℝ} (hf_nonneg : ∀ᵐ x ∂ν, 0 ≤ f x) (hf_int : MeasureTheory.Integrable f ν)
    (hf_one : ∫ x, f x ∂ν = 1) :
    MeasureTheory.IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg,
      hf_one, ENNReal.ofReal_one]

/-- Product-measure form of almost-sure nonsingularity for any $\sigma$-finite measures
`μP ≪ volume.restrict D.Ω` and `μt ≪ volume.restrict (Set.Ioo D.a D.b)`. -/
theorem kansaMatrix_prod_ae_nonsingular_of_absolutelyContinuous
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {μP : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))} [MeasureTheory.SigmaFinite μP]
    {μt : MeasureTheory.Measure ℝ} [MeasureTheory.SigmaFinite μt]
    (hμP : μP ≪ MeasureTheory.volume.restrict D.Ω)
    (hμt : μt ≪ MeasureTheory.volume.restrict (Set.Ioo D.a D.b)) :
    ((MeasureTheory.Measure.pi fun _ : Fin n ↦ μP).prod
      (MeasureTheory.Measure.pi fun _ : Fin m ↦ μt))
      {pt | (kansaMatrix ν pt.1 (fun h ↦ D.γ (pt.2 h))).det = 0} = 0 := by
  let μ := (MeasureTheory.Measure.pi fun _ : Fin n ↦ μP).prod
    (MeasureTheory.Measure.pi fun _ : Fin m ↦ μt)
  have hAC : μ ≪ domainConfigMeasure D n m :=
    (MeasureTheory.Measure.absolutelyContinuous_pi_fin fun _ ↦ hμP).prod
      (MeasureTheory.Measure.absolutelyContinuous_pi_fin fun _ ↦ hμt)
  have hS_null : μ (singularConfigSet D ν n m) = 0 :=
    hAC (volume_singularConfigSet_eq_zero D hν hN)
  have hP_null : ∀ i : Fin n,
      μ {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | pt.1 i ∉ D.Ω} = 0 := fun i ↦ by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | pt.1 i ∉ D.Ω} =
        ((fun P : Fin n → EuclideanSpace ℝ (Fin 2) ↦ P i) ⁻¹' D.Ωᶜ) ×ˢ Set.univ by ext; simp,
      MeasureTheory.Measure.prod_prod,
      pi_eval_compl_restrict_eq_zero D.isOpen_Ω.measurableSet hμP n i, zero_mul]
  have ht_null : ∀ h : Fin m,
      μ {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
        pt.2 h ∉ Set.Ioo D.a D.b} = 0 := fun h ↦ by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
        pt.2 h ∉ Set.Ioo D.a D.b} =
        Set.univ ×ˢ ((fun t : Fin m → ℝ ↦ t h) ⁻¹' (Set.Ioo D.a D.b)ᶜ) by ext; simp,
      MeasureTheory.Measure.prod_prod,
      pi_eval_compl_restrict_eq_zero measurableSet_Ioo hμt m h, mul_zero]
  have hsub : {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
      (kansaMatrix ν pt.1 (fun h ↦ D.γ (pt.2 h))).det = 0} ⊆
      singularConfigSet D ν n m ∪
        ((⋃ i : Fin n, {pt | pt.1 i ∉ D.Ω}) ∪
          (⋃ h : Fin m, {pt | pt.2 h ∉ Set.Ioo D.a D.b})) := by
    rintro ⟨P, t⟩ hdet
    by_cases hP : ∀ i, P i ∈ D.Ω
    · by_cases ht : ∀ h, t h ∈ Set.Ioo D.a D.b
      · exact Or.inl ⟨hP, ht, hdet⟩
      · push Not at ht; rcases ht with ⟨h, hh⟩
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨h, hh⟩))
    · push Not at hP; rcases hP with ⟨i, hi⟩
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  exact measure_mono_null hsub (measure_union_null hS_null
    (measure_union_null (measure_iUnion_null hP_null) (measure_iUnion_null ht_null)))

/-- General almost-sure nonsingularity of the random TPS-Kansa collocation matrix for independent
interior and boundary parameter random variables whose laws are absolutely continuous with respect
to the restricted Lebesgue measures on $D.\Omega$ and $(D.a, D.b)$. -/
theorem kansaMatrix_ae_nonsingular_of_absolutelyContinuous
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {μP : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))}
    [MeasureTheory.IsProbabilityMeasure μP]
    {μt : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μt]
    (hμP : μP ≪ MeasureTheory.volume.restrict D.Ω)
    (hμt : μt ≪ MeasureTheory.volume.restrict (Set.Ioo D.a D.b))
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = μP) (ht_law : ∀ h, ℙ.map (t h) = μt)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ℙ {ω | (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))).det = 0} = 0 := by
  have hℙ_prob := hindep.isProbabilityMeasure
  let f : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k := Sum.rec P t
  have hf_aem : ∀ k, AEMeasurable (f k) ℙ := by
    rintro (i | h) <;>
      [exact aemeasurable_of_map_eq_restrict hμP (hP_law i);
       exact aemeasurable_of_map_eq_restrict hμt (ht_law h)]
  let X := fun ω k ↦ f k ω
  have hX_aem : AEMeasurable X ℙ := aemeasurable_pi_iff.mpr hf_aem
  let Φ := (kansaPiEquivProd n m) ∘ X
  have hΦ_aem : AEMeasurable Φ ℙ := (kansaPiEquivProd n m).measurable.comp_aemeasurable hX_aem
  let μ_pi : (k : Fin n ⊕ Fin m) → MeasureTheory.Measure (KansaSample n m k)
    | Sum.inl _ => μP
    | Sum.inr _ => μt
  have hμ_sf : ∀ k, MeasureTheory.SigmaFinite (μ_pi k) := by
    rintro (i | h) <;> exact inferInstance
  have hmap_eq : ℙ.map Φ =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦ μP).prod
        (MeasureTheory.Measure.pi fun _ : Fin m ↦ μt) := by
    rw [show Φ = (kansaPiEquivProd n m) ∘ X from rfl, ← AEMeasurable.map_map_of_aemeasurable
      (kansaPiEquivProd n m).measurable.aemeasurable hX_aem]
    have hX_map : ℙ.map X = MeasureTheory.Measure.pi μ_pi := by
      rw [hindep.map_fun_eq_pi_map hf_aem]
      congr 1; ext k : 1
      rcases k with i | h <;> [exact hP_law i; exact ht_law h]
    rw [hX_map, kansaPiEquivProd_def]
    exact (MeasureTheory.measurePreserving_sumPiEquivProdPi μ_pi).map_eq
  obtain ⟨T, hST, hT_meas, hT_null⟩ := MeasureTheory.exists_measurable_superset_of_null
    (kansaMatrix_prod_ae_nonsingular_of_absolutelyContinuous D hν hN hμP hμt)
  refine measure_mono_null (t := Φ ⁻¹' T) (fun ω hω ↦ @hST (Φ ω) hω) ?_
  rwa [← MeasureTheory.Measure.map_apply_of_aemeasurable hΦ_aem hT_meas, hmap_eq]

/-- General almost-sure invertibility (`IsUnit`) of the random TPS-Kansa collocation matrix for
independent random variables with laws absolutely continuous with respect to the restricted
Lebesgue measures on $D.\Omega$ and $(D.a, D.b)$. -/
theorem kansaMatrix_ae_isUnit_of_absolutelyContinuous
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {μP : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))}
    [MeasureTheory.IsProbabilityMeasure μP]
    {μt : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μt]
    (hμP : μP ≪ MeasureTheory.volume.restrict D.Ω)
    (hμt : μt ≪ MeasureTheory.volume.restrict (Set.Ioo D.a D.b))
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = μP) (ht_law : ∀ h, ℙ.map (t h) = μt)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))) :=
  ae_isUnit_of_det_eq_zero
    (kansaMatrix_ae_nonsingular_of_absolutelyContinuous D hν hN hμP hμt hP_law ht_law hindep)

/-- Product-measure form of almost-sure nonsingularity for probability densities $\sigma$ on
$D.\Omega$ and $w$ on $(D.a, D.b)$. -/
theorem kansaMatrix_prod_ae_nonsingular_of_density
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ_nonneg : ∀ᵐ x ∂(MeasureTheory.volume.restrict D.Ω), 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ D.Ω MeasureTheory.volume) (hσ_one : ∫ x in D.Ω, σ x = 1)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)), 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioo D.a D.b) MeasureTheory.volume)
    (hw_one : ∫ t in Set.Ioo D.a D.b, w t = 1) :
    ((MeasureTheory.Measure.pi fun _ : Fin n ↦
        (MeasureTheory.volume.restrict D.Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))).prod
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
          (fun t ↦ ENNReal.ofReal (w t))))
      {pt | (kansaMatrix ν pt.1 (fun h ↦ D.γ (pt.2 h))).det = 0} = 0 := by
  have hP_prob := isProbabilityMeasure_withDensity_ofReal _ hσ_nonneg hσ_int hσ_one
  have ht_prob := isProbabilityMeasure_withDensity_ofReal _ hw_nonneg hw_int hw_one
  exact kansaMatrix_prod_ae_nonsingular_of_absolutelyContinuous D hν hN
    (MeasureTheory.withDensity_absolutelyContinuous _ _)
    (MeasureTheory.withDensity_absolutelyContinuous _ _)

/-- Almost-sure nonsingularity of the random TPS-Kansa collocation matrix for independent interior
points distributed with probability density $\sigma$ on $D.\Omega$ and independent boundary
abscissas distributed with probability density $w$ on $(D.a, D.b)$. -/
theorem kansaMatrix_ae_nonsingular_of_density
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ_nonneg : ∀ᵐ x ∂(MeasureTheory.volume.restrict D.Ω), 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ D.Ω MeasureTheory.volume) (hσ_one : ∫ x in D.Ω, σ x = 1)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)), 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioo D.a D.b) MeasureTheory.volume)
    (hw_one : ∫ t in Set.Ioo D.a D.b, w t = 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) =
      (MeasureTheory.volume.restrict D.Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)))
    (ht_law : ∀ h, ℙ.map (t h) =
      (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
        (fun s ↦ ENNReal.ofReal (w s)))
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ℙ {ω | (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))).det = 0} = 0 := by
  have hP_prob := isProbabilityMeasure_withDensity_ofReal _ hσ_nonneg hσ_int hσ_one
  have ht_prob := isProbabilityMeasure_withDensity_ofReal _ hw_nonneg hw_int hw_one
  exact kansaMatrix_ae_nonsingular_of_absolutelyContinuous D hν hN
    (MeasureTheory.withDensity_absolutelyContinuous _ _)
    (MeasureTheory.withDensity_absolutelyContinuous _ _)
    hP_law ht_law hindep

/-- Almost-sure invertibility (`IsUnit`) of the random TPS-Kansa collocation matrix for
independent interior points distributed with probability density $\sigma$ on $D.\Omega$ and
independent boundary abscissas distributed with probability density $w$ on $(D.a, D.b)$. -/
theorem kansaMatrix_ae_isUnit_of_density
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ_nonneg : ∀ᵐ x ∂(MeasureTheory.volume.restrict D.Ω), 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ D.Ω MeasureTheory.volume) (hσ_one : ∫ x in D.Ω, σ x = 1)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)), 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioo D.a D.b) MeasureTheory.volume)
    (hw_one : ∫ t in Set.Ioo D.a D.b, w t = 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) =
      (MeasureTheory.volume.restrict D.Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)))
    (ht_law : ∀ h, ℙ.map (t h) =
      (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
        (fun s ↦ ENNReal.ofReal (w s)))
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))) :=
  ae_isUnit_of_det_eq_zero (kansaMatrix_ae_nonsingular_of_density D hν hN hσ_nonneg hσ_int
    hσ_one hw_nonneg hw_int hw_one hP_law ht_law hindep)

/-- Product-measure form of almost-sure nonsingularity for independent uniformly distributed
interior points on $D.\Omega$ and arclength-distributed boundary points on $\partial D.\Omega$. -/
theorem kansaMatrix_prod_ae_nonsingular_uniform
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m) :
    ((MeasureTheory.Measure.pi fun _ : Fin n ↦ D.uniformDomainMeasure).prod
      (MeasureTheory.Measure.pi fun _ : Fin m ↦ D.arclengthMeasure))
      {pt | (kansaMatrix ν pt.1 (fun h ↦ D.γ (pt.2 h))).det = 0} = 0 :=
  kansaMatrix_prod_ae_nonsingular_of_absolutelyContinuous D hν hN
    D.uniformDomainMeasure_absolutelyContinuous D.arclengthMeasure_absolutelyContinuous

/-- Almost-sure nonsingularity of the random TPS-Kansa collocation matrix for independent
uniformly distributed interior points on $D.\Omega$ and arclength-distributed boundary points on
$\partial D.\Omega$. -/
theorem kansaMatrix_ae_nonsingular_uniform
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = D.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = D.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ℙ {ω | (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))).det = 0} = 0 :=
  kansaMatrix_ae_nonsingular_of_absolutelyContinuous D hν hN
    D.uniformDomainMeasure_absolutelyContinuous D.arclengthMeasure_absolutelyContinuous
    hP_law ht_law hindep

/-- Almost-sure invertibility (`IsUnit`) of the random TPS-Kansa collocation matrix for
independent uniformly distributed interior points on $D.\Omega$ and arclength-distributed
boundary points on $\partial D.\Omega$. -/
theorem kansaMatrix_ae_isUnit_uniform
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = D.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = D.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))) :=
  ae_isUnit_of_det_eq_zero (kansaMatrix_ae_nonsingular_uniform D hν hN hP_law ht_law hindep)

/-- Concrete instantiation of almost-sure random TPS-Kansa invertibility on `unitDiskDomain`. -/
theorem unitDiskDomain_kansaMatrix_ae_isUnit_uniform
    {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = unitDiskDomain.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = unitDiskDomain.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω))) :=
  kansaMatrix_ae_isUnit_uniform unitDiskDomain hν hN hP_law ht_law hindep

/-- Concrete instantiation of almost-sure random TPS-Kansa invertibility on `ellipseDomain`. -/
theorem ellipseDomain_kansaMatrix_ae_isUnit_uniform
    {ν : ℕ} (hν : 1 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = ellipseDomain.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = ellipseDomain.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ ellipseDomain.γ (t h ω))) :=
  kansaMatrix_ae_isUnit_uniform ellipseDomain hν hN hP_law ht_law hindep

private lemma kansaCollocation_ae_existsUnique_of_ae_isUnit
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hae : ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)))) :
    ∀ᵐ ω ∂ℙ, ∀ (f : Fin n → ℝ) (g : Fin m → ℝ),
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i, Δ (tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2) (P i ω) = f i) ∧
          (∀ h, tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2
            (D.γ (t h ω)) = g h) := by
  filter_upwards [hae] with ω hunit f g
  have hdet : (kansaMatrix ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  exact kansaCollocation_existsUnique_of_det_ne_zero hν hdet f g

/-- Almost-sure unique solvability (unisolvence) of the TPS-Kansa collocation system for
$\nu \ge 2$ and $n + m \ge 2$ under independent uniform interior and arclength boundary
sampling. -/
theorem kansaCollocation_ae_existsUnique_uniform
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = D.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = D.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ (f : Fin n → ℝ) (g : Fin m → ℝ),
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i, Δ (tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2) (P i ω) = f i) ∧
          (∀ h, tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2
            (D.γ (t h ω)) = g h) :=
  kansaCollocation_ae_existsUnique_of_ae_isUnit D hν
    (kansaMatrix_ae_isUnit_uniform D (Nat.one_le_of_lt hν) hN hP_law ht_law hindep)

/-- Almost-sure unique solvability (unisolvence) of the TPS-Kansa collocation system for
$\nu \ge 2$ and $n + m \ge 2$ under independent sampling from probability densities $\sigma$ and
$w$. -/
theorem kansaCollocation_ae_existsUnique_of_density
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ_nonneg : ∀ᵐ x ∂(MeasureTheory.volume.restrict D.Ω), 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ D.Ω MeasureTheory.volume) (hσ_one : ∫ x in D.Ω, σ x = 1)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)), 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioo D.a D.b) MeasureTheory.volume)
    (hw_one : ∫ t in Set.Ioo D.a D.b, w t = 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) =
      (MeasureTheory.volume.restrict D.Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)))
    (ht_law : ∀ h, ℙ.map (t h) =
      (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
        (fun s ↦ ENNReal.ofReal (w s)))
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ (f : Fin n → ℝ) (g : Fin m → ℝ),
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i, Δ (tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2) (P i ω) = f i) ∧
          (∀ h, tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2
            (D.γ (t h ω)) = g h) :=
  kansaCollocation_ae_existsUnique_of_ae_isUnit D hν
    (kansaMatrix_ae_isUnit_of_density D (Nat.one_le_of_lt hν) hN hσ_nonneg hσ_int hσ_one
      hw_nonneg hw_int hw_one hP_law ht_law hindep)

/-- Function-data form of almost-sure unique solvability of the TPS-Kansa collocation system for
$\nu \ge 2$ and $n + m \ge 2$ under independent uniform interior and arclength boundary sampling,
evaluating fixed PDE forcing $f$ and Dirichlet data $g$ at the random collocation nodes. -/
theorem kansaCollocation_ae_existsUnique_uniform_fun
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) = D.uniformDomainMeasure)
    (ht_law : ∀ h, ℙ.map (t h) = D.arclengthMeasure)
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ᵐ ω ∂ℙ, ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      (∀ i, Δ (tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2) (P i ω) =
          f (P i ω)) ∧
        (∀ h, tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2
          (D.γ (t h ω)) = g (D.γ (t h ω))) := by
  filter_upwards [kansaCollocation_ae_existsUnique_uniform D hν hN hP_law ht_law hindep] with ω hω
  exact hω (fun i ↦ f (P i ω)) (fun h ↦ g (D.γ (t h ω)))

/-- Function-data form of almost-sure unique solvability of the TPS-Kansa collocation system for
$\nu \ge 2$ and $n + m \ge 2$ under independent sampling from probability densities $\sigma$ and
$w$, evaluating fixed PDE forcing $f$ and Dirichlet data $g$ at the random collocation nodes. -/
theorem kansaCollocation_ae_existsUnique_of_density_fun
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ} (hN : 2 ≤ n + m)
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ_nonneg : ∀ᵐ x ∂(MeasureTheory.volume.restrict D.Ω), 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ D.Ω MeasureTheory.volume) (hσ_one : ∫ x in D.Ω, σ x = 1)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)), 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioo D.a D.b) MeasureTheory.volume)
    (hw_one : ∫ t in Set.Ioo D.a D.b, w t = 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : MeasureTheory.Measure Ω₀}
    {P : Fin n → Ω₀ → EuclideanSpace ℝ (Fin 2)} {t : Fin m → Ω₀ → ℝ}
    (hP_law : ∀ i, ℙ.map (P i) =
      (MeasureTheory.volume.restrict D.Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)))
    (ht_law : ∀ h, ℙ.map (t h) =
      (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
        (fun s ↦ ENNReal.ofReal (w s)))
    (hindep : ProbabilityTheory.iIndepFun
      (Sum.rec P t : (k : Fin n ⊕ Fin m) → Ω₀ → KansaSample n m k) ℙ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ᵐ ω ∂ℙ, ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      (∀ i, Δ (tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2) (P i ω) =
          f (P i ω)) ∧
        (∀ h, tpsAnsatz ν (fun i ↦ P i ω) (fun h ↦ D.γ (t h ω)) cd.1 cd.2
          (D.γ (t h ω)) = g (D.γ (t h ω))) := by
  filter_upwards [kansaCollocation_ae_existsUnique_of_density D hν hN hσ_nonneg hσ_int hσ_one
    hw_nonneg hw_int hw_one hP_law ht_law hindep] with ω hω
  exact hω (fun i ↦ f (P i ω)) (fun h ↦ g (D.γ (t h ω)))

/-! ### 2. Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

private lemma exists_independent_kansa_samples
    {μP : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))}
    [MeasureTheory.IsProbabilityMeasure μP]
    {μt : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μt] :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (ℙ : MeasureTheory.Measure Ω₀)
      (P : Fin 1 → Ω₀ → EuclideanSpace ℝ (Fin 2)) (t : Fin 1 → Ω₀ → ℝ),
      (∀ i, ℙ.map (P i) = μP) ∧
      (∀ h, ℙ.map (t h) = μt) ∧
      ProbabilityTheory.iIndepFun
        (Sum.rec P t : (k : Fin 1 ⊕ Fin 1) → Ω₀ → KansaSample 1 1 k) ℙ := by
  let μ_pi : (k : Fin 1 ⊕ Fin 1) → MeasureTheory.Measure (KansaSample 1 1 k)
    | Sum.inl _ => μP
    | Sum.inr _ => μt
  have hprob : ∀ k, MeasureTheory.IsProbabilityMeasure (μ_pi k) := fun k ↦ by
    rcases k with _ | _ <;> exact inferInstance
  refine ⟨(k : Fin 1 ⊕ Fin 1) → KansaSample 1 1 k, inferInstance,
    MeasureTheory.Measure.pi μ_pi,
    fun i ω ↦ ω (Sum.inl i), fun h ω ↦ ω (Sum.inr h), ?_, ?_, ?_⟩
  · intro i
    exact (MeasureTheory.measurePreserving_eval μ_pi (Sum.inl i)).map_eq
  · intro h
    exact (MeasureTheory.measurePreserving_eval μ_pi (Sum.inr h)).map_eq
  · have hfun :
        (Sum.rec (fun i (ω : (k : Fin 1 ⊕ Fin 1) → KansaSample 1 1 k) ↦ ω (Sum.inl i))
          (fun h ω ↦ ω (Sum.inr h)) :
            (k : Fin 1 ⊕ Fin 1) → ((k : Fin 1 ⊕ Fin 1) → KansaSample 1 1 k) →
              KansaSample 1 1 k) =
        fun k ω ↦ (id : KansaSample 1 1 k → KansaSample 1 1 k) (ω k) := by
      funext k ω
      rcases k with _ | _ <;> rfl
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi (μ := μ_pi) (fun _ ↦ aemeasurable_id)

/-- Unconditional non-degenerate ($n = 1$, $m = 1$, $\nu = 2$ on `unitDiskDomain`) joint-hypothesis
non-vacuity witness for `kansaMatrix_ae_isUnit_uniform` and
`kansaCollocation_ae_existsUnique_uniform`. -/
theorem witness_kansaCollocation_ae_existsUnique_uniform :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (ℙ : MeasureTheory.Measure Ω₀)
      (P : Fin 1 → Ω₀ → EuclideanSpace ℝ (Fin 2)) (t : Fin 1 → Ω₀ → ℝ),
      (∀ i, ℙ.map (P i) = unitDiskDomain.uniformDomainMeasure) ∧
      (∀ h, ℙ.map (t h) = unitDiskDomain.arclengthMeasure) ∧
      ProbabilityTheory.iIndepFun
        (Sum.rec P t : (k : Fin 1 ⊕ Fin 1) → Ω₀ → KansaSample 1 1 k) ℙ ∧
      (∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)))) ∧
      (∀ᵐ ω ∂ℙ, ∀ (f : Fin 1 → ℝ) (g : Fin 1 → ℝ),
        ∃! cd : (Fin 1 → ℝ) × (Fin 1 → ℝ),
          (∀ i, Δ (tpsAnsatz 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)) cd.1 cd.2)
            (P i ω) = f i) ∧
          (∀ h, tpsAnsatz 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)) cd.1 cd.2
            (unitDiskDomain.γ (t h ω)) = g h)) := by
  obtain ⟨Ω₀, instMS, ℙ, P, t, hP_law, ht_law, hindep⟩ :=
    exists_independent_kansa_samples
      (μP := unitDiskDomain.uniformDomainMeasure) (μt := unitDiskDomain.arclengthMeasure)
  refine ⟨Ω₀, instMS, ℙ, P, t, hP_law, ht_law, hindep, ?_, ?_⟩
  · exact kansaMatrix_ae_isUnit_uniform unitDiskDomain (by norm_num) (by norm_num)
      hP_law ht_law hindep
  · exact kansaCollocation_ae_existsUnique_uniform unitDiskDomain (by norm_num) (by norm_num)
      hP_law ht_law hindep

/-- Unconditional non-degenerate ($n = 1$, $m = 1$, $\nu = 2$ on `unitDiskDomain`) joint-hypothesis
non-vacuity witness for `kansaMatrix_ae_isUnit_of_density` and
`kansaCollocation_ae_existsUnique_of_density`, using the non-constant densities
`unitDiskTiltDensity` and `intervalTiltDensity`. -/
theorem witness_kansaCollocation_ae_existsUnique_of_density :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (ℙ : MeasureTheory.Measure Ω₀)
      (P : Fin 1 → Ω₀ → EuclideanSpace ℝ (Fin 2)) (t : Fin 1 → Ω₀ → ℝ),
      (∀ᵐ x ∂(MeasureTheory.volume.restrict unitDiskDomain.Ω), 0 ≤ unitDiskTiltDensity x) ∧
      MeasureTheory.IntegrableOn unitDiskTiltDensity unitDiskDomain.Ω MeasureTheory.volume ∧
      (∫ x in unitDiskDomain.Ω, unitDiskTiltDensity x = 1) ∧
      (∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo unitDiskDomain.a unitDiskDomain.b)),
        0 ≤ intervalTiltDensity s) ∧
      MeasureTheory.IntegrableOn intervalTiltDensity
        (Set.Ioo unitDiskDomain.a unitDiskDomain.b) MeasureTheory.volume ∧
      (∫ s in Set.Ioo unitDiskDomain.a unitDiskDomain.b, intervalTiltDensity s = 1) ∧
      (∀ i, ℙ.map (P i) = (MeasureTheory.volume.restrict unitDiskDomain.Ω).withDensity
        (fun x ↦ ENNReal.ofReal (unitDiskTiltDensity x))) ∧
      (∀ h, ℙ.map (t h) = (MeasureTheory.volume.restrict
        (Set.Ioo unitDiskDomain.a unitDiskDomain.b)).withDensity
        (fun s ↦ ENNReal.ofReal (intervalTiltDensity s))) ∧
      ProbabilityTheory.iIndepFun
        (Sum.rec P t : (k : Fin 1 ⊕ Fin 1) → Ω₀ → KansaSample 1 1 k) ℙ ∧
      (∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)))) ∧
      (∀ᵐ ω ∂ℙ, ∀ (f : Fin 1 → ℝ) (g : Fin 1 → ℝ),
        ∃! cd : (Fin 1 → ℝ) × (Fin 1 → ℝ),
          (∀ i, Δ (tpsAnsatz 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)) cd.1 cd.2)
            (P i ω) = f i) ∧
          (∀ h, tpsAnsatz 2 (fun i ↦ P i ω) (fun h ↦ unitDiskDomain.γ (t h ω)) cd.1 cd.2
            (unitDiskDomain.γ (t h ω)) = g h)) := by
  have hP_prob := isProbabilityMeasure_withDensity_ofReal
    (MeasureTheory.volume.restrict unitDiskDomain.Ω)
    unitDiskTiltDensity_ae_nonneg unitDiskTiltDensity_integrableOn
    unitDiskTiltDensity_integral_eq_one
  have ht_prob := isProbabilityMeasure_withDensity_ofReal
    (MeasureTheory.volume.restrict (Set.Ioo unitDiskDomain.a unitDiskDomain.b))
    intervalTiltDensity_ae_nonneg intervalTiltDensity_integrableOn
    intervalTiltDensity_integral_eq_one
  obtain ⟨Ω₀, instMS, ℙ, P, t, hP_law, ht_law, hindep⟩ :=
    exists_independent_kansa_samples
      (μP := (MeasureTheory.volume.restrict unitDiskDomain.Ω).withDensity
        (fun x ↦ ENNReal.ofReal (unitDiskTiltDensity x)))
      (μt := (MeasureTheory.volume.restrict
        (Set.Ioo unitDiskDomain.a unitDiskDomain.b)).withDensity
        (fun s ↦ ENNReal.ofReal (intervalTiltDensity s)))
  refine ⟨Ω₀, instMS, ℙ, P, t,
    unitDiskTiltDensity_ae_nonneg, unitDiskTiltDensity_integrableOn,
    unitDiskTiltDensity_integral_eq_one,
    intervalTiltDensity_ae_nonneg, intervalTiltDensity_integrableOn,
    intervalTiltDensity_integral_eq_one,
    hP_law, ht_law, hindep, ?_, ?_⟩
  · exact kansaMatrix_ae_isUnit_of_density unitDiskDomain (by norm_num) (by norm_num)
      unitDiskTiltDensity_ae_nonneg unitDiskTiltDensity_integrableOn
      unitDiskTiltDensity_integral_eq_one
      intervalTiltDensity_ae_nonneg intervalTiltDensity_integrableOn
      intervalTiltDensity_integral_eq_one
      hP_law ht_law hindep
  · exact kansaCollocation_ae_existsUnique_of_density unitDiskDomain (by norm_num) (by norm_num)
      unitDiskTiltDensity_ae_nonneg unitDiskTiltDensity_integrableOn
      unitDiskTiltDensity_integral_eq_one
      intervalTiltDensity_ae_nonneg intervalTiltDensity_integrableOn
      intervalTiltDensity_integral_eq_one
      hP_law ht_law hindep

end Papers.arxiv_2403_06646

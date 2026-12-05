module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.DomainCalculus
public import Papers.arxiv_2404_01586.StoichiometryMobility

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Reactive-Diffusive Wasserstein Distances for Scalar Equations and Multi-Species Systems

This module formalizes scalar and multi-species reactive-diffusive Wasserstein distances and
dissipative reaction-diffusion PDEs on Euclidean boxes with homogeneous Neumann boundary
conditions and on closed smooth boundaryless Riemannian manifolds, under standard Lean axioms.

## Main declarations

* `IsScalarDissipativeSolBox`, `scalar_energy_dissipation_box`, `IsScalarDissipativeSolManifold`,
  `scalar_energy_dissipation_manifold`, `IsSystemDissipativeSolBox`,
  `system_total_mass_conservation_box`, `system_energy_dissipation_box`,
  `IsSystemDissipativeSolManifold`, `system_energy_dissipation_manifold`.
* `IsScalarVelRateCurveBox`, `IsScalarFluxSourceCurveBox`, `scalarVelRateDistSqBox`,
  `scalarReactiveDistBox`, `scalarFluxSourceDistSqBox`,
  `scalarFluxSourceDistSqBox_eq_scalarVelRateDistSqBox`, `IsSystemFluxSourceCurveBox`,
  `systemFluxSourceDistSqBox`, `systemFluxSourceDistSqBox_one_eq_scalarFluxSourceDistSqBox`.
* `classicalWasserstein2DistSqBox`, `wassersteinFisherRaoDistSqBox`,
  `unnormalizedWassersteinDistSqBox`, `classicalWasserstein2_source_eq_zero`,
  `classicalWasserstein2_mass_conservation`, `system_fluxSource_mass_conservation_box`,
  `systemFluxSourceDistSqBox_symm`, `scalarFluxSourceDistSqBox_symm`,
  `convex_isSystemFluxSourceCurveBox`, `convexOn_systemRealFluxSourceActionBox`,
  `convexOn_scalarRealFluxSourceActionBox`, `unitCube3D_twoSpecies_onsager_witness`.

## Source correspondence

* `arXiv:2404.01586v1`, Sec. 2.1.1, eqs. `(2.1)`–`(2.7)`, Def. 2.1, Rem. 2.1: scalar PDEs,
  dissipation, velocity-rate/flux-source distances, special cases, symmetry, and convexity.
* `arXiv:2404.01586v1`, Sec. 2.1.2, eqs. `(2.8)`–`(2.10b)`, Def. 2.2: multi-species PDEs, mass
  conservation, dissipation, system distance, scalar specialization, and 3D unit-cube witness.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

private theorem integrable_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]; change Integrable (f a + fun x ↦ ∑ i ∈ s, f i x) μ
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem setLIntegral_timeRev {d : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b, f (T - p.1, p.2)) =
      ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b, f p := by
  let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) :=
    ((MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft T)).prodCongr (.refl _)
  have he (p : ℝ × EuclideanSpace ℝ (Fin d)) : e p = (T - p.1, p.2) := by
    rcases p with ⟨t, x⟩; change (T + -t, x) = (T - t, x); rw [sub_eq_add_neg]
  have hmp : MeasurePreserving e volume volume := by
    have h1 := ((measurePreserving_add_left (volume : Measure ℝ) T).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hfun : (e : ℝ × EuclideanSpace ℝ (Fin d) → _) =
        Prod.map ((fun x : ℝ ↦ T + x) ∘ Neg.neg) id := by
      funext ⟨t, x⟩; rw [he]; simp [sub_eq_add_neg]
    rw [Measure.volume_eq_prod, hfun]; exact h1
  have hpre : e ⁻¹' (Set.Icc 0 T ×ˢ boxDomain a b) = Set.Icc 0 T ×ˢ boxDomain a b := by
    ext ⟨t, x⟩; simp only [Set.mem_preimage, he, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨by linarith, by linarith⟩, hx⟩,
      fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨by linarith, by linarith⟩, hx⟩⟩
  simp_rw [show ∀ p, f (T - p.1, p.2) = f (e p) from fun p ↦ by rw [he]]
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding f, hpre]

private theorem spacetimeBoxIntegral_congr {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, f t x = g t x) :
    spacetimeBoxIntegral T a b f = spacetimeBoxIntegral T a b g := by
  rw [spacetimeBoxIntegral_def, spacetimeBoxIntegral_def]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ h t ht x hx

private theorem spacetimeBoxIntegral_mono {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hg : IntegrableOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hle : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, f t x ≤ g t x) :
    spacetimeBoxIntegral T a b f ≤ spacetimeBoxIntegral T a b g := by
  have hnn := spacetimeBoxIntegral_nonneg (T := T) (a := a) (b := b)
    (f := fun t x ↦ g t x - f t x) fun t ht x hx ↦ sub_nonneg.mpr (hle t ht x hx)
  rw [spacetimeBoxIntegral_sub hg hf] at hnn; linarith

private theorem hasDerivAt_uncurry_fst {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ f τ x) (deriv (fun τ ↦ f τ x) t) t :=
  ((hf.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
    one_ne_zero t).hasDerivAt

/-! ### 1. Scalar and multi-species dissipative reaction-diffusion PDEs -/

section BoxPDE
variable {d N R : ℕ}

/-- Classical solution predicate for the scalar dissipative reaction-diffusion PDE on a box. -/
def IsScalarDissipativeSolBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (δE ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b) ∧
    (∀ x ∈ boxDomain a b, deriv (fun s ↦ ρ s x) t =
      euclidDiv (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y) x - V₂ (ρ t x) * δE t x) ∧
    IsHomogeneousNeumannBox a b (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y)
theorem isScalarDissipativeSolBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ δE ρ) :
    IsScalarDissipativeSolBox T a b V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      ρ t ∈ densityCone (boxDomain a b) ∧ (∀ x ∈ boxDomain a b, deriv (fun s ↦ ρ s x) t =
        euclidDiv (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y) x - V₂ (ρ t x) * δE t x) ∧
      IsHomogeneousNeumannBox a b (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y) := by rfl
@[simp, grind =] theorem isScalarDissipativeSolBox_iff {T : ℝ} {a b : Fin d → ℝ} {V₁ V₂ δE ρ} :
    IsScalarDissipativeSolBox T a b V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      ρ t ∈ densityCone (boxDomain a b) ∧ (∀ x ∈ boxDomain a b, deriv (fun s ↦ ρ s x) t =
        euclidDiv (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y) x - V₂ (ρ t x) * δE t x) ∧
      IsHomogeneousNeumannBox a b (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y) := by rfl

/-- Classical solution predicate for the `N`-species reaction-diffusion system on a box. -/
def IsSystemDissipativeSolBox (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (δE ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, (∀ i, ρ i t ∈ densityCone (boxDomain a b)) ∧
    (∀ i, ∀ x ∈ boxDomain a b, deriv (fun s ↦ ρ i s x) t =
      euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) x -
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x) ∧
    ∀ i, IsHomogeneousNeumannBox a b (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y)
theorem isSystemDissipativeSolBox_def (T : ℝ) (a b : Fin d → ℝ)
    (Γ : Matrix (Fin N) (Fin R) ℝ) (V₁ V₂ δE ρ) :
    IsSystemDissipativeSolBox T a b Γ V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      (∀ i, ρ i t ∈ densityCone (boxDomain a b)) ∧ (∀ i, ∀ x ∈ boxDomain a b,
        deriv (fun s ↦ ρ i s x) t = euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x) ∧
      ∀ i, IsHomogeneousNeumannBox a b (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) := by rfl
@[simp, grind =] theorem isSystemDissipativeSolBox_iff {T : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂ δE ρ} :
    IsSystemDissipativeSolBox T a b Γ V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      (∀ i, ρ i t ∈ densityCone (boxDomain a b)) ∧ (∀ i, ∀ x ∈ boxDomain a b,
        deriv (fun s ↦ ρ i s x) t = euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x) ∧
      ∀ i, IsHomogeneousNeumannBox a b (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) := by rfl

/-- Total mass conservation `d/dt ∫_Ω ∑_i ρ_i dx = 0` under `IsMassConservingStoich Γ`. -/
theorem system_total_mass_conservation_box {T t : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂ δE ρ} (hab : ∀ j, a j ≤ b j)
    (hΓ : IsMassConservingStoich Γ) (hsol : IsSystemDissipativeSolBox T a b Γ V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hflux : ∀ i, ContDiff ℝ 1 (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y)) :
    deriv (fun s ↦ ∫ x in boxDomain a b, ∑ i : Fin N, ρ i s x) t = 0 := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxDomain hab]; exact ENNReal.ofReal_lt_top⟩
  let Ft : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    ∑ i : Fin N, fderiv ℝ (Function.uncurry (ρ i)) (s, x) (1, 0)
  have hFt_c : Continuous (Function.uncurry Ft) := continuous_finsetSum Finset.univ fun i _ ↦
    ((hρ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_boxDomain a b))
    |>.exists_bound_of_continuousOn hFt_c.continuousOn
  have hF_c (s : ℝ) : Continuous (fun x ↦ ∑ i : Fin N, ρ i s x) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (hρ i).continuous.comp (continuous_const.prodMk continuous_id)
  have hhd (i : Fin N) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      HasDerivAt (fun τ ↦ ρ i τ x) (fderiv ℝ (Function.uncurry (ρ i)) (s, x) (1, 0)) s := by
    have hp : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact (((hρ i).differentiable one_ne_zero (s, x)).hasFDerivAt).comp_hasDerivAt s hp
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ ↦ M)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun s ↦ (hF_c s).aestronglyMeasurable)
    ((hF_c t).continuousOn.integrableOn_compact (isCompact_boxDomain a b))
    (hFt_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_boxDomain a b)).mpr <|
      Filter.Eventually.of_forall fun x hx s hs ↦ hM (s, x) ⟨hs, hx⟩) (integrable_const M)
    ((ae_restrict_iff' (measurableSet_boxDomain a b)).mpr <| Filter.Eventually.of_forall
      fun x _ s _ ↦ (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hhd i s x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by simp))
  rw [hdom.2.deriv]; rcases hsol t ht with ⟨_, hpde, hbc⟩
  have hcongr : EqOn (Ft t)
      (fun x ↦ ∑ i : Fin N, euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y) x)
      (boxDomain a b) := fun x hx ↦ by
    dsimp only [Ft]
    simp_rw [fun i ↦ (hhd i t x).deriv.symm, hpde _ x hx, Finset.sum_sub_distrib]
    have hmul := sum_mulVec_eq_zero_of_isMassConservingStoich hΓ
      (fun p ↦ V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin N, Γ j p * δE j t x)
    rw [(Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring).trans hmul,
      sub_zero]
  rw [setIntegral_congr_fun (measurableSet_boxDomain a b) hcongr,
    integral_sum_aux Finset.univ fun i _ ↦ (continuous_euclidDiv (hflux i)).continuousOn
      |>.integrableOn_compact (isCompact_boxDomain a b)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_euclidDiv_eq_zero_of_contDiff_of_neumann hab (hflux i) (hbc i)

/-- Energy dissipation identity for the `N`-species reaction-diffusion system on a box. -/
theorem system_energy_dissipation_box {T t : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂ δE ρ} {E : ℝ → ℝ}
    (hab : ∀ j, a j ≤ b j) (hsol : IsSystemDissipativeSolBox T a b Γ V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ∀ i, ContDiff ℝ 1 (δE i t))
    (hflux : ∀ i, ContDiff ℝ 1 (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) {r | ∀ i, 0 ≤ r i})
    (hE : HasDerivAt E
      (∫ x in boxDomain a b, ∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t) t) :
    deriv E t = -∫ x in boxDomain a b,
      ((∑ i : Fin N, ‖euclidGrad (δE i t) x‖ ^ 2 * V₁ i (ρ i t x)) +
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * (∑ j : Fin N, Γ j p * δE j t x) ^ 2) := by
  rcases hsol t ht with ⟨hcone, hpde, hbc⟩
  have hK := isCompact_boxDomain a b
  have hρc : ContinuousOn (fun x (k : Fin N) ↦ ρ k t x) (boxDomain a b) :=
    continuousOn_pi.mpr fun k ↦ (mem_densityCone_iff.mp (hcone k)).1
  have hρn : Set.MapsTo (fun x (k : Fin N) ↦ ρ k t x) (boxDomain a b) {r | ∀ i, 0 ≤ r i} :=
    fun x hx k ↦ (mem_densityCone_iff.mp (hcone k)).2 x hx
  let m := fun i y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y
  have hcongr : EqOn (fun x ↦ ∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t)
      (fun x ↦ (∑ i : Fin N, δE i t x * euclidDiv (m i) x) -
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * (∑ j : Fin N, Γ j p * δE j t x) ^ 2)
      (boxDomain a b) := fun x hx ↦ by
    dsimp only; simp_rw [hpde _ x hx, mul_sub, Finset.sum_sub_distrib]
    rw [stoich_reaction_dissipation_eq_sum_sq Γ (fun p ↦ V₂ p (fun k ↦ ρ k t x)) fun i ↦ δE i t x]
  have hi_div (i : Fin N) : IntegrableOn (fun x ↦ δE i t x * euclidDiv (m i) x) (boxDomain a b) :=
    ((hδE i).continuous.mul (continuous_euclidDiv (hflux i))).continuousOn.integrableOn_compact hK
  have hi_reac : IntegrableOn (fun x ↦ ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) *
      (∑ j : Fin N, Γ j p * δE j t x) ^ 2) (boxDomain a b) :=
    integrable_sum_aux Finset.univ fun p _ ↦ (((hV₂ p).comp hρc hρn).mul
      ((continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (hδE j).continuous).pow 2).continuousOn).integrableOn_compact hK
  have hpt_g (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
      ⟪m i x, euclidGrad (δE i t) x⟫_ℝ = ‖euclidGrad (δE i t) x‖ ^ 2 * V₁ i (ρ i t x) := by
    dsimp only [m]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_comm]
  have hi_grad (i : Fin N) :
      IntegrableOn (fun x ↦ ‖euclidGrad (δE i t) x‖ ^ 2 * V₁ i (ρ i t x)) (boxDomain a b) :=
    (funext fun x ↦ (hpt_g i x).symm) ▸ (Continuous.inner (𝕜 := ℝ) (hflux i).continuous
      (continuous_euclidGrad (hδE i))).continuousOn.integrableOn_compact hK
  have hsum_ibp : (∫ x in boxDomain a b, ∑ i : Fin N, δE i t x * euclidDiv (m i) x) =
      -∫ x in boxDomain a b, ∑ i : Fin N, ‖euclidGrad (δE i t) x‖ ^ 2 * V₁ i (ρ i t x) := by
    rw [integral_sum_aux Finset.univ fun i _ ↦ hi_div i,
      integral_sum_aux Finset.univ fun i _ ↦ hi_grad i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_euclidDiv_eq_neg_integral_inner_euclidGrad hab (hδE i) (hflux i) (hbc i)]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall (hpt_g i))
  rw [hE.deriv, setIntegral_congr_fun (measurableSet_boxDomain a b) hcongr,
    integral_sub (integrable_sum_aux Finset.univ fun i _ ↦ hi_div i) hi_reac, hsum_ibp,
    ← neg_add', ← integral_add (integrable_sum_aux Finset.univ fun i _ ↦ hi_grad i) hi_reac]

/-- Energy dissipation inequality `deriv E t ≤ 0` for the multi-species system on a box. -/
theorem system_energy_dissipation_box_nonpos {T t : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂ δE ρ} {E : ℝ → ℝ}
    (hab : ∀ j, a j ≤ b j) (hsol : IsSystemDissipativeSolBox T a b Γ V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ∀ i, ContDiff ℝ 1 (δE i t))
    (hflux : ∀ i, ContDiff ℝ 1 (fun y ↦ V₁ i (ρ i t y) • euclidGrad (δE i t) y))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) {r | ∀ i, 0 ≤ r i})
    (hV₁_nn : ∀ i r, 0 ≤ r → 0 ≤ V₁ i r) (hV₂_nn : ∀ p r, (∀ i, 0 ≤ r i) → 0 ≤ V₂ p r)
    (hE : HasDerivAt E
      (∫ x in boxDomain a b, ∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t) t) :
    deriv E t ≤ 0 := by
  rw [system_energy_dissipation_box hab hsol ht hδE hflux hV₂ hE, neg_nonpos]
  have hc := (hsol t ht).1
  exact setIntegral_nonneg (measurableSet_boxDomain a b) fun x hx ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (hV₁_nn i _ ((mem_densityCone_iff.mp (hc i)).2 x hx)))
    (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hV₂_nn p _ fun k ↦ (mem_densityCone_iff.mp (hc k)).2 x hx) (sq_nonneg _))

/-- Energy dissipation identity for a scalar reaction-diffusion solution on a box. -/
theorem scalar_energy_dissipation_box {T t : ℝ} {a b : Fin d → ℝ} {V₁ V₂ δE ρ} {E : ℝ → ℝ}
    (hab : ∀ j, a j ≤ b j) (hsol : IsScalarDissipativeSolBox T a b V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ContDiff ℝ 1 (δE t))
    (hflux : ContDiff ℝ 1 (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y))
    (hV₂ : ContinuousOn V₂ (Set.Ici 0))
    (hE : HasDerivAt E (∫ x in boxDomain a b, δE t x * deriv (fun s ↦ ρ s x) t) t) :
    deriv E t = -∫ x in boxDomain a b,
      (‖euclidGrad (δE t) x‖ ^ 2 * V₁ (ρ t x) + (δE t x) ^ 2 * V₂ (ρ t x)) := by
  have hsys : IsSystemDissipativeSolBox T a b (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ V₁) (fun _ r ↦ V₂ (r 0)) (fun _ ↦ δE) (fun _ ↦ ρ) := fun s hs ↦
    ⟨fun _ ↦ (hsol s hs).1, fun _ x hx ↦ by simpa [mul_assoc] using (hsol s hs).2.1 x hx,
      fun _ ↦ (hsol s hs).2.2⟩
  simpa only [Fin.sum_univ_one, Matrix.of_apply, one_mul, mul_comm (V₂ _)] using
    system_energy_dissipation_box hab hsys ht (fun _ ↦ hδE) (fun _ ↦ hflux)
      (fun _ ↦ hV₂.comp (continuous_apply 0).continuousOn fun r hr ↦ hr 0) (by simpa using hE)

/-- Energy dissipation inequality `deriv E t ≤ 0` on a box when `V₁(ρ), V₂(ρ) ≥ 0`. -/
theorem scalar_energy_dissipation_box_nonpos {T t : ℝ} {a b : Fin d → ℝ} {V₁ V₂ δE ρ} {E : ℝ → ℝ}
    (hab : ∀ j, a j ≤ b j) (hsol : IsScalarDissipativeSolBox T a b V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ContDiff ℝ 1 (δE t))
    (hflux : ContDiff ℝ 1 (fun y ↦ V₁ (ρ t y) • euclidGrad (δE t) y))
    (hV₂ : ContinuousOn V₂ (Set.Ici 0))
    (hV_nn : ∀ x ∈ boxDomain a b, 0 ≤ V₁ (ρ t x) ∧ 0 ≤ V₂ (ρ t x))
    (hE : HasDerivAt E (∫ x in boxDomain a b, δE t x * deriv (fun s ↦ ρ s x) t) t) :
    deriv E t ≤ 0 := by
  rw [scalar_energy_dissipation_box hab hsol ht hδE hflux hV₂ hE, neg_nonpos]
  exact setIntegral_nonneg (measurableSet_boxDomain a b) fun x hx ↦
    add_nonneg (mul_nonneg (sq_nonneg _) (hV_nn x hx).1) (mul_nonneg (sq_nonneg _) (hV_nn x hx).2)

end BoxPDE

section ManifoldPDE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {N R : ℕ}

/-- Classical solution predicate for the scalar reaction-diffusion PDE on closed manifold `M`. -/
def IsScalarDissipativeSolManifold (T : ℝ) (V₁ V₂ : ℝ → ℝ) (δE ρ : ℝ → M → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (Set.univ : Set M) ∧ ∀ x : M, deriv (fun s ↦ ρ s x) t =
    TauCeti.Manifold.divergence I
      (fun y ↦ V₁ (ρ t y) • TauCeti.Manifold.mgradient I (δE t) y) x - V₂ (ρ t x) * δE t x

/-- Classical solution predicate for the `N`-species reaction-diffusion system on closed `M`. -/
def IsSystemDissipativeSolManifold (T : ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ) (δE ρ : Fin N → ℝ → M → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, (∀ i, ρ i t ∈ densityCone (Set.univ : Set M)) ∧
    ∀ i (x : M), deriv (fun s ↦ ρ i s x) t = TauCeti.Manifold.divergence I
      (fun y ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y) x -
      ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x

variable {I}
theorem isScalarDissipativeSolManifold_def (T : ℝ) (V₁ V₂ : ℝ → ℝ) (δE ρ : ℝ → M → ℝ) :
    IsScalarDissipativeSolManifold I T V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      ρ t ∈ densityCone (Set.univ : Set M) ∧ ∀ x : M, deriv (fun s ↦ ρ s x) t =
        TauCeti.Manifold.divergence I
          (fun y ↦ V₁ (ρ t y) • TauCeti.Manifold.mgradient I (δE t) y) x -
          V₂ (ρ t x) * δE t x := by rfl
@[simp, grind =] theorem isScalarDissipativeSolManifold_iff {T : ℝ} {V₁ V₂ : ℝ → ℝ}
    {δE ρ : ℝ → M → ℝ} : IsScalarDissipativeSolManifold I T V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      ρ t ∈ densityCone (Set.univ : Set M) ∧ ∀ x : M, deriv (fun s ↦ ρ s x) t =
        TauCeti.Manifold.divergence I
          (fun y ↦ V₁ (ρ t y) • TauCeti.Manifold.mgradient I (δE t) y) x -
          V₂ (ρ t x) * δE t x := by rfl

theorem isSystemDissipativeSolManifold_def (T : ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ V₂) (δE ρ : Fin N → ℝ → M → ℝ) :
    IsSystemDissipativeSolManifold I T Γ V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      (∀ i, ρ i t ∈ densityCone (Set.univ : Set M)) ∧ ∀ i (x : M), deriv (fun s ↦ ρ i s x) t =
        TauCeti.Manifold.divergence I
          (fun y ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x := by rfl
@[simp, grind =] theorem isSystemDissipativeSolManifold_iff {T : ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂} {δE ρ : Fin N → ℝ → M → ℝ} :
    IsSystemDissipativeSolManifold I T Γ V₁ V₂ δE ρ ↔ ∀ t ∈ Set.Icc 0 T,
      (∀ i, ρ i t ∈ densityCone (Set.univ : Set M)) ∧ ∀ i (x : M), deriv (fun s ↦ ρ i s x) t =
        TauCeti.Manifold.divergence I
          (fun y ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin N, Γ j p * δE j t x := by rfl

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem continuous_manifold_inner_mgradient {φ : M → ℝ} {m : (x : M) → TangentSpace I x}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hm : ContMDiff I I.tangent 1 (T% m)) :
    Continuous (fun x ↦ ⟪m x, TauCeti.Manifold.mgradient I φ x⟫_ℝ) := by
  let p2 : ℝ × M → M := Prod.snd
  have hp2 : ContMDiff (𝓘(ℝ).prod I) I 1 p2 := contMDiff_snd
  have hmv := (hφ.comp hp2).contMDiffOn.contMDiffOn_mvfderiv_snd_apply
    isOpen_univ ((hm.comp hp2).of_le zero_le_one).contMDiffOn (m := 0) (by norm_num)
  exact ((contMDiffOn_univ.mp hmv).continuous.comp
    (continuous_const (y := (0 : ℝ)).prodMk continuous_id)).congr fun x ↦
    (TauCeti.Manifold.inner_mgradient_right (m x)).symm

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Energy dissipation identity for the `N`-species reaction-diffusion system on closed `M`. -/
theorem system_energy_dissipation_manifold {T t : ℝ} {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂}
    {δE ρ : Fin N → ℝ → M → ℝ} {Er : ℝ → ℝ}
    (hsol : IsSystemDissipativeSolManifold I T Γ V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ∀ i, ContMDiff I 𝓘(ℝ) 1 (δE i t))
    (hflux : ∀ i, ContMDiff I I.tangent 1
      (T% (fun y : M ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y)))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) {r | ∀ i, 0 ≤ r i})
    (hEr : HasDerivAt Er (∫ x, (∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t)
      ∂TauCeti.riemannianVolume I M) t) :
    deriv Er t = -∫ x,
      ((∑ i : Fin N, ‖TauCeti.Manifold.mgradient I (δE i t) x‖ ^ 2 * V₁ i (ρ i t x)) +
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * (∑ j : Fin N, Γ j p * δE j t x) ^ 2)
      ∂TauCeti.riemannianVolume I M := by
  rcases hsol t ht with ⟨hcone, hpde⟩
  have hρc : ContinuousOn (fun x (k : Fin N) ↦ ρ k t x) Set.univ :=
    continuousOn_pi.mpr fun k ↦ (mem_densityCone_iff.mp (hcone k)).1
  have hρn : Set.MapsTo (fun x (k : Fin N) ↦ ρ k t x) Set.univ {r | ∀ i, 0 ≤ r i} :=
    fun x hx k ↦ (mem_densityCone_iff.mp (hcone k)).2 x hx
  let m : Fin N → (y : M) → TangentSpace I y :=
    fun i y ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y
  have hi_div (i : Fin N) : Integrable (fun x ↦ δE i t x * TauCeti.Manifold.divergence I (m i) x)
      (TauCeti.riemannianVolume I M) :=
    ((hδE i).continuous.mul (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (by rw [zero_add]; exact hflux i)).continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi_reac : Integrable (fun x ↦ ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) *
      (∑ j : Fin N, Γ j p * δE j t x) ^ 2) (TauCeti.riemannianVolume I M) :=
    integrable_sum_aux Finset.univ fun p _ ↦ ((continuousOn_univ.mp ((hV₂ p).comp hρc hρn)).mul
      ((continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (hδE j).continuous).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpt_g (i : Fin N) (x : M) : ⟪m i x, TauCeti.Manifold.mgradient I (δE i t) x⟫_ℝ =
      ‖TauCeti.Manifold.mgradient I (δE i t) x‖ ^ 2 * V₁ i (ρ i t x) := by
    dsimp only [m]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_comm]
  have hi_grad (i : Fin N) : Integrable
      (fun x ↦ ‖TauCeti.Manifold.mgradient I (δE i t) x‖ ^ 2 * V₁ i (ρ i t x))
      (TauCeti.riemannianVolume I M) :=
    (funext fun x ↦ (hpt_g i x).symm) ▸ (continuous_manifold_inner_mgradient (hδE i) (hflux i))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpt : (fun x ↦ ∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t) =
      fun x ↦ (∑ i : Fin N, δE i t x * TauCeti.Manifold.divergence I (m i) x) -
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * (∑ j : Fin N, Γ j p * δE j t x) ^ 2 := by
    ext x; simp_rw [hpde _ x, mul_sub, Finset.sum_sub_distrib]
    rw [stoich_reaction_dissipation_eq_sum_sq Γ (fun p ↦ V₂ p (fun k ↦ ρ k t x)) fun i ↦ δE i t x]
  have hsum_ibp : (∫ x, (∑ i : Fin N, δE i t x * TauCeti.Manifold.divergence I (m i) x)
      ∂TauCeti.riemannianVolume I M) =
      -∫ x, (∑ i : Fin N, ‖TauCeti.Manifold.mgradient I (δE i t) x‖ ^ 2 * V₁ i (ρ i t x))
        ∂TauCeti.riemannianVolume I M := by
    rw [integral_sum_aux Finset.univ fun i _ ↦ hi_div i,
      integral_sum_aux Finset.univ fun i _ ↦ hi_grad i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [manifold_integral_mul_divergence_eq_neg_integral_inner_mgradient (hδE i) (hflux i)]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall (hpt_g i))
  rw [hEr.deriv, hpt, integral_sub (integrable_sum_aux Finset.univ fun i _ ↦ hi_div i) hi_reac,
    hsum_ibp, ← neg_add',
    ← integral_add (integrable_sum_aux Finset.univ fun i _ ↦ hi_grad i) hi_reac]

/-- Energy dissipation inequality `deriv Er t ≤ 0` for the multi-species system on closed `M`. -/
theorem system_energy_dissipation_manifold_nonpos {T t : ℝ} {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂}
    {δE ρ : Fin N → ℝ → M → ℝ} {Er : ℝ → ℝ}
    (hsol : IsSystemDissipativeSolManifold I T Γ V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ∀ i, ContMDiff I 𝓘(ℝ) 1 (δE i t))
    (hflux : ∀ i, ContMDiff I I.tangent 1
      (T% (fun y : M ↦ V₁ i (ρ i t y) • TauCeti.Manifold.mgradient I (δE i t) y)))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) {r | ∀ i, 0 ≤ r i})
    (hV₁_nn : ∀ i r, 0 ≤ r → 0 ≤ V₁ i r) (hV₂_nn : ∀ p r, (∀ i, 0 ≤ r i) → 0 ≤ V₂ p r)
    (hEr : HasDerivAt Er (∫ x, (∑ i : Fin N, δE i t x * deriv (fun s ↦ ρ i s x) t)
      ∂TauCeti.riemannianVolume I M) t) : deriv Er t ≤ 0 := by
  rw [system_energy_dissipation_manifold hsol ht hδE hflux hV₂ hEr, neg_nonpos]
  have hc := (hsol t ht).1
  exact integral_nonneg fun x ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
      (hV₁_nn i _ ((mem_densityCone_iff.mp (hc i)).2 x (Set.mem_univ x))))
    (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hV₂_nn p _ fun k ↦ (mem_densityCone_iff.mp (hc k)).2 x (Set.mem_univ x))
        (sq_nonneg _))

/-- Energy dissipation identity for a scalar reaction-diffusion solution on closed `M`. -/
theorem scalar_energy_dissipation_manifold {T t : ℝ} {V₁ V₂ : ℝ → ℝ}
    {δE ρ : ℝ → M → ℝ} {Er : ℝ → ℝ} (hsol : IsScalarDissipativeSolManifold I T V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ContMDiff I 𝓘(ℝ) 1 (δE t))
    (hflux : ContMDiff I I.tangent 1
      (T% (fun y : M ↦ V₁ (ρ t y) • TauCeti.Manifold.mgradient I (δE t) y)))
    (hV₂ : ContinuousOn V₂ (Set.Ici 0))
    (hEr : HasDerivAt Er
      (∫ x, δE t x * deriv (fun s ↦ ρ s x) t ∂TauCeti.riemannianVolume I M) t) :
    deriv Er t = -∫ x, (‖TauCeti.Manifold.mgradient I (δE t) x‖ ^ 2 * V₁ (ρ t x) +
      (δE t x) ^ 2 * V₂ (ρ t x)) ∂TauCeti.riemannianVolume I M := by
  have hsys : IsSystemDissipativeSolManifold I T (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ V₁) (fun _ r ↦ V₂ (r 0)) (fun _ ↦ δE) (fun _ ↦ ρ) := fun s hs ↦
    ⟨fun _ ↦ (hsol s hs).1, fun _ x ↦ by simpa [mul_assoc] using (hsol s hs).2 x⟩
  simpa only [Fin.sum_univ_one, Matrix.of_apply, one_mul, mul_comm (V₂ _)] using
    system_energy_dissipation_manifold hsys ht (fun _ ↦ hδE) (fun _ ↦ hflux)
      (fun _ ↦ hV₂.comp (continuous_apply 0).continuousOn fun r hr ↦ hr 0) (by simpa using hEr)

/-- Energy dissipation inequality `deriv Er t ≤ 0` on closed `M` when `V₁(ρ), V₂(ρ) ≥ 0`. -/
theorem scalar_energy_dissipation_manifold_nonpos {T t : ℝ} {V₁ V₂ : ℝ → ℝ}
    {δE ρ : ℝ → M → ℝ} {Er : ℝ → ℝ} (hsol : IsScalarDissipativeSolManifold I T V₁ V₂ δE ρ)
    (ht : t ∈ Set.Icc 0 T) (hδE : ContMDiff I 𝓘(ℝ) 1 (δE t))
    (hflux : ContMDiff I I.tangent 1
      (T% (fun y : M ↦ V₁ (ρ t y) • TauCeti.Manifold.mgradient I (δE t) y)))
    (hV₂ : ContinuousOn V₂ (Set.Ici 0)) (hV_nn : ∀ x : M, 0 ≤ V₁ (ρ t x) ∧ 0 ≤ V₂ (ρ t x))
    (hEr : HasDerivAt Er
      (∫ x, δE t x * deriv (fun s ↦ ρ s x) t ∂TauCeti.riemannianVolume I M) t) :
    deriv Er t ≤ 0 := by
  rw [scalar_energy_dissipation_manifold hsol ht hδE hflux hV₂ hEr, neg_nonpos]
  exact integral_nonneg fun x ↦
    add_nonneg (mul_nonneg (sq_nonneg _) (hV_nn x).1) (mul_nonneg (sq_nonneg _) (hV_nn x).2)

end ManifoldPDE

/-! ### 2. Scalar and multi-species reactive-diffusive Wasserstein distances -/

section Distances
variable {d N R : ℕ}

/-- Admissible velocity-rate curve `(ρ, v₁, v₂)` on `[0, T] × boxDomain a b`. -/
def IsScalarVelRateCurveBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry ρ) ∧
    ContDiff ℝ 1 (Function.uncurry fun t x ↦ V₁ (ρ t x) • v₁ t x) ∧
    Continuous (Function.uncurry v₁) ∧ Continuous (Function.uncurry v₂) ∧ Continuous V₁ ∧
    Continuous V₂ ∧ (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
    (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (fun x ↦ V₁ (ρ t x) • v₁ t x)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      deriv (fun s ↦ ρ s x) t + euclidDiv (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x) ∧
    ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x
theorem isScalarVelRateCurveBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂) :
    IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂ ↔ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry fun t x ↦ V₁ (ρ t x) • v₁ t x) ∧
      Continuous (Function.uncurry v₁) ∧ Continuous (Function.uncurry v₂) ∧ Continuous V₁ ∧
      Continuous V₂ ∧ (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
      (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (fun x ↦ V₁ (ρ t x) • v₁ t x)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun s ↦ ρ s x) t + euclidDiv (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x)
      ∧ ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x := by rfl
@[simp, grind =] theorem isScalarVelRateCurveBox_iff {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂} :
    IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂ ↔ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry fun t x ↦ V₁ (ρ t x) • v₁ t x) ∧
      Continuous (Function.uncurry v₁) ∧ Continuous (Function.uncurry v₂) ∧ Continuous V₁ ∧
      Continuous V₂ ∧ (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
      (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (fun x ↦ V₁ (ρ t x) • v₁ t x)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun s ↦ ρ s x) t + euclidDiv (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x)
      ∧ ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x := by rfl

/-- Admissible flux-source curve `(ρ, m, s)` on `[0, T] × boxDomain a b`. -/
def IsScalarFluxSourceCurveBox (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry ρ) ∧ ContDiff ℝ 1 (Function.uncurry m) ∧
    Continuous (Function.uncurry s) ∧ (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
    (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m t)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x = s t x) ∧
    ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x
theorem isScalarFluxSourceCurveBox_def (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁ ρ m s) :
    IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s ↔ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry m) ∧ Continuous (Function.uncurry s) ∧
      (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
      (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x = s t x) ∧
      ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x := by rfl
@[simp, grind =] theorem isScalarFluxSourceCurveBox_iff {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ₁ ρ m s} :
    IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s ↔ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry m) ∧ Continuous (Function.uncurry s) ∧
      (∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b)) ∧
      (∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x = s t x) ∧
      ∀ x ∈ boxDomain a b, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x := by rfl

/-- Extended-nonnegative velocity-rate action functional on `[0, T] × boxDomain a b`. -/
def scalarVelRateActionBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b, (ENNReal.ofReal (‖v₁ p.1 p.2‖ ^ 2 * V₁ (ρ p.1 p.2)) +
    ENNReal.ofReal ((v₂ p.1 p.2) ^ 2 * V₂ (ρ p.1 p.2)))
theorem scalarVelRateActionBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ v₁ v₂) :
    scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂ = ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b,
      (ENNReal.ofReal (‖v₁ p.1 p.2‖ ^ 2 * V₁ (ρ p.1 p.2)) +
        ENNReal.ofReal ((v₂ p.1 p.2) ^ 2 * V₂ (ρ p.1 p.2))) := by rfl
@[simp, grind =] theorem scalarVelRateActionBox_apply (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ v₁ v₂) :
    scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂ = ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b,
      (ENNReal.ofReal (‖v₁ p.1 p.2‖ ^ 2 * V₁ (ρ p.1 p.2)) +
        ENNReal.ofReal ((v₂ p.1 p.2) ^ 2 * V₂ (ρ p.1 p.2))) := by rfl

/-- Extended-nonnegative squared scalar reactive-diffusive distance in velocity-rate form. -/
def scalarVelRateDistSqBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ) (v₁) (v₂) (_ : IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂),
    scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂
theorem scalarVelRateDistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁) :
    scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁ =
      ⨅ (ρ) (v₁) (v₂) (_ : IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂),
        scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂ := by rfl

/-- Real-valued scalar reactive-diffusive Wasserstein distance `Dist_{V₁, V₂}(ρ₀, ρ₁)`. -/
def scalarReactiveDistBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁).toReal
theorem scalarReactiveDistBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁) :
    scalarReactiveDistBox T a b V₁ V₂ ρ₀ ρ₁ =
      Real.sqrt (scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁).toReal := by rfl
@[simp, grind =] theorem scalarReactiveDistBox_apply (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁) :
    scalarReactiveDistBox T a b V₁ V₂ ρ₀ ρ₁ =
      Real.sqrt (scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁).toReal := by rfl

/-- Extended-nonnegative flux-source action functional guarded via `quadOverMobility`. -/
def scalarFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b, (quadOverMobility (‖m p.1 p.2‖ ^ 2) (V₁ (ρ p.1 p.2)) +
    quadOverMobility ((s p.1 p.2) ^ 2) (V₂ (ρ p.1 p.2)))
theorem scalarFluxSourceActionBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ m s) :
    scalarFluxSourceActionBox T a b V₁ V₂ ρ m s = ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b,
      (quadOverMobility (‖m p.1 p.2‖ ^ 2) (V₁ (ρ p.1 p.2)) +
        quadOverMobility ((s p.1 p.2) ^ 2) (V₂ (ρ p.1 p.2))) := by rfl
@[simp, grind =] theorem scalarFluxSourceActionBox_apply (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ m s) :
    scalarFluxSourceActionBox T a b V₁ V₂ ρ m s = ∫⁻ p in Set.Icc 0 T ×ˢ boxDomain a b,
      (quadOverMobility (‖m p.1 p.2‖ ^ 2) (V₁ (ρ p.1 p.2)) +
        quadOverMobility ((s p.1 p.2) ^ 2) (V₂ (ρ p.1 p.2))) := by rfl

/-- Extended-nonnegative squared scalar reactive-diffusive distance in flux-source variables. -/
def scalarFluxSourceDistSqBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ) (m) (s) (_ : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s),
    scalarFluxSourceActionBox T a b V₁ V₂ ρ m s
theorem scalarFluxSourceDistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁) :
    scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₁ =
      ⨅ (ρ) (m) (s) (_ : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s),
        scalarFluxSourceActionBox T a b V₁ V₂ ρ m s := by rfl

private theorem quadOverMobility_smul_sq {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 ≤ c) (u : F) :
    quadOverMobility (‖c • u‖ ^ 2) c = ENNReal.ofReal (‖u‖ ^ 2 * c) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [quadOverMobility_of_pos (sq_nonneg _) hc_pos, norm_smul, Real.norm_of_nonneg hc, mul_pow]
    congr 1; have := hc_pos.ne'; field_simp

/-- Pushing `(ρ, v₁, v₂)` forward via `m = V₁(ρ) v₁`, `s = V₂(ρ) v₂` preserves admissibility. -/
theorem isScalarFluxSourceCurveBox_of_velRate {T : ℝ} {a b : Fin d → ℝ} {V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂}
    (h : IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂) :
    IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ
      (fun t x ↦ V₁ (ρ t x) • v₁ t x) (fun t x ↦ V₂ (ρ t x) * v₂ t x) := by
  rcases h with ⟨hρ, hm, _, hv₂, _, hV₂, hcone, hbc, hpde, hend⟩
  exact ⟨hρ, hm, (hV₂.comp hρ.continuous).mul hv₂, hcone, hbc, hpde, hend⟩

/-- Under `V₁, V₂ ≥ 0` on `[0, ∞)`, `m = V₁(ρ) v₁`, `s = V₂(ρ) v₂` preserves the action. -/
theorem scalarFluxSourceActionBox_of_velRate {T : ℝ} {a b : Fin d → ℝ} {V₁ V₂ ρ v₁ v₂}
    (hcone : ∀ t ∈ Set.Icc 0 T, ρ t ∈ densityCone (boxDomain a b))
    (hV₁ : ∀ r, 0 ≤ r → 0 ≤ V₁ r) (hV₂ : ∀ r, 0 ≤ r → 0 ≤ V₂ r) :
    scalarFluxSourceActionBox T a b V₁ V₂ ρ
      (fun t x ↦ V₁ (ρ t x) • v₁ t x) (fun t x ↦ V₂ (ρ t x) * v₂ t x) =
      scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂ := by
  rw [scalarFluxSourceActionBox_def, scalarVelRateActionBox_def]
  refine setLIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_boxDomain a b))
    fun p hp ↦ ?_
  have hρn := (mem_densityCone_iff.mp (hcone p.1 hp.1)).2 p.2 hp.2
  have h₁ := quadOverMobility_smul_sq (hV₁ _ hρn) (v₁ p.1 p.2)
  have h₂ := quadOverMobility_smul_sq (hV₂ _ hρn) (v₂ p.1 p.2)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h₂; rw [h₁, h₂]

/-- For `V₁, V₂ ≥ 0` on `[0, ∞)`, `scalarFluxSourceDistSqBox ≤ scalarVelRateDistSqBox`. -/
theorem scalarFluxSourceDistSqBox_le_scalarVelRateDistSqBox {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ ρ₀ ρ₁} (hV₁ : ∀ r, 0 ≤ r → 0 ≤ V₁ r) (hV₂ : ∀ r, 0 ≤ r → 0 ≤ V₂ r) :
    scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₁ ≤ scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁ := by
  rw [scalarVelRateDistSqBox_def]
  refine le_iInf fun ρ ↦ le_iInf fun v₁ ↦ le_iInf fun v₂ ↦ le_iInf fun h ↦ ?_
  rw [← scalarFluxSourceActionBox_of_velRate h.2.2.2.2.2.2.1 hV₁ hV₂,
    scalarFluxSourceDistSqBox_def]
  exact iInf_le_of_le ρ <| iInf_le_of_le _ <| iInf_le_of_le _ <|
    iInf_le _ (isScalarFluxSourceCurveBox_of_velRate h)

private theorem continuous_cutoff_div {X : Type*} [TopologicalSpace X] {ψ g : X → ℝ} {U : Set X}
    (hψ : Continuous ψ) (hg : Continuous g) (hsupp : tsupport ψ ⊆ U) (hgU : ∀ p ∈ U, 0 < g p) :
    Continuous (fun p ↦ ψ p / g p) := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hp : p ∈ U
  · exact hψ.continuousAt.div hg.continuousAt (hgU p hp).ne'
  · have hzero : (fun q ↦ ψ q / g q) =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hp (hsupp h)] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_div]; rfl
    exact continuousAt_const.congr hzero.symm

private theorem euclidDiv_congr_nhds {m₁ m₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : m₁ =ᶠ[𝓝 x] m₂) : euclidDiv m₁ x = euclidDiv m₂ x := by
  simp only [euclidDiv_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ m₁ y j) =ᶠ[𝓝 x] (fun y ↦ m₂ y j) := h.mono fun y hy ↦ congrArg (· j) hy
  rw [hj.fderiv_eq]

/-- Every admissible flux-source curve with `V₁(ρ), V₂(ρ) > 0` lifts to a velocity-rate curve. -/
theorem exists_scalarVelRateCurveBox_of_fluxSource {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ : ℝ → ℝ} {ρ₀ ρ₁ ρ m s} (hV₁_cont : Continuous V₁) (hV₂_cont : Continuous V₂)
    (hcurve : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) :
    ∃ v₁ v₂, IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₁ ρ v₁ v₂ ∧
      scalarVelRateActionBox T a b V₁ V₂ ρ v₁ v₂ =
        scalarFluxSourceActionBox T a b V₁ V₂ ρ m s := by
  rcases hcurve with ⟨hρ, hm, hs, hcone, hbc, hpde, hend⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ boxDomain a b
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | 0 < V₁ (ρ p.1 p.2) ∧ 0 < V₂ (ρ p.1 p.2)}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_boxDomain a b)
  have hU : IsOpen U := (isOpen_Ioi.preimage (hV₁_cont.comp hρ.continuous)).inter
    (isOpen_Ioi.preimage (hV₂_cont.comp hρ.continuous))
  obtain ⟨ψ, hψ_d, _, hψ_one, _, hψ_supp⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hU (fun p hp ↦ hpos p.1 hp.1 p.2 hp.2)
  let v₁ := fun t x ↦ (ψ (t, x) / V₁ (ρ t x)) • m t x
  let v₂ := fun t x ↦ (ψ (t, x) / V₂ (ρ t x)) * s t x
  have hm_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      V₁ (ρ t x) • v₁ t x = ψ (t, x) • m t x := by
    by_cases hp : (t, x) ∈ U
    · dsimp only [v₁]; rw [smul_smul, mul_div_cancel₀ _ hp.1.ne']
    · simp [v₁, image_eq_zero_of_notMem_tsupport fun h ↦ hp (hψ_supp h)]
  have hs_eq {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Set.Icc 0 T)
      (hx : x ∈ boxDomain a b) : V₂ (ρ t x) * v₂ t x = s t x := by
    dsimp only [v₂]; rw [(hψ_one (t, x) ⟨ht, hx⟩).self_of_nhds, ← mul_assoc,
      mul_div_cancel₀ _ (hpos t ht x hx).2.ne', one_mul]
  have hm_on {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Set.Icc 0 T)
      (hx : x ∈ boxDomain a b) : V₁ (ρ t x) • v₁ t x = m t x := by
    rw [hm_eq, (hψ_one (t, x) ⟨ht, hx⟩).self_of_nhds, one_smul]
  have hflux_diff : ContDiff ℝ 1 (Function.uncurry fun t x ↦ V₁ (ρ t x) • v₁ t x) := by
    have heq : (Function.uncurry fun t x ↦ V₁ (ρ t x) • v₁ t x) = fun p ↦ ψ p • m p.1 p.2 :=
      funext fun ⟨t, x⟩ ↦ hm_eq t x
    exact heq ▸ (hψ_d.of_le (by simp)).smul hm
  refine ⟨v₁, v₂, ⟨hρ, hflux_diff,
    (continuous_cutoff_div hψ_d.continuous (hV₁_cont.comp hρ.continuous)
      hψ_supp fun p hp ↦ hp.1).smul hm.continuous,
    (continuous_cutoff_div hψ_d.continuous (hV₂_cont.comp hρ.continuous)
      hψ_supp fun p hp ↦ hp.2).mul hs, hV₁_cont, hV₂_cont, hcone,
    fun t ht ↦ isHomogeneousNeumannBox_iff.mpr fun j x hx hf ↦ by
      rw [hm_on ht hx]; exact isHomogeneousNeumannBox_iff.mp (hbc t ht) j x hx hf,
    fun t ht x hx ↦ ?_, hend⟩, ?_⟩
  · have hev : (fun y ↦ V₁ (ρ t y) • v₁ t y) =ᶠ[𝓝 x] m t := by
      filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually
        (hψ_one (t, x) ⟨ht, hx⟩)] with y hy
      rw [hm_eq, hy, one_smul]
    rw [euclidDiv_congr_nhds hev, hs_eq ht hx, hpde t ht x hx]
  · rw [scalarVelRateActionBox_def, scalarFluxSourceActionBox_def]
    refine setLIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_boxDomain a b))
      fun p hp ↦ ?_
    rcases hpos p.1 hp.1 p.2 hp.2 with ⟨h₁_pos, h₂_pos⟩
    have h₁ := quadOverMobility_smul_sq h₁_pos.le (v₁ p.1 p.2)
    have h₂ := quadOverMobility_smul_sq h₂_pos.le (v₂ p.1 p.2)
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h₂
    rw [← h₁, ← h₂, hm_on hp.1 hp.2, hs_eq hp.1 hp.2]

/-- Exact equivalence `scalarFluxSourceDistSqBox = scalarVelRateDistSqBox` for `V₁, V₂ > 0`. -/
theorem scalarFluxSourceDistSqBox_eq_scalarVelRateDistSqBox {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ : ℝ → ℝ} {ρ₀ ρ₁} (hV₁_cont : Continuous V₁) (hV₂_cont : Continuous V₂)
    (hV₁_pos : ∀ r, 0 ≤ r → 0 < V₁ r) (hV₂_pos : ∀ r, 0 ≤ r → 0 < V₂ r) :
    scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₁ = scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₁ := by
  refine le_antisymm (scalarFluxSourceDistSqBox_le_scalarVelRateDistSqBox
    (fun r hr ↦ (hV₁_pos r hr).le) (fun r hr ↦ (hV₂_pos r hr).le)) ?_
  rw [scalarFluxSourceDistSqBox_def]
  refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ le_iInf fun hcurve ↦ ?_
  obtain ⟨v₁, v₂, hvel, hact⟩ := exists_scalarVelRateCurveBox_of_fluxSource hV₁_cont hV₂_cont
    hcurve fun t ht x hx ↦
      have hρn := (mem_densityCone_iff.mp (hcurve.2.2.2.1 t ht)).2 x hx
      ⟨hV₁_pos _ hρn, hV₂_pos _ hρn⟩
  rw [← hact, scalarVelRateDistSqBox_def]
  exact iInf_le_of_le ρ <| iInf_le_of_le v₁ <| iInf_le_of_le v₂ <| iInf_le _ hvel

/-- Admissible `N`-species, `R`-reaction flux-source curve on `[0, T] × boxDomain a b`. -/
def IsSystemFluxSourceCurveBox (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (ρ₀ ρ₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧ (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
    (∀ p, Continuous (Function.uncurry (s p))) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
    ∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x
theorem isSystemFluxSourceCurveBox_def (T : ℝ) (a b : Fin d → ℝ)
    (Γ : Matrix (Fin N) (Fin R) ℝ) (ρ₀ ρ₁ ρ m s) :
    IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ ρ m s ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧ (∀ p, Continuous (Function.uncurry (s p))) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
      ∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x := by rfl
@[simp, grind =] theorem isSystemFluxSourceCurveBox_iff {T : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {ρ₀ ρ₁ ρ m s} :
    IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ ρ m s ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧ (∀ p, Continuous (Function.uncurry (s p))) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
      ∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x := by rfl

/-- Extended-nonnegative multi-species flux-source action functional via `quadOverMobility`. -/
def systemFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Set.Icc 0 T ×ˢ boxDomain a b,
    ((∑ i : Fin N, quadOverMobility (‖m i q.1 q.2‖ ^ 2) (V₁ i (ρ i q.1 q.2))) +
      ∑ p : Fin R, quadOverMobility ((s p q.1 q.2) ^ 2) (V₂ p fun k ↦ ρ k q.1 q.2))
theorem systemFluxSourceActionBox_def (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ) (ρ m s) :
    systemFluxSourceActionBox T a b V₁ V₂ ρ m s = ∫⁻ q in Set.Icc 0 T ×ˢ boxDomain a b,
      ((∑ i : Fin N, quadOverMobility (‖m i q.1 q.2‖ ^ 2) (V₁ i (ρ i q.1 q.2))) +
        ∑ p : Fin R, quadOverMobility ((s p q.1 q.2) ^ 2) (V₂ p fun k ↦ ρ k q.1 q.2)) := by rfl
@[simp, grind =] theorem systemFluxSourceActionBox_apply (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ) (ρ m s) :
    systemFluxSourceActionBox T a b V₁ V₂ ρ m s = ∫⁻ q in Set.Icc 0 T ×ˢ boxDomain a b,
      ((∑ i : Fin N, quadOverMobility (‖m i q.1 q.2‖ ^ 2) (V₁ i (ρ i q.1 q.2))) +
        ∑ p : Fin R, quadOverMobility ((s p q.1 q.2) ^ 2) (V₂ p fun k ↦ ρ k q.1 q.2)) := by rfl

/-- Extended-nonnegative squared multi-species reactive-diffusive Wasserstein distance. -/
def systemFluxSourceDistSqBox (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (ρ₀ ρ₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ) (m) (s) (_ : IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ ρ m s),
    systemFluxSourceActionBox T a b V₁ V₂ ρ m s
theorem systemFluxSourceDistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ V₂ ρ₀ ρ₁) : systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₁ =
      ⨅ (ρ) (m) (s) (_ : IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ ρ m s),
        systemFluxSourceActionBox T a b V₁ V₂ ρ m s := by rfl

/-- Real-valued multi-species reactive-diffusive Wasserstein distance `Dist_{V₁, V₂}(ρ₀, ρ₁)`. -/
def systemReactiveDistBox (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (ρ₀ ρ₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₁).toReal
theorem systemReactiveDistBox_def (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ V₂ ρ₀ ρ₁) : systemReactiveDistBox T a b Γ V₁ V₂ ρ₀ ρ₁ =
      Real.sqrt (systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₁).toReal := by rfl
@[simp, grind =] theorem systemReactiveDistBox_apply (T : ℝ) (a b : Fin d → ℝ)
    (Γ : Matrix (Fin N) (Fin R) ℝ) (V₁ V₂ ρ₀ ρ₁) : systemReactiveDistBox T a b Γ V₁ V₂ ρ₀ ρ₁ =
      Real.sqrt (systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₁).toReal := by rfl

/-- For `N = 1, R = 1, Γ 0 0 = 1`, `systemFluxSourceDistSqBox = scalarFluxSourceDistSqBox`. -/
theorem systemFluxSourceDistSqBox_one_eq_scalarFluxSourceDistSqBox
    (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    systemFluxSourceDistSqBox T a b (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ V₁) (fun _ : Fin 1 ↦ fun r : Fin 1 → ℝ ↦ V₂ (r 0))
        (fun _ : Fin 1 ↦ ρ₀) (fun _ : Fin 1 ↦ ρ₁) =
      scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₁ := by
  refine le_antisymm ?_ ?_
  · rw [scalarFluxSourceDistSqBox_def]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ le_iInf fun h ↦ ?_
    rcases h with ⟨hρ, hm, hs, hcone, hbc, hpde, hend⟩
    have hadm : IsSystemFluxSourceCurveBox T a b (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ ρ₀) (fun _ ↦ ρ₁) (fun _ ↦ ρ) (fun _ ↦ m) (fun _ ↦ s) :=
      ⟨fun _ ↦ hρ, fun _ ↦ hm, fun _ ↦ hs, fun _ ↦ hcone, fun _ ↦ hbc,
        fun _ t ht x hx ↦ by simpa using hpde t ht x hx, fun _ ↦ hend⟩
    rw [systemFluxSourceDistSqBox_def, ← (by simp : systemFluxSourceActionBox T a b
      (fun _ : Fin 1 ↦ V₁) (fun _ : Fin 1 ↦ fun r : Fin 1 → ℝ ↦ V₂ (r 0))
      (fun _ ↦ ρ) (fun _ ↦ m) (fun _ ↦ s) = scalarFluxSourceActionBox T a b V₁ V₂ ρ m s)]
    exact iInf_le_of_le (fun _ ↦ ρ) <| iInf_le_of_le (fun _ ↦ m) <|
      iInf_le_of_le (fun _ ↦ s) <| iInf_le _ hadm
  · rw [systemFluxSourceDistSqBox_def]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ le_iInf fun h ↦ ?_
    rcases h with ⟨hρ, hm, hs, hcone, hbc, hpde, hend⟩; let z : Fin 1 := 0
    have hadm : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ (ρ z) (m z) (s z) :=
      ⟨hρ z, hm z, hs z, hcone z, hbc z, fun t ht x hx ↦ by simpa [z] using hpde z t ht x hx,
        hend z⟩
    rw [scalarFluxSourceDistSqBox_def, ← (by simp [z] : scalarFluxSourceActionBox T a b V₁ V₂
      (ρ z) (m z) (s z) = systemFluxSourceActionBox T a b (fun _ : Fin 1 ↦ V₁)
      (fun _ : Fin 1 ↦ fun r : Fin 1 → ℝ ↦ V₂ (r 0)) ρ m s)]
    exact iInf_le_of_le (ρ z) <| iInf_le_of_le (m z) <| iInf_le_of_le (s z) <| iInf_le _ hadm

end Distances

/-! ### 3. Specializations, mass conservation, metric symmetry, and joint convexity -/

section Properties
variable {d N R : ℕ}

/-- Classical Benamou–Brenier squared Wasserstein-2 distance (`V₁(ρ) = ρ`, `V₂(ρ) = 0`). -/
def classicalWasserstein2DistSqBox (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  scalarFluxSourceDistSqBox T a b id (fun _ ↦ 0) ρ₀ ρ₁
theorem classicalWasserstein2DistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁) :
    classicalWasserstein2DistSqBox T a b ρ₀ ρ₁ =
      scalarFluxSourceDistSqBox T a b id (fun _ ↦ 0) ρ₀ ρ₁ := by rfl
@[simp, grind =] theorem classicalWasserstein2DistSqBox_apply (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁) :
    classicalWasserstein2DistSqBox T a b ρ₀ ρ₁ =
      scalarFluxSourceDistSqBox T a b id (fun _ ↦ 0) ρ₀ ρ₁ := by rfl

/-- Squared Wasserstein–Fisher–Rao unbalanced distance (`V₁(ρ) = ρ`, `V₂(ρ) = ρ`). -/
def wassersteinFisherRaoDistSqBox (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  scalarFluxSourceDistSqBox T a b id id ρ₀ ρ₁
theorem wassersteinFisherRaoDistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁) :
    wassersteinFisherRaoDistSqBox T a b ρ₀ ρ₁ = scalarFluxSourceDistSqBox T a b id id ρ₀ ρ₁ := by
  rfl
@[simp, grind =] theorem wassersteinFisherRaoDistSqBox_apply (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁) :
    wassersteinFisherRaoDistSqBox T a b ρ₀ ρ₁ = scalarFluxSourceDistSqBox T a b id id ρ₀ ρ₁ := by
  rfl

/-- Squared generalized unnormalized Wasserstein distance (`V₁(ρ) = ρ`, `V₂(ρ) = 1`). -/
def unnormalizedWassersteinDistSqBox (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  scalarFluxSourceDistSqBox T a b id (fun _ ↦ 1) ρ₀ ρ₁
theorem unnormalizedWassersteinDistSqBox_def (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ₁) :
    unnormalizedWassersteinDistSqBox T a b ρ₀ ρ₁ =
      scalarFluxSourceDistSqBox T a b id (fun _ ↦ 1) ρ₀ ρ₁ := by rfl
@[simp, grind =] theorem unnormalizedWassersteinDistSqBox_apply (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ ρ₁) : unnormalizedWassersteinDistSqBox T a b ρ₀ ρ₁ =
      scalarFluxSourceDistSqBox T a b id (fun _ ↦ 1) ρ₀ ρ₁ := by rfl

private theorem fluxSource_mass_balance_box {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ₁ ρ m s}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j) (hcurve : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s) :
    (∫ x in boxDomain a b, ρ₁ x) - (∫ x in boxDomain a b, ρ₀ x) =
      spacetimeBoxIntegral T a b s := by
  rcases hcurve with ⟨hρ, hm, _, _, hbc, hpde, hend⟩
  have hibp := spacetimeBoxIntegral_ibp (φ := fun _ _ ↦ (1 : ℝ)) hT hab hρ hm contDiff_const hbc
  have hlhs := spacetimeBoxIntegral_congr (T := T) (a := a) (b := b)
    (f := fun t x ↦ (deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x) * (1 : ℝ)) (g := s)
    fun t ht x hx ↦ by rw [mul_one, hpde t ht x hx]
  have hsT : sliceBoxPairing a b (ρ T) (fun _ ↦ (1 : ℝ)) = ∫ x in boxDomain a b, ρ₁ x := by
    rw [sliceBoxPairing_def]; exact setIntegral_congr_fun (measurableSet_boxDomain a b)
      fun x hx ↦ by rw [mul_one, (hend x hx).2]
  have hs0 : sliceBoxPairing a b (ρ 0) (fun _ ↦ (1 : ℝ)) = ∫ x in boxDomain a b, ρ₀ x := by
    rw [sliceBoxPairing_def]; exact setIntegral_congr_fun (measurableSet_boxDomain a b)
      fun x hx ↦ by rw [mul_one, (hend x hx).1]
  have hz1 : spacetimeBoxIntegral T a b (fun t x ↦ ρ t x * deriv (fun _ ↦ (1 : ℝ)) t) = 0 := by
    simp [spacetimeBoxIntegral_def]
  have hz2 : spacetimeBoxIntegral T a b (fun t x ↦ ⟪m t x, euclidGrad (fun _ ↦ (1 : ℝ)) x⟫_ℝ) =
      0 := by simp [spacetimeBoxIntegral_def]
  linarith

/-- Finite classical Wasserstein-2 action (`V₂ = 0`) on `(0 < T, a < b)` forces `s = 0`. -/
theorem classicalWasserstein2_source_eq_zero {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ₁ ρ m s}
    (hT : 0 < T) (hab : ∀ j, a j < b j) (hcurve : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s)
    (hfin : scalarFluxSourceActionBox T a b id (fun _ ↦ 0) ρ m s ≠ ⊤) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, s t x = 0 := by
  intro t₀ ht₀ x₀ hx₀; by_contra hne
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | s p.1 p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hcurve.2.2.1 continuous_const
  let c : ℝ × EuclideanSpace ℝ (Fin d) :=
    (T / 2, (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (a j + b j) / 2)
  let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun δ ↦ (1 - δ) • (t₀, x₀) + δ • c
  have hγ_c : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_c) 0 (by simpa [U, γ])
  let δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hγδ_U : γ δ ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hγδ_in : γ δ ∈ Set.Ioo 0 T ×ˢ openBoxDomain a b := by
    refine ⟨⟨by dsimp [γ, c]; nlinarith [ht₀.1], by dsimp [γ, c]; nlinarith [ht₀.2]⟩,
      mem_openBoxDomain_iff.mpr fun j ↦ ?_⟩
    have hxj := mem_boxDomain_iff.mp hx₀ j; have hj := hab j
    change (1 - δ) * x₀ j + δ * ((a j + b j) / 2) ∈ Set.Ioo (a j) (b j)
    exact ⟨by nlinarith [hxj.1], by nlinarith [hxj.2]⟩
  let W := U ∩ (Set.Ioo 0 T ×ˢ openBoxDomain a b)
  have hW_o : IsOpen W := hU.inter (isOpen_Ioo.prod (isOpen_openBoxDomain a b))
  have hW_sub : W ⊆ Set.Icc 0 T ×ˢ boxDomain a b := fun p hp ↦
    ⟨Set.Ioo_subset_Icc_self hp.2.1, openBoxDomain_subset_boxDomain a b hp.2.2⟩
  have htop : ⊤ ≤ scalarFluxSourceActionBox T a b id (fun _ ↦ 0) ρ m s := by
    rw [scalarFluxSourceActionBox_def]
    calc (⊤ : ℝ≥0∞) = ⊤ * volume W := (ENNReal.top_mul (hW_o.measure_ne_zero volume
          ⟨γ δ, hγδ_U, hγδ_in⟩)).symm
      _ = ∫⁻ _ in W, ⊤ := (setLIntegral_const W ⊤).symm
      _ ≤ ∫⁻ p in W, (quadOverMobility (‖m p.1 p.2‖ ^ 2) (ρ p.1 p.2) +
            quadOverMobility ((s p.1 p.2) ^ 2) 0) := setLIntegral_mono' hW_o.measurableSet
          fun p hp ↦ by rw [quadOverMobility_zero_right_of_pos (sq_pos_of_ne_zero hp.1), add_top]
      _ ≤ _ := lintegral_mono_set hW_sub
  exact hfin (top_unique htop)

/-- Finite classical Wasserstein-2 action (`V₂ = 0`) conserves total mass `∫_Ω ρ₀ = ∫_Ω ρ₁`. -/
theorem classicalWasserstein2_mass_conservation {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ₁ ρ m s}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j) (hcurve : IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ ρ m s)
    (hfin : scalarFluxSourceActionBox T a b id (fun _ ↦ 0) ρ m s ≠ ⊤) :
    ∫ x in boxDomain a b, ρ₀ x = ∫ x in boxDomain a b, ρ₁ x := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦
      ((hcurve.2.2.2.2.2.2 x hx).1).symm.trans (hcurve.2.2.2.2.2.2 x hx).2
  · by_cases hdeg : ∃ j, a j = b j
    · rcases hdeg with ⟨j₀, hj₀⟩
      have hv0 : volume (boxDomain a b) = 0 := by
        rw [volume_boxDomain hab, Finset.prod_eq_zero (Finset.mem_univ j₀) (by linarith),
          ENNReal.ofReal_zero]
      simp [Measure.restrict_eq_zero.mpr hv0]
    · push Not at hdeg
      have hs0 := classicalWasserstein2_source_eq_zero hT_pos
        (fun j ↦ lt_of_le_of_ne (hab j) (hdeg j)) hcurve hfin
      have hbal := fluxSource_mass_balance_box hT hab hcurve
      have hz : spacetimeBoxIntegral T a b s = 0 := (spacetimeBoxIntegral_congr hs0).trans
        (by simp [spacetimeBoxIntegral_def])
      linarith

/-- Unequal total mass implies `classicalWasserstein2DistSqBox T a b ρ₀ ρ₁ = ⊤`. -/
theorem classicalWasserstein2DistSqBox_eq_top_of_mass_ne {T : ℝ} {a b : Fin d → ℝ}
    {ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j)
    (hne : ∫ x in boxDomain a b, ρ₀ x ≠ ∫ x in boxDomain a b, ρ₁ x) :
    classicalWasserstein2DistSqBox T a b ρ₀ ρ₁ = ⊤ := by
  rw [classicalWasserstein2DistSqBox_def, scalarFluxSourceDistSqBox_def, iInf_eq_top]
  intro ρ; rw [iInf_eq_top]; intro m; rw [iInf_eq_top]; intro s; rw [iInf_eq_top]; intro hcurve
  by_contra hfin; exact hne (classicalWasserstein2_mass_conservation hT hab hcurve hfin)

/-- Under `IsMassConservingStoich Γ`, admissible multi-species curves conserve total mass. -/
theorem system_fluxSource_mass_conservation_box {T : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {ρ₀ ρ₁ ρ m s} (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j)
    (hΓ : IsMassConservingStoich Γ) (hcurve : IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ ρ m s) :
    (∫ x in boxDomain a b, ∑ i : Fin N, ρ₀ i x) = ∫ x in boxDomain a b, ∑ i : Fin N, ρ₁ i x := by
  rcases hcurve with ⟨hρ, hm, hs, hcone, hbc, hpde, hend⟩
  have hbal (i : Fin N) : (∫ x in boxDomain a b, ρ₁ i x) - (∫ x in boxDomain a b, ρ₀ i x) =
      spacetimeBoxIntegral T a b (fun t x ↦ ∑ p : Fin R, Γ i p * s p t x) :=
    fluxSource_mass_balance_box hT hab ⟨hρ i, hm i,
      show Continuous (Function.uncurry fun t x ↦ ∑ p : Fin R, Γ i p * s p t x) from
        continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (hs p),
      hcone i, hbc i, hpde i, hend i⟩
  have hi₀ (i : Fin N) : IntegrableOn (ρ₀ i) (boxDomain a b) :=
    ((hρ i).continuous.comp (continuous_const (y := (0 : ℝ)).prodMk continuous_id)).continuousOn
      |>.integrableOn_compact (isCompact_boxDomain a b)
      |>.congr_fun (fun x hx ↦ (hend i x hx).1) (measurableSet_boxDomain a b)
  have hi₁ (i : Fin N) : IntegrableOn (ρ₁ i) (boxDomain a b) :=
    ((hρ i).continuous.comp (continuous_const (y := T).prodMk continuous_id)).continuousOn
      |>.integrableOn_compact (isCompact_boxDomain a b)
      |>.congr_fun (fun x hx ↦ (hend i x hx).2) (measurableSet_boxDomain a b)
  rw [integral_sum_aux Finset.univ fun i _ ↦ hi₀ i, integral_sum_aux Finset.univ fun i _ ↦ hi₁ i]
  have hdiff : (∑ i : Fin N, ∫ x in boxDomain a b, ρ₁ i x) -
      (∑ i : Fin N, ∫ x in boxDomain a b, ρ₀ i x) = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hbal i]
    have hsum_st : (∑ i : Fin N, spacetimeBoxIntegral T a b
        (fun t x ↦ ∑ p : Fin R, Γ i p * s p t x)) =
        spacetimeBoxIntegral T a b (fun t x ↦ ∑ i : Fin N, ∑ p : Fin R, Γ i p * s p t x) := by
      simp only [spacetimeBoxIntegral_def]
      rw [← integral_sum_aux Finset.univ fun i _ ↦ by
        have his : IntegrableOn (Function.uncurry fun t x ↦ ∑ p : Fin R, Γ i p * s p t x)
            (Set.Icc 0 T ×ˢ boxDomain a b) :=
          (continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (hs p)).continuousOn
            |>.integrableOn_compact (isCompact_Icc.prod (isCompact_boxDomain a b))
        have hp : Integrable (Function.uncurry fun t x ↦ ∑ p : Fin R, Γ i p * s p t x)
            ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact his
        exact hp.integral_prod_left]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ (integral_sum_aux Finset.univ
        fun i _ ↦ (continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul
          ((hs p).comp (continuous_const.prodMk continuous_id))).continuousOn
          |>.integrableOn_compact (isCompact_boxDomain a b)).symm
    have hz := spacetimeBoxIntegral_congr (T := T) (a := a) (b := b)
      (f := fun t x ↦ ∑ i : Fin N, ∑ p : Fin R, Γ i p * s p t x) (g := fun _ _ ↦ 0)
      fun t _ x _ ↦ sum_mulVec_eq_zero_of_isMassConservingStoich hΓ fun p ↦ s p t x
    rw [hsum_st, hz]; simp [spacetimeBoxIntegral_def]
  linarith

/-- Nonnegativity of `scalarReactiveDistBox`. -/
theorem scalarReactiveDistBox_nonneg (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ ρ₀ ρ₁) :
    0 ≤ scalarReactiveDistBox T a b V₁ V₂ ρ₀ ρ₁ := Real.sqrt_nonneg _
/-- Nonnegativity of `systemReactiveDistBox`. -/
theorem systemReactiveDistBox_nonneg (T : ℝ) (a b : Fin d → ℝ)
    (Γ : Matrix (Fin N) (Fin R) ℝ) (V₁ V₂ ρ₀ ρ₁) :
    0 ≤ systemReactiveDistBox T a b Γ V₁ V₂ ρ₀ ρ₁ := Real.sqrt_nonneg _

/-- Zero self-distance for `systemFluxSourceDistSqBox` on `C¹` densities in `densityCone`. -/
theorem systemFluxSourceDistSqBox_self_eq_zero {T : ℝ} {a b : Fin d → ℝ}
    {Γ : Matrix (Fin N) (Fin R) ℝ} {V₁ V₂} {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : ∀ i, ContDiff ℝ 1 (ρ₀ i)) (hcone : ∀ i, ρ₀ i ∈ densityCone (boxDomain a b))
    (hV₁ : ∀ i, ∀ x ∈ boxDomain a b, 0 ≤ V₁ i (ρ₀ i x))
    (hV₂ : ∀ p, ∀ x ∈ boxDomain a b, 0 ≤ V₂ p (fun k ↦ ρ₀ k x)) :
    systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₀ = 0 := by
  refine le_antisymm ?_ bot_le
  let ρc : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun i _ ↦ ρ₀ i
  let m₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
  let s₀ : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
  have hadm : IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₀ ρc m₀ s₀ :=
    ⟨fun i ↦ (hρ₀ i).comp contDiff_snd, fun _ ↦ contDiff_const, fun _ ↦ continuous_const,
      fun i _ _ ↦ hcone i, fun _ _ _ ↦ isHomogeneousNeumannBox_zero a b,
      fun _ _ _ _ _ ↦ by simp [ρc, m₀, s₀], fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have hact : systemFluxSourceActionBox T a b V₁ V₂ ρc m₀ s₀ = 0 := by
    rw [systemFluxSourceActionBox_def]
    refine (setLIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_boxDomain a b))
      (g := fun _ ↦ 0) fun q hq ↦ ?_).trans lintegral_zero
    simp [ρc, m₀, s₀, fun i ↦ quadOverMobility_zero_left (hV₁ i q.2 hq.2),
      fun p ↦ quadOverMobility_zero_left (hV₂ p q.2 hq.2)]
  rw [systemFluxSourceDistSqBox_def, ← hact]
  exact iInf_le_of_le ρc <| iInf_le_of_le m₀ <| iInf_le_of_le s₀ <| iInf_le _ hadm

/-- Zero self-distance for `scalarFluxSourceDistSqBox` on `C¹` `ρ₀ ∈ densityCone`. -/
theorem scalarFluxSourceDistSqBox_self_eq_zero {T : ℝ} {a b : Fin d → ℝ} {V₁ V₂ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ContDiff ℝ 1 ρ₀)
    (hcone : ρ₀ ∈ densityCone (boxDomain a b))
    (hV₁ : ∀ r, 0 ≤ r → 0 ≤ V₁ r) (hV₂ : ∀ r, 0 ≤ r → 0 ≤ V₂ r) :
    scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₀ = 0 := by
  rw [← systemFluxSourceDistSqBox_one_eq_scalarFluxSourceDistSqBox]
  exact systemFluxSourceDistSqBox_self_eq_zero (fun _ ↦ hρ₀) (fun _ ↦ hcone)
    (fun _ x hx ↦ hV₁ _ ((mem_densityCone_iff.mp hcone).2 x hx))
    (fun _ x hx ↦ hV₂ _ ((mem_densityCone_iff.mp hcone).2 x hx))

/-- Zero self-distance for `scalarVelRateDistSqBox` and `scalarReactiveDistBox`. -/
theorem scalarVelRateDistSqBox_self_eq_zero {T : ℝ} {a b : Fin d → ℝ} {V₁ V₂ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ContDiff ℝ 1 ρ₀)
    (hcone : ρ₀ ∈ densityCone (boxDomain a b)) (hV₁_c : Continuous V₁) (hV₂_c : Continuous V₂) :
    scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₀ = 0 ∧
      scalarReactiveDistBox T a b V₁ V₂ ρ₀ ρ₀ = 0 := by
  let ρc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ρ₀
  let v₁₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  let v₂₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  have hadm : IsScalarVelRateCurveBox T a b V₁ V₂ ρ₀ ρ₀ ρc v₁₀ v₂₀ :=
    ⟨hρ₀.comp contDiff_snd, (show (Function.uncurry fun t x ↦ V₁ (ρc t x) • v₁₀ t x) =
        fun _ ↦ 0 by ext ⟨t, x⟩ j; simp [v₁₀]) ▸ contDiff_const,
      continuous_const, continuous_const, hV₁_c, hV₂_c, fun _ _ ↦ hcone, fun _ _ ↦ by simp [v₁₀],
      fun _ _ _ _ ↦ by simp [ρc, v₁₀, v₂₀], fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hsq : scalarVelRateDistSqBox T a b V₁ V₂ ρ₀ ρ₀ = 0 := le_antisymm
    (by rw [scalarVelRateDistSqBox_def, ← (by simp [v₁₀, v₂₀] :
          scalarVelRateActionBox T a b V₁ V₂ ρc v₁₀ v₂₀ = 0)]
        exact iInf_le_of_le ρc <| iInf_le_of_le v₁₀ <| iInf_le_of_le v₂₀ <| iInf_le _ hadm) bot_le
  exact ⟨hsq, by simp [hsq]⟩

/-- Time-reversal symmetry of `systemFluxSourceDistSqBox`. -/
theorem systemFluxSourceDistSqBox_symm (T : ℝ) (a b : Fin d → ℝ) (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (ρ₀ ρ₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₀ ρ₁ =
      systemFluxSourceDistSqBox T a b Γ V₁ V₂ ρ₁ ρ₀ := by
  have hle (u₀ u₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
      systemFluxSourceDistSqBox T a b Γ V₁ V₂ u₁ u₀ ≤
        systemFluxSourceDistSqBox T a b Γ V₁ V₂ u₀ u₁ := by
    rw [systemFluxSourceDistSqBox_def]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ le_iInf fun h ↦ ?_
    rcases h with ⟨hρ, hm, hs, hcone, hbc, hpde, hend⟩
    have hmap : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (T - p.1, p.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hadm : IsSystemFluxSourceCurveBox T a b Γ u₁ u₀ (fun i t x ↦ ρ i (T - t) x)
        (fun i t x ↦ -m i (T - t) x) (fun p t x ↦ -s p (T - t) x) := by
      refine ⟨fun i ↦ (hρ i).comp hmap, fun i ↦ ((hm i).comp hmap).neg,
        fun p ↦ ((hs p).comp hmap.continuous).neg,
        fun i t ht ↦ hcone i (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun i t ht ↦ (hbc i (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg,
        fun i t ht x hx ↦ ?_,
        fun i x hx ↦ ⟨by simpa using (hend i x hx).2, by simpa using (hend i x hx).1⟩⟩
      have hd : HasDerivAt (fun τ ↦ ρ i (T - τ) x) (-deriv (fun τ ↦ ρ i τ x) (T - t)) t := by
        simpa [Function.comp_def] using (hasDerivAt_uncurry_fst (hρ i) (T - t) x).comp t
          ((hasDerivAt_const t T).sub (hasDerivAt_id t))
      rw [hd.deriv, euclidDiv_neg, ← neg_add,
        hpde i (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx]
      simp [mul_neg, Finset.sum_neg_distrib]
    have hact : systemFluxSourceActionBox T a b V₁ V₂ (fun i t x ↦ ρ i (T - t) x)
        (fun i t x ↦ -m i (T - t) x) (fun p t x ↦ -s p (T - t) x) =
        systemFluxSourceActionBox T a b V₁ V₂ ρ m s := by
      simp only [systemFluxSourceActionBox_def, norm_neg, neg_sq]
      exact setLIntegral_timeRev T a b fun q ↦
        (∑ i : Fin N, quadOverMobility (‖m i q.1 q.2‖ ^ 2) (V₁ i (ρ i q.1 q.2))) +
          ∑ p : Fin R, quadOverMobility ((s p q.1 q.2) ^ 2) (V₂ p fun k ↦ ρ k q.1 q.2)
    rw [← hact]
    exact iInf_le_of_le (fun i t x ↦ ρ i (T - t) x) <|
      iInf_le_of_le (fun i t x ↦ -m i (T - t) x) <|
      iInf_le_of_le (fun p t x ↦ -s p (T - t) x) <| iInf_le _ hadm
  exact le_antisymm (hle ρ₁ ρ₀) (hle ρ₀ ρ₁)

/-- Time-reversal symmetry of `scalarFluxSourceDistSqBox`. -/
theorem scalarFluxSourceDistSqBox_symm (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₀ ρ₁ =
      scalarFluxSourceDistSqBox T a b V₁ V₂ ρ₁ ρ₀ := by
  rw [← systemFluxSourceDistSqBox_one_eq_scalarFluxSourceDistSqBox,
    systemFluxSourceDistSqBox_symm, systemFluxSourceDistSqBox_one_eq_scalarFluxSourceDistSqBox]

/-- Convexity of the set of admissible multi-species flux-source curves. -/
theorem convex_isSystemFluxSourceCurveBox (T : ℝ) (a b : Fin d → ℝ)
    (Γ : Matrix (Fin N) (Fin R) ℝ) (ρ₀ ρ₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ {q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
        (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
        (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
      IsSystemFluxSourceCurveBox T a b Γ ρ₀ ρ₁ q.1 q.2.1 q.2.2} := by
  intro q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw
  rcases h₁ with ⟨hρ₁, hm₁, hs₁, hc₁, hbc₁, hp₁, he₁⟩
  rcases h₂ with ⟨hρ₂, hm₂, hs₂, hc₂, hbc₂, hp₂, he₂⟩
  refine ⟨fun i ↦ ((hρ₁ i).const_smul w₁).add ((hρ₂ i).const_smul w₂),
    fun i ↦ ((hm₁ i).const_smul w₁).add ((hm₂ i).const_smul w₂),
    fun p ↦ ((hs₁ p).const_smul w₁).add ((hs₂ p).const_smul w₂),
    fun i t ht ↦ convex_densityCone (boxDomain a b) (hc₁ i t ht) (hc₂ i t ht) hw₁ hw₂ hw,
    fun i t ht ↦ ((hbc₁ i t ht).smul_fun _).add ((hbc₂ i t ht).smul_fun _), fun i t ht x hx ↦ ?_,
    fun i x hx ↦ ⟨by simp [(he₁ i x hx).1, (he₂ i x hx).1, ← add_mul, hw],
      by simp [(he₁ i x hx).2, (he₂ i x hx).2, ← add_mul, hw]⟩⟩
  have hd : deriv (fun τ ↦ w₁ * q₁.1 i τ x + w₂ * q₂.1 i τ x) t =
      w₁ * deriv (fun τ ↦ q₁.1 i τ x) t + w₂ * deriv (fun τ ↦ q₂.1 i τ x) t :=
    (((hasDerivAt_uncurry_fst (hρ₁ i) t x).const_mul w₁).add
      ((hasDerivAt_uncurry_fst (hρ₂ i) t x).const_mul w₂)).deriv
  have hm₁x : DifferentiableAt ℝ (fun y ↦ w₁ • q₁.2.1 i t y) x :=
    (((hm₁ i).comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
      one_ne_zero x).const_smul w₁
  have hm₂x : DifferentiableAt ℝ (fun y ↦ w₂ • q₂.2.1 i t y) x :=
    (((hm₂ i).comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
      one_ne_zero x).const_smul w₂
  have hdiv : euclidDiv (w₁ • q₁.2.1 i t + w₂ • q₂.2.1 i t) x =
      w₁ * euclidDiv (q₁.2.1 i t) x + w₂ * euclidDiv (q₂.2.1 i t) x := by
    change euclidDiv (fun y ↦ w₁ • q₁.2.1 i t y + w₂ • q₂.2.1 i t y) x = _
    rw [euclidDiv_add hm₁x hm₂x, euclidDiv_smul_const, euclidDiv_smul_const]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hd, hdiv, (by simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring :
    (∑ p : Fin R, Γ i p * (w₁ * q₁.2.2 p t x + w₂ * q₂.2.2 p t x)) =
      w₁ * (∑ p : Fin R, Γ i p * q₁.2.2 p t x) + w₂ * ∑ p : Fin R, Γ i p * q₂.2.2 p t x),
    ← hp₁ i t ht x hx, ← hp₂ i t ht x hx]
  ring

/-- Convexity of the set of admissible scalar flux-source curves. -/
theorem convex_isScalarFluxSourceCurveBox (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ {q : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
        (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
        (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
      IsScalarFluxSourceCurveBox T a b ρ₀ ρ₁ q.1 q.2.1 q.2.2} := by
  intro q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw
  have hsys := convex_isSystemFluxSourceCurveBox T a b (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
    (fun _ ↦ ρ₀) (fun _ ↦ ρ₁) (x := (fun _ ↦ q₁.1, fun _ ↦ q₁.2.1, fun _ ↦ q₁.2.2))
    ⟨fun _ ↦ h₁.1, fun _ ↦ h₁.2.1, fun _ ↦ h₁.2.2.1, fun _ ↦ h₁.2.2.2.1, fun _ ↦ h₁.2.2.2.2.1,
      fun _ t ht x hx ↦ by simpa using h₁.2.2.2.2.2.1 t ht x hx, fun _ ↦ h₁.2.2.2.2.2.2⟩
    (y := (fun _ ↦ q₂.1, fun _ ↦ q₂.2.1, fun _ ↦ q₂.2.2))
    ⟨fun _ ↦ h₂.1, fun _ ↦ h₂.2.1, fun _ ↦ h₂.2.2.1, fun _ ↦ h₂.2.2.2.1, fun _ ↦ h₂.2.2.2.2.1,
      fun _ t ht x hx ↦ by simpa using h₂.2.2.2.2.2.1 t ht x hx, fun _ ↦ h₂.2.2.2.2.2.2⟩
    hw₁ hw₂ hw
  let z : Fin 1 := 0
  exact ⟨hsys.1 z, hsys.2.1 z, hsys.2.2.1 z, hsys.2.2.2.1 z, hsys.2.2.2.2.1 z,
    fun t ht x hx ↦ by simpa [z] using hsys.2.2.2.2.2.1 z t ht x hx, hsys.2.2.2.2.2.2 z⟩

/-- Real-valued multi-species spacetime flux-source action functional. -/
def systemRealFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ)
    (q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)) : ℝ :=
  spacetimeBoxIntegral T a b fun t x ↦ (∑ i : Fin N, ‖q.2.1 i t x‖ ^ 2 / V₁ i (q.1 i t x)) +
    ∑ p : Fin R, (q.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q.1 k t x)
theorem systemRealFluxSourceActionBox_def (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ) (q) :
    systemRealFluxSourceActionBox T a b V₁ V₂ q = spacetimeBoxIntegral T a b fun t x ↦
      (∑ i : Fin N, ‖q.2.1 i t x‖ ^ 2 / V₁ i (q.1 i t x)) +
        ∑ p : Fin R, (q.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q.1 k t x) := by rfl
@[simp, grind =] theorem systemRealFluxSourceActionBox_apply (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin R → (Fin N → ℝ) → ℝ) (q) :
    systemRealFluxSourceActionBox T a b V₁ V₂ q = spacetimeBoxIntegral T a b fun t x ↦
      (∑ i : Fin N, ‖q.2.1 i t x‖ ^ 2 / V₁ i (q.1 i t x)) +
        ∑ p : Fin R, (q.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q.1 k t x) := by rfl

/-- Joint convexity of `systemRealFluxSourceActionBox` under positive concave mobilities. -/
theorem convexOn_systemRealFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ)
    {C : Fin N → Set ℝ} {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin R → (Fin N → ℝ) → ℝ}
    (hV₁_conc : ∀ i, ConcaveOn ℝ (C i) (V₁ i))
    (hV₂_conc : ∀ p, ConcaveOn ℝ {r : Fin N → ℝ | ∀ i, r i ∈ C i} (V₂ p))
    (hV₁_cont : ∀ i, ContinuousOn (V₁ i) (C i))
    (hV₂_cont : ∀ p, ContinuousOn (V₂ p) {r : Fin N → ℝ | ∀ i, r i ∈ C i})
    (hV₁_pos : ∀ i, ∀ r ∈ C i, 0 < V₁ i r)
    (hV₂_pos : ∀ p, ∀ r : Fin N → ℝ, (∀ i, r i ∈ C i) → 0 < V₂ p r) :
    ConvexOn ℝ {q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
        (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
        (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
      (∀ i, Continuous (Function.uncurry (q.1 i))) ∧
      (∀ i, Continuous (Function.uncurry (q.2.1 i))) ∧
      (∀ p, Continuous (Function.uncurry (q.2.2 p))) ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, q.1 i t x ∈ C i}
      (systemRealFluxSourceActionBox T a b V₁ V₂) := by
  let Q := Set.Icc 0 T ×ˢ boxDomain a b
  have hK : IsCompact Q := isCompact_Icc.prod (isCompact_boxDomain a b)
  let S : Set ((Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)) :=
    {q | (∀ i, Continuous (Function.uncurry (q.1 i))) ∧
      (∀ i, Continuous (Function.uncurry (q.2.1 i))) ∧
      (∀ p, Continuous (Function.uncurry (q.2.2 p))) ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, q.1 i t x ∈ C i}
  let F (q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (∑ i : Fin N, ‖q.2.1 i t x‖ ^ 2 / V₁ i (q.1 i t x)) +
      ∑ p : Fin R, (q.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q.1 k t x)
  have hconvS : Convex ℝ S := fun q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw ↦
    ⟨fun i ↦ ((h₁.1 i).const_smul w₁).add ((h₂.1 i).const_smul w₂),
      fun i ↦ ((h₁.2.1 i).const_smul w₁).add ((h₂.2.1 i).const_smul w₂),
      fun p ↦ ((h₁.2.2.1 p).const_smul w₁).add ((h₂.2.2.1 p).const_smul w₂),
      fun i t ht x hx ↦ (hV₁_conc i).1 (h₁.2.2.2 i t ht x hx) (h₂.2.2.2 i t ht x hx) hw₁ hw₂ hw⟩
  have hint_on {q} (hq : q ∈ S) : IntegrableOn (Function.uncurry (F q)) Q := by
    have hm_v : Set.MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ q.1 k z.1 z.2) Q
        {r | ∀ i, r i ∈ C i} := fun z hz i ↦ hq.2.2.2 i z.1 hz.1 z.2 hz.2
    have hc_v : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ q.1 k z.1 z.2) Q :=
      continuousOn_pi.mpr fun k ↦ (hq.1 k).continuousOn
    refine (integrable_sum_aux Finset.univ fun i _ ↦ ((((hq.2.1 i).norm.pow 2).continuousOn).div
      ((hV₁_cont i).comp (hq.1 i).continuousOn fun z hz ↦ hm_v hz i)
      fun z hz ↦ (hV₁_pos i _ (hm_v hz i)).ne').integrableOn_compact hK).add
      (integrable_sum_aux Finset.univ fun p _ ↦ ((((hq.2.2.1 p).pow 2).continuousOn).div
        ((hV₂_cont p).comp hc_v hm_v) fun z hz ↦ (hV₂_pos p _ (hm_v hz)).ne')
        |>.integrableOn_compact hK)
  refine ⟨hconvS, fun q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hi₁ : IntegrableOn (Function.uncurry fun t x ↦ w₁ * F q₁ t x) Q := (hint_on h₁).const_mul w₁
  have hi₂ : IntegrableOn (Function.uncurry fun t x ↦ w₂ * F q₂ t x) Q := (hint_on h₂).const_mul w₂
  have hi₁₂ : IntegrableOn (Function.uncurry fun t x ↦ w₁ * F q₁ t x + w₂ * F q₂ t x) Q :=
    hi₁.add hi₂
  change spacetimeBoxIntegral T a b (F (w₁ • q₁ + w₂ • q₂)) ≤
    w₁ * spacetimeBoxIntegral T a b (F q₁) + w₂ * spacetimeBoxIntegral T a b (F q₂)
  rw [← spacetimeBoxIntegral_const_mul, ← spacetimeBoxIntegral_const_mul,
    ← spacetimeBoxIntegral_add hi₁ hi₂]
  refine spacetimeBoxIntegral_mono (hint_on (hconvS h₁ h₂ hw₁ hw₂ hw)) hi₁₂ fun t ht x hx ↦ ?_
  have hd : (∑ i : Fin N, ‖(w₁ • q₁ + w₂ • q₂).2.1 i t x‖ ^ 2 /
      V₁ i ((w₁ • q₁ + w₂ • q₂).1 i t x)) ≤
      w₁ * (∑ i : Fin N, ‖q₁.2.1 i t x‖ ^ 2 / V₁ i (q₁.1 i t x)) +
        w₂ * ∑ i : Fin N, ‖q₂.2.1 i t x‖ ^ 2 / V₁ i (q₂.1 i t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] using (convexOn_norm_sq_div_of_concaveOn
        (E := EuclideanSpace ℝ (Fin d)) (hV₁_conc i) (hV₁_pos i)).2
        (x := (q₁.1 i t x, q₁.2.1 i t x)) ⟨h₁.2.2.2 i t ht x hx, trivial⟩
        (y := (q₂.1 i t x, q₂.2.1 i t x)) ⟨h₂.2.2.2 i t ht x hx, trivial⟩ hw₁ hw₂ hw
  have hr : (∑ p : Fin R, ((w₁ • q₁ + w₂ • q₂).2.2 p t x) ^ 2 /
      V₂ p (fun k ↦ (w₁ • q₁ + w₂ • q₂).1 k t x)) ≤
      w₁ * (∑ p : Fin R, (q₁.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q₁.1 k t x)) +
        w₂ * ∑ p : Fin R, (q₂.2.2 p t x) ^ 2 / V₂ p (fun k ↦ q₂.1 k t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ by
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_def,
        Pi.smul_def, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        (convexOn_norm_sq_div_of_concaveOn (E := ℝ) (hV₂_conc p) (hV₂_pos p)).2
          (x := (fun k ↦ q₁.1 k t x, q₁.2.2 p t x)) ⟨fun i ↦ h₁.2.2.2 i t ht x hx, trivial⟩
          (y := (fun k ↦ q₂.1 k t x, q₂.2.2 p t x)) ⟨fun i ↦ h₂.2.2.2 i t ht x hx, trivial⟩
          hw₁ hw₂ hw
  linarith

/-- Real-valued scalar spacetime flux-source action functional. -/
def scalarRealFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ)
    (q : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
      (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (ℝ → EuclideanSpace ℝ (Fin d) → ℝ)) : ℝ :=
  spacetimeBoxIntegral T a b
    (fun t x ↦ ‖q.2.1 t x‖ ^ 2 / V₁ (q.1 t x) + (q.2.2 t x) ^ 2 / V₂ (q.1 t x))
theorem scalarRealFluxSourceActionBox_def (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ : ℝ → ℝ) (q) :
    scalarRealFluxSourceActionBox T a b V₁ V₂ q = spacetimeBoxIntegral T a b
      (fun t x ↦ ‖q.2.1 t x‖ ^ 2 / V₁ (q.1 t x) + (q.2.2 t x) ^ 2 / V₂ (q.1 t x)) := by rfl
@[simp, grind =] theorem scalarRealFluxSourceActionBox_apply (T : ℝ) (a b : Fin d → ℝ)
    (V₁ V₂ : ℝ → ℝ) (q) : scalarRealFluxSourceActionBox T a b V₁ V₂ q = spacetimeBoxIntegral T a b
      (fun t x ↦ ‖q.2.1 t x‖ ^ 2 / V₁ (q.1 t x) + (q.2.2 t x) ^ 2 / V₂ (q.1 t x)) := by rfl

/-- Joint convexity of `scalarRealFluxSourceActionBox` under positive concave `V₁, V₂`. -/
theorem convexOn_scalarRealFluxSourceActionBox (T : ℝ) (a b : Fin d → ℝ)
    {C : Set ℝ} {V₁ V₂ : ℝ → ℝ} (hV₁_conc : ConcaveOn ℝ C V₁) (hV₂_conc : ConcaveOn ℝ C V₂)
    (hV₁_cont : ContinuousOn V₁ C) (hV₂_cont : ContinuousOn V₂ C)
    (hV₁_pos : ∀ r ∈ C, 0 < V₁ r) (hV₂_pos : ∀ r ∈ C, 0 < V₂ r) :
    ConvexOn ℝ {q : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
        (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
        (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
      Continuous (Function.uncurry q.1) ∧ Continuous (Function.uncurry q.2.1) ∧
        Continuous (Function.uncurry q.2.2) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, q.1 t x ∈ C}
      (scalarRealFluxSourceActionBox T a b V₁ V₂) := by
  have hsys := convexOn_systemRealFluxSourceActionBox T a b (C := fun _ : Fin 1 ↦ C)
    (V₁ := fun _ : Fin 1 ↦ V₁) (V₂ := fun _ : Fin 1 ↦ fun r : Fin 1 → ℝ ↦ V₂ (r 0))
    (fun _ ↦ hV₁_conc)
    (fun _ ↦ ⟨fun r₁ hr₁ r₂ hr₂ w₁ w₂ hw₁ hw₂ hw i ↦ hV₂_conc.1 (hr₁ i) (hr₂ i) hw₁ hw₂ hw,
      fun r₁ hr₁ r₂ hr₂ w₁ w₂ hw₁ hw₂ hw ↦ hV₂_conc.2 (hr₁ 0) (hr₂ 0) hw₁ hw₂ hw⟩)
    (fun _ ↦ hV₁_cont) (fun _ ↦ hV₂_cont.comp (continuous_apply 0).continuousOn fun r hr ↦ hr 0)
    (fun _ ↦ hV₁_pos) (fun _ r hr ↦ hV₂_pos (r 0) (hr 0))
  refine ⟨fun q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_, fun q₁ h₁ q₂ h₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  · have hm := hsys.1 (x := (fun _ ↦ q₁.1, fun _ ↦ q₁.2.1, fun _ ↦ q₁.2.2))
      ⟨fun _ ↦ h₁.1, fun _ ↦ h₁.2.1, fun _ ↦ h₁.2.2.1, fun _ ↦ h₁.2.2.2⟩
      (y := (fun _ ↦ q₂.1, fun _ ↦ q₂.2.1, fun _ ↦ q₂.2.2))
      ⟨fun _ ↦ h₂.1, fun _ ↦ h₂.2.1, fun _ ↦ h₂.2.2.1, fun _ ↦ h₂.2.2.2⟩ hw₁ hw₂ hw
    exact ⟨hm.1 0, hm.2.1 0, hm.2.2.1 0, hm.2.2.2 0⟩
  · simpa only [systemRealFluxSourceActionBox_def, scalarRealFluxSourceActionBox_def,
      Fin.sum_univ_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply] using hsys.2 (x := (fun _ ↦ q₁.1, fun _ ↦ q₁.2.1, fun _ ↦ q₁.2.2))
      ⟨fun _ ↦ h₁.1, fun _ ↦ h₁.2.1, fun _ ↦ h₁.2.2.1, fun _ ↦ h₁.2.2.2⟩
      (y := (fun _ ↦ q₂.1, fun _ ↦ q₂.2.1, fun _ ↦ q₂.2.2))
      ⟨fun _ ↦ h₂.1, fun _ ↦ h₂.2.1, fun _ ↦ h₂.2.2.1, fun _ ↦ h₂.2.2.2⟩ hw₁ hw₂ hw

end Properties

/-! ### 4. Concrete 3D unit-cube witness -/

section UnitCubeWitness

/-- Non-vacuous 3D witness on `unitCube3D = [0, 1]^3` for a two-species reversible Onsager system:
uniform unit density has total mass `2` and zero self-distance, whereas uniform density `2` has
unequal total mass so the squared reactive-diffusive distance between them is `⊤`. -/
theorem unitCube3D_twoSpecies_onsager_witness :
    boxDomain (0 : Fin 3 → ℝ) 1 = unitCube3D ∧
      systemFluxSourceDistSqBox 1 (0 : Fin 3 → ℝ) 1 (cyclicalStoich 2)
        (fun _ ↦ onsagerDriftMobility)
        (fun p r ↦ onsagerReactionMobility 1 (r p) (r (cycNext p)))
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) = 0 ∧
      systemFluxSourceDistSqBox 1 (0 : Fin 3 → ℝ) 1 (cyclicalStoich 2)
        (fun _ ↦ onsagerDriftMobility)
        (fun p r ↦ onsagerReactionMobility 1 (r p) (r (cycNext p)))
        (fun _ _ ↦ 1) (fun _ _ ↦ 2) = ⊤ ∧
      (∫ _ in unitCube3D, ∑ _ : Fin 2, (1 : ℝ)) = 2 := by
  refine ⟨unitCube3D_def.symm, ?_, ?_, ?_⟩
  · exact systemFluxSourceDistSqBox_self_eq_zero (fun _ ↦ contDiff_const)
      (fun _ ↦ mem_densityCone_iff.mpr ⟨continuousOn_const, fun _ _ ↦ zero_le_one⟩)
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ onsagerReactionMobility_nonneg zero_le_one zero_lt_one zero_lt_one)
  · rw [systemFluxSourceDistSqBox_def, iInf_eq_top]
    intro ρ; rw [iInf_eq_top]; intro m; rw [iInf_eq_top]; intro s; rw [iInf_eq_top]; intro hcurve
    exfalso
    have hmass := system_fluxSource_mass_conservation_box (T := 1) (a := (0 : Fin 3 → ℝ)) (b := 1)
      zero_le_one (fun _ ↦ zero_le_one) (isMassConservingStoich_cyclicalStoich 2) hcurve
    have hvol := volume_real_unitCube3D; rw [unitCube3D_def] at hvol
    simp only [Fin.sum_univ_two, integral_const, smul_eq_mul, hvol, one_mul] at hmass
    norm_num at hmass
  · simp only [Fin.sum_univ_two, integral_const, smul_eq_mul, volume_real_unitCube3D]; norm_num

end UnitCubeWitness

end Papers.arxiv_2404_01586

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v3), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2410_11678.SubrepKernels
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Continuity Equations and Time-Constancy of Multipole Moments

This module formalizes the generalized matter-source continuity equations and multipole conservation
laws of Section 5 (`Eq. (66)`) of Erica Bertolini and Hyungrok Kim, *"Strings as
Hyper-Fractons"* (`arXiv:2410.11678v3`), proved under standard Lean axioms:

* `Papers.arxiv_2410_11678.IsDipoleContinuity`, `continuity_charge_and_dipole_conserved`, and
  `dipole_continuity_domain_conserved`: instantaneous scalar-charge dipole continuity equation
  $\partial_0 \rho + \partial_i \partial_j J^{ij} = 0$, both globally for compactly supported $J$
  and locally on arbitrary bounded Lipschitz domains $U \subseteq \mathbb{R}^d$ up to boundary
  surface-flux integrals.
* `Papers.arxiv_2410_11678.IsSpacetimeDipoleContinuity`,
  `isDipoleContinuity_deriv_of_spacetime`, and `spacetime_continuity_charge_and_dipole_const`:
  genuine spacetime continuity equation $\partial_t \rho(t,x) + \partial_i \partial_j J^{ij}(t,x)
  = 0$ with `deriv` in the time variable $t \in \mathbb{R}$, proving integrated time-constancy
  $\int \rho(t_2, x)\,dx = \int \rho(t_1, x)\,dx$ and
  $\int x^k \rho(t_2, x)\,dx = \int x^k \rho(t_1, x)\,dx$ across any time interval $[t_1, t_2]$.
* `Papers.arxiv_2410_11678.IsGeneralGaussContinuity`,
  `general_continuity_conserved_moment_rate`, `general_continuity_domain_moment_rate`,
  `general_continuity_domain_moment_rate_of_conserved`, and
  `general_continuity_conserved_moment_const`: generalized continuity equation
  $\partial_t \rho^a + (D_Y J)^a = 0$ associated to any `GaussKernel` $Y$, proving both
  bounded-domain surface-flux rate laws and global integrated time-constancy for every conserved
  multipole projector `IsConservedMomentProjector Y P`.

## Source correspondence

* Section 5 (`forme-frattoniche2.tex`, lines 471–483):
  multipole conservation from generalized continuity equations of matter sources reflecting the
  Gauss laws of the theory.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Instantaneous scalar-charge dipole continuity equation (`eq. (66)`) -/

/-- Instantaneous scalar-charge dipole continuity relation
$\dot{\rho}(x) = -\sum_{i,j} \partial_i \partial_j J^{ij}(x)$. -/
def IsDipoleContinuity {d : ℕ} (dtRho : Space d → ℝ) (J : Space d → Tensor d 2) : Prop :=
  ∀ x : Space d,
    dtRho x =
      -(∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x)

theorem isDipoleContinuity_iff {d : ℕ} {dtRho : Space d → ℝ} {J : Space d → Tensor d 2} :
    IsDipoleContinuity dtRho J ↔
      ∀ x : Space d,
        dtRho x =
          -(∑ i : Fin d, ∑ j : Fin d,
            partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := by
  unfold IsDipoleContinuity; rfl

private lemma iteratedPartial_fin2_apply {d : ℕ} (i j : Fin d) (f : Space d → ℝ) (x : Space d) :
    iteratedPartial d ![i, j] f x = partialDeriv d i (partialDeriv d j f) x := by
  rw [iteratedPartial_succ, iteratedPartial_succ, iteratedPartial_zero]; rfl

/-- If $\dot{\rho} + \partial_i \partial_j J^{ij} = 0$ with $J^{ij} \in C^2_c(\mathbb{R}^d)$, then
both the total monopole charge rate $\int \dot{\rho} = 0$ and the total dipole moment rate
$\int x^k \dot{\rho} = 0$ vanish identically. -/
theorem continuity_charge_and_dipole_conserved {d : ℕ}
    (dtRho : Space d → ℝ) (J : Space d → Tensor d 2)
    (hcont : IsDipoleContinuity dtRho J)
    (hJ_smooth : ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ J x ![i, j]))
    (hJ_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ J x ![i, j])) :
    ((∫ x : Space d, dtRho x) = 0) ∧
    (∀ k : Fin d, (∫ x : Space d, x.ofLp k * dtRho x) = 0) := by
  rw [isDipoleContinuity_iff] at hcont
  have hvan : ∀ (g : Space d → ℝ), ContDiff ℝ 3 g →
      (∀ i j : Fin d, iteratedPartial d ![i, j] g = 0) →
      (∫ x : Space d, g x * dtRho x) = 0 := by
    intro g hg_cd hg_zero
    have hint_ij : ∀ i j : Fin d,
        MeasureTheory.Integrable (fun x : Space d ↦
          g x * partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := by
      intro i j
      have hij_eq : iteratedPartial d ![i, j] (fun y ↦ J y ![i, j]) =
          fun x ↦ partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x :=
        funext fun x ↦ iteratedPartial_fin2_apply i j _ x
      have h2_cont : Continuous
          (fun x ↦ partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := by
        rw [← hij_eq]
        exact (contDiff_iteratedPartial (r := 0) ![i, j] (by simpa using hJ_smooth i j)).continuous
      have h2_supp : HasCompactSupport
          (fun x ↦ partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := by
        rw [← hij_eq]; exact hasCompactSupport_iteratedPartial ![i, j] (hJ_supp i j)
      exact (hg_cd.continuous.mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
    have hpw : ∀ x : Space d,
        g x * dtRho x =
          -(∑ i : Fin d, ∑ j : Fin d,
            g x * partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := fun x ↦ by
      rw [hcont x, mul_neg]
      congr 1
      simp only [Finset.mul_sum]
    simp_rw [hpw]
    rw [MeasureTheory.integral_neg,
      MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦
        MeasureTheory.integrable_finsetSum (s := Finset.univ) fun j _ ↦ hint_ij i j]
    have hinner : ∀ i : Fin d,
        (∫ x : Space d, ∑ j : Fin d,
          g x * partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) = 0 := by
      intro i
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint_ij i j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hibp := integral_mul_iteratedPartial_eq ![i, j] hg_cd (hJ_smooth i j) (hJ_supp i j)
      rw [hg_zero i j] at hibp
      simp_rw [iteratedPartial_fin2_apply] at hibp
      simpa using hibp
    simp_rw [hinner, Finset.sum_const_zero, neg_zero]
  refine ⟨?_, fun k ↦ ?_⟩
  · have h1 := hvan (fun _ ↦ 1) contDiff_const fun i j ↦ by
      have hinner1 : partialDeriv d j (fun _ : Space d ↦ (1 : ℝ)) = 0 := by
        ext y; simp [partialDeriv_apply]
      ext x
      rw [iteratedPartial_fin2_apply, hinner1]
      simp [partialDeriv_apply]
    simpa using h1
  · refine hvan (fun x ↦ x.ofLp k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top) fun i j ↦ ?_
    have hproj : partialDeriv d j (fun z : Space d ↦ z.ofLp k) =
        fun _ : Space d ↦ if k = j then (1 : ℝ) else 0 := by
      ext y
      have hf : (fun z : Space d ↦ z.ofLp k) =
          (EuclideanSpace.proj (𝕜 := ℝ) k : Space d → ℝ) := rfl
      rw [partialDeriv_apply, hf, ContinuousLinearMap.fderiv]
      simp [EuclideanSpace.single, PiLp.single_apply]
    ext x
    rw [iteratedPartial_fin2_apply, hproj]
    simp [partialDeriv_apply]

/-- **Bounded-domain dipole continuity (`Section 5`, `eq. (66)`)**: if
$\dot{\rho} + \partial_i \partial_j J^{ij} = 0$ with $J^{ij} \in C^2(\mathbb{R}^d)$ (without
compact support), then on any bounded Lipschitz domain $U \subseteq \mathbb{R}^d$, both the
regional monopole charge rate $\int_U \dot{\rho}$ and the regional dipole moment rate
$\int_U x^k \dot{\rho}$ equal boundary surface-flux integrals over $\partial U$. -/
theorem dipole_continuity_domain_conserved {d : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (dtRho : Space d → ℝ) (J : Space d → Tensor d 2)
    (hcont : IsDipoleContinuity dtRho J)
    (hJ_smooth : ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ J x ![i, j])) :
    ((∫ x in U, dtRho x) =
      -(∑ i : Fin d, ∑ j : Fin d,
        domainBoundaryFlux U
          (ibpFluxVectorField d ![i, j] (fun _ ↦ 1) (fun y ↦ J y ![i, j])))) ∧
    (∀ k : Fin d, (∫ x in U, x.ofLp k * dtRho x) =
      -(∑ i : Fin d, ∑ j : Fin d,
        domainBoundaryFlux U
          (ibpFluxVectorField d ![i, j] (fun z ↦ z.ofLp k) (fun y ↦ J y ![i, j])))) := by
  rw [isDipoleContinuity_iff] at hcont
  have hU_bdd : Bornology.IsBounded U := (MeasureTheory.isBoundedLipschitzDomain_iff.1 hU).1
  have hflux : ∀ (g : Space d → ℝ), ContDiff ℝ 3 g →
      (∀ i j : Fin d, iteratedPartial d ![i, j] g = 0) →
      (∫ x in U, g x * dtRho x) =
        -(∑ i : Fin d, ∑ j : Fin d,
          domainBoundaryFlux U
            (ibpFluxVectorField d ![i, j] g (fun y ↦ J y ![i, j]))) := by
    intro g hg_cd hg_zero
    have hint_ij : ∀ i j : Fin d,
        MeasureTheory.IntegrableOn (fun x : Space d ↦
          g x * partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) U := by
      intro i j
      have hij_eq : iteratedPartial d ![i, j] (fun y ↦ J y ![i, j]) =
          fun x ↦ partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x :=
        funext fun x ↦ iteratedPartial_fin2_apply i j _ x
      have h2_cont : Continuous
          (fun x ↦ partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := by
        rw [← hij_eq]
        exact (contDiff_iteratedPartial (r := 0) ![i, j] (by simpa using hJ_smooth i j)).continuous
      exact integrableOn_of_continuous_isBounded hU_bdd (hg_cd.continuous.mul h2_cont)
    have hpw : ∀ x : Space d, g x * dtRho x =
        -(∑ i : Fin d, ∑ j : Fin d,
          g x * partialDeriv d i (partialDeriv d j (fun y ↦ J y ![i, j])) x) := fun x ↦ by
      rw [hcont x, mul_neg]; congr 1; simp only [Finset.mul_sum]
    simp_rw [hpw]
    rw [MeasureTheory.integral_neg,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hibp := setIntegral_domain_mul_iteratedPartial_eq hU ![i, j] hg_cd (hJ_smooth i j)
    rw [hg_zero i j] at hibp
    simp_rw [iteratedPartial_fin2_apply] at hibp
    simpa using hibp
  refine ⟨?_, fun k ↦ ?_⟩
  · have h1 := hflux (fun _ ↦ 1) contDiff_const fun i j ↦ by
      have hinner1 : partialDeriv d j (fun _ : Space d ↦ (1 : ℝ)) = 0 := by
        ext y; simp [partialDeriv_apply]
      ext x; rw [iteratedPartial_fin2_apply, hinner1]; simp [partialDeriv_apply]
    simpa using h1
  · refine hflux (fun x ↦ x.ofLp k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top) fun i j ↦ ?_
    have hproj : partialDeriv d j (fun z : Space d ↦ z.ofLp k) =
        fun _ : Space d ↦ if k = j then (1 : ℝ) else 0 := by
      ext y
      have hf : (fun z : Space d ↦ z.ofLp k) =
          (EuclideanSpace.proj (𝕜 := ℝ) k : Space d → ℝ) := rfl
      rw [partialDeriv_apply, hf, ContinuousLinearMap.fderiv]
      simp [EuclideanSpace.single, PiLp.single_apply]
    ext x; rw [iteratedPartial_fin2_apply, hproj]; simp [partialDeriv_apply]

/-! ### 2. Spacetime continuity equation and integrated time-constancy (`Section 5`, `eq. (66)`) -/

/-- Spacetime scalar-charge dipole continuity equation
$\partial_t \rho(t,x) + \sum_{i,j} \partial_i \partial_j J^{ij}(t,x) = 0$ with `deriv` in the time
coordinate $t \in \mathbb{R}$. -/
def IsSpacetimeDipoleContinuity {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (J : ℝ → Space d → Tensor d 2) : Prop :=
  ∀ (t : ℝ) (x : Space d),
    deriv (fun s ↦ ρ s x) t +
      ∑ i : Fin d, ∑ j : Fin d,
        partialDeriv d i (partialDeriv d j (fun y ↦ J t y ![i, j])) x = 0

theorem isSpacetimeDipoleContinuity_iff {d : ℕ} {ρ : ℝ → Space d → ℝ}
    {J : ℝ → Space d → Tensor d 2} :
    IsSpacetimeDipoleContinuity ρ J ↔
      ∀ (t : ℝ) (x : Space d),
        deriv (fun s ↦ ρ s x) t +
          ∑ i : Fin d, ∑ j : Fin d,
            partialDeriv d i (partialDeriv d j (fun y ↦ J t y ![i, j])) x = 0 := by
  unfold IsSpacetimeDipoleContinuity; rfl

/-- At every time slice $t \in \mathbb{R}$, `IsSpacetimeDipoleContinuity ρ J` induces the
instantaneous dipole continuity relation `IsDipoleContinuity` on `x ↦ deriv (fun s ↦ ρ s x) t` and
`J t`. -/
theorem isDipoleContinuity_deriv_of_spacetime {d : ℕ} {ρ : ℝ → Space d → ℝ}
    {J : ℝ → Space d → Tensor d 2} (hcont : IsSpacetimeDipoleContinuity ρ J) (t : ℝ) :
    IsDipoleContinuity (fun x ↦ deriv (fun s ↦ ρ s x) t) (J t) := by
  rw [isDipoleContinuity_iff]
  intro x
  linarith [isSpacetimeDipoleContinuity_iff.1 hcont t x]

private lemma integral_sub_eq_intervalIntegral_deriv {d : ℕ}
    (ρ : ℝ → Space d → ℝ) (w : Space d → ℝ) (t₁ t₂ : ℝ)
    (hw_cont : Continuous w)
    (hρ_cont : ∀ t ∈ Set.uIcc t₁ t₂, Continuous (ρ t))
    (hρ_diff : ∀ x : Space d, ∀ t ∈ Set.uIcc t₁ t₂, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hdρ_cont : Continuous (fun p : ℝ × Space d ↦ deriv (fun s ↦ ρ s p.2) p.1))
    (hρ_supp : ∃ K : Set (Space d), IsCompact K ∧ ∀ s : ℝ, Function.support (ρ s) ⊆ K) :
    IntervalIntegrable (fun t ↦ ∫ x : Space d, w x * deriv (fun s ↦ ρ s x) t)
        MeasureTheory.volume t₁ t₂ ∧
      (∫ x : Space d, w x * ρ t₂ x) - (∫ x : Space d, w x * ρ t₁ x) =
        ∫ t in t₁..t₂, ∫ x : Space d, w x * deriv (fun s ↦ ρ s x) t := by
  rcases hρ_supp with ⟨K, hK, hsupp⟩
  have hdρ_zero : ∀ {x : Space d}, x ∉ K → ∀ t : ℝ, deriv (fun s ↦ ρ s x) t = 0 := by
    intro x hxK t
    have hfn0 : (fun s : ℝ ↦ ρ s x) = 0 := by
      ext s
      by_contra hne
      exact hxK (hsupp s (Function.mem_support.2 hne))
    rw [hfn0]; simp
  have hint_wρ : ∀ t ∈ Set.uIcc t₁ t₂, MeasureTheory.Integrable (fun x : Space d ↦ w x * ρ t x) :=
    fun t ht ↦ (hw_cont.mul (hρ_cont t ht)).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact hK (hsupp t)).mul_left)
  let g : ℝ → Space d → ℝ := fun t x ↦ w x * deriv (fun s ↦ ρ s x) t
  have hftc : ∀ x : Space d, (∫ t in t₁..t₂, g t x) = w x * ρ t₂ x - w x * ρ t₁ x := by
    intro x
    have hderiv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun s ↦ w x * ρ s x) (g t x) t :=
      fun t ht ↦ ((hρ_diff x t ht).hasDerivAt).const_mul (w x)
    have hg_cont_t : Continuous (fun t : ℝ ↦ g t x) :=
      continuous_const.mul (hdρ_cont.comp (continuous_id.prodMk continuous_const))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont_t.intervalIntegrable t₁ t₂)
  let R : ℝ := max |t₁| |t₂| + 1
  let ψ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, by positivity, by linarith⟩
  let F : ℝ × Space d → ℝ := fun p ↦ ψ p.1 * (w p.2 * deriv (fun s ↦ ρ s p.2) p.1)
  have hF_cont : Continuous F :=
    (ψ.continuous.comp continuous_fst).mul ((hw_cont.comp continuous_snd).mul hdρ_cont)
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.isCompact.prod hK) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hψ_ne : ψ p.1 ≠ 0 := fun h0 ↦ hp (by simp [F, h0])
    have hd_ne : deriv (fun s ↦ ρ s p.2) p.1 ≠ 0 := fun h0 ↦ hp (by simp [F, h0])
    refine ⟨subset_tsupport ψ (Function.mem_support.2 hψ_ne), ?_⟩
    by_contra hxK
    exact hd_ne (hdρ_zero hxK p.1)
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hF_cont.integrable_of_hasCompactSupport hF_supp
  have hg_int : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict (Set.uIoc t₁ t₂)).prod MeasureTheory.volume) := by
    rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
    refine hF_int.integrableOn.congr_fun (fun p hp ↦ ?_)
      (measurableSet_uIoc.prod MeasurableSet.univ)
    have hp_icc : p.1 ∈ Set.uIcc t₁ t₂ := Set.uIoc_subset_uIcc hp.1
    have hball : p.1 ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le]
      have h1a := neg_abs_le t₁
      have h1b := le_abs_self t₁
      have h2a := neg_abs_le t₂
      have h2b := le_abs_self t₂
      have hm1 : |t₁| ≤ max |t₁| |t₂| := le_max_left _ _
      have hm2 : |t₂| ≤ max |t₁| |t₂| := le_max_right _ _
      rcases le_total t₁ t₂ with hle | hle
      · rw [Set.uIcc_of_le hle] at hp_icc
        exact ⟨by linarith [hp_icc.1], by linarith [hp_icc.2]⟩
      · rw [Set.uIcc_comm, Set.uIcc_of_le hle] at hp_icc
        exact ⟨by linarith [hp_icc.1], by linarith [hp_icc.2]⟩
    have hψ1 : ψ p.1 = 1 := ψ.one_of_mem_closedBall hball
    simp [Function.uncurry, g, F, hψ1]
  have hi_int : IntervalIntegrable (fun t ↦ ∫ x : Space d, g t x) MeasureTheory.volume t₁ t₂ :=
    intervalIntegrable_iff.2 <| by
      simpa [MeasureTheory.IntegrableOn] using hg_int.integral_prod_left
  refine ⟨hi_int, ?_⟩
  rw [← MeasureTheory.integral_sub (hint_wρ t₂ Set.right_mem_uIcc) (hint_wρ t₁ Set.left_mem_uIcc)]
  simp_rw [← hftc]
  exact (MeasureTheory.intervalIntegral_integral_swap hg_int).symm

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t₁ t₂ : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume t₁ t₂) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume t₁ t₂ ∧
      (∫ t in t₁..t₂, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in t₁..t₂, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a s ha ih =>
    have ha_int : IntervalIntegrable (f a) MeasureTheory.volume t₁ t₂ :=
      hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hcongr : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hcongr]
    exact ⟨ha_int.add hs_int,
      by rw [intervalIntegral.integral_add ha_int hs_int, Finset.sum_insert ha, hs_eq]⟩

private lemma weighted_integral_const_of_deriv_integral_zero {d : ℕ}
    (ρ : ℝ → Space d → ℝ) (w : Space d → ℝ) (t₁ t₂ : ℝ)
    (hw_cont : Continuous w)
    (hρ_cont : ∀ t ∈ Set.uIcc t₁ t₂, Continuous (ρ t))
    (hρ_diff : ∀ x : Space d, ∀ t ∈ Set.uIcc t₁ t₂, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hdρ_cont : Continuous (fun p : ℝ × Space d ↦ deriv (fun s ↦ ρ s p.2) p.1))
    (hρ_supp : ∃ K : Set (Space d), IsCompact K ∧ ∀ s : ℝ, Function.support (ρ s) ⊆ K)
    (hw_van : ∀ t ∈ Set.uIcc t₁ t₂, (∫ x : Space d, w x * deriv (fun s ↦ ρ s x) t) = 0) :
    (∫ x : Space d, w x * ρ t₂ x) = ∫ x : Space d, w x * ρ t₁ x := by
  refine sub_eq_zero.1 ?_
  rw [(integral_sub_eq_intervalIntegral_deriv ρ w t₁ t₂
    hw_cont hρ_cont hρ_diff hdρ_cont hρ_supp).2]
  have hcongr : Set.EqOn
      (fun t ↦ ∫ x : Space d, w x * deriv (fun s ↦ ρ s x) t) (fun _ ↦ (0 : ℝ))
      (Set.uIcc t₁ t₂) := fun t ht ↦ hw_van t ht
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- **Integrated time-constancy of total charge and total dipole moment**: for a differentiable
spacetime charge density $\rho$ supported in a compact spatial region $K$ and a compactly supported
$C^2$ tensor current $J$ satisfying $\partial_t \rho + \partial_i \partial_j J^{ij} = 0$, both the
total monopole charge $\int \rho(t,x)\,dx$ and every component of the total dipole moment
$\int x^k \rho(t,x)\,dx$ are equal at times $t_1$ and $t_2$. -/
theorem spacetime_continuity_charge_and_dipole_const {d : ℕ}
    (ρ : ℝ → Space d → ℝ) (J : ℝ → Space d → Tensor d 2) (t₁ t₂ : ℝ)
    (hcont : IsSpacetimeDipoleContinuity ρ J)
    (hρ_cont : ∀ t ∈ Set.uIcc t₁ t₂, Continuous (ρ t))
    (hρ_diff : ∀ x : Space d, ∀ t ∈ Set.uIcc t₁ t₂, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hdρ_cont : Continuous (fun p : ℝ × Space d ↦ deriv (fun s ↦ ρ s p.2) p.1))
    (hρ_supp : ∃ K : Set (Space d), IsCompact K ∧ ∀ s : ℝ, Function.support (ρ s) ⊆ K)
    (hJ_smooth : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ J t x ![i, j]))
    (hJ_supp : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i j : Fin d,
      HasCompactSupport (fun x ↦ J t x ![i, j])) :
    ((∫ x : Space d, ρ t₂ x) = ∫ x : Space d, ρ t₁ x) ∧
      (∀ k : Fin d, (∫ x : Space d, x.ofLp k * ρ t₂ x) = ∫ x : Space d, x.ofLp k * ρ t₁ x) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have h1 := weighted_integral_const_of_deriv_integral_zero ρ (fun _ ↦ 1) t₁ t₂
      continuous_const hρ_cont hρ_diff hdρ_cont hρ_supp fun t ht ↦ by
        simpa using (continuity_charge_and_dipole_conserved
          (fun x ↦ deriv (fun s ↦ ρ s x) t) (J t)
          (isDipoleContinuity_deriv_of_spacetime hcont t)
          (hJ_smooth t ht) (hJ_supp t ht)).1
    simpa using h1
  · exact weighted_integral_const_of_deriv_integral_zero ρ (fun x ↦ x.ofLp k) t₁ t₂
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous hρ_cont hρ_diff hdρ_cont hρ_supp fun t ht ↦
        (continuity_charge_and_dipole_conserved
          (fun x ↦ deriv (fun s ↦ ρ s x) t) (J t)
          (isDipoleContinuity_deriv_of_spacetime hcont t)
          (hJ_smooth t ht) (hJ_supp t ht)).2 k

/-! ### 3. General Gauss-law matter continuity equations and multipole conservation -/

/-- Generalized spacetime continuity equation $\partial_t \rho^a(t,x) + (D_Y J(t))^a(x) = 0$
associated to an arbitrary `GaussKernel` $Y$. -/
def IsGeneralGaussContinuity {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (ρ : ℝ → Space d → Fin nS → ℝ) (J : ℝ → Space d → Fin nR → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Space d) (a : Fin nS),
    deriv (fun s ↦ ρ s x a) t + gaussLawOp Y (J t) x a = 0

theorem isGeneralGaussContinuity_iff {d k nR nS : ℕ} {Y : GaussKernel d k nR nS}
    {ρ : ℝ → Space d → Fin nS → ℝ} {J : ℝ → Space d → Fin nR → ℝ} :
    IsGeneralGaussContinuity Y ρ J ↔
      ∀ (t : ℝ) (x : Space d) (a : Fin nS),
        deriv (fun s ↦ ρ s x a) t + gaussLawOp Y (J t) x a = 0 := by
  unfold IsGeneralGaussContinuity; rfl

/-- Under `IsGeneralGaussContinuity Y ρ J`, every conserved multipole projector
`IsConservedMomentProjector Y P` has vanishing instantaneous moment rate
`chargeMoment Set.univ P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) = 0`. -/
theorem general_continuity_conserved_moment_rate {d k l nR nS : ℕ}
    {Y : GaussKernel d k nR nS} {P : (Fin l → Fin d) → Fin nS → ℝ}
    (hP : IsConservedMomentProjector Y P)
    {ρ : ℝ → Space d → Fin nS → ℝ} {J : ℝ → Space d → Fin nR → ℝ}
    (hcont : IsGeneralGaussContinuity Y ρ J) (t : ℝ)
    (hJ_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ J t x A))
    (hJ_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ J t x A)) :
    chargeMoment Set.univ P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) = 0 := by
  have hpt : ∀ (x : Space d) (a : Fin nS),
      deriv (fun s ↦ ρ s x a) t = -gaussLawOp Y (J t) x a :=
    fun x a ↦ by linarith [isGeneralGaussContinuity_iff.1 hcont t x a]
  have hmoment0 := (isConservedMomentProjector_iff.1 hP).2.2 (J t) hJ_smooth hJ_supp
  have heq : chargeMoment Set.univ P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) =
      -chargeMoment Set.univ P (gaussLawOp Y (J t)) := by
    simp only [chargeMoment_apply, hpt, mul_neg, MeasureTheory.integral_neg,
      Finset.sum_neg_distrib]
  rw [heq, hmoment0, neg_zero]

/-- **Integrated time-constancy for general Gauss-law continuity equations**: under
`IsGeneralGaussContinuity Y ρ J`, every conserved multipole moment `IsConservedMomentProjector Y P`
satisfies `chargeMoment Set.univ P (ρ t₂) = chargeMoment Set.univ P (ρ t₁)`. -/
theorem general_continuity_conserved_moment_const {d k l nR nS : ℕ}
    {Y : GaussKernel d k nR nS} {P : (Fin l → Fin d) → Fin nS → ℝ}
    (hP : IsConservedMomentProjector Y P)
    {ρ : ℝ → Space d → Fin nS → ℝ} {J : ℝ → Space d → Fin nR → ℝ} (t₁ t₂ : ℝ)
    (hcont : IsGeneralGaussContinuity Y ρ J)
    (hρ_cont : ∀ t ∈ Set.uIcc t₁ t₂, ∀ a : Fin nS, Continuous (fun x ↦ ρ t x a))
    (hρ_diff : ∀ (x : Space d) (a : Fin nS),
      ∀ t ∈ Set.uIcc t₁ t₂, DifferentiableAt ℝ (fun s ↦ ρ s x a) t)
    (hdρ_cont : ∀ a : Fin nS,
      Continuous (fun p : ℝ × Space d ↦ deriv (fun s ↦ ρ s p.2 a) p.1))
    (hρ_supp : ∃ K : Set (Space d), IsCompact K ∧
      ∀ (s : ℝ) (a : Fin nS), Function.support (fun x ↦ ρ s x a) ⊆ K)
    (hJ_smooth : ∀ t ∈ Set.uIcc t₁ t₂, ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ J t x A))
    (hJ_supp : ∀ t ∈ Set.uIcc t₁ t₂, ∀ A : Fin nR, HasCompactSupport (fun x ↦ J t x A)) :
    chargeMoment Set.univ P (ρ t₂) = chargeMoment Set.univ P (ρ t₁) := by
  rcases hρ_supp with ⟨K, hK, hsupp⟩
  have hmon_cont : ∀ j : Fin l → Fin d, Continuous (coordMonomial j) := fun j ↦ by
    rw [coordMonomial_eq_polyToField]; exact (differentiable_polyToField _).continuous
  have hstep : ∀ (a : Fin nS) (j : Fin l → Fin d),
      IntervalIntegrable
          (fun t ↦ ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t)
          MeasureTheory.volume t₁ t₂ ∧
        (∫ x : Space d, coordMonomial j x * ρ t₂ x a) -
            (∫ x : Space d, coordMonomial j x * ρ t₁ x a) =
          ∫ t in t₁..t₂, ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t :=
    fun a j ↦ integral_sub_eq_intervalIntegral_deriv (fun s x ↦ ρ s x a) (coordMonomial j) t₁ t₂
      (hmon_cont j) (fun t ht ↦ hρ_cont t ht a) (fun x t ht ↦ hρ_diff x a t ht) (hdρ_cont a)
      ⟨K, hK, fun s ↦ hsupp s a⟩
  refine sub_eq_zero.1 ?_
  simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ, ← Finset.sum_sub_distrib]
  have hterm : ∀ (a : Fin nS) (j : Fin l → Fin d),
      P j a * (∫ x : Space d, coordMonomial j x * ρ t₂ x a) -
        P j a * (∫ x : Space d, coordMonomial j x * ρ t₁ x a) =
      ∫ t in t₁..t₂, P j a * ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t := by
    intro a j
    rw [← mul_sub, (hstep a j).2, ← intervalIntegral.integral_const_mul]
  simp_rw [hterm]
  have hsum_j : ∀ a : Fin nS,
      IntervalIntegrable
          (fun t ↦ ∑ j : Fin l → Fin d,
            P j a * ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t)
          MeasureTheory.volume t₁ t₂ ∧
        (∫ t in t₁..t₂,
          ∑ j : Fin l → Fin d,
            P j a * ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t) =
        ∑ j : Fin l → Fin d,
          ∫ t in t₁..t₂, P j a * ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t :=
    fun a ↦ intervalIntegral_sum Finset.univ _ t₁ t₂ fun j _ ↦ (hstep a j).1.const_mul (P j a)
  simp_rw [← fun a ↦ (hsum_j a).2]
  rw [← (intervalIntegral_sum Finset.univ _ t₁ t₂ fun a _ ↦ (hsum_j a).1).2]
  have hcongr : Set.EqOn
      (fun t ↦ ∑ a : Fin nS, ∑ j : Fin l → Fin d,
        P j a * ∫ x : Space d, coordMonomial j x * deriv (fun s ↦ ρ s x a) t)
      (fun _ ↦ (0 : ℝ)) (Set.uIcc t₁ t₂) := fun t ht ↦ by
    simpa only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ] using
      general_continuity_conserved_moment_rate hP hcont t (hJ_smooth t ht) (hJ_supp t ht)
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- **Bounded-domain rate law for general Gauss-law continuity equations**: under
`IsGeneralGaussContinuity Y ρ J`, on any bounded Lipschitz domain $U \subseteq \mathbb{R}^d$,
the rate of change of any locally conserved multipole moment `IsLocallyConservedMomentProjector Y P`
equals minus the boundary surface-flux integral of $J(t)$. -/
theorem general_continuity_domain_moment_rate {d k l nR nS : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    {Y : GaussKernel d k nR nS} {P : (Fin l → Fin d) → Fin nS → ℝ}
    (hP : IsLocallyConservedMomentProjector Y P)
    {ρ : ℝ → Space d → Fin nS → ℝ} {J : ℝ → Space d → Fin nR → ℝ}
    (hcont : IsGeneralGaussContinuity Y ρ J) (t : ℝ)
    (hJ_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ J t x A)) :
    chargeMoment U P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) =
      -domainBoundaryFlux U (gaussLawMomentFluxField Y P (J t)) := by
  have hpt : ∀ (x : Space d) (a : Fin nS),
      deriv (fun s ↦ ρ s x a) t = -gaussLawOp Y (J t) x a :=
    fun x a ↦ by linarith [isGeneralGaussContinuity_iff.1 hcont t x a]
  have hmoment := (isLocallyConservedMomentProjector_iff.1 hP).2.2 U hU (J t) hJ_smooth
  have heq : chargeMoment U P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) =
      -chargeMoment U P (gaussLawOp Y (J t)) := by
    simp only [chargeMoment_apply, hpt, mul_neg, MeasureTheory.integral_neg,
      Finset.sum_neg_distrib]
  rw [heq, hmoment]

/-- In positive spatial dimension $d > 0$, any conserved multipole projector
`IsConservedMomentProjector Y P` satisfies the bounded-domain surface-flux rate law under
`IsGeneralGaussContinuity Y ρ J`. -/
theorem general_continuity_domain_moment_rate_of_conserved {d k l nR nS : ℕ} (hd : 0 < d)
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    {Y : GaussKernel d k nR nS} {P : (Fin l → Fin d) → Fin nS → ℝ}
    (hP : IsConservedMomentProjector Y P)
    {ρ : ℝ → Space d → Fin nS → ℝ} {J : ℝ → Space d → Fin nR → ℝ}
    (hcont : IsGeneralGaussContinuity Y ρ J) (t : ℝ)
    (hJ_smooth : ∀ A : Fin nR, ContDiff ℝ k (fun x ↦ J t x A)) :
    chargeMoment U P (fun x a ↦ deriv (fun s ↦ ρ s x a) t) =
      -domainBoundaryFlux U (gaussLawMomentFluxField Y P (J t)) :=
  general_continuity_domain_moment_rate hU
    ((isLocallyConservedMomentProjector_iff_isConservedMomentProjector hd Y P).2 hP)
    hcont t hJ_smooth

end Papers.arxiv_2410_11678

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10436.PotentialConvergence
public import Papers.arxiv_2410_10436.WeakElasticity

import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Main Convergence Theorems for the Immersed Interface Method in Linear Elasticity

Main convergence theorems for the auxiliary harmonic-elastic correction `v_p` (Theorem 1,
`\label{Th_v_v_h}`) and the total singularity-removal displacement `u_p = u^*_p + v_p`
(Theorem 2, `\label{Th_u_u_h}`), together with second-order (`O(h^2)`) corollaries for 2D
polygonal midpoint and 3D triangulated centroid quadrature
(`sn-article.tex`).

## Main declarations

* Auxiliary convergence (`\label{Th_v_v_h}`):
  `Papers.arxiv_2410_10436.sobolevH1VecFun`,
  `Papers.arxiv_2410_10436.theorem1_aux_convergence_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.theorem1_aux_convergence_paperGreenTensor`.
* Total displacement convergence (`\label{Th_u_u_h}`):
  `Papers.arxiv_2410_10436.theorem2_total_convergence_kelvinGreenTensor`,
  `Papers.arxiv_2410_10436.theorem2_total_convergence_paperGreenTensor`,
  `Papers.arxiv_2410_10436.theorem2_total_convergence_polygonMidpoint_2d`,
  `Papers.arxiv_2410_10436.theorem2_total_convergence_triangleCentroid_3d`.

## Source correspondence

Cites `sn-article.tex`:
* `\label{Th_v_v_h}` (lines 445--477) — `theorem1_aux_convergence_kelvinGreenTensor`,
  `theorem1_aux_convergence_paperGreenTensor`.
* `\label{Th_u_u_h}` (lines 480--496) — `theorem2_total_convergence_kelvinGreenTensor`,
  `theorem2_total_convergence_paperGreenTensor`,
  `theorem2_total_convergence_polygonMidpoint_2d`,
  `theorem2_total_convergence_triangleCentroid_3d`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2410_10436/ErrataAndWitnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Pointwise Representative and `L²(Ω_δ)` Norm Bounds for `SobolevH1Vec` -/

section SobolevSubdomainNorm

/-- Pointwise vector-field representative `x ↦ (W1p.value (u i) x)_i` of a Sobolev vector field
`u ∈ H¹(Ω; ℝ^d)`. -/
def sobolevH1VecFun {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ TauCeti.W1p.value (u i) x

theorem sobolevH1VecFun_def {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevH1VecFun u x = WithLp.toLp 2 fun i : Fin d ↦ TauCeti.W1p.value (u i) x := by rfl

@[simp]
theorem sobolevH1VecFun_apply {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sobolevH1VecFun u x i = TauCeti.W1p.value (u i) x := by rfl

/-- Coordinatewise `μ_∂`-a.e. boundary trace equality `γ(v) = g` on `∂Ω`. -/
def HasSurfaceTraceEq {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : TauCeti.PDE.SobolevH1Vec Ω)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i =ᵐ[
    TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
    fun x ↦ g x i

theorem hasSurfaceTraceEq_def {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : TauCeti.PDE.SobolevH1Vec Ω)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasSurfaceTraceEq hd hLip v g ↔
      ∀ i : Fin d, TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ g x i := by
  rfl

/-- Homogeneous Navier--Lamé weak interior condition `a(v, φ) = 0` for all `φ ∈ H¹₀(Ω; ℝ^d)`. -/
def IsHomogeneousAuxElasticField {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (E ν : ℝ) (v : TauCeti.PDE.SobolevH1Vec Ω) : Prop :=
  ∀ φ : TauCeti.PDE.SobolevH10Vec Ω,
    TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν) v
      (TauCeti.PDE.sobolevH10VecInclL φ) = 0

theorem isHomogeneousAuxElasticField_def {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (E ν : ℝ) (v : TauCeti.PDE.SobolevH1Vec Ω) :
    IsHomogeneousAuxElasticField E ν v ↔
      ∀ φ : TauCeti.PDE.SobolevH10Vec Ω,
        TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν) v
          (TauCeti.PDE.sobolevH10VecInclL φ) = 0 := by
  rfl

/-- `L²(S; ℝ^d)` norm `(∫ x in S, ‖f x‖^2)^{1/2}` of a vector field `f : ℝ^d → ℝ^d`. -/
def subdomainL2NormVec {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∫ x in S, ‖f x‖ ^ 2)

theorem subdomainL2NormVec_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    subdomainL2NormVec S f = Real.sqrt (∫ x in S, ‖f x‖ ^ 2) := by rfl

/-- `L²(S; ℝ^d)` norm of a Sobolev vector field `u ∈ H¹(Ω; ℝ^d)` on `S ⊆ Ω`. -/
def subdomainSobolevL2Norm {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (EuclideanSpace ℝ (Fin d))) (u : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  subdomainL2NormVec S (sobolevH1VecFun u)

theorem subdomainSobolevL2Norm_def {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (EuclideanSpace ℝ (Fin d))) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    subdomainSobolevL2Norm S u = Real.sqrt (∫ x in S, ‖sobolevH1VecFun u x‖ ^ 2) := by rfl

private lemma integrableOn_norm_sobolevH1VecFun_sq {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.PDE.SobolevH1Vec Ω)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn (fun x ↦ ‖sobolevH1VecFun u x‖ ^ 2) S volume := by
  have hcoord : ∀ i : Fin d,
      IntegrableOn (fun x ↦ (TauCeti.W1p.value (u i) x) ^ 2) S volume := fun i ↦ by
    have hi_Ω : Integrable (fun x ↦ ‖(TauCeti.W1p.value (u i) : _ → ℝ) x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have h := (MeasureTheory.Lp.memLp (TauCeti.W1p.value (u i))).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
      simpa [Real.rpow_natCast] using h
    have hi_sq : IntegrableOn (fun x ↦ (TauCeti.W1p.value (u i) x) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
      change Integrable _ _
      simpa only [Real.norm_eq_abs, sq_abs] using hi_Ω
    exact hi_sq.mono_set hS_sub
  have heq : (fun x ↦ ‖sobolevH1VecFun u x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, (TauCeti.W1p.value (u i) x) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]; exact integrable_finsetSum _ fun i _ ↦ hcoord i

private lemma sqrt_setIntegral_norm_sobolevH1VecFun_sq_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.PDE.SobolevH1Vec Ω)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    subdomainSobolevL2Norm S u ≤ ‖u‖ := by
  rw [subdomainSobolevL2Norm_def]
  have hint_Ω := integrableOn_norm_sobolevH1VecFun_sq u Subset.rfl
  have hmono : (∫ x in S, ‖sobolevH1VecFun u x‖ ^ 2) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖sobolevH1VecFun u x‖ ^ 2 :=
    setIntegral_mono_set hint_Ω (ae_of_all _ fun _ ↦ sq_nonneg _) hS_sub.eventuallySubset
  have hΩ_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖sobolevH1VecFun u x‖ ^ 2) =
      ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2 := by
    have heq : (fun x ↦ ‖sobolevH1VecFun u x‖ ^ 2) =
        fun x ↦ ∑ i : Fin d, (TauCeti.W1p.value (u i) x) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq, integral_finsetSum _ fun i _ ↦ by
      have hi_Ω : Integrable (fun x ↦ ‖(TauCeti.W1p.value (u i) : _ → ℝ) x‖ ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        have h := (MeasureTheory.Lp.memLp (TauCeti.W1p.value (u i))).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
        simpa [Real.rpow_natCast] using h
      change Integrable _ _
      simpa only [Real.norm_eq_abs, sq_abs] using hi_Ω]
    rw [TauCeti.PDE.norm_sobolevH1VecValueL_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hsq : (∫ x in S, ‖sobolevH1VecFun u x‖ ^ 2) ≤ ‖u‖ ^ 2 :=
    hmono.trans (hΩ_eq.trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.PDE.norm_sobolevH1VecValueL_le u) 2))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg u))

private lemma sqrt_setIntegral_norm_add_sq_le_two_mul {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sq : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) S volume)
    (hg_sq : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) S volume) :
    subdomainL2NormVec S (fun x ↦ f x + g x) ≤
      Real.sqrt 2 * (subdomainL2NormVec S f + subdomainL2NormVec S g) := by
  simp only [subdomainL2NormVec_def]
  have hpwise : ∀ x, ‖f x + g x‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := fun x ↦ by
    have htri := norm_add_le (f x) (g x)
    have hsq : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  have hint_rhs : IntegrableOn (fun x ↦ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) S volume :=
    (hf_sq.add hg_sq).const_mul 2
  have hmono : (∫ x in S, ‖f x + g x‖ ^ 2) ≤
      2 * ((∫ x in S, ‖f x‖ ^ 2) + (∫ x in S, ‖g x‖ ^ 2)) := by
    calc (∫ x in S, ‖f x + g x‖ ^ 2)
        ≤ ∫ x in S, 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_rhs
            (ae_of_all _ hpwise)
      _ = 2 * ((∫ x in S, ‖f x‖ ^ 2) + (∫ x in S, ‖g x‖ ^ 2)) := by
          rw [integral_const_mul, integral_add hf_sq hg_sq]
  have hf_nn : 0 ≤ ∫ x in S, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∫ x in S, ‖g x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : (∫ x in S, ‖f x‖ ^ 2) + (∫ x in S, ‖g x‖ ^ 2) ≤
      (Real.sqrt (∫ x in S, ‖f x‖ ^ 2) + Real.sqrt (∫ x in S, ‖g x‖ ^ 2)) ^ 2 := by
    have h1 := Real.sq_sqrt hf_nn
    have h2 := Real.sq_sqrt hg_nn
    nlinarith [Real.sqrt_nonneg (∫ x in S, ‖f x‖ ^ 2), Real.sqrt_nonneg (∫ x in S, ‖g x‖ ^ 2)]
  calc Real.sqrt (∫ x in S, ‖f x + g x‖ ^ 2)
      ≤ Real.sqrt (2 * (Real.sqrt (∫ x in S, ‖f x‖ ^ 2) +
          Real.sqrt (∫ x in S, ‖g x‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_left hsum_le zero_le_two))
    _ = Real.sqrt 2 * (Real.sqrt (∫ x in S, ‖f x‖ ^ 2) + Real.sqrt (∫ x in S, ‖g x‖ ^ 2)) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))]

end SobolevSubdomainNorm

/-! ### 2. Theorem 1 (`\label{Th_v_v_h}`): Auxiliary Convergence `‖v - v_h‖_{L²(Ω_δ)} ≤ K h^r` -/

section Theorem1Auxiliary

private lemma frontier_disjoint_and_compact_neighborhood {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ K₀ : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀ ∧
      K₀ ⊆ Γᶜ ∧
      Disjoint K₀ Γ := by
  have hfr_closed : IsClosed (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := isClosed_frontier
  have hfr_cpt : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset hfr_closed frontier_subset_closure
  have hfr_disj : Disjoint (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ := by
    rw [Set.disjoint_left]; intro x hx hxΓ
    have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := hΓ_sub hxΓ
    have hnot : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa [Ω.isOpen.interior_eq] using hx.2
    exact hnot hxΩ
  obtain ⟨U_fr, V_fr, hUfr_open, _, hfr_U, hΓ_V, hdisjU⟩ :=
    normal_separation hfr_closed hΓ_cpt.isClosed hfr_disj
  have hUfr_compl : U_fr ⊆ Γᶜ := subset_compl_iff_disjoint_right.mpr (hdisjU.mono_right hΓ_V)
  obtain ⟨K₀, hK₀_cpt, hfr_int, hK₀_U⟩ := exists_compact_between hfr_cpt hUfr_open hfr_U
  have hK₀_compl : K₀ ⊆ Γᶜ := hK₀_U.trans hUfr_compl
  exact ⟨K₀, hK₀_cpt, hfr_int, hK₀_compl, subset_compl_iff_disjoint_right.mp hK₀_compl⟩

private lemma theorem1_aux_convergence_kernel.{u} {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C δ : ℝ}
    (hcdU : ContDiffOn ℝ 1 (uStar G Γ Q n) Γᶜ)
    (hcdH : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)},
      (∀ j ∈ s, node j ∈ Γ) → ContDiffOn ℝ ⊤ (uStarH G s w node Q n) Γᶜ)
    (hval_all : ∀ {K₁ : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K₁ → Disjoint K₁ Γ →
      ∃ C₂ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
        {node : ι → EuclideanSpace ℝ (Fin d)},
        IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r)
    (hfderiv_all : ∀ {K₁ : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K₁ → Disjoint K₁ Γ →
      ∃ C₂' > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
        {node : ι → EuclideanSpace ℝ (Fin d)},
        IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
          ‖fderiv ℝ (fun z ↦ uStarH G s w node Q n z - uStar G Γ Q n z) x‖ ≤ C₂' * h ^ r) :
    ∃ K > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
      HasSurfaceTraceEq hd hLip v (fun x ↦ -uStar G Γ Q n x) →
      IsHomogeneousAuxElasticField E ν v →
      HasSurfaceTraceEq hd hLip vh (fun x ↦ -uStarH G s w node Q n x) →
      IsHomogeneousAuxElasticField E ν vh →
      ‖v - vh‖ ≤ K * h ^ r ∧
        subdomainSobolevL2Norm (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ) (v - vh) ≤
          K * h ^ r := by
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1
  obtain ⟨K₀, hK₀_cpt, hfr_int, hK₀_compl, hK₀_disj⟩ :=
    frontier_disjoint_and_compact_neighborhood hΩ_bdd hΓ_cpt hΓ_sub
  obtain ⟨C₁, hC₁, hval⟩ := hval_all hK₀_cpt hK₀_disj
  obtain ⟨C₂, hC₂, hfder⟩ := hfderiv_all hK₀_cpt hK₀_disj
  obtain ⟨C_sol, hCsol, hsol⟩ := lemma1_existsUnique_weakAuxElasticSolution_of_contDiffOn
    hd hd3 hLip hE hν_low hν_high hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl
  let C_max : ℝ := max C₁ C₂
  have hCmax : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_sol * C_max, mul_pos hCsol hCmax,
    fun {ι h s w node} hq v vh hv_tr hv_eq hvh_tr hvh_eq ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ uStar G Γ Q n x - uStarH G s w node Q n x
  have hψ_cd : ContDiffOn ℝ 1 ψ Γᶜ :=
    hcdU.sub ((hcdH (s := s) (w := w) (node := node) (fun j hj ↦ hq.node_mem hj)).of_le
      (by simp))
  let B : ℝ := C_max * h ^ r
  have hB : 0 ≤ B := mul_nonneg hCmax.le (Real.rpow_nonneg hq.nonneg_h r)
  have hψB : ∀ x ∈ K₀, ‖ψ x‖ ≤ B ∧ ‖fderiv ℝ ψ x‖ ≤ B := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h1 : ‖ψ x‖ = ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ := norm_sub_rev _ _
      rw [h1]
      exact (hval hq x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (Real.rpow_nonneg hq.nonneg_h r))
    · have hfun : ψ = -(fun z ↦ uStarH G s w node Q n z - uStar G Γ Q n z) := by
        ext z; simp [ψ]
      have h2 : ‖fderiv ℝ ψ x‖ =
          ‖fderiv ℝ (fun z ↦ uStarH G s w node Q n z - uStar G Γ Q n z) x‖ := by
        rw [hfun, fderiv_neg, norm_neg]
      rw [h2]
      exact (hfder hq x hx).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (Real.rpow_nonneg hq.nonneg_h r))
  obtain ⟨_, hw₀_prop⟩ := hsol hB hψ_cd hψB
  have hdiff_sol : IsWeakAuxElasticSolution hd hLip E ν
      (-TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
        (cutoffExtensionH1Vec hLip hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl hψ_cd))
      (v - vh) := by
    rw [isWeakAuxElasticSolution_def]
    refine ⟨?_, fun φ ↦ ?_⟩
    · refine PiLp.ext fun i ↦ MeasureTheory.Lp.ext ?_
      have hmap : TauCeti.PDE.vecFrontierTraceEuclidL hd hLip (v - vh) i =
          TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i -
            TauCeti.PDE.vecFrontierTraceEuclidL hd hLip vh i := by
        rw [map_sub, PiLp.sub_apply]
      have hneg_lp : (-TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
          (cutoffExtensionH1Vec hLip hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl hψ_cd)) i =
          -(TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
            (cutoffExtensionH1Vec hLip hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl hψ_cd) i) :=
        PiLp.neg_apply _ _ i
      rw [hmap, hneg_lp]
      filter_upwards [MeasureTheory.Lp.coeFn_sub
          (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i)
          (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip vh i),
        MeasureTheory.Lp.coeFn_neg
          (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
            (cutoffExtensionH1Vec hLip hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl hψ_cd) i),
        hv_tr i, hvh_tr i,
        cutoffExtensionH1Vec_trace_ae hd hLip hΓ_cpt.isClosed.isOpen_compl hfr_int hK₀_compl
          hψ_cd i] with x hx1 hx2 hx3 hx4 hx5
      rw [hx1, Pi.sub_apply, hx3, hx4, hx2, Pi.neg_apply, hx5]
      simp only [ψ, PiLp.sub_apply, PiLp.neg_apply]; ring
    · rw [map_sub, sub_apply, hv_eq φ, hvh_eq φ, sub_self]
  have hnorm_H1 : ‖v - vh‖ ≤ C_sol * C_max * h ^ r := by
    calc ‖v - vh‖ ≤ C_sol * B := (hw₀_prop (v - vh) hdiff_sol).2
      _ = C_sol * C_max * h ^ r := by dsimp only [B]; ring
  refine ⟨hnorm_H1, ?_⟩
  exact (sqrt_setIntegral_norm_sobolevH1VecFun_sq_le (v - vh)
    (omegaDelta_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ)).trans hnorm_H1

/-- **Theorem 1 (`\label{Th_v_v_h}`, true Kelvin Green's tensor)**: on a bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`) containing a compact interface `Γ`, if `v, v_h ∈ H¹(Ω; ℝ^d)` solve
the auxiliary weak elasticity problems `(WF_{v})` and `(WF_{v_h})` with boundary traces `-u^*` and
`-u_h^*`, then there exists `K > 0` independent of the mesh `h` such that
`‖v - v_h‖_{H¹(Ω)} ≤ K h^r` and `‖v - v_h‖_{L²(Ω_δ)} ≤ K h^r`. -/
theorem theorem1_aux_convergence_kelvinGreenTensor.{u} {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    {k : ℕ} {r C δ : ℝ} :
    ∃ K > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
      HasSurfaceTraceEq hd hLip v (fun x ↦ -uStar (kelvinGreenTensor d E ν) Γ Q n x) →
      IsHomogeneousAuxElasticField E ν v →
      HasSurfaceTraceEq hd hLip vh (fun x ↦ -uStarH (kelvinGreenTensor d E ν) s w node Q n x) →
      IsHomogeneousAuxElasticField E ν vh →
      ‖v - vh‖ ≤ K * h ^ r ∧
        subdomainSobolevL2Norm (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ) (v - vh) ≤
          K * h ^ r :=
  theorem1_aux_convergence_kernel.{u} hd hd3 hLip hE hν_low hν_high hΓ_cpt hΓ_sub
    (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn disjoint_compl_left)
    (fun hnode ↦ contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _ hnode disjoint_compl_left)
    (fun hK₁ hdisj ↦
      exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor E ν hΓ_cpt hQn hK₁ hdisj)
    (fun hK₁ hdisj ↦
      exists_const_norm_fderiv_uStarH_sub_uStar_le_kelvinGreenTensor E ν hΓ_cpt hQn hK₁ hdisj)

/-- **Theorem 1 (`\label{Th_v_v_h}`, literal paper Green's tensor)**: on a bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`) containing a compact interface `Γ`, if `v, v_h ∈ H¹(Ω; ℝ^d)` solve
the auxiliary weak elasticity problems `(WF_{v})` and `(WF_{v_h})`, then there exists `K > 0`
independent of the mesh `h` such that `‖v - v_h‖_{H¹(Ω)} ≤ K h^r` and
`‖v - v_h‖_{L²(Ω_δ)} ≤ K h^r`. -/
theorem theorem1_aux_convergence_paperGreenTensor.{u} {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    {k : ℕ} {r C δ : ℝ} :
    ∃ K > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
      HasSurfaceTraceEq hd hLip v (fun x ↦ -uStar (paperGreenTensor d E ν) Γ Q n x) →
      IsHomogeneousAuxElasticField E ν v →
      HasSurfaceTraceEq hd hLip vh (fun x ↦ -uStarH (paperGreenTensor d E ν) s w node Q n x) →
      IsHomogeneousAuxElasticField E ν vh →
      ‖v - vh‖ ≤ K * h ^ r ∧
        subdomainSobolevL2Norm (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ) (v - vh) ≤
          K * h ^ r :=
  theorem1_aux_convergence_kernel.{u} hd hd3 hLip hE hν_low hν_high hΓ_cpt hΓ_sub
    (contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn disjoint_compl_left)
    (fun hnode ↦ contDiffOn_uStarH_paperGreenTensor E ν _ _ _ hnode disjoint_compl_left)
    (fun hK₁ hdisj ↦
      exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor E ν hΓ_cpt hQn hK₁ hdisj)
    (fun hK₁ hdisj ↦
      exists_const_norm_fderiv_uStarH_sub_uStar_le_paperGreenTensor E ν hΓ_cpt hQn hK₁ hdisj)

end Theorem1Auxiliary

/-! ### 3. Theorem 2 (`\label{Th_u_u_h}`): Total Singularity-Removal Convergence -/

section Theorem2Total

private lemma integrableOn_uStarH_sub_uStar_norm_sq {d : ℕ} {ι : Type*}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)} {δ B : ℝ}
    (hS_meas : MeasurableSet (omegaDelta Ω Γ δ))
    (hcont : ContinuousOn (fun x ↦ uStarH G s w node Q n x - uStar G Γ Q n x)
      (omegaDelta Ω Γ δ))
    (hpt : ∀ x ∈ omegaDelta Ω Γ δ, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ B) :
    IntegrableOn (fun x ↦ ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2)
      (omegaDelta Ω Γ δ) volume := by
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ B ^ 2)
      (omegaDelta Ω Γ δ) volume :=
    integrableOn_const (hs := (hΩ_bdd.subset (omegaDelta_subset Ω Γ δ)).measure_lt_top.ne)
  refine hint_c.mono' ((hcont.norm.pow 2).aestronglyMeasurable hS_meas) ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2

private lemma sobolevH1VecFun_sub_ae {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u w : TauCeti.PDE.SobolevH1Vec Ω) :
    sobolevH1VecFun (u - w) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ sobolevH1VecFun u x - sobolevH1VecFun w x := by
  have hcoord : ∀ i : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value ((u - w) i) x =
          TauCeti.W1p.value (u i) x - TauCeti.W1p.value (w i) x := by
    intro i
    have hval_ae : TauCeti.W1p.value (u i - w i) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ TauCeti.W1p.value (u i) x - TauCeti.W1p.value (w i) x := by
      rw [sub_eq_add_neg]
      filter_upwards [TauCeti.W1p.value_add_ae (u i) (-w i),
        TauCeti.W1p.value_neg_ae (w i)] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Pi.neg_apply, ← sub_eq_add_neg]
    filter_upwards [hval_ae] with x hx
    rw [PiLp.sub_apply]
    exact hx
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext i
  simp only [sobolevH1VecFun_apply, PiLp.sub_apply]
  exact hx i

/-- **Theorem 2 (`\label{Th_u_u_h}`, true Kelvin Green's tensor)**: for the singularity-removal
solutions `u = u^* + v` and `u_h = u_h^* + v_h` (`\label{eq:u_splitting}`) to `(BVP_{int})` and
`(BVP_{sum})` on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`) and every `δ > 0`, there
exists `C_0 > 0` independent of `h` such that
`‖u_h - u‖_{L²(Ω_δ)} ≤ C_0 h^r`. -/
theorem theorem2_total_convergence_kelvinGreenTensor.{u} {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    {k : ℕ} {r C δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
      HasSurfaceTraceEq hd hLip v (fun x ↦ -uStar (kelvinGreenTensor d E ν) Γ Q n x) →
      IsHomogeneousAuxElasticField E ν v →
      HasSurfaceTraceEq hd hLip vh (fun x ↦ -uStarH (kelvinGreenTensor d E ν) s w node Q n x) →
      IsHomogeneousAuxElasticField E ν vh →
      subdomainL2NormVec (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ)
        (fun x ↦ (uStarH (kelvinGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
          (uStar (kelvinGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) ≤ C₀ * h ^ r := by
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1
  obtain ⟨_, _, Cbar, hCbar, hprop1⟩ := proposition1_uStar_pointwise_and_L2_kelvinGreenTensor
    E ν Ω.isOpen hΩ_bdd hΓ_cpt hQn hδ
  obtain ⟨K, hK, hthm1⟩ := theorem1_aux_convergence_kelvinGreenTensor.{u}
    hd hd3 hLip hE hν_low hν_high hΓ_cpt hΓ_sub hQn (k := k) (r := r) (C := C) (δ := δ)
  refine ⟨Real.sqrt 2 * (Cbar + K), by positivity,
    fun {ι h s w node} hq v vh hv_tr hv_eq hvh_tr hvh_eq ↦ ?_⟩
  let S := omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ
  have hS_meas : MeasurableSet S := measurableSet_omegaDelta Ω.isOpen.measurableSet Γ δ
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    omegaDelta_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ uStarH (kelvinGreenTensor d E ν) s w node Q n x -
      uStar (kelvinGreenTensor d E ν) Γ Q n x
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ sobolevH1VecFun (vh - v) x
  have hsplit_ae :
      (fun x ↦ (uStarH (kelvinGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
        (uStar (kelvinGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) =ᵐ[volume.restrict S]
      fun x ↦ f x + g x :=
    (ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae vh v)).mono fun x hx ↦ by
      dsimp only at hx
      simp only [f, g, hx]
      abel
  have hf_cont : ContinuousOn f S :=
    ((contDiffOn_uStarH_kelvinGreenTensor E ν w Q n (fun j hj ↦ hq.node_mem hj)
        (disjoint_omegaDelta_of_nonneg _ Γ hδ.le)).continuousOn).sub
      ((contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn
        (disjoint_omegaDelta_of_nonneg _ Γ hδ.le)).continuousOn)
  have hf_sq : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) S volume :=
    integrableOn_uStarH_sub_uStar_norm_sq hΩ_bdd hS_meas hf_cont (hprop1 hq).1
  have hg_sq : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) S volume :=
    integrableOn_norm_sobolevH1VecFun_sq (vh - v) hS_sub
  have hg_eq : subdomainL2NormVec S g = subdomainSobolevL2Norm S (v - vh) := by
    rw [subdomainL2NormVec_def, subdomainSobolevL2Norm_def]
    congr 1
    have hae1 := ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae vh v)
    have hae2 := ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae v vh)
    refine integral_congr_ae ((hae1.and hae2).mono fun x ⟨hx1, hx2⟩ ↦ ?_)
    dsimp only at hx1 hx2
    have hneg : sobolevH1VecFun (vh - v) x = -sobolevH1VecFun (v - vh) x := by
      rw [hx1, hx2, neg_sub]
    simp only [g, hneg, norm_neg]
  have hnorm_ae :
      subdomainL2NormVec S
        (fun x ↦ (uStarH (kelvinGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
          (uStar (kelvinGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) =
      subdomainL2NormVec S (fun x ↦ f x + g x) := by
    simp only [subdomainL2NormVec_def]
    congr 1; exact integral_congr_ae (hsplit_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  change subdomainL2NormVec S _ ≤ _
  rw [hnorm_ae]
  calc subdomainL2NormVec S (fun x ↦ f x + g x)
      ≤ Real.sqrt 2 * (subdomainL2NormVec S f + subdomainL2NormVec S g) :=
        sqrt_setIntegral_norm_add_sq_le_two_mul hf_sq hg_sq
    _ ≤ Real.sqrt 2 * (Cbar * h ^ r + K * h ^ r) := by
        rw [hg_eq, subdomainL2NormVec_def]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hprop1 hq).2.1 (hthm1 hq v vh hv_tr hv_eq hvh_tr hvh_eq).2)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (Cbar + K) * h ^ r := by ring

/-- **Theorem 2 (`\label{Th_u_u_h}`, literal paper Green's tensor)**: for the singularity-removal
solutions `u = u^* + v` and `u_h = u_h^* + v_h` (`\label{eq:u_splitting}`) using `paperGreenTensor`
on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`) and every `δ > 0`, there exists `C_0 > 0`
independent of `h` such that `‖u_h - u‖_{L²(Ω_δ)} ≤ C_0 h^r`. -/
theorem theorem2_total_convergence_paperGreenTensor.{u} {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {Γ U : Set (EuclideanSpace ℝ (Fin d))} (hΓ_cpt : IsCompact Γ)
    (hΓ_sub : Γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    {k : ℕ} {r C δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
      HasSurfaceTraceEq hd hLip v (fun x ↦ -uStar (paperGreenTensor d E ν) Γ Q n x) →
      IsHomogeneousAuxElasticField E ν v →
      HasSurfaceTraceEq hd hLip vh (fun x ↦ -uStarH (paperGreenTensor d E ν) s w node Q n x) →
      IsHomogeneousAuxElasticField E ν vh →
      subdomainL2NormVec (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ)
        (fun x ↦ (uStarH (paperGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
          (uStar (paperGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) ≤ C₀ * h ^ r := by
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1
  obtain ⟨_, _, Cbar, hCbar, hprop1⟩ := proposition1_uStar_pointwise_and_L2_paperGreenTensor
    E ν Ω.isOpen hΩ_bdd hΓ_cpt hQn hδ
  obtain ⟨K, hK, hthm1⟩ := theorem1_aux_convergence_paperGreenTensor.{u}
    hd hd3 hLip hE hν_low hν_high hΓ_cpt hΓ_sub hQn (k := k) (r := r) (C := C) (δ := δ)
  refine ⟨Real.sqrt 2 * (Cbar + K), by positivity,
    fun {ι h s w node} hq v vh hv_tr hv_eq hvh_tr hvh_eq ↦ ?_⟩
  let S := omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ
  have hS_meas : MeasurableSet S := measurableSet_omegaDelta Ω.isOpen.measurableSet Γ δ
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    omegaDelta_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ δ
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ uStarH (paperGreenTensor d E ν) s w node Q n x -
      uStar (paperGreenTensor d E ν) Γ Q n x
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ sobolevH1VecFun (vh - v) x
  have hsplit_ae :
      (fun x ↦ (uStarH (paperGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
        (uStar (paperGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) =ᵐ[volume.restrict S]
      fun x ↦ f x + g x :=
    (ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae vh v)).mono fun x hx ↦ by
      dsimp only at hx
      simp only [f, g, hx]
      abel
  have hf_cont : ContinuousOn f S :=
    ((contDiffOn_uStarH_paperGreenTensor E ν w Q n (fun j hj ↦ hq.node_mem hj)
        (disjoint_omegaDelta_of_nonneg _ Γ hδ.le)).continuousOn).sub
      ((contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn
        (disjoint_omegaDelta_of_nonneg _ Γ hδ.le)).continuousOn)
  have hf_sq : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) S volume :=
    integrableOn_uStarH_sub_uStar_norm_sq hΩ_bdd hS_meas hf_cont (hprop1 hq).1
  have hg_sq : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) S volume :=
    integrableOn_norm_sobolevH1VecFun_sq (vh - v) hS_sub
  have hg_eq : subdomainL2NormVec S g = subdomainSobolevL2Norm S (v - vh) := by
    rw [subdomainL2NormVec_def, subdomainSobolevL2Norm_def]
    congr 1
    have hae1 := ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae vh v)
    have hae2 := ae_restrict_of_ae_restrict_of_subset hS_sub (sobolevH1VecFun_sub_ae v vh)
    refine integral_congr_ae ((hae1.and hae2).mono fun x ⟨hx1, hx2⟩ ↦ ?_)
    dsimp only at hx1 hx2
    have hneg : sobolevH1VecFun (vh - v) x = -sobolevH1VecFun (v - vh) x := by
      rw [hx1, hx2, neg_sub]
    simp only [g, hneg, norm_neg]
  have hnorm_ae :
      subdomainL2NormVec S
        (fun x ↦ (uStarH (paperGreenTensor d E ν) s w node Q n x + sobolevH1VecFun vh x) -
          (uStar (paperGreenTensor d E ν) Γ Q n x + sobolevH1VecFun v x)) =
      subdomainL2NormVec S (fun x ↦ f x + g x) := by
    simp only [subdomainL2NormVec_def]
    congr 1; exact integral_congr_ae (hsplit_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  change subdomainL2NormVec S _ ≤ _
  rw [hnorm_ae]
  calc subdomainL2NormVec S (fun x ↦ f x + g x)
      ≤ Real.sqrt 2 * (subdomainL2NormVec S f + subdomainL2NormVec S g) :=
        sqrt_setIntegral_norm_add_sq_le_two_mul hf_sq hg_sq
    _ ≤ Real.sqrt 2 * (Cbar * h ^ r + K * h ^ r) := by
        rw [hg_eq, subdomainL2NormVec_def]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hprop1 hq).2.1 (hthm1 hq v vh hv_tr hv_eq hvh_tr hvh_eq).2)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (Cbar + K) * h ^ r := by ring

/-- **Second-order `O(h²)` convergence for 2D closed polygonal midpoint quadrature**: combines
Lemma 2 (`exists_isForceQuadratureOrder_polygonMidpoint`) with Theorem 2
(`theorem2_total_convergence_kelvinGreenTensor`) to establish `‖u_h - u‖_{L²(Ω_δ)} ≤ C_0 h²`
uniformly across all closed polygonal meshes of `Γ_p` for any unit/bounded normal field `n`. -/
theorem theorem2_total_convergence_polygonMidpoint_2d
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hΓ_cpt : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hΓ_sub : Γ_p ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ} (hQ : ContDiffOn ℝ 2 Q U)
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[2 - 1])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∀ (m : ℕ) (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 →
      (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩
          segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2),
        ‖nj‖ ≤ 1 ∧ n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
          (∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj)) →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
        HasSurfaceTraceEq (by decide : 0 < 2) hLip v
          (fun z ↦ -uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z) →
        IsHomogeneousAuxElasticField E ν v →
        HasSurfaceTraceEq (by decide : 0 < 2) hLip vh
          (fun z ↦ -uStarH (kelvinGreenTensor 2 E ν)
            (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
            (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z) →
        IsHomogeneousAuxElasticField E ν vh →
        subdomainL2NormVec (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ_p δ)
          (fun z ↦ (uStarH (kelvinGreenTensor 2 E ν)
              (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
              (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z +
              sobolevH1VecFun vh z) -
            (uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z + sobolevH1VecFun v z)) ≤
          C₀ * polygonMeshSize hm x ^ 2 := by
  obtain ⟨Cq, _, hquad⟩ := exists_isForceQuadratureOrder_polygonMidpoint hU hΓ_cpt hΓU hQ
  obtain ⟨C₀, hC₀, hthm⟩ := theorem2_total_convergence_kelvinGreenTensor
    (by decide : 0 < 2) (by decide : 2 ≤ 3) hLip hE hν_low
    hν_high hΓ_cpt hΓ_sub hQn (k := 2) (r := 2) (C := Cq) hδ
  refine ⟨C₀, hC₀, fun m hm x hclosed hcover hdisj hn v vh hv_tr hv_eq hvh_tr hvh_eq ↦ ?_⟩
  simpa [Real.rpow_natCast] using
    hthm (hquad m hm x n hclosed hcover hdisj hn) v vh hv_tr hv_eq hvh_tr hvh_eq

/-- **Second-order `O(h²)` convergence for 3D triangulated centroid quadrature**: combines
Lemma 2 (`exists_isForceQuadratureOrder_triangleCentroid`) with Theorem 2
(`theorem2_total_convergence_kelvinGreenTensor`) to establish `‖u_h - u‖_{L²(Ω_δ)} ≤ C_0 h²`
uniformly across all triangulations of `Γ_p` for any unit/bounded normal field `n`. -/
theorem theorem2_total_convergence_triangleCentroid_3d
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hΓ_cpt : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hΓ_sub : Γ_p ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ : ContDiffOn ℝ 2 Q U)
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[3 - 1])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∀ (m : ℕ) (hm : 0 < m) (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩
          triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3),
        ‖nj‖ ≤ 1 ∧ n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
          (∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj)) →
      ∀ (v vh : TauCeti.PDE.SobolevH1Vec Ω),
        HasSurfaceTraceEq (by decide : 0 < 3) hLip v
          (fun z ↦ -uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z) →
        IsHomogeneousAuxElasticField E ν v →
        HasSurfaceTraceEq (by decide : 0 < 3) hLip vh
          (fun z ↦ -uStarH (kelvinGreenTensor 3 E ν)
            (Finset.univ : Finset (Fin m))
            (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
            (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z) →
        IsHomogeneousAuxElasticField E ν vh →
        subdomainL2NormVec (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin 3))) Γ_p δ)
          (fun z ↦ (uStarH (kelvinGreenTensor 3 E ν)
              (Finset.univ : Finset (Fin m))
              (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
              (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z +
              sobolevH1VecFun vh z) -
            (uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z + sobolevH1VecFun v z)) ≤
          C₀ * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
  obtain ⟨Cq, _, hquad⟩ := exists_isForceQuadratureOrder_triangleCentroid hU hΓ_cpt hΓU hQ
  obtain ⟨C₀, hC₀, hthm⟩ := theorem2_total_convergence_kelvinGreenTensor
    (by decide : 0 < 3) (le_rfl : 3 ≤ 3) hLip hE hν_low
    hν_high hΓ_cpt hΓ_sub hQn (k := 2) (r := 2) (C := Cq) hδ
  refine ⟨C₀, hC₀, fun m hm v₁ v₂ v₃ hcover hdisj hn v vh hv_tr hv_eq hvh_tr hvh_eq ↦ ?_⟩
  simpa [Real.rpow_natCast] using
    hthm (hquad m hm v₁ v₂ v₃ n hcover hdisj hn) v vh hv_tr hv_eq hvh_tr hvh_eq

end Theorem2Total

end Papers.arxiv_2410_10436

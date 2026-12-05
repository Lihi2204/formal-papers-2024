module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03164.Defs

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.ParametricDiffeomorph
import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.TangentDistance
import Papers.arxiv_2403_03164.BallMinorant
import Papers.arxiv_2403_03164.RetractionDiffeomorphism
import Papers.arxiv_2403_03164.TangentMinorant

/-!
# Definable Triviality of $(\delta, \mathscr{C}^{k-1})$-Trivial Definable Deformations

Formalizes Corollary 2.3 of Anna Valette and Guillaume Valette, *A remark on $\mathscr{C}^\infty$
definable equivalence* (`arXiv:2403.03164`), together with explicit finite-order and
$\mathscr{C}^\infty$ specializations.

## Main declarations

- `Papers.arxiv_2403_03164.exists_delta_definably_trivial_of_deformation`: Corollary 2.3 for
  general regularity `k : ℕ∞` with `2 ≤ k` (covering both finite `k ≥ 2` and `k = ∞`).
- `Papers.arxiv_2403_03164.exists_delta_definably_trivial_of_deformation_nat`: finite-order
  `k : ℕ` (`2 ≤ k`) specialization.
- `Papers.arxiv_2403_03164.exists_delta_definably_trivial_of_deformation_infty`: smooth (`C^∞`)
  specialization.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2, Corollary 2.3 (lines 232–235, proof lines 236–273):
  `exists_delta_definably_trivial_of_deformation`,
  `exists_delta_definably_trivial_of_deformation_nat`,
  `exists_delta_definably_trivial_of_deformation_infty`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2403_03164

/-! ### Inverse `C^1` and Tangent-Semigap Estimates for a Trivializing Slice -/

private lemma c1_inv_slice_bounds {n : ℕ}
    {M Z : Set (EuclideanSpace ℝ (Fin n))} {δ ε_iso : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hδ_pos : ∀ y ∈ M, 0 < δ y) (hδ_le : ∀ y ∈ M, δ y ≤ 1 / 8)
    (hδ_iso : ∀ y ∈ M, ∀ x, ‖x - y‖ ≤ 1 → 3 * δ y < ε_iso x)
    (hφ_diffeo : Manifold.IsSubmanifoldDiffeomorphOn 1 M Z φ)
    (hφ_disp : ∀ y ∈ M, ‖y - φ y‖ < δ y)
    (hφ_deriv : ∀ y ∈ M, ∀ v : Manifold.euclideanTangentSubspace M y,
      ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 →
        ‖(v : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M φ y v‖ < δ y) :
    ∀ x ∈ Z,
      let y_φ := Function.invFunOn φ M x
      y_φ ∈ M ∧
      φ y_φ = x ∧
      ‖y_φ - x‖ < δ y_φ ∧
      Manifold.submanifoldC1Norm Z (fun z ↦ Function.invFunOn φ M z - z) x < ε_iso x ∧
      Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace Z x)
        (Manifold.euclideanTangentSubspace M y_φ) < 2 * δ y_φ := by
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := Function.invFunOn φ M
  have hh : Manifold.IsSubmanifoldDiffeomorphOn 1 Z M h := hφ_diffeo.symm
  intro x hxZ
  have hy_φ : h x ∈ M := hh.mapsTo hxZ
  have hφy : φ (h x) = x := hφ_diffeo.bijOn.invOn_invFunOn.2 hxZ
  have hdisp : ‖h x - x‖ < δ (h x) := by
    have h1 := hφ_disp (h x) hy_φ
    rwa [hφy] at h1
  have hh_diff : DifferentiableWithinAt ℝ h Z x := hh.differentiableWithinAt le_rfl hxZ
  have hφ_diff : DifferentiableWithinAt ℝ φ M (h x) :=
    hφ_diffeo.differentiableWithinAt le_rfl hy_φ
  have hcomp_id : ∀ u : Manifold.euclideanTangentSubspace Z x,
      Manifold.submanifoldFDeriv M φ (h x)
        ⟨Manifold.submanifoldFDeriv Z h x u,
          Manifold.submanifoldFDeriv_mem_tangent hh_diff hh.mapsTo u⟩ =
        (u : EuclideanSpace ℝ (Fin n)) := fun u ↦ by
    have heq : Set.EqOn (φ ∘ h) (fun z ↦ z) Z := fun z hz ↦
      hφ_diffeo.bijOn.invOn_invFunOn.2 hz
    rw [← Manifold.submanifoldFDeriv_comp_apply hφ_diff hh_diff hh.mapsTo u,
      Manifold.submanifoldFDeriv_congr heq hxZ, Manifold.submanifoldFDeriv_id_apply]
  have hvec_bound : ∀ u : Manifold.euclideanTangentSubspace Z x,
      ‖Manifold.submanifoldFDeriv Z h x u - (u : EuclideanSpace ℝ (Fin n))‖ ≤
        (3 / 2) * δ (h x) * ‖(u : EuclideanSpace ℝ (Fin n))‖ ∧
      (‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
        ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv Z h x u‖ <
          2 * δ (h x)) := by
    intro u
    let w : EuclideanSpace ℝ (Fin n) := Manifold.submanifoldFDeriv Z h x u
    have hw_mem : w ∈ Manifold.euclideanTangentSubspace M (h x) :=
      Manifold.submanifoldFDeriv_mem_tangent hh_diff hh.mapsTo u
    by_cases hw0 : w = 0
    · have hu0 : (u : EuclideanSpace ℝ (Fin n)) = 0 := by
        have hcomp := hcomp_id u
        change Manifold.submanifoldFDeriv M φ (h x) ⟨w, hw_mem⟩ =
          (u : EuclideanSpace ℝ (Fin n)) at hcomp
        have hz : (⟨w, hw_mem⟩ : Manifold.euclideanTangentSubspace M (h x)) = 0 :=
          Subtype.ext hw0
        rw [hz, map_zero] at hcomp
        exact hcomp.symm
      rw [show Manifold.submanifoldFDeriv Z h x u = w from rfl, hw0, hu0, sub_self, norm_zero,
        mul_zero]
      refine ⟨le_rfl, fun h1 ↦ by norm_num at h1⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : Manifold.euclideanTangentSubspace M (h x) :=
        ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem⟩
      have hv1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        change ‖‖w‖⁻¹ • w‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hφv : Manifold.submanifoldFDeriv M φ (h x) v =
          ‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n)) := by
        have hv_eq : v = ‖w‖⁻¹ • ⟨w, hw_mem⟩ := Subtype.ext rfl
        rw [hv_eq, (Manifold.submanifoldFDeriv M φ (h x)).map_smul, hcomp_id u]
      have hv_lt : ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ < δ (h x) := by
        simpa only [hφv] using hφ_deriv (h x) hy_φ v hv1
      have hsmul_sub : ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ =
          ‖w‖⁻¹ * ‖w - (u : EuclideanSpace ℝ (Fin n))‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      have hwu_lt : ‖w - (u : EuclideanSpace ℝ (Fin n))‖ < ‖w‖ * δ (h x) := by
        rw [hsmul_sub] at hv_lt
        have := mul_lt_mul_of_pos_left hv_lt hw_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at this
      have hlow : 7 / 8 ≤ ‖w‖⁻¹ * ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
        have htri : ‖‖w‖⁻¹ • w‖ ≤
            ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ +
            ‖‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (‖w‖⁻¹ • w - ‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n)))
              (‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n)))
        have hnorm1 : ‖‖w‖⁻¹ • w‖ = 1 := hv1
        have hnorm2 : ‖‖w‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ =
            ‖w‖⁻¹ * ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        have hδ18 := hδ_le (h x) hy_φ
        linarith
      have hw_le : ‖w‖ ≤ (8 / 7) * ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
        have hmul := mul_le_mul_of_nonneg_left hlow hw_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at hmul
        linarith
      have hδ_pos' := hδ_pos (h x) hy_φ
      have hlt_main : ‖w - (u : EuclideanSpace ℝ (Fin n))‖ <
          (3 / 2) * δ (h x) * ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
        have hstep1 : ‖w‖ * δ (h x) ≤ (8 / 7) * ‖(u : EuclideanSpace ℝ (Fin n))‖ * δ (h x) :=
          mul_le_mul_of_nonneg_right hw_le hδ_pos'.le
        have hstep2 : (8 / 7) * ‖(u : EuclideanSpace ℝ (Fin n))‖ * δ (h x) <
            (3 / 2) * δ (h x) * ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
          have hu_pos : 0 < ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
            have : (7 / 8 : ℝ) * ‖w‖ ≤ ‖(u : EuclideanSpace ℝ (Fin n))‖ := by linarith
            linarith
          nlinarith
        exact hwu_lt.trans (hstep1.trans_lt hstep2)
      refine ⟨hlt_main.le, fun hu1 ↦ ?_⟩
      rw [norm_sub_rev]
      rw [hu1, mul_one] at hlt_main
      linarith
  have hc1_lt : Manifold.submanifoldC1Norm Z (fun z ↦ h z - z) x < ε_iso x := by
    rw [Manifold.submanifoldC1Norm_apply]
    have hid_diff : DifferentiableWithinAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z) Z x :=
      differentiableWithinAt_id
    have hderiv_norm :
        ‖Manifold.submanifoldFDeriv Z (fun z ↦ h z - z) x‖ ≤ (3 / 2) * δ (h x) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hδ_pos (h x) hy_φ]) fun u ↦ ?_
      rw [Manifold.submanifoldFDeriv_sub hh_diff hid_diff, sub_apply,
        Manifold.submanifoldFDeriv_id_apply]
      exact (hvec_bound u).1
    have hxy_le1 : ‖x - h x‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hdisp.le.trans ((hδ_le (h x) hy_φ).trans (by norm_num))
    have h3δ := hδ_iso (h x) hy_φ x hxy_le1
    have hδ_pos' := hδ_pos (h x) hy_φ
    linarith
  have hsemigap_lt : Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace Z x)
      (Manifold.euclideanTangentSubspace M (h x)) < 2 * δ (h x) := by
    refine Manifold.subspaceSemigap_lt_of_forall_unit_exists_lt (by positivity [hδ_pos (h x) hy_φ])
      fun a ha ha1 ↦ ?_
    let u : Manifold.euclideanTangentSubspace Z x := ⟨a, ha⟩
    refine ⟨Manifold.submanifoldFDeriv Z h x u,
      Manifold.submanifoldFDeriv_mem_tangent hh_diff hh.mapsTo u, (hvec_bound u).2 ha1⟩
  exact ⟨hy_φ, hφy, hdisp, hc1_lt, hsemigap_lt⟩

/-! ### Main Corollary 2.3: Definable Triviality of Deformations -/

/-- **Corollary 2.3 (Valette–Valette, `main.tex` lines 232–235)**:
Let `M ⊆ ℝ^n` be a closed `D`-definable `C^k` (`k : ℕ∞`, `2 ≤ k`, covering both finite orders
and `∞`) embedded submanifold and let `ε ∈ 𝒟⁺(M)`. There exists `δ ∈ 𝒟⁺(M)` such that every
`(δ, C^{k-1})` trivial `D`-definable deformation of `M` is `(ε, C^{k-1})` definably trivial. -/
theorem exists_delta_definably_trivial_of_deformation {D : Real.OMinimalStructure}
    {n d : ℕ} {k : ℕ∞} (hk : 2 ≤ k)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (k : ℕ∞ω) d M)
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (hε : D.IsPosDefinableContOn M ε) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn M δ ∧
      ∀ {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))},
        IsDefinableDeformation D ((k - 1 : ℕ∞) : ℕ∞ω) M Z →
        IsEpsCpTrivial ((k - 1 : ℕ∞) : ℕ∞ω) M Z δ →
        IsDefinablyEpsCpTrivial D ((k - 1 : ℕ∞) : ℕ∞ω) M Z ε := by
  classical
  have hq1 : (1 : ℕ∞ω) ≤ ((k - 1 : ℕ∞) : ℕ∞ω) := by
    cases k with
    | top => simp
    | coe m =>
      have hm : 2 ≤ m := by simpa using hk
      have h1 : 1 ≤ m - 1 := by omega
      exact_mod_cast h1
  have hqk : ((k - 1 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) := by
    cases k with
    | top => simp
    | coe m =>
      have hle : m - 1 ≤ m := Nat.sub_le m 1
      exact_mod_cast hle
  have hq_inf : ((k - 1 : ℕ∞) : ℕ∞ω) ≤ ∞ := by
    cases k with
    | top => simp
    | coe m => exact WithTop.coe_le_coe.mpr le_top
  let q : ℕ∞ω := ((k - 1 : ℕ∞) : ℕ∞ω)
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := hq1.trans hqk
  obtain ⟨U, hU⟩ := exists_definableTubularNhds_sub_one hk hM_def hM
  let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := Metric.nearestPointProj M
  obtain ⟨ε_iso, hε_iso, hretract⟩ := retraction_isSubmanifoldDiffeomorphOn_c1 hq1 hk1
    hM_closed hM_def hM hU
  obtain ⟨F, hF_def, hF_cont, hF_bound⟩ := exists_definableEuclideanFun_fderiv_bound hU.isOpen
    hU.isDefinableEuclidean hU.isDefinableEuclideanMap (hU.contDiffOn.of_le hq1)
  let ε₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ min (ε y / 2) (1 / 4)
  have hε₀ : D.IsPosDefinableContOn M ε₀ :=
    (hε.div (Real.OMinimalStructure.IsPosDefinableContOn.const hM_def (by norm_num))).min
      (Real.OMinimalStructure.IsPosDefinableContOn.const hM_def (by norm_num))
  have hloc_of_pos : ∀ {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ},
      D.IsPosDefinableContOn K f →
      ∀ y ∈ K, ∃ ρ > 0, ∃ c > 0, ∀ z ∈ K, ‖z - y‖ < ρ → c ≤ f z := by
    intro K f hf y hy
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp
      (hf.continuousOn y hy) (f y / 2) (half_pos (hf.pos hy))
    refine ⟨ρ, hρ_pos, f y / 2, half_pos (hf.pos hy), fun z hz hzy ↦ ?_⟩
    have hd : dist z y < ρ := by rwa [dist_eq_norm]
    have hdist := hρ hz hd
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have h_iso3 : D.IsPosDefinableContOn Set.univ (fun z ↦ ε_iso z / 3) :=
    hε_iso.div (Real.OMinimalStructure.IsPosDefinableContOn.const
      (Real.OMinimalStructure.IsDefinableEuclidean.univ D n) (by norm_num))
  obtain ⟨δ_iso, hδ_iso, _, _, hδ_iso_lt⟩ := exists_posDefinableContOn_univ_lt_on_closedBall
    isClosed_univ (Real.OMinimalStructure.IsDefinableEuclidean.univ D n)
    h_iso3.isDefinableEuclideanFun (hloc_of_pos h_iso3) (1 : ℝ)
  obtain ⟨δ₁, hδ₁, _, _, hδ₁_lt⟩ := exists_posDefinableContOn_univ_lt_on_closedBall
    hM_closed hM_def hε₀.isDefinableEuclideanFun (hloc_of_pos hε₀) (1 : ℝ)
  have hη₂ : D.IsPosDefinableContOn M (fun y ↦ ε₀ y / 4) :=
    hε₀.div (Real.OMinimalStructure.IsPosDefinableContOn.const hM_def (by norm_num))
  obtain ⟨δ₂, hδ₂, _, hδ₂_lt⟩ := exists_fderiv_uniform_minorant hU.isOpen
    hU.isDefinableEuclidean hM_closed hM_def hU.subset hU.isDefinableEuclideanMap
    (hU.contDiffOn.of_le hq1) hη₂ (1 : ℝ)
  have hF_M : D.IsPosDefinableContOn M F :=
    Real.OMinimalStructure.isPosDefinableContOn_iff.mpr
      ⟨hF_def.mono hM_def hU.subset, hF_cont.mono hU.subset,
        fun y hy ↦ by linarith [(hF_bound y (hU.subset hy)).1]⟩
  have hη₃ : D.IsPosDefinableContOn M (fun y ↦ ε₀ y / (4 * (F y + 2))) :=
    hε₀.div ((Real.OMinimalStructure.IsPosDefinableContOn.const hM_def
      (c := (4 : ℝ)) (by norm_num)).mul
      (hF_M.add (Real.OMinimalStructure.IsPosDefinableContOn.const hM_def
        (c := (2 : ℝ)) (by norm_num))))
  obtain ⟨δ₃, hδ₃, _, hδ₃_lt⟩ := exists_tangent_semigap_minorant hk1 hM_closed hM_def hM
    hη₃ (1 : ℝ)
  let δ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ min (min (min (δ_iso x) (δ₁ x)) (min (δ₂ x / 4) (δ₃ x))) (1 / 8)
  have hδ_univ : D.IsPosDefinableContOn Set.univ δ :=
    ((hδ_iso.min hδ₁).min ((hδ₂.div (Real.OMinimalStructure.IsPosDefinableContOn.const
      (Real.OMinimalStructure.IsDefinableEuclidean.univ D n) (by norm_num))).min hδ₃)).min
      (Real.OMinimalStructure.IsPosDefinableContOn.const
        (Real.OMinimalStructure.IsDefinableEuclidean.univ D n) (by norm_num))
  refine ⟨δ, hδ_univ.mono hM_def (Set.subset_univ M), fun {Z} hZ hZ_triv ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := isEpsCpTrivial_iff.mp hZ_triv
  let h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ Function.invFunOn (φ t) M
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ Function.invFunOn r (Z t)
  have hδ_le_iso : ∀ y, δ y ≤ δ_iso y := fun y ↦
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_1 : ∀ y, δ y ≤ δ₁ y := fun y ↦
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_2 : ∀ y, δ y ≤ δ₂ y / 4 := fun y ↦
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_3 : ∀ y, δ y ≤ δ₃ y := fun y ↦
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_le_18 : ∀ y, δ y ≤ 1 / 8 := fun y ↦ min_le_right _ _
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Z t ⊆ U ∧ Manifold.IsSubmanifoldDiffeomorphOn q (Z t) M r ∧
      ∀ x ∈ Z t, ‖x - r x‖ < ε₀ (r x) ∧
        ∀ u : Manifold.euclideanTangentSubspace (Z t) x,
          ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
            ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv (Z t) r x u‖ <
              ε₀ (r x) := by
    intro t ht
    obtain ⟨d_t, hZt⟩ := hZ.isEmbeddedSubmanifold ht
    have hφ_t := hφ.diffeomorphOn ht
    have hh_t : Manifold.IsSubmanifoldDiffeomorphOn 1 (Z t) M (h t) :=
      (hφ_t.symm).mono_regularity hq1
    have hinv_bds := c1_inv_slice_bounds (fun y _ ↦ hδ_univ.pos (Set.mem_univ y))
      (fun y _ ↦ hδ_le_18 y)
      (fun y _ x hxy ↦ by
        have hlt := hδ_iso_lt y x (Set.mem_univ x) hxy
        have hle := hδ_le_iso y
        linarith)
      (hφ_t.mono_regularity hq1)
      (fun y hy ↦ hφ.norm_sub_lt ht hy)
      (fun y hy v hv1 ↦ hφ.norm_sub_submanifoldFDeriv_lt ht hy hv1)
    obtain ⟨hZ_U, -, hr_q⟩ := hretract hq1 hZt hh_t fun x hxZ ↦ (hinv_bds x hxZ).2.2.2.1
    have hr_q' : Manifold.IsSubmanifoldDiffeomorphOn q (Z t) M r := hr_q hqk le_rfl
    refine ⟨hZ_U, hr_q', fun x hxZ ↦ ?_⟩
    obtain ⟨hyφM, hφx, hdisp, _, hgap_phi⟩ := hinv_bds x hxZ
    have hxU : x ∈ U := hZ_U hxZ
    have hyrM : r x ∈ M := hU.mapsTo hxU
    have hxr_lt : ‖x - r x‖ < δ (h t x) := (hU.norm_sub_le hxU hyφM).trans_lt (by
      simpa only [norm_sub_rev] using hdisp)
    have hyryφ_lt : ‖r x - h t x‖ < 2 * δ (h t x) := by
      have htri : ‖r x - h t x‖ ≤ ‖r x - x‖ + ‖x - h t x‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (r x - x) (x - h t x)
      rw [norm_sub_rev (r x) x, norm_sub_rev x (h t x)] at htri
      linarith
    have hyryφ_le1 : ‖r x - h t x‖ ≤ 1 := by
      have := hδ_le_18 (h t x)
      linarith
    have hxr_eps₀ : ‖x - r x‖ < ε₀ (r x) :=
      hxr_lt.trans ((hδ_le_1 (h t x)).trans_lt (hδ₁_lt (h t x) (r x) hyrM hyryφ_le1))
    refine ⟨hxr_eps₀, fun u hu1 ↦ ?_⟩
    have hfd_ctrl := hδ₂_lt (h t x) (r x) hyrM hyryφ_le1
    have hxr_lt_δ2 : ‖x - r x‖ < δ₂ (h t x) := by
      have hpos2 : 0 < δ₂ (h t x) := hδ₂.pos (Set.mem_univ _)
      linarith [hδ_le_2 (h t x)]
    have hfd_diff : ‖fderiv ℝ r x - fderiv ℝ r (r x)‖ < ε₀ (r x) / 4 :=
      hfd_ctrl.2 x hxU hxr_lt_δ2
    have hgap_M : Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace M (h t x))
        (Manifold.euclideanTangentSubspace M (r x)) ≤ ε₀ (r x) / (4 * (F (r x) + 2)) :=
      hδ₃_lt (h t x) (r x) hyrM hyryφ_le1 (h t x) hyφM (by
        have := hδ_le_3 (h t x)
        rw [norm_sub_rev]
        linarith)
    have hgap_total : Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace (Z t) x)
        (Manifold.euclideanTangentSubspace M (r x)) <
          2 * δ (h t x) + ε₀ (r x) / (4 * (F (r x) + 2)) := by
      have htri := Manifold.subspaceSemigap_triangle
        (Manifold.euclideanTangentSubspace (Z t) x)
        (Manifold.euclideanTangentSubspace M (h t x))
        (Manifold.euclideanTangentSubspace M (r x))
      linarith
    let Q := Manifold.euclideanTangentSubspace M (r x)
    let w_r : EuclideanSpace ℝ (Fin n) := Q.starProjection (u : EuclideanSpace ℝ (Fin n))
    have hw_r_mem : w_r ∈ Q := Q.starProjection_apply_mem (u : EuclideanSpace ℝ (Fin n))
    have hw_r_norm : ‖w_r‖ ≤ 1 := (Q.norm_starProjection_apply_le _).trans_eq hu1
    have hu_wr : ‖(u : EuclideanSpace ℝ (Fin n)) - w_r‖ ≤
        Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace (Z t) x) Q := by
      simpa only [hu1, mul_one] using
        Manifold.norm_sub_starProjection_le_subspaceSemigap_mul_norm
          (Manifold.euclideanTangentSubspace (Z t) x) Q u.2
    have hr_diff : DifferentiableAt ℝ r x := hU.differentiableAt hq1 hxU
    have hdr_u : Manifold.submanifoldFDeriv (Z t) r x u =
        fderiv ℝ r x (u : EuclideanSpace ℝ (Fin n)) := by
      rw [Manifold.submanifoldFDeriv_eq_of_differentiableAt (Z t) hr_diff]
      rfl
    have hdr_wr : fderiv ℝ r (r x) w_r = w_r :=
      hU.fderiv_apply_of_mem_tangent hq1 hyrM hw_r_mem
    have hsplit : (u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv (Z t) r x u =
        ((u : EuclideanSpace ℝ (Fin n)) - w_r) +
          (fderiv ℝ r (r x) w_r - fderiv ℝ r x w_r) +
          fderiv ℝ r x (w_r - (u : EuclideanSpace ℝ (Fin n))) := by
      rw [hdr_u, map_sub, hdr_wr]
      abel
    have hterm2 : ‖fderiv ℝ r (r x) w_r - fderiv ℝ r x w_r‖ < ε₀ (r x) / 4 := by
      have h1 : ‖fderiv ℝ r (r x) w_r - fderiv ℝ r x w_r‖ =
          ‖(fderiv ℝ r x - fderiv ℝ r (r x)) w_r‖ := by
        rw [norm_sub_rev]
        rfl
      rw [h1]
      have h2 := ((fderiv ℝ r x - fderiv ℝ r (r x)).le_opNorm w_r).trans
        (mul_le_mul_of_nonneg_left hw_r_norm (norm_nonneg _))
      linarith
    have hterm3 : ‖fderiv ℝ r x (w_r - (u : EuclideanSpace ℝ (Fin n)))‖ ≤
        ‖fderiv ℝ r x‖ * ‖(u : EuclideanSpace ℝ (Fin n)) - w_r‖ := by
      rw [norm_sub_rev (u : EuclideanSpace ℝ (Fin n)) w_r]
      exact (fderiv ℝ r x).le_opNorm _
    have hcomb13 : (‖fderiv ℝ r x‖ + 1) * ‖(u : EuclideanSpace ℝ (Fin n)) - w_r‖ <
        ε₀ (r x) / 2 := by
      have hfd_add : ‖fderiv ℝ r x‖ + 1 ≤ ‖fderiv ℝ r (r x)‖ + 2 := by
        have hε₀_le : ε₀ (r x) ≤ 1 / 4 := min_le_right _ _
        have htri_fd : ‖fderiv ℝ r x‖ ≤
            ‖fderiv ℝ r x - fderiv ℝ r (r x)‖ + ‖fderiv ℝ r (r x)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (fderiv ℝ r x - fderiv ℝ r (r x)) (fderiv ℝ r (r x))
        linarith
      have hfd_F : ‖fderiv ℝ r x‖ + 1 ≤ F (r x) + 2 := by
        linarith [(hF_bound (r x) (hU.subset hyrM)).2]
      have hfd_dbl : ‖fderiv ℝ r x‖ + 1 ≤ 2 * (‖fderiv ℝ r (r x)‖ + 1) := by
        linarith [norm_nonneg (fderiv ℝ r (r x))]
      have hp1 : (‖fderiv ℝ r x‖ + 1) * (2 * δ (h t x)) < ε₀ (r x) / 4 := by
        have hpos_d : 0 < δ (h t x) := hδ_univ.pos (Set.mem_univ _)
        have h1 : (‖fderiv ℝ r x‖ + 1) * (2 * δ (h t x)) ≤
            2 * (‖fderiv ℝ r (r x)‖ + 1) * (2 * (δ₂ (h t x) / 4)) := by
          refine mul_le_mul hfd_dbl (by linarith [hδ_le_2 (h t x)]) (by positivity) (by positivity)
        have h2 : 2 * (‖fderiv ℝ r (r x)‖ + 1) * (2 * (δ₂ (h t x) / 4)) =
            δ₂ (h t x) * (‖fderiv ℝ r (r x)‖ + 1) := by ring
        linarith [hfd_ctrl.1]
      have hp2 : (‖fderiv ℝ r x‖ + 1) * (ε₀ (r x) / (4 * (F (r x) + 2))) ≤ ε₀ (r x) / 4 := by
        have hF_pos : 0 < F (r x) + 2 := by linarith [(hF_bound (r x) (hU.subset hyrM)).1]
        have h1 : (‖fderiv ℝ r x‖ + 1) * (ε₀ (r x) / (4 * (F (r x) + 2))) ≤
            (F (r x) + 2) * (ε₀ (r x) / (4 * (F (r x) + 2))) :=
          mul_le_mul_of_nonneg_right hfd_F
            (div_nonneg (hε₀.nonneg hyrM) (by positivity))
        have h2 : (F (r x) + 2) * (ε₀ (r x) / (4 * (F (r x) + 2))) = ε₀ (r x) / 4 := by
          field_simp [hF_pos.ne']
        linarith
      have htotal_le : (‖fderiv ℝ r x‖ + 1) * ‖(u : EuclideanSpace ℝ (Fin n)) - w_r‖ ≤
          (‖fderiv ℝ r x‖ + 1) *
            Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace (Z t) x) Q :=
        mul_le_mul_of_nonneg_left hu_wr (by positivity)
      have htotal_lt : (‖fderiv ℝ r x‖ + 1) *
            Manifold.subspaceSemigap (Manifold.euclideanTangentSubspace (Z t) x) Q <
          (‖fderiv ℝ r x‖ + 1) * (2 * δ (h t x) + ε₀ (r x) / (4 * (F (r x) + 2))) :=
        mul_lt_mul_of_pos_left hgap_total (by positivity)
      linarith
    have hnorm_sum : ‖(u : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv (Z t) r x u‖ ≤
        ‖(u : EuclideanSpace ℝ (Fin n)) - w_r‖ +
          ‖fderiv ℝ r (r x) w_r - fderiv ℝ r x w_r‖ +
          ‖fderiv ℝ r x (w_r - (u : EuclideanSpace ℝ (Fin n)))‖ := by
      rw [hsplit]
      have h12 := norm_add_le ((u : EuclideanSpace ℝ (Fin n)) - w_r)
        (fderiv ℝ r (r x) w_r - fderiv ℝ r x w_r)
      exact (norm_add_le _ _).trans (add_le_add h12 le_rfl)
    rw [add_mul, one_mul] at hcomb13
    have hε₀_pos := hε₀.pos hyrM
    linarith
  have hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U := fun t ht ↦ (hslice t ht).1
  have hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, Manifold.IsSubmanifoldDiffeomorphOn q (Z t) M r :=
    fun t ht ↦ (hslice t ht).2.1
  have hψ_def : D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) ψ :=
    (Real.OMinimalStructure.IsDefinableRealMapFamily.of_isDefinableEuclideanMap
      hZ.definable_family hU.isDefinableEuclideanMap hZ_sub).invFunOn_of_bijOn
      fun t ht ↦ (hr_bij t ht).bijOn
  have hψ_cd : ContDiffOn ℝ q
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ M) := by
    refine Manifold.contDiffOn_parametric_invFunOn_of_bijOn hq1 hqk hq_inf hM_closed hM hU.isOpen
      hU.contDiffOn hφ.contDiffOn (fun t ht ↦ hφ.diffeomorphOn ht) hZ_sub hr_bij (C := 1)
      fun t ht x hxM ↦ ?_
    have hz_in : φ t x ∈ Z t := (hφ.diffeomorphOn ht).mapsTo hxM
    have hdisp : ‖x - φ t x‖ < 1 / 8 :=
      (hφ.norm_sub_lt ht hxM).trans_le (hδ_le_18 x)
    have hnr : ‖r (φ t x) - φ t x‖ ≤ ‖x - φ t x‖ := by
      rw [norm_sub_rev (r (φ t x)) (φ t x), norm_sub_rev x (φ t x)]
      exact hU.norm_sub_le (hZ_sub t ht hz_in) hxM
    have htri : ‖r (φ t x) - x‖ ≤ ‖r (φ t x) - φ t x‖ + ‖φ t x - x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (r (φ t x) - φ t x) (φ t x - x)
    rw [norm_sub_rev (φ t x) x] at htri
    linarith
  have hψ0 : ∀ x ∈ M, ψ 0 x = x := fun x hxM ↦ by
    have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have hxZ0 : x ∈ Z 0 := hZ.zero_eq.symm ▸ hxM
    have hrx : r x = x := hU.eq_self_of_mem hxM
    calc
      ψ 0 x = Function.invFunOn r (Z 0) (r x) := by rw [hrx]
      _ = x := (hr_bij 0 ht0).bijOn.invOn_invFunOn.1 hxZ0
  have hψ_disp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ M, ‖y - ψ t y‖ < ε y := by
    intro t ht y hyM
    have hxZ : ψ t y ∈ Z t := (hr_bij t ht).symm.mapsTo hyM
    have hrx : r (ψ t y) = y := (hr_bij t ht).bijOn.invOn_invFunOn.2 hyM
    have hlt := ((hslice t ht).2.2 (ψ t y) hxZ).1
    rw [hrx, norm_sub_rev] at hlt
    have hε0_le : ε₀ y ≤ ε y / 2 := min_le_left _ _
    have hε_pos := hε.pos hyM
    linarith
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ M,
      ∀ v : Manifold.euclideanTangentSubspace M y,
        ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 →
          ‖(v : EuclideanSpace ℝ (Fin n)) - Manifold.submanifoldFDeriv M (ψ t) y v‖ < ε y := by
    intro t ht y hyM v hv1
    have hψ_t : Manifold.IsSubmanifoldDiffeomorphOn q M (Z t) (ψ t) := (hr_bij t ht).symm
    have hxZ : ψ t y ∈ Z t := hψ_t.mapsTo hyM
    have hrx : r (ψ t y) = y := (hr_bij t ht).bijOn.invOn_invFunOn.2 hyM
    have hψ_diff : DifferentiableWithinAt ℝ (ψ t) M y := hψ_t.differentiableWithinAt hq1 hyM
    have hr_diff : DifferentiableWithinAt ℝ r (Z t) (ψ t y) :=
      (hr_bij t ht).differentiableWithinAt hq1 hxZ
    let w : EuclideanSpace ℝ (Fin n) := Manifold.submanifoldFDeriv M (ψ t) y v
    have hw_mem : w ∈ Manifold.euclideanTangentSubspace (Z t) (ψ t y) :=
      Manifold.submanifoldFDeriv_mem_tangent hψ_diff hψ_t.mapsTo v
    have hcomp_id : Manifold.submanifoldFDeriv (Z t) r (ψ t y) ⟨w, hw_mem⟩ =
        (v : EuclideanSpace ℝ (Fin n)) := by
      have heq : Set.EqOn (r ∘ ψ t) (fun z ↦ z) M := fun z hz ↦
        (hr_bij t ht).bijOn.invOn_invFunOn.2 hz
      rw [← Manifold.submanifoldFDeriv_comp_apply hr_diff hψ_diff hψ_t.mapsTo v,
        Manifold.submanifoldFDeriv_congr heq hyM, Manifold.submanifoldFDeriv_id_apply]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hz : (⟨w, hw_mem⟩ : Manifold.euclideanTangentSubspace (Z t) (ψ t y)) = 0 :=
        Subtype.ext hw0
      rw [hz, map_zero] at hcomp_id
      have : ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simpa only [hcomp_id] using hv1
      norm_num at this
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let u : Manifold.euclideanTangentSubspace (Z t) (ψ t y) :=
      ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem⟩
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hru : Manifold.submanifoldFDeriv (Z t) r (ψ t y) u =
        ‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n)) := by
      have hu_eq : u = ‖w‖⁻¹ • ⟨w, hw_mem⟩ := Subtype.ext rfl
      rw [hu_eq, (Manifold.submanifoldFDeriv (Z t) r (ψ t y)).map_smul, hcomp_id]
    have hu_lt : ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ < ε₀ y := by
      have h1 := ((hslice t ht).2.2 (ψ t y) hxZ).2 u hu1
      rwa [hrx, hru] at h1
    have hsmul_sub : ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ =
        ‖w‖⁻¹ * ‖w - (v : EuclideanSpace ℝ (Fin n))‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    have hwv_lt : ‖w - (v : EuclideanSpace ℝ (Fin n))‖ < ‖w‖ * ε₀ y := by
      rw [hsmul_sub] at hu_lt
      have := mul_lt_mul_of_pos_left hu_lt hw_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at this
    have hw_lt2 : ‖w‖ < 2 := by
      have htri : ‖‖w‖⁻¹ • w‖ ≤
          ‖‖w‖⁻¹ • w - ‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ +
          ‖‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (‖w‖⁻¹ • w - ‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n)))
            (‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n)))
      have hnorm2 : ‖‖w‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ = ‖w‖⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), hv1, mul_one]
      have hε₀_14 : ε₀ y ≤ 1 / 4 := min_le_right _ _
      have hinv_gt : 1 / 2 < ‖w‖⁻¹ := by linarith [hu1, hnorm2]
      have := mul_lt_mul_of_pos_left hinv_gt hw_pos
      rw [mul_inv_cancel₀ hw_pos.ne'] at this
      linarith
    have hε₀_pos : 0 < ε₀ y := hε₀.pos hyM
    have hε₀_le : ε₀ y ≤ ε y / 2 := min_le_left _ _
    have hlt2ε₀ : ‖w‖ * ε₀ y < 2 * ε₀ y := mul_lt_mul_of_pos_right hw_lt2 hε₀_pos
    rw [norm_sub_rev]
    linarith
  exact isDefinablyEpsCpTrivial_iff.mpr
    ⟨ψ, hψ_def, isTrivializingFamily_iff.mpr
      ⟨hψ_cd, fun t ht ↦ (hr_bij t ht).symm, hψ0, hψ_disp, hψ_deriv⟩⟩

/-- Finite-order (`k : ℕ`, `2 ≤ k`) specialization of Corollary 2.3 (`arXiv:2403.03164`): any
`(δ, C^{k-1})` trivial `D`-definable deformation of a closed `D`-definable `C^k` embedded
submanifold `M ⊆ ℝ^n` is `(ε, C^{k-1})` definably trivial. -/
theorem exists_delta_definably_trivial_of_deformation_nat {D : Real.OMinimalStructure}
    {n d k : ℕ} (hk : 2 ≤ k)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (k : ℕ∞ω) d M)
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (hε : D.IsPosDefinableContOn M ε) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn M δ ∧
      ∀ {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))},
        IsDefinableDeformation D ((k - 1 : ℕ) : ℕ∞ω) M Z →
        IsEpsCpTrivial ((k - 1 : ℕ) : ℕ∞ω) M Z δ →
        IsDefinablyEpsCpTrivial D ((k - 1 : ℕ) : ℕ∞ω) M Z ε := by
  have hcast : (((k - 1 : ℕ) : ℕ∞ω)) = (((k : ℕ∞) - 1 : ℕ∞) : ℕ∞ω) := by
    norm_cast
  simpa only [hcast] using exists_delta_definably_trivial_of_deformation
    (k := (k : ℕ∞)) (by exact_mod_cast hk) hM_closed hM_def hM hε

/-- Smooth (`C^∞`) specialization of Corollary 2.3 (`arXiv:2403.03164`): any `(δ, C^∞)` trivial
`D`-definable deformation of a closed `D`-definable `C^∞` embedded submanifold `M ⊆ ℝ^n` is
`(ε, C^∞)` definably trivial. -/
theorem exists_delta_definably_trivial_of_deformation_infty {D : Real.OMinimalStructure}
    {n d : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ d M)
    {ε : EuclideanSpace ℝ (Fin n) → ℝ} (hε : D.IsPosDefinableContOn M ε) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn M δ ∧
      ∀ {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))},
        IsDefinableDeformation D ∞ M Z →
        IsEpsCpTrivial ∞ M Z δ →
        IsDefinablyEpsCpTrivial D ∞ M Z ε := by
  have htop : (((⊤ : ℕ∞) - 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp
  simpa only [htop] using exists_delta_definably_trivial_of_deformation
    (k := (⊤ : ℕ∞)) (by simp) hM_closed hM_def hM hε

end Papers.arxiv_2403_03164

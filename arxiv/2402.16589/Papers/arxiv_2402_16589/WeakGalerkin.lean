module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2402_16589.EigenmodeBounds
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weak Variational Formulation of the Laplace Eigenvalue Problem on Circular Sectors

Continuous variational framework of Section 2.5 (lines 586–624) of T. Apel and P. Zilk
(`arXiv:2402.16589`): `SectorH1`, `sectorV0`, `isClosed_sectorV0`, `sectorStiffnessForm`,
`sectorMassForm`, cutoff divergence IBP, Hardy–Friedrichs coercivity, and `IsWeakSectorEigenpair`.

## Source correspondence
`2024_ApelZilk_CAMWA_preprint.tex`: Section 2.5 (lines 586–624).
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2402_16589

/-! ### Weak trial/test spaces `V = H¹(Ω)` and `V₀`, forms `a` and `m` -/

/-- Ambient Hilbert Sobolev space `V = H¹(Ω)` on `sectorDomain ω` (line 590). -/
abbrev SectorH1 (ω : ℝ) :=
  TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) (sectorDomain ω) 2
private abbrev SectorExtH1 (ω : ℝ) := TauCeti.W1p volume (extendedSectorDomain ω) 2
private abbrev sectorCollarSet (ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (extendedSectorDomain ω : Set _) \ (sectorDomain ω : Set _)

/-- Mixed Dirichlet–Neumann subspace `V₀ = {v ∈ H¹(Ω) : v = 0 on Γ_D}` (line 594). -/
def sectorV0 (ω : ℝ) : Submodule ℝ (SectorH1 ω) where
  carrier := {v | ∃ w : SectorExtH1 ω,
    TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) w = v ∧
      (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (sectorCollarSet ω)] 0}
  zero_mem' := ⟨0, map_zero _, ae_restrict_of_ae_restrict_of_subset sdiff_subset <| by
    rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩
  add_mem' := by
    rintro _ _ ⟨w₁, rfl, hw₁⟩ ⟨w₂, rfl, hw₂⟩; refine ⟨w₁ + w₂, map_add _ w₁ w₂, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (TauCeti.W1p.value_add_ae w₁ w₂), hw₁, hw₂] with x hadd hx₁ hx₂
    simp only [Pi.add_apply, Pi.zero_apply] at hadd hx₁ hx₂ ⊢
    rw [hadd, hx₁, hx₂, add_zero]
  smul_mem' := by
    rintro c _ ⟨w, rfl, hw⟩; refine ⟨c • w, map_smul _ c w, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (TauCeti.W1p.value_smul_ae c w), hw] with x hsmul hx
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsmul hx ⊢
    rw [hsmul, hx, mul_zero]
/-- Explicit carrier formula for `sectorV0`. -/
theorem sectorV0_def (ω : ℝ) : (sectorV0 ω : Set (SectorH1 ω)) =
    {v | ∃ w : TauCeti.W1p volume (extendedSectorDomain ω) 2,
      TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) w = v ∧
        (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict ((extendedSectorDomain ω : Set _) \
            (sectorDomain ω : Set _))] 0} := by rfl
@[simp, grind =] theorem mem_sectorV0_iff {ω : ℝ} {v : SectorH1 ω} :
    v ∈ sectorV0 ω ↔ ∃ w : TauCeti.W1p volume (extendedSectorDomain ω) 2,
      TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) w = v ∧
        (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict ((extendedSectorDomain ω : Set _) \
            (sectorDomain ω : Set _))] 0 := by rfl

private lemma measurableSet_sectorCollarSet (ω : ℝ) : MeasurableSet (sectorCollarSet ω) :=
  (extendedSectorDomain ω).isOpen.measurableSet.diff (sectorDomain ω).isOpen.measurableSet

private lemma setIntegral_ext_eq_sector {ω : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f (extendedSectorDomain ω : Set _) volume)
    (h0 : f =ᵐ[volume.restrict (sectorCollarSet ω)] 0) :
    ∫ x in (extendedSectorDomain ω : Set _), f x = ∫ x in (sectorDomain ω : Set _), f x := by
  have hsub := sectorDomain_le_extendedSectorDomain ω
  rw [(union_sdiff_cancel hsub).symm, setIntegral_union disjoint_sdiff_self_right
    (measurableSet_sectorCollarSet ω) (hf.mono_set hsub) (hf.mono_set sdiff_subset),
    integral_eq_zero_of_ae h0, add_zero]

private lemma witness_gradient_ae_eq_zero {ω : ℝ} {w : SectorExtH1 ω}
    (hw : (TauCeti.W1p.value w : _ → ℝ) =ᵐ[volume.restrict (sectorCollarSet ω)] 0) :
    (TauCeti.W1p.gradient w : _ → _) =ᵐ[volume.restrict (sectorCollarSet ω)] 0 := by
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨(extendedSectorDomain ω : Set _) ∩ {x | 1 < ‖x‖},
    (extendedSectorDomain ω).isOpen.inter (isOpen_lt continuous_const continuous_norm)⟩
  have hU_sub : (U : Set _) ⊆ sectorCollarSet ω := fun _ ⟨hxD, hx1⟩ ↦
    ⟨hxD, fun hxΩ ↦ not_lt_of_ge hx1.le (mem_sectorDomain_iff.mp hxΩ).2.1⟩
  have hgU := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (V := U) (fun _ hx ↦ hx.1)
    (ae_restrict_of_ae_restrict_of_subset hU_sub hw)
  have hnull : volume (sectorCollarSet ω \ (U : Set _)) = 0 :=
    measure_mono_null (fun x ⟨⟨hxD, hxnotΩ⟩, hxnotU⟩ ↦ by
      have hxD' := mem_extendedSectorDomain_iff.mp hxD; rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (not_lt.mp fun hgt ↦ hxnotU ⟨hxD, hgt⟩)
        (not_lt.mp fun hlt ↦ hxnotΩ (mem_sectorDomain_iff.mpr ⟨hxD'.1, hlt, hxD'.2.2⟩)))
      (volume.addHaar_sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  change ∀ᵐ x ∂volume.restrict (sectorCollarSet ω), TauCeti.W1p.gradient w x = 0
  rw [ae_restrict_iff' (measurableSet_sectorCollarSet ω)]
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hgU
  filter_upwards [hgU, compl_mem_ae_iff.mpr hnull] with x hxU hxN hxC
  exact hxU (by_contra fun h ↦ hxN ⟨hxC, h⟩)

private lemma witness_norm_eq {ω : ℝ} {w : SectorExtH1 ω}
    (hw : (TauCeti.W1p.value w : _ → ℝ) =ᵐ[volume.restrict (sectorCollarSet ω)] 0) :
    ‖w‖ = ‖TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) w‖ := by
  set v := TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) w
  have hsub := sectorDomain_le_extendedSectorDomain ω
  have hv : ‖TauCeti.W1p.value w‖ ^ 2 = ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq w,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq v]
    exact (setIntegral_ext_eq_sector (f := fun x ↦ TauCeti.W1p.value w x ^ 2)
      (Lp.memLp (TauCeti.W1p.value w)).integrable_sq (hw.mono fun _ hx ↦ by
        simp only [Pi.zero_apply] at hx; simp [hx])).trans (integral_congr_ae
      ((TauCeti.W1p.value_restrictL_ae hsub w).symm.mono fun _ hx ↦ by dsimp only; rw [hx]))
  have hg : ‖TauCeti.W1p.gradient w‖ ^ 2 = ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v]
    exact (setIntegral_ext_eq_sector (f := fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2)
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
      ((witness_gradient_ae_eq_zero hw).mono fun _ hx ↦
        by simp only [Pi.zero_apply] at hx; simp [hx])).trans (integral_congr_ae
      ((TauCeti.W1p.gradient_restrictL_ae hsub w).symm.mono fun _ hx ↦ by dsimp only; rw [hx]))
  have hn : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv, hg]
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- `sectorV0 ω` is a closed subspace of `SectorH1 ω`, hence a Hilbert space under the `H¹` norm. -/
theorem isClosed_sectorV0 (ω : ℝ) : IsClosed (sectorV0 ω : Set (SectorH1 ω)) := by
  rw [← isSeqClosed_iff_isClosed]; intro seq v hmem hlim; choose w hw_res hw_zero using hmem
  have hcauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_zero : (TauCeti.W1p.value (w m - w n) : _ → ℝ)
        =ᵐ[volume.restrict (sectorCollarSet ω)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (TauCeti.W1p.value_sub_ae (w m) (w n)), hw_zero m, hw_zero n] with x h1 h2 h3
      simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3, sub_zero]
    rw [dist_eq_norm, witness_norm_eq hsub_zero, map_sub, hw_res m, hw_res n, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w_lim, tendsto_nhds_unique ((TauCeti.W1p.restrictL _).continuous.tendsto _ |>.comp hw_lim)
    (by simpa only [Function.comp_def, hw_res] using hlim), ?_⟩
  have hint_zero : ∫ x in sectorCollarSet ω, (TauCeti.W1p.value w_lim x) ^ 2 = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (show Tendsto (fun n ↦ ‖w n - w_lim‖ ^ 2) atTop (𝓝 0) by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).pow 2) fun n ↦ ?_)
      (setIntegral_nonneg (measurableSet_sectorCollarSet ω) fun _ _ ↦ sq_nonneg _)
    have hsub_eq : ∀ᵐ x ∂volume.restrict (sectorCollarSet ω),
        (TauCeti.W1p.value w_lim x) ^ 2 = (TauCeti.W1p.value (w n - w_lim) x) ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (TauCeti.W1p.value_sub_ae (w n) w_lim), hw_zero n] with x h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2; rw [h1, h2, zero_sub, neg_sq]
    rw [integral_congr_ae hsub_eq]
    exact (setIntegral_mono_set ((Lp.memLp (TauCeti.W1p.value (w n - w_lim))).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) sdiff_subset.eventuallySubset).trans
      ((TauCeti.W1p.integral_value_sq_eq_norm_value_sq _).trans_le <| by
        nlinarith [TauCeti.W1p.norm_value_le (w n - w_lim),
          norm_nonneg (TauCeti.W1p.value (w n - w_lim))])
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((Lp.memLp (TauCeti.W1p.value w_lim)).integrable_sq).mono_measure
      (Measure.restrict_mono sdiff_subset le_rfl))).mp hint_zero] with _ hx using
    sq_eq_zero_iff.mp hx
/-- `sectorV0 ω` is complete with respect to the induced `H¹(Ω)` norm. -/
theorem completeSpace_sectorV0 (ω : ℝ) : CompleteSpace (sectorV0 ω) :=
  (isClosed_sectorV0 ω).completeSpace_coe

/-- Stiffness bilinear form `a(u, v) = ∫_Ω ∇u · ∇v dx` on `SectorH1 ω` (line 602). -/
def sectorStiffnessForm (ω : ℝ) : SectorH1 ω →ₗ[ℝ] SectorH1 ω →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ)
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.gradientL_apply, inner_add_left])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.gradientL_apply, real_inner_smul_left])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.gradientL_apply, inner_add_right])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.gradientL_apply, real_inner_smul_right])
/-- Explicit formula for `sectorStiffnessForm`. -/
theorem sectorStiffnessForm_def (ω : ℝ) (u v : SectorH1 ω) :
    sectorStiffnessForm ω u v = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by rfl
@[simp, grind =] theorem sectorStiffnessForm_apply (ω : ℝ) (u v : SectorH1 ω) :
    sectorStiffnessForm ω u v = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by rfl
/-- Integral representation `a(u, v) = ∫_Ω ⟪∇u(x), ∇v(x)⟫ dx` (line 602). -/
theorem sectorStiffnessForm_eq_setIntegral (ω : ℝ) (u v : SectorH1 ω) :
    sectorStiffnessForm ω u v = ∫ x in (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [sectorStiffnessForm_apply, L2.inner_def]
/-- Symmetry `a(u, v) = a(v, u)` of `sectorStiffnessForm`. -/
theorem sectorStiffnessForm_comm (ω : ℝ) (u v : SectorH1 ω) :
    sectorStiffnessForm ω u v = sectorStiffnessForm ω v u := by simp [real_inner_comm]
/-- Diagonal evaluation `a(u, u) = ‖∇u‖_{L²(Ω)}²`. -/
theorem sectorStiffnessForm_self_eq_norm_gradient_sq (ω : ℝ) (u : SectorH1 ω) :
    sectorStiffnessForm ω u u = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  rw [sectorStiffnessForm_apply, real_inner_self_eq_norm_sq]
/-- Boundedness `|a(u, v)| ≤ ‖u‖_V ‖v‖_V` on `SectorH1 ω` (line 612). -/
theorem abs_sectorStiffnessForm_le (ω : ℝ) (u v : SectorH1 ω) :
    |sectorStiffnessForm ω u v| ≤ ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (TauCeti.W1p.norm_gradient_le u)
    (TauCeti.W1p.norm_gradient_le v) (norm_nonneg _) (norm_nonneg _))

/-- Mass bilinear form `m(u, v) = ∫_Ω u v dx` on `SectorH1 ω` (line 603). -/
def sectorMassForm (ω : ℝ) : SectorH1 ω →ₗ[ℝ] SectorH1 ω →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ)
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.valueL_apply, inner_add_left])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.valueL_apply, real_inner_smul_left])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.valueL_apply, inner_add_right])
    (fun _ _ _ ↦ by simp [← TauCeti.W1p.valueL_apply, real_inner_smul_right])
/-- Explicit formula for `sectorMassForm`. -/
theorem sectorMassForm_def (ω : ℝ) (u v : SectorH1 ω) :
    sectorMassForm ω u v = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ := by rfl
@[simp, grind =] theorem sectorMassForm_apply (ω : ℝ) (u v : SectorH1 ω) :
    sectorMassForm ω u v = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ := by rfl
/-- Integral representation `m(u, v) = ∫_Ω u(x) v(x) dx` (line 603). -/
theorem sectorMassForm_eq_setIntegral (ω : ℝ) (u v : SectorH1 ω) :
    sectorMassForm ω u v = ∫ x in (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  rw [sectorMassForm_apply, TauCeti.W1p.inner_value_eq_setIntegral]
/-- Symmetry `m(u, v) = m(v, u)` of `sectorMassForm`. -/
theorem sectorMassForm_comm (ω : ℝ) (u v : SectorH1 ω) :
    sectorMassForm ω u v = sectorMassForm ω v u := by simp [real_inner_comm]
/-- Diagonal evaluation `m(u, u) = ‖u‖_{L²(Ω)}²`. -/
theorem sectorMassForm_self_eq_norm_value_sq (ω : ℝ) (u : SectorH1 ω) :
    sectorMassForm ω u u = ‖TauCeti.W1p.value u‖ ^ 2 := by
  rw [sectorMassForm_apply, real_inner_self_eq_norm_sq]
/-- Boundedness `|m(u, v)| ≤ ‖u‖_V ‖v‖_V` on `SectorH1 ω` (line 613). -/
theorem abs_sectorMassForm_le (ω : ℝ) (u v : SectorH1 ω) :
    |sectorMassForm ω u v| ≤ ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (TauCeti.W1p.norm_value_le u)
    (TauCeti.W1p.norm_value_le v) (norm_nonneg _) (norm_nonneg _))

/-! ### Sector cutoffs, cutoff integration by parts, and Hardy–Friedrichs coercivity -/

/-- Smooth radial cutoff vanishing on `(-∞, δ]` and equal to `1` on `[2δ, ∞)`. -/
abbrev sectorInnerCutoff (δ r : ℝ) : ℝ := Real.smoothTransition (r / δ - 1)
/-- Smooth angular cutoff vanishing outside `(ε, ω - ε)` and equal to `1` on `[2ε, ω - 2ε]`. -/
abbrev sectorAngularCutoff (ω ε φ : ℝ) : ℝ :=
  Real.smoothTransition (φ / ε - 1) * Real.smoothTransition ((ω - φ) / ε - 1)
private abbrev outerCutoff (r : ℝ) : ℝ := Real.smoothTransition (6 - 4 * r)
/-- Smooth compactly supported cutoff on `extendedSectorDomain ω` equal to
`sectorInnerCutoff δ ‖x‖ * sectorAngularCutoff ω ε (sectorAngle x)` on `sectorDomain ω`. -/
def sectorCutoff (ω δ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sectorSlitPlane.indicator (fun y ↦
    sectorInnerCutoff δ ‖y‖ * sectorAngularCutoff ω ε (sectorAngle y) * outerCutoff ‖y‖) x
/-- Explicit formula for `sectorCutoff`. -/
theorem sectorCutoff_def (ω δ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : sectorCutoff ω δ ε x =
    sectorSlitPlane.indicator (fun y ↦ sectorInnerCutoff δ ‖y‖ *
      sectorAngularCutoff ω ε (sectorAngle y) * Real.smoothTransition (6 - 4 * ‖y‖)) x := by rfl
private def sectorCutoffSupport (ω δ ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Function.uncurry polarPoint '' (Icc δ (3 / 2) ×ˢ Icc ε (ω - ε))
private lemma isCompact_sectorCutoffSupport (ω δ ε : ℝ) : IsCompact (sectorCutoffSupport ω δ ε) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_polarPoint
/-- Evaluation of `sectorCutoff` on `sectorSlitPlane`. -/
theorem sectorCutoff_of_mem (ω δ ε : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorSlitPlane) :
    sectorCutoff ω δ ε x = sectorInnerCutoff δ ‖x‖ * sectorAngularCutoff ω ε (sectorAngle x) *
      Real.smoothTransition (6 - 4 * ‖x‖) := by rw [sectorCutoff, Set.indicator_of_mem hx]
/-- Evaluation of `sectorCutoff` on `sectorDomain ω` (where `6 - 4 ‖x‖ > 2`). -/
theorem sectorCutoff_of_mem_sectorDomain {ω δ ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorDomain ω) :
    sectorCutoff ω δ ε x = sectorInnerCutoff δ ‖x‖ * sectorAngularCutoff ω ε (sectorAngle x) := by
  have hx' := mem_sectorDomain_iff.mp hx
  rw [sectorCutoff_of_mem ω δ ε hx'.1, Real.smoothTransition.one_of_one_le (by linarith [hx'.2.1]),
    mul_one]

private lemma sectorCutoffSupport_subset {ω δ ε : ℝ} (hω : ω ≤ 2 * Real.pi)
    (hδ : 0 < δ) (hε : 0 < ε) :
    sectorCutoffSupport ω δ ε ⊆ (extendedSectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro _ ⟨⟨r, φ⟩, ⟨⟨hr1, hr2⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩
  dsimp only [Function.uncurry] at hr1 hr2 hφ1 hφ2 ⊢
  have hr_pos : 0 < r := hδ.trans_le hr1
  have hφ_ioo : φ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  rw [SetLike.mem_coe, mem_extendedSectorDomain_iff, norm_polarPoint_of_nonneg hr_pos.le,
    sectorAngle_polarPoint hr_pos hφ_ioo]
  exact ⟨polarPoint_mem_sectorSlitPlane hr_pos hφ_ioo, by linarith, by linarith⟩

private lemma support_sectorCutoff_subset {ω δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Function.support (sectorCutoff ω δ ε) ⊆ sectorCutoffSupport ω δ ε := by
  intro x hx_supp; rw [Function.mem_support, sectorCutoff] at hx_supp
  by_cases hx_slit : x ∈ sectorSlitPlane
  · rw [Set.indicator_of_mem hx_slit] at hx_supp
    have hin : sectorInnerCutoff δ ‖x‖ ≠ 0 := fun h0 ↦ hx_supp (by rw [h0]; ring)
    have hang : sectorAngularCutoff ω ε (sectorAngle x) ≠ 0 := fun h0 ↦ hx_supp (by rw [h0]; ring)
    have hout : outerCutoff ‖x‖ ≠ 0 := fun h0 ↦ hx_supp (by rw [h0]; ring)
    have hr_ge : δ ≤ ‖x‖ := not_lt.mp fun hlt ↦
      hin (Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hδ]; linarith))
    have hr_le : ‖x‖ ≤ 3 / 2 := not_lt.mp fun hgt ↦
      hout (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hφ_ge : ε ≤ sectorAngle x := not_lt.mp fun hlt ↦ hang <| by
      rw [sectorAngularCutoff, Real.smoothTransition.zero_of_nonpos
        (by rw [sub_nonpos, div_le_one hε]; linarith : sectorAngle x / ε - 1 ≤ 0), zero_mul]
    have hφ_le : sectorAngle x ≤ ω - ε := not_lt.mp fun hgt ↦ hang <| by
      rw [sectorAngularCutoff, Real.smoothTransition.zero_of_nonpos
        (by rw [sub_nonpos, div_le_one hε]; linarith : (ω - sectorAngle x) / ε - 1 ≤ 0), mul_zero]
    exact ⟨(‖x‖, sectorAngle x), ⟨⟨hr_ge, hr_le⟩, ⟨hφ_ge, hφ_le⟩⟩, polarPoint_norm_sectorAngle x⟩
  · rw [Set.indicator_of_notMem hx_slit] at hx_supp; exact (hx_supp rfl).elim

/-- Smoothness (`C^∞`) of `sectorCutoff ω δ ε` on `ℝ²` for `ω ≤ 2π`, `0 < δ`, `0 < ε`. -/
theorem contDiff_sectorCutoff {ω δ ε : ℝ} (hω : ω ≤ 2 * Real.pi)
    (hδ : 0 < δ) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (sectorCutoff ω δ ε) := by
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x ∈ sectorSlitPlane
  · have hev : sectorCutoff ω δ ε =ᶠ[𝓝 x] fun y ↦
        sectorInnerCutoff δ ‖y‖ * sectorAngularCutoff ω ε (sectorAngle y) * outerCutoff ‖y‖ := by
      filter_upwards [isOpen_sectorSlitPlane.mem_nhds hx] with y hy
      exact sectorCutoff_of_mem ω δ ε hy
    have hnorm := contDiffAt_norm ℝ (ne_zero_of_mem_sectorSlitPlane hx) (n := (⊤ : ℕ∞))
    have hang_cd := contDiffAt_sectorAngle hx (n := (⊤ : ℕ∞))
    have hin := Real.smoothTransition.contDiff.contDiffAt.comp x
      ((hnorm.div_const δ).sub (contDiffAt_const (c := (1 : ℝ))))
    have hout := Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const (c := (6 : ℝ))).sub ((contDiffAt_const (c := (4 : ℝ))).mul hnorm))
    have hang := (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((hang_cd.div_const ε).sub (contDiffAt_const (c := (1 : ℝ))))).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp x
        ((((contDiffAt_const (c := ω)).sub hang_cd).div_const ε).sub (contDiffAt_const (c := 1))))
    exact ((hin.mul hang).mul hout).congr_of_eventuallyEq hev
  · have hxK : x ∉ sectorCutoffSupport ω δ ε := fun hmem ↦
      hx (mem_extendedSectorDomain_iff.mp (sectorCutoffSupport_subset hω hδ hε hmem)).1
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_sectorCutoffSupport ω δ ε).isClosed.isOpen_compl.mem_nhds hxK]
      with y hy using Function.notMem_support.mp fun hs ↦ hy (support_sectorCutoff_subset hδ hε hs)

/-- Bounds `0 ≤ sectorCutoff ω δ ε x ≤ 1` everywhere on `ℝ²`. -/
theorem sectorCutoff_nonneg_le_one (ω δ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sectorCutoff ω δ ε x ∧ sectorCutoff ω δ ε x ≤ 1 := by
  by_cases hx : x ∈ sectorSlitPlane
  · rw [sectorCutoff_of_mem ω δ ε hx]
    have u_bd (t : ℝ) : 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have mul_bd {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 :=
      ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩
    exact mul_bd (mul_bd (u_bd _) (mul_bd (u_bd _) (u_bd _))) (u_bd _)
  · rw [sectorCutoff, Set.indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩

/-- Plateau value `sectorCutoff ω δ ε x = 1` away from the corner and angular rays. -/
theorem sectorCutoff_eq_one_of_bounds {ω δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomain ω) (hr : 2 * δ ≤ ‖x‖)
    (hφ1 : 2 * ε ≤ sectorAngle x) (hφ2 : 2 * ε ≤ ω - sectorAngle x) :
    sectorCutoff ω δ ε x = 1 := by
  rw [sectorCutoff_of_mem_sectorDomain hx, sectorInnerCutoff, sectorAngularCutoff,
    Real.smoothTransition.one_of_one_le (x := ‖x‖ / δ - 1)
      (by rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]; exact hr),
    Real.smoothTransition.one_of_one_le (x := sectorAngle x / ε - 1)
      (by rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hε]; exact hφ1),
    Real.smoothTransition.one_of_one_le (x := (ω - sectorAngle x) / ε - 1)
      (by rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hε]; exact hφ2)]
  ring

/-- Radial homogeneity `fderiv ℝ sectorAngle x x = 0` on `sectorSlitPlane`. -/
theorem fderiv_sectorAngle_self {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorSlitPlane) :
    fderiv ℝ sectorAngle x x = 0 := by
  have h1 := ((contDiffAt_sectorAngle hx (n := 1)).differentiableAt one_ne_zero
    ).hasFDerivAt.comp_hasDerivAt_of_eq 1
    (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  refine h1.unique ((hasDerivAt_const (1 : ℝ) (sectorAngle x)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds zero_lt_one] with t ht; dsimp only [Function.comp_apply]
  rw [sectorAngle_apply, sectorAngle_apply, map_smul, Complex.real_smul, ← mul_neg,
    Complex.arg_real_mul _ ht]

/-- Fréchet derivative decomposition of `sectorCutoff ω δ ε` on `sectorDomain ω`. -/
theorem fderiv_sectorCutoff_of_mem_sectorDomain {ω δ ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorDomain ω) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (sectorCutoff ω δ ε) x w =
      sectorAngularCutoff ω ε (sectorAngle x) *
        (deriv (sectorInnerCutoff δ) ‖x‖ * fderiv ℝ norm x w) +
      sectorInnerCutoff δ ‖x‖ *
        (deriv (sectorAngularCutoff ω ε) (sectorAngle x) * fderiv ℝ sectorAngle x w) := by
  have hx' := mem_sectorDomain_iff.mp hx
  have hev : sectorCutoff ω δ ε =ᶠ[𝓝 x]
      fun y ↦ sectorInnerCutoff δ ‖y‖ * sectorAngularCutoff ω ε (sectorAngle y) := by
    filter_upwards [(sectorDomain ω).isOpen.mem_nhds hx] with y hy using
      sectorCutoff_of_mem_sectorDomain hy
  have hin_fd := ((by fun_prop : DifferentiableAt ℝ (sectorInnerCutoff δ) ‖x‖).hasDerivAt
    ).comp_hasFDerivAt x (((contDiffAt_norm ℝ (ne_zero_of_mem_sectorSlitPlane hx'.1)
      (n := 1)).differentiableAt one_ne_zero).hasFDerivAt)
  have hang_fd := ((by fun_prop : DifferentiableAt ℝ (sectorAngularCutoff ω ε) (sectorAngle x)
    ).hasDerivAt).comp_hasFDerivAt x
    (((contDiffAt_sectorAngle hx'.1 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt)
  rw [((hin_fd.mul hang_fd).congr_of_eventuallyEq hev).fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]; ring

/-- Cutoff divergence integration by parts on `sectorDomain ω` for `v ∈ sectorV0 ω` against any
smooth vector field `F` on `sectorSlitPlane`. -/
theorem setIntegral_divergence_sectorCutoff_smul_of_mem_sectorV0 {ω δ ε : ℝ}
    (hω : ω ≤ 2 * Real.pi) (hδ : 0 < δ) (hε : 0 < ε)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F sectorSlitPlane) {v : SectorH1 ω} (hv : v ∈ sectorV0 ω) :
    IntegrableOn (fun x ↦ (sectorCutoff ω δ ε x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
        fderiv ℝ (sectorCutoff ω δ ε) x (F x)) * TauCeti.W1p.value v x)
        (sectorDomain ω : Set _) volume ∧
      IntegrableOn (fun x ↦ sectorCutoff ω δ ε x * ⟪F x, TauCeti.W1p.gradient v x⟫_ℝ)
        (sectorDomain ω : Set _) volume ∧
      ∫ x in (sectorDomain ω : Set _), (sectorCutoff ω δ ε x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
          fderiv ℝ (sectorCutoff ω δ ε) x (F x)) * TauCeti.W1p.value v x =
        -∫ x in (sectorDomain ω : Set _),
          sectorCutoff ω δ ε x * ⟪F x, TauCeti.W1p.gradient v x⟫_ℝ := by
  obtain ⟨W, hres, hW_val0⟩ := hv; have hW_grad0 := witness_gradient_ae_eq_zero hW_val0
  have hsupp : Function.support (fun x ↦ sectorCutoff ω δ ε x • F x) ⊆
      sectorCutoffSupport ω δ ε := fun x hx ↦
    support_sectorCutoff_subset hδ hε fun h0 ↦ hx (by simp [h0])
  let Φ : 𝓓(extendedSectorDomain ω, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ sectorCutoff ω δ ε x • F x, by
      rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x ∈ sectorSlitPlane
      · exact ((contDiff_sectorCutoff hω hδ hε).contDiffAt).smul
          (hF.contDiffAt (isOpen_sectorSlitPlane.mem_nhds hx))
      · have hxK : x ∉ sectorCutoffSupport ω δ ε := fun hmem ↦
          hx (mem_extendedSectorDomain_iff.mp (sectorCutoffSupport_subset hω hδ hε hmem)).1
        refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq ?_
        filter_upwards [(isCompact_sectorCutoffSupport ω δ ε).isClosed.isOpen_compl.mem_nhds hxK]
          with y hy using Function.notMem_support.mp fun hs ↦ hy (hsupp hs),
      HasCompactSupport.of_support_subset_isCompact (isCompact_sectorCutoffSupport ω δ ε) hsupp,
      (closure_minimal hsupp (isCompact_sectorCutoffSupport ω δ ε).isClosed).trans
        (sectorCutoffSupport_subset hω hδ hε)⟩
  have hibp := (TauCeti.W1p.hasWeakFDerivOn W).integral_divergenceCLM_smul_eq_neg_integral Φ
  have hsub := sectorDomain_le_extendedSectorDomain ω
  have hint_lD : IntegrableOn (fun x ↦ TestFunction.divergenceCLM Φ x * TauCeti.W1p.value W x)
      (extendedSectorDomain ω : Set _) volume := by
    simpa [smul_eq_mul] using (TestFunction.integrable_smul (TestFunction.divergenceCLM Φ)
      (TauCeti.W1p.hasWeakFDerivOn W).locallyIntegrableOn).integrableOn
  obtain ⟨C, hC⟩ := Φ.contDiff.continuous.bounded_above_of_compact_support Φ.hasCompactSupport
  have : IsFiniteMeasure
      (volume.restrict (extendedSectorDomain ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ, extendedSectorDomain_def]
        exact volume_sectorDomainRadius_lt_top 2 ω⟩
  have hint_rD : IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient W x, Φ x⟫_ℝ)
      (extendedSectorDomain ω : Set _) volume :=
    Integrable.mono' (((Lp.memLp (TauCeti.W1p.gradient W)).integrable one_le_two).norm.const_mul C)
      ((Lp.memLp (TauCeti.W1p.gradient W)).aestronglyMeasurable.inner (𝕜 := ℝ)
        Φ.contDiff.continuous.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  have hl : ∫ x, TestFunction.divergenceCLM Φ x • TauCeti.W1p.value W x =
      ∫ x in (sectorDomain ω : Set _), TestFunction.divergenceCLM Φ x * TauCeti.W1p.value W x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extendedSectorDomain ω : Set _))
      fun _ hxD ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦
        hxD ((TestFunction.tsupport_subset _) h)]).symm.trans (setIntegral_ext_eq_sector hint_lD
      (hW_val0.mono fun _ hx ↦ by simp at hx; simp [hx]))
  have hr : ∫ x, innerSL ℝ (TauCeti.W1p.gradient W x) (Φ x) =
      ∫ x in (sectorDomain ω : Set _), ⟪TauCeti.W1p.gradient W x, Φ x⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extendedSectorDomain ω : Set _))
      fun _ hxD ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦
        hxD (Φ.tsupport_subset h)]).symm.trans (setIntegral_ext_eq_sector hint_rD
      (hW_grad0.mono fun _ hx ↦ by simp at hx; simp [hx]))
  have hdiv_eq (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (sectorDomain ω : Set _)) :
      TestFunction.divergenceCLM Φ x = sectorCutoff ω δ ε x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
        fderiv ℝ (sectorCutoff ω δ ε) x (F x) := by
    rw [TestFunction.divergenceCLM_apply]
    exact TauCeti.trace_fderiv_smul ((contDiff_sectorCutoff hω hδ hε).differentiable (by simp) x)
      (((hF.contDiffAt (isOpen_sectorSlitPlane.mem_nhds (mem_sectorDomain_iff.mp hx).1)).of_le
        (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero)
  have hl_ae : (fun x ↦ TestFunction.divergenceCLM Φ x * TauCeti.W1p.value W x)
      =ᵐ[volume.restrict (sectorDomain ω : Set _)] fun x ↦ (sectorCutoff ω δ ε x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
        fderiv ℝ (sectorCutoff ω δ ε) x (F x)) * TauCeti.W1p.value v x := by
    filter_upwards [(ae_restrict_iff' (sectorDomain ω).isOpen.measurableSet).mpr
      (Eventually.of_forall hdiv_eq), hres ▸ TauCeti.W1p.value_restrictL_ae hsub W]
      with x h1 h2 using by rw [h1, h2]
  have hr_ae : (fun x ↦ ⟪TauCeti.W1p.gradient W x, Φ x⟫_ℝ)
      =ᵐ[volume.restrict (sectorDomain ω : Set _)]
        fun x ↦ sectorCutoff ω δ ε x * ⟪F x, TauCeti.W1p.gradient v x⟫_ℝ :=
    (hres ▸ TauCeti.W1p.gradient_restrictL_ae hsub W).mono fun x hx ↦ by
      change ⟪TauCeti.W1p.gradient W x, sectorCutoff ω δ ε x • F x⟫_ℝ = _
      rw [← hx, real_inner_smul_right, real_inner_comm]
  change ∫ x, TestFunction.divergenceCLM Φ x • TauCeti.W1p.value W x =
    -∫ x, innerSL ℝ (TauCeti.W1p.gradient W x) (Φ x) at hibp
  rw [hl, hr, integral_congr_ae hl_ae, integral_congr_ae hr_ae] at hibp
  exact ⟨(hint_lD.mono_set hsub).congr_fun_ae hl_ae, (hint_rD.mono_set hsub).congr_fun_ae hr_ae,
    hibp⟩

private def sqTrunc (n : ℕ) (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2 / ((n : ℝ) + 1))
private lemma contDiff_sqTrunc (n : ℕ) : ContDiff ℝ 1 (sqTrunc n) :=
  (contDiff_id.pow 2).div (contDiff_const.add ((contDiff_id.pow 2).div_const _))
    fun _ ↦ by positivity
private lemma deriv_sqTrunc_bounds (n : ℕ) (t : ℝ) :
    ‖deriv (sqTrunc n) t‖₊ ≤ ((n + 1 : ℕ) : ℝ≥0) ∧ (deriv (sqTrunc n) t) ^ 2 ≤ 4 * sqTrunc n t := by
  set c : ℝ := (n : ℝ) + 1; set d : ℝ := 1 + t ^ 2 / c
  have hc0 : 0 < c := by positivity
  have hd0 : 0 < d := by positivity
  have hd1 : 1 ≤ d := le_add_of_nonneg_right (div_nonneg (sq_nonneg t) hc0.le)
  have hcd : c * d = c + t ^ 2 := by dsimp [d]; field_simp [hc0.ne']
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hderiv : deriv (sqTrunc n) t = 2 * t / d ^ 2 :=
    ((h1.div (by simpa using (h1.div_const c).const_add 1) hd0.ne').congr_deriv
      (by dsimp [d]; field_simp [hd0.ne']; ring)).deriv
  rw [hderiv]; refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
    change |2 * t / d ^ 2| ≤ c
    rw [abs_div, abs_of_pos (pow_pos hd0 2), div_le_iff₀ (pow_pos hd0 2)]
    have h2t : |2 * t| ≤ 1 + t ^ 2 := by
      rw [abs_mul, abs_of_pos zero_lt_two]; nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    nlinarith [sq_nonneg (d - 1), Nat.cast_nonneg (α := ℝ) n]
  · change (2 * t / d ^ 2) ^ 2 ≤ 4 * (t ^ 2 / d)
    rw [div_pow, (mul_div_assoc 4 (t ^ 2) d).symm, div_le_div_iff₀ (pow_pos (pow_pos hd0 2) 2) hd0]
    nlinarith [sq_nonneg t, sq_nonneg (d - 1), sq_nonneg (d ^ 2 - 1)]

/-- Fractional Hardy inequality on `sectorV0 ω` (`ω ∈ (0, 2π]`, `γ ∈ [0, 1)`):
`‖x‖^{-2γ} u(x)²` is integrable on `sectorDomain ω` with integral at most `(1 - γ)⁻² ‖∇u‖_{L²}²`. -/
theorem setIntegral_rpow_value_sq_le_of_mem_sectorV0 {ω γ : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    (hγ : γ ∈ Ico 0 1) {u : SectorH1 ω} (hu : u ∈ sectorV0 ω) :
    IntegrableOn (fun x ↦ ‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2) (sectorDomain ω) volume ∧
      ∫ x in (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2 ≤
        (1 / (1 - γ) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  obtain ⟨w, hres, hw0⟩ := hu
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2; have hmΩ := (sectorDomain ω).isOpen.measurableSet
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ ((‖y‖ ^ 2) ^ (-γ)) • y
  have hF_rpow (x : EuclideanSpace ℝ (Fin 2)) : (‖x‖ ^ 2) ^ (-γ) = ‖x‖ ^ (-2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]; ring_nf
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F sectorSlitPlane := fun x hx ↦
    ((((contDiff_norm_sq ℝ).contDiffAt).rpow_const_of_ne
      (pow_ne_zero 2 (norm_pos_of_mem_sectorSlitPlane hx).ne')).smul contDiffAt_id).contDiffWithinAt
  have hstep {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (n : ℕ) :
      IntegrableOn (fun x ↦ sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ) *
          sqTrunc n (TauCeti.W1p.value u x)) (sectorDomain ω : Set _) volume ∧
        ∫ x in (sectorDomain ω : Set _), sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ) *
          sqTrunc n (TauCeti.W1p.value u x) ≤ (1 / (1 - γ) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    have hdb t := (deriv_sqTrunc_bounds n t).1
    let Wn := TauCeti.W1p.contDiffComp (by norm_num) (contDiff_sqTrunc n) hdb (by simp [sqTrunc]) w
    let un : SectorH1 ω := TauCeti.W1p.restrictL (sectorDomain_le_extendedSectorDomain ω) Wn
    have hWv := TauCeti.W1p.value_contDiffComp_ae (p := 2) (by norm_num) (contDiff_sqTrunc n)
      hdb (by simp [sqTrunc]) w
    have hWg := TauCeti.W1p.gradient_contDiffComp_ae (p := 2) (by norm_num) (contDiff_sqTrunc n)
      hdb (by simp [sqTrunc]) w
    have hun_mem : un ∈ sectorV0 ω := ⟨Wn, rfl, by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hWv, hw0] with x hv hx0
      change TauCeti.W1p.value Wn x = 0; rw [hv, hx0]; simp [sqTrunc]⟩
    obtain ⟨hintL, hintR, hibp⟩ :=
      setIntegral_divergence_sectorCutoff_smul_of_mem_sectorV0 hω.2 hδ hε hF_cd hun_mem
    have hsub := sectorDomain_le_extendedSectorDomain ω
    have hae_val : (TauCeti.W1p.value un : _ → ℝ) =ᵐ[volume.restrict (sectorDomain ω : Set _)]
        fun x ↦ sqTrunc n (TauCeti.W1p.value u x) := by
      filter_upwards [TauCeti.W1p.value_restrictL_ae hsub Wn, ae_restrict_of_ae_restrict_of_subset
        hsub hWv, hres ▸ TauCeti.W1p.value_restrictL_ae hsub w] with x h1 h2 h3; rw [h1, h2, h3]
    have hae_grad : (fun x ↦ sectorCutoff ω δ ε x * ⟪F x, TauCeti.W1p.gradient un x⟫_ℝ)
        =ᵐ[volume.restrict (sectorDomain ω : Set _)] fun x ↦
          deriv (sqTrunc n) (TauCeti.W1p.value u x) *
            ⟪TauCeti.W1p.gradient u x, (sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ)) • x⟫_ℝ := by
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae hsub Wn,
        ae_restrict_of_ae_restrict_of_subset hsub hWg, hres ▸ TauCeti.W1p.value_restrictL_ae hsub w,
        hres ▸ TauCeti.W1p.gradient_restrictL_ae hsub w] with x h1 h2 h3 h4
      dsimp only [F]; rw [hF_rpow, h1, h2, h3, h4, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm]; ring
    rw [integral_congr_ae (hae_val.mono fun x hx ↦ congrArg (_ * ·) hx),
      integral_congr_ae hae_grad] at hibp
    have hint_div := hintL.congr_fun_ae (hae_val.mono fun x hx ↦ congrArg (_ * ·) hx)
    have hint_rhs := (hintR.congr_fun_ae hae_grad).neg
    have hdiv_ge (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ sectorDomain ω) :
        2 * (1 - γ) * (sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ)) ≤ sectorCutoff ω δ ε x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
          fderiv ℝ (sectorCutoff ω δ ε) x (F x) := by
      have hx' := mem_sectorDomain_iff.mp hx; have hx0 := ne_zero_of_mem_sectorSlitPlane hx'.1
      have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
      have hrp_fd := TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 * γ) hx0
      have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) =
          2 * (1 - γ) * ‖x‖ ^ (-2 * γ) := by
        rw [show F = fun y ↦ (‖y‖ ^ (-2 * γ)) • id y from funext fun y ↦ by simp [F, hF_rpow],
          TauCeti.trace_fderiv_smul hrp_fd.differentiableAt differentiableAt_id, hrp_fd.fderiv]
        simp only [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
          finrank_euclideanSpace_fin, Nat.cast_ofNat, smul_apply, innerSL_apply_apply, id_eq,
          real_inner_self_eq_norm_sq, smul_eq_mul]
        rw [mul_assoc, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hr,
          show -2 * γ - 2 + (2 : ℕ) = -2 * γ by push_cast; ring]; ring
      have hcut_fd : 0 ≤ fderiv ℝ (sectorCutoff ω δ ε) x (F x) := by
        rw [fderiv_sectorCutoff_of_mem_sectorDomain hx]; dsimp only [F]
        rw [hF_rpow, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fderiv_sectorAngle_self hx'.1,
          mul_zero, mul_zero, mul_zero, add_zero, (TauCeti.hasFDerivAt_norm_of_ne hx0).fderiv]
        simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
        have hdin : 0 ≤ deriv (sectorInnerCutoff δ) ‖x‖ := Monotone.deriv_nonneg fun _ _ hab ↦
          Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right hab hδ.le) 1)
        have hang := mul_nonneg (Real.smoothTransition.nonneg (sectorAngle x / ε - 1))
          (Real.smoothTransition.nonneg ((ω - sectorAngle x) / ε - 1))
        positivity
      rw [htr]; linarith
    have hintA : IntegrableOn (fun x ↦ sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ) *
        sqTrunc n (TauCeti.W1p.value u x)) (sectorDomain ω : Set _) volume :=
      Integrable.mono' (hint_div.const_mul (1 / (2 * (1 - γ))))
        ((((contDiff_sectorCutoff hω.2 hδ hε).continuous.aestronglyMeasurable.restrict).mul
          (continuous_norm.measurable.pow_const (-2 * γ)).aestronglyMeasurable).mul
          ((contDiff_sqTrunc n).continuous.comp_aestronglyMeasurable
            (Lp.memLp (TauCeti.W1p.value u)).aestronglyMeasurable))
        ((ae_restrict_iff' hmΩ).mpr <| Eventually.of_forall fun x hx ↦ by
          have hsq : 0 ≤ sqTrunc n (TauCeti.W1p.value u x) := by dsimp [sqTrunc]; positivity
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sectorCutoff_nonneg_le_one ω δ ε x).1
            (Real.rpow_nonneg (norm_nonneg x) (-2 * γ))) hsq),
            one_div_mul_eq_div, le_div_iff₀' (by linarith)]
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hdiv_ge x hx) hsq)
    have hlhs_lo : 2 * (1 - γ) * ∫ x in (sectorDomain ω : Set _),
        sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ) * sqTrunc n (TauCeti.W1p.value u x) ≤
        ∫ x in (sectorDomain ω : Set _), (sectorCutoff ω δ ε x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
          fderiv ℝ (sectorCutoff ω δ ε) x (F x)) * sqTrunc n (TauCeti.W1p.value u x) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hintA.const_mul _) hint_div hmΩ fun x hx ↦ by
        have hsq : 0 ≤ sqTrunc n (TauCeti.W1p.value u x) := by dsimp [sqTrunc]; positivity
        linarith [mul_le_mul_of_nonneg_right (hdiv_ge x hx) hsq]
    have hrhs_up : -∫ x in (sectorDomain ω : Set _), deriv (sqTrunc n) (TauCeti.W1p.value u x) *
        ⟪TauCeti.W1p.gradient u x, (sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ)) • x⟫_ℝ ≤
        (1 - γ) * (∫ x in (sectorDomain ω : Set _), sectorCutoff ω δ ε x * ‖x‖ ^ (-2 * γ) *
          sqTrunc n (TauCeti.W1p.value u x)) + (1 / (1 - γ)) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      have hintG := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hintA.const_mul _) (hintG.const_mul _),
        ← integral_neg]
      refine setIntegral_mono_on hint_rhs ((hintA.const_mul _).add (hintG.const_mul _)) hmΩ ?_
      intro x hx; rw [SetLike.mem_coe, mem_sectorDomain_iff] at hx
      have hr := norm_pos_of_mem_sectorSlitPlane hx.1
      let c₀ := sectorCutoff ω δ ε x; obtain ⟨hc₀_nn, hc₀_le⟩ := sectorCutoff_nonneg_le_one ω δ ε x
      let A := c₀ * ‖x‖ ^ (-2 * γ) * sqTrunc n (TauCeti.W1p.value u x)
      let B := ‖TauCeti.W1p.gradient u x‖ ^ 2
      let Y := -(deriv (sqTrunc n) (TauCeti.W1p.value u x) *
        ⟪TauCeti.W1p.gradient u x, (c₀ * ‖x‖ ^ (-2 * γ)) • x⟫_ℝ)
      have hrp_sq : (‖x‖ ^ (-2 * γ) * ‖x‖) ^ 2 ≤ ‖x‖ ^ (-2 * γ) := by
        rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-2 * γ)) 2, ← Real.rpow_mul hr.le,
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hr,
          show -2 * γ * (2 : ℕ) + (2 : ℕ) = -2 * γ + 2 * (1 - γ) by push_cast; ring,
          Real.rpow_add hr]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _)
          (Real.rpow_le_one hr.le hx.2.1.le (by linarith))
      have hY_sq : Y ^ 2 ≤ 4 * A * B := by
        have hY_abs : |Y| ≤ |deriv (sqTrunc n) (TauCeti.W1p.value u x)| *
            (c₀ * ‖x‖ ^ (-2 * γ) * ‖x‖) * ‖TauCeti.W1p.gradient u x‖ :=
          by dsimp [Y]; rw [abs_neg, abs_mul]; exact (mul_le_mul_of_nonneg_left
            (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq (by rw [norm_smul,
              Real.norm_of_nonneg (mul_nonneg hc₀_nn (Real.rpow_nonneg hr.le _))]; ring)
        have h4 : (deriv (sqTrunc n) (TauCeti.W1p.value u x)) ^ 2 *
            (c₀ ^ 2 * (‖x‖ ^ (-2 * γ) * ‖x‖) ^ 2) ≤ 4 * A :=
          (mul_le_mul (deriv_sqTrunc_bounds n (TauCeti.W1p.value u x)).2 (mul_le_mul
            (by dsimp [c₀]; nlinarith) hrp_sq (sq_nonneg _) hc₀_nn) (by positivity)
            (by dsimp [sqTrunc]; positivity)).trans_eq (by dsimp [A, c₀]; ring)
        have hsq := mul_self_le_mul_self (abs_nonneg Y) hY_abs
        rw [← sq, ← sq, sq_abs, mul_pow, mul_pow, sq_abs] at hsq
        exact (hsq.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
      have hdiff : ((1 - γ) * A + (1 / (1 - γ)) * B) ^ 2 - 4 * A * B =
          ((1 - γ) * A - (1 / (1 - γ)) * B) ^ 2 := by field_simp [h1γ.ne']; ring
      have hsum_nn : 0 ≤ (1 - γ) * A + (1 / (1 - γ)) * B := by dsimp [A, B, sqTrunc]; positivity
      change Y ≤ (1 - γ) * A + (1 / (1 - γ)) * B
      nlinarith [sq_nonneg ((1 - γ) * A - (1 / (1 - γ)) * B)]
    refine ⟨hintA, ?_⟩
    rw [show (1 / (1 - γ) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 =
        ((1 / (1 - γ)) * ‖TauCeti.W1p.gradient u‖ ^ 2) / (1 - γ) by field_simp [h1γ.ne'],
      le_div_iff₀ h1γ, mul_comm]; linarith
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 8); let εseq (k : ℕ) : ℝ := min (ω / 8) (δseq k)
  have hδ_pos (k : ℕ) : 0 < δseq k := by dsimp [δseq]; positivity
  have hε_pos (k : ℕ) : 0 < εseq k := lt_min (by linarith [hω.1]) (hδ_pos k)
  have hlim_pt (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (sectorDomain ω : Set _)) :
      Tendsto (fun k ↦ ENNReal.ofReal (sectorCutoff ω (δseq k) (εseq k) x * ‖x‖ ^ (-2 * γ) *
        sqTrunc k (TauCeti.W1p.value u x))) atTop
        (𝓝 (ENNReal.ofReal (‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2))) := by
    have hx' := mem_sectorDomain_iff.mp hx
    have h0 : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcut_ev : ∀ᶠ k in atTop, sectorCutoff ω (δseq k) (εseq k) x = 1 := by
      filter_upwards [h0.eventually (gt_mem_nhds (lt_min (half_pos (norm_pos_of_mem_sectorSlitPlane
        hx'.1)) (lt_min (half_pos (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx'.1).1)
        (half_pos (sub_pos.mpr hx'.2.2)))))] with k hk
      exact sectorCutoff_eq_one_of_bounds (hδ_pos k) (hε_pos k) hx
        (by linarith [(lt_min_iff.mp hk).1])
        (by linarith [(lt_min_iff.mp (lt_min_iff.mp hk).2).1, min_le_right (ω / 8) (δseq k)])
        (by linarith [(lt_min_iff.mp (lt_min_iff.mp hk).2).2, min_le_right (ω / 8) (δseq k)])
    have hden : Tendsto (fun k : ℕ ↦ 1 + (TauCeti.W1p.value u x) ^ 2 / ((k : ℝ) + 1)) atTop
        (𝓝 (1 + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hsq_lim : Tendsto (fun k : ℕ ↦ sqTrunc k (TauCeti.W1p.value u x)) atTop
        (𝓝 ((TauCeti.W1p.value u x) ^ 2)) := by
      simpa [Pi.div_def, sqTrunc, div_one] using
        (tendsto_const_nhds.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0))
    exact ENNReal.tendsto_ofReal <| by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).congr'
      (hcut_ev.mono fun _ hk ↦ hk.symm)).mul tendsto_const_nhds).mul hsq_lim
  have hfatou : ∫⁻ x in (sectorDomain ω : Set _),
      ENNReal.ofReal (‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2) ≤
      ENNReal.ofReal ((1 / (1 - γ) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2) := by
    rw [setLIntegral_congr_fun hmΩ fun x hx ↦ (hlim_pt x hx).liminf_eq.symm]
    refine (lintegral_liminf_le' fun k ↦ ((hstep (hδ_pos k) (hε_pos k)
      k).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal).trans (liminf_le_of_frequently_le' <|
      Frequently.of_forall fun k ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep (hδ_pos k) (hε_pos k) k).1
      (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg (sectorCutoff_nonneg_le_one ω _ _ x).1
        (Real.rpow_nonneg (norm_nonneg x) _)) (by dsimp [sqTrunc]; positivity))]
    exact ENNReal.ofReal_le_ofReal (hstep (hδ_pos k) (hε_pos k) k).2
  have hf_nn : ∀ᵐ x ∂volume.restrict (sectorDomain ω : Set _),
      0 ≤ ‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2 :=
    Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg _)
  have hf_meas : AEStronglyMeasurable (fun x ↦ ‖x‖ ^ (-2 * γ) * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (sectorDomain ω : Set _)) :=
    ((continuous_norm.measurable.pow_const (-2 * γ)).aestronglyMeasurable).mul
      ((Lp.memLp (TauCeti.W1p.value u)).integrable_sq.aestronglyMeasurable)
  refine ⟨⟨hf_meas, (hasFiniteIntegral_iff_ofReal hf_nn).mpr
    (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfatou

/-- Friedrichs inequality `‖u‖_{L²(Ω)} ≤ ‖∇u‖_{L²(Ω)}` on `sectorV0 ω` for `ω ∈ (0, 2π]`. -/
theorem norm_value_le_norm_gradient_of_mem_sectorV0 {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {u : SectorH1 ω} (hu : u ∈ sectorV0 ω) : ‖TauCeti.W1p.value u‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
  have h0 := (setIntegral_rpow_value_sq_le_of_mem_sectorV0 hω ⟨le_rfl, zero_lt_one⟩ hu).2
  simp only [mul_zero, Real.rpow_zero, one_mul, sub_zero, one_pow, div_one] at h0
  rw [TauCeti.W1p.integral_value_sq_eq_norm_value_sq] at h0
  nlinarith [norm_nonneg (TauCeti.W1p.value u), norm_nonneg (TauCeti.W1p.gradient u)]
/-- Coercivity `(1 / 2) ‖u‖_{H¹(Ω)}² ≤ a(u, u)` of `sectorStiffnessForm` on `sectorV0 ω`
for all `ω ∈ (0, 2π]` (line 617). -/
theorem norm_sq_le_two_mul_sectorStiffnessForm {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {u : SectorH1 ω} (hu : u ∈ sectorV0 ω) : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ sectorStiffnessForm ω u u := by
  have hval := norm_value_le_norm_gradient_of_mem_sectorV0 hω hu
  rw [sectorStiffnessForm_self_eq_norm_gradient_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [norm_nonneg (TauCeti.W1p.value u), norm_nonneg (TauCeti.W1p.gradient u)]

/-! ### Continuous weak eigenvalue problem -/
/-- Continuous weak Laplace eigenpair `(λ, u)` on `sectorDomain ω` (`\label{eq: weak formulation}`,
lines 605–608): `u ∈ V₀ \ {0}` and `a(u, v) = λ m(u, v)` for all `v ∈ V₀`. -/
def IsWeakSectorEigenpair (ω lam : ℝ) (u : SectorH1 ω) : Prop :=
  u ∈ sectorV0 ω ∧ u ≠ 0 ∧ ∀ v ∈ sectorV0 ω, sectorStiffnessForm ω u v = lam * sectorMassForm ω u v
/-- Explicit unfolding of `IsWeakSectorEigenpair`. -/
theorem isWeakSectorEigenpair_def (ω lam : ℝ) (u : SectorH1 ω) : IsWeakSectorEigenpair ω lam u =
    (u ∈ sectorV0 ω ∧ u ≠ 0 ∧ ∀ v ∈ sectorV0 ω,
      sectorStiffnessForm ω u v = lam * sectorMassForm ω u v) := by rfl
@[simp, grind =] theorem isWeakSectorEigenpair_iff {ω lam : ℝ} {u : SectorH1 ω} :
    IsWeakSectorEigenpair ω lam u ↔ u ∈ sectorV0 ω ∧ u ≠ 0 ∧ ∀ v ∈ sectorV0 ω,
      sectorStiffnessForm ω u v = lam * sectorMassForm ω u v := by rfl
/-- Every continuous weak eigenvalue on `sectorDomain ω` (`ω ∈ (0, 2π]`) is strictly positive. -/
theorem pos_of_isWeakSectorEigenpair {ω lam : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) {u : SectorH1 ω}
    (h : IsWeakSectorEigenpair ω lam u) : 0 < lam := by
  have ha : 0 < sectorStiffnessForm ω u u := by
    linarith [norm_sq_le_two_mul_sectorStiffnessForm hω h.1, sq_pos_of_pos (norm_pos_iff.mpr h.2.1)]
  rw [h.2.2 u h.1, sectorMassForm_self_eq_norm_value_sq] at ha
  by_contra! hle; nlinarith [sq_nonneg ‖TauCeti.W1p.value u‖]
/-- Weak eigenfunctions associated with distinct eigenvalues are `m`- and `a`-orthogonal. -/
theorem orthogonal_of_isWeakSectorEigenpair {ω lam₁ lam₂ : ℝ} {u₁ u₂ : SectorH1 ω}
    (h₁ : IsWeakSectorEigenpair ω lam₁ u₁) (h₂ : IsWeakSectorEigenpair ω lam₂ u₂)
    (hne : lam₁ ≠ lam₂) : sectorMassForm ω u₁ u₂ = 0 ∧ sectorStiffnessForm ω u₁ u₂ = 0 := by
  have hm : sectorMassForm ω u₁ u₂ = 0 := by
    have e1 := h₁.2.2 u₂ h₂.1; have e2 := h₂.2.2 u₁ h₁.1
    rw [sectorStiffnessForm_comm ω u₂ u₁, sectorMassForm_comm ω u₂ u₁] at e2
    exact (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * sectorMassForm ω u₁ u₂ = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  exact ⟨hm, by rw [h₁.2.2 u₂ h₂.1, hm, mul_zero]⟩

end Papers.arxiv_2402_16589

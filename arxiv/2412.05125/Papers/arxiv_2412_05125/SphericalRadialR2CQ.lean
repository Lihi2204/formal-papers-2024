module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05125.SphericalRadialDeriv

import PaperLib.Geometry.Sphere.CapMeasure

/-!
# Rank-2 Constraint Qualification and Almost-Sure SRD Regularity

This module formalizes Proposition `prop:r2cq` from Henrion, Stadler, and Wechsung
(`arXiv:2412.05125`, Section 3.3), establishing probability-one uniqueness of the active radial
constraint and almost-sure Fréchet and continuous differentiability of the spherical-radial
decomposition (SRD) estimator under the Rank-2 Constraint Qualification (R2CQ), together with a
non-degenerate intended-domain benchmark witness.

## Main declarations

- `uniformSphereMeasure_not_cq_single_eq_zero`, `ae_uniformSphereMeasure_cq_single`,
  `uniformSphereMeasure_cq_single_eq_one`, `ae_pi_uniformSphereMeasure_satisfiesSampleCQ`,
  `pi_uniformSphereMeasure_satisfiesSampleCQ_eq_one`: probability-one sample constraint
  qualification on single and product uniform sphere measures under `SatisfiesR2CQ`.
- `ae_pi_uniformSphereMeasure_hasFDerivAt_srdApprox`,
  `ae_pi_uniformSphereMeasure_contDiffAt_srdApprox_of_jointAffine`: almost-sure Fréchet and
  `C¹` regularity of `srdApprox` under `SatisfiesR2CQ`.
- `exists_nondegenerate_r2cq_witness`: non-degenerate 2D benchmark witness verifying joint
  satisfiability of Slater, invertibility of `L`, `SatisfiesR2CQ`, `SatisfiesSampleCQ`, and `C¹`
  regularity.

## Source correspondence

- `chance-notes.tex`, Section 3.3 (`prop:r2cq`, `r2cq`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2412_05125

/-! ### Rank-2 Constraint Qualification Implies Almost-Sure Sample Regularity -/

section Rank2CQ

variable {U : Type*} {n p N : ℕ}

private def badSphereSet [NeZero p] (a : Fin p → U → ℝ) (b : Fin p → U → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ubar : U) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {v | radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
        m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ ∧
      (Finset.univ.filter fun j : Fin p ↦
        radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n)) =
          radialRadius (affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n))).card ≠ 1}

/-- **Rank-2 Constraint Qualification implies measure-zero failure on the unit sphere**:
under Slater, invertibility of $L$, and `SatisfiesR2CQ`, the set of unit vectors with finite
radial limit and multiple active constraints has `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_not_cq_single_eq_zero [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ ∧
          (Finset.univ.filter fun j : Fin p ↦
            radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n)) =
              radialRadius (affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n))).card ≠ 1} = 0 := by
  let g := fun j ↦ affineConstraint (a j) (b j); let gMax := jointMaxConstraint g
  let wVec : Fin p → Fin p → EuclideanSpace ℝ (Fin n) :=
    fun i j ↦ (-g j ubar m) • b i ubar - (-g i ubar m) • b j ubar
  let uVec : Fin p → Fin p → EuclideanSpace ℝ (Fin n) := fun i j ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (wVec i j)).comp L)
  have hmem_geom : ∀ v ∈ badSphereSet a b m L ubar, ∃ i j : Fin p, i ≠ j ∧
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ∧
      ⟪uVec i j, (v : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 ∧ uVec i j ≠ 0 := by
    intro v ⟨hfin, hcard_ne⟩
    have hinf_eq := radialRadius_jointMax_affine (L := L) hm (v : EuclideanSpace ℝ (Fin n))
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ radialRadius (g j) m L ubar (v : EuclideanSpace ℝ (Fin n)))
    have hi_eq : radialRadius gMax m L ubar (v : EuclideanSpace ℝ (Fin n)) =
        radialRadius (g i) m L ubar (v : EuclideanSpace ℝ (Fin n)) := hinf_eq.trans hi
    let S := Finset.univ.filter fun j : Fin p ↦ radialRadius gMax m L ubar
      (v : EuclideanSpace ℝ (Fin n)) = radialRadius (g j) m L ubar (v : EuclideanSpace ℝ (Fin n))
    obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp (Nat.lt_of_le_of_ne
      (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩⟩) hcard_ne.symm)
    obtain ⟨j, hj_mem, hij⟩ : ∃ j ∈ S, i ≠ j :=
      if hki : k₁ = i then ⟨k₂, hk₂, fun h ↦ hk₁₂ (hki.trans h)⟩ else ⟨k₁, hk₁, fun h ↦ hki h.symm⟩
    have hj_eq : radialRadius gMax m L ubar (v : EuclideanSpace ℝ (Fin n)) =
        radialRadius (g j) m L ubar (v : EuclideanSpace ℝ (Fin n)) :=
      (Finset.mem_filter.mp hj_mem).2
    have hsi := (radialRadius_affine_lt_top_iff (hm i)).mp (hi_eq ▸ hfin)
    have hsj := (radialRadius_affine_lt_top_iff (hm j)).mp (hj_eq ▸ hfin)
    let r : ℝ := (radialRadius gMax m L ubar (v : EuclideanSpace ℝ (Fin n))).toReal
    have hr_i : r = (-g i ubar m) / ⟪b i ubar, L (v : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      by dsimp [r]; rw [hi_eq, toReal_radialRadius_affine (hm i) hsi]
    have hr_j : r = (-g j ubar m) / ⟪b j ubar, L (v : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      by dsimp [r]; rw [hj_eq, toReal_radialRadius_affine (hm j) hsj]
    let z : EuclideanSpace ℝ (Fin n) := m + r • L (v : EuclideanSpace ℝ (Fin n))
    have hgi : g i ubar z = 0 := by
      dsimp [g, z]; rw [affineConstraint_add_smul, hr_i, div_mul_cancel₀ _ hsi.ne']; ring
    have hgj : g j ubar z = 0 := by
      dsimp [g, z]; rw [affineConstraint_add_smul, hr_j, div_mul_cancel₀ _ hsj.ne']; ring
    have hgmax : gMax ubar z = 0 := le_antisymm ((jointMaxConstraint_le_iff _ _ _ _).mpr fun k ↦
      (affineConstraint_ray_le_zero_iff (hm k) ⟨r, ENNReal.toReal_nonneg⟩).mpr
        ((ENNReal.coe_toNNReal hfin.ne).symm ▸ hinf_eq ▸ Finset.inf'_le _ (Finset.mem_univ k)))
      (hgi ▸ le_jointMaxConstraint g ubar z i)
    have hspan := hr2cq z i j hij hgmax.symm (hgmax.trans hgi.symm) (hgi.trans hgj.symm)
    rw [gradient_affineConstraint, gradient_affineConstraint] at hspan
    have hw_ne : wVec i j ≠ 0 := fun hw0 ↦ by
      have hbi : b i ubar = ((-g i ubar m) / (-g j ubar m)) • b j ubar := by
        rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp hw0, smul_smul,
          inv_mul_cancel₀ (neg_pos.mpr (hm j)).ne', one_smul]
      have hsub : Submodule.span ℝ ({b i ubar, b j ubar} : Set (EuclideanSpace ℝ (Fin n))) ≤
          Submodule.span ℝ ({b j ubar} : Set (EuclideanSpace ℝ (Fin n))) := Submodule.span_le.mpr
        fun x hx ↦ by rcases hx with rfl | rfl <;> [rw [hbi]; skip] <;>
          [exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _));
           exact Submodule.subset_span (Set.mem_singleton _)]
      have hle1 : Module.finrank ℝ
          (Submodule.span ℝ ({b j ubar} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 1 := by
        simpa using finrank_span_le_card ({b j ubar} : Set _)
      have := Submodule.finrank_mono hsub; omega
    have hu_ne : uVec i j ≠ 0 := fun hu0 ↦ by
      obtain ⟨M, hLM⟩ := hL.exists_right_inv
      have hLM_apply : L (M (wVec i j)) = wVec i j :=
        ContinuousLinearMap.ext_iff.mp hLM (wVec i j)
      have hinner_eq : ⟪uVec i j, M (wVec i j)⟫_ℝ = ⟪wVec i j, wVec i j⟫_ℝ := by
        dsimp [uVec]
        rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply, hLM_apply]
      rw [hu0, inner_zero_left] at hinner_eq; exact hw_ne (inner_self_eq_zero.mp hinner_eq.symm)
    have hinner_v : ⟪uVec i j, (v : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
      dsimp [uVec]; rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply]
      simp only [wVec, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hcross := hr_i.symm.trans hr_j; rw [div_eq_div_iff hsi.ne' hsj.ne'] at hcross; linarith
    exact ⟨i, j, hij, hspan ▸ Submodule.finrank_le _, hinner_v, hu_ne⟩
  change TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    (badSphereSet a b m L ubar) = 0
  by_cases hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  · refine measure_mono_null (fun v hv ↦ ?_) (le_antisymm ((measure_biUnion_finset_le
      (Finset.univ.filter fun q : Fin p × Fin p ↦ q.1 ≠ q.2 ∧ uVec q.1 q.2 ≠ 0) _).trans_eq
        (Finset.sum_eq_zero fun q hq ↦ TauCeti.Probability.uniformSphereMeasure_inner_eq_zero hd
          (Finset.mem_filter.mp hq).2.2)) bot_le)
    obtain ⟨i, j, hij, _, hinner_v, hu_ne⟩ := hmem_geom v hv
    exact Set.mem_iUnion₂.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hu_ne⟩, hinner_v⟩
  · have hempty : badSphereSet a b m L ubar = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨_, _, _, hdim2, _, _⟩ := hmem_geom v hv
        exact hd hdim2
    rw [hempty, measure_empty]

private lemma badSphereSet_eq_not [NeZero p] (a : Fin p → U → ℝ)
    (b : Fin p → U → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ubar : U) :
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ¬(radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ →
          (Finset.univ.filter fun j : Fin p ↦
            radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n)) =
              radialRadius (affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n))).card = 1)} =
    badSphereSet a b m L ubar := by ext v; simp [badSphereSet, not_imp]

/-- Almost-everywhere single-sample unique-active-constraint qualification on the unit sphere. -/
theorem ae_uniformSphereMeasure_cq_single [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    ∀ᵐ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
          m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ →
        (Finset.univ.filter fun j : Fin p ↦
          radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
              m L ubar (v : EuclideanSpace ℝ (Fin n)) =
            radialRadius (affineConstraint (a j) (b j))
              m L ubar (v : EuclideanSpace ℝ (Fin n))).card = 1 := by
  have hzero := uniformSphereMeasure_not_cq_single_eq_zero hm hL hr2cq
  refine ae_iff.mpr (le_antisymm ?_ bot_le)
  refine (measure_mono fun v hv ↦ ?_).trans_eq hzero
  simpa [not_imp] using hv

/-- **Probability-one single-sample regularity on the unit sphere** under `SatisfiesR2CQ`. -/
theorem uniformSphereMeasure_cq_single_eq_one [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ →
          (Finset.univ.filter fun j : Fin p ↦
            radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n)) =
              radialRadius (affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n))).card = 1} = 1 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin n))
  have hcompl : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ →
          (Finset.univ.filter fun j : Fin p ↦
            radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n)) =
              radialRadius (affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n))).card = 1}ᶜ = 0 := by
    change TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ¬(radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                m L ubar (v : EuclideanSpace ℝ (Fin n)) < ⊤ →
              (Finset.univ.filter fun j : Fin p ↦
                radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
                    m L ubar (v : EuclideanSpace ℝ (Fin n)) =
                  radialRadius (affineConstraint (a j) (b j))
                    m L ubar (v : EuclideanSpace ℝ (Fin n))).card = 1)} = 0
    exact ae_iff.mp (ae_uniformSphereMeasure_cq_single hm hL hr2cq)
  exact (measure_of_measure_compl_eq_zero hcompl).trans measure_univ

/-- **Almost-sure sample constraint qualification** on $N$ i.i.d. uniform sphere samples under
`SatisfiesR2CQ`. -/
theorem ae_pi_uniformSphereMeasure_satisfiesSampleCQ [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar
        (fun i ↦ (v i : EuclideanSpace ℝ (Fin n))) := by
  have hprob : ∀ _ : Fin N, IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  exact ae_all_iff.mpr fun i ↦ (MeasureTheory.measurePreserving_eval
    (fun _ : Fin N ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    i).quasiMeasurePreserving.ae (ae_uniformSphereMeasure_cq_single hm hL hr2cq)

/-- **Probability-one sample constraint qualification** on $N$ i.i.d. uniform sphere samples under
`SatisfiesR2CQ`. -/
theorem pi_uniformSphereMeasure_satisfiesSampleCQ_eq_one [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    (Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      {v : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))} = 1 := by
  have hprob : ∀ _ : Fin N, IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hcompl : (Measure.pi fun _ : Fin N ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      {v : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))}ᶜ = 0 := by
    change (Measure.pi fun _ : Fin N ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      {v : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ¬ SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))} = 0
    exact ae_iff.mp (ae_pi_uniformSphereMeasure_satisfiesSampleCQ (N := N) hm hL hr2cq)
  exact (measure_of_measure_compl_eq_zero hcompl).trans measure_univ

/-- **Almost-sure differentiability of the SRD estimator** under `SatisfiesR2CQ` for general
$C^1$-in-$u$, affine-in-$z$ constraints. -/
theorem ae_pi_uniformSphereMeasure_hasFDerivAt_srdApprox
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hL : IsUnit L) (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (a j) (b j)) ubar) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      ∀ j_sel : Fin N → Fin p,
        (∀ i : Fin N,
          radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
              m L ubar (v i : EuclideanSpace ℝ (Fin n)) =
            radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i)))
              m L ubar (v i : EuclideanSpace ℝ (Fin n))) →
        HasFDerivAt (srdApprox n (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
            m L (fun i ↦ (v i : EuclideanSpace ℝ (Fin n))))
          ((N : ℝ)⁻¹ • ∑ i : Fin N,
            radialDerivTerm n (affineConstraint (a (j_sel i)) (b (j_sel i)))
              m L ubar (v i : EuclideanSpace ℝ (Fin n))) ubar := by
  filter_upwards [ae_pi_uniformSphereMeasure_satisfiesSampleCQ hm hL hr2cq] with v hcq j_sel hj
  exact derivFormula_hasFDerivAt ha hb hm hcq j_sel hj

/-- **Almost-sure continuous differentiability (`ContDiffAt ℝ 1`) of the SRD estimator** under
`SatisfiesR2CQ` for jointly continuous affine constraints. -/
theorem ae_pi_uniformSphereMeasure_contDiffAt_srdApprox_of_jointAffine
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NeZero n] [NeZero p]
    {c₀ : Fin p → ℝ} {ℓ : Fin p → U →L[ℝ] ℝ} {β : Fin p → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ubar : U}
    (hm : ∀ j : Fin p, affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j) ubar m < 0)
    (hL : IsUnit L)
    (hr2cq : SatisfiesR2CQ (fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j))
      ubar) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      ∀ j_sel : Fin N → Fin p,
        (∀ i : Fin N,
          radialRadius (jointMaxConstraint
            fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j))
              m L ubar (v i : EuclideanSpace ℝ (Fin n)) =
            radialRadius (affineConstraint (fun u ↦ c₀ (j_sel i) + ℓ (j_sel i) u)
              (fun _ ↦ β (j_sel i))) m L ubar (v i : EuclideanSpace ℝ (Fin n))) →
        ContDiffAt ℝ 1 (srdApprox n (jointMaxConstraint
            fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j))
              m L (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))) ubar := by
  filter_upwards [ae_pi_uniformSphereMeasure_satisfiesSampleCQ hm hL hr2cq] with v hcq j_sel hj
  exact (derivFormula_contDiffAt_of_jointAffine hm hcq j_sel hj).1

end Rank2CQ

/-! ### Non-Degenerate Intended-Domain Benchmark Witness -/

section Benchmark

/-- Non-degenerate 2D benchmark witness verifying joint satisfiability of strict Slater,
invertibility of `L`, `SatisfiesR2CQ`, `SatisfiesSampleCQ`, and `ContDiffAt ℝ 1` of the SRD
estimator on two orthogonal box constraints in `ℝ²`. -/
theorem exists_nondegenerate_r2cq_witness :
    ∃ (c₀ : Fin 2 → ℝ) (ℓ : Fin 2 → ℝ →L[ℝ] ℝ) (β : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (m : EuclideanSpace ℝ (Fin 2)) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let g := fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j)
      (∀ j : Fin 2, g j 0 m < 0) ∧ IsUnit L ∧ SatisfiesR2CQ g 0 ∧
      SatisfiesSampleCQ g m L 0 v ∧ ContDiffAt ℝ 1 (srdApprox 2 (jointMaxConstraint g) m L v) 0 ∧
      radialRadius (g 0) m L 0 (v 0) ≠ radialRadius (g 1) m L 0 (v 0) := by
  let c₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else -2
  let ℓ : Fin 2 → ℝ →L[ℝ] ℝ :=
    fun j ↦ if j = 0 then ContinuousLinearMap.id ℝ ℝ else -(ContinuousLinearMap.id ℝ ℝ)
  let β : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j 1
  let m : EuclideanSpace ℝ (Fin 2) := 0; let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ β i
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let g := fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j)
  have hm : ∀ j : Fin 2, g j 0 m < 0 := fun j ↦ by
    fin_cases j <;> simp [g, c₀, ℓ, m, affineConstraint_def]
  have hr2cq : SatisfiesR2CQ g 0 := fun z i j hij _ _ _ ↦ by
    rw [show (g i 0) = affineConstraint (fun u ↦ c₀ i + ℓ i u) (fun _ ↦ β i) 0 from rfl,
      show (g j 0) = affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j) 0 from rfl,
      gradient_affineConstraint, gradient_affineConstraint]
    have htop : Submodule.span ℝ ({β i, β j} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have he : ∀ k : Fin 2, EuclideanSpace.single k (1 : ℝ) ∈
          Submodule.span ℝ ({β i, β j} : Set (EuclideanSpace ℝ (Fin 2))) := fun k ↦ by
        fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
          fin_cases k <;> first
          | exact Submodule.subset_span (Set.mem_insert _ _)
          | exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [show x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) by
        ext k; fin_cases k <;> simp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (he 0)) (Submodule.smul_mem _ _ (he 1))
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hr00 : radialRadius (g 0) m L 0 (v 0) = ENNReal.ofReal 1 := by
    rw [radialRadius_affine_eq_ofReal (hm 0) (by simp [β, L, v])]
    simp [c₀, ℓ, β, m, L, v, affineConstraint_def]
  have hr10 : radialRadius (g 1) m L 0 (v 0) = ⊤ :=
    radialRadius_affine_eq_top (hm 1) (by simp [β, L, v, PiLp.inner_apply, EuclideanSpace.single])
  have hr01 : radialRadius (g 0) m L 0 (v 1) = ⊤ :=
    radialRadius_affine_eq_top (hm 0) (by simp [β, L, v, PiLp.inner_apply, EuclideanSpace.single])
  have hr11 : radialRadius (g 1) m L 0 (v 1) = ENNReal.ofReal 2 := by
    rw [radialRadius_affine_eq_ofReal (hm 1) (by simp [β, L, v])]
    simp [c₀, ℓ, β, m, L, v, affineConstraint_def]
  have hj0 : radialRadius (jointMaxConstraint g) m L 0 (v 0) = ENNReal.ofReal 1 := by
    rw [radialRadius_jointMax_affine hm]; exact le_antisymm (hr00 ▸ Finset.inf'_le _
      (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun j _ ↦ by
        fin_cases j <;> [exact hr00.ge; exact hr10 ▸ le_top])
  have hj1 : radialRadius (jointMaxConstraint g) m L 0 (v 1) = ENNReal.ofReal 2 := by
    rw [radialRadius_jointMax_affine hm]; exact le_antisymm (hr11 ▸ Finset.inf'_le _
      (Finset.mem_univ 1)) (Finset.le_inf' _ _ fun j _ ↦ by
        fin_cases j <;> [exact hr01 ▸ le_top; exact hr11.ge])
  have hcq : SatisfiesSampleCQ g m L 0 v := by
    rw [satisfiesSampleCQ_iff, Fin.forall_fin_two]
    exact ⟨fun _ ↦ by rw [show (Finset.univ.filter fun j : Fin 2 ↦ radialRadius
        (jointMaxConstraint g) m L 0 (v 0) = radialRadius (g j) m L 0 (v 0)) = {0} from by
        ext j; fin_cases j <;> simp [hj0, hr00, hr10], Finset.card_singleton],
      fun _ ↦ by rw [show (Finset.univ.filter fun j : Fin 2 ↦ radialRadius
        (jointMaxConstraint g) m L 0 (v 1) = radialRadius (g j) m L 0 (v 1)) = {1} from by
        ext j; fin_cases j <;> simp [hj1, hr01, hr11], Finset.card_singleton]⟩
  refine ⟨c₀, ℓ, β, m, L, v, hm, isUnit_one, hr2cq, hcq, ?_, ?_⟩
  · refine (derivFormula_contDiffAt_of_jointAffine hm hcq id ?_).1
    intro i
    fin_cases i
    · exact hj0.trans hr00.symm
    · exact hj1.trans hr11.symm
  · rw [hr00, hr10]
    exact ENNReal.ofReal_ne_top

end Benchmark

end Papers.arxiv_2412_05125

end

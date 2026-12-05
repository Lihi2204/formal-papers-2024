module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2404_10159.DGStability

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Asymptotic Scalar Flux, Current, Uniform Energy Bounds, and Zero-Jump Cluster Limit

Formalizes the first two parts of Section 3.1 of `arXiv:2404.10159v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar flux and current**: `scalarFluxDG` ($\phi^{\varepsilon,h}$) and `currentVecDG`
   ($\mathbf{J}^{\varepsilon,h}$), angular integral representations `\eqref{eq:def_phi_J}`, and
   moment inversions `\eqref{eq:u2phi_J}`.
2. **Uniform energy bounds**: parameter monotonicity `RTEStandingAssumptions.of_le`, uniform
   $L^2$ bound `uniform_l2_bound_dgSolution`, $\mathcal{O}(\varepsilon^2)$ higher-moment decay
   and $\mathcal{O}(\varepsilon)$ jump bound `higher_moment_and_jump_bound_dgSolution`, uniform
   bound on `currentVecDG`, and continuity of zero-limit cluster points
   (`isContinuousPeriodic_of_cluster`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Scalar Flux $\phi^{\varepsilon,h}$ and Current $\mathbf{J}^{\varepsilon,h}$ -/

section FluxAndCurrent

private lemma norm_liftBrokenPoly {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : BrokenPoly T kind k₁) :
    ‖liftBrokenPoly hk v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp_rw [norm_sq_brokenPoly_eq, cellPoly_liftBrokenPoly_apply])

lemma cellPoly_sum {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → BrokenPoly T kind k) (K : T.Cell) (x : E3) :
    ((∑ m ∈ s, f m).cellPoly K : E3 → ℝ) x = ∑ m ∈ s, ((f m).cellPoly K : E3 → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma comp_sum_eq {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ}
    {kDeg : ℕ → ℕ} {ι : Type*} (s : Finset ι) (f : ι → BrokenPNPoly T kind N kDeg)
    (a : Fin (pnDim N)) :
    (∑ m ∈ s, f m).comp a = ∑ m ∈ s, (f m).comp a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [Finset.sum_insert hb, ih]

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}

/-- Scalar flux $\phi^{\varepsilon,h} = \sqrt{4\pi}\, u_0^{\varepsilon,h}$ from
`\eqref{eq:u2phi_J}`. -/
def scalarFluxDG (u : BrokenPNPoly T kind N kDeg) : BrokenPoly T kind (kDeg 0) :=
  Real.sqrt (4 * Real.pi) •
    liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_zero N))) (u.comp 0)

lemma scalarFluxDG_def (u : BrokenPNPoly T kind N kDeg) :
    scalarFluxDG u = Real.sqrt (4 * Real.pi) •
      liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_zero N))) (u.comp 0) := by rfl

@[simp] theorem cellPoly_scalarFluxDG_apply (u : BrokenPNPoly T kind N kDeg)
    (K : T.Cell) (x : E3) :
    ((scalarFluxDG u).cellPoly K : E3 → ℝ) x =
      Real.sqrt (4 * Real.pi) * ((u.comp 0).cellPoly K : E3 → ℝ) x := by
  simp [scalarFluxDG_def]

theorem scalarFluxDG_zero : scalarFluxDG (0 : BrokenPNPoly T kind N kDeg) = 0 := by
  ext K x; simp

theorem scalarFluxDG_add (u v : BrokenPNPoly T kind N kDeg) :
    scalarFluxDG (u + v) = scalarFluxDG u + scalarFluxDG v := by
  ext K x; simp; ring

theorem scalarFluxDG_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) :
    scalarFluxDG (c • u) = c • scalarFluxDG u := by
  ext K x; simp; ring

/-- Current vector $\mathbf{J}^{\varepsilon,h} = \sqrt{4\pi/3}\,\varepsilon^{-1} \mathbf{P}
\mathbf{u}_1^{\varepsilon,h}$ from `\eqref{eq:u2phi_J}` for $N \ge 1$. -/
def currentVecDG (hN : 1 ≤ N) (ε : ℝ) (u : BrokenPNPoly T kind N kDeg) :
    Fin 3 → BrokenPoly T kind (kDeg 1) :=
  fun i ↦ (Real.sqrt (4 * Real.pi / 3) * ε⁻¹) •
    ∑ m : Fin 3, permMatP i m •
      liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m))) (u.comp (l1Idx N hN m))

lemma currentVecDG_def (hN : 1 ≤ N) (ε : ℝ) (u : BrokenPNPoly T kind N kDeg) :
    currentVecDG hN ε u = fun i ↦ (Real.sqrt (4 * Real.pi / 3) * ε⁻¹) •
      ∑ m : Fin 3, permMatP i m •
        liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)))
          (u.comp (l1Idx N hN m)) := by rfl

@[simp] theorem cellPoly_currentVecDG_apply (hN : 1 ≤ N) (ε : ℝ)
    (u : BrokenPNPoly T kind N kDeg) (i : Fin 3) (K : T.Cell) (x : E3) :
    ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x =
      Real.sqrt (4 * Real.pi / 3) * ε⁻¹ *
        ∑ m : Fin 3, permMatP i m * ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x := by
  rw [currentVecDG_def, cellPoly_smul]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, cellPoly_sum, cellPoly_smul,
    cellPoly_liftBrokenPoly_apply]

theorem currentVecDG_add (hN : 1 ≤ N) (ε : ℝ) (u v : BrokenPNPoly T kind N kDeg) :
    currentVecDG hN ε (u + v) = currentVecDG hN ε u + currentVecDG hN ε v := by
  ext i K x
  simp only [cellPoly_currentVecDG_apply, comp_add, cellPoly_add, Submodule.coe_add, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

theorem currentVecDG_smul (hN : 1 ≤ N) (ε c : ℝ) (u : BrokenPNPoly T kind N kDeg) :
    currentVecDG hN ε (c • u) = c • currentVecDG hN ε u := by
  ext i K x
  simp only [cellPoly_currentVecDG_apply, comp_smul, cellPoly_smul, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Angular integral representation `\eqref{eq:def_phi_J}` for $\phi^{\varepsilon,h}$. -/
theorem integral_pnExpansion_evalVec_eq_scalarFluxDG (u : BrokenPNPoly T kind N kDeg)
    (K : T.Cell) (x : E3) :
    ∫ ω : S2, pnExpansion N (u.evalVec K x) ω ∂sphereMeas =
      ((scalarFluxDG u).cellPoly K : E3 → ℝ) x := by
  rw [integral_pnExpansion, BrokenPNPoly.evalVec_apply, cellPoly_scalarFluxDG_apply]

/-- Angular integral representation `\eqref{eq:def_phi_J}` for $\mathbf{J}^{\varepsilon,h}$. -/
theorem integral_coord_mul_pnExpansion_evalVec_eq_currentVecDG (hN : 1 ≤ N) (ε : ℝ)
    (u : BrokenPNPoly T kind N kDeg) (i : Fin 3) (K : T.Cell) (x : E3) :
    ε⁻¹ * ∫ ω : S2, (ω : E3) i * pnExpansion N (u.evalVec K x) ω ∂sphereMeas =
      ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x := by
  have hcoord := congrFun (integral_coord_mul_pnExpansion hN (u.evalVec K x)) i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    BrokenPNPoly.evalVec_apply] at hcoord
  rw [hcoord, cellPoly_currentVecDG_apply]; ring

/-- Moment inversion `\eqref{eq:u2phi_J}` for $u_0^{\varepsilon,h}$. -/
theorem comp_zero_eq_inv_sqrt_mul_scalarFluxDG (u : BrokenPNPoly T kind N kDeg)
    (K : T.Cell) (x : E3) :
    ((u.comp 0).cellPoly K : E3 → ℝ) x =
      (Real.sqrt (4 * Real.pi))⁻¹ * ((scalarFluxDG u).cellPoly K : E3 → ℝ) x := by
  rw [cellPoly_scalarFluxDG_apply]
  have hne : Real.sqrt (4 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  field_simp [hne]

/-- Moment inversion `\eqref{eq:u2phi_J}` for $\mathbf{u}_1^{\varepsilon,h}$. -/
theorem comp_l1Idx_eq_mul_permMatP_transpose_currentVecDG (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0)
    (u : BrokenPNPoly T kind N kDeg) (m : Fin 3) (K : T.Cell) (x : E3) :
    ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x =
      Real.sqrt (3 / (4 * Real.pi)) * ε *
        ∑ i : Fin 3, permMatPᵀ m i * ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x := by
  simp_rw [cellPoly_currentVecDG_apply]
  have hpull : (∑ i : Fin 3, permMatPᵀ m i * (Real.sqrt (4 * Real.pi / 3) * ε⁻¹ *
      ∑ m' : Fin 3, permMatP i m' * ((u.comp (l1Idx N hN m')).cellPoly K : E3 → ℝ) x)) =
      Real.sqrt (4 * Real.pi / 3) * ε⁻¹ *
        (permMatPᵀ *ᵥ (permMatP *ᵥ
          fun m' ↦ ((u.comp (l1Idx N hN m')).cellPoly K : E3 → ℝ) x)) m := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring
  rw [hpull, Matrix.mulVec_mulVec, permMatP_transpose_mul_self, Matrix.one_mulVec]
  have hprod : Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show 3 / (4 * Real.pi) * (4 * Real.pi / 3) = 1 by field_simp [hpi], Real.sqrt_one]
  calc ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x
      = (Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3)) * (ε * ε⁻¹) *
          ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x := by
          rw [hprod, mul_inv_cancel₀ hε, one_mul, one_mul]
    _ = _ := by ring

end FluxAndCurrent

/-! ### Section 2: Uniform Energy Bounds and Zero-Jump Cluster Limit -/

section UniformEnergyBounds

private lemma sigmaS_ae_ge_of_le {ε ε₀ σs_min : ℝ} {σ_t σ_a : T3 → ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀)
    (hσs : ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε₀ x)
    (hσa : ∀ᵐ x ∂volume, 0 ≤ σ_a x) :
    ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x := by
  filter_upwards [hσs, hσa] with x hs ha
  simp only [sigmaScattEps_apply] at hs ⊢
  nlinarith [sq_le_sq' (by linarith) hε_le]

/-- `RTEStandingAssumptions` descends monotonically from $\varepsilon_0$ to any
$\varepsilon \in (0, \varepsilon_0]$. -/
theorem RTEStandingAssumptions.of_le {ε ε₀ : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f) (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀) :
    RTEStandingAssumptions ε σ_t σ_a f := by
  obtain ⟨σs_min, hs_pos, hs_ae⟩ := h₀.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h₀.sigmaA_pos_bound
  exact
    { eps_pos := hε_pos
      eps_lt_one := hε_le.trans_lt h₀.eps_lt_one
      sigmaT_memLp_top := h₀.sigmaT_memLp_top
      sigmaA_memLp_top := h₀.sigmaA_memLp_top
      sigmaS_pos_bound := ⟨σs_min, hs_pos,
        sigmaS_ae_ge_of_le hε_pos hε_le hs_ae (ha_ae.mono fun _ ha ↦ ha_pos.le.trans ha)⟩
      sigmaA_pos_bound := h₀.sigmaA_pos_bound
      source_memLp_two := h₀.source_memLp_two }

/-- Energy identity `\eqref{eq:rte_dg_energy}` for `dgSolution`. -/
theorem dgEnergyNormSq_dgSolution_eq_rhs (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ}
    {f : T3 → S2 → ℝ} (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    dgEnergyNormSq T kind N kDeg ε σ_t σ_a D (dgSolution T kind N kDeg h D hD_psd) =
      dgRhs T kind N kDeg ε f h.source_memLp_two (dgSolution T kind N kDeg h D hD_psd) := by
  rw [← dgBilinear_self_eq_dgEnergyNormSq T kind N kDeg ε σ_t σ_a
    h.sigmaT_memLp_top h.sigmaA_memLp_top D (fun i ↦ (hD_psd i).isHermitian)
    (dgSolution T kind N kDeg h D hD_psd)]
  exact dgBilinear_dgSolution_eq T kind N kDeg h D hD_psd _

lemma ae_cellOpen_of_ae_torus {T : PeriodicPolyhedralPartition} (K : T.Cell)
    {P : T3 → Prop} (hP : ∀ᵐ y : T3 ∂volume, P y) :
    ∀ᵐ x : E3 ∂(volume.restrict (T.cellOpen K)), P (toUnitAddTorus x) :=
  ae_mono (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)
    (measurePreserving_toUnitAddTorus_unitCubeOpen.quasiMeasurePreserving.ae hP)

lemma integrableOn_cellOpen_of_continuous {T : PeriodicPolyhedralPartition} (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) : IntegrableOn g (T.cellOpen K) volume :=
  (hg.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
    (T.closure_cellOpen_eq K ▸ subset_closure)

lemma integrableOn_facet_of_continuous {T : PeriodicPolyhedralPartition} (K : T.Cell)
    (j : T.facetIdx K) {g : E3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (T.facet K j) μHE[2] := by
  have hfin : (μHE[2] : Measure E3) (T.facet K j) < ⊤ := by
    simpa [PeriodicPolyhedralPartition.facet_def, finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (T.normal_unit K) (T.threshold K)
        (T.cellOpen_isBounded K) j
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hg.continuousOn
  exact IntegrableOn.of_bound hfin hg.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (T.measurableSet_facet K j) fun x hx ↦
      hM x (T.facet_subset_cellClosed K j hx))

lemma integrableOn_sigma_comp_toUnitAddTorus_mul {T : PeriodicPolyhedralPartition}
    (K : T.Cell) {g : T3 → ℝ} (hg : MemLp g ⊤ volume) {p q : E3 → ℝ}
    (hp : Continuous p) (hq : Continuous q) :
    IntegrableOn (fun x : E3 ↦ g (toUnitAddTorus x) * (p x * q x)) (T.cellOpen K) volume := by
  have hsub : T.cellOpen K ⊆ T.cellClosed K := T.closure_cellOpen_eq K ▸ subset_closure
  have _ : IsFiniteMeasure (volume.restrict (T.cellOpen K)) :=
    ⟨by simpa using (measure_mono hsub).trans_lt (T.isCompact_cellClosed K).measure_lt_top⟩
  have hg2 : MemLp (fun x : E3 ↦ g (toUnitAddTorus x)) 2 (volume.restrict (T.cellOpen K)) :=
    ((hg.comp_measurePreserving measurePreserving_toUnitAddTorus_unitCubeOpen).mono_measure
      (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)).mono_exponent (by simp)
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn (hp.mul hq).continuousOn
  have hpq : MemLp (fun x : E3 ↦ p x * q x) 2 (volume.restrict (T.cellOpen K)) :=
    MemLp.of_bound (hp.mul hq).aestronglyMeasurable M
      (ae_restrict_of_forall_mem (T.measurableSet_cellOpen K) fun x hx ↦ hM x (hsub hx))
  exact hg2.integrable_mul hpq

private lemma integrableOn_matQ_mulVec_dot {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ} (ε : ℝ) {σ_t σ_a : T3 → ℝ}
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell) :
    IntegrableOn (fun x : E3 ↦ v.evalVec K x ⬝ᵥ
        (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x))
      (T.cellOpen K) volume := by
  have heq : (fun x : E3 ↦ v.evalVec K x ⬝ᵥ
      (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x)) =
      fun x : E3 ↦ ∑ a : Fin (pnDim N),
        (if a.1 = 0 then ε * σ_a (toUnitAddTorus x) else σ_t (toUnitAddTorus x) / ε) *
          (u.evalVec K x a * v.evalVec K x a) := by
    ext x; simp only [matQ_eq_diagonal, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]; refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
  have hu : Continuous fun x ↦ u.evalVec K x a := by
    simpa only [BrokenPNPoly.evalVec_apply] using
      (contDiff_of_mem_localPolySpace ((u.comp a).cellPoly K).2).continuous
  have hv : Continuous fun x ↦ v.evalVec K x a := by
    simpa only [BrokenPNPoly.evalVec_apply] using
      (contDiff_of_mem_localPolySpace ((v.comp a).cellPoly K).2).continuous
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte, mul_assoc]
    exact (integrableOn_sigma_comp_toUnitAddTorus_mul K hσ_a hu hv).const_mul ε
  · simp only [ha0, ↓reduceIte, div_eq_mul_inv, mul_comm _ ε⁻¹, mul_assoc]
    exact (integrableOn_sigma_comp_toUnitAddTorus_mul K hσ_t hu hv).const_mul ε⁻¹

private lemma sourceEnergy_integrable {N : ℕ} {f : T3 → S2 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    Integrable (fun y : T3 ↦ ∑ a : Fin (pnDim N), pnMomentF N f a y ^ 2) volume :=
  integrable_finsetSum Finset.univ fun a _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_pnMomentF hf a).integrable_sq

private lemma dgEnergyNormSq_lower_split {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ} {ε : ℝ} {σ_t σ_a : T3 → ℝ}
    {D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ} (hε : 0 < ε)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume) {σs_min σa_min : ℝ}
    (hσs : ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x)
    (hσa : ∀ᵐ x ∂volume, σa_min ≤ σ_a x) (v : BrokenPNPoly T kind N kDeg) :
    (1 / 4 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
        ∫ x in T.facet K j, v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x)
          ∂μHE[2] +
      ε * σa_min * ‖v‖ ^ 2 +
      (σs_min / ε) * ∑ a : Fin (pnDim N), (if a = 0 then 0 else ‖v.comp a‖ ^ 2) ≤
      dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v := by
  rw [dgEnergyNormSq_def, norm_sq_brokenPNPoly_eq]
  have hint_sq (K : T.Cell) (a : Fin (pnDim N)) :
      IntegrableOn (fun x : E3 ↦ ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2)
        (T.cellOpen K) volume :=
    integrableOn_cellOpen_of_continuous K ((continuous_pow 2).comp
      (contDiff_of_mem_localPolySpace ((v.comp a).cellPoly K).2).continuous)
  have hint_if (K : T.Cell) (a : Fin (pnDim N)) :
      IntegrableOn (fun x : E3 ↦
        if a.1 = 0 then (0 : ℝ) else ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2)
        (T.cellOpen K) volume := by
    by_cases ha0 : a.1 = 0
    · simp [ha0]
    · simpa only [ha0, ↓reduceIte] using hint_sq K a
  have hcomp_sum :
      ∑ a : Fin (pnDim N), (if a = 0 then 0 else ‖v.comp a‖ ^ 2) =
        ∑ K : T.Cell, ∫ x in T.cellOpen K, ∑ a : Fin (pnDim N),
          (if a.1 = 0 then 0 else ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2) := by
    have hterm (a : Fin (pnDim N)) :
        (if a = 0 then (0 : ℝ) else ‖v.comp a‖ ^ 2) = ∑ K : T.Cell, ∫ x in T.cellOpen K,
          (if a.1 = 0 then 0 else ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2) := by
      by_cases ha0 : a = 0
      · subst ha0; simp
      · simp [ha0, norm_sq_brokenPoly_eq]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ ↦ (integral_finsetSum Finset.univ fun a _ ↦
      hint_if K a).symm
  rw [hcomp_sum, add_assoc]; refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  rw [← integral_const_mul, ← integral_const_mul]
  have hint1 : IntegrableOn (fun x : E3 ↦ ε * σa_min *
      ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2) (T.cellOpen K) volume :=
    (integrable_finsetSum Finset.univ fun a _ ↦ hint_sq K a).const_mul _
  have hint2 : IntegrableOn (fun x : E3 ↦ (σs_min / ε) * ∑ a : Fin (pnDim N),
      (if a.1 = 0 then 0 else ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2)) (T.cellOpen K) volume :=
    (integrable_finsetSum Finset.univ fun a _ ↦ hint_if K a).const_mul _
  rw [← integral_add hint1 hint2]
  refine integral_mono_ae (hint1.add hint2) (integrableOn_matQ_mulVec_dot ε hσ_t hσ_a v v K) ?_
  filter_upwards [ae_cellOpen_of_ae_torus K hσs, ae_cellOpen_of_ae_torus K hσa] with x hxs hxa
  rw [matQ_dotProduct_mulVec_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp only [BrokenPNPoly.evalVec_apply]
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hε.le) (sq_nonneg _)
  · simp only [ha0, ↓reduceIte]; simp only [sigmaScattEps_apply] at hxs
    have hdiv : (σs_min + ε ^ 2 * σa_min) / ε ≤ σ_t (toUnitAddTorus x) / ε :=
      div_le_div_of_nonneg_right (by nlinarith) hε.le
    have hsplit : (σs_min + ε ^ 2 * σa_min) / ε = σs_min / ε + ε * σa_min := by
      field_simp [hε.ne']
    nlinarith [sq_nonneg (((v.comp a).cellPoly K : E3 → ℝ) x)]

private lemma dgRhs_le_young {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} {kDeg : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) {c : ℝ} (hc : 0 < c)
    (v : BrokenPNPoly T kind N kDeg) :
    dgRhs T kind N kDeg ε f hf v ≤
      ε * ((2 * c)⁻¹ * (∫ y : T3, ∑ a : Fin (pnDim N), pnMomentF N f a y ^ 2) +
        (c / 2) * ‖v‖ ^ 2) := by
  rw [dgRhs_apply]
  have hcell (K : T.Cell) :
      ∫ x in T.cellOpen K, (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ v.evalVec K x ≤
      (2 * c)⁻¹ * (∫ x in T.cellOpen K,
          ∑ a : Fin (pnDim N), pnMomentF N f a (toUnitAddTorus x) ^ 2) +
        (c / 2) * (∫ x in T.cellOpen K,
          ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2) := by
    have hf_K : IntegrableOn (fun x : E3 ↦ (2 * c)⁻¹ *
        ∑ a : Fin (pnDim N), pnMomentF N f a (toUnitAddTorus x) ^ 2) (T.cellOpen K) volume :=
      (integrable_finsetSum Finset.univ fun a _ ↦ by
        have hm := ((memLp_two_pnMomentF hf a).comp_measurePreserving
          measurePreserving_toUnitAddTorus_unitCubeOpen).mono_measure
          (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)
        simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using hm.integrable_sq).const_mul _
    have hv_K : IntegrableOn (fun x : E3 ↦ (c / 2) *
        ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2) (T.cellOpen K) volume :=
      (integrable_finsetSum Finset.univ fun a _ ↦ integrableOn_cellOpen_of_continuous K
        ((continuous_pow 2).comp
          (contDiff_of_mem_localPolySpace ((v.comp a).cellPoly K).2).continuous)).const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hf_K hv_K]
    refine integral_mono (integrable_finsetSum Finset.univ fun a _ ↦ by
      simpa only [IntegrableOn, BrokenPNPoly.evalVec_apply] using
        integrableOn_pnMomentF_mul_cellPoly K hf a ((v.comp a).cellPoly K)) (hf_K.add hv_K)
      fun x ↦ ?_
    simp only [dotProduct, BrokenPNPoly.evalVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hmul : 0 ≤ (c / 2) * (c⁻¹ * pnMomentF N f a (toUnitAddTorus x) -
        ((v.comp a).cellPoly K : E3 → ℝ) x) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (c / 2) * (c⁻¹ * pnMomentF N f a (toUnitAddTorus x) -
        ((v.comp a).cellPoly K : E3 → ℝ) x) ^ 2 =
        (2 * c)⁻¹ * pnMomentF N f a (toUnitAddTorus x) ^ 2 +
          (c / 2) * ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2 -
          pnMomentF N f a (toUnitAddTorus x) * ((v.comp a).cellPoly K : E3 → ℝ) x := by
      field_simp [hc.ne']; ring
    linarith
  have hsum :
      (∑ K : T.Cell, ((2 * c)⁻¹ * (∫ x in T.cellOpen K,
          ∑ a : Fin (pnDim N), pnMomentF N f a (toUnitAddTorus x) ^ 2) +
        (c / 2) * (∫ x in T.cellOpen K,
          ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2))) =
      (2 * c)⁻¹ * (∫ y : T3, ∑ a : Fin (pnDim N), pnMomentF N f a y ^ 2) +
        (c / 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      T.sum_setIntegral_cellOpen_comp_toUnitAddTorus (sourceEnergy_integrable hf),
      ← norm_sq_brokenPNPoly_eq]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun K _ ↦ hcell K).trans_eq hsum) hε.le

private lemma facetJumpEnergy_nonneg {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} {kDeg : ℕ → ℕ} (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (v : BrokenPNPoly T kind N kDeg) :
    0 ≤ ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
      ∫ x in T.facet K j, v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x)
        ∂μHE[2] := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  refine Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun x ↦ ?_)
  simpa using (hD_psd i).dotProduct_mulVec_nonneg (v.facetJumpVec K j x)

/-- Uniform $L^2$ bound on `dgSolution` for all $\varepsilon \in (0, \varepsilon_0]$. -/
theorem uniform_l2_bound_dgSolution (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ}
    {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀),
      ‖dgSolution T kind N kDeg (h₀.of_le hε_pos hε_le) D hD_psd‖ ≤ C := by
  obtain ⟨σs_min, hs_pos, hs₀_ae⟩ := h₀.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h₀.sigmaA_pos_bound
  let F_sq : ℝ := ∫ y : T3, ∑ a : Fin (pnDim N), pnMomentF N f a y ^ 2
  have hF_nn : 0 ≤ F_sq := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨σa_min⁻¹ * Real.sqrt F_sq + 1, by positivity, fun {ε} hε_pos hε_le ↦ ?_⟩
  let h := h₀.of_le hε_pos hε_le
  let u := dgSolution T kind N kDeg h D hD_psd
  have hs_ae := sigmaS_ae_ge_of_le hε_pos hε_le hs₀_ae (ha_ae.mono fun _ ha ↦ ha_pos.le.trans ha)
  have hlow := dgEnergyNormSq_lower_split (kind := kind) (kDeg := kDeg) (D := D) hε_pos
    h.sigmaT_memLp_top h.sigmaA_memLp_top hs_ae ha_ae u
  have hrhs := dgRhs_le_young hε_pos f h.source_memLp_two ha_pos u
  rw [dgEnergyNormSq_dgSolution_eq_rhs] at hlow
  have hfacet_nn : 0 ≤ (1 / 4 : ℝ) * _ :=
    mul_nonneg (by norm_num) (facetJumpEnergy_nonneg D hD_psd u)
  have hrest_nn : 0 ≤ (σs_min / ε) * ∑ a : Fin (pnDim N),
      (if a = 0 then 0 else ‖u.comp a‖ ^ 2) :=
    mul_nonneg (div_nonneg hs_pos.le hε_pos.le)
      (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hdiv : σa_min * ‖u‖ ^ 2 ≤ (2 * σa_min)⁻¹ * F_sq + (σa_min / 2) * ‖u‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith [hlow, hrhs]) hε_pos
  have hsq_le : ‖u‖ ^ 2 ≤ (σa_min⁻¹ * Real.sqrt F_sq) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (σa_min / 2) * ‖u‖ ^ 2 ≤
      (2 * σa_min)⁻¹ * F_sq) (show 0 ≤ 2 * σa_min⁻¹ by positivity)
    have hL : 2 * σa_min⁻¹ * (σa_min / 2 * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp [ha_pos.ne']
    have hR : 2 * σa_min⁻¹ * ((2 * σa_min)⁻¹ * F_sq) = σa_min⁻¹ ^ 2 * F_sq := by
      field_simp [ha_pos.ne']
    rw [mul_pow, Real.sq_sqrt hF_nn]; linarith
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le).trans (by linarith)

/-- Uniform $\mathcal{O}(\varepsilon^2)$ bound on higher angular moments ($a \neq 0$) and
$\mathcal{O}(\varepsilon)$ bound on facet jump energy for `dgSolution`. -/
theorem higher_moment_and_jump_bound_dgSolution (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ}
    {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀),
      let u := dgSolution T kind N kDeg (h₀.of_le hε_pos hε_le) D hD_psd
      (∀ a : Fin (pnDim N), a ≠ 0 → ‖u.comp a‖ ^ 2 ≤ ε ^ 2 * C) ∧
      (∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
        ∫ x in T.facet K j, u.facetJumpVec K j x ⬝ᵥ (D i).mulVec (u.facetJumpVec K j x)
          ∂μHE[2]) ≤ 4 * ε * C := by
  obtain ⟨σs_min, hs_pos, hs₀_ae⟩ := h₀.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h₀.sigmaA_pos_bound
  obtain ⟨CL2, hCL2, hL2⟩ := uniform_l2_bound_dgSolution T kind N kDeg h₀ D hD_psd
  let F_sq : ℝ := ∫ y : T3, ∑ a : Fin (pnDim N), pnMomentF N f a y ^ 2
  let M : ℝ := (2 * σa_min)⁻¹ * F_sq + (σa_min / 2) * CL2 ^ 2 + 1
  have hF_nn : 0 ≤ F_sq := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨max (M / σs_min) M, by positivity, fun {ε} hε_pos hε_le ↦ ?_⟩
  dsimp only
  let h := h₀.of_le hε_pos hε_le
  let u := dgSolution T kind N kDeg h D hD_psd
  let E_jmp : ℝ := ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
    ∫ x in T.facet K j, u.facetJumpVec K j x ⬝ᵥ (D i).mulVec (u.facetJumpVec K j x) ∂μHE[2]
  have hs_ae := sigmaS_ae_ge_of_le hε_pos hε_le hs₀_ae (ha_ae.mono fun _ ha ↦ ha_pos.le.trans ha)
  have hlow := dgEnergyNormSq_lower_split (kind := kind) (kDeg := kDeg) (D := D) hε_pos
    h.sigmaT_memLp_top h.sigmaA_memLp_top hs_ae ha_ae u
  have hrhs := dgRhs_le_young hε_pos f h.source_memLp_two ha_pos u
  rw [dgEnergyNormSq_dgSolution_eq_rhs] at hlow
  have hnorm_sq : ‖u‖ ^ 2 ≤ CL2 ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u, hCL2]) (hL2 hε_pos hε_le)
  have hM_bound : dgRhs T kind N kDeg ε f h.source_memLp_two u ≤ ε * M := by
    have : (2 * σa_min)⁻¹ * F_sq + (σa_min / 2) * ‖u‖ ^ 2 ≤ M := by
      have := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ σa_min / 2)
      dsimp only [M]; linarith
    exact hrhs.trans (mul_le_mul_of_nonneg_left this hε_pos.le)
  have hfacet_nn : 0 ≤ (1 / 4 : ℝ) * E_jmp :=
    mul_nonneg (by norm_num) (facetJumpEnergy_nonneg D hD_psd u)
  have hrest_nn : 0 ≤ (σs_min / ε) * ∑ a : Fin (pnDim N),
      (if a = 0 then 0 else ‖u.comp a‖ ^ 2) :=
    mul_nonneg (div_nonneg hs_pos.le hε_pos.le)
      (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hnorm_nn : 0 ≤ ε * σa_min * ‖u‖ ^ 2 :=
    mul_nonneg (mul_nonneg hε_pos.le ha_pos.le) (sq_nonneg _)
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hsum_le : ‖u.comp a‖ ^ 2 ≤ ∑ b : Fin (pnDim N), if b = 0 then 0 else ‖u.comp b‖ ^ 2 := by
      simpa [ha] using Finset.single_le_sum
        (f := fun b : Fin (pnDim N) ↦ if b = 0 then 0 else ‖u.comp b‖ ^ 2)
        (fun b _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (Finset.mem_univ a)
    have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hs_pos.le hε_pos.le)
    have hterm : (σs_min / ε) * ‖u.comp a‖ ^ 2 ≤ ε * M := by linarith [hlow, hM_bound]
    have hmul := mul_le_mul_of_nonneg_left hterm (show 0 ≤ ε / σs_min by positivity)
    have hL : (ε / σs_min) * ((σs_min / ε) * ‖u.comp a‖ ^ 2) = ‖u.comp a‖ ^ 2 := by
      field_simp [hs_pos.ne', hε_pos.ne']
    have hR : (ε / σs_min) * (ε * M) = ε ^ 2 * (M / σs_min) := by ring
    exact (by linarith : ‖u.comp a‖ ^ 2 ≤ ε ^ 2 * (M / σs_min)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  · have h1 : (1 / 4 : ℝ) * E_jmp ≤ ε * M := by linarith
    exact (by linarith : E_jmp ≤ 4 * ε * M).trans (by gcongr; exact le_max_right _ _)

/-- Uniform bound on `currentVecDG` for all $\varepsilon \in (0, \varepsilon_0]$ when $N \ge 1$. -/
theorem uniform_bound_currentVecDG (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) {N : ℕ} (hN : 1 ≤ N) (kDeg : ℕ → ℕ) {ε₀ : ℝ}
    {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀),
      ‖currentVecDG hN ε (dgSolution T kind N kDeg (h₀.of_le hε_pos hε_le) D hD_psd)‖ ≤ C := by
  obtain ⟨CM, hCM, hbd⟩ := higher_moment_and_jump_bound_dgSolution T kind N kDeg h₀ D hD_psd
  let c₀ : ℝ := Real.sqrt (4 * Real.pi / 3)
  refine ⟨3 * c₀ * Real.sqrt CM + 1, by positivity, fun {ε} hε_pos hε_le ↦ ?_⟩
  let u := dgSolution T kind N kDeg (h₀.of_le hε_pos hε_le) D hD_psd
  have hcomp (i : Fin 3) : ‖currentVecDG hN ε u i‖ ≤ c₀ * 3 * Real.sqrt CM := by
    have hperm : ∀ m : Fin 3, |permMatP i m| ≤ 1 := fun m ↦ by
      rw [permMatP_def]; fin_cases i <;> fin_cases m <;> norm_num
    have hnorm_m (m : Fin 3) : ‖u.comp (l1Idx N hN m)‖ ≤ ε * Real.sqrt CM := by
      have hsq : ‖u.comp (l1Idx N hN m)‖ ^ 2 ≤ (ε * Real.sqrt CM) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCM.le]
        exact (hbd hε_pos hε_le).1 (l1Idx N hN m) (l1Idx_ne_zero hN m)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε_pos.le (Real.sqrt_nonneg _)) hsq
    rw [currentVecDG_def]
    calc ‖(c₀ * ε⁻¹) • ∑ m : Fin 3, permMatP i m •
            liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)))
              (u.comp (l1Idx N hN m))‖
        = (c₀ * ε⁻¹) * ‖∑ m : Fin 3, permMatP i m •
            liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)))
              (u.comp (l1Idx N hN m))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hε_pos.le))]
      _ ≤ (c₀ * ε⁻¹) * ∑ m : Fin 3, |permMatP i m| * ‖u.comp (l1Idx N hN m)‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun m _ ↦ ?_)) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, norm_liftBrokenPoly]
      _ ≤ (c₀ * ε⁻¹) * ∑ _m : Fin 3, 1 * (ε * Real.sqrt CM) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
            mul_le_mul (hperm m) (hnorm_m m) (norm_nonneg _) zero_le_one) (by positivity)
      _ = c₀ * 3 * Real.sqrt CM := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul,
            Nat.cast_ofNat]; field_simp [hε_pos.ne']
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (hcomp i).trans (by linarith)

/-- Canonical extension of `dgSolution` as a function of $\varepsilon \in \mathbb{R}$, equal to
`0` outside `(0, ε₀]`. -/
def dgSolutionEps (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (ε : ℝ) : BrokenPNPoly T kind N kDeg :=
  if h : 0 < ε ∧ ε ≤ ε₀ then dgSolution T kind N kDeg (h₀.of_le h.1 h.2) D hD_psd else 0

lemma dgSolutionEps_eq_of_mem {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} {kDeg : ℕ → ℕ} {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀) :
    dgSolutionEps T kind N kDeg h₀ D hD_psd ε =
      dgSolution T kind N kDeg (h₀.of_le hε_pos hε_le) D hD_psd := by
  simp [dgSolutionEps, hε_pos, hε_le]

private lemma tendsto_comp_ne_zero_dgSolutionEps (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ}
    {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) {a : Fin (pnDim N)} (ha : a ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (dgSolutionEps T kind N kDeg h₀ D hD_psd ε).comp a) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := higher_moment_and_jump_bound_dgSolution T kind N kDeg h₀ D hD_psd
  have hIoc : Set.Ioc 0 ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds h₀.eps_pos))
  have hbound : Tendsto (fun ε : ℝ ↦ ε * Real.sqrt C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (Real.sqrt C)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hIoc] with ε hε
  rw [dgSolutionEps_eq_of_mem h₀ D hD_psd hε.1 hε.2]
  have hsq : ‖(dgSolution T kind N kDeg (h₀.of_le hε.1 hε.2) D hD_psd).comp a‖ ^ 2 ≤
      (ε * Real.sqrt C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le]; exact (hbd hε.1 hε.2).1 a ha
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) hsq

private lemma continuous_facetJumpEnergy (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) :
    Continuous fun v : BrokenPNPoly T kind N kDeg ↦
      ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
        ∫ x in T.facet K j, v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x)
          ∂μHE[2] := by
  have hint (K : T.Cell) (j : T.facetIdx K) (i : Fin 3) (u v : BrokenPNPoly T kind N kDeg) :
      IntegrableOn (fun x ↦ u.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x))
        (T.facet K j) μHE[2] := by
    refine integrableOn_facet_of_continuous K j ?_
    simp only [dotProduct, Matrix.mulVec, BrokenPNPoly.facetJumpVec_apply]
    exact continuous_finsetSum _ fun a _ ↦ (continuous_facetJump (u.comp a) K j).mul
      (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_facetJump (v.comp b) K j))
  let B (K : T.Cell) (j : T.facetIdx K) (i : Fin 3) :
      BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPNPoly T kind N kDeg →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x in T.facet K j,
            u.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2]
          map_add' := fun v₁ v₂ ↦ by
            simp_rw [BrokenPNPoly.facetJumpVec_add, Matrix.mulVec_add, dotProduct_add]
            exact integral_add (hint K j i u v₁) (hint K j i u v₂)
          map_smul' := fun c v ↦ by
            simp_rw [BrokenPNPoly.facetJumpVec_smul, Matrix.mulVec_smul, dotProduct_smul,
              smul_eq_mul, integral_const_mul]; rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [BrokenPNPoly.facetJumpVec_add, add_dotProduct]
        exact integral_add (hint K j i u₁ v) (hint K j i u₂ v)
      map_smul' := fun c u ↦ by
        ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          BrokenPNPoly.facetJumpVec_smul, smul_dotProduct, smul_eq_mul, integral_const_mul] }
  refine continuous_finsetSum _ fun K _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  let Bc := (LinearMap.toContinuousLinearMap.toLinearMap.comp (B K j i)).toContinuousLinearMap
  change Continuous fun v ↦ Bc v v
  exact Bc.continuous₂.comp (continuous_id.prodMk continuous_id)

lemma clusterPt_comp_of_continuous {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {g : γ → α} {F : Filter γ} {a₀ : α}
    (hc : ClusterPt a₀ (Filter.map g F)) (hf : Continuous f) :
    ClusterPt (f a₀) (Filter.map (fun x ↦ f (g x)) F) := by
  have hm := hc.map hf.continuousAt tendsto_map; rwa [Filter.map_map] at hm

/-- Any cluster point `u0` of `dgSolutionEps` as $\varepsilon \to 0^+$ (with $N \ge 1$ and upwind
matrices `absFluxMat N`) vanishes in all higher angular moments and has a continuous periodic
zeroth moment. -/
theorem isContinuousPeriodic_of_cluster {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {N : ℕ} (hN : 1 ≤ N) {kDeg : ℕ → ℕ} {ε₀ : ℝ}
    {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    {u0 : BrokenPNPoly T kind N kDeg}
    (hclust : ClusterPt u0 (Filter.map
      (dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N)) (𝓝[>] 0))) :
    (∀ a : Fin (pnDim N), a ≠ 0 → u0.comp a = 0) ∧
      IsContinuousPeriodic
        (liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_zero N))) (u0.comp 0)) := by
  have hcomp_zero : ∀ a : Fin (pnDim N), a ≠ 0 → u0.comp a = 0 := by
    intro a ha
    let L : BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPoly T kind (kDeg (modeDeg a)) :=
      { toFun := fun v ↦ v.comp a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hc_a := clusterPt_comp_of_continuous hclust (LinearMap.continuous_of_finiteDimensional L)
    exact eq_of_nhds_neBot (hc_a.neBot.mono (inf_le_inf_left _
      (tendsto_comp_ne_zero_dgSolutionEps T kind N kDeg h₀ (absFluxMat N)
        (absFluxMat_posSemidef N) ha)))
  refine ⟨hcomp_zero, ?_⟩
  rw [isContinuousPeriodic_liftBrokenPoly_iff,
    isContinuousPeriodic_iff_setIntegral_facetJump_sq_eq_zero]
  obtain ⟨C, _, hbd⟩ := higher_moment_and_jump_bound_dgSolution T kind N kDeg h₀
    (absFluxMat N) (absFluxMat_posSemidef N)
  let E : BrokenPNPoly T kind N kDeg → ℝ := fun v ↦
    ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
      ∫ x in T.facet K j, v.facetJumpVec K j x ⬝ᵥ
        (absFluxMat N i).mulVec (v.facetJumpVec K j x) ∂μHE[2]
  have hE_tendsto : Tendsto (fun ε ↦ E (dgSolutionEps T kind N kDeg h₀ (absFluxMat N)
      (absFluxMat_posSemidef N) ε)) (𝓝[>] 0) (𝓝 0) := by
    have hIoc : Set.Ioc 0 ε₀ ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds h₀.eps_pos))
    have h4 : Tendsto (fun ε : ℝ ↦ 4 * ε * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).mul_const C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (Eventually.of_forall fun ε ↦ facetJumpEnergy_nonneg _ (absFluxMat_posSemidef N) _) ?_
    filter_upwards [hIoc] with ε hε
    rw [dgSolutionEps_eq_of_mem h₀ _ _ hε.1 hε.2]; exact (hbd hε.1 hε.2).2
  have hE_u0 : E u0 = 0 := eq_of_nhds_neBot ((clusterPt_comp_of_continuous hclust
    (continuous_facetJumpEnergy T kind N kDeg (absFluxMat N))).neBot.mono
      (inf_le_inf_left _ hE_tendsto))
  have hjmp_vec (K : T.Cell) (j : T.facetIdx K) (x : E3) :
      u0.facetJumpVec K j x = facetJump (u0.comp 0) K j x • Pi.single 0 (1 : ℝ) := by
    ext a; simp only [BrokenPNPoly.facetJumpVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha, hcomp_zero a ha]
  have hE_rew : E u0 = ∑ K : T.Cell, ∑ j : T.facetIdx K,
      (∑ i : Fin 3, |(T.normal K j) i| *
        ((Pi.single 0 (1 : ℝ)) ⬝ᵥ (absFluxMat N i).mulVec (Pi.single 0 1))) *
      ∫ x in T.facet K j, (facetJump (u0.comp 0) K j x) ^ 2 ∂μHE[2] := by
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm (i : Fin 3) :
        ∫ x in T.facet K j,
          u0.facetJumpVec K j x ⬝ᵥ (absFluxMat N i).mulVec (u0.facetJumpVec K j x) ∂μHE[2] =
        ((Pi.single 0 (1 : ℝ)) ⬝ᵥ (absFluxMat N i).mulVec (Pi.single 0 1)) *
          ∫ x in T.facet K j, (facetJump (u0.comp 0) K j x) ^ 2 ∂μHE[2] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (T.measurableSet_facet K j) fun x _ ↦ ?_
      rw [hjmp_vec K j x, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]; ring
    simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
  rw [hE_rew] at hE_u0
  have hw_pos (K : T.Cell) (j : T.facetIdx K) :
      0 < ∑ i : Fin 3, |(T.normal K j) i| *
        ((Pi.single 0 (1 : ℝ)) ⬝ᵥ (absFluxMat N i).mulVec (Pi.single 0 1)) := by
    have hne0 : T.normal K j ≠ 0 := fun h0 ↦ by simpa [h0] using T.normal_unit K j
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, (T.normal K j) i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne0 (PiLp.ext hnone)
    exact lt_of_lt_of_le (mul_pos (abs_pos.mpr hi₀) (dotProduct_absFluxMat_e0_pos hN i₀))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (abs_nonneg _)
        (dotProduct_absFluxMat_e0_pos hN i).le) (Finset.mem_univ i₀))
  have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hw_pos K j).le (integral_nonneg fun _ ↦ sq_nonneg _)).mp hE_u0
  intro K j
  have hfj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    mul_nonneg (hw_pos K j').le (integral_nonneg fun _ ↦ sq_nonneg _)).mp
    (hcell0 K (Finset.mem_univ K)) j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hfj0).resolve_left (hw_pos K j).ne'

end UniformEnergyBounds

end Papers.arxiv_2404_10159

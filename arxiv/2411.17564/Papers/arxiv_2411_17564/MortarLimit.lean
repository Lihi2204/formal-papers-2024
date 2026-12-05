module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.ZeroMeasureMortar

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Zero-Width Limit Mortar Formulation, Cap Stiffness Convergence, and Quadrature Remark

This module formalizes the zero-width limit scheme and quadrature comparison in Section 3.2 of
`arXiv:2411.17564v1` under standard Lean axioms:

1. **Zero-width limit variational scheme and well-posedness**:
   `mortarBilinearForm`, `mortarRhsForm`, `IsMortarTFEMSolution`,
   `mortarBilinearForm_self_eq_zero_iff`, and `existsUnique_mortarTFEMSolution`.
2. **Band cap geometry and `h̄ → 0⁺` stiffness convergence**:
   `bandCapTriangle`, `volume_real_bandCapTriangle`, `perpGrad_and_tangGrad_bandCapTriangle`,
   `bandCapTriangle_perpStiffness_eq`, `abs_bandCapTriangle_tangStiffness_le`,
   `mortarBandCapSign`, `mortarBandCap`, `mortarBandCapInterp`, `mortarBandCapInterp_vertices`,
   and `tendsto_bandStiffness_eq_mortarJumpForm`.
3. **Babuška penalization and composite trapezoidal quadrature**:
   `babuskaPenalizationForm`, `intervalIntegral_affine_segment`,
   `intervalIntegral_eq_trapezoidal_of_piecewiseAffine`, and `tentJump_babuska_ne_trapezoidal`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v1`):
  Section 3.2 (`\eqref{eq:FEM_zero:1}`, `\eqref{eq:FEM_zero:2}`, `\eqref{eq:FEM_zero:3}`,
  `\label{lem:FEM_zero}`, `\eqref{eq:FEM_zero}`, `\label{rem:quadrature}`,
  `\eqref{eq:FEM_penalization}`, `\eqref{eq:FEM_penalization_quadrature}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Limit Mortar Formulation (`\eqref{eq:FEM_zero}`) and Lemma `lem:FEM_zero` -/

section MortarSchemeAndCapLimit

/-- Broken bulk stiffness plus nodal interface penalty bilinear form:
`∫_{Ω⁻} ⟪∇u_h^-, ∇v_h^-⟫ + ∫_{Ω⁺} ⟪∇u_h^+, ∇v_h^+⟫ + D̃ (h/2) ∑_{i=1}^N [u_h]_{x_i} [v_h]_{x_i}`. -/
def mortarBilinearForm (M : MortarInterfaceMesh) (Dtilde : ℝ) :
    BrokenMortarP1Space M →ₗ[ℝ] BrokenMortarP1Space M →ₗ[ℝ] ℝ where
  toFun u_h :=
    { toFun := fun v_h ↦
        FiniteElement.pressureGradInner M.hmesh_minus.toConformingMesh 1 u_h.minus.1 v_h.minus.1 +
        FiniteElement.pressureGradInner M.hmesh_plus.toConformingMesh 1 u_h.plus.1 v_h.plus.1 +
        Dtilde * (M.h / 2) *
          ∑ i : Fin M.N, u_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i)
      map_add' := fun v1 v2 ↦ by
        simp only [BrokenMortarP1Space.minus_add, BrokenMortarP1Space.plus_add,
          Submodule.coe_add, map_add, BrokenMortarP1Space.jumpAtNode_add, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [BrokenMortarP1Space.minus_smul, BrokenMortarP1Space.plus_smul,
          SetLike.val_smul, map_smul, smul_eq_mul, BrokenMortarP1Space.jumpAtNode_smul,
          RingHom.id_apply]
        have hsum : ∑ i : Fin M.N,
            u_h.jumpAtNode (M.intNodeIdx i) * (c * v.jumpAtNode (M.intNodeIdx i)) =
            c * ∑ i : Fin M.N,
              u_h.jumpAtNode (M.intNodeIdx i) * v.jumpAtNode (M.intNodeIdx i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring }
  map_add' u1 u2 := by
    ext v_h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      BrokenMortarP1Space.minus_add, BrokenMortarP1Space.plus_add, Submodule.coe_add,
      LinearMap.map_add₂, BrokenMortarP1Space.jumpAtNode_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    ext v_h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      BrokenMortarP1Space.minus_smul, BrokenMortarP1Space.plus_smul, SetLike.val_smul,
      LinearMap.map_smul₂, smul_eq_mul, BrokenMortarP1Space.jumpAtNode_smul, RingHom.id_apply]
    have hsum : ∑ i : Fin M.N,
        (c * u.jumpAtNode (M.intNodeIdx i)) * v_h.jumpAtNode (M.intNodeIdx i) =
        c * ∑ i : Fin M.N,
          u.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring

theorem mortarBilinearForm_def (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (u_h v_h : BrokenMortarP1Space M) :
    mortarBilinearForm M Dtilde u_h v_h =
      (∫ x in M.Ω_minus, ⟪u_h.minus.1.grad x, v_h.minus.1.grad x⟫) +
      (∫ x in M.Ω_plus, ⟪u_h.plus.1.grad x, v_h.plus.1.grad x⟫) +
      Dtilde * (M.h / 2) *
        ∑ i : Fin M.N, u_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i) := rfl

theorem mortarBilinearForm_comm (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (u_h v_h : BrokenMortarP1Space M) :
    mortarBilinearForm M Dtilde u_h v_h = mortarBilinearForm M Dtilde v_h u_h := by
  rw [mortarBilinearForm_def, mortarBilinearForm_def]
  have h1 := FiniteElement.pressureGradInner_comm M.hmesh_minus.toConformingMesh
    u_h.minus.1 v_h.minus.1
  have h2 := FiniteElement.pressureGradInner_comm M.hmesh_plus.toConformingMesh
    u_h.plus.1 v_h.plus.1
  rw [FiniteElement.pressureGradInner_def, FiniteElement.pressureGradInner_def] at h1 h2
  rw [h1, h2]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Right-hand side forcing functional `ℓ(v_h) = ∫_{Ω⁻} f v_h^- + ∫_{Ω⁺} f v_h^+`. -/
def mortarRhsForm (M : MortarInterfaceMesh) (f : Lp ℝ 2 (volume.restrict M.Ω)) :
    BrokenMortarP1Space M →ₗ[ℝ] ℝ where
  toFun v_h :=
    (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * v_h.minus.1 x) +
    (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * v_h.plus.1 x)
  map_add' v1 v2 := by
    have hf_m : MemLp (f : Euc[2] → ℝ) 2 (volume.restrict M.Ω_minus) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono M.Ω_minus_subset le_rfl)
    have hf_p : MemLp (f : Euc[2] → ℝ) 2 (volume.restrict M.Ω_plus) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono M.Ω_plus_subset le_rfl)
    have h1 := FiniteElement.integrableOn_mul_of_memLp hf_m
      (FiniteElement.memLp_scalarFE_value M.hmesh_minus.toConformingMesh v1.minus.1)
    have h2 := FiniteElement.integrableOn_mul_of_memLp hf_m
      (FiniteElement.memLp_scalarFE_value M.hmesh_minus.toConformingMesh v2.minus.1)
    have h3 := FiniteElement.integrableOn_mul_of_memLp hf_p
      (FiniteElement.memLp_scalarFE_value M.hmesh_plus.toConformingMesh v1.plus.1)
    have h4 := FiniteElement.integrableOn_mul_of_memLp hf_p
      (FiniteElement.memLp_scalarFE_value M.hmesh_plus.toConformingMesh v2.plus.1)
    have hadd_m : (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * (v1 + v2).minus.1 x) =
        (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * v1.minus.1 x) +
        (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * v2.minus.1 x) := by
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun M.hmesh_minus.isOpen.measurableSet fun x _ ↦ ?_
      change (f : Euc[2] → ℝ) x * (v1.minus.1 x + v2.minus.1 x) = _
      ring
    have hadd_p : (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * (v1 + v2).plus.1 x) =
        (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * v1.plus.1 x) +
        (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * v2.plus.1 x) := by
      rw [← integral_add h3 h4]
      refine setIntegral_congr_fun M.hmesh_plus.isOpen.measurableSet fun x _ ↦ ?_
      change (f : Euc[2] → ℝ) x * (v1.plus.1 x + v2.plus.1 x) = _
      ring
    rw [hadd_m, hadd_p]; ring
  map_smul' c v := by
    simp only [RingHom.id_apply]
    have hsm_m : (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * (c • v).minus.1 x) =
        c * ∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * v.minus.1 x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun M.hmesh_minus.isOpen.measurableSet fun x _ ↦ ?_
      change (f : Euc[2] → ℝ) x * (c * v.minus.1 x) = _
      ring
    have hsm_p : (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * (c • v).plus.1 x) =
        c * ∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * v.plus.1 x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun M.hmesh_plus.isOpen.measurableSet fun x _ ↦ ?_
      change (f : Euc[2] → ℝ) x * (c * v.plus.1 x) = _
      ring
    rw [hsm_m, hsm_p]; ring

theorem mortarRhsForm_def (M : MortarInterfaceMesh) (f : Lp ℝ 2 (volume.restrict M.Ω))
    (v_h : BrokenMortarP1Space M) :
    mortarRhsForm M f v_h =
      (∫ x in M.Ω_minus, (f : Euc[2] → ℝ) x * v_h.minus.1 x) +
      (∫ x in M.Ω_plus, (f : Euc[2] → ℝ) x * v_h.plus.1 x) := rfl

/-- Identification `mortarRhsForm M f v_h = ∫ x in M.Ω, f x * v_h.eval x`. -/
theorem mortarRhsForm_eq_setIntegral_Ω (M : MortarInterfaceMesh)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) (v_h : BrokenMortarP1Space M) :
    mortarRhsForm M f v_h = ∫ x in M.Ω, (f : Euc[2] → ℝ) x * v_h.eval x := by
  have hf_m : MemLp (f : Euc[2] → ℝ) 2 (volume.restrict M.Ω_minus) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono M.Ω_minus_subset le_rfl)
  have hf_p : MemLp (f : Euc[2] → ℝ) 2 (volume.restrict M.Ω_plus) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono M.Ω_plus_subset le_rfl)
  have hi_m := FiniteElement.integrableOn_mul_of_memLp hf_m
    (FiniteElement.memLp_scalarFE_value M.hmesh_minus.toConformingMesh v_h.minus.1)
  have hi_p := FiniteElement.integrableOn_mul_of_memLp hf_p
    (FiniteElement.memLp_scalarFE_value M.hmesh_plus.toConformingMesh v_h.plus.1)
  have hint_Ω : IntegrableOn (fun x ↦ (f : Euc[2] → ℝ) x * v_h.eval x) M.Ω volume := by
    have hae : (M.Ω \ M.gamma : Set Euc[2]) =ᵐ[volume] M.Ω :=
      MeasureTheory.sdiff_ae_eq_self.mpr
        (measure_mono_null Set.inter_subset_right M.volume_gamma_eq_zero)
    rw [integrableOn_congr_set_ae hae.symm, M.gamma_def, M.diff_segment_eq]
    refine IntegrableOn.union ?_ ?_
    · exact hi_m.congr_fun (fun x hx ↦ by rw [v_h.eval_of_mem_Ω_minus hx])
        M.hmesh_minus.isOpen.measurableSet
    · exact hi_p.congr_fun (fun x hx ↦ by rw [v_h.eval_of_mem_Ω_plus hx])
        M.hmesh_plus.isOpen.measurableSet
  rw [M.setIntegral_Ω_eq_add hint_Ω, mortarRhsForm_def]
  congr 1
  · exact setIntegral_congr_fun M.hmesh_minus.isOpen.measurableSet fun x hx ↦ by
      rw [v_h.eval_of_mem_Ω_minus hx]
  · exact setIntegral_congr_fun M.hmesh_plus.isOpen.measurableSet fun x hx ↦ by
      rw [v_h.eval_of_mem_Ω_plus hx]

/-- Discrete mortar TFEM variational problem: find `u_h ∈ V_h^Γ` such that
`mortarBilinearForm M Dtilde u_h v_h = mortarRhsForm M f v_h` for all `v_h ∈ V_h^Γ`. -/
def IsMortarTFEMSolution (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) (u_h : BrokenMortarP1Space M) : Prop :=
  ∀ v_h : BrokenMortarP1Space M, mortarBilinearForm M Dtilde u_h v_h = mortarRhsForm M f v_h

theorem isMortarTFEMSolution_def (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) (u_h : BrokenMortarP1Space M) :
    IsMortarTFEMSolution M Dtilde f u_h =
      ∀ v_h : BrokenMortarP1Space M,
        mortarBilinearForm M Dtilde u_h v_h = mortarRhsForm M f v_h := rfl

/-- Coercive definiteness of `mortarBilinearForm M Dtilde` for `0 ≤ Dtilde`:
`mortarBilinearForm M Dtilde v_h v_h = 0 ↔ v_h = 0`. -/
theorem mortarBilinearForm_self_eq_zero_iff {M : MortarInterfaceMesh} {Dtilde : ℝ}
    (hD : 0 ≤ Dtilde) (v_h : BrokenMortarP1Space M) :
    mortarBilinearForm M Dtilde v_h v_h = 0 ↔ v_h = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by subst hv; simp⟩
  rw [mortarBilinearForm_def] at h0
  have hm_nonneg :=
    FiniteElement.pressureGradNormSq_nonneg M.hmesh_minus.toConformingMesh v_h.minus.1
  have hp_nonneg :=
    FiniteElement.pressureGradNormSq_nonneg M.hmesh_plus.toConformingMesh v_h.plus.1
  have hj_nonneg : 0 ≤ Dtilde * (M.h / 2) *
      ∑ i : Fin M.N, v_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i) :=
    mul_nonneg (mul_nonneg hD (half_pos M.h_pos).le)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have h1 : FiniteElement.pressureGradNormSq M.hmesh_minus.toConformingMesh 1 v_h.minus.1 = 0 := by
    rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def] at hm_nonneg ⊢
    rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def] at hp_nonneg
    linarith
  have h2 : FiniteElement.pressureGradNormSq M.hmesh_plus.toConformingMesh 1 v_h.plus.1 = 0 := by
    rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def] at hp_nonneg ⊢
    rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def] at hm_nonneg
    linarith
  obtain ⟨cm, hcm⟩ := (FiniteElement.pressureGradNormSq_eq_zero_iff_const
    M.hmesh_minus.toConformingMesh M.isPreconnected_minus v_h.minus.1).mp h1
  obtain ⟨cp, hcp⟩ := (FiniteElement.pressureGradNormSq_eq_zero_iff_const
    M.hmesh_plus.toConformingMesh M.isPreconnected_plus v_h.plus.1).mp h2
  have hcm0 : cm = 0 := by
    have hx0 := hcm (M.node 0) (M.node_mem_closure_subdomains 0).1
    rw [v_h.apply_node_zero.1] at hx0; exact hx0.symm
  have hcp0 : cp = 0 := by
    have hx0 := hcp (M.node 0) (M.node_mem_closure_subdomains 0).2
    rw [v_h.apply_node_zero.2] at hx0; exact hx0.symm
  refine BrokenMortarP1Space.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
      rw [hcm x hx, hcm0]; rfl
  · exact FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
      rw [hcp x hx, hcp0]; rfl

/-- Existence and uniqueness of the discrete mortar TFEM solution for all `0 ≤ Dtilde` and
`f ∈ L^2(Ω)`. -/
theorem existsUnique_mortarTFEMSolution (M : MortarInterfaceMesh) {Dtilde : ℝ} (hD : 0 ≤ Dtilde)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) :
    ∃! u_h : BrokenMortarP1Space M, IsMortarTFEMSolution M Dtilde f u_h :=
  FiniteElement.existsUnique_bilinear_eq_of_definite (mortarBilinearForm M Dtilde)
    (fun v hv heq ↦ hv ((mortarBilinearForm_self_eq_zero_iff hD v).mp heq)) (mortarRhsForm M f)

/-- Planar band cap triangle `K_i(h̄)` with base endpoints `b₁`, `b₂ = b₁ + h t_Γ` (`h > 0`),
altitude foot `p_i = b₁ + α h t_Γ`, and apex `x_i(h̄) = p_i + (σ_i * h̄) n_Γ`
(`σ_i ≠ 0`, `h̄ > 0`). -/
def bandCapTriangle {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1) (hnt : ⟪n_Γ, t_Γ⟫ = 0)
    (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : σ_i ≠ 0) {hbar : ℝ} (hhbar : 0 < hbar) :
    Affine.Triangle ℝ Euc[2] where
  points := ![b₁, b₁ + h • t_Γ, b₁ + (α * h) • t_Γ + (σ_i * hbar) • n_Γ]
  independent := by
    refine affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3) |>.mpr ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at hg
    simp only [i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub, add_assoc, add_sub_cancel_left] at hg
    have hg_vec : (g i1 * h + g i2 * (α * h)) • t_Γ + (g i2 * (σ_i * hbar)) • n_Γ = 0 := by
      calc (g i1 * h + g i2 * (α * h)) • t_Γ + (g i2 * (σ_i * hbar)) • n_Γ
          = g i1 • (h • t_Γ) + g i2 • ((α * h) • t_Γ + (σ_i * hbar) • n_Γ) := by module
        _ = 0 := hg
    have hin_n := congrArg (fun v ↦ ⟪v, n_Γ⟫) hg_vec
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm n_Γ t_Γ, hnt, mul_zero, zero_add, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, inner_zero_left] at hin_n
    have hg2 : g i2 = 0 := by
      rcases mul_eq_zero.mp hin_n with h0 | h0
      · exact h0
      · exact absurd h0 (mul_ne_zero hσ hhbar.ne')
    have hin_t := congrArg (fun v ↦ ⟪v, t_Γ⟫) hg_vec
    simp only [hg2, zero_mul, add_zero, zero_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ht, one_pow, mul_one, inner_zero_left] at hin_t
    have hg1 : g i1 = 0 := (mul_eq_zero.mp hin_t).resolve_right hh.ne'
    rintro ⟨x, hx⟩; fin_cases x
    · exact absurd rfl hx
    · exact hg1
    · exact hg2

@[simp] theorem bandCapTriangle_points_zero {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : σ_i ≠ 0)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar).points 0 = b₁ := rfl

@[simp] theorem bandCapTriangle_points_one {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : σ_i ≠ 0)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar).points 1 = b₁ + h • t_Γ := rfl

@[simp] theorem bandCapTriangle_points_two {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : σ_i ≠ 0)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar).points 2 =
      b₁ + (α * h) • t_Γ + (σ_i * hbar) • n_Γ := rfl

/-- Exact area `|K_i(h̄)| = (1 / 2) * h * h̄` of a band cap triangle with `|σ_i| = 1`. -/
theorem volume_real_bandCapTriangle {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : |σ_i| = 1)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    volume.real (bandCapTriangle hn ht hnt b₁ hh α σ_i
      (fun h0 ↦ by simp [h0] at hσ) hhbar).closedInterior = (1 / 2) * h * hbar := by
  let K := bandCapTriangle hn ht hnt b₁ hh α σ_i (fun h0 ↦ by simp [h0] at hσ) hhbar
  have hdet : |jacDet K| = h * hbar := by
    rw [jacDet_def, Matrix.det_fin_two]
    simp only [K, jacMatrix_apply, bandCapTriangle_points_zero, bandCapTriangle_points_one,
      bandCapTriangle_points_two, add_assoc, add_sub_cancel_left, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    let a0 := n_Γ.ofLp 0; let a1 := n_Γ.ofLp 1
    let b0 := t_Γ.ofLp 0; let b1 := t_Γ.ofLp 1
    have hn2 : a0 ^ 2 + a1 ^ 2 = 1 := by
      have h1 := real_inner_self_eq_norm_sq n_Γ
      rw [hn, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      dsimp only [a0, a1] at *; nlinarith
    have ht2 : b0 ^ 2 + b1 ^ 2 = 1 := by
      have h1 := real_inner_self_eq_norm_sq t_Γ
      rw [ht, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      dsimp only [b0, b1] at *; nlinarith
    have hab : a0 * b0 + a1 * b1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hnt
      simp only [RCLike.inner_apply, conj_trivial] at hnt
      dsimp only [a0, a1, b0, b1] at *; linarith
    have hdet2 : (b0 * a1 - b1 * a0) ^ 2 = 1 := by
      calc (b0 * a1 - b1 * a0) ^ 2
          = (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) - (a0 * b0 + a1 * b1) ^ 2 := by ring
        _ = 1 * 1 - 0 ^ 2 := by rw [hn2, ht2, hab]
        _ = 1 := by ring
    have horth : |b0 * a1 - b1 * a0| = 1 := by
      have hsq : |b0 * a1 - b1 * a0| ^ 2 = 1 ^ 2 := by rw [sq_abs, hdet2, one_pow]
      nlinarith [abs_nonneg (b0 * a1 - b1 * a0)]
    have hfac : h * b0 * (α * h * b1 + σ_i * hbar * a1) -
        (α * h * b0 + σ_i * hbar * a0) * (h * b1) =
        (h * hbar) * σ_i * (b0 * a1 - b1 * a0) := by ring
    dsimp only [a0, a1, b0, b1] at hfac horth
    rw [hfac, abs_mul, abs_mul, abs_of_pos (mul_pos hh hhbar), hσ, horth, mul_one, mul_one]
  linarith [abs_jacDet_eq_two_mul_area K]

/-- Exact perpendicular and tangential gradients of any `P^1` function on a band cap element
`K(h̄)`. -/
theorem perpGrad_and_tangGrad_bandCapTriangle {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : σ_i ≠ 0)
    {hbar : ℝ} (hhbar : 0 < hbar) (g : Euc[2] → ℝ) :
    let K := bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar
    let φ := localLagrangeP1 K g
    let p_i := b₁ + (α * h) • t_Γ
    let x_i := p_i + (σ_i * hbar) • n_Γ
    perpGrad n_Γ (FiniteElement.affineGrad φ) =
      (σ_i⁻¹ * ((φ x_i - φ p_i) / hbar)) • n_Γ ∧
    tangGrad n_Γ (FiniteElement.affineGrad φ) =
      ((g (b₁ + h • t_Γ) - g b₁) / h) • t_Γ := by
  intro K φ p_i x_i
  have hbase : ⟪FiniteElement.affineGrad φ, t_Γ⟫ = (g (b₁ + h • t_Γ) - g b₁) / h := by
    have hin := FiniteElement.inner_affineGrad_sub φ (K.points 0) (K.points 1)
    rw [localLagrangeP1_vertex, localLagrangeP1_vertex, bandCapTriangle_points_zero,
      bandCapTriangle_points_one, add_sub_cancel_left, real_inner_smul_right] at hin
    exact (eq_div_iff hh.ne').mpr (by linarith)
  have halt : ⟪FiniteElement.affineGrad φ, n_Γ⟫ = σ_i⁻¹ * ((φ x_i - φ p_i) / hbar) := by
    have hin := FiniteElement.inner_affineGrad_sub φ p_i x_i
    have hsub : x_i - p_i = (σ_i * hbar) • n_Γ := add_sub_cancel_left _ _
    rw [hsub, real_inner_smul_right] at hin
    have hne : σ_i * hbar ≠ 0 := mul_ne_zero hσ hhbar.ne'
    have hdiv : ⟪FiniteElement.affineGrad φ, n_Γ⟫ = (φ x_i - φ p_i) / (σ_i * hbar) :=
      (eq_div_iff hne).mpr (by linarith)
    rw [hdiv]; field_simp [hσ, hhbar.ne']
  exact ⟨by rw [perpGrad_def, halt], by rw [tangGrad_eq_inner_smul hn ht hnt, hbase]⟩

/-- Exact perpendicular cap-element stiffness identity:
`(h̄ * D̃) * ∫_{K_i} ⟪∇_⊥ φ_j, ∇_⊥ φ_k⟫ =
  D̃ * (h / 2) * (φ_j(x_i) - φ_j(p_i)) * (φ_k(x_i) - φ_k(p_i))`. -/
theorem bandCapTriangle_perpStiffness_eq {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : |σ_i| = 1)
    {hbar : ℝ} (hhbar : 0 < hbar) (Dtilde : ℝ) (g_j g_k : Euc[2] → ℝ) :
    let K := bandCapTriangle hn ht hnt b₁ hh α σ_i (fun h0 ↦ by simp [h0] at hσ) hhbar
    let φ_j := localLagrangeP1 K g_j
    let φ_k := localLagrangeP1 K g_k
    let p_i := b₁ + (α * h) • t_Γ
    let x_i := p_i + (σ_i * hbar) • n_Γ
    (hbar * Dtilde) * ∫ _x in K.closedInterior,
      ⟪perpGrad n_Γ (FiniteElement.affineGrad φ_j),
        perpGrad n_Γ (FiniteElement.affineGrad φ_k)⟫ =
      Dtilde * (h / 2) * (φ_j x_i - φ_j p_i) * (φ_k x_i - φ_k p_i) := by
  intro K φ_j φ_k p_i x_i
  have hσ_ne : σ_i ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  have hσ_sq : σ_i ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hpj : perpGrad n_Γ (FiniteElement.affineGrad φ_j) =
      (σ_i⁻¹ * ((φ_j x_i - φ_j p_i) / hbar)) • n_Γ :=
    (perpGrad_and_tangGrad_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ_ne hhbar g_j).1
  have hpk : perpGrad n_Γ (FiniteElement.affineGrad φ_k) =
      (σ_i⁻¹ * ((φ_k x_i - φ_k p_i) / hbar)) • n_Γ :=
    (perpGrad_and_tangGrad_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ_ne hhbar g_k).1
  set Δ_j := φ_j x_i - φ_j p_i
  set Δ_k := φ_k x_i - φ_k p_i
  rw [setIntegral_const, smul_eq_mul,
    volume_real_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar, hpj, hpk,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  field_simp [hhbar.ne', hσ_ne]
  linear_combination -((1 : ℝ) * Dtilde * Δ_j * Δ_k) * hσ_sq

/-- Tangential cap-element stiffness bound:
`|(h̄ * D̃) * ∫_{K_i} ⟪∇_∥ φ_j, ∇_∥ φ_k⟫| ≤
  h̄^2 * (h / 2) * |D̃| * (|Δ_b g_j| / h) * (|Δ_b g_k| / h)`. -/
theorem abs_bandCapTriangle_tangStiffness_le {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (b₁ : Euc[2]) {h : ℝ} (hh : 0 < h) (α σ_i : ℝ) (hσ : |σ_i| = 1)
    {hbar : ℝ} (hhbar : 0 < hbar) (Dtilde : ℝ) (g_j g_k : Euc[2] → ℝ) :
    let K := bandCapTriangle hn ht hnt b₁ hh α σ_i (fun h0 ↦ by simp [h0] at hσ) hhbar
    let φ_j := localLagrangeP1 K g_j
    let φ_k := localLagrangeP1 K g_k
    |(hbar * Dtilde) * ∫ _x in K.closedInterior,
      ⟪tangGrad n_Γ (FiniteElement.affineGrad φ_j),
        tangGrad n_Γ (FiniteElement.affineGrad φ_k)⟫| ≤
      hbar ^ 2 * (h / 2) * |Dtilde| *
        (|g_j (b₁ + h • t_Γ) - g_j b₁| / h) * (|g_k (b₁ + h • t_Γ) - g_k b₁| / h) := by
  intro K φ_j φ_k
  have hσ_ne : σ_i ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  obtain ⟨_, htj⟩ := perpGrad_and_tangGrad_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ_ne hhbar g_j
  obtain ⟨_, htk⟩ := perpGrad_and_tangGrad_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ_ne hhbar g_k
  rw [setIntegral_const, smul_eq_mul,
    volume_real_bandCapTriangle hn ht hnt b₁ hh α σ_i hσ hhbar, htj, htk,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ht, one_pow, mul_one]
  simp only [abs_mul, abs_div, abs_of_pos hhbar, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact le_of_eq (by ring)

/-- Orientation sign `σ_i ∈ {-1, +1}` of the `i`-th staggered band cap triangle relative to
`M.n_Γ`: `-1` when the length-`h` interface edge `[x_{i-1}, x_{i+1}]` lies in `M.Ω_plus`
(so the cap apex `x_i(h̄)` extends into `Ω⁻`), and `+1` when it lies in `M.Ω_minus` (so `x_i(h̄)`
extends into `Ω⁺`). -/
def mortarBandCapSign (M : MortarInterfaceMesh) (i : Fin M.N) : ℝ :=
  let _ : Decidable
      (∃ b ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ)) :=
    Classical.dec _
  if ∃ b ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
      FiniteElement.simplexFace b.1 b.2 =
        segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ)
  then -1 else 1

theorem abs_mortarBandCapSign (M : MortarInterfaceMesh) (i : Fin M.N) :
    |mortarBandCapSign M i| = 1 := by
  dsimp only [mortarBandCapSign]
  split_ifs <;> norm_num

theorem mortarBandCapSign_ne_zero (M : MortarInterfaceMesh) (i : Fin M.N) :
    mortarBandCapSign M i ≠ 0 := by
  intro h0
  have := abs_mortarBandCapSign M i
  simp [h0] at this

private lemma mortar_staggered_case_iff (M : MortarInterfaceMesh) (i : Fin M.N) :
    ((∃ T ∈ M.mesh_minus, ∃ k : Fin 3, T.points k = M.node (M.intNodeIdx i)) ∧
      (∃ b ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ))) ∨
    ((∃ T ∈ M.mesh_plus, ∃ k : Fin 3, T.points k = M.node (M.intNodeIdx i)) ∧
      (∃ b ∈ mortarIntFacets M.Ω_minus M.mesh_minus M.gamma,
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ))) := by
  have hleft_eq : M.x₀ + (((i.castSucc : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node i.castSucc.castSucc := by
    rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul]; simp
  have hmid_eq : M.x₀ + (((i.succ : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node (M.intNodeIdx i) := by
    rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul, M.val_intNodeIdx]
    simp
  have hright_eq : M.x₀ + (((i.succ.succ : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node i.succ.succ := by
    rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul]
  simpa only [← M.gamma_def, hleft_eq, hmid_eq, hright_eq] using M.staggered_nodes i

theorem mortarBandCapSign_eq_neg_one_iff (M : MortarInterfaceMesh) (i : Fin M.N) :
    mortarBandCapSign M i = -1 ↔
      ∃ b ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) := by
  dsimp only [mortarBandCapSign]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ absurd h' h⟩

theorem mortarBandCapSign_eq_one_iff (M : MortarInterfaceMesh) (i : Fin M.N) :
    mortarBandCapSign M i = 1 ↔
      ¬ ∃ b ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) := by
  dsimp only [mortarBandCapSign]
  split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Explicit `i`-th staggered band cap element `K_i(h̄)` along `M.gamma` with base edge
`[M.node i.castSucc.castSucc, M.node i.succ.succ]` of length `M.h` and apex
`M.node (M.intNodeIdx i) + (mortarBandCapSign M i * hbar) • M.n_Γ`. -/
def mortarBandCap (M : MortarInterfaceMesh) (i : Fin M.N) {hbar : ℝ} (hhbar : 0 < hbar) :
    Affine.Triangle ℝ Euc[2] :=
  bandCapTriangle M.norm_n_Γ M.norm_t_Γ M.inner_n_Γ_t_Γ (M.node i.castSucc.castSucc) M.h_pos
    (1 / 2) (mortarBandCapSign M i) (mortarBandCapSign_ne_zero M i) hhbar

@[simp] theorem mortarBandCap_points_zero (M : MortarInterfaceMesh) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (mortarBandCap M i hhbar).points 0 = M.node i.castSucc.castSucc := rfl

@[simp] theorem mortarBandCap_points_one (M : MortarInterfaceMesh) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (mortarBandCap M i hhbar).points 1 = M.node i.succ.succ := by
  rw [mortarBandCap, bandCapTriangle_points_one, M.node_def, M.node_def, M.nodeParam_def,
    M.nodeParam_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ, Fin.val_succ]
  push_cast
  module

@[simp] theorem mortarBandCap_points_two (M : MortarInterfaceMesh) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (mortarBandCap M i hhbar).points 2 =
      M.node (M.intNodeIdx i) + (mortarBandCapSign M i * hbar) • M.n_Γ := by
  rw [mortarBandCap, bandCapTriangle_points_two, M.node_def, M.node_def, M.nodeParam_def,
    M.nodeParam_def, Fin.val_castSucc, Fin.val_castSucc, M.val_intNodeIdx]
  push_cast
  module

theorem volume_real_mortarBandCap (M : MortarInterfaceMesh) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    volume.real (mortarBandCap M i hhbar).closedInterior = (1 / 2) * M.h * hbar :=
  volume_real_bandCapTriangle M.norm_n_Γ M.norm_t_Γ M.inner_n_Γ_t_Γ (M.node i.castSucc.castSucc)
    M.h_pos (1 / 2) (mortarBandCapSign M i) (abs_mortarBandCapSign M i) hhbar

/-- Nodal evaluation functional on the `i`-th band cap `mortarBandCap M i hhbar` assigning
the base-edge side of `w_h` along `[x_{i-1}, x_{i+1}]` and the opposite-side nodal value at `x_i`
for the displaced apex. -/
def mortarBandCapData (M : MortarInterfaceMesh) (w_h : BrokenMortarP1Space M)
    (i : Fin M.N) : Euc[2] → ℝ :=
  fun x ↦
    let _ : Decidable (x ∈ segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ)) :=
      Classical.dec _
    if mortarBandCapSign M i = -1 then
      if x ∈ segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) then w_h.plus.1 x
      else w_h.minus.1 (M.node (M.intNodeIdx i))
    else
      if x ∈ segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) then w_h.minus.1 x
      else w_h.plus.1 (M.node (M.intNodeIdx i))

/-- Uniform local `P^1` interpolant `φ_{w,i}(h̄)` of `w_h ∈ BrokenMortarP1Space M` on
`mortarBandCap M i hhbar`. -/
def mortarBandCapInterp (M : MortarInterfaceMesh) (w_h : BrokenMortarP1Space M) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) : Euc[2] →ᵃ[ℝ] ℝ :=
  localLagrangeP1 (mortarBandCap M i hhbar) (mortarBandCapData M w_h i)

private lemma mortarBandCap_apex_not_mem_base (M : MortarInterfaceMesh) (i : Fin M.N)
    {hbar : ℝ} (hhbar : 0 < hbar) :
    (mortarBandCap M i hhbar).points 2 ∉
      segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) := by
  intro hx_mem
  rw [mortarBandCap_points_two, segment_eq_image] at hx_mem
  rcases hx_mem with ⟨θ, _, hθ⟩
  dsimp only at hθ
  have hin := congrArg (fun v ↦ ⟪v - M.x₀, M.n_Γ⟫) hθ
  have hxi_sub : (M.node (M.intNodeIdx i) + (mortarBandCapSign M i * hbar) • M.n_Γ) - M.x₀ =
      M.nodeParam (M.intNodeIdx i) • M.t_Γ + (mortarBandCapSign M i * hbar) • M.n_Γ := by
    rw [M.node_def]; abel
  have hseg_sub :
      ((1 - θ) • M.node i.castSucc.castSucc + θ • M.node i.succ.succ) - M.x₀ =
        ((1 - θ) * M.nodeParam i.castSucc.castSucc + θ * M.nodeParam i.succ.succ) • M.t_Γ := by
    rw [M.node_def, M.node_def]; module
  rw [hxi_sub, hseg_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm M.n_Γ M.t_Γ, M.inner_n_Γ_t_Γ,
    real_inner_self_eq_norm_sq, M.norm_n_Γ, one_pow] at hin
  exact mul_ne_zero (mortarBandCapSign_ne_zero M i) hhbar.ne' (by linarith)

/-- Exact vertex values of `mortarBandCapInterp M w_h i hhbar` on the base vertices and displaced
apex of `mortarBandCap M i hhbar`, matching the base-side FE trace and apex-side nodal value of
`w_h`. -/
theorem mortarBandCapInterp_vertices (M : MortarInterfaceMesh) (w_h : BrokenMortarP1Space M)
    (i : Fin M.N) {hbar : ℝ} (hhbar : 0 < hbar) :
    (mortarBandCapSign M i = -1 →
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 0) =
        w_h.plus.1 (M.node i.castSucc.castSucc) ∧
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 1) =
        w_h.plus.1 (M.node i.succ.succ) ∧
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 2) =
        w_h.minus.1 (M.node (M.intNodeIdx i))) ∧
    (mortarBandCapSign M i = 1 →
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 0) =
        w_h.minus.1 (M.node i.castSucc.castSucc) ∧
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 1) =
        w_h.minus.1 (M.node i.succ.succ) ∧
      mortarBandCapInterp M w_h i hhbar ((mortarBandCap M i hhbar).points 2) =
        w_h.plus.1 (M.node (M.intNodeIdx i))) := by
  have hnot := mortarBandCap_apex_not_mem_base M i hhbar
  constructor
  · intro hm1
    refine ⟨?_, ?_, ?_⟩
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCap_points_zero,
        mortarBandCapData]
      simp [hm1, left_mem_segment]
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCap_points_one,
        mortarBandCapData]
      simp [hm1, right_mem_segment]
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCapData]
      simp only [hm1, hnot, ↓reduceIte]
  · intro hp1
    have hne : mortarBandCapSign M i ≠ -1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCap_points_zero,
        mortarBandCapData]
      simp [hne, left_mem_segment]
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCap_points_one,
        mortarBandCapData]
      simp [hne, right_mem_segment]
    · rw [mortarBandCapInterp, localLagrangeP1_vertex, mortarBandCapData]
      simp only [hne, hnot, ↓reduceIte]

/-- Summing the tempered band stiffness `D(h̄) * ∑_{i=1}^N ∫_{K_i(h̄)} ⟪∇φ_{u,i}, ∇φ_{v,i}⟫`
(`D(h̄) = h̄ * D̃`) over the `N` staggered cap elements `mortarBandCap M i hhbar` and uniform
`P^1` interpolants `mortarBandCapInterp` converges as `h̄ → 0⁺` to the discrete mortar jump bilinear
form `D̃ * (h / 2) * ∑_{i=1}^N [u_h]_{x_i} [v_h]_{x_i}`. -/
theorem tendsto_bandStiffness_eq_mortarJumpForm (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (u_h v_h : BrokenMortarP1Space M) :
    Filter.Tendsto
      (fun hbar : ℝ ↦
        if hhbar : 0 < hbar then
          (hbar * Dtilde) * ∑ i : Fin M.N, ∫ _x in (mortarBandCap M i hhbar).closedInterior,
            ⟪FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar),
              FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar)⟫
        else 0)
      (𝓝[>] 0)
      (𝓝 (Dtilde * (M.h / 2) *
        ∑ i : Fin M.N,
          u_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i))) := by
  have hmid_comb (i : Fin M.N) :
      (1 - (1 / 2 : ℝ)) • M.node i.castSucc.castSucc + (1 / 2 : ℝ) • M.node i.succ.succ =
        M.node (M.intNodeIdx i) := by
    rw [M.node_def, M.node_def, M.node_def, M.nodeParam_def, M.nodeParam_def, M.nodeParam_def,
      Fin.val_castSucc, Fin.val_castSucc, M.val_intNodeIdx, Fin.val_succ, Fin.val_succ]
    push_cast
    module
  have hmid_in (i : Fin M.N) :
      M.node (M.intNodeIdx i) ∈ segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) := by
    rw [segment_eq_image]; exact ⟨1 / 2, by norm_num, hmid_comb i⟩
  have h_aff_edge (i : Fin M.N) : ∀ {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
      {hmesh : IsConformingSimplicialMesh U mesh}
      {Γ_D : Finset (MeshSimplex[2] × Fin 3)}
      (w : FiniteElement.zeroOnFacetsScalarSubmodule hmesh.toConformingMesh 1 Γ_D)
      {b : MeshSimplex[2] × Fin 3} (hb : b ∈ mortarIntFacets U mesh M.gamma),
      FiniteElement.simplexFace b.1 b.2 =
        segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) →
      (1 / 2 : ℝ) * w.1 (M.node i.castSucc.castSucc) +
        (1 / 2 : ℝ) * w.1 (M.node i.succ.succ) = w.1 (M.node (M.intNodeIdx i)) := by
    intro U mesh hmesh Γ_D w b hb hface
    have hT : b.1 ∈ mesh :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1
    let q := FiniteElement.localPolyRep hT w.1.toSubmoduleLM
    have heq : Set.EqOn (w.1 : Euc[2] → ℝ) (q : Euc[2] → ℝ) b.1.closedInterior :=
      FiniteElement.eqOn_localPolyRep hT w.1.toSubmoduleLM
    have hface_sub : segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ) ⊆
        b.1.closedInterior := by
      rw [← hface]; exact inter_subset_left
    have hq := polyFunSubmodule_one_lineMap q (M.node i.castSucc.castSucc) (M.node i.succ.succ)
      (1 / 2)
    rw [hmid_comb i, ← heq (hface_sub (hmid_in i)), ← heq (hface_sub (left_mem_segment _ _ _)),
      ← heq (hface_sub (right_mem_segment _ _ _))] at hq
    linarith
  have hjump_prod (i : Fin M.N) {hbar : ℝ} (hhbar : 0 < hbar) :
      let p_i := M.node i.castSucc.castSucc + ((1 / 2) * M.h) • M.t_Γ
      let x_i := p_i + (mortarBandCapSign M i * hbar) • M.n_Γ
      (mortarBandCapInterp M u_h i hhbar x_i - mortarBandCapInterp M u_h i hhbar p_i) *
        (mortarBandCapInterp M v_h i hhbar x_i - mortarBandCapInterp M v_h i hhbar p_i) =
        u_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i) := by
    intro p_i x_i
    have hmid_pt : p_i = M.node (M.intNodeIdx i) := by
      dsimp only [p_i]
      rw [M.node_def, M.node_def, M.nodeParam_def, M.nodeParam_def, Fin.val_castSucc,
        Fin.val_castSucc, M.val_intNodeIdx]
      push_cast
      module
    have hp_comb : p_i =
        AffineMap.lineMap ((mortarBandCap M i hhbar).points 0)
          ((mortarBandCap M i hhbar).points 1) (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply_module, mortarBandCap_points_zero, mortarBandCap_points_one,
        hmid_pt, ← hmid_comb i]
    have hx_pt : x_i = (mortarBandCap M i hhbar).points 2 := by
      dsimp only [x_i]; rw [mortarBandCap_points_two, hmid_pt]
    have hstep (w_h : BrokenMortarP1Space M) :
        mortarBandCapInterp M w_h i hhbar x_i - mortarBandCapInterp M w_h i hhbar p_i =
          if mortarBandCapSign M i = -1 then w_h.jumpAtNode (M.intNodeIdx i)
          else -w_h.jumpAtNode (M.intNodeIdx i) := by
      rw [hx_pt, hp_comb, (mortarBandCapInterp M w_h i hhbar).apply_lineMap,
        AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      have hverts := mortarBandCapInterp_vertices M w_h i hhbar
      rcases mortar_staggered_case_iff M i with ⟨_, ⟨b, hb, hface⟩⟩ | ⟨_, ⟨b, hb, hface⟩⟩
      · have hsign : mortarBandCapSign M i = -1 :=
          (mortarBandCapSign_eq_neg_one_iff M i).mpr ⟨b, hb, hface⟩
        obtain ⟨h0, h1, h2⟩ := hverts.1 hsign
        rw [h0, h1, h2, BrokenMortarP1Space.jumpAtNode_def]
        simp only [hsign, ↓reduceIte]
        linarith [h_aff_edge i w_h.plus hb hface]
      · by_cases hplus : ∃ b' ∈ mortarIntFacets M.Ω_plus M.mesh_plus M.gamma,
            FiniteElement.simplexFace b'.1 b'.2 =
              segment ℝ (M.node i.castSucc.castSucc) (M.node i.succ.succ)
        · obtain ⟨b', hb', hface'⟩ := hplus
          have hsign : mortarBandCapSign M i = -1 :=
            (mortarBandCapSign_eq_neg_one_iff M i).mpr ⟨b', hb', hface'⟩
          obtain ⟨h0, h1, h2⟩ := hverts.1 hsign
          rw [h0, h1, h2, BrokenMortarP1Space.jumpAtNode_def]
          simp only [hsign, ↓reduceIte]
          linarith [h_aff_edge i w_h.plus hb' hface']
        · have hsign : mortarBandCapSign M i = 1 :=
            (mortarBandCapSign_eq_one_iff M i).mpr hplus
          have hne : mortarBandCapSign M i ≠ -1 := by linarith
          obtain ⟨h0, h1, h2⟩ := hverts.2 hsign
          rw [h0, h1, h2, BrokenMortarP1Space.jumpAtNode_def]
          simp only [hne, ↓reduceIte]
          linarith [h_aff_edge i w_h.minus hb hface]
    rw [hstep u_h, hstep v_h]
    split_ifs <;> ring
  let C_tang : ℝ := ∑ i : Fin M.N, (M.h / 2) * |Dtilde| *
    (|mortarBandCapData M u_h i (M.node i.castSucc.castSucc + M.h • M.t_Γ) -
      mortarBandCapData M u_h i (M.node i.castSucc.castSucc)| / M.h) *
    (|mortarBandCapData M v_h i (M.node i.castSucc.castSucc + M.h • M.t_Γ) -
      mortarBandCapData M v_h i (M.node i.castSucc.castSucc)| / M.h)
  have hlim_tang : Filter.Tendsto (fun hbar : ℝ ↦ hbar ^ 2 * C_tang) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun hbar : ℝ ↦ hbar ^ 2 * C_tang) (𝓝 0) (𝓝 (0 ^ 2 * C_tang)) :=
      ((continuous_pow 2).mul continuous_const).continuousAt.tendsto
    rw [zero_pow two_ne_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_tang
  filter_upwards [self_mem_nhdsWithin] with hbar (hhbar : 0 < hbar)
  simp only [hhbar, ↓reduceDIte, Real.norm_eq_abs]
  have hsplit : (hbar * Dtilde) * ∑ i : Fin M.N, ∫ _x in (mortarBandCap M i hhbar).closedInterior,
        ⟪FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar),
          FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar)⟫ =
      (Dtilde * (M.h / 2) * ∑ i : Fin M.N,
        u_h.jumpAtNode (M.intNodeIdx i) * v_h.jumpAtNode (M.intNodeIdx i)) +
        ∑ i : Fin M.N, (hbar * Dtilde) * ∫ _x in (mortarBandCap M i hhbar).closedInterior,
          ⟪tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
            tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun _x : Euc[2] ↦
          ⟪FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar),
            FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar)⟫) =
        fun _x ↦
          ⟪perpGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
            perpGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫ +
          ⟪tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
            tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫ := by
      ext; exact inner_eq_inner_perpGrad_add_inner_tangGrad M.norm_n_Γ _ _
    rw [hfun, integral_add
      (integrableOn_const (hs := (FiniteElement.isCompact_closedInterior _).measure_lt_top.ne))
      (integrableOn_const (hs := (FiniteElement.isCompact_closedInterior _).measure_lt_top.ne)),
      mul_add]
    congr 1
    have hperp := bandCapTriangle_perpStiffness_eq M.norm_n_Γ M.norm_t_Γ M.inner_n_Γ_t_Γ
      (M.node i.castSucc.castSucc) M.h_pos (1 / 2) (mortarBandCapSign M i)
      (abs_mortarBandCapSign M i) hhbar Dtilde (mortarBandCapData M u_h i)
      (mortarBandCapData M v_h i)
    change (hbar * Dtilde) * ∫ _x in (mortarBandCap M i hhbar).closedInterior,
        ⟪perpGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
          perpGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫ =
      Dtilde * (M.h / 2) *
        (mortarBandCapInterp M u_h i hhbar
          (M.node i.castSucc.castSucc + ((1 / 2) * M.h) • M.t_Γ +
            (mortarBandCapSign M i * hbar) • M.n_Γ) -
         mortarBandCapInterp M u_h i hhbar
          (M.node i.castSucc.castSucc + ((1 / 2) * M.h) • M.t_Γ)) *
        (mortarBandCapInterp M v_h i hhbar
          (M.node i.castSucc.castSucc + ((1 / 2) * M.h) • M.t_Γ +
            (mortarBandCapSign M i * hbar) • M.n_Γ) -
         mortarBandCapInterp M v_h i hhbar
          (M.node i.castSucc.castSucc + ((1 / 2) * M.h) • M.t_Γ)) at hperp
    rw [hperp]
    linear_combination (Dtilde * (M.h / 2)) * hjump_prod i hhbar
  rw [hsplit, add_sub_cancel_left]
  calc |∑ i : Fin M.N, (hbar * Dtilde) * ∫ _x in (mortarBandCap M i hhbar).closedInterior,
          ⟪tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
            tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫|
      ≤ ∑ i : Fin M.N, |(hbar * Dtilde) * ∫ _x in (mortarBandCap M i hhbar).closedInterior,
          ⟪tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M u_h i hhbar)),
            tangGrad M.n_Γ (FiniteElement.affineGrad (mortarBandCapInterp M v_h i hhbar))⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin M.N, hbar ^ 2 * (M.h / 2) * |Dtilde| *
          (|mortarBandCapData M u_h i (M.node i.castSucc.castSucc + M.h • M.t_Γ) -
            mortarBandCapData M u_h i (M.node i.castSucc.castSucc)| / M.h) *
          (|mortarBandCapData M v_h i (M.node i.castSucc.castSucc + M.h • M.t_Γ) -
            mortarBandCapData M v_h i (M.node i.castSucc.castSucc)| / M.h) :=
        Finset.sum_le_sum fun i _ ↦ by
          dsimp only [mortarBandCapInterp, mortarBandCap]
          exact abs_bandCapTriangle_tangStiffness_le M.norm_n_Γ M.norm_t_Γ M.inner_n_Γ_t_Γ
            (M.node i.castSucc.castSucc) M.h_pos (1 / 2) (mortarBandCapSign M i)
            (abs_mortarBandCapSign M i) hhbar Dtilde (mortarBandCapData M u_h i)
            (mortarBandCapData M v_h i)
    _ = hbar ^ 2 * C_tang := by
        dsimp only [C_tang]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring

end MortarSchemeAndCapLimit

/-! ### 2. Babuška Penalization and Composite Trapezoidal Quadrature (`rem:quadrature`) -/

section BabuskaQuadratureRemark

/-- Babuška's non-consistent integral-penalization bilinear form:
`∫_{Ω⁻} ⟪∇u_h^-, ∇v_h^-⟫ + ∫_{Ω⁺} ⟪∇u_h^+, ∇v_h^+⟫ + D̃ ∫_0^L [u_h](s) [v_h](s) ds`. -/
def babuskaPenalizationForm (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (u_h v_h : BrokenMortarP1Space M) : ℝ :=
  (∫ x in M.Ω_minus, ⟪u_h.minus.1.grad x, v_h.minus.1.grad x⟫) +
  (∫ x in M.Ω_plus, ⟪u_h.plus.1.grad x, v_h.plus.1.grad x⟫) +
  Dtilde * ∫ s in (0 : ℝ)..M.L, u_h.jumpParam s * v_h.jumpParam s

theorem babuskaPenalizationForm_def (M : MortarInterfaceMesh) (Dtilde : ℝ)
    (u_h v_h : BrokenMortarP1Space M) :
    babuskaPenalizationForm M Dtilde u_h v_h =
      (∫ x in M.Ω_minus, ⟪u_h.minus.1.grad x, v_h.minus.1.grad x⟫) +
      (∫ x in M.Ω_plus, ⟪u_h.plus.1.grad x, v_h.plus.1.grad x⟫) +
      Dtilde * ∫ s in (0 : ℝ)..M.L, u_h.jumpParam s * v_h.jumpParam s := rfl

/-- Exact integration of a single affine segment `g(a + t * δ) = (1 - t) * g(a) + t * g(a + δ)`
over `[a, a + δ]`: `∫_a^{a+δ} g(s) ds = (δ / 2) * (g(a) + g(a + δ))`. -/
theorem intervalIntegral_affine_segment {g : ℝ → ℝ} {a δ : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (a + t * δ) = (1 - t) * g a + t * g (a + δ)) :
    ∫ s in a..(a + δ), g s = (δ / 2) * (g a + g (a + δ)) := by
  let L : ℝ → ℝ := fun s ↦ (1 - (s - a) / δ) * g a + ((s - a) / δ) * g (a + δ)
  by_cases hδ : δ = 0
  · subst hδ; simp
  · have heq_on : Set.EqOn g L (Set.uIcc a (a + δ)) := by
      intro s hs
      have ht : (s - a) / δ ∈ Set.Icc (0 : ℝ) 1 := by
        rcases le_or_gt 0 δ with hpos | hneg
        · rw [Set.uIcc_of_le (by linarith)] at hs
          have hpos' : 0 < δ := lt_of_le_of_ne hpos (Ne.symm hδ)
          exact ⟨div_nonneg (by linarith [hs.1]) hpos,
            (div_le_one hpos').mpr (by linarith [hs.2])⟩
        · rw [Set.uIcc_of_ge (by linarith)] at hs
          refine ⟨div_nonneg_of_nonpos (by linarith [hs.2]) hneg.le, ?_⟩
          rw [div_le_iff_of_neg hneg]; linarith [hs.1]
      have hs_eq : a + ((s - a) / δ) * δ = s := by field_simp [hδ]; ring
      calc g s = g (a + ((s - a) / δ) * δ) := by rw [hs_eq]
        _ = L s := hg _ ht
    rw [intervalIntegral.integral_congr heq_on]
    have hderiv : ∀ s ∈ Set.uIcc a (a + δ),
        HasDerivAt (fun x ↦ g a * x + ((g (a + δ) - g a) / (2 * δ)) * (x - a) ^ 2) (L s) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ g a * x) (g a) s := by
        simpa using (hasDerivAt_id s).const_mul (g a)
      have h2 : HasDerivAt (fun x : ℝ ↦ ((g (a + δ) - g a) / (2 * δ)) * (x - a) ^ 2)
          (((g (a + δ) - g a) / (2 * δ)) * (2 * (s - a))) s := by
        have hp := ((hasDerivAt_id s).sub_const a).pow 2
        simpa [Nat.cast_ofNat] using hp.const_mul ((g (a + δ) - g a) / (2 * δ))
      convert h1.add h2 using 1
      dsimp only [L]; field_simp [hδ]; ring
    have hint : IntervalIntegrable L volume a (a + δ) :=
      (by fun_prop : Continuous L).intervalIntegrable a (a + δ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hδ]; ring

/-- Composite trapezoidal quadrature exactness on continuous piecewise linear functions vanishing
at `0` and `(N + 1) * δ`: `∫_0^{(N+1)δ} g(s) ds = δ * ∑_{i=1}^N g(i * δ)`. -/
theorem intervalIntegral_eq_trapezoidal_of_piecewiseAffine {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : IsPiecewiseAffineOnPartition N δ g)
    (hg0 : g 0 = 0) (hgL : g (((N + 1 : ℕ) : ℝ) * δ) = 0) :
    ∫ s in (0 : ℝ)..(((N + 1 : ℕ) : ℝ) * δ), g s =
      δ * ∑ i : Fin N, g ((i.succ : ℝ) * δ) := by
  have hint : IntervalIntegrable g volume 0 (((N + 1 : ℕ) : ℝ) * δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
    exact hg.1
  have hsum_int : ∫ s in (0 : ℝ)..(((N + 1 : ℕ) : ℝ) * δ), g s =
      ∑ k : Fin (N + 1), ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s := by
    have hrec : ∀ m : ℕ, m ≤ N + 1 →
        ∫ s in (0 : ℝ)..((m : ℝ) * δ), g s =
          ∑ k ∈ Finset.range m, ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        have ha : IntervalIntegrable g volume 0 ((m : ℝ) * δ) :=
          hint.mono_set (Set.uIcc_subset_uIcc (by simp)
            (by rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
                exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hm) hδ.le⟩))
        have hb : IntervalIntegrable g volume ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) :=
          hint.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
                exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hm) hδ.le⟩)
            (by rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
                refine ⟨mul_nonneg (by positivity) hδ.le, ?_⟩
                have hm_le : (m : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hm
                exact mul_le_mul_of_nonneg_right hm_le hδ.le))
        simpa [Nat.cast_add, Nat.cast_one] using
          (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
    rw [hrec (N + 1) le_rfl, ← Fin.sum_univ_eq_sum_range]
  rw [hsum_int]
  have hseg_eval (k : Fin (N + 1)) :
      ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s =
        (δ / 2) * (g ((k : ℝ) * δ) + g (((k : ℝ) + 1) * δ)) := by
    have heq : ((k : ℝ) + 1) * δ = (k : ℝ) * δ + δ := by ring
    rw [heq]
    exact intervalIntegral_affine_segment fun t ht ↦ by
      rw [← heq]; exact hg.2 k t ht
  simp_rw [hseg_eval]
  have hsplit1 : ∑ k : Fin (N + 1), (δ / 2) * (g ((k : ℝ) * δ) + g (((k : ℝ) + 1) * δ)) =
      (δ / 2) * (∑ k : Fin (N + 1), g ((k : ℝ) * δ) +
        ∑ k : Fin (N + 1), g (((k : ℝ) + 1) * δ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit1, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, hg0, zero_add, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  have hlast_eq : (((N : ℝ) + 1) * δ) = (((N + 1 : ℕ) : ℝ) * δ) := by push_cast; ring
  rw [hlast_eq, hgL, add_zero]
  ring

/-- Counterexample to equality between the exact Babuška penalty integral and the composite
trapezoidal rule: for the interior tent jump `[u_h](s) = 1 - |s - h/2| / (h/2)` on `[0, h]`
(`N = 1`, `L = h`, `[u_h](h/2) = 1`, `[u_h](0) = [u_h](h) = 0`), the exact penalty integral is
`∫_0^h [u_h](s)^2 ds = h / 3`, while the composite trapezoidal rule gives `h / 2 ≠ h / 3`. -/
theorem tentJump_babuska_ne_trapezoidal {h : ℝ} (hh : 0 < h) :
    let g : ℝ → ℝ := fun s ↦ if s ≤ h / 2 then (2 / h) * s else 2 - (2 / h) * s
    IsPiecewiseAffineOnPartition 1 (h / 2) g ∧
    g 0 = 0 ∧ g ((1 : ℝ) * (h / 2)) = 1 ∧ g (((1 + 1 : ℕ) : ℝ) * (h / 2)) = 0 ∧
    (∫ s in (0 : ℝ)..h, g s ^ 2) = h / 3 ∧
    ((h / 2) * ∑ i : Fin 1, g ((i.succ : ℝ) * (h / 2)) ^ 2) = h / 2 ∧
    (∫ s in (0 : ℝ)..h, g s ^ 2) ≠ (h / 2) * ∑ i : Fin 1, g ((i.succ : ℝ) * (h / 2)) ^ 2 := by
  intro g
  have hcont : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun s hs ↦ ?_
    rw [hs]; field_simp [hh.ne']; ring
  have hpwa : IsPiecewiseAffineOnPartition 1 (h / 2) g := by
    refine ⟨hcont.continuousOn, fun k t ht ↦ ?_⟩
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.val_zero, g]
      rw [Nat.cast_zero]
      split_ifs <;> nlinarith [ht.1, ht.2]
    · dsimp only [Fin.mk_one, Fin.val_one, g]
      rw [Nat.cast_one]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · split_ifs <;> linarith
      · split_ifs <;> try nlinarith [ht.2]
        field_simp [hh.ne']; ring
  have hg0 : g 0 = 0 := by simp [g, (half_pos hh).le]
  have hg1 : g ((1 : ℝ) * (h / 2)) = 1 := by
    simp only [g, one_mul, le_refl, ↓reduceIte]; field_simp [hh.ne']
  have hg2 : g (((1 + 1 : ℕ) : ℝ) * (h / 2)) = 0 := by
    dsimp only [g]
    split_ifs with hle
    · push_cast at hle; linarith
    · push_cast; field_simp [hh.ne']; ring
  have hint_left : ∫ s in (0 : ℝ)..(h / 2), g s ^ 2 = h / 6 := by
    have heq : Set.EqOn (fun s ↦ g s ^ 2) (fun s ↦ (4 / h ^ 2) * s ^ 2)
        (Set.uIcc 0 (h / 2)) := by
      intro s hs
      rw [Set.uIcc_of_le (half_pos hh).le] at hs
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot]
      field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (h / 2),
        HasDerivAt (fun x ↦ (4 / (3 * h ^ 2)) * x ^ 3) ((4 / h ^ 2) * s ^ 2) s := by
      intro s _
      have hd := (hasDerivAt_pow 3 s).const_mul (4 / (3 * h ^ 2))
      convert hd using 1; field_simp [hh.ne']; ring
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (4 / h ^ 2) * s ^ 2) volume 0 (h / 2) :=
      (by fun_prop : Continuous fun s : ℝ ↦ (4 / h ^ 2) * s ^ 2).intervalIntegrable 0 (h / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    field_simp [hh.ne']; ring
  have hint_right : ∫ s in (h / 2)..h, g s ^ 2 = h / 6 := by
    have heq : Set.EqOn (fun s ↦ g s ^ 2)
        (fun s ↦ 4 - (8 / h) * s + (4 / h ^ 2) * s ^ 2) (Set.uIcc (h / 2) h) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · dsimp only [g]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
        field_simp [hh.ne']; ring
      · dsimp only [g]
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs_gt)]
        field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ s ∈ Set.uIcc (h / 2) h,
        HasDerivAt (fun x ↦ 4 * x - (4 / h) * x ^ 2 + (4 / (3 * h ^ 2)) * x ^ 3)
          (4 - (8 / h) * s + (4 / h ^ 2) * s ^ 2) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
        simpa using (hasDerivAt_id s).const_mul 4
      have hd2 : HasDerivAt (fun x : ℝ ↦ (4 / h) * x ^ 2) ((4 / h) * (2 * s)) s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).const_mul (4 / h)
      have hd3 : HasDerivAt (fun x : ℝ ↦ (4 / (3 * h ^ 2)) * x ^ 3)
          ((4 / (3 * h ^ 2)) * (3 * s ^ 2)) s := by
        simpa using (hasDerivAt_pow 3 s).const_mul (4 / (3 * h ^ 2))
      convert (hd1.sub hd2).add hd3 using 1; field_simp [hh.ne']; ring
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ 4 - (8 / h) * x + (4 / h ^ 2) * x ^ 2) volume (h / 2) h :=
      (by fun_prop :
        Continuous fun x : ℝ ↦ 4 - (8 / h) * x + (4 / h ^ 2) * x ^ 2).intervalIntegrable
        (h / 2) h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    field_simp [hh.ne']; ring
  have hint_tot : ∫ s in (0 : ℝ)..h, g s ^ 2 = h / 3 := by
    have hi1 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 (h / 2) :=
      (hcont.pow 2).intervalIntegrable 0 (h / 2)
    have hi2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume (h / 2) h :=
      (hcont.pow 2).intervalIntegrable (h / 2) h
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint_left, hint_right]
    ring
  have htrap : (h / 2) * ∑ i : Fin 1, g ((i.succ : ℝ) * (h / 2)) ^ 2 = h / 2 := by
    rw [Fin.sum_univ_one, Fin.val_succ, Fin.val_zero, Nat.cast_one, hg1]
    ring
  exact ⟨hpwa, hg0, hg1, hg2, hint_tot, htrap, by rw [hint_tot, htrap]; linarith⟩

end BabuskaQuadratureRemark

/-! ### 3. Mortar Interface Segment Parameterization and Facet Geometry Helpers -/

section MortarInterfaceGeometryHelpers

/-- Ordering and closed-cell inclusion for interface partition subsegments `[s_k, s_{k+1}]`. -/
theorem mortar_node_subsegment_mem_closedInterior (M : MortarInterfaceMesh) (k : Fin (M.N + 1)) :
    let hcell := (M.subsegment_subset_closedInterior_cells k).1
    M.nodeParam k.castSucc < M.nodeParam k.succ ∧
    0 ≤ M.nodeParam k.castSucc ∧ M.nodeParam k.succ ≤ M.L ∧
    (∀ s ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ),
      M.x₀ + s • M.t_Γ ∈ hcell.choose.closedInterior) := by
  intro hcell
  have hh2 : 0 < M.h / 2 := half_pos M.h_pos
  have hlt : M.nodeParam k.castSucc < M.nodeParam k.succ := by
    rw [M.nodeParam_def, M.nodeParam_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]; nlinarith
  have ha0 : 0 ≤ M.nodeParam k.castSucc := mul_nonneg (Nat.cast_nonneg _) hh2.le
  have hbL : M.nodeParam k.succ ≤ M.L := by
    rw [M.nodeParam_def, M.L_def, M.L_eq]
    have hk : (k.succ : ℝ) ≤ ((M.N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (k.succ).2
    exact mul_le_mul_of_nonneg_right hk hh2.le
  refine ⟨hlt, ha0, hbL, fun s hs ↦ hcell.choose_spec.2 ?_⟩
  rw [segment_eq_image]
  let δ := M.nodeParam k.succ - M.nodeParam k.castSucc
  have hδ : 0 < δ := sub_pos.mpr hlt
  let θ := (s - M.nodeParam k.castSucc) / δ
  refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr hs.1) hδ.le,
    (div_le_one hδ).mpr (by dsimp only [δ]; linarith [hs.2])⟩, ?_⟩
  dsimp only; rw [M.node_def, M.node_def]
  have hsc : (1 - θ) * M.nodeParam k.castSucc + θ * M.nodeParam k.succ = s := by
    dsimp only [θ, δ]; field_simp [hδ.ne']; ring
  calc (1 - θ) • (M.x₀ + M.nodeParam k.castSucc • M.t_Γ) +
        θ • (M.x₀ + M.nodeParam k.succ • M.t_Γ)
      = M.x₀ + ((1 - θ) * M.nodeParam k.castSucc + θ * M.nodeParam k.succ) • M.t_Γ := by module
    _ = M.x₀ + s • M.t_Γ := by rw [hsc]

/-- Partition covering `Icc 0 M.L = ⋃ k, Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ)`. -/
theorem mortar_iUnion_node_subsegments (M : MortarInterfaceMesh) :
    Set.Icc 0 M.L =
      ⋃ k : Fin (M.N + 1), Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) := by
  ext s; constructor
  · rintro ⟨hs0, hsL⟩
    have hh2 : 0 < M.h / 2 := half_pos M.h_pos
    by_cases htop : s = M.L
    · subst htop; refine mem_iUnion.mpr ⟨Fin.last M.N, ?_⟩
      obtain ⟨hlt, _, _, _⟩ := mortar_node_subsegment_mem_closedInterior M (Fin.last M.N)
      have hb_eq : M.nodeParam (Fin.last M.N).succ = M.L := by
        rw [M.nodeParam_def, Fin.val_succ, Fin.val_last, M.L_def, M.L_eq]
      rw [hb_eq] at hlt ⊢; exact ⟨hlt.le, le_rfl⟩
    · have hs_lt : s < M.L := lt_of_le_of_ne hsL htop
      let q := Nat.floor (s / (M.h / 2))
      have hq_lt : q < M.N + 1 := by
        rw [Nat.floor_lt (div_nonneg hs0 hh2.le), div_lt_iff₀ hh2, ← M.L_eq, ← M.L_def]; exact hs_lt
      refine mem_iUnion.mpr ⟨⟨q, hq_lt⟩, ?_⟩
      rw [M.nodeParam_def, M.nodeParam_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one]
      exact ⟨(le_div_iff₀ hh2).mp (Nat.floor_le (div_nonneg hs0 hh2.le)),
        (div_le_iff₀ hh2).mp (Nat.lt_floor_add_one _).le⟩
  · intro hs; rcases mem_iUnion.mp hs with ⟨k, hk⟩
    obtain ⟨_, ha0, hbL, _⟩ := mortar_node_subsegment_mem_closedInterior M k
    exact ⟨ha0.trans hk.1, hk.2.trans hbL⟩

/-- Arc-length conversion between `μHE[1]` over `[x₀ + a t_Γ, x₀ + b t_Γ]` and `∫ s in a..b`. -/
theorem setIntegral_segment_hausdorff_eq_intervalIntegral (M : MortarInterfaceMesh)
    {a b : ℝ} (hab : a ≤ b) {ψ : Euc[2] → ℝ} :
    ∫ x in (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) '' Set.Icc a b, ψ x ∂μHE[2 - 1] =
      ∫ s in a..b, ψ (M.x₀ + s • M.t_Γ) := by
  let ι_seg : ℝ → Euc[2] := fun s ↦ M.x₀ + s • M.t_Γ
  have hiso : Isometry ι_seg := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq,
      show ι_seg s₁ - ι_seg s₂ = (s₁ - s₂) • M.t_Γ by dsimp [ι_seg]; module,
      norm_smul, M.norm_t_Γ, mul_one, Real.norm_eq_abs]
  have hrange : Set.range ι_seg = {x : Euc[2] | ⟪x - M.x₀, M.n_Γ⟫ = 0} := by
    ext x; constructor
    · rintro ⟨s, rfl⟩
      dsimp only [ι_seg]
      change ⟪(M.x₀ + s • M.t_Γ) - M.x₀, M.n_Γ⟫ = 0
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm M.n_Γ M.t_Γ,
        M.inner_n_Γ_t_Γ, mul_zero]
    · intro hx
      change ⟪x - M.x₀, M.n_Γ⟫ = 0 at hx
      refine ⟨⟪x - M.x₀, M.t_Γ⟫, ?_⟩
      have hdecomp := eq_inner_smul_add_inner_smul_of_orthonormal M.norm_n_Γ M.norm_t_Γ
        M.inner_n_Γ_t_Γ (x - M.x₀)
      rw [hx, zero_smul, zero_add] at hdecomp
      dsimp only [ι_seg]; rw [← hdecomp, add_sub_cancel]
  have hme : MeasurableEmbedding ι_seg := hiso.isEmbedding.measurableEmbedding <| by
    rw [hrange]
    exact (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const).measurableSet
  have hmap : (volume.restrict (Set.Icc a b)).map ι_seg =
      (μHE[1]).restrict (ι_seg '' Set.Icc a b) := by
    have h1 : (volume : Measure ℝ) = μHE[1] := by
      rw [← Module.finrank_self ℝ, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hrm := hme.restrict_map (μHE[1]) (ι_seg '' Set.Icc a b)
    rw [preimage_image_eq _ hiso.injective] at hrm
    rw [h1, ← hrm, hiso.map_euclideanHausdorffMeasure,
      Measure.restrict_restrict (isCompact_Icc.image hiso.continuous).isClosed.measurableSet,
      inter_eq_self_of_subset_left (image_subset_range ι_seg (Set.Icc a b))]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  symm
  change ∫ s in Set.Icc a b, ψ (ι_seg s) = ∫ x in ι_seg '' Set.Icc a b, ψ x ∂μHE[1]
  rw [← hmap, hme.integral_map]

/-- Characterization of the node segment `segment ℝ (M.node a) (M.node c)` as an arc-length
image of `Set.Icc (M.nodeParam a) (M.nodeParam c)`. -/
theorem node_segment_eq_image_Icc (M : MortarInterfaceMesh) {a c : Fin (M.N + 2)}
    (hac : a ≤ c) :
    segment ℝ (M.node a) (M.node c) =
      (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) '' Set.Icc (M.nodeParam a) (M.nodeParam c) := by
  have hh2 : 0 < M.h / 2 := half_pos M.h_pos
  have hle : M.nodeParam a ≤ M.nodeParam c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hac) hh2.le
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, Set.Icc_self, image_singleton]
    have hna : M.node a = M.node c := by rw [M.node_def, M.node_def, heq]
    rw [hna, segment_same, M.node_def]
  · rw [segment_eq_image]
    ext x; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨θ, hθ, hx⟩ ↦ ⟨(1 - θ) * M.nodeParam a + θ * M.nodeParam c,
      ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩, ?_⟩,
      fun ⟨s, hs, hx⟩ ↦ ⟨(s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩⟩
    · rw [← hx, M.node_def, M.node_def]; module
    · rw [← hx, M.node_def, M.node_def]
      have hsc : (1 - (s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * M.nodeParam a +
          ((s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * M.nodeParam c = s := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      calc (1 - (s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) •
              (M.x₀ + M.nodeParam a • M.t_Γ) +
            ((s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) •
              (M.x₀ + M.nodeParam c • M.t_Γ)
          = M.x₀ + ((1 - (s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * M.nodeParam a +
              ((s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * M.nodeParam c) • M.t_Γ := by
            module
        _ = M.x₀ + s • M.t_Γ := by rw [hsc]

/-- Outward normal of any interface facet `b` on subdomain `U` (`Ω⁻` gives `+n_Γ`, `Ω⁺` gives
`-n_Γ`). -/
theorem simplexOutwardNormal_mortarIntFacet {M : MortarInterfaceMesh} {U : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} (hmesh : IsConformingSimplicialMesh U mesh) {sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1)
    (hU_side : ∀ z ∈ U, sign * ⟪z - M.x₀, M.n_Γ⟫ < 0)
    {b : MeshSimplex[2] × Fin 3} {a c : Fin (M.N + 2)} (hb_T : b.1 ∈ mesh) (hac : a < c)
    (hface : FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c)) :
    FiniteElement.simplexOutwardNormal b.1 b.2 = sign • M.n_Γ := by
  let ν := FiniteElement.simplexOutwardNormal b.1 b.2
  have hthr (y : Euc[2]) (hy : y ∈ FiniteElement.simplexFace b.1 b.2) :
      ⟪y, ν⟫ = FiniteElement.simplexFacetThreshold b.1 b.2 := by
    have hb0 := (FiniteElement.mem_simplexFace_iff.mp hy).2
    have hmul := FiniteElement.barycentricCoord_apply_eq_norm_mul_sub b.1 b.2 y
    have hne := norm_ne_zero_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero b.1 b.2)
    rw [hb0, eq_comm, mul_eq_zero, or_iff_right hne, sub_eq_zero] at hmul
    exact hmul.symm
  have ha_in : M.node a ∈ FiniteElement.simplexFace b.1 b.2 := hface ▸ left_mem_segment ℝ _ _
  have hc_in : M.node c ∈ FiniteElement.simplexFace b.1 b.2 := hface ▸ right_mem_segment ℝ _ _
  have hdiff_orth : ⟪M.node c - M.node a, ν⟫ = 0 := by
    rw [inner_sub_left, hthr _ hc_in, hthr _ ha_in, sub_self]
  have hparam_lt : M.nodeParam a < M.nodeParam c :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hac) (half_pos M.h_pos)
  have ht_orth : ⟪ν, M.t_Γ⟫ = 0 := by
    rw [M.node_def, M.node_def,
      show (M.x₀ + M.nodeParam c • M.t_Γ) - (M.x₀ + M.nodeParam a • M.t_Γ) =
        (M.nodeParam c - M.nodeParam a) • M.t_Γ by module,
      real_inner_smul_left, mul_eq_zero, or_iff_right (sub_pos.mpr hparam_lt).ne'] at hdiff_orth
    rwa [real_inner_comm]
  have hν_decomp := eq_inner_smul_add_inner_smul_of_orthonormal M.norm_n_Γ M.norm_t_Γ
    M.inner_n_Γ_t_Γ ν
  rw [ht_orth, zero_smul, add_zero] at hν_decomp
  have hnorm_ν : |⟪ν, M.n_Γ⟫| = 1 := by
    have hn := FiniteElement.norm_simplexOutwardNormal b.1 b.2
    change ‖ν‖ = 1 at hn
    rw [hν_decomp, norm_smul, M.norm_n_Γ, mul_one, Real.norm_eq_abs] at hn
    exact hn
  let c₀ := FiniteElement.simplexIncenter b.1
  have hc₀_int : c₀ ∈ interior b.1.closedInterior := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset
      (Metric.ball_mem_nhds c₀ (FiniteElement.simplexInradius_pos b.1))
      (Metric.ball_subset_closedBall.trans
        (FiniteElement.closedBall_simplexIncenter_subset_closedInterior b.1))
  have hc₀_bary : 0 < FiniteElement.barycentricCoord b.1 b.2 c₀ := by
    rw [FiniteElement.barycentricCoord_apply_simplexIncenter]
    exact mul_pos (FiniteElement.simplexInradius_pos b.1)
      (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero b.1 b.2))
  have hc₀_lt : ⟪c₀ - M.node a, ν⟫ < 0 := by
    rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub] at hc₀_bary
    have hsub_pos := pos_of_mul_pos_right hc₀_bary (norm_nonneg _)
    rw [inner_sub_left, hthr _ ha_in]
    linarith
  have hc₀_n : sign * ⟪c₀ - M.node a, M.n_Γ⟫ < 0 := by
    have hna : ⟪M.node a - M.x₀, M.n_Γ⟫ = 0 := by
      rw [M.node_def, add_sub_cancel_left, real_inner_smul_left, real_inner_comm M.n_Γ M.t_Γ,
        M.inner_n_Γ_t_Γ, mul_zero]
    have hsplit : c₀ - M.node a = (c₀ - M.x₀) - (M.node a - M.x₀) := by abel
    rw [hsplit, inner_sub_left, hna, sub_zero]
    exact hU_side c₀ (hmesh.interior_subset hb_T hc₀_int)
  rw [hν_decomp, real_inner_smul_right] at hc₀_lt
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm_ν with h1 | hm1
  · rcases hsign with rfl | rfl
    · change ν = _; rw [hν_decomp, h1]
    · exfalso; rw [h1] at hc₀_lt; linarith
  · rcases hsign with rfl | rfl
    · exfalso; rw [hm1] at hc₀_lt; linarith
    · change ν = _; rw [hν_decomp, hm1]

/-- Global nodal `P^1` interpolant of a function vanishing on `frontier Ω_amb` vanishes on all
exterior Dirichlet facets. -/
theorem globalLagrangeP1FE_mem_zeroOnExtFacets {U Ω_amb : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {Γ : Set Euc[2]} (hmesh : IsConformingSimplicialMesh U mesh)
    (hfront : ∀ b ∈ mortarExtFacets U mesh Γ, FiniteElement.simplexFace b.1 b.2 ⊆ frontier Ω_amb)
    {g : Euc[2] → ℝ} (hg : ∀ x ∈ frontier Ω_amb, g x = 0) :
    globalLagrangeP1FE hmesh g ∈
      FiniteElement.zeroOnFacetsScalarSubmodule hmesh.toConformingMesh 1
        (mortarExtFacets U mesh Γ) := fun b hb x hx ↦ by
  have hT : b.1 ∈ mesh :=
    (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarExtFacets_iff.mp hb).1).1
  obtain ⟨hxT, hbi⟩ := FiniteElement.mem_simplexFace_iff.mp hx
  rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh g hT hxT]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j = b.2
  · subst hji; rw [hbi, zero_mul]
  · have hv_face : b.1.points j ∈ FiniteElement.simplexFace b.1 b.2 :=
      FiniteElement.mem_simplexFace_iff.mpr ⟨b.1.point_mem_closedInterior j, by
        rw [FiniteElement.barycentricCoord_apply_vertex]
        split_ifs with h
        · exact absurd h.symm hji
        · rfl⟩
    rw [hg (b.1.points j) (hfront b hb hv_face), mul_zero]

/-- Both endpoints `M.node a` and `M.node c` of a nondegenerate interface facet
`simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c)` (`a < c`) are vertices of `b.1`. -/
theorem endpoints_mem_range_points_of_intFacet_edge {M : MortarInterfaceMesh}
    {b : MeshSimplex[2] × Fin 3} {a c : Fin (M.N + 2)} (hac : a < c)
    (hface : FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c)) :
    (∃ j : Fin 3, b.1.points j = M.node a) ∧ ∃ j : Fin 3, b.1.points j = M.node c := by
  rcases b with ⟨T, k⟩
  dsimp only at hface ⊢
  let j₁ : Fin 3 := k + 1
  let j₂ : Fin 3 := k + 2
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hj1 : j₁ ≠ k := by
    rcases hk_cases with rfl | rfl | rfl <;> decide
  have hj2 : j₂ ≠ k := by
    rcases hk_cases with rfl | rfl | rfl <;> decide
  have hface_seg : FiniteElement.simplexFace T k =
      segment ℝ (T.points j₁) (T.points j₂) := by
    ext y; constructor
    · intro hy
      obtain ⟨hyT, hy0⟩ := FiniteElement.mem_simplexFace_iff.mp hy
      have hnn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T y).mp hyT
      have hsum := FiniteElement.sum_barycentricCoord T y
      have hcomb := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self y
      have heq : Finset.univ.affineCombination ℝ T.points
          (fun i ↦ FiniteElement.barycentricCoord T i y) = y := by
        simpa [FiniteElement.simplexAffineBasis_def, FiniteElement.barycentricCoord_def] using hcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at heq
      have h12 : FiniteElement.barycentricCoord T j₁ y +
          FiniteElement.barycentricCoord T j₂ y = 1 := by
        rw [Fin.sum_univ_three] at hsum
        rcases hk_cases with rfl | rfl | rfl <;>
          simp only [j₁, j₂, Fin.reduceAdd] at hy0 hsum ⊢ <;> linarith
      rw [segment_eq_image]
      refine ⟨FiniteElement.barycentricCoord T j₂ y, ⟨hnn j₂, by linarith [hnn j₁]⟩, ?_⟩
      dsimp only
      have hy_lin : (1 - FiniteElement.barycentricCoord T j₂ y) • T.points j₁ +
          FiniteElement.barycentricCoord T j₂ y • T.points j₂ = y := by
        rw [show 1 - FiniteElement.barycentricCoord T j₂ y =
          FiniteElement.barycentricCoord T j₁ y by linarith]
        conv_rhs => rw [← heq, Fin.sum_univ_three]
        rcases hk_cases with rfl | rfl | rfl
        · simp only [j₁, j₂, hy0, zero_smul, zero_add]
        · simp only [j₁, j₂, Fin.reduceAdd, hy0, zero_smul, add_zero]; rw [add_comm]
        · simp only [j₁, j₂, Fin.reduceAdd, hy0, zero_smul, add_zero]
      exact hy_lin
    · intro hy
      have hconv : Convex ℝ (FiniteElement.simplexFace T k) := by
        rw [hface]; exact convex_segment _ _
      have hv_mem : ∀ j : Fin 3, j ≠ k → T.points j ∈ FiniteElement.simplexFace T k :=
        fun j hj ↦ FiniteElement.mem_simplexFace_iff.mpr ⟨T.point_mem_closedInterior j, by
          rw [FiniteElement.barycentricCoord_apply_vertex]; simp [hj.symm]⟩
      exact hconv.segment_subset (hv_mem j₁ hj1) (hv_mem j₂ hj2) hy
  have hseg_eq : segment ℝ (T.points j₁) (T.points j₂) = segment ℝ (M.node a) (M.node c) :=
    hface_seg.symm.trans hface
  let φ : Euc[2] → ℝ := fun x ↦ ⟪x - M.x₀, M.t_Γ⟫
  have hφ_node (i : Fin (M.N + 2)) : φ (M.node i) = M.nodeParam i := by
    dsimp only [φ]; rw [M.node_def, add_sub_cancel_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, M.norm_t_Γ, one_pow, mul_one]
  have hφ_in_Icc (x : Euc[2]) (hx : x ∈ segment ℝ (M.node a) (M.node c)) :
      φ x ∈ Set.Icc (M.nodeParam a) (M.nodeParam c) ∧
        x = M.x₀ + φ x • M.t_Γ := by
    rw [node_segment_eq_image_Icc M hac.le] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hφs : φ (M.x₀ + s • M.t_Γ) = s := by
      dsimp only [φ]; rw [add_sub_cancel_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, M.norm_t_Γ, one_pow, mul_one]
    rw [hφs]; exact ⟨hs, rfl⟩
  have h1_seg : T.points j₁ ∈ segment ℝ (M.node a) (M.node c) :=
    hseg_eq ▸ left_mem_segment ℝ _ _
  have h2_seg : T.points j₂ ∈ segment ℝ (M.node a) (M.node c) :=
    hseg_eq ▸ right_mem_segment ℝ _ _
  obtain ⟨hφ1_Icc, hx1_eq⟩ := hφ_in_Icc _ h1_seg
  obtain ⟨hφ2_Icc, hx2_eq⟩ := hφ_in_Icc _ h2_seg
  have hmem_Icc_of_seg (x : Euc[2]) (hx : x ∈ segment ℝ (T.points j₁) (T.points j₂)) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, φ x = (1 - t) * φ (T.points j₁) + t * φ (T.points j₂) := by
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    dsimp only [φ]
    have hcomb : ((1 - t) • T.points j₁ + t • T.points j₂) - M.x₀ =
        (1 - t) • (T.points j₁ - M.x₀) + t • (T.points j₂ - M.x₀) := by module
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨ta, hta, hφa⟩ := hmem_Icc_of_seg (M.node a) (hseg_eq.symm ▸ left_mem_segment ℝ _ _)
  obtain ⟨tc, htc, hφc⟩ := hmem_Icc_of_seg (M.node c) (hseg_eq.symm ▸ right_mem_segment ℝ _ _)
  rw [hφ_node a] at hφa
  rw [hφ_node c] at hφc
  set s₁ := φ (T.points j₁)
  set s₂ := φ (T.points j₂)
  rcases le_total s₁ s₂ with h12 | h21
  · have ha_s1 : M.nodeParam a = s₁ := by nlinarith [hta.1, hta.2, hφ1_Icc.1, hφ2_Icc.1]
    have hc_s2 : M.nodeParam c = s₂ := by nlinarith [htc.1, htc.2, hφ1_Icc.2, hφ2_Icc.2]
    exact ⟨⟨j₁, by rw [hx1_eq, ← ha_s1, M.node_def]⟩, ⟨j₂, by rw [hx2_eq, ← hc_s2, M.node_def]⟩⟩
  · have ha_s2 : M.nodeParam a = s₂ := by nlinarith [hta.1, hta.2, hφ1_Icc.1, hφ2_Icc.1]
    have hc_s1 : M.nodeParam c = s₁ := by nlinarith [htc.1, htc.2, hφ1_Icc.2, hφ2_Icc.2]
    exact ⟨⟨j₂, by rw [hx2_eq, ← ha_s2, M.node_def]⟩, ⟨j₁, by rw [hx1_eq, ← hc_s1, M.node_def]⟩⟩

/-- On any interface facet `simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c)`,
`globalLagrangeP1FE hmesh g` agrees with linear interpolation between `g (M.node a)` and
`g (M.node c)`. -/
theorem globalLagrangeP1FE_on_intFacet_edge {M : MortarInterfaceMesh} {U : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} (hmesh : IsConformingSimplicialMesh U mesh)
    {b : MeshSimplex[2] × Fin 3} (hb_T : b.1 ∈ mesh) {a c : Fin (M.N + 2)} (hac : a < c)
    (hface : FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c))
    (g : Euc[2] → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (M.nodeParam a) (M.nodeParam c)) :
    let sa := M.nodeParam a
    let sc := M.nodeParam c
    let θ := (s - sa) / (sc - sa)
    globalLagrangeP1FE hmesh g (M.x₀ + s • M.t_Γ) =
      (1 - θ) * g (M.node a) + θ * g (M.node c) := by
  intro sa sc θ
  have hparam_lt : sa < sc := mul_lt_mul_of_pos_right (by exact_mod_cast hac) (half_pos M.h_pos)
  have hface_sub : FiniteElement.simplexFace b.1 b.2 ⊆ b.1.closedInterior := inter_subset_left
  have ha_mem : M.node a ∈ b.1.closedInterior := hface_sub (hface ▸ left_mem_segment ℝ _ _)
  have hc_mem : M.node c ∈ b.1.closedInterior := hface_sub (hface ▸ right_mem_segment ℝ _ _)
  have hpt_comb : M.x₀ + s • M.t_Γ = (1 - θ) • M.node a + θ • M.node c := by
    have hsc : (1 - θ) * sa + θ * sc = s := by
      dsimp only [θ]; field_simp [(sub_pos.mpr hparam_lt).ne']; ring
    rw [M.node_def, M.node_def]
    calc M.x₀ + s • M.t_Γ = M.x₀ + ((1 - θ) * sa + θ * sc) • M.t_Γ := by rw [hsc]
      _ = (1 - θ) • (M.x₀ + sa • M.t_Γ) + θ • (M.x₀ + sc • M.t_Γ) := by module
  have hx_mem : M.x₀ + s • M.t_Γ ∈ b.1.closedInterior := by
    refine hface_sub (hface ▸ ?_)
    rw [node_segment_eq_image_Icc M hac.le]
    exact ⟨s, hs, rfl⟩
  let q := localLagrangeP1 b.1 g
  have hq_pt (y : Euc[2]) (hy : y ∈ b.1.closedInterior) :
      globalLagrangeP1FE hmesh g y = q y := by
    rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh g hb_T hy, localLagrangeP1_apply]
  have hq_aff : q ((1 - θ) • M.node a + θ • M.node c) =
      (1 - θ) * q (M.node a) + θ * q (M.node c) := by
    have hl : (1 - θ) • M.node a + θ • M.node c = AffineMap.lineMap (M.node a) (M.node c) θ :=
      (AffineMap.lineMap_apply_module (M.node a) (M.node c) θ).symm
    rw [hl, q.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
  obtain ⟨⟨ja, hja⟩, ⟨jc, hjc⟩⟩ := endpoints_mem_range_points_of_intFacet_edge hac hface
  have ha_eq : q (M.node a) = g (M.node a) := by
    rw [← hq_pt _ ha_mem, ← hja, globalLagrangeP1FE_vertex hmesh g hb_T ja]
  have hc_eq : q (M.node c) = g (M.node c) := by
    rw [← hq_pt _ hc_mem, ← hjc, globalLagrangeP1FE_vertex hmesh g hb_T jc]
  rw [hq_pt _ hx_mem, hpt_comb, hq_aff, ha_eq, hc_eq]

end MortarInterfaceGeometryHelpers

end Papers.arxiv_2411_17564

end

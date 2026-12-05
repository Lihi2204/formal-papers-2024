module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_03964.FluxContinuity

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Finite Element Diffusion Coercivity and Divergence-Free Convection Skew-Symmetry

This module formalizes the bilinear-form estimates (`\label{eq:est1}`) in the proof of Theorem 1
of Section 5 (`\label{sec:analysis}`) of Knobloch, Kuzmin, and Jha (`arXiv:2401.03964v1`):

1. **Interior finite element functions `v_h ∈ V_{0h}` (`intFE`)**:
   extension of nodal vectors `v : Fin M → ℝ` by `v_h = ∑_{i=1}^{M_h} v_i φ_i`, vanishing on
   `frontier Ω` and belonging to `zeroOnFacetsScalarSubmodule`.
2. **Diffusion stiffness coercivity (`sum_diffMat_quad_eq`, `exists_diffMat_coercive`)**:
   `∑_{i,j=1}^{M_h} v_i a_{ij}^D v_j = ε ∫_Ω |∇_h v_h|^2 dx ≥ C_1 ‖v‖^2` for `ε > 0`.
3. **Divergence-free convection vanishing (`sum_convMat_quad_eq_zero`)**:
   `∑_{i,j=1}^{M_h} v_i a_{ij}^C v_j = 0` for `C^1` divergence-free velocity fields `∇ ⋅ v = 0`
   via cellwise Gauss divergence and interior-facet flux cancellation.

## Main declarations

* `Papers.arxiv_2401_03964.P1LagrangeMesh.intFE`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.intFE_apply`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.intFE_node`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.intFE_zero_frontier`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.toConformingScalarFE_intFE_mem_zeroOnFacets`:
  interior `P₁` finite element functions `v_h ∈ V_{0h}`.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.sum_diffMat_quad_eq`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.exists_diffMat_coercive`:
  identity and coercivity (`\label{eq:est1}`) for the interior diffusion matrix.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.sum_convMat_quad_eq_zero`:
  vanishing of the interior convective quadratic form for `∇ ⋅ v = 0`.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Section 5 (`\label{sec:analysis}`), Theorem 1 proof (`\label{eq:est1}`, lines 773–791).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_03964

open Bornology Filter Function MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-! ### Coercivity and Divergence-Free Convection (`\label{eq:est1}`) -/

/-- Finite element test function `v_h = ∑_{i=1}^{M_h} v_i φ_i ∈ V_{0h}` associated to interior
nodal coefficients `v : Fin M → ℝ`. -/
def intFE (m : P1LagrangeMesh hmesh N M) (v : Fin M → ℝ) :
    FiniteElement.lagrangeSimplexSubmodule Ω mesh 1 :=
  ∑ i : Fin M, v i • m.basis (m.intIdx i)

theorem intFE_apply (m : P1LagrangeMesh hmesh N M) (v : Fin M → ℝ) (x : Euc[d]) :
    (m.intFE v : Euc[d] → ℝ) x = ∑ i : Fin M, v i * (m.basis (m.intIdx i) : Euc[d] → ℝ) x := by
  simp [intFE, Finset.sum_apply, smul_eq_mul]

@[simp, grind =]
theorem intFE_node (m : P1LagrangeMesh hmesh N M) (v : Fin M → ℝ) (i : Fin M) :
    (m.intFE v : Euc[d] → ℝ) (m.node (m.intIdx i)) = v i := by
  rw [intFE_apply]
  have hterm : ∀ j : Fin M,
      v j * (m.basis (m.intIdx j) : Euc[d] → ℝ) (m.node (m.intIdx i)) =
        if j = i then v i else 0 := by
    intro j
    rw [m.basis_node (m.intIdx i) (m.intIdx j)]
    have heq : m.intIdx i = m.intIdx j ↔ j = i := by
      simp only [intIdx, Fin.ext_iff, eq_comm]
    by_cases hji : j = i
    · have hij : m.intIdx i = m.intIdx j := heq.mpr hji
      simp [hji, hij]
    · have hij : m.intIdx i ≠ m.intIdx j := fun h ↦ hji (heq.mp h)
      simp [hji, hij]
  simp_rw [hterm]
  simp

theorem intFE_zero_frontier (m : P1LagrangeMesh hmesh N M) (v : Fin M → ℝ) {x : Euc[d]}
    (hx : x ∈ frontier Ω) :
    (m.intFE v : Euc[d] → ℝ) x = 0 := by
  rw [intFE_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    mul_eq_zero_of_right _ (m.basis_interior_zero_frontier i x hx)

theorem toConformingScalarFE_intFE_mem_zeroOnFacets (m : P1LagrangeMesh hmesh N M)
    (v : Fin M → ℝ) :
    FiniteElement.toConformingScalarFE hmesh (m.intFE v) ∈
      FiniteElement.zeroOnFacetsScalarSubmodule hmesh 1
        (FiniteElement.boundaryMeshFacets Ω mesh) := by
  refine FiniteElement.mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff.mpr fun x hx ↦ ?_
  rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh (m.intFE v)
    (frontier_subset_closure hx)]
  exact m.intFE_zero_frontier v hx

private lemma integrableOn_finsetSum_ex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact ha_int.add hI_int

private lemma setIntegral_finsetSum_ex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ I, f i x ∂μ) = ∑ i ∈ I, ∫ x in s, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        integrableOn_finsetSum_ex I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hI_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma toConformingScalarFE_grad_eq_piecewiseGrad
    (q : FiniteElement.lagrangeSimplexSubmodule Ω mesh 1) (x : Euc[d]) :
    (FiniteElement.toConformingScalarFE hmesh q).grad x = FiniteElement.piecewiseGrad q x := by
  change FiniteElement.piecewiseGrad
    (FiniteElement.ConformingFE.toSubmoduleLM (FiniteElement.toConformingScalarFE hmesh q)) x =
    FiniteElement.piecewiseGrad q x
  by_cases hmem : x ∈ ⋃ T ∈ mesh, interior T.closedInterior
  · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hmem
    rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT,
      hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT]
    have hrep : FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM (FiniteElement.toConformingScalarFE hmesh q)) =
        FiniteElement.localPolyRep hT q := by
      refine FiniteElement.localPolyRep_eq_of_eqOn hT fun y hy ↦ ?_
      exact (FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh q
        (hmesh.closedInterior_subset_closure hT hy)).trans
        (FiniteElement.eqOn_localPolyRep hT q hy)
    rw [hrep]
  · rw [FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem,
      FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem]

/-- Diffusion bilinear form identity (`\label{eq:est1}`):
`∑_{i,j=1}^{M_h} v_i a_{ij}^D v_j = ε ∫_Ω |∇_h v_h|^2 dx`. -/
theorem sum_diffMat_quad_eq (m : P1LagrangeMesh hmesh N M) (eps : ℝ) (v : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, v i * m.diffMat eps (m.intIdx i) (m.intIdx j) * v j =
      eps * FiniteElement.pressureGradNormSq hmesh 1
        (FiniteElement.toConformingScalarFE hmesh (m.intFE v)) := by
  rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def]
  have hgrad : ∀ x : Euc[d],
      (FiniteElement.toConformingScalarFE hmesh (m.intFE v)).grad x =
        ∑ i : Fin M, v i • FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x := by
    intro x
    rw [toConformingScalarFE_grad_eq_piecewiseGrad, intFE, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply]
  have hpt : (fun x ↦ inner ℝ
      ((FiniteElement.toConformingScalarFE hmesh (m.intFE v)).grad x)
      ((FiniteElement.toConformingScalarFE hmesh (m.intFE v)).grad x)) =
      fun x ↦ ∑ i : Fin M, ∑ j : Fin M,
        v i * inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
          (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x) * v j := by
    ext x
    rw [hgrad x, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  rw [hpt]
  have hint : ∀ i j : Fin M, IntegrableOn (fun x ↦
      v i * inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
        (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x) * v j) Ω volume := by
    intro i j
    have h0 : IntegrableOn (fun x ↦
        inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
          (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x)) Ω volume := by
      have h1 := FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx i))
      have h2 := FiniteElement.memLp_piecewiseGrad hmesh (m.basis (m.intIdx j))
      have hprod : (fun x ↦ inner ℝ (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x)
          (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x)) =
          fun x ↦ ∑ c : Fin d,
            (FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x).ofLp c *
              (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x).ofLp c := by
        ext x; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      rw [hprod]
      exact integrableOn_finsetSum_ex Finset.univ fun c _ ↦
        FiniteElement.integrableOn_mul_of_memLp
          ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' h1)
          ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' h2)
    exact (h0.const_mul (v i)).mul_const (v j)
  rw [setIntegral_finsetSum_ex Finset.univ fun i _ ↦
      integrableOn_finsetSum_ex Finset.univ fun j _ ↦ hint i j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_finsetSum_ex Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]
  simp only [diffMat, Matrix.of_apply]
  ring

/-- Coercivity of the interior diffusion stiffness matrix `A^D` (`\label{eq:est1}`) for `ε > 0`.
-/
theorem exists_diffMat_coercive (m : P1LagrangeMesh hmesh N M) {eps : ℝ} (heps : 0 < eps) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ v : EuclideanSpace ℝ (Fin M),
      C₁ * ‖v‖ ^ 2 ≤
        ∑ i : Fin M, ∑ j : Fin M,
          v.ofLp i * m.diffMat eps (m.intIdx i) (m.intIdx j) * v.ofLp j := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim _ _
    simp [hv0]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    let S : Set (EuclideanSpace ℝ (Fin M)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hM_pos⟩ 1, by simp [S]⟩
    let φ : EuclideanSpace ℝ (Fin M) → ℝ := fun v ↦
      FiniteElement.pressureGradNormSq hmesh 1
        (FiniteElement.toConformingScalarFE hmesh (m.intFE v.ofLp))
    have hφ_quad : ∀ v : EuclideanSpace ℝ (Fin M),
        φ v = ∑ i : Fin M, ∑ j : Fin M,
          v.ofLp i * m.diffMat 1 (m.intIdx i) (m.intIdx j) * v.ofLp j := by
      intro v
      have h := m.sum_diffMat_quad_eq 1 v.ofLp
      simpa [φ] using h.symm
    have hφ_cont : Continuous φ := by
      have heq : φ = fun v : EuclideanSpace ℝ (Fin M) ↦
          ∑ i : Fin M, ∑ j : Fin M,
            v.ofLp i * m.diffMat 1 (m.intIdx i) (m.intIdx j) * v.ofLp j := funext hφ_quad
      rw [heq]
      have hcoord : ∀ i : Fin M, Continuous (fun v : EuclideanSpace ℝ (Fin M) ↦ v.ofLp i) :=
        fun i ↦ (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin M ↦ ℝ) i).continuous
      have hinner : ∀ (a : Fin M) (J : Finset (Fin M)),
          Continuous (fun v : EuclideanSpace ℝ (Fin M) ↦
            ∑ j ∈ J, v.ofLp a * m.diffMat 1 (m.intIdx a) (m.intIdx j) * v.ofLp j) := by
        intro a J
        induction J using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert b t hb ihJ =>
            simp_rw [Finset.sum_insert hb]
            exact (((hcoord a).mul continuous_const).mul (hcoord b)).add ihJ
      have hsum : ∀ (I : Finset (Fin M)),
          Continuous (fun v : EuclideanSpace ℝ (Fin M) ↦
            ∑ i ∈ I, ∑ j : Fin M,
              v.ofLp i * m.diffMat 1 (m.intIdx i) (m.intIdx j) * v.ofLp j) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hinner a Finset.univ).add ih
      exact hsum Finset.univ
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
    have hφ_pos : ∀ w ∈ S, 0 < φ w := by
      intro w hw
      have hnn : 0 ≤ φ w := FiniteElement.pressureGradNormSq_nonneg hmesh _
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hq0 : FiniteElement.toConformingScalarFE hmesh (m.intFE w.ofLp) = 0 :=
        (FiniteElement.pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets hmesh
          (m.toConformingScalarFE_intFE_mem_zeroOnFacets w.ofLp)).mp h0.symm
      have hw0 : w = 0 := by
        apply PiLp.ext; intro i
        have hval := congrFun (congrArg DFunLike.coe hq0) (m.node (m.intIdx i))
        rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh _
          (m.node_mem_closure (m.intIdx i)), m.intFE_node] at hval
        exact hval
      have hnorm1 : ‖w‖ = 1 := by simpa [S] using hw
      rw [hw0, norm_zero] at hnorm1
      norm_num at hnorm1
    refine ⟨eps * φ v₀, mul_pos heps (hφ_pos v₀ hv₀_mem), fun v ↦ ?_⟩
    rw [m.sum_diffMat_quad_eq eps v.ofLp]
    change eps * φ v₀ * ‖v‖ ^ 2 ≤ eps * φ v
    by_cases hv : v = 0
    · rw [hv, norm_zero, hφ_quad 0]; simp
    · have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin M) := ‖v‖⁻¹ • v
      have hw_mem : w ∈ S := by
        simp [S, w, norm_smul, inv_mul_cancel₀ hr.ne']
      have hvw : v = ‖v‖ • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hr.ne']
      have hscale : φ v = ‖v‖ ^ 2 * φ w := by
        conv_lhs => rw [hφ_quad v, hvw]
        rw [hφ_quad w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hmin_w : φ v₀ ≤ φ w := hv₀_min hw_mem
      calc eps * φ v₀ * ‖v‖ ^ 2 = eps * (‖v‖ ^ 2 * φ v₀) := by ring
        _ ≤ eps * (‖v‖ ^ 2 * φ w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_w (sq_nonneg _)) heps.le
        _ = eps * φ v := by rw [← hscale]

private lemma setIntegral_simplex_closedInterior_trace_fderiv_of_contDiffOn
    (T : MeshSimplex[d]) {Φ : Euc[d] → Euc[d]} (hΦ : ContDiffOn ℝ 1 Φ T.closedInterior) :
    ∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) =
      ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
        ⟪Φ x, FiniteElement.simplexOutwardNormal T k⟫
        ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
  have hconv : Convex ℝ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
  obtain ⟨x₀, hx₀⟩ := FiniteElement.nonempty_interior_closedInterior T
  have hud : UniqueDiffOn ℝ T.closedInterior := uniqueDiffOn_convex hconv ⟨x₀, hx₀⟩
  have hfd_cont : ContinuousOn
      (fun x ↦ LinearMap.trace ℝ Euc[d]
        (fderivWithin ℝ Φ T.closedInterior x : Euc[d] →ₗ[ℝ] Euc[d]))
      T.closedInterior :=
    ((LinearMap.trace ℝ Euc[d]).comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.comp_continuousOn
      (hΦ.continuousOn_fderivWithin hud le_rfl)
  obtain ⟨C₁, hC₁⟩ :=
    (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn hfd_cont
  obtain ⟨C₂, hC₂⟩ :=
    (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn hΦ.continuousOn
  let A : ℝ → Euc[d] → Euc[d] := fun r x ↦ x₀ + r • (x - x₀)
  have hA_cont : ∀ r : ℝ, Continuous (A r) := fun r ↦ by dsimp only [A]; fun_prop
  have hA_mem_int : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ T.closedInterior,
      A r x ∈ interior T.closedInterior := by
    intro r hr x hx
    have hcomb : (1 - r) • x₀ + r • x = A r x := by
      simp only [A, sub_smul, one_smul, smul_sub]; abel
    rw [← hcomb]
    exact hconv.combo_interior_self_mem_interior hx₀ hx
      (sub_pos.mpr hr.2) hr.1.le (sub_add_cancel 1 r)
  have hA_mem : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ T.closedInterior,
      A r x ∈ T.closedInterior := fun r hr x hx ↦ interior_subset (hA_mem_int r hr x hx)
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hA_lim : ∀ x ∈ T.closedInterior,
      Tendsto (fun r : ℝ ↦ A r x) (𝓝[<] 1) (𝓝[T.closedInterior] x) := by
    intro x hx
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem hioo fun r hr ↦ hA_mem r hr x hx⟩
    have h1 : Tendsto (fun r : ℝ ↦ x₀ + r • (x - x₀)) (𝓝 1) (𝓝 (x₀ + (1 : ℝ) • (x - x₀))) :=
      tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
    simpa [A] using h1.mono_left nhdsWithin_le_nhds
  have hstep : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      r * ∫ x in T.closedInterior,
          LinearMap.trace ℝ Euc[d]
            (fderivWithin ℝ Φ T.closedInterior (A r x) : Euc[d] →ₗ[ℝ] Euc[d]) =
        ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
          ⟪Φ (A r x), FiniteElement.simplexOutwardNormal T k⟫
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
    intro r hr
    let K : Set Euc[d] := A r '' T.closedInterior
    have hK_comp : IsCompact K := (FiniteElement.isCompact_closedInterior T).image (hA_cont r)
    obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_supp⟩ :=
      hK_comp.exists_contDiff_cutoff_eventuallyEq_one
        isOpen_interior (by rintro _ ⟨x, hx, rfl⟩; exact hA_mem_int r hr x hx)
    have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    let Φtilde : Euc[d] → Euc[d] := fun y ↦ ψ y • Φ y
    have hΦtilde_cd : ContDiff ℝ 1 Φtilde := by
      rw [contDiff_iff_contDiffAt]; intro y
      by_cases hy : y ∈ interior T.closedInterior
      · exact hψ_c1.contDiffAt.smul
          (hΦ.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset))
      · have hψ0 : ψ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (hψ_supp.2 h))
        exact (contDiffAt_const (c := (0 : Euc[d]))).congr_of_eventuallyEq
          (hψ0.mono fun z hz ↦ by simp only [Φtilde, hz, Pi.zero_apply, zero_smul])
    have hA_cd : ContDiff ℝ 1 (A r) := by dsimp only [A]; fun_prop
    let Ψ : Euc[d] → Euc[d] := fun y ↦ Φtilde (A r y)
    have hgg := FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv T
      (hΦtilde_cd.comp hA_cd)
    have hLHS : ∫ x in T.closedInterior,
          LinearMap.trace ℝ Euc[d] (fderiv ℝ Ψ x : Euc[d] →ₗ[ℝ] Euc[d]) =
        r * ∫ x in T.closedInterior,
          LinearMap.trace ℝ Euc[d]
            (fderivWithin ℝ Φ T.closedInterior (A r x) : Euc[d] →ₗ[ℝ] Euc[d]) := by
      rw [← integral_const_mul,
        ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T),
        ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
      have hx_cl : x ∈ T.closedInterior := interior_subset hx
      have hAr_int : A r x ∈ interior T.closedInterior := hA_mem_int r hr x hx_cl
      have hΨ_nhds : Ψ =ᶠ[𝓝 x] fun y ↦ Φ (A r y) :=
        (hA_cd.continuous.continuousAt.eventually (hψ_one (A r x) ⟨x, hx_cl, rfl⟩)).mono
          fun y hy ↦ by simp [Ψ, Φtilde, hy]
      have hd_Φ : HasFDerivAt Φ (fderiv ℝ Φ (A r x)) (A r x) :=
        ((hΦ.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hAr_int)
          interior_subset)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_A : HasFDerivAt (A r) (r • ContinuousLinearMap.id ℝ Euc[d]) x := by
        simpa [A] using (((hasFDerivAt_id x).sub_const x₀).const_smul r).const_add x₀
      rw [hΨ_nhds.fderiv_eq]
      change LinearMap.trace ℝ Euc[d] (fderiv ℝ (Φ ∘ A r) x : Euc[d] →ₗ[ℝ] Euc[d]) = _
      rw [(hd_Φ.comp x hd_A).fderiv]
      have hlin_eq : (((fderiv ℝ Φ (A r x)).comp (r • ContinuousLinearMap.id ℝ Euc[d])) :
          Euc[d] →ₗ[ℝ] Euc[d]) = r • (fderiv ℝ Φ (A r x) : Euc[d] →ₗ[ℝ] Euc[d]) := by ext w; simp
      rw [hlin_eq, map_smul, smul_eq_mul,
        fderivWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hAr_int) interior_subset)]
    have hRHS : ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
          ⟪Φtilde (A r x), FiniteElement.simplexOutwardNormal T k⟫
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) =
        ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
          ⟪Φ (A r x), FiniteElement.simplexOutwardNormal T k⟫
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦
        setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T k) fun x hx ↦ ?_
      have hx_cl : x ∈ T.closedInterior := (FiniteElement.mem_simplexFace_iff.mp hx).1
      simp [Φtilde, (hψ_one (A r x) ⟨x, hx_cl, rfl⟩).self_of_nhds]
    rw [← hLHS, ← hRHS]; exact hgg
  have hlim_LHS : Tendsto (fun r : ℝ ↦
      r * ∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderivWithin ℝ Φ T.closedInterior (A r x) : Euc[d] →ₗ[ℝ] Euc[d]))
      (𝓝[<] 1)
      (𝓝 (1 * ∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderivWithin ℝ Φ T.closedInterior x : Euc[d] →ₗ[ℝ] Euc[d]))) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).mul ?_
    have hfin : IsFiniteMeasure (volume.restrict T.closedInterior) :=
      ⟨by simp [(FiniteElement.isBounded_closedInterior T).measure_lt_top]⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₁)
      (Filter.eventually_of_mem hioo fun r hr ↦
        (hfd_cont.comp (hA_cont r).continuousOn fun x hx ↦
          hA_mem r hr x hx).aestronglyMeasurable
          (FiniteElement.isClosed_closedInterior T).measurableSet)
      (Filter.eventually_of_mem hioo fun r hr ↦
        (ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet).mpr
          (.of_forall fun x hx ↦ hC₁ (A r x) (hA_mem r hr x hx)))
      (integrable_const C₁)
      ((ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet).mpr
        (.of_forall fun x hx ↦ (hfd_cont x hx).tendsto.comp (hA_lim x hx)))
  have hlim_k : ∀ k : Fin (d + 1), Tendsto (fun r : ℝ ↦
      ∫ x in FiniteElement.simplexFace T k,
        ⟪Φ (A r x), FiniteElement.simplexOutwardNormal T k⟫
        ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
      (𝓝[<] 1)
      (𝓝 (∫ x in FiniteElement.simplexFace T k,
        ⟪Φ x, FiniteElement.simplexOutwardNormal T k⟫
        ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))) := by
    intro k
    have hfin : IsFiniteMeasure
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)).restrict
          (FiniteElement.simplexFace T k)) :=
      ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T k]⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₂)
      (Filter.eventually_of_mem hioo fun r hr ↦
        (ContinuousOn.inner (hΦ.continuousOn.comp (hA_cont r).continuousOn fun x hx ↦
          hA_mem r hr x (FiniteElement.mem_simplexFace_iff.mp hx).1)
          continuousOn_const).aestronglyMeasurable
          (FiniteElement.measurableSet_simplexFace T k))
      (Filter.eventually_of_mem hioo fun r hr ↦
        (ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T k)).mpr
          (.of_forall fun x hx ↦ by
            rw [Real.norm_eq_abs]
            calc |⟪Φ (A r x), FiniteElement.simplexOutwardNormal T k⟫|
                ≤ ‖Φ (A r x)‖ * ‖FiniteElement.simplexOutwardNormal T k‖ :=
                  abs_real_inner_le_norm _ _
              _ = ‖Φ (A r x)‖ := by rw [FiniteElement.norm_simplexOutwardNormal T k, mul_one]
              _ ≤ C₂ := hC₂ (A r x) (hA_mem r hr x (FiniteElement.mem_simplexFace_iff.mp hx).1)))
      (integrable_const C₂)
      ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T k)).mpr (.of_forall fun x hx ↦
        ((hΦ.continuousOn x (FiniteElement.mem_simplexFace_iff.mp hx).1).tendsto.comp
          (hA_lim x (FiniteElement.mem_simplexFace_iff.mp hx).1)).inner tendsto_const_nhds))
  have hlim_RHS : Tendsto (fun r : ℝ ↦
      ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
        ⟪Φ (A r x), FiniteElement.simplexOutwardNormal T k⟫
        ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
      (𝓝[<] 1)
      (𝓝 (∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
        ⟪Φ x, FiniteElement.simplexOutwardNormal T k⟫
        ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))) := by
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hlim_k a).add ih
  have huniq := tendsto_nhds_unique
    (hlim_LHS.congr' (Filter.eventually_of_mem hioo fun r hr ↦ hstep r hr)) hlim_RHS
  rw [one_mul,
    ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)] at huniq
  rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
  exact (setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ by
    rw [fderivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)]).trans huniq

/-- Skew-symmetry / vanishing of the convective quadratic form (`\label{eq:est1}`) for
divergence-free velocity fields `∇ ⋅ v = 0` and interior finite element functions `v_h ∈ V_{0h}`:
`∑_{i,j=1}^{M_h} v_i a_{ij}^C v_j = 0`. -/
theorem sum_convMat_quad_eq_zero (m : P1LagrangeMesh hmesh N M) {vel : Euc[d] → Euc[d]}
    (hvel_smooth : ContDiffOn ℝ 1 vel (closure Ω))
    (hdiv : ∀ x ∈ Ω, LinearMap.trace ℝ Euc[d] (fderiv ℝ vel x : Euc[d] →ₗ[ℝ] Euc[d]) = 0)
    (v : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, v i * m.convMat vel (m.intIdx i) (m.intIdx j) * v j = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hvel_memLp : MemLp vel 2 (volume.restrict Ω) :=
    (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
      hmesh.isBounded hvel_smooth.continuousOn).mono_exponent le_top
  have hquad_int :
      ∑ i : Fin M, ∑ j : Fin M, v i * m.convMat vel (m.intIdx i) (m.intIdx j) * v j =
        ∫ x in Ω, (m.intFE v : Euc[d] → ℝ) x *
          inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x) := by
    have hint : ∀ i j : Fin M, IntegrableOn (fun x ↦
        v i * ((m.basis (m.intIdx i) : Euc[d] → ℝ) x *
          inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x)) * v j)
        Ω volume := fun i j ↦
      ((m.integrableOn_convIntegrand hvel_memLp (m.intIdx i) (m.intIdx j)).const_mul
        (v i)).mul_const (v j)
    have hpt : (fun x ↦ (m.intFE v : Euc[d] → ℝ) x *
          inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x)) =
        fun x ↦ ∑ i : Fin M, ∑ j : Fin M,
          v i * ((m.basis (m.intIdx i) : Euc[d] → ℝ) x *
            inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x)) * v j := by
      ext x
      rw [m.intFE_apply]
      have hgrad : FiniteElement.piecewiseGrad (m.intFE v) x =
          ∑ j : Fin M, v j • FiniteElement.piecewiseGrad (m.basis (m.intIdx j)) x := by
        simp only [intFE, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
      rw [hgrad, inner_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    rw [hpt, setIntegral_finsetSum_ex Finset.univ fun i _ ↦
      integrableOn_finsetSum_ex Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_finsetSum_ex Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [convMat, Matrix.of_apply]
  rw [hquad_int]
  have hint_total : IntegrableOn (fun x ↦ (m.intFE v : Euc[d] → ℝ) x *
      inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x)) Ω volume := by
    refine FiniteElement.integrableOn_mul_of_memLp
      (FiniteElement.memLp_lagrange_value hmesh (m.intFE v)) ?_
    obtain ⟨Cvel, hCvel⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn
      hvel_smooth.continuousOn
    have hgp := FiniteElement.memLp_piecewiseGrad hmesh (m.intFE v)
    refine (hgp.norm.const_mul Cvel).mono' ?_ ?_
    · have hvel_meas : AEStronglyMeasurable vel (volume.restrict Ω) :=
        (hvel_smooth.continuousOn.mono subset_closure).aestronglyMeasurable
          hmesh.isOpen.measurableSet
      exact hvel_meas.inner hgp.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      calc |inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x)|
          ≤ ‖vel x‖ * ‖FiniteElement.piecewiseGrad (m.intFE v) x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ Cvel * ‖FiniteElement.piecewiseGrad (m.intFE v) x‖ :=
            mul_le_mul_of_nonneg_right (hCvel x (subset_closure hx)) (norm_nonneg _)
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_total]
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior, (m.intFE v : Euc[d] → ℝ) x *
        inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x) =
      (1 / 2 : ℝ) * ∑ k : Fin (d + 1), ∫ x in FiniteElement.simplexFace T k,
        ((m.intFE v : Euc[d] → ℝ) x) ^ 2 *
          inner ℝ (vel x) (FiniteElement.simplexOutwardNormal T k)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
    intro T hT
    let pv := (FiniteElement.localPolyRep hT (m.intFE v) : Euc[d] → ℝ)
    let Φ : Euc[d] → Euc[d] := fun x ↦ (pv x ^ 2) • vel x
    have hpv_c1 : ContDiff ℝ 1 pv :=
      (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
        (FiniteElement.localPolyRep hT (m.intFE v)).2).contDiff.of_le le_top
    have hΦ_c1 : ContDiffOn ℝ 1 Φ T.closedInterior :=
      (hpv_c1.contDiffOn.pow 2).smul (hvel_smooth.mono (hmesh.closedInterior_subset_closure hT))
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have htr : ∀ x ∈ interior T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) =
          2 * ((m.intFE v : Euc[d] → ℝ) x *
            inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x)) := by
      intro x hx
      have hx_Ω : x ∈ Ω := hmesh.interior_subset hT hx
      have hd_pv : HasFDerivAt pv (fderiv ℝ pv x) x :=
        (hpv_c1.differentiable one_ne_zero x).hasFDerivAt
      have hd_pv2 : HasFDerivAt (fun y ↦ pv y ^ 2) ((2 * pv x) • fderiv ℝ pv x) x := by
        simpa using hd_pv.pow 2
      have hd_vel : HasFDerivAt vel (fderiv ℝ vel x) x :=
        ((hvel_smooth.contDiffAt (Filter.mem_of_superset (hmesh.isOpen.mem_nhds hx_Ω)
          subset_closure)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_Φ : HasFDerivAt Φ
          (pv x ^ 2 • fderiv ℝ vel x + ((2 * pv x) • fderiv ℝ pv x).smulRight (vel x)) x :=
        hd_pv2.smul hd_vel
      rw [hd_Φ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
        ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, hdiv x hx_Ω, mul_zero,
        zero_add]
      rw [LinearMap.trace_eq_sum_inner _ b,
        hmesh.piecewiseGrad_eq_of_mem_interior hT (m.intFE v) hx]
      have heq_pv : pv x = (m.intFE v : Euc[d] → ℝ) x :=
        (FiniteElement.eqOn_localPolyRep hT (m.intFE v) (interior_subset hx)).symm
      rw [← heq_pv]
      have hsum_b : ∀ l : Fin d,
          ⟪b l, (((2 * pv x) • fderiv ℝ pv x).smulRight (vel x)) (b l)⟫ =
            2 * pv x * ((gradient pv x).ofLp l * (vel x).ofLp l) := fun l ↦ by
        rw [ContinuousLinearMap.smulRight_apply, smul_apply,
          smul_eq_mul, real_inner_smul_right]
        have hb_inner : ⟪gradient pv x, b l⟫ = (gradient pv x).ofLp l := by
          dsimp only [b]
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
            conj_trivial]
        have hbv : ⟪b l, vel x⟫ = (vel x).ofLp l := by
          dsimp only [b]
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial,
            one_mul]
        rw [hbv, ← inner_gradient_left, hb_inner]
        ring
      have hdot : inner ℝ (vel x) (gradient pv x) =
          ∑ l : Fin d, (gradient pv x).ofLp l * (vel x).ofLp l := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
      calc ∑ l : Fin d, ⟪b l, (((2 * pv x) • fderiv ℝ pv x).smulRight (vel x)) (b l)⟫
          = ∑ l : Fin d, 2 * pv x * ((gradient pv x).ofLp l * (vel x).ofLp l) :=
            Finset.sum_congr rfl fun l _ ↦ hsum_b l
        _ = 2 * pv x * ∑ l : Fin d, (gradient pv x).ofLp l * (vel x).ofLp l := by
            rw [← Finset.mul_sum]
        _ = 2 * (pv x * inner ℝ (vel x) (gradient pv x)) := by rw [hdot]; ring
    have hae : (fun x ↦ (m.intFE v : Euc[d] → ℝ) x *
          inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.intFE v) x))
        =ᵐ[volume.restrict T.closedInterior]
        fun x ↦ (1 / 2 : ℝ) *
          LinearMap.trace ℝ Euc[d] (fderiv ℝ Φ x : Euc[d] →ₗ[ℝ] Euc[d]) := by
      rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [htr x hx]
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      setIntegral_simplex_closedInterior_trace_fderiv_of_contDiffOn T hΦ_c1]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T k) fun x hx ↦ ?_
    have heq_pv : pv x = (m.intFE v : Euc[d] → ℝ) x :=
      (FiniteElement.eqOn_localPolyRep hT (m.intFE v)
        (FiniteElement.mem_simplexFace_iff.mp hx).1).symm
    simp only [Φ, heq_pv, real_inner_smul_left]
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum,
    FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
      (fun p ↦ ∫ x in FiniteElement.simplexFace p.1 p.2,
        ((m.intFE v : Euc[d] → ℝ) x) ^ 2 *
          inner ℝ (vel x) (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))]
  have hbnd : ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        ((m.intFE v : Euc[d] → ℝ) x) ^ 2 *
          inner ℝ (vel x) (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsub := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).2
    have hzero_int : ∫ x in FiniteElement.simplexFace p.1 p.2,
        ((m.intFE v : Euc[d] → ℝ) x) ^ 2 *
          inner ℝ (vel x) (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) =
        ∫ x in FiniteElement.simplexFace p.1 p.2, (0 : ℝ)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) :=
      setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x hx ↦ by
        have hz : (m.intFE v : Euc[d] → ℝ) x = 0 := m.intFE_zero_frontier v (hsub hx)
        simp [hz]
    rw [hzero_int, integral_zero]
  have hint_facets : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        ((m.intFE v : Euc[d] → ℝ) x) ^ 2 *
          inner ℝ (vel x) (FiniteElement.simplexOutwardNormal p.1 p.2)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) = 0 := by
    have hF_cont : ContinuousOn
        (fun x ↦ (((m.intFE v : Euc[d] → ℝ) x) ^ 2) • vel x) (closure Ω) :=
      ((m.intFE v).2.1.pow 2).smul hvel_smooth.continuousOn
    have h0 := hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont
    rw [← h0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
    simp [real_inner_smul_left]
  rw [hbnd, hint_facets, add_zero, mul_zero]

end P1LagrangeMesh

end Papers.arxiv_2401_03964

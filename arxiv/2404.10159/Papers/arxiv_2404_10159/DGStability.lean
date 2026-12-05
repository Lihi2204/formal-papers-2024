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

public import Papers.arxiv_2404_10159.BrokenPNPolySpace
public import Papers.arxiv_2404_10159.ContinuumBDF
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Papers.arxiv_2404_10159.UniformCubeMesh

/-!
# Spatial DG Bilinear Form, Stability (Lemma 2.2), and Well-Posedness (Problems 2.1 & 3.1)

Formalizes the spatial discontinuous Galerkin bilinear formulation and well-posedness theory for
the scaled $P_N$ radiation transport system (`arXiv:2404.10159v1`, Section 2.5 and Section 3.3)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete operators**: numerical upwind flux `upwindFlux` (`\eqref{eq:flux_Pn}`), continuous
   DG bilinear form `dgBilinear` (`\eqref{eq:a}`), source functional `dgRhs` (`\eqref{eq:a_b}`),
   and energy norm `dgEnergyNorm` (`\eqref{def:norm}`).
2. **Stability and Lax--Milgram well-posedness**: Lemma 2.2 (`dgBilinear_self_eq_dgEnergyNormSq`),
   norm coercivity (`c_Q_mul_norm_sq_le_dgEnergyNormSq`, `isCoercive_dgBilinear`), unique
   solvability of Problem 2.1 (`existsUnique_SH_DG`) and Problem 3.1 (`existsUnique_SH_DG_heter`),
   and a nondegenerate nonzero-solution witness on the $2 \times 2 \times 2$ periodic cube mesh.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Numerical Flux, Bilinear Form $\mathfrak{a}^h$, $\mathfrak{f}$, and Energy
Norm -/

section DiscreteOperators

/-- Numerical flux vector `\eqref{eq:flux_Pn}`:
$\sum_i n_i \mathbf{A}^{(i)} \{\!\{\mathbf{u}^h\}\!\} - \frac{1}{2} \sum_i |n_i|
\mathbf{D}^{(i)} [\![\mathbf{u}^h]\!]$. -/
def upwindFlux (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) (uAvg uJmp : Fin (pnDim N) → ℝ) : Fin (pnDim N) → ℝ :=
  ∑ i : Fin 3, n i • (fluxMat N i).mulVec uAvg -
    ∑ i : Fin 3, ((1 / 2 : ℝ) * |n i|) • (D i).mulVec uJmp

lemma upwindFlux_def (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) (uAvg uJmp : Fin (pnDim N) → ℝ) :
    upwindFlux N D n uAvg uJmp =
      ∑ i : Fin 3, n i • (fluxMat N i).mulVec uAvg -
        ∑ i : Fin 3, ((1 / 2 : ℝ) * |n i|) • (D i).mulVec uJmp := by rfl

@[simp] theorem upwindFlux_apply (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) (uAvg uJmp : Fin (pnDim N) → ℝ) (a : Fin (pnDim N)) :
    upwindFlux N D n uAvg uJmp a =
      ∑ i : Fin 3, n i * ((fluxMat N i).mulVec uAvg) a -
        ∑ i : Fin 3, ((1 / 2 : ℝ) * |n i|) * ((D i).mulVec uJmp) a := by simp [upwindFlux_def]

@[simp] theorem upwindFlux_zero (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) : upwindFlux N D n 0 0 = 0 := by simp [upwindFlux_def]

theorem upwindFlux_add (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) (a₁ a₂ j₁ j₂ : Fin (pnDim N) → ℝ) :
    upwindFlux N D n (a₁ + a₂) (j₁ + j₂) =
      upwindFlux N D n a₁ j₁ + upwindFlux N D n a₂ j₂ := by
  ext a; simp [Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]; ring

theorem upwindFlux_smul (N : ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (n : E3) (c : ℝ) (uAvg uJmp : Fin (pnDim N) → ℝ) :
    upwindFlux N D n (c • uAvg) (c • uJmp) = c • upwindFlux N D n uAvg uJmp := by
  ext a; simp only [upwindFlux_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma integrableOn_cellOpen_of_continuous (T : PeriodicPolyhedralPartition) (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) : IntegrableOn g (T.cellOpen K) volume :=
  (hg.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
    (T.closure_cellOpen_eq K ▸ subset_closure)

private lemma integrableOn_facet_of_continuous (T : PeriodicPolyhedralPartition) (K : T.Cell)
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

private lemma memLp_two_of_continuous_cellOpen {T : PeriodicPolyhedralPartition} (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict (T.cellOpen K)) := by
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hg.continuousOn
  have hsub : T.cellOpen K ⊆ T.cellClosed K := T.closure_cellOpen_eq K ▸ subset_closure
  have _ : IsFiniteMeasure (volume.restrict (T.cellOpen K)) :=
    ⟨by simpa using (measure_mono hsub).trans_lt (T.isCompact_cellClosed K).measure_lt_top⟩
  exact MemLp.of_bound hg.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (T.measurableSet_cellOpen K) fun x hx ↦ hM x (hsub hx))

private lemma integrableOn_sigma_comp_toUnitAddTorus_mul {T : PeriodicPolyhedralPartition}
    (K : T.Cell) {g : T3 → ℝ} (hg : MemLp g ⊤ volume) {p q : E3 → ℝ}
    (hp : Continuous p) (hq : Continuous q) :
    IntegrableOn (fun x : E3 ↦ g (toUnitAddTorus x) * (p x * q x)) (T.cellOpen K) volume := by
  have hsub : T.cellOpen K ⊆ T.cellClosed K := T.closure_cellOpen_eq K ▸ subset_closure
  have _ : IsFiniteMeasure (volume.restrict (T.cellOpen K)) :=
    ⟨by simpa using (measure_mono hsub).trans_lt (T.isCompact_cellClosed K).measure_lt_top⟩
  have hg2 : MemLp (fun x : E3 ↦ g (toUnitAddTorus x)) 2 (volume.restrict (T.cellOpen K)) :=
    ((hg.comp_measurePreserving measurePreserving_toUnitAddTorus_unitCubeOpen).mono_measure
      (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)).mono_exponent (by simp)
  exact hg2.integrable_mul (memLp_two_of_continuous_cellOpen K (hp.mul hq))

private lemma dotProduct_mulVec_comm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (p q : Fin m → ℝ) : p ⬝ᵥ B.mulVec q = q ⬝ᵥ B.mulVec p := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [← hB.apply b a]; ring

private lemma continuous_dotProduct_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin m → E3 → ℝ} (hp : ∀ a, Continuous (p a)) (hq : ∀ a, Continuous (q a)) :
    Continuous fun x ↦ (fun a ↦ p a x) ⬝ᵥ M.mulVec (fun a ↦ q a x) := by
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_finsetSum _ fun a _ ↦ (hp a).mul
    (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (hq b))

private lemma integrableOn_upwindFlux_dot_traceMinus
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell) (j : T.facetIdx K) :
    IntegrableOn (fun x : E3 ↦
      upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ
        v.traceMinusVec K j x) (T.facet K j) μHE[2] := by
  refine integrableOn_facet_of_continuous T K j ?_
  have havg : ∀ a, Continuous fun x ↦ u.facetAvgVec K j x a := fun a ↦ by
    simpa only [BrokenPNPoly.facetAvgVec_apply] using continuous_facetAvg (u.comp a) K j
  have hjmp : ∀ a, Continuous fun x ↦ u.facetJumpVec K j x a := fun a ↦ by
    simpa only [BrokenPNPoly.facetJumpVec_apply] using continuous_facetJump (u.comp a) K j
  have hmin : ∀ a, Continuous fun x ↦ v.traceMinusVec K j x a := fun a ↦ by
    simpa only [BrokenPNPoly.traceMinusVec_apply] using continuous_traceMinus (v.comp a) K j
  have hflux : Continuous fun x ↦
      upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) := by
    rw [continuous_pi_iff]; intro a
    simp_rw [upwindFlux_apply, Matrix.mulVec, dotProduct]
    refine (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (havg b))).sub
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (hjmp b)))
  exact continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp hflux).mul (hmin a)

private lemma integrableOn_fluxMat_dot_partialDeriv
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : Fin 3) :
    IntegrableOn (fun x : E3 ↦
      (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ v.partialDerivVec i K x)
      (T.cellOpen K) volume := by
  refine integrableOn_cellOpen_of_continuous T K ?_
  have hrew : (fun x : E3 ↦ (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ v.partialDerivVec i K x) =
      fun x : E3 ↦ v.partialDerivVec i K x ⬝ᵥ (fluxMat N i).mulVec (u.evalVec K x) :=
    funext fun x ↦ dotProduct_comm _ _
  rw [hrew]
  refine continuous_dotProduct_mulVec (fluxMat N i) (fun a ↦ ?_) (fun a ↦ ?_)
  · simpa only [BrokenPNPoly.partialDerivVec_apply] using
      (contDiff_of_mem_localPolySpace ((partialDerivBroken i (v.comp a)).cellPoly K).2).continuous
  · simpa only [BrokenPNPoly.evalVec_apply] using
      (contDiff_of_mem_localPolySpace ((u.comp a).cellPoly K).2).continuous

private lemma integrableOn_matQ_mulVec_dot
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    (ε : ℝ) {σ_t σ_a : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell) :
    IntegrableOn (fun x : E3 ↦
      (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x) ⬝ᵥ
        v.evalVec K x) (T.cellOpen K) volume := by
  have heq : (fun x : E3 ↦
      (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x) ⬝ᵥ
        v.evalVec K x) =
      fun x : E3 ↦ ∑ a : Fin (pnDim N),
        (if a.1 = 0 then ε * σ_a (toUnitAddTorus x) else σ_t (toUnitAddTorus x) / ε) *
          (u.evalVec K x a * v.evalVec K x a) := by
    ext x; simp only [matQ_eq_diagonal, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]
  refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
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

private def dgFacetLM (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) :
    BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPNPoly T kind N kDeg →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑ K : T.Cell, ∑ j : T.facetIdx K, ∫ x in T.facet K j,
        upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ
          v.traceMinusVec K j x ∂μHE[2]
      map_add' := fun v₁ v₂ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [BrokenPNPoly.traceMinusVec_add, dotProduct_add]
        exact integral_add (integrableOn_upwindFlux_dot_traceMinus D u v₁ K j)
          (integrableOn_upwindFlux_dot_traceMinus D u v₂ K j)
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, BrokenPNPoly.traceMinusVec_smul, dotProduct_smul, smul_eq_mul]
        simp_rw [integral_const_mul, ← Finset.mul_sum] }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [BrokenPNPoly.facetAvgVec_add, BrokenPNPoly.facetJumpVec_add, upwindFlux_add,
      add_dotProduct]
    exact integral_add (integrableOn_upwindFlux_dot_traceMinus D u₁ v K j)
      (integrableOn_upwindFlux_dot_traceMinus D u₂ v K j)
  map_smul' c u := by
    ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      BrokenPNPoly.facetAvgVec_smul, BrokenPNPoly.facetJumpVec_smul, upwindFlux_smul,
      smul_dotProduct, smul_eq_mul]
    simp_rw [integral_const_mul, ← Finset.mul_sum]

private def dgGradLM (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) :
    BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPNPoly T kind N kDeg →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑ K : T.Cell, ∑ i : Fin 3, ∫ x in T.cellOpen K,
        (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ v.partialDerivVec i K x
      map_add' := fun v₁ v₂ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [BrokenPNPoly.partialDerivVec_add, dotProduct_add]
        exact integral_add (integrableOn_fluxMat_dot_partialDeriv u v₁ K i)
          (integrableOn_fluxMat_dot_partialDeriv u v₂ K i)
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, BrokenPNPoly.partialDerivVec_smul, dotProduct_smul,
          smul_eq_mul]
        simp_rw [integral_const_mul, ← Finset.mul_sum] }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [BrokenPNPoly.evalVec_add, Matrix.mulVec_add, add_dotProduct]
    exact integral_add (integrableOn_fluxMat_dot_partialDeriv u₁ v K i)
      (integrableOn_fluxMat_dot_partialDeriv u₂ v K i)
  map_smul' c u := by
    ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      BrokenPNPoly.evalVec_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    simp_rw [integral_const_mul, ← Finset.mul_sum]

private def dgReactLM (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume) :
    BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPNPoly T kind N kDeg →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
          (u.evalVec K x) ⬝ᵥ v.evalVec K x
      map_add' := fun v₁ v₂ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        simp_rw [BrokenPNPoly.evalVec_add, dotProduct_add]
        exact integral_add (integrableOn_matQ_mulVec_dot ε hσ_t hσ_a u v₁ K)
          (integrableOn_matQ_mulVec_dot ε hσ_t hσ_a u v₂ K)
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, BrokenPNPoly.evalVec_smul, dotProduct_smul, smul_eq_mul]
        simp_rw [integral_const_mul, ← Finset.mul_sum] }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp_rw [BrokenPNPoly.evalVec_add, Matrix.mulVec_add, add_dotProduct]
    exact integral_add (integrableOn_matQ_mulVec_dot ε hσ_t hσ_a u₁ v K)
      (integrableOn_matQ_mulVec_dot ε hσ_t hσ_a u₂ v K)
  map_smul' c u := by
    ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      BrokenPNPoly.evalVec_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    simp_rw [integral_const_mul, ← Finset.mul_sum]

/-- Continuous DG bilinear form $\mathfrak{a}^h(\mathbf{u}^h, \mathbf{v}^h)$ from `\eqref{eq:a}`
on `BrokenPNPoly T kind N kDeg`. -/
def dgBilinear (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume)
    (hσ_a : MemLp σ_a ⊤ volume) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) :
    BrokenPNPoly T kind N kDeg →L[ℝ] BrokenPNPoly T kind N kDeg →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (dgFacetLM T kind N kDeg D - dgGradLM T kind N kDeg +
      dgReactLM T kind N kDeg ε σ_t σ_a hσ_t hσ_a)).toContinuousLinearMap

@[simp] theorem dgBilinear_apply (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume)
    (hσ_a : MemLp σ_a ⊤ volume) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly T kind N kDeg) :
    dgBilinear T kind N kDeg ε σ_t σ_a hσ_t hσ_a D u v =
      (∑ K : T.Cell, ∑ j : T.facetIdx K,
        ∫ x in T.facet K j,
          upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ
            v.traceMinusVec K j x ∂μHE[2]) -
      (∑ K : T.Cell, ∑ i : Fin 3,
        ∫ x in T.cellOpen K,
          (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ v.partialDerivVec i K x) +
      (∑ K : T.Cell,
        ∫ x in T.cellOpen K,
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
            (u.evalVec K x) ⬝ᵥ v.evalVec K x) := by
  rfl

private def dgRhsLM (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) (ε : ℝ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    BrokenPNPoly T kind N kDeg →ₗ[ℝ] ℝ where
  toFun v := ε * ∑ K : T.Cell, ∫ x in T.cellOpen K,
    (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ v.evalVec K x
  map_add' v₁ v₂ := by
    have hint (v : BrokenPNPoly T kind N kDeg) (K : T.Cell) :
        IntegrableOn (fun x ↦ (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ v.evalVec K x)
          (T.cellOpen K) volume := by
      simp only [dotProduct, BrokenPNPoly.evalVec_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrableOn_pnMomentF_mul_cellPoly K hf a ((v.comp a).cellPoly K)
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp_rw [BrokenPNPoly.evalVec_add, dotProduct_add]
    exact integral_add (hint v₁ K) (hint v₂ K)
  map_smul' c v := by
    simp only [RingHom.id_apply, BrokenPNPoly.evalVec_smul, dotProduct_smul, smul_eq_mul]
    simp_rw [integral_const_mul, ← Finset.mul_sum]; ring

/-- Continuous linear source functional $\mathfrak{f}(\mathbf{v}^h)$ from `\eqref{eq:a_b}` on
`BrokenPNPoly T kind N kDeg`. -/
def dgRhs (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ)
    (ε : ℝ) (f : T3 → S2 → ℝ) (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    StrongDual ℝ (BrokenPNPoly T kind N kDeg) :=
  (dgRhsLM T kind N kDeg ε f hf).toContinuousLinearMap

@[simp] theorem dgRhs_apply (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (v : BrokenPNPoly T kind N kDeg) :
    dgRhs T kind N kDeg ε f hf v =
      ε * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ v.evalVec K x := by rfl

/-- Squared DG energy norm $\|\mathbf{v}^h\|_{\mathfrak{a}^h}^2$ from `\eqref{def:norm}`. -/
def dgEnergyNormSq (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (v : BrokenPNPoly T kind N kDeg) : ℝ :=
  (1 / 4 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
    ∫ x in T.facet K j, v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2] +
  ∑ K : T.Cell, ∫ x in T.cellOpen K,
    v.evalVec K x ⬝ᵥ
      (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (v.evalVec K x)

lemma dgEnergyNormSq_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (v : BrokenPNPoly T kind N kDeg) :
    dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v =
      (1 / 4 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
        ∫ x in T.facet K j,
          v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2] +
      ∑ K : T.Cell, ∫ x in T.cellOpen K,
        v.evalVec K x ⬝ᵥ
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (v.evalVec K x) :=
  by rfl

/-- DG energy norm $\|\mathbf{v}^h\|_{\mathfrak{a}^h}$ from `\eqref{def:norm}`. -/
def dgEnergyNorm (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (v : BrokenPNPoly T kind N kDeg) : ℝ :=
  Real.sqrt (dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v)

lemma dgEnergyNorm_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (v : BrokenPNPoly T kind N kDeg) :
    dgEnergyNorm T kind N kDeg ε σ_t σ_a D v =
      Real.sqrt (dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v) := by rfl

end DiscreteOperators

/-! ### Section 2: Stability (Lemma 2.2), Coercivity, and Well-Posedness -/

section StabilityAndWellPosedness

private lemma sum_cell_facet_fin3 {T : PeriodicPolyhedralPartition}
    (f : ∀ K : T.Cell, T.facetIdx K → Fin 3 → ℝ) :
    (∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, f K j i) =
      ∑ i : Fin 3, ∑ K : T.Cell, ∑ j : T.facetIdx K, f K j i := by
  trans ∑ K : T.Cell, ∑ i : Fin 3, ∑ j : T.facetIdx K, f K j i
  · exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

/-- **Stability Identity (Lemma 2.2, `lem:stab`, `\eqref{eq:stab}`)**: for symmetric stabilization
matrices $\mathbf{D}^{(i)}$, $\mathfrak{a}^h(\mathbf{v}^h, \mathbf{v}^h) =
\|\mathbf{v}^h\|_{\mathfrak{a}^h}^2$. -/
theorem dgBilinear_self_eq_dgEnergyNormSq (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_symm : ∀ i : Fin 3, (D i).IsSymm) (v : BrokenPNPoly T kind N kDeg) :
    dgBilinear T kind N kDeg ε σ_t σ_a hσ_t hσ_a D v v =
      dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v := by
  rw [dgBilinear_apply, dgEnergyNormSq_def]
  have hfacet_split (K : T.Cell) (j : T.facetIdx K) :
      ∫ x in T.facet K j,
        upwindFlux N D (T.normal K j) (v.facetAvgVec K j x) (v.facetJumpVec K j x) ⬝ᵥ
          v.traceMinusVec K j x ∂μHE[2] =
      ∑ i : Fin 3,
        ((T.normal K j) i * ∫ x in T.facet K j,
          (fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
            (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2] -
        ((1 / 2 : ℝ) * |(T.normal K j) i|) * ∫ x in T.facet K j,
          (fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2]) := by
    have hcontA (i : Fin 3) : Continuous fun x : E3 ↦
        (T.normal K j) i * ((fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
          (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x)) :=
      continuous_const.mul (continuous_dotProduct_mulVec (fluxMat N i)
        (fun a ↦ continuous_facetAvg (v.toUniform a) K j)
        (fun a ↦ continuous_traceMinus (v.toUniform a) K j))
    have hcontD (i : Fin 3) : Continuous fun x : E3 ↦
        ((1 / 2 : ℝ) * |(T.normal K j) i|) * ((fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
          (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x)) :=
      continuous_const.mul (continuous_dotProduct_mulVec (D i)
        (fun a ↦ continuous_facetJump (v.toUniform a) K j)
        (fun a ↦ continuous_traceMinus (v.toUniform a) K j))
    have heq : (fun x : E3 ↦
        upwindFlux N D (T.normal K j) (v.facetAvgVec K j x) (v.facetJumpVec K j x) ⬝ᵥ
          v.traceMinusVec K j x) =
        fun x : E3 ↦ ∑ i : Fin 3,
          ((T.normal K j) i * ((fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
            (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x)) -
          ((1 / 2 : ℝ) * |(T.normal K j) i|) * ((fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x))) := by
      ext x
      simp only [upwindFlux_def, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hA : (fluxMat N i).mulVec (v.facetAvgVec K j x) ⬝ᵥ v.traceMinusVec K j x =
          (fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
            (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) := by
        rw [dotProduct_comm, dotProduct_mulVec_comm (isSymm_fluxMat N i)]
        simp [BrokenPNPoly.facetAvgVec_def, BrokenPNPoly.traceMinusVec_def]
      have hD : (D i).mulVec (v.facetJumpVec K j x) ⬝ᵥ v.traceMinusVec K j x =
          (fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) := by
        rw [dotProduct_comm, dotProduct_mulVec_comm (hD_symm i)]
        simp [BrokenPNPoly.facetJumpVec_def, BrokenPNPoly.traceMinusVec_def]
      rw [hA, hD]
    have hint (i : Fin 3) : IntegrableOn (fun x : E3 ↦
        (T.normal K j) i * ((fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
          (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x)) -
        ((1 / 2 : ℝ) * |(T.normal K j) i|) * ((fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
          (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x))) (T.facet K j) μHE[2] :=
      (integrableOn_facet_of_continuous T K j (hcontA i)).sub
        (integrableOn_facet_of_continuous T K j (hcontD i))
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub (integrableOn_facet_of_continuous T K j (hcontA i))
      (integrableOn_facet_of_continuous T K j (hcontD i)),
      integral_const_mul, integral_const_mul]
  have hI :
      (∑ K : T.Cell, ∑ j : T.facetIdx K,
        ∫ x in T.facet K j,
          upwindFlux N D (T.normal K j) (v.facetAvgVec K j x) (v.facetJumpVec K j x) ⬝ᵥ
            v.traceMinusVec K j x ∂μHE[2]) =
      (∑ i : Fin 3, (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, (T.normal K j) i *
        ∫ x in T.facet K j, (fun a ↦ traceMinus (v.toUniform a) K j x) ⬝ᵥ
          (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2]) +
      (1 / 4 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3, |(T.normal K j) i| *
        ∫ x in T.facet K j,
          v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2] := by
    simp_rw [hfacet_split, Finset.sum_sub_distrib]
    rw [sum_cell_facet_fin3, sum_cell_facet_fin3]
    have hA_eq (i : Fin 3) :
        (∑ K : T.Cell, ∑ j : T.facetIdx K, (T.normal K j) i *
          ∫ x in T.facet K j, (fun a ↦ facetAvg (v.toUniform a) K j x) ⬝ᵥ
            (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2]) =
        (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, (T.normal K j) i *
          ∫ x in T.facet K j, (fun a ↦ traceMinus (v.toUniform a) K j x) ⬝ᵥ
            (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2] :=
      sum_facet_avg_mul_minus_eq (isSymm_fluxMat N i) v.toUniform
        (fun K j ↦ (T.normal K j) i) fun K j ↦ by simp [T.normal_partner K j]
    have hD_eq (i : Fin 3) :
        (∑ K : T.Cell, ∑ j : T.facetIdx K, ((1 / 2 : ℝ) * |(T.normal K j) i|) *
          ∫ x in T.facet K j, (fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2]) =
        -(1 / 2 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ((1 / 2 : ℝ) * |(T.normal K j) i|) *
          ∫ x in T.facet K j, (fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ facetJump (v.toUniform a) K j x) ∂μHE[2] :=
      sum_facet_jump_mul_minus_eq (D i) v.toUniform
        (fun K j ↦ (1 / 2 : ℝ) * |(T.normal K j) i|)
        fun K j ↦ by simp [T.normal_partner K j, abs_neg]
    simp_rw [hA_eq, hD_eq, sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    have hD_sum : (∑ i : Fin 3, -(-(1 / 2 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K,
        ((1 / 2 : ℝ) * |(T.normal K j) i|) * ∫ x in T.facet K j,
          (fun a ↦ facetJump (v.toUniform a) K j x) ⬝ᵥ
            (D i).mulVec (fun a ↦ facetJump (v.toUniform a) K j x) ∂μHE[2])) =
        ∑ i : Fin 3, ∑ K : T.Cell, ∑ j : T.facetIdx K, (1 / 4 : ℝ) * |(T.normal K j) i| *
          ∫ x in T.facet K j,
            v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2] := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [BrokenPNPoly.facetJumpVec_def, BrokenPNPoly.facetJump_toUniform]
      rw [neg_mul, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hD_sum, ← sum_cell_facet_fin3]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hII :
      (∑ K : T.Cell, ∑ i : Fin 3,
        ∫ x in T.cellOpen K,
          (fluxMat N i).mulVec (v.evalVec K x) ⬝ᵥ v.partialDerivVec i K x) =
      ∑ i : Fin 3, (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, (T.normal K j) i *
        ∫ x in T.facet K j, (fun a ↦ traceMinus (v.toUniform a) K j x) ⬝ᵥ
          (fluxMat N i).mulVec (fun a ↦ traceMinus (v.toUniform a) K j x) ∂μHE[2] := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrew :
        (∑ K : T.Cell, ∫ x in T.cellOpen K,
          (fluxMat N i).mulVec (v.evalVec K x) ⬝ᵥ v.partialDerivVec i K x) =
        ∑ K : T.Cell, ∫ x in T.cellOpen K,
          (fun a ↦ ((v.toUniform a).cellPoly K : E3 → ℝ) x) ⬝ᵥ
            (fluxMat N i).mulVec
              (fun a ↦ ((partialDerivBroken i (v.toUniform a)).cellPoly K : E3 → ℝ) x) := by
      refine Finset.sum_congr rfl fun K _ ↦
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
      have hv1 : v.evalVec K x = fun a ↦ ((v.toUniform a).cellPoly K : E3 → ℝ) x :=
        funext fun a ↦ by simp
      have hv2 : v.partialDerivVec i K x =
          fun a ↦ ((partialDerivBroken i (v.toUniform a)).cellPoly K : E3 → ℝ) x :=
        funext fun a ↦ (BrokenPNPoly.partialDerivVec_apply v i K x a).trans
          (BrokenPNPoly.partialDerivBroken_toUniform_apply v i a K x).symm
      rw [hv1, hv2, dotProduct_comm, dotProduct_mulVec_comm (isSymm_fluxMat N i)]
    rw [hrew]
    exact sum_cell_mul_partialDerivBroken_symm (isSymm_fluxMat N i) v.toUniform i
  have hIII :
      (∑ K : T.Cell, ∫ x in T.cellOpen K,
        (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
          (v.evalVec K x) ⬝ᵥ v.evalVec K x) =
      ∑ K : T.Cell, ∫ x in T.cellOpen K,
        v.evalVec K x ⬝ᵥ
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (v.evalVec K x) :=
    Finset.sum_congr rfl fun K _ ↦
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ dotProduct_comm _ _
  rw [hI, hII, hIII]; ring

private lemma ae_cellOpen_of_ae_torus {T : PeriodicPolyhedralPartition} (K : T.Cell)
    {P : T3 → Prop} (hP : ∀ᵐ y : T3 ∂volume, P y) :
    ∀ᵐ x : E3 ∂(volume.restrict (T.cellOpen K)), P (toUnitAddTorus x) :=
  ae_mono (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)
    (measurePreserving_toUnitAddTorus_unitCubeOpen.quasiMeasurePreserving.ae hP)

/-- Lower coercivity bound on `dgEnergyNormSq` by $c_{\mathbf{Q}} \|\mathbf{v}^h\|^2$, where
$c_{\mathbf{Q}} = \min(\varepsilon \sigma_{\mathrm{a}}^{\min},\,
\sigma_{\mathrm{s}}^{\min} / \varepsilon + \varepsilon \sigma_{\mathrm{a}}^{\min})$. -/
theorem c_Q_mul_norm_sq_le_dgEnergyNormSq
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    {ε : ℝ} {σ_t σ_a : T3 → ℝ} {D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ}
    (hε : 0 < ε) (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) {σs_min σa_min : ℝ}
    (hσs : ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x)
    (hσa : ∀ᵐ x ∂volume, σa_min ≤ σ_a x) (v : BrokenPNPoly T kind N kDeg) :
    min (ε * σa_min) (σs_min / ε + ε * σa_min) * ‖v‖ ^ 2 ≤
      dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [dgEnergyNormSq_def, norm_sq_brokenPNPoly_eq]
  have hfacet_nn : 0 ≤ (1 / 4 : ℝ) * ∑ K : T.Cell, ∑ j : T.facetIdx K, ∑ i : Fin 3,
      |(T.normal K j) i| * ∫ x in T.facet K j,
        v.facetJumpVec K j x ⬝ᵥ (D i).mulVec (v.facetJumpVec K j x) ∂μHE[2] := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun K _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (integral_nonneg fun x ↦ ?_))
    simpa using (hD_psd i).dotProduct_mulVec_nonneg (v.facetJumpVec K j x)
  have hvol_le :
      min (ε * σa_min) (σs_min / ε + ε * σa_min) *
        ∑ K : T.Cell, ∫ x in T.cellOpen K,
          ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2 ≤
      ∑ K : T.Cell, ∫ x in T.cellOpen K,
        v.evalVec K x ⬝ᵥ
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
            (v.evalVec K x) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun K _ ↦ ?_; rw [← integral_const_mul]
    have hintL : IntegrableOn (fun x : E3 ↦
        min (ε * σa_min) (σs_min / ε + ε * σa_min) *
          ∑ a : Fin (pnDim N), ((v.comp a).cellPoly K : E3 → ℝ) x ^ 2)
        (T.cellOpen K) volume :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        integrableOn_cellOpen_of_continuous T K ((continuous_pow 2).comp
          (contDiff_of_mem_localPolySpace ((v.comp a).cellPoly K).2).continuous)).const_mul _
    have hintR : IntegrableOn (fun x : E3 ↦
        v.evalVec K x ⬝ᵥ
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
            (v.evalVec K x)) (T.cellOpen K) volume := by
      have heq : (fun x : E3 ↦ v.evalVec K x ⬝ᵥ
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (v.evalVec K x)) =
          fun x : E3 ↦ (matQ N ε (σ_t (toUnitAddTorus x))
            (σ_a (toUnitAddTorus x))).mulVec (v.evalVec K x) ⬝ᵥ v.evalVec K x :=
        funext fun x ↦ dotProduct_comm _ _
      rw [heq]; exact integrableOn_matQ_mulVec_dot ε hσ_t hσ_a v v K
    refine integral_mono_ae hintL hintR ?_
    filter_upwards [ae_cellOpen_of_ae_torus K hσs, ae_cellOpen_of_ae_torus K hσa]
      with x hxs hxa
    have hc₀ : ε * σa_min ≤ ε * σ_a (toUnitAddTorus x) := mul_le_mul_of_nonneg_left hxa hε.le
    have hc₁ : σs_min / ε + ε * σa_min ≤ σ_t (toUnitAddTorus x) / ε := by
      simp only [sigmaScattEps_apply] at hxs
      have hdiv : (σs_min + ε ^ 2 * σa_min) / ε ≤ σ_t (toUnitAddTorus x) / ε :=
        div_le_div_of_nonneg_right (by nlinarith) hε.le
      have hsplit : (σs_min + ε ^ 2 * σa_min) / ε = σs_min / ε + ε * σa_min := by
        have hεne : ε ≠ 0 := hε.ne'; field_simp [hεne]
      linarith
    simpa [dotProduct, sq] using matQ_dotProduct_mulVec_ge N hc₀ hc₁ (v.evalVec K x)
  linarith

/-- Nonnegativity of `dgEnergyNormSq` under `RTEStandingAssumptions` and PSD `D`. -/
theorem dgEnergyNormSq_nonneg
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    {D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ}
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (v : BrokenPNPoly T kind N kDeg) :
    0 ≤ dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v := by
  obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
  have hle := c_Q_mul_norm_sq_le_dgEnergyNormSq (kind := kind) (kDeg := kDeg) h.eps_pos
    h.sigmaT_memLp_top h.sigmaA_memLp_top hD_psd hs_ae ha_ae v
  have hc_pos : 0 < min (ε * σa_min) (σs_min / ε + ε * σa_min) :=
    lt_min (mul_pos h.eps_pos ha_pos)
      (add_pos (div_pos hs_pos h.eps_pos) (mul_pos h.eps_pos ha_pos))
  exact le_trans (mul_nonneg hc_pos.le (sq_nonneg _)) hle

/-- Definiteness `dgEnergyNormSq ... v = 0 ↔ v = 0` under `RTEStandingAssumptions` and PSD `D`. -/
theorem dgEnergyNormSq_eq_zero_iff
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    {D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ}
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (v : BrokenPNPoly T kind N kDeg) :
    dgEnergyNormSq T kind N kDeg ε σ_t σ_a D v = 0 ↔ v = 0 := by
  constructor
  · intro hv0
    obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
    obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
    have hle := c_Q_mul_norm_sq_le_dgEnergyNormSq (kind := kind) (kDeg := kDeg) h.eps_pos
      h.sigmaT_memLp_top h.sigmaA_memLp_top hD_psd hs_ae ha_ae v
    have hc_pos : 0 < min (ε * σa_min) (σs_min / ε + ε * σa_min) :=
      lt_min (mul_pos h.eps_pos ha_pos)
        (add_pos (div_pos hs_pos h.eps_pos) (mul_pos h.eps_pos ha_pos))
    rw [hv0] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle hc_pos) (sq_nonneg _)))
  · rintro rfl; simp [dgEnergyNormSq_def]

theorem dgEnergyNorm_eq_zero_iff
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}
    {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    {D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ}
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (v : BrokenPNPoly T kind N kDeg) :
    dgEnergyNorm T kind N kDeg ε σ_t σ_a D v = 0 ↔ v = 0 := by
  rw [dgEnergyNorm_def, Real.sqrt_eq_zero (dgEnergyNormSq_nonneg h hD_psd v),
    dgEnergyNormSq_eq_zero_iff h hD_psd v]

/-- Coercivity of `dgBilinear` under `RTEStandingAssumptions` and PSD `D`. -/
theorem isCoercive_dgBilinear (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    IsCoercive (dgBilinear T kind N kDeg ε σ_t σ_a
      h.sigmaT_memLp_top h.sigmaA_memLp_top D) := by
  obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
  refine ⟨min (ε * σa_min) (σs_min / ε + ε * σa_min),
    lt_min (mul_pos h.eps_pos ha_pos)
      (add_pos (div_pos hs_pos h.eps_pos) (mul_pos h.eps_pos ha_pos)), fun v ↦ ?_⟩
  rw [dgBilinear_self_eq_dgEnergyNormSq T kind N kDeg ε σ_t σ_a
    h.sigmaT_memLp_top h.sigmaA_memLp_top D (fun i ↦ (hD_psd i).isHermitian) v,
    mul_assoc, ← sq]
  exact c_Q_mul_norm_sq_le_dgEnergyNormSq h.eps_pos h.sigmaT_memLp_top h.sigmaA_memLp_top
    hD_psd hs_ae ha_ae v

/-- Canonical Lax--Milgram solution of the DG problem on `BrokenPNPoly T kind N kDeg`. -/
def dgSolution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ) (kDeg : ℕ → ℕ)
    {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ} (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) : BrokenPNPoly T kind N kDeg :=
  (isCoercive_dgBilinear T kind N kDeg h D hD_psd).solutionOfFunctional
    (dgRhs T kind N kDeg ε f h.source_memLp_two)

theorem dgBilinear_dgSolution_eq (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) (v : BrokenPNPoly T kind N kDeg) :
    dgBilinear T kind N kDeg ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top D
        (dgSolution T kind N kDeg h D hD_psd) v =
      dgRhs T kind N kDeg ε f h.source_memLp_two v :=
  (isCoercive_dgBilinear T kind N kDeg h D hD_psd).apply_solutionOfFunctional_eq
    (dgRhs T kind N kDeg ε f h.source_memLp_two) v

/-- General Lax--Milgram existence and uniqueness for the DG variational problem on
`BrokenPNPoly T kind N kDeg`. -/
theorem existsUnique_dgProblem (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef) :
    ∃! u : BrokenPNPoly T kind N kDeg,
      ∀ v : BrokenPNPoly T kind N kDeg,
        dgBilinear T kind N kDeg ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top D u v =
          dgRhs T kind N kDeg ε f h.source_memLp_two v :=
  (isCoercive_dgBilinear T kind N kDeg h D hD_psd).existsUnique_forall_eq
    (dgRhs T kind N kDeg ε f h.source_memLp_two)

/-- **Problem 2.1 (`prob:SH_DG`)**: well-posedness of the homogeneous spherical harmonic DG scheme
with upwind flux $\mathbf{D}^{(i)} = |\mathbf{A}^{(i)}|$. -/
theorem existsUnique_SH_DG (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N k : ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∃! u : BrokenPNPoly T kind N (homogDeg k),
      ∀ v : BrokenPNPoly T kind N (homogDeg k),
        dgBilinear T kind N (homogDeg k) ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
            (absFluxMat N) u v =
          dgRhs T kind N (homogDeg k) ε f h.source_memLp_two v :=
  existsUnique_dgProblem T kind N (homogDeg k) h (absFluxMat N) (absFluxMat_posSemidef N)

/-- **Problem 3.1 (`prob:SH_DG^heter`)**: well-posedness of the heterogeneous spherical harmonic DG
scheme (`k₀ ≥ 1` on $\ell = 0$, degree `0` on $\ell \ge 1$) with upwind flux. -/
theorem existsUnique_SH_DG_heter (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N k₀ : ℕ) (_hk₀ : 1 ≤ k₀) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∃! u : BrokenPNPoly T kind N (heterDeg k₀),
      ∀ v : BrokenPNPoly T kind N (heterDeg k₀),
        dgBilinear T kind N (heterDeg k₀) ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
            (absFluxMat N) u v =
          dgRhs T kind N (heterDeg k₀) ε f h.source_memLp_two v :=
  existsUnique_dgProblem T kind N (heterDeg k₀) h (absFluxMat N) (absFluxMat_posSemidef N)

/-- Concrete non-vacuity and non-degeneracy witness on the $2 \times 2 \times 2$ periodic cube
mesh (`ε = 1/2`, non-constant $\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}}, f$): both Problem 2.1
(`N = 1, k = 1`) and Problem 3.1 (`N = 1, k₀ = 1`) admit unique nonzero solutions. -/
theorem exists_nondegenerate_SH_DG_and_heter_witness :
    ∃ (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ) (T : PeriodicPolyhedralPartition)
      (h : RTEStandingAssumptions ε σ_t σ_a f)
      (u_homog : BrokenPNPoly T .rectangular 1 (homogDeg 1))
      (u_heter : BrokenPNPoly T .rectangular 1 (heterDeg 1)),
      (¬ ∃ c : ℝ, ∀ x, σ_t x = c) ∧
      (¬ ∃ c : ℝ, ∀ x, σ_a x = c) ∧
      (¬ ∃ c : ℝ, ∀ x ω, f x ω = c) ∧
      1 < Fintype.card T.Cell ∧ 0 < T.meshSize ∧ T.meshSize < 1 ∧
      u_homog ≠ 0 ∧ u_heter ≠ 0 ∧
      (∀ v : BrokenPNPoly T .rectangular 1 (homogDeg 1),
        dgBilinear T .rectangular 1 (homogDeg 1) ε σ_t σ_a
            h.sigmaT_memLp_top h.sigmaA_memLp_top (absFluxMat 1) u_homog v =
          dgRhs T .rectangular 1 (homogDeg 1) ε f h.source_memLp_two v) ∧
      (∀ v : BrokenPNPoly T .rectangular 1 (heterDeg 1),
        dgBilinear T .rectangular 1 (heterDeg 1) ε σ_t σ_a
            h.sigmaT_memLp_top h.sigmaA_memLp_top (absFluxMat 1) u_heter v =
          dgRhs T .rectangular 1 (heterDeg 1) ε f h.source_memLp_two v) := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  let k0 : Fin 3 → ℤ := Pi.single 0 1
  let φ : T3 → ℝ := fun x ↦ (UnitAddTorus.mFourier k0 x).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (UnitAddTorus.mFourier k0).continuous
  have hφ_abs : ∀ x : T3, |φ x| ≤ 1 := fun x ↦ by
    have h1 := (Complex.abs_re_le_norm (UnitAddTorus.mFourier k0 x)).trans
      ((UnitAddTorus.mFourier k0).norm_coe_le_norm x)
    rwa [UnitAddTorus.mFourier_norm] at h1
  let x₀ : T3 := 0; let x₁ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
  have hφ_x₀ : φ x₀ = 1 := by simp [φ, x₀, k0, UnitAddTorus.mFourier_single]
  have hφ_x₁ : φ x₁ = -1 := by
    dsimp [φ, k0]
    rw [UnitAddTorus.mFourier_single,
      show x₁ 0 = ((1 / 2 : ℝ) : UnitAddCircle) from by
        simp [x₁, MeasureTheory.toUnitAddTorus_apply], fourier_coe_apply,
      show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ)) =
        Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
    simp
  let ε : ℝ := 1 / 2; let σ_t : T3 → ℝ := fun x ↦ 2 + φ x
  let σ_a : T3 → ℝ := fun x ↦ 1 + φ x / 2; let f : T3 → S2 → ℝ := fun x ω ↦ φ x + (ω : E3) 0
  let T : PeriodicPolyhedralPartition := uniformCubePartition 2 (by norm_num)
  have hσ_bds : ∀ x : T3, (1 ≤ σ_t x ∧ σ_t x ≤ 3) ∧ (1 / 2 ≤ σ_a x ∧ σ_a x ≤ 3 / 2) := fun x ↦ by
    have hx := abs_le.mp (hφ_abs x); dsimp [σ_t, σ_a]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hf_cont : Continuous (Function.uncurry f) :=
    (hφ_cont.comp continuous_fst).add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hf_bound : ∀ p : T3 × S2, ‖Function.uncurry f p‖ ≤ 2 := fun p ↦ by
    have hcoord : |(p.2 : E3) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.2.2] using
        PiLp.norm_apply_le (p.2 : E3) 0
    have hp := abs_le.mp (hφ_abs p.1); have hqc := abs_le.mp hcoord
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hmemTop : ∀ {g : T3 → ℝ} (C : ℝ), Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ C) →
      MemLp g ⊤ volume := fun C hg hbd ↦
    MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hbd x).1, (hbd x).2], (hbd x).2⟩)
  have hstand : RTEStandingAssumptions ε σ_t σ_a f :=
    { eps_pos := by norm_num
      eps_lt_one := by norm_num
      sigmaT_memLp_top := hmemTop 3 (continuous_const.add hφ_cont) fun x ↦
        ⟨by linarith [(hσ_bds x).1.1], (hσ_bds x).1.2⟩
      sigmaA_memLp_top := hmemTop (3 / 2) (continuous_const.add (hφ_cont.div_const 2)) fun x ↦
        ⟨by linarith [(hσ_bds x).2.1], (hσ_bds x).2.2⟩
      sigmaS_pos_bound := ⟨5 / 8, by norm_num, Filter.Eventually.of_forall fun x ↦ by
        simp only [sigmaScattEps_apply, ε]; linarith [(hσ_bds x).1.1, (hσ_bds x).2.2]⟩
      sigmaA_pos_bound := ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun x ↦ (hσ_bds x).2.1⟩
      source_memLp_two := MemLp.of_bound hf_cont.aestronglyMeasurable 2
        (Filter.Eventually.of_forall hf_bound) }
  let u_homog := dgSolution T .rectangular 1 (homogDeg 1) hstand (absFluxMat 1)
    (absFluxMat_posSemidef 1)
  let u_heter := dgSolution T .rectangular 1 (heterDeg 1) hstand (absFluxMat 1)
    (absFluxMat_posSemidef 1)
  let a₁ : Fin (pnDim 1) := l1Idx 1 le_rfl 2
  have ha₁_pos : ∀ y : T3, pnMomentF 1 f a₁ y = Real.sqrt (4 * Real.pi / 3) := fun y ↦ by
    rw [pnMomentF_def]
    have hcoord (ω : S2) : (ω : E3) 0 = Real.sqrt (4 * Real.pi / 3) * pnBasis 1 a₁ ω := by
      rw [coord_eq_sqrt_mul_sum_permMatP le_rfl 0 ω, Fin.sum_univ_three, permMatP_def]; simp [a₁]
    have h0 (ω : S2) : φ y = (φ y * Real.sqrt (4 * Real.pi)) * pnBasis 1 0 ω := by
      rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
      have hne : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    have hrew (ω : S2) : pnBasis 1 a₁ ω * f y ω =
        (φ y * Real.sqrt (4 * Real.pi)) * (pnBasis 1 a₁ ω * pnBasis 1 0 ω) +
          Real.sqrt (4 * Real.pi / 3) * (pnBasis 1 a₁ ω * pnBasis 1 a₁ ω) := by
      dsimp [f]; (conv_lhs => rw [h0 ω, hcoord ω]); ring
    have hint1 : Integrable (fun ω : S2 ↦ (φ y * Real.sqrt (4 * Real.pi)) *
        (pnBasis 1 a₁ ω * pnBasis 1 0 ω)) sphereMeas :=
      integrable_of_continuous_sphereMeas
        (continuous_const.mul ((pnBasis 1 a₁).continuous.mul (pnBasis 1 0).continuous))
    have hint2 : Integrable (fun ω : S2 ↦ Real.sqrt (4 * Real.pi / 3) *
        (pnBasis 1 a₁ ω * pnBasis 1 a₁ ω)) sphereMeas :=
      integrable_of_continuous_sphereMeas
        (continuous_const.mul ((pnBasis 1 a₁).continuous.mul (pnBasis 1 a₁).continuous))
    have ha₁_ne : a₁ ≠ 0 := l1Idx_ne_zero le_rfl 2
    have h01 : ∫ ω : S2, pnBasis 1 a₁ ω * pnBasis 1 0 ω ∂sphereMeas = 0 := by
      rw [integral_pnBasis_mul]; simp [ha₁_ne]
    have h11 : ∫ ω : S2, pnBasis 1 a₁ ω * pnBasis 1 a₁ ω ∂sphereMeas = 1 := by
      rw [integral_pnBasis_mul]; simp
    simp_rw [hrew]
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, h01, h11]; ring
  have hrhs_pos : ∀ (kDeg : ℕ → ℕ), ∃ v : BrokenPNPoly T .rectangular 1 kDeg,
      0 < dgRhs T .rectangular 1 kDeg ε f hstand.source_memLp_two v := fun kDeg ↦ by
    let onePoly : BrokenPoly T .rectangular (kDeg (modeDeg a₁)) :=
      ⟨fun _ ↦ ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular _ 1⟩⟩
    refine ⟨BrokenPNPoly.single a₁ onePoly, ?_⟩; rw [dgRhs_apply]
    have hdot (K : T.Cell) (x : E3) : (fun a ↦ pnMomentF 1 f a (toUnitAddTorus x)) ⬝ᵥ
        (BrokenPNPoly.single a₁ onePoly).evalVec K x = Real.sqrt (4 * Real.pi / 3) := by
      simp only [dotProduct, BrokenPNPoly.evalVec_apply]; rw [Finset.sum_eq_single a₁]
      · simp [ha₁_pos, onePoly]
      · intro b _ hba; simp [BrokenPNPoly.comp_single_of_ne hba]
      · intro hmem; exact absurd (Finset.mem_univ a₁) hmem
    have hsum : (∑ K : T.Cell, ∫ x in T.cellOpen K,
        (fun a ↦ pnMomentF 1 f a (toUnitAddTorus x)) ⬝ᵥ
          (BrokenPNPoly.single a₁ onePoly).evalVec K x) = Real.sqrt (4 * Real.pi / 3) := by
      have hcell (K : T.Cell) : (∫ x in T.cellOpen K,
          (fun a ↦ pnMomentF 1 f a (toUnitAddTorus x)) ⬝ᵥ
            (BrokenPNPoly.single a₁ onePoly).evalVec K x) =
          ∫ _x in T.cellOpen K, Real.sqrt (4 * Real.pi / 3) :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ hdot K x
      simp_rw [hcell]
      rw [T.sum_setIntegral_cellOpen_eq_unitCubeOpen
        (integrableOn_const (hs := by rw [volume_unitCubeOpen]; exact ENNReal.one_ne_top))]
      rw [setIntegral_const]; simp [Measure.real_def, volume_unitCubeOpen]
    rw [hsum]; have hpi : 0 < Real.pi := Real.pi_pos; positivity
  have hcard : 1 < Fintype.card T.Cell := by change 1 < Fintype.card (Fin 3 → Fin 2); simp
  have hmesh_lt : T.meshSize < 1 := by
    rw [meshSize_uniformCubePartition_eq (by norm_num)]
    have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  refine ⟨ε, σ_t, σ_a, f, T, hstand, u_homog, u_heter, ?_, ?_, ?_, hcard,
    meshSize_uniformCubePartition_pos (by norm_num), hmesh_lt, ?_, ?_,
    dgBilinear_dgSolution_eq T .rectangular 1 (homogDeg 1) hstand (absFluxMat 1)
      (absFluxMat_posSemidef 1),
    dgBilinear_dgSolution_eq T .rectangular 1 (heterDeg 1) hstand (absFluxMat 1)
      (absFluxMat_posSemidef 1)⟩
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_t] at h0 h1; linarith
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_a] at h0 h1; linarith
  · rintro ⟨c, hc⟩
    let ω₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    have h0 := hc x₀ ω₀; have h1 := hc x₁ ω₀; dsimp [f] at h0 h1; linarith
  · intro hu0; obtain ⟨v, hv⟩ := hrhs_pos (homogDeg 1)
    have hsol := dgBilinear_dgSolution_eq T .rectangular 1 (homogDeg 1) hstand (absFluxMat 1)
      (absFluxMat_posSemidef 1) v
    change dgBilinear T .rectangular 1 (homogDeg 1) ε σ_t σ_a
      hstand.sigmaT_memLp_top hstand.sigmaA_memLp_top (absFluxMat 1) u_homog v =
      dgRhs T .rectangular 1 (homogDeg 1) ε f hstand.source_memLp_two v at hsol
    rw [hu0, map_zero, zero_apply] at hsol; linarith
  · intro hu0; obtain ⟨v, hv⟩ := hrhs_pos (heterDeg 1)
    have hsol := dgBilinear_dgSolution_eq T .rectangular 1 (heterDeg 1) hstand (absFluxMat 1)
      (absFluxMat_posSemidef 1) v
    change dgBilinear T .rectangular 1 (heterDeg 1) ε σ_t σ_a
      hstand.sigmaT_memLp_top hstand.sigmaA_memLp_top (absFluxMat 1) u_heter v =
      dgRhs T .rectangular 1 (heterDeg 1) ε f hstand.source_memLp_two v at hsol
    rw [hu0, map_zero, zero_apply] at hsol; linarith

end StabilityAndWellPosedness

end Papers.arxiv_2404_10159

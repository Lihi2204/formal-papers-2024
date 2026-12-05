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
public import Papers.arxiv_2404_10159.HybridDGFV1D
public import Papers.arxiv_2404_10159.UniformCubeMesh

/-!
# Hybrid DG/FV Method in 3D (Section 4, Problem 4.2)

Formalizes the 3D hybrid DG/FV scheme (`prob:SH_DG^hyb`, `\eqref{eq:rte_dg}`,
`asymp.tex:545-555`) of `arXiv:2404.10159v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- 3D Fromm-reconstructed facet traces on `uniformCubePartition`, `hybridDGBilinear`, exact
  reduction to `dgBilinear` when higher-moment Fromm slopes vanish (and unconditionally on the
  $2 \times 2 \times 2$ periodic cube mesh), and a concrete nonzero unique-solution witness
  `exists_nondegenerate_hybrid3DProblem4_2_witness`.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 4: Problem 4.2 (`prob:SH_DG^hyb`, `\eqref{eq:rte_dg}`) in 3D -/

section Problem4_2

/-- Cell-constant scalar value of component `a` of `u` on cell `K` of `uniformCubePartition`. -/
def cubeCellVal {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) : ℝ :=
  ((u.comp a).cellPoly K : E3 → ℝ) 0

lemma cubeCellVal_def {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) :
    cubeCellVal hM u a K = ((u.comp a).cellPoly K : E3 → ℝ) 0 := by rfl

theorem cellPoly_eq_cubeCellVal {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    {a : Fin (pnDim N)} (ha : a ≠ 0) (K : (uniformCubePartition M hM).Cell) (x : E3) :
    ((u.comp a).cellPoly K : E3 → ℝ) x = cubeCellVal hM u a K := by
  have hdeg : heterDeg k₀ (modeDeg a) = 0 := by
    rw [heterDeg_apply, ite_eq_right_iff]
    intro h; exact absurd ((modeDeg_eq_zero_iff a).mp h) ha
  have hmem : ((u.comp a).cellPoly K : E3 → ℝ) ∈ localPolySpace .rectangular 0 := by
    rw [← hdeg]; exact ((u.comp a).cellPoly K).2
  obtain ⟨c, hc⟩ := exists_eq_const_of_mem_localPolySpace_zero hmem
  rw [cubeCellVal_def, hc]

/-- 3D periodic Fromm linear reconstruction on cell `K` for higher mode `a ≠ 0`
(`asymp.tex:547-555`). -/
def frommCubeRecon {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) (x : E3) : ℝ :=
  cubeCellVal hM u a K +
    ∑ c : Fin 3,
      ((cubeCellVal hM u a (cubePartnerCell M hM K c true) -
          cubeCellVal hM u a (cubePartnerCell M hM K c false)) / 4) *
        xi1D M (K c) (x c)

lemma frommCubeRecon_def {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) (x : E3) :
    frommCubeRecon hM u a K x =
      cubeCellVal hM u a K +
        ∑ c : Fin 3,
          ((cubeCellVal hM u a (cubePartnerCell M hM K c true) -
              cubeCellVal hM u a (cubePartnerCell M hM K c false)) / 4) *
            xi1D M (K c) (x c) := by rfl

private lemma frommCubeRecon_add {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) (x : E3) :
    frommCubeRecon hM (u + v) a K x =
      frommCubeRecon hM u a K x + frommCubeRecon hM v a K x := by
  let K' : Fin 3 → Fin M := K
  have hval (L : (uniformCubePartition M hM).Cell) :
      cubeCellVal hM (u + v) a L = cubeCellVal hM u a L + cubeCellVal hM v a L := by
    simp [cubeCellVal_def, comp_add, cellPoly_add]
  have hval' (c : Fin 3) (b : Bool) : cubeCellVal hM (u + v) a (cubePartnerCell M hM K' c b) =
      cubeCellVal hM u a (cubePartnerCell M hM K' c b) +
        cubeCellVal hM v a (cubePartnerCell M hM K' c b) := hval _
  have hsum : (∑ c : Fin 3,
      ((cubeCellVal hM (u + v) a (cubePartnerCell M hM K' c true) -
          cubeCellVal hM (u + v) a (cubePartnerCell M hM K' c false)) / 4) *
        xi1D M (K' c) (x c)) =
      (∑ c : Fin 3,
        ((cubeCellVal hM u a (cubePartnerCell M hM K' c true) -
            cubeCellVal hM u a (cubePartnerCell M hM K' c false)) / 4) *
          xi1D M (K' c) (x c)) +
      (∑ c : Fin 3,
        ((cubeCellVal hM v a (cubePartnerCell M hM K' c true) -
            cubeCellVal hM v a (cubePartnerCell M hM K' c false)) / 4) *
          xi1D M (K' c) (x c)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hval' c true, hval' c false]; ring
  rw [frommCubeRecon_def, frommCubeRecon_def, frommCubeRecon_def, hval]
  change cubeCellVal hM u a K + cubeCellVal hM v a K + _ = _
  rw [hsum]; ring

private lemma frommCubeRecon_smul {M : ℕ} (hM : 0 < M) {N k₀ : ℕ} (r : ℝ)
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (a : Fin (pnDim N)) (K : (uniformCubePartition M hM).Cell) (x : E3) :
    frommCubeRecon hM (r • u) a K x = r * frommCubeRecon hM u a K x := by
  let K' : Fin 3 → Fin M := K
  have hval (L : (uniformCubePartition M hM).Cell) :
      cubeCellVal hM (r • u) a L = r * cubeCellVal hM u a L := by
    simp [cubeCellVal_def, comp_smul, cellPoly_smul]
  have hval' (c : Fin 3) (b : Bool) : cubeCellVal hM (r • u) a (cubePartnerCell M hM K' c b) =
      r * cubeCellVal hM u a (cubePartnerCell M hM K' c b) := hval _
  have hsum : (∑ c : Fin 3,
      ((cubeCellVal hM (r • u) a (cubePartnerCell M hM K' c true) -
          cubeCellVal hM (r • u) a (cubePartnerCell M hM K' c false)) / 4) *
        xi1D M (K' c) (x c)) =
      r * ∑ c : Fin 3,
        ((cubeCellVal hM u a (cubePartnerCell M hM K' c true) -
            cubeCellVal hM u a (cubePartnerCell M hM K' c false)) / 4) *
          xi1D M (K' c) (x c) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hval' c true, hval' c false]; ring
  rw [frommCubeRecon_def, frommCubeRecon_def, hval]
  change r * cubeCellVal hM u a K + _ = _
  rw [hsum]; ring

/-- Hybrid 3D inside facet trace vector `u⁻` on `uniformCubePartition`. -/
def frommCubeTraceMinusVec {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) : Fin (pnDim N) → ℝ :=
  fun a ↦ if a = 0 then traceMinus (u.comp 0) K j x else frommCubeRecon hM u a K x

/-- Hybrid 3D outside periodic facet trace vector `u⁺` on `uniformCubePartition`. -/
def frommCubeTracePlusVec {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) : Fin (pnDim N) → ℝ :=
  fun a ↦ if a = 0 then tracePlus (u.comp 0) K j x
    else frommCubeRecon hM u a ((uniformCubePartition M hM).partner K j).1
      (x + intShiftE3 ((uniformCubePartition M hM).shift K j))

/-- Hybrid 3D Fromm-reconstructed facet average vector `{{u}}`. -/
def frommCubeFacetAvgVec {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) : Fin (pnDim N) → ℝ :=
  (1 / 2 : ℝ) • (frommCubeTracePlusVec hM u K j x + frommCubeTraceMinusVec hM u K j x)

/-- Hybrid 3D Fromm-reconstructed facet jump vector `[[u]]`. -/
def frommCubeFacetJumpVec {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) : Fin (pnDim N) → ℝ :=
  frommCubeTracePlusVec hM u K j x - frommCubeTraceMinusVec hM u K j x

@[simp] theorem frommCubeTraceMinusVec_apply {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    frommCubeTraceMinusVec hM u K j x a =
      if a = 0 then traceMinus (u.comp 0) K j x else frommCubeRecon hM u a K x := by rfl

@[simp] theorem frommCubeTracePlusVec_apply {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    frommCubeTracePlusVec hM u K j x a =
      if a = 0 then tracePlus (u.comp 0) K j x
      else frommCubeRecon hM u a ((uniformCubePartition M hM).partner K j).1
        (x + intShiftE3 ((uniformCubePartition M hM).shift K j)) := by rfl

@[simp] theorem frommCubeFacetAvgVec_apply {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    frommCubeFacetAvgVec hM u K j x a = (1 / 2 : ℝ) *
      (frommCubeTracePlusVec hM u K j x a + frommCubeTraceMinusVec hM u K j x a) := by
  simp [frommCubeFacetAvgVec]

@[simp] theorem frommCubeFacetJumpVec_apply {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    frommCubeFacetJumpVec hM u K j x a =
      frommCubeTracePlusVec hM u K j x a - frommCubeTraceMinusVec hM u K j x a := by
  simp [frommCubeFacetJumpVec]

@[simp] theorem frommCubeFacetAvgVec_add {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) :
    frommCubeFacetAvgVec hM (u + v) K j x =
      frommCubeFacetAvgVec hM u K j x + frommCubeFacetAvgVec hM v K j x := by
  ext a; by_cases ha : a = 0 <;> simp [ha, comp_add, frommCubeRecon_add] <;> ring

@[simp] theorem frommCubeFacetAvgVec_smul {M : ℕ} (hM : 0 < M) {N k₀ : ℕ} (c : ℝ)
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) :
    frommCubeFacetAvgVec hM (c • u) K j x = c • frommCubeFacetAvgVec hM u K j x := by
  ext a; by_cases ha : a = 0 <;> simp [ha, comp_smul, frommCubeRecon_smul] <;> ring

@[simp] theorem frommCubeFacetJumpVec_add {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) :
    frommCubeFacetJumpVec hM (u + v) K j x =
      frommCubeFacetJumpVec hM u K j x + frommCubeFacetJumpVec hM v K j x := by
  ext a; by_cases ha : a = 0 <;> simp [ha, comp_add, frommCubeRecon_add] <;> ring

@[simp] theorem frommCubeFacetJumpVec_smul {M : ℕ} (hM : 0 < M) {N k₀ : ℕ} (c : ℝ)
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell)
    (j : (uniformCubePartition M hM).facetIdx K) (x : E3) :
    frommCubeFacetJumpVec hM (c • u) K j x = c • frommCubeFacetJumpVec hM u K j x := by
  ext a; by_cases ha : a = 0 <;> simp [ha, comp_smul, frommCubeRecon_smul] <;> ring

private lemma integrableOn_upwindVec {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) (avg jmp : E3 → Fin (pnDim N) → ℝ)
    (havg : ∀ a, Continuous fun x ↦ avg x a) (hjmp : ∀ a, Continuous fun x ↦ jmp x a)
    (v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell) (j : (uniformCubePartition M hM).facetIdx K) :
    IntegrableOn (fun x : E3 ↦
      upwindFlux N D ((uniformCubePartition M hM).normal K j) (avg x) (jmp x) ⬝ᵥ
        v.traceMinusVec K j x)
      ((uniformCubePartition M hM).facet K j) μHE[2] := by
  let T := uniformCubePartition M hM
  have hfin : (μHE[2] : Measure E3) (T.facet K j) < ⊤ := by
    simpa [PeriodicPolyhedralPartition.facet_def, finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (T.normal_unit K) (T.threshold K)
        (T.cellOpen_isBounded K) j
  have hcont : Continuous fun x : E3 ↦
      upwindFlux N D (T.normal K j) (avg x) (jmp x) ⬝ᵥ v.traceMinusVec K j x := by
    refine continuous_finsetSum _ fun a _ ↦ Continuous.mul ?_ (by
      simpa only [BrokenPNPoly.traceMinusVec_apply] using continuous_traceMinus (v.comp a) K j)
    simp_rw [upwindFlux_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (havg b))).sub
      (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (hjmp b)))
  obtain ⟨B, hB⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hcont.continuousOn
  exact IntegrableOn.of_bound hfin hcont.aestronglyMeasurable B
    (ae_restrict_of_forall_mem (T.measurableSet_facet K j) fun x hx ↦
      hB x (T.facet_subset_cellClosed K j hx))

private lemma integrableOn_hybridFacet {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell) (j : (uniformCubePartition M hM).facetIdx K) :
    IntegrableOn (fun x : E3 ↦
      upwindFlux N D ((uniformCubePartition M hM).normal K j)
        (frommCubeFacetAvgVec hM u K j x) (frommCubeFacetJumpVec hM u K j x) ⬝ᵥ
          v.traceMinusVec K j x)
      ((uniformCubePartition M hM).facet K j) μHE[2] := by
  have hrec (a K') : Continuous (frommCubeRecon hM u a K') := by
    change Continuous (fun x ↦ frommCubeRecon hM u a K' x)
    simp_rw [frommCubeRecon_def]
    exact continuous_const.add (continuous_finsetSum _ fun c _ ↦
      continuous_const.mul ((continuous_xi1D M _).comp (EuclideanSpace.proj (𝕜 := ℝ) c).continuous))
  have htm (a) : Continuous fun x ↦ frommCubeTraceMinusVec hM u K j x a := by
    by_cases ha : a = 0 <;> simp only [frommCubeTraceMinusVec_apply, ha, ↓reduceIte]
    · exact continuous_traceMinus (u.comp 0) K j
    · exact hrec a K
  have htp (a) : Continuous fun x ↦ frommCubeTracePlusVec hM u K j x a := by
    by_cases ha : a = 0 <;> simp only [frommCubeTracePlusVec_apply, ha, ↓reduceIte]
    · exact continuous_tracePlus (u.comp 0) K j
    · exact (hrec a _).comp (continuous_id.add continuous_const)
  exact integrableOn_upwindVec hM D _ _
    (fun a ↦ by
      simp_rw [frommCubeFacetAvgVec_apply]
      exact continuous_const.mul ((htp a).add (htm a)))
    (fun a ↦ by simp_rw [frommCubeFacetJumpVec_apply]; exact (htp a).sub (htm a)) v K j

private lemma integrableOn_dgFacet {M : ℕ} (hM : 0 < M) {N k₀ : ℕ}
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀))
    (K : (uniformCubePartition M hM).Cell) (j : (uniformCubePartition M hM).facetIdx K) :
    IntegrableOn (fun x : E3 ↦
      upwindFlux N D ((uniformCubePartition M hM).normal K j)
        (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ v.traceMinusVec K j x)
      ((uniformCubePartition M hM).facet K j) μHE[2] :=
  integrableOn_upwindVec hM D _ _
    (fun a ↦ by simpa using continuous_facetAvg (u.comp a) K j)
    (fun a ↦ by simpa using continuous_facetJump (u.comp a) K j) v K j

private lemma sum_facet_int_add {M : ℕ} (hM : 0 < M)
    (f₁ f₂ : ∀ (K : (uniformCubePartition M hM).Cell),
      (uniformCubePartition M hM).facetIdx K → E3 → ℝ)
    (h1 : ∀ K j, IntegrableOn (f₁ K j) ((uniformCubePartition M hM).facet K j) μHE[2])
    (h2 : ∀ K j, IntegrableOn (f₂ K j) ((uniformCubePartition M hM).facet K j) μHE[2]) :
    (∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j, (f₁ K j x + f₂ K j x) ∂μHE[2]) =
      (∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j, f₁ K j x ∂μHE[2]) +
      (∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j, f₂ K j x ∂μHE[2]) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ integral_add (h1 K j) (h2 K j)

private def hybridDGBilinearLM {M : ℕ} (hM : 0 < M) (N k₀ : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) :
    BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀) →ₗ[ℝ]
      BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀) →ₗ[ℝ] ℝ :=
  let hfn := fun u v ↦
    (∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j,
      upwindFlux N D ((uniformCubePartition M hM).normal K j)
        (frommCubeFacetAvgVec hM u K j x) (frommCubeFacetJumpVec hM u K j x) ⬝ᵥ
          v.traceMinusVec K j x ∂μHE[2]) +
    (dgBilinear (uniformCubePartition M hM) .rectangular N (heterDeg k₀) ε σ_t σ_a
        hσ_t hσ_a D u v -
      ∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j,
        upwindFlux N D ((uniformCubePartition M hM).normal K j)
          (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ v.traceMinusVec K j x ∂μHE[2])
  { toFun := fun u ↦
      { toFun := hfn u
        map_add' := fun v₁ v₂ ↦ by
          dsimp only [hfn]; simp only [map_add, BrokenPNPoly.traceMinusVec_add, dotProduct_add]
          rw [sum_facet_int_add hM _ _ (fun K j ↦ integrableOn_hybridFacet hM D u v₁ K j)
              (fun K j ↦ integrableOn_hybridFacet hM D u v₂ K j),
            sum_facet_int_add hM _ _ (fun K j ↦ integrableOn_dgFacet hM D u v₁ K j)
              (fun K j ↦ integrableOn_dgFacet hM D u v₂ K j)]; ring
        map_smul' := fun c v ↦ by
          dsimp only [hfn, RingHom.id_apply]
          simp only [map_smul, smul_eq_mul, BrokenPNPoly.traceMinusVec_smul, dotProduct_smul,
            integral_const_mul, ← Finset.mul_sum]; ring }
    map_add' := fun u₁ u₂ ↦ by
      ext v; dsimp only [hfn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      simp only [map_add, add_apply, frommCubeFacetAvgVec_add, frommCubeFacetJumpVec_add,
        BrokenPNPoly.facetAvgVec_add, BrokenPNPoly.facetJumpVec_add, upwindFlux_add, add_dotProduct]
      rw [sum_facet_int_add hM _ _ (fun K j ↦ integrableOn_hybridFacet hM D u₁ v K j)
          (fun K j ↦ integrableOn_hybridFacet hM D u₂ v K j),
        sum_facet_int_add hM _ _ (fun K j ↦ integrableOn_dgFacet hM D u₁ v K j)
          (fun K j ↦ integrableOn_dgFacet hM D u₂ v K j)]; ring
    map_smul' := fun c u ↦ by
      ext v; dsimp only [hfn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        RingHom.id_apply]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        frommCubeFacetAvgVec_smul, frommCubeFacetJumpVec_smul, BrokenPNPoly.facetAvgVec_smul,
        BrokenPNPoly.facetJumpVec_smul, upwindFlux_smul, smul_dotProduct, integral_const_mul,
        ← Finset.mul_sum]; ring }

/-- Hybrid 3D DG/FV bilinear form `\eqref{eq:rte_dg}` (`prob:SH_DG^hyb`, `asymp.tex:547-555`) on
`BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)`. -/
def hybridDGBilinear {M : ℕ} (hM : 0 < M) (N k₀ : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ) :
    BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀) →L[ℝ]
      BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀) →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (hybridDGBilinearLM hM N k₀ ε σ_t σ_a hσ_t hσ_a D)).toContinuousLinearMap

@[simp] theorem hybridDGBilinear_apply {M : ℕ} (hM : 0 < M) (N k₀ : ℕ) (ε : ℝ)
    (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)) :
    hybridDGBilinear hM N k₀ ε σ_t σ_a hσ_t hσ_a D u v =
      (∑ K, ∑ j, ∫ x in (uniformCubePartition M hM).facet K j,
        upwindFlux N D ((uniformCubePartition M hM).normal K j)
          (frommCubeFacetAvgVec hM u K j x) (frommCubeFacetJumpVec hM u K j x) ⬝ᵥ
            v.traceMinusVec K j x ∂μHE[2]) -
      (∑ K, ∑ i : Fin 3, ∫ x in (uniformCubePartition M hM).cellOpen K,
        (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ v.partialDerivVec i K x) +
      (∑ K, ∫ x in (uniformCubePartition M hM).cellOpen K,
        (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec
          (u.evalVec K x) ⬝ᵥ v.evalVec K x) := by
  change hybridDGBilinearLM hM N k₀ ε σ_t σ_a hσ_t hσ_a D u v = _
  dsimp [hybridDGBilinearLM]; rw [dgBilinear_apply]; ring

/-- Solution predicate for **Problem 4.2 (`prob:SH_DG^hyb`)** (`asymp.tex:547-555`). -/
def IsHybrid3DProblem4_2Solution {M : ℕ} (hM : 0 < M) (N k₀ : ℕ) (ε : ℝ)
    (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (f : T3 → S2 → ℝ) (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)) : Prop :=
  ∀ v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀),
    hybridDGBilinear hM N k₀ ε σ_t σ_a hσ_t hσ_a (absFluxMat N) u v =
      dgRhs (uniformCubePartition M hM) .rectangular N (heterDeg k₀) ε f hf v

lemma isHybrid3DProblem4_2Solution_iff {M : ℕ} (hM : 0 < M) (N k₀ : ℕ) (ε : ℝ)
    (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (f : T3 → S2 → ℝ) (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)) :
    IsHybrid3DProblem4_2Solution hM N k₀ ε σ_t σ_a hσ_t hσ_a f hf u ↔
      ∀ v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀),
        hybridDGBilinear hM N k₀ ε σ_t σ_a hσ_t hσ_a (absFluxMat N) u v =
          dgRhs (uniformCubePartition M hM) .rectangular N (heterDeg k₀) ε f hf v := Iff.rfl

/-- Exact equivalence between `hybridDGBilinear` and `dgBilinear` whenever the Fromm-reconstructed
higher-moment slopes vanish across all cell axes. -/
theorem hybridDGBilinear_eq_dgBilinear_of_frommSlope_eq_zero {M : ℕ} (hM : 0 < M)
    {N k₀ : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume)
    (hσ_a : MemLp σ_a ⊤ volume) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    {u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)}
    (hslope : ∀ a : Fin (pnDim N), a ≠ 0 →
      ∀ (K : Fin 3 → Fin M) (c : Fin 3),
        cubeCellVal hM u a (cubePartnerCell M hM K c true) =
          cubeCellVal hM u a (cubePartnerCell M hM K c false))
    (v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)) :
    hybridDGBilinear hM N k₀ ε σ_t σ_a hσ_t hσ_a D u v =
      dgBilinear (uniformCubePartition M hM) .rectangular N (heterDeg k₀) ε σ_t σ_a
        hσ_t hσ_a D u v := by
  have hrecon (a : Fin (pnDim N)) (ha : a ≠ 0) (K : (uniformCubePartition M hM).Cell) (x : E3) :
      frommCubeRecon hM u a K x = ((u.comp a).cellPoly K : E3 → ℝ) x := by
    rw [frommCubeRecon_def, cellPoly_eq_cubeCellVal hM u ha K x]
    rw [Finset.sum_eq_zero fun c _ ↦ by rw [hslope a ha K c, sub_self, zero_div, zero_mul],
      add_zero]
  have htm (K j x) : frommCubeTraceMinusVec hM u K j x = u.traceMinusVec K j x := by
    ext a; by_cases ha : a = 0
    · subst ha; simp [frommCubeTraceMinusVec_apply, BrokenPNPoly.traceMinusVec_apply]
    · simp [frommCubeTraceMinusVec_apply, BrokenPNPoly.traceMinusVec_apply, ha,
        hrecon a ha K x, traceMinus_def]
  have htp (K j x) : frommCubeTracePlusVec hM u K j x = u.tracePlusVec K j x := by
    ext a; by_cases ha : a = 0
    · subst ha; simp [frommCubeTracePlusVec_apply, BrokenPNPoly.tracePlusVec_apply]
    · simp [frommCubeTracePlusVec_apply, BrokenPNPoly.tracePlusVec_apply, ha,
        hrecon a ha _ _, tracePlus_def]
  have havg (K j x) : frommCubeFacetAvgVec hM u K j x = u.facetAvgVec K j x := by
    ext a; rw [frommCubeFacetAvgVec_apply, congrFun (htp K j x) a, congrFun (htm K j x) a,
      BrokenPNPoly.facetAvgVec_apply, facetAvg_def, BrokenPNPoly.tracePlusVec_apply,
      BrokenPNPoly.traceMinusVec_apply]
  have hjmp (K j x) : frommCubeFacetJumpVec hM u K j x = u.facetJumpVec K j x := by
    ext a; rw [frommCubeFacetJumpVec_apply, congrFun (htp K j x) a, congrFun (htm K j x) a,
      BrokenPNPoly.facetJumpVec_apply, facetJump_def, BrokenPNPoly.tracePlusVec_apply,
      BrokenPNPoly.traceMinusVec_apply]
  rw [hybridDGBilinear_apply, dgBilinear_apply]; simp_rw [havg, hjmp]

/-- Exact equivalence with `dgBilinear` whenever higher-moment cell values are constant across
neighboring cells along every coordinate axis. -/
theorem hybridDGBilinear_eq_dgBilinear_of_const {M : ℕ} (hM : 0 < M)
    {N k₀ : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ) (hσ_t : MemLp σ_t ⊤ volume)
    (hσ_a : MemLp σ_a ⊤ volume) (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    {u : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)}
    (hconst : ∀ a : Fin (pnDim N), a ≠ 0 →
      ∀ (K₁ K₂ : (uniformCubePartition M hM).Cell) (x : E3),
        ((u.comp a).cellPoly K₁ : E3 → ℝ) x = ((u.comp a).cellPoly K₂ : E3 → ℝ) x)
    (v : BrokenPNPoly (uniformCubePartition M hM) .rectangular N (heterDeg k₀)) :
    hybridDGBilinear hM N k₀ ε σ_t σ_a hσ_t hσ_a D u v =
      dgBilinear (uniformCubePartition M hM) .rectangular N (heterDeg k₀) ε σ_t σ_a
        hσ_t hσ_a D u v :=
  hybridDGBilinear_eq_dgBilinear_of_frommSlope_eq_zero hM ε σ_t σ_a hσ_t hσ_a D
    (fun a ha _ _ ↦ hconst a ha _ _ 0) v

private lemma cubePartnerCell_two_true_eq_false (K : Fin 3 → Fin 2) (c : Fin 3) :
    cubePartnerCell 2 (by norm_num) K c true = cubePartnerCell 2 (by norm_num) K c false := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  have hchar (b : Bool) (d : Fin 3) :
      (cubePartnerCell 2 h2 K c b d : ℤ) = if d = c then 1 - (K c : ℤ) else (K d : ℤ) := by
    let P := cubePartnerCell 2 h2 K c b
    let x : E3 := WithLp.toLp 2 fun d' : Fin 3 ↦
      if d' = c then (if b then ((K c : ℝ) + 1) / 2 else (K c : ℝ) / 2)
      else ((K d' : ℝ) + 1 / 2) / 2
    have hx_mem : x ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold 2 K) (c, b) := by
      rw [mem_cubeFacet_iff h2]; refine ⟨fun d' ↦ ?_, by simp [x]⟩
      by_cases hd : d' = c
      · subst hd; simp only [x, ↓reduceIte]; cases b <;> dsimp
        · exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by norm_num)⟩
        · exact ⟨div_le_div_of_nonneg_right (by linarith) (by norm_num), le_rfl⟩
      · simp only [x, hd, ↓reduceIte]
        exact ⟨div_le_div_of_nonneg_right (by linarith) (by norm_num),
          div_le_div_of_nonneg_right (by linarith) (by norm_num)⟩
    have hy_mem := cubeFacet_partner_mapsTo h2 K (c, b) hx_mem
    rw [mem_cubeFacet_iff h2] at hy_mem
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte]
      have hyc := hy_mem.2; simp only [PiLp.add_apply, intShiftE3_apply, x, ↓reduceIte] at hyc
      have hK0 : (0 : ℤ) ≤ (K d : ℤ) := Int.natCast_nonneg _
      have hK2 : (K d : ℤ) < 2 := Int.ofNat_lt.mpr (K d).isLt
      have hP0 : (0 : ℤ) ≤ (P d : ℤ) := Int.natCast_nonneg _
      have hP2 : (P d : ℤ) < 2 := Int.ofNat_lt.mpr (P d).isLt
      let n : ℤ := cubeShift 2 K d b d
      have hZ : (2 : ℤ) * n + (if b then (K d : ℤ) + 1 else (K d : ℤ)) =
          if !b then (P d : ℤ) + 1 else (P d : ℤ) := by
        rw [← @Int.cast_inj ℝ _]; push_cast
        cases b <;>
          simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hyc ⊢ <;>
          linarith
      cases b <;>
        simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hZ <;>
        dsimp only [P] at hZ hP0 hP2 <;> omega
    · simp only [hdc, ↓reduceIte]
      have hyd := hy_mem.1 d
      simp only [PiLp.add_apply, intShiftE3_apply, x, hdc, ↓reduceIte] at hyd
      have hK0 : (0 : ℤ) ≤ (K d : ℤ) := Int.natCast_nonneg _
      have hK2 : (K d : ℤ) < 2 := Int.ofNat_lt.mpr (K d).isLt
      have hP0 : (0 : ℤ) ≤ (P d : ℤ) := Int.natCast_nonneg _
      have hP2 : (P d : ℤ) < 2 := Int.ofNat_lt.mpr (P d).isLt
      let n : ℤ := cubeShift 2 K c b d
      have h1 : (2 : ℤ) * (P d : ℤ) ≤ 2 * (K d : ℤ) + 1 + 4 * n := by
        rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [hyd.1]
      have h2' : 2 * (K d : ℤ) + 1 + 4 * n ≤ 2 * (P d : ℤ) + 2 := by
        rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [hyd.2]
      dsimp only [P] at h1 h2' hP0 hP2; omega
  funext d; exact Fin.ext (by exact_mod_cast (hchar true d).trans (hchar false d).symm)

/-- On the $2 \times 2 \times 2$ uniform cube mesh, periodic opposite neighbors coincide, so
`hybridDGBilinear` reduces unconditionally to `dgBilinear`. -/
theorem hybridDGBilinear_two_eq_dgBilinear {N k₀ : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (u v : BrokenPNPoly (uniformCubePartition 2 (by norm_num)) .rectangular N (heterDeg k₀)) :
    hybridDGBilinear (by norm_num) N k₀ ε σ_t σ_a hσ_t hσ_a D u v =
      dgBilinear (uniformCubePartition 2 (by norm_num)) .rectangular N (heterDeg k₀)
        ε σ_t σ_a hσ_t hσ_a D u v :=
  hybridDGBilinear_eq_dgBilinear_of_frommSlope_eq_zero (by norm_num) ε σ_t σ_a hσ_t hσ_a D
    (fun a _ K c ↦ by rw [cubePartnerCell_two_true_eq_false K c]) v

/-- Well-posedness (`∃! u`) and concrete non-degenerate nonzero witness for **Problem 4.2** on the
$2 \times 2 \times 2$ periodic cube mesh (`N = 1, k₀ = 1`). -/
theorem exists_nondegenerate_hybrid3DProblem4_2_witness :
    ∃ (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
      (h : RTEStandingAssumptions ε σ_t σ_a f)
      (u : BrokenPNPoly (uniformCubePartition 2 (by norm_num)) .rectangular 1 (heterDeg 1)),
      (¬ ∃ c : ℝ, ∀ x, σ_t x = c) ∧ (¬ ∃ c : ℝ, ∀ x, σ_a x = c) ∧
      (¬ ∃ c : ℝ, ∀ x ω, f x ω = c) ∧ u ≠ 0 ∧
      IsHybrid3DProblem4_2Solution (by norm_num) 1 1 ε σ_t σ_a
        h.sigmaT_memLp_top h.sigmaA_memLp_top f h.source_memLp_two u ∧
      ∀ u' : BrokenPNPoly (uniformCubePartition 2 (by norm_num)) .rectangular 1 (heterDeg 1),
        IsHybrid3DProblem4_2Solution (by norm_num) 1 1 ε σ_t σ_a
          h.sigmaT_memLp_top h.sigmaA_memLp_top f h.source_memLp_two u' → u' = u := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  let k0 : Fin 3 → ℤ := Pi.single 0 1
  let φ : T3 → ℝ := fun x ↦ (UnitAddTorus.mFourier k0 x).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (UnitAddTorus.mFourier k0).continuous
  have hφ_abs (x : T3) : |φ x| ≤ 1 := by
    have h1 := (Complex.abs_re_le_norm (UnitAddTorus.mFourier k0 x)).trans
      ((UnitAddTorus.mFourier k0).norm_coe_le_norm x)
    rwa [UnitAddTorus.mFourier_norm] at h1
  let x₀ : T3 := 0; let x₁ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
  have hφ_x₀ : φ x₀ = 1 := by simp [φ, x₀, k0, UnitAddTorus.mFourier_single]
  have hφ_x₁ : φ x₁ = -1 := by
    dsimp [φ, k0]
    rw [UnitAddTorus.mFourier_single, show x₁ 0 = ((1 / 2 : ℝ) : UnitAddCircle) from by
        simp [x₁, MeasureTheory.toUnitAddTorus_apply], fourier_coe_apply,
      show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ)) =
        Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
    simp
  let ε : ℝ := 1 / 2; let σ_t : T3 → ℝ := fun x ↦ 2 + φ x
  let σ_a : T3 → ℝ := fun x ↦ 1 + φ x / 2; let f : T3 → S2 → ℝ := fun x ω ↦ φ x + (ω : E3) 0
  have hσ_bds (x : T3) : (1 ≤ σ_t x ∧ σ_t x ≤ 3) ∧ (1 / 2 ≤ σ_a x ∧ σ_a x ≤ 3 / 2) := by
    have hx := abs_le.mp (hφ_abs x); dsimp only [σ_t, σ_a]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hf_cont : Continuous (Function.uncurry f) :=
    (hφ_cont.comp continuous_fst).add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hf_bound (p : T3 × S2) : ‖Function.uncurry f p‖ ≤ 2 := by
    have hcoord : |(p.2 : E3) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.2.2] using
        PiLp.norm_apply_le (p.2 : E3) 0
    have hp := abs_le.mp (hφ_abs p.1); have hqc := abs_le.mp hcoord
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hmemTop : ∀ {g : T3 → ℝ} (C : ℝ), Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ C) →
      MemLp g ⊤ volume := fun C hg hbd ↦
    MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hbd x).1, (hbd x).2], (hbd x).2⟩)
  let hstand : RTEStandingAssumptions ε σ_t σ_a f :=
    { eps_pos := by norm_num, eps_lt_one := by norm_num
      sigmaT_memLp_top := hmemTop 3 (continuous_const.add hφ_cont) fun x ↦
        ⟨by linarith [(hσ_bds x).1.1], (hσ_bds x).1.2⟩
      sigmaA_memLp_top := hmemTop (3 / 2) (continuous_const.add (hφ_cont.div_const 2)) fun x ↦
        ⟨by linarith [(hσ_bds x).2.1], (hσ_bds x).2.2⟩
      sigmaS_pos_bound := ⟨5 / 8, by norm_num, Filter.Eventually.of_forall fun x ↦ by
        simp only [sigmaScattEps_apply, ε]; linarith [(hσ_bds x).1.1, (hσ_bds x).2.2]⟩
      sigmaA_pos_bound := ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun x ↦ (hσ_bds x).2.1⟩
      source_memLp_two := MemLp.of_bound hf_cont.aestronglyMeasurable 2
        (Filter.Eventually.of_forall hf_bound) }
  let T := uniformCubePartition 2 (by norm_num)
  obtain ⟨u, hu_dg, hu_uniq⟩ := existsUnique_SH_DG_heter T .rectangular 1 1 le_rfl hstand
  have hu_hyb : IsHybrid3DProblem4_2Solution (by norm_num) 1 1 ε σ_t σ_a
      hstand.sigmaT_memLp_top hstand.sigmaA_memLp_top f hstand.source_memLp_two u := fun v ↦ by
    rw [hybridDGBilinear_two_eq_dgBilinear]; exact hu_dg v
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    let a₁ : Fin (pnDim 1) := l1Idx 1 le_rfl 2
    let v : BrokenPNPoly T .rectangular 1 (heterDeg 1) := BrokenPNPoly.single a₁
      ⟨fun _ ↦ ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular _ 1⟩⟩
    have ha₁ : a₁ ≠ 0 := l1Idx_ne_zero le_rfl 2
    have ha₁_pos (y : T3) : pnMomentF 1 f a₁ y = Real.sqrt (4 * Real.pi / 3) := by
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
      have h01 : ∫ ω : S2, pnBasis 1 a₁ ω * pnBasis 1 0 ω ∂sphereMeas = 0 := by
        rw [integral_pnBasis_mul]; simp [ha₁]
      have h11 : ∫ ω : S2, pnBasis 1 a₁ ω * pnBasis 1 a₁ ω ∂sphereMeas = 1 := by
        rw [integral_pnBasis_mul]; simp
      have hi1 : Integrable (fun ω : S2 ↦ (φ y * Real.sqrt (4 * Real.pi)) *
          (pnBasis 1 a₁ ω * pnBasis 1 0 ω)) sphereMeas :=
        integrable_of_continuous_sphereMeas (continuous_const.mul
          ((pnBasis 1 a₁).continuous.mul (pnBasis 1 0).continuous))
      have hi2 : Integrable (fun ω : S2 ↦ Real.sqrt (4 * Real.pi / 3) *
          (pnBasis 1 a₁ ω * pnBasis 1 a₁ ω)) sphereMeas :=
        integrable_of_continuous_sphereMeas (continuous_const.mul
          ((pnBasis 1 a₁).continuous.mul (pnBasis 1 a₁).continuous))
      simp_rw [hrew]
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, h01, h11]; ring
    have hv_ne : dgRhs T .rectangular 1 (heterDeg 1) ε f hstand.source_memLp_two v ≠ 0 := by
      have hdot (K : T.Cell) (x : E3) : (fun a ↦ pnMomentF 1 f a (toUnitAddTorus x)) ⬝ᵥ
          v.evalVec K x = Real.sqrt (4 * Real.pi / 3) := by
        simp only [dotProduct, BrokenPNPoly.evalVec_apply]; rw [Finset.sum_eq_single a₁]
        · simp [v, ha₁_pos]
        · intro b _ hb; simp [v, BrokenPNPoly.comp_single_of_ne hb]
        · intro hmem; exact absurd (Finset.mem_univ a₁) hmem
      rw [dgRhs_apply]
      have hcell (K : T.Cell) : ∫ x in T.cellOpen K,
          (fun a ↦ pnMomentF 1 f a (toUnitAddTorus x)) ⬝ᵥ v.evalVec K x =
          ∫ _x in T.cellOpen K, Real.sqrt (4 * Real.pi / 3) :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ hdot K x
      simp_rw [hcell]
      rw [T.sum_setIntegral_cellOpen_eq_unitCubeOpen
        (integrableOn_const (hs := by rw [volume_unitCubeOpen]; exact ENNReal.one_ne_top)),
        setIntegral_const]
      simp only [Measure.real_def, volume_unitCubeOpen, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    have h0 := hu_dg v; rw [hu0, map_zero, zero_apply] at h0; exact hv_ne h0.symm
  refine ⟨ε, σ_t, σ_a, f, hstand, u, ?_, ?_, ?_, hu_ne, hu_hyb, fun u' hu' ↦ ?_⟩
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_t] at h0 h1; linarith
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_a] at h0 h1; linarith
  · rintro ⟨c, hc⟩
    let ω₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    have h0 := hc x₀ ω₀; have h1 := hc x₁ ω₀; dsimp [f] at h0 h1; linarith
  · exact hu_uniq u' fun v ↦ by rw [← hybridDGBilinear_two_eq_dgBilinear]; exact hu' v

end Problem4_2

end Papers.arxiv_2404_10159

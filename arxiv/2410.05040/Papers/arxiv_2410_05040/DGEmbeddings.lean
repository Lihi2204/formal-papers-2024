module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGMesh
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Conforming Sobolev Embeddings, Vanishing Jumps, and Potential Gradient Traces

Develops the conforming-to-broken Sobolev embeddings, vanishing-jump theorems, and potential
gradient trace `L^∞` estimates for Section 4 of Barrenechea, Pryer, and Trenam
(`arXiv:2410.05040`):

* `BrokenH1.ofW1pL`, `BrokenH1.ofW1p0L`, `BrokenH1.ofW1p0H10L`, `BrokenH2.ofWkpL`: conforming
  restriction embeddings of `H¹(Ω)`, `H¹₀(Ω)`, and `H²(Ω)` into `BrokenH1`, `BrokenH10`, and
  `BrokenH2`.
* `uJump_ofW1p_eq_zero`, `gradTraceLeft_ofWkp_eq_gradTraceRight`, `avgGrad_ofWkp_eq_gradTraceLeft`:
  vanishing interior-facet jumps for all `H¹(Ω)` functions and continuous gradient traces for
  `H²(Ω)` functions via compact-exhaustion cutoffs and `T.interiorFacet_sdiff_domain_null`.
* `gradPsiTrace`, `gradPsiDotNormal`, `norm_gradPsiTrace_ae_le`, `abs_gradPsiDotNormal_ae_le`:
  facet trace of `∇ψ` for `ψ ∈ W^{2,∞}(Ω)` and its `L^∞` bound by `‖gradWkp ψ‖` via Morrey's
  embedding on each polyhedral cell.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Conforming Embeddings into `BrokenH1`, `BrokenH10`, and `BrokenH2` -/

section ConformingEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

private lemma domain_ae_eq_iUnion_cells' :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ⋃ K : Cell, (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.ae_eq_set.mpr
    ⟨by simpa only [TauCeti.coe_openPolyhedronOpens] using T.volume_sdiff_cells_eq_zero, by
      rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun K ↦
        SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)), measure_empty]⟩

/-- Restriction embedding `H¹(Ω) →L[ℝ] BrokenH1 T`. -/
def BrokenH1.ofW1pL : TauCeti.W1p volume Ω 2 →L[ℝ] BrokenH1 T :=
  ContinuousLinearMap.pi fun K ↦ TauCeti.W1p.restrictL (T.cellDomain_subset K)

/-- Restriction embedding `H¹(Ω) → BrokenH1 T`. -/
def BrokenH1.ofW1p (w : TauCeti.W1p volume Ω 2) : BrokenH1 T := BrokenH1.ofW1pL T w

theorem BrokenH1.ofW1p_def (w : TauCeti.W1p volume Ω 2) (K : Cell) :
    BrokenH1.ofW1p T w K = TauCeti.W1p.restrictL (T.cellDomain_subset K) w := by rfl

@[simp] theorem BrokenH1.ofW1pL_apply (w : TauCeti.W1p volume Ω 2) :
    BrokenH1.ofW1pL T w = BrokenH1.ofW1p T w := by rfl

@[simp] theorem BrokenH1.ofW1p_add (w₁ w₂ : TauCeti.W1p volume Ω 2) :
    BrokenH1.ofW1p T (w₁ + w₂) = BrokenH1.ofW1p T w₁ + BrokenH1.ofW1p T w₂ :=
  (BrokenH1.ofW1pL T).map_add w₁ w₂

@[simp] theorem BrokenH1.ofW1p_sub (w₁ w₂ : TauCeti.W1p volume Ω 2) :
    BrokenH1.ofW1p T (w₁ - w₂) = BrokenH1.ofW1p T w₁ - BrokenH1.ofW1p T w₂ :=
  (BrokenH1.ofW1pL T).map_sub w₁ w₂

@[simp] theorem BrokenH1.ofW1p_smul (c : ℝ) (w : TauCeti.W1p volume Ω 2) :
    BrokenH1.ofW1p T (c • w) = c • BrokenH1.ofW1p T w :=
  (BrokenH1.ofW1pL T).map_smul c w

@[simp] theorem BrokenH1.ofW1p_zero : BrokenH1.ofW1p T 0 = 0 :=
  (BrokenH1.ofW1pL T).map_zero

/-- Cellwise value of `BrokenH1.ofW1p T w` agrees a.e. on `K` with `TauCeti.W1p.value w`. -/
theorem BrokenH1.value_ofW1p_ae (w : TauCeti.W1p volume Ω 2) (K : Cell) :
    TauCeti.W1p.value (BrokenH1.ofW1p T w K) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.value w := by
  rw [BrokenH1.ofW1p_def]
  exact TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K) w

/-- Cellwise gradient of `BrokenH1.ofW1p T w` agrees a.e. on `K` with `TauCeti.W1p.gradient w`. -/
theorem BrokenH1.grad_ofW1p_ae (w : TauCeti.W1p volume Ω 2) (K : Cell) :
    BrokenH1.grad T (BrokenH1.ofW1p T w) K =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.gradient w := by
  rw [BrokenH1.grad_def, BrokenH1.ofW1p_def]
  exact TauCeti.W1p.gradient_restrictL_ae (T.cellDomain_subset K) w

/-- Gluing `BrokenH1.ofW1p T w` recovers `TauCeti.W1p.value w` in `L²(Ω)`. -/
@[simp] theorem BrokenH1.globalL2_ofW1p (w : TauCeti.W1p volume Ω 2) :
    BrokenH1.globalL2 T (BrokenH1.ofW1p T w) = TauCeti.W1p.value w := by
  let _ := T.fintypeCell
  apply Lp.ext
  have hae : ∀ K : Cell,
      (BrokenH1.globalL2 T (BrokenH1.ofW1p T w) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
        TauCeti.W1p.value w := fun K ↦
    (BrokenH1.globalL2_ae_eq_cell T (BrokenH1.ofW1p T w) K).trans
      (BrokenH1.value_ofW1p_ae T w K)
  have hiU : (BrokenH1.globalL2 T (BrokenH1.ofW1p T w) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (⋃ K : Cell, (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))]
      TauCeti.W1p.value w :=
    (ae_restrict_iUnion_iff (fun K : Cell ↦ (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))
      _).mpr hae
  have hm : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume.restrict (⋃ K : Cell, (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Measure.restrict_congr_set (domain_ae_eq_iUnion_cells' T)]
  exact ae_mono hm hiU

/-- Every `w ∈ H¹₀(Ω)` restricts to a broken `H¹` function with vanishing boundary trace. -/
theorem hasZeroBoundaryTrace_ofW1p0 (w : TauCeti.W1p0 volume Ω 2) :
    HasZeroBoundaryTrace T (BrokenH1.ofW1p T (w : TauCeti.W1p volume Ω 2)) := by
  let _ := T.fintypeFace
  let _ := T.decidableEqFace
  let s : Set (TauCeti.W1p volume Ω 2) := {u | HasZeroBoundaryTrace T (BrokenH1.ofW1p T u)}
  have hs_closed : IsClosed s :=
    (isClosed_hasZeroBoundaryTrace T).preimage (BrokenH1.ofW1pL T).continuous
  have hsub : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆ s := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun φ ↦ ?_
    rw [mem_ofPred_eq, hasZeroBoundaryTrace_def]
    intro K e he hbd
    apply Lp.ext
    have hv := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (T.cellDomain_subset K) φ
    rw [← BrokenH1.ofW1p_def T (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) K] at hv
    have htr := T.cellFacetTraceL_ae_eq_of_continuousOn K ⟨e, he⟩ φ.continuous.continuousOn hv
    have hzero : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩)]
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)] with x hx
      have hbd_mesh : e ∈ T.mesh.boundaryFaces :=
        T.mesh.mem_boundaryFaces_iff.mpr ((T.mem_boundaryFaces_iff).mp hbd)
      have hx_not_Ω : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        disjoint_left.mp (T.boundaryFacet_disjoint_domain K e he hbd_mesh) hx
      have hx_not_tsupp : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
        fun h ↦ hx_not_Ω (φ.tsupport_subset h)
      exact image_eq_zero_of_notMem_tsupport hx_not_tsupp
    exact htr.trans (hzero.trans (Lp.coeFn_zero ℝ 2 _).symm)
  exact hsub w.2

/-- Conforming embedding `H¹₀(Ω) →L[ℝ] BrokenH1 T`. -/
def BrokenH1.ofW1p0L : TauCeti.W1p0 volume Ω 2 →L[ℝ] BrokenH1 T :=
  (BrokenH1.ofW1pL T).comp (TauCeti.w1p0Submodule volume Ω 2).subtypeL

/-- Conforming embedding `H¹₀(Ω) →L[ℝ] BrokenH10 T`. -/
def BrokenH1.ofW1p0H10L : TauCeti.W1p0 volume Ω 2 →L[ℝ] BrokenH10 T :=
  (BrokenH1.ofW1p0L T).codRestrict (brokenH10Submodule T) fun w ↦
    (mem_brokenH10Submodule_iff T).mpr (hasZeroBoundaryTrace_ofW1p0 T w)

/-- Conforming embedding `H²(Ω) →L[ℝ] BrokenH2 T`. -/
def BrokenH2.ofWkpL : TauCeti.Wkp volume Ω 2 2 →L[ℝ] BrokenH2 T :=
  ContinuousLinearMap.pi fun K ↦ TauCeti.Wkp.restrictL (T.cellDomain_subset K) 2

/-- Conforming embedding `H²(Ω) → BrokenH2 T`. -/
def BrokenH2.ofWkp (u : TauCeti.Wkp volume Ω 2 2) : BrokenH2 T := BrokenH2.ofWkpL T u

theorem BrokenH2.ofWkp_def (u : TauCeti.Wkp volume Ω 2 2) (K : Cell) :
    BrokenH2.ofWkp T u K = TauCeti.Wkp.restrictL (T.cellDomain_subset K) 2 u := by rfl

theorem BrokenH2.ofWkpL_apply (u : TauCeti.Wkp volume Ω 2 2) :
    BrokenH2.ofWkpL T u = BrokenH2.ofWkp T u := by rfl

theorem BrokenH2.toBrokenH1_ofWkp (u : TauCeti.Wkp volume Ω 2 2) :
    BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u) =
      BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) := by
  funext K
  rw [BrokenH2.toBrokenH1_def]
  exact (congrArg (TauCeti.Wkp.lowerOrder 1) (BrokenH2.ofWkp_def T u K)).trans
    ((TauCeti.Wkp.lowerOrder_restrictL (T.cellDomain_subset K) 1 u).trans
      ((congrArg (fun S ↦ S (TauCeti.Wkp.lowerOrder 1 u))
        (TauCeti.Wkp.restrictL_one (T.cellDomain_subset K))).trans
        (BrokenH1.ofW1p_def T (TauCeti.Wkp.lowerOrder 1 u) K).symm))

theorem BrokenH2.partialW1p_ofWkp (u : TauCeti.Wkp volume Ω 2 2) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T (BrokenH2.ofWkp T u) K j =
      TauCeti.W1p.restrictL (T.cellDomain_subset K) (wkpPartialW1pL j u) := by
  rw [BrokenH2.partialW1p_def, BrokenH2.ofWkp_def]
  symm
  apply TauCeti.W1p.restrictL_eq_of_value_ae_eq (T.cellDomain_subset K)
  have h1 := value_wkpPartialW1pL_ae u j
  have h2 := value_wkpPartialW1pL_ae (TauCeti.Wkp.restrictL (T.cellDomain_subset K) 2 u) j
  have hfo : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (T.cellDomain_subset K) 2 u) =
      TauCeti.W1p.restrictL (T.cellDomain_subset K) (TauCeti.Wkp.firstOrder 1 u) := by
    rw [TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.firstOrder_one]
    exact (TauCeti.Wkp.lowerOrder_restrictL (T.cellDomain_subset K) 1 u).trans
      (congrArg (fun S ↦ S (TauCeti.Wkp.lowerOrder 1 u))
        (TauCeti.Wkp.restrictL_one (T.cellDomain_subset K)))
  have hg : TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (T.cellDomain_subset K) 2 u)) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
    rw [hfo]
    exact TauCeti.W1p.gradient_restrictL_ae (T.cellDomain_subset K) (TauCeti.Wkp.firstOrder 1 u)
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have h1K := ae_restrict_of_ae_restrict_of_subset hsub h1
  filter_upwards [h1K, h2, hg] with x hx1 hx2 hxg
  rw [hx1, hx2, hxg]

end ConformingEmbeddings

/-! ### 2. Vanishing Jumps for Conforming `H¹(Ω)` and `H²(Ω)` Functions -/

section VanishingJumps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private lemma mulFunLp_memLp (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ) {M : ℝ}
    (hχM : ∀ x, |χ x| ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ χ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hχ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hχM x) (abs_nonneg _))

private def mulFunLp (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ) {M : ℝ}
    (hχM : ∀ x, |χ x| ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ :=
  (mulFunLp_memLp χ hχ hχM f).toLp (fun x ↦ χ x * f x)

private lemma mulFunLp_ae (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ) {M : ℝ}
    (hχM : ∀ x, |χ x| ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 μ) :
    (mulFunLp χ hχ hχM f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun x ↦ χ x * f x :=
  (mulFunLp_memLp χ hχ hχM f).coeFn_toLp

private def mulFunLpL (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ) {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ x, |χ x| ≤ M) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := mulFunLp χ hχ hχM
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [mulFunLp_ae χ hχ hχM (f + g), mulFunLp_ae χ hχ hχM f,
          mulFunLp_ae χ hχ hχM g, Lp.coeFn_add f g,
          Lp.coeFn_add (mulFunLp χ hχ hχM f) (mulFunLp χ hχ hχM g)]
          with x hfg hf hg ha1 ha2
        rw [hfg, ha1, Pi.add_apply, mul_add, ha2, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [mulFunLp_ae χ hχ hχM (c • f), mulFunLp_ae χ hχ hχM f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (mulFunLp χ hχ hχM f)] with x hcf hf hs1 hs2
        rw [hcf, hs1, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs2, Pi.smul_apply,
          smul_eq_mul, hf]
        ring }
    M
    (fun f ↦ by
      have he : eLpNorm (mulFunLp χ hχ hχM f : EuclideanSpace ℝ (Fin d) → ℝ) 2 μ ≤
          ENNReal.ofReal M * eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) 2 μ := by
        refine (eLpNorm_congr_ae (mulFunLp_ae χ hχ hχM f)).trans_le ?_
        refine (eLpNorm_mono (hχ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
          (fun x ↦ ?_) : eLpNorm (fun x ↦ χ x * f x) 2 μ ≤
            eLpNorm (M • (f : EuclideanSpace ℝ (Fin d) → ℝ)) 2 μ).trans ?_
        · rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg hM]
          exact mul_le_mul_of_nonneg_right (hχM x) (abs_nonneg _)
        · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
      have hfin : eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hM] using hto)

private lemma cellFacetTraceL_contDiffSMulL (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (i : ↥(T.mesh.cellFaces K)) (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ x, |χ x| ≤ M) (hgradM : ∀ x, ‖∇ χ x‖ ≤ M)
    (u : TauCeti.W1p volume (T.cellDomain K) 2) :
    T.cellFacetTraceL K i
        (TauCeti.W1p.contDiffSMulL χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) u) =
      mulFunLpL χ hχ.continuous hM hχM _ (T.cellFacetTraceL K i u) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, T.hd⟩⟩
  let S₁ := (T.cellFacetTraceL K i).comp
    (TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := T.cellDomain K) (p := 2)
      χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x))
  let S₂ := (mulFunLpL χ hχ.continuous hM hχM
    ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i))).comp
    (T.cellFacetTraceL K i)
  change S₁ u = S₂ u
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
    (F := EuclideanSpace ℝ (Fin d)) (p := 2) ENNReal.ofNat_ne_top (T.cellDomain_bdd K)
  refine DenseRange.induction_on hd u (isClosed_eq S₁.continuous S₂.continuous) fun φ ↦ Lp.ext ?_
  let v₀ : TauCeti.W1p volume (T.cellDomain K) 2 :=
    TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval_φ := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : T.cellDomain K ≤ ⊤) φ
  have hval_smul : TauCeti.W1p.value
      (TauCeti.W1p.contDiffSMulL χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v₀) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ χ x * φ x := by
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := T.cellDomain K)
      (p := 2) hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v₀, hval_φ] with x hx1 hx2
    rw [TauCeti.W1p.contDiffSMulL_apply, hx1, smul_eq_mul, hx2]
  have htr1 := T.cellFacetTraceL_ae_eq_of_continuousOn K i
    (hχ.continuous.mul φ.continuous).continuousOn hval_smul
  have htr2 := T.cellFacetTraceL_ae_eq_of_continuousOn K i φ.continuous.continuousOn hval_φ
  simp only [S₁, S₂, ContinuousLinearMap.comp_apply]
  filter_upwards [htr1, mulFunLp_ae χ hχ.continuous hχM (T.cellFacetTraceL K i v₀), htr2]
    with x hx1 hxmul hx2
  change _ = ((mulFunLp χ hχ.continuous hχM (T.cellFacetTraceL K i v₀) : Lp ℝ 2 _) x)
  rw [hx1, hxmul, hx2]
  rfl

private lemma restrictL_contDiffSMul (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ x, |χ x| ≤ M) (hgradM : ∀ x, ‖∇ χ x‖ ≤ M) (v : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p.restrictL (T.cellDomain_subset K)
        (TauCeti.W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v) =
      TauCeti.W1p.contDiffSMulL χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x)
        (TauCeti.W1p.restrictL (T.cellDomain_subset K) v) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have h1 := TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K)
    (TauCeti.W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v)
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub
    (TauCeti.W1p.value_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v)
  have h3 := TauCeti.W1p.value_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x)
    (TauCeti.W1p.restrictL (T.cellDomain_subset K) v)
  have h4 := TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K) v
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [TauCeti.W1p.contDiffSMulL_apply]
  rw [hx1, hx2, hx3, hx4]

/-- Every `w ∈ H¹₀(Ω)` has zero interior-facet jump across every interior facet `e`. -/
theorem uJump_ofW1p0_eq_zero (T : PolyhedralMesh Ω Cell Face) (w : TauCeti.W1p0 volume Ω 2)
    (e : ↥T.mesh.interiorFaces) :
    uJump T (BrokenH1.ofW1p T (w : TauCeti.W1p volume Ω 2)) e = 0 := by
  let s : Set (TauCeti.W1p volume Ω 2) := {u | uJump T (BrokenH1.ofW1p T u) e = 0}
  have hs_eq : s = {u | ((uJumpL T e).comp (BrokenH1.ofW1pL T)) u = 0} := by
    ext u; simp [s]
  have hs_closed : IsClosed s := by
    rw [hs_eq]
    exact isClosed_eq ((uJumpL T e).comp (BrokenH1.ofW1pL T)).continuous continuous_const
  have hsub : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆ s := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun φ ↦ Lp.ext ?_
    have hvL := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (T.cellDomain_subset (T.faceLeft e)) φ
    rw [← BrokenH1.ofW1p_def T (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) (T.faceLeft e)] at hvL
    have hvR := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (T.cellDomain_subset (T.faceRight e)) φ
    rw [← BrokenH1.ofW1p_def T (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) (T.faceRight e)] at hvR
    have hl := traceLeft_ae_eq_of_continuousOn T (BrokenH1.ofW1p T
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)) e φ.continuous.continuousOn hvL
    have hr := traceRight_ae_eq_of_continuousOn T (BrokenH1.ofW1p T
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)) e φ.continuous.continuousOn hvR
    filter_upwards [uJump_ae_eq T _ e, hl, hr, Lp.coeFn_zero ℝ 2 (T.facetMeasure e)]
      with x hu hx1 hx2 hz
    rw [hu, hx1, hx2, sub_self, hz, Pi.zero_apply]
  exact hsub w.2

/-- Every global `v ∈ H¹(Ω)` has zero interior-facet jump `⌊v⌋_e = 0` across every interior facet
`e`, via compact-exhaustion cutoffs and `T.interiorFacet_sdiff_domain_null e`. -/
theorem uJump_ofW1p_eq_zero (T : PolyhedralMesh Ω Cell Face) (v : TauCeti.W1p volume Ω 2)
    (e : ↥T.mesh.interiorFaces) :
    uJump T (BrokenH1.ofW1p T v) e = 0 := by
  let _ : LocallyCompactSpace (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Ω.isOpen.locallyCompactSpace
  let Kex : CompactExhaustion Ω := CompactExhaustion.choice Ω
  have hcutoff : ∀ n : ℕ, ∀ᵐ x ∂T.facetMeasure e,
      x ∈ (Subtype.val : Ω → EuclideanSpace ℝ (Fin d)) '' Kex n →
      traceLeft T (BrokenH1.ofW1p T v) e x = traceRight T (BrokenH1.ofW1p T v) e x := by
    intro n
    obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ := Kex.exists_contDiff_cutoff n
    have hχM : ∀ x, |χ x| ≤ 1 := fun x ↦ by
      have hx := hχ_range (mem_range_self x)
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hgrad_cont : Continuous (∇ χ) := by
      have heq : (∇ χ) = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (fderiv ℝ χ x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hχ_cd.continuous_fderiv (by simp))
    have hgrad_cpt : HasCompactSupport (∇ χ) := by
      refine (hχ_cpt.fderiv ℝ).mono fun x hx h0 ↦ hx ?_
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ χ x) = 0
      rw [h0, map_zero]
    obtain ⟨M₀, hM₀⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_cpt
    let M : ℝ := max 1 M₀
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left 1 M₀)
    have hχ_le : ∀ x, |χ x| ≤ M := fun x ↦ (hχM x).trans (le_max_left 1 M₀)
    have hg_le : ∀ x, ‖∇ χ x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_right 1 M₀)
    have hts : tsupport χ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      hχ_tsupp.trans (Subtype.coe_image_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) _)
    let wₙ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.contDiffSMul χ hχ_cd hM_nn (fun x _ ↦ hχ_le x) (fun x _ ↦ hg_le x) v,
        TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top hχ_cd
          hM_nn (fun x _ ↦ hχ_le x) (fun x _ ↦ hg_le x) hχ_cpt hts v⟩
    have hw_jump := uJump_ofW1p0_eq_zero T wₙ e
    have htr_eq : traceLeft T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e =
        traceRight T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e :=
      sub_eq_zero.mp ((uJump_def T _ e).symm.trans hw_jump)
    have hL : traceLeft T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e =ᵐ[T.facetMeasure e]
        fun x ↦ χ x * traceLeft T (BrokenH1.ofW1p T v) e x := by
      have hres := restrictL_contDiffSMul T (T.faceLeft e) χ hχ_cd hM_nn hχ_le hg_le v
      have hc := cellFacetTraceL_contDiffSMulL T (T.faceLeft e) (T.leftIdx e) χ hχ_cd hM_nn hχ_le
        hg_le (BrokenH1.ofW1p T v (T.faceLeft e))
      have heq_lp : traceLeft T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e =
          mulFunLpL χ hχ_cd.continuous hM_nn hχ_le (T.facetMeasure e)
            (traceLeft T (BrokenH1.ofW1p T v) e) := by
        rw [traceLeft_def, BrokenH1.ofW1p_def, hres, ← BrokenH1.ofW1p_def, hc]
        change mulFunLpL χ hχ_cd.continuous hM_nn hχ_le (T.facetMeasure e) _ = _
        rw [← traceLeft_def]
      rw [heq_lp]
      exact mulFunLp_ae χ hχ_cd.continuous hχ_le _
    have hR : traceRight T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e =ᵐ[T.facetMeasure e]
        fun x ↦ χ x * traceRight T (BrokenH1.ofW1p T v) e x := by
      have hres := restrictL_contDiffSMul T (T.faceRight e) χ hχ_cd hM_nn hχ_le hg_le v
      have hc := cellFacetTraceL_contDiffSMulL T (T.faceRight e) (T.rightIdx e) χ hχ_cd hM_nn hχ_le
        hg_le (BrokenH1.ofW1p T v (T.faceRight e))
      have htr_r := traceRight_ae_eq_polyhedronFacetTrace T
        (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e
      have htr_rv := traceRight_ae_eq_polyhedronFacetTrace T (BrokenH1.ofW1p T v) e
      have hmul_ae : (mulFunLpL χ hχ_cd.continuous hM_nn hχ_le _
            (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
              (BrokenH1.ofW1p T v (T.faceRight e))) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[T.facetMeasure e]
          fun x ↦ χ x * T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
            (BrokenH1.ofW1p T v (T.faceRight e)) x := by
        change Filter.Eventually _ (ae (T.facetMeasure e))
        rw [← T.facetMeasure_right_eq e]
        exact mulFunLp_ae χ hχ_cd.continuous hχ_le _
      have heq_cell : T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
          (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2) (T.faceRight e)) =
          mulFunLpL χ hχ_cd.continuous hM_nn hχ_le _
            (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
              (BrokenH1.ofW1p T v (T.faceRight e))) := by
        rw [BrokenH1.ofW1p_def, hres, ← BrokenH1.ofW1p_def, hc]
      filter_upwards [htr_r, htr_rv, hmul_ae] with x hx1 hx2 hx3
      rw [hx1, heq_cell, hx3, hx2]
    filter_upwards [hL, hR] with x hxL hxR hxK
    have hχ1 : χ x = 1 := interior_subset (hχ_one hxK)
    have h1 : traceLeft T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e x =
        traceRight T (BrokenH1.ofW1p T (wₙ : TauCeti.W1p volume Ω 2)) e x := by rw [htr_eq]
    rw [hxL, hxR, hχ1, one_mul, one_mul] at h1
    exact h1
  have h_in_Ω : ∀ᵐ x ∂T.facetMeasure e, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    measure_eq_zero_iff_ae_notMem.mp (T.interiorFacet_sdiff_domain_null e) |>.mono
      fun _ h ↦ not_not.mp h
  apply Lp.ext
  filter_upwards [uJump_ae_eq T (BrokenH1.ofW1p T v) e, h_in_Ω, ae_all_iff.mpr hcutoff,
    Lp.coeFn_zero ℝ 2 (T.facetMeasure e)] with x hu hxΩ hcut hz
  obtain ⟨n, hn⟩ := Kex.exists_mem ⟨x, hxΩ⟩
  have heq := hcut n ⟨⟨x, hxΩ⟩, hn, rfl⟩
  rw [hu, heq, sub_self, hz, Pi.zero_apply]

theorem traceLeft_ofW1p_eq_traceRight (T : PolyhedralMesh Ω Cell Face)
    (v : TauCeti.W1p volume Ω 2) (e : ↥T.mesh.interiorFaces) :
    traceLeft T (BrokenH1.ofW1p T v) e = traceRight T (BrokenH1.ofW1p T v) e :=
  sub_eq_zero.mp ((uJump_def T (BrokenH1.ofW1p T v) e).symm.trans (uJump_ofW1p_eq_zero T v e))

@[simp] theorem avg_ofW1p_eq_traceLeft (T : PolyhedralMesh Ω Cell Face)
    (v : TauCeti.W1p volume Ω 2) (e : ↥T.mesh.interiorFaces) :
    avg T (BrokenH1.ofW1p T v) e = traceLeft T (BrokenH1.ofW1p T v) e := by
  rw [avg_def, ← traceLeft_ofW1p_eq_traceRight T v e, ← two_smul ℝ, smul_smul]
  norm_num

/-- Every global `u ∈ H²(Ω)` has matching left and right gradient traces across interior facets. -/
theorem gradTraceLeft_ofWkp_eq_gradTraceRight (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (e : ↥T.mesh.interiorFaces) :
    gradTraceLeft T (BrokenH2.ofWkp T u) e = gradTraceRight T (BrokenH2.ofWkp T u) e := by
  apply Lp.ext
  have hcoords : ∀ j : Fin d, ∀ᵐ x ∂T.facetMeasure e,
      (gradTraceLeft T (BrokenH2.ofWkp T u) e x) j =
        (gradTraceRight T (BrokenH2.ofWkp T u) e x) j := fun j ↦ by
    have hjl := gradTraceLeft_coord_ae T (BrokenH2.ofWkp T u) e j
    have hjr := gradTraceRight_coord_ae T (BrokenH2.ofWkp T u) e j
    have heq_lr :
        T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
            (BrokenH2.partialW1p T (BrokenH2.ofWkp T u) (T.faceLeft e) j) =ᵐ[T.facetMeasure e]
          T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
            (BrokenH2.partialW1p T (BrokenH2.ofWkp T u) (T.faceRight e) j) := by
      rw [BrokenH2.partialW1p_ofWkp, BrokenH2.partialW1p_ofWkp]
      have htr := traceLeft_ofW1p_eq_traceRight T (wkpPartialW1pL j u) e
      have hR := traceRight_ae_eq_polyhedronFacetTrace T (BrokenH1.ofW1p T (wkpPartialW1pL j u)) e
      filter_upwards [hR] with x hx
      rw [← BrokenH1.ofW1p_def, ← traceLeft_def, htr, hx, BrokenH1.ofW1p_def]
    filter_upwards [hjl, hjr, heq_lr] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  filter_upwards [ae_all_iff.mpr hcoords] with x hx
  ext j
  exact hx j

@[simp] theorem avgGrad_ofWkp_eq_gradTraceLeft (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (e : ↥T.mesh.interiorFaces) :
    avgGrad T (BrokenH2.ofWkp T u) e = gradTraceLeft T (BrokenH2.ofWkp T u) e := by
  rw [avgGrad_def, ← gradTraceLeft_ofWkp_eq_gradTraceRight T u e, ← two_smul ℝ, smul_smul]
  norm_num

end VanishingJumps

/-! ### 3. Facet Traces of `∇ψ` and `L^∞` Bounds via Morrey's Embedding -/

section GradPsiTraces

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private lemma gradTrace_coord_ae_aux' {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Fin d → Lp ℝ 2 μ) (j : Fin d) :
    ∀ᵐ x ∂μ, ((∑ k : Fin d, (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ (f k)) x) j = f j x := by
  have hcomp : ∀ k : Fin d, ∀ᵐ x ∂μ,
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ
        (f k)) x = f k x • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ))).coeFn_compLpL (f k)] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d)) (fun k : Fin d ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ (f k)),
    ae_all_iff.mpr hcomp] with x hx hk
  rw [hx]; simp_rw [hk]; have h1 : (1 : ℝ) = starRingEnd ℝ 1 := by simp
  rw [← one_mul ((∑ k : Fin d, f k x • EuclideanSpace.single k (1 : ℝ)) j), h1,
    ← EuclideanSpace.inner_single_left, inner_sum]
  simp [EuclideanSpace.inner_single_left]

private def w1pTopToLp (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : TauCeti.W1p volume U ⊤) : TauCeti.W1p volume U r :=
  have hv : MemLp (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) r
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).mono_exponent le_top
  have hg : MemLp (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      r (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).mono_exponent le_top
  TauCeti.W1p.mk (hv.toLp _) (hg.toLp _)
    (((TauCeti.W1p.hasWeakFDerivOn u).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; exact congrArg (innerSL ℝ) hx))

private lemma value_w1pTopToLp_ae (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : TauCeti.W1p volume U ⊤) :
    TauCeti.W1p.value (w1pTopToLp U hfin r u) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] TauCeti.W1p.value u := by
  rw [w1pTopToLp, TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- The `j`-th component of `∇ψ` as a global `W^{1,2}(Ω)` element for `ψ ∈ W^{2,∞}(Ω)`. -/
def gradWkpCompW1p2 (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (j : Fin d) : TauCeti.W1p volume Ω 2 :=
  w1pTopToLp Ω T.isFiniteMeasure_domain 2 (wkpPartialW1pL (q := ⊤) j ψ)

private lemma gradWkpCompW1p2_eq (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (j : Fin d) :
    gradWkpCompW1p2 T ψ j =
      w1pTopToLp Ω T.isFiniteMeasure_domain 2 (wkpPartialW1pL (q := ⊤) j ψ) := rfl

theorem value_gradWkpCompW1p2_ae (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (j : Fin d) :
    TauCeti.W1p.value (gradWkpCompW1p2 T ψ j) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (gradWkp ψ x) j := by
  rw [gradWkpCompW1p2_eq]
  filter_upwards [value_w1pTopToLp_ae Ω T.isFiniteMeasure_domain 2 (wkpPartialW1pL (q := ⊤) j ψ),
    value_wkpPartialW1pL_ae (q := ⊤) ψ j] with x hx1 hx2
  rw [hx1, hx2, gradWkp_def, TauCeti.Wkp.firstOrder_one]

theorem gradient_gradWkpCompW1p2_ae (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (j : Fin d) :
    TauCeti.W1p.gradient (gradWkpCompW1p2 T ψ j) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ContinuousLinearMap.adjoint (TauCeti.Wkp.iteratedGradient 1 ψ x)
        (EuclideanSpace.single j (1 : ℝ)) := by
  rw [gradWkpCompW1p2_eq]
  have hg : TauCeti.W1p.gradient
      (w1pTopToLp Ω T.isFiniteMeasure_domain 2 (wkpPartialW1pL (q := ⊤) j ψ)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.gradient (wkpPartialW1pL (q := ⊤) j ψ) := by
    rw [w1pTopToLp, TauCeti.W1p.gradient_mk]
    exact MemLp.coeFn_toLp _
  filter_upwards [hg, gradient_wkpPartialW1pL_ae (q := ⊤) ψ j] with x hx1 hx2
  exact hx1.trans hx2

/-- Trace of `∇ψ` on facet `i` of cell `K` in `L²(Γ_{K,i}; ℝ^d)` for `ψ ∈ W^{2,∞}(Ω)`. -/
def cellGradPsiTrace (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (K : Cell) (i : ↥(T.mesh.cellFaces K)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)) :=
  ∑ j : Fin d, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL
    2 _ (T.cellFacetTraceL K i (TauCeti.W1p.restrictL (T.cellDomain_subset K)
      (gradWkpCompW1p2 T ψ j)))

/-- Trace of `∇ψ` on interior facet `e` in `L²(e; ℝ^d)` for `ψ ∈ W^{2,∞}(Ω)`. -/
def gradPsiTrace (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
  cellGradPsiTrace T ψ (T.faceLeft e) (T.leftIdx e)

theorem gradPsiTrace_def (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    gradPsiTrace T ψ e = cellGradPsiTrace T ψ (T.faceLeft e) (T.leftIdx e) := by rfl

/-- Normal flux trace `∇ψ · n_e` on interior facet `e` in `L²(e)` for `ψ ∈ W^{2,∞}(Ω)`. -/
def gradPsiDotNormal (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    Lp ℝ 2 (T.facetMeasure e) :=
  (innerSL ℝ (T.faceUnitNormal e)).compLpL 2 (T.facetMeasure e) (gradPsiTrace T ψ e)

theorem gradPsiDotNormal_ae_eq (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, gradPsiDotNormal T ψ e x =
      ⟪T.faceUnitNormal e, gradPsiTrace T ψ e x⟫_ℝ := by
  filter_upwards [(innerSL ℝ (T.faceUnitNormal e)).coeFn_compLpL (p := 2) (gradPsiTrace T ψ e)]
    with x hx
  rw [gradPsiDotNormal, hx, innerSL_apply_apply]

theorem gradPsiTrace_ae_eq_right (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    (gradPsiTrace T ψ e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      T.facetMeasure e]
      cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) := by
  let _ := T.isFiniteMeasure_domain
  have hcoord : ∀ j : Fin d, ∀ᵐ x ∂T.facetMeasure e,
      (gradPsiTrace T ψ e x) j = (cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) x) j := by
    intro j
    have hjL : ∀ᵐ x ∂T.facetMeasure e, (gradPsiTrace T ψ e x) j =
        traceLeft T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ j)) e x := by
      have hgc := gradTrace_coord_ae_aux' (fun k ↦ traceLeft T
        (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e) j
      have heq_sum : gradPsiTrace T ψ e = ∑ k : Fin d,
          (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
            (T.facetMeasure e) (traceLeft T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e) := by
        rw [gradPsiTrace_def, cellGradPsiTrace]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [traceLeft_def, BrokenH1.ofW1p_def]
      rwa [← heq_sum] at hgc
    let sumR : Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
      ∑ k : Fin d, (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).compLpL 2 (T.facetMeasure e)
        (traceRight T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e)
    have hcompR : (cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[T.facetMeasure e] sumR := by
      have hsumm : ∀ k : Fin d, ∀ᵐ x ∂T.facetMeasure e,
          ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
            ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
              (T.cellFacetSet (T.faceRight e) (T.rightIdx e)))
            (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
              (TauCeti.W1p.restrictL (T.cellDomain_subset (T.faceRight e))
                (gradWkpCompW1p2 T ψ k)))) x =
          ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
            (T.facetMeasure e) (traceRight T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e)) x := by
        intro k
        let uR := TauCeti.W1p.restrictL (T.cellDomain_subset (T.faceRight e))
          (gradWkpCompW1p2 T ψ k)
        have h1 : ∀ᵐ x ∂T.facetMeasure e,
            ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
              _ (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) uR)) x =
            T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) uR x •
              EuclideanSpace.single k (1 : ℝ) := by
          rw [← T.facetMeasure_right_eq e]
          filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
            (EuclideanSpace.single k (1 : ℝ))).coeFn_compLpL (p := 2)
              (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) uR)] with x hx
          rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
        have h2 := (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single k (1 : ℝ))).coeFn_compLpL (p := 2)
            (traceRight T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e)
        have h3 := traceRight_ae_eq_polyhedronFacetTrace T
          (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, hx2, ContinuousLinearMap.toSpanSingleton_apply, hx3, BrokenH1.ofW1p_def]
      have hs1 : ∀ᵐ x ∂T.facetMeasure e,
          cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) x =
          ∑ k : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ
            (EuclideanSpace.single k (1 : ℝ))).compLpL 2 _
            (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
              (TauCeti.W1p.restrictL (T.cellDomain_subset (T.faceRight e))
                (gradWkpCompW1p2 T ψ k)))) x := by
        rw [← T.facetMeasure_right_eq e]
        exact Lp.coeFn_fun_finsetSum Finset.univ _
      have hs2 := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
        (fun k : Fin d ↦ (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single k (1 : ℝ))).compLpL 2 (T.facetMeasure e)
          (traceRight T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e))
      filter_upwards [hs1, hs2, ae_all_iff.mpr hsumm] with x h1 h2 hk
      exact h1.trans ((Finset.sum_congr rfl fun k _ ↦ hk k).trans h2.symm)
    have hjR := gradTrace_coord_ae_aux'
      (fun k ↦ traceRight T (BrokenH1.ofW1p T (gradWkpCompW1p2 T ψ k)) e) j
    have heq := traceLeft_ofW1p_eq_traceRight T (gradWkpCompW1p2 T ψ j) e
    filter_upwards [hjL, hcompR, hjR] with x hxL hcR hxR
    rw [hcR, hxR, hxL, heq]
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext j
  exact hx j

private lemma ae_norm_le_lpNorm' {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have htop : eLpNorm (f : EuclideanSpace ℝ (Fin d) → E) ⊤ μ =
      eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → E) μ :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  filter_upwards [eNorm_ae_le_eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → E) μ] with x hx
  rw [← htop] at hx
  have hfin : eLpNorm (f : EuclideanSpace ℝ (Fin d) → E) ⊤ μ ≠ ⊤ := (Lp.eLpNorm_lt_top f).ne
  have hto := ENNReal.toReal_mono hfin hx
  rwa [toReal_eNorm, ← Lp.norm_def] at hto

theorem exists_cellGradPsiCont (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) :
    ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContinuousOn F (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))), ‖F x‖ ≤ ‖gradWkp ψ‖) ∧
      (F =ᵐ[volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))] gradWkp ψ) ∧
      (∀ i : ↥(T.mesh.cellFaces K),
        (cellGradPsiTrace T ψ K i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
            Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)] F) := by
  classical
  let _ := T.isFiniteMeasure_cellDomain K
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, T.hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, T.hd⟩) h
      simp at h0⟩⟩
  let q : ℝ≥0 := (d : ℝ≥0) + 1
  have hq1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by
    simp only [q]
    exact_mod_cast Nat.le_add_left 1 d
  have _ : Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)) := ⟨hq1⟩
  have hq_gt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0) < q := by
    rw [finrank_euclideanSpace_fin]
    exact lt_add_one (d : ℝ≥0)
  obtain ⟨M_emb, hM_emb⟩ := TauCeti.W1p.exists_morreyEmbeddingL_openPolyhedron
    (q := q) hq_gt (ν := T.cellNormal K) (c := T.cellThreshold K) (T.cellDomain_bdd K)
  let hcomp : Fin d → TauCeti.HolderSpace
      (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0) / q)
      (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) ℝ := fun j ↦
    M_emb (TauCeti.W1p.restrictL (T.cellDomain_subset K)
      (w1pTopToLp Ω T.isFiniteMeasure_domain (q : ℝ≥0∞) (wkpPartialW1pL (q := ⊤) j ψ)))
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 fun j ↦
    if hx : x ∈ closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) then
      hcomp j ⟨x, hx⟩
    else 0
  have hF_cont : ContinuousOn F (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have heq : (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))).domRestrict F =
        fun y ↦ WithLp.toLp 2 fun j ↦ hcomp j y := by
      ext y j
      simp [F]
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
    exact continuous_pi fun j ↦ (hcomp j).continuous
  have hF_ae : F =ᵐ[volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      gradWkp ψ := by
    have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
    have hcoord_ae : ∀ j : Fin d,
        ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          F x j = (gradWkp ψ x) j := fun j ↦ by
      have hm : ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          ∀ hx : x ∈ TauCeti.openPolyhedron (T.cellNormal K) (T.cellThreshold K),
            ((M_emb (TauCeti.W1p.restrictL (T.cellDomain_subset K)
              (w1pTopToLp Ω T.isFiniteMeasure_domain (q : ℝ≥0∞)
                (wkpPartialW1pL (q := ⊤) j ψ)))).toHolderSubmodule :
                (closure (TauCeti.openPolyhedron (T.cellNormal K) (T.cellThreshold K))) → ℝ)
              ⟨x, subset_closure hx⟩ =
            TauCeti.W1p.value (TauCeti.W1p.restrictL (T.cellDomain_subset K)
              (w1pTopToLp Ω T.isFiniteMeasure_domain (q : ℝ≥0∞)
                (wkpPartialW1pL (q := ⊤) j ψ))) x :=
        ae_restrict_of_ae (hM_emb _)
      have hv1 := TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K)
        (w1pTopToLp Ω T.isFiniteMeasure_domain (q : ℝ≥0∞) (wkpPartialW1pL (q := ⊤) j ψ))
      have hv2 := ae_restrict_of_ae_restrict_of_subset hsub
        (value_w1pTopToLp_ae Ω T.isFiniteMeasure_domain (q : ℝ≥0∞) (wkpPartialW1pL (q := ⊤) j ψ))
      have hv3 := ae_restrict_of_ae_restrict_of_subset hsub (value_wkpPartialW1pL_ae (q := ⊤) ψ j)
      filter_upwards [ae_restrict_mem (T.cellDomain K).isOpen.measurableSet, hm, hv1, hv2, hv3]
        with x hx hmx hx1 hx2 hx3
      have hmx' := hmx hx
      have hcl : x ∈ closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) := subset_closure hx
      simp only [F, hcl, ↓reduceDIte, hcomp]
      rw [hmx', hx1, hx2, hx3, gradWkp_def, TauCeti.Wkp.firstOrder_one]
    filter_upwards [ae_all_iff.mpr hcoord_ae] with x hx
    ext j
    exact hx j
  have hF_bd : ∀ x ∈ closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      ‖F x‖ ≤ ‖gradWkp ψ‖ := by
    have hnorm_ae : ∀ᵐ y ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ‖F y‖ ≤ ‖gradWkp ψ‖ := by
      have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
      have hlp := ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lpNorm' (gradWkp ψ))
      filter_upwards [hF_ae, hlp] with y hy1 hy2
      rwa [hy1]
    have hopen_bd : ∀ y ∈ (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ‖F y‖ ≤ ‖gradWkp ψ‖ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hcont_norm : ContinuousWithinAt (fun z ↦ ‖F z‖)
          (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) y :=
        (hF_cont y (subset_closure hy)).norm
      have hnhds := hcont_norm.eventually (eventually_gt_nhds hlt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hδ_prop⟩ := hnhds
      let W := Metric.ball y δ ∩ (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
      have hW_open : IsOpen W := Metric.isOpen_ball.inter (T.cellDomain K).isOpen
      have hW_ne : W.Nonempty := ⟨y, Metric.mem_ball_self hδ, hy⟩
      have hW_pos : volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) W ≠ 0 := by
        rw [Measure.restrict_apply hW_open.measurableSet, inter_eq_left.mpr inter_subset_right]
        exact (hW_open.measure_pos volume hW_ne).ne'
      have hW_null : volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) W = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hnorm_ae)
        exact not_le.mpr (hδ_prop hz.1 (subset_closure hz.2))
      exact hW_pos hW_null
    intro x hx
    have _ : (nhdsWithin x (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto ((hF_cont x hx).norm.mono subset_closure)
      (eventually_nhdsWithin_of_forall fun y hy ↦ hopen_bd y hy)
  have htr : ∀ i : ↥(T.mesh.cellFaces K),
      (cellGradPsiTrace T ψ K i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)] F := by
    intro i
    let μf := (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)
    have hcoord : ∀ j : Fin d, ∀ᵐ x ∂μf,
        (cellGradPsiTrace T ψ K i x) j = F x j := fun j ↦ by
      have hgc := gradTrace_coord_ae_aux' (fun k ↦ T.cellFacetTraceL K i
        (TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ k))) j
      have hFj_cont : ContinuousOn (fun x ↦ F x j)
          (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hF_cont
      have hFj_val : TauCeti.W1p.value (TauCeti.W1p.restrictL (T.cellDomain_subset K)
          (gradWkpCompW1p2 T ψ j)) =ᵐ[
          volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ F x j := by
        have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
        have hv1 := TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)
        have hv2 := ae_restrict_of_ae_restrict_of_subset hsub (value_gradWkpCompW1p2_ae T ψ j)
        filter_upwards [hv1, hv2, hF_ae] with x hx1 hx2 hFx
        rw [hx1, hx2, hFx]
      have hft := T.cellFacetTraceL_ae_eq_of_continuousOn K i hFj_cont hFj_val
      have hsum_eq : cellGradPsiTrace T ψ K i =
          ∑ k : Fin d, (ContinuousLinearMap.toSpanSingleton ℝ
            (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μf
            (T.cellFacetTraceL K i (TauCeti.W1p.restrictL (T.cellDomain_subset K)
              (gradWkpCompW1p2 T ψ k))) := rfl
      filter_upwards [hgc, hft] with x hxgc hxft
      rw [hsum_eq, hxgc, hxft]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    ext j
    exact hx j
  exact ⟨F, hF_cont, hF_bd, hF_ae, htr⟩

/-- Pointwise a.e. `L^∞` bound `‖gradPsiTrace T ψ e x‖ ≤ ‖gradWkp ψ‖` on interior facet `e`. -/
theorem norm_gradPsiTrace_ae_le (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, ‖gradPsiTrace T ψ e x‖ ≤ ‖gradWkp ψ‖ := by
  obtain ⟨F, -, hF_bd, -, htr⟩ := exists_cellGradPsiCont T ψ (T.faceLeft e)
  filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _),
    htr (T.leftIdx e)] with x hx hfx
  have hcl : x ∈ closure (T.cellDomain (T.faceLeft e) : Set (EuclideanSpace ℝ (Fin d))) :=
    frontier_subset_closure hx.1
  rw [gradPsiTrace_def, hfx]
  exact hF_bd x hcl

/-- Pointwise a.e. `L^∞` bound `|gradPsiDotNormal T ψ e x| ≤ ‖gradWkp ψ‖` on interior facet `e`. -/
theorem abs_gradPsiDotNormal_ae_le (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, |gradPsiDotNormal T ψ e x| ≤ ‖gradWkp ψ‖ := by
  filter_upwards [gradPsiDotNormal_ae_eq T ψ e, norm_gradPsiTrace_ae_le T ψ e] with x hdot hn
  rw [hdot]
  calc |⟪T.faceUnitNormal e, gradPsiTrace T ψ e x⟫_ℝ|
      ≤ ‖T.faceUnitNormal e‖ * ‖gradPsiTrace T ψ e x‖ := abs_real_inner_le_norm _ _
    _ = ‖gradPsiTrace T ψ e x‖ := by rw [T.norm_faceUnitNormal e, one_mul]
    _ ≤ ‖gradWkp ψ‖ := hn

end GradPsiTraces

end Papers.arxiv_2410_05040

end

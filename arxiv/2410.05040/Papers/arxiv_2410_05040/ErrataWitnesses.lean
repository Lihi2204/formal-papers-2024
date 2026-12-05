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

public import Papers.arxiv_2410_05040.SemiDiscrete
public import Papers.arxiv_2410_05040.ParabolicMaxPrinciple
public import Papers.arxiv_2410_05040.DGStrang
public import Papers.arxiv_2410_05040.NodalDG
public import Papers.arxiv_2410_05040.DGUniformMesh1D

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Formalizes rigorous counterexamples on canonical Sobolev/DG carriers for the three mathematical
errata identified in Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

1. **Lower-bound failure in `lem:parabolic-maximum-principle` and
   `lem:semi-discrete-maximum-principle`**: on `Ω = (0, 1)` with `ψ = 0` and `u₀ ≡ 1`, homogeneous
   Dirichlet data `u ∈ H¹₀(Ω)` prevents `1 ≤ u` a.e. at any positive step `n + 1` or on any
   positive-measure time subset of `(0, T)`.
2. **Failure of unaugmented `|||·|||_*` boundedness in `lem:discrete-boundedness` (and hence in
   `lem:Strang-type-lemma` and `cor:nodal-Strang-type-lemma`)**: on the 2-cell uniform mesh of
   `(0, 1)` with `p = 1`, `ψ = 0`, `τ = σ = μ = 1`, explicit `H²(𝒯)` functions `w_n` have bounded
   `dgStarNorm` while `cAh` diverges linearly in `√(n + 2)`.
3. **Sign of `Δψ₁` in Section 6.3 (`ex:drift-diffusion-structure-preservation`)**: on the punctured
   square `(0, 1)² \ cl(B_{0.1}(1/2, 1/2))`, `ψ₁(x, y) = 100 sin(π(2x - 1/2))` has strictly
   positive Laplacian on `B_{1/20}(1/8, 1/2) ⊂ Ω`, refuting `Δψ₁ ≤ 0`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section Erratum1MaxPrinciple

/-- Open unit interval `Ω = (0, 1) ⊂ ℝ¹`. -/
abbrev unitIntervalDom : Opens (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.PDE.intervalDomain (0 : ℝ) 1

theorem unitIntervalDom_isBounded :
    IsBounded (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))) :=
  TauCeti.PDE.isBounded_intervalDomain

theorem unitIntervalDom_nonempty :
    (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_⟩
  rw [unitIntervalDom, SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]
  simp; norm_num

private lemma unitIntervalDom_measure_pos :
    0 < volume (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))) :=
  unitIntervalDom.isOpen.measure_pos volume unitIntervalDom_nonempty

private lemma gradient_sub_const_eq {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))]
    (f : TauCeti.W1p volume U 2) (c : ℝ) :
    TauCeti.W1p.gradient (f - TauCeti.W1p.const c) = TauCeti.W1p.gradient f := by
  rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]

/-- No function `v ∈ H¹₀((0, 1))` can satisfy `1 ≤ v` a.e. on `(0, 1)`. -/
theorem not_exists_w1p0_ge_one_unitInterval :
    ¬ ∃ v : TauCeti.W1p0 volume unitIntervalDom 2,
      ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
        (1 : ℝ) ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitIntervalDom 2) x := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded unitIntervalDom_isBounded
  rintro ⟨v, hv⟩
  obtain ⟨w, hw_one⟩ : ∃ w : TauCeti.W1p0 volume unitIntervalDom 2,
      ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
        TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2) x = 1 := by
    let u : TauCeti.W1p volume unitIntervalDom 2 :=
      TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) zero_le_one
        (v : TauCeti.W1p volume unitIntervalDom 2)
    let u0 : TauCeti.W1p0 volume unitIntervalDom 2 :=
      ⟨u, TauCeti.W1p.posPartAbove_mem_w1p0Submodule (by norm_num : (2 : ENNReal) ≠ ⊤)
        zero_le_one v.2⟩
    refine ⟨v - u0, ?_⟩
    have hsub : ((v - u0 : TauCeti.W1p0 volume unitIntervalDom 2) :
        TauCeti.W1p volume unitIntervalDom 2) =
        (v : TauCeti.W1p volume unitIntervalDom 2) - u := rfl
    have hval_sub : TauCeti.W1p.value ((v : TauCeti.W1p volume unitIntervalDom 2) - u) =ᵐ[
        volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ TauCeti.W1p.value (v : TauCeti.W1p volume unitIntervalDom 2) x -
          TauCeti.W1p.value u x := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      exact Lp.coeFn_sub _ _
    have hu_ae := TauCeti.W1p.value_posPartAbove_ae (by norm_num : (2 : ENNReal) ≠ ⊤) zero_le_one
      (v : TauCeti.W1p volume unitIntervalDom 2)
    rw [hsub]
    filter_upwards [hv, hval_sub, hu_ae] with x hxv hxs hxu
    rw [hxs, hxu, max_eq_left (sub_nonneg.mpr hxv)]
    ring
  have hconst_one : ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
      TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) :
        TauCeti.W1p volume unitIntervalDom 2) x = 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) 1
  have hdiff_zero : ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
      TauCeti.W1p.value ((w : TauCeti.W1p volume unitIntervalDom 2) -
        TauCeti.W1p.const (1 : ℝ)) x = 0 := by
    have hsub : TauCeti.W1p.value
          ((w : TauCeti.W1p volume unitIntervalDom 2) - TauCeti.W1p.const (1 : ℝ)) =ᵐ[
          volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2) x -
          TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) :
            TauCeti.W1p volume unitIntervalDom 2) x := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hw_one, hconst_one] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, sub_self]
  have hgrad_diff := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero
    (le_rfl : unitIntervalDom ≤ unitIntervalDom) hdiff_zero
  have hgrad_zero : TauCeti.W1p.gradient (w : TauCeti.W1p volume unitIntervalDom 2) = 0 := by
    rw [gradient_sub_const_eq] at hgrad_diff
    apply Lp.ext
    filter_upwards [hgrad_diff, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))))] with x hx1 hx0
    rw [hx1, hx0, Pi.zero_apply]
  obtain ⟨C_P, _, hpoin⟩ := exists_poincare_const le_rfl unitIntervalDom_isBounded
  have hnorm_le : ‖TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2)‖ ≤ 0 :=
    calc ‖TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2)‖
        ≤ C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume unitIntervalDom 2)‖ := hpoin w
      _ = 0 := by rw [hgrad_zero, norm_zero, mul_zero]
  have hval_lp : TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2) = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  have hw0 : (TauCeti.W1p.value (w : TauCeti.W1p volume unitIntervalDom 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
    rw [hval_lp]
    exact Lp.coeFn_zero ℝ 2 _
  have hcontr : ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
      False := by
    filter_upwards [hw_one, hw0] with x hx1 hx0
    rw [hx0, Pi.zero_apply] at hx1
    exact zero_ne_one hx1
  have hmeas0 : volume (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ]
      using hcontr
  exact unitIntervalDom_measure_pos.ne' hmeas0

/-- Constant initial datum `u₀ ≡ 1` in `L²((0, 1))`. -/
def unitIntervalOneL2 :
    Lp ℝ 2 (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) :=
  have : IsFiniteMeasure (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded unitIntervalDom_isBounded
  Lp.const 2 (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)

theorem unitIntervalOneL2_ae :
    ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
      unitIntervalOneL2 x = 1 := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded unitIntervalDom_isBounded
  exact Lp.coeFn_const 2 (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)))) 1

theorem laplacianWkp_zero_ae (U : Opens (EuclideanSpace ℝ (Fin 1))) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin 1))),
      laplacianWkp (0 : TauCeti.Wkp volume U ⊤ 2) x ≤ 0 := by
  have h0 : TauCeti.Wkp.iteratedGradient 1 (0 : TauCeti.Wkp volume U ⊤ 2) = 0 := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_zero]
  filter_upwards [h0 ▸ Lp.coeFn_zero (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin 1)) 1) ⊤
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [laplacianWkp_def, hx, Pi.zero_apply]
  simp

/-- **Erratum 1a (`lem:semi-discrete-maximum-principle`)**: for `Ω = (0, 1)`, `ψ = 0`, `u₀ ≡ 1`,
the positive lower bound `1 ≤ u^{n+1}` fails at every step `n + 1` and for every `τ > 0`. -/
theorem erratum_semiDiscrete_lower_bound_false {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ¬ ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
      (1 : ℝ) ≤ semiDiscreteSeq
        (isCoercive_cAL_of_laplacian_nonpos (laplacianWkp_zero_ae unitIntervalDom) hτ)
        unitIntervalOneL2 (n + 1) x := by
  intro hge
  refine not_exists_w1p0_ge_one_unitInterval ⟨semiDiscreteSeqH1
    (isCoercive_cAL_of_laplacian_nonpos (laplacianWkp_zero_ae unitIntervalDom) hτ)
    unitIntervalOneL2 n, ?_⟩
  simpa only [semiDiscreteSeq_succ] using hge

/-- **Clarification 1b (`lem:parabolic-maximum-principle`)**: for `Ω = (0, 1)`, `ψ = 0`, `u₀ ≡ 1`,
and any `T > 0`, the positive lower bound `1 ≤ u(t)` fails a.e. on `(0, T)` for the weak solution
`driftDiffusionSolU` (and indeed for every weak solution `(u, u', w)`). -/
theorem erratum_parabolic_lower_bound_false {T : ℝ} (hT : 0 < T) :
    ∃ (u : ℝ → TauCeti.W1p0 volume unitIntervalDom 2)
      (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume unitIntervalDom 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))))),
      IsDriftDiffusionWeakSol (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) T
        unitIntervalOneL2 u u' w ∧
      ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1))),
          (1 : ℝ) ≤ TauCeti.W1p.value (u t : TauCeti.W1p volume unitIntervalDom 2) x := by
  refine ⟨driftDiffusionSolU (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) hT unitIntervalOneL2,
    driftDiffusionSolDeriv (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) hT unitIntervalOneL2,
    driftDiffusionSolW (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) hT unitIntervalOneL2,
    driftDiffusionSol_spec (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) hT unitIntervalOneL2,
    fun hge ↦ ?_⟩
  have : (ae (volume.restrict (Ioo 0 T))).NeBot := ae_neBot.mpr fun h0 ↦ by
    have h1 : (volume.restrict (Ioo 0 T)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at h1
    exact (isOpen_Ioo.measure_pos volume ⟨T / 2, by linarith, by linarith⟩).ne' h1
  obtain ⟨t, ht⟩ := hge.exists
  exact not_exists_w1p0_ge_one_unitInterval ⟨_, ht⟩

end Erratum1MaxPrinciple

section Erratum2StarNormBoundedness

/-- 2-cell uniform partition of `Ω = (0, 1)` used to refute `lem:discrete-boundedness`. -/
abbrev erratumMesh2 : PolyhedralMesh unitIntervalDom (Fin 2) (Fin 3) :=
  uniformIntervalPolyhedralMesh 2 (Nat.succ_pos 1)

private lemma fintypeCell_univ_eq :
    (@Finset.univ (Fin 2) erratumMesh2.fintypeCell) = ({0, 1} : Finset (Fin 2)) := by
  ext K; fin_cases K <;> simp

private lemma erratumMesh2_cell0 :
    erratumMesh2.cellDomain 0 = TauCeti.PDE.intervalDomain (0 : ℝ) (1 / 2) := by
  rw [uniformIntervalPolyhedralMesh_cellDomain_eq_intervalDomain]
  norm_num

private lemma interiorFace_unique (e : ↥erratumMesh2.mesh.interiorFaces) : e.1 = (1 : Fin 3) := by
  let v : Fin 3 := e.1
  have he : v ∈ erratumMesh2.mesh.interiorFaces := e.2
  rw [uniformIntervalPolyhedralMesh_mesh,
    HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff] at he
  change v = 1
  ext; omega

private lemma erratumMesh2_intFace_mem :
    (1 : Fin 3) ∈ erratumMesh2.mesh.interiorFaces := by
  rw [uniformIntervalPolyhedralMesh_mesh,
    HybridHighOrder.mem_interiorFaces_uniformIntervalMesh_iff]
  norm_num

private noncomputable def intFace1 : ↥erratumMesh2.mesh.interiorFaces :=
  ⟨1, erratumMesh2_intFace_mem⟩

private lemma intFace1_eq (e : ↥erratumMesh2.mesh.interiorFaces) : e = intFace1 :=
  Subtype.ext (interiorFace_unique e)

private lemma intFace1_left : erratumMesh2.faceLeft intFace1 = 0 := by
  ext; exact uniformIntervalPolyhedralMesh_faceLeft 2 (Nat.succ_pos 1) intFace1

private lemma intFace1_right : erratumMesh2.faceRight intFace1 = 1 := by
  ext; exact uniformIntervalPolyhedralMesh_faceRight 2 (Nat.succ_pos 1) intFace1

private lemma intFace1_facetSet :
    erratumMesh2.interiorFacetSet intFace1 = {EuclideanSpace.single 0 (1 / 2 : ℝ)} := by
  rw [uniformIntervalPolyhedralMesh_interiorFacetSet]
  norm_num [intFace1]

private lemma intFace1_facetMeshSize :
    erratumMesh2.facetMeshSize intFace1 = (1 / 2 : ℝ) := by
  rw [uniformIntervalPolyhedralMesh_facetMeshSize]
  norm_num

private lemma intFace1_normal :
    erratumMesh2.faceUnitNormal intFace1 = EuclideanSpace.single 0 (1 : ℝ) :=
  uniformIntervalPolyhedralMesh_faceUnitNormal 2 (Nat.succ_pos 1) intFace1

private def lineIso1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ ↦ t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma contDiff_coord0 {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) =
      ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := funext fun x ↦ by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff

private lemma hasGradientAt_coord0_comp {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      (f' (x 0) • EuclideanSpace.single 0 (1 : ℝ)) x := by
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) = f ∘ L0 := funext fun y ↦ by
    simp [L0, EuclideanSpace.inner_single_left]
  have hL0 : L0 x = x 0 := by simp [L0, EuclideanSpace.inner_single_left]
  have hfd0 := (hf (L0 x)).hasFDerivAt.comp x L0.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (f' (L0 x))).comp L0) x := by
    rwa [heq]
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfd using 1
  ext y
  simp [L0, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, hL0]
  ring

private lemma wkp2_cell0_of_contDiff {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ u : TauCeti.Wkp volume (erratumMesh2.cellDomain 0) 2 2,
      (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] f :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ hf.contDiffOn
    (erratumMesh2.cellDomain_bdd 0).isCompact_closure subset_closure (Set.subset_univ _)

private lemma wkp2_gradient_ae_eq_of_contDiff {U : Opens (EuclideanSpace ℝ (Fin 1))}
    (u : TauCeti.Wkp volume U 2 2) {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (hu : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 1)))] f) :
    TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin 1)))] gradient f := by
  have hu1 : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) :
      EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 1)))]
      f := by
    rw [← TauCeti.Wkp.value_succ 1 u]
    exact hu
  have hig := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
    (hf.contDiffOn.of_le (by simp)) hu1
  rw [TauCeti.Wkp.iteratedGradient_zero] at hig
  exact hig.trans (Filter.Eventually.of_forall fun x ↦ by rw [TauCeti.iteratedGradientChain_zero])

private lemma setIntegral_cell0_coord0 (g : ℝ → ℝ) :
    ∫ x in (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1))), g (x 0) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
  have hpre : (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1))) =
      lineIso1 '' Ioo (0 : ℝ) (1 / 2) := by
    ext x
    rw [erratumMesh2_cell0, SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]
    constructor
    · intro hx; refine ⟨x 0, hx, ?_⟩; ext i; fin_cases i; rfl
    · rintro ⟨t, ht, rfl⟩; simpa [lineIso1] using ht
  have hmp : MeasurePreserving lineIso1 volume volume := lineIso1.measurePreserving
  rw [hpre, hmp.setIntegral_image_emb lineIso1.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) (Ioo (0 : ℝ) (1 / 2))]
  have harg : (fun t : ℝ ↦ g ((lineIso1 t) 0)) = g := rfl
  rw [harg, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    integral_Ioc_eq_integral_Ioo]

private lemma muHE0_singleton_eq_one (pt : EuclideanSpace ℝ (Fin 1)) :
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] :
      Measure (EuclideanSpace ℝ (Fin 1))).real {pt} = 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 = 0 := by simp
  rw [hfin, MeasureTheory.Measure.euclideanHausdorffMeasure_zero, Measure.real,
    MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
  simp

private def erratumVFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 2 * x 0

private lemma contDiff_erratumVFun : ContDiff ℝ 2 erratumVFun := by
  unfold erratumVFun
  exact contDiff_const.mul (contDiff_coord0 (0 : Fin 1))

private lemma erratumVFun_mem_poly :
    erratumVFun ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨MvPolynomial.C 2 * MvPolynomial.X 0, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      ((add_le_add (by simp) (MvPolynomial.totalDegree_X (0 : Fin 1)).le).trans_eq (zero_add 1))
  · simp [erratumVFun]

private def erratumVW2_cell0 :
    TauCeti.Wkp volume (erratumMesh2.cellDomain 0) 2 2 :=
  (wkp2_cell0_of_contDiff contDiff_erratumVFun).choose

private lemma erratumVW2_cell0_ae :
    (TauCeti.Wkp.value 2 erratumVW2_cell0 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
      erratumVFun :=
  (wkp2_cell0_of_contDiff contDiff_erratumVFun).choose_spec

private def erratumVHBroken : BrokenH1 erratumMesh2 := fun K ↦
  match K with
  | ⟨0, _⟩ => TauCeti.Wkp.lowerOrder 1 erratumVW2_cell0
  | ⟨1, _⟩ => 0

private lemma erratumVH_zeroBoundary : HasZeroBoundaryTrace erratumMesh2 erratumVHBroken := by
  rw [hasZeroBoundaryTrace_def]
  intro K e he hbd
  have hbd' := (erratumMesh2.mem_boundaryFaces_iff).mp hbd
  have he' := he
  rw [uniformIntervalPolyhedralMesh_mesh,
    HybridHighOrder.isInteriorFace_uniformIntervalMesh_iff] at hbd'
  rw [uniformIntervalPolyhedralMesh_mesh,
    HybridHighOrder.cellFaces_uniformIntervalMesh] at he'
  fin_cases K
  · have he0 : e = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl <;> simp_all
    subst he0
    apply Lp.ext
    have hval : TauCeti.W1p.value (erratumVHBroken 0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
        erratumVFun := by
      change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 erratumVW2_cell0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
      rw [TauCeti.Wkp.value_lowerOrder_one]
      exact erratumVW2_cell0_ae
    have htr := erratumMesh2.cellFacetTraceL_ae_eq_of_continuousOn 0 ⟨0, he⟩
      contDiff_erratumVFun.continuous.continuousOn hval
    have hfac : erratumMesh2.cellFacetSet 0 ⟨0, he⟩ = {EuclideanSpace.single 0 (0 : ℝ)} := by
      rw [uniformIntervalPolyhedralMesh_cellFacetSet]
      simp
    refine htr.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm)
    have hmem : ∀ᵐ x ∂(μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 1))).restrict (erratumMesh2.cellFacetSet 0 ⟨0, he⟩),
        x ∈ erratumMesh2.cellFacetSet 0 ⟨0, he⟩ :=
      ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)
    filter_upwards [hmem] with x hx
    rw [hfac, mem_singleton_iff] at hx
    simp [hx, erratumVFun]
  · change erratumMesh2.cellFacetTraceL 1 ⟨e, he⟩ 0 = 0
    exact map_zero _

/-- Concrete `p = 1` DG test function `v_h ∈ DGSpace erratumMesh2 1` (`2x` on `(0, 1/2)`, `0` on
`(1/2, 1)`). -/
def erratumVH : DGSpace erratumMesh2 1 where
  toBrokenH1 := erratumVHBroken
  zeroBoundary := erratumVH_zeroBoundary
  cellMemPoly K := by
    fin_cases K
    · refine ⟨erratumVFun, erratumVFun_mem_poly, ?_⟩
      change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 erratumVW2_cell0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
      rw [TauCeti.Wkp.value_lowerOrder_one]
      exact erratumVW2_cell0_ae
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      change TauCeti.W1p.value (0 : TauCeti.W1p volume (erratumMesh2.cellDomain 1) 2) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))] _
      rw [← TauCeti.W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _

private lemma erratumVH_grad_cell0 :
    BrokenH1.grad erratumMesh2 erratumVH.toBrokenH1 0 =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun _ ↦ EuclideanSpace.single 0 (2 : ℝ) := by
  have hhg : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt erratumVFun (EuclideanSpace.single 0 (2 : ℝ)) x := fun x ↦ by
    have h := hasGradientAt_coord0_comp
      (fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)) x
    have hsm : (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        EuclideanSpace.single 0 (2 : ℝ) := by
      ext i; fin_cases i; simp
    rw [hsm] at h
    exact h
  have hg := wkp2_gradient_ae_eq_of_contDiff erratumVW2_cell0 contDiff_erratumVFun
    erratumVW2_cell0_ae
  rw [BrokenH1.grad_def]
  change TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 erratumVW2_cell0) =ᵐ[
    volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
  filter_upwards [hg] with x hx
  rw [hx, (hhg x).gradient]

private lemma erratumVH_uJump_ae :
    uJump erratumMesh2 erratumVH.toBrokenH1 intFace1 =ᵐ[erratumMesh2.facetMeasure intFace1]
      fun _ ↦ (1 : ℝ) := by
  have hval0 : ∀ K : Fin 2, K = 0 → TauCeti.W1p.value (erratumVH.toBrokenH1 K) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
      erratumVFun := by
    rintro K rfl
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 erratumVW2_cell0) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
    rw [TauCeti.Wkp.value_lowerOrder_one]
    exact erratumVW2_cell0_ae
  have hval1 : ∀ K : Fin 2, K = 1 → TauCeti.W1p.value (erratumVH.toBrokenH1 K) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
      fun _ ↦ (0 : ℝ) := by
    rintro K rfl
    change TauCeti.W1p.value (0 : TauCeti.W1p volume (erratumMesh2.cellDomain 1) 2) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))] _
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hL := traceLeft_ae_eq_of_continuousOn erratumMesh2 erratumVH.toBrokenH1 intFace1
    contDiff_erratumVFun.continuous.continuousOn (hval0 _ intFace1_left)
  have hR := traceRight_ae_eq_of_continuousOn erratumMesh2 erratumVH.toBrokenH1 intFace1
    continuous_const.continuousOn (hval1 _ intFace1_right)
  have hmem : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      x ∈ erratumMesh2.interiorFacetSet intFace1 :=
    ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)
  filter_upwards [uJump_ae_eq erratumMesh2 erratumVH.toBrokenH1 intFace1, hL, hR, hmem]
    with x hj hxL hxR hxe
  rw [intFace1_facetSet, mem_singleton_iff] at hxe
  rw [hj, hxL, hxR, sub_zero, hxe, erratumVFun]
  simp

private lemma erratumVH_avgGrad_ae :
    avgGrad erratumMesh2 (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH) intFace1 =ᵐ[
      erratumMesh2.facetMeasure intFace1]
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) := by
  let v2 := DGSpace.toBrokenH2 erratumMesh2 1 erratumVH
  have hv1 : BrokenH2.toBrokenH1 erratumMesh2 v2 = erratumVH.toBrokenH1 :=
    DGSpace.toBrokenH1_toBrokenH2 erratumMesh2 erratumVH
  have hval0 : ∀ K : Fin 2, K = 0 →
      TauCeti.W1p.value (BrokenH2.partialW1p erratumMesh2 v2 K 0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ (2 : ℝ) := by
    rintro K rfl
    filter_upwards [BrokenH2.value_partialW1p_ae erratumMesh2 v2 0 0,
      hv1 ▸ erratumVH_grad_cell0] with x hx1 hx2
    rw [hx1, hx2]; simp
  have hval1 : ∀ K : Fin 2, K = 1 →
      TauCeti.W1p.value (BrokenH2.partialW1p erratumMesh2 v2 K 0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ (0 : ℝ) := by
    rintro K rfl
    have hg1 : BrokenH1.grad erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) 1 = 0 := by
      rw [hv1, BrokenH1.grad_def]
      change TauCeti.W1p.gradient (0 : TauCeti.W1p volume (erratumMesh2.cellDomain 1) 2) = 0
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    filter_upwards [BrokenH2.value_partialW1p_ae erratumMesh2 v2 1 0,
      hg1 ▸ Lp.coeFn_zero _ 2 _] with x hx1 hx2
    rw [hx1, hx2]; simp
  have htrL := erratumMesh2.cellFacetTraceL_ae_eq_of_continuousOn
    (erratumMesh2.faceLeft intFace1) (erratumMesh2.leftIdx intFace1)
    (continuous_const (y := (2 : ℝ))).continuousOn (hval0 _ intFace1_left)
  have htrR := erratumMesh2.cellFacetTraceL_ae_eq_of_continuousOn
    (erratumMesh2.faceRight intFace1) (erratumMesh2.rightIdx intFace1)
    continuous_const.continuousOn (hval1 _ intFace1_right)
  have hgL : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      (gradTraceLeft erratumMesh2 v2 intFace1 x) 0 = 2 := by
    filter_upwards [gradTraceLeft_coord_ae erratumMesh2 v2 intFace1 0, htrL] with x hx1 hx2
    rw [hx1, hx2]
  have hgR : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      (gradTraceRight erratumMesh2 v2 intFace1 x) 0 = 0 := by
    have htrR' : (erratumMesh2.cellFacetTraceL (erratumMesh2.faceRight intFace1)
        (erratumMesh2.rightIdx intFace1)
        (BrokenH2.partialW1p erratumMesh2 v2 (erratumMesh2.faceRight intFace1) 0) :
          EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[erratumMesh2.facetMeasure intFace1] fun _ ↦ 0 := by
      change Filter.Eventually _ (ae (erratumMesh2.facetMeasure intFace1))
      rwa [← erratumMesh2.facetMeasure_right_eq intFace1]
    filter_upwards [gradTraceRight_coord_ae erratumMesh2 v2 intFace1 0, htrR'] with x hx1 hx2
    rw [hx1, hx2]
  filter_upwards [avgGrad_ae_eq erratumMesh2 v2 intFace1, hgL, hgR] with x havg h1 h2
  ext i
  rw [Subsingleton.elim i 0, havg, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1, h2]
  simp

private def erratumWFun (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (2 * x 0) ^ (n + 2) / Real.sqrt (n + 2)

private lemma contDiff_erratumWFun (n : ℕ) : ContDiff ℝ 2 (erratumWFun n) := by
  unfold erratumWFun
  exact ((contDiff_const.mul (contDiff_coord0 (0 : Fin 1))).pow (n + 2)).div_const _

private def erratumWW2_cell0 (n : ℕ) :
    TauCeti.Wkp volume (erratumMesh2.cellDomain 0) 2 2 :=
  (wkp2_cell0_of_contDiff (contDiff_erratumWFun n)).choose

private lemma erratumWW2_cell0_ae (n : ℕ) :
    (TauCeti.Wkp.value 2 (erratumWW2_cell0 n) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
      erratumWFun n :=
  (wkp2_cell0_of_contDiff (contDiff_erratumWFun n)).choose_spec

private def erratumW (n : ℕ) : BrokenH2 erratumMesh2 := fun K ↦
  match K with
  | ⟨0, _⟩ => erratumWW2_cell0 n
  | ⟨1, _⟩ => 0

private lemma erratumWFun_grad_val (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (erratumWFun n) x =
      (2 * Real.sqrt (n + 2) * (2 * x 0) ^ (n + 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ (2 * t) ^ (n + 2) / Real.sqrt (n + 2)
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (n + 2) * (2 * t) ^ (n + 1)
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hpow := (hinner.pow (n + 2)).div_const (Real.sqrt (n + 2))
    convert hpow using 1
    dsimp only [g']
    have hsq : Real.sqrt (n + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul : Real.sqrt (n + 2) * Real.sqrt (n + 2) = (n : ℝ) + 2 :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hsq]
    push_cast
    rw [sq, hmul]
  exact (hasGradientAt_coord0_comp hg x).gradient

private lemma erratumW_grad_cell0 (n : ℕ) :
    BrokenH1.grad erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) 0 =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (2 * Real.sqrt (n + 2) * (2 * x 0) ^ (n + 1)) •
        EuclideanSpace.single 0 (1 : ℝ) := by
  have hg := wkp2_gradient_ae_eq_of_contDiff (erratumWW2_cell0 n) (contDiff_erratumWFun n)
    (erratumWW2_cell0_ae n)
  rw [BrokenH1.grad_def, BrokenH2.toBrokenH1_def]
  change TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (erratumWW2_cell0 n)) =ᵐ[
    volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
  filter_upwards [hg] with x hx
  rw [hx, erratumWFun_grad_val]

private lemma erratumW_l2_sq_le (n : ℕ) :
    brokenL2NormSq erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) ≤ 1 / 2 := by
  rw [brokenL2NormSq_def]
  have h1 : TauCeti.W1p.value (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) 1) = 0 := by
    rw [BrokenH2.toBrokenH1_def]
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (0 :
      TauCeti.Wkp volume (erratumMesh2.cellDomain 1) 2 2)) = 0
    rw [TauCeti.Wkp.value_lowerOrder_one, ← TauCeti.Wkp.valueL_apply, map_zero]
  rw [fintypeCell_univ_eq, Finset.sum_pair (by decide), h1, norm_zero, zero_pow two_ne_zero,
    add_zero, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hval0 : TauCeti.W1p.value (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) 0) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))]
      erratumWFun n := by
    rw [BrokenH2.toBrokenH1_def]
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (erratumWW2_cell0 n)) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
    rw [TauCeti.Wkp.value_lowerOrder_one]
    exact erratumWW2_cell0_ae n
  have hint_eq : ∫ x in (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1))),
        (TauCeti.W1p.value (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) 0) x) ^ 2 =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (erratumWFun n (lineIso1 t)) ^ 2 := by
    rw [← setIntegral_cell0_coord0 (fun t ↦ (erratumWFun n (lineIso1 t)) ^ 2)]
    refine integral_congr_ae (hval0.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    rfl
  rw [hint_eq]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (erratumWFun n (lineIso1 t)) ^ 2 ≤ 1 := fun t ht ↦ by
    rw [Set.mem_Icc] at ht
    have h0t : 0 ≤ 2 * t := by linarith [ht.1]
    have ht1 : 2 * t ≤ 1 := by linarith [ht.2]
    have hpow : (2 * t) ^ (n + 2) ≤ 1 := pow_le_one₀ h0t ht1
    have hsq : 1 ≤ Real.sqrt ((n : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
    have hcoord : (lineIso1 t : EuclideanSpace ℝ (Fin 1)) 0 = t := rfl
    have heq_w : erratumWFun n (lineIso1 t) = (2 * t) ^ (n + 2) / Real.sqrt (n + 2) := by
      rw [erratumWFun, hcoord]
    rw [heq_w]
    have hval : 0 ≤ (2 * t) ^ (n + 2) / Real.sqrt (n + 2) :=
      div_nonneg (pow_nonneg h0t _) (Real.sqrt_nonneg _)
    have hval_le : (2 * t) ^ (n + 2) / Real.sqrt (n + 2) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (hpow.trans hsq)
    nlinarith
  have hcont : Continuous (fun t ↦ (erratumWFun n (lineIso1 t)) ^ 2) :=
    ((contDiff_erratumWFun n).continuous.comp lineIso1.continuous).pow 2
  calc ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (erratumWFun n (lineIso1 t)) ^ 2
      ≤ ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable (0 : ℝ) (1 / 2))
          (continuous_const.intervalIntegrable (0 : ℝ) (1 / 2)) hbd
    _ = 1 / 2 := by simp

private lemma erratumW_grad_sq_le (n : ℕ) :
    brokenH1GradNormSq erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) ≤ 2 := by
  rw [brokenH1GradNormSq_def]
  have h1 : TauCeti.W1p.gradient (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) 1) = 0 := by
    rw [BrokenH2.toBrokenH1_def]
    change TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1
      (0 : TauCeti.Wkp volume (erratumMesh2.cellDomain 1) 2 2)) = 0
    rw [← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrderL_apply, map_zero,
      ← TauCeti.W1p.gradientL_apply, map_zero]
  rw [fintypeCell_univ_eq, Finset.sum_pair (by decide), h1, norm_zero, zero_pow two_ne_zero,
    add_zero, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hint_eq : ∫ x in (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1))),
        ‖TauCeti.W1p.gradient (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) 0) x‖ ^ 2 =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (4 * ((n : ℝ) + 2) * (2 : ℝ) ^ (2 * n + 2)) * t ^ (2 * n + 2) := by
    rw [← setIntegral_cell0_coord0]
    refine integral_congr_ae ((erratumW_grad_cell0 n).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [BrokenH1.grad_def] at hx
    rw [hx, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have h2n : ((2 * x 0) ^ (n + 1)) ^ 2 = (2 : ℝ) ^ (2 * n + 2) * (x 0) ^ (2 * n + 2) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
    rw [h2, h2n]; ring
  rw [hint_eq, intervalIntegral.integral_const_mul, integral_pow]
  have h12 : ((1 / 2 : ℝ) ^ (2 * n + 2 + 1) - (0 : ℝ) ^ (2 * n + 2 + 1)) =
      (1 / 2 : ℝ) ^ (2 * n + 3) := by simp
  rw [h12, one_div, inv_pow]
  have hpow_eq : (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ (2 * n + 3))⁻¹ = 1 / 2 := by
    rw [show (2 : ℝ) ^ (2 * n + 3) = (2 : ℝ) ^ (2 * n + 2) * 2 from by rw [← pow_succ],
      mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, one_div]
  have hnum : (4 * ((n : ℝ) + 2) * (2 : ℝ) ^ (2 * n + 2)) *
      (((2 : ℝ) ^ (2 * n + 3))⁻¹ / ((2 * n + 2 : ℕ) + 1)) =
      (2 * (n : ℝ) + 4) / (2 * (n : ℝ) + 3) := by
    calc (4 * ((n : ℝ) + 2) * (2 : ℝ) ^ (2 * n + 2)) *
          (((2 : ℝ) ^ (2 * n + 3))⁻¹ / ((2 * n + 2 : ℕ) + 1))
        = (4 * ((n : ℝ) + 2) / ((2 * n + 2 : ℕ) + 1)) *
            ((2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ (2 * n + 3))⁻¹) := by ring
      _ = (4 * ((n : ℝ) + 2) / ((2 * n + 2 : ℕ) + 1)) * (1 / 2) := by rw [hpow_eq]
      _ = (2 * (n : ℝ) + 4) / (2 * (n : ℝ) + 3) := by push_cast; ring
  rw [hnum, div_le_iff₀ (by positivity)]
  linarith

private lemma erratumW_uJump_ae (n : ℕ) :
    uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1 =ᵐ[
      erratumMesh2.facetMeasure intFace1] fun _ ↦ 1 / Real.sqrt (n + 2) := by
  have hval0 : ∀ K : Fin 2, K = 0 →
      TauCeti.W1p.value (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) K) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        erratumWFun n := by
    rintro K rfl
    rw [BrokenH2.toBrokenH1_def]
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (erratumWW2_cell0 n)) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 0 : Set (EuclideanSpace ℝ (Fin 1)))] _
    rw [TauCeti.Wkp.value_lowerOrder_one]
    exact erratumWW2_cell0_ae n
  have hval1 : ∀ K : Fin 2, K = 1 →
      TauCeti.W1p.value (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n) K) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ (0 : ℝ) := by
    rintro K rfl
    rw [BrokenH2.toBrokenH1_def]
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (0 :
      TauCeti.Wkp volume (erratumMesh2.cellDomain 1) 2 2)) =ᵐ[
      volume.restrict (erratumMesh2.cellDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))] _
    rw [TauCeti.Wkp.value_lowerOrder_one, ← TauCeti.Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hL := traceLeft_ae_eq_of_continuousOn erratumMesh2
    (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1
    (contDiff_erratumWFun n).continuous.continuousOn (hval0 _ intFace1_left)
  have hR := traceRight_ae_eq_of_continuousOn erratumMesh2
    (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1
    continuous_const.continuousOn (hval1 _ intFace1_right)
  have hmem : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      x ∈ erratumMesh2.interiorFacetSet intFace1 :=
    ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)
  filter_upwards [uJump_ae_eq erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n))
      intFace1, hL, hR, hmem] with x hj hxL hxR hxe
  rw [intFace1_facetSet, mem_singleton_iff] at hxe
  rw [hj, hxL, hxR, sub_zero, hxe, erratumWFun]
  simp

private lemma erratumW_jump_norm_sq (n : ℕ) :
    ‖jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1‖ ^ 2 =
      1 / ((n : ℝ) + 2) := by
  rw [norm_jumpVec_eq_norm_uJump, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : ∫ x, ⟪uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1 x,
        uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) intFace1 x⟫_ℝ
        ∂erratumMesh2.facetMeasure intFace1 =
      ∫ _ in ({EuclideanSpace.single 0 (1 / 2 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1))),
        (1 / Real.sqrt (n + 2)) ^ 2 ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] := by
    have hae : (fun x ↦ ⟪uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n))
          intFace1 x, uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n))
          intFace1 x⟫_ℝ) =ᵐ[erratumMesh2.facetMeasure intFace1]
        fun _ ↦ (1 / Real.sqrt (n + 2)) ^ 2 := by
      filter_upwards [erratumW_uJump_ae n] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae]
    change ∫ _ in erratumMesh2.interiorFacetSet intFace1, _ ∂_ = _
    rw [intFace1_facetSet]
  rw [hint, MeasureTheory.integral_singleton, muHE0_singleton_eq_one, one_smul, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]

private lemma erratumW_dgStarNorm_le (n : ℕ) :
    dgStarNorm erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
      (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) ≤ Real.sqrt (7 / 2) := by
  rw [dgStarNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hgradPsi0 : ∀ e : ↥erratumMesh2.mesh.interiorFaces,
      gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e = 0 := by
    intro e
    apply Lp.ext
    have h0 : gradWkp (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) = 0 := by
      rw [gradWkp_def, ← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrderL_apply, map_zero,
        ← TauCeti.W1p.gradientL_apply, map_zero]
    have hbd := abs_gradPsiDotNormal_ae_le erratumMesh2
      (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e
    rw [h0, norm_zero] at hbd
    filter_upwards [hbd, Lp.coeFn_zero ℝ 2 (erratumMesh2.facetMeasure e)] with x hx hz
    rw [hz, Pi.zero_apply]
    exact abs_nonpos_iff.mp hx
  rw [dgStarNormSq_def, dgEnergyNormSq_def, sipNormSq_def]
  have hsum_adv1 : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
      ∫ x in erratumMesh2.interiorFacetSet e,
        |gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e x| *
          (uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ?_
    have hae : (gradPsiDotNormal erratumMesh2
        (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        erratumMesh2.facetMeasure e] 0 := by
      rw [hgradPsi0 e]; exact Lp.coeFn_zero ℝ 2 (erratumMesh2.facetMeasure e)
    filter_upwards [hae] with x hx
    rw [hx, Pi.zero_apply, abs_zero, zero_mul]
  have hsum_adv2 : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
      ∫ x in erratumMesh2.interiorFacetSet e,
        |gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e x| *
          (avg erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ?_
    have hae : (gradPsiDotNormal erratumMesh2
        (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        erratumMesh2.facetMeasure e] 0 := by
      rw [hgradPsi0 e]; exact Lp.coeFn_zero ℝ 2 (erratumMesh2.facetMeasure e)
    filter_upwards [hae] with x hx
    rw [hx, Pi.zero_apply, abs_zero, zero_mul]
  have hsum_jmp : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
      (1 / erratumMesh2.facetMeshSize e) *
        ‖jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)) e‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single intFace1 (fun e _ hne ↦ absurd (intFace1_eq e) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [intFace1_facetMeshSize, erratumW_jump_norm_sq]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    calc (1 / (1 / 2 : ℝ)) * (1 / ((n : ℝ) + 2)) = 2 / ((n : ℝ) + 2) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hn
  rw [hsum_adv1, hsum_adv2, mul_zero, mul_zero, add_zero, add_zero, one_mul, one_mul]
  linarith [erratumW_l2_sq_le n, erratumW_grad_sq_le n]

private lemma erratumW_avgGrad_ae (n : ℕ) :
    avgGrad erratumMesh2 (erratumW n) intFace1 =ᵐ[erratumMesh2.facetMeasure intFace1]
      fun _ ↦ Real.sqrt (n + 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  have hg_tr0 : ∀ K : Fin 2, K = 0 →
      TauCeti.W1p.value (BrokenH2.partialW1p erratumMesh2 (erratumW n) K 0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ 2 * Real.sqrt (n + 2) * (2 * x 0) ^ (n + 1) := by
    rintro K rfl
    filter_upwards [BrokenH2.value_partialW1p_ae erratumMesh2 (erratumW n) 0 0,
      erratumW_grad_cell0 n] with x hx1 hx2
    rw [hx1, hx2]; simp
  have hg_tr1 : ∀ K : Fin 2, K = 1 →
      TauCeti.W1p.value (BrokenH2.partialW1p erratumMesh2 (erratumW n) K 0) =ᵐ[
        volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ (0 : ℝ) := by
    rintro K rfl
    have hp0 : BrokenH2.partialW1p erratumMesh2 (erratumW n) 1 0 = 0 := by
      rw [BrokenH2.partialW1p_def]
      change wkpPartialW1pL 0 (0 : TauCeti.Wkp volume (erratumMesh2.cellDomain 1) 2 2) = 0
      exact map_zero _
    rw [hp0, ← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      2 * Real.sqrt (n + 2) * (2 * x 0) ^ (n + 1)) :=
    continuous_const.mul ((continuous_const.mul (contDiff_coord0 (0 : Fin 1)).continuous).pow _)
  have htrL := erratumMesh2.cellFacetTraceL_ae_eq_of_continuousOn
    (erratumMesh2.faceLeft intFace1) (erratumMesh2.leftIdx intFace1)
    hcont_g.continuousOn (hg_tr0 _ intFace1_left)
  have htrR := erratumMesh2.cellFacetTraceL_ae_eq_of_continuousOn
    (erratumMesh2.faceRight intFace1) (erratumMesh2.rightIdx intFace1)
    continuous_const.continuousOn (hg_tr1 _ intFace1_right)
  have hmem : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      x ∈ erratumMesh2.interiorFacetSet intFace1 :=
    ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _)
  have hgL : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      (gradTraceLeft erratumMesh2 (erratumW n) intFace1 x) 0 = 2 * Real.sqrt (n + 2) := by
    filter_upwards [gradTraceLeft_coord_ae erratumMesh2 (erratumW n) intFace1 0, htrL, hmem]
      with x hx1 hx2 hxe
    rw [intFace1_facetSet, mem_singleton_iff] at hxe
    rw [hx1, hx2, hxe]; simp
  have hgR : ∀ᵐ x ∂erratumMesh2.facetMeasure intFace1,
      (gradTraceRight erratumMesh2 (erratumW n) intFace1 x) 0 = 0 := by
    have htrR' : (erratumMesh2.cellFacetTraceL (erratumMesh2.faceRight intFace1)
        (erratumMesh2.rightIdx intFace1)
        (BrokenH2.partialW1p erratumMesh2 (erratumW n) (erratumMesh2.faceRight intFace1) 0) :
          EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[erratumMesh2.facetMeasure intFace1] fun _ ↦ 0 := by
      change Filter.Eventually _ (ae (erratumMesh2.facetMeasure intFace1))
      rwa [← erratumMesh2.facetMeasure_right_eq intFace1]
    filter_upwards [gradTraceRight_coord_ae erratumMesh2 (erratumW n) intFace1 0, htrR']
      with x hx1 hx2
    rw [hx1, hx2]
  filter_upwards [avgGrad_ae_eq erratumMesh2 (erratumW n) intFace1, hgL, hgR] with x havg h1 h2
  ext i
  rw [Subsingleton.elim i 0, havg, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1, h2]
  simp

private lemma erratumW_cAh_upper (n : ℕ) :
    cAh erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
        (erratumW n) (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH) ≤
      (Real.sqrt (1 / 2) * ‖BrokenH1.globalL2 erratumMesh2 erratumVH.toBrokenH1‖ +
        Real.sqrt 2 * Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) +
        3) - Real.sqrt (n + 2) := by
  let w1 := BrokenH2.toBrokenH1 erratumMesh2 (erratumW n)
  let v2 := DGSpace.toBrokenH2 erratumMesh2 1 erratumVH
  have hv1 : BrokenH2.toBrokenH1 erratumMesh2 v2 = erratumVH.toBrokenH1 :=
    DGSpace.toBrokenH1_toBrokenH2 erratumMesh2 erratumVH
  have hbh : formBh erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 w1
      (BrokenH2.toBrokenH1 erratumMesh2 v2) = 0 := by
    rw [formBh_def]
    have hg0 : gradWkp (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) = 0 := by
      rw [gradWkp_def, ← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrderL_apply, map_zero,
        ← TauCeti.W1p.gradientL_apply, map_zero]
    have hvol : ∑ K ∈ (@Finset.univ (Fin 2) erratumMesh2.fintypeCell),
        ∫ x in (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))),
          TauCeti.W1p.value (w1 K) x *
            ⟪gradWkp (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) x,
              TauCeti.W1p.gradient (BrokenH2.toBrokenH1 erratumMesh2 v2 K) x⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun K _ ↦ integral_eq_zero_of_ae ?_
      have hae : (gradWkp (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[
          volume.restrict (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
        rw [hg0]
        exact ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (erratumMesh2.cellDomain_subset K))
          (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) ⊤ _)
      filter_upwards [hae] with x hx
      simp [hx]
    have hfac : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
        (∫ x in erratumMesh2.interiorFacetSet e,
            gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e x *
              avg erratumMesh2 w1 e x *
              uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] -
          (1 / 2 : ℝ) * ∫ x in erratumMesh2.interiorFacetSet e,
            |gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e x| *
              uJump erratumMesh2 w1 e x *
              uJump erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1]) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hn0 := abs_gradPsiDotNormal_ae_le erratumMesh2
        (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e
      rw [hg0, norm_zero] at hn0
      have hae : ∀ᵐ x ∂erratumMesh2.facetMeasure e,
          gradPsiDotNormal erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) e x = 0 :=
        hn0.mono fun x hx ↦ abs_nonpos_iff.mp hx
      rw [integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx]),
        integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx]), mul_zero, sub_zero]
    rw [hvol, hfac, sub_zero]
  have hl2 : ⟪BrokenH1.globalL2 erratumMesh2 w1,
      BrokenH1.globalL2 erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2)⟫_ℝ ≤
      Real.sqrt (1 / 2) * ‖BrokenH1.globalL2 erratumMesh2 erratumVH.toBrokenH1‖ := by
    rw [hv1]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_globalL2_sq]
    exact erratumW_l2_sq_le n
  have hvol : ∑ K ∈ (@Finset.univ (Fin 2) erratumMesh2.fintypeCell),
      ∫ x in (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪BrokenH1.grad erratumMesh2 w1 K x,
          BrokenH1.grad erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) K x⟫_ℝ ≤
      Real.sqrt 2 * Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) := by
    rw [hv1]
    have hcell : ∀ K : Fin 2,
        ∫ x in (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪BrokenH1.grad erratumMesh2 w1 K x,
            BrokenH1.grad erratumMesh2 erratumVH.toBrokenH1 K x⟫_ℝ ≤
          ‖TauCeti.W1p.gradient (w1 K)‖ * ‖TauCeti.W1p.gradient (erratumVH.toBrokenH1 K)‖ := by
      intro K
      rw [BrokenH1.grad_def, BrokenH1.grad_def, ← L2.inner_def]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hsum : ∑ K ∈ (@Finset.univ (Fin 2) erratumMesh2.fintypeCell),
        ‖TauCeti.W1p.gradient (w1 K)‖ * ‖TauCeti.W1p.gradient (erratumVH.toBrokenH1 K)‖ ≤
        Real.sqrt (brokenH1GradNormSq erratumMesh2 w1) *
          Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (@Finset.univ (Fin 2) erratumMesh2.fintypeCell)
        (fun K ↦ ‖TauCeti.W1p.gradient (w1 K)‖)
        (fun K ↦ ‖TauCeti.W1p.gradient (erratumVH.toBrokenH1 K)‖)
      have hsq := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      rw [← brokenH1GradNormSq_def, ← brokenH1GradNormSq_def] at hsq
      exact hsq
    calc ∑ K ∈ (@Finset.univ (Fin 2) erratumMesh2.fintypeCell),
            ∫ x in (erratumMesh2.cellDomain K : Set (EuclideanSpace ℝ (Fin 1))),
              ⟪BrokenH1.grad erratumMesh2 w1 K x,
                BrokenH1.grad erratumMesh2 erratumVH.toBrokenH1 K x⟫_ℝ
        ≤ ∑ K ∈ (@Finset.univ (Fin 2) erratumMesh2.fintypeCell),
            ‖TauCeti.W1p.gradient (w1 K)‖ * ‖TauCeti.W1p.gradient (erratumVH.toBrokenH1 K)‖ :=
          Finset.sum_le_sum fun K _ ↦ hcell K
      _ ≤ Real.sqrt (brokenH1GradNormSq erratumMesh2 w1) *
            Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) := hsum
      _ ≤ Real.sqrt 2 * Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (erratumW_grad_sq_le n))
            (Real.sqrt_nonneg _)
  have hsym : - ∫ x in erratumMesh2.interiorFacetSet intFace1,
      ⟪jumpVec erratumMesh2 w1 intFace1 x, avgGrad erratumMesh2 v2 intFace1 x⟫_ℝ
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] ≤ 1 := by
    have heq : ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 w1 intFace1 x, avgGrad erratumMesh2 v2 intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] =
        1 / Real.sqrt (n + 2) := by
      have hae : (fun x ↦ ⟪jumpVec erratumMesh2 w1 intFace1 x,
            avgGrad erratumMesh2 v2 intFace1 x⟫_ℝ) =ᵐ[erratumMesh2.facetMeasure intFace1]
          fun _ ↦ 1 / Real.sqrt (n + 2) := by
        filter_upwards [jumpVec_ae_eq erratumMesh2 w1 intFace1, erratumW_uJump_ae n,
          erratumVH_avgGrad_ae] with x hj hu ha
        rw [hj, hu, ha, intFace1_normal, real_inner_smul_left, real_inner_self_eq_norm_sq,
          PiLp.norm_single, norm_one, one_pow, mul_one]
      rw [integral_congr_ae hae]
      change ∫ _ in erratumMesh2.interiorFacetSet intFace1, _ ∂_ = _
      rw [intFace1_facetSet, MeasureTheory.integral_singleton, muHE0_singleton_eq_one, one_smul]
    rw [heq]
    have hnn : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 2) := by positivity
    linarith
  have hpen : (1 / erratumMesh2.facetMeshSize intFace1) *
      ∫ x in erratumMesh2.interiorFacetSet intFace1,
        ⟪jumpVec erratumMesh2 w1 intFace1 x,
          jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] ≤ 2 := by
    have heq : ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 w1 intFace1 x,
            jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] =
        1 / Real.sqrt (n + 2) := by
      have hae : (fun x ↦ ⟪jumpVec erratumMesh2 w1 intFace1 x,
            jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x⟫_ℝ) =ᵐ[
            erratumMesh2.facetMeasure intFace1]
          fun _ ↦ 1 / Real.sqrt (n + 2) := by
        rw [hv1]
        filter_upwards [jumpVec_ae_eq erratumMesh2 w1 intFace1, erratumW_uJump_ae n,
          jumpVec_ae_eq erratumMesh2 erratumVH.toBrokenH1 intFace1,
          erratumVH_uJump_ae] with x hj1 hu1 hj2 hu2
        rw [hj1, hu1, hj2, hu2, one_smul, intFace1_normal, real_inner_smul_left,
          real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow, mul_one]
      rw [integral_congr_ae hae]
      change ∫ _ in erratumMesh2.interiorFacetSet intFace1, _ ∂_ = _
      rw [intFace1_facetSet, MeasureTheory.integral_singleton, muHE0_singleton_eq_one, one_smul]
    rw [intFace1_facetMeshSize, heq]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
    calc (1 / (1 / 2 : ℝ)) * (1 / Real.sqrt ((n : ℝ) + 2)) = 2 / Real.sqrt ((n : ℝ) + 2) := by ring
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one h1
      _ = 2 := by ring
  have hcons : - ∫ x in erratumMesh2.interiorFacetSet intFace1,
      ⟪jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x,
        avgGrad erratumMesh2 (erratumW n) intFace1 x⟫_ℝ
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = -Real.sqrt (n + 2) := by
    have heq : ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x,
            avgGrad erratumMesh2 (erratumW n) intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] =
        Real.sqrt (n + 2) := by
      have hae : (fun x ↦ ⟪jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x,
            avgGrad erratumMesh2 (erratumW n) intFace1 x⟫_ℝ) =ᵐ[erratumMesh2.facetMeasure intFace1]
          fun _ ↦ Real.sqrt (n + 2) := by
        rw [hv1]
        filter_upwards [jumpVec_ae_eq erratumMesh2 erratumVH.toBrokenH1 intFace1,
          erratumVH_uJump_ae, erratumW_avgGrad_ae n] with x hj hu ha
        rw [hj, hu, one_smul, ha, intFace1_normal, real_inner_smul_right,
          real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow, mul_one]
      rw [integral_congr_ae hae]
      change ∫ _ in erratumMesh2.interiorFacetSet intFace1, _ ∂_ = _
      rw [intFace1_facetSet, MeasureTheory.integral_singleton, muHE0_singleton_eq_one, one_smul]
    rw [heq]
  rw [cAh_def, hbh, add_zero, one_mul, formAh_def]
  have hsum_int : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
        (∫ x in erratumMesh2.interiorFacetSet e,
            ⟪jumpVec erratumMesh2 w1 e x, avgGrad erratumMesh2 v2 e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] +
          ∫ x in erratumMesh2.interiorFacetSet e,
            ⟪jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) e x,
              avgGrad erratumMesh2 (erratumW n) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] -
          (1 / erratumMesh2.facetMeshSize e) * ∫ x in erratumMesh2.interiorFacetSet e,
            ⟪jumpVec erratumMesh2 w1 e x,
              jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1]) =
      ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 w1 intFace1 x, avgGrad erratumMesh2 v2 intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] +
        ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x,
            avgGrad erratumMesh2 (erratumW n) intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] -
        (1 / erratumMesh2.facetMeshSize intFace1) * ∫ x in erratumMesh2.interiorFacetSet intFace1,
          ⟪jumpVec erratumMesh2 w1 intFace1 x,
            jumpVec erratumMesh2 (BrokenH2.toBrokenH1 erratumMesh2 v2) intFace1 x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] :=
    Finset.sum_eq_single intFace1 (fun e _ hne ↦ absurd (intFace1_eq e) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  dsimp only [w1, v2] at hl2 hvol hsym hpen hcons hsum_int
  rw [hsum_int]
  linarith

/-- **Erratum 2a (`lem:discrete-boundedness`)**: the unsigned boundedness inequality
`cA_h(w, v) ≤ C_b |||w|||_* |||v|||` fails over `BrokenH2 erratumMesh2 × DGSpace erratumMesh2 1`
for every `C_b : ℝ`. -/
theorem erratum_discrete_boundedness_unsigned_false :
    ¬ ∃ C_b : ℝ, ∀ (w : BrokenH2 erratumMesh2) (v : DGSpace erratumMesh2 1),
      cAh erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1 w
          (DGSpace.toBrokenH2 erratumMesh2 1 v) ≤
        C_b * dgStarNorm erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
            (BrokenH2.toBrokenH1 erratumMesh2 w) *
          dgEnergyNorm erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
            v.toBrokenH1 := by
  rintro ⟨C_b, hbd⟩
  let ψ0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2 := 0
  let C₀ : ℝ := Real.sqrt (1 / 2) * ‖BrokenH1.globalL2 erratumMesh2 erratumVH.toBrokenH1‖ +
    Real.sqrt 2 * Real.sqrt (brokenH1GradNormSq erratumMesh2 erratumVH.toBrokenH1) + 3
  let B : ℝ := max C_b 0 * Real.sqrt (7 / 2) * dgEnergyNorm erratumMesh2 ψ0 1 1 1
    erratumVH.toBrokenH1 + C₀
  obtain ⟨N, hN⟩ := exists_nat_gt (B ^ 2)
  have hneg : cAh erratumMesh2 ψ0 1 1 1 (-erratumW N)
      (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH) =
      -cAh erratumMesh2 ψ0 1 1 1 (erratumW N)
        (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH) := by
    have h := cAh_sub_left erratumMesh2 ψ0 1 1 1 (0 : BrokenH2 erratumMesh2) (erratumW N)
      (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH)
    have h0 : cAh erratumMesh2 ψ0 1 1 1 (0 : BrokenH2 erratumMesh2)
        (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH) = 0 := by
      have h2 := cAh_sub_left erratumMesh2 ψ0 1 1 1 (0 : BrokenH2 erratumMesh2) 0
        (DGSpace.toBrokenH2 erratumMesh2 1 erratumVH)
      rw [sub_self] at h2; linarith
    simpa only [zero_sub, h0, zero_sub] using h
  have hstar_neg : dgStarNorm erratumMesh2 ψ0 1 1 1
      (BrokenH2.toBrokenH1 erratumMesh2 (-erratumW N)) =
      dgStarNorm erratumMesh2 ψ0 1 1 1 (BrokenH2.toBrokenH1 erratumMesh2 (erratumW N)) := by
    have haug := dgStarAugNorm_neg erratumMesh2 ψ0 1 1 1 (erratumW N)
    rw [dgStarAugNorm_def, dgStarAugNorm_def] at haug
    have hsq := congrArg (· ^ 2) haug
    rw [Real.sq_sqrt (dgStarAugNormSq_nonneg erratumMesh2 ψ0 zero_le_one zero_le_one zero_le_one _),
      Real.sq_sqrt (dgStarAugNormSq_nonneg erratumMesh2 ψ0 zero_le_one zero_le_one zero_le_one _),
      dgStarAugNormSq_def, dgStarAugNormSq_def] at hsq
    have havg : ∑ e : ↥erratumMesh2.mesh.interiorFaces,
          erratumMesh2.facetMeshSize e * ‖avgGrad erratumMesh2 (-erratumW N) e‖ ^ 2 =
        ∑ e : ↥erratumMesh2.mesh.interiorFaces,
          erratumMesh2.facetMeshSize e * ‖avgGrad erratumMesh2 (erratumW N) e‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hn : avgGrad erratumMesh2 (-erratumW N) e = -avgGrad erratumMesh2 (erratumW N) e := by
        rw [show -erratumW N = (-1 : ℝ) • erratumW N from (neg_one_smul ℝ _).symm, avgGrad_smul,
          neg_one_smul]
      rw [hn, norm_neg]
    rw [dgStarNorm_def, dgStarNorm_def]
    congr 1
    linarith
  have hle := hbd (-erratumW N) erratumVH
  rw [hneg, hstar_neg] at hle
  have hup := erratumW_cAh_upper N
  have hstar_nn := dgStarNorm_nonneg erratumMesh2 ψ0 1 1 1
    (BrokenH2.toBrokenH1 erratumMesh2 (erratumW N))
  have hen_nn := dgEnergyNorm_nonneg erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1
  have hrhs_le : C_b * dgStarNorm erratumMesh2 ψ0 1 1 1
        (BrokenH2.toBrokenH1 erratumMesh2 (erratumW N)) *
        dgEnergyNorm erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1 ≤
      max C_b 0 * Real.sqrt (7 / 2) *
        dgEnergyNorm erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1 := by
    calc C_b * dgStarNorm erratumMesh2 ψ0 1 1 1
            (BrokenH2.toBrokenH1 erratumMesh2 (erratumW N)) *
            dgEnergyNorm erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1
        ≤ max C_b 0 * dgStarNorm erratumMesh2 ψ0 1 1 1
            (BrokenH2.toBrokenH1 erratumMesh2 (erratumW N)) *
            dgEnergyNorm erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hstar_nn) hen_nn
      _ ≤ max C_b 0 * Real.sqrt (7 / 2) *
            dgEnergyNorm erratumMesh2 ψ0 1 1 1 erratumVH.toBrokenH1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (erratumW_dgStarNorm_le N) (le_max_right _ _)) hen_nn
  have hsqrt_le : Real.sqrt (N + 2) ≤ B := by dsimp only [B, C₀]; linarith
  have hsq : (N : ℝ) + 2 ≤ B ^ 2 := by
    calc (N : ℝ) + 2 = (Real.sqrt (N + 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ B ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (N + 2)]) hsqrt_le
  linarith

/-- **Erratum 2b (`lem:discrete-boundedness` / Strang hypothesis)**: the signed boundedness
inequality `|cA_h(w, v)| ≤ C_b |||w|||_* |||v|||` fails over
`BrokenH2 erratumMesh2 × DGSpace erratumMesh2 1` for every `C_b : ℝ`. -/
theorem erratum_discrete_boundedness_false :
    ¬ ∃ C_b : ℝ, ∀ (w : BrokenH2 erratumMesh2) (v : DGSpace erratumMesh2 1),
      |cAh erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1 w
          (DGSpace.toBrokenH2 erratumMesh2 1 v)| ≤
        C_b * dgStarNorm erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
            (BrokenH2.toBrokenH1 erratumMesh2 w) *
          dgEnergyNorm erratumMesh2 (0 : TauCeti.Wkp volume unitIntervalDom ⊤ 2) 1 1 1
            v.toBrokenH1 := by
  rintro ⟨C_b, hbd⟩
  exact erratum_discrete_boundedness_unsigned_false ⟨C_b, fun w v ↦ (le_abs_self _).trans (hbd w v)⟩

end Erratum2StarNormBoundedness

section Erratum3PuncturedSquarePotential

/-- Center `(1/2, 1/2)` of the removed disc in Section 6.3. -/
def holeCenter : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]

/-- Punctured square domain `(0, 1)² \ cl(B_{0.1}(1/2, 1/2))` from Section 6.3. -/
def unitSquareWithHole : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} \ Metric.closedBall holeCenter (1 / 10)
  is_open' := by
    have hsq :
        IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := by
      rw [show {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} =
        {x | 0 < x 0} ∩ {x | x 0 < 1} ∩ ({x | 0 < x 1} ∩ {x | x 1 < 1}) by
        ext x; simp [and_assoc]]
      exact ((isOpen_lt continuous_const (contDiff_coord0 (0 : Fin 2)).continuous).inter
        (isOpen_lt (contDiff_coord0 (0 : Fin 2)).continuous continuous_const)).inter
        ((isOpen_lt continuous_const (contDiff_coord0 (1 : Fin 2)).continuous).inter
          (isOpen_lt (contDiff_coord0 (1 : Fin 2)).continuous continuous_const))
    exact hsq.sdiff Metric.isClosed_closedBall

private lemma unitSquareWithHole_subset_closedBall :
    (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx
  change x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} \
    Metric.closedBall holeCenter (1 / 10) at hx
  rw [Set.mem_sdiff, Set.mem_ofPred_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hx0 : ‖x 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2.1]
  have hx1 : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.2.2.1, hx.1.2.2.2]
  have hsqrt : Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
  simpa only [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    using hsqrt

theorem unitSquareWithHole_isBounded :
    IsBounded (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2))) :=
  (Metric.isBounded_closedBall :
    IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)).subset
    unitSquareWithHole_subset_closedBall

/-- Electric potential `ψ₁(x, y) = 100 sin(π(2x - 1/2))` from Section 6.3. -/
def psi1Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * Real.sin (Real.pi * (2 * x 0 - 1 / 2))

theorem contDiff_psi1Fun : ContDiff ℝ 2 psi1Fun := by
  unfold psi1Fun
  exact contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord0 (0 : Fin 2))).sub contDiff_const)))

/-- `W^{2,∞}` Sobolev realization `psi1Wkp` of `ψ₁` on `unitSquareWithHole`. -/
def psi1Wkp : TauCeti.Wkp volume unitSquareWithHole ⊤ 2 :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ
    contDiff_psi1Fun.contDiffOn (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    unitSquareWithHole_subset_closedBall (Set.subset_univ _)).choose

theorem psi1Wkp_value_ae :
    (TauCeti.Wkp.value 2 psi1Wkp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2)))] psi1Fun :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (K := Metric.closedBall 0 2) 2
    isOpen_univ contDiff_psi1Fun.contDiffOn (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    unitSquareWithHole_subset_closedBall (Set.subset_univ _)).choose_spec

/-- Explicit formula `tr(D²ψ₁(x, y)) = -400 π² sin(π(2x - 1/2))`. -/
theorem laplacian_trace_psi1Fun_eq (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.iteratedGradientChain psi1Fun 1 x) =
      -400 * Real.pi ^ 2 * Real.sin (Real.pi * (2 * x 0 - 1 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ 100 * Real.sin (Real.pi * (2 * t - 1 / 2))
  let g' : ℝ → ℝ := fun t ↦ (200 * Real.pi) * Real.cos (Real.pi * (2 * t - 1 / 2))
  let g'' : ℝ → ℝ := fun t ↦ (-400 * Real.pi ^ 2) * Real.sin (Real.pi * (2 * t - 1 / 2))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e0
  have hL0 : ∀ y : EuclideanSpace ℝ (Fin 2), L0 y = y 0 := fun y ↦ by
    simp [L0, e0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (2 * s - 1 / 2)) (2 * Real.pi) t := by
      convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul Real.pi
        using 1
      ring
    have hsin := (Real.hasDerivAt_sin _).comp t hlin
    exact (hsin.const_mul (100 : ℝ)).congr_deriv (by dsimp only [g']; ring)
  have hg2 : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (2 * s - 1 / 2)) (2 * Real.pi) t := by
      convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul Real.pi
        using 1
      ring
    have hcos := (Real.hasDerivAt_cos _).comp t hlin
    exact (hcos.const_mul (200 * Real.pi)).congr_deriv (by dsimp only [g'']; ring)
  have hgrad : gradient psi1Fun = fun y ↦ g' (y 0) • e0 := by
    funext y
    have heq : psi1Fun = g ∘ L0 := funext fun z ↦ by simp [psi1Fun, g, hL0 z]
    have hfd0 := (hg1 (L0 y)).hasFDerivAt.comp y L0.hasFDerivAt
    have hfd : HasFDerivAt psi1Fun
        ((ContinuousLinearMap.toSpanSingleton ℝ (g' (L0 y))).comp L0) y := by
      rwa [heq]
    have hgr : HasGradientAt psi1Fun (g' (y 0) • e0) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext z
      simp [L0, e0, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_left, hL0 y]
      ring
    exact hgr.gradient
  have hg'_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ g' (y 0)) = g' ∘ L0 :=
    funext fun y ↦ by simp [hL0 y]
  have hfd_grad : HasFDerivAt (gradient psi1Fun)
      (ContinuousLinearMap.smulRight
        ((ContinuousLinearMap.toSpanSingleton ℝ (g'' (L0 x))).comp L0) e0) x := by
    rw [hgrad]
    have hg'_fd0 := (hg2 (L0 x)).hasFDerivAt.comp x L0.hasFDerivAt
    have hg'_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g' (y 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (g'' (L0 x))).comp L0) x := by
      rwa [hg'_eq]
    exact hg'_fd.smul_const e0
  rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, hfd_grad.fderiv]
  let L := ContinuousLinearMap.smulRight
    ((ContinuousLinearMap.toSpanSingleton ℝ (g'' (L0 x))).comp L0) e0
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2)) = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  have h0 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0,
      L (EuclideanSpace.basisFun (Fin 2) ℝ 0)⟫_ℝ = g'' (x 0) := by
    simp only [L, EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      real_inner_smul_right, hL0]
    simp [e0]
  have h1 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1,
      L (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟫_ℝ = 0 := by
    simp only [L, EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, hL0]
    simp
  simp only [ContinuousLinearMap.coe_coe, h0, h1, add_zero]
  dsimp only [g'']

/-- Witness ball center `(1/8, 1/2) ∈ unitSquareWithHole`. -/
def holeWitnessCenter : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 8, 1 / 2]

/-- **Erratum 3 (`sec:numerics` / Section 6.3)**: `Δψ₁ > 0` on the nonempty open ball
`B_{1/20}(1/8, 1/2) ⊂ unitSquareWithHole`, refuting the paper's claim `Δψ₁ ≤ 0`. -/
theorem erratum_sec63_laplacian_psi1_not_nonpos :
    ¬ ∀ᵐ x ∂volume.restrict (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2))),
      laplacianWkp psi1Wkp x ≤ 0 := by
  intro hle
  have hball_sub : Metric.ball holeWitnessCenter (1 / 20 : ℝ) ⊆
      (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc0 : |x 0 - 1 / 8| < 1 / 20 := by
      have h0 : |x 0 - holeWitnessCenter 0| ≤ ‖x - holeWitnessCenter‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - holeWitnessCenter) 0
      have hw0 : holeWitnessCenter 0 = 1 / 8 := by simp [holeWitnessCenter]
      rw [hw0] at h0
      exact h0.trans_lt hx
    have hc1 : |x 1 - 1 / 2| < 1 / 20 := by
      have h1 : |x 1 - holeWitnessCenter 1| ≤ ‖x - holeWitnessCenter‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - holeWitnessCenter) 1
      have hw1 : holeWitnessCenter 1 = 1 / 2 := by simp [holeWitnessCenter]
      rw [hw1] at h1
      exact h1.trans_lt hx
    have hx0_bounds := abs_lt.mp hc0
    have hx1_bounds := abs_lt.mp hc1
    change x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} \
      Metric.closedBall holeCenter (1 / 10)
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, not_le]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    have hh0 : |x 0 - holeCenter 0| ≤ ‖x - holeCenter‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - holeCenter) 0
    have hcen0 : holeCenter 0 = 1 / 2 := by simp [holeCenter]
    rw [hcen0] at hh0
    have hgt : 1 / 10 < |x 0 - 1 / 2| := by
      rw [abs_of_neg (by linarith : x 0 - 1 / 2 < 0)]
      linarith
    exact hgt.trans_le hh0
  have hlap_ae : laplacianWkp psi1Wkp =ᵐ[
      volume.restrict (unitSquareWithHole : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.iteratedGradientChain psi1Fun 1 x) := by
    have hig := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 psi1Wkp
      contDiff_psi1Fun.contDiffOn psi1Wkp_value_ae
    filter_upwards [hig] with x hx
    rw [laplacianWkp_def, hx]
  have hball_ae : ∀ᵐ x ∂volume.restrict (Metric.ball holeWitnessCenter (1 / 20 : ℝ)),
      False := by
    have hle_ball := ae_mono (Measure.restrict_mono hball_sub le_rfl) hle
    have hlap_ball := ae_mono (Measure.restrict_mono hball_sub le_rfl) hlap_ae
    filter_upwards [hle_ball, hlap_ball, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hxle hxlap hxball
    rw [hxlap, laplacian_trace_psi1Fun_eq] at hxle
    rw [Metric.mem_ball, dist_eq_norm] at hxball
    have hc0 : |x 0 - 1 / 8| < 1 / 20 := by
      have h0 : |x 0 - holeWitnessCenter 0| ≤ ‖x - holeWitnessCenter‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - holeWitnessCenter) 0
      have hw0 : holeWitnessCenter 0 = 1 / 8 := by simp [holeWitnessCenter]
      rw [hw0] at h0
      exact h0.trans_lt hxball
    have hxb := abs_lt.mp hc0
    have harg_neg : Real.pi * (2 * x 0 - 1 / 2) < 0 :=
      mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
    have harg_gt : -Real.pi < Real.pi * (2 * x 0 - 1 / 2) := by
      have h1 : -1 < 2 * x 0 - 1 / 2 := by linarith
      nlinarith [Real.pi_pos]
    have hsin_neg : Real.sin (Real.pi * (2 * x 0 - 1 / 2)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt harg_neg harg_gt
    have hpos : 0 < -400 * Real.pi ^ 2 * Real.sin (Real.pi * (2 * x 0 - 1 / 2)) :=
      mul_pos_of_neg_of_neg (by nlinarith [Real.pi_pos]) hsin_neg
    linarith
  have hnull : volume (Metric.ball holeWitnessCenter (1 / 20 : ℝ)) = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
      hball_ae
  have hpos : 0 < volume (Metric.ball holeWitnessCenter (1 / 20 : ℝ)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  exact hpos.ne' hnull

end Erratum3PuncturedSquarePotential

end Papers.arxiv_2410_05040

end

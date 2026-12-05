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

public import Papers.arxiv_2410_05040.DGSpace

/-!
# Section 4: Discrete DG Bilinear Forms and Norms

Formalizes the discrete bilinear forms and norms of Section 4 (`sec:dg-disc`) and Section 6.4 of
Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* `formAh` (`a_h`), `formBh` (`b_h`), `cAh` (`𝒜_h`), `formBetaH` (`β_h`), and `formFrakAh` (`𝔄_h`).
* `sipNorm`, `dgEnergyNorm` (`|||.|||`), unaugmented `dgStarNorm` (`|||.|||_*`), and repaired
  augmented norm `dgStarAugNorm` with triangle inequalities and equivalence on `DGSpace T p`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Discrete Bilinear Forms `a_h`, `b_h`, `𝒜_h`, `β_h`, and `𝔄_h` -/

section DiscreteForms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Symmetric interior penalty (SIP) bilinear form `a_h(w, v)` on `BrokenH2 T × BrokenH2 T`. -/
def formAh (σ : ℝ) (w v : BrokenH2 T) : ℝ :=
  (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T w) K x,
          BrokenH1.grad T (BrokenH2.toBrokenH1 T v) K x⟫_ℝ) -
    ∑ e : ↥T.mesh.interiorFaces,
      (∫ x in T.interiorFacetSet e,
          ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e x, avgGrad T v e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] +
        ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e x, avgGrad T w e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        (σ / T.facetMeshSize e) * ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e x,
            jumpVec T (BrokenH2.toBrokenH1 T v) e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])

theorem formAh_def (σ : ℝ) (w v : BrokenH2 T) : formAh T σ w v =
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T w) K x,
            BrokenH1.grad T (BrokenH2.toBrokenH1 T v) K x⟫_ℝ) -
      ∑ e : ↥T.mesh.interiorFaces,
        (∫ x in T.interiorFacetSet e,
            ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e x, avgGrad T v e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] +
          ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e x, avgGrad T w e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
          (σ / T.facetMeshSize e) * ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e x,
              jumpVec T (BrokenH2.toBrokenH1 T v) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by rfl

theorem formAh_symm (σ : ℝ) (w v : BrokenH2 T) : formAh T σ w v = formAh T σ v w := by
  dsimp only [formAh]
  congr 1
  · refine Finset.sum_congr rfl fun K _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    exact real_inner_comm _ _
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hj : ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e x,
            jumpVec T (BrokenH2.toBrokenH1 T v) e x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e x,
            jumpVec T (BrokenH2.toBrokenH1 T w) e x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hj]; ring

/-- Upwind advection bilinear form `b_h(w, v)` on `BrokenH1 T × BrokenH1 T`. -/
def formBh (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (w v : BrokenH1 T) : ℝ :=
  (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v K) x⟫_ℝ) -
    ∑ e : ↥T.mesh.interiorFaces,
      (∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w e x * uJump T v e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        (μ / 2) * ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * uJump T w e x * uJump T v e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])

theorem formBh_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (w v : BrokenH1 T) :
    formBh T ψ μ w v =
      (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (w K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v K) x⟫_ℝ) -
        ∑ e : ↥T.mesh.interiorFaces,
          (∫ x in T.interiorFacetSet e,
              gradPsiDotNormal T ψ e x * avg T w e x * uJump T v e x
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
            (μ / 2) * ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * uJump T w e x * uJump T v e x
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by rfl

/-- Full backward-Euler DG bilinear form `𝒜_h(w, v) = ⟨w, v⟩_Ω + τ (a_h(w, v) + b_h(w, v))`. -/
def cAh (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w v : BrokenH2 T) : ℝ :=
  ⟪BrokenH1.globalL2 T (BrokenH2.toBrokenH1 T w),
    BrokenH1.globalL2 T (BrokenH2.toBrokenH1 T v)⟫_ℝ +
    τ * (formAh T σ w v + formBh T ψ μ (BrokenH2.toBrokenH1 T w) (BrokenH2.toBrokenH1 T v))

theorem cAh_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w v : BrokenH2 T) :
    cAh T ψ τ σ μ w v =
      ⟪BrokenH1.globalL2 T (BrokenH2.toBrokenH1 T w),
        BrokenH1.globalL2 T (BrokenH2.toBrokenH1 T v)⟫_ℝ +
        τ * (formAh T σ w v +
          formBh T ψ μ (BrokenH2.toBrokenH1 T w) (BrokenH2.toBrokenH1 T v)) := by rfl

/-- Potential-dependent advection form `β_h(Ψ; w, v)` (Section 6.4) for `Ψ ∈ BrokenH2 T` and
`w, v ∈ DGSpace T p`. -/
def formBetaH {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) : ℝ :=
  (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w.toBrokenH1 K) x *
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
            TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ) -
    ∑ e : ↥T.mesh.interiorFaces,
      (∫ x in T.interiorFacetSet e,
          ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w.toBrokenH1 e x *
              uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        (μ / 2) * ∫ x in T.interiorFacetSet e,
          |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w.toBrokenH1 e x *
              uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])

theorem formBetaH_def {p : ℕ} (μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) :
    formBetaH T μ Ψ w v =
      (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (w.toBrokenH1 K) x *
              ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K x,
                TauCeti.W1p.gradient (v.toBrokenH1 K) x⟫_ℝ) -
        ∑ e : ↥T.mesh.interiorFaces,
          (∫ x in T.interiorFacetSet e,
              ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w.toBrokenH1 e x *
                  uJump T v.toBrokenH1 e x
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
            (μ / 2) * ∫ x in T.interiorFacetSet e,
              |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w.toBrokenH1 e x *
                  uJump T v.toBrokenH1 e x
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by rfl

/-- Potential-dependent PNP operator form `𝔄_h(Ψ; w, v) = ⟨w, v⟩_Ω + τ(a_h(w, v) + β_h(Ψ; w, v))`
from Section 6.4. -/
def formFrakAh {p : ℕ} (τ σ μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) : ℝ :=
  ⟪BrokenH1.globalL2 T w.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ +
    τ * (formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p v) + formBetaH T μ Ψ w v)

theorem formFrakAh_def {p : ℕ} (τ σ μ : ℝ) (Ψ : BrokenH2 T) (w v : DGSpace T p) :
    formFrakAh T τ σ μ Ψ w v =
      ⟪BrokenH1.globalL2 T w.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ +
        τ * (formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p v) +
          formBetaH T μ Ψ w v) := by rfl

/-- Compatibility `β_h(Ψ; w, v) = b_h(w, v)` whenever `Ψ ∈ BrokenH2 T` represents `ψ ∈ W^{2,∞}(Ω)`
on cells and interior facets. -/
theorem formBetaH_eq_formBh_of_ae {p : ℕ} (μ : ℝ) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (Ψ : BrokenH2 T)
    (hgrad : ∀ K : Cell, BrokenH1.grad T (BrokenH2.toBrokenH1 T Ψ) K =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))] gradWkp ψ)
    (hfac : ∀ e : ↥T.mesh.interiorFaces,
      (fun x ↦ ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ) =ᵐ[T.facetMeasure e]
        gradPsiDotNormal T ψ e)
    (w v : DGSpace T p) :
    formBetaH T μ Ψ w v = formBh T ψ μ w.toBrokenH1 v.toBrokenH1 := by
  dsimp only [formBetaH, formBh]
  congr 1
  · refine Finset.sum_congr rfl fun K _ ↦ integral_congr_ae ?_
    filter_upwards [hgrad K] with x hx
    rw [hx]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hi1 : ∫ x in T.interiorFacetSet e,
          ⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ * avg T w.toBrokenH1 e x *
              uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w.toBrokenH1 e x * uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      integral_congr_ae ((hfac e).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hi2 : ∫ x in T.interiorFacetSet e,
          |⟪avgGrad T Ψ e x, T.faceUnitNormal e⟫_ℝ| * uJump T w.toBrokenH1 e x *
              uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * uJump T w.toBrokenH1 e x * uJump T v.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      integral_congr_ae ((hfac e).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hi1, hi2]

end DiscreteForms

/-! ### 2. Discrete SIP, Energy, Star, and Augmented Star Norms -/

section DiscreteNorms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Squared SIP norm `‖w‖_{sip}^2 = ‖∇_h w‖_{L²(Ω)}^2 + ∑_e (σ / h_e) ‖⟦w⟧‖_{L²(e)}^2`. -/
def sipNormSq (σ : ℝ) (w : BrokenH1 T) : ℝ :=
  brokenH1GradNormSq T w +
    σ * ∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) * ‖jumpVec T w e‖ ^ 2

theorem sipNormSq_def (σ : ℝ) (w : BrokenH1 T) :
    sipNormSq T σ w = brokenH1GradNormSq T w +
      σ * ∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) * ‖jumpVec T w e‖ ^ 2 := by
  rfl

/-- SIP norm `‖w‖_{sip}`. -/
def sipNorm (σ : ℝ) (w : BrokenH1 T) : ℝ := Real.sqrt (sipNormSq T σ w)

theorem sipNorm_def (σ : ℝ) (w : BrokenH1 T) :
    sipNorm T σ w = Real.sqrt (sipNormSq T σ w) := by rfl

theorem sipNormSq_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (w : BrokenH1 T) : 0 ≤ sipNormSq T σ w := by
  rw [sipNormSq, brokenH1GradNormSq_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hσ ?_)
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)

theorem sipNorm_sq {σ : ℝ} (hσ : 0 ≤ σ) (w : BrokenH1 T) :
    sipNorm T σ w ^ 2 = sipNormSq T σ w :=
  Real.sq_sqrt (sipNormSq_nonneg T hσ w)

/-- Squared DG energy norm
`|||w|||^2 = ‖w‖_{L²(Ω)}^2 + τ ‖w‖_{sip}^2 + (τ μ / 2) ∑_e ∫_e |∇ψ·n_e| ⌊w⌋^2`. -/
def dgEnergyNormSq (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) : ℝ :=
  brokenL2NormSq T w + τ * sipNormSq T σ w +
    (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]

theorem dgEnergyNormSq_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    dgEnergyNormSq T ψ τ σ μ w = brokenL2NormSq T w + τ * sipNormSq T σ w +
      (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by rfl

/-- DG energy norm `|||w|||`. -/
def dgEnergyNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) : ℝ :=
  Real.sqrt (dgEnergyNormSq T ψ τ σ μ w)

theorem dgEnergyNorm_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    dgEnergyNorm T ψ τ σ μ w = Real.sqrt (dgEnergyNormSq T ψ τ σ μ w) := by rfl

/-- Squared unaugmented star norm
`|||w|||_*^2 = |||w|||^2 + τ ∑_e ∫_e |∇ψ·n_e| {{w}}^2` (`\eqref{eq:star-norm}`). -/
def dgStarNormSq (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) : ℝ :=
  dgEnergyNormSq T ψ τ σ μ w +
    τ * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]

theorem dgStarNormSq_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    dgStarNormSq T ψ τ σ μ w = dgEnergyNormSq T ψ τ σ μ w +
      τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by rfl

/-- Unaugmented star norm `|||w|||_*`. -/
def dgStarNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) : ℝ :=
  Real.sqrt (dgStarNormSq T ψ τ σ μ w)

theorem dgStarNorm_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    dgStarNorm T ψ τ σ μ w = Real.sqrt (dgStarNormSq T ψ τ σ μ w) := by rfl

/-- Squared repaired star norm on `BrokenH2 T`, augmenting `|||w|||_*^2` with the interior facet
flux term `τ ∑_e h_e ‖{{∇w}}‖^2_{L²(e)}` needed for boundedness on `H²(𝒯)`. -/
def dgStarAugNormSq (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) : ℝ :=
  dgStarNormSq T ψ τ σ μ (BrokenH2.toBrokenH1 T w) +
    τ * ∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2

theorem dgStarAugNormSq_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) :
    dgStarAugNormSq T ψ τ σ μ w = dgStarNormSq T ψ τ σ μ (BrokenH2.toBrokenH1 T w) +
      τ * ∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 := by rfl

/-- Repaired augmented star norm `|||w|||_{*,+}` on `BrokenH2 T`. -/
def dgStarAugNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) : ℝ :=
  Real.sqrt (dgStarAugNormSq T ψ τ σ μ w)

theorem dgStarAugNorm_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) :
    dgStarAugNorm T ψ τ σ μ w = Real.sqrt (dgStarAugNormSq T ψ τ σ μ w) := by rfl

theorem dgEnergyNormSq_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (w : BrokenH1 T) :
    0 ≤ dgEnergyNormSq T ψ τ σ μ w := by
  rw [dgEnergyNormSq, brokenL2NormSq_def]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hτ (sipNormSq_nonneg T hσ w))) (mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun e _ ↦
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem dgStarNormSq_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (w : BrokenH1 T) :
    0 ≤ dgStarNormSq T ψ τ σ μ w := by
  refine add_nonneg (dgEnergyNormSq_nonneg T ψ hτ hσ hμ w) (mul_nonneg hτ ?_)
  exact Finset.sum_nonneg fun e _ ↦
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem dgStarAugNormSq_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (w : BrokenH2 T) :
    0 ≤ dgStarAugNormSq T ψ τ σ μ w :=
  add_nonneg (dgStarNormSq_nonneg T ψ hτ hσ hμ (BrokenH2.toBrokenH1 T w))
    (mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _)))

theorem dgEnergyNorm_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    0 ≤ dgEnergyNorm T ψ τ σ μ w := Real.sqrt_nonneg _

theorem dgStarNorm_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH1 T) :
    0 ≤ dgStarNorm T ψ τ σ μ w := Real.sqrt_nonneg _

theorem dgStarAugNorm_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) :
    0 ≤ dgStarAugNorm T ψ τ σ μ w := Real.sqrt_nonneg _

theorem dgEnergyNorm_le_dgStarNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ : ℝ}
    (hτ : 0 ≤ τ) (σ μ : ℝ) (w : BrokenH1 T) :
    dgEnergyNorm T ψ τ σ μ w ≤ dgStarNorm T ψ τ σ μ w :=
  Real.sqrt_le_sqrt <| le_add_of_nonneg_right <| mul_nonneg hτ <|
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem dgStarNorm_le_dgStarAugNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ : ℝ}
    (hτ : 0 ≤ τ) (σ μ : ℝ) (w : BrokenH2 T) :
    dgStarNorm T ψ τ σ μ (BrokenH2.toBrokenH1 T w) ≤ dgStarAugNorm T ψ τ σ μ w :=
  Real.sqrt_le_sqrt <| le_add_of_nonneg_right <| mul_nonneg hτ <|
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _)

/-- On `DGSpace T p`, `dgStarAugNorm` is bounded by a constant multiple of `dgStarNorm` via
`exists_dg_avgGrad_bound`. -/
theorem exists_dgStarAugNorm_le_mul_dgStarNorm (p : ℕ) :
    ∃ C ≥ 1, ∀ (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ},
      0 ≤ τ → 0 ≤ σ → 0 ≤ μ → ∀ w : DGSpace T p,
        dgStarAugNorm T ψ τ σ μ (DGSpace.toBrokenH2 T p w) ≤
          C * dgStarNorm T ψ τ σ μ w.toBrokenH1 := by
  obtain ⟨C_inv, hC_nn, hinv⟩ := exists_dg_avgGrad_bound T p
  refine ⟨Real.sqrt (1 + C_inv), Real.one_le_sqrt.mpr (by linarith),
    fun ψ τ σ μ hτ hσ hμ w ↦ ?_⟩
  rw [← Real.sqrt_sq (dgStarNorm_nonneg T ψ τ σ μ w.toBrokenH1),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [dgStarNorm, Real.sq_sqrt (dgStarNormSq_nonneg T ψ hτ hσ hμ w.toBrokenH1), dgStarAugNormSq,
    DGSpace.toBrokenH1_toBrokenH2]
  have h1 : τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T (DGSpace.toBrokenH2 T p w) e‖ ^ 2 ≤
      C_inv * (τ * brokenH1GradNormSq T w.toBrokenH1) := by
    calc τ * ∑ e : ↥T.mesh.interiorFaces,
          T.facetMeshSize e * ‖avgGrad T (DGSpace.toBrokenH2 T p w) e‖ ^ 2
        ≤ τ * (C_inv * brokenH1GradNormSq T w.toBrokenH1) := mul_le_mul_of_nonneg_left (hinv w) hτ
      _ = C_inv * (τ * brokenH1GradNormSq T w.toBrokenH1) := by ring
  have h2 : τ * brokenH1GradNormSq T w.toBrokenH1 ≤ dgStarNormSq T ψ τ σ μ w.toBrokenH1 := by
    have hs : brokenH1GradNormSq T w.toBrokenH1 ≤ sipNormSq T σ w.toBrokenH1 := by
      rw [sipNormSq]
      refine le_add_of_nonneg_right (mul_nonneg hσ ?_)
      exact Finset.sum_nonneg fun e _ ↦
        mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)
    have he : τ * sipNormSq T σ w.toBrokenH1 ≤ dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 := by
      rw [dgEnergyNormSq]
      have hL2 : 0 ≤ brokenL2NormSq T w.toBrokenH1 := by
        rw [brokenL2NormSq_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hfac : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      linarith
    have hs2 : dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤ dgStarNormSq T ψ τ σ μ w.toBrokenH1 := by
      rw [dgStarNormSq]
      exact le_add_of_nonneg_right (mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_left hs hτ).trans (he.trans hs2)
  have hC := mul_le_mul_of_nonneg_left h2 hC_nn
  linarith

private lemma sqrt_quad_triangle {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : V → ℝ) (hq_nn : ∀ v, 0 ≤ q v)
    (hq_quad : ∃ b : V → V → ℝ, ∀ u v : V, ∀ t : ℝ,
      q (u + t • v) = q u + 2 * t * b u v + t ^ 2 * q v)
    (u v : V) :
    Real.sqrt (q (u + v)) ≤ Real.sqrt (q u) + Real.sqrt (q v) := by
  obtain ⟨b, hb⟩ := hq_quad
  have hcs : b u v ^ 2 ≤ q u * q v := by
    by_cases hqv : q v = 0
    · have h0 : ∀ t : ℝ, 0 ≤ q u + 2 * t * b u v := fun t ↦ by
        have ht := hq_nn (u + t • v)
        rwa [hb u v t, hqv, mul_zero, add_zero] at ht
      by_contra hne
      have hb0 : b u v ≠ 0 := fun h ↦ by
        rw [h, hqv, mul_zero, sq] at hne; exact hne (by norm_num)
      have ht := h0 (-(q u + 1) / (2 * b u v))
      have hid : 2 * (-(q u + 1) / (2 * b u v)) * b u v = -(q u + 1) := by
        field_simp [hb0]
      linarith
    · have hqv_pos : 0 < q v := lt_of_le_of_ne (hq_nn v) (Ne.symm hqv)
      have ht := hq_nn (u + (-b u v / q v) • v)
      rw [hb u v (-b u v / q v)] at ht
      have hmul : q v * (q u + 2 * (-b u v / q v) * b u v + (-b u v / q v) ^ 2 * q v) =
          q u * q v - b u v ^ 2 := by
        field_simp [hqv]; ring
      nlinarith
  have h1 : q (u + v) = q u + 2 * b u v + q v := by
    have := hb u v 1; simpa only [one_smul, mul_one, one_mul, one_pow] using this
  have h2 : (Real.sqrt (q u) + Real.sqrt (q v)) ^ 2 =
      q u + 2 * (Real.sqrt (q u) * Real.sqrt (q v)) + q v := by
    rw [add_sq, Real.sq_sqrt (hq_nn u), Real.sq_sqrt (hq_nn v)]; ring
  have hle : b u v ≤ Real.sqrt (q u) * Real.sqrt (q v) := by
    rw [← Real.sqrt_mul (hq_nn u)]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs))
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (q u)) (Real.sqrt_nonneg (q v)))]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma integrable_abs_gradPsi_uJump_mul {e : ↥T.mesh.interiorFaces}
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (u v : BrokenH1 T) :
    Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (uJump T u e x * uJump T v e x))
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  have hm : MemLp (fun x ↦ |gradPsiDotNormal T ψ e x| * uJump T u e x) 2 (T.facetMeasure e) := by
    refine (Lp.memLp (uJump T u e)).of_le_mul (c := ‖gradWkp ψ‖)
      ((continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e))).mul
        (Lp.aestronglyMeasurable (uJump T u e))) ?_
    filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact (hm.integrable_mul (Lp.memLp (uJump T v e))).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma integrable_abs_gradPsi_avg_mul {e : ↥T.mesh.interiorFaces}
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (u v : BrokenH1 T) :
    Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (avg T u e x * avg T v e x))
      (T.facetMeasure e) := by
  have _ := T.isFiniteMeasure_facetMeasure e
  have hm : MemLp (fun x ↦ |gradPsiDotNormal T ψ e x| * avg T u e x) 2 (T.facetMeasure e) := by
    refine (Lp.memLp (avg T u e)).of_le_mul (c := ‖gradWkp ψ‖)
      ((continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e))).mul
        (Lp.aestronglyMeasurable (avg T u e))) ?_
    filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact (hm.integrable_mul (Lp.memLp (avg T v e))).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private def dgEnergyInner (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (u v : BrokenH1 T) : ℝ :=
  ⟪BrokenH1.globalL2 T u, BrokenH1.globalL2 T v⟫_ℝ +
    τ * (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ⟪TauCeti.W1p.gradient (u K), TauCeti.W1p.gradient (v K)⟫_ℝ +
        σ * ∑ e : ↥T.mesh.interiorFaces,
          (1 / T.facetMeshSize e) * ⟪jumpVec T u e, jumpVec T v e⟫_ℝ) +
    (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T u e x * uJump T v e x)
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]

private lemma dgEnergyNormSq_add_smul (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u v : BrokenH1 T) (t : ℝ) :
    dgEnergyNormSq T ψ τ σ μ (u + t • v) =
      dgEnergyNormSq T ψ τ σ μ u + 2 * t * dgEnergyInner T ψ τ σ μ u v +
        t ^ 2 * dgEnergyNormSq T ψ τ σ μ v := by
  let _ := T.fintypeCell
  have hL2 : brokenL2NormSq T (u + t • v) = brokenL2NormSq T u +
      2 * t * ⟪BrokenH1.globalL2 T u, BrokenH1.globalL2 T v⟫_ℝ + t ^ 2 * brokenL2NormSq T v := by
    simp only [← norm_globalL2_sq T, BrokenH1.globalL2_add, BrokenH1.globalL2_smul,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
    ring
  have hgrad : brokenH1GradNormSq T (u + t • v) = brokenH1GradNormSq T u +
      2 * t * ∑ K : Cell, ⟪TauCeti.W1p.gradient (u K), TauCeti.W1p.gradient (v K)⟫_ℝ +
      t ^ 2 * brokenH1GradNormSq T v := by
    simp only [brokenH1GradNormSq_def]
    have hK : ∀ K : Cell, ‖TauCeti.W1p.gradient ((u + t • v) K)‖ ^ 2 =
        ‖TauCeti.W1p.gradient (u K)‖ ^ 2 +
          2 * t * ⟪TauCeti.W1p.gradient (u K), TauCeti.W1p.gradient (v K)⟫_ℝ +
          t ^ 2 * ‖TauCeti.W1p.gradient (v K)‖ ^ 2 := fun K ↦ by
      rw [← BrokenH1.grad_def T (u + t • v), BrokenH1.grad_add, BrokenH1.grad_smul,
        BrokenH1.grad_def, BrokenH1.grad_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        real_inner_smul_right, mul_pow, sq_abs]
      ring
    simp_rw [hK, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hjmp : (∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) *
        ‖jumpVec T (u + t • v) e‖ ^ 2) =
      (∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) * ‖jumpVec T u e‖ ^ 2) +
        2 * t * (∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) *
          ⟪jumpVec T u e, jumpVec T v e⟫_ℝ) +
        t ^ 2 * (∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) *
          ‖jumpVec T v e‖ ^ 2) := by
    have he : ∀ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) *
          ‖jumpVec T (u + t • v) e‖ ^ 2 =
        (1 / T.facetMeshSize e) * ‖jumpVec T u e‖ ^ 2 +
          2 * t * ((1 / T.facetMeshSize e) * ⟪jumpVec T u e, jumpVec T v e⟫_ℝ) +
          t ^ 2 * ((1 / T.facetMeshSize e) * ‖jumpVec T v e‖ ^ 2) := fun e ↦ by
      rw [jumpVec_add, jumpVec_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        real_inner_smul_right, mul_pow, sq_abs]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfac : (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T u e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        2 * t * (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T u e x * uJump T v e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        t ^ 2 * (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T v e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by
    have he : ∀ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T u e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
          2 * t * (∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * (uJump T u e x * uJump T v e x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
          t ^ 2 * (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := fun e ↦ by
      have hi1 := integrable_abs_gradPsi_uJump_mul T ψ u u (e := e)
      have hi2 := integrable_abs_gradPsi_uJump_mul T ψ u v (e := e)
      have hi3 := integrable_abs_gradPsi_uJump_mul T ψ v v (e := e)
      have hi1' : Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (uJump T u e x) ^ 2)
          (T.facetMeasure e) := hi1.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hi3' : Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (uJump T v e x) ^ 2)
          (T.facetMeasure e) := hi3.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hlhs : ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
          ∫ x in T.interiorFacetSet e,
            (|gradPsiDotNormal T ψ e x| * (uJump T u e x) ^ 2 +
              (2 * t) * (|gradPsiDotNormal T ψ e x| * (uJump T u e x * uJump T v e x)) +
              (t ^ 2) * (|gradPsiDotNormal T ψ e x| * (uJump T v e x) ^ 2))
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (uJump T u e) (t • uJump T v e),
          Lp.coeFn_smul t (uJump T v e)] with x hadd hsm
        rw [uJump_add, uJump_smul, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
        ring
      have hsum := integral_add (hi1'.add (hi2.const_mul (2 * t))) (hi3'.const_mul (t ^ 2))
      have hsum1 := integral_add hi1' (hi2.const_mul (2 * t))
      dsimp only [Pi.add_apply] at hsum hsum1
      rw [hlhs, hsum, hsum1, integral_const_mul, integral_const_mul]
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dgEnergyNormSq, sipNormSq, hL2, hgrad, hjmp, hfac]
  simp only [dgEnergyNormSq, sipNormSq, dgEnergyInner]
  ring

private lemma dgStarNormSq_add_smul (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u v : BrokenH1 T) (t : ℝ) :
    dgStarNormSq T ψ τ σ μ (u + t • v) =
      dgStarNormSq T ψ τ σ μ u +
        2 * t * (dgEnergyInner T ψ τ σ μ u v + τ * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T u e x * avg T v e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        t ^ 2 * dgStarNormSq T ψ τ σ μ v := by
  have hfac : (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T u e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        2 * t * (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T u e x * avg T v e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        t ^ 2 * (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T v e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by
    have he : ∀ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T u e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
          2 * t * (∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * (avg T u e x * avg T v e x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
          t ^ 2 * (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T v e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := fun e ↦ by
      have hi1 := integrable_abs_gradPsi_avg_mul T ψ u u (e := e)
      have hi2 := integrable_abs_gradPsi_avg_mul T ψ u v (e := e)
      have hi3 := integrable_abs_gradPsi_avg_mul T ψ v v (e := e)
      have hi1' : Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (avg T u e x) ^ 2)
          (T.facetMeasure e) := hi1.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hi3' : Integrable (fun x ↦ |gradPsiDotNormal T ψ e x| * (avg T v e x) ^ 2)
          (T.facetMeasure e) := hi3.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hlhs : ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T (u + t • v) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
          ∫ x in T.interiorFacetSet e,
            (|gradPsiDotNormal T ψ e x| * (avg T u e x) ^ 2 +
              (2 * t) * (|gradPsiDotNormal T ψ e x| * (avg T u e x * avg T v e x)) +
              (t ^ 2) * (|gradPsiDotNormal T ψ e x| * (avg T v e x) ^ 2))
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (avg T u e) (t • avg T v e),
          Lp.coeFn_smul t (avg T v e)] with x hadd hsm
        rw [avg_add, avg_smul, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
        ring
      have hsum := integral_add (hi1'.add (hi2.const_mul (2 * t))) (hi3'.const_mul (t ^ 2))
      have hsum1 := integral_add hi1' (hi2.const_mul (2 * t))
      dsimp only [Pi.add_apply] at hsum hsum1
      rw [hlhs, hsum, hsum1, integral_const_mul, integral_const_mul]
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dgStarNormSq, dgEnergyNormSq_add_smul, hfac]
  simp only [dgStarNormSq]
  ring

private lemma brokenL2NormSq_zero : brokenL2NormSq T 0 = 0 := by
  rw [brokenL2NormSq_def]
  simp only [Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]

private lemma brokenH1GradNormSq_zero : brokenH1GradNormSq T 0 = 0 := by
  rw [brokenH1GradNormSq_def]
  simp only [← BrokenH1.grad_def, BrokenH1.grad_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]

private lemma integral_facet_abs_gradPsi_zero (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (e : ↥T.mesh.interiorFaces) :
    ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * ((0 : Lp ℝ 2 (T.facetMeasure e)) x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (T.facetMeasure e)] with x hx
  simp only [hx, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]

private lemma sipNormSq_zero (σ : ℝ) : sipNormSq T σ 0 = 0 := by
  rw [sipNormSq, brokenH1GradNormSq_zero T]
  simp only [jumpVec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero, add_zero]

private lemma dgEnergyNormSq_zero (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) :
    dgEnergyNormSq T ψ τ σ μ 0 = 0 := by
  rw [dgEnergyNormSq, brokenL2NormSq_zero T, sipNormSq_zero T σ]
  simp only [uJump_zero, integral_facet_abs_gradPsi_zero, Finset.sum_const_zero, mul_zero,
    add_zero]

private lemma dgStarNormSq_zero (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) :
    dgStarNormSq T ψ τ σ μ 0 = 0 := by
  rw [dgStarNormSq, dgEnergyNormSq_zero T ψ τ σ μ]
  simp only [avg_zero, integral_facet_abs_gradPsi_zero, Finset.sum_const_zero, mul_zero, add_zero]

private lemma dgEnergyInner_zero_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (w : BrokenH1 T) : dgEnergyInner T ψ τ σ μ 0 w = 0 := by
  rw [dgEnergyInner, BrokenH1.globalL2_zero, inner_zero_left, zero_add]
  have h1 : ∀ K : Cell, ⟪TauCeti.W1p.gradient ((0 : BrokenH1 T) K),
      TauCeti.W1p.gradient (w K)⟫_ℝ = 0 := fun K ↦ by
    rw [← BrokenH1.grad_def T 0 K, BrokenH1.grad_zero, inner_zero_left]
  have h2 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * (uJump T 0 e x * uJump T w e x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 := fun e ↦ by
    refine integral_eq_zero_of_ae ?_
    rw [uJump_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (T.facetMeasure e)] with x hx
    simp only [hx, Pi.zero_apply, zero_mul, mul_zero]
  simp only [h1, h2, jumpVec_zero, inner_zero_left, mul_zero, Finset.sum_const_zero, add_zero]

theorem dgEnergyNorm_smul (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ c : ℝ) (w : BrokenH1 T) :
    dgEnergyNorm T ψ τ σ μ (c • w) = |c| * dgEnergyNorm T ψ τ σ μ w := by
  have hsq : dgEnergyNormSq T ψ τ σ μ (c • w) = c ^ 2 * dgEnergyNormSq T ψ τ σ μ w := by
    have h := dgEnergyNormSq_add_smul T ψ τ σ μ 0 w c
    rw [zero_add, dgEnergyNormSq_zero T, dgEnergyInner_zero_left T, mul_zero, add_zero,
      zero_add] at h
    exact h
  rw [dgEnergyNorm, dgEnergyNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem dgEnergyNorm_add_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (u v : BrokenH1 T) :
    dgEnergyNorm T ψ τ σ μ (u + v) ≤
      dgEnergyNorm T ψ τ σ μ u + dgEnergyNorm T ψ τ σ μ v :=
  sqrt_quad_triangle (dgEnergyNormSq T ψ τ σ μ) (dgEnergyNormSq_nonneg T ψ hτ hσ hμ)
    ⟨dgEnergyInner T ψ τ σ μ, dgEnergyNormSq_add_smul T ψ τ σ μ⟩ u v

theorem dgStarNorm_add_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (u v : BrokenH1 T) :
    dgStarNorm T ψ τ σ μ (u + v) ≤ dgStarNorm T ψ τ σ μ u + dgStarNorm T ψ τ σ μ v :=
  sqrt_quad_triangle (dgStarNormSq T ψ τ σ μ) (dgStarNormSq_nonneg T ψ hτ hσ hμ)
    ⟨_, dgStarNormSq_add_smul T ψ τ σ μ⟩ u v

theorem dgStarAugNorm_add_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (u v : BrokenH2 T) :
    dgStarAugNorm T ψ τ σ μ (u + v) ≤
      dgStarAugNorm T ψ τ σ μ u + dgStarAugNorm T ψ τ σ μ v := by
  refine sqrt_quad_triangle (dgStarAugNormSq T ψ τ σ μ) (dgStarAugNormSq_nonneg T ψ hτ hσ hμ)
    ⟨fun x y ↦ dgEnergyInner T ψ τ σ μ (BrokenH2.toBrokenH1 T x)
        (BrokenH2.toBrokenH1 T y) +
      τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x' in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x'| *
          (avg T (BrokenH2.toBrokenH1 T x) e x' * avg T (BrokenH2.toBrokenH1 T y) e x')
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] +
      τ * ∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ⟪avgGrad T x e, avgGrad T y e⟫_ℝ,
      fun x y t ↦ ?_⟩ u v
  have hg : (∑ e : ↥T.mesh.interiorFaces,
          T.facetMeshSize e * ‖avgGrad T (x + t • y) e‖ ^ 2) =
        (∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T x e‖ ^ 2) +
          2 * t * (∑ e : ↥T.mesh.interiorFaces,
            T.facetMeshSize e * ⟪avgGrad T x e, avgGrad T y e⟫_ℝ) +
          t ^ 2 * (∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T y e‖ ^ 2) := by
    have he : ∀ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T (x + t • y) e‖ ^ 2 =
        T.facetMeshSize e * ‖avgGrad T x e‖ ^ 2 +
          2 * t * (T.facetMeshSize e * ⟪avgGrad T x e, avgGrad T y e⟫_ℝ) +
          t ^ 2 * (T.facetMeshSize e * ‖avgGrad T y e‖ ^ 2) := fun e ↦ by
      rw [avgGrad_add, avgGrad_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        real_inner_smul_right, mul_pow, sq_abs]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dgStarAugNormSq, BrokenH2.toBrokenH1_add, BrokenH2.toBrokenH1_smul,
    dgStarNormSq_add_smul, hg]
  simp only [dgStarAugNormSq]; ring

theorem dgEnergyNorm_zero_iff (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (w : BrokenH1 T) :
    dgEnergyNorm T ψ τ σ μ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hsq0 : dgEnergyNormSq T ψ τ σ μ w = 0 := by
      have hsq := congrArg (· ^ 2) h
      rw [dgEnergyNorm, Real.sq_sqrt (dgEnergyNormSq_nonneg T ψ hτ hσ hμ w), sq, zero_mul] at hsq
      exact hsq
    have hL2 : brokenL2NormSq T w = 0 := by
      have hs1 : 0 ≤ τ * sipNormSq T σ w := mul_nonneg hτ (sipNormSq_nonneg T hσ w)
      have hs2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      have h0 : 0 ≤ brokenL2NormSq T w := by
        rw [brokenL2NormSq_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [dgEnergyNormSq] at hsq0
      linarith
    rw [← norm_globalL2_sq] at hL2
    exact BrokenH1.globalL2_injective T (by
      rw [BrokenH1.globalL2_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hL2))
  · rintro rfl
    rw [dgEnergyNorm, dgEnergyNormSq_zero T, Real.sqrt_zero]

end DiscreteNorms

end Papers.arxiv_2410_05040

end

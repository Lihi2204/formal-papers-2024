module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.ArensRegularity
public import PaperLib.MeasureTheory.Integral.LocallyCompactRiesz
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2410_09462.ApproxIdentity

import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.UrysohnsLemma

/-!
# Arens Product, Phase Vector Measures, and Singer Representation Theorem

Formalizes Lemma 2.3 (the Arens product on $A^{**}$), the complex Banach space
$M(G \times \widehat{G}; E)$ of bounded-variation vector measures on $G \times \widehat{G}$, and
Singer's isometric representation theorem
$M(G \times \widehat{G}; E^*) \simeq C_0(G \times \widehat{G}, E)^*$ used in Theorem 3.2 of Singhal
and Shravan Kumar (`arXiv:2410.09462`).

## Main declarations

* `Papers.arxiv_2410_09462.arensDualAction`, `Papers.arxiv_2410_09462.arensBidualAction`,
  `Papers.arxiv_2410_09462.lemma_2_3_arens_mul_apply`,
  `Papers.arxiv_2410_09462.arensCanonicalIncl`,
  `Papers.arxiv_2410_09462.arensReflexiveEquiv`: Lemma 2.3 Arens product on $A^{**}$.
* `Papers.arxiv_2410_09462.PhaseVectorMeasure`: complex Banach space $M(G \times \widehat{G}; E)$
  of bounded-variation vector measures on $G \times \widehat{G}$.
* `Papers.arxiv_2410_09462.elemTensorC0`, `Papers.arxiv_2410_09462.phaseVectorMeasureToC0Dual`,
  `Papers.arxiv_2410_09462.singerEquiv`: Singer's isometric representation
  $M(G \times \widehat{G}; E^*) \simeq C_0(G \times \widehat{G}, E)^*$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic ZeroAtInfty

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Lemma 2.3 — Arens Product on $A^{**}$ -/

section ArensProduct

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Arens dual action $a \odot f \in A^*$ defined by $(a \odot f)(b) = f(b a)$ (Lemma 2.3 (i)). -/
def arensDualAction (a : A) (f : StrongDual ℂ A) : StrongDual ℂ A :=
  BanachAlgebra.dualLeftAction ℂ A a f

/-- Definitional unfolding of `arensDualAction`. -/
lemma arensDualAction_def (a : A) (f : StrongDual ℂ A) :
    arensDualAction a f = BanachAlgebra.dualLeftAction ℂ A a f := by rfl

/-- Evaluation of `arensDualAction`: $(a \odot f)(b) = f(b a)$ (Lemma 2.3 (i)). -/
@[simp]
theorem arensDualAction_apply (a : A) (f : StrongDual ℂ A) (b : A) :
    arensDualAction a f b = f (b * a) := by
  simp [arensDualAction_def]

/-- Arens bidual action $f \odot F \in A^*$ defined by $(f \odot F)(a) = F(a \odot f)$
(Lemma 2.3 (ii)). -/
def arensBidualAction (f : StrongDual ℂ A) (F : BanachAlgebra.ArensRightBidual ℂ A) :
    StrongDual ℂ A :=
  BanachAlgebra.bidualRightAction ℂ A f F.toStrongDual

/-- Definitional unfolding of `arensBidualAction`. -/
lemma arensBidualAction_def (f : StrongDual ℂ A) (F : BanachAlgebra.ArensRightBidual ℂ A) :
    arensBidualAction f F = BanachAlgebra.bidualRightAction ℂ A f F.toStrongDual := by rfl

/-- Evaluation of `arensBidualAction`: $(f \odot F)(a) = F(a \odot f)$ (Lemma 2.3 (ii)). -/
@[simp]
theorem arensBidualAction_apply (f : StrongDual ℂ A) (F : BanachAlgebra.ArensRightBidual ℂ A)
    (a : A) :
    arensBidualAction f F a = F.toStrongDual (arensDualAction a f) := by
  simp [arensBidualAction_def, arensDualAction_def]

/-- **Lemma 2.3 (iii)**: The Arens product on $A^{**}$ satisfies
$(F \odot G)(f) = G(f \odot F)$ for all $F, G \in A^{**}$ and $f \in A^*$. -/
theorem lemma_2_3_arens_mul_apply (F G : BanachAlgebra.ArensRightBidual ℂ A) (f : StrongDual ℂ A) :
    (F * G).toStrongDual f = G.toStrongDual (arensBidualAction f F) := by
  rw [BanachAlgebra.ArensRightBidual.toStrongDual_mul,
    BanachAlgebra.arensMulRev_apply_eq_bidualRightAction, arensBidualAction_def]

/-- Canonical isometric embedding $A \hookrightarrow A^{**}$ into the Arens bidual algebra. -/
def arensCanonicalIncl : A →ₗᵢ[ℂ] BanachAlgebra.ArensRightBidual ℂ A :=
  (BanachAlgebra.ArensRightBidual.toStrongDualEquiv (𝕜 := ℂ) (A := A)).symm.toLinearIsometry.comp
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℂ) (E := A))

/-- Underlying strong bidual functional of `arensCanonicalIncl a`. -/
@[simp]
theorem arensCanonicalIncl_toStrongDual (a : A) :
    (arensCanonicalIncl a).toStrongDual = NormedSpace.inclusionInDoubleDual ℂ A a := by
  rfl

/-- Pointwise evaluation of `arensCanonicalIncl a` on $f \in A^*$. -/
theorem arensCanonicalIncl_apply (a : A) (f : StrongDual ℂ A) :
    (arensCanonicalIncl a).toStrongDual f = f a := by
  simp [NormedSpace.dual_def]

/-- `arensCanonicalIncl` is an algebra homomorphism for the Arens product on $A^{**}$. -/
theorem arensCanonicalIncl_mul (a b : A) :
    arensCanonicalIncl (a * b) = arensCanonicalIncl a * arensCanonicalIncl b := by
  apply BanachAlgebra.ArensRightBidual.ext
  rw [arensCanonicalIncl_toStrongDual, BanachAlgebra.ArensRightBidual.toStrongDual_mul,
    arensCanonicalIncl_toStrongDual, arensCanonicalIncl_toStrongDual,
    TauCeti.arensMulRev_inclusionInDoubleDual]

/-- Right multiplication of $F \in A^{**}$ by a canonical element $a \in A$ evaluates on $f \in A^*$
as $(F \odot a)(f) = F(a \odot f)$. -/
theorem arensMul_canonicalIncl_right_apply (F : BanachAlgebra.ArensRightBidual ℂ A) (a : A)
    (f : StrongDual ℂ A) :
    (F * arensCanonicalIncl a).toStrongDual f = F.toStrongDual (arensDualAction a f) := by
  rw [lemma_2_3_arens_mul_apply, arensCanonicalIncl_apply, arensBidualAction_apply]

/-- When $A$ is reflexive, `arensCanonicalIncl` is bijective. -/
theorem arensCanonicalIncl_bijective_of_reflexive (hA : IsReflexiveBanachSpace A) :
    Function.Bijective (arensCanonicalIncl (A := A)) := by
  refine ⟨(arensCanonicalIncl (A := A)).injective, fun F ↦ ?_⟩
  rw [isReflexiveBanachSpace_iff] at hA
  obtain ⟨a, ha⟩ := hA F.toStrongDual
  exact ⟨a, BanachAlgebra.ArensRightBidual.ext ha⟩

/-- Isometric algebra equivalence $A \simeq A^{**}$ when $A$ is reflexive. -/
def arensReflexiveEquiv (hA : IsReflexiveBanachSpace A) :
    A ≃ₗᵢ[ℂ] BanachAlgebra.ArensRightBidual ℂ A :=
  LinearIsometryEquiv.ofSurjective arensCanonicalIncl
    (arensCanonicalIncl_bijective_of_reflexive hA).2

/-- Evaluation of `arensReflexiveEquiv`. -/
@[simp]
theorem arensReflexiveEquiv_apply (hA : IsReflexiveBanachSpace A) (a : A) :
    arensReflexiveEquiv hA a = arensCanonicalIncl a := by
  rfl

/-- `arensReflexiveEquiv` preserves multiplication. -/
theorem arensReflexiveEquiv_mul (hA : IsReflexiveBanachSpace A) (a b : A) :
    arensReflexiveEquiv hA (a * b) = arensReflexiveEquiv hA a * arensReflexiveEquiv hA b :=
  arensCanonicalIncl_mul a b

/-- The inverse of `arensReflexiveEquiv` preserves multiplication. -/
theorem arensReflexiveEquiv_symm_mul (hA : IsReflexiveBanachSpace A)
    (F G : BanachAlgebra.ArensRightBidual ℂ A) :
    (arensReflexiveEquiv hA).symm (F * G) =
      (arensReflexiveEquiv hA).symm F * (arensReflexiveEquiv hA).symm G := by
  apply (arensReflexiveEquiv hA).injective
  rw [LinearIsometryEquiv.apply_symm_apply, arensReflexiveEquiv_mul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end ArensProduct

/-! ### Section 2: Vector-Measure Banach Space $M(G \times \widehat{G}; E)$ -/

section PhaseVectorMeasureSpace

/-- Wrapper for the complex Banach space $M(G \times \widehat{G}; E)$ of bounded-variation
$E$-valued Borel vector measures on the phase space $G \times \widehat{G}$. -/
@[ext]
structure PhaseVectorMeasure (G E : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- Underlying element of `PaperLib`'s `VectorMeasure.boundedVariationSubmodule`. -/
  toSubmodule : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) E

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace PhaseVectorMeasure

/-- Underlying `VectorMeasure (G × PontryaginDual G) E`. -/
def toVectorMeasure (μ : PhaseVectorMeasure G E) : VectorMeasure (G × PontryaginDual G) E :=
  μ.toSubmodule.1

/-- Definitional unfolding of `toVectorMeasure`. -/
lemma toVectorMeasure_def (μ : PhaseVectorMeasure G E) :
    μ.toVectorMeasure = μ.toSubmodule.1 := by rfl

/-- Bounded variation witness for `μ.toVectorMeasure`. -/
instance instHasBoundedVariation (μ : PhaseVectorMeasure G E) :
    VectorMeasure.HasBoundedVariation μ.toVectorMeasure :=
  VectorMeasure.mem_boundedVariationSubmodule.mp μ.toSubmodule.2

/-- Finiteness of the total variation measure of `μ.toVectorMeasure`. -/
instance instIsFiniteMeasureVariation (μ : PhaseVectorMeasure G E) :
    IsFiniteMeasure μ.toVectorMeasure.variation :=
  inferInstance

/-- Regularity of the total variation measure on the locally compact second-countable phase
space. -/
instance instRegularVariation (μ : PhaseVectorMeasure G E) :
    μ.toVectorMeasure.variation.Regular :=
  Measure.regular_of_locallyCompact_secondCountable μ.toVectorMeasure.variation

/-- Construct a `PhaseVectorMeasure` from any `VectorMeasure` with `HasBoundedVariation`. -/
def mkOfBV (μ : VectorMeasure (G × PontryaginDual G) E) [h : VectorMeasure.HasBoundedVariation μ] :
    PhaseVectorMeasure G E :=
  ⟨⟨μ, VectorMeasure.mem_boundedVariationSubmodule.mpr h⟩⟩

/-- Underlying vector measure of `mkOfBV`. -/
@[simp]
theorem toVectorMeasure_mkOfBV (μ : VectorMeasure (G × PontryaginDual G) E)
    [VectorMeasure.HasBoundedVariation μ] :
    (mkOfBV μ).toVectorMeasure = μ := by rfl

/-- Injectivity of `toSubmodule`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule (G := G) (E := E)) := fun _ _ ↦ PhaseVectorMeasure.ext

/-- Injectivity of `toVectorMeasure`. -/
theorem toVectorMeasure_injective :
    Function.Injective (toVectorMeasure (G := G) (E := E)) := fun _ _ h ↦
  PhaseVectorMeasure.ext (Subtype.ext h)

/-- Extensionality via `toVectorMeasure`. -/
theorem ext_toVectorMeasure {μ ν : PhaseVectorMeasure G E}
    (h : μ.toVectorMeasure = ν.toVectorMeasure) : μ = ν :=
  toVectorMeasure_injective h

/-- Extensionality by evaluation on all measurable sets. -/
theorem ext_measurable {μ ν : PhaseVectorMeasure G E}
    (h : ∀ s : Set (G × PontryaginDual G), MeasurableSet s →
      μ.toVectorMeasure s = ν.toVectorMeasure s) : μ = ν :=
  ext_toVectorMeasure (VectorMeasure.ext h)

instance : Zero (PhaseVectorMeasure G E) := ⟨⟨0⟩⟩
instance : Add (PhaseVectorMeasure G E) := ⟨fun μ ν ↦ ⟨μ.toSubmodule + ν.toSubmodule⟩⟩
instance : Neg (PhaseVectorMeasure G E) := ⟨fun μ ↦ ⟨-μ.toSubmodule⟩⟩
instance : Sub (PhaseVectorMeasure G E) := ⟨fun μ ν ↦ ⟨μ.toSubmodule - ν.toSubmodule⟩⟩
instance : SMul ℕ (PhaseVectorMeasure G E) := ⟨fun n μ ↦ ⟨n • μ.toSubmodule⟩⟩
instance : SMul ℤ (PhaseVectorMeasure G E) := ⟨fun n μ ↦ ⟨n • μ.toSubmodule⟩⟩
instance : SMul ℂ (PhaseVectorMeasure G E) :=
  ⟨fun c μ ↦ ⟨⟨c • μ.toVectorMeasure,
    VectorMeasure.mem_boundedVariationSubmodule.mpr
      (VectorMeasure.instHasBoundedVariationSMul c μ.toVectorMeasure)⟩⟩⟩

instance : AddCommGroup (PhaseVectorMeasure G E) :=
  toSubmodule_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem toVectorMeasure_zero : (0 : PhaseVectorMeasure G E).toVectorMeasure = 0 := by rfl
@[simp] theorem toVectorMeasure_add (μ ν : PhaseVectorMeasure G E) :
    (μ + ν).toVectorMeasure = μ.toVectorMeasure + ν.toVectorMeasure := by rfl
@[simp] theorem toVectorMeasure_neg (μ : PhaseVectorMeasure G E) :
    (-μ).toVectorMeasure = -μ.toVectorMeasure := by rfl
@[simp] theorem toVectorMeasure_sub (μ ν : PhaseVectorMeasure G E) :
    (μ - ν).toVectorMeasure = μ.toVectorMeasure - ν.toVectorMeasure := by rfl
@[simp] theorem toVectorMeasure_smul (c : ℂ) (μ : PhaseVectorMeasure G E) :
    (c • μ).toVectorMeasure = c • μ.toVectorMeasure := by rfl

instance : Module ℂ (PhaseVectorMeasure G E) :=
  toVectorMeasure_injective.module ℂ
    { toFun := toVectorMeasure
      map_zero' := toVectorMeasure_zero
      map_add' := toVectorMeasure_add }
    toVectorMeasure_smul

/-- Total-variation `AddGroupNorm` on `PhaseVectorMeasure G E`. -/
def addGroupNorm : AddGroupNorm (PhaseVectorMeasure G E) where
  toFun μ := μ.toVectorMeasure.variation.real Set.univ
  map_zero' := by simp
  add_le' μ ν := by
    rw [toVectorMeasure_add, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le Set.univ)
  neg' μ := by simp
  eq_zero_of_map_eq_zero' μ hμ := by
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
      VectorMeasure.variation_eq_zero] at hμ
    exact ext_toVectorMeasure hμ

instance : NormedAddCommGroup (PhaseVectorMeasure G E) :=
  addGroupNorm.toNormedAddCommGroup

/-- Definitional formula for the total-variation norm on `PhaseVectorMeasure`. -/
lemma norm_def (μ : PhaseVectorMeasure G E) :
    ‖μ‖ = μ.toVectorMeasure.variation.real Set.univ := by rfl

instance : NormedSpace ℂ (PhaseVectorMeasure G E) where
  norm_smul_le c μ := by
    rw [norm_def, norm_def, toVectorMeasure_smul, VectorMeasure.variation_smul, measureReal_def,
      measureReal_def, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, coe_nnNorm]

/-- The extended norm on `PhaseVectorMeasure` equals the total variation on `Set.univ`. -/
@[simp]
theorem enorm_eq (μ : PhaseVectorMeasure G E) :
    ‖μ‖ₑ = μ.toVectorMeasure.variation Set.univ := by
  rw [← ofReal_norm, norm_def, ofReal_measureReal]

/-- Completeness of `PhaseVectorMeasure G E` when `E` is complete. -/
instance [CompleteSpace E] : CompleteSpace (PhaseVectorMeasure G E) := by
  let e : PhaseVectorMeasure G E ≃
      VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) E :=
    { toFun := toSubmodule
      invFun := mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hiso : Isometry e := by
    refine Isometry.of_dist_eq fun μ ν ↦ ?_
    change dist μ.toSubmodule ν.toSubmodule = dist μ ν
    rw [VectorMeasure.boundedVariationSubmodule.dist_eq, dist_eq_norm, norm_def,
      toVectorMeasure_sub]
    rfl
  exact (completeSpace_congr (e := e) hiso.isUniformEmbedding).mpr inferInstance

end PhaseVectorMeasure

end PhaseVectorMeasureSpace

/-! ### Section 3: Helper Lemmas for Complex Bilinear Vector Integrals -/

section VectorIntegralHelpers

/-- Restrict a continuous `ℂ`-bilinear map to a continuous `ℝ`-bilinear map. -/
def restrictBilinReal {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : E →L[ℂ] F →L[ℂ] H) : E →L[ℝ] F →L[ℝ] H :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ B x y
          map_add' := fun y₁ y₂ ↦ map_add (B x) y₁ y₂
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun r x ↦ by
        ext y
        change B ((r : ℂ) • x) y = (r : ℂ) • B x y
        simp }
    ‖B‖ (fun x y ↦ by
      calc ‖B x y‖ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
        _ ≤ (‖B‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))

/-- Evaluation of `restrictBilinReal`. -/
@[simp]
theorem restrictBilinReal_apply {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : E →L[ℂ] F →L[ℂ] H) (x : E) (y : F) :
    restrictBilinReal B x y = B x y := by rfl

/-- Operator-norm bound for `restrictBilinReal`. -/
theorem opNorm_restrictBilinReal_le {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : E →L[ℂ] F →L[ℂ] H) :
    ‖restrictBilinReal B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _

/-- Complex scalar pull-out in the integrand for a `ℂ`-bilinear vector measure integral. -/
theorem integral_smul_complex {X E F H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B : E →L[ℂ] F →L[ℂ] H) (μ : VectorMeasure X F) (c : ℂ)
    {f : X → E} (hf : μ.Integrable f) :
    ∫ᵛ x, c • f x ∂[restrictBilinReal B; μ] = c • ∫ᵛ x, f x ∂[restrictBilinReal B; μ] := by
  let L₁ : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let L₂ : H →L[ℝ] H := (c • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  have h1 : ∫ᵛ x, c • f x ∂[restrictBilinReal B; μ] =
      ∫ᵛ x, f x ∂[(restrictBilinReal B).comp L₁; μ] :=
    VectorMeasure.integral_continuousLinearMap_comp (C := L₁) hf
  have h2 : c • ∫ᵛ x, f x ∂[restrictBilinReal B; μ] =
      ∫ᵛ x, f x ∂[(ContinuousLinearMap.compL ℝ F H H L₂).comp (restrictBilinReal B); μ] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := L₂) hf
  rw [h1, h2]
  congr 1
  ext x y
  simp [L₁, L₂, restrictBilinReal_apply]

/-- Complex scalar pull-out in the vector measure for a `ℂ`-bilinear vector measure integral. -/
theorem integral_smul_complex_vectorMeasure {X E F H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B : E →L[ℂ] F →L[ℂ] H) (μ : VectorMeasure X F) [IsFiniteMeasure μ.variation] (c : ℂ)
    {f : X → E} (hf : μ.Integrable f) :
    ∫ᵛ x, f x ∂[restrictBilinReal B; c • μ] = c • ∫ᵛ x, f x ∂[restrictBilinReal B; μ] := by
  have hle : (c • μ).variation ≤ (‖c‖₊ : ℝ≥0∞) • μ.variation := by
    rw [VectorMeasure.variation_smul]; rfl
  refine Integrable.induction (P := fun f ↦
      ∫ᵛ x, f x ∂[restrictBilinReal B; c • μ] = c • ∫ᵛ x, f x ∂[restrictBilinReal B; μ])
    ?_ ?_ ?_ ?_ hf
  · intro e s hs _
    have hfin1 : IsFiniteMeasure ((c • μ).variation.restrict s) := by
      rw [VectorMeasure.variation_smul]; infer_instance
    have hfin2 : IsFiniteMeasure (μ.variation.restrict s) := inferInstance
    rw [VectorMeasure.integral_indicator_const e hs, VectorMeasure.integral_indicator_const e hs,
      FunLike.coe_smul, Pi.smul_apply, restrictBilinReal_apply, restrictBilinReal_apply, map_smul]
  · intro f g _ hf hg h1 h2
    have hfc : (c • μ).Integrable f :=
      (hf.smul_measure ENNReal.coe_ne_top).mono_measure hle
    have hgc : (c • μ).Integrable g :=
      (hg.smul_measure ENNReal.coe_ne_top).mono_measure hle
    rw [VectorMeasure.integral_add hfc hgc, VectorMeasure.integral_add hf hg, h1, h2, smul_add]
  · let P : Lp E 1 μ.variation →L[ℝ] Lp E 1 (c • μ).variation :=
      Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hle
    have hL : Continuous (fun g : Lp E 1 μ.variation ↦
        ∫ᵛ x, g x ∂[restrictBilinReal B; c • μ]) := by
      have heq : (fun g : Lp E 1 μ.variation ↦ ∫ᵛ x, g x ∂[restrictBilinReal B; c • μ]) =
          fun g ↦ ∫ᵛ x, (P g) x ∂[restrictBilinReal B; c • μ] := by
        ext g
        exact VectorMeasure.integral_congr_ae
          (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hle g).symm
      rw [heq]
      exact VectorMeasure.continuous_integral.comp P.continuous
    have hR : Continuous (fun g : Lp E 1 μ.variation ↦
        c • ∫ᵛ x, g x ∂[restrictBilinReal B; μ]) :=
      (continuous_const_smul c).comp VectorMeasure.continuous_integral
    exact isClosed_eq hL hR
  · intro f g hfg _ h1
    have hac : (c • μ).variation ≪ μ.variation := Measure.absolutelyContinuous_of_le_smul hle
    rw [← VectorMeasure.integral_congr_ae (hac.ae_eq hfg),
      ← VectorMeasure.integral_congr_ae hfg, h1]

/-- Pushing a continuous linear map through `VectorMeasure.mapRangeL` inside a vector integral. -/
theorem integral_mapRangeL_eq {X E F₁ F₂ H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B : E →L[ℂ] F₂ →L[ℂ] H) (L : F₁ →L[ℂ] F₂)
    (μ : VectorMeasure X F₁) [IsFiniteMeasure μ.variation]
    {f : X → E} (hf : μ.Integrable f) :
    ∫ᵛ x, f x ∂[restrictBilinReal B; VectorMeasure.mapRangeL L μ] =
      ∫ᵛ x, f x ∂[restrictBilinReal (B.bilinearComp (ContinuousLinearMap.id ℂ E) L); μ] := by
  have hle : (VectorMeasure.mapRangeL L μ).variation ≤ (‖L‖₊ : ℝ≥0∞) • μ.variation :=
    VectorMeasure.variation_mapRangeL_le L μ
  have hfin_map : IsFiniteMeasure (VectorMeasure.mapRangeL L μ).variation := by
    have : IsFiniteMeasure (‖L‖₊ • μ.variation) := inferInstance
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_mapRangeL_le L μ)
  refine Integrable.induction (P := fun f ↦
      ∫ᵛ x, f x ∂[restrictBilinReal B; VectorMeasure.mapRangeL L μ] =
        ∫ᵛ x, f x ∂[restrictBilinReal (B.bilinearComp (ContinuousLinearMap.id ℂ E) L); μ])
    ?_ ?_ ?_ ?_ hf
  · intro e s hs _
    have hfin1 : IsFiniteMeasure ((VectorMeasure.mapRangeL L μ).variation.restrict s) :=
      inferInstance
    have hfin2 : IsFiniteMeasure (μ.variation.restrict s) := inferInstance
    rw [VectorMeasure.integral_indicator_const e hs, VectorMeasure.integral_indicator_const e hs]
    simp [restrictBilinReal_apply, VectorMeasure.mapRangeL_apply]
  · intro f g _ hf hg h1 h2
    have hfm : (VectorMeasure.mapRangeL L μ).Integrable f :=
      (hf.smul_measure ENNReal.coe_ne_top).mono_measure hle
    have hgm : (VectorMeasure.mapRangeL L μ).Integrable g :=
      (hg.smul_measure ENNReal.coe_ne_top).mono_measure hle
    rw [VectorMeasure.integral_add hfm hgm, VectorMeasure.integral_add hf hg, h1, h2]
  · let P : Lp E 1 μ.variation →L[ℝ] Lp E 1 (VectorMeasure.mapRangeL L μ).variation :=
      Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hle
    have hL : Continuous (fun g : Lp E 1 μ.variation ↦
        ∫ᵛ x, g x ∂[restrictBilinReal B; VectorMeasure.mapRangeL L μ]) := by
      have heq : (fun g : Lp E 1 μ.variation ↦
            ∫ᵛ x, g x ∂[restrictBilinReal B; VectorMeasure.mapRangeL L μ]) =
          fun g ↦ ∫ᵛ x, (P g) x ∂[restrictBilinReal B; VectorMeasure.mapRangeL L μ] := by
        ext g
        exact VectorMeasure.integral_congr_ae
          (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hle g).symm
      rw [heq]
      exact VectorMeasure.continuous_integral.comp P.continuous
    exact isClosed_eq hL VectorMeasure.continuous_integral
  · intro f g hfg _ h1
    have hac : (VectorMeasure.mapRangeL L μ).variation ≪ μ.variation :=
      Measure.absolutelyContinuous_of_le_smul hle
    rw [← VectorMeasure.integral_congr_ae (hac.ae_eq hfg),
      ← VectorMeasure.integral_congr_ae hfg, h1]

end VectorIntegralHelpers

/-! ### Section 4: Singer's Representation Theorem $M(G \times \widehat{G}; E^*) \simeq C_0^*$ -/

section ElemTensorC0

variable {G E : Type*} [CommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Elementary tensor $\varphi \otimes x \in C_0(G \times \widehat{G}, E)$ for
$\varphi \in C_0(G \times \widehat{G}, \mathbb{C})$ and $x \in E$. -/
def elemTensorC0 (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    C₀(G × PontryaginDual G, E) where
  toFun p := φ p • x
  continuous_toFun := (map_continuous φ).smul continuous_const
  zero_at_infty' :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ x)).comp φ.zero_at_infty'

/-- Definitional unfolding of `elemTensorC0`. -/
lemma elemTensorC0_def (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    (elemTensorC0 φ x : G × PontryaginDual G → E) = fun p ↦ φ p • x := by rfl

/-- Evaluation formula for `elemTensorC0`. -/
@[simp]
theorem elemTensorC0_apply (φ : C₀(G × PontryaginDual G, ℂ)) (x : E)
    (p : G × PontryaginDual G) :
    elemTensorC0 φ x p = φ p • x := by rfl

/-- Norm bound for `elemTensorC0`: `‖φ ⊗ x‖ ≤ ‖φ‖ * ‖x‖`. -/
theorem norm_elemTensorC0_le (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    ‖elemTensorC0 φ x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg φ) (norm_nonneg x))]
  intro p
  change ‖φ p • x‖ ≤ ‖φ‖ * ‖x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm p) (norm_nonneg x)

/-- Exact norm formula for `elemTensorC0`: `‖φ ⊗ x‖ = ‖φ‖ * ‖x‖`. -/
theorem norm_elemTensorC0 (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    ‖elemTensorC0 φ x‖ = ‖φ‖ * ‖x‖ := by
  refine le_antisymm (norm_elemTensorC0_le φ x) ?_
  by_cases hx : x = 0
  · simp [hx]
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← le_div_iff₀ hxp, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg _) hxp.le)]
  intro p
  rw [le_div_iff₀ hxp, ← norm_smul]
  exact (elemTensorC0 φ x).toBCF.norm_coe_le_norm p

/-- Density of finite sums of elementary tensors `elemTensorC0 φ x` in
`C₀(G × PontryaginDual G, E)`. -/
theorem exists_finset_sum_elemTensorC0_norm_sub_le
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (f : C₀(G × PontryaginDual G, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (G × PontryaginDual G))
      (φ : (G × PontryaginDual G) → C₀(G × PontryaginDual G, ℂ)),
      ‖f - ∑ i ∈ s, elemTensorC0 (φ i) (f i)‖ ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK_comp, hK_out⟩ := mem_cocompact.mp (f.zero_at_infty' (Metric.ball_mem_nhds 0 hε2))
  have hU_open : ∀ p : G × PontryaginDual G,
      IsOpen {q : G × PontryaginDual G | ‖f q - f p‖ < ε / 2} := fun p ↦
    isOpen_lt ((map_continuous f).sub continuous_const).norm continuous_const
  have h_bump : ∀ p : G × PontryaginDual G,
      ∃ (C : Set (G × PontryaginDual G)) (ψ : C(G × PontryaginDual G, ℝ)),
        p ∈ interior C ∧ Set.EqOn ψ 1 C ∧ IsCompact (tsupport ψ) ∧
        tsupport ψ ⊆ {q | ‖f q - f p‖ < ε / 2} ∧ ∀ q, ψ q ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    obtain ⟨C, hC_comp, hpC, hCU⟩ :=
      exists_compact_subset (hU_open p) (by simp [hε2] : p ∈ {q | ‖f q - f p‖ < ε / 2})
    obtain ⟨ψ, hψ1, hψc, hψU, hψ01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp (hU_open p) hCU
    exact ⟨C, ψ, hpC, hψ1, hψc, hψU, hψ01⟩
  choose C ψ hC_int hψ1 hψc hψU hψ01 using h_bump
  have hK_cov : K ⊆ ⋃ p ∈ K, interior (C p) := fun p hp ↦ Set.mem_biUnion hp (hC_int p)
  obtain ⟨s₀, -, hs₀_fin, hKs₀⟩ :=
    hK_comp.elim_finite_subcover_image (fun p _ ↦ isOpen_interior) hK_cov
  let s : Finset (G × PontryaginDual G) := hs₀_fin.toFinset
  let S : (G × PontryaginDual G) → ℝ := fun q ↦ ∑ i ∈ s, ψ i q
  have hS_cont : Continuous S := by
    change Continuous (fun q ↦ ∑ i ∈ s, ψ i q)
    fun_prop
  have hS_nonneg : ∀ q, 0 ≤ S q := fun q ↦ Finset.sum_nonneg fun i _ ↦ (hψ01 i q).1
  have hS_ge_one : ∀ q ∈ K, 1 ≤ S q := by
    intro q hq
    obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp (hKs₀ hq)
    have his : i ∈ s := hs₀_fin.mem_toFinset.mpr hi
    have h1 : ψ i q = 1 := hψ1 i (interior_subset hqi)
    calc (1 : ℝ) = ψ i q := h1.symm
      _ ≤ ∑ j ∈ s, ψ j q := Finset.single_le_sum (fun j _ ↦ (hψ01 j q).1) his
  let denom : (G × PontryaginDual G) → ℝ := fun q ↦ max 1 (S q)
  have hdenom_pos : ∀ q, 0 < denom q := fun q ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 (S q))
  have hdenom_cont : Continuous denom := continuous_const.max hS_cont
  let φ : (G × PontryaginDual G) → C₀(G × PontryaginDual G, ℂ) := fun i ↦
    { toFun := fun q ↦ ((ψ i q / denom q : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        ((ψ i).continuous.div hdenom_cont fun q ↦ (hdenom_pos q).ne')
      zero_at_infty' := by
        have hsupp : HasCompactSupport (fun q ↦ ((ψ i q / denom q : ℝ) : ℂ)) := by
          refine HasCompactSupport.of_support_subset_isCompact (hψc i) fun q hq ↦ ?_
          rw [Function.mem_support] at hq
          refine subset_tsupport _ ?_
          rw [Function.mem_support]
          intro h0
          apply hq
          simp [h0]
        exact hsupp.is_zero_at_infty }
  refine ⟨s, φ, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hε.le]
  intro q
  change ‖f q - (∑ i ∈ s, elemTensorC0 (φ i) (f i)) q‖ ≤ ε
  have hsum_apply : (∑ i ∈ s, elemTensorC0 (φ i) (f i)) q =
      ∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • f i := by
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a t ha ih => simp [Finset.sum_cons, φ]
  rw [hsum_apply]
  set r : ℝ := ∑ i ∈ s, ψ i q / denom q
  have hr_eq : r = S q / denom q := by simp only [r, S, Finset.sum_div]
  have hr0 : 0 ≤ r := by rw [hr_eq]; exact div_nonneg (hS_nonneg q) (hdenom_pos q).le
  have hr1 : r ≤ 1 := by rw [hr_eq, div_le_one (hdenom_pos q)]; exact le_max_right 1 (S q)
  have hsplit : f q - ∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • f i =
      (((1 - r : ℝ) : ℂ) • f q) +
        ∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • (f q - f i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hsum_c : (∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ)) = (r : ℂ) := by simp [r]
    rw [hsum_c]
    rw [show ((1 - r : ℝ) : ℂ) • f q = (1 : ℂ) • f q - (r : ℂ) • f q by push_cast; rw [sub_smul]]
    rw [one_smul]
    abel
  rw [hsplit]
  have hterm1 : ‖((1 - r : ℝ) : ℂ) • f q‖ ≤ (1 - r) * (ε / 2) := by
    by_cases hqK : q ∈ K
    · have hS1 : denom q = S q := max_eq_right (hS_ge_one q hqK)
      have hr_one : r = 1 := by
        rw [hr_eq, hS1, div_self (lt_of_lt_of_le zero_lt_one (hS_ge_one q hqK)).ne']
      simp [hr_one]
    · have hfq : ‖f q‖ < ε / 2 := by
        have hmem := hK_out hqK
        change f q ∈ Metric.ball 0 (ε / 2) at hmem
        simpa only [Metric.mem_ball, dist_zero_right] using hmem
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
      exact mul_le_mul_of_nonneg_left hfq.le (sub_nonneg.mpr hr1)
  have hterm2 : ‖∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • (f q - f i)‖ ≤ r * (ε / 2) := by
    calc ‖∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • (f q - f i)‖
        ≤ ∑ i ∈ s, ‖((ψ i q / denom q : ℝ) : ℂ) • (f q - f i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, (ψ i q / denom q) * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnn : 0 ≤ ψ i q / denom q := div_nonneg (hψ01 i q).1 (hdenom_pos q).le
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
          by_cases h0 : ψ i q = 0
          · simp [h0]
          · have hqU : ‖f q - f i‖ < ε / 2 := hψU i (subset_tsupport _ h0)
            exact mul_le_mul_of_nonneg_left hqU.le hnn
      _ = r * (ε / 2) := by rw [← Finset.sum_mul]
  calc ‖(((1 - r : ℝ) : ℂ) • f q) +
          ∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • (f q - f i)‖
      ≤ ‖((1 - r : ℝ) : ℂ) • f q‖ +
          ‖∑ i ∈ s, ((ψ i q / denom q : ℝ) : ℂ) • (f q - f i)‖ := norm_add_le _ _
    _ ≤ (1 - r) * (ε / 2) + r * (ε / 2) := add_le_add hterm1 hterm2
    _ = ε / 2 := by ring
    _ ≤ ε := by linarith

/-- Two continuous linear functionals on `C₀(G × PontryaginDual G, E)` coincide if they agree on
all elementary tensors `elemTensorC0 φ x`. -/
theorem strongDual_c0_ext_elemTensorC0
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {Φ Ψ : StrongDual ℂ C₀(G × PontryaginDual G, E)}
    (h : ∀ (φ : C₀(G × PontryaginDual G, ℂ)) (x : E),
      Φ (elemTensorC0 φ x) = Ψ (elemTensorC0 φ x)) :
    Φ = Ψ := by
  ext f
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hM : 0 < ‖Φ - Ψ‖ + 1 := by linarith [norm_nonneg (Φ - Ψ)]
  obtain ⟨s, φ, hle⟩ := exists_finset_sum_elemTensorC0_norm_sub_le f (ε := ε / (‖Φ - Ψ‖ + 1))
    (div_pos hε hM)
  have hsum_eq : (Φ - Ψ) (∑ i ∈ s, elemTensorC0 (φ i) (f i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [h (φ i) (f i)]
  have hdiff : Φ f - Ψ f = (Φ - Ψ) (f - ∑ i ∈ s, elemTensorC0 (φ i) (f i)) := by
    rw [map_sub, hsum_eq, sub_zero]; rfl
  rw [dist_eq_norm, hdiff]
  calc ‖(Φ - Ψ) (f - ∑ i ∈ s, elemTensorC0 (φ i) (f i))‖
      ≤ ‖Φ - Ψ‖ * ‖f - ∑ i ∈ s, elemTensorC0 (φ i) (f i)‖ := (Φ - Ψ).le_opNorm _
    _ ≤ ‖Φ - Ψ‖ * (ε / (‖Φ - Ψ‖ + 1)) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ ≤ (‖Φ - Ψ‖ + 1) * (ε / (‖Φ - Ψ‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp [hM.ne']

end ElemTensorC0

section SingerRepresentation

/-- `ℂ`-bilinear evaluation map `(x, φ) ↦ φ x`. -/
private def evalBilinC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E →L[ℂ] StrongDual ℂ E →L[ℂ] ℂ :=
  ContinuousLinearMap.apply ℂ ℂ

/-- Bilinear evaluation pairing `(x, φ) ↦ φ x` as a real-bilinear map for `VectorMeasure.integral`.
-/
private def evalBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E →L[ℝ] StrongDual ℂ E →L[ℝ] ℂ :=
  restrictBilinReal (evalBilinC E)

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma evalBilin_apply (x : E) (φ : StrongDual ℂ E) :
    evalBilin E x φ = φ x := rfl

private lemma opNorm_evalBilin_le : ‖evalBilin E‖ ≤ 1 := by
  refine (opNorm_restrictBilinReal_le _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun φ ↦ ?_
  change ‖φ x‖ ≤ ‖x‖ * ‖φ‖
  simpa [mul_comm] using φ.le_opNorm x

private lemma integrable_c0_vectorMeasure (μ : PhaseVectorMeasure G (StrongDual ℂ E))
    (f : C₀(G × PontryaginDual G, E)) :
    μ.toVectorMeasure.Integrable (⇑f) :=
  Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun p ↦ f.toBCF.norm_coe_le_norm p)

/-- Raw linear pairing sending `μ ∈ M(G × Ĝ; E*)` to the functional
`f ↦ ∫ᵛ p, f p ∂[evalBilin E; μ]` in `C₀(G × Ĝ, E)*`. -/
private def phaseVectorMeasureToC0DualLinear :
    PhaseVectorMeasure G (StrongDual ℂ E) →ₗ[ℂ] StrongDual ℂ C₀(G × PontryaginDual G, E) where
  toFun μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ᵛ p, f p ∂[evalBilin E; μ.toVectorMeasure]
        map_add' := fun f g ↦
          VectorMeasure.integral_add (integrable_c0_vectorMeasure μ f)
            (integrable_c0_vectorMeasure μ g)
        map_smul' := fun c f ↦ by
          change ∫ᵛ p, c • f p ∂[restrictBilinReal (evalBilinC E); μ.toVectorMeasure] =
            c • ∫ᵛ p, f p ∂[restrictBilinReal (evalBilinC E); μ.toVectorMeasure]
          exact integral_smul_complex (evalBilinC E) μ.toVectorMeasure c
            (integrable_c0_vectorMeasure μ f) }
      ‖μ‖ (fun f ↦ by
        refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
          (ae_of_all _ fun p ↦ f.toBCF.norm_coe_le_norm p)).trans ?_
        rw [PhaseVectorMeasure.norm_def, mul_comm _ ‖f‖]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg f) opNorm_evalBilin_le)
  map_add' μ ν := by
    ext f
    exact VectorMeasure.integral_add_vectorMeasure (integrable_c0_vectorMeasure μ f)
      (integrable_c0_vectorMeasure ν f)
  map_smul' c μ := by
    ext f
    change ∫ᵛ p, f p ∂[restrictBilinReal (evalBilinC E); c • μ.toVectorMeasure] =
      c • ∫ᵛ p, f p ∂[restrictBilinReal (evalBilinC E); μ.toVectorMeasure]
    exact integral_smul_complex_vectorMeasure (evalBilinC E) μ.toVectorMeasure c
      (integrable_c0_vectorMeasure μ f)

private lemma norm_phaseVectorMeasureToC0DualLinear_le
    (μ : PhaseVectorMeasure G (StrongDual ℂ E)) :
    ‖phaseVectorMeasureToC0DualLinear μ‖ ≤ ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ ?_
  change ‖∫ᵛ p, f p ∂[evalBilin E; μ.toVectorMeasure]‖ ≤ ‖μ‖ * ‖f‖
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun p ↦ f.toBCF.norm_coe_le_norm p)).trans ?_
  rw [PhaseVectorMeasure.norm_def, mul_comm _ ‖f‖]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg f) opNorm_evalBilin_le

private lemma phaseVectorMeasureToC0DualLinear_elemTensorC0
    (μ : PhaseVectorMeasure G (StrongDual ℂ E))
    (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    phaseVectorMeasureToC0DualLinear μ (elemTensorC0 φ x) =
      ComplexMeasure.toC0ComplexDualCLM
        (VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure) φ := by
  change ∫ᵛ p, φ p • x ∂[evalBilin E; μ.toVectorMeasure] =
    ∫ᵛ p, φ p ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure]
  have hφ_int : μ.toVectorMeasure.Integrable (⇑φ) :=
    Integrable.of_bound (map_continuous φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p ↦ φ.toBCF.norm_coe_le_norm p)
  have h1 : ∫ᵛ p, φ p • x ∂[evalBilin E; μ.toVectorMeasure] =
      ∫ᵛ p, φ p ∂[(evalBilin E).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ x).restrictScalars ℝ); μ.toVectorMeasure] :=
    VectorMeasure.integral_continuousLinearMap_comp
      (C := (ContinuousLinearMap.toSpanSingleton ℂ x).restrictScalars ℝ) hφ_int
  have h2 := integral_mapRangeL_eq (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure hφ_int
  have hmul : restrictBilinReal (ContinuousLinearMap.mul ℂ ℂ) = ContinuousLinearMap.mul ℝ ℂ := by
    ext a b; rfl
  rw [h1, ← hmul, h2]
  congr 1
  ext c ψ
  simp [evalBilin_apply, restrictBilinReal_apply]

/-- Separating finitely many pairwise disjoint compact subsets of a Hausdorff space by pairwise
disjoint open neighborhoods contained in given open neighborhoods. -/
private lemma exists_pairwiseDisjoint_open_of_compact {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (I : Finset ι) {K W : ι → Set X}
    (hK : ∀ i ∈ I, IsCompact (K i))
    (hW : ∀ i ∈ I, IsOpen (W i))
    (hKW : ∀ i ∈ I, K i ⊆ W i)
    (hdisj : (I : Set ι).PairwiseDisjoint K) :
    ∃ U : ι → Set X, (∀ i ∈ I, IsOpen (U i)) ∧ (∀ i ∈ I, K i ⊆ U i) ∧
      (∀ i ∈ I, U i ⊆ W i) ∧ (I : Set ι).PairwiseDisjoint U := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp⟩
  | insert a I ha ih =>
    have hI_mem : ∀ i ∈ I, i ∈ insert a I := fun i hi ↦ Finset.mem_insert_of_mem hi
    obtain ⟨V, hVo, hKV, hVW, hVdisj⟩ := ih
      (fun i hi ↦ hK i (hI_mem i hi))
      (fun i hi ↦ hW i (hI_mem i hi))
      (fun i hi ↦ hKW i (hI_mem i hi))
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I)))
    have hKa : IsCompact (K a) := hK a (Finset.mem_insert_self a I)
    have hKI : IsCompact (⋃ i ∈ I, K i) := I.isCompact_biUnion fun i hi ↦ hK i (hI_mem i hi)
    have hdisj_a : Disjoint (K a) (⋃ i ∈ I, K i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I))
        (Finset.mem_coe.mpr (hI_mem i hi)) (fun h ↦ ha (h ▸ hi))
    have hsep : SeparatedNhds (K a) (⋃ i ∈ I, K i) :=
      SeparatedNhds.of_isCompact_isCompact hKa hKI hdisj_a
    obtain ⟨O₁, O₂, hO₁, hO₂, hKaO₁, hKIO₂, hOdisj⟩ := hsep
    refine ⟨fun i ↦ if i = a then W a ∩ O₁ else V i ∩ O₂, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hia | hiI
      · subst hia
        simp only [↓reduceIte]
        exact (hW i (Finset.mem_insert_self i I)).inter hO₁
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hiI)
        simp only [hne, ↓reduceIte]
        exact (hVo i hiI).inter hO₂
    · intro i hi
      rcases Finset.mem_insert.mp hi with hia | hiI
      · subst hia
        simp only [↓reduceIte]
        exact Set.subset_inter (hKW i (Finset.mem_insert_self i I)) hKaO₁
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hiI)
        simp only [hne, ↓reduceIte]
        exact Set.subset_inter (hKV i hiI) ((Set.subset_biUnion_of_mem hiI).trans hKIO₂)
    · intro i hi
      rcases Finset.mem_insert.mp hi with hia | hiI
      · subst hia; simp
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hiI)
        simp only [hne, ↓reduceIte]
        exact Set.inter_subset_left.trans (hVW i hiI)
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert] at hi hj
      rcases hi with hia | hiI <;> rcases hj with hja | hjI
      · exact (hij (hia.trans hja.symm)).elim
      · have hne : j ≠ a := fun h ↦ ha (h ▸ hjI)
        simp only [Function.onFun, hia, hne, ↓reduceIte]
        exact hOdisj.mono Set.inter_subset_right Set.inter_subset_right
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hiI)
        simp only [Function.onFun, hne, hja, ↓reduceIte]
        exact hOdisj.symm.mono Set.inter_subset_right Set.inter_subset_right
      · have hne1 : i ≠ a := fun h ↦ ha (h ▸ hiI)
        have hne2 : j ≠ a := fun h ↦ ha (h ▸ hjI)
        simp only [Function.onFun, hne1, hne2, ↓reduceIte]
        exact (hVdisj hiI hjI hij).mono Set.inter_subset_left Set.inter_subset_left

/-- Given `Φ : StrongDual ℂ C₀(G × Ĝ, E)` and `x : E`, the scalar functional
`φ ↦ Φ (elemTensorC0 φ x)` in `StrongDual ℂ C₀(G × Ĝ, ℂ)`. -/
private def singerSliceFunctional (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) (x : E) :
    StrongDual ℂ C₀(G × PontryaginDual G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ Φ (elemTensorC0 φ x)
      map_add' := fun φ₁ φ₂ ↦ by
        have h : elemTensorC0 (φ₁ + φ₂) x = elemTensorC0 φ₁ x + elemTensorC0 φ₂ x := by
          ext p; simp [add_smul]
        rw [h, map_add]
      map_smul' := fun c φ ↦ by
        have h : elemTensorC0 (c • φ) x = c • elemTensorC0 φ x := by
          ext p; simp [mul_smul]
        rw [h, map_smul]; rfl }
    (‖Φ‖ * ‖x‖) (fun φ ↦ by
      calc ‖Φ (elemTensorC0 φ x)‖ ≤ ‖Φ‖ * ‖elemTensorC0 φ x‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * (‖φ‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_elemTensorC0_le φ x) (norm_nonneg _)
        _ = ‖Φ‖ * ‖x‖ * ‖φ‖ := by ring)

/-- Representing regular complex measure for `singerSliceFunctional Φ x`. -/
private def singerSliceMeasure (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) (x : E) :
    ComplexMeasure (G × PontryaginDual G) :=
  (MeasureTheory.complexRieszC0Equiv.symm (singerSliceFunctional Φ x) :
    ComplexMeasure (G × PontryaginDual G))

private lemma singerSliceMeasure_toC0ComplexDualCLM
    (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) (x : E)
    (φ : C₀(G × PontryaginDual G, ℂ)) :
    (singerSliceMeasure Φ x).toC0ComplexDualCLM φ = Φ (elemTensorC0 φ x) := by
  have h := LinearIsometryEquiv.apply_symm_apply
    (MeasureTheory.complexRieszC0Equiv (X := G × PontryaginDual G)) (singerSliceFunctional Φ x)
  exact DFunLike.congr_fun h φ

private lemma singerSliceMeasure_add (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) (x y : E) :
    singerSliceMeasure Φ (x + y) = singerSliceMeasure Φ x + singerSliceMeasure Φ y := by
  have hfun : singerSliceFunctional Φ (x + y) =
      singerSliceFunctional Φ x + singerSliceFunctional Φ y := by
    ext φ
    have h : elemTensorC0 φ (x + y) = elemTensorC0 φ x + elemTensorC0 φ y := by
      ext p; simp [smul_add]
    change Φ (elemTensorC0 φ (x + y)) = Φ (elemTensorC0 φ x) + Φ (elemTensorC0 φ y)
    rw [h, map_add]
  rw [singerSliceMeasure, hfun, map_add]
  rfl

private lemma singerSliceMeasure_smul (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) (c : ℂ)
    (x : E) :
    singerSliceMeasure Φ (c • x) = c • singerSliceMeasure Φ x := by
  have hfun : singerSliceFunctional Φ (c • x) = c • singerSliceFunctional Φ x := by
    ext φ
    have h : elemTensorC0 φ (c • x) = c • elemTensorC0 φ x := by
      ext p
      simp only [elemTensorC0_apply, FunLike.coe_smul, Pi.smul_apply]
      exact smul_comm _ _ _
    change Φ (elemTensorC0 φ (c • x)) = c • Φ (elemTensorC0 φ x)
    rw [h, map_smul]
  rw [singerSliceMeasure, hfun, map_smul]
  rfl

private lemma norm_singerSliceMeasure_apply_le (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E))
    (s : Set (G × PontryaginDual G)) (x : E) :
    ‖singerSliceMeasure Φ x s‖ ≤ ‖Φ‖ * ‖x‖ := by
  have hnorm : (singerSliceMeasure Φ x).variation.real Set.univ = ‖singerSliceFunctional Φ x‖ := by
    change ‖MeasureTheory.complexRieszC0Equiv.symm (singerSliceFunctional Φ x)‖ = _
    exact LinearIsometryEquiv.norm_map _ _
  calc ‖singerSliceMeasure Φ x s‖
      ≤ (singerSliceMeasure Φ x).variation.real s := VectorMeasure.norm_measure_le_variation
    _ ≤ (singerSliceMeasure Φ x).variation.real Set.univ := measureReal_mono (Set.subset_univ s)
    _ = ‖singerSliceFunctional Φ x‖ := hnorm
    _ ≤ ‖Φ‖ * ‖x‖ := LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Φ) (norm_nonneg x)) _

/-- Set function `s ↦ (x ↦ μ_x s)` in `StrongDual ℂ E` associated to `Φ`. -/
private def singerSetFun (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E))
    (s : Set (G × PontryaginDual G)) : StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ singerSliceMeasure Φ x s
      map_add' := fun x y ↦ by rw [singerSliceMeasure_add, add_apply]
      map_smul' := fun c x ↦ by rw [singerSliceMeasure_smul, FunLike.coe_smul]; rfl }
    ‖Φ‖ (fun x ↦ norm_singerSliceMeasure_apply_le Φ s x)

/-- Core total-variation bound for Singer's construction: on any finite pairwise disjoint family
of measurable sets, `∑ i ∈ I, ‖singerSetFun Φ (s i)‖ ≤ ‖Φ‖`. -/
private lemma singerSetFun_sum_norm_le (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E))
    {ι : Type*} (I : Finset ι) {s : ι → Set (G × PontryaginDual G)}
    (hs : ∀ i ∈ I, MeasurableSet (s i)) (hdisj : (I : Set ι).PairwiseDisjoint s) :
    ∑ i ∈ I, ‖singerSetFun Φ (s i)‖ ≤ ‖Φ‖ := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set N : ℝ := (I.card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  set δ : ℝ := ε / (2 * N)
  have hδ_pos : 0 < δ := by positivity
  have hchoose_x : ∀ i : ι, ∃ x : E, ‖x‖ ≤ 1 ∧
      ‖singerSetFun Φ (s i)‖ - δ ≤ ‖singerSetFun Φ (s i) x‖ := by
    intro i
    by_cases h0 : ‖singerSetFun Φ (s i)‖ ≤ δ
    · exact ⟨0, by simp, by simp [h0]⟩
    · push Not at h0
      have hpos : 0 < ‖singerSetFun Φ (s i)‖ - δ := sub_pos.mpr h0
      have hex_y : ∃ y : E, (‖singerSetFun Φ (s i)‖ - δ) * ‖y‖ < ‖singerSetFun Φ (s i) y‖ := by
        by_contra hall
        push Not at hall
        have hle : ‖singerSetFun Φ (s i)‖ ≤ ‖singerSetFun Φ (s i)‖ - δ :=
          ContinuousLinearMap.opNorm_le_bound _ hpos.le hall
        linarith
      obtain ⟨y, hy⟩ := hex_y
      have hy0 : y ≠ 0 := by
        intro hyz
        rw [hyz, norm_zero, mul_zero, map_zero, norm_zero] at hy
        exact lt_irrefl 0 hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine ⟨((‖y‖ : ℝ)⁻¹ : ℂ) • y, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hyn.le, inv_mul_cancel₀ hyn.ne']
      · rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hyn.le, inv_mul_eq_div, le_div_iff₀ hyn]
        exact hy.le
  choose x hx_norm hx_lb using hchoose_x
  let θ : ι → ℂ := fun i ↦
    if h : singerSetFun Φ (s i) (x i) = 0 then 1
    else star (singerSetFun Φ (s i) (x i)) / (‖singerSetFun Φ (s i) (x i)‖ : ℂ)
  have hθ_norm : ∀ i, ‖θ i‖ = 1 := by
    intro i
    dsimp only [θ]
    split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hθ_mul : ∀ i, θ i * singerSetFun Φ (s i) (x i) = (‖singerSetFun Φ (s i) (x i)‖ : ℂ) := by
    intro i
    dsimp only [θ]
    split_ifs with h
    · simp [h]
    · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
        show (‖singerSetFun Φ (s i) (x i)‖ : ℂ) ^ 2 =
          (‖singerSetFun Φ (s i) (x i)‖ : ℂ) * (‖singerSetFun Φ (s i) (x i)‖ : ℂ) by ring,
        mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]
  let ρ : Measure (G × PontryaginDual G) := ∑ i ∈ I, (singerSliceMeasure Φ (x i)).variation
  have hρ_apply : ∀ t, ρ t = ∑ i ∈ I, (singerSliceMeasure Φ (x i)).variation t := by
    intro t
    dsimp only [ρ]
    induction I using Finset.cons_induction_on with
    | empty => simp
    | cons _ _ _ _ => simp
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top _ _
  have hρ_reg : ρ.Regular := Measure.regular_of_locallyCompact_secondCountable ρ
  have hδ2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ_pos)
  have happrox : ∀ i : ι, i ∈ I →
      ∃ (K W : Set (G × PontryaginDual G)),
        K ⊆ s i ∧ IsCompact K ∧ ρ (s i \ K) < ENNReal.ofReal (δ / 2) ∧
        s i ⊆ W ∧ IsOpen W ∧ ρ (W \ s i) < ENNReal.ofReal (δ / 2) := by
    intro i hi
    obtain ⟨K, hKs, hKc, hKρ⟩ :=
      (hs i hi).exists_isCompact_sdiff_lt (measure_ne_top ρ (s i)) hδ2_pos.ne'
    obtain ⟨W, hsW, hWo, -, hWρ⟩ :=
      (hs i hi).exists_isOpen_sdiff_lt (measure_ne_top ρ (s i)) hδ2_pos.ne'
    exact ⟨K, W, hKs, hKc, hKρ, hsW, hWo, hWρ⟩
  let K : ι → Set (G × PontryaginDual G) := fun i ↦
    if hi : i ∈ I then (happrox i hi).choose else ∅
  let W : ι → Set (G × PontryaginDual G) := fun i ↦
    if hi : i ∈ I then (happrox i hi).choose_spec.choose else Set.univ
  have hKW_spec : ∀ i (hi : i ∈ I),
      K i ⊆ s i ∧ IsCompact (K i) ∧ ρ (s i \ K i) < ENNReal.ofReal (δ / 2) ∧
      s i ⊆ W i ∧ IsOpen (W i) ∧ ρ (W i \ s i) < ENNReal.ofReal (δ / 2) := by
    intro i hi
    simpa only [K, W, hi, ↓reduceDIte] using (happrox i hi).choose_spec.choose_spec
  have hK_disj : (I : Set ι).PairwiseDisjoint K := fun i hi j hj hij ↦
    (hdisj hi hj hij).mono (hKW_spec i hi).1 (hKW_spec j hj).1
  obtain ⟨U, hUo, hKU, hUW, hUdisj⟩ := exists_pairwiseDisjoint_open_of_compact I
    (fun i hi ↦ (hKW_spec i hi).2.1) (fun i hi ↦ (hKW_spec i hi).2.2.2.2.1)
    (fun i hi ↦ (hKW_spec i hi).1.trans (hKW_spec i hi).2.2.2.1) hK_disj
  have h_ury : ∀ i : ι, ∃ ψ : C(G × PontryaginDual G, ℝ),
      (i ∈ I → Set.EqOn ψ 1 (K i) ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ U i) ∧
      ∀ p, ψ p ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨ψ, h1, hc, hU, h01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (hKW_spec i hi).2.1 (hUo i hi) (hKU i hi)
      exact ⟨ψ, fun _ ↦ ⟨h1, hc, hU⟩, h01⟩
    · exact ⟨0, fun h ↦ (hi h).elim, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  choose ψ hψ_spec hψ01 using h_ury
  let φ : ι → C₀(G × PontryaginDual G, ℂ) := fun i ↦
    if hi : i ∈ I then
      { toFun := fun p ↦ θ i * (ψ i p : ℂ)
        continuous_toFun := continuous_const.mul (Complex.continuous_ofReal.comp (ψ i).continuous)
        zero_at_infty' := by
          have hsupp : HasCompactSupport (fun p ↦ θ i * (ψ i p : ℂ)) :=
            HasCompactSupport.of_support_subset_isCompact (hψ_spec i hi).2.1 fun p hp ↦ by
              rw [Function.mem_support] at hp
              exact subset_tsupport _ (fun h0 ↦ hp (by simp [h0]))
          exact hsupp.is_zero_at_infty }
    else 0
  let g : C₀(G × PontryaginDual G, E) := ∑ i ∈ I, elemTensorC0 (φ i) (x i)
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro p
    have hg_eval : g p = ∑ i ∈ I, (φ i p) • x i := by
      change (∑ i ∈ I, elemTensorC0 (φ i) (x i)) p = ∑ i ∈ I, (φ i p) • x i
      induction I using Finset.cons_induction_on with
      | empty => simp
      | cons _ _ _ _ => simp
    rw [ZeroAtInftyContinuousMap.toBCF_apply, hg_eval]
    by_cases hex : ∃ i ∈ I, p ∈ U i
    · obtain ⟨i₀, hi₀, hpU⟩ := hex
      have hsingle : ∑ i ∈ I, φ i p • x i = φ i₀ p • x i₀ := by
        refine Finset.sum_eq_single i₀ ?_ (fun h ↦ (h hi₀).elim)
        intro j hj hji
        have hpUj : p ∉ U j := Disjoint.notMem_of_mem_left (hUdisj hi₀ hj hji.symm) hpU
        have hψ0 : ψ j p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hpUj ((hψ_spec j hj).2.2 hm)
        have hφ0 : φ j p = 0 := by simp [φ, hj, hψ0]
        simp [hφ0]
      rw [hsingle, norm_smul]
      have hφ_le : ‖φ i₀ p‖ ≤ 1 := by
        simp only [φ, hi₀, ↓reduceDIte]
        change ‖θ i₀ * (ψ i₀ p : ℂ)‖ ≤ 1
        rw [norm_mul, hθ_norm i₀, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hψ01 i₀ p).1]
        exact (hψ01 i₀ p).2
      calc ‖φ i₀ p‖ * ‖x i₀‖ ≤ 1 * 1 := mul_le_mul hφ_le (hx_norm i₀) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · push Not at hex
      have hzero : ∑ i ∈ I, φ i p • x i = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hψ0 : ψ j p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hex j hj ((hψ_spec j hj).2.2 hm)
        have hφ0 : φ j p = 0 := by simp [φ, hj, hψ0]
        simp [hφ0]
      rw [hzero, norm_zero]
      exact zero_le_one
  have hΦg_eq : Φ g = ∑ i ∈ I, (singerSliceMeasure Φ (x i)).toC0ComplexDualCLM (φ i) := by
    simp only [g, map_sum, singerSliceMeasure_toC0ComplexDualCLM]
  have hterm_diff : ∀ i ∈ I,
      ‖(singerSliceMeasure Φ (x i)).toC0ComplexDualCLM (φ i) -
        (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ ≤ δ := by
    intro i hi
    set μi : ComplexMeasure (G × PontryaginDual G) := singerSliceMeasure Φ (x i)
    set bad : Set (G × PontryaginDual G) := (W i \ s i) ∪ (s i \ K i)
    have hbad_meas : MeasurableSet bad :=
      ((hKW_spec i hi).2.2.2.2.1.measurableSet.diff (hs i hi)).union
        ((hs i hi).diff (hKW_spec i hi).2.1.isClosed.measurableSet)
    have h1 : (‖singerSetFun Φ (s i) (x i)‖ : ℂ) =
        ∫ᵛ p, (s i).indicator (fun _ ↦ θ i) p ∂[ContinuousLinearMap.mul ℝ ℂ; μi] := by
      rw [VectorMeasure.integral_indicator_const (θ i) (hs i hi)]
      exact (hθ_mul i).symm
    have hφ_int : μi.Integrable (⇑(φ i)) :=
      Integrable.of_bound (map_continuous (φ i)).aestronglyMeasurable ‖φ i‖
        (ae_of_all _ fun p ↦ (φ i).toBCF.norm_coe_le_norm p)
    have hind_int : μi.Integrable ((s i).indicator fun _ ↦ θ i) :=
      (integrable_const (θ i)).indicator (hs i hi)
    rw [h1, ComplexMeasure.toC0ComplexDualCLM_apply, ← VectorMeasure.integral_sub hφ_int hind_int]
    have hzero_out : ∀ p, p ∉ bad → (⇑(φ i) - (s i).indicator (fun _ ↦ θ i)) p = 0 := by
      intro p hp
      simp only [Pi.sub_apply, sub_eq_zero]
      by_cases hpK : p ∈ K i
      · have hps : p ∈ s i := (hKW_spec i hi).1 hpK
        have hψ1_p : ψ i p = 1 := (hψ_spec i hi).1 hpK
        simp [φ, hi, hψ1_p, hps]
      · have hpns : p ∉ s i := fun hps ↦ hp (Or.inr ⟨hps, hpK⟩)
        have hpnW : p ∉ W i := fun hpW ↦ hp (Or.inl ⟨hpW, hpns⟩)
        have hpnU : p ∉ U i := fun hpU ↦ hpnW (hUW i hi hpU)
        have hψ0 : ψ i p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hpnU ((hψ_spec i hi).2.2 hm)
        simp [φ, hi, hψ0, hpns]
    rw [← VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hbad_meas hzero_out]
    have hbd : ∀ p ∈ bad, ‖(⇑(φ i) - (s i).indicator (fun _ ↦ θ i)) p‖ ≤ 1 := by
      intro p _
      simp only [Pi.sub_apply]
      have hφ_eq : φ i p = θ i * (ψ i p : ℂ) := by simp [φ, hi]
      rw [hφ_eq]
      by_cases hps : p ∈ s i
      · rw [Set.indicator_of_mem hps, show θ i * (ψ i p : ℂ) - θ i =
            θ i * ((ψ i p - 1 : ℝ) : ℂ) by push_cast; ring,
          norm_mul, hθ_norm i, one_mul, Complex.norm_real,
          Real.norm_of_nonpos (sub_nonpos.mpr (hψ01 i p).2)]
        linarith [(hψ01 i p).1]
      · rw [Set.indicator_of_notMem hps, sub_zero, norm_mul, hθ_norm i, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hψ01 i p).1]
        exact (hψ01 i p).2
    have hμi_le_ρ : μi.variation bad ≤ ρ bad := by
      rw [hρ_apply]
      exact Finset.single_le_sum (f := fun j ↦ (singerSliceMeasure Φ (x j)).variation bad)
        (fun j _ ↦ bot_le) hi
    have hρ_bad : ρ bad ≤ ENNReal.ofReal δ := by
      calc ρ bad ≤ ρ (W i \ s i) + ρ (s i \ K i) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
            add_le_add (hKW_spec i hi).2.2.2.2.2.le (hKW_spec i hi).2.2.1.le
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves]
    calc ‖∫ᵛ p in bad, (⇑(φ i) - (s i).indicator (fun _ ↦ θ i)) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μi]‖
        ≤ 1 * ‖ContinuousLinearMap.mul ℝ ℂ‖ * μi.variation.real bad :=
          VectorMeasure.norm_setIntegral_le_of_norm_le_const hbd
      _ ≤ 1 * 1 * μi.variation.real bad := by
          gcongr
          exact ContinuousLinearMap.opNorm_mul_le ℝ ℂ
      _ = μi.variation.real bad := by ring
      _ ≤ ρ.real bad := ENNReal.toReal_mono (measure_ne_top ρ bad) hμi_le_ρ
      _ ≤ δ := by
          rw [measureReal_def]
          simpa [ENNReal.toReal_ofReal hδ_pos.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ_bad
  have hsum_x : ∑ i ∈ I, ‖singerSetFun Φ (s i) (x i)‖ ≤ ‖Φ‖ + I.card * δ := by
    have hreal : ∑ i ∈ I, ‖singerSetFun Φ (s i) (x i)‖ =
        ‖∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    rw [hreal]
    have htri : ‖∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ ≤
        ‖Φ g‖ + ‖Φ g - ∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ := by
      have hsp : (∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)) =
          Φ g - (Φ g - ∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)) := by abel
      conv_lhs => rw [hsp]
      exact norm_sub_le _ _
    have hΦg_le : ‖Φ g‖ ≤ ‖Φ‖ :=
      (Φ.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg Φ) hg_norm)
    have hdiff_le : ‖Φ g - ∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ ≤ I.card * δ := by
      rw [hΦg_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ I, ((singerSliceMeasure Φ (x i)).toC0ComplexDualCLM (φ i) -
              (‖singerSetFun Φ (s i) (x i)‖ : ℂ))‖
          ≤ ∑ i ∈ I, ‖(singerSliceMeasure Φ (x i)).toC0ComplexDualCLM (φ i) -
              (‖singerSetFun Φ (s i) (x i)‖ : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ I, δ := Finset.sum_le_sum hterm_diff
        _ = I.card * δ := by simp
    linarith
  have hsum_all : ∑ i ∈ I, ‖singerSetFun Φ (s i)‖ ≤
      (∑ i ∈ I, ‖singerSetFun Φ (s i) (x i)‖) + I.card * δ := by
    calc ∑ i ∈ I, ‖singerSetFun Φ (s i)‖
        ≤ ∑ i ∈ I, (‖singerSetFun Φ (s i) (x i)‖ + δ) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hx_lb i]
      _ = (∑ i ∈ I, ‖singerSetFun Φ (s i) (x i)‖) + I.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2δ : 2 * (I.card * δ) ≤ ε := by
    have hle : (I.card : ℝ) ≤ N := by dsimp [N]; linarith
    have hmul : 2 * (I.card * δ) ≤ 2 * (N * δ) := by gcongr
    have hNδ : 2 * (N * δ) = ε := by dsimp [δ]; field_simp [hN_pos.ne']
    linarith
  linarith

/-- Representing bounded-variation vector measure constructed from `Φ : StrongDual ℂ C₀(G × Ĝ, E)`.
-/
private def singerMeasureOfDual (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) :
    PhaseVectorMeasure G (StrongDual ℂ E) := by
  let ν : VectorMeasure (G × PontryaginDual G) (StrongDual ℂ E) :=
    { measureOf' := singerSetFun Φ
      empty' := by ext x; simp [singerSetFun]
      not_measurable' := fun s hs ↦ by
        ext x; change singerSliceMeasure Φ x s = 0
        exact VectorMeasure.not_measurable _ hs
      m_iUnion' := fun s hs hdisj ↦ by
        have hsum_norm : Summable (fun n ↦ ‖singerSetFun Φ (s n)‖) := by
          refine summable_of_sum_le (c := ‖Φ‖) (fun _ ↦ norm_nonneg _) fun I ↦ ?_
          exact singerSetFun_sum_norm_le Φ I (fun i _ ↦ hs i) (fun i _ j _ hij ↦ hdisj hij)
        obtain ⟨v, hv⟩ := hsum_norm.of_norm
        have hv_eq : v = singerSetFun Φ (⋃ n, s n) := by
          ext x
          have h1 : HasSum (fun n ↦ singerSetFun Φ (s n) x) (v x) :=
            hv.map (ContinuousLinearMap.apply ℂ ℂ x).toLinearMap.toAddMonoidHom
              (ContinuousLinearMap.apply ℂ ℂ x).continuous
          have h2 : HasSum (fun n ↦ singerSliceMeasure Φ x (s n))
              (singerSliceMeasure Φ x (⋃ n, s n)) :=
            (singerSliceMeasure Φ x).m_iUnion hs hdisj
          exact h1.unique h2
        exact hv_eq ▸ hv }
  have hvar : ν.variation Set.univ ≤ ENNReal.ofReal ‖Φ‖ := by
    rw [← VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_eq_iSup_finPartition_eNorm]
    refine iSup_le fun P ↦ ?_
    simp only [zero_apply, sub_zero]
    have hsum : ∑ p ∈ P.parts, ‖ν p.1‖ₑ = ENNReal.ofReal (∑ p ∈ P.parts, ‖ν p.1‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ (ofReal_norm _).symm
    rw [hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    exact singerSetFun_sum_norm_le Φ P.parts (fun p _ ↦ p.2) fun a ha b hb hab ↦
      (disjoint_subtype_iff (fun _ _ hs ht ↦ hs.inter ht) _).mp (P.disjoint ha hb hab)
  have hbv : VectorMeasure.HasBoundedVariation ν :=
    ⟨hvar.trans_lt ENNReal.ofReal_lt_top⟩
  exact PhaseVectorMeasure.mkOfBV ν

private lemma singerMeasureOfDual_apply (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E))
    (s : Set (G × PontryaginDual G)) (x : E) :
    (singerMeasureOfDual Φ).toVectorMeasure s x = singerSliceMeasure Φ x s := rfl

private lemma norm_singerMeasureOfDual_le (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) :
    ‖singerMeasureOfDual Φ‖ ≤ ‖Φ‖ := by
  rw [PhaseVectorMeasure.norm_def, measureReal_def]
  have hvar : (singerMeasureOfDual Φ).toVectorMeasure.variation Set.univ ≤ ENNReal.ofReal ‖Φ‖ := by
    rw [← VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_eq_iSup_finPartition_eNorm]
    refine iSup_le fun P ↦ ?_
    simp only [zero_apply, sub_zero]
    have hsum : ∑ p ∈ P.parts, ‖(singerMeasureOfDual Φ).toVectorMeasure p.1‖ₑ =
        ENNReal.ofReal (∑ p ∈ P.parts, ‖(singerMeasureOfDual Φ).toVectorMeasure p.1‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ (ofReal_norm _).symm
    rw [hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    exact singerSetFun_sum_norm_le Φ P.parts (fun p _ ↦ p.2) fun a ha b hb hab ↦
      (disjoint_subtype_iff (fun _ _ hs ht ↦ hs.inter ht) _).mp (P.disjoint ha hb hab)
  simpa [ENNReal.toReal_ofReal (norm_nonneg Φ)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar

private lemma phaseVectorMeasureToC0DualLinear_singerMeasureOfDual
    (Φ : StrongDual ℂ C₀(G × PontryaginDual G, E)) :
    phaseVectorMeasureToC0DualLinear (singerMeasureOfDual Φ) = Φ := by
  refine strongDual_c0_ext_elemTensorC0 fun φ x ↦ ?_
  rw [phaseVectorMeasureToC0DualLinear_elemTensorC0]
  have heq : VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x)
      (singerMeasureOfDual Φ).toVectorMeasure = singerSliceMeasure Φ x := by
    ext s _
    simp [VectorMeasure.mapRangeL_apply, singerMeasureOfDual_apply]
  rw [heq, singerSliceMeasure_toC0ComplexDualCLM]

private lemma singerMeasureOfDual_phaseVectorMeasureToC0DualLinear
    (μ : PhaseVectorMeasure G (StrongDual ℂ E)) :
    singerMeasureOfDual (phaseVectorMeasureToC0DualLinear μ) = μ := by
  apply PhaseVectorMeasure.ext_measurable
  intro s _
  ext x
  rw [singerMeasureOfDual_apply]
  let μx : ComplexMeasure (G × PontryaginDual G) :=
    VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure
  have hμx_reg : μx.variation.Regular := Measure.regular_of_locallyCompact_secondCountable _
  have hslice_reg : (singerSliceMeasure (phaseVectorMeasureToC0DualLinear μ) x).variation.Regular :=
    Measure.regular_of_locallyCompact_secondCountable _
  have hclm : (singerSliceMeasure (phaseVectorMeasureToC0DualLinear μ) x).toC0ComplexDualCLM =
      μx.toC0ComplexDualCLM := by
    ext φ
    rw [singerSliceMeasure_toC0ComplexDualCLM, phaseVectorMeasureToC0DualLinear_elemTensorC0]
  have hmeas : singerSliceMeasure (phaseVectorMeasureToC0DualLinear μ) x = μx :=
    ComplexMeasure.toC0ComplexDualCLM_injective hclm
  rw [hmeas]
  simp [μx, VectorMeasure.mapRangeL_apply]

/-- Isometric linear embedding $M(G \times \widehat{G}; E^*) \to C_0(G \times \widehat{G}, E)^*$
defined by vector-measure integration against the evaluation pairing. -/
def phaseVectorMeasureToC0Dual :
    PhaseVectorMeasure G (StrongDual ℂ E) →ₗᵢ[ℂ] StrongDual ℂ C₀(G × PontryaginDual G, E) where
  toLinearMap := phaseVectorMeasureToC0DualLinear
  norm_map' μ := by
    refine le_antisymm (norm_phaseVectorMeasureToC0DualLinear_le μ) ?_
    have h := norm_singerMeasureOfDual_le (phaseVectorMeasureToC0DualLinear μ)
    rwa [singerMeasureOfDual_phaseVectorMeasureToC0DualLinear] at h

/-- Evaluation of `phaseVectorMeasureToC0Dual` on elementary tensors `φ ⊗ x`. -/
theorem phaseVectorMeasureToC0Dual_elemTensorC0
    (μ : PhaseVectorMeasure G (StrongDual ℂ E))
    (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    phaseVectorMeasureToC0Dual μ (elemTensorC0 φ x) =
      ComplexMeasure.toC0ComplexDualCLM
        (VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure) φ :=
  phaseVectorMeasureToC0DualLinear_elemTensorC0 μ φ x

/-- **Singer's Representation Theorem** (used in Theorem 3.2, `CWM.tex:295`):
the pairing `phaseVectorMeasureToC0Dual` is a surjective linear isometry
$$M(G \times \widehat{G}; E^*) \simeq C_0(G \times \widehat{G}, E)^*.$$ -/
def singerEquiv :
    PhaseVectorMeasure G (StrongDual ℂ E) ≃ₗᵢ[ℂ] StrongDual ℂ C₀(G × PontryaginDual G, E) :=
  LinearIsometryEquiv.ofSurjective phaseVectorMeasureToC0Dual fun Φ ↦
    ⟨singerMeasureOfDual Φ, phaseVectorMeasureToC0DualLinear_singerMeasureOfDual Φ⟩

/-- Evaluation of `singerEquiv`. -/
@[simp]
theorem singerEquiv_apply (μ : PhaseVectorMeasure G (StrongDual ℂ E)) :
    singerEquiv μ = phaseVectorMeasureToC0Dual μ := by rfl

/-- Evaluation of `singerEquiv` on elementary tensors `φ ⊗ x`. -/
theorem singerEquiv_elemTensorC0 (μ : PhaseVectorMeasure G (StrongDual ℂ E))
    (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    singerEquiv μ (elemTensorC0 φ x) =
      ComplexMeasure.toC0ComplexDualCLM
        (VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure) φ :=
  phaseVectorMeasureToC0Dual_elemTensorC0 μ φ x

/-- Scalar-integrand formula for `phaseVectorMeasureToC0Dual`:
`(phaseVectorMeasureToC0Dual μ) (φ ⊗ x) = (∫ᵛ p, φ p ∂[lsmul; μ]) x`. -/
theorem phaseVectorMeasureToC0Dual_elemTensorC0_eq_eval
    (μ : PhaseVectorMeasure G (StrongDual ℂ E))
    (φ : C₀(G × PontryaginDual G, ℂ)) (x : E) :
    phaseVectorMeasureToC0Dual μ (elemTensorC0 φ x) =
      (∫ᵛ p, φ p ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := StrongDual ℂ E));
        μ.toVectorMeasure]) x := by
  have hφ : μ.toVectorMeasure.Integrable (⇑φ) :=
    Integrable.of_bound (map_continuous φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p ↦ φ.toBCF.norm_coe_le_norm p)
  rw [phaseVectorMeasureToC0Dual_elemTensorC0]
  change ∫ᵛ p, φ p ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.mapRangeL (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure] = _
  have hmul : ContinuousLinearMap.mul ℝ ℂ = restrictBilinReal (ContinuousLinearMap.mul ℂ ℂ) := by
    ext a b; simp [restrictBilinReal_apply]
  rw [hmul, integral_mapRangeL_eq (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.apply ℂ ℂ x) μ.toVectorMeasure hφ]
  have h2 : (∫ᵛ p, φ p ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := StrongDual ℂ E));
        μ.toVectorMeasure]) x =
      ∫ᵛ p, φ p ∂[(ContinuousLinearMap.compL ℝ (StrongDual ℂ E) (StrongDual ℂ E) ℂ
        ((ContinuousLinearMap.apply ℂ ℂ x).restrictScalars ℝ)).comp
          (restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := StrongDual ℂ E)));
        μ.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral
      (C := (ContinuousLinearMap.apply ℂ ℂ x).restrictScalars ℝ) hφ
  rw [h2]
  congr 1

end SingerRepresentation

end Papers.arxiv_2410_09462

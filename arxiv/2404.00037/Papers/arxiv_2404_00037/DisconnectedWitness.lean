module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja,
"On the structure vector field in lightlike hypersurfaces",
arXiv:2404.00037 (v1), https://arxiv.org/abs/2404.00037v1.
Original paper copyright (c) 2024 Samuel Ssekajja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_00037.Witnesses

import Mathlib.Algebra.Module.Pi
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.FinCases

/-!
# Disconnected `φ`-Invariant `D'` Counterexample to Global Dichotomy

This module constructs an explicit smooth disconnected lightlike hypersurface immersion
`disconnectedPhiInvariantHypersurface5D` from `(Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)` into the canonical flat
indefinite almost contact metric model `flatPseudoAlmostContact 1 1` (`Fin 5 → ℝ`, signature
`(3, 2)`), showing that without connectedness (Corollary 3.6 of `arXiv:2404.00037v1`,
`main.tex:240-242`) a lightlike hypersurface with `φ`-adapted screen and globally `φ`-invariant
`D'` can be ascreen on one connected component and tangential (non-ascreen) on another.

## Main declarations

* **Disconnected counterexample declarations (`Papers.arxiv_2404_00037`)**:
  `disconnectedPhiInvariantHypersurface5D`,
  `isScreenPhiAdapted_disconnectedPhiInvariantHypersurface5D`,
  `dPrimeSubspace_φ_invariant_disconnectedPhiInvariantHypersurface5D`,
  `not_isAscreen_and_not_isTangential_disconnectedPhiInvariantHypersurface5D`.

## Source correspondence

* Discrepancy counterexample for Corollary 3.6 of `arXiv:2404.00037v1` (`main.tex:240-242`,
  recorded in `README.md#formalization-notes` Item 3):
  `disconnectedPhiInvariantHypersurface5D`,
  `isScreenPhiAdapted_disconnectedPhiInvariantHypersurface5D`,
  `dPrimeSubspace_φ_invariant_disconnectedPhiInvariantHypersurface5D`,
  `not_isAscreen_and_not_isTangential_disconnectedPhiInvariantHypersurface5D`.

## Formalization Notes

* Demonstrates that `[ConnectedSpace M]` in
  `isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant` (`StructureVectorField.lean`) is
  genuinely required: on `(Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)`, `D'` is everywhere `φ`-invariant while
  neither `IsAscreen` nor `IsTangential` holds globally.
-/

public section

noncomputable section

open Bundle ContactGeometry FiberBundle Filter Function Manifold Module PseudoRiemannian
  Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2404_00037

/-! ### 1. Component Linear Embeddings, Charts, and Smooth Constant Screen Frame -/

private def discEmbed1LM : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun w := ![w 0, w 1, w 2, w 3, w 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply]

private def discEmbed1 : (Fin 4 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  discEmbed1LM.toContinuousLinearMap

private lemma discEmbed1_apply (w : Fin 4 → ℝ) :
    discEmbed1 w = ![w 0, w 1, w 2, w 3, w 0] := by
  rfl

private lemma discEmbed1_toLinearMap_apply (w : Fin 4 → ℝ) :
    discEmbed1.toLinearMap w = ![w 0, w 1, w 2, w 3, w 0] := by
  rfl

private def discEmbed2LM : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun w := ![w 0, w 1, w 0, w 2, w 3]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply]

private def discEmbed2 : (Fin 4 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  discEmbed2LM.toContinuousLinearMap

private lemma discEmbed2_apply (w : Fin 4 → ℝ) :
    discEmbed2 w = ![w 0, w 1, w 0, w 2, w 3] := by
  rfl

private lemma discEmbed2_toLinearMap_apply (w : Fin 4 → ℝ) :
    discEmbed2.toLinearMap w = ![w 0, w 1, w 0, w 2, w 3] := by
  rfl

private def discEquiv1LM : ((Fin 4 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun p := ![p.1 0, p.1 1, p.1 2, p.1 3, p.1 0 + p.2]
  invFun v := (![v 0, v 1, v 2, v 3], v 4 - v 0)
  map_add' p q := by
    ext i
    fin_cases i <;> simp [Pi.add_apply]; ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply]; ring
  left_inv p := Prod.ext (funext fun i ↦ by fin_cases i <;> simp) (by simp)
  right_inv v := by
    ext i
    fin_cases i <;> simp

private def discEquiv1 : ((Fin 4 → ℝ) × ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  discEquiv1LM.toContinuousLinearEquiv

private lemma discEquiv1_apply_zero (w : Fin 4 → ℝ) :
    discEquiv1 (w, 0) = discEmbed1 w := by
  ext i
  fin_cases i <;> simp [discEquiv1, discEquiv1LM, discEmbed1_apply]

private def discEquiv2LM : ((Fin 4 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun p := ![p.1 0, p.1 1, p.1 0 + p.2, p.1 2, p.1 3]
  invFun v := (![v 0, v 1, v 3, v 4], v 2 - v 0)
  map_add' p q := by
    ext i
    fin_cases i <;> simp [Pi.add_apply]; ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply]; ring
  left_inv p := Prod.ext (funext fun i ↦ by fin_cases i <;> simp) (by simp)
  right_inv v := by
    ext i
    fin_cases i <;> simp

private def discEquiv2 : ((Fin 4 → ℝ) × ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  discEquiv2LM.toContinuousLinearEquiv

private lemma discEquiv2_apply_zero (w : Fin 4 → ℝ) :
    discEquiv2 (w, 0) = discEmbed2 w := by
  ext i
  fin_cases i <;> simp [discEquiv2, discEquiv2LM, discEmbed2_apply]

private def discImmersion : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) → (Fin 5 → ℝ)
  | Sum.inl u => discEmbed1 u
  | Sum.inr u => discEmbed2 u

private lemma discImmersion_eq_sum_elim :
    discImmersion = Sum.elim discEmbed1 discEmbed2 := by
  ext x
  cases x <;> rfl

private lemma discImmersion_continuous : Continuous discImmersion := by
  rw [discImmersion_eq_sum_elim]
  exact Continuous.sumElim discEmbed1.continuous discEmbed2.continuous

private lemma discImmersion_isImmersion :
    _root_.Manifold.IsImmersion 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞ discImmersion := by
  refine (IsImmersionOfComplement.isImmersion (F := ℝ) fun x ↦ ?_)
  cases x with
  | inl u =>
    refine IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      discImmersion_continuous.continuousAt discEquiv1 fun y _ ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).symm y) =
        Sum.inl y := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inl]
    rw [h1]
    simp [extChartAt, discImmersion, discEquiv1_apply_zero]
  | inr u =>
    refine IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      discImmersion_continuous.continuousAt discEquiv2 fun y _ ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).symm y) =
        Sum.inr y := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inr]
    rw [h1]
    simp [extChartAt, discImmersion, discEquiv2_apply_zero]

private lemma discImmersion_mfderiv_inl (u : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) discImmersion
        (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) =
      (discEmbed1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (discImmersion (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) := by
  let x₀ : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) := Sum.inl u
  have hev : discImmersion =ᶠ[𝓝 x₀]
      (discEmbed1 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) := by
    filter_upwards [IsOpenEmbedding.inl.isOpen_range.mem_nhds ⟨u, rfl⟩] with z hz
    obtain ⟨v, rfl⟩ := hz
    simp [x₀, extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply,
      discImmersion]
  have hcast :
      (tangentSpaceCast 𝓘(ℝ, Fin 5 → ℝ)
        ((discEmbed1 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) x₀) (discImmersion x₀) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) ((discEmbed1 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) x₀) →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (discImmersion x₀)) =
      ContinuousLinearMap.id ℝ (Fin 5 → ℝ) := by
    ext v
    rfl
  ext v
  rw [hev.mfderiv_eq, hcast,
    mfderiv_comp x₀ discEmbed1.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin 4 → ℝ)) (x := x₀)
        (by simp [x₀, ChartedSpace.sum_chartAt_inl])),
    mfderiv_extChartAt_self]
  simp only [mfderiv_eq_fderiv, discEmbed1.fderiv]
  exact rfl

private lemma discImmersion_mfderiv_inr (u : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) discImmersion
        (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) =
      (discEmbed2 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (discImmersion (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) := by
  let x₀ : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) := Sum.inr u
  have hev : discImmersion =ᶠ[𝓝 x₀]
      (discEmbed2 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) := by
    filter_upwards [IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨u, rfl⟩] with z hz
    obtain ⟨v, rfl⟩ := hz
    simp [x₀, extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply,
      discImmersion]
  have hcast :
      (tangentSpaceCast 𝓘(ℝ, Fin 5 → ℝ)
        ((discEmbed2 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) x₀) (discImmersion x₀) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) ((discEmbed2 ∘ extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀) x₀) →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (discImmersion x₀)) =
      ContinuousLinearMap.id ℝ (Fin 5 → ℝ) := by
    ext v
    rfl
  ext v
  rw [hev.mfderiv_eq, hcast,
    mfderiv_comp x₀ discEmbed2.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin 4 → ℝ)) (x := x₀)
        (by simp [x₀, ChartedSpace.sum_chartAt_inr])),
    mfderiv_extChartAt_self]
  simp only [mfderiv_eq_fderiv, discEmbed2.fderiv]
  exact rfl

private def discScreenSubspace : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ {![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]}

private def discFrame : Fin 3 → Π x : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ), TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x
  | 0 => fun _ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ)
  | 1 => fun _ ↦ (![0, 0, 0, 1] : Fin 4 → ℝ)
  | 2 => fun _ ↦ (![0, 1, 0, 0] : Fin 4 → ℝ)

private lemma discFrame_apply (x : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) :
    (discFrame · x) = ![((![0, 0, 1, 0] : Fin 4 → ℝ) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      (![0, 0, 0, 1] : Fin 4 → ℝ), (![0, 1, 0, 0] : Fin 4 → ℝ)] := by
  funext i
  fin_cases i <;> rfl

private lemma discScreen_isContMDiffDistribution :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, Fin 4 → ℝ) ∞ 3
      (fun _ : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) ↦ discScreenSubspace) := by
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := 𝓘(ℝ, Fin 4 → ℝ))
    (M := (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))
  rw [TauCeti.isContMDiffDistribution_iff
    (D := fun x : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) ↦
      (discScreenSubspace : Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)))]
  intro x
  let e := trivializationAt (Fin 4 → ℝ)
    (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) → Type _) x
  refine ⟨e.baseSet, e.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x,
    discFrame, ⟨?_, ?_, ?_⟩⟩
  · intro i
    have hconst : ∀ c : Fin 4 → ℝ,
        ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
          (fun z : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) ↦
            TotalSpace.mk' (Fin 4 → ℝ) (E := TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) z
              (c : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z)) e.baseSet := by
      intro c
      refine (e.contMDiffOn_section_baseSet_iff (E := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        (s := fun z : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) ↦
          (c : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z))).mpr ?_
      refine (contMDiffOn_const (c := c)).congr fun z hz ↦ ?_
      dsimp only [e] at hz ⊢
      rw [TangentBundle.trivializationAt_apply]
      cases x with
      | inl u =>
        have hz' : z ∈ Set.range (Sum.inl : (Fin 4 → ℝ) → (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) := by
          simpa [ChartedSpace.sum_chartAt_inl] using hz
        obtain ⟨v, rfl⟩ := hz'
        have hid : ((chartAt (Fin 4 → ℝ) (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).extend
              𝓘(ℝ, Fin 4 → ℝ) ∘
            ((chartAt (Fin 4 → ℝ) (Sum.inl v : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).extend
              𝓘(ℝ, Fin 4 → ℝ)).symm) = id := by
          ext w
          simp [ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]
        rw [hid, fderivWithin_id (by simp)]
        rfl
      | inr u =>
        have hz' : z ∈ Set.range (Sum.inr : (Fin 4 → ℝ) → (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) := by
          simpa [ChartedSpace.sum_chartAt_inr] using hz
        obtain ⟨v, rfl⟩ := hz'
        have hid : ((chartAt (Fin 4 → ℝ) (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).extend
              𝓘(ℝ, Fin 4 → ℝ) ∘
            ((chartAt (Fin 4 → ℝ) (Sum.inr v : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ))).extend
              𝓘(ℝ, Fin 4 → ℝ)).symm) = id := by
          ext w
          simp [ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]
        rw [hid, fderivWithin_id (by simp)]
        rfl
    fin_cases i
    · exact hconst ![0, 0, 1, 0]
    · exact hconst ![0, 0, 0, 1]
    · exact hconst ![0, 1, 0, 0]
  · intro y _
    rw [discFrame_apply]
    change LinearIndependent ℝ ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![0, 1, 0, 0]]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : Fin 4 → ℝ ↦ v 2) hg
    have h1 := congrArg (fun v : Fin 4 → ℝ ↦ v 3) hg
    have h2 := congrArg (fun v : Fin 4 → ℝ ↦ v 1) hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Pi.smul_apply, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, Matrix.tail_cons] at h0 h1 h2
    intro i
    fin_cases i <;> dsimp <;> linarith
  · intro y _
    rw [discFrame_apply]
    change Submodule.span ℝ
        (Set.range ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![0, 1, 0, 0]]) =
      discScreenSubspace
    have hset : Set.range ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![0, 1, 0, 0]] =
        {![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    rfl

private lemma mem_discScreenSubspace_iff (w : Fin 4 → ℝ) :
    w ∈ discScreenSubspace ↔ w 0 = 0 := by
  constructor
  · intro hw
    refine Submodule.span_induction (p := fun z _ ↦ z 0 = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hw
    rintro z (rfl | rfl | rfl) <;> simp
  · intro hw0
    have heq : w = w 2 • ![0, 0, 1, 0] + w 3 • ![0, 0, 0, 1] + w 1 • ![0, 1, 0, 0] := by
      ext i
      fin_cases i <;> simp [hw0]
    rw [heq]
    exact add_mem
      (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma discEmbed1_normal_le_tangent (y : Fin 5 → ℝ) :
    ((flatPseudoAlmostContact 1 1).metric y).toBilinForm.orthogonal
        (LinearMap.range discEmbed1.toLinearMap) ≤
      LinearMap.range discEmbed1.toLinearMap := by
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv
  have hvξ : (flatPseudoAlmostContact 1 1).metric y
      ((discEmbed1 ![1, 0, 0, 0] : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) v = 0 :=
    hv (discEmbed1 ![1, 0, 0, 0]) ⟨![1, 0, 0, 0], rfl⟩
  have hvξ' := (flatPseudoAlmostContact_one_one_metric_apply y _ _).symm.trans hvξ
  simp only [discEmbed1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hvξ'
  have hv4 : (v : Fin 5 → ℝ) 4 = (v : Fin 5 → ℝ) 0 := by linarith
  refine ⟨![(v : Fin 5 → ℝ) 0, (v : Fin 5 → ℝ) 1, (v : Fin 5 → ℝ) 2, (v : Fin 5 → ℝ) 3], ?_⟩
  ext i
  fin_cases i <;> simp [discEmbed1_apply, hv4]

private lemma discEmbed2_normal_le_tangent (y : Fin 5 → ℝ) :
    ((flatPseudoAlmostContact 1 1).metric y).toBilinForm.orthogonal
        (LinearMap.range discEmbed2.toLinearMap) ≤
      LinearMap.range discEmbed2.toLinearMap := by
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv
  have hvξ : (flatPseudoAlmostContact 1 1).metric y
      ((discEmbed2 ![1, 0, 0, 0] : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) v = 0 :=
    hv (discEmbed2 ![1, 0, 0, 0]) ⟨![1, 0, 0, 0], rfl⟩
  have hvξ' := (flatPseudoAlmostContact_one_one_metric_apply y _ _).symm.trans hvξ
  simp only [discEmbed2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hvξ'
  have hv2 : (v : Fin 5 → ℝ) 2 = (v : Fin 5 → ℝ) 0 := by linarith
  refine ⟨![(v : Fin 5 → ℝ) 0, (v : Fin 5 → ℝ) 1, (v : Fin 5 → ℝ) 3, (v : Fin 5 → ℝ) 4], ?_⟩
  ext i
  fin_cases i <;> simp [discEmbed2_apply, hv2]

private lemma discEmbed1_isCompl_screen_radical (y : Fin 5 → ℝ) :
    IsCompl discScreenSubspace
      (LinearMap.ker (((flatPseudoAlmostContact 1 1).metric y).toBilinForm.comp
        discEmbed1.toLinearMap discEmbed1.toLinearMap)) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hwS hwR
    rw [mem_discScreenSubspace_iff] at hwS
    have h1 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed1.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed1.toLinearMap ![0, 1, 0, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 1, 0, 0])
    have h2 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed1.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed1.toLinearMap ![0, 0, 1, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 0, 1, 0])
    have h3 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed1.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed1.toLinearMap ![0, 0, 0, 1] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 0, 0, 1])
    simp only [discEmbed1_toLinearMap_apply, LinearMap.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    ext i
    fin_cases i <;> simp [hwS] <;> linarith
  · rw [eq_top_iff]
    intro w _
    let s : Fin 4 → ℝ := ![0, w 1, w 2, w 3]
    let r : Fin 4 → ℝ := ![w 0, 0, 0, 0]
    have hs : s ∈ discScreenSubspace := (mem_discScreenSubspace_iff s).mpr rfl
    have hr : r ∈ LinearMap.ker (((flatPseudoAlmostContact 1 1).metric y).toBilinForm.comp
        discEmbed1.toLinearMap discEmbed1.toLinearMap) := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun z ↦ ?_
      change (flatPseudoAlmostContact 1 1).metric y
        (discEmbed1.toLinearMap r) (discEmbed1.toLinearMap z) = 0
      refine (flatPseudoAlmostContact_one_one_metric_apply y _ _).trans ?_
      simp only [discEmbed1_toLinearMap_apply, r, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hsr : w = s + r := by
      ext i
      fin_cases i <;> simp [s, r]
    rw [hsr]
    exact Submodule.add_mem_sup hs hr

private lemma discEmbed2_isCompl_screen_radical (y : Fin 5 → ℝ) :
    IsCompl discScreenSubspace
      (LinearMap.ker (((flatPseudoAlmostContact 1 1).metric y).toBilinForm.comp
        discEmbed2.toLinearMap discEmbed2.toLinearMap)) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hwS hwR
    rw [mem_discScreenSubspace_iff] at hwS
    have h1 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed2.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed2.toLinearMap ![0, 1, 0, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 1, 0, 0])
    have h2 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed2.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed2.toLinearMap ![0, 0, 1, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 0, 1, 0])
    have h3 := (flatPseudoAlmostContact_one_one_metric_apply y
      ((discEmbed2.toLinearMap w : Fin 5 → ℝ) : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)
      ((discEmbed2.toLinearMap ![0, 0, 0, 1] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)).symm.trans
      (LinearMap.congr_fun hwR ![0, 0, 0, 1])
    simp only [discEmbed2_toLinearMap_apply, LinearMap.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    ext i
    fin_cases i <;> simp [hwS] <;> linarith
  · rw [eq_top_iff]
    intro w _
    let s : Fin 4 → ℝ := ![0, w 1, w 2, w 3]
    let r : Fin 4 → ℝ := ![w 0, 0, 0, 0]
    have hs : s ∈ discScreenSubspace := (mem_discScreenSubspace_iff s).mpr rfl
    have hr : r ∈ LinearMap.ker (((flatPseudoAlmostContact 1 1).metric y).toBilinForm.comp
        discEmbed2.toLinearMap discEmbed2.toLinearMap) := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun z ↦ ?_
      change (flatPseudoAlmostContact 1 1).metric y
        (discEmbed2.toLinearMap r) (discEmbed2.toLinearMap z) = 0
      refine (flatPseudoAlmostContact_one_one_metric_apply y _ _).trans ?_
      simp only [discEmbed2_toLinearMap_apply, r, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hsr : w = s + r := by
      ext i
      fin_cases i <;> simp [s, r]
    rw [hsr]
    exact Submodule.add_mem_sup hs hr

/-! ### 2. Disconnected Lightlike Hypersurface Witness and Counterexample Theorems -/

/-- Explicit smooth disconnected lightlike hypersurface immersion
`(Fin 4 → ℝ) ⊕ (Fin 4 → ℝ) → (Fin 5 → ℝ)` into `flatPseudoAlmostContact 1 1`:
on the left component `Sum.inl u`, the tangent image is `(e₀ + e₄)^⊥` (ascreen, with
`D' = span {e₂, e₃}`); on the right component `Sum.inr u`, the tangent image is `(e₀ + e₂)^⊥`
(tangential, with `D' = span {e₄} = ℝ ∙ ζ`). -/
def disconnectedPhiInvariantHypersurface5D :
    LightlikeHypersurface 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
      (flatPseudoAlmostContact 1 1).metric ((Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) where
  immersion := discImmersion
  isImmersion := discImmersion_isImmersion
  codim_one := by simp
  normal_le_tangent x := by
    cases x with
    | inl u =>
      rw [discImmersion_mfderiv_inl]
      exact discEmbed1_normal_le_tangent _
    | inr u =>
      rw [discImmersion_mfderiv_inr]
      exact discEmbed2_normal_le_tangent _
  screen _ := discScreenSubspace
  isContMDiffDistribution_screen := by
    have hfin : Module.finrank ℝ (Fin 4 → ℝ) - 1 = 3 := by simp
    rw [hfin]
    exact discScreen_isContMDiffDistribution
  isCompl_screen_radical x := by
    cases x with
    | inl u =>
      rw [discImmersion_mfderiv_inl]
      exact discEmbed1_isCompl_screen_radical _
    | inr u =>
      rw [discImmersion_mfderiv_inr]
      exact discEmbed2_isCompl_screen_radical _

private lemma disc_mfderiv_inl (u : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        disconnectedPhiInvariantHypersurface5D.immersion
        (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) =
      (discEmbed1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) :=
  discImmersion_mfderiv_inl u

private lemma disc_mfderiv_inr (u : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        disconnectedPhiInvariantHypersurface5D.immersion
        (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) =
      (discEmbed2 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) :=
  discImmersion_mfderiv_inr u

private lemma disc_inl_normalSubspace (u : Fin 4 → ℝ) :
    (disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inl u) :
        Submodule ℝ (Fin 5 → ℝ)) =
      ℝ ∙ (![1, 0, 0, 0, 1] : Fin 5 → ℝ) := by
  let ξ₁ : Fin 5 → ℝ := ![1, 0, 0, 0, 1]
  have hξ₁_mem : (ξ₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) ∈
      disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inl u) := by
    rw [disconnectedPhiInvariantHypersurface5D.normalSubspace_def,
      disconnectedPhiInvariantHypersurface5D.tangentSubspace_def, disc_mfderiv_inl]
    rintro _ ⟨w, rfl⟩
    let w' : Fin 4 → ℝ := w
    change (flatPseudoAlmostContact 1 1).metric
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))
      (discEmbed1 w') ξ₁ = 0
    refine (flatPseudoAlmostContact_one_one_metric_apply
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) _ _).trans ?_
    simp only [discEmbed1_apply, ξ₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hξ₁_mem)
  intro v hv
  rw [disconnectedPhiInvariantHypersurface5D.normalSubspace_def,
    disconnectedPhiInvariantHypersurface5D.tangentSubspace_def, disc_mfderiv_inl] at hv
  have hv_tan : v ∈ LinearMap.range
      (discEmbed1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))).toLinearMap :=
    discEmbed1_normal_le_tangent _ hv
  obtain ⟨w, rfl⟩ := hv_tan
  have hv_orth : ∀ n ∈ LinearMap.range
      (discEmbed1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))).toLinearMap,
      ((flatPseudoAlmostContact 1 1).metric
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))).toBilinForm n
        ((discEmbed1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
            (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion
              (Sum.inl u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) w) = 0 := hv
  have h1 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 1, 0, 0], rfl⟩)
  have h2 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 0, 1, 0], rfl⟩)
  have h3 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 0, 0, 1], rfl⟩)
  simp only [discEmbed1_toLinearMap_apply, discEmbed1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
  refine (Submodule.mem_span_singleton (R := ℝ) (M := Fin 5 → ℝ)).mpr ⟨(w : Fin 4 → ℝ) 0, ?_⟩
  ext i
  fin_cases i <;> simp [discEmbed1_toLinearMap_apply] <;> linarith

private lemma disc_inr_normalSubspace (u : Fin 4 → ℝ) :
    (disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inr u) :
        Submodule ℝ (Fin 5 → ℝ)) =
      ℝ ∙ (![1, 0, 1, 0, 0] : Fin 5 → ℝ) := by
  let ξ₂ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
  have hξ₂_mem : (ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) ∈
      disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inr u) := by
    rw [disconnectedPhiInvariantHypersurface5D.normalSubspace_def,
      disconnectedPhiInvariantHypersurface5D.tangentSubspace_def, disc_mfderiv_inr]
    rintro _ ⟨w, rfl⟩
    let w' : Fin 4 → ℝ := w
    change (flatPseudoAlmostContact 1 1).metric
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))
      (discEmbed2 w') ξ₂ = 0
    refine (flatPseudoAlmostContact_one_one_metric_apply
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) _ _).trans ?_
    simp only [discEmbed2_apply, ξ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hξ₂_mem)
  intro v hv
  rw [disconnectedPhiInvariantHypersurface5D.normalSubspace_def,
    disconnectedPhiInvariantHypersurface5D.tangentSubspace_def, disc_mfderiv_inr] at hv
  have hv_tan : v ∈ LinearMap.range
      (discEmbed2 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))).toLinearMap :=
    discEmbed2_normal_le_tangent _ hv
  obtain ⟨w, rfl⟩ := hv_tan
  have hv_orth : ∀ n ∈ LinearMap.range
      (discEmbed2 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
          (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion
            (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))).toLinearMap,
      ((flatPseudoAlmostContact 1 1).metric
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))).toBilinForm n
        ((discEmbed2 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
            (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion
              (Sum.inr u : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)))) w) = 0 := hv
  have h1 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 1, 0, 0], rfl⟩)
  have h2 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 0, 1, 0], rfl⟩)
  have h3 := (flatPseudoAlmostContact_one_one_metric_apply
    (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) _ _).symm.trans
    (hv_orth _ ⟨![0, 0, 0, 1], rfl⟩)
  simp only [discEmbed2_toLinearMap_apply, discEmbed2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
  refine (Submodule.mem_span_singleton (R := ℝ) (M := Fin 5 → ℝ)).mpr ⟨(w : Fin 4 → ℝ) 0, ?_⟩
  ext i
  fin_cases i <;> simp [discEmbed2_toLinearMap_apply] <;> linarith

private lemma disc_inl_transversalVec (u : Fin 4 → ℝ) :
    disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inl u)
        ((![1, 0, 0, 0, 1] : Fin 5 → ℝ) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) =
      ((![-1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) := by
  let ξ₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) :=
    ((![1, 0, 0, 0, 1] : Fin 5 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))
  let N₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) :=
    ((![-1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))
  change disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inl u) ξ₁ = N₁
  symm
  rw [disconnectedPhiInvariantHypersurface5D.transversalVec_def]
  refine (disconnectedPhiInvariantHypersurface5D.isScreenSubspace
    (Sum.inl u)).eq_lightlikeTransversalVec_of_spec (ξ := ξ₁) (N' := N₁) ?_ ?_ ?_ ?_ ?_
  · have hmem : ξ₁ ∈ disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inl u) := by
      rw [disc_inl_normalSubspace]
      change (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ∈ (ℝ ∙ (![1, 0, 0, 0, 1] : Fin 5 → ℝ))
      exact Submodule.mem_span_singleton_self _
    rwa [disconnectedPhiInvariantHypersurface5D.normalSubspace_def] at hmem
  · intro h0
    let toVec : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) → Fin 5 → ℝ := fun v ↦ v
    have h := congrFun (congrArg toVec h0) 0
    change (1 : ℝ) = (0 : Fin 5 → ℝ) 0 at h
    simp at h
  · exact (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans (by norm_num [ξ₁, N₁])
  · exact (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans (by norm_num [N₁])
  · intro z hz
    rw [disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace_def,
      disc_mfderiv_inl] at hz
    obtain ⟨w, hwS, rfl⟩ := Submodule.mem_map.mp hz
    let w' : Fin 4 → ℝ := w
    have hw0 : w' 0 = 0 := (mem_discScreenSubspace_iff w').mp hwS
    change (flatPseudoAlmostContact 1 1).metric
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) N₁ (discEmbed1 w') = 0
    refine (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans ?_
    simp only [discEmbed1_apply, N₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hw0]
    ring

private lemma disc_inr_transversalVec (u : Fin 4 → ℝ) :
    disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inr u)
        ((![1, 0, 1, 0, 0] : Fin 5 → ℝ) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) =
      ((![-1 / 2, 0, 1 / 2, 0, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) := by
  let ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) :=
    ((![1, 0, 1, 0, 0] : Fin 5 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))
  let N₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) :=
    ((![-1 / 2, 0, 1 / 2, 0, 0] : Fin 5 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))
  change disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inr u) ξ₂ = N₂
  symm
  rw [disconnectedPhiInvariantHypersurface5D.transversalVec_def]
  refine (disconnectedPhiInvariantHypersurface5D.isScreenSubspace
    (Sum.inr u)).eq_lightlikeTransversalVec_of_spec (ξ := ξ₂) (N' := N₂) ?_ ?_ ?_ ?_ ?_
  · have hmem : ξ₂ ∈ disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inr u) := by
      rw [disc_inr_normalSubspace]
      change (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ∈ (ℝ ∙ (![1, 0, 1, 0, 0] : Fin 5 → ℝ))
      exact Submodule.mem_span_singleton_self _
    rwa [disconnectedPhiInvariantHypersurface5D.normalSubspace_def] at hmem
  · intro h0
    let toVec : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) → Fin 5 → ℝ := fun v ↦ v
    have h := congrFun (congrArg toVec h0) 0
    change (1 : ℝ) = (0 : Fin 5 → ℝ) 0 at h
    simp at h
  · exact (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans (by norm_num [ξ₂, N₂])
  · exact (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans (by norm_num [N₂])
  · intro z hz
    rw [disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace_def,
      disc_mfderiv_inr] at hz
    obtain ⟨w, hwS, rfl⟩ := Submodule.mem_map.mp hz
    let w' : Fin 4 → ℝ := w
    have hw0 : w' 0 = 0 := (mem_discScreenSubspace_iff w').mp hwS
    change (flatPseudoAlmostContact 1 1).metric
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) N₂ (discEmbed2 w') = 0
    refine (flatPseudoAlmostContact_one_one_metric_apply _ _ _).trans ?_
    simp only [discEmbed2_apply, N₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hw0]
    ring

/-- The screen distribution of `disconnectedPhiInvariantHypersurface5D` is `φ`-adapted at every
point of `(Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)`. -/
theorem isScreenPhiAdapted_disconnectedPhiInvariantHypersurface5D :
    IsScreenPhiAdapted (flatPseudoAlmostContact 1 1) disconnectedPhiInvariantHypersurface5D := by
  rw [isScreenPhiAdapted_def]
  intro x
  cases x with
  | inl u =>
    rintro _ ⟨v, hv, rfl⟩
    rw [disc_inl_normalSubspace] at hv
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_singleton (R := ℝ) (M := Fin 5 → ℝ)).mp hv
    have hmap := ((flatPseudoAlmostContact 1 1).φ
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))).map_smul c
      ((![1, 0, 0, 0, 1] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))
    have hφv : ((flatPseudoAlmostContact 1 1).φ
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) v) =
        c • ((flatPseudoAlmostContact 1 1).φ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))
          ((![1, 0, 0, 0, 1] : Fin 5 → ℝ) :
            TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
              (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))) := by
      rw [← hmap]
      exact congrArg (fun z : Fin 5 → ℝ ↦
        (flatPseudoAlmostContact 1 1).φ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))
          (z : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))) hc.symm
    rw [hφv]
    refine (disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace (Sum.inl u)).smul_mem c ?_
    rw [disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace_def, disc_mfderiv_inl]
    refine ⟨![0, 1, 0, 0], (mem_discScreenSubspace_iff _).mpr rfl, ?_⟩
    funext i
    change discEmbed1 ![0, 1, 0, 0] i =
      (((flatPseudoAlmostContact 1 1).φ
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))
        ((![1, 0, 0, 0, 1] : Fin 5 → ℝ) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)))) : Fin 5 → ℝ) i
    symm
    refine (flatPseudoAlmostContact_φ_apply 1 1 _ _ i).trans ?_
    fin_cases i <;> simp [discEmbed1_apply]
  | inr u =>
    rintro _ ⟨v, hv, rfl⟩
    rw [disc_inr_normalSubspace] at hv
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_singleton (R := ℝ) (M := Fin 5 → ℝ)).mp hv
    have hmap := ((flatPseudoAlmostContact 1 1).φ
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))).map_smul c
      ((![1, 0, 1, 0, 0] : Fin 5 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))
    have hφv : ((flatPseudoAlmostContact 1 1).φ
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) v) =
        c • ((flatPseudoAlmostContact 1 1).φ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))
          ((![1, 0, 1, 0, 0] : Fin 5 → ℝ) :
            TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
              (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))) := by
      rw [← hmap]
      exact congrArg (fun z : Fin 5 → ℝ ↦
        (flatPseudoAlmostContact 1 1).φ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))
          (z : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))) hc.symm
    rw [hφv]
    refine (disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace (Sum.inr u)).smul_mem c ?_
    rw [disconnectedPhiInvariantHypersurface5D.ambientScreenSubspace_def, disc_mfderiv_inr]
    refine ⟨![0, 1, 1, 0], (mem_discScreenSubspace_iff _).mpr rfl, ?_⟩
    funext i
    change discEmbed2 ![0, 1, 1, 0] i =
      (((flatPseudoAlmostContact 1 1).φ
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))
        ((![1, 0, 1, 0, 0] : Fin 5 → ℝ) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
            (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)))) : Fin 5 → ℝ) i
    symm
    refine (flatPseudoAlmostContact_φ_apply 1 1 _ _ i).trans ?_
    fin_cases i <;> simp [discEmbed2_apply]

/-- On `disconnectedPhiInvariantHypersurface5D`, `D'` is `φ`-invariant at every point: on the
left component `W' = 0`, while on the right component `a = b = 0`. -/
theorem dPrimeSubspace_φ_invariant_disconnectedPhiInvariantHypersurface5D
    (x : (Fin 4 → ℝ) ⊕ (Fin 4 → ℝ)) :
    (dPrimeSubspace (flatPseudoAlmostContact 1 1) disconnectedPhiInvariantHypersurface5D x).map
        ((flatPseudoAlmostContact 1 1).φ
          (disconnectedPhiInvariantHypersurface5D.immersion x)) ≤
      dPrimeSubspace (flatPseudoAlmostContact 1 1) disconnectedPhiInvariantHypersurface5D x := by
  rw [dPrimeSubspace_φ_invariant_iff
    isScreenPhiAdapted_disconnectedPhiInvariantHypersurface5D x]
  cases x with
  | inl u =>
    right
    let ξ₁ : Fin 5 → ℝ := ![1, 0, 0, 0, 1]
    have hξ₁_mem : (ξ₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) ∈
        disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inl u) := by
      rw [disc_inl_normalSubspace]
      exact Submodule.mem_span_singleton_self ξ₁
    have hξ₁_ne : (ξ₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) ≠ 0 := by
      intro h0
      have h := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) ↦ (v : Fin 5 → ℝ) 0) h0
      norm_num [ξ₁] at h
    have ha : (flatPseudoAlmostContact 1 1).η
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))
        (disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inl u) ξ₁) = 1 / 2 := by
      rw [disc_inl_transversalVec]
      refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
      simp only [Fin.last]
      norm_num
    have hb : (flatPseudoAlmostContact 1 1).η
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) ξ₁ = 1 := by
      refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
      simp only [Fin.last]
      norm_num [ξ₁]
    have hdecomp := reeb_eq_reebScreenVec_add_smul (flatPseudoAlmostContact 1 1)
      disconnectedPhiInvariantHypersurface5D (Sum.inl u) hξ₁_mem hξ₁_ne
    rw [ha, hb, disc_inl_transversalVec] at hdecomp
    let toVec : TangentSpace 𝓘(ℝ, Fin (2 * 1 + 2 * 1 + 1) → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u)) → Fin 5 → ℝ := fun v ↦ v
    obtain ⟨wVec, hwVec⟩ : ∃ wVec : Fin 5 → ℝ,
        wVec = toVec (reebScreenVec (flatPseudoAlmostContact 1 1)
          disconnectedPhiInvariantHypersurface5D (Sum.inl u)) := ⟨_, rfl⟩
    have hdecomp_vec :
        toVec ((flatPseudoAlmostContact 1 1).ξ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) =
        wVec + ((1 / 2 : ℝ) • ξ₁ + (1 : ℝ) • (![-1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ)) := by
      rw [hwVec]
      exact (congrArg toVec hdecomp).trans (add_assoc _ _ _)
    funext i
    have hi := congrFun hdecomp_vec i
    have hξi := congrFun (flatPseudoAlmostContact_ξ 1 1
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl u))) i
    change toVec (reebScreenVec (flatPseudoAlmostContact 1 1)
      disconnectedPhiInvariantHypersurface5D (Sum.inl u)) i = (0 : Fin 5 → ℝ) i
    rw [← hwVec]
    fin_cases i <;>
      simp [toVec, ξ₁, Fin.last, Pi.add_apply, smul_eq_mul] at hi hξi ⊢ <;>
      linarith
  | inr u =>
    left
    let ξ₂ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
    have hξ₂_mem : (ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) ∈
        disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inr u) := by
      rw [disc_inr_normalSubspace]
      exact Submodule.mem_span_singleton_self ξ₂
    have hξ₂_ne : (ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) ≠ 0 := by
      intro h0
      have h := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) ↦ (v : Fin 5 → ℝ) 0) h0
      norm_num [ξ₂] at h
    refine ⟨?_, ?_⟩
    · rw [reebNormalVec_eq_smul (flatPseudoAlmostContact 1 1)
        disconnectedPhiInvariantHypersurface5D (Sum.inr u) hξ₂_mem hξ₂_ne,
        disc_inr_transversalVec]
      have hηN : (flatPseudoAlmostContact 1 1).η
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))
          ((![-1 / 2, 0, 1 / 2, 0, 0] : Fin 5 → ℝ) :
            TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
              (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u))) = 0 := by
        refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
        simp only [Fin.last]
        norm_num
      rw [hηN]
      exact zero_smul ℝ _
    · rw [reebTransversalVec_eq_smul (flatPseudoAlmostContact 1 1)
        disconnectedPhiInvariantHypersurface5D (Sum.inr u) hξ₂_mem hξ₂_ne]
      have hηξ : (flatPseudoAlmostContact 1 1).η
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr u)) ξ₂ = 0 := by
        refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
        simp only [Fin.last]
        norm_num [ξ₂]
      rw [hηξ]
      exact zero_smul ℝ _

/-- Without connectedness, `disconnectedPhiInvariantHypersurface5D` has a `φ`-adapted screen and
`φ`-invariant `D'` everywhere, yet is neither globally ascreen (fails at `Sum.inr 0`) nor globally
tangential (fails at `Sum.inl 0`). -/
theorem not_isAscreen_and_not_isTangential_disconnectedPhiInvariantHypersurface5D :
    ¬ IsAscreen (flatPseudoAlmostContact 1 1) disconnectedPhiInvariantHypersurface5D ∧
      ¬ IsTangential (flatPseudoAlmostContact 1 1) disconnectedPhiInvariantHypersurface5D := by
  refine ⟨fun hasc ↦ ?_, fun htan ↦ ?_⟩
  · have hW0 := (isAscreen_iff_reebScreenVec_eq_zero (flatPseudoAlmostContact 1 1)
      disconnectedPhiInvariantHypersurface5D).mp hasc (Sum.inr 0)
    let ξ₂ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
    have hξ₂_mem : (ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0))) ∈
        disconnectedPhiInvariantHypersurface5D.normalSubspace (Sum.inr 0) := by
      rw [disc_inr_normalSubspace]
      exact Submodule.mem_span_singleton_self ξ₂
    have hξ₂_ne : (ξ₂ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0))) ≠ 0 := by
      intro h0
      have h := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0)) ↦ (v : Fin 5 → ℝ) 0) h0
      norm_num [ξ₂] at h
    have ha : (flatPseudoAlmostContact 1 1).η
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0))
        (disconnectedPhiInvariantHypersurface5D.transversalVec (Sum.inr 0) ξ₂) = 0 := by
      rw [disc_inr_transversalVec]
      refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
      simp only [Fin.last]
      norm_num
    have hb : (flatPseudoAlmostContact 1 1).η
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0)) ξ₂ = 0 := by
      refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
      simp only [Fin.last]
      norm_num [ξ₂]
    have hdecomp := reeb_eq_reebScreenVec_add_smul (flatPseudoAlmostContact 1 1)
      disconnectedPhiInvariantHypersurface5D (Sum.inr 0) hξ₂_mem hξ₂_ne
    rw [hW0, ha, hb] at hdecomp
    simp only [zero_smul, add_zero] at hdecomp
    let toVec : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0)) → Fin 5 → ℝ := fun v ↦ v
    have h4 := congrFun (congrArg toVec hdecomp) 4
    have hξ4 := congrFun (flatPseudoAlmostContact_ξ 1 1
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0))) (Fin.last (2 * 1 + 2 * 1))
    change toVec ((flatPseudoAlmostContact 1 1).ξ
      (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inr 0))) 4 = 1 at hξ4
    rw [hξ4] at h4
    change (1 : ℝ) = ((0 : Fin 5 → ℝ) + (0 : ℝ) • ξ₂) 4 at h4
    simp at h4
  · rw [isTangential_def] at htan
    have hζ_mem := htan (Sum.inl 0)
    rw [disconnectedPhiInvariantHypersurface5D.tangentSubspace_def, disc_mfderiv_inl] at hζ_mem
    obtain ⟨w, hw⟩ := hζ_mem
    let w' : Fin 4 → ℝ := w
    have h0 : discEmbed1 w' 0 = 0 := by
      have h0' := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0)) ↦ (v : Fin 5 → ℝ) 0) hw
      have hξ0 := congrFun (flatPseudoAlmostContact_ξ 1 1
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0))) 0
      change discEmbed1 w' 0 =
        ((flatPseudoAlmostContact 1 1).ξ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0)) : Fin 5 → ℝ) 0 at h0'
      exact h0'.trans hξ0
    have h4 : discEmbed1 w' 4 = 1 := by
      have h4' := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0)) ↦ (v : Fin 5 → ℝ) 4) hw
      have hξ4 := congrFun (flatPseudoAlmostContact_ξ 1 1
        (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0))) (Fin.last (2 * 1 + 2 * 1))
      change discEmbed1 w' 4 =
        ((flatPseudoAlmostContact 1 1).ξ
          (disconnectedPhiInvariantHypersurface5D.immersion (Sum.inl 0)) : Fin 5 → ℝ)
          (Fin.last (2 * 1 + 2 * 1)) at h4'
      exact h4'.trans hξ4
    simp only [discEmbed1_apply, Matrix.cons_val_zero, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] at h0 h4
    linarith

end Papers.arxiv_2404_00037

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.PreabsoluteWidth
public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.Fourier.CircleRieszProjection
public import PaperLib.Analysis.Fourier.StechkinNikolskii

import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Periodic Multiplier Classes $\Lambda_\beta U_p$, Sobolev Classes $W_p^r$, and Convolution

Formalization of Section 1's periodic Fourier-analytic setup and approximation-width bridges from
Alexander Kushpel, *"Optimal linear approximation and isometric extensions"* (`arXiv:2402.05475v1`),
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Width invariance**: isometric and scaling invariance of `preabsoluteLinearWidth`,
   `Metric.kolmogorovWidth`, and `Metric.setGelfandWidth`.
2. **Circle $L_p(\mathbb{T}, dx)$ spaces, volume–Haar bridge, and Fourier partial sums**:
   `CircleLp`, `CircleHaarLp`, exact interval-integral norms `norm_circleLp_eq_intervalIntegral`,
   the canonical isometric equivalence `circleLpVolumeEquivHaar`, interval-integral representations
   of `AddCircle.realCosCoeff` and `AddCircle.realSinCoeff`, and `AddCircle.realFourierPartialSum`.
3. **Multiplier classes $\Lambda_\beta U_p$, Sobolev classes $W_p^r$, and convolution**:
   `IsShiftedMultiplierOf`, `multiplierClass`, `unshiftedMultiplierClass`, `sobolevClass`,
   `sobolevZeroBetaClass` (together with their normalized Haar counterparts), volume-vs-Haar width
   bridges, convexity/origin-symmetry, and the $L_1$-kernel convolution representation.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

/-! ### 1. Isometric and Scaling Invariance of Approximation Widths -/

section WidthInvariance

universe u v

private lemma rank_submoduleMap_le_nat {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (V : Submodule ℝ E) {n : ℕ} (hV : Module.rank ℝ V ≤ n) :
    Module.rank ℝ (V.map e.toLinearMap) ≤ n := by
  have heq := (e.submoduleMap V).lift_rank_eq
  have hle : Cardinal.lift.{u} (Module.rank ℝ (V.map e.toLinearMap)) ≤ (n : Cardinal) := by
    rw [← heq]; simpa using hV
  simpa using hle

/-- Kolmogorov $n$-width is invariant under linear isometric equivalences across universes. -/
theorem kolmogorovWidth_image_linearIsometryEquiv {X : Type u} {Y : Type v}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (A : Set X) (n : ℕ) :
    Metric.kolmogorovWidth ℝ (e '' A) n = Metric.kolmogorovWidth ℝ A n := by
  have himg_aux {E : Type u} {F : Type v}
      [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E ≃ₗᵢ[ℝ] F) (S : Set E) (V : Submodule ℝ E) :
      (BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ↔
        BddAbove ((fun y ↦ Metric.infDist y (V.map f.toLinearMap : Set F)) '' (f '' S))) ∧
      Metric.worstApproxError (f '' S) (V.map f.toLinearMap) = Metric.worstApproxError S V := by
    have hinf (x : E) :
        Metric.infDist (f x) (V.map f.toLinearMap : Set F) = Metric.infDist x (V : Set E) := by
      rcases (V : Set E).eq_empty_or_nonempty with hVe | hVne
      · have hWe : (V.map f.toLinearMap : Set F) = ∅ := by
          ext y; simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_empty_iff_false, iff_false]
          rintro ⟨z, hz, -⟩; have : z ∈ (V : Set E) := hz; rw [hVe] at this; exact this
        rw [hVe, hWe, Metric.infDist_empty, Metric.infDist_empty]
      · refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨v, hv, hxv⟩ := (Metric.infDist_lt_iff hVne).mp
            (lt_add_of_pos_right (Metric.infDist x (V : Set E)) hε)
          have hfv : f v ∈ (V.map f.toLinearMap : Set F) := ⟨v, hv, rfl⟩
          exact (Metric.infDist_le_dist_of_mem hfv).trans ((f.isometry.dist_eq x v).trans_lt hxv).le
        · have hWne : (V.map f.toLinearMap : Set F).Nonempty := by
            obtain ⟨v₀, hv₀⟩ := hVne; exact ⟨f v₀, v₀, hv₀, rfl⟩
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨w, ⟨v, hv, rfl⟩, hfw⟩ := (Metric.infDist_lt_iff hWne).mp
            (lt_add_of_pos_right (Metric.infDist (f x) (V.map f.toLinearMap : Set F)) hε)
          change dist (f x) (f v) < _ at hfw
          rw [f.isometry.dist_eq] at hfw
          exact (Metric.infDist_le_dist_of_mem hv).trans hfw.le
    have hset :
        ((fun y ↦ Metric.infDist y (V.map f.toLinearMap : Set F)) '' (f '' S)) =
          ((fun x ↦ Metric.infDist x (V : Set E)) '' S) := by
      ext r; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hinf x).symm⟩,
        by rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, hinf x⟩⟩
    exact ⟨by rw [hset], by rw [Metric.worstApproxError_def, Metric.worstApproxError_def, hset]⟩
  rw [Metric.kolmogorovWidth_def, Metric.kolmogorovWidth_def]
  congr 1; ext r; constructor
  · rintro ⟨W, hW, hbdd, rfl⟩
    let V : Submodule ℝ X := W.map e.symm.toLinearMap
    have hVW : V.map e.toLinearMap = W := by
      ext y; simp only [V, Submodule.mem_map]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have hV_rank : Module.rank ℝ V ≤ n := rank_submoduleMap_le_nat e.symm.toLinearEquiv W hW
    obtain ⟨hbdd_iff, herr⟩ := himg_aux e A V
    rw [hVW] at hbdd_iff herr
    exact ⟨V, hV_rank, hbdd_iff.mpr hbdd, herr.symm⟩
  · rintro ⟨V, hV, hbdd, rfl⟩
    let W : Submodule ℝ Y := V.map e.toLinearMap
    have hW_rank : Module.rank ℝ W ≤ n := rank_submoduleMap_le_nat e.toLinearEquiv V hV
    obtain ⟨hbdd_iff, herr⟩ := himg_aux e A V
    exact ⟨W, hW_rank, hbdd_iff.mp hbdd, herr⟩

private lemma gelfandWidth_map_aux {E : Type*} {F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E ≃ₗᵢ[ℝ] F) (S : Set E) (M : Submodule ℝ E) (hMc : IsClosed (M : Set E))
    {n : ℕ} (hM : Module.rank ℝ (E ⧸ M) ≤ n) :
    let N : Submodule ℝ F := M.map f.toLinearMap
    IsClosed (N : Set F) ∧ Module.rank ℝ (F ⧸ N) ≤ n ∧
      ((norm : F → ℝ) '' ((f '' S) ∩ (N : Set F))) =
        ((norm : E → ℝ) '' (S ∩ (M : Set E))) := by
  intro N
  have hN_mem (y : F) : y ∈ N ↔ f.symm y ∈ M := by
    simp only [N, Submodule.mem_map]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨f.symm y, hy, f.apply_symm_apply y⟩⟩
  have hN_pre : (N : Set F) = f.symm ⁻¹' (M : Set E) := by
    ext y; exact hN_mem y
  have hNc : IsClosed (N : Set F) := hN_pre ▸ hMc.preimage f.symm.continuous
  let eqv : (E ⧸ M) ≃ₗ[ℝ] (F ⧸ N) :=
    Submodule.Quotient.equiv M N f.toLinearEquiv (by ext y; simp [N])
  have hN_rank : Module.rank ℝ (F ⧸ N) ≤ n := by
    have hr := eqv.lift_rank_eq
    have hle : Cardinal.lift (Module.rank ℝ (F ⧸ N)) ≤ (n : Cardinal) := by
      rw [← hr]; simpa using hM
    simpa using hle
  have himg : ((norm : F → ℝ) '' ((f '' S) ∩ (N : Set F))) =
      ((norm : E → ℝ) '' (S ∩ (M : Set E))) := by
    ext r; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨⟨x, hxS, rfl⟩, hxN⟩, rfl⟩
      have hxM : x ∈ M := by simpa using (hN_mem (f x)).mp hxN
      exact ⟨x, ⟨hxS, hxM⟩, (f.norm_map x).symm⟩
    · rintro ⟨x, ⟨hxS, hxM⟩, rfl⟩
      exact ⟨f x, ⟨⟨x, hxS, rfl⟩, ⟨x, hxM, rfl⟩⟩, f.norm_map x⟩
  exact ⟨hNc, hN_rank, himg⟩

/-- Gelfand $n$-width is invariant under linear isometric equivalences across universes. -/
theorem gelfandWidth_image_linearIsometryEquiv {X : Type u} {Y : Type v}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (A : Set X) (n : ℕ) :
    Metric.setGelfandWidth ℝ (e '' A) n = Metric.setGelfandWidth ℝ A n := by
  rw [Metric.setGelfandWidth_def, Metric.setGelfandWidth_def]
  congr 1; ext r; constructor
  · rintro ⟨N, hNc, hN, hbdd, rfl⟩
    obtain ⟨hMc, hM, himg⟩ := gelfandWidth_map_aux e.symm (e '' A) N hNc hN
    have hpre : e.symm '' (e '' A) = A := by ext x; simp
    rw [hpre] at himg
    exact ⟨N.map e.symm.toLinearMap, hMc, hM, himg ▸ hbdd, by rw [himg]⟩
  · rintro ⟨M, hMc, hM, hbdd, rfl⟩
    obtain ⟨hNc, hN, himg⟩ := gelfandWidth_map_aux e A M hMc hM
    exact ⟨M.map e.toLinearMap, hNc, hN, himg ▸ hbdd, by rw [himg]⟩

private noncomputable def dualLinearIsometryEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X where
  toFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv ψ := by ext y; simp
  right_inv φ := by ext x; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ψ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun x ↦ ?_
      change ‖ψ (e x)‖ ≤ ‖ψ‖ * ‖x‖
      simpa [e.norm_map] using ψ.le_opNorm (e x)
    · refine ψ.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      have h1 := (ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm y)
      simpa [e.apply_symm_apply, e.symm.norm_map] using h1

private noncomputable def dualBallBoundedEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) :
    NormedSpace.DualBallBoundedSpace ℝ X ≃ₗᵢ[ℝ] NormedSpace.DualBallBoundedSpace ℝ Y :=
  let eDual := dualLinearIsometryEquiv e
  let eBall : Metric.closedBall (0 : StrongDual ℝ Y) 1 ≃
      Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    { toFun := fun ψ ↦ ⟨eDual ψ.1, by
        rw [mem_closedBall_zero_iff, eDual.norm_map]; exact mem_closedBall_zero_iff.mp ψ.2⟩
      invFun := fun φ ↦ ⟨eDual.symm φ.1, by
        rw [mem_closedBall_zero_iff, eDual.symm.norm_map]; exact mem_closedBall_zero_iff.mp φ.2⟩
      left_inv := fun ψ ↦ Subtype.ext (eDual.left_inv ψ.1)
      right_inv := fun φ ↦ Subtype.ext (eDual.right_inv φ.1) }
  let mkY (f : NormedSpace.DualBallBoundedSpace ℝ X) :
      NormedSpace.DualBallBoundedSpace ℝ Y :=
    ⟨fun ψ ↦ f (eBall ψ), memℓp_infty ⟨‖f‖, by
      rintro _ ⟨ψ, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (eBall ψ)⟩⟩
  let mkX (g : NormedSpace.DualBallBoundedSpace ℝ Y) :
      NormedSpace.DualBallBoundedSpace ℝ X :=
    ⟨fun φ ↦ g (eBall.symm φ), memℓp_infty ⟨‖g‖, by
      rintro _ ⟨φ, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero g (eBall.symm φ)⟩⟩
  { toFun := mkY
    invFun := mkX
    left_inv := fun f ↦ by ext φ; exact congrArg f (eBall.right_inv φ)
    right_inv := fun g ↦ by ext ψ; exact congrArg g (eBall.left_inv ψ)
    map_add' := fun _ _ ↦ by ext _; rfl
    map_smul' := fun _ _ ↦ by ext _; rfl
    norm_map' := fun f ↦ by
      refine le_antisymm
        (lp.norm_le_of_forall_le (norm_nonneg f) fun ψ ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero f (eBall ψ))
        (lp.norm_le_of_forall_le (norm_nonneg _) fun φ ↦ ?_)
      have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (mkY f) (eBall.symm φ)
      have hev : (mkY f) (eBall.symm φ) = f φ := congrArg f (eBall.right_inv φ)
      rwa [hev] at h1 }

private lemma dualBallBoundedEquiv_universal {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (x : X) :
    dualBallBoundedEquiv e (NormedSpace.universalIsometricExtension ℝ X x) =
      NormedSpace.universalIsometricExtension ℝ Y (e x) := by
  ext ψ
  change (NormedSpace.universalIsometricExtension ℝ X x)
      ⟨dualLinearIsometryEquiv e ψ.1, _⟩ =
    (NormedSpace.universalIsometricExtension ℝ Y (e x)) ψ
  rw [NormedSpace.universalIsometricExtension_apply,
    NormedSpace.universalIsometricExtension_apply]
  rfl

/-- Preabsolute linear $n$-width is invariant under linear isometric equivalences across
universes. -/
theorem preabsoluteLinearWidth_image_linearIsometryEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (A : Set X) (n m : ℕ) :
    preabsoluteLinearWidth Y (e '' A) n m = preabsoluteLinearWidth X A n m := by
  let eHat := dualBallBoundedEquiv e
  have heq_c (c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X) :
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace (fun i ↦ eHat (c i)) ''
          (e '' A)) n =
        Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n := by
    let c' := fun i ↦ eHat (c i)
    have hsub_eq :
        Submodule.map eHat.toLinearMap (NormedSpace.dualBallSubspaceExtension c) =
          NormedSpace.dualBallSubspaceExtension c' := by
      rw [NormedSpace.dualBallSubspaceExtension_def, NormedSpace.dualBallSubspaceExtension_def,
        Submodule.map_sup, Submodule.map_span]
      congr 1
      · ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e x, (dualBallBoundedEquiv_universal e x).symm⟩
        · rintro ⟨y, rfl⟩
          refine ⟨NormedSpace.universalIsometricExtension ℝ X (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
          change dualBallBoundedEquiv e
              (NormedSpace.universalIsometricExtension ℝ X (e.symm y)) =
            NormedSpace.universalIsometricExtension ℝ Y y
          rw [dualBallBoundedEquiv_universal e (e.symm y), e.apply_symm_apply]
      · congr 1; ext z; simp [c', eHat]
    let eSub : NormedSpace.dualBallSubspaceExtension c ≃ₗᵢ[ℝ]
        NormedSpace.dualBallSubspaceExtension c' :=
      { toLinearEquiv :=
          (eHat.toLinearEquiv.submoduleMap (NormedSpace.dualBallSubspaceExtension c)).trans
            (LinearEquiv.ofEq _ _ hsub_eq)
        norm_map' := fun u ↦ eHat.norm_map u.1 }
    have himg :
        NormedSpace.universalIsometricExtensionSubspace c' '' (e '' A) =
          eSub '' (NormedSpace.universalIsometricExtensionSubspace c '' A) := by
      rw [← Set.image_comp, ← Set.image_comp]
      refine Set.image_congr fun x _ ↦ Subtype.ext ?_
      change (NormedSpace.universalIsometricExtensionSubspace c' (e x) :
          NormedSpace.DualBallBoundedSpace ℝ Y) =
        eHat (NormedSpace.universalIsometricExtensionSubspace c x :
          NormedSpace.DualBallBoundedSpace ℝ X)
      rw [NormedSpace.universalIsometricExtensionSubspace_coe,
        NormedSpace.universalIsometricExtensionSubspace_coe, dualBallBoundedEquiv_universal]
    rw [himg, Metric.linearWidth_image_linearIsometryEquiv]
  rw [preabsoluteLinearWidth_def, preabsoluteLinearWidth_def]
  congr 1; ext r; constructor
  · rintro ⟨c', rfl⟩
    let c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X := fun i ↦ eHat.symm (c' i)
    have hc' : c' = fun i ↦ eHat (c i) := funext fun i ↦ (eHat.apply_symm_apply (c' i)).symm
    refine ⟨c, ?_⟩
    rw [← heq_c c, ← hc']
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ eHat (c i), heq_c c⟩

/-- Scaling a bounded subset `A ⊆ X` by `a : ℝ` scales `preabsoluteLinearWidth X A n m` by
`|a|`. -/
theorem preabsoluteLinearWidth_smul {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) {A : Set X} (hA : Bornology.IsBounded A) (n m : ℕ) :
    preabsoluteLinearWidth X (a • A) n m = |a| * preabsoluteLinearWidth X A n m := by
  have heq (c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X) :
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' (a • A)) n =
        |a| * Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n := by
    let j := NormedSpace.universalIsometricExtensionSubspace c
    have himg : j '' (a • A) = a • (j '' A) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨j x, ⟨x, hx, rfl⟩, (map_smul j a x).symm⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨a • x, ⟨x, hx, rfl⟩, map_smul j a x⟩⟩
    rw [himg, Metric.linearWidth_smul a (j.isometry.lipschitzWith.isBounded_image hA) n,
      Real.norm_eq_abs]
  by_cases ha : a = 0
  · subst ha; simp only [abs_zero, zero_mul]
    refine le_antisymm ?_ (preabsoluteLinearWidth_nonneg X _ n m)
    refine (preabsoluteLinearWidth_le ((0 : ℝ) • A) n 0).trans_eq ?_
    rw [heq 0, abs_zero, zero_mul]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hle_smul {b : ℝ} {B : Set X} (hB : Bornology.IsBounded B) (hb : 0 < |b|) :
        preabsoluteLinearWidth X (b • B) n m ≤ |b| * preabsoluteLinearWidth X B n m := by
      have hdiv : preabsoluteLinearWidth X (b • B) n m / |b| ≤ preabsoluteLinearWidth X B n m :=
        le_preabsoluteLinearWidth_iff.mpr fun c ↦ by
          rw [div_le_iff₀' hb]
          refine (preabsoluteLinearWidth_le (b • B) n c).trans_eq ?_
          let j := NormedSpace.universalIsometricExtensionSubspace c
          have himg : j '' (b • B) = b • (j '' B) := by
            ext y; simp only [Set.mem_image, Set.mem_smul_set]
            exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                      exact ⟨j x, ⟨x, hx, rfl⟩, (map_smul j b x).symm⟩,
              by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨b • x, ⟨x, hx, rfl⟩, map_smul j b x⟩⟩
          rw [himg, Metric.linearWidth_smul b (j.isometry.lipschitzWith.isBounded_image hB) n,
            Real.norm_eq_abs]
      rwa [div_le_iff₀' hb] at hdiv
    refine le_antisymm (hle_smul hA ha_pos) ?_
    have hinv_bdd : Bornology.IsBounded (a • A) := by
      obtain ⟨C, hC⟩ := hA.subset_closedBall (0 : X)
      refine (Metric.isBounded_closedBall (x := (0 : X)) (r := |a| * max C 0)).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxC : ‖x‖ ≤ max C 0 :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx : ‖x‖ ≤ C).trans
          (le_max_left _ _)
      simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left hxC ha_pos.le
    calc |a| * preabsoluteLinearWidth X A n m
        = |a| * preabsoluteLinearWidth X (a⁻¹ • a • A) n m := by rw [inv_smul_smul₀ ha]
      _ ≤ |a| * (|a⁻¹| * preabsoluteLinearWidth X (a • A) n m) :=
          mul_le_mul_of_nonneg_left (hle_smul hinv_bdd (abs_pos.mpr (inv_ne_zero ha))) ha_pos.le
      _ = preabsoluteLinearWidth X (a • A) n m := by
          rw [abs_inv, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]

/-- For any injective continuous linear operator from a reflexive normed space into a normed
space, the Gelfand $n$-width of `u '' closedBall 0 1` equals the Kolmogorov $n$-width of
`precomp ℝ u '' closedBall 0 1`. -/
theorem gelfandWidth_image_closedBall_eq_kolmogorovWidth_precomp_of_reflexive_injective
    {X : Type u} {Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : X →L[ℝ] Z}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hu : Function.Injective u) (n : ℕ) :
    Metric.setGelfandWidth ℝ (u '' Metric.closedBall (0 : X) 1) n =
      Metric.kolmogorovWidth ℝ
        ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) ''
          Metric.closedBall (0 : StrongDual ℝ Z) 1) n := by
  simpa [operatorGelfandWidth_apply, operatorKolmogorovWidth_apply] using
    operatorGelfandWidth_eq_operatorKolmogorovWidth_adjoint_of_reflexive hX hu n

end WidthInvariance

/-! ### 2. Circle $L_p(\mathbb{T}, dx)$ Spaces, Volume–Haar Bridge, and Partial Sums -/

section CircleLpAndFourier

local instance instFactPosTwoPiMultiplier : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Periodic Lebesgue space $L_p(\mathbb{T}, dx)$ on `AddCircle (2 * Real.pi)` with standard
Lebesgue measure `volume` (`measure_univ = 2π`). -/
abbrev CircleLp (p : ℝ≥0∞) : Type :=
  Lp ℝ p (volume : Measure (AddCircle (2 * Real.pi)))

/-- Periodic Lebesgue space $L_p(\mathbb{T}, d\mu)$ on `AddCircle (2 * Real.pi)` with normalized
Haar probability measure `AddCircle.haarAddCircle` (`measure_univ = 1`). -/
abbrev CircleHaarLp (p : ℝ≥0∞) : Type :=
  Lp ℝ p (AddCircle.haarAddCircle (T := 2 * Real.pi))

private lemma volume_eq_nnreal_smul_haar :
    (volume : Measure (AddCircle (2 * Real.pi))) =
      (Real.toNNReal (2 * Real.pi)) • AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal]
  rfl

private lemma ae_volume_iff_haar (P : AddCircle (2 * Real.pi) → Prop) :
    (∀ᵐ x ∂(volume : Measure (AddCircle (2 * Real.pi))), P x) ↔
      ∀ᵐ x ∂AddCircle.haarAddCircle (T := 2 * Real.pi), P x := by
  rw [volume_eq_nnreal_smul_haar, Measure.ae_smul_measure_iff]
  exact (Real.toNNReal_pos.mpr Real.two_pi_pos).ne'

private lemma eventuallyEq_volume_iff_haar {α : Type*} (f g : AddCircle (2 * Real.pi) → α) :
    (f =ᵐ[volume] g) ↔ f =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] g :=
  ae_volume_iff_haar fun x ↦ f x = g x

/-- Equivalence between `MemLp` for `volume` and for `AddCircle.haarAddCircle` for real-valued
functions on `AddCircle (2 * Real.pi)`. -/
theorem memLp_haarAddCircle_real_iff {f : AddCircle (2 * Real.pi) → ℝ} {p : ℝ≥0∞} :
    MemLp f p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ↔ MemLp f p := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  refine ⟨fun h ↦ h.smul_measure ENNReal.ofReal_ne_top, fun h ↦ ?_⟩
  have h1 := h.smul_measure (c := (ENNReal.ofReal (2 * Real.pi))⁻¹)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    ENNReal.ofReal_ne_top, one_smul] at h1

private lemma integrable_haarAddCircle_real_iff {f : AddCircle (2 * Real.pi) → ℝ} :
    Integrable f (AddCircle.haarAddCircle (T := 2 * Real.pi)) ↔ Integrable f volume := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable, memLp_haarAddCircle_real_iff]

/-- Exact interval-integral norm formula on `CircleLp p` (`1 ≤ p < ∞`):
`‖φ‖ = (∫ t in (-π)..π, |φ (t : AddCircle (2π))| ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem norm_circleLp_eq_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (φ : CircleLp p) :
    ‖φ‖ = (∫ t in (-Real.pi)..Real.pi,
      |φ (t : AddCircle (2 * Real.pi))| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hint := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top φ
  have hper := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x : AddCircle (2 * Real.pi) ↦ |φ x| ^ p.toReal)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  simp_rw [Real.norm_eq_abs] at hint
  rw [hper, hint, ← Real.rpow_mul (norm_nonneg φ), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Exact interval-integral norm formula on `CircleHaarLp p` (`1 ≤ p < ∞`). -/
theorem norm_circleHaarLp_eq_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (φ : CircleHaarLp p) :
    ‖φ‖ = ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
      |φ (t : AddCircle (2 * Real.pi))| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hint := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top φ
  have hper := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x : AddCircle (2 * Real.pi) ↦ |φ x| ^ p.toReal)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← one_div] at hint
  simp_rw [Real.norm_eq_abs] at hint
  rw [hper, hint, ← Real.rpow_mul (norm_nonneg φ), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma eLpNorm_volume_eq_haar (f : AddCircle (2 * Real.pi) → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p volume =
      ENNReal.ofReal (2 * Real.pi) ^ (1 / p.toReal) * eLpNorm f p AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne', smul_eq_mul]
  congr 2
  rw [one_div, one_div, ENNReal.toReal_inv]

/-- Canonical linear isometric equivalence between `CircleLp p` (on Lebesgue `volume`) and
`CircleHaarLp p` (on normalized `AddCircle.haarAddCircle`), scaling pointwise values by
`(2 * Real.pi) ^ (1 / p.toReal)`. -/
noncomputable def circleLpVolumeEquivHaar (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CircleLp p ≃ₗᵢ[ℝ] CircleHaarLp p :=
  let c : ℝ := (2 * Real.pi) ^ (1 / p.toReal)
  let cInv : ℝ := (2 * Real.pi) ^ (-(1 / p.toReal))
  let toFun : CircleLp p → CircleHaarLp p :=
    fun φ ↦ c • (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ
  let invFun : CircleHaarLp p → CircleLp p :=
    fun ψ ↦ cInv • (memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).toLp ψ
  { toFun := toFun
    invFun := invFun
    left_inv := fun φ ↦ Lp.ext <| by
      have h1 : ⇑((memLp_haarAddCircle_real_iff.mp
            (Lp.memLp (toFun φ))).toLp (toFun φ)) =ᵐ[volume] ⇑(toFun φ) :=
        MemLp.coeFn_toLp _
      have h2 : ⇑(toFun φ) =ᵐ[volume] fun x ↦ c * φ x := by
        refine (ae_volume_iff_haar _).mpr ?_
        filter_upwards [Lp.coeFn_smul c
            ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ),
          (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).coeFn_toLp] with x hs ht
        rw [hs, Pi.smul_apply, smul_eq_mul, ht]
      filter_upwards [Lp.coeFn_smul cInv
          ((memLp_haarAddCircle_real_iff.mp (Lp.memLp (toFun φ))).toLp (toFun φ)),
        h1, h2] with x hinv hto ha
      rw [hinv, Pi.smul_apply, smul_eq_mul, hto, ha, ← mul_assoc, ← Real.rpow_add Real.two_pi_pos,
        neg_add_cancel, Real.rpow_zero, one_mul]
    right_inv := fun ψ ↦ Lp.ext <| by
      have h1 : ⇑((memLp_haarAddCircle_real_iff.mpr
            (Lp.memLp (invFun ψ))).toLp (invFun ψ)) =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)]
          ⇑(invFun ψ) :=
        MemLp.coeFn_toLp _
      have h2 : ⇑(invFun ψ) =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] fun x ↦ cInv * ψ x := by
        refine (ae_volume_iff_haar _).mp ?_
        filter_upwards [Lp.coeFn_smul cInv
            ((memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).toLp ψ),
          (memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).coeFn_toLp] with x hs ht
        rw [hs, Pi.smul_apply, smul_eq_mul, ht]
      filter_upwards [Lp.coeFn_smul c
          ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp (invFun ψ))).toLp (invFun ψ)),
        h1, h2] with x hto hinv ha
      rw [hto, Pi.smul_apply, smul_eq_mul, hinv, ha, ← mul_assoc, ← Real.rpow_add Real.two_pi_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
      have hae : ∀ᵐ x ∂AddCircle.haarAddCircle (T := 2 * Real.pi),
          (φ₁ + φ₂) x = φ₁ x + φ₂ x :=
        (ae_volume_iff_haar _).mp (Lp.coeFn_add φ₁ φ₂)
      filter_upwards [Lp.coeFn_smul c
          ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp (φ₁ + φ₂))).toLp (φ₁ + φ₂)),
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp (φ₁ + φ₂))).coeFn_toLp,
        Lp.coeFn_add (toFun φ₁) (toFun φ₂),
        Lp.coeFn_smul c ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ₁)).toLp φ₁),
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ₁)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ₂)).toLp φ₂),
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ₂)).coeFn_toLp, hae] with
        x hs ht hadd hs1 ht1 hs2 ht2 hsum
      rw [hs, Pi.smul_apply, smul_eq_mul, ht, hsum, mul_add,
        hadd, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, ht1,
        hs2, Pi.smul_apply, smul_eq_mul, ht2]
    map_smul' := fun r φ ↦ Lp.ext <| by
      have hae : ∀ᵐ x ∂AddCircle.haarAddCircle (T := 2 * Real.pi),
          (r • φ) x = r * φ x := by
        refine (ae_volume_iff_haar _).mp ?_
        filter_upwards [Lp.coeFn_smul r φ] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [Lp.coeFn_smul c
          ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp (r • φ))).toLp (r • φ)),
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp (r • φ))).coeFn_toLp,
        Lp.coeFn_smul r (toFun φ),
        Lp.coeFn_smul c ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ),
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).coeFn_toLp, hae] with
        x hs ht hsm hs1 ht1 hphi
      rw [hs, Pi.smul_apply, smul_eq_mul, ht, hphi,
        RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hs1, Pi.smul_apply, smul_eq_mul, ht1]
      ring
    norm_map' := fun φ ↦ by
      have hc_pos : 0 < c := Real.rpow_pos_of_pos Real.two_pi_pos _
      change ‖c • (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ‖ = ‖φ‖
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_volume_eq_haar]
      have hc_enn : (ENNReal.ofReal (2 * Real.pi) ^ (1 / p.toReal)).toReal = c := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.two_pi_pos.le]
      rw [ENNReal.toReal_mul, hc_enn] }

/-- Almost-everywhere evaluation of `circleLpVolumeEquivHaar`. -/
theorem coeFn_circleLpVolumeEquivHaar (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : CircleLp p) :
    (circleLpVolumeEquivHaar p φ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (2 * Real.pi) ^ (1 / p.toReal) * φ x := by
  have h1 : (circleLpVolumeEquivHaar p φ : CircleHaarLp p) =
      (2 * Real.pi) ^ (1 / p.toReal) •
        (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (1 / p.toReal))
      ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).toLp φ),
    (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).coeFn_toLp] with x hs ht
  rw [hs, Pi.smul_apply, smul_eq_mul, ht]

/-- Almost-everywhere evaluation of `(circleLpVolumeEquivHaar p).symm`. -/
theorem coeFn_circleLpVolumeEquivHaar_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : CircleHaarLp p) :
    ((circleLpVolumeEquivHaar p).symm ψ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume]
      fun x ↦ (2 * Real.pi) ^ (-(1 / p.toReal)) * ψ x := by
  have h1 : ((circleLpVolumeEquivHaar p).symm ψ : CircleLp p) =
      (2 * Real.pi) ^ (-(1 / p.toReal)) •
        (memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).toLp ψ := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (-(1 / p.toReal)))
      ((memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).toLp ψ),
    (memLp_haarAddCircle_real_iff.mp (Lp.memLp ψ)).coeFn_toLp] with x hs ht
  rw [hs, Pi.smul_apply, smul_eq_mul, ht]

/-- Evaluation of `AddCircle.realFourierCos (2 * Real.pi) k` at a real point `t`. -/
theorem realFourierCos_coe_two_pi (k : ℕ) (t : ℝ) :
    AddCircle.realFourierCos (2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Real.cos ((k : ℝ) * t) := by
  rw [AddCircle.realFourierCos_apply, fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * t / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I_re]

/-- Evaluation of `AddCircle.realFourierSin (2 * Real.pi) k` at a real point `t`. -/
theorem realFourierSin_coe_two_pi (k : ℕ) (t : ℝ) :
    AddCircle.realFourierSin (2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Real.sin ((k : ℝ) * t) := by
  rw [AddCircle.realFourierSin_apply, fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * t / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I_im]

private lemma fourier_neg_nat_coe_two_pi (k : ℕ) (t : ℝ) :
    fourier (T := 2 * Real.pi) (-(k : ℤ)) (t : AddCircle (2 * Real.pi)) =
      (Real.cos ((k : ℝ) * t) : ℂ) - Complex.I * (Real.sin ((k : ℝ) * t) : ℂ) := by
  rw [fourier_neg, fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * t / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  ring

/-- Interval-integral formula for the real cosine Fourier coefficient `AddCircle.realCosCoeff` on
`AddCircle (2 * Real.pi)` (`main.tex:205-206`). -/
theorem realCosCoeff_eq_intervalIntegral {φ : AddCircle (2 * Real.pi) → ℝ}
    (hφ : Integrable φ volume) (k : ℕ) :
    AddCircle.realCosCoeff φ k =
      (1 / Real.pi) * ∫ t in (-Real.pi)..Real.pi,
        φ (t : AddCircle (2 * Real.pi)) * Real.cos ((k : ℝ) * t) := by
  have hφh : Integrable φ (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    integrable_haarAddCircle_real_iff.mpr hφ
  have hre : (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (φ x : ℂ)) (k : ℤ)).re =
      ∫ x : AddCircle (2 * Real.pi),
        (fourier (T := 2 * Real.pi) (-(k : ℤ)) x • (φ x : ℂ)).re ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]
    exact (Complex.reCLM.integral_comp_comm (hφh.ofReal.fourier_smul (-(k : ℤ)))).symm
  have hpt (x : AddCircle (2 * Real.pi)) :
      (fourier (T := 2 * Real.pi) (-(k : ℤ)) x • (φ x : ℂ)).re =
        φ x * AddCircle.realFourierCos (2 * Real.pi) k x := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change (fourier (T := 2 * Real.pi) (-(k : ℤ)) (t : AddCircle (2 * Real.pi)) *
        (φ (t : AddCircle (2 * Real.pi)) : ℂ)).re =
      φ (t : AddCircle (2 * Real.pi)) *
        AddCircle.realFourierCos (2 * Real.pi) k (t : AddCircle (2 * Real.pi))
    rw [fourier_neg_nat_coe_two_pi, realFourierCos_coe_two_pi]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hper := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x : AddCircle (2 * Real.pi) ↦ φ x * AddCircle.realFourierCos (2 * Real.pi) k x)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  simp_rw [realFourierCos_coe_two_pi] at hper
  rw [AddCircle.realCosCoeff_def, hre]
  simp_rw [hpt]
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← hper]
  field_simp [Real.pi_ne_zero]

/-- Interval-integral formula for the real sine Fourier coefficient `AddCircle.realSinCoeff` on
`AddCircle (2 * Real.pi)` (`main.tex:209-210`). -/
theorem realSinCoeff_eq_intervalIntegral {φ : AddCircle (2 * Real.pi) → ℝ}
    (hφ : Integrable φ volume) (k : ℕ) :
    AddCircle.realSinCoeff φ k =
      (1 / Real.pi) * ∫ t in (-Real.pi)..Real.pi,
        φ (t : AddCircle (2 * Real.pi)) * Real.sin ((k : ℝ) * t) := by
  have hφh : Integrable φ (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    integrable_haarAddCircle_real_iff.mpr hφ
  have him : (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (φ x : ℂ)) (k : ℤ)).im =
      ∫ x : AddCircle (2 * Real.pi),
        (fourier (T := 2 * Real.pi) (-(k : ℤ)) x • (φ x : ℂ)).im ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]
    exact (Complex.imCLM.integral_comp_comm (hφh.ofReal.fourier_smul (-(k : ℤ)))).symm
  have hpt (x : AddCircle (2 * Real.pi)) :
      (fourier (T := 2 * Real.pi) (-(k : ℤ)) x • (φ x : ℂ)).im =
        -(φ x * AddCircle.realFourierSin (2 * Real.pi) k x) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change (fourier (T := 2 * Real.pi) (-(k : ℤ)) (t : AddCircle (2 * Real.pi)) *
        (φ (t : AddCircle (2 * Real.pi)) : ℂ)).im =
      -(φ (t : AddCircle (2 * Real.pi)) *
        AddCircle.realFourierSin (2 * Real.pi) k (t : AddCircle (2 * Real.pi)))
    rw [fourier_neg_nat_coe_two_pi, realFourierSin_coe_two_pi]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hper := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x : AddCircle (2 * Real.pi) ↦ φ x * AddCircle.realFourierSin (2 * Real.pi) k x)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  simp_rw [realFourierSin_coe_two_pi] at hper
  rw [AddCircle.realSinCoeff_def, him]
  simp_rw [hpt, integral_neg]
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← hper]
  field_simp [Real.pi_ne_zero]

/-- Pointwise evaluation of the $n$-th real trigonometric Fourier partial sum (`\label{sum}`,
`main.tex:214-215`) at a real angle `x : ℝ`. -/
theorem fourierPartialSum_eq_sum (n : ℕ) (φ : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) :
    AddCircle.realFourierPartialSum (2 * Real.pi) n φ (x : AddCircle (2 * Real.pi)) =
      ∑ k ∈ Finset.Icc 1 n,
        (AddCircle.realCosCoeff φ k * Real.cos ((k : ℝ) * x) +
          AddCircle.realSinCoeff φ k * Real.sin ((k : ℝ) * x)) := by
  rw [AddCircle.realFourierPartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realFourierCos_coe_two_pi, realFourierSin_coe_two_pi]

/-- Bundled continuous $n$-th real Fourier partial sum belongs to the real trigonometric
polynomial subspace `AddCircle.realTrigPolySubspace (2 * Real.pi) n` ($\mathcal{T}_n$,
`main.tex:188-190`). -/
theorem realFourierPartialSum_mem_realTrigPolySubspace (n : ℕ)
    (φ : AddCircle (2 * Real.pi) → ℝ) :
    (⟨AddCircle.realFourierPartialSum (2 * Real.pi) n φ,
      AddCircle.continuous_realFourierPartialSum n φ⟩ : C(AddCircle (2 * Real.pi), ℝ)) ∈
        AddCircle.realTrigPolySubspace (2 * Real.pi) n := by
  have heq : (⟨AddCircle.realFourierPartialSum (2 * Real.pi) n φ,
        AddCircle.continuous_realFourierPartialSum n φ⟩ : C(AddCircle (2 * Real.pi), ℝ)) =
      ∑ k ∈ Finset.Icc 1 n,
        (AddCircle.realCosCoeff φ k • AddCircle.realFourierCos (2 * Real.pi) k +
          AddCircle.realSinCoeff φ k • AddCircle.realFourierSin (2 * Real.pi) k) := by
    ext x
    simp [AddCircle.realFourierPartialSum_apply]
  rw [heq, AddCircle.realTrigPolySubspace_def]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Or.inl ⟨k, (Finset.mem_Icc.mp hk).2, rfl⟩))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Or.inr ⟨k, (Finset.mem_Icc.mp hk).2, rfl⟩))

/-- Explicit expansion characterization of `AddCircle.realTrigPolySubspace (2 * Real.pi) n`
($\mathcal{T}_n = \mathrm{lin}\{1, \cos kx, \sin kx : 1 \le k \le n\}$, `main.tex:188-190`). -/
theorem mem_realTrigPolySubspace_iff (n : ℕ) (P : C(AddCircle (2 * Real.pi), ℝ)) :
    P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) n ↔
      ∃ (c₀ : ℝ) (a b : ℕ → ℝ),
        P = c₀ • (1 : C(AddCircle (2 * Real.pi), ℝ)) +
          ∑ k ∈ Finset.Icc 1 n,
            (a k • AddCircle.realFourierCos (2 * Real.pi) k +
              b k • AddCircle.realFourierSin (2 * Real.pi) k) := by
  have hcos0 : AddCircle.realFourierCos (2 * Real.pi) 0 = 1 := by
    ext x; simp [AddCircle.realFourierCos_apply]
  constructor
  · intro hP
    rw [AddCircle.realTrigPolySubspace_def] at hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro f (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · have hkn : k ≤ n := hk
        rcases eq_or_ne k 0 with rfl | hk0
        · exact ⟨1, 0, 0, by simp [hcos0]⟩
        · refine ⟨0, fun j ↦ if j = k then 1 else 0, 0, ?_⟩
          rw [zero_smul, zero_add, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkn⟩) hmem
      · have hkn : k ≤ n := hk
        rcases eq_or_ne k 0 with rfl | hk0
        · refine ⟨0, 0, 0, ?_⟩
          ext x; simp [AddCircle.realFourierSin_apply]
        · refine ⟨0, 0, fun j ↦ if j = k then 1 else 0, ?_⟩
          rw [zero_smul, zero_add, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkn⟩) hmem
    · exact ⟨0, 0, 0, by simp⟩
    · rintro f₁ f₂ - - ⟨c₁, a₁, b₁, rfl⟩ ⟨c₂, a₂, b₂, rfl⟩
      refine ⟨c₁ + c₂, a₁ + a₂, b₁ + b₂, ?_⟩
      ext x
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, Pi.add_apply, smul_eq_mul, mul_one]
      rw [show c₁ + ∑ k ∈ Finset.Icc 1 n, (a₁ k * AddCircle.realFourierCos (2 * Real.pi) k x +
            b₁ k * AddCircle.realFourierSin (2 * Real.pi) k x) +
          (c₂ + ∑ k ∈ Finset.Icc 1 n, (a₂ k * AddCircle.realFourierCos (2 * Real.pi) k x +
            b₂ k * AddCircle.realFourierSin (2 * Real.pi) k x)) =
          (c₁ + c₂) + (∑ k ∈ Finset.Icc 1 n, (a₁ k * AddCircle.realFourierCos (2 * Real.pi) k x +
            b₁ k * AddCircle.realFourierSin (2 * Real.pi) k x) +
            ∑ k ∈ Finset.Icc 1 n, (a₂ k * AddCircle.realFourierCos (2 * Real.pi) k x +
              b₂ k * AddCircle.realFourierSin (2 * Real.pi) k x)) by ring]
      rw [← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · rintro r f - ⟨c, a, b, rfl⟩
      refine ⟨r * c, r • a, r • b, ?_⟩
      rw [smul_add, mul_smul, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Pi.smul_apply, smul_add, mul_smul]
  · rintro ⟨c₀, a, b, rfl⟩
    rw [AddCircle.realTrigPolySubspace_def]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k hk ↦ Submodule.add_mem _ ?_ ?_)
    · rw [← hcos0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨0, Nat.zero_le n, rfl⟩))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl ⟨k, (Finset.mem_Icc.mp hk).2, rfl⟩))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨k, (Finset.mem_Icc.mp hk).2, rfl⟩))

end CircleLpAndFourier

/-! ### 3. Multiplier Classes $\Lambda_\beta U_p$, Sobolev Classes $W_p^r$, and Convolution -/

section MultiplierClasses

local instance instFactPosTwoPiMultiplier3 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Formal trigonometric multiplier relation (`\label{0}`, `main.tex:221-225`): `f` has vanishing
zeroth cosine coefficient and, for every `k ≥ 1`, its $k$-th real Fourier coefficients equal those
of `lam k • (a_k(φ) cos(kx - βπ/2) + b_k(φ) sin(kx - βπ/2))`. -/
def IsShiftedMultiplierOf (lam : ℕ → ℝ) (β : ℝ)
    (φ f : AddCircle (2 * Real.pi) → ℝ) : Prop :=
  AddCircle.realCosCoeff f 0 = 0 ∧
    ∀ k : ℕ, 1 ≤ k →
      AddCircle.realCosCoeff f k =
        lam k * (AddCircle.realCosCoeff φ k * Real.cos (β * Real.pi / 2) -
          AddCircle.realSinCoeff φ k * Real.sin (β * Real.pi / 2)) ∧
      AddCircle.realSinCoeff f k =
        lam k * (AddCircle.realCosCoeff φ k * Real.sin (β * Real.pi / 2) +
          AddCircle.realSinCoeff φ k * Real.cos (β * Real.pi / 2))

/-- Unapplied definitional formula for `IsShiftedMultiplierOf`. -/
theorem isShiftedMultiplierOf_def (lam : ℕ → ℝ) (β : ℝ) :
    IsShiftedMultiplierOf lam β = fun φ f ↦
      AddCircle.realCosCoeff f 0 = 0 ∧
        ∀ k : ℕ, 1 ≤ k →
          AddCircle.realCosCoeff f k =
            lam k * (AddCircle.realCosCoeff φ k * Real.cos (β * Real.pi / 2) -
              AddCircle.realSinCoeff φ k * Real.sin (β * Real.pi / 2)) ∧
          AddCircle.realSinCoeff f k =
            lam k * (AddCircle.realCosCoeff φ k * Real.sin (β * Real.pi / 2) +
              AddCircle.realSinCoeff φ k * Real.cos (β * Real.pi / 2)) := by rfl

@[simp]
theorem isShiftedMultiplierOf_iff {lam : ℕ → ℝ} {β : ℝ}
    {φ f : AddCircle (2 * Real.pi) → ℝ} :
    IsShiftedMultiplierOf lam β φ f ↔
      AddCircle.realCosCoeff f 0 = 0 ∧
        ∀ k : ℕ, 1 ≤ k →
          AddCircle.realCosCoeff f k =
            lam k * (AddCircle.realCosCoeff φ k * Real.cos (β * Real.pi / 2) -
              AddCircle.realSinCoeff φ k * Real.sin (β * Real.pi / 2)) ∧
          AddCircle.realSinCoeff f k =
            lam k * (AddCircle.realCosCoeff φ k * Real.sin (β * Real.pi / 2) +
              AddCircle.realSinCoeff φ k * Real.cos (β * Real.pi / 2)) := Iff.rfl

/-- Unshifted case `β = 0` of `IsShiftedMultiplierOf`. -/
theorem isShiftedMultiplierOf_zero_shift {lam : ℕ → ℝ}
    {φ f : AddCircle (2 * Real.pi) → ℝ} :
    IsShiftedMultiplierOf lam 0 φ f ↔
      AddCircle.realCosCoeff f 0 = 0 ∧
        ∀ k : ℕ, 1 ≤ k →
          AddCircle.realCosCoeff f k = lam k * AddCircle.realCosCoeff φ k ∧
          AddCircle.realSinCoeff f k = lam k * AddCircle.realSinCoeff φ k := by
  rw [isShiftedMultiplierOf_iff]
  simp only [zero_mul, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero,
    zero_add]

/-- Almost-everywhere congruence of `IsShiftedMultiplierOf` with respect to Haar measure. -/
theorem IsShiftedMultiplierOf.congr_ae {lam : ℕ → ℝ} {β : ℝ}
    {φ₁ φ₂ f₁ f₂ : AddCircle (2 * Real.pi) → ℝ}
    (h : IsShiftedMultiplierOf lam β φ₁ f₁)
    (hφ : φ₁ =ᵐ[AddCircle.haarAddCircle] φ₂) (hf : f₁ =ᵐ[AddCircle.haarAddCircle] f₂) :
    IsShiftedMultiplierOf lam β φ₂ f₂ := by
  refine ⟨by rw [← AddCircle.realCosCoeff_congr_ae hf, h.1], fun k hk ↦ ?_⟩
  rw [← AddCircle.realCosCoeff_congr_ae hf, ← AddCircle.realSinCoeff_congr_ae hf,
    ← AddCircle.realCosCoeff_congr_ae hφ, ← AddCircle.realSinCoeff_congr_ae hφ]
  exact h.2 k hk

/-- Zero-function base case of `IsShiftedMultiplierOf`. -/
theorem isShiftedMultiplierOf_zero (lam : ℕ → ℝ) (β : ℝ) :
    IsShiftedMultiplierOf lam β 0 0 := by
  refine ⟨AddCircle.realCosCoeff_zero_fun 0, fun k _ ↦ ?_⟩
  simp [AddCircle.realCosCoeff_zero_fun, AddCircle.realSinCoeff_def, fourierCoeff]

/-- Scalar homogeneity of `IsShiftedMultiplierOf`. -/
theorem IsShiftedMultiplierOf.smul {lam : ℕ → ℝ} {β : ℝ}
    {φ f : AddCircle (2 * Real.pi) → ℝ} (h : IsShiftedMultiplierOf lam β φ f) (c : ℝ) :
    IsShiftedMultiplierOf lam β (c • φ) (c • f) := by
  refine ⟨by rw [AddCircle.realCosCoeff_smul, h.1, mul_zero], fun k hk ↦ ?_⟩
  obtain ⟨hc, hs⟩ := h.2 k hk
  simp only [AddCircle.realCosCoeff_smul, AddCircle.realSinCoeff_smul, hc, hs]
  exact ⟨by ring, by ring⟩

/-- Additivity of `IsShiftedMultiplierOf` for Haar-integrable functions. -/
theorem IsShiftedMultiplierOf.add {lam : ℕ → ℝ} {β : ℝ}
    {φ₁ φ₂ f₁ f₂ : AddCircle (2 * Real.pi) → ℝ}
    (hφ₁ : Integrable φ₁ AddCircle.haarAddCircle) (hφ₂ : Integrable φ₂ AddCircle.haarAddCircle)
    (hf₁ : Integrable f₁ AddCircle.haarAddCircle) (hf₂ : Integrable f₂ AddCircle.haarAddCircle)
    (h₁ : IsShiftedMultiplierOf lam β φ₁ f₁) (h₂ : IsShiftedMultiplierOf lam β φ₂ f₂) :
    IsShiftedMultiplierOf lam β (φ₁ + φ₂) (f₁ + f₂) := by
  refine ⟨by rw [AddCircle.realCosCoeff_add hf₁ hf₂, h₁.1, h₂.1, add_zero], fun k hk ↦ ?_⟩
  obtain ⟨hc₁, hs₁⟩ := h₁.2 k hk
  obtain ⟨hc₂, hs₂⟩ := h₂.2 k hk
  rw [AddCircle.realCosCoeff_add hf₁ hf₂, AddCircle.realSinCoeff_add hf₁ hf₂,
    AddCircle.realCosCoeff_add hφ₁ hφ₂, AddCircle.realSinCoeff_add hφ₁ hφ₂, hc₁, hc₂, hs₁, hs₂]
  exact ⟨by ring, by ring⟩

/-- Periodic multiplier class $\Lambda_\beta U_p \subseteq L_q(\mathbb{T}, dx)$ (`\label{0}`,
`main.tex:219-227`) on Lebesgue `volume`. -/
def multiplierClass (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) : Set (CircleLp q) :=
  { f : CircleLp q | ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f }

/-- Definitional formula for `multiplierClass`. -/
theorem multiplierClass_def (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    multiplierClass lam β p q =
      { f : CircleLp q | ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f } := by rfl

@[simp]
theorem mem_multiplierClass_iff {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞} {f : CircleLp q} :
    f ∈ multiplierClass lam β p q ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f := Iff.rfl

/-- Periodic multiplier class $\Lambda_\beta U_p \subseteq L_q(\mathbb{T}, d\mu)$ on normalized
Haar probability measure `AddCircle.haarAddCircle`. -/
def multiplierClassHaar (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) : Set (CircleHaarLp q) :=
  { f : CircleHaarLp q | ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f }

/-- Definitional formula for `multiplierClassHaar`. -/
theorem multiplierClassHaar_def (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    multiplierClassHaar lam β p q =
      { f : CircleHaarLp q | ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f } :=
  by rfl

@[simp]
theorem mem_multiplierClassHaar_iff {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞} {f : CircleHaarLp q} :
    f ∈ multiplierClassHaar lam β p q ↔
      ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam β φ f := Iff.rfl

/-- Unshifted multiplier class $\Lambda U_p = \Lambda_0 U_p \subseteq L_q(\mathbb{T}, dx)$
(`main.tex:227-228`). -/
def unshiftedMultiplierClass (lam : ℕ → ℝ) (p q : ℝ≥0∞) : Set (CircleLp q) :=
  multiplierClass lam 0 p q

/-- Definitional formula for `unshiftedMultiplierClass`. -/
theorem unshiftedMultiplierClass_def (lam : ℕ → ℝ) (p q : ℝ≥0∞) :
    unshiftedMultiplierClass lam p q = multiplierClass lam 0 p q := by rfl

@[simp]
theorem mem_unshiftedMultiplierClass_iff {lam : ℕ → ℝ} {p q : ℝ≥0∞} {f : CircleLp q} :
    f ∈ unshiftedMultiplierClass lam p q ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam 0 φ f := Iff.rfl

/-- Unshifted multiplier class $\Lambda U_p = \Lambda_0 U_p$ on `CircleHaarLp q`. -/
def unshiftedMultiplierClassHaar (lam : ℕ → ℝ) (p q : ℝ≥0∞) : Set (CircleHaarLp q) :=
  multiplierClassHaar lam 0 p q

/-- Definitional formula for `unshiftedMultiplierClassHaar`. -/
theorem unshiftedMultiplierClassHaar_def (lam : ℕ → ℝ) (p q : ℝ≥0∞) :
    unshiftedMultiplierClassHaar lam p q = multiplierClassHaar lam 0 p q := by rfl

@[simp]
theorem mem_unshiftedMultiplierClassHaar_iff {lam : ℕ → ℝ} {p q : ℝ≥0∞} {f : CircleHaarLp q} :
    f ∈ unshiftedMultiplierClassHaar lam p q ↔
      ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧ IsShiftedMultiplierOf lam 0 φ f := Iff.rfl

/-- Periodic Weyl–Sobolev class $W_p^r \subseteq L_q(\mathbb{T}, dx)$ with multiplier `k ↦ k ^ (-r)`
and phase shift `β = r` (`main.tex:242-244`). -/
def sobolevClass (r : ℝ) (p q : ℝ≥0∞) : Set (CircleLp q) :=
  multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) r p q

/-- Definitional formula for `sobolevClass`. -/
theorem sobolevClass_def (r : ℝ) (p q : ℝ≥0∞) :
    sobolevClass r p q = multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) r p q := by rfl

@[simp]
theorem mem_sobolevClass_iff {r : ℝ} {p q : ℝ≥0∞} {f : CircleLp q} :
    f ∈ sobolevClass r p q ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧
        IsShiftedMultiplierOf (fun k ↦ (k : ℝ) ^ (-r)) r φ f := Iff.rfl

/-- Periodic Weyl–Sobolev class $W_p^r$ on `CircleHaarLp q`. -/
def sobolevClassHaar (r : ℝ) (p q : ℝ≥0∞) : Set (CircleHaarLp q) :=
  multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) r p q

/-- Definitional formula for `sobolevClassHaar`. -/
theorem sobolevClassHaar_def (r : ℝ) (p q : ℝ≥0∞) :
    sobolevClassHaar r p q = multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) r p q := by rfl

@[simp]
theorem mem_sobolevClassHaar_iff {r : ℝ} {p q : ℝ≥0∞} {f : CircleHaarLp q} :
    f ∈ sobolevClassHaar r p q ↔
      ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧
        IsShiftedMultiplierOf (fun k ↦ (k : ℝ) ^ (-r)) r φ f := Iff.rfl

/-- Unshifted Sobolev-type power multiplier class (`β = 0`, `λ(k) = k ^ (-r)`,
`main.tex:249, 546`). -/
def sobolevZeroBetaClass (r : ℝ) (p q : ℝ≥0∞) : Set (CircleLp q) :=
  unshiftedMultiplierClass (fun k ↦ (k : ℝ) ^ (-r)) p q

/-- Definitional formula for `sobolevZeroBetaClass`. -/
theorem sobolevZeroBetaClass_def (r : ℝ) (p q : ℝ≥0∞) :
    sobolevZeroBetaClass r p q = unshiftedMultiplierClass (fun k ↦ (k : ℝ) ^ (-r)) p q := by rfl

@[simp]
theorem mem_sobolevZeroBetaClass_iff {r : ℝ} {p q : ℝ≥0∞} {f : CircleLp q} :
    f ∈ sobolevZeroBetaClass r p q ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧
        IsShiftedMultiplierOf (fun k ↦ (k : ℝ) ^ (-r)) 0 φ f := Iff.rfl

/-- Unshifted Sobolev-type power multiplier class (`β = 0`, `λ(k) = k ^ (-r)`) on
`CircleHaarLp q`. -/
def sobolevZeroBetaClassHaar (r : ℝ) (p q : ℝ≥0∞) : Set (CircleHaarLp q) :=
  unshiftedMultiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) p q

/-- Definitional formula for `sobolevZeroBetaClassHaar`. -/
theorem sobolevZeroBetaClassHaar_def (r : ℝ) (p q : ℝ≥0∞) :
    sobolevZeroBetaClassHaar r p q =
      unshiftedMultiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) p q := by rfl

@[simp]
theorem mem_sobolevZeroBetaClassHaar_iff {r : ℝ} {p q : ℝ≥0∞} {f : CircleHaarLp q} :
    f ∈ sobolevZeroBetaClassHaar r p q ↔
      ∃ φ : CircleHaarLp p, ‖φ‖ ≤ 1 ∧
        IsShiftedMultiplierOf (fun k ↦ (k : ℝ) ^ (-r)) 0 φ f := Iff.rfl

/-- Zero belongs to `multiplierClassHaar`. -/
theorem zero_mem_multiplierClassHaar (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    (0 : CircleHaarLp q) ∈ multiplierClassHaar lam β p q := by
  refine ⟨0, by simp, (isShiftedMultiplierOf_zero lam β).congr_ae ?_ ?_⟩
  · exact (Lp.coeFn_zero ℝ p AddCircle.haarAddCircle).symm
  · exact (Lp.coeFn_zero ℝ q AddCircle.haarAddCircle).symm

/-- Zero belongs to `multiplierClass`. -/
theorem zero_mem_multiplierClass (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    (0 : CircleLp q) ∈ multiplierClass lam β p q := by
  refine ⟨0, by simp, (isShiftedMultiplierOf_zero lam β).congr_ae ?_ ?_⟩
  · exact (eventuallyEq_volume_iff_haar _ _).mp (Lp.coeFn_zero ℝ p volume).symm
  · exact (eventuallyEq_volume_iff_haar _ _).mp (Lp.coeFn_zero ℝ q volume).symm

/-- Origin-symmetry of `multiplierClassHaar`. -/
theorem symm_multiplierClassHaar (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    ∀ f ∈ multiplierClassHaar lam β p q, -f ∈ multiplierClassHaar lam β p q := by
  rintro f ⟨φ, hφ, hmult⟩
  refine ⟨-φ, by simpa using hφ, (hmult.smul (-1)).congr_ae ?_ ?_⟩
  · filter_upwards [Lp.coeFn_neg φ] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx, Pi.neg_apply]; ring
  · filter_upwards [Lp.coeFn_neg f] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx, Pi.neg_apply]; ring

/-- Origin-symmetry of `multiplierClass`. -/
theorem symm_multiplierClass (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞) :
    ∀ f ∈ multiplierClass lam β p q, -f ∈ multiplierClass lam β p q := by
  rintro f ⟨φ, hφ, hmult⟩
  refine ⟨-φ, by simpa using hφ, (hmult.smul (-1)).congr_ae ?_ ?_⟩
  · refine (ae_volume_iff_haar _).mp ?_
    filter_upwards [Lp.coeFn_neg φ] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx, Pi.neg_apply]; ring
  · refine (ae_volume_iff_haar _).mp ?_
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx, Pi.neg_apply]; ring

/-- Convexity of `multiplierClassHaar` (`1 ≤ p`, `1 ≤ q`). -/
theorem convex_multiplierClassHaar (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    Convex ℝ (multiplierClassHaar lam β p q) := by
  rintro f₁ ⟨φ₁, hφ₁, hm₁⟩ f₂ ⟨φ₂, hφ₂, hm₂⟩ a b ha hb hab
  refine ⟨a • φ₁ + b • φ₂, ?_, ?_⟩
  · calc ‖a • φ₁ + b • φ₂‖ ≤ ‖a • φ₁‖ + ‖b • φ₂‖ := norm_add_le _ _
      _ = a * ‖φ₁‖ + b * ‖φ₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hφ₁ ha) (mul_le_mul_of_nonneg_left hφ₂ hb)
      _ = 1 := by linarith
  · have hiφ₁ := (Lp.memLp φ₁).integrable hp.out
    have hiφ₂ := (Lp.memLp φ₂).integrable hp.out
    have hif₁ := (Lp.memLp f₁).integrable hq.out
    have hif₂ := (Lp.memLp f₂).integrable hq.out
    refine ((hm₁.smul a).add (hiφ₁.smul a) (hiφ₂.smul b) (hif₁.smul a) (hif₂.smul b)
      (hm₂.smul b)).congr_ae ?_ ?_
    · filter_upwards [Lp.coeFn_add (a • φ₁) (b • φ₂), Lp.coeFn_smul a φ₁,
        Lp.coeFn_smul b φ₂] with x h1 h2 h3
      rw [Pi.add_apply, h1, Pi.add_apply, h2, h3]
    · filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁,
        Lp.coeFn_smul b f₂] with x h1 h2 h3
      rw [Pi.add_apply, h1, Pi.add_apply, h2, h3]

/-- Exact isometric scaling bridge between `multiplierClass` (on Lebesgue `volume`) and
`multiplierClassHaar` (on normalized `AddCircle.haarAddCircle`). -/
theorem multiplierClass_eq_haar_bridge (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    circleLpVolumeEquivHaar q '' multiplierClass lam β p q =
      ((2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)) • multiplierClassHaar lam β p q := by
  set α : ℝ := (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)
  set c_p : ℝ := (2 * Real.pi) ^ (1 / p.toReal)
  set c_q : ℝ := (2 * Real.pi) ^ (1 / q.toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos Real.two_pi_pos _
  ext g; simp only [Set.mem_image, Set.mem_smul_set, mem_multiplierClass_iff,
    mem_multiplierClassHaar_iff]
  constructor
  · rintro ⟨f, ⟨φ, hφ_norm, hmult⟩, rfl⟩
    let ψ : CircleHaarLp p := circleLpVolumeEquivHaar p φ
    let h : CircleHaarLp q := α⁻¹ • circleLpVolumeEquivHaar q f
    refine ⟨h, ⟨ψ, by rwa [(circleLpVolumeEquivHaar p).norm_map], ?_⟩,
      smul_inv_smul₀ hα_pos.ne' _⟩
    have hψ_ae : (c_p • (φ : AddCircle (2 * Real.pi) → ℝ)) =ᵐ[AddCircle.haarAddCircle] ψ := by
      filter_upwards [coeFn_circleLpVolumeEquivHaar p φ] with x hx
      rw [Pi.smul_apply, smul_eq_mul, hx]
    have hh_ae : (c_p • (f : AddCircle (2 * Real.pi) → ℝ)) =ᵐ[AddCircle.haarAddCircle] h := by
      filter_upwards [Lp.coeFn_smul α⁻¹ (circleLpVolumeEquivHaar q f),
        coeFn_circleLpVolumeEquivHaar q f] with x hs hq_ae
      rw [Pi.smul_apply, smul_eq_mul, hs, Pi.smul_apply, smul_eq_mul, hq_ae, ← mul_assoc]
      congr 1
      dsimp [α, c_p, c_q]
      rw [← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos]
      congr 1; ring
    exact (hmult.smul c_p).congr_ae hψ_ae hh_ae
  · rintro ⟨h, ⟨ψ, hψ_norm, hmult⟩, rfl⟩
    let φ : CircleLp p := (circleLpVolumeEquivHaar p).symm ψ
    let f : CircleLp q := (circleLpVolumeEquivHaar q).symm (α • h)
    refine ⟨f, ⟨φ, by rwa [(circleLpVolumeEquivHaar p).symm.norm_map], ?_⟩,
      (circleLpVolumeEquivHaar q).apply_symm_apply (α • h)⟩
    have hφ_ae : (c_p⁻¹ • (ψ : AddCircle (2 * Real.pi) → ℝ)) =ᵐ[AddCircle.haarAddCircle] φ := by
      refine (ae_volume_iff_haar _).mp ?_
      filter_upwards [coeFn_circleLpVolumeEquivHaar_symm p ψ] with x hx
      rw [Pi.smul_apply, smul_eq_mul, hx, Real.rpow_neg Real.two_pi_pos.le]
    have hf_ae : (c_p⁻¹ • (h : AddCircle (2 * Real.pi) → ℝ)) =ᵐ[AddCircle.haarAddCircle] f := by
      have hsymm := (ae_volume_iff_haar _).mp (coeFn_circleLpVolumeEquivHaar_symm q (α • h))
      filter_upwards [hsymm, Lp.coeFn_smul α h] with x h1 h2
      rw [Pi.smul_apply, smul_eq_mul, h1, h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      congr 1
      dsimp [α, c_p, c_q]
      rw [← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos]
      congr 1; ring
    exact (hmult.smul c_p⁻¹).congr_ae hφ_ae hf_ae

/-- Convexity of `multiplierClass` (`1 ≤ p`, `1 ≤ q`). -/
theorem convex_multiplierClass (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Convex ℝ (multiplierClass lam β p q) := by
  have heq : multiplierClass lam β p q =
      (circleLpVolumeEquivHaar q).symm ''
        (((2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)) • multiplierClassHaar lam β p q) := by
    rw [← multiplierClass_eq_haar_bridge]
    ext f; simp only [Set.mem_image]
    exact ⟨fun hf ↦ ⟨circleLpVolumeEquivHaar q f, ⟨f, hf, rfl⟩,
      (circleLpVolumeEquivHaar q).symm_apply_apply f⟩,
      by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; simpa using hg⟩
  rw [heq]
  exact ((convex_multiplierClassHaar lam β p q).smul _).linear_image
    (circleLpVolumeEquivHaar q).symm.toLinearEquiv.toLinearMap

/-- Transfer of `preabsoluteLinearWidth` from `multiplierClass` (Lebesgue `volume`) to
`multiplierClassHaar` (`AddCircle.haarAddCircle`) when `multiplierClassHaar` is bounded. -/
theorem preabsoluteLinearWidth_multiplierClass_eq_haar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q)) (n m : ℕ) :
    preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m =
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) *
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
  have hc_pos : 0 < (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [← preabsoluteLinearWidth_image_linearIsometryEquiv (circleLpVolumeEquivHaar q),
    multiplierClass_eq_haar_bridge, preabsoluteLinearWidth_smul _ hbdd, abs_of_pos hc_pos]

/-- Transfer of `Metric.setGelfandWidth` from `multiplierClass` to `multiplierClassHaar`. -/
theorem gelfandWidth_multiplierClass_eq_haar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q)) (n : ℕ) :
    Metric.setGelfandWidth ℝ (multiplierClass lam β p q) n =
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) *
        Metric.setGelfandWidth ℝ (multiplierClassHaar lam β p q) n := by
  have hc_pos : 0 < (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [← gelfandWidth_image_linearIsometryEquiv (circleLpVolumeEquivHaar q),
    multiplierClass_eq_haar_bridge, Metric.setGelfandWidth_smul _ hbdd,
    Real.norm_of_nonneg hc_pos.le]

/-- Transfer of `Metric.linearWidth` from `multiplierClass` to `multiplierClassHaar`. -/
theorem linearWidth_multiplierClass_eq_haar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q)) (n : ℕ) :
    Metric.linearWidth ℝ (multiplierClass lam β p q) n =
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) *
        Metric.linearWidth ℝ (multiplierClassHaar lam β p q) n := by
  have hc_pos : 0 < (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [← Metric.linearWidth_image_linearIsometryEquiv (circleLpVolumeEquivHaar q),
    multiplierClass_eq_haar_bridge, Metric.linearWidth_smul _ hbdd, Real.norm_of_nonneg hc_pos.le]

/-- Transfer of `Metric.kolmogorovWidth` from `multiplierClass` to `multiplierClassHaar`. -/
theorem kolmogorovWidth_multiplierClass_eq_haar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q)) (n : ℕ) :
    Metric.kolmogorovWidth ℝ (multiplierClass lam β p q) n =
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) *
        Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β p q) n := by
  have hc_pos : 0 < (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [← kolmogorovWidth_image_linearIsometryEquiv (circleLpVolumeEquivHaar q),
    multiplierClass_eq_haar_bridge, Metric.kolmogorovWidth_smul _ hbdd,
    Real.norm_of_nonneg hc_pos.le]

/-- Transfer of `Metric.absoluteLinearWidth` from `multiplierClass` to `multiplierClassHaar`. -/
theorem absoluteLinearWidth_multiplierClass_eq_haar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q)) (n : ℕ) :
    Metric.absoluteLinearWidth ℝ (multiplierClass lam β p q) n =
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) *
        Metric.absoluteLinearWidth ℝ (multiplierClassHaar lam β p q) n := by
  have hc_pos : 0 < (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [← Metric.absoluteLinearWidth_image_linearIsometryEquiv (circleLpVolumeEquivHaar q),
    multiplierClass_eq_haar_bridge, Metric.absoluteLinearWidth_smul _ hbdd,
    Real.norm_of_nonneg hc_pos.le]

/-- Normalized periodic real convolution `(1 / π) * ∫ y, K(x - y) * φ(y) dy` on Lebesgue `volume`
(`main.tex:236-240`, accounting for the `(1 / π)` Fourier normalization in `main.tex:205-210`). -/
noncomputable def circleVolumeConv (K φ : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) : ℝ :=
  (1 / Real.pi) * ∫ y : AddCircle (2 * Real.pi), K (x - y) * φ y ∂volume

/-- Unapplied definitional formula for `circleVolumeConv`. -/
theorem circleVolumeConv_def (K φ : AddCircle (2 * Real.pi) → ℝ) :
    circleVolumeConv K φ =
      fun x ↦ (1 / Real.pi) * ∫ y : AddCircle (2 * Real.pi), K (x - y) * φ y ∂volume := by rfl

@[simp]
theorem circleVolumeConv_apply (K φ : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleVolumeConv K φ x =
      (1 / Real.pi) * ∫ y : AddCircle (2 * Real.pi), K (x - y) * φ y ∂volume := by rfl

/-- Exact bridge between `circleVolumeConv` and `AddCircle.circleConv` on Haar measure:
`circleVolumeConv K φ x = 2 * (AddCircle.circleConv (K · : ℂ) (φ · : ℂ) x).re`. -/
theorem circleVolumeConv_eq_two_mul_re_circleConv (K φ : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleVolumeConv K φ x =
      2 * (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) x).re := by
  rw [circleVolumeConv_apply, AddCircle.circleConv_eq_swap]
  have hre : (∫ y : AddCircle (2 * Real.pi),
        (K (x - y) : ℂ) • (φ y : ℂ) ∂AddCircle.haarAddCircle).re =
      ∫ y : AddCircle (2 * Real.pi), K (x - y) * φ y ∂AddCircle.haarAddCircle := by
    by_cases hint : Integrable (fun y : AddCircle (2 * Real.pi) ↦ K (x - y) * φ y)
        AddCircle.haarAddCircle
    · have hintC : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          (K (x - y) : ℂ) • (φ y : ℂ)) AddCircle.haarAddCircle := by
        simpa [smul_eq_mul] using (Complex.ofRealCLM.integrable_comp hint)
      simpa [smul_eq_mul] using (Complex.reCLM.integral_comp_comm hintC).symm
    · have hnotC : ¬ Integrable (fun y : AddCircle (2 * Real.pi) ↦
          (K (x - y) : ℂ) • (φ y : ℂ)) AddCircle.haarAddCircle := fun hC ↦
        hint (by simpa [smul_eq_mul] using Complex.reCLM.integrable_comp hC)
      rw [integral_undef hint, integral_undef hnotC, Complex.zero_re]
  rw [hre, AddCircle.integral_haarAddCircle, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Complexification of `circleVolumeConv K φ` equals `2 • AddCircle.circleConv` when `K` and `φ`
are integrable on `volume`. -/
theorem ofReal_circleVolumeConv {K φ : AddCircle (2 * Real.pi) → ℝ}
    (hK : Integrable K volume) (hφ : Integrable φ volume) :
    (fun x : AddCircle (2 * Real.pi) ↦ (circleVolumeConv K φ x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (2 : ℂ) * AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) x := by
  have hKh : Integrable (fun y ↦ (K y : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp (integrable_haarAddCircle_real_iff.mpr hK)
  have hφh : Integrable (fun y ↦ (φ y : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp (integrable_haarAddCircle_real_iff.mpr hφ)
  filter_upwards [AddCircle.ae_integrable_circleConv_slice hKh hφh] with x hx
  rw [circleVolumeConv_eq_two_mul_re_circleConv]
  have him0 : (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) x).im = 0 := by
    rw [AddCircle.circleConv_apply]
    have hc := (Complex.imCLM.integral_comp_comm hx).symm
    change (∫ y : AddCircle (2 * Real.pi), (K y : ℂ) • (φ (x - y) : ℂ)
        ∂AddCircle.haarAddCircle).im = _ at hc
    rw [hc]; simp [smul_eq_mul, Complex.mul_im]
  exact Complex.ext (by simp) (by
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, him0, mul_zero])

/-- $L_1$-kernel convolution theorem (`main.tex:228-240`): if an integrable kernel `K` has Fourier
coefficients matching $\sum_{k=1}^\infty \lambda(k) \cos(kx - \beta\pi/2)$ (namely
`a_0(K) = 0`, `a_k(K) = λ(k) cos(βπ/2)`, and `b_k(K) = λ(k) sin(βπ/2)` for `k ≥ 1`), then for every
integrable `φ`, `circleVolumeConv K φ` is integrable and satisfies
`IsShiftedMultiplierOf lam β φ (circleVolumeConv K φ)`. -/
theorem isShiftedMultiplierOf_circleVolumeConv {lam : ℕ → ℝ} {β : ℝ}
    {K φ : AddCircle (2 * Real.pi) → ℝ} (hK : Integrable K volume) (hφ : Integrable φ volume)
    (hK0 : AddCircle.realCosCoeff K 0 = 0)
    (hKcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff K k = lam k * Real.cos (β * Real.pi / 2))
    (hKsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff K k = lam k * Real.sin (β * Real.pi / 2)) :
    Integrable (circleVolumeConv K φ) volume ∧
      IsShiftedMultiplierOf lam β φ (circleVolumeConv K φ) := by
  have hKh : Integrable (fun y ↦ (K y : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp (integrable_haarAddCircle_real_iff.mpr hK)
  have hφh : Integrable (fun y ↦ (φ y : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp (integrable_haarAddCircle_real_iff.mpr hφ)
  have hconv_int : Integrable (circleVolumeConv K φ) volume := by
    rw [← integrable_haarAddCircle_real_iff]
    have h1 := (Complex.reCLM.integrable_comp (AddCircle.integrable_circleConv hKh hφh)).const_mul 2
    exact h1.congr (Eventually.of_forall fun x ↦
      (circleVolumeConv_eq_two_mul_re_circleConv K φ x).symm)
  refine ⟨hconv_int, ?_⟩
  have hfc (k : ℕ) :
      fourierCoeff (fun x ↦ (circleVolumeConv K φ x : ℂ)) (k : ℤ) =
        (2 : ℂ) * fourierCoeff (fun x ↦ (K x : ℂ)) (k : ℤ) *
          fourierCoeff (fun x ↦ (φ x : ℂ)) (k : ℤ) := by
    rw [congr_fun (fourierCoeff_congr_ae (ofReal_circleVolumeConv hK hφ)) (k : ℤ),
      fourierCoeff.const_mul, AddCircle.fourierCoeff_circleConv_mul hKh hφh (k : ℤ), mul_assoc]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [AddCircle.realCosCoeff_def, hfc 0]
    have hK0_re : (fourierCoeff (fun x ↦ (K x : ℂ)) 0).re = 0 := by
      have := hK0; rw [AddCircle.realCosCoeff_def] at this; push_cast at this; linarith
    have hK0_im : (fourierCoeff (fun x ↦ (K x : ℂ)) 0).im = 0 := by
      have := AddCircle.realSinCoeff_zero K
      rw [AddCircle.realSinCoeff_def] at this; push_cast at this; linarith
    have hK0_eq : fourierCoeff (fun x ↦ (K x : ℂ)) 0 = 0 := Complex.ext hK0_re hK0_im
    push_cast; simp [hK0_eq]
  · have hKc := hKcos k hk
    have hKs := hKsin k hk
    rw [AddCircle.realCosCoeff_def] at hKc
    rw [AddCircle.realSinCoeff_def] at hKs
    set zK := fourierCoeff (fun x ↦ (K x : ℂ)) (k : ℤ)
    set zφ := fourierCoeff (fun x ↦ (φ x : ℂ)) (k : ℤ)
    have hzK_re : 2 * zK.re = lam k * Real.cos (β * Real.pi / 2) := hKc
    have hzK_im : -2 * zK.im = lam k * Real.sin (β * Real.pi / 2) := hKs
    constructor
    · rw [AddCircle.realCosCoeff_def, hfc k, AddCircle.realCosCoeff_def, AddCircle.realSinCoeff_def]
      change 2 * ((2 : ℂ) * zK * zφ).re = _
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero,
        add_zero, zero_mul]
      linear_combination (2 * zφ.re) * hzK_re - (-2 * zφ.im) * hzK_im
    · rw [AddCircle.realSinCoeff_def, hfc k, AddCircle.realCosCoeff_def, AddCircle.realSinCoeff_def]
      change -2 * ((2 : ℂ) * zK * zφ).im = _
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero,
        add_zero, zero_mul]
      linear_combination (2 * zφ.re) * hzK_im + (-2 * zφ.im) * hzK_re

/-- Young's convolution membership for `multiplierClass`: if an integrable kernel `K ∈ L_r`
(`1 ≤ r ≤ ∞`, `p⁻¹ + r⁻¹ = 1 + q⁻¹`) represents `(lam, β)`, then every `φ` in the closed unit
ball of `CircleLp p` maps into `multiplierClass lam β p q` via `circleVolumeConv K φ`. -/
theorem circleVolumeConv_mem_multiplierClass {lam : ℕ → ℝ} {β : ℝ} {p q r : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹)
    {K : AddCircle (2 * Real.pi) → ℝ} (hKr : MemLp K r volume)
    (hK0 : AddCircle.realCosCoeff K 0 = 0)
    (hKcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff K k = lam k * Real.cos (β * Real.pi / 2))
    (hKsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff K k = lam k * Real.sin (β * Real.pi / 2))
    {φ : CircleLp p} (hφ1 : ‖φ‖ ≤ 1) :
    ∃ hconv : MemLp (circleVolumeConv K φ) q volume,
      hconv.toLp (circleVolumeConv K φ) ∈ multiplierClass lam β p q := by
  have hKh_r : MemLp (fun y ↦ (K y : ℂ)) r AddCircle.haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' (memLp_haarAddCircle_real_iff.mpr hKr)
  have hφh_p : MemLp (fun y ↦ (φ y : ℂ)) p AddCircle.haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' (memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ))
  have hK_int : Integrable K volume :=
    integrable_haarAddCircle_real_iff.mp ((memLp_haarAddCircle_real_iff.mpr hKr).integrable hr)
  have hφ_int : Integrable φ volume :=
    integrable_haarAddCircle_real_iff.mp
      ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).integrable hp.out)
  have hconv_q_haar : MemLp (circleVolumeConv K φ) q AddCircle.haarAddCircle := by
    change eLpNorm (circleVolumeConv K φ) q AddCircle.haarAddCircle < ∞
    have hbound := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
      (ContinuousLinearMap.lsmul ℂ ℂ) hr hp.out (by rw [add_comm]; exact hpqr)
      hKh_r.aestronglyMeasurable hφh_p.aestronglyMeasurable
    rw [← AddCircle.circleConv_eq_convolution] at hbound
    have hle2 : eLpNorm (circleVolumeConv K φ) q AddCircle.haarAddCircle ≤
        ENNReal.ofReal 2 *
          eLpNorm (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ))) q
            AddCircle.haarAddCircle := by
      rw [funext fun x ↦ circleVolumeConv_eq_two_mul_re_circleConv K φ x,
        show (fun x ↦ 2 * (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) x).re) =
          (2 : ℝ) • fun x ↦ (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) x).re
          from rfl,
        eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg zero_le_two]
      gcongr
      refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun z ↦ by
        change ‖(AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (φ y : ℂ)) z).re‖ ≤ _
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      exact (Complex.reCLM.integrable_comp
        (AddCircle.integrable_circleConv (hKh_r.integrable hr)
          (hφh_p.integrable hp.out))).aestronglyMeasurable
    refine hle2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbound.trans_lt ?_))
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ContinuousLinearMap.opENorm_lsmul_le.trans_lt ENNReal.one_lt_top) hKh_r.eLpNorm_lt_top)
      hφh_p.eLpNorm_lt_top
  have hconv_q : MemLp (circleVolumeConv K φ) q volume :=
    memLp_haarAddCircle_real_iff.mp hconv_q_haar
  refine ⟨hconv_q, φ, hφ1, ?_⟩
  exact (isShiftedMultiplierOf_circleVolumeConv hK_int hφ_int hK0 hKcos hKsin).2.congr_ae
    EventuallyEq.rfl ((eventuallyEq_volume_iff_haar _ _).mp hconv_q.coeFn_toLp.symm)

private lemma eq_of_realCosSinCoeff_circleLp {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] {f g : CircleLp q}
    (h0 : AddCircle.realCosCoeff f 0 = AddCircle.realCosCoeff g 0)
    (hcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff f k = AddCircle.realCosCoeff g k)
    (hsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff f k = AddCircle.realSinCoeff g k) :
    f = g := by
  set c : ℝ := (2 * Real.pi) ^ (1 / q.toReal)
  let fH : CircleHaarLp q := circleLpVolumeEquivHaar q f
  let gH : CircleHaarLp q := circleLpVolumeEquivHaar q g
  have hfH_cos (k : ℕ) : AddCircle.realCosCoeff fH k = c * AddCircle.realCosCoeff f k := by
    rw [AddCircle.realCosCoeff_congr_ae (coeFn_circleLpVolumeEquivHaar q f),
      ← AddCircle.realCosCoeff_smul c (f : AddCircle (2 * Real.pi) → ℝ) k]
    rfl
  have hgH_cos (k : ℕ) : AddCircle.realCosCoeff gH k = c * AddCircle.realCosCoeff g k := by
    rw [AddCircle.realCosCoeff_congr_ae (coeFn_circleLpVolumeEquivHaar q g),
      ← AddCircle.realCosCoeff_smul c (g : AddCircle (2 * Real.pi) → ℝ) k]
    rfl
  have hfH_sin (k : ℕ) : AddCircle.realSinCoeff fH k = c * AddCircle.realSinCoeff f k := by
    rw [AddCircle.realSinCoeff_congr_ae (coeFn_circleLpVolumeEquivHaar q f),
      ← AddCircle.realSinCoeff_smul c (f : AddCircle (2 * Real.pi) → ℝ) k]
    rfl
  have hgH_sin (k : ℕ) : AddCircle.realSinCoeff gH k = c * AddCircle.realSinCoeff g k := by
    rw [AddCircle.realSinCoeff_congr_ae (coeFn_circleLpVolumeEquivHaar q g),
      ← AddCircle.realSinCoeff_smul c (g : AddCircle (2 * Real.pi) → ℝ) k]
    rfl
  have hcosH (k : ℕ) : AddCircle.realCosCoeff fH k = AddCircle.realCosCoeff gH k := by
    rw [hfH_cos, hgH_cos]
    rcases k with _ | k
    · rw [h0]
    · rw [hcos (k + 1) (Nat.succ_pos k)]
  have hsinH (k : ℕ) : AddCircle.realSinCoeff fH k = AddCircle.realSinCoeff gH k := by
    rcases k with _ | k
    · simp [AddCircle.realSinCoeff_zero]
    · rw [hfH_sin, hgH_sin, hsin (k + 1) (Nat.succ_pos k)]
  let fC : Lp ℂ q (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    Complex.ofRealCLM.compLpL q (AddCircle.haarAddCircle (T := 2 * Real.pi)) fH
  let gC : Lp ℂ q (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    Complex.ofRealCLM.compLpL q (AddCircle.haarAddCircle (T := 2 * Real.pi)) gH
  have hfc_nat (k : ℕ) :
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (fH x : ℂ)) (k : ℤ) =
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (gH x : ℂ)) (k : ℤ) := by
    have hc := hcosH k
    have hs := hsinH k
    rw [AddCircle.realCosCoeff_def, AddCircle.realCosCoeff_def] at hc
    rw [AddCircle.realSinCoeff_def, AddCircle.realSinCoeff_def] at hs
    exact Complex.ext (by linarith) (by linarith)
  have hfc_neg (h : AddCircle (2 * Real.pi) → ℝ) (k : ℕ) :
      fourierCoeff (fun x ↦ (h x : ℂ)) (-(k : ℤ)) =
        starRingEnd ℂ (fourierCoeff (fun x ↦ (h x : ℂ)) (k : ℤ)) := by
    simp only [fourierCoeff, smul_eq_mul, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal]
  have hfc_all (m : ℤ) : fourierCoeff fC m = fourierCoeff gC m := by
    have hfC_ae : fourierCoeff fC m =
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (fH x : ℂ)) m :=
      congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL fH)) m
    have hgC_ae : fourierCoeff gC m =
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (gH x : ℂ)) m :=
      congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL gH)) m
    rw [hfC_ae, hgC_ae]
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hfc_nat k
    · rw [hfc_neg fH k, hfc_neg gH k, hfc_nat k]
  have hfCgC : fC = gC := AddCircle.ext_fourierCoeff_Lp hfc_all
  have haeC : (fun x : AddCircle (2 * Real.pi) ↦ (fH x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
      fun x : AddCircle (2 * Real.pi) ↦ (gH x : ℂ) := by
    have h1 : (fun x : AddCircle (2 * Real.pi) ↦ (fH x : ℂ)) =ᵐ[AddCircle.haarAddCircle] fC :=
      (Complex.ofRealCLM.coeFn_compLpL fH).symm
    have h2 : (gC : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x : AddCircle (2 * Real.pi) ↦ (gH x : ℂ) :=
      Complex.ofRealCLM.coeFn_compLpL gH
    rw [hfCgC] at h1
    exact h1.trans h2
  have hfHgH : fH = gH := Lp.ext (haeC.mono fun _ hx ↦ Complex.ofReal_injective hx)
  exact (circleLpVolumeEquivHaar q).injective hfHgH

/-- Exact convolution characterization of `multiplierClass` via an $L_r$ kernel `K`
(`1 ≤ r ≤ ∞`, `p⁻¹ + r⁻¹ = 1 + q⁻¹`): `f ∈ multiplierClass lam β p q` if and only if `f` agrees
a.e. with `circleVolumeConv K φ` for some `φ` in the closed unit ball of `CircleLp p`. -/
theorem mem_multiplierClass_iff_exists_circleVolumeConv {lam : ℕ → ℝ} {β : ℝ} {p q r : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹)
    {K : AddCircle (2 * Real.pi) → ℝ} (hKr : MemLp K r volume)
    (hK0 : AddCircle.realCosCoeff K 0 = 0)
    (hKcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff K k = lam k * Real.cos (β * Real.pi / 2))
    (hKsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff K k = lam k * Real.sin (β * Real.pi / 2))
    (f : CircleLp q) :
    f ∈ multiplierClass lam β p q ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧
        (f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] circleVolumeConv K φ := by
  constructor
  · rintro ⟨φ, hφ1, hmult⟩
    obtain ⟨hconv, _⟩ := circleVolumeConv_mem_multiplierClass hr hpqr hKr hK0 hKcos hKsin hφ1
    refine ⟨φ, hφ1, ?_⟩
    have hK_int : Integrable K volume :=
      integrable_haarAddCircle_real_iff.mp ((memLp_haarAddCircle_real_iff.mpr hKr).integrable hr)
    have hφ_int : Integrable φ volume :=
      integrable_haarAddCircle_real_iff.mp
        ((memLp_haarAddCircle_real_iff.mpr (Lp.memLp φ)).integrable hp.out)
    let g : CircleLp q := hconv.toLp (circleVolumeConv K φ)
    have hg_mult : IsShiftedMultiplierOf lam β φ g :=
      (isShiftedMultiplierOf_circleVolumeConv hK_int hφ_int hK0 hKcos hKsin).2.congr_ae
        EventuallyEq.rfl ((eventuallyEq_volume_iff_haar _ _).mp hconv.coeFn_toLp.symm)
    have hfg : f = g := eq_of_realCosSinCoeff_circleLp
      (hmult.1.trans hg_mult.1.symm)
      (fun k hk ↦ (hmult.2 k hk).1.trans (hg_mult.2 k hk).1.symm)
      (fun k hk ↦ (hmult.2 k hk).2.trans (hg_mult.2 k hk).2.symm)
    rw [hfg]
    exact hconv.coeFn_toLp
  · rintro ⟨φ, hφ1, hae⟩
    obtain ⟨hconv, hmem⟩ := circleVolumeConv_mem_multiplierClass hr hpqr hKr hK0 hKcos hKsin hφ1
    have hfg : f = hconv.toLp (circleVolumeConv K φ) := Lp.ext (hae.trans hconv.coeFn_toLp.symm)
    rwa [hfg]

/-- Convolution characterization of `multiplierClass` in the self-mapping case `q = p` with an
integrable kernel `K : AddCircle (2 * Real.pi) → ℝ`. -/
theorem mem_multiplierClass_self_iff_exists_circleVolumeConv {lam : ℕ → ℝ} {β : ℝ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {K : AddCircle (2 * Real.pi) → ℝ} (hK : Integrable K volume)
    (hK0 : AddCircle.realCosCoeff K 0 = 0)
    (hKcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff K k = lam k * Real.cos (β * Real.pi / 2))
    (hKsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff K k = lam k * Real.sin (β * Real.pi / 2))
    (f : CircleLp p) :
    f ∈ multiplierClass lam β p p ↔
      ∃ φ : CircleLp p, ‖φ‖ ≤ 1 ∧
        (f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] circleVolumeConv K φ :=
  mem_multiplierClass_iff_exists_circleVolumeConv (q := p) (r := 1) le_rfl
    (by rw [inv_one, add_comm p⁻¹ 1]) (memLp_one_iff_integrable.mpr hK) hK0 hKcos hKsin f

end MultiplierClasses

end Papers.arxiv_2402_05475

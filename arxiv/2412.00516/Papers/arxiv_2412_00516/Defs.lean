module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Optimality
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2412_00516.WeightedSpaces
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Variational Functionals, Local $W^{2,\infty}_{\mathrm{loc}}$ Potentials, and Two-Bar Measures

Core variational functionals, local second-order Sobolev potentials, Zolotarev-2 bridges, and
elementary rank-one segment and two-bar grillage measures for *Kantorovich-Rubinstein duality theory
for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under
standard Lean axioms:

1. **Bounded-Hessian potentials and $W^{2,\infty}_{\mathrm{loc}}$**: `HasBoundedHessianNorm`,
   `hasBoundedHessianNorm_spectralSymmNorm_iff`, `HasWeakHessian`, and `MemW2InftyLoc`
   (Notations, line 648; Eq. (1.7), line 422).
2. **Primal, Beckmann, three-marginal OT, and convex-order values**: `hessianDualValueNorm`,
   `hessianKRValue`, `beckmannValueNorm`, `beckmannValue`, `cost3`, `ot3Value`,
   `ConvexDominantSet`, `minVarValue`, `IsConvexC11`, `TwoConvexFeasible`, `dualTwoConvexValue`,
   `diameterBall`, and `diameterBallUnion` (Eqs. (1.7)–(1.10), (1.18), (3.3)).
3. **Elementary segment and two-bar measures**: `rankOneSymm`, `segmentBarMeasure`,
   `twoBarMeasure`, and `basicPointLoad` with `hasDiv2_twoBarMeasure`,
   `beckmannEnergy_twoBarMeasure_le`, and `beckmannEnergy_twoBarMeasure_eq_of_mem_diameterBall`
   (Eqs. (1.14)–(1.16), lines 491–527).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Bounded-Hessian Potentials and Local Sobolev Space $W^{2,\infty}_{\mathrm{loc}}$ -/

section BoundedHessianAndSobolev

/-- Primal admissibility of a $C^{1,1}$ potential $u$ under a symmetric matrix norm $\varrho$:
$u \in C^{1,1}(\mathbb{R}^d)$ with $\varrho(\nabla^2 u(x)) \le 1$ almost everywhere. -/
def HasBoundedHessianNorm {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ (∃ L : ℝ≥0, LipschitzWith L (gradient u)) ∧
    ∀ᵐ x ∂volume, ϱ (hessianMatrix u x) ≤ 1
/-- Definitional unfolding of `HasBoundedHessianNorm`. -/
lemma hasBoundedHessianNorm_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedHessianNorm ϱ u = (ContDiff ℝ 1 u ∧ (∃ L : ℝ≥0, LipschitzWith L (gradient u)) ∧
      ∀ᵐ x ∂volume, ϱ (hessianMatrix u x) ≤ 1) := by rfl
/-- Logical characterization of `HasBoundedHessianNorm`. -/
@[simp, grind =] lemma hasBoundedHessianNorm_iff {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasBoundedHessianNorm ϱ u ↔ ContDiff ℝ 1 u ∧ (∃ L : ℝ≥0, LipschitzWith L (gradient u)) ∧
      ∀ᵐ x ∂volume, ϱ (hessianMatrix u x) ≤ 1 := by rfl

/-- For `ϱ = spectralSymmNorm`, `HasBoundedHessianNorm spectralSymmNorm u` is equivalent to
`MeasureTheory.HasOneLipGrad u`. -/
theorem hasBoundedHessianNorm_spectralSymmNorm_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasBoundedHessianNorm spectralSymmNorm u ↔ MeasureTheory.HasOneLipGrad u := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [hasBoundedHessianNorm_iff, MeasureTheory.hasOneLipGrad_iff]; constructor
  · rintro ⟨hu_c1, ⟨L, hL⟩, hae⟩
    refine ⟨hu_c1, ?_⟩
    have hae_diff : ∀ᵐ y ∂(volume : Measure E), DifferentiableAt ℝ (gradient u) y :=
      hL.ae_differentiableAt
    have hae_op : ∀ᵐ y ∂(volume : Measure E), ‖fderiv ℝ (gradient u) y‖ ≤ 1 := by
      filter_upwards [hae, hae_diff] with y hy hyd
      rwa [spectralSymmNorm_apply, toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hyd] at hy
    have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) (⊤ : TopologicalSpace.Opens E)
        (gradient u) (fderiv ℝ (gradient u)) :=
      hL.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    have hgu_loc : LocallyIntegrable (gradient u) (volume : Measure E) :=
      hL.continuous.locallyIntegrable
    have hfderiv_loc : LocallyIntegrable (fderiv ℝ (gradient u)) (volume : Measure E) :=
      locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
    let φ : ℕ → ContDiffBump (0 : E) :=
      fun n ↦ ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
    let ρ : ℕ → E → ℝ := fun n ↦ (φ n).normed volume
    let gn : ℕ → E → E :=
      fun n ↦ (gradient u) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n)
    have hgn_lip : ∀ n, LipschitzWith 1 (gn n) := fun n ↦ by
      have hρ_smooth : ContDiff ℝ ∞ (ρ n) :=
        contDiff_infty.mpr fun m ↦ (φ n).contDiff_normed (n := m)
      have hρ_cpt : HasCompactSupport (ρ n) := (φ n).hasCompactSupport_normed
      have hfd : ∀ x : E, HasFDerivAt (gn n)
          (((fderiv ℝ (gradient u)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n)) x) x :=
        fun x ↦ hweak.hasFDerivAt_convolution_right hgu_loc hfderiv_loc (ρ n) hρ_smooth hρ_cpt x
          fun _ _ ↦ trivial
      refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hfd x).differentiableAt) fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hfd x).fderiv, convolution_def]
      have hρ_sub_int : Integrable (fun t : E ↦ ρ n (x - t)) volume :=
        (hρ_smooth.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
          (hρ_cpt.comp_homeomorph (Homeomorph.subLeft x))
      calc ‖∫ t : E, ((ContinuousLinearMap.lsmul ℝ ℝ).flip (fderiv ℝ (gradient u) t))
              (ρ n (x - t)) ∂volume‖
          ≤ ∫ t : E, ‖ρ n (x - t) • fderiv ℝ (gradient u) t‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : E, ρ n (x - t) ∂volume := by
            refine integral_mono_ae
              ((hρ_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
                hfderiv_loc hρ_smooth.continuous x).integrable.norm)
              hρ_sub_int (hae_op.mono fun t ht ↦ ?_)
            dsimp only; rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed _)]
            exact mul_le_of_le_one_right ((φ n).nonneg_normed _) ht
        _ = 1 := by rw [integral_sub_left_eq_self (ρ n) volume x]; exact (φ n).integral_normed
    have hr_tend : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hgn_tend : ∀ z : E, Tendsto (fun n ↦ gn n z) atTop (𝓝 (gradient u z)) := fun z ↦ by
      have heq : (fun n ↦ gn n z) =
          fun n ↦ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u) z :=
        funext fun n ↦ by simp [gn, ρ, convolution_flip]
      rw [heq]
      exact ContDiffBump.convolution_tendsto_right_of_continuous hr_tend hL.continuous z
    exact LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto ((hgn_tend x).dist (hgn_tend y))
      (Eventually.of_forall fun n ↦ (hgn_lip n).dist_le_mul x y)
  · rintro ⟨hu_c1, hlip1⟩
    refine ⟨hu_c1, ⟨1, hlip1⟩, ?_⟩
    filter_upwards [hlip1.ae_differentiableAt (μ := volume)] with x hx
    rw [spectralSymmNorm_apply, toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hx]
    simpa using norm_fderiv_le_of_lipschitz ℝ hlip1 (x₀ := x)

/-- Predicate stating that $u \in W^{2,\infty}_{\mathrm{loc}}(\mathbb{R}^d)$ has weak gradient $V$
and weak symmetric Hessian $H$: $u, V, H$ are locally essentially bounded on every compact set,
$V$ represents the weak derivative of $u$, and $H$ represents the weak derivative of $V$. -/
def HasWeakHessian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      MemLp u ∞ (volume.restrict K) ∧ MemLp V ∞ (volume.restrict K) ∧
        MemLp H ∞ (volume.restrict K)) ∧
    TauCeti.HasWeakFDerivOn volume ⊤ u (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (V x)) ∧
    TauCeti.HasWeakFDerivOn volume ⊤ V
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H x)) ∧
    ∀ᵐ x ∂volume, (H x).IsSymm
/-- Definitional unfolding of `HasWeakHessian`. -/
lemma hasWeakHessian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    HasWeakHessian u V H =
      ((∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          MemLp u ∞ (volume.restrict K) ∧ MemLp V ∞ (volume.restrict K) ∧
            MemLp H ∞ (volume.restrict K)) ∧
        TauCeti.HasWeakFDerivOn volume ⊤ u (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (V x)) ∧
        TauCeti.HasWeakFDerivOn volume ⊤ V
          (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H x)) ∧
        ∀ᵐ x ∂volume, (H x).IsSymm) := by rfl
/-- Logical characterization of `HasWeakHessian`. -/
@[simp, grind =] lemma hasWeakHessian_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    HasWeakHessian u V H ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          MemLp u ∞ (volume.restrict K) ∧ MemLp V ∞ (volume.restrict K) ∧
            MemLp H ∞ (volume.restrict K)) ∧
        TauCeti.HasWeakFDerivOn volume ⊤ u (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (V x)) ∧
        TauCeti.HasWeakFDerivOn volume ⊤ V
          (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (H x)) ∧
        ∀ᵐ x ∂volume, (H x).IsSymm := by rfl

/-- Membership in the local Sobolev space $W^{2,\infty}_{\mathrm{loc}}(\mathbb{R}^d)$. -/
def MemW2InftyLoc {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ V H, HasWeakHessian u V H
/-- Definitional unfolding of `MemW2InftyLoc`. -/
lemma memW2InftyLoc_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemW2InftyLoc u = ∃ V H, HasWeakHessian u V H := by rfl
/-- Logical characterization of `MemW2InftyLoc`. -/
@[simp, grind =] lemma memW2InftyLoc_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemW2InftyLoc u ↔ ∃ V H, HasWeakHessian u V H := by rfl

/-- Almost-everywhere uniqueness of the weak gradient and weak Hessian in `HasWeakHessian`. -/
theorem HasWeakHessian.ae_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h₁ : HasWeakHessian u V₁ H₁) (h₂ : HasWeakHessian u V₂ H₂) :
    V₁ =ᵐ[volume] V₂ ∧ H₁ =ᵐ[volume] H₂ := by
  have hV_dual := h₁.2.1.ae_eq h₂.2.1
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hV_dual
  have hV : V₁ =ᵐ[volume] V₂ :=
    hV_dual.mono fun x hx ↦ (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective hx
  have hH_clm := (h₁.2.2.1.congr_ae (ae_restrict_of_ae hV)).ae_eq h₂.2.2.1
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hH_clm
  exact ⟨hV, hH_clm.mono fun x hx ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective hx⟩

private lemma aestronglyMeasurable_finset_sum_matrix {α ι : Type*} [MeasurableSpace α] {d : ℕ}
    (s : Finset ι) {f : ι → α → Matrix (Fin d) (Fin d) ℝ} {μ : Measure α}
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Every $C^{1,1}$ potential ($u \in C^1$ with Lipschitz gradient) belongs to
$W^{2,\infty}_{\mathrm{loc}}$ with weak gradient `gradient u` and weak Hessian `hessianMatrix u`. -/
theorem hasWeakHessian_of_contDiff_one_lipschitz {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {L : ℝ≥0} (hL : LipschitzWith L (gradient u)) :
    HasWeakHessian u (gradient u) (hessianMatrix u) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hae_diff : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (gradient u) x :=
    hL.ae_differentiableAt
  have hweak_g : TauCeti.HasWeakFDerivOn (volume : Measure E) (⊤ : TopologicalSpace.Opens E)
      (gradient u) (fderiv ℝ (gradient u)) :=
    hL.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hae_clm :
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix u x)) =ᵐ[volume]
        fderiv ℝ (gradient u) :=
    hae_diff.mono fun x hx ↦ toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hx
  have hae_symm : ∀ᵐ x ∂(volume : Measure E), (hessianMatrix u x).IsSymm := by
    filter_upwards [hae_diff] with x hx
    have hfd_eq : fderiv ℝ u = (toDual ℝ E) ∘ gradient u := funext fun _ ↦ toDual_gradient.symm
    exact isSymm_hessianMatrix_of_differentiableAt hu_diff
      (hfd_eq ▸ (toDual ℝ E).differentiableAt.comp x hx)
  have hfderiv_loc : LocallyIntegrable (fderiv ℝ (gradient u)) (volume : Measure E) :=
    locallyIntegrableOn_univ.mp hweak_g.locallyIntegrableOn_deriv
  let H_rep : E → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    ∑ i : Fin d, ∑ j : Fin d,
      ((fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)) i) • Matrix.single i j (1 : ℝ)
  have hH_ae_eq : hessianMatrix u =ᵐ[volume] H_rep := by
    filter_upwards [hae_clm] with x hx; ext p q
    have hentry : hessianMatrix u x p q =
        (fderiv ℝ (gradient u) x (EuclideanSpace.single q 1)) p := by
      rw [← hx]; simp [Matrix.mulVec, dotProduct]
    simp only [H_rep, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simpa using hentry
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hi; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hH_aesm : AEStronglyMeasurable (hessianMatrix u) (volume : Measure E) := by
    refine (aestronglyMeasurable_finset_sum_matrix Finset.univ fun i _ ↦
      aestronglyMeasurable_finset_sum_matrix Finset.univ fun j _ ↦ ?_).congr hH_ae_eq.symm
    let evj : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)
    let pri := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i
    exact ((pri.continuous.comp evj.continuous).comp_aestronglyMeasurable
      hfderiv_loc.aestronglyMeasurable).smul_const (Matrix.single i j (1 : ℝ))
  let C_H : ℝ := ∑ i : Fin d, ∑ j : Fin d, (L : ℝ) * ‖Matrix.single i j (1 : ℝ)‖
  have hH_norm_ae : ∀ᵐ x ∂(volume : Measure E), ‖hessianMatrix u x‖ ≤ C_H := by
    filter_upwards [hH_ae_eq] with x hx; rw [hx]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have hij : |(fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)) i| ≤ L := by
      rw [← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)) i‖
          ≤ ‖fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ (gradient u) x‖ * ‖(EuclideanSpace.single j 1 : E)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L : ℝ) * 1 := by
            rw [EuclideanSpace.orthonormal_single.1 j]
            exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x))
              zero_le_one
        _ = L := mul_one _
    exact mul_le_mul_of_nonneg_right hij (norm_nonneg _)
  refine ⟨fun K hK ↦ ⟨?_, ?_, ?_⟩, ?_, hweak_g.congr_ae_deriv (ae_restrict_of_ae hae_clm.symm),
    hae_symm⟩
  · obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn hu_c1.continuous.continuousOn
    exact memLp_top_of_bound hu_c1.continuous.aestronglyMeasurable Cu
      ((ae_restrict_mem hK.measurableSet).mono hCu)
  · obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hL.continuous.continuousOn
    exact memLp_top_of_bound hL.continuous.aestronglyMeasurable Cg
      ((ae_restrict_mem hK.measurableSet).mono hCg)
  · exact memLp_top_of_bound (hH_aesm.mono_measure Measure.restrict_le_self) C_H
      (ae_restrict_of_ae hH_norm_ae)
  · exact (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := (⊤ : TopologicalSpace.Opens E)) hu_c1.contDiffOn).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by ext; rfl)

/-- Every $C^{1,1}$ potential belongs to `MemW2InftyLoc`. -/
theorem memW2InftyLoc_of_contDiff_one_lipschitz {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {L : ℝ≥0} (hL : LipschitzWith L (gradient u)) :
    MemW2InftyLoc u :=
  ⟨gradient u, hessianMatrix u, hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL⟩
/-- Every `MeasureTheory.HasOneLipGrad` potential satisfies
`HasWeakHessian u (gradient u) (hessianMatrix u)`. -/
theorem hasWeakHessian_of_hasOneLipGrad {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MeasureTheory.HasOneLipGrad u) :
    HasWeakHessian u (gradient u) (hessianMatrix u) :=
  have hu' := MeasureTheory.hasOneLipGrad_iff.mp hu
  hasWeakHessian_of_contDiff_one_lipschitz hu'.1 hu'.2
/-- Every `MeasureTheory.HasOneLipGrad` potential belongs to `MemW2InftyLoc`. -/
theorem memW2InftyLoc_of_hasOneLipGrad {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MeasureTheory.HasOneLipGrad u) : MemW2InftyLoc u :=
  ⟨gradient u, hessianMatrix u, hasWeakHessian_of_hasOneLipGrad hu⟩

end BoundedHessianAndSobolev

/-! ### 2. Variational Problem Values and Zolotarev-2 Bridges -/

section VariationalProblems

/-- Primal supremum $\mathcal{I}_\varrho(f) = \sup \{ \langle u, f \rangle : u \in C^{1,1},\;
\varrho(\nabla^2 u) \le 1\text{ a.e.} \}$ under a general symmetric matrix norm $\varrho$. -/
noncomputable def hessianDualValueNorm {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (f : FirstOrderLoad d) : ℝ :=
  sSup { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u }
/-- Definitional unfolding of `hessianDualValueNorm`. -/
lemma hessianDualValueNorm_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ) (f : FirstOrderLoad d) :
    hessianDualValueNorm ϱ f =
      sSup { r : ℝ | ∃ u, HasBoundedHessianNorm ϱ u ∧ r = f.eval u } := by rfl

/-- Second-order Kantorovich–Rubinstein primal value $\mathcal{I}(f) =
\sup \{ \langle u, f \rangle : u \in C^{1,1}(\mathbb{R}^d),\; \mathrm{Lip}(\nabla u) \le 1 \}$. -/
noncomputable def hessianKRValue {d : ℕ} (f : FirstOrderLoad d) : ℝ :=
  sSup { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧ r = f.eval u }
/-- Definitional unfolding of `hessianKRValue`. -/
lemma hessianKRValue_def {d : ℕ} (f : FirstOrderLoad d) :
    hessianKRValue f = sSup { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧ r = f.eval u } := by rfl

/-- For `spectralSymmNorm`, `hessianDualValueNorm` coincides with `hessianKRValue`. -/
theorem hessianDualValueNorm_spectralSymmNorm {d : ℕ} (f : FirstOrderLoad d) :
    hessianDualValueNorm spectralSymmNorm f = hessianKRValue f := by
  rw [hessianDualValueNorm_def, hessianKRValue_def]
  congr 1; ext r; simp_rw [hasBoundedHessianNorm_spectralSymmNorm_iff]

/-- For equal-mean probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
`hessianKRValue (FirstOrderLoad.ofMeasure μ ν)` equals `MeasureTheory.zolotarev2Dist μ ν`. -/
theorem hessianKRValue_ofMeasure_eq_zolotarev2Dist {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = MeasureTheory.zolotarev2Dist μ ν := by
  have hfin : MeasureTheory.zolotarev2EDist μ ν ≠ ⊤ :=
    MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean
  obtain ⟨u₀, hu₀, hval₀⟩ := MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq hμ hν hmean
  have hgreat : IsGreatest
      { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧ r = (FirstOrderLoad.ofMeasure μ ν).eval u }
      (MeasureTheory.zolotarev2Dist μ ν) :=
    ⟨⟨u₀, hu₀, by rw [FirstOrderLoad.eval_ofMeasure (hu₀.integrable hμ) (hu₀.integrable hν),
      hval₀]⟩, fun r ⟨u, hu, hr⟩ ↦ by
      rw [hr, FirstOrderLoad.eval_ofMeasure (hu.integrable hμ) (hu.integrable hν)]
      exact MeasureTheory.integral_sub_le_zolotarev2Dist hu hfin⟩
  rw [hessianKRValue_def]; exact hgreat.csSup_eq

/-- Second-order Beckmann infimum $\mathcal{I}'_\varrho(f) = \inf \{ \int \varrho^0(\sigma) :
\mathrm{div}^2 \sigma = f \}$ under a general symmetric matrix norm $\varrho$. -/
noncomputable def beckmannValueNorm {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (f : FirstOrderLoad d) : ℝ :=
  sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ r = goffmanSerrinIntegral (symmPolarNorm ϱ) σ }
/-- Definitional unfolding of `beckmannValueNorm`. -/
lemma beckmannValueNorm_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ) (f : FirstOrderLoad d) :
    beckmannValueNorm ϱ f =
      sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ r = goffmanSerrinIntegral (symmPolarNorm ϱ) σ } := by rfl

/-- Second-order nuclear-norm Beckmann infimum $\mathcal{I}'(f) = \inf \{ \int \varrho^0(\sigma) :
\mathrm{div}^2 \sigma = f \}$. -/
noncomputable def beckmannValue {d : ℕ} (f : FirstOrderLoad d) : ℝ :=
  sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ r = beckmannEnergy σ }
/-- Definitional unfolding of `beckmannValue`. -/
lemma beckmannValue_def {d : ℕ} (f : FirstOrderLoad d) :
    beckmannValue f = sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ r = beckmannEnergy σ } := by rfl

/-- On any matrix measure `σ`, `goffmanSerrinIntegral (symmPolarNorm spectralSymmNorm) σ` equals
`beckmannEnergy σ`. -/
theorem goffmanSerrinIntegral_symmPolarNorm_spectralSymmNorm {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    goffmanSerrinIntegral (symmPolarNorm spectralSymmNorm) σ = beckmannEnergy σ := by
  rw [goffmanSerrinIntegral_def, beckmannEnergy_def, goffmanSerrinIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    symmPolarNorm_spectralSymmNorm (isSymm_matrixRNDeriv σ _ x))

/-- For `ϱ = spectralSymmNorm`, `beckmannValueNorm` coincides with `beckmannValue`. -/
theorem beckmannValueNorm_spectralSymmNorm {d : ℕ} (f : FirstOrderLoad d) :
    beckmannValueNorm spectralSymmNorm f = beckmannValue f := by
  rw [beckmannValueNorm_def, beckmannValue_def]
  congr 1; ext r; simp_rw [goffmanSerrinIntegral_symmPolarNorm_spectralSymmNorm]

/-- Three-point quadratic cost $c(x, y, z) = \frac{1}{2}(\|z - x\|^2 + \|z - y\|^2)$. -/
noncomputable def cost3 {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2
/-- Definitional unfolding of `cost3`. -/
lemma cost3_def {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    cost3 x y z = (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2 := by rfl
/-- Pointwise evaluation of `cost3`. -/
@[simp, grind =] lemma cost3_apply {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    cost3 x y z = (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2 := by rfl
/-- Nonnegativity of `cost3`. -/
lemma cost3_nonneg {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) : 0 ≤ cost3 x y z := by
  rw [cost3_apply]; positivity
/-- Integration of `cost3` against a three-plan `π` agrees with `MeasureTheory.threePointCost π`. -/
theorem integral_cost3_eq_threePointCost {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) :
    (∫ p, cost3 p.1 p.2.1 p.2.2 ∂π) = MeasureTheory.threePointCost π := by
  rw [MeasureTheory.threePointCost_def]; rfl

/-- Three-marginal equilibrium optimal transport value $\mathcal{J}(\mu, \nu) =
\inf \{ \iiint c(x,y,z)\,\mathrm{d}\pi : \pi \in \Sigma(\mu, \nu) \}$. -/
noncomputable def ot3Value {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { r : ℝ | ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
    r = MeasureTheory.threePointCost π }
/-- Definitional unfolding of `ot3Value`. -/
lemma ot3Value_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ot3Value μ ν = sInf { r : ℝ | ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
      r = MeasureTheory.threePointCost π } := by rfl

/-- Admissible set $\mathcal{A}(\mu, \nu) = \{ \rho \in \mathcal{P}_2(\mathbb{R}^d) :
\rho \succeq_c \mu,\; \rho \succeq_c \nu \}$ of common convex-order dominants. -/
def ConvexDominantSet {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  { ρ | IsProbabilityMeasure ρ ∧
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ ∧
    ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ }
/-- Definitional unfolding of `ConvexDominantSet`. -/
lemma convexDominantSet_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ConvexDominantSet μ ν = { ρ | IsProbabilityMeasure ρ ∧
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ ∧
      ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ } := by rfl
/-- Membership characterization for `ConvexDominantSet`. -/
@[simp, grind =] lemma mem_convexDominantSet_iff {d : ℕ}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))} :
    ρ ∈ ConvexDominantSet μ ν ↔ IsProbabilityMeasure ρ ∧
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ ∧
      ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ := by rfl

/-- Minimal-variance value $\mathcal{V}(\mu, \nu) = \inf \{ \mathrm{Var}(\rho) :
\rho \in \mathcal{A}(\mu, \nu) \}$ under convex-order dominance. -/
noncomputable def minVarValue {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (MeasureTheory.measureVariance '' ConvexDominantSet μ ν)
/-- Definitional unfolding of `minVarValue`. -/
lemma minVarValue_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    minVarValue μ ν = sInf (MeasureTheory.measureVariance '' ConvexDominantSet μ ν) := by rfl

/-- Class $\mathcal{K}$ of globally convex $C^{1,1}$ functions on $\mathbb{R}^d$. -/
def IsConvexC11 {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ ∃ L : ℝ≥0, LipschitzWith L (gradient φ)
/-- Definitional unfolding of `IsConvexC11`. -/
lemma isConvexC11_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexC11 φ =
      (ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ ∃ L : ℝ≥0, LipschitzWith L (gradient φ)) := by rfl
/-- Logical characterization of `IsConvexC11`. -/
@[simp, grind =] lemma isConvexC11_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConvexC11 φ ↔
      ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ ∃ L : ℝ≥0, LipschitzWith L (gradient φ) := by rfl

/-- Feasible class $\mathcal{F}_{z_0}$ of pairs $(\varphi, \psi)$ of convex $C^{1,1}$ functions
satisfying $\varphi(z) + \psi(z) \le \|z - z_0\|^2$ for all $z \in \mathbb{R}^d$. -/
def TwoConvexFeasible {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d))
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsConvexC11 φ ∧ IsConvexC11 ψ ∧ ∀ z, φ z + ψ z ≤ ‖z - z₀‖ ^ 2
/-- Definitional unfolding of `TwoConvexFeasible`. -/
lemma twoConvexFeasible_def {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d))
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    TwoConvexFeasible z₀ φ ψ =
      (IsConvexC11 φ ∧ IsConvexC11 ψ ∧ ∀ z, φ z + ψ z ≤ ‖z - z₀‖ ^ 2) := by rfl
/-- Logical characterization of `TwoConvexFeasible`. -/
@[simp, grind =] lemma twoConvexFeasible_iff {d : ℕ} {z₀ : EuclideanSpace ℝ (Fin d)}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} :
    TwoConvexFeasible z₀ φ ψ ↔
      IsConvexC11 φ ∧ IsConvexC11 ψ ∧ ∀ z, φ z + ψ z ≤ ‖z - z₀‖ ^ 2 := by rfl

/-- Dual two-convex maximization value $\mathcal{V}'(\mu, \nu) = \sup \{ \int \varphi\,\mathrm{d}\mu
+ \int \psi\,\mathrm{d}\nu : (\varphi, \psi) \in \mathcal{F}_{[\mu]} \}$. -/
noncomputable def dualTwoConvexValue {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup { r : ℝ | ∃ φ ψ, TwoConvexFeasible (MeasureTheory.measureMean μ) φ ψ ∧
    r = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν }
/-- Definitional unfolding of `dualTwoConvexValue`. -/
lemma dualTwoConvexValue_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    dualTwoConvexValue μ ν =
      sSup { r : ℝ | ∃ φ ψ, TwoConvexFeasible (MeasureTheory.measureMean μ) φ ψ ∧
        r = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν } := by rfl

/-- Closed diameter ball $B\bigl(\frac{x + y}{2}, \frac{\|x - y\|}{2}\bigr)$ spanned by $x, y$. -/
noncomputable def diameterBall {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall ((2 : ℝ)⁻¹ • (x + y)) (‖x - y‖ / 2)
/-- Definitional unfolding of `diameterBall`. -/
lemma diameterBall_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    diameterBall x y = Metric.closedBall ((2 : ℝ)⁻¹ • (x + y)) (‖x - y‖ / 2) := by rfl
/-- Thales-circle characterization: $z \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$ iff
$\langle x - z, y - z \rangle \le 0$. -/
theorem mem_diameterBall_iff_inner_nonpos {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} :
    z ∈ diameterBall x y ↔ ⟪x - z, y - z⟫ ≤ 0 := by
  rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hid1 : 4 * ‖z - (2 : ℝ)⁻¹ • (x + y)‖ ^ 2 =
      ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 + 2 * ⟪x - z, y - z⟫ := by
    have h2 : (2 : ℝ) • (z - (2 : ℝ)⁻¹ • (x + y)) = -((x - z) + (y - z)) := by
      rw [smul_sub, smul_smul]; norm_num; module
    have hn : ‖(2 : ℝ) • (z - (2 : ℝ)⁻¹ • (x + y))‖ ^ 2 = 4 * ‖z - (2 : ℝ)⁻¹ • (x + y)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; ring
    rw [← hn, h2, norm_neg, norm_add_sq_real]; ring
  have hid2 : ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ := by
    rw [show x - y = (x - z) - (y - z) by abel, norm_sub_sq_real]; ring
  constructor <;> intro h <;> nlinarith [hid1, hid2]

/-- Diameter-ball union $\mathcal{B}(A, B) = \bigcup_{(x, y) \in A \times B}
B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$. -/
noncomputable def diameterBallUnion {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x ∈ A, ⋃ y ∈ B, diameterBall x y
/-- Definitional unfolding of `diameterBallUnion`. -/
lemma diameterBallUnion_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    diameterBallUnion A B = ⋃ x ∈ A, ⋃ y ∈ B, diameterBall x y := by rfl
/-- Membership characterization for `diameterBallUnion`. -/
@[simp, grind =] lemma mem_diameterBallUnion_iff {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ diameterBallUnion A B ↔ ∃ x ∈ A, ∃ y ∈ B, z ∈ diameterBall x y := by
  simp [diameterBallUnion_def]

end VariationalProblems

/-! ### 3. Elementary Rank-One Segment and Two-Bar Measures -/

section ElementaryBarMeasures

/-- Rank-one symmetric matrix $v \otimes v$ associated with a vector $v \in \mathbb{R}^d$. -/
def rankOneSymm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (fun i ↦ v i) (fun i ↦ v i)
/-- Definitional unfolding of `rankOneSymm`. -/
lemma rankOneSymm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    rankOneSymm v = Matrix.vecMulVec (fun i ↦ v i) (fun i ↦ v i) := by rfl
/-- Entrywise evaluation of `rankOneSymm`. -/
@[simp, grind =] lemma rankOneSymm_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rankOneSymm v i j = v i * v j := by rfl
/-- `rankOneSymm v` is symmetric. -/
theorem isSymm_rankOneSymm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : (rankOneSymm v).IsSymm := by
  ext i j; simp [mul_comm]
/-- `rankOneSymm v` is positive semidefinite. -/
theorem posSemidef_rankOneSymm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (rankOneSymm v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_rankOneSymm v)) fun w ↦ ?_
  have hsq : star w ⬝ᵥ (rankOneSymm v *ᵥ w) = (∑ i : Fin d, w i * v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, rankOneSymm_apply, Pi.star_apply, star_trivial, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq]; positivity
/-- Nuclear norm of `rankOneSymm v` equals `‖v‖ ^ 2`. -/
@[simp] theorem nuclearNorm_rankOneSymm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.nuclearNorm (rankOneSymm v) = ‖v‖ ^ 2 := by
  rw [rankOneSymm_def, Matrix.nuclearNorm_vecMulVec]
  have heq : WithLp.toLp 2 (fun i : Fin d ↦ v i) = v := rfl
  rw [heq, sq]

/-- Restriction of $\mathcal{H}^1$ to any compact segment `[a, b]` is a finite Borel measure. -/
theorem isFiniteMeasure_hausdorffMeasure_restrict_segment {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)) := by
  have hfin : (μH[1] : Measure (EuclideanSpace ℝ (Fin d))) (segment ℝ a b) < ⊤ := by
    rw [hausdorffMeasure_segment]; exact edist_lt_top a b
  have : Fact ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))) (segment ℝ a b) < ⊤) := ⟨hfin⟩
  infer_instance

local instance instIsFiniteMeasureHausdorffSegment {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)) :=
  isFiniteMeasure_hausdorffMeasure_restrict_segment a b

/-- **Arc-length pushforward representation of 1D Hausdorff measure on `[a, b]`**: for $a \ne b$,
$\mathcal{H}^1 \mres [a, b]$ equals the pushforward of Lebesgue measure on $[0, \|b - a\|]$ under
the unit-speed isometric parameterization $s \mapsto a + s \frac{b - a}{\|b - a\|}$. -/
theorem hausdorffMeasure_restrict_segment_eq_map {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)) =
      ((volume : Measure ℝ).restrict (Set.Icc 0 ‖b - a‖)).map
        (fun s : ℝ ↦ a + s • (‖b - a‖⁻¹ • (b - a))) := by
  let L : ℝ := ‖b - a‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let e : EuclideanSpace ℝ (Fin d) := L⁻¹ • (b - a)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e, L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ a + s • e
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    dsimp [γ]
    rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, he_norm, mul_one]
  have hγ_img : γ '' Set.Icc 0 L = segment ℝ a b := by
    ext p; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
      let t : ℝ := s / L
      have ht0 : 0 ≤ t := div_nonneg hs0 hL_pos.le
      have ht1 : t ≤ 1 := (div_le_one hL_pos).mpr hsL
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
      dsimp [γ, e, t]; ext i; simp [div_eq_mul_inv]; ring
    · rintro ⟨u, v, _, hv, huv, rfl⟩
      refine ⟨v * L, ⟨mul_nonneg hv hL_pos.le, by nlinarith⟩, ?_⟩
      have hu_eq : u = 1 - v := by linarith
      subst hu_eq; dsimp [γ, e]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one, sub_smul, one_smul, smul_sub]
      abel
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply hγ_iso.continuous.measurable hA,
    Measure.restrict_apply (hγ_iso.continuous.measurable hA)]
  have hset : A ∩ segment ℝ a b = γ '' (γ ⁻¹' A ∩ Set.Icc 0 L) := by
    rw [← hγ_img]; ext p; simp only [mem_inter_iff, mem_image, mem_preimage]
    exact ⟨fun ⟨hpA, s, hs, hps⟩ ↦ ⟨s, ⟨hps ▸ hpA, hs⟩, hps⟩,
      fun ⟨s, ⟨hsA, hs⟩, hps⟩ ↦ ⟨hps ▸ hsA, s, hs, hps⟩⟩
  rw [hset, hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

private noncomputable def matrixWithDensityᵥ {d : ℕ} (θ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  θ.withDensityᵥ M
private lemma matrixWithDensityᵥ_apply {d : ℕ} {θ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : Integrable M θ) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    matrixWithDensityᵥ θ M s = ∫ ξ in s, M ξ ∂θ := withDensityᵥ_apply hM hs
private lemma matrixEntry_matrixWithDensityᵥ {d : ℕ} {θ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hM : Integrable M θ) (i j : Fin d) :
    (matrixWithDensityᵥ θ M).matrixEntry i j = θ.withDensityᵥ (fun ξ ↦ M ξ i j) :=
  VectorMeasure.matrixEntry_withDensityᵥ hM i j
private lemma beckmannEnergy_matrixWithDensityᵥ {d : ℕ}
    {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : Integrable M θ) (hsymm : ∀ᵐ x ∂θ, (M x).IsSymm) :
    beckmannEnergy (matrixWithDensityᵥ θ M) = ∫ x, Matrix.nuclearNorm (M x) ∂θ :=
  beckmannEnergy_withDensityᵥ hM hsymm
private lemma integrable_cont_segment {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)) := by
  have hK := TauCeti.isCompact_segment ℝ a b
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono hC)

/-- Elementary rank-one segment measure $\sigma^{a, b} =
\frac{b - a}{\|b - a\|} \otimes \frac{b - a}{\|b - a\|}\, \mathcal{H}^1 \mres [a, b]$
(and $0$ if $a = b$). -/
noncomputable def segmentBarMeasure {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  if a = b then 0
  else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)).withDensityᵥ
    (fun _ ↦ rankOneSymm (‖b - a‖⁻¹ • (b - a)))
/-- Definitional unfolding of `segmentBarMeasure`. -/
lemma segmentBarMeasure_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    segmentBarMeasure a b = if a = b then 0
      else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b)).withDensityᵥ
        (fun _ ↦ rankOneSymm (‖b - a‖⁻¹ • (b - a))) := by rfl
private lemma segmentBarMeasure_self {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    segmentBarMeasure a a = 0 := by simp only [segmentBarMeasure_def, ↓reduceIte]; rfl
private lemma segmentBarMeasure_of_ne {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    segmentBarMeasure a b = matrixWithDensityᵥ
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b))
      (fun _ ↦ rankOneSymm (‖b - a‖⁻¹ • (b - a))) := by
  simp only [segmentBarMeasure_def, hab, ↓reduceIte]; rfl

/-- `segmentBarMeasure a b` is a symmetric matrix measure. -/
theorem isSymmMatrixMeasure_segmentBarMeasure {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsSymmMatrixMeasure (segmentBarMeasure a b) := by
  by_cases hab : a = b
  · subst hab; rw [segmentBarMeasure_self]; exact isSymmMatrixMeasure_zero d
  · rw [segmentBarMeasure_of_ne hab, isSymmMatrixMeasure_def]; intro s hs
    rw [matrixWithDensityᵥ_apply (integrable_const _) hs, integral_const]
    exact (isSymm_rankOneSymm _).smul _

/-- `segmentBarMeasure a b` is a positive semidefinite matrix measure. -/
theorem isPSDMatrixMeasure_segmentBarMeasure {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsPSDMatrixMeasure (segmentBarMeasure a b) := by
  by_cases hab : a = b
  · subst hab; rw [segmentBarMeasure_self, isPSDMatrixMeasure_iff]
    intro _ _; simp [Matrix.PosSemidef.zero]
  · rw [segmentBarMeasure_of_ne hab, isPSDMatrixMeasure_iff]; intro s hs
    rw [matrixWithDensityᵥ_apply (integrable_const _) hs, integral_const]
    exact (posSemidef_rankOneSymm _).smul measureReal_nonneg

/-- Total Beckmann energy of `segmentBarMeasure a b` equals the Euclidean length `‖b - a‖`. -/
theorem beckmannEnergy_segmentBarMeasure {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    beckmannEnergy (segmentBarMeasure a b) = ‖b - a‖ := by
  by_cases hab : a = b
  · subst hab; rw [segmentBarMeasure_self, beckmannEnergy_zero]; simp
  · have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have he : ‖‖b - a‖⁻¹ • (b - a)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    rw [segmentBarMeasure_of_ne hab, beckmannEnergy_matrixWithDensityᵥ (integrable_const _)
      (Eventually.of_forall fun _ ↦ isSymm_rankOneSymm _)]
    simp only [nuclearNorm_rankOneSymm, he, one_pow, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      hausdorffMeasure_segment, edist_dist, dist_eq_norm',
      ENNReal.toReal_ofReal (norm_nonneg (b - a))]

private noncomputable def twoBarArm {d : ℕ} (z x : EuclideanSpace ℝ (Fin d)) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  if z = x then 0
  else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x)).withDensityᵥ
    (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z)))
private lemma twoBarArm_self {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    twoBarArm z z = 0 := by simp only [twoBarArm, ↓reduceIte]
private lemma twoBarArm_of_ne {d : ℕ} {z x : EuclideanSpace ℝ (Fin d)} (hzx : z ≠ x) :
    twoBarArm z x = matrixWithDensityᵥ
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x))
      (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z))) := by
  simp only [twoBarArm, hzx, ↓reduceIte]; rfl

/-- Elementary two-bar bending-moment measure
$\sigma^{x,y,z}(\mathrm{d}\xi) = \|\xi - z\| (\sigma^{z,x}(\mathrm{d}\xi) -
\sigma^{z,y}(\mathrm{d}\xi))$. -/
noncomputable def twoBarMeasure {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  (if z = x then 0
    else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x)).withDensityᵥ
      (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z)))) -
  (if z = y then 0
    else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z y)).withDensityᵥ
      (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖y - z‖⁻¹ • (y - z))))
/-- Definitional unfolding of `twoBarMeasure`. -/
lemma twoBarMeasure_def {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    twoBarMeasure x y z =
      (if z = x then 0
        else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x)).withDensityᵥ
          (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z)))) -
      (if z = y then 0
        else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z y)).withDensityᵥ
          (fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖y - z‖⁻¹ • (y - z)))) := by rfl
private lemma integrable_twoBarArm_density {d : ℕ} (z x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z)))
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x)) :=
  (integrable_cont_segment z x (by fun_prop : Continuous fun ξ ↦ ‖ξ - z‖)).smul_const _

/-- Set-integral connection between `twoBarMeasure` and `segmentBarMeasure`: on every Borel set
`s`, `twoBarMeasure x y z s` integrates `ξ ↦ ‖ξ - z‖` against the two segment bar measures. -/
theorem twoBarMeasure_apply {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    twoBarMeasure x y z s =
      (if z = x then 0
        else (∫ ξ in s ∩ segment ℝ z x, ‖ξ - z‖ ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d)))) •
          rankOneSymm (‖x - z‖⁻¹ • (x - z))) -
      (if z = y then 0
        else (∫ ξ in s ∩ segment ℝ z y, ‖ξ - z‖ ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d)))) •
          rankOneSymm (‖y - z‖⁻¹ • (y - z))) := by
  have harm : ∀ w : EuclideanSpace ℝ (Fin d), twoBarArm z w s =
      if z = w then 0
      else (∫ ξ in s ∩ segment ℝ z w, ‖ξ - z‖ ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d)))) •
        rankOneSymm (‖w - z‖⁻¹ • (w - z)) := fun w ↦ by
    by_cases hzw : z = w
    · subst hzw; simp [twoBarArm_self]
    · simp only [hzw, ↓reduceIte]
      rw [twoBarArm_of_ne hzw, matrixWithDensityᵥ_apply (integrable_twoBarArm_density z w) hs,
        Measure.restrict_restrict hs, integral_smul_const]
  change (twoBarArm z x - twoBarArm z y) s = _; rw [sub_apply, harm x, harm y]

/-- `twoBarMeasure x y z` is a symmetric matrix measure. -/
theorem isSymmMatrixMeasure_twoBarMeasure {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    IsSymmMatrixMeasure (twoBarMeasure x y z) := by
  have harm : ∀ w : EuclideanSpace ℝ (Fin d), IsSymmMatrixMeasure (twoBarArm z w) := fun w ↦ by
    by_cases hzw : z = w
    · subst hzw; rw [twoBarArm_self]; exact isSymmMatrixMeasure_zero d
    · rw [twoBarArm_of_ne hzw, isSymmMatrixMeasure_def]; intro s hs
      rw [matrixWithDensityᵥ_apply (integrable_twoBarArm_density z w) hs, integral_smul_const]
      exact (isSymm_rankOneSymm _).smul _
  exact (harm x).sub (harm y)

/-- Elementary three-point first-order load
$f^{x,y,z} = \delta_y - \delta_x - \mathrm{div}\bigl((z - y)\delta_y - (z - x)\delta_x\bigr)$. -/
noncomputable def basicPointLoad {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) : FirstOrderLoad d where
  f₀ := (Measure.dirac y).toSignedMeasure - (Measure.dirac x).toSignedMeasure
  F := (Measure.dirac y).withDensityᵥ (fun _ ↦ z - y) -
    (Measure.dirac x).withDensityᵥ (fun _ ↦ z - x)
/-- Definitional unfolding of `basicPointLoad`. -/
lemma basicPointLoad_def {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    basicPointLoad x y z =
      ⟨(Measure.dirac y).toSignedMeasure - (Measure.dirac x).toSignedMeasure,
        (Measure.dirac y).withDensityᵥ (fun _ ↦ z - y) -
          (Measure.dirac x).withDensityᵥ (fun _ ↦ z - x)⟩ := by rfl
/-- Zero-order component of `basicPointLoad`. -/
@[simp, grind =] lemma basicPointLoad_f₀ {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    (basicPointLoad x y z).f₀ =
      (Measure.dirac y).toSignedMeasure - (Measure.dirac x).toSignedMeasure := by rfl
/-- First-order vector component of `basicPointLoad`. -/
@[simp, grind =] lemma basicPointLoad_F {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    (basicPointLoad x y z).F =
      (Measure.dirac y).withDensityᵥ (fun _ ↦ z - y) -
        (Measure.dirac x).withDensityᵥ (fun _ ↦ z - x) := by rfl

private lemma vectorEntry_dirac_withDensityᵥ {d : ℕ}
    (a v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vectorEntry ((Measure.dirac a).withDensityᵥ (fun _ ↦ v)) i =
      (Measure.dirac a).withDensityᵥ (fun _ ↦ v i) := by
  ext s hs; rw [vectorEntry_apply, withDensityᵥ_apply (integrable_const v) hs,
    withDensityᵥ_apply (integrable_const (v i)) hs, integral_const, integral_const,
    PiLp.smul_apply, smul_eq_mul]
private lemma totalVariation_dirac_withDensityᵥ_le {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    SignedMeasure.totalVariation ((Measure.dirac a).withDensityᵥ (fun _ ↦ c)) ≤
      ENNReal.ofReal |c| • Measure.dirac a := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine (VectorMeasure.variation_withDensityᵥ_le (Measure.dirac a) (fun _ ↦ c)).trans_eq ?_
  simp [Real.eNorm_eq_ofReal_abs, withDensity_const]
private lemma integrable_dirac_withDensityᵥ_totalVariation {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable g (SignedMeasure.totalVariation ((Measure.dirac a).withDensityᵥ (fun _ ↦ c))) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (totalVariation_dirac_withDensityᵥ_le a c)

/-- Evaluation of `basicPointLoad x y z` on any potential `u`:
$\langle u, f^{x,y,z} \rangle = (u(y) + \langle \nabla u(y), z - y \rangle) -
(u(x) + \langle \nabla u(x), z - x \rangle)$. -/
theorem basicPointLoad_eval {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (basicPointLoad x y z).eval u =
      (u y + ⟪gradient u y, z - y⟫) - (u x + ⟪gradient u x, z - x⟫) := by
  rw [FirstOrderLoad.eval_apply, basicPointLoad_f₀, basicPointLoad_F,
    pairSigned_toSignedMeasure_sub (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, pairVector_def]
  have hcoord : ∀ i : Fin d,
      pairSigned (fun ξ ↦ gradient u ξ i)
        (vectorEntry ((Measure.dirac y).withDensityᵥ (fun _ ↦ z - y) -
          (Measure.dirac x).withDensityᵥ (fun _ ↦ z - x)) i) =
        gradient u y i * (z - y) i - gradient u x i * (z - x) i := fun i ↦ by
    rw [vectorEntry_sub, vectorEntry_dirac_withDensityᵥ, vectorEntry_dirac_withDensityᵥ]
    let sy : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
      (Measure.dirac y).withDensityᵥ (fun _ ↦ (z - y) i)
    let sx : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
      (Measure.dirac x).withDensityᵥ (fun _ ↦ (z - x) i)
    have htv_y :=
      integrable_dirac_withDensityᵥ_totalVariation y ((z - y) i) (fun ξ ↦ gradient u ξ i)
    have htv_x :=
      integrable_dirac_withDensityᵥ_totalVariation x ((z - x) i) (fun ξ ↦ gradient u ξ i)
    have hiy : sy.Integrable (fun ξ ↦ gradient u ξ i) := by
      rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    have hix : sx.Integrable (fun ξ ↦ gradient u ξ i) := by
      rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    have htv_sub : Integrable (fun ξ ↦ gradient u ξ i) (sy - sx).totalVariation := by
      rw [SignedMeasure.totalVariation_eq_variation]; exact hiy.sub_vectorMeasure hix
    rw [pairSigned_eq_vectorMeasure_integral htv_sub, sub_eq_add_neg,
      VectorMeasure.integral_add_vectorMeasure hiy hix.neg_vectorMeasure,
      VectorMeasure.integral_neg_vectorMeasure, ← pairSigned_eq_vectorMeasure_integral htv_y,
      ← pairSigned_eq_vectorMeasure_integral htv_x,
      pairSigned_withDensityᵥ (integrable_const _) htv_y,
      pairSigned_withDensityᵥ (integrable_const _) htv_x, integral_dirac, integral_dirac]; ring
  simp_rw [hcoord, Finset.sum_sub_distrib]
  have hin : ∀ a b : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, a i * b i) = ⟪a, b⟫ := fun a b ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hin, hin]; ring

/-- `basicPointLoad x y z` satisfies `FirstOrderLoad.IsAdmissible`. -/
theorem basicPointLoad_isAdmissible {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    (basicPointLoad x y z).IsAdmissible := by
  rw [FirstOrderLoad.isAdmissible_iff, memVectorMeasureP_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [memSignedMeasureP_iff, basicPointLoad_f₀]
    have hle : ((Measure.dirac y).toSignedMeasure -
        (Measure.dirac x).toSignedMeasure).totalVariation ≤ Measure.dirac y + Measure.dirac x := by
      rw [SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
      exact VectorMeasure.variation_add_le.trans (by
        rw [VectorMeasure.variation_neg, Measure.variation_toSignedMeasure,
          Measure.variation_toSignedMeasure])
    exact ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).mono_measure hle
  · rw [basicPointLoad_F, vectorEntry_sub, vectorEntry_dirac_withDensityᵥ,
      vectorEntry_dirac_withDensityᵥ]
    let sy : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
      (Measure.dirac y).withDensityᵥ (fun _ ↦ (z - y) i)
    let sx : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
      (Measure.dirac x).withDensityᵥ (fun _ ↦ (z - x) i)
    have h1 : (sy - sx).totalVariation ≤ sy.totalVariation + sx.totalVariation := by
      simp_rw [SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
      exact VectorMeasure.variation_add_le.trans (by rw [VectorMeasure.variation_neg])
    exact ((integrable_dirac_withDensityᵥ_totalVariation y ((z - y) i) _).add_measure
      (integrable_dirac_withDensityᵥ_totalVariation x ((z - x) i) _)).mono_measure h1

/-- `basicPointLoad x y z` satisfies `FirstOrderLoad.IsBalanced`. -/
theorem basicPointLoad_isBalanced {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    (basicPointLoad x y z).IsBalanced := by
  have hf1 : MemSignedMeasureP 1 (basicPointLoad x y z).f₀ :=
    (FirstOrderLoad.isAdmissible_iff.mp (basicPointLoad_isAdmissible x y z)).1.mono
      zero_le_one one_le_two
  rw [(basicPointLoad x y z).isBalanced_iff_forall_affine hf1]; intro a b; rw [basicPointLoad_eval]
  have hg : ∀ w : EuclideanSpace ℝ (Fin d),
      gradient (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, ξ⟫ + b) w = a := fun w ↦
    HasGradientAt.gradient <| by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using ((toDual ℝ (EuclideanSpace ℝ (Fin d)) a).hasFDerivAt (x := w)).add_const b
  rw [hg y, hg x, inner_sub_right, inner_sub_right]; ring

private lemma integrable_twoBarArm_entry_density {d : ℕ} (z w : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (‖ξ - z‖ • rankOneSymm (‖w - z‖⁻¹ • (w - z))) i j)
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w)) :=
  integrable_cont_segment z w (by
    simp_rw [Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul]; fun_prop)

private lemma integrable_cont_totalVariation_twoBarArm {d : ℕ}
    (z w : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (i j : Fin d) : Integrable g ((twoBarArm z w).matrixEntry i j).totalVariation := by
  by_cases hzw : z = w
  · subst hzw
    rw [twoBarArm_self, VectorMeasure.matrixEntry_zero, SignedMeasure.totalVariation_zero]
    exact integrable_zero_measure
  · let θw := (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w)
    let mij : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ ↦ (‖ξ - z‖ • rankOneSymm (‖w - z‖⁻¹ • (w - z))) i j
    rw [twoBarArm_of_ne hzw, matrixEntry_matrixWithDensityᵥ (integrable_twoBarArm_density z w) i j]
    have hMij : Integrable mij θw := integrable_twoBarArm_entry_density z w i j
    have hK := TauCeti.isCompact_segment ℝ z w
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    have htv_le : SignedMeasure.totalVariation (θw.withDensityᵥ mij) ≤
        θw.withDensity (fun ξ ↦ ‖mij ξ‖ₑ) := by
      rw [SignedMeasure.totalVariation_eq_variation]
      exact VectorMeasure.variation_withDensityᵥ_le θw mij
    have : IsFiniteMeasure (θw.withDensity (fun ξ ↦ ‖mij ξ‖ₑ)) :=
      isFiniteMeasure_withDensity hMij.2.ne
    have hθ_bd : ∀ᵐ x ∂θw, ‖g x‖ ≤ C := (ae_restrict_mem hK.measurableSet).mono hC
    have hbd : ∀ᵐ x ∂θw.withDensity (fun ξ ↦ ‖mij ξ‖ₑ), ‖g x‖ ≤ C :=
      (withDensity_absolutelyContinuous θw (fun ξ ↦ ‖mij ξ‖ₑ)).ae_le hθ_bd
    exact ((integrable_const C).mono' hg.aestronglyMeasurable hbd).mono_measure htv_le

private lemma pairMatrix_hessianMatrix_twoBarArm {d : ℕ}
    (z x : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    pairMatrix (hessianMatrix φ) (twoBarArm z x) = φ z - φ x - ⟪gradient φ x, z - x⟫ := by
  by_cases hzx : z = x
  · subst hzx; simp [twoBarArm_self, pairMatrix_def]
  · let L : ℝ := ‖x - z‖
    have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
    let e : EuclideanSpace ℝ (Fin d) := L⁻¹ • (x - z)
    have he_norm : ‖e‖ = 1 := by
      dsimp [e, L]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
    have hLe : L • e = x - z := by
      dsimp [e, L]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ z + s • e
    let θ : Measure (EuclideanSpace ℝ (Fin d)) :=
      (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z x)
    let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun ξ ↦ ‖ξ - z‖ • rankOneSymm e
    have hM_eq : ∀ ξ i j, M ξ i j = ‖ξ - z‖ * (e i * e j) := fun _ _ _ ↦ rfl
    have harm_eq : twoBarArm z x = matrixWithDensityᵥ θ M := twoBarArm_of_ne hzx
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hφ_d1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
    have hentry_pair : ∀ i j : Fin d,
        pairSigned (fun ξ ↦ hessianMatrix φ ξ i j) ((twoBarArm z x).matrixEntry i j) =
          ∫ ξ, hessianMatrix φ ξ i j * M ξ i j ∂θ := fun i j ↦ by
      have htv := integrable_cont_totalVariation_twoBarArm z x
        (continuous_hessianMatrix_apply hφ i j) i j
      rw [harm_eq, matrixEntry_matrixWithDensityᵥ (integrable_twoBarArm_density z x) i j] at htv ⊢
      exact pairSigned_withDensityᵥ (integrable_twoBarArm_entry_density z x i j) htv
    rw [pairMatrix_def]; simp_rw [hentry_pair]
    have hmul_int : ∀ i j : Fin d, Integrable (fun ξ ↦ hessianMatrix φ ξ i j * M ξ i j) θ :=
      fun i j ↦ integrable_cont_segment z x (by
        simp_rw [hM_eq]; exact (continuous_hessianMatrix_apply hφ i j).mul (by fun_prop))
    have hrow : ∀ i : Fin d, (∑ j : Fin d, ∫ ξ, hessianMatrix φ ξ i j * M ξ i j ∂θ) =
        ∫ ξ, ∑ j : Fin d, hessianMatrix φ ξ i j * M ξ i j ∂θ :=
      fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hmul_int i j).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i,
      ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hmul_int i j]
    let F_int : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ ↦ ∑ i : Fin d, ∑ j : Fin d, hessianMatrix φ ξ i j * M ξ i j
    have hF_cont : Continuous F_int := by
      dsimp [F_int]; simp_rw [hM_eq]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_hessianMatrix_apply hφ i j).mul (by fun_prop)
    change ∫ ξ, F_int ξ ∂θ = _
    rw [show θ = ((volume : Measure ℝ).restrict (Set.Icc 0 L)).map γ from
        hausdorffMeasure_restrict_segment_eq_map hzx,
      integral_map (by fun_prop : Continuous γ).aemeasurable hF_cont.aestronglyMeasurable,
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hL_pos.le]
    let g1 : ℝ → ℝ := fun s ↦ ⟪gradient φ (γ s), e⟫
    let g2 : ℝ → ℝ := fun s ↦ ∑ i : Fin d, ∑ j : Fin d, hessianMatrix φ (γ s) i j * (e i * e j)
    let G : ℝ → ℝ := fun s ↦ s * g1 s - φ (γ s)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ e s := fun s ↦ by
      simpa [γ] using ((hasDerivAt_id s).smul_const e).const_add z
    have hφγ_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ φ (γ t)) (g1 s) s := fun s ↦ by
      dsimp [g1]; rw [inner_gradient_left]
      exact (hφ_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have he_sum : e = ∑ j : Fin d, e j • EuclideanSpace.single j 1 := by
      ext k; simp [Pi.single_apply]
    have hg1_deriv : ∀ s : ℝ, HasDerivAt g1 (g2 s) s := fun s ↦ by
      have hg1_eq : g1 = fun t ↦ ∑ i : Fin d, e i *
          fderiv ℝ φ (γ t) (EuclideanSpace.single i 1) := funext fun t ↦ by
        dsimp [g1]; rw [inner_gradient_left]
        conv_lhs => rw [he_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hg1_eq]
      exact HasDerivAt.fun_sum fun i _ ↦ by
        let evi : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
        let fi : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)
        have hfi_diff : DifferentiableAt ℝ fi (γ s) :=
          evi.differentiableAt.comp (γ s) (hφ_d1.differentiable one_ne_zero (γ s))
        have hfd_e : fderiv ℝ fi (γ s) e = ∑ j : Fin d, e j * hessianMatrix φ (γ s) i j := by
          conv_lhs => rw [he_sum, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hessianMatrix_apply]
        refine ((hfi_diff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).const_mul (e i)).congr_deriv
          ?_
        rw [hfd_e, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hG_deriv : ∀ s ∈ Set.uIcc 0 L, HasDerivAt G (s * g2 s) s := fun s _ ↦
      (((hasDerivAt_id s).mul (hg1_deriv s)).sub (hφγ_deriv s)).congr_deriv (by simp)
    have hF_γ : ∀ s ∈ Set.Icc 0 L, F_int (γ s) = s * g2 s := fun s hs ↦ by
      have hnorm_s : ‖γ s - z‖ = s := by
        dsimp [γ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one]
      dsimp [F_int, g2]; simp_rw [hM_eq, hnorm_s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg2_cont : Continuous (fun s : ℝ ↦ s * g2 s) :=
      continuous_id.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_hessianMatrix_apply hφ i j).comp (by fun_prop)).mul continuous_const)
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hL_pos.le]; exact hF_γ),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg2_cont.intervalIntegrable 0 L)]
    dsimp [G, g1, γ]
    rw [zero_smul, add_zero, hLe, add_sub_cancel, zero_mul, zero_sub, ← real_inner_smul_right,
      hLe, show x - z = -(z - x) by abel, inner_neg_right]
    ring

/-- **Distributional equilibrium of the elementary two-bar measure**:
$\mathrm{div}^2 \sigma^{x,y,z} = f^{x,y,z}$ in $\mathcal{D}'(\mathbb{R}^d)$. -/
theorem hasDiv2_twoBarMeasure {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    HasDiv2 (twoBarMeasure x y z) (basicPointLoad x y z) := by
  rw [hasDiv2_iff]
  refine ⟨isSymmMatrixMeasure_twoBarMeasure x y z, fun φ hφ_smooth _ ↦ ?_⟩
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_smooth.of_le (by simp)
  have hsplit_arm := fun w i j ↦ integrable_cont_totalVariation_twoBarArm z w
    (continuous_hessianMatrix_apply hφ_c2 i j) i j
  have hsub_pair : pairMatrix (hessianMatrix φ) (twoBarMeasure x y z) =
      pairMatrix (hessianMatrix φ) (twoBarArm z x) -
        pairMatrix (hessianMatrix φ) (twoBarArm z y) := by
    change pairMatrix (hessianMatrix φ) (twoBarArm z x - twoBarArm z y) = _
    rw [pairMatrix_def, pairMatrix_def, pairMatrix_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [VectorMeasure.matrixEntry_sub]
    have hiy : ((twoBarArm z x).matrixEntry i j).Integrable (fun ξ ↦ hessianMatrix φ ξ i j) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact hsplit_arm x i j
    have hix : ((twoBarArm z y).matrixEntry i j).Integrable (fun ξ ↦ hessianMatrix φ ξ i j) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact hsplit_arm y i j
    have htv_sub : Integrable (fun ξ ↦ hessianMatrix φ ξ i j)
        ((twoBarArm z x).matrixEntry i j - (twoBarArm z y).matrixEntry i j).totalVariation := by
      rw [SignedMeasure.totalVariation_eq_variation]; exact hiy.sub_vectorMeasure hix
    rw [pairSigned_eq_vectorMeasure_integral htv_sub, sub_eq_add_neg,
      VectorMeasure.integral_add_vectorMeasure hiy hix.neg_vectorMeasure,
      VectorMeasure.integral_neg_vectorMeasure,
      ← pairSigned_eq_vectorMeasure_integral (hsplit_arm x i j),
      ← pairSigned_eq_vectorMeasure_integral (hsplit_arm y i j)]
    ring
  rw [hsub_pair, pairMatrix_hessianMatrix_twoBarArm z x hφ_c2,
    pairMatrix_hessianMatrix_twoBarArm z y hφ_c2, basicPointLoad_eval]
  ring

private lemma beckmannEnergy_twoBarArm {d : ℕ} (z x : EuclideanSpace ℝ (Fin d)) :
    beckmannEnergy (twoBarArm z x) = ‖x - z‖ ^ 2 / 2 := by
  by_cases hzx : z = x
  · subst hzx; rw [twoBarArm_self, beckmannEnergy_zero]; simp
  · let L : ℝ := ‖x - z‖
    have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
    let e : EuclideanSpace ℝ (Fin d) := L⁻¹ • (x - z)
    have he_norm : ‖e‖ = 1 := by
      dsimp [e, L]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ z + s • e
    rw [twoBarArm_of_ne hzx, beckmannEnergy_matrixWithDensityᵥ (integrable_twoBarArm_density z x)
      (Eventually.of_forall fun _ ↦ (isSymm_rankOneSymm _).smul _)]
    have hval : ∀ ξ : EuclideanSpace ℝ (Fin d),
        Matrix.nuclearNorm (‖ξ - z‖ • rankOneSymm e) = ‖ξ - z‖ := fun ξ ↦ by
      rw [Matrix.nuclearNorm_smul, abs_of_nonneg (norm_nonneg _), nuclearNorm_rankOneSymm,
        he_norm, one_pow, mul_one]
    rw [funext hval, hausdorffMeasure_restrict_segment_eq_map hzx,
      integral_map (by fun_prop : Continuous γ).aemeasurable (by fun_prop),
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hL_pos.le]
    have hcongr : (∫ s in (0 : ℝ)..L, ‖γ s - z‖) = ∫ s in (0 : ℝ)..L, s := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hL_pos.le]; intro s hs; dsimp [γ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one]
    rw [hcongr, integral_id]; dsimp [L]; ring

/-- **Beckmann energy bound for the elementary two-bar measure**:
$\int \varrho^0(\sigma^{x,y,z}) \le c(x, y, z)$ for all $x, y, z \in \mathbb{R}^d$. -/
theorem beckmannEnergy_twoBarMeasure_le {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    beckmannEnergy (twoBarMeasure x y z) ≤ cost3 x y z := by
  change beckmannEnergy (twoBarArm z x - twoBarArm z y) ≤ cost3 x y z
  calc beckmannEnergy (twoBarArm z x - twoBarArm z y)
      = beckmannEnergy (twoBarArm z x + -twoBarArm z y) := by rw [sub_eq_add_neg]
    _ ≤ beckmannEnergy (twoBarArm z x) + beckmannEnergy (-twoBarArm z y) :=
        beckmannEnergy_add_le _ _
    _ = ‖x - z‖ ^ 2 / 2 + ‖y - z‖ ^ 2 / 2 := by
        rw [beckmannEnergy_neg, beckmannEnergy_twoBarArm, beckmannEnergy_twoBarArm]
    _ = cost3 x y z := by rw [cost3_apply, norm_sub_rev z x, norm_sub_rev z y]; ring

private lemma beckmannEnergy_twoBarMeasure_self_left {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    beckmannEnergy (twoBarMeasure z y z) = cost3 z y z := by
  change beckmannEnergy (twoBarArm z z - twoBarArm z y) = cost3 z y z
  rw [twoBarArm_self, zero_sub, beckmannEnergy_neg, beckmannEnergy_twoBarArm, cost3_apply,
    sub_self, norm_zero, norm_sub_rev z y]; ring
private lemma beckmannEnergy_twoBarMeasure_self_right {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) :
    beckmannEnergy (twoBarMeasure x z z) = cost3 x z z := by
  change beckmannEnergy (twoBarArm z x - twoBarArm z z) = cost3 x z z
  rw [twoBarArm_self, sub_zero, beckmannEnergy_twoBarArm, cost3_apply, sub_self, norm_zero,
    norm_sub_rev z x]; ring
private lemma restrict_diff_of_null {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : Set α)
    {N : Set α} (hN : μ N = 0) : μ.restrict (A \ N) = μ.restrict A := by
  classical
  ext s hs; rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  refine le_antisymm (measure_mono (inter_subset_inter_right s Set.sdiff_subset)) ?_
  have hsub : s ∩ A ⊆ s ∩ (A \ N) ∪ N := fun ξ ⟨hξs, hξA⟩ ↦
    if hξN : ξ ∈ N then Or.inr hξN else Or.inl ⟨hξs, hξA, hξN⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero]))

private lemma twoBarArm_withDensityᵥ_indicator {d : ℕ}
    {z w : EuclideanSpace ℝ (Fin d)} (hzw : z ≠ w) {S N R : Set (EuclideanSpace ℝ (Fin d))}
    (hN_null : (μH[1] : Measure (EuclideanSpace ℝ (Fin d))) N = 0)
    (hS_eq : S = segment ℝ z w \ N) (hS_meas : MeasurableSet S)
    (hSR : Disjoint S R) {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    (hθ : θ = (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict S +
      (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict R) :
    let M := fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - z‖ • rankOneSymm (‖w - z‖⁻¹ • (w - z))
    Integrable (S.indicator M) θ ∧
      Integrable (fun ξ ↦ Matrix.nuclearNorm (S.indicator M ξ)) θ ∧
      twoBarArm z w = matrixWithDensityᵥ θ (S.indicator M) ∧
      beckmannEnergy (twoBarArm z w) = ∫ ξ, Matrix.nuclearNorm (S.indicator M ξ) ∂θ := by
  intro M; let μH1 : Measure (EuclideanSpace ℝ (Fin d)) := μH[1]
  have hθS : μH1.restrict (segment ℝ z w) = μH1.restrict S :=
    hS_eq ▸ (restrict_diff_of_null μH1 (segment ℝ z w) hN_null).symm
  have hnorm_S : Integrable (fun ξ ↦ ‖ξ - z‖) (μH1.restrict S) :=
    hθS ▸ integrable_cont_segment z w (by fun_prop)
  have hnorm_ind : Integrable (S.indicator fun ξ ↦ ‖ξ - z‖) θ := by
    rw [hθ]; refine Integrable.add_measure ?_ ?_
    · rw [integrable_indicator_iff hS_meas, IntegrableOn, Measure.restrict_restrict hS_meas,
        inter_self]
      exact hnorm_S
    · rw [integrable_indicator_iff hS_meas, IntegrableOn, Measure.restrict_restrict hS_meas,
        hSR.inter_eq, Measure.restrict_empty]
      exact integrable_zero_measure
  have hM_ind : Integrable (S.indicator M) θ := by
    have heq : S.indicator M =
        fun ξ ↦ (S.indicator (fun ξ ↦ ‖ξ - z‖) ξ) • rankOneSymm (‖w - z‖⁻¹ • (w - z)) := by
      funext ξ; by_cases h : ξ ∈ S <;> simp [h, M]
    rw [heq]; exact hnorm_ind.smul_const _
  have harm_eq : twoBarArm z w = matrixWithDensityᵥ θ (S.indicator M) := by
    rw [twoBarArm_of_ne hzw]; refine VectorMeasure.ext fun s hs ↦ ?_
    have hM_SR : Integrable (S.indicator M) (μH1.restrict S + μH1.restrict R) := hθ ▸ hM_ind
    rw [matrixWithDensityᵥ_apply (integrable_twoBarArm_density z w) hs,
      matrixWithDensityᵥ_apply hM_ind hs, hθS, hθ, Measure.restrict_add,
      integral_add_measure ((hM_SR.mono_measure (Measure.le_add_right le_rfl)).integrableOn)
        ((hM_SR.mono_measure (Measure.le_add_left le_rfl)).integrableOn)]
    have hi1 : ∫ ξ in s, S.indicator M ξ ∂(μH1.restrict S) = ∫ ξ in s, M ξ ∂(μH1.restrict S) := by
      rw [Measure.restrict_restrict hs]
      exact setIntegral_congr_fun (hs.inter hS_meas) fun ξ hξ ↦ Set.indicator_of_mem hξ.2 M
    have hi2 : ∫ ξ in s, S.indicator M ξ ∂(μH1.restrict R) = 0 := by
      rw [Measure.restrict_restrict hs]
      exact setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦
        Set.indicator_of_notMem (fun hsS ↦ Set.disjoint_left.mp hSR hsS hξ.2) M
    rw [hi1, hi2, add_zero]
  have hnuc_int : Integrable (fun ξ ↦ Matrix.nuclearNorm (S.indicator M ξ)) θ := by
    have heq : (fun ξ ↦ Matrix.nuclearNorm (S.indicator M ξ)) =
        S.indicator (fun ξ ↦ Matrix.nuclearNorm (M ξ)) := by
      funext ξ; by_cases h : ξ ∈ S <;> simp [h]
    rw [heq]
    have hc : Continuous (fun ξ ↦ Matrix.nuclearNorm (M ξ)) :=
      (isSymmMatrixNorm_nuclearNorm d).continuousOn.comp_continuous (by dsimp [M]; fun_prop)
        fun _ ↦ (isSymm_rankOneSymm _).smul _
    obtain ⟨C, hC⟩ := (TauCeti.isCompact_segment ℝ z w).exists_bound_of_continuousOn hc.continuousOn
    refine (integrable_const C).mono' (hc.measurable.indicator hS_meas).aestronglyMeasurable
      (ae_of_all θ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ]; exact hC ξ (hS_eq ▸ hξ).1
    · rw [Set.indicator_of_notMem hξ, norm_zero]
      exact (norm_nonneg _).trans (hC z (left_mem_segment ℝ z w))
  have hb : beckmannEnergy (twoBarArm z w) = ∫ ξ, Matrix.nuclearNorm (S.indicator M ξ) ∂θ := by
    rw [harm_eq, beckmannEnergy_matrixWithDensityᵥ hM_ind (Eventually.of_forall fun ξ ↦ by
      by_cases h : ξ ∈ S <;> simp [h, M, (isSymm_rankOneSymm _).smul, Matrix.isSymm_zero])]
  exact ⟨hM_ind, hnuc_int, harm_eq, hb⟩

/-- **Exact Beckmann energy of `twoBarMeasure`** when the open arms `openSegment ℝ z x` and
`openSegment ℝ z y` are disjoint: $\int \varrho^0(\sigma^{x,y,z}) = c(x, y, z)$. -/
theorem beckmannEnergy_twoBarMeasure_eq_of_disjoint_openSegment {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)}
    (hdisj : Disjoint (openSegment ℝ z x) (openSegment ℝ z y)) :
    beckmannEnergy (twoBarMeasure x y z) = cost3 x y z := by
  by_cases hzx : z = x
  · subst hzx; exact beckmannEnergy_twoBarMeasure_self_left y z
  by_cases hzy : z = y
  · subst hzy; exact beckmannEnergy_twoBarMeasure_self_right x z
  change beckmannEnergy (twoBarArm z x - twoBarArm z y) = cost3 x y z
  have hsub_open : ∀ w : EuclideanSpace ℝ (Fin d),
      segment ℝ z w \ ({z, w} : Set (EuclideanSpace ℝ (Fin d))) ⊆ openSegment ℝ z w :=
    fun w ξ ⟨⟨a, b, ha, hb, hab, hξ⟩, hnot⟩ ↦
      ⟨a, b, lt_of_le_of_ne ha fun ha0 ↦ by
          subst ha0; rw [zero_smul, zero_add] at hξ
          have hb1 : b = 1 := by linarith
          subst hb1; rw [one_smul] at hξ; exact hnot (Or.inr hξ.symm),
        lt_of_le_of_ne hb fun hb0 ↦ by
          subst hb0; rw [zero_smul, add_zero] at hξ
          have ha1 : a = 1 := by linarith
          subst ha1; rw [one_smul] at hξ; exact hnot (Or.inl hξ.symm), hab, hξ⟩
  let N : Set (EuclideanSpace ℝ (Fin d)) := {z, x, y}
  have hN_meas : MeasurableSet N := ((measurableSet_singleton y).insert x).insert z
  have hN_null : (μH[1] : Measure (EuclideanSpace ℝ (Fin d))) N = 0 := by
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin d)) one_pos
    exact Set.Countable.measure_zero (by simp [N]) _
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ z x \ N
  let S₂ : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ z y \ N
  have hS₁_meas : MeasurableSet S₁ := (TauCeti.isCompact_segment ℝ z x).measurableSet.diff hN_meas
  have hS₂_meas : MeasurableSet S₂ := (TauCeti.isCompact_segment ℝ z y).measurableSet.diff hN_meas
  have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ξ hξ1 hξ2 ↦
    Set.disjoint_left.mp hdisj
      (hsub_open x ⟨hξ1.1, fun h ↦ hξ1.2 (by rcases h with rfl | rfl <;> simp [N])⟩)
      (hsub_open y ⟨hξ2.1, fun h ↦ hξ2.2 (by rcases h with rfl | rfl <;> simp [N])⟩)
  let μH1 : Measure (EuclideanSpace ℝ (Fin d)) := μH[1]
  let θ : Measure (EuclideanSpace ℝ (Fin d)) := μH1.restrict (S₁ ∪ S₂)
  have hθ_split : θ = μH1.restrict S₁ + μH1.restrict S₂ := Measure.restrict_union hS_disj hS₂_meas
  have : IsFiniteMeasure θ := isFiniteMeasure_of_le
    (μH1.restrict (segment ℝ z x) + μH1.restrict (segment ℝ z y))
    (by rw [hθ_split, restrict_diff_of_null μH1 _ hN_null, restrict_diff_of_null μH1 _ hN_null])
  obtain ⟨hM₁_ind, hnuc_int1, harm1_eq, hb1⟩ :=
    twoBarArm_withDensityᵥ_indicator hzx hN_null rfl hS₁_meas hS_disj hθ_split
  obtain ⟨hM₂_ind, hnuc_int2, harm2_eq, hb2⟩ :=
    twoBarArm_withDensityᵥ_indicator hzy hN_null rfl hS₂_meas hS_disj.symm
      (hθ_split.trans (add_comm _ _))
  let M₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖x - z‖⁻¹ • (x - z))
  let M₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun ξ ↦ ‖ξ - z‖ • rankOneSymm (‖y - z‖⁻¹ • (y - z))
  have hdiff_eq : twoBarArm z x - twoBarArm z y =
      matrixWithDensityᵥ θ (S₁.indicator M₁ - S₂.indicator M₂) := by
    rw [harm1_eq, harm2_eq]; refine VectorMeasure.ext fun s hs ↦ ?_
    rw [sub_apply, matrixWithDensityᵥ_apply hM₁_ind hs, matrixWithDensityᵥ_apply hM₂_ind hs,
      matrixWithDensityᵥ_apply (hM₁_ind.sub hM₂_ind) hs]
    exact (integral_sub hM₁_ind.integrableOn hM₂_ind.integrableOn).symm
  have hsymm_ind : ∀ ξ, ((S₁.indicator M₁ - S₂.indicator M₂) ξ).IsSymm := fun ξ ↦ by
    have hs1 : (S₁.indicator M₁ ξ).IsSymm := by
      by_cases h1 : ξ ∈ S₁ <;> simp [h1, M₁, (isSymm_rankOneSymm _).smul, Matrix.isSymm_zero]
    have hs2 : (S₂.indicator M₂ ξ).IsSymm := by
      by_cases h2 : ξ ∈ S₂ <;> simp [h2, M₂, (isSymm_rankOneSymm _).smul, Matrix.isSymm_zero]
    exact hs1.sub hs2
  have hpt_nuc : (fun ξ ↦ Matrix.nuclearNorm ((S₁.indicator M₁ - S₂.indicator M₂) ξ)) =
      fun ξ ↦ Matrix.nuclearNorm (S₁.indicator M₁ ξ) + Matrix.nuclearNorm (S₂.indicator M₂ ξ) :=
    funext fun ξ ↦ by
      change Matrix.nuclearNorm (S₁.indicator M₁ ξ - S₂.indicator M₂ ξ) = _
      by_cases h1 : ξ ∈ S₁
      · simp [h1, Set.disjoint_left.mp hS_disj h1]
      · by_cases h2 : ξ ∈ S₂
        · have hm2 : (M₂ ξ).IsSymm := (isSymm_rankOneSymm _).smul _
          simp [h1, h2, (isSymmMatrixNorm_nuclearNorm d).map_neg hm2]
        · simp [h1, h2]
  rw [hdiff_eq, beckmannEnergy_matrixWithDensityᵥ (hM₁_ind.sub hM₂_ind)
      (Eventually.of_forall hsymm_ind), hpt_nuc, integral_add hnuc_int1 hnuc_int2,
    ← hb1, ← hb2, beckmannEnergy_twoBarArm, beckmannEnergy_twoBarArm,
    cost3_apply, norm_sub_rev z x, norm_sub_rev z y]
  ring

/-- **Exact Beckmann energy on the diameter ball**: whenever $z \in B\bigl(\frac{x+y}{2},
\frac{\|x-y\|}{2}\bigr)$, $\int \varrho^0(\sigma^{x,y,z}) = c(x, y, z)$. -/
theorem beckmannEnergy_twoBarMeasure_eq_of_mem_diameterBall {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ diameterBall x y) :
    beckmannEnergy (twoBarMeasure x y z) = cost3 x y z := by
  have hin : ⟪x - z, y - z⟫ ≤ 0 := mem_diameterBall_iff_inner_nonpos.mp hz
  by_cases hzx : z = x
  · subst hzx; exact beckmannEnergy_twoBarMeasure_self_left y z
  by_cases hzy : z = y
  · subst hzy; exact beckmannEnergy_twoBarMeasure_self_right x z
  refine beckmannEnergy_twoBarMeasure_eq_of_disjoint_openSegment (Set.disjoint_left.mpr ?_)
  rintro ξ ⟨a₁, b₁, _, hb₁, hab₁, rfl⟩ ⟨a₂, b₂, _, hb₂, hab₂, hξ⟩
  have hsub1 : (a₁ • z + b₁ • x) - z = b₁ • (x - z) := by
    have ha1 : a₁ = 1 - b₁ := by linarith
    subst ha1; rw [sub_smul, one_smul, smul_sub]; abel
  have hsub2 : (a₂ • z + b₂ • y) - z = b₂ • (y - z) := by
    have ha2 : a₂ = 1 - b₂ := by linarith
    subst ha2; rw [sub_smul, one_smul, smul_sub]; abel
  have heq_vec : b₁ • (x - z) = b₂ • (y - z) := by rw [← hsub1, ← hsub2, hξ]
  have hpos_norm : 0 < ‖b₁ • (x - z)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hb₁.le]
    exact sq_pos_of_pos (mul_pos hb₁ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))))
  have hinner_eq : ‖b₁ • (x - z)‖ ^ 2 = (b₁ * b₂) * ⟪x - z, y - z⟫ := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪b₁ • (x - z), b₁ • (x - z)⟫ = ⟪b₁ • (x - z), b₂ • (y - z)⟫ by rw [heq_vec],
      real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hnonpos : (b₁ * b₂) * ⟪x - z, y - z⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb₁.le hb₂.le) hin
  linarith

end ElementaryBarMeasures

end Papers.arxiv_2412_00516

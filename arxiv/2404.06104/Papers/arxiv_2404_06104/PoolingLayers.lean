module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.ConvLayers
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pooling Layers and Smooth Softmax Approximations (`arXiv:2404.06104`, Section 4.1)

Formalizes Section 4.1 (`remark:pooling`, `manuscript.tex:440-442`) under standard Lean axioms:

1. **Average pooling**: `avgPool2D`, `avgPool2DCLM`, `avgPool2DEuclid`, smoothness, surjectivity and
   submersion criteria (`surjective_avgPool2DEuclid`, `isSubmersionOnOpen_avgPool2DEuclid`),
   `avgPool2DToStridedLayer`, and pullback metric `avgPool2DPullbackMetric`.
2. **Max pooling**: `maxPool2D`, `maxPool2DEuclid`, `abs_maxPool2D_sub_le`, global continuity
   (`continuous_maxPool2D`, `continuous_maxPool2DEuclid`), and Lipschitz bounds
   (`lipschitzWith_maxPool2D`, `lipschitzWith_maxPool2DEuclid`).
3. **Smooth approximations**: `logSumExp` and `softmax` backed by `Finset.logSumExp` and
   `Finset.softmax`, `C^∞` smoothness, bounds (`le_logSumExp`, `logSumExp_le_sup'_add_log`,
   `logSumExp_le_add_log`), simplex properties (`sum_softmax`, `softmax_pos`), and
   `softmaxPullbackMetric` with explicit constant-direction null vector.
-/

public section

namespace Papers.arxiv_2404_06104

open PaperLib Set
open scoped ContDiff Manifold NNReal BigOperators RealInnerProductSpace

noncomputable section

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

/-! ### 2D Average Pooling, Submersion Criterion, and Pullback Metric -/

section AveragePooling

variable {nR nC kR kC sR sC oR oC : ℕ}
  (hR : ∀ α : Fin oR, α.1 * sR + kR ≤ nR) (hC : ∀ β : Fin oC, β.1 * sC + kC ≤ nC)

/-- Valid strided 2D average pooling on `nR × nC` matrices with `kR × kC` windows. -/
def avgPool2D (P : Matrix (Fin nR) (Fin nC) ℝ) : Matrix (Fin oR) (Fin oC) ℝ :=
  conv2D hR hC (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹) P

lemma avgPool2D_def (P : Matrix (Fin nR) (Fin nC) ℝ) :
    avgPool2D hR hC P = conv2D hR hC (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹) P := by rfl

@[simp] lemma avgPool2D_apply (P : Matrix (Fin nR) (Fin nC) ℝ) (α : Fin oR) (β : Fin oC) :
    avgPool2D hR hC P α β = ((kR * kC : ℕ) : ℝ)⁻¹ * ∑ i : Fin kR, ∑ j : Fin kC,
      P ⟨α.1 * sR + i.1, by have := hR α; omega⟩ ⟨β.1 * sC + j.1, by have := hC β; omega⟩ := by
  simp [avgPool2D, conv2D_apply, Finset.mul_sum]

/-- `avgPool2D` as a continuous linear map between matrix spaces. -/
def avgPool2DCLM : Matrix (Fin nR) (Fin nC) ℝ →L[ℝ] Matrix (Fin oR) (Fin oC) ℝ :=
  conv2DCLM hR hC (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹)

@[simp] lemma avgPool2DCLM_apply (P : Matrix (Fin nR) (Fin nC) ℝ) :
    avgPool2DCLM hR hC P = avgPool2D hR hC P := by rfl

/-- Flattened 2D average pooling as a continuous linear map on `EuclideanSpace`. -/
def avgPool2DEuclid :
    EuclideanSpace ℝ (Fin (nR * nC)) →L[ℝ] EuclideanSpace ℝ (Fin (oR * oC)) :=
  conv2DEuclid hR hC (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹)

lemma avgPool2DEuclid_def :
    avgPool2DEuclid hR hC =
      conv2DEuclid hR hC (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹) := by rfl

lemma avgPool2DEuclid_apply (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    avgPool2DEuclid hR hC x =
      flattenMatrixEquiv oR oC (avgPool2D hR hC ((flattenMatrixEquiv nR nC).symm x)) :=
  conv2DEuclid_apply hR hC _ x

/-- Flattened 2D average pooling is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_avgPool2DEuclid : ContDiff ℝ ⊤ (avgPool2DEuclid hR hC) :=
  (avgPool2DEuclid hR hC).contDiff

/-- When windows are non-empty (`0 < kR`, `0 < kC`) and strides satisfy `kR ≤ sR`, `kC ≤ sC`,
2D average pooling is surjective. -/
theorem surjective_avgPool2DEuclid (hkR : 0 < kR) (hkC : 0 < kC) (hsR : kR ≤ sR) (hsC : kC ≤ sC) :
    Function.Surjective (avgPool2DEuclid hR hC) := by
  intro y
  let Y := (flattenMatrixEquiv oR oC).symm y
  let P : Matrix (Fin nR) (Fin nC) ℝ := Matrix.of fun r c ↦
    if hr : r.1 % sR = 0 ∧ r.1 / sR < oR then
      if hc : c.1 % sC = 0 ∧ c.1 / sC < oC then
        ((kR * kC : ℕ) : ℝ) * Y ⟨r.1 / sR, hr.2⟩ ⟨c.1 / sC, hc.2⟩
      else 0
    else 0
  refine ⟨flattenMatrixEquiv nR nC P, ?_⟩
  rw [avgPool2DEuclid_apply, ContinuousLinearEquiv.symm_apply_apply]
  apply (flattenMatrixEquiv oR oC).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext α β; rw [avgPool2D_apply]
  have hzero : ∀ {k s o : ℕ} (γ : Fin o) (hk : 0 < k) (hs : k ≤ s) (i : Fin k),
      ((γ.1 * s + i.1) % s = 0 ∧ (γ.1 * s + i.1) / s < o) ↔ i = ⟨0, hk⟩ := fun γ hk hs i ↦ by
    have his := i.isLt.trans_le hs
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt his,
      Nat.add_mul_div_right _ _ (hk.trans_le hs), Nat.div_eq_of_lt his, zero_add]
    exact ⟨fun h ↦ Fin.ext h.1, fun h ↦ ⟨congrArg Fin.val h, γ.isLt⟩⟩
  have hsum : (∑ i : Fin kR, ∑ j : Fin kC,
      P ⟨α.1 * sR + i.1, by have := hR α; omega⟩ ⟨β.1 * sC + j.1, by have := hC β; omega⟩) =
      ((kR * kC : ℕ) : ℝ) * Y α β := by
    rw [Finset.sum_eq_single ⟨0, hkR⟩ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_) (by simp)]
    · rw [Finset.sum_eq_single ⟨0, hkC⟩ (fun j _ hj ↦ ?_) (by simp)]
      · dsimp only [P]; rw [Matrix.of_apply]; split_ifs with hr hc
        · rw [show (⟨(α.1 * sR + 0) / sR, hr.2⟩ : Fin oR) = α from
            Fin.ext (Nat.mul_div_cancel _ (hkR.trans_le hsR)),
            show (⟨(β.1 * sC + 0) / sC, hc.2⟩ : Fin oC) = β from
            Fin.ext (Nat.mul_div_cancel _ (hkC.trans_le hsC))]
        · exact absurd ((hzero β hkC hsC ⟨0, hkC⟩).2 rfl) hc
        · exact absurd ((hzero α hkR hsR ⟨0, hkR⟩).2 rfl) hr
      · dsimp only [P]; rw [Matrix.of_apply]
        split_ifs with h1 h2 <;> [exact absurd ((hzero β hkC hsC j).1 h2) hj; rfl; rfl]
    · dsimp only [P]; rw [Matrix.of_apply]
      split_ifs with h1 <;> first | exact absurd ((hzero α hkR hsR i).1 h1) hi | rfl
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.mul_pos hkR hkC).ne')]

/-- Average pooling with `kR ≤ sR`, `kC ≤ sC` (`0 < kR, kC`) is a `C^1` submersion on `M`. -/
theorem isSubmersionOnOpen_avgPool2DEuclid (hkR : 0 < kR) (hkC : 0 < kC)
    (hsR : kR ≤ sR) (hsC : kC ≤ sC) (M : Set (EuclideanSpace ℝ (Fin (nR * nC)))) :
    IsSubmersionOnOpen M (avgPool2DEuclid hR hC) :=
  (isSubmersionOnOpen_iff_surjective_fderiv _).2
    ⟨(contDiff_avgPool2DEuclid hR hC).contDiffOn.of_le le_top, fun _ _ ↦ by
      rw [(avgPool2DEuclid hR hC).fderiv]
      exact surjective_avgPool2DEuclid hR hC hkR hkC hsR hsC⟩

/-- Pullback `Manifold.SingularRiemannianMetric` of the Euclidean metric along `avgPool2DEuclid`
on `U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))`. -/
def avgPool2DPullbackMetric (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) 0 U :=
  pullbackFromAmbient U (avgPool2DEuclid hR hC)
    ((contDiff_avgPool2DEuclid hR hC).contDiffOn.of_le le_top)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0)

@[simp] lemma avgPool2DPullbackMetric_form
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) p) :
    (avgPool2DPullbackMetric hR hC U).form p v w =
      inner ℝ (avgPool2DEuclid hR hC (tangentToAmbient p v))
        (avgPool2DEuclid hR hC (tangentToAmbient p w)) := by
  rw [avgPool2DPullbackMetric, pullbackFromAmbient_ofEuclidean_form, (avgPool2DEuclid hR hC).fderiv]

/-- Membership characterization for the null subspace of `avgPool2DPullbackMetric`. -/
theorem mem_nullSubspace_avgPool2DPullbackMetric_iff
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) p) :
    v ∈ (avgPool2DPullbackMetric hR hC U).nullSubspace p ↔
      avgPool2DEuclid hR hC (tangentToAmbient p v) = 0 := by
  rw [avgPool2DPullbackMetric,
    mem_nullSubspace_pullbackFromAmbient_iff _ _ _ _ (isPosDef_ofEuclidean 0),
    (avgPool2DEuclid hR hC).fderiv]

/-- The null subspace of `avgPool2DPullbackMetric` at `p` identifies via `tangentToAmbient p`
with `Ker(avgPool2DEuclid)`. -/
theorem nullSubspace_avgPool2DPullbackMetric_eq_ker
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((avgPool2DPullbackMetric hR hC U).nullSubspace p) =
      LinearMap.ker (avgPool2DEuclid hR hC).toLinearMap := by
  rw [avgPool2DPullbackMetric, nullSubspace_pullbackFromAmbient_eq_ker_fderiv _ _ _ _
    (isPosDef_ofEuclidean 0), (avgPool2DEuclid hR hC).fderiv]

/-- Bridge from valid strided 2D average pooling `avgPool2D` to
`NeuralNetwork.StridedConv2DLayer`. -/
def avgPool2DToStridedLayer (nR nC kR kC sR sC oR oC : ℕ) :
    NeuralNetwork.StridedConv2DLayer 1 1 nR nC kR kC 0 0 sR sC oR oC :=
  conv2DToStridedLayer (Matrix.of fun _ _ ↦ ((kR * kC : ℕ) : ℝ)⁻¹)

/-- Evaluating `avgPool2DToStridedLayer` on `P` agrees with `avgPool2D`. -/
theorem avgPool2DToStridedLayer_eval (P : Matrix (Fin nR) (Fin nC) ℝ) :
    (avgPool2DToStridedLayer nR nC kR kC sR sC oR oC).eval (fun _ ↦ P) 0 =
      avgPool2D hR hC P :=
  conv2DToStridedLayer_eval hR hC _ P

end AveragePooling

/-! ### 2D Max Pooling and Lipschitz Continuity (`remark:pooling`) -/

section MaxPooling

variable {nR nC kR kC sR sC oR oC : ℕ}
  (hR : ∀ α : Fin oR, α.1 * sR + kR ≤ nR) (hC : ∀ β : Fin oC, β.1 * sC + kC ≤ nC)
  (hkR : 0 < kR) (hkC : 0 < kC)

/-- Non-empty 2D max pooling over `kR × kC` windows (`0 < kR`, `0 < kC`) using `Finset.sup'`. -/
def maxPool2D (P : Matrix (Fin nR) (Fin nC) ℝ) : Matrix (Fin oR) (Fin oC) ℝ :=
  Matrix.of fun α β ↦
    (Finset.univ : Finset (Fin kR × Fin kC)).sup' ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩
      fun ij ↦ P ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                  ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩

@[simp] lemma maxPool2D_apply (P : Matrix (Fin nR) (Fin nC) ℝ) (α : Fin oR) (β : Fin oC) :
    maxPool2D hR hC hkR hkC P α β =
      (Finset.univ : Finset (Fin kR × Fin kC)).sup' ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩
        fun ij ↦ P ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                    ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩ := by rfl

/-- Flattened 2D max pooling on `EuclideanSpace`. -/
def maxPool2DEuclid (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    EuclideanSpace ℝ (Fin (oR * oC)) :=
  flattenMatrixEquiv oR oC (maxPool2D hR hC hkR hkC ((flattenMatrixEquiv nR nC).symm x))

lemma maxPool2DEuclid_def (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    maxPool2DEuclid hR hC hkR hkC x =
      flattenMatrixEquiv oR oC (maxPool2D hR hC hkR hkC ((flattenMatrixEquiv nR nC).symm x)) := by
  rfl

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun x ↦ |f x - g x|) := by
  have hle : ∀ a b : ι → ℝ, (∀ x ∈ s, |a x - b x| = |f x - g x|) →
      s.sup' hs a ≤ s.sup' hs b + s.sup' hs (fun x ↦ |f x - g x|) := fun a b hab ↦
    Finset.sup'_le hs _ fun x hx ↦ by
      have hsub : a x - b x ≤ |f x - g x| := (hab x hx) ▸ le_abs_self (a x - b x)
      linarith [Finset.le_sup' b hx, Finset.le_sup' (fun y ↦ |f y - g y|) hx]
  exact abs_sub_le_iff.2 ⟨by linarith [hle f g fun _ _ ↦ rfl],
    by linarith [hle g f fun _ _ ↦ abs_sub_comm _ _]⟩

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [show (fun x ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i x)) =
      fun x ↦ f a x ⊔ s.sup' hs (fun i ↦ f i x) from
      funext fun x ↦ Finset.sup'_cons hs (fun i ↦ f i x)]
    exact (hf a (Finset.mem_cons_self _ _)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons.2 (Or.inr hi)))

/-- Coordinatewise difference bound for `maxPool2D` in terms of entrywise input differences. -/
theorem abs_maxPool2D_sub_le (P Q : Matrix (Fin nR) (Fin nC) ℝ) (α : Fin oR) (β : Fin oC) :
    |maxPool2D hR hC hkR hkC P α β - maxPool2D hR hC hkR hkC Q α β| ≤
      (Finset.univ : Finset (Fin kR × Fin kC)).sup' ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩
        fun ij ↦ |P ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                      ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩ -
                    Q ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                      ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩| :=
  abs_sup'_sub_sup'_le _ ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩ _ _

/-- `maxPool2D` is continuous for the global entrywise topology on matrices (`remark:pooling`). -/
theorem continuous_maxPool2D : Continuous (maxPool2D hR hC hkR hkC) :=
  continuous_pi fun α ↦ continuous_pi fun β ↦
    continuous_finset_sup' (Finset.univ : Finset (Fin kR × Fin kC))
      ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩
      (fun ij (P : Matrix (Fin nR) (Fin nC) ℝ) ↦
        P ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
          ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩)
      fun _ _ ↦ (continuous_apply _).comp (continuous_apply _)

/-- `maxPool2DEuclid` is Lipschitz continuous with constant `√(oR * oC)` on `EuclideanSpace`,
hence continuous (`remark:pooling`). -/
theorem lipschitzWith_maxPool2DEuclid :
    LipschitzWith (Real.toNNReal (Real.sqrt (oR * oC))) (maxPool2DEuclid hR hC hkR hkC) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  change ‖maxPool2DEuclid hR hC hkR hkC x - maxPool2DEuclid hR hC hkR hkC y‖ ≤
    Real.sqrt (oR * oC) * ‖x - y‖
  have hsq : ‖maxPool2DEuclid hR hC hkR hkC x - maxPool2DEuclid hR hC hkR hkC y‖ ^ 2 ≤
      (Real.sqrt (oR * oC) * ‖x - y‖) ^ 2 := by
    let P := (flattenMatrixEquiv nR nC).symm x
    let Q := (flattenMatrixEquiv nR nC).symm y
    rw [show maxPool2DEuclid hR hC hkR hkC x - maxPool2DEuclid hR hC hkR hkC y =
        flattenMatrixEquiv oR oC (maxPool2D hR hC hkR hkC P - maxPool2D hR hC hkR hkC Q) by
      simp [maxPool2DEuclid, map_sub, P, Q],
      flattenMatrixEquiv_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have hle : ∀ α : Fin oR, ∀ β : Fin oC,
        (maxPool2D hR hC hkR hkC P α β - maxPool2D hR hC hkR hkC Q α β) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      intro α β
      have hsup : (Finset.univ : Finset (Fin kR × Fin kC)).sup'
          ⟨(⟨0, hkR⟩, ⟨0, hkC⟩), Finset.mem_univ _⟩
          (fun ij ↦ |P ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                        ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩ -
                      Q ⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩
                        ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩|) ≤ ‖x - y‖ :=
        Finset.sup'_le _ _ fun ij _ ↦ by
          have hidx := PiLp.norm_apply_le (x - y)
            (flattenIndex nR nC (⟨α.1 * sR + ij.1.1, by have := hR α; omega⟩,
              ⟨β.1 * sC + ij.2.1, by have := hC β; omega⟩))
          simpa [P, Q, Real.norm_eq_abs, flattenMatrixEquiv_symm_apply] using hidx
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_maxPool2D_sub_le hR hC hkR hkC P Q α β).trans hsup) 2
    refine (Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ hle α β).trans_eq ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Flattened Euclidean 2D max pooling is globally continuous (`remark:pooling`). -/
theorem continuous_maxPool2DEuclid : Continuous (maxPool2DEuclid hR hC hkR hkC) :=
  (lipschitzWith_maxPool2DEuclid hR hC hkR hkC).continuous

section MaxPoolMatrixNorm
open scoped Matrix.Norms.Elementwise

/-- `maxPool2D` is `1`-Lipschitz for the elementwise sup norm on matrices (`remark:pooling`). -/
theorem lipschitzWith_maxPool2D : LipschitzWith 1 (maxPool2D hR hC hkR hkC) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro P Q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Matrix.norm_le_iff (norm_nonneg _)]
  intro α β
  change |maxPool2D hR hC hkR hkC P α β - maxPool2D hR hC hkR hkC Q α β| ≤ ‖P - Q‖
  exact (abs_maxPool2D_sub_le hR hC hkR hkC P Q α β).trans
    (Finset.sup'_le _ _ fun ij _ ↦ Matrix.norm_apply_le_norm (P - Q))

end MaxPoolMatrixNorm

end MaxPooling

/-! ### Smooth `logSumExp` and `softmax` Approximations (`remark:pooling`, `manuscript.tex:441`) -/

section SmoothApproximations

/-- Smooth log-sum-exp approximation to `max` (`remark:pooling`, `manuscript.tex:441`). -/
def logSumExp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.logSumExp x.ofLp

lemma logSumExp_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    logSumExp x = Real.log (∑ i : Fin d, Real.exp (x i)) :=
  Finset.logSumExp_def Finset.univ x.ofLp

/-- Smooth softmax map `x ↦ (exp(x_i) / ∑_j exp(x_j))_i` (`remark:pooling`,
`manuscript.tex:441`). -/
def softmax {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Finset.univ.softmax x.ofLp)

lemma softmax_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    softmax x = WithLp.toLp 2 (Finset.univ.softmax x.ofLp) := by rfl

@[simp] lemma softmax_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softmax x i = Real.exp (x i) / ∑ j : Fin d, Real.exp (x j) :=
  Finset.softmax_apply Finset.univ x.ofLp i

private lemma sum_exp_pos {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ i : Fin d, Real.exp (x i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (x i)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

private lemma contDiff_sum_exp (d : ℕ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, Real.exp (x i)) :=
  ContDiff.sum fun i _ ↦ Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- `logSumExp` is smooth (`ContDiff ℝ ⊤`) on `ℝ^d` whenever `0 < d` (`remark:pooling`). -/
theorem contDiff_logSumExp {d : ℕ} (hd : 0 < d) : ContDiff ℝ ⊤ (logSumExp (d := d)) := by
  rw [show (logSumExp (d := d)) = fun x ↦ Real.log (∑ i : Fin d, Real.exp (x i)) from
    funext logSumExp_def]
  exact (contDiff_sum_exp d).log fun x ↦ (sum_exp_pos hd x).ne'

/-- `softmax` is smooth (`ContDiff ℝ ⊤`) on `ℝ^d` whenever `0 < d` (`remark:pooling`). -/
theorem contDiff_softmax {d : ℕ} (hd : 0 < d) : ContDiff ℝ ⊤ (softmax (d := d)) := by
  have heq : (softmax (d := d)) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Real.exp (x i) / ∑ j : Fin d, Real.exp (x j)) := by
    ext x i; exact softmax_apply x i
  rw [heq]
  exact (toLpCLM d).contDiff.comp <| contDiff_pi.2 fun i ↦
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div
      (contDiff_sum_exp d) fun x ↦ (sum_exp_pos hd x).ne'

/-- Coordinate lower bound `x_i ≤ logSumExp x` (`remark:pooling`). -/
theorem le_logSumExp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x i ≤ logSumExp x :=
  Finset.le_logSumExp x.ofLp (Finset.mem_univ i)

/-- Upper bound `logSumExp x ≤ max_i x_i + log d` for `0 < d` (`remark:pooling`). -/
theorem logSumExp_le_sup'_add_log {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    logSumExp x ≤
      (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ x i) + Real.log d := by
  simpa [logSumExp] using
    Finset.logSumExp_le_sup'_add_log_card (⟨⟨0, hd⟩, Finset.mem_univ _⟩) x.ofLp

/-- Upper bound `logSumExp x ≤ max_i x_i + log d` for `0 < d` (`remark:pooling`). -/
theorem logSumExp_le_add_log {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    logSumExp x ≤
      (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ x i) + Real.log d :=
  logSumExp_le_sup'_add_log hd x

/-- Softmax coordinates sum to `1` whenever `0 < d` (`remark:pooling`). -/
theorem sum_softmax {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, softmax x i = 1 :=
  Finset.sum_softmax ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x.ofLp

/-- Every coordinate of `softmax x` is strictly positive whenever `0 < d` (`remark:pooling`). -/
theorem softmax_pos {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 < softmax x i :=
  Finset.softmax_pos ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x.ofLp i

/-- Pullback `Manifold.SingularRiemannianMetric` of the Euclidean metric along `softmax` (`0 < d`).
-/
def softmaxPullbackMetric {d : ℕ} (hd : 0 < d)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0 U :=
  pullbackFromAmbient U (softmax (d := d))
    ((contDiff_softmax hd).contDiffOn.of_le le_top)
    (ofEuclidean (EuclideanSpace ℝ (Fin d)) 0)

/-- The constant vector `(1, ..., 1)` lies in the kernel of `D(softmax)_p` and hence in the
null subspace of `softmaxPullbackMetric` at every point `p : U`. -/
theorem softmax_constVec_mem_nullSubspace {d : ℕ} (hd : 0 < d)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (p : U) :
    (tangentToAmbient p).symm (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) ∈
      (softmaxPullbackMetric hd U).nullSubspace p := by
  let cVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  rw [softmaxPullbackMetric,
    mem_nullSubspace_pullbackFromAmbient_iff _ _ _ _ (isPosDef_ofEuclidean 0),
    ContinuousLinearEquiv.apply_symm_apply]
  have hconst : (fun t : ℝ ↦ softmax (p.1 + t • cVec)) = fun _ ↦ softmax p.1 := by
    ext t i
    have hshift : (p.1 + t • cVec).ofLp = fun j : Fin d ↦ p.1.ofLp j + t := by
      ext j; simp [cVec]
    rw [softmax_def, softmax_def]
    simp only [hshift, Finset.softmax_add_const]
  have hd_at : HasFDerivAt (softmax (d := d)) (fderiv ℝ (softmax (d := d)) p.1)
      (p.1 + (0 : ℝ) • cVec) := by
    simpa using ((contDiff_softmax hd).differentiable (by simp) p.1).hasFDerivAt
  have hdiff : HasDerivAt (fun t : ℝ ↦ softmax (p.1 + t • cVec))
      (fderiv ℝ (softmax (d := d)) p.1 cVec) 0 := by
    simpa [Function.comp_def] using
      hd_at.comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).smul_const cVec).const_add p.1)
  have hzero : HasDerivAt (fun t : ℝ ↦ softmax (p.1 + t • cVec)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (softmax p.1)
  exact hdiff.unique hzero

end SmoothApproximations

end

end Papers.arxiv_2404_06104

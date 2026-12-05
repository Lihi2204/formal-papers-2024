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

public import Papers.arxiv_2412_00516.BeckmannWeakDuality
public import Papers.arxiv_2412_00516.ConvexOrderPrelim

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Strong Second-Order Beckmann Duality and Dual Attainment

Strong second-order Kantorovich–Rubinstein / Beckmann duality, dual measure attainment, and the
cross-norm counterexample for *Kantorovich-Rubinstein duality theory for the Hessian*
(`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Smooth compact-support primal value and Moreau–Fenchel / RMK dual attainment**:
   `hessianRegValueNorm`, `exists_minimizer_beckmannValueNorm`,
   `hessianDualValueNorm_eq_beckmannValueNorm`, and `hessianRegValueNorm_eq_beckmannValueNorm`.
2. **Spectral-nuclear specialization and discrepancy counterexample**:
   `exists_maximizer_hessianKRValue`, `exists_minimizer_beckmannValue`,
   `hessianKRValue_eq_beckmannValue`, and `erratum_prop2_1_literal_mismatch`.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 2.1 `\label{dualclassic}` (lines 744–844), Proposition 2.1 `\label{nogap-classic}`:
  `hessianRegValueNorm`, `exists_minimizer_beckmannValueNorm`,
  `hessianDualValueNorm_eq_beckmannValueNorm`, `hessianRegValueNorm_eq_beckmannValueNorm`,
  `exists_maximizer_hessianKRValue`, `exists_minimizer_beckmannValue`,
  `hessianKRValue_eq_beckmannValue`.

## Formalization notes

* In `arXiv:2412.00516v3`, Subsection 2.1, Proposition 2.1 `\label{nogap-classic}` (lines 753–768),
  Eq. `(2.3)` defines $\mathcal{I}(f)$ with the fixed constraint $\mathrm{Lip}(\nabla u) \le 1$
  (spectral norm), whereas Eq. `(2.4)` defines $\mathcal{I}'(f)$ using the polar $\varrho^0$ of an
  arbitrary norm $\varrho$ on $\mathcal{S}^{d \times d}$. As recorded in
  `erratum_prop2_1_literal_mismatch`, for $\varrho = 2\,\varrho_{\mathrm{op}}$ on $d = 1$ the
  fixed-spectral value `hessianKRValue f` ($1/2$) disagrees with `beckmannValueNorm ϱ f` ($1/4$);
  replacing $\mathrm{Lip}(\nabla u) \le 1$ by $\varrho(\nabla^2 u) \le 1$ a.e.
  (`hessianDualValueNorm ϱ f`) restores exact equality for all symmetric matrix norms $\varrho$.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff Convolution ENNReal Matrix
  Matrix.Norms.Frobenius NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2412_00516

/-! ### 3. Strong Second-Order Beckmann Duality and Dual Attainment -/

section StrongDuality

private lemma hessianMatrix_zero_fun {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
  ext i j; simp [hessianMatrix_apply]

/-- Regularized primal supremum $\mathcal{I}_{\mathrm{reg},\varrho}(f) =
\sup \{ \langle u, f \rangle : u \in C_c^\infty(\mathbb{R}^d),\; \varrho(\nabla^2 u) \le 1 \}$
under a general symmetric matrix norm $\varrho$. -/
noncomputable def hessianRegValueNorm {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (f : FirstOrderLoad d) : ℝ :=
  sSup { r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, ϱ (hessianMatrix u x) ≤ 1) ∧ r = f.eval u }

/-- Definitional unfolding of `hessianRegValueNorm`. -/
lemma hessianRegValueNorm_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ) (f : FirstOrderLoad d) :
    hessianRegValueNorm ϱ f =
      sSup { r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, ϱ (hessianMatrix u x) ≤ 1) ∧ r = f.eval u } :=
  by rfl

private lemma hasBoundedHessianNorm_of_contDiff_compactSupport {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (hbd : ∀ x, ϱ (hessianMatrix u x) ≤ 1) : HasBoundedHessianNorm ϱ u := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by simp)
  have hfd_cs : HasCompactSupport (fderiv ℝ (gradient u)) := by
    have hgrad_eq : gradient u = (toDual ℝ E).symm ∘ fderiv ℝ u :=
      funext fun _ ↦ (toDual ℝ E).symm_apply_eq.mpr toDual_gradient.symm
    rw [hgrad_eq]; exact ((hu_cs.fderiv ℝ).comp_left (map_zero _)).fderiv ℝ
  obtain ⟨B, hB⟩ := hfd_cs.exists_bound_of_continuous
    (((toDual ℝ E).symm.contDiff.comp (hu_c2.fderiv_right (by norm_num))).continuous_fderiv
      one_ne_zero)
  refine hasBoundedHessianNorm_iff.mpr ⟨hu_smooth.of_le (by simp),
    ⟨Real.toNNReal (max B 0), lipschitzWith_of_nnNorm_fderiv_le
      (differentiable_gradient_of_contDiff_two hu_c2) fun x ↦ ?_⟩,
    Eventually.of_forall hbd⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right B 0)]
  exact (hB x).trans (le_max_left B 0)

private lemma hessianRegValueNorm_le_hessianDualValueNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {f : FirstOrderLoad d} (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    hessianRegValueNorm ϱ f ≤ hessianDualValueNorm ϱ f := by
  rw [hessianRegValueNorm_def, hessianDualValueNorm_def]
  have hne : ({ r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, ϱ (hessianMatrix u x) ≤ 1) ∧ r = f.eval u }
      ).Nonempty :=
    ⟨(0 : ℝ), ⟨fun _ ↦ 0, contDiff_const, HasCompactSupport.zero,
      fun x ↦ by rw [hessianMatrix_zero_fun x, hϱ.map_zero]; norm_num, (eval_zero_load f).symm⟩⟩
  refine csSup_le hne fun r ⟨u, hs, hcs, hbd, hr⟩ ↦ le_csSup
    (bddAbove_hessianDualValueNorm_set hϱ hadm hbal)
    ⟨u, hasBoundedHessianNorm_of_contDiff_compactSupport hs hcs hbd, hr⟩

end StrongDuality

end Papers.arxiv_2412_00516

end

section PrivateDual

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff Convolution ENNReal Matrix
  Matrix.Norms.Frobenius NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2412_00516

private def matOfEuclid {d : ℕ} (v : EuclideanSpace ℝ (Fin d × Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

private def euclidOfMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin d) := WithLp.toLp 2 fun p : Fin d × Fin d ↦ A p.1 p.2

private lemma matOfEuclid_euclidOfMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matOfEuclid (euclidOfMat A) = A := by ext i j; rfl
private lemma matOfEuclid_zero {d : ℕ} :
    matOfEuclid (0 : EuclideanSpace ℝ (Fin d × Fin d)) = 0 := by ext i j; rfl
private lemma euclidOfMat_zero {d : ℕ} :
    euclidOfMat (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by ext p; rfl
private lemma matOfEuclid_add {d : ℕ} (v w : EuclideanSpace ℝ (Fin d × Fin d)) :
    matOfEuclid (v + w) = matOfEuclid v + matOfEuclid w := by ext i j; rfl
private lemma matOfEuclid_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    matOfEuclid (c • v) = c • matOfEuclid v := by ext i j; rfl
private lemma matOfEuclid_sub {d : ℕ} (v w : EuclideanSpace ℝ (Fin d × Fin d)) :
    matOfEuclid (v - w) = matOfEuclid v - matOfEuclid w := by ext i j; rfl

private lemma matOfEuclid_inj {d : ℕ} {v w : EuclideanSpace ℝ (Fin d × Fin d)}
    (h : matOfEuclid v = matOfEuclid w) : v = w := by ext ⟨i, j⟩; exact congr_fun₂ h i j

private lemma matOfEuclid_sum {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → EuclideanSpace ℝ (Fin d × Fin d)) :
    matOfEuclid (∑ a ∈ s, f a) = ∑ a ∈ s, matOfEuclid (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact matOfEuclid_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, matOfEuclid_add, ih, Finset.sum_insert ha]

private lemma matrix_sum_apply_fin {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) :
    (∑ a ∈ s, f a) p q = ∑ a ∈ s, f a p q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma euclid_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    v = ∑ i : Fin d, ∑ j : Fin d,
      matOfEuclid v i j • euclidOfMat (Matrix.single i j (1 : ℝ)) := by
  apply matOfEuclid_inj
  rw [matOfEuclid_sum]; simp_rw [matOfEuclid_sum, matOfEuclid_smul, matOfEuclid_euclidOfMat]
  ext p q
  rw [matrix_sum_apply_fin]; simp_rw [matrix_sum_apply_fin]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ q) h
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma norm_matOfEuclid {d : ℕ} (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    ‖matOfEuclid v‖ = ‖v‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, matOfEuclid, Matrix.of_apply, sq_abs, ← Fintype.sum_prod_type']
  rw [Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by norm_cast; simp [sq_abs]

private lemma norm_euclidOfMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖euclidOfMat A‖ = ‖A‖ := by
  rw [← norm_matOfEuclid, matOfEuclid_euclidOfMat]

private lemma continuous_matOfEuclid (d : ℕ) : Continuous (matOfEuclid (d := d)) :=
  continuous_matrix fun i j ↦ (PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin d × Fin d ↦ ℝ) (i, j)).continuous

private lemma continuous_euclidOfMat (d : ℕ) : Continuous (euclidOfMat (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin d ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrixInner_euclid (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d × Fin d) × EuclideanSpace ℝ (Fin d × Fin d) ↦
      matrixInner (matOfEuclid p.1) (matOfEuclid p.2)) := by
  simp_rw [matrixInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    continuous_sum_finset Finset.univ fun j _ ↦
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (j, i)).continuous.comp
        continuous_fst).mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (j, i)).continuous.comp
          continuous_snd))

private lemma eq_zero_of_mul_le_const {a : ℝ} (C : ℝ) (h : ∀ t : ℝ, t * a ≤ C) : a = 0 := by
  by_contra hne
  have h1 := h ((|C| + 1) / a)
  rw [div_mul_cancel₀ _ hne] at h1
  linarith [le_abs_self C]

private noncomputable def beckmannPerturb {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (f : FirstOrderLoad d) (ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    EReal :=
  ⨅ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : ContDiff ℝ ∞ u) (_ : HasCompactSupport u)
    (_ : ∀ x, ϱ (hessianMatrix u x + symmProj (matOfEuclid (ζ x))) ≤ 1),
    ((-f.eval u : ℝ) : EReal)

private lemma norm_symmProj_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ‖symmProj A‖ ≤ ‖A‖ := by
  rw [symmProj_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htr := norm_add_le A Aᵀ
  rw [Matrix.frobenius_norm_transpose] at htr; linarith

private lemma beckmannPerturb_properties {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    Convex ℝ { p : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)) × ℝ |
        beckmannPerturb ϱ f p.1 ≤ p.2 } ∧
      (∀ ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)),
        beckmannPerturb ϱ f ζ ≠ ⊥) ∧
      (∃ r > 0, ∀ ζ ∈ Metric.closedBall
          (0 : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) r,
        beckmannPerturb ϱ f ζ ≤ (0 : EReal)) ∧
      beckmannPerturb ϱ f 0 = ((-hessianRegValueNorm ϱ f : ℝ) : EReal) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hϱ.equiv_frobenius
  obtain ⟨M_f, hM_sup⟩ := bddAbove_hessianDualValueNorm_set hϱ hadm hbal
  have hζ_norm : ∀ (ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) x,
      ‖matOfEuclid (ζ x)‖ ≤ ‖ζ‖ := fun ζ x ↦ by
    rw [norm_matOfEuclid, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm ζ.toBCF x
  have hconv : Convex ℝ { p : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)) × ℝ |
      beckmannPerturb ϱ f p.1 ≤ p.2 } := by
    rintro ⟨ζ₁, t₁⟩ hp₁ ⟨ζ₂, t₂⟩ hp₂ a b ha hb hab
    change beckmannPerturb ϱ f (a • ζ₁ + b • ζ₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot => simp at hz
    | top => exact le_top
    | coe r =>
      have hr : a * t₁ + b * t₂ < r := EReal.coe_lt_coe_iff.mp hz
      let δ : ℝ := (r - (a * t₁ + b * t₂)) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hex : ∀ (ζ₀ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) (t₀ : ℝ),
          beckmannPerturb ϱ f ζ₀ ≤ (t₀ : EReal) →
          ∃ u₀, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
            (∀ x, ϱ (hessianMatrix u₀ x + symmProj (matOfEuclid (ζ₀ x))) ≤ 1) ∧
            -f.eval u₀ ≤ t₀ + δ :=
        fun ζ₀ t₀ hp₀ ↦ by
          by_contra hall; push Not at hall
          have hle : ((t₀ + δ : ℝ) : EReal) ≤ beckmannPerturb ϱ f ζ₀ := by
            unfold beckmannPerturb
            exact le_iInf fun u ↦ le_iInf fun hs ↦ le_iInf fun hcs ↦ le_iInf fun hb0 ↦
              EReal.coe_le_coe_iff.mpr (hall u hs hcs hb0).le
          exact not_lt_of_ge (EReal.coe_le_coe_iff.mp (hle.trans hp₀)) (by linarith)
      obtain ⟨u₁, hs₁, hcs₁, hb₁, he₁⟩ := hex ζ₁ t₁ hp₁
      obtain ⟨u₂, hs₂, hcs₂, hb₂, he₂⟩ := hex ζ₂ t₂ hp₂
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ a * u₁ x + b * u₂ x
      have hu_s : ContDiff ℝ ∞ u := (contDiff_const.mul hs₁).add (contDiff_const.mul hs₂)
      have hu_cs : HasCompactSupport u :=
        (hcs₁.comp_left (mul_zero a)).add (hcs₂.comp_left (mul_zero b))
      have hu_bd : ∀ x,
          ϱ (hessianMatrix u x + symmProj (matOfEuclid ((a • ζ₁ + b • ζ₂) x))) ≤ 1 := fun x ↦ by
        have hcomb : hessianMatrix u x + symmProj (matOfEuclid ((a • ζ₁ + b • ζ₂) x)) =
            a • (hessianMatrix u₁ x + symmProj (matOfEuclid (ζ₁ x))) +
              b • (hessianMatrix u₂ x + symmProj (matOfEuclid (ζ₂ x))) := by
          rw [hessianMatrix_linear hs₁ hs₂ a b x]
          change a • hessianMatrix u₁ x + b • hessianMatrix u₂ x +
            symmProj (matOfEuclid (a • ζ₁ x + b • ζ₂ x)) = _
          rw [matOfEuclid_add, matOfEuclid_smul, matOfEuclid_smul]
          simp only [symmProj_def, Matrix.transpose_add, Matrix.transpose_smul]; module
        rw [hcomb]
        have hs1 := (isSymm_hessianMatrix (hs₁.of_le (by norm_num)) x).add
          (isSymm_symmProj (matOfEuclid (ζ₁ x)))
        have hs2 := (isSymm_hessianMatrix (hs₂.of_le (by norm_num)) x).add
          (isSymm_symmProj (matOfEuclid (ζ₂ x)))
        calc ϱ (a • (hessianMatrix u₁ x + symmProj (matOfEuclid (ζ₁ x))) +
                b • (hessianMatrix u₂ x + symmProj (matOfEuclid (ζ₂ x))))
            ≤ ϱ (a • (hessianMatrix u₁ x + symmProj (matOfEuclid (ζ₁ x)))) +
                ϱ (b • (hessianMatrix u₂ x + symmProj (matOfEuclid (ζ₂ x)))) :=
              hϱ.add_le (hs1.smul a) (hs2.smul b)
          _ = a * ϱ (hessianMatrix u₁ x + symmProj (matOfEuclid (ζ₁ x))) +
                b * ϱ (hessianMatrix u₂ x + symmProj (matOfEuclid (ζ₂ x))) := by
              rw [hϱ.map_smul a hs1, hϱ.map_smul b hs2, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hb₁ x) ha)
                (mul_le_mul_of_nonneg_left (hb₂ x) hb)
          _ = 1 := by linarith
      have hleb : beckmannPerturb ϱ f (a • ζ₁ + b • ζ₂) ≤ ((-f.eval u : ℝ) : EReal) := by
        unfold beckmannPerturb
        exact iInf_le_of_le u (iInf_le_of_le hu_s (iInf_le_of_le hu_cs
          (iInf_le_of_le hu_bd le_rfl)))
      refine hleb.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [eval_linear_of_contDiff_compactSupport hs₁ hcs₁ hs₂ hcs₂ a b]
      have h1 := mul_le_mul_of_nonneg_left he₁ ha
      have h2 := mul_le_mul_of_nonneg_left he₂ hb
      have h3 : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
      have hsum : -(a * f.eval u₁ + b * f.eval u₂) ≤ a * t₁ + b * t₂ + δ := by linarith
      dsimp [δ] at hsum; linarith
  have hnbot : ∀ ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)),
      beckmannPerturb ϱ f ζ ≠ ⊥ := fun ζ ↦ by
    let s : ℝ := 1 + c₂ * ‖ζ‖
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hlow : ((-(s * M_f) : ℝ) : EReal) ≤ beckmannPerturb ϱ f ζ := by
      unfold beckmannPerturb
      refine le_iInf fun u ↦ le_iInf fun hu_s ↦ le_iInf fun hu_cs ↦ le_iInf fun hu_bd ↦ ?_
      rw [EReal.coe_le_coe_iff]
      let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s⁻¹ * u x
      have hv_bd : ∀ x, ϱ (hessianMatrix v x) ≤ 1 := fun x ↦ by
        have hHu_symm := isSymm_hessianMatrix (hu_s.of_le (by norm_num)) x
        have hHu_le : ϱ (hessianMatrix u x) ≤ s := by
          rw [show hessianMatrix u x =
            (hessianMatrix u x + symmProj (matOfEuclid (ζ x))) +
              (-symmProj (matOfEuclid (ζ x))) by abel]
          calc ϱ ((hessianMatrix u x + symmProj (matOfEuclid (ζ x))) +
                  (-symmProj (matOfEuclid (ζ x))))
              ≤ ϱ (hessianMatrix u x + symmProj (matOfEuclid (ζ x))) +
                  ϱ (-symmProj (matOfEuclid (ζ x))) :=
                hϱ.add_le (hHu_symm.add (isSymm_symmProj _)) (isSymm_symmProj _).neg
            _ ≤ 1 + c₂ * ‖-symmProj (matOfEuclid (ζ x))‖ :=
                add_le_add (hu_bd x) (hbd _ (isSymm_symmProj _).neg).2
            _ ≤ 1 + c₂ * ‖ζ‖ := by
                rw [norm_neg]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  ((norm_symmProj_le (matOfEuclid (ζ x))).trans (hζ_norm ζ x)) hc₂.le)
        rw [hessianMatrix_const_mul s⁻¹ ((hu_s.of_le (by simp)).differentiable one_ne_zero)
          (differentiable_gradient_of_contDiff_two (hu_s.of_le (by norm_num)) x),
          hϱ.map_smul s⁻¹ hHu_symm, abs_of_pos (inv_pos.mpr hs_pos)]
        exact (inv_mul_le_iff₀ hs_pos).mpr (hHu_le.trans_eq (mul_one s).symm)
      have hMv : f.eval v ≤ M_f := hM_sup ⟨v, hasBoundedHessianNorm_of_contDiff_compactSupport
        (contDiff_const.mul hu_s) (hu_cs.comp_left (mul_zero s⁻¹)) hv_bd, rfl⟩
      have hev : f.eval v = s⁻¹ * f.eval u := by
        simpa [v] using eval_linear_of_contDiff_compactSupport hu_s hu_cs
          (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero s⁻¹ 0
      rw [hev] at hMv
      have hfu : f.eval u ≤ s * M_f := (inv_mul_le_iff₀ hs_pos).mp hMv
      linarith
    exact fun hbot ↦ by rw [hbot] at hlow; exact not_lt_of_ge hlow (EReal.bot_lt_coe _)
  have hball : ∀ ζ ∈ Metric.closedBall
      (0 : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) c₂⁻¹,
      beckmannPerturb ϱ f ζ ≤ (0 : EReal) := fun ζ hζ ↦ by
    have hζ_le : ‖ζ‖ ≤ c₂⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hz_bd : ∀ x, ϱ (hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x +
        symmProj (matOfEuclid (ζ x))) ≤ 1 := fun x ↦ by
      rw [hessianMatrix_zero_fun x, zero_add]
      exact ((hbd _ (isSymm_symmProj _)).2).trans ((mul_le_mul_of_nonneg_left
        ((norm_symmProj_le (matOfEuclid (ζ x))).trans ((hζ_norm ζ x).trans hζ_le)) hc₂.le).trans_eq
        (mul_inv_cancel₀ hc₂.ne'))
    have hle0 : beckmannPerturb ϱ f ζ ≤ ((-f.eval (fun _ ↦ 0) : ℝ) : EReal) := by
      unfold beckmannPerturb
      exact iInf_le_of_le (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (iInf_le_of_le contDiff_const (iInf_le_of_le HasCompactSupport.zero
          (iInf_le_of_le hz_bd le_rfl)))
    exact hle0.trans (by rw [eval_zero_load]; simp)
  have h0_eq : beckmannPerturb ϱ f 0 = ((-hessianRegValueNorm ϱ f : ℝ) : EReal) := by
    have h0_top : beckmannPerturb ϱ f 0 ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 0)
        (hball 0 (Metric.mem_closedBall_self (by positivity)))
    let v₀ : ℝ := (beckmannPerturb ϱ f 0).toReal
    have hv₀_coe : beckmannPerturb ϱ f 0 = (v₀ : EReal) :=
      (EReal.coe_toReal h0_top (hnbot 0)).symm
    have hne_s : ({ r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, ϱ (hessianMatrix u x) ≤ 1) ∧ r = f.eval u }
        ).Nonempty :=
      ⟨(0 : ℝ), ⟨fun _ ↦ 0, contDiff_const, HasCompactSupport.zero,
        fun x ↦ by rw [hessianMatrix_zero_fun x, hϱ.map_zero]; norm_num, (eval_zero_load f).symm⟩⟩
    have hv_eq : hessianRegValueNorm ϱ f = -v₀ := by
      refine le_antisymm (csSup_le hne_s fun r ⟨u, hs, hcs, hbd, hr⟩ ↦ ?_) ?_
      · have hle : ((v₀ : ℝ) : EReal) ≤ ((-f.eval u : ℝ) : EReal) := by
          rw [← hv₀_coe]; unfold beckmannPerturb
          refine iInf_le_of_le u (iInf_le_of_le hs (iInf_le_of_le hcs (iInf_le_of_le ?_ le_rfl)))
          intro x; simpa [matOfEuclid_zero, symmProj_def] using hbd x
        linarith [EReal.coe_le_coe_iff.mp hle]
      · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
        by_contra hall; push Not at hall
        have hle : ((-r : ℝ) : EReal) ≤ beckmannPerturb ϱ f 0 := by
          unfold beckmannPerturb
          exact le_iInf fun u ↦ le_iInf fun hs ↦ le_iInf fun hcs ↦ le_iInf fun hbd ↦
            EReal.coe_le_coe_iff.mpr (by
              have hfu : f.eval u ≤ hessianRegValueNorm ϱ f := by
                rw [hessianRegValueNorm_def]
                exact le_csSup
                  ((bddAbove_hessianDualValueNorm_set hϱ hadm hbal).mono
                    (fun s hs_mem ↦ by
                      rcases hs_mem with ⟨w, hws, hwcs, hwbd, hws_eq⟩
                      exact ⟨w, hasBoundedHessianNorm_of_contDiff_compactSupport hws hwcs hwbd,
                        hws_eq⟩))
                  ⟨u, hs, hcs, fun x ↦ by simpa [matOfEuclid_zero, symmProj_def] using hbd x, rfl⟩
              linarith)
        rw [hv₀_coe, EReal.coe_le_coe_iff] at hle; linarith
    rw [hv₀_coe, hv_eq, neg_neg]
  exact ⟨hconv, hnbot, ⟨c₂⁻¹, inv_pos.mpr hc₂, hball⟩, h0_eq⟩

private noncomputable def argmaxMat {d : ℕ} (q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => q 0
  | k + 1 =>
      let prev := argmaxMat q S k
      if (prev * S).trace < (q (k + 1) * S).trace then q (k + 1) else prev

private lemma measurable_matrix_trace_mul {d : ℕ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ (A x * B x).trace) := by
  have hentry : ∀ {N : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      Measurable N → ∀ i j : Fin d, Measurable (fun x ↦ N x i j) := fun hN i j ↦
    measurable_pi_iff.mp (measurable_pi_iff.mp hN i) j
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (hentry hA i j).mul (hentry hB j i)

private lemma measurable_argmaxMat {d : ℕ} (q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {M' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hM' : Measurable M') (k : ℕ) :
    Measurable (fun x ↦ argmaxMat q (M' x) k) := by
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
    dsimp only [argmaxMat]
    exact Measurable.ite
      (measurableSet_lt (measurable_matrix_trace_mul ih hM')
        (measurable_matrix_trace_mul measurable_const hM'))
      measurable_const ih

private lemma exists_matrixMeasure_representing_c0_dual {d : ℕ}
    (xstar₀ : StrongDual ℝ C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    ∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
      ∀ ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)),
        xstar₀ ζ = pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ := by
  let E := EuclideanSpace ℝ (Fin d)
  let V := EuclideanSpace ℝ (Fin d × Fin d)
  let embedCc : V → C_c(E, ℝ) → C₀(E, V) := fun B g ↦
    ⟨⟨fun x ↦ g x • B, g.continuous.smul continuous_const⟩,
      HasCompactSupport.is_zero_at_infty
        (HasCompactSupport.comp_left (g := fun t : ℝ ↦ t • B) g.hasCompactSupport'
          (zero_smul ℝ B))⟩
  have hembed_norm : ∀ (B : V) (g : C_c(E, ℝ)),
      ‖embedCc B g‖ ≤ ‖g.toBoundedContinuousFunction‖ * ‖B‖ := fun B g ↦ by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x; change ‖g x • B‖ ≤ _; rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction x) (norm_nonneg B)
  let eBasis : Fin d → Fin d → V := fun i j ↦ euclidOfMat (Matrix.single i j (1 : ℝ))
  let Λ : Fin d → Fin d → C_c(E, ℝ) →ₗ[ℝ] ℝ := fun i j ↦
    { toFun := fun g ↦ xstar₀ (embedCc (eBasis i j) g)
      map_add' := fun g₁ g₂ ↦ by
        have heq : embedCc (eBasis i j) (g₁ + g₂) =
            embedCc (eBasis i j) g₁ + embedCc (eBasis i j) g₂ := by
          ext x p; exact congrArg (fun v : V ↦ v p) (add_smul (g₁ x) (g₂ x) (eBasis i j))
        rw [heq, map_add]
      map_smul' := fun r g ↦ by
        have heq : embedCc (eBasis i j) (r • g) = r • embedCc (eBasis i j) g := by
          ext x p; exact congrArg (fun v : V ↦ v p) (mul_smul r (g x) (eBasis i j))
        rw [heq, map_smul]; rfl }
  have hΛ_ord : ∀ i j (f₀ : C_c(E, ℝ)), BddAbove (Λ i j '' Set.Icc 0 f₀) := fun i j f₀ ↦ by
    refine ⟨‖xstar₀‖ * (‖f₀.toBoundedContinuousFunction‖ * ‖eBasis i j‖), ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ xstar₀.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hembed_norm _ g).trans (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_) (norm_nonneg _)))
        (norm_nonneg xstar₀)))
    rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, Real.norm_eq_abs,
      abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm f₀.toBoundedContinuousFunction x))
  let Ppos := fun i j ↦ TauCeti.RealRMK.posPart (Λ i j) (hΛ_ord i j)
  let Pneg := fun i j ↦ TauCeti.RealRMK.negPart (Λ i j) (hΛ_ord i j)
  let μpos : Fin d → Fin d → Measure E := fun i j ↦ _root_.RealRMK.rieszMeasure (Ppos i j)
  let μneg : Fin d → Fin d → Measure E := fun i j ↦ _root_.RealRMK.rieszMeasure (Pneg i j)
  have hP_unit : ∀ i j (g : C_c(E, ℝ)), (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Ppos i j g ≤ ‖xstar₀‖ * ‖eBasis i j‖ ∧ Pneg i j g ≤ ‖xstar₀‖ * ‖eBasis i j‖ :=
    fun i j g hg0 hg1 ↦ by
      have hb : ∀ h : C_c(E, ℝ), 0 ≤ h → h ≤ g → |Λ i j h| ≤ ‖xstar₀‖ * ‖eBasis i j‖ :=
        fun h hh0 hhg ↦
          (Real.norm_eq_abs _ ▸ xstar₀.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((hembed_norm _ h).trans ((mul_le_mul_of_nonneg_right
              ((BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ by
                rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
                  Real.norm_eq_abs, abs_of_nonneg (hh0 x)]
                exact (hhg x).trans (hg1 x)) (norm_nonneg _)).trans_eq (one_mul _)))
              (norm_nonneg xstar₀))
      exact ⟨TauCeti.RealRMK.posPart_apply_le _ (fun x ↦ hg0 x) fun h hh0 hhg ↦
          (le_abs_self _).trans (hb h hh0 hhg),
        TauCeti.RealRMK.negPart_apply_le _ (fun x ↦ hg0 x) fun h hh0 hhg ↦
          (neg_le_abs _).trans (hb h hh0 hhg)⟩
  have hfin_riesz : ∀ (P : C_c(E, ℝ) →ₚ[ℝ] ℝ) (M : ℝ),
      (∀ g : C_c(E, ℝ), (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → P g ≤ M) →
      IsFiniteMeasure (_root_.RealRMK.rieszMeasure P) := fun P M hPM ↦ by
    constructor; have hreg : (_root_.RealRMK.rieszMeasure P).Regular := inferInstance
    refine (?_ : _root_.RealRMK.rieszMeasure P Set.univ ≤ ENNReal.ofReal M).trans_lt
      ENNReal.ofReal_lt_top
    rw [hreg.innerRegular.measure_eq_iSup isOpen_univ]
    refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let ψ : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
    exact (_root_.RealRMK.rieszMeasure_le_of_eq_one P (fun _ ↦ ψ.nonneg) hK fun _ hx ↦
      ψ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx))).trans
      (ENNReal.ofReal_le_ofReal (hPM ⟨⟨ψ, ψ.continuous⟩, ψ.hasCompactSupport⟩
        (fun _ ↦ ψ.nonneg) (fun _ ↦ ψ.le_one)))
  have hfin_pos : ∀ i j, IsFiniteMeasure (μpos i j) := fun i j ↦
    hfin_riesz (Ppos i j) _ fun g h0 h1 ↦ (hP_unit i j g h0 h1).1
  have hfin_neg : ∀ i j, IsFiniteMeasure (μneg i j) := fun i j ↦
    hfin_riesz (Pneg i j) _ fun g h0 h1 ↦ (hP_unit i j g h0 h1).2
  let s : Fin d → Fin d → SignedMeasure E := fun i j ↦
    (μpos i j).toSignedMeasure - (μneg i j).toSignedMeasure
  let singleCLM : Fin d → Fin d → ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ := fun i j ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))
  let σ : VectorMeasure E (Matrix (Fin d) (Fin d) ℝ) :=
    ∑ i : Fin d, ∑ j : Fin d, VectorMeasure.mapRangeL (singleCLM i j) (s i j)
  have hme_sum : ∀ (S : Finset (Fin d))
      (F : Fin d → VectorMeasure E (Matrix (Fin d) (Fin d) ℝ)) (p q : Fin d),
      (∑ a ∈ S, F a).matrixEntry p q = ∑ a ∈ S, (F a).matrixEntry p q := by
    classical
    intro S F p q
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, VectorMeasure.matrixEntry_add, ih,
        Finset.sum_insert ha]
  have hσ_entry : ∀ p q, σ.matrixEntry p q = s p q := fun p q ↦ by
    dsimp only [σ]
    rw [hme_sum]
    simp_rw [hme_sum]
    have hsingle_entry : ∀ a b : Fin d,
        (VectorMeasure.mapRangeL (singleCLM a b) (s a b)).matrixEntry p q =
          if a = p ∧ b = q then s a b else 0 := fun a b ↦ by
      ext A; rw [VectorMeasure.matrixEntry_apply, VectorMeasure.mapRangeL_apply]
      dsimp only [singleCLM]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.single_apply]
      by_cases hab : a = p ∧ b = q <;> simp [hab]
    simp_rw [hsingle_entry]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ q) h
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
    · intro h; exact absurd (Finset.mem_univ p) h
  refine ⟨σ, fun ζ ↦ ?_⟩
  let ψ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let ζₙ : ℕ → C₀(E, V) := fun n ↦
    ⟨⟨fun x ↦ ψ n x • ζ x, (ψ n).continuous.smul ζ.continuous⟩,
      HasCompactSupport.is_zero_at_infty ((ψ n).hasCompactSupport.smul_right)⟩
  have hc0_sum : ∀ (S : Finset (Fin d)) (F : Fin d → C₀(E, V)) (x : E),
      (∑ a ∈ S, F a) x = ∑ a ∈ S, F a x := by
    classical
    intro S F x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hζₙ_val : ∀ n, xstar₀ (ζₙ n) = pairMatrix (fun x ↦ matOfEuclid (ζₙ n x)) σ := fun n ↦ by
    let g : Fin d → Fin d → C_c(E, ℝ) := fun i j ↦
      ⟨⟨fun x ↦ ψ n x * ζ x (i, j), (ψ n).continuous.mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (i, j)).continuous.comp
          ζ.continuous)⟩,
        ((ψ n).hasCompactSupport.mul_right)⟩
    have hdecomp : ζₙ n = ∑ i : Fin d, ∑ j : Fin d, embedCc (eBasis i j) (g i j) :=
      DFunLike.ext _ _ fun x ↦ by
        rw [hc0_sum]; simp_rw [hc0_sum]
        exact euclid_eq_sum_single (ζₙ n x)
    have hlhs : xstar₀ (ζₙ n) = ∑ i : Fin d, ∑ j : Fin d, Λ i j (g i j) := by
      rw [hdecomp, map_sum]; simp_rw [map_sum]; rfl
    rw [hlhs, pairMatrix_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have := hfin_pos i j; have := hfin_neg i j
    have hg_int : ∀ (μ : Measure E) [IsFiniteMeasure μ], Integrable (fun x ↦ g i j x) μ :=
      fun _ _ ↦ (g i j).continuous.integrable_of_hasCompactSupport (g i j).hasCompactSupport'
    change Λ i j (g i j) = pairSigned (fun x ↦ g i j x) (σ.matrixEntry i j)
    rw [hσ_entry, pairSigned_toSignedMeasure_sub (hg_int _) (hg_int _)]
    exact (TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
      (hΛ_ord i j) (g i j)).symm
  have hζₙ_tend : Tendsto ζₙ atTop (𝓝 ζ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK, hKc⟩ := Filter.mem_cocompact.mp
      ((zero_at_infty ζ).eventually (Metric.ball_mem_nhds (0 : V) (half_pos hε)))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [Filter.eventually_gt_atTop ⌈max R 0⌉₊] with n hn
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun x ↦ ?_).trans_lt
      (half_lt_self hε)
    change ‖ψ n x • ζ x - ζ x‖ ≤ ε / 2
    have hsub : ψ n x • ζ x - ζ x = (ψ n x - 1) • ζ x := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    by_cases hxR : ‖x‖ ≤ (n : ℝ) + 1
    · simp [(ψ n).one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff] using hxR),
        (half_pos hε).le]
    · push Not at hxR
      have hxK : x ∉ K := fun hx ↦ by
        have hxr : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
        have hRn : R < (n : ℝ) + 1 :=
          (le_max_left R 0).trans_lt
            ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_of_lt hn))
        linarith
      have hζx : ‖ζ x‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hKc hxK
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [(ψ n).nonneg (x := x)],
        by linarith [(ψ n).le_one (x := x)]⟩) hζx.le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  have hpair_tend :
      Tendsto (fun n ↦ pairMatrix (fun x ↦ matOfEuclid (ζₙ n x)) σ) atTop
        (𝓝 (pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ)) := by
    simp_rw [pairMatrix_def]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have := hfin_pos i j; have := hfin_neg i j
    have hbd : ∀ x, |ζ x (i, j)| ≤ ‖ζ‖ := fun x ↦
      (PiLp.norm_apply_le (ζ x) (i, j)).trans (by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm ζ.toBCF x)
    have hc_ij : Continuous (fun x ↦ ζ x (i, j)) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (i, j)).continuous.comp ζ.continuous
    have hprod_bd : ∀ (n : ℕ) (x : E), ‖ψ n x * ζ x (i, j)‖ ≤ ‖ζ‖ := fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ψ n).nonneg]
      exact (mul_le_mul (ψ n).le_one (hbd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint_m : ∀ (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ),
        Integrable (fun x ↦ ψ n x * ζ x (i, j)) μ := fun μ _ n ↦
      (integrable_const ‖ζ‖).mono' ((ψ n).continuous.mul hc_ij).aestronglyMeasurable
        (ae_of_all _ (hprod_bd n))
    have ht_meas : ∀ (μ : Measure E) [IsFiniteMeasure μ],
        Tendsto (fun n ↦ ∫ x, ψ n x * ζ x (i, j) ∂μ) atTop (𝓝 (∫ x, ζ x (i, j) ∂μ)) :=
      fun μ _ ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ζ‖)
        (fun n ↦ ((ψ n).continuous.mul hc_ij).aestronglyMeasurable) (integrable_const ‖ζ‖)
        (fun n ↦ ae_of_all _ (hprod_bd n))
        (ae_of_all _ fun x ↦ by
          have hev : ∀ᶠ n in atTop, ψ n x * ζ x (i, j) = ζ x (i, j) := by
            filter_upwards [Filter.eventually_gt_atTop ⌈‖x‖⌉₊] with n hn
            have hxr : x ∈ closedBall 0 (ψ n).rIn := by
              rw [mem_closedBall_zero_iff]; dsimp [ψ]
              exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_succ_of_lt hn).le)
            rw [(ψ n).one_of_mem_closedBall hxr, one_mul]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have heq_n : ∀ n, pairSigned (fun x ↦ matOfEuclid (ζₙ n x) i j) (σ.matrixEntry i j) =
        (∫ x, ψ n x * ζ x (i, j) ∂μpos i j) - ∫ x, ψ n x * ζ x (i, j) ∂μneg i j := fun n ↦ by
      rw [hσ_entry]; exact pairSigned_toSignedMeasure_sub (hint_m _ n) (hint_m _ n)
    have heq_lim : pairSigned (fun x ↦ matOfEuclid (ζ x) i j) (σ.matrixEntry i j) =
        (∫ x, ζ x (i, j) ∂μpos i j) - ∫ x, ζ x (i, j) ∂μneg i j := by
      have hint0 : ∀ (μ : Measure E) [IsFiniteMeasure μ], Integrable (fun x ↦ ζ x (i, j)) μ :=
        fun _ _ ↦ (integrable_const ‖ζ‖).mono' hc_ij.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
      rw [hσ_entry]; exact pairSigned_toSignedMeasure_sub (hint0 _) (hint0 _)
    simp_rw [heq_n, heq_lim]; exact (ht_meas (μpos i j)).sub (ht_meas (μneg i j))
  exact tendsto_nhds_unique ((xstar₀.continuous.tendsto ζ).comp hζₙ_tend)
    (hpair_tend.congr fun n ↦ (hζₙ_val n).symm)

private lemma signedMeasure_eq_of_pairSigned_eq {d : ℕ}
    {s₁ s₂ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hvan : ∀ g : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      pairSigned (fun x ↦ g x) s₁ = pairSigned (fun x ↦ g x) s₂) : s₁ = s₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ₁ := s₁.toJordanDecomposition.posPart; let ν₁ := s₁.toJordanDecomposition.negPart
  let μ₂ := s₂.toJordanDecomposition.posPart; let ν₂ := s₂.toJordanDecomposition.negPart
  have hmeas_eq : μ₁ + ν₂ = μ₂ + ν₁ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have hi : ∀ (μ : Measure E) [IsFiniteMeasure μ], Integrable (fun x ↦ g x) μ :=
      fun _ _ ↦ g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport'
    rw [integral_add_measure (hi μ₁) (hi ν₂), integral_add_measure (hi μ₂) (hi ν₁)]
    have hg := hvan g; rw [pairSigned_def, pairSigned_def] at hg; linarith
  ext A hA
  rw [s₁.apply_eq_posPart_real_sub_negPart_real hA, s₂.apply_eq_posPart_real_sub_negPart_real hA]
  have hval := congrArg (fun μ : Measure E ↦ (μ A).toReal) hmeas_eq
  simp only [FunLike.coe_add, Pi.add_apply,
    ENNReal.toReal_add (measure_ne_top _ A) (measure_ne_top _ A)] at hval
  dsimp [μ₁, ν₁, μ₂, ν₂, Measure.real] at hval ⊢
  linarith

private lemma goffmanSerrin_le_of_c0_unit_bound {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ_symm : IsSymmMatrixMeasure σ) {C₀ : ℝ}
    (hunit_σ : ∀ ζ : C₀(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)),
      (∀ x, (matOfEuclid (ζ x)).IsSymm) → (∀ x, ϱ (matOfEuclid (ζ x)) ≤ 1) →
      pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ ≤ C₀) :
    goffmanSerrinIntegral (symmPolarNorm ϱ) σ ≤ C₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let V := EuclideanSpace ℝ (Fin d × Fin d)
  let θ : Measure E := matrixControlMeasure σ
  let M : E → Matrix (Fin d) (Fin d) ℝ := matrixRNDeriv σ θ
  let Mv : E → V := fun x ↦ euclidOfMat (M x)
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hϱ.equiv_frobenius
  let B : Set V := { v : V | (matOfEuclid v).IsSymm ∧ ϱ (matOfEuclid v) ≤ 1 }
  have : Nonempty B := ⟨⟨0, by rw [matOfEuclid_zero]; exact Matrix.isSymm_zero,
    by rw [matOfEuclid_zero, hϱ.map_zero]; norm_num⟩⟩
  let q : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ matOfEuclid (TopologicalSpace.denseSeq B k).1
  have hq_mem : ∀ k, (q k).IsSymm ∧ ϱ (q k) ≤ 1 := fun k ↦ (TopologicalSpace.denseSeq B k).2
  have harg_mem : ∀ S N, (argmaxMat q S N).IsSymm ∧ ϱ (argmaxMat q S N) ≤ 1 := fun S N ↦ by
    induction N with
    | zero => exact hq_mem 0
    | succ k ih =>
      dsimp only [argmaxMat]; split_ifs
      · exact hq_mem (k + 1)
      · exact ih
  have harg_le : ∀ S {k N : ℕ}, k ≤ N → (q k * S).trace ≤ (argmaxMat q S N * S).trace := by
    intro S k N hkN
    induction N with
    | zero => rw [Nat.le_zero.mp hkN]; rfl
    | succ m ih =>
      dsimp only [argmaxMat]
      rcases Nat.of_le_succ hkN with hkm | rfl
      · split_ifs with hlt
        · exact (ih hkm).trans hlt.le
        · exact ih hkm
      · split_ifs with hlt
        · exact le_rfl
        · exact le_of_not_gt hlt
  let retractSymm : V → V := fun v ↦
    euclidOfMat ((max 1 (ϱ (symmProj (matOfEuclid v))))⁻¹ • symmProj (matOfEuclid v))
  have hret_symm : ∀ v, (matOfEuclid (retractSymm v)).IsSymm := fun v ↦ by
    rw [matOfEuclid_euclidOfMat]; exact (isSymm_symmProj _).smul _
  have hcont_symmϱ : Continuous (fun v : V ↦ ϱ (symmProj (matOfEuclid v))) :=
    hϱ.continuousOn.comp_continuous ((continuous_symmProj d).comp (continuous_matOfEuclid d))
      fun v ↦ isSymm_symmProj _
  have hret_cont : Continuous retractSymm :=
    (continuous_euclidOfMat d).comp
      (((continuous_const.max hcont_symmϱ).inv₀ fun v ↦ by
          linarith [le_max_left (1 : ℝ) (ϱ (symmProj (matOfEuclid v)))]).smul
        ((continuous_symmProj d).comp (continuous_matOfEuclid d)))
  have hret_zero : retractSymm 0 = 0 := by
    simp [retractSymm, matOfEuclid_zero, symmProj_def, euclidOfMat_zero]
  have hret_bd : ∀ v, ϱ (matOfEuclid (retractSymm v)) ≤ 1 := fun v ↦ by
    rw [matOfEuclid_euclidOfMat]
    let r : ℝ := max 1 (ϱ (symmProj (matOfEuclid v)))
    have hr_pos : 0 < r := by
      dsimp [r]; linarith [le_max_left (1 : ℝ) (ϱ (symmProj (matOfEuclid v)))]
    change ϱ (r⁻¹ • symmProj (matOfEuclid v)) ≤ 1
    rw [hϱ.map_smul r⁻¹ (isSymm_symmProj _), abs_of_pos (inv_pos.mpr hr_pos)]
    exact (inv_mul_le_iff₀ hr_pos).mpr
      ((le_max_right (1 : ℝ) (ϱ (symmProj (matOfEuclid v)))).trans_eq (mul_one r).symm)
  have hret_lip : ∀ {Q : Matrix (Fin d) (Fin d) ℝ}, Q.IsSymm → ϱ Q ≤ 1 →
      ∀ v : V, ‖retractSymm v - euclidOfMat Q‖ ≤ (1 + c₂ * c₁⁻¹) * ‖v - euclidOfMat Q‖ :=
    fun {Q} hQs hQ1 v ↦ by
      let A := matOfEuclid v; let P := symmProj A; let r := max 1 (ϱ P)
      have hr_ge : 1 ≤ r := le_max_left 1 (ϱ P)
      have hr_pos : 0 < r := by linarith
      have hPQ_norm : ‖P - Q‖ ≤ ‖A - Q‖ := by
        have hsymm_sub : P - Q = (1 / 2 : ℝ) • ((A - Q) + (A - Q)ᵀ) := by
          dsimp [P]; rw [symmProj_def, Matrix.transpose_sub, hQs.eq]; module
        rw [hsymm_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have htr := norm_add_le (A - Q) (A - Q)ᵀ
        rw [Matrix.frobenius_norm_transpose] at htr; linarith
      have hr_sub : r - 1 ≤ c₂ * ‖A - Q‖ := by
        have h1 : ϱ P - 1 ≤ c₂ * ‖P - Q‖ := by
          have hdiff := (hϱ.abs_sub_le (isSymm_symmProj A) hQs).trans
            (hbd _ ((isSymm_symmProj A).sub hQs)).2
          linarith [le_abs_self (ϱ P - ϱ Q)]
        dsimp [r]; cases max_cases (1 : ℝ) (ϱ P) with
        | inl h => rw [h.1]; linarith [mul_nonneg hc₂.le (norm_nonneg (A - Q))]
        | inr h => rw [h.1]; exact h1.trans (mul_le_mul_of_nonneg_left hPQ_norm hc₂.le)
      have hQ_norm : ‖Q‖ ≤ c₁⁻¹ := frobenius_norm_le_inv hc₁ (fun M hM ↦ (hbd M hM).1) hQs hQ1
      have hdecomp : r⁻¹ • P - Q = r⁻¹ • (P - Q) - ((r - 1) / r) • Q := by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hr_pos.ne']; ring
      rw [← norm_matOfEuclid (retractSymm v - euclidOfMat Q),
        ← norm_matOfEuclid (v - euclidOfMat Q), matOfEuclid_sub, matOfEuclid_sub,
        matOfEuclid_euclidOfMat, matOfEuclid_euclidOfMat]
      change ‖r⁻¹ • P - Q‖ ≤ (1 + c₂ * c₁⁻¹) * ‖A - Q‖; rw [hdecomp]
      calc ‖r⁻¹ • (P - Q) - ((r - 1) / r) • Q‖
          ≤ ‖r⁻¹ • (P - Q)‖ + ‖((r - 1) / r) • Q‖ := norm_sub_le _ _
        _ = r⁻¹ * ‖P - Q‖ + ((r - 1) / r) * ‖Q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
              Real.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le)]
        _ ≤ 1 * ‖A - Q‖ + (c₂ * ‖A - Q‖) * c₁⁻¹ := by
            refine add_le_add
              (mul_le_mul ((inv_le_iff_one_le_mul₀ hr_pos).mpr (by linarith)) hPQ_norm
                (norm_nonneg _) zero_le_one)
              (mul_le_mul ((div_le_iff₀ hr_pos).mpr (by nlinarith [hr_sub, hr_ge])) hQ_norm
                (norm_nonneg _) (mul_nonneg hc₂.le (norm_nonneg _)))
        _ = (1 + c₂ * c₁⁻¹) * ‖A - Q‖ := by ring
  have hθ_reg : θ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure θ
  have haesm_sum : ∀ (S : Finset (Fin d)) (F : Fin d → E → V),
      (∀ a ∈ S, AEStronglyMeasurable (F a) θ) →
      AEStronglyMeasurable (fun x ↦ ∑ a ∈ S, F a x) θ := by
    classical
    intro S F hF
    induction S using Finset.induction_on with
    | empty => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (0 : V)) θ)
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a S)).add
        (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
  have hMv_aesm : AEStronglyMeasurable Mv θ := by
    have hMv_eq : Mv = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        M x i j • euclidOfMat (Matrix.single i j (1 : ℝ)) :=
      funext fun x ↦ by simpa [Mv, matOfEuclid_euclidOfMat] using euclid_eq_sum_single (Mv x)
    rw [hMv_eq]
    refine haesm_sum Finset.univ _ fun i _ ↦ haesm_sum Finset.univ _ fun j _ ↦ ?_
    exact (integrable_matrixRNDeriv_apply σ θ i j).aestronglyMeasurable.smul_const _
  let Mv' := hMv_aesm.mk Mv
  let M' : E → Matrix (Fin d) (Fin d) ℝ := fun x ↦ matOfEuclid (Mv' x)
  have hM'_meas : Measurable M' := (continuous_matOfEuclid d).measurable.comp hMv_aesm.measurable_mk
  have hM'_ae : M =ᵐ[θ] M' := hMv_aesm.ae_eq_mk.mono fun x hx ↦ by
    change M x = matOfEuclid (hMv_aesm.mk Mv x)
    rw [← hx, matOfEuclid_euclidOfMat]
  have hstep_N : ∀ N : ℕ, ∫ x, (argmaxMat q (M x) N * M x).trace ∂θ ≤ C₀ := fun N ↦ by
    let Qv : E → V := fun x ↦ euclidOfMat (argmaxMat q (M x) N)
    have hQ_aesm : AEStronglyMeasurable Qv θ :=
      ((continuous_euclidOfMat d).measurable.comp
        (measurable_argmaxMat q hM'_meas N)).aestronglyMeasurable.congr
        (hM'_ae.mono fun x hx ↦ by dsimp [Qv]; rw [hx])
    have hQ_int : Integrable Qv θ :=
      (integrable_const c₁⁻¹).mono' hQ_aesm (ae_of_all θ fun x ↦ by
        rw [norm_euclidOfMat]
        exact frobenius_norm_le_inv hc₁ (fun A hA ↦ (hbd A hA).1)
          (harg_mem (M x) N).1 (harg_mem (M x) N).2)
    choose Φ hΦ_cs hΦ_int hΦ_ci using fun m : ℕ ↦
      hQ_int.exists_hasCompactSupport_integral_sub_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
    let ζ : ℕ → C₀(E, V) := fun m ↦
      ⟨⟨fun x ↦ retractSymm (Φ m x), hret_cont.comp (hΦ_ci m).1⟩,
        HasCompactSupport.is_zero_at_infty ((hΦ_cs m).comp_left hret_zero)⟩
    have hζ_int : ∀ m, Integrable (fun x ↦ ζ m x) θ := fun m ↦
      (hret_cont.comp (hΦ_ci m).1).integrable_of_hasCompactSupport ((hΦ_cs m).comp_left hret_zero)
    have hret_int_tend : Tendsto (fun m ↦ ∫ x, ‖ζ m x - Qv x‖ ∂θ) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ ↦ (1 + c₂ * c₁⁻¹) * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (1 + c₂ * c₁⁻¹ : ℝ))).mul
          (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
        rwa [mul_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ by
          calc ∫ x, ‖ζ m x - Qv x‖ ∂θ
              ≤ ∫ x, (1 + c₂ * c₁⁻¹) * ‖Φ m x - Qv x‖ ∂θ :=
                integral_mono ((hζ_int m).sub hQ_int).norm
                  (((hΦ_ci m).2.sub hQ_int).norm.const_mul _)
                  fun x ↦ hret_lip (harg_mem (M x) N).1 (harg_mem (M x) N).2 (Φ m x)
            _ = (1 + c₂ * c₁⁻¹) * ∫ x, ‖Qv x - Φ m x‖ ∂θ := by
                rw [integral_const_mul]; congr 1
                exact integral_congr_ae (ae_of_all θ fun x ↦ norm_sub_rev _ _)
            _ ≤ (1 + c₂ * c₁⁻¹) * ((m : ℝ) + 1)⁻¹ :=
                mul_le_mul_of_nonneg_left (hΦ_int m) (by positivity)
    have htim : TendstoInMeasure θ (fun m x ↦ ζ m x) atTop Qv := by
      refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero
        ENNReal.coe_ne_top ?_
      have heq : (fun m ↦ eLpNorm ((fun x ↦ ζ m x) - Qv) 1 θ) =
          fun m ↦ ENNReal.ofReal (∫ x, ‖ζ m x - Qv x‖ ∂θ) := funext fun m ↦ by
        have hi : Integrable (fun x ↦ ‖ζ m x - Qv x‖) θ := ((hζ_int m).sub hQ_int).norm
        rw [eLpNorm_one_eq_lintegral_eNorm ((hζ_int m).sub hQ_int).aestronglyMeasurable,
          ofReal_integral_eq_lintegral_ofReal hi (ae_of_all θ fun _ ↦ norm_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        simp only [Pi.sub_apply, ofReal_norm]
      rw [heq]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hret_int_tend
    obtain ⟨φ, _, hφ_ae⟩ := htim.exists_seq_tendsto_ae
    have hp_eq : ∀ m, pairMatrix (fun x ↦ matOfEuclid (ζ (φ m) x)) σ =
        ∫ x, matrixInner (matOfEuclid (ζ (φ m) x)) (M x) ∂θ := fun m ↦ by
      have hbd_ζ : ∀ x, ‖matOfEuclid (ζ (φ m) x)‖ ≤ c₁⁻¹ := fun x ↦
        frobenius_norm_le_inv hc₁ (fun A hA ↦ (hbd A hA).1)
          (hret_symm (Φ (φ m) x)) (hret_bd (Φ (φ m) x))
      have hcont_ij : ∀ i j, Continuous (fun x ↦ matOfEuclid (ζ (φ m) x) i j) := fun i j ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (i, j)).continuous.comp
          (ζ (φ m)).continuous
      refine pairMatrix_eq_integral_matrixInner hσ_symm
        (matrixEntry_absolutelyContinuous_matrixControlMeasure σ)
        (fun i j ↦ (integrable_const c₁⁻¹).mono' (hcont_ij i j).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using
              (Matrix.norm_apply_le_frobenius_norm _ i j).trans (hbd_ζ x)))
        (fun i j ↦ ((integrable_matrixRNDeriv_apply σ θ i j).norm.const_mul c₁⁻¹).mono'
          ((hcont_ij i j).aestronglyMeasurable.mul
            (integrable_matrixRNDeriv_apply σ θ i j).aestronglyMeasurable)
          (ae_of_all θ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs (M x i j)]
            exact mul_le_mul_of_nonneg_right
              ((Matrix.norm_apply_le_frobenius_norm _ i j).trans (hbd_ζ x)) (abs_nonneg _)))
    have hlim_int : Tendsto (fun m ↦ ∫ x, matrixInner (matOfEuclid (ζ (φ m) x)) (M x) ∂θ) atTop
        (𝓝 (∫ x, (argmaxMat q (M x) N * M x).trace ∂θ)) := by
      have hrew : ∀ m, (fun x ↦ matrixInner (matOfEuclid (ζ (φ m) x)) (M x)) =
          fun x ↦ matrixInner (matOfEuclid (ζ (φ m) x)) (matOfEuclid (Mv x)) := fun m ↦
        funext fun x ↦ by rw [matOfEuclid_euclidOfMat]
      simp_rw [hrew]
      rw [show (fun x ↦ (argmaxMat q (M x) N * M x).trace) =
          fun x ↦ matrixInner (matOfEuclid (Qv x)) (matOfEuclid (Mv x)) from funext fun x ↦ by
        rw [matOfEuclid_euclidOfMat, matOfEuclid_euclidOfMat,
          matrixInner_of_isSymm (harg_mem (M x) N).1 (M x)]]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ c₁⁻¹ * ‖M x‖)
        (fun m ↦ (continuous_matrixInner_euclid d).comp_aestronglyMeasurable
          ((ζ (φ m)).continuous.aestronglyMeasurable.prodMk hMv_aesm))
        ((integrable_matrixRNDeriv σ θ).norm.const_mul c₁⁻¹)
        (fun m ↦ ae_of_all θ fun x ↦ by
          rw [matOfEuclid_euclidOfMat]
          exact (abs_matrixInner_le_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (frobenius_norm_le_inv hc₁ (fun A hA ↦ (hbd A hA).1)
              (hret_symm (Φ (φ m) x)) (hret_bd (Φ (φ m) x))) (norm_nonneg _)))
        (hφ_ae.mono fun x hx ↦
          (((continuous_matrixInner_euclid d).tendsto (Qv x, Mv x)).comp
            (hx.prodMk_nhds tendsto_const_nhds)).congr fun _ ↦ rfl)
    exact le_of_tendsto hlim_int (Eventually.of_forall fun m ↦
      (hp_eq m) ▸ hunit_σ (ζ (φ m)) (fun x ↦ hret_symm (Φ (φ m) x))
        (fun x ↦ hret_bd (Φ (φ m) x)))
  rw [goffmanSerrinIntegral_def]
  have hpt : ∀ x, Tendsto (fun N ↦ (argmaxMat q (M x) N * M x).trace) atTop
      (𝓝 (symmPolarNorm ϱ (M x))) := fun x ↦ by
    rw [tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ Eventually.of_forall fun N ↦
      ((hϱ.isGreatest_symmPolarNorm (M x)).2 ⟨argmaxMat q (M x) N, harg_mem (M x) N, rfl⟩).trans_lt
        hr⟩
    obtain ⟨Q₀, hQ₀s, hQ₀1, htr₀⟩ := hϱ.exists_trace_eq_symmPolarNorm (M x)
    have hcont_tr : Continuous (fun v : B ↦ (matOfEuclid v.1 * M x).trace) := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_sum_finset Finset.univ fun i _ ↦
        continuous_sum_finset Finset.univ fun j _ ↦
          (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d × Fin d ↦ ℝ) (i, j)).continuous.comp
            continuous_subtype_val).mul continuous_const)
    obtain ⟨_, hk, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq B).inter_open_nonempty
      _ (isOpen_lt continuous_const hcont_tr)
      ⟨⟨euclidOfMat Q₀, by rwa [matOfEuclid_euclidOfMat], by rwa [matOfEuclid_euclidOfMat]⟩,
        by simpa [matOfEuclid_euclidOfMat, htr₀] using hr⟩
    filter_upwards [Filter.eventually_ge_atTop k] with N hNk
    exact hk.trans_le (harg_le (M x) hNk)
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (fun x ↦ c₁⁻¹ * ‖M x‖)
    (fun N ↦ (measurable_matrix_trace_mul (measurable_argmaxMat q hM'_meas N)
      hM'_meas).aestronglyMeasurable.congr
      (hM'_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
    ((integrable_matrixRNDeriv σ θ).norm.const_mul c₁⁻¹)
    (fun N ↦ ae_of_all θ fun x ↦ by
      have hm := harg_mem (M x) N
      rw [Real.norm_eq_abs, ← matrixInner_of_isSymm hm.1 (M x)]
      exact (abs_matrixInner_le_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (frobenius_norm_le_inv hc₁ (fun A hA ↦ (hbd A hA).1) hm.1 hm.2) (norm_nonneg _)))
    (ae_of_all θ hpt)) (Eventually.of_forall hstep_N)

private theorem exists_dual_minimizer_le_reg {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    ∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
      HasDiv2 σ f ∧ goffmanSerrinIntegral (symmPolarNorm ϱ) σ ≤ hessianRegValueNorm ϱ f := by
  let E := EuclideanSpace ℝ (Fin d)
  let V := EuclideanSpace ℝ (Fin d × Fin d)
  obtain ⟨hconv, hnbot, ⟨r₀, hr₀, hball⟩, h0_eq⟩ := beckmannPerturb_properties hϱ hadm hbal
  obtain ⟨_, _, _, ⟨xstar₀, _, hxstar₀⟩, _, _⟩ :=
    moreau_fenchel_duality_at_zero hconv hnbot hr₀ hball
  have hxstar₀_val : (⨆ z : C₀(E, V), ((xstar₀ z : ℝ) : EReal) - beckmannPerturb ϱ f z) =
      ((hessianRegValueNorm ϱ f : ℝ) : EReal) := by
    rw [show (⨆ z : C₀(E, V), ((xstar₀ z : ℝ) : EReal) - beckmannPerturb ϱ f z) =
        TauCeti.fenchelConjugate (topDualPairing ℝ C₀(E, V)).flip (beckmannPerturb ϱ f) xstar₀ by
      rw [TauCeti.fenchelConjugate_apply]; rfl, hxstar₀, h0_eq, ← EReal.coe_neg, neg_neg]
  have hvar : ∀ (ζ : C₀(E, V)) (u : E → ℝ),
      ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x, ϱ (hessianMatrix u x + symmProj (matOfEuclid (ζ x))) ≤ 1) →
      xstar₀ ζ + f.eval u ≤ hessianRegValueNorm ϱ f := fun ζ u hs hcs hbd ↦ by
    have h1 : ((xstar₀ ζ : ℝ) : EReal) - ((-f.eval u : ℝ) : EReal) ≤
        ((xstar₀ ζ : ℝ) : EReal) - beckmannPerturb ϱ f ζ := by
      refine EReal.sub_le_sub le_rfl ?_
      unfold beckmannPerturb
      exact iInf_le_of_le u (iInf_le_of_le hs (iInf_le_of_le hcs
        (iInf_le_of_le hbd le_rfl)))
    have h2 : ((xstar₀ ζ : ℝ) : EReal) - beckmannPerturb ϱ f ζ ≤
        ((hessianRegValueNorm ϱ f : ℝ) : EReal) :=
      hxstar₀_val ▸ le_iSup (fun z : C₀(E, V) ↦
        ((xstar₀ z : ℝ) : EReal) - beckmannPerturb ϱ f z) ζ
    have h3 := EReal.coe_le_coe_iff.mp (h1.trans h2)
    linarith [show ((xstar₀ ζ : ℝ) : EReal) - ((-f.eval u : ℝ) : EReal) =
      ((xstar₀ ζ - (-f.eval u) : ℝ) : EReal) from (EReal.coe_sub _ _).symm]
  obtain ⟨σ, hrep⟩ := exists_matrixMeasure_representing_c0_dual xstar₀
  have hσ_symm : IsSymmMatrixMeasure σ := by
    refine isSymmMatrixMeasure_iff_matrixEntry.mpr fun i j ↦
      signedMeasure_eq_of_pairSigned_eq fun g ↦ sub_eq_zero.mp <|
        eq_zero_of_mul_le_const (hessianRegValueNorm ϱ f) fun t ↦ ?_
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ)
    let ζ : C₀(E, V) :=
      ⟨⟨fun x ↦ (t * g x) • euclidOfMat A,
          (continuous_const.mul g.continuous).smul continuous_const⟩,
        HasCompactSupport.is_zero_at_infty
          (HasCompactSupport.comp_left (g := fun r : ℝ ↦ r • euclidOfMat A)
            (g.hasCompactSupport'.comp_left (mul_zero t)) (zero_smul ℝ _))⟩
    have hv := hvar ζ (fun _ ↦ 0) contDiff_const HasCompactSupport.zero fun x ↦ by
      have hsp0 : symmProj (matOfEuclid ((t * g x) • euclidOfMat A)) = 0 := by
        rw [matOfEuclid_smul, matOfEuclid_euclidOfMat]
        simp [symmProj_def, Matrix.transpose_smul, ← smul_add,
          show A + Aᵀ = 0 by ext p q; simp [A, Matrix.single_apply]]
      rw [hessianMatrix_zero_fun x, zero_add]
      change ϱ (symmProj (matOfEuclid ((t * g x) • euclidOfMat A))) ≤ 1
      rw [hsp0, hϱ.map_zero]; norm_num
    rw [hrep, eval_zero_load, add_zero] at hv
    have hp : pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ =
        t * (pairSigned (fun x ↦ g x) (σ.matrixEntry i j) -
          pairSigned (fun x ↦ g x) (σ.matrixEntry j i)) := by
      rw [pairMatrix_def]
      have hterm : ∀ p q : Fin d,
          pairSigned (fun x ↦ matOfEuclid (ζ x) p q) (σ.matrixEntry p q) =
            (if i = p ∧ j = q then t * pairSigned (fun x ↦ g x) (σ.matrixEntry p q) else 0) -
            (if j = p ∧ i = q then t * pairSigned (fun x ↦ g x) (σ.matrixEntry p q) else 0) :=
        fun p q ↦ by
          have hval : ∀ x, matOfEuclid (ζ x) p q = (t * g x) * A p q := fun x ↦ by
            change ((t * g x) • euclidOfMat A) (p, q) = _; simp [euclidOfMat]
          have hApq : A p q =
              (if i = p ∧ j = q then (1 : ℝ) else 0) - (if j = p ∧ i = q then 1 else 0) := by
            change Matrix.single i j (1 : ℝ) p q - Matrix.single j i (1 : ℝ) p q = _
            rw [Matrix.single_apply, Matrix.single_apply]
          by_cases h1 : i = p ∧ j = q <;> by_cases h2 : j = p ∧ i = q
          · rw [ite_eq_left h1, ite_eq_left h2, sub_self]
            have heq0 : (fun x ↦ matOfEuclid (ζ x) p q) = fun _ ↦ 0 := funext fun x ↦ by
              rw [hval, hApq, ite_eq_left h1, ite_eq_left h2, sub_self, mul_zero]
            rw [heq0, pairSigned_zero_left]
          · rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
            have heq : (fun x ↦ matOfEuclid (ζ x) p q) = fun x ↦ t * g x := funext fun x ↦ by
              rw [hval, hApq, ite_eq_left h1, ite_eq_right h2, sub_zero, mul_one]
            rw [heq, pairSigned_smul_left]
          · rw [ite_eq_right h1, ite_eq_left h2, zero_sub]
            have heq : (fun x ↦ matOfEuclid (ζ x) p q) = fun x ↦ (-t) * g x := funext fun x ↦ by
              rw [hval, hApq, ite_eq_right h1, ite_eq_left h2]; ring
            rw [heq, pairSigned_smul_left]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, sub_self]
            have heq0 : (fun x ↦ matOfEuclid (ζ x) p q) = fun _ ↦ 0 := funext fun x ↦ by
              rw [hval, hApq, ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]
            rw [heq0, pairSigned_zero_left]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hsum_ij : ∀ a b : Fin d, (∑ p : Fin d, ∑ q : Fin d,
          if a = p ∧ b = q then t * pairSigned (fun x ↦ g x) (σ.matrixEntry p q) else 0) =
          t * pairSigned (fun x ↦ g x) (σ.matrixEntry a b) := fun a b ↦ by
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
        · simp
        · intro q' _ hq'; simp [hq'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
        · intro p' _ hp'; exact Finset.sum_eq_zero fun q' _ ↦ by simp [hp'.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsum_ij i j, hsum_ij j i]; ring
    rwa [hp] at hv
  have hdiv_σ : HasDiv2 σ f := by
    refine hasDiv2_iff.mpr ⟨hσ_symm, fun φ hφ_s hφ_cs ↦ ?_⟩
    have hφ_c2 : ContDiff ℝ 2 φ := hφ_s.of_le (by simp)
    have hH_cs : HasCompactSupport (hessianMatrix φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ ?_
      by_contra hnt
      have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnt)
        fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
      have hH0 : hessianMatrix φ x = 0 := by
        ext i j
        have hfd1 : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          (hev.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by dsimp only; rw [hy]; simp
        rw [hessianMatrix_apply, (hfd1.fderiv (𝕜 := ℝ)).eq_of_nhds]; simp
      exact hx hH0
    have hH_cont : Continuous (hessianMatrix φ) := continuous_matrix fun i j ↦
      continuous_hessianMatrix_apply hφ_c2 i j
    symm; refine sub_eq_zero.mp <| eq_zero_of_mul_le_const (hessianRegValueNorm ϱ f) fun t ↦ ?_
    let u : E → ℝ := fun x ↦ t * φ x
    let ζ : C₀(E, V) :=
      ⟨⟨fun x ↦ euclidOfMat (-t • hessianMatrix φ x),
          (continuous_euclidOfMat d).comp
            (Continuous.smul (f := fun _ : E ↦ (-t : ℝ)) continuous_const hH_cont)⟩,
        HasCompactSupport.is_zero_at_infty
          ((hH_cs.comp_left (smul_zero (-t))).comp_left euclidOfMat_zero)⟩
    have hsum0 : ∀ x, hessianMatrix u x + symmProj (matOfEuclid (ζ x)) = 0 := fun x ↦ by
      change hessianMatrix (fun y ↦ t * φ y) x +
        symmProj (matOfEuclid (euclidOfMat (-t • hessianMatrix φ x))) = 0
      rw [matOfEuclid_euclidOfMat, symmProj_of_isSymm ((isSymm_hessianMatrix hφ_c2 x).smul (-t)),
        hessianMatrix_const_mul t (hφ_c2.differentiable (by simp))
          (differentiable_gradient_of_contDiff_two hφ_c2 x)]
      module
    have hv := hvar ζ u (contDiff_const.mul hφ_s) (hφ_cs.comp_left (mul_zero t)) fun x ↦ by
      rw [hsum0, hϱ.map_zero]; norm_num
    rw [hrep] at hv
    have hev_u : f.eval u = t * f.eval φ := by
      simpa [u] using eval_linear_of_contDiff_compactSupport hφ_s hφ_cs
        (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero t 0
    have hp_ζ : pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ =
        -t * pairMatrix (hessianMatrix φ) σ := by
      rw [pairMatrix_def, pairMatrix_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change pairSigned (fun x ↦ (-t) * hessianMatrix φ x i j) (σ.matrixEntry i j) = _
      rw [pairSigned_smul_left]
    rw [hev_u, hp_ζ] at hv; linarith
  have hunit_σ : ∀ ζ : C₀(E, V),
      (∀ x, (matOfEuclid (ζ x)).IsSymm) → (∀ x, ϱ (matOfEuclid (ζ x)) ≤ 1) →
      pairMatrix (fun x ↦ matOfEuclid (ζ x)) σ ≤ hessianRegValueNorm ϱ f := fun ζ hζs hζ ↦ by
    have hv := hvar ζ (fun _ ↦ 0) contDiff_const HasCompactSupport.zero fun x ↦ by
      rw [hessianMatrix_zero_fun x, zero_add, symmProj_of_isSymm (hζs x)]; exact hζ x
    rwa [hrep, eval_zero_load, add_zero] at hv
  exact ⟨σ, hdiv_σ, goffmanSerrin_le_of_c0_unit_bound hϱ hσ_symm hunit_σ⟩

end Papers.arxiv_2412_00516

end PrivateDual

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff Convolution ENNReal Matrix
  Matrix.Norms.Frobenius NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2412_00516

section StrongDuality

private lemma exists_minimizer_and_eq_beckmannValueNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ : IsSymmMatrixNorm d ϱ)
    {f : FirstOrderLoad d} (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    (∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
        HasDiv2 σ f ∧ goffmanSerrinIntegral (symmPolarNorm ϱ) σ = beckmannValueNorm ϱ f) ∧
      hessianDualValueNorm ϱ f = beckmannValueNorm ϱ f ∧
      hessianRegValueNorm ϱ f = beckmannValueNorm ϱ f := by
  obtain ⟨σ, hdiv_σ, hgs_le⟩ := exists_dual_minimizer_le_reg hϱ hadm hbal
  have hle_beck : beckmannValueNorm ϱ f ≤ goffmanSerrinIntegral (symmPolarNorm ϱ) σ := by
    rw [beckmannValueNorm_def]
    exact csInf_le ⟨0, by
      rintro _ ⟨τ, _, rfl⟩; exact hϱ.symmPolarNorm.goffmanSerrinIntegral_nonneg τ⟩ ⟨σ, hdiv_σ, rfl⟩
  have hle_weak := hessianDualValueNorm_le_beckmannValueNorm hϱ hadm hbal ⟨σ, hdiv_σ⟩
  have hle_reg := hessianRegValueNorm_le_hessianDualValueNorm hϱ hadm hbal
  exact ⟨⟨σ, hdiv_σ, le_antisymm (hgs_le.trans (hle_reg.trans hle_weak)) hle_beck⟩,
    le_antisymm hle_weak (hle_beck.trans (hgs_le.trans hle_reg)),
    le_antisymm (hle_reg.trans hle_weak) (hle_beck.trans hgs_le)⟩

/-- **Dual attainment for general symmetric matrix norms**: for any admissible balanced load `f`
and symmetric matrix norm `ϱ`, there exists a symmetric matrix measure `σ` with
`HasDiv2 σ f` attaining `goffmanSerrinIntegral (symmPolarNorm ϱ) σ = beckmannValueNorm ϱ f`. -/
theorem exists_minimizer_beckmannValueNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    ∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
      HasDiv2 σ f ∧ goffmanSerrinIntegral (symmPolarNorm ϱ) σ = beckmannValueNorm ϱ f :=
  (exists_minimizer_and_eq_beckmannValueNorm hϱ hadm hbal).1

/-- **Strong second-order Beckmann duality (Proposition 2.1, Eq. 2.5)**: for any admissible
balanced load `f` and symmetric matrix norm `ϱ`, $\mathcal{I}_\varrho(f) = \mathcal{I}'_\varrho(f)$.
-/
theorem hessianDualValueNorm_eq_beckmannValueNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    hessianDualValueNorm ϱ f = beckmannValueNorm ϱ f :=
  (exists_minimizer_and_eq_beckmannValueNorm hϱ hadm hbal).2.1

/-- **Regularized strong second-order Beckmann duality**: for any admissible balanced load `f` and
symmetric matrix norm `ϱ`, $\mathcal{I}_{\mathrm{reg},\varrho}(f) = \mathcal{I}'_\varrho(f)$. -/
theorem hessianRegValueNorm_eq_beckmannValueNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hϱ : IsSymmMatrixNorm d ϱ) {f : FirstOrderLoad d} (hadm : f.IsAdmissible)
    (hbal : f.IsBalanced) :
    hessianRegValueNorm ϱ f = beckmannValueNorm ϱ f :=
  (exists_minimizer_and_eq_beckmannValueNorm hϱ hadm hbal).2.2

/-- **Primal attainment for the spectral-norm KR problem**: for any admissible balanced load `f`,
some $u \in C^{1,1}(\mathbb{R}^d)$ with $\mathrm{Lip}(\nabla u) \le 1$, $u(0) = 0$, and
$\nabla u(0) = 0$ attains $\langle u, f \rangle = \mathcal{I}(f)$. -/
theorem exists_maximizer_hessianKRValue {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.HasOneLipGrad u ∧ u 0 = 0 ∧ gradient u 0 = 0 ∧ f.eval u = hessianKRValue f := by
  obtain ⟨u, hu, hev⟩ := exists_maximizer_hessianDualValueNorm
    (isSymmMatrixNorm_spectralSymmNorm d) hadm hbal
  obtain ⟨hb, hu0, hgu0⟩ := memNormalizedBoundedHessian_iff.mp hu
  exact ⟨u, hasBoundedHessianNorm_spectralSymmNorm_iff.mp hb, hu0, hgu0,
    hev.trans (hessianDualValueNorm_spectralSymmNorm f)⟩

/-- **Dual attainment for the nuclear-norm Beckmann problem**: for any admissible balanced load `f`,
some symmetric matrix measure $\sigma$ with $\mathrm{div}^2 \sigma = f$ attains
`beckmannEnergy σ = beckmannValue f`. -/
theorem exists_minimizer_beckmannValue {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    ∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
      HasDiv2 σ f ∧ beckmannEnergy σ = beckmannValue f := by
  obtain ⟨σ, hdiv, hmin⟩ := exists_minimizer_beckmannValueNorm
    (isSymmMatrixNorm_spectralSymmNorm d) hadm hbal
  exact ⟨σ, hdiv, (goffmanSerrinIntegral_symmPolarNorm_spectralSymmNorm σ).symm.trans
    (hmin.trans (beckmannValueNorm_spectralSymmNorm f))⟩

/-- **Strong second-order Kantorovich–Rubinstein / Beckmann duality (Proposition 2.1, Eq. 2.5)**:
for any admissible balanced load `f`, $\mathcal{I}(f) = \mathcal{I}'(f)$. -/
theorem hessianKRValue_eq_beckmannValue {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced) :
    hessianKRValue f = beckmannValue f := by
  rw [← hessianDualValueNorm_spectralSymmNorm, ← beckmannValueNorm_spectralSymmNorm]
  exact hessianDualValueNorm_eq_beckmannValueNorm (isSymmMatrixNorm_spectralSymmNorm d) hadm hbal

end StrongDuality

/-! ### 4. Formalization Note Counterexample (Proposition 2.1 Cross-Norm Mismatch) -/

section FormalizationNotes

/-- **Counterexample for Proposition 2.1 (`arXiv:2412.00516v3`, lines 753–768)**:
In Subsection 2.1, Eq. `(2.3)` defines $\mathcal{I}(f)$ using the fixed constraint
$\mathrm{Lip}(\nabla u) \le 1$ (spectral norm), whereas Eq. `(2.4)` defines $\mathcal{I}'(f)$
using the polar $\varrho^0$ of an arbitrary symmetric matrix norm $\varrho$. On $d = 1$ with
$\varrho = 2\,\varrho_{\mathrm{op}}$ and $f = \frac{1}{2}(\delta_1 + \delta_{-1}) - \delta_0$,
the fixed-spectral value `hessianKRValue f = 1 / 2` disagrees with `beckmannValueNorm ϱ f = 1 / 4`
(whereas `hessianDualValueNorm ϱ f = 1 / 4` restores equality). -/
theorem erratum_prop2_1_literal_mismatch :
    ∃ (ϱ : Matrix (Fin 1) (Fin 1) ℝ → ℝ) (f : FirstOrderLoad 1),
      IsSymmMatrixNorm 1 ϱ ∧ f.IsAdmissible ∧ f.IsBalanced ∧
        hessianKRValue f = 1 / 2 ∧ beckmannValueNorm ϱ f = 1 / 4 ∧
        hessianKRValue f ≠ beckmannValueNorm ϱ f := by
  let ϱ : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun A ↦ 2 * spectralSymmNorm A
  have hsp := isSymmMatrixNorm_spectralSymmNorm 1
  have hϱ : IsSymmMatrixNorm 1 ϱ := isSymmMatrixNorm_iff.mpr
    ⟨by simp [ϱ], fun A hA ↦ mul_nonneg two_pos.le (hsp.nonneg hA),
      fun A hA h0 ↦ hsp.eq_zero hA (by linarith),
      fun c A hA ↦ by dsimp [ϱ]; rw [hsp.map_smul c hA]; ring,
      fun A B hA hB ↦ by dsimp [ϱ]; linarith [hsp.add_le hA hB]⟩
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  have he0_n : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := (2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-e₀)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let f : FirstOrderLoad 1 := FirstOrderLoad.ofMeasure μ ν
  have hμ2 : MemLp (id : E → E) 2 μ := memLp_dirac (by simp)
  have hν2 : MemLp (id : E → E) 2 ν :=
    ((memLp_dirac (by simp)).smul_measure (by simp)).add_measure
      ((memLp_dirac (by simp)).smul_measure (by simp))
  have hadm : f.IsAdmissible := FirstOrderLoad.isAdmissible_ofMeasure hμ2 hν2
  have hbal : f.IsBalanced := (FirstOrderLoad.isBalanced_ofMeasure_iff hμ2 hν2).mpr <| by
    rw [measureMean_dirac, measureMean_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ← smul_add, add_neg_cancel, smul_zero]
  have heval_f : ∀ u : E → ℝ, Continuous u → f.eval u = (1 / 2 : ℝ) * (u e₀ + u (-e₀)) - u 0 :=
    fun u _ ↦ by
      rw [FirstOrderLoad.eval_ofMeasure (integrable_dirac (by simp))
        (((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp))),
        integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
          ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        integral_dirac]
      simp [ENNReal.toReal_inv]; ring
  have hbdd_kr : BddAbove { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧ r = f.eval u } := by
    refine BddAbove.mono ?_ (bddAbove_hessianDualValueNorm_set hsp hadm hbal)
    rintro _ ⟨w, hw, hr⟩; exact ⟨w, hasBoundedHessianNorm_spectralSymmNorm_iff.mpr hw, hr⟩
  let u₀ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hu₀_grad : ∀ x : E, gradient u₀ x = x := fun x ↦ HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ) using 1
    · ext y; dsimp [u₀]; ring
    · ext v; simp
  have hu₀ : MeasureTheory.HasOneLipGrad u₀ :=
    MeasureTheory.hasOneLipGrad_iff.mpr ⟨(contDiff_norm_sq ℝ).div_const 2,
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [hu₀_grad]⟩
  have hKR : hessianKRValue f = 1 / 2 := by
    rw [hessianKRValue_def]
    refine le_antisymm (csSup_le ⟨(0 : ℝ), ⟨fun _ ↦ 0,
      hasBoundedHessianNorm_spectralSymmNorm_iff.mp (hasBoundedHessianNorm_zero hsp),
      (eval_zero_load f).symm⟩⟩ fun r ⟨u, hu, hr⟩ ↦ ?_) ?_
    · rw [hr, heval_f u (MeasureTheory.hasOneLipGrad_iff.mp hu).1.continuous]
      have h1 := (le_abs_self _).trans (hu.abs_sub_taylor_le e₀)
      have h2 := (le_abs_self _).trans (hu.abs_sub_taylor_le (-e₀))
      rw [he0_n, one_pow] at h1; rw [norm_neg, he0_n, one_pow, inner_neg_right] at h2; linarith
    · refine (le_csSup hbdd_kr ⟨u₀, hu₀, rfl⟩).trans_eq' ?_
      rw [heval_f u₀ (MeasureTheory.hasOneLipGrad_iff.mp hu₀).1.continuous]; simp [u₀, he0_n]; ring
  have hBeck : beckmannValueNorm ϱ f = 1 / 4 := by
    rw [← hessianDualValueNorm_eq_beckmannValueNorm hϱ hadm hbal, hessianDualValueNorm_def]
    have hscale : ∀ u : E → ℝ, HasBoundedHessianNorm ϱ u ↔
        MeasureTheory.HasOneLipGrad (fun x ↦ 2 * u x) := fun u ↦ by
      refine ⟨fun hu ↦ ?_, fun hv2 ↦ ?_⟩
      · obtain ⟨hu_c1, ⟨L, hL⟩, hae⟩ := hasBoundedHessianNorm_iff.mp hu
        have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
        have hsymm :=
          (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hu_c1 hL)).2.2.2
        rw [← hasBoundedHessianNorm_spectralSymmNorm_iff]
        refine hasBoundedHessianNorm_iff.mpr
          ⟨contDiff_const.mul hu_c1, ⟨(2 : ℝ≥0) * L, ?_⟩, ?_⟩
        · rw [funext (gradient_const_mul hu_diff 2)]
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [NNReal.coe_mul, NNReal.coe_ofNat, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg two_pos.le, ← dist_eq_norm, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) two_pos.le
        · filter_upwards [hae, hsymm, hL.ae_differentiableAt] with x hx hxs hxd
          dsimp [ϱ] at hx
          rwa [hessianMatrix_const_mul 2 hu_diff hxd, hsp.map_smul 2 hxs, abs_of_pos two_pos]
      · set v : E → ℝ := fun x ↦ 2 * u x
        obtain ⟨hv_c1, ⟨L, hL⟩, hae⟩ := hasBoundedHessianNorm_iff.mp
          (hasBoundedHessianNorm_spectralSymmNorm_iff.mpr hv2)
        have hv_diff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
        have hsymm :=
          (hasWeakHessian_iff.mp (hasWeakHessian_of_contDiff_one_lipschitz hv_c1 hL)).2.2.2
        have hu_eq : u = fun x ↦ (2 : ℝ)⁻¹ * v x := funext fun x ↦ by dsimp [v]; ring
        rw [hu_eq]
        refine hasBoundedHessianNorm_iff.mpr
          ⟨contDiff_const.mul hv_c1, ⟨(Real.toNNReal (2 : ℝ)⁻¹) * L, ?_⟩, ?_⟩
        · rw [funext (gradient_const_mul hv_diff (2 : ℝ)⁻¹)]
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by norm_num), dist_eq_norm,
            ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (by norm_num)
        · filter_upwards [hae, hsymm, hL.ae_differentiableAt] with x hx hxs hxd
          dsimp [ϱ]
          rw [hessianMatrix_const_mul (2 : ℝ)⁻¹ hv_diff hxd, hsp.map_smul (2 : ℝ)⁻¹ hxs,
            abs_of_pos (by norm_num)]; linarith
    refine le_antisymm (csSup_le ⟨(0 : ℝ), ⟨fun _ ↦ 0, hasBoundedHessianNorm_zero hϱ,
      (eval_zero_load f).symm⟩⟩ fun r ⟨u, hu, hr⟩ ↦ ?_) ?_
    · have hv : MeasureTheory.HasOneLipGrad (fun x ↦ 2 * u x) := (hscale u).mp hu
      have huc : Continuous u := (hasBoundedHessianNorm_iff.mp hu).1.continuous
      have h1 := (le_abs_self _).trans (hv.abs_sub_taylor_le e₀)
      have h2 := (le_abs_self _).trans (hv.abs_sub_taylor_le (-e₀))
      rw [he0_n, one_pow] at h1; rw [norm_neg, he0_n, one_pow, inner_neg_right] at h2
      linarith [heval_f (fun x ↦ 2 * u x) (continuous_const.mul huc), heval_f u huc]
    · let u₁ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 4
      have hu₁ : HasBoundedHessianNorm ϱ u₁ := (hscale u₁).mpr <| by
        convert hu₀ using 1; ext x; dsimp [u₁, u₀]; ring
      refine (le_csSup (bddAbove_hessianDualValueNorm_set hϱ hadm hbal) ⟨u₁, hu₁, rfl⟩).trans_eq' ?_
      rw [heval_f u₁ (hasBoundedHessianNorm_iff.mp hu₁).1.continuous]; simp [u₁, he0_n]; ring
  exact ⟨ϱ, f, hϱ, hadm, hbal, hKR, hBeck, by rw [hKR, hBeck]; norm_num⟩

end FormalizationNotes

end Papers.arxiv_2412_00516

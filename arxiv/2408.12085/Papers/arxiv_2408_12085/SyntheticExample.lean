module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12085.TimeLinearColumns
public import Papers.arxiv_2408_12085.Observability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Synthetic 4-Node 3-Uniform Temporal Hypergraph Example (Section V.A)
Section V.A of *Controllability and Observability of Temporal Hypergraphs* by Anqi Dong, Xin Mao,
and Can Chen (`arXiv:2408.12085v1`) in Lean with standard axioms, together with integer-adjugate
rank certification and invariant/integrating-factor obstruction helpers shared with Section V.B.
## Main declarations
- **Rank certification and invariant/integrating-factor helpers**:
  `paperControllabilityMatrix_col_eq`, `lieControllabilityMatrix_col_eq`,
  `paperControllabilityMatrix_subcol_eq`, `lieControllabilityMatrix_subcol_eq`,
  `le_rank_of_int_submatrix_mul`, `rank_eq_of_int_submatrix_mul`, `quadCovector`, `quadInvariant`,
  `hasDerivAt_quadInvariant_zero_of_orth`, `quadInvariant_conserved_of_orth`,
  `not_isLocallyWeaklyControllableAt_of_quadInvariant_orth`,
  `quadCovector_vecMul_lieControllabilityMatrix_eq_zero`,
  `eq_zero_of_hasDerivAt_mul_self_off_finset`.
- **Section V.A — Synthetic 4-node 3-uniform temporal hypergraph**: `syntheticEdges`,
  `syntheticBaseTensor`, `syntheticA`, `isSymmetric_syntheticBaseTensor`,
  `isSymmetricTemporalFamily_syntheticA`, `syntheticBaseTensor_matContract`,
  `syntheticBaseTensor_vecContract`, `temporalHypergraphDrift_syntheticA`,
  `temporalDriftJacobian_syntheticA`, `syntheticB1₀`, `syntheticB1`, `syntheticB2₀`, `syntheticB2`,
  `syntheticSampleX`, `rank_paperControllabilityMatrix_syntheticB1`,
  `rank_lieControllabilityMatrix_syntheticB1`, `syntheticB1Covector`,
  `hasDerivAt_syntheticB1_invariant`, `syntheticB1_invariant_eq_zero_of_zero`,
  `not_isLocallyWeaklyControllableAt_syntheticB1_of_orth`,
  `not_isWeaklyControllable_syntheticB1`, `syntheticB2Covector`,
  `syntheticB2Covector_vecMul_paperControllabilityMatrix_eq_zero`,
  `syntheticB2Covector_vecMul_lieControllabilityMatrix_eq_zero`,
  `rank_paperControllabilityMatrix_syntheticB2`, `rank_lieControllabilityMatrix_syntheticB2`,
  `hasDerivAt_syntheticB2_diff01`, `hasDerivAt_syntheticB2_diff12`,
  `syntheticB2_trajectory_cross_diff_deriv`, `syntheticB2_cross_diff_eq_zero`,
  `syntheticB2_diff01_eq_zero_of_zero`, `not_isLocallyWeaklyControllableAt_syntheticB2`,
  `not_isWeaklyControllable_syntheticB2`.
## Source correspondence & formalization notes
- **Section V.A (`manuscript.tex`, lines 445–456, Fig. 2 `\label{fig:example1}`)**: `syntheticA`,
  `syntheticB1`, `syntheticB2`, `rank_paperControllabilityMatrix_syntheticB1`,
  `rank_lieControllabilityMatrix_syntheticB1`, `rank_paperControllabilityMatrix_syntheticB2`,
  `rank_lieControllabilityMatrix_syntheticB2`.
- **Refuted weak controllability claim for `(syntheticA, syntheticB1)` (`manuscript.tex`,
  line 455)**: `manuscript.tex:455` claims that `(syntheticA, syntheticB1)` is weakly controllable
  based on generic symbolic rank $4$. However, the covector
  `syntheticB1Covector = ![1, 2, -3, 0]` annihilates `syntheticB1(t) = [5t, 2t, 3t, t]ᵀ` and
  satisfies `d/dt (syntheticB1Covector ⬝ᵥ x(t)) = -2 t x_3(t) (syntheticB1Covector ⬝ᵥ x(t))` along
  every controlled trajectory (`hasDerivAt_syntheticB1_invariant`), so the hyperplane
  `x_0 + 2 x_1 - 3 x_2 = 0` is forward-invariant (`syntheticB1_invariant_eq_zero_of_zero`),
  refuting local weak controllability at every point on that hyperplane
  (`not_isLocallyWeaklyControllableAt_syntheticB1_of_orth`) and global weak controllability
  (`not_isWeaklyControllable_syntheticB1`).
- **Refuted remark on `(syntheticA, syntheticB2)` (`manuscript.tex`, line 455)**: the paper remarks
  that `(syntheticA, syntheticB2)` can achieve local weak controllability at certain states
  `x ∈ ℝ⁴` within specific time intervals. Along every piecewise-smooth controlled trajectory
  from `x₀` on `[t₀, t₁]`, the linear projection `syntheticB2Covector x₀ ⬝ᵥ x(t)` vanishes
  identically (`syntheticB2_cross_diff_eq_zero`), and whenever `x₀ 0 = x₀ 1` the equality
  `x(t) 0 = x(t) 1` is preserved (`syntheticB2_diff01_eq_zero_of_zero`). Consequently,
  `(syntheticA, syntheticB2, 3)` is not locally weakly controllable at any `(x₀, t₀)`
  (`not_isLocallyWeaklyControllableAt_syntheticB2`) and is not weakly controllable
  (`not_isWeaklyControllable_syntheticB2`).
-/

@[expose] public section

open scoped ContDiff Finset Matrix Topology

namespace Papers.arxiv_2408_12085

attribute [local simp] Matrix.vecHead Matrix.vecTail

/-! ### Section 1: Integer-Adjugate Rank Bounds and Invariant Obstruction Helpers -/

/-- Column extraction for `paperControllabilityMatrix`. -/
lemma paperControllabilityMatrix_col_eq {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (c : Σ i : Fin n, CtrlColIdx m i.val) :
    (fun i : Fin n ↦ paperControllabilityMatrix A B k x t i c) =
      paperCtrlCol A B k c.1.val c.2 x t := rfl
/-- Column extraction for `lieControllabilityMatrix`. -/
lemma lieControllabilityMatrix_col_eq {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (c : Σ i : Fin n, CtrlColIdx m i.val) :
    (fun i : Fin n ↦ lieControllabilityMatrix A B k x t i c) =
      lieCtrlCol A B k c.1.val c.2 x t := rfl
/-- Sub-column extraction along row selection `P` for `paperControllabilityMatrix`. -/
lemma paperControllabilityMatrix_subcol_eq {n m r : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (P : Fin r → Fin n) (c : Σ i : Fin n, CtrlColIdx m i.val) :
    (fun i : Fin r ↦ paperControllabilityMatrix A B k x t (P i) c) =
      (paperCtrlCol A B k c.1.val c.2 x t) ∘ P := rfl
/-- Sub-column extraction along row selection `P` for `lieControllabilityMatrix`. -/
lemma lieControllabilityMatrix_subcol_eq {n m r : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (P : Fin r → Fin n) (c : Σ i : Fin n, CtrlColIdx m i.val) :
    (fun i : Fin r ↦ lieControllabilityMatrix A B k x t (P i) c) =
      (lieCtrlCol A B k c.1.val c.2 x t) ∘ P := rfl
private lemma submatrix_mulVec_eq_proj_mulVec {n r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix (Fin n) ι ℝ) (P : Fin r → Fin n) (S : Fin r → ι) (v : Fin r → ℝ) :
    (C.submatrix P S) *ᵥ v =
      fun i ↦ (C *ᵥ fun idx ↦ ∑ j : Fin r, if idx = S j then v j else 0) (P i) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ by simp
private lemma le_rank_of_submatrix_mul_eq_smul_one {n r : ℕ} {ι : Type*} [Fintype ι]
    (C : Matrix (Fin n) ι ℝ) (P : Fin r → Fin n) (S : Fin r → ι)
    (R : Matrix (Fin r) (Fin r) ℝ) {d : ℝ} (hd : d ≠ 0)
    (hR : (C.submatrix P S) * R = d • (1 : Matrix (Fin r) (Fin r) ℝ)) : r ≤ C.rank := by
  classical
  let proj : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun y i ↦ y (P i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let f : LinearMap.range C.mulVecLin →ₗ[ℝ] (Fin r → ℝ) :=
    proj.comp (LinearMap.range C.mulVecLin).subtype
  have hsurj : Function.Surjective f := by
    intro z; let v : Fin r → ℝ := d⁻¹ • (R *ᵥ z)
    let u : ι → ℝ := fun idx ↦ ∑ j : Fin r, if idx = S j then v j else 0
    refine ⟨⟨C *ᵥ u, ⟨u, rfl⟩⟩, ?_⟩; change (fun i ↦ (C *ᵥ u) (P i)) = z
    rw [← submatrix_mulVec_eq_proj_mulVec C P S v]; change (C.submatrix P S) *ᵥ (d⁻¹ • (R *ᵥ z)) = z
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hR, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hle := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hle
  exact hle
/-- Lower bound `r ≤ C.rank` certified by an `r × r` integer minor `M` and adjugate `R` with
`M * R = d • I` and `d ≠ 0`. -/
lemma le_rank_of_int_submatrix_mul {n r : ℕ} {ι : Type*} [Fintype ι]
    (C : Matrix (Fin n) ι ℝ) (P : Fin r → Fin n) (S : Fin r → ι)
    (M R : Matrix (Fin r) (Fin r) ℤ) {d : ℤ} (hd : d ≠ 0)
    (hC : ∀ j : Fin r, (fun i : Fin r ↦ C (P i) (S j)) = fun i : Fin r ↦ (M i j : ℝ))
    (hMR : M * R = d • (1 : Matrix (Fin r) (Fin r) ℤ)) : r ≤ C.rank := by
  have hsub : C.submatrix P S = M.map (Int.cast : ℤ → ℝ) := by ext i j; exact congrFun (hC j) i
  have hmul : (C.submatrix P S) * R.map (Int.cast : ℤ → ℝ) =
      (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [hsub]; ext i j; have hij := congrFun (congrFun hMR i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hij ⊢; exact_mod_cast hij
  exact le_rank_of_submatrix_mul_eq_smul_one C P S (R.map (Int.cast : ℤ → ℝ))
    (Int.cast_ne_zero.mpr hd) hmul
/-- Full row rank `C.rank = n` certified by an `n × n` integer minor `M` and adjugate `R` with
`M * R = d • I` and `d ≠ 0`. -/
lemma rank_eq_of_int_submatrix_mul {n : ℕ} {ι : Type*} [Fintype ι]
    (C : Matrix (Fin n) ι ℝ) (S : Fin n → ι) (M R : Matrix (Fin n) (Fin n) ℤ) {d : ℤ} (hd : d ≠ 0)
    (hC : ∀ j : Fin n, (fun i : Fin n ↦ C i (S j)) = fun i : Fin n ↦ (M i j : ℝ))
    (hMR : M * R = d • (1 : Matrix (Fin n) (Fin n) ℤ)) : C.rank = n :=
  le_antisymm (by simpa using C.rank_le_card_height)
    (le_rank_of_int_submatrix_mul C id S M R hd hC hMR)
private lemma contDiff_fderiv_fst {n : ℕ} {F G : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (Function.uncurry fun x t ↦ fderiv ℝ (fun y ↦ F y t) x (G x t)) := by
  have hF' :
      ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin n → ℝ) × ℝ) (y : Fin n → ℝ) ↦ F y p.2) :=
    hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (hF'.fderiv contDiff_fst (by simp)).clm_apply hG
private lemma contDiff_deriv_snd {n : ℕ} {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun x t ↦ deriv (fun s ↦ F x s) t) := by
  have hF' : ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin n → ℝ) × ℝ) (s : ℝ) ↦ F p.1 s) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (hF'.fderiv contDiff_snd (by simp)).clm_apply contDiff_const
private lemma contDiff_temporalHypergraphDrift_uncurry {n : ℕ} (A₂ : CubicTensor 2 n ℝ)
    (A₃ : CubicTensor 3 n ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3)) := by
  have hbase : ContDiff ℝ ∞ (baseDrift A₂ A₃) :=
    A₂.toMatrix.mulVecLin.toContinuousLinearMap.contDiff.add
      (A₃.contDiff_vecContract.of_le (by simp))
  have heq : Function.uncurry (temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3) =
      fun p : (Fin n → ℝ) × ℝ ↦ p.2 • baseDrift A₂ A₃ p.1 := by
    funext ⟨x, t⟩; exact temporalHypergraphDrift_timeLinearFamily A₂ A₃ x t
  rw [heq]; exact contDiff_snd.smul (hbase.comp contDiff_fst)
private lemma contDiff_paperCtrlCol_timeLinear {n m : ℕ} {A₂ : CubicTensor 2 n ℝ}
    {A₃ : CubicTensor 3 n ℝ} (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric)
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ q : Fin m, ContDiff ℝ ∞ (fun t : ℝ ↦ fun r : Fin n ↦ B t r q)) :
    ∀ (i : ℕ) (p : CtrlColIdx m i),
      ContDiff ℝ ∞ (Function.uncurry (paperCtrlCol (timeLinearFamily A₂ A₃) B 3 i p))
  | 0, q => (hB q).comp contDiff_snd
  | i + 1, Sum.inl p => by
    have ih := contDiff_paperCtrlCol_timeLinear hA₂ hA₃ hB i p
    have hsym := isSymmetricTemporalFamily_timeLinearFamily hA₂ hA₃
    have hdrift := contDiff_temporalHypergraphDrift_uncurry A₂ A₃
    have heq : Function.uncurry (paperCtrlCol (timeLinearFamily A₂ A₃) B 3 (i + 1) (Sum.inl p)) =
        Function.uncurry (fun x t ↦
          fderiv ℝ (fun y ↦ temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 y t) x
            (paperCtrlCol (timeLinearFamily A₂ A₃) B 3 i p x t) -
          deriv (fun s ↦ paperCtrlCol (timeLinearFamily A₂ A₃) B 3 i p x s) t) := by
      funext ⟨x, t⟩
      simp [paperCtrlCol_succ_inl, paperDriftStep_def, hsym.fderiv_temporalHypergraphDrift_apply]
    rw [heq]; exact (contDiff_fderiv_fst hdrift ih).sub (contDiff_deriv_snd ih)
  | i + 1, Sum.inr (p, q) => by
    have ih := contDiff_paperCtrlCol_timeLinear hA₂ hA₃ hB i p
    have hBq : ContDiff ℝ ∞ (Function.uncurry fun (_ : Fin n → ℝ) (t : ℝ) (r : Fin n) ↦ B t r q) :=
      (hB q).comp contDiff_snd
    exact (contDiff_fderiv_fst ih hBq).neg
private lemma contDiff_lieCtrlCol_timeLinear {n m : ℕ} {A₂ : CubicTensor 2 n ℝ}
    {A₃ : CubicTensor 3 n ℝ} (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric)
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ q : Fin m, ContDiff ℝ ∞ (fun t : ℝ ↦ fun r : Fin n ↦ B t r q)) :
    ∀ (i : ℕ) (p : CtrlColIdx m i),
      ContDiff ℝ ∞ (Function.uncurry (lieCtrlCol (timeLinearFamily A₂ A₃) B 3 i p))
  | 0, q => (hB q).comp contDiff_snd
  | i + 1, Sum.inl p => by
    have ih := contDiff_lieCtrlCol_timeLinear hA₂ hA₃ hB i p
    have hsym := isSymmetricTemporalFamily_timeLinearFamily hA₂ hA₃
    have hdrift := contDiff_temporalHypergraphDrift_uncurry A₂ A₃
    have heq : Function.uncurry (lieCtrlCol (timeLinearFamily A₂ A₃) B 3 (i + 1) (Sum.inl p)) =
        Function.uncurry (fun x t ↦
          fderiv ℝ (fun y ↦ temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 y t) x
            (lieCtrlCol (timeLinearFamily A₂ A₃) B 3 i p x t) -
          fderiv ℝ (fun y ↦ lieCtrlCol (timeLinearFamily A₂ A₃) B 3 i p y t) x
            (temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t) -
          deriv (fun s ↦ lieCtrlCol (timeLinearFamily A₂ A₃) B 3 i p x s) t) := by
      funext ⟨x, t⟩
      simp [lieCtrlCol_succ_inl, lieDriftStep_def, hsym.fderiv_temporalHypergraphDrift_apply]
    rw [heq]; exact ((contDiff_fderiv_fst hdrift ih).sub (contDiff_fderiv_fst ih hdrift)).sub
      (contDiff_deriv_snd ih)
  | i + 1, Sum.inr (p, q) => by
    have ih := contDiff_lieCtrlCol_timeLinear hA₂ hA₃ hB i p
    have hBq : ContDiff ℝ ∞ (Function.uncurry fun (_ : Fin n → ℝ) (t : ℝ) (r : Fin n) ↦ B t r q) :=
      (hB q).comp contDiff_snd
    exact (contDiff_fderiv_fst ih hBq).neg
private lemma differentiable_fst_of_contDiff {n : ℕ} {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (t : ℝ) : Differentiable ℝ (fun y ↦ F y t) :=
  (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
private lemma differentiable_snd_of_contDiff {n : ℕ} {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (x : Fin n → ℝ) : Differentiable ℝ (fun s ↦ F x s) :=
  (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
private lemma dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : Differentiable ℝ g) (h0 : ∀ y, (M *ᵥ y) ⬝ᵥ g y = 0) (x v : Fin n → ℝ) :
    (M *ᵥ x) ⬝ᵥ fderiv ℝ g x v = - ((M *ᵥ v) ⬝ᵥ g x) := by
  let LM : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := M.mulVecLin.toContinuousLinearMap
  let pr := fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, (M *ᵥ y) i * g y i)
      (∑ i : Fin n, ((M *ᵥ x) i • ((pr i).comp (fderiv ℝ g x)) + g x i • ((pr i).comp LM))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasFDerivAt (fun y ↦ (M *ᵥ y) i) ((pr i).comp LM) x :=
      (pr i).hasFDerivAt.comp x LM.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ g y i) ((pr i).comp (fderiv ℝ g x)) x :=
      (pr i).hasFDerivAt.comp x (hg x).hasFDerivAt
    exact h1.mul h2
  have hzero : (fun y ↦ ∑ i : Fin n, (M *ᵥ y) i * g y i) = fun _ ↦ (0 : ℝ) := funext h0
  rw [hzero] at hsum
  have hval : (∑ i : Fin n,
      ((M *ᵥ x) i • ((pr i).comp (fderiv ℝ g x)) + g x i • ((pr i).comp LM))) v = 0 := by
    simpa using congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L v) hsum.fderiv.symm
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, pr, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, LM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    at hval; change (M *ᵥ x) ⬝ᵥ fderiv ℝ g x v + ∑ i : Fin n, g x i * (M *ᵥ v) i = 0 at hval
  have hcomm : (∑ i : Fin n, g x i * (M *ᵥ v) i) = (M *ᵥ v) ⬝ᵥ g x := by
    simp [dotProduct, mul_comm]
  linarith
private lemma dotProduct_deriv_eq_zero_of_dotProduct_eq_zero {n : ℕ}
    (w : Fin n → ℝ) {h : ℝ → (Fin n → ℝ)} (hh : Differentiable ℝ h)
    (h0 : ∀ s, w ⬝ᵥ h s = 0) (t : ℝ) : w ⬝ᵥ deriv h t = 0 := by
  have hd : HasDerivAt (fun s ↦ ∑ i : Fin n, w i * h s i)
      (∑ i : Fin n, w i * deriv h t i) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasDerivAt (fun s ↦ h s i) (deriv h t i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hh t).hasDerivAt
    exact hi.const_mul (w i)
  have hzero : (fun s ↦ ∑ i : Fin n, w i * h s i) = fun _ ↦ (0 : ℝ) := funext h0
  rw [hzero] at hd; have hderiv := hd.deriv; simp only [deriv_const] at hderiv; exact hderiv.symm
private def quadDiagMat {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
/-- Diagonal quadratic covector `(d 0 * x 0, ..., d (n - 1) * x (n - 1))`. -/
def quadCovector {n : ℕ} (d x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ d i * x i
lemma quadCovector_def {n : ℕ} (d x : Fin n → ℝ) : quadCovector d x = fun i ↦ d i * x i := rfl
@[simp, grind =] theorem quadCovector_apply {n : ℕ} (d x : Fin n → ℝ) (i : Fin n) :
    quadCovector d x i = d i * x i := rfl
/-- Diagonal quadratic form `∑ i, d i * (x i)^2`. -/
def quadInvariant {n : ℕ} (d x : Fin n → ℝ) : ℝ := ∑ i : Fin n, d i * (x i) ^ 2
lemma quadInvariant_def {n : ℕ} (d x : Fin n → ℝ) :
    quadInvariant d x = ∑ i : Fin n, d i * (x i) ^ 2 := rfl
@[simp, grind =] theorem quadInvariant_apply {n : ℕ} (d x : Fin n → ℝ) :
    quadInvariant d x = ∑ i : Fin n, d i * (x i) ^ 2 := rfl
private lemma quadDiagMat_mulVec {n : ℕ} (d x : Fin n → ℝ) :
    quadDiagMat d *ᵥ x = quadCovector d x := by
  ext i; simp [quadDiagMat, quadCovector, Matrix.mulVec_diagonal]
private lemma quadCovector_dotProduct_comm {n : ℕ} (d x y : Fin n → ℝ) :
    quadCovector d x ⬝ᵥ y = quadCovector d y ⬝ᵥ x := by
  simp only [quadCovector, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ by ring
private lemma hasFDerivAt_quadInvariant {n : ℕ} (d x : Fin n → ℝ) : HasFDerivAt (quadInvariant d)
      (∑ i : Fin n, (2 * d i * x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  let pr := fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, d i * (y i * y i))
      (∑ i : Fin n, d i • (x i • pr i + x i • pr i)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact ((pr i).hasFDerivAt.mul (pr i).hasFDerivAt).const_smul (d i)
  have hfun : (fun y : Fin n → ℝ ↦ ∑ i : Fin n, d i * (y i * y i)) = quadInvariant d := by
    funext y; simp [quadInvariant, sq]
  rw [hfun] at hsum; convert hsum using 1; ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, pr,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring
private lemma differentiable_quadInvariant {n : ℕ} (d : Fin n → ℝ) :
    Differentiable ℝ (quadInvariant d) :=
  fun x ↦ (hasFDerivAt_quadInvariant d x).differentiableAt
private lemma fderiv_quadInvariant_apply {n : ℕ} (d x v : Fin n → ℝ) :
    fderiv ℝ (quadInvariant d) x v = 2 * (quadCovector d x ⬝ᵥ v) := by
  rw [(hasFDerivAt_quadInvariant d x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, quadCovector, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring
/-- When `quadCovector d x` is orthogonal to `baseDrift A₂ A₃ x` and every column of `B₀`, the
quadratic invariant `quadInvariant d (x s)` has zero time derivative along controlled
trajectories. -/
lemma hasDerivAt_quadInvariant_zero_of_orth {n m : ℕ}
    (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {d : Fin n → ℝ} (hdrift : ∀ x, quadCovector d x ⬝ᵥ baseDrift A₂ A₃ x = 0)
    (hB₀ : ∀ q : Fin m, quadCovector d (fun r ↦ B₀ r q) = 0)
    {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {t : ℝ} (hx : HasDerivAt x
      (temporalControlRHS (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ quadInvariant d (x s)) 0 t := by
  refine hasDerivAt_comp_controlRHS_zero (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3
    (I := quadInvariant d) (differentiable_quadInvariant d (x t)) hx ?_ ?_
  · rw [fderiv_quadInvariant_apply, temporalHypergraphDrift_timeLinearFamily, dotProduct_smul,
      smul_eq_mul, hdrift (x t), mul_zero, mul_zero]
  · intro q
    rw [fderiv_quadInvariant_apply, quadCovector_dotProduct_comm, hB₀ q, zero_dotProduct, mul_zero]
/-- Conservation of `quadInvariant d` along piecewise-smooth controlled trajectories when
`quadCovector d x` is orthogonal to `baseDrift A₂ A₃ x` and all columns of `B₀`. -/
lemma quadInvariant_conserved_of_orth {n m : ℕ}
    (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {d : Fin n → ℝ} (hdrift : ∀ x, quadCovector d x ⬝ᵥ baseDrift A₂ A₃ x = 0)
    (hB₀ : ∀ q : Fin m, quadCovector d (fun r ↦ B₀ r q) = 0)
    {u : ℝ → (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 u x t₀ t₁) :
    quadInvariant d (x t₁) = quadInvariant d (x t₀) := by
  refine conserved_of_isControlTrajectoryOn (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3
    (differentiable_quadInvariant d) ?_ ?_ hx
  · intro y s
    rw [fderiv_quadInvariant_apply, temporalHypergraphDrift_timeLinearFamily, dotProduct_smul,
      smul_eq_mul, hdrift y, mul_zero, mul_zero]
  · intro y _ q
    rw [fderiv_quadInvariant_apply, quadCovector_dotProduct_comm, hB₀ q, zero_dotProduct, mul_zero]
/-- A nontrivial orthogonal diagonal quadratic invariant rules out local weak controllability at
every `(x₀, t₀)`. -/
lemma not_isLocallyWeaklyControllableAt_of_quadInvariant_orth {n m : ℕ}
    (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {d : Fin n → ℝ} (hdrift : ∀ x, quadCovector d x ⬝ᵥ baseDrift A₂ A₃ x = 0)
    (hB₀ : ∀ q : Fin m, quadCovector d (fun r ↦ B₀ r q) = 0)
    (i₀ : Fin n) (hd₀ : d i₀ ≠ 0) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 x₀ t₀ := by
  refine not_isLocallyWeaklyControllableAt_of_conserved_invariant
    (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 (quadInvariant d) x₀ t₀
    (fun htraj ↦ quadInvariant_conserved_of_orth A₂ A₃ B₀ hdrift hB₀ htraj) ?_
  intro U hU; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ
  let s : ℝ := if 0 ≤ x₀ i₀ then ε else -ε
  let x₁ : Fin n → ℝ := Function.update x₀ i₀ (x₀ i₀ + s)
  have hdist : dist x₁ x₀ < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; by_cases hi : i = i₀
    · subst hi; simp only [x₁, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      by_cases h0 : 0 ≤ x₀ i <;> simp [s, h0, abs_of_pos hε, ε, half_lt_self hδ]
    · simp [x₁, Function.update_of_ne hi, hδ]
  refine ⟨x₁, hball hdist, ?_⟩
  have hdiff : quadInvariant d x₁ - quadInvariant d x₀ = d i₀ * (2 * x₀ i₀ * s + s ^ 2) := by
    simp only [quadInvariant, ← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single i₀]
    · simp only [x₁, Function.update_self]; ring
    · intro j _ hj; simp [x₁, Function.update_of_ne hj]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hs2 : 0 < s ^ 2 := by dsimp [s]; split_ifs <;> nlinarith
  have hxs : 0 ≤ x₀ i₀ * s := by dsimp [s]; split_ifs <;> nlinarith
  have hpos : 2 * x₀ i₀ * s + s ^ 2 ≠ 0 := by linarith
  intro heq; have hzero : quadInvariant d x₁ - quadInvariant d x₀ = 0 := sub_eq_zero.mpr heq
  rw [hdiff] at hzero; exact mul_ne_zero hd₀ hpos hzero
private lemma quadCovector_dotProduct_lieCtrlCol_eq_zero {n m : ℕ}
    {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor 3 n ℝ}
    (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {d : Fin n → ℝ} (hdrift : ∀ x, quadCovector d x ⬝ᵥ baseDrift A₂ A₃ x = 0)
    (hB₀ : ∀ q : Fin m, quadCovector d (fun r ↦ B₀ r q) = 0) :
    ∀ (i : ℕ) (p : CtrlColIdx m i) (x : Fin n → ℝ) (t : ℝ),
      quadCovector d x ⬝ᵥ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p x t = 0
  | 0, q, x, _ => by
    change quadCovector d x ⬝ᵥ (fun r ↦ B₀ r q) = 0
    rw [quadCovector_dotProduct_comm, hB₀ q, zero_dotProduct]
  | i + 1, Sum.inl p, x, t => by
    have ih := quadCovector_dotProduct_lieCtrlCol_eq_zero hA₂ hA₃ B₀ hdrift hB₀ i p
    have hcd : ContDiff ℝ ∞
        (Function.uncurry (lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p)) :=
      contDiff_lieCtrlCol_timeLinear hA₂ hA₃ (fun _ ↦ contDiff_const) i p
    have hsym := isSymmetricTemporalFamily_timeLinearFamily hA₂ hA₃
    have hdf : Differentiable ℝ (fun y ↦ temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 y t) :=
      differentiable_temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 t
    have hf0 : ∀ y, (quadDiagMat d *ᵥ y) ⬝ᵥ
        temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 y t = 0 := by
      intro y; rw [quadDiagMat_mulVec, temporalHypergraphDrift_timeLinearFamily, dotProduct_smul,
        smul_eq_mul, hdrift y, mul_zero]
    have hJ : quadCovector d x ⬝ᵥ
        (temporalDriftJacobian (timeLinearFamily A₂ A₃) 3 x t *ᵥ
          lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p x t) =
        - (quadCovector d (lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p x t) ⬝ᵥ
            temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t) := by
      rw [← hsym.fderiv_temporalHypergraphDrift_apply, ← quadDiagMat_mulVec,
        dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero (quadDiagMat d) hdf hf0,
        quadDiagMat_mulVec]
    have hD : quadCovector d x ⬝ᵥ
        fderiv ℝ (fun y ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p y t) x
          (temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t) =
        - (quadCovector d (lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p x t) ⬝ᵥ
            temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t) := by
      rw [← quadDiagMat_mulVec,
        dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero (quadDiagMat d)
          (differentiable_fst_of_contDiff hcd t) (fun y ↦ by rw [quadDiagMat_mulVec]; exact ih y t),
        quadDiagMat_mulVec, quadCovector_dotProduct_comm]
    rw [lieCtrlCol_succ_inl, lieDriftStep_def, dotProduct_sub, dotProduct_sub, hJ, hD, sub_self,
      dotProduct_deriv_eq_zero_of_dotProduct_eq_zero (quadCovector d x)
        (differentiable_snd_of_contDiff hcd x) (fun s ↦ ih x s) t, sub_zero]
  | i + 1, Sum.inr (p, q), x, t => by
    have ih := quadCovector_dotProduct_lieCtrlCol_eq_zero hA₂ hA₃ B₀ hdrift hB₀ i p
    have hcd : ContDiff ℝ ∞
        (Function.uncurry (lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 i p)) :=
      contDiff_lieCtrlCol_timeLinear hA₂ hA₃ (fun _ ↦ contDiff_const) i p
    rw [lieCtrlCol_succ_inr, inputBracketStep_def, dotProduct_neg, ← quadDiagMat_mulVec,
      dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero (quadDiagMat d)
        (differentiable_fst_of_contDiff hcd t)
        (fun y ↦ by rw [quadDiagMat_mulVec]; exact ih y t) x (fun r ↦ B₀ r q),
      neg_neg, quadDiagMat_mulVec, hB₀ q, zero_dotProduct]
/-- Left annihilation of `lieControllabilityMatrix` by `quadCovector d x` when `quadCovector d x`
is orthogonal to `baseDrift A₂ A₃ x` and every column of `B₀`. -/
lemma quadCovector_vecMul_lieControllabilityMatrix_eq_zero {n m : ℕ}
    {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor 3 n ℝ}
    (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {d : Fin n → ℝ} (hdrift : ∀ x, quadCovector d x ⬝ᵥ baseDrift A₂ A₃ x = 0)
    (hB₀ : ∀ q : Fin m, quadCovector d (fun r ↦ B₀ r q) = 0) (x : Fin n → ℝ) (t : ℝ) :
    quadCovector d x ᵥ*
      lieControllabilityMatrix (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 x t = 0 := by
  ext ⟨i, p⟩; exact quadCovector_dotProduct_lieCtrlCol_eq_zero hA₂ hA₃ B₀ hdrift hB₀ i.val p x t
/-- Integrating-factor uniqueness: if `h` and `c` are continuous on `[a, b]` (`a ≤ b`), `h a = 0`,
and `h'(t) = c(t) * h(t)` for all `t ∈ (a, b) \ S` (`S : Finset ℝ`), then `h b = 0`. -/
theorem eq_zero_of_hasDerivAt_mul_self_off_finset (S : Finset ℝ) {a b : ℝ} (h c : ℝ → ℝ)
    (hab : a ≤ b) (hh : ContinuousOn h (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (ha : h a = 0) (hh' : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt h (c t * h t) t) :
    h b = 0 := by
  let G : ℝ → ℝ := fun s ↦ ∫ τ in a..s, c τ
  have hc_uIcc : ContinuousOn c (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval
      (hc_uIcc.integrableOn_Icc (μ := MeasureTheory.volume))
    rwa [Set.uIcc_of_le hab] at hcont
  let F : ℝ → ℝ := fun s ↦ h s * Real.exp (-G s)
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    hh.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)
  have hF_deriv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt F 0 t := by
    intro t htS
    have ht : t ∈ Set.Ioo a b := htS.1
    have hct : ContinuousAt c t := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hcat : ContinuousOn c (Set.uIcc a t) := by
      rw [Set.uIcc_of_le ht.1.le]
      exact hc.mono (Set.Icc_subset_Icc_right ht.2.le)
    have hG' : HasDerivAt G (c t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcat.intervalIntegrable (μ := MeasureTheory.volume))
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun x hx ↦ hc.continuousAt (Icc_mem_nhds hx.1 hx.2)) t ht) hct
    have hexp' : HasDerivAt (fun s ↦ Real.exp (-G s)) (Real.exp (-G t) * (-c t)) t :=
      hG'.neg.exp
    convert (hh' t htS).mul hexp' using 1
    ring
  have hFb : F b = F a := eq_of_hasDerivAt_zero_off_finset S hab hF_cont hF_deriv
  have hFa : F a = 0 := by simp [F, ha]
  rw [hFa] at hFb
  exact (mul_eq_zero.mp hFb).resolve_right (Real.exp_ne_zero _)

/-! ### Section 2: Section V.A — Synthetic 4-Node 3-Uniform Temporal Hypergraph -/

/-- The 3 hyperedges $e_1 = \{v_1, v_2, v_4\}$, $e_2 = \{v_1, v_3, v_4\}$, and
$e_3 = \{v_2, v_3, v_4\}$ of the synthetic 4-node 3-uniform temporal hypergraph. -/
def syntheticEdges : Finset (Finset (Fin 4)) := {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
/-- Unit-weight order-3 adjacency tensor of `syntheticEdges`. -/
def syntheticBaseTensor : CubicTensor 3 4 ℝ := edgeWeightedTensor syntheticEdges 1
/-- Time-linear multi-order tensor family `syntheticA 3 t = t • syntheticBaseTensor` (and `0`
for all other orders) of the synthetic 4-node 3-uniform temporal hypergraph. -/
def syntheticA : (j : ℕ) → ℝ → CubicTensor j 4 ℝ := timeLinearFamily 0 syntheticBaseTensor
/-- `syntheticBaseTensor` is symmetric under all mode permutations. -/
theorem isSymmetric_syntheticBaseTensor : syntheticBaseTensor.IsSymmetric :=
  isSymmetric_edgeWeightedTensor syntheticEdges 1
/-- `syntheticA` is a symmetric temporal tensor family up to order `3`. -/
theorem isSymmetricTemporalFamily_syntheticA : IsSymmetricTemporalFamily syntheticA 3 :=
  isSymmetricTemporalFamily_timeLinearFamily (fun _ _ ↦ rfl) isSymmetric_syntheticBaseTensor
private lemma syntheticBaseTensor_apply_eq (i j k : Fin 4) : syntheticBaseTensor ![i, j, k] =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (i = 3 ∨ j = 3 ∨ k = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
/-- Explicit matrix contraction `syntheticBaseTensor.matContract x` ($4 \times 4$ matrix
$\mathscr{A}_3 \mathbf{x}$). -/
@[simp] theorem syntheticBaseTensor_matContract (x : Fin 4 → ℝ) :
    syntheticBaseTensor.matContract x =
      Matrix.of ![![0, x 3, x 3, x 1 + x 2], ![x 3, 0, x 3, x 0 + x 2],
                  ![x 3, x 3, 0, x 0 + x 1], ![x 1 + x 2, x 0 + x 2, x 0 + x 1, 0]] := by
  ext i j; rw [matContract_three_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, syntheticBaseTensor_apply_eq]
/-- Explicit vector contraction `syntheticBaseTensor.vecContract x` ($\mathscr{A}_3 \mathbf{x}^2$).
-/
@[simp] theorem syntheticBaseTensor_vecContract (x : Fin 4 → ℝ) :
    syntheticBaseTensor.vecContract x = ![2 * x 3 * (x 1 + x 2), 2 * x 3 * (x 0 + x 2),
        2 * x 3 * (x 0 + x 1), 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)] := by
  rw [← CubicTensor.mulVec_matContract (by decide : 2 ≤ 3), syntheticBaseTensor_matContract]
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
/-- Explicit drift vector field `temporalHypergraphDrift syntheticA 3 x t`. -/
theorem temporalHypergraphDrift_syntheticA (x : Fin 4 → ℝ) (t : ℝ) :
    temporalHypergraphDrift syntheticA 3 x t = t • ![2 * x 3 * (x 1 + x 2), 2 * x 3 * (x 0 + x 2),
            2 * x 3 * (x 0 + x 1), 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)] := by
  rw [syntheticA, temporalHypergraphDrift_timeLinearFamily, baseDrift_zero_left,
    syntheticBaseTensor_vecContract]
/-- Explicit drift Jacobian `temporalDriftJacobian syntheticA 3 x t`. -/
theorem temporalDriftJacobian_syntheticA (x : Fin 4 → ℝ) (t : ℝ) :
    temporalDriftJacobian syntheticA 3 x t =
      (2 * t) • Matrix.of ![![0, x 3, x 3, x 1 + x 2], ![x 3, 0, x 3, x 0 + x 2],
                            ![x 3, x 3, 0, x 0 + x 1], ![x 1 + x 2, x 0 + x 2, x 0 + x 1, 0]] := by
  rw [syntheticA, temporalDriftJacobian_timeLinearFamily, baseJac_zero_left,
    syntheticBaseTensor_matContract, smul_smul, mul_comm]
/-- Base vector $[5, 2, 3, 1]^\top$ of the first control matrix $\mathbf{B}_1(t)$. -/
def syntheticB1₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![5], ![2], ![3], ![1]]
/-- First time-varying control matrix $\mathbf{B}_1(t) = [5t, 2t, 3t, t]^\top$. -/
def syntheticB1 (t : ℝ) : Matrix (Fin 4) (Fin 1) ℝ := t • syntheticB1₀
/-- Base vector $[1, 1, 1, 1]^\top$ of the second control matrix $\mathbf{B}_2(t)$. -/
def syntheticB2₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![1], ![1]]
/-- Second time-varying control matrix $\mathbf{B}_2(t) = [t, t, t, t]^\top$. -/
def syntheticB2 (t : ℝ) : Matrix (Fin 4) (Fin 1) ℝ := t • syntheticB2₀
/-- Benchmark evaluation state $\mathbf{x} = [0, 1, 2, 1]^\top \in \mathbb{R}^4$ for Section V.A. -/
def syntheticSampleX : Fin 4 → ℝ := ![0, 1, 2, 1]
private def syntheticB1ColIdx : Fin 4 → Σ i : Fin 4, CtrlColIdx 1 i.val :=
  ![⟨0, 0⟩, ⟨1, Sum.inl 0⟩, ⟨2, Sum.inr (Sum.inl 0, 0)⟩, ⟨3, Sum.inl (Sum.inr (Sum.inl 0, 0))⟩]
private def syntheticB1MatZ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![5, 11, -20, -804], ![2, 18, -32, -496], ![3, 13, -28, -268], ![1, 43, -124, 68]]
private def syntheticB1AdjZ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![-516, -2964, 6856, -700], ![-1804, 1724, 2064, -620],
              ![-644, 569, 799, -315], ![-26, -9, 51, -5]]
private lemma syntheticB1_paperCols (j : Fin 4) : (fun i : Fin 4 ↦
      paperControllabilityMatrix syntheticA syntheticB1 3 syntheticSampleX 1 i
        (syntheticB1ColIdx j)) = fun i : Fin 4 ↦ (syntheticB1MatZ i j : ℝ) := by
  have hB : syntheticB1 = fun s ↦ s • syntheticB1₀ := rfl
  rw [paperControllabilityMatrix_col_eq, syntheticA, hB]; fin_cases j
  · funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, syntheticB1ColIdx, syntheticB1₀, syntheticB1MatZ]
  · erw [paperCtrlCol_timeLinear_step1_inl]
    funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, dotProduct, Fin.sum_univ_four, syntheticSampleX, syntheticB1₀,
        syntheticB1MatZ] <;>
      norm_num
  · erw [paperCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor]
    funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, dotProduct, Fin.sum_univ_four, syntheticB1₀, syntheticB1MatZ] <;>
      norm_num
  · erw [paperCtrlCol_timeLinear_step3_inl_inr_inl isSymmetric_syntheticBaseTensor]
    funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, dotProduct, Fin.sum_univ_four, syntheticSampleX, syntheticB1₀,
        syntheticB1MatZ] <;>
      norm_num
private lemma syntheticB1_lieCols (j : Fin 4) : (fun i : Fin 4 ↦
      lieControllabilityMatrix syntheticA syntheticB1 3 syntheticSampleX 1 i
        (syntheticB1ColIdx j)) = fun i : Fin 4 ↦ (syntheticB1MatZ i j : ℝ) := by
  have hB : syntheticB1 = fun s ↦ s • syntheticB1₀ := rfl
  rw [lieControllabilityMatrix_col_eq, syntheticA, hB]; fin_cases j
  · exact syntheticB1_paperCols 0
  · erw [lieCtrlCol_one_eq_paperCtrlCol_one]; exact syntheticB1_paperCols 1
  · erw [lieCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor,
      ← paperCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor]
    exact syntheticB1_paperCols 2
  · erw [lieCtrlCol_timeLinear_step3_inl_inr_inl isSymmetric_syntheticBaseTensor,
      ← paperCtrlCol_timeLinear_step3_inl_inr_inl isSymmetric_syntheticBaseTensor]
    exact syntheticB1_paperCols 3
/-- **Full controllability rank $\mathrm{rank}(\mathbf{C}_1) = 4$ for $\mathbf{B}_1(t)$** under the
paper's stated recursion at $(\mathbf{x}, t) = ([0, 1, 2, 1]^\top, 1)$. -/
theorem rank_paperControllabilityMatrix_syntheticB1 :
    (paperControllabilityMatrix syntheticA syntheticB1 3 syntheticSampleX 1).rank = 4 :=
  rank_eq_of_int_submatrix_mul _ syntheticB1ColIdx syntheticB1MatZ syntheticB1AdjZ
    (by decide : (11360 : ℤ) ≠ 0) syntheticB1_paperCols (by decide)
/-- **Full controllability rank $\mathrm{rank}(\mathbf{C}_1) = 4$ for $\mathbf{B}_1(t)$** under the
full Lie-bracket recursion at $(\mathbf{x}, t) = ([0, 1, 2, 1]^\top, 1)$. -/
theorem rank_lieControllabilityMatrix_syntheticB1 :
    (lieControllabilityMatrix syntheticA syntheticB1 3 syntheticSampleX 1).rank = 4 :=
  rank_eq_of_int_submatrix_mul _ syntheticB1ColIdx syntheticB1MatZ syntheticB1AdjZ
    (by decide : (11360 : ℤ) ≠ 0) syntheticB1_lieCols (by decide)

/-- Orthogonal covector $\mathbf{w}_1 = [1, 2, -3, 0]^\top$ annihilating
$\mathbf{B}_1(t) = [5t, 2t, 3t, t]^\top$ and satisfying
$\mathbf{w}_1 \cdot (\mathscr{A}_3(t)\mathbf{x}^2) = -2 t x_3 (\mathbf{w}_1 \cdot \mathbf{x})$. -/
def syntheticB1Covector : Fin 4 → ℝ := ![1, 2, -3, 0]

private lemma hasDerivAt_syntheticB1_coord {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB1 3 (x t) (u t) t) t) (i : Fin 4) :
    HasDerivAt (fun s ↦ x s i)
      ((t • ![2 * x t 3 * (x t 1 + x t 2), 2 * x t 3 * (x t 0 + x t 2), 2 * x t 3 * (x t 0 + x t 1),
              2 * (x t 0 * x t 1 + x t 0 * x t 2 + x t 1 * x t 2)] : Fin 4 → ℝ) i +
        t * syntheticB1₀ i 0 * u t 0) t := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  change HasDerivAt (fun s ↦ x s i)
    (temporalControlRHS syntheticA syntheticB1 3 (x t) (u t) t i) t at hp
  have hval : temporalControlRHS syntheticA syntheticB1 3 (x t) (u t) t i =
      (t • ![2 * x t 3 * (x t 1 + x t 2), 2 * x t 3 * (x t 0 + x t 2), 2 * x t 3 * (x t 0 + x t 1),
             2 * (x t 0 * x t 1 + x t 0 * x t 2 + x t 1 * x t 2)] : Fin 4 → ℝ) i +
        t * syntheticB1₀ i 0 * u t 0 := by
    rw [temporalControlRHS_def, temporalHypergraphDrift_syntheticA, Pi.add_apply]
    fin_cases i <;> simp [syntheticB1, syntheticB1₀, Matrix.mulVec, dotProduct]
  rwa [hval] at hp

/-- Along every controlled trajectory of `(syntheticA, syntheticB1, 3)`, the linear projection
$h(t) = \mathbf{w}_1 \cdot \mathbf{x}(t) = x_0(t) + 2 x_1(t) - 3 x_2(t)$ obeys
$\dot{h}(t) = -2 t x_3(t) h(t)$, independent of the control input $u(t)$. -/
theorem hasDerivAt_syntheticB1_invariant {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB1 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ syntheticB1Covector ⬝ᵥ x s)
      (-2 * t * x t 3 * (syntheticB1Covector ⬝ᵥ x t)) t := by
  have hfun : (fun s ↦ syntheticB1Covector ⬝ᵥ x s) =
      fun s ↦ x s 0 + 2 * x s 1 - 3 * x s 2 := by
    funext s; simp [syntheticB1Covector, dotProduct, Fin.sum_univ_four]; ring
  rw [hfun]
  have hd :=
    ((hasDerivAt_syntheticB1_coord hx 0).add ((hasDerivAt_syntheticB1_coord hx 1).const_mul 2)).sub
      ((hasDerivAt_syntheticB1_coord hx 2).const_mul 3)
  convert hd using 1
  simp [syntheticB1Covector, syntheticB1₀, dotProduct, Fin.sum_univ_four]; ring

/-- Forward invariance of the hyperplane $x_0 + 2 x_1 - 3 x_2 = 0$ along all piecewise-smooth
controlled trajectories of `(syntheticA, syntheticB1, 3)`. -/
theorem syntheticB1_invariant_eq_zero_of_zero {u : ℝ → (Fin 1 → ℝ)} {x : ℝ → (Fin 4 → ℝ)}
    {t₀ t₁ : ℝ} (hx : IsControlTrajectoryOn syntheticA syntheticB1 3 u x t₀ t₁)
    (hx₀ : syntheticB1Covector ⬝ᵥ x t₀ = 0) :
    syntheticB1Covector ⬝ᵥ x t₁ = 0 := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  have hh : ContinuousOn (fun s ↦ syntheticB1Covector ⬝ᵥ x s) (Set.Icc t₀ t₁) := by
    have hfun : (fun s ↦ syntheticB1Covector ⬝ᵥ x s) =
        fun s ↦ x s 0 + 2 * x s 1 - 3 * x s 2 := by
      funext s; simp [syntheticB1Covector, dotProduct, Fin.sum_univ_four]; ring
    rw [hfun]
    exact (((continuous_apply 0).comp_continuousOn hcont).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hcont))).sub
      (continuousOn_const.mul ((continuous_apply 2).comp_continuousOn hcont))
  have hc : ContinuousOn (fun s ↦ -2 * s * x s 3) (Set.Icc t₀ t₁) :=
    (continuousOn_const.mul continuousOn_id).mul ((continuous_apply 3).comp_continuousOn hcont)
  exact eq_zero_of_hasDerivAt_mul_self_off_finset S (fun s ↦ syntheticB1Covector ⬝ᵥ x s)
    (fun s ↦ -2 * s * x s 3) ht hh hc hx₀ fun t htS ↦
    hasDerivAt_syntheticB1_invariant (hderiv t htS)

/-- `(syntheticA, syntheticB1, 3)` is NOT locally weakly controllable at any initial state
`x₀` lying on the hyperplane `syntheticB1Covector ⬝ᵥ x₀ = 0` (i.e. $x_0 + 2 x_1 - 3 x_2 = 0$). -/
theorem not_isLocallyWeaklyControllableAt_syntheticB1_of_orth {x₀ : Fin 4 → ℝ}
    (hx₀_orth : syntheticB1Covector ⬝ᵥ x₀ = 0) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt syntheticA syntheticB1 3 x₀ t₀ := by
  rintro ⟨U, hU, hreach⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  let x₁ : Fin 4 → ℝ := Function.update x₀ 0 (x₀ 0 + ε)
  have hdist : dist x₁ x₀ < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; by_cases hi : i = 0
    · subst hi
      simp only [x₁, Function.update_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hε, ε, half_lt_self hδ]
    · simp [x₁, Function.update_of_ne hi, hδ]
  obtain ⟨t₁, _, u, x, _, htraj, hx₀, hx₁⟩ := hreach x₁ (hball hdist)
  have hinv := syntheticB1_invariant_eq_zero_of_zero htraj (hx₀.symm ▸ hx₀_orth)
  rw [hx₁] at hinv
  have hval : syntheticB1Covector ⬝ᵥ x₁ = syntheticB1Covector ⬝ᵥ x₀ + ε := by
    simp [x₁, syntheticB1Covector, dotProduct, Fin.sum_univ_four]; ring
  rw [hx₀_orth, zero_add] at hval
  exact hε.ne' (hval.symm.trans hinv)

/-- **Disproof of Section V.A `B₁` weak controllability claim (`manuscript.tex:455`)**:
`(syntheticA, syntheticB1, 3)` is NOT weakly controllable (`IsWeaklyControllable` fails at
`x₀ = ![1, 1, 1, 1]`, `t₀ = 1`). -/
theorem not_isWeaklyControllable_syntheticB1 :
    ¬ IsWeaklyControllable syntheticA syntheticB1 3 := by
  intro h
  have horth : syntheticB1Covector ⬝ᵥ (![1, 1, 1, 1] : Fin 4 → ℝ) = 0 := by
    simp [syntheticB1Covector, dotProduct, Fin.sum_univ_four]; norm_num
  exact not_isLocallyWeaklyControllableAt_syntheticB1_of_orth horth 1
    (h ![1, 1, 1, 1] 1 zero_lt_one)
/-- Symmetry covector $[x_1 - x_2, x_2 - x_0, x_0 - x_1, 0]^\top$ annihilating the controllability
matrix $\mathbf{C}_2(\mathbf{x}, t)$ for the uniform control input
$\mathbf{B}_2(t) = [t, t, t, t]^\top$. -/
def syntheticB2Covector (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1 - x 2, x 2 - x 0, x 0 - x 1, 0]
private def syntheticB2SkewMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, -1, 0], ![-1, 0, 1, 0], ![1, -1, 0, 0], ![0, 0, 0, 0]]
private lemma syntheticB2SkewMat_mulVec (x : Fin 4 → ℝ) :
    syntheticB2SkewMat *ᵥ x = syntheticB2Covector x := by
  funext i; fin_cases i <;>
    simp [syntheticB2SkewMat, syntheticB2Covector, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring
private lemma syntheticB2Covector_dotProduct_temporalDriftJacobian_mulVec
    (x v : Fin 4 → ℝ) (t : ℝ) :
    syntheticB2Covector x ⬝ᵥ (temporalDriftJacobian syntheticA 3 x t *ᵥ v) =
      (-2 * t * x 3) * (syntheticB2Covector x ⬝ᵥ v) := by
  rw [temporalDriftJacobian_syntheticA]
  simp [syntheticB2Covector, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
private lemma syntheticB2Covector_temporalHypergraphDrift (x : Fin 4 → ℝ) (t : ℝ) :
    syntheticB2Covector (temporalHypergraphDrift syntheticA 3 x t) =
      (-2 * t * x 3) • syntheticB2Covector x := by
  rw [temporalHypergraphDrift_syntheticA]
  funext i; fin_cases i <;> simp [syntheticB2Covector] <;> ring
private lemma contDiff_syntheticB2 (q : Fin 1) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ fun r : Fin 4 ↦ syntheticB2 t r q) := by
  have heq : (fun t : ℝ ↦ fun r : Fin 4 ↦ syntheticB2 t r q) =
      fun t : ℝ ↦ t • fun r : Fin 4 ↦ syntheticB2₀ r q := rfl
  rw [heq]; exact contDiff_id.smul contDiff_const
private lemma syntheticB2Covector_dotProduct_paperCtrlCol_eq_zero :
    ∀ (i : ℕ) (p : CtrlColIdx 1 i) (x : Fin 4 → ℝ) (t : ℝ),
      syntheticB2Covector x ⬝ᵥ paperCtrlCol syntheticA syntheticB2 3 i p x t = 0
  | 0, q, x, t => by
    obtain rfl := Subsingleton.elim q 0
    simp [syntheticB2Covector, syntheticB2, syntheticB2₀, dotProduct, Fin.sum_univ_four]; ring
  | i + 1, Sum.inl p, x, t => by
    have ih := syntheticB2Covector_dotProduct_paperCtrlCol_eq_zero i p
    have hcd : ContDiff ℝ ∞ (Function.uncurry (paperCtrlCol syntheticA syntheticB2 3 i p)) :=
      contDiff_paperCtrlCol_timeLinear (fun _ _ ↦ rfl) isSymmetric_syntheticBaseTensor
        contDiff_syntheticB2 i p
    rw [paperCtrlCol_succ_inl, paperDriftStep_def, dotProduct_sub,
      syntheticB2Covector_dotProduct_temporalDriftJacobian_mulVec, ih x t, mul_zero,
      dotProduct_deriv_eq_zero_of_dotProduct_eq_zero (syntheticB2Covector x)
        (differentiable_snd_of_contDiff hcd x) (fun s ↦ ih x s) t, sub_zero]
  | i + 1, Sum.inr (p, q), x, t => by
    obtain rfl := Subsingleton.elim q 0
    have ih := syntheticB2Covector_dotProduct_paperCtrlCol_eq_zero i p
    have hcd : ContDiff ℝ ∞ (Function.uncurry (paperCtrlCol syntheticA syntheticB2 3 i p)) :=
      contDiff_paperCtrlCol_timeLinear (fun _ _ ↦ rfl) isSymmetric_syntheticBaseTensor
        contDiff_syntheticB2 i p
    rw [paperCtrlCol_succ_inr, inputBracketStep_def, dotProduct_neg, ← syntheticB2SkewMat_mulVec,
      dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero syntheticB2SkewMat
        (differentiable_fst_of_contDiff hcd t)
        (fun y ↦ by rw [syntheticB2SkewMat_mulVec]; exact ih y t) x (fun r ↦ syntheticB2 t r 0),
      neg_neg, syntheticB2SkewMat_mulVec]
    have hb : syntheticB2Covector (fun r ↦ syntheticB2 t r 0) = 0 := by
      funext r; fin_cases r <;> simp [syntheticB2Covector, syntheticB2, syntheticB2₀]
    rw [hb, zero_dotProduct]
private lemma syntheticB2Covector_dotProduct_lieCtrlCol_eq_zero :
    ∀ (i : ℕ) (p : CtrlColIdx 1 i) (x : Fin 4 → ℝ) (t : ℝ),
      syntheticB2Covector x ⬝ᵥ lieCtrlCol syntheticA syntheticB2 3 i p x t = 0
  | 0, q, x, t => by
    obtain rfl := Subsingleton.elim q 0
    simp [syntheticB2Covector, syntheticB2, syntheticB2₀, dotProduct, Fin.sum_univ_four]; ring
  | i + 1, Sum.inl p, x, t => by
    have ih := syntheticB2Covector_dotProduct_lieCtrlCol_eq_zero i p
    have hcd : ContDiff ℝ ∞ (Function.uncurry (lieCtrlCol syntheticA syntheticB2 3 i p)) :=
      contDiff_lieCtrlCol_timeLinear (fun _ _ ↦ rfl) isSymmetric_syntheticBaseTensor
        contDiff_syntheticB2 i p
    rw [lieCtrlCol_succ_inl, lieDriftStep_def, dotProduct_sub, dotProduct_sub,
      syntheticB2Covector_dotProduct_temporalDriftJacobian_mulVec, ih x t, mul_zero,
      dotProduct_deriv_eq_zero_of_dotProduct_eq_zero (syntheticB2Covector x)
        (differentiable_snd_of_contDiff hcd x) (fun s ↦ ih x s) t, sub_zero,
      ← syntheticB2SkewMat_mulVec,
      dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero syntheticB2SkewMat
        (differentiable_fst_of_contDiff hcd t)
        (fun y ↦ by rw [syntheticB2SkewMat_mulVec]; exact ih y t) x
        (temporalHypergraphDrift syntheticA 3 x t),
      syntheticB2SkewMat_mulVec, syntheticB2Covector_temporalHypergraphDrift, smul_dotProduct,
      ih x t, smul_zero, neg_zero, sub_zero]
  | i + 1, Sum.inr (p, q), x, t => by
    obtain rfl := Subsingleton.elim q 0
    have ih := syntheticB2Covector_dotProduct_lieCtrlCol_eq_zero i p
    have hcd : ContDiff ℝ ∞ (Function.uncurry (lieCtrlCol syntheticA syntheticB2 3 i p)) :=
      contDiff_lieCtrlCol_timeLinear (fun _ _ ↦ rfl) isSymmetric_syntheticBaseTensor
        contDiff_syntheticB2 i p
    rw [lieCtrlCol_succ_inr, inputBracketStep_def, dotProduct_neg, ← syntheticB2SkewMat_mulVec,
      dotProduct_fderiv_eq_neg_of_mulVec_dotProduct_eq_zero syntheticB2SkewMat
        (differentiable_fst_of_contDiff hcd t)
        (fun y ↦ by rw [syntheticB2SkewMat_mulVec]; exact ih y t) x (fun r ↦ syntheticB2 t r 0),
      neg_neg, syntheticB2SkewMat_mulVec]
    have hb : syntheticB2Covector (fun r ↦ syntheticB2 t r 0) = 0 := by
      funext r; fin_cases r <;> simp [syntheticB2Covector, syntheticB2, syntheticB2₀]
    rw [hb, zero_dotProduct]
/-- For every state `x` and time `t`, `syntheticB2Covector x` annihilates
`paperControllabilityMatrix syntheticA syntheticB2 3 x t` on the left. -/
theorem syntheticB2Covector_vecMul_paperControllabilityMatrix_eq_zero (x : Fin 4 → ℝ) (t : ℝ) :
    syntheticB2Covector x ᵥ* paperControllabilityMatrix syntheticA syntheticB2 3 x t = 0 := by
  ext ⟨i, p⟩; exact syntheticB2Covector_dotProduct_paperCtrlCol_eq_zero i.val p x t
/-- For every state `x` and time `t`, `syntheticB2Covector x` annihilates
`lieControllabilityMatrix syntheticA syntheticB2 3 x t` on the left. -/
theorem syntheticB2Covector_vecMul_lieControllabilityMatrix_eq_zero (x : Fin 4 → ℝ) (t : ℝ) :
    syntheticB2Covector x ᵥ* lieControllabilityMatrix syntheticA syntheticB2 3 x t = 0 := by
  ext ⟨i, p⟩; exact syntheticB2Covector_dotProduct_lieCtrlCol_eq_zero i.val p x t
private def syntheticB2ColsIdx : Fin 3 → Σ i : Fin 4, CtrlColIdx 1 i.val :=
  ![⟨0, 0⟩, ⟨1, Sum.inl 0⟩, ⟨2, Sum.inr (Sum.inl 0, 0)⟩]
private def syntheticB2RowsIdx : Fin 3 → Fin 4 := ![0, 1, 3]
private def syntheticB2MatZ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 9, -8], ![1, 7, -8], ![1, 11, -12]]
private def syntheticB2AdjZ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![4, 20, -16], ![4, -4, 0], ![4, -2, -2]]
private lemma syntheticB2_paperCols (j : Fin 3) : (fun i : Fin 3 ↦
      paperControllabilityMatrix syntheticA syntheticB2 3 syntheticSampleX 1
        (syntheticB2RowsIdx i) (syntheticB2ColsIdx j)) =
    fun i : Fin 3 ↦ (syntheticB2MatZ i j : ℝ) := by
  have hB : syntheticB2 = fun s ↦ s • syntheticB2₀ := rfl
  rw [paperControllabilityMatrix_subcol_eq, syntheticA, hB]; fin_cases j
  · funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, syntheticB2ColsIdx, syntheticB2RowsIdx, syntheticB2₀,
        syntheticB2MatZ]
  · erw [paperCtrlCol_timeLinear_step1_inl]; funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, dotProduct, Fin.sum_univ_four, syntheticB2RowsIdx,
        syntheticSampleX,
        syntheticB2₀, syntheticB2MatZ] <;> norm_num
  · erw [paperCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor]
    funext i; fin_cases i <;>
      simp [-Matrix.mulVec_cons, dotProduct, Fin.sum_univ_four, syntheticB2RowsIdx, syntheticB2₀,
        syntheticB2MatZ] <;>
      norm_num
private lemma syntheticB2_lieCols (j : Fin 3) : (fun i : Fin 3 ↦
      lieControllabilityMatrix syntheticA syntheticB2 3 syntheticSampleX 1
        (syntheticB2RowsIdx i) (syntheticB2ColsIdx j)) =
    fun i : Fin 3 ↦ (syntheticB2MatZ i j : ℝ) := by
  have hB : syntheticB2 = fun s ↦ s • syntheticB2₀ := rfl
  rw [lieControllabilityMatrix_subcol_eq, syntheticA, hB]; fin_cases j
  · exact syntheticB2_paperCols 0
  · erw [lieCtrlCol_one_eq_paperCtrlCol_one]; exact syntheticB2_paperCols 1
  · erw [lieCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor,
      ← paperCtrlCol_timeLinear_step2_inr_inl isSymmetric_syntheticBaseTensor]
    exact syntheticB2_paperCols 2
/-- Whenever `syntheticB2Covector x ≠ 0` (i.e. $x_0, x_1, x_2$ are not all equal), the paper's
controllability matrix for $\mathbf{B}_2(t)$ has rank at most $3$. -/
theorem rank_paperControllabilityMatrix_syntheticB2_le_three_of_ne
    {x : Fin 4 → ℝ} (hx : syntheticB2Covector x ≠ 0) (t : ℝ) :
    (paperControllabilityMatrix syntheticA syntheticB2 3 x t).rank ≤ 3 :=
  rank_le_sub_one_of_vecMul_eq_zero _ hx
    (syntheticB2Covector_vecMul_paperControllabilityMatrix_eq_zero x t)
/-- Whenever `syntheticB2Covector x ≠ 0` (i.e. $x_0, x_1, x_2$ are not all equal), the
Lie-bracket controllability matrix for $\mathbf{B}_2(t)$ has rank at most $3$. -/
theorem rank_lieControllabilityMatrix_syntheticB2_le_three_of_ne
    {x : Fin 4 → ℝ} (hx : syntheticB2Covector x ≠ 0) (t : ℝ) :
    (lieControllabilityMatrix syntheticA syntheticB2 3 x t).rank ≤ 3 :=
  rank_le_sub_one_of_vecMul_eq_zero _ hx
    (syntheticB2Covector_vecMul_lieControllabilityMatrix_eq_zero x t)
/-- **Exact rank $\mathrm{rank}(\mathbf{C}_2) = 3$ for $\mathbf{B}_2(t)$** under the paper's stated
recursion at $(\mathbf{x}, t) = ([0, 1, 2, 1]^\top, 1)$. -/
theorem rank_paperControllabilityMatrix_syntheticB2 :
    (paperControllabilityMatrix syntheticA syntheticB2 3 syntheticSampleX 1).rank = 3 := by
  have hne : syntheticB2Covector syntheticSampleX ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [syntheticB2Covector, syntheticSampleX] at h0
    norm_num at h0
  refine le_antisymm (rank_paperControllabilityMatrix_syntheticB2_le_three_of_ne hne 1) ?_
  exact le_rank_of_int_submatrix_mul _ syntheticB2RowsIdx syntheticB2ColsIdx
    syntheticB2MatZ syntheticB2AdjZ (by decide : (8 : ℤ) ≠ 0) syntheticB2_paperCols (by decide)
/-- **Exact rank $\mathrm{rank}(\mathbf{C}_2) = 3$ for $\mathbf{B}_2(t)$** under the full
Lie-bracket recursion at $(\mathbf{x}, t) = ([0, 1, 2, 1]^\top, 1)$. -/
theorem rank_lieControllabilityMatrix_syntheticB2 :
    (lieControllabilityMatrix syntheticA syntheticB2 3 syntheticSampleX 1).rank = 3 := by
  have hne : syntheticB2Covector syntheticSampleX ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [syntheticB2Covector, syntheticSampleX] at h0
    norm_num at h0
  refine le_antisymm (rank_lieControllabilityMatrix_syntheticB2_le_three_of_ne hne 1) ?_
  exact le_rank_of_int_submatrix_mul _ syntheticB2RowsIdx syntheticB2ColsIdx
    syntheticB2MatZ syntheticB2AdjZ (by decide : (8 : ℤ) ≠ 0) syntheticB2_lieCols (by decide)
private lemma hasDerivAt_syntheticB2_coord {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t) t) (i : Fin 4) :
    HasDerivAt (fun s ↦ x s i)
      ((t • ![2 * x t 3 * (x t 1 + x t 2), 2 * x t 3 * (x t 0 + x t 2), 2 * x t 3 * (x t 0 + x t 1),
              2 * (x t 0 * x t 1 + x t 0 * x t 2 + x t 1 * x t 2)] : Fin 4 → ℝ) i +
        t * u t 0) t := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  change HasDerivAt (fun s ↦ x s i)
    (temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t i) t at hp
  have hval : temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t i =
      (t • ![2 * x t 3 * (x t 1 + x t 2), 2 * x t 3 * (x t 0 + x t 2), 2 * x t 3 * (x t 0 + x t 1),
             2 * (x t 0 * x t 1 + x t 0 * x t 2 + x t 1 * x t 2)] : Fin 4 → ℝ) i + t * u t 0 := by
    rw [temporalControlRHS_def, temporalHypergraphDrift_syntheticA, Pi.add_apply]
    fin_cases i <;> simp [syntheticB2, syntheticB2₀, Matrix.mulVec, dotProduct]
  rwa [hval] at hp
/-- Along any controlled trajectory of `(syntheticA, syntheticB2, 3)`, the state difference
$d_{01}(t) = x_0(t) - x_1(t)$ satisfies $\dot{d}_{01}(t) = -2 t x_3(t) d_{01}(t)$, independent of
the control input $u(t)$. -/
theorem hasDerivAt_syntheticB2_diff01 {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ x s 0 - x s 1) (-2 * t * x t 3 * (x t 0 - x t 1)) t := by
  convert (hasDerivAt_syntheticB2_coord hx 0).sub (hasDerivAt_syntheticB2_coord hx 1) using 1
  simp; ring
/-- Along any controlled trajectory of `(syntheticA, syntheticB2, 3)`, the state difference
$d_{12}(t) = x_1(t) - x_2(t)$ satisfies $\dot{d}_{12}(t) = -2 t x_3(t) d_{12}(t)$, independent of
the control input $u(t)$. -/
theorem hasDerivAt_syntheticB2_diff12 {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ x s 1 - x s 2) (-2 * t * x t 3 * (x t 1 - x t 2)) t := by
  convert (hasDerivAt_syntheticB2_coord hx 1).sub (hasDerivAt_syntheticB2_coord hx 2) using 1
  simp; ring
/-- Along any controlled trajectory of `(syntheticA, syntheticB2, 3)` starting at `x₀`, the linear
projection `syntheticB2Covector x₀ ⬝ᵥ x(t)` evolves according to
$\frac{d}{dt}(\mathbf{w}(\mathbf{x}_0) \cdot \mathbf{x}(t)) =
-2 t x_3(t) (\mathbf{w}(\mathbf{x}_0) \cdot \mathbf{x}(t))$. -/
theorem syntheticB2_trajectory_cross_diff_deriv (x₀ : Fin 4 → ℝ)
    {x : ℝ → (Fin 4 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS syntheticA syntheticB2 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ syntheticB2Covector x₀ ⬝ᵥ x s)
      (-2 * t * x t 3 * (syntheticB2Covector x₀ ⬝ᵥ x t)) t := by
  have hfun : (fun s ↦ syntheticB2Covector x₀ ⬝ᵥ x s) =
      fun s ↦ (x₀ 1 - x₀ 2) * (x s 0 - x s 1) + (x₀ 1 - x₀ 0) * (x s 1 - x s 2) := by
    funext s; simp [syntheticB2Covector, dotProduct, Fin.sum_univ_four]; ring
  rw [hfun]
  have hd01 := (hasDerivAt_syntheticB2_diff01 hx).const_mul (x₀ 1 - x₀ 2)
  have hd12 := (hasDerivAt_syntheticB2_diff12 hx).const_mul (x₀ 1 - x₀ 0)
  convert hd01.add hd12 using 1; simp [syntheticB2Covector, dotProduct, Fin.sum_univ_four]; ring
/-- Along any piecewise-smooth controlled trajectory of `(syntheticA, syntheticB2, 3)` starting at
`x t₀ = x₀`, the linear projection `syntheticB2Covector x₀ ⬝ᵥ x t₁` vanishes identically. -/
theorem syntheticB2_cross_diff_eq_zero {x₀ : Fin 4 → ℝ} {u : ℝ → (Fin 1 → ℝ)}
    {x : ℝ → (Fin 4 → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn syntheticA syntheticB2 3 u x t₀ t₁) (hx₀ : x t₀ = x₀) :
    syntheticB2Covector x₀ ⬝ᵥ x t₁ = 0 := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  have hh : ContinuousOn (fun s ↦ syntheticB2Covector x₀ ⬝ᵥ x s) (Set.Icc t₀ t₁) := by
    have hfun : (fun s ↦ syntheticB2Covector x₀ ⬝ᵥ x s) =
        fun s ↦ (x₀ 1 - x₀ 2) * (x s 0 - x s 1) + (x₀ 1 - x₀ 0) * (x s 1 - x s 2) := by
      funext s; simp [syntheticB2Covector, dotProduct, Fin.sum_univ_four]; ring
    rw [hfun]
    exact (continuousOn_const.mul (((continuous_apply 0).comp_continuousOn hcont).sub
      ((continuous_apply 1).comp_continuousOn hcont))).add
      (continuousOn_const.mul (((continuous_apply 1).comp_continuousOn hcont).sub
        ((continuous_apply 2).comp_continuousOn hcont)))
  have hc : ContinuousOn (fun s ↦ -2 * s * x s 3) (Set.Icc t₀ t₁) :=
    (continuousOn_const.mul continuousOn_id).mul ((continuous_apply 3).comp_continuousOn hcont)
  have ha : syntheticB2Covector x₀ ⬝ᵥ x t₀ = 0 := by
    rw [hx₀]; simp [syntheticB2Covector, dotProduct, Fin.sum_univ_four]; ring
  exact eq_zero_of_hasDerivAt_mul_self_off_finset S (fun s ↦ syntheticB2Covector x₀ ⬝ᵥ x s)
    (fun s ↦ -2 * s * x s 3) ht hh hc ha fun t htS ↦
    syntheticB2_trajectory_cross_diff_deriv x₀ (hderiv t htS)
/-- Along any piecewise-smooth controlled trajectory of `(syntheticA, syntheticB2, 3)` starting at
`x t₀ = x₀` with `x₀ 0 = x₀ 1`, the coordinate equality `x t₁ 0 = x t₁ 1` is preserved. -/
theorem syntheticB2_diff01_eq_zero_of_zero {x₀ : Fin 4 → ℝ} {u : ℝ → (Fin 1 → ℝ)}
    {x : ℝ → (Fin 4 → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn syntheticA syntheticB2 3 u x t₀ t₁) (hx₀ : x t₀ = x₀)
    (h01 : x₀ 0 = x₀ 1) : x t₁ 0 = x t₁ 1 := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  have hh : ContinuousOn (fun s ↦ x s 0 - x s 1) (Set.Icc t₀ t₁) :=
    ((continuous_apply 0).comp_continuousOn hcont).sub
      ((continuous_apply 1).comp_continuousOn hcont)
  have hc : ContinuousOn (fun s ↦ -2 * s * x s 3) (Set.Icc t₀ t₁) :=
    (continuousOn_const.mul continuousOn_id).mul ((continuous_apply 3).comp_continuousOn hcont)
  have ha : x t₀ 0 - x t₀ 1 = 0 := by rw [hx₀, h01, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_mul_self_off_finset S (fun s ↦ x s 0 - x s 1)
    (fun s ↦ -2 * s * x s 3) ht hh hc ha fun t htS ↦
    hasDerivAt_syntheticB2_diff01 (hderiv t htS))
/-- **Disproof of Section V.A `B₂` local weak controllability remark (`manuscript.tex`, line 455)**:
`(syntheticA, syntheticB2, 3)` is not locally weakly controllable at any initial state `x₀ ∈ ℝ⁴`
and any initial time `t₀ ∈ ℝ`. -/
theorem not_isLocallyWeaklyControllableAt_syntheticB2 (x₀ : Fin 4 → ℝ) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt syntheticA syntheticB2 3 x₀ t₀ := by
  rintro ⟨U, hU, hreach⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  by_cases hw : syntheticB2Covector x₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    let x₁ : Fin 4 → ℝ := Function.update x₀ i₀ (x₀ i₀ + ε)
    have hdist : dist x₁ x₀ < δ := by
      rw [dist_pi_lt_iff hδ]; intro i; by_cases hi : i = i₀
      · subst hi
        simp only [x₁, Function.update_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos hε, ε, half_lt_self hδ]
      · simp [x₁, Function.update_of_ne hi, hδ]
    obtain ⟨t₁, _, u, x, _, htraj, hx₀, hx₁⟩ := hreach x₁ (hball hdist)
    have horth := syntheticB2_cross_diff_eq_zero htraj hx₀
    rw [hx₁] at horth
    have hw0 : syntheticB2Covector x₀ ⬝ᵥ x₀ = 0 := by
      simp [syntheticB2Covector, dotProduct, Fin.sum_univ_four]; ring
    have hdiff : syntheticB2Covector x₀ ⬝ᵥ x₁ - syntheticB2Covector x₀ ⬝ᵥ x₀ =
        syntheticB2Covector x₀ i₀ * ε := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp only [x₁, Function.update_self]; ring
      · intro j _ hj; simp [x₁, Function.update_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [horth, hw0, sub_self] at hdiff
    exact mul_ne_zero hi₀ hε.ne' hdiff.symm
  · push Not at hw
    have h01 : x₀ 0 = x₀ 1 := by
      have h2 : x₀ 0 - x₀ 1 = 0 := by simpa [syntheticB2Covector] using congrFun hw 2
      exact sub_eq_zero.mp h2
    let x₁ : Fin 4 → ℝ := Function.update x₀ 0 (x₀ 0 + ε)
    have hdist : dist x₁ x₀ < δ := by
      rw [dist_pi_lt_iff hδ]; intro i; by_cases hi : i = 0
      · subst hi
        simp only [x₁, Function.update_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos hε, ε, half_lt_self hδ]
      · simp [x₁, Function.update_of_ne hi, hδ]
    obtain ⟨t₁, _, u, x, _, htraj, hx₀, hx₁⟩ := hreach x₁ (hball hdist)
    have heq := syntheticB2_diff01_eq_zero_of_zero htraj hx₀ h01
    rw [hx₁] at heq
    simp [x₁, h01, hε.ne'] at heq
/-- `(syntheticA, syntheticB2, 3)` is not weakly controllable. -/
theorem not_isWeaklyControllable_syntheticB2 :
    ¬ IsWeaklyControllable syntheticA syntheticB2 3 :=
  fun h ↦ not_isLocallyWeaklyControllableAt_syntheticB2 syntheticSampleX 1
    (h syntheticSampleX 1 zero_lt_one)

end Papers.arxiv_2408_12085

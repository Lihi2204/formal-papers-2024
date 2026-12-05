module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2403_05291.BranchLogAndGap
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Matrix-Valued Forms and Local Primitives $B_\theta$

Formalization of Eqs. (1)–(2) and Eqs. (5)–(7) from Shiozaki (2024):
- Matrix-valued differential forms `MatrixForm`, matrix wedge product `matWedge`, and trace form
  `trForm` with graded trace cyclicity and graded Leibniz rules;
- The Maurer–Cartan 1-form $A = g^{-1}\mathrm{d}g$ (`maurerCartanForm`) and closedness of the
  winding 3-form $H = \frac{1}{12\pi}\mathrm{Tr}[(g^{-1}\mathrm{d}g)^3]$ (`windingThreeForm`,
  Eqs. (1)–(2));
- Local primitive 2-forms $B_\theta = Q + R_\theta$ (`twoFormQ`, `twoFormR`, `twoFormB`) on
  $\theta$-gapped patches satisfying $\mathrm{d}B_\theta = H$
  (`mextDeriv_twoFormB_eq_windingThreeForm`, Eqs. (5)–(7)).

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped Bundle Manifold ContDiff Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Matrix-Valued Differential Forms, Wedge Product, and Trace -/

/-- A rough degree-$k$ differential form with values in $N \times N$ complex matrices. -/
abbrev MatrixForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (N k : ℕ) : Type _ :=
  TauCeti.RoughForm I M (Matrix (Fin N) (Fin N) ℂ) k

/-- Continuous $\mathbb{R}$-bilinear matrix multiplication on $N \times N$ complex matrices. -/
noncomputable def matMulBL (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `matMulBL`. -/
theorem matMulBL_def (N : ℕ) :
    matMulBL N = ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Evaluation of `matMulBL`. -/
@[simp] theorem matMulBL_apply (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    matMulBL N A B = A * B := by rfl

/-- Continuous $\mathbb{R}$-linear matrix trace on $N \times N$ complex matrices. -/
noncomputable def matTraceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ where
  toLinearMap := Matrix.traceLinearMap (Fin N) ℝ ℂ
  cont := (Matrix.traceLinearMap (Fin N) ℝ ℂ).continuous_of_finiteDimensional

/-- Definitional unfolding of `matTraceCLM`. -/
theorem matTraceCLM_def (N : ℕ) :
    (matTraceCLM N : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ) =
      Matrix.traceLinearMap (Fin N) ℝ ℂ := by rfl

/-- Evaluation of `matTraceCLM`. -/
@[simp] theorem matTraceCLM_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matTraceCLM N A = Matrix.trace A := by rfl

section FormsOnManifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
private abbrev UGrp (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- Wedge product of matrix-valued differential forms induced by matrix multiplication. -/
noncomputable def matWedge {N k l : ℕ} (α : MatrixForm I M N k) (β : MatrixForm I M N l) :
    MatrixForm I M N (k + l) :=
  TauCeti.RoughForm.wedgeWith (matMulBL N) α β

/-- Definitional unfolding of `matWedge`. -/
theorem matWedge_def {N k l : ℕ} (α : MatrixForm I M N k) (β : MatrixForm I M N l) :
    matWedge α β = TauCeti.RoughForm.wedgeWith (matMulBL N) α β := by rfl

/-- Trace of a matrix-valued differential form, yielding a complex-valued differential form. -/
noncomputable def trForm {N k : ℕ} (φ : MatrixForm I M N k) : TauCeti.RoughForm I M ℂ k :=
  TauCeti.RoughForm.mapCoeff (matTraceCLM N) φ

/-- Definitional unfolding of `trForm`. -/
theorem trForm_def {N k : ℕ} (φ : MatrixForm I M N k) :
    trForm φ = TauCeti.RoughForm.mapCoeff (matTraceCLM N) φ := by rfl

private lemma sum_perm_fin_three {R : Type*} [AddCommGroup R]
    (f : Fin 3 → Fin 3 → Fin 3 → R) :
    (∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • f (σ 0) (σ 1) (σ 2)) =
      f 0 1 2 - f 1 0 2 - f 0 2 1 - f 2 1 0 + f 1 2 0 + f 2 0 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, finRotate 3, (finRotate 3)⁻¹} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Equiv.Perm.fin_three_cases σ
  rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hsrot : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have hsrot' : Equiv.Perm.sign ((finRotate 3)⁻¹) = 1 := by decide
  simp only [Equiv.Perm.sign_one, hs01, hs12, hs02, hsrot, hsrot', one_smul,
    Equiv.Perm.coe_one, id_eq]
  have hvals :
      Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2 ∧ Equiv.swap (1 : Fin 3) 2 0 = 0 ∧
      Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 ∧ finRotate 3 0 = 1 ∧
      finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 ∧ (finRotate 3)⁻¹ 0 = 2 ∧
      (finRotate 3)⁻¹ 1 = 0 ∧ (finRotate 3)⁻¹ 2 = 1 := by decide
  have hneg1 : ∀ a : R, (-1 : ℤˣ) • a = -a := fun a ↦ by simp [Units.smul_def]
  simp only [hvals, hneg1]; abel

/-- General permutation-sum formula for `matWedge`. -/
theorem matWedge_apply {N k l : ℕ} (α : MatrixForm I M N k) (β : MatrixForm I M N l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    matWedge α β x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          (α x (fun i ↦ v (σ (Fin.castAdd l i))) * β x (fun j ↦ v (σ (Fin.natAdd k j)))) := by
  rw [matWedge_def, TauCeti.RoughForm.wedgeWith_apply]; rfl

/-- Wedging a matrix form with a matrix 0-form on the right multiplies pointwise on the right. -/
@[simp] theorem matWedge_apply_zero_right {N k : ℕ} (α : MatrixForm I M N k)
    (β : MatrixForm I M N 0) (x : M) (v : Fin k → TangentSpace I x) :
    matWedge α β x v = α x v * β x 0 := by
  rw [matWedge_def, TauCeti.RoughForm.wedgeWith_apply_zero_right]; rfl

/-- Wedging a matrix 0-form with a matrix $l$-form on the left multiplies pointwise on the left. -/
@[simp] theorem matWedge_apply_zero_left {N l : ℕ} (α : MatrixForm I M N 0)
    (β : MatrixForm I M N l) (x : M) (v : Fin (0 + l) → TangentSpace I x) :
    matWedge α β x v = α x 0 * β x (fun i ↦ v (Fin.cast (zero_add l).symm i)) := by
  rw [matWedge_def, TauCeti.RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]; rfl

/-- Evaluation of the wedge of two matrix-valued 1-forms. -/
@[simp] theorem matWedge_apply_one_one {N : ℕ} (α β : MatrixForm I M N 1)
    (x : M) (v w : TangentSpace I x) :
    matWedge α β x ![v, w] = α x ![v] * β x ![w] - α x ![w] * β x ![v] := by
  rw [matWedge_def, TauCeti.RoughForm.wedgeWith_apply_one_one]; rfl

/-- Evaluation of the wedge of a matrix 2-form and a matrix 1-form. -/
theorem matWedge_apply_two_one {N : ℕ} (α : MatrixForm I M N 2) (β : MatrixForm I M N 1)
    (x : M) (v₀ v₁ v₂ : TangentSpace I x) :
    matWedge α β x ![v₀, v₁, v₂] =
      α x ![v₀, v₁] * β x ![v₂] - α x ![v₀, v₂] * β x ![v₁] +
        α x ![v₁, v₂] * β x ![v₀] := by
  have hswap (a b : TangentSpace I x) : α x ![b, a] = -α x ![a, b] := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      (α x).map_swap ![a, b] (i := 0) (j := 1) Fin.zero_ne_one
  rw [matWedge_apply]
  have hf (σ : Equiv.Perm (Fin 3)) :
      (fun i : Fin 2 ↦ ![v₀, v₁, v₂] (σ (Fin.castAdd 1 i))) =
        ![![v₀, v₁, v₂] (σ 0), ![v₀, v₁, v₂] (σ 1)] := funext fun i ↦ by fin_cases i <;> rfl
  have hg (σ : Equiv.Perm (Fin 3)) :
      (fun j : Fin 1 ↦ ![v₀, v₁, v₂] (σ (Fin.natAdd 2 j))) = ![![v₀, v₁, v₂] (σ 2)] :=
    funext fun j ↦ by fin_cases j; rfl
  simp only [hf, hg]
  rw [sum_perm_fin_three (fun a b c ↦ α x ![![v₀, v₁, v₂] a, ![v₀, v₁, v₂] b] *
    β x ![![v₀, v₁, v₂] c])]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [hswap v₀ v₁, hswap v₀ v₂, hswap v₁ v₂]
  have hfac : ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  have hlin : α x ![v₀, v₁] * β x ![v₂] - (-(α x ![v₀, v₁])) * β x ![v₂] -
      α x ![v₀, v₂] * β x ![v₁] - (-(α x ![v₁, v₂])) * β x ![v₀] +
      α x ![v₁, v₂] * β x ![v₀] + (-(α x ![v₀, v₂])) * β x ![v₁] =
      (2 : ℝ) • (α x ![v₀, v₁] * β x ![v₂] - α x ![v₀, v₂] * β x ![v₁] +
        α x ![v₁, v₂] * β x ![v₀]) := by simp only [neg_mul, two_smul]; abel
  rw [hfac, hlin, smul_smul]; norm_num

/-- Evaluation of the wedge of a matrix 1-form and a matrix 2-form. -/
theorem matWedge_apply_one_two {N : ℕ} (α : MatrixForm I M N 1) (β : MatrixForm I M N 2)
    (x : M) (v₀ v₁ v₂ : TangentSpace I x) :
    matWedge α β x ![v₀, v₁, v₂] =
      α x ![v₀] * β x ![v₁, v₂] - α x ![v₁] * β x ![v₀, v₂] +
        α x ![v₂] * β x ![v₀, v₁] := by
  have hswap (a b : TangentSpace I x) : β x ![b, a] = -β x ![a, b] := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      (β x).map_swap ![a, b] (i := 0) (j := 1) Fin.zero_ne_one
  rw [matWedge_apply]
  have hf (σ : Equiv.Perm (Fin 3)) :
      (fun i : Fin 1 ↦ ![v₀, v₁, v₂] (σ (Fin.castAdd 2 i))) = ![![v₀, v₁, v₂] (σ 0)] :=
    funext fun i ↦ by fin_cases i; rfl
  have hg (σ : Equiv.Perm (Fin 3)) :
      (fun j : Fin 2 ↦ ![v₀, v₁, v₂] (σ (Fin.natAdd 1 j))) =
        ![![v₀, v₁, v₂] (σ 1), ![v₀, v₁, v₂] (σ 2)] := funext fun j ↦ by fin_cases j <;> rfl
  simp only [hf, hg]
  rw [sum_perm_fin_three (fun a b c ↦ α x ![![v₀, v₁, v₂] a] *
    β x ![![v₀, v₁, v₂] b, ![v₀, v₁, v₂] c])]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [hswap v₀ v₁, hswap v₀ v₂, hswap v₁ v₂]
  have hfac : ((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  have hlin : α x ![v₀] * β x ![v₁, v₂] - α x ![v₁] * β x ![v₀, v₂] -
      α x ![v₀] * (-(β x ![v₁, v₂])) - α x ![v₂] * (-(β x ![v₀, v₁])) +
      α x ![v₁] * (-(β x ![v₀, v₂])) + α x ![v₂] * β x ![v₀, v₁] =
      (2 : ℝ) • (α x ![v₀] * β x ![v₁, v₂] - α x ![v₁] * β x ![v₀, v₂] +
        α x ![v₂] * β x ![v₀, v₁]) := by simp only [mul_neg, two_smul]; abel
  rw [hfac, hlin, smul_smul]; norm_num

@[simp] theorem matWedge_add_left {N k l : ℕ} (α α' : MatrixForm I M N k)
    (β : MatrixForm I M N l) : matWedge (α + α') β = matWedge α β + matWedge α' β :=
  TauCeti.RoughForm.wedgeWith_add_left (matMulBL N) α α' β

@[simp] theorem matWedge_add_right {N k l : ℕ} (α : MatrixForm I M N k)
    (β β' : MatrixForm I M N l) : matWedge α (β + β') = matWedge α β + matWedge α β' :=
  TauCeti.RoughForm.wedgeWith_add_right (matMulBL N) α β β'

@[simp] theorem matWedge_smul_left {N k l : ℕ} (c : ℝ) (α : MatrixForm I M N k)
    (β : MatrixForm I M N l) : matWedge (c • α) β = c • matWedge α β :=
  TauCeti.RoughForm.wedgeWith_smul_left (matMulBL N) c α β

@[simp] theorem matWedge_smul_right {N k l : ℕ} (c : ℝ) (α : MatrixForm I M N k)
    (β : MatrixForm I M N l) : matWedge α (c • β) = c • matWedge α β :=
  TauCeti.RoughForm.wedgeWith_smul_right (matMulBL N) c α β

@[simp] theorem matWedge_neg_left {N k l : ℕ} (α : MatrixForm I M N k)
    (β : MatrixForm I M N l) : matWedge (-α) β = -matWedge α β := by
  rw [← neg_one_smul ℝ α, matWedge_smul_left, neg_one_smul]

@[simp] theorem matWedge_neg_right {N k l : ℕ} (α : MatrixForm I M N k)
    (β : MatrixForm I M N l) : matWedge α (-β) = -matWedge α β := by
  rw [← neg_one_smul ℝ β, matWedge_smul_right, neg_one_smul]

@[simp] theorem matWedge_zero_left {N k l : ℕ} (β : MatrixForm I M N l) :
    matWedge (0 : MatrixForm I M N k) β = 0 :=
  TauCeti.RoughForm.wedgeWith_zero_left (matMulBL N) β

@[simp] theorem matWedge_zero_right {N k l : ℕ} (α : MatrixForm I M N k) :
    matWedge α (0 : MatrixForm I M N l) = 0 :=
  TauCeti.RoughForm.wedgeWith_zero_right (matMulBL N) α

/-- Associativity of `matWedge`. -/
theorem matWedge_assoc {N k l m : ℕ} (α : MatrixForm I M N k) (β : MatrixForm I M N l)
    (γ : MatrixForm I M N m) (x : M) (v : Fin (k + l + m) → TangentSpace I x) :
    matWedge (matWedge α β) γ x v =
      matWedge α (matWedge β γ) x (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  TauCeti.RoughForm.wedgeWith_assoc (matMulBL N) (matMulBL N) (matMulBL N) (matMulBL N)
    (fun a b c ↦ mul_assoc a b c) α β γ x v

/-- Evaluation of `trForm`. -/
@[simp] theorem trForm_apply {N k : ℕ} (φ : MatrixForm I M N k) (x : M)
    (v : Fin k → TangentSpace I x) : trForm φ x v = Matrix.trace (φ x v) :=
  TauCeti.RoughForm.mapCoeff_apply (matTraceCLM N) φ x v

@[simp] theorem trForm_zero {N k : ℕ} : trForm (0 : MatrixForm I M N k) = 0 :=
  TauCeti.RoughForm.mapCoeff_zero (matTraceCLM N)

@[simp] theorem trForm_add {N k : ℕ} (α β : MatrixForm I M N k) :
    trForm (α + β) = trForm α + trForm β :=
  TauCeti.RoughForm.mapCoeff_add (matTraceCLM N) α β

@[simp] theorem trForm_neg {N k : ℕ} (α : MatrixForm I M N k) :
    trForm (-α) = -trForm α := by ext x v; simp

@[simp] theorem trForm_sub {N k : ℕ} (α β : MatrixForm I M N k) :
    trForm (α - β) = trForm α - trForm β := by ext x v; simp

@[simp] theorem trForm_smul {N k : ℕ} (c : ℂ) (α : MatrixForm I M N k) :
    trForm (c • α) = c • trForm α := by ext x v; simp

/-- Graded trace cyclicity:
$\mathrm{Tr}(\alpha \wedge \beta) = (-1)^{kl} \mathrm{Tr}(\beta \wedge \alpha)$. -/
theorem trForm_matWedge_comm {N k l : ℕ} (α : MatrixForm I M N k) (β : MatrixForm I M N l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    trForm (matWedge α β) x v =
      (-1 : ℝ) ^ (k * l) • trForm (matWedge β α) x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  let μ : Mat N →L[ℝ] Mat N →L[ℝ] ℂ :=
    (ContinuousLinearMap.postcomp (Mat N) (matTraceCLM N)).comp (matMulBL N)
  rw [trForm_def, matWedge_def, TauCeti.RoughForm.mapCoeff_wedgeWith_eq_postcomp,
    trForm_def, matWedge_def, TauCeti.RoughForm.mapCoeff_wedgeWith_eq_postcomp]
  exact TauCeti.RoughForm.wedgeWith_comm μ (fun A B ↦ Matrix.trace_mul_comm A B) α β x v

/-- Graded trace antisymmetry for matrix 1-forms:
$\mathrm{Tr}(\alpha \wedge \beta) = -\mathrm{Tr}(\beta \wedge \alpha)$. -/
theorem trForm_matWedge_one_one_comm {N : ℕ} (α β : MatrixForm I M N 1) :
    trForm (matWedge α β) = -trForm (matWedge β α) := by
  ext x v
  have hv : (v ∘ Fin.cast (Nat.add_comm 1 1) : Fin 2 → TangentSpace I x) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  simpa [hv] using trForm_matWedge_comm α β x v

/-- Trace of the square of a matrix 1-form vanishes: $\mathrm{Tr}(\alpha \wedge \alpha) = 0$. -/
@[simp] theorem trForm_matWedge_self_one {N : ℕ} (α : MatrixForm I M N 1) :
    trForm (matWedge α α) = 0 := by
  ext x v
  have hv := DFunLike.congr_fun (congrFun (trForm_matWedge_one_one_comm α α) x) v
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at hv
  exact CharZero.eq_neg_self_iff.mp hv

/-- Trace of the fourth power of a matrix 1-form vanishes: $\mathrm{Tr}(\alpha^4) = 0$. -/
@[simp] theorem trForm_matWedge_four_self_one {N : ℕ} (α : MatrixForm I M N 1) :
    trForm (matWedge (matWedge α α) (matWedge α α)) = 0 := by
  ext x v
  let w₁ := v ∘ Fin.cast (Nat.add_assoc 1 1 2).symm
  let w₂ := w₁ ∘ Fin.cast (Nat.add_comm 3 1)
  have h1 : trForm (matWedge (matWedge α α) (matWedge α α)) x v =
      trForm (matWedge α (matWedge α (matWedge α α))) x w₁ := by
    simp only [trForm_apply]; exact congrArg Matrix.trace (matWedge_assoc α α (matWedge α α) x v)
  have h2 : trForm (matWedge (matWedge α (matWedge α α)) α) x w₂ =
      trForm (matWedge (matWedge (matWedge α α) α) α) x w₂ := by
    simp only [trForm_apply]; congr 3; funext y; ext u
    have hu : (u ∘ Fin.cast (Nat.add_assoc 1 1 1) : Fin (1 + 1 + 1) → TangentSpace I y) ∘
        Fin.cast (Nat.add_assoc 1 1 1).symm = u := by ext i; simp
    have h3 := (matWedge_assoc α α α y (u ∘ Fin.cast (Nat.add_assoc 1 1 1))).symm
    rw [hu] at h3; exact congrFun (congrFun h3 _) _
  have hw : (w₂ ∘ Fin.cast (Nat.add_assoc 2 1 1).symm : Fin 4 → TangentSpace I x) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h3 : trForm (matWedge (matWedge (matWedge α α) α) α) x w₂ =
      trForm (matWedge (matWedge α α) (matWedge α α)) x v := by
    rw [← hw]; simp only [trForm_apply]
    exact congrArg Matrix.trace (matWedge_assoc (matWedge α α) α α x w₂)
  have hpow : (-1 : ℝ) ^ (1 * (1 + 2)) = -1 := by norm_num
  have hneg : trForm (matWedge (matWedge α α) (matWedge α α)) x v =
      -trForm (matWedge (matWedge α α) (matWedge α α)) x v := by
    calc trForm (matWedge (matWedge α α) (matWedge α α)) x v
        = trForm (matWedge α (matWedge α (matWedge α α))) x w₁ := h1
      _ = (-1 : ℝ) ^ (1 * (1 + 2)) •
            trForm (matWedge (matWedge α (matWedge α α)) α) x w₂ :=
          trForm_matWedge_comm α (matWedge α (matWedge α α)) x w₁
      _ = -trForm (matWedge (matWedge α α) (matWedge α α)) x v := by
          rw [h2, h3, hpow, neg_one_smul]
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma isSmoothForm_matWedge [IsManifold I 1 M] {N k l : ℕ} {n : WithTop ℕ∞}
    {α : MatrixForm I M N k} {β : MatrixForm I M N l}
    (hα : TauCeti.IsSmoothForm I n α) (hβ : TauCeti.IsSmoothForm I n β) :
    TauCeti.IsSmoothForm I n (matWedge α β) := by
  rw [matWedge_def]; exact hα.wedgeWith (matMulBL N) hβ

/-- Pointwise graded Leibniz rule for `TauCeti.mextDeriv` on `matWedge` at $x$. -/
theorem mextDeriv_matWedge_at [IsManifold I 1 M] {N k l : ℕ}
    {α : MatrixForm I M N k} {β : MatrixForm I M N l} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (α y)) x)
    (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (β y)) x)
    (v : Fin (k + l + 1) → TangentSpace I x) :
    TauCeti.mextDeriv (matWedge α β) x v =
      matWedge (TauCeti.mextDeriv α) β x
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • matWedge α (TauCeti.mextDeriv β) x
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  rw [matWedge_def, TauCeti.mextDeriv_wedgeWith (matMulBL N) hα hβ v,
    ← matWedge_def, ← matWedge_def]

/-- Graded Leibniz rule for `TauCeti.mextDeriv` on `matWedge`. -/
theorem mextDeriv_matWedge [IsManifold I 1 M] {N k l : ℕ}
    {α : MatrixForm I M N k} {β : MatrixForm I M N l}
    (hα : TauCeti.IsSmoothForm I 1 α) (hβ : TauCeti.IsSmoothForm I 1 β)
    (x : M) (v : Fin (k + l + 1) → TangentSpace I x) :
    TauCeti.mextDeriv (matWedge α β) x v =
      matWedge (TauCeti.mextDeriv α) β x
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • matWedge α (TauCeti.mextDeriv β) x
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  mextDeriv_matWedge_at ((hα.contMDiff x).mdifferentiableAt one_ne_zero)
    ((hβ.contMDiff x).mdifferentiableAt one_ne_zero) v

/-- Exterior differentiation commutes with `trForm` on $C^1$ matrix forms. -/
theorem mextDeriv_trForm [IsManifold I 1 M] {N k : ℕ}
    {φ : MatrixForm I M N k} (hφ : TauCeti.IsSmoothForm I 1 φ) :
    TauCeti.mextDeriv (trForm φ) = trForm (TauCeti.mextDeriv φ) :=
  TauCeti.mextDeriv_mapCoeff (matTraceCLM N) hφ

/-! ### 2. Maurer–Cartan 1-Form and Winding 3-Form $H$ (Eqs. (1)–(2)) -/

/-- The left-invariant Maurer–Cartan 1-form $A = g^{-1}\,\mathrm{d}g$ of a matrix-valued map
$g : M \to M_N(\mathbb{C})$. -/
noncomputable def maurerCartanForm (I : ModelWithCorners ℝ E H) {N : ℕ}
    (g : M → Matrix (Fin N) (Fin N) ℂ) : MatrixForm I M N 1 :=
  fun x ↦ (matMulBL N (g x)⁻¹).compContinuousAlternatingMap
    (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g) x)

/-- Definitional unfolding of `maurerCartanForm`. -/
theorem maurerCartanForm_def {N : ℕ} (g : M → Matrix (Fin N) (Fin N) ℂ) :
    maurerCartanForm I g = fun x ↦ (matMulBL N (g x)⁻¹).compContinuousAlternatingMap
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g) x) := by rfl

/-- Evaluation of `maurerCartanForm` on a 1-tuple of tangent vectors. -/
@[simp] theorem maurerCartanForm_apply {N : ℕ} (g : M → Matrix (Fin N) (Fin N) ℂ)
    (x : M) (v : Fin 1 → TangentSpace I x) :
    maurerCartanForm I g x v =
      (g x)⁻¹ * TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g) x v := by rfl

/-- Evaluation of `maurerCartanForm` on a single tangent vector $v$:
$(g^{-1}\mathrm{d}g)_x(v) = g(x)^{-1}\,\mathrm{d}g_x(v)$. -/
theorem maurerCartanForm_apply_single {N : ℕ} (g : M → Matrix (Fin N) (Fin N) ℂ)
    (x : M) (v : TangentSpace I x) :
    maurerCartanForm I g x ![v] = (g x)⁻¹ * mvfderiv I g x v := by
  rw [maurerCartanForm_apply, TauCeti.mextDeriv_ofFunction_apply, mvfderiv_apply_eq_mfderiv_apply]

/-- The winding 3-form $H = \frac{1}{12\pi}\mathrm{Tr}[(g^{-1}\mathrm{d}g)^3]$ (Eq. (2)). -/
noncomputable def windingThreeForm (I : ModelWithCorners ℝ E H) {N : ℕ}
    (g : M → Matrix (Fin N) (Fin N) ℂ) : TauCeti.RoughForm I M ℂ 3 :=
  (1 / (12 * Real.pi) : ℝ) •
    trForm (matWedge (matWedge (maurerCartanForm I g) (maurerCartanForm I g))
      (maurerCartanForm I g))

/-- Definitional unfolding of `windingThreeForm`. -/
theorem windingThreeForm_def {N : ℕ} (g : M → Matrix (Fin N) (Fin N) ℂ) :
    windingThreeForm I g = (1 / (12 * Real.pi) : ℝ) •
      trForm (matWedge (matWedge (maurerCartanForm I g) (maurerCartanForm I g))
        (maurerCartanForm I g)) := by rfl

/-- Pointwise evaluation of `windingThreeForm`. -/
@[simp] theorem windingThreeForm_apply {N : ℕ} (g : M → Matrix (Fin N) (Fin N) ℂ)
    (x : M) (v : Fin 3 → TangentSpace I x) :
    windingThreeForm I g x v =
      (1 / (12 * Real.pi) : ℝ) •
        Matrix.trace (matWedge (matWedge (maurerCartanForm I g) (maurerCartanForm I g))
          (maurerCartanForm I g) x v) := by
  rw [windingThreeForm_def, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, trForm_apply]

private lemma ringInverse_eq_matrix_inv {N : ℕ} (A : Mat N) : Ring.inverse A = A⁻¹ := by
  by_cases hA : IsUnit A
  · rw [Ring.inverse_of_isUnit hA]
    exact (Matrix.inv_eq_right_inv (by simpa [IsUnit.unit_spec] using hA.unit.mul_inv)).symm
  · rw [Ring.inverse_non_unit A hA]
    have hdet : A.det = 0 := by
      by_contra h0; exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h0))
    simp [Matrix.inv_def, hdet]

private noncomputable def matLeftMul {N k : ℕ} (f : M → Mat N)
    (η : MatrixForm I M N k) : MatrixForm I M N k :=
  fun x ↦ (matMulBL N (f x)).compContinuousAlternatingMap (η x)

private lemma mextDeriv_apply_of_degree_eq {N a b : ℕ} (h : a = b)
    {φ : MatrixForm I M N a} {ψ : MatrixForm I M N b}
    (hφψ : ∀ y u, φ y (u ∘ Fin.cast h) = ψ y u) {x : M} (v : Fin (a + 1) → TangentSpace I x) :
    TauCeti.mextDeriv φ x v = TauCeti.mextDeriv ψ x (v ∘ Fin.cast (congrArg (· + 1) h).symm) := by
  subst h
  have hφψ' : φ = ψ := funext fun y ↦ ContinuousAlternatingMap.ext fun u ↦ by simpa using hφψ y u
  rw [hφψ', Fin.cast_refl, Function.comp_id]

private lemma isSmoothForm_matLeftMul [IsManifold I 1 M] {N k : ℕ} {n : WithTop ℕ∞}
    {f : M → Mat N} {η : MatrixForm I M N k}
    (hf : ContMDiff I 𝓘(ℝ, Mat N) n f) (hη : TauCeti.IsSmoothForm I n η) :
    TauCeti.IsSmoothForm I n (matLeftMul f η) := by
  refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_
  let B : Mat N →L[ℝ] (E [⋀^Fin k]→L[ℝ] Mat N) →L[ℝ] (E [⋀^Fin k]→L[ℝ] Mat N) :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (Mat N) (Mat N) (Fin k)).comp
      (matMulBL N)
  have hchart : (matLeftMul f η).inChartAt x =
      fun z ↦ B (f ((extChartAt I x).symm z)) (η.inChartAt x z) := by
    funext z; apply ContinuousAlternatingMap.ext; intro v
    simp [B, matLeftMul, TauCeti.RoughForm.inChartAt_apply]; rfl
  rw [hchart]
  have hf' : ContDiffWithinAt ℝ n (f ∘ (extChartAt I x).symm) (Set.range I) (extChartAt I x x) := by
    have hcd := (hf x).contMDiffWithinAt (s := Set.univ)
    rw [contMDiffWithinAt_iff] at hcd
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id] using hcd.2
  exact ((contDiffWithinAt_const (c := B)).clm_apply hf').clm_apply
    (hη.contDiffWithinAt_inChartAt_self x)

private lemma mextDeriv_matLeftMul [IsManifold I 1 M] {N k : ℕ}
    {f : M → Mat N} {η : MatrixForm I M N k} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, Mat N) f x)
    (hη : TauCeti.IsSmoothForm I 1 η) (v : Fin (k + 1) → TangentSpace I x) :
    TauCeti.mextDeriv (matLeftMul f η) x v =
      matWedge (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f)) η x
          (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) +
        f x * TauCeti.mextDeriv η x v := by
  have hdeg : ∀ y (u : Fin (0 + k) → TangentSpace I y),
      matLeftMul f η y (u ∘ Fin.cast (zero_add k).symm) =
        matWedge (TauCeti.RoughForm.ofFunction I f) η y u := fun y u ↦ by
    rw [matWedge_apply_zero_left, TauCeti.RoughForm.ofFunction_apply]; rfl
  rw [mextDeriv_apply_of_degree_eq (zero_add k).symm hdeg,
    mextDeriv_matWedge_at (TauCeti.mdifferentiableAt_ofFunction hf)
      ((hη.contMDiff x).mdifferentiableAt one_ne_zero),
    pow_zero, one_smul, matWedge_apply_zero_left, TauCeti.RoughForm.ofFunction_apply]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self]

private lemma contMDiffAt_matrix_inv {N : ℕ} {n : WithTop ℕ∞} {g : M → Mat N} {x : M}
    (hg : ContMDiffAt I 𝓘(ℝ, Mat N) n g x) (hunit : IsUnit (g x)) :
    ContMDiffAt I 𝓘(ℝ, Mat N) n (fun y ↦ (g y)⁻¹) x := by
  have hinv : (fun y ↦ (g y)⁻¹) = Ring.inverse ∘ g :=
    funext fun y ↦ (ringInverse_eq_matrix_inv (g y)).symm
  rw [hinv]; exact (contDiffAt_ringInverse (𝕜 := ℝ) hunit.unit).contMDiffAt.comp x hg

private lemma mvfderiv_matrix_inv {N : ℕ} {g : M → Mat N} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Mat N) g x) (hunit : IsUnit (g x)) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y)⁻¹) x v = -(g x)⁻¹ * mvfderiv I g x v * (g x)⁻¹ := by
  have hinv : (fun y ↦ (g y)⁻¹) = Ring.inverse ∘ g :=
    funext fun y ↦ (ringInverse_eq_matrix_inv (g y)).symm
  have hfd : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Mat N) (g x)⁻¹ (g x)⁻¹) (g x) := by
    have hu : (↑(hunit.unit⁻¹) : Mat N) = (g x)⁻¹ := by
      rw [← Ring.inverse_unit, IsUnit.unit_spec, ringInverse_eq_matrix_inv]
    simpa only [IsUnit.unit_spec, hu] using hasFDerivAt_ringInverse (𝕜 := ℝ) hunit.unit
  rw [hinv, TauCeti.mvfderiv_comp_apply_of_differentiableAt hfd.differentiableAt hg v, hfd.fderiv]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, neg_mul]

/-- Smoothness of the Maurer–Cartan 1-form $g^{-1}\mathrm{d}g$ for a $C^2$ invertible map. -/
theorem isSmoothForm_maurerCartanForm [IsManifold I 2 M] {N : ℕ}
    {g : M → Matrix (Fin N) (Fin N) ℂ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) 2 g) (hunit : ∀ x, IsUnit (g x)) :
    TauCeti.IsSmoothForm I 1 (maurerCartanForm I g) :=
  isSmoothForm_matLeftMul (fun x ↦ (contMDiffAt_matrix_inv (hg x) (hunit x)).of_le (by norm_num))
    (TauCeti.isSmoothForm_mextDeriv (TauCeti.isSmoothForm_ofFunction_iff.mpr hg) le_rfl)

/-- **Maurer–Cartan Structure Equation**: For a smooth invertible matrix-valued map $g$,
$\mathrm{d}(g^{-1}\mathrm{d}g) = -(g^{-1}\mathrm{d}g) \wedge (g^{-1}\mathrm{d}g)$. -/
theorem mextDeriv_maurerCartanForm [IsManifold I 2 M] {N : ℕ}
    {g : M → Matrix (Fin N) (Fin N) ℂ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) 2 g) (hunit : ∀ x, IsUnit (g x)) :
    TauCeti.mextDeriv (maurerCartanForm I g) =
      -matWedge (maurerCartanForm I g) (maurerCartanForm I g) := by
  funext x; apply ContinuousAlternatingMap.ext; intro v
  have hvw : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hvw]
  have hdg_x : MDifferentiableAt I 𝓘(ℝ, Mat N) g x := (hg x).mdifferentiableAt (by norm_num)
  have hinv_diff : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (g y)⁻¹) x :=
    ((contMDiffAt_matrix_inv (hg x) (hunit x)).of_le (by norm_num)).mdifferentiableAt one_ne_zero
  have hdg : TauCeti.IsSmoothForm I 1 (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g)) :=
    TauCeti.isSmoothForm_mextDeriv (TauCeti.isSmoothForm_ofFunction_iff.mpr hg) le_rfl
  have hmc : maurerCartanForm I g =
      matLeftMul (fun y ↦ (g y)⁻¹) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g)) := rfl
  rw [hmc, mextDeriv_matLeftMul hinv_diff hdg ![v 0, v 1],
    TauCeti.mextDeriv_mextDeriv_ofFunction hg]
  have hcast : (![v 0, v 1] ∘ Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) :
      Fin 2 → TangentSpace I x) = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  have h0 : (0 : MatrixForm I M N 2) x ![v 0, v 1] = 0 := rfl
  rw [hcast, matWedge_apply_one_one, h0]
  have hlm : ∀ u : Fin 1 → TangentSpace I x,
      matLeftMul (fun y ↦ (g y)⁻¹) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g)) x u =
        (g x)⁻¹ * TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g) x u := fun _ ↦ rfl
  simp only [hlm, mul_zero, add_zero, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    matWedge_apply_one_one, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_matrix_inv hdg_x (hunit x), mul_assoc, neg_mul, sub_neg_eq_add]
  abel_nf

/-- **Closedness of the Winding 3-Form**: $\mathrm{d}H = 0$ for any $C^2$ invertible map $g$. -/
theorem mextDeriv_windingThreeForm [IsManifold I 2 M] {N : ℕ}
    {g : M → Matrix (Fin N) (Fin N) ℂ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) 2 g) (hunit : ∀ x, IsUnit (g x)) :
    TauCeti.mextDeriv (windingThreeForm I g) = 0 := by
  let A := maurerCartanForm I g
  have hA : TauCeti.IsSmoothForm I 1 A := isSmoothForm_maurerCartanForm hg hunit
  have hdA : TauCeti.mextDeriv A = -matWedge A A := mextDeriv_maurerCartanForm hg hunit
  have hAA : TauCeti.IsSmoothForm I 1 (matWedge A A) := isSmoothForm_matWedge hA hA
  have hdAA : TauCeti.mextDeriv (matWedge A A) = 0 := by
    funext x; ext v
    rw [mextDeriv_matWedge hA hA x v, hdA, matWedge_neg_left, matWedge_neg_right]
    have ha := matWedge_assoc A A A x v
    have h1 : (-matWedge (matWedge A A) A) x
        (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) =
        -matWedge (matWedge A A) A x v := rfl
    have h2 : (-1 : ℝ) ^ 1 • (-matWedge A (matWedge A A)) x
        (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) =
        matWedge (matWedge A A) A x v := by
      simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, smul_neg]; norm_num
      exact ha.symm
    rw [h1, h2, neg_add_cancel]; rfl
  have hdA3 : TauCeti.mextDeriv (matWedge (matWedge A A) A) =
      -matWedge (matWedge A A) (matWedge A A) := by
    funext x; ext v
    rw [mextDeriv_matWedge hAA hA x v, hdAA, matWedge_zero_left, hdA, matWedge_neg_right]
    simp only [Pi.zero_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply, smul_neg]; norm_num
  rw [windingThreeForm_def, TauCeti.mextDeriv_smul,
    mextDeriv_trForm (isSmoothForm_matWedge hAA hA), hdA3]
  funext x; ext v
  have h4 := DFunLike.congr_fun (congrFun (trForm_matWedge_four_self_one A) x) v
  have h0 : (0 : TauCeti.RoughForm I M ℂ 4) x v = 0 := rfl
  simp only [trForm_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, Matrix.trace_neg] at h4 ⊢
  rw [h4, h0, neg_zero, smul_zero]

/-! ### 3. Local Primitive 2-Forms $Q$, $R_\theta$, and $B_\theta = Q + R_\theta$ (Eqs. (5)–(7)) -/

/-- The $\theta$-independent 2-form $Q = \frac{1}{4\pi} \mathrm{Tr}[\gamma^{-1}\mathrm{d}\gamma \,
\Lambda \, \gamma^{-1}\mathrm{d}\gamma \, \Lambda^{-1}]$ (Eq. (6)). -/
noncomputable def twoFormQ (I : ModelWithCorners ℝ E H) {N : ℕ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) :
    TauCeti.RoughForm I M ℂ 2 :=
  (1 / (4 * Real.pi) : ℝ) •
    trForm (matWedge
      (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
        (TauCeti.RoughForm.ofFunction I fun x ↦ Matrix.diagonal (Λ x)))
      (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
        (TauCeti.RoughForm.ofFunction I fun x ↦ Matrix.diagonal fun n ↦ (Λ x n)⁻¹)))

/-- Definitional unfolding of `twoFormQ`. -/
theorem twoFormQ_def {N : ℕ} (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) :
    twoFormQ I γ Λ = (1 / (4 * Real.pi) : ℝ) •
      trForm (matWedge
        (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
          (TauCeti.RoughForm.ofFunction I fun x ↦ Matrix.diagonal (Λ x)))
        (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
          (TauCeti.RoughForm.ofFunction I fun x ↦ Matrix.diagonal fun n ↦ (Λ x n)⁻¹))) := by rfl

/-- Pointwise evaluation of `twoFormQ` on a pair of tangent vectors. -/
@[simp] theorem twoFormQ_apply {N : ℕ} (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) (x : M) (v w : TangentSpace I x) :
    twoFormQ I γ Λ x ![v, w] =
      (1 / (4 * Real.pi) : ℝ) • Matrix.trace
        ((maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v] *
            Matrix.diagonal (Λ x)) *
          (maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![w] *
            Matrix.diagonal fun n ↦ (Λ x n)⁻¹) -
         (maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![w] *
            Matrix.diagonal (Λ x)) *
          (maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v] *
            Matrix.diagonal fun n ↦ (Λ x n)⁻¹)) := by
  simp only [twoFormQ_def, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, trForm_apply,
    matWedge_apply_one_one, matWedge_apply_zero_right, TauCeti.RoughForm.ofFunction_apply]

/-- The $\theta$-dependent 2-form
$R_\theta = \frac{1}{2\pi} \mathrm{Tr}[\log_\theta \Lambda \, (\gamma^{-1}\mathrm{d}\gamma)^2]$
(Eq. (7)). -/
noncomputable def twoFormR (I : ModelWithCorners ℝ E H) {N : ℕ} (θ : ℝ)
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) : TauCeti.RoughForm I M ℂ 2 :=
  (1 / (2 * Real.pi) : ℝ) •
    trForm (matWedge
      (TauCeti.RoughForm.ofFunction I fun x ↦ diagBranchLog θ (Λ x))
      (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
        (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))))

/-- Definitional unfolding of `twoFormR`. -/
theorem twoFormR_def {N : ℕ} (θ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) :
    twoFormR I θ γ Λ = (1 / (2 * Real.pi) : ℝ) •
      trForm (matWedge
        (TauCeti.RoughForm.ofFunction I fun x ↦ diagBranchLog θ (Λ x))
        (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
          (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ)))) := by rfl

/-- Pointwise evaluation of `twoFormR` on a pair of tangent vectors. -/
@[simp] theorem twoFormR_apply {N : ℕ} (θ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) (x : M) (v w : TangentSpace I x) :
    twoFormR I θ γ Λ x ![v, w] =
      (1 / (2 * Real.pi) : ℝ) • Matrix.trace
        (diagBranchLog θ (Λ x) *
          matWedge (maurerCartanForm I fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ))
            (maurerCartanForm I fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v, w]) := by
  rw [twoFormR_def, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, trForm_apply,
    matWedge_apply_zero_left, TauCeti.RoughForm.ofFunction_apply]; congr 3

/-- The local primitive 2-form $B_\theta = Q + R_\theta$ on a $\theta$-gapped patch (Eq. (5)). -/
noncomputable def twoFormB (I : ModelWithCorners ℝ E H) {N : ℕ} (θ : ℝ)
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) : TauCeti.RoughForm I M ℂ 2 :=
  twoFormQ I γ Λ + twoFormR I θ γ Λ

/-- Definitional unfolding of `twoFormB`. -/
theorem twoFormB_def {N : ℕ} (θ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) :
    twoFormB I θ γ Λ = twoFormQ I γ Λ + twoFormR I θ γ Λ := by rfl

/-- Pointwise evaluation of `twoFormB`. -/
@[simp] theorem twoFormB_apply {N : ℕ} (θ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) (x : M) (v : Fin 2 → TangentSpace I x) :
    twoFormB I θ γ Λ x v = twoFormQ I γ Λ x v + twoFormR I θ γ Λ x v := by rfl

/-- Product rule for `mvfderiv` on matrix-valued maps. -/
theorem mvfderiv_mat_mul {N : ℕ} {f g : M → Matrix (Fin N) (Fin N) ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y * g y) x v = mvfderiv I f x v * g x + f x * mvfderiv I g x v := by
  let m := ContinuousLinearMap.mul ℝ (Mat N)
  have hf_at := hf; have hg_at := hg
  have hmd : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ f y * g y) x := hf_at.mul hg_at
  rw [mdifferentiableAt_iff] at hf hg
  have hmul' := (m.hasFDerivWithinAt.comp (extChartAt I x x) hf.2.hasFDerivWithinAt
    (Set.mapsTo_univ _ _)).clm_apply hg.2.hasFDerivWithinAt
  rw [hf_at.mvfderiv, hg_at.mvfderiv, hmd.mvfderiv]
  change (fderivWithin ℝ
    (fun y ↦ ((⇑m ∘ writtenInExtChartAt I 𝓘(ℝ, Mat N) x f) y)
      (writtenInExtChartAt I 𝓘(ℝ, Mat N) x g y))
    (Set.range I) (extChartAt I x x)) v = _
  rw [hmul'.fderivWithin (I.uniqueDiffOn _ (Set.mem_range_self _))]
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  change m (f x) _ + m _ (g x) = _
  simp only [m, ContinuousLinearMap.mul_apply']; rw [add_comm]; rfl

private lemma unitary_star_eq_inv {N : ℕ} (u : UGrp N) : star (u : Mat N) = (u : Mat N)⁻¹ :=
  (Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp u.2)).symm

private lemma unitary_inv_mul_self {N : ℕ} (u : UGrp N) : (u : Mat N)⁻¹ * (u : Mat N) = 1 := by
  rw [← unitary_star_eq_inv]; exact Matrix.UnitaryGroup.star_mul_self u

private lemma unitary_isUnit {N : ℕ} (u : UGrp N) : IsUnit (u : Mat N) :=
  ⟨⟨u, star (u : Mat N), Matrix.mem_unitaryGroup_iff.mp u.2,
    Matrix.UnitaryGroup.star_mul_self u⟩, rfl⟩

/-- Pointwise differentiability of the matrix wedge product of two matrix forms. -/
theorem mdifferentiableAt_matWedge [IsManifold I 1 M] {N k l : ℕ}
    {φ : MatrixForm I M N k} {ψ : MatrixForm I M N l} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (φ y)) x)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (ψ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + l)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin (k + l)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (matWedge φ ψ y)) x := by
  refine TauCeti.mdifferentiableAt_form_of_differentiableWithinAt_inChartAt_self ?_
  let P := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (F₁ := Mat N) (F₂ := Mat N)
    (F₃ := Mat N) (k := k) (l := l) (matMulBL N)
  have hchart : (matWedge φ ψ).inChartAt x = fun z ↦ P (φ.inChartAt x z) (ψ.inChartAt x z) := by
    funext z; rw [matWedge_def, TauCeti.RoughForm.inChartAt_wedgeWith,
      ContinuousAlternatingMap.pairedWedgeCLM_apply]
  rw [hchart]
  exact (P.differentiableWithinAt.comp (extChartAt I x x)
    (φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ)
    (Set.mapsTo_univ _ _)).clm_apply
    (ψ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hψ)

private lemma mdifferentiableAt_trForm [IsManifold I 1 M] {N k : ℕ}
    {φ : MatrixForm I M N k} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] Mat N))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] Mat N) y (φ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (trForm φ y)) x := by
  refine TauCeti.mdifferentiableAt_form_of_differentiableWithinAt_inChartAt_self ?_
  rw [trForm_def, TauCeti.RoughForm.inChartAt_mapCoeff]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (Mat N) ℂ
    (Fin k) (matTraceCLM N)).differentiableWithinAt.comp (extChartAt I x x)
    (φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ) (Set.mapsTo_univ _ _)

private noncomputable def diagCLM (N : ℕ) : (Fin N → ℂ) →L[ℝ] Mat N where
  toLinearMap :=
    { toFun := Matrix.diagonal, map_add' := fun a b ↦ (Matrix.diagonal_add a b).symm
      map_smul' := fun r g ↦ by ext i j; simp [Matrix.diagonal_apply] }
  cont := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply] using continuous_apply i
    · have h0 : (fun a : Fin N → ℂ ↦ Matrix.diagonal a i j) = fun _ ↦ 0 := by ext a; simp [hij]
      rw [h0]; exact continuous_const

private lemma diagCLM_apply (N : ℕ) (a : Fin N → ℂ) : diagCLM N a = Matrix.diagonal a := rfl

private lemma contMDiffAt_diagonal {N : ℕ} {n : WithTop ℕ∞} (f : M → Fin N → ℂ) (x : M)
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y ↦ f y i) x) :
    ContMDiffAt I 𝓘(ℝ, Mat N) n (fun y ↦ Matrix.diagonal (f y)) x :=
  (diagCLM N).contMDiffAt.comp x (contMDiffAt_pi_module_iff.mpr hf)

private lemma mvfderiv_diagonal {N : ℕ} (f : M → Fin N → ℂ) (x : M)
    (hf : ∀ n, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ f y n) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ Matrix.diagonal (f y)) x v =
      Matrix.diagonal (fun n ↦ mvfderiv I (fun y ↦ f y n) x v) := by
  have hpi : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) (fun y n ↦ f y n) x :=
    mdifferentiableAt_pi_space.mpr hf
  change mvfderiv I ((diagCLM N) ∘ (fun y n ↦ f y n)) x v = _
  rw [mvfderiv_comp x (diagCLM N).differentiableAt.mdifferentiableAt hpi,
    ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
    (diagCLM N).hasFDerivAt.hasMFDerivAt.mfderiv]
  let w : Fin N → ℂ := mvfderiv I (fun y n ↦ f y n) x v
  change (diagCLM N) w = _
  rw [diagCLM_apply]
  ext i j; simp only [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    let pr : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hproj : (fun y ↦ f y i) = pr ∘ (fun y n ↦ f y n) := rfl
    rw [hproj, mvfderiv_comp x pr.differentiableAt.mdifferentiableAt hpi,
      ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
      pr.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
  · rfl

/-- Derivative of `diagBranchLog θ (Λ y)` away from the branch-cut ray. -/
theorem mvfderiv_diagBranchLog {N : ℕ} (θ : ℝ) (Λ : M → Fin N → ℂ) (x : M)
    (hΛ : ∀ n, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ Λ y n) x)
    (hcut : ∀ n, Λ x n ∉ branchCutRay θ) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ diagBranchLog θ (Λ y)) x v =
      Matrix.diagonal (fun n ↦ (Λ x n)⁻¹) * mvfderiv I (fun y ↦ Matrix.diagonal (Λ y)) x v := by
  have hcomp : ∀ n, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ branchLog θ (Λ y n)) x := fun n ↦
    ((hasDerivAt_branchLog (hcut n)).differentiableAt.restrictScalars ℝ).mdifferentiableAt.comp
      x (hΛ n)
  simp only [diagBranchLog_def]
  rw [mvfderiv_diagonal _ x hcomp v, mvfderiv_diagonal Λ x hΛ v, Matrix.diagonal_mul_diagonal]
  congr 1; ext n
  have hd := hasDerivAt_branchLog (hcut n)
  change mvfderiv I (branchLog θ ∘ fun y ↦ Λ y n) x v = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt (φ := branchLog θ) (g := fun y ↦ Λ y n)
    (hd.differentiableAt.restrictScalars ℝ) (hΛ n) v, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_comm _ _

/-- Pointwise $C^n$ regularity of `diagBranchLog θ (Λ y)` away from the branch-cut ray. -/
theorem contMDiffAt_diagBranchLog {N : ℕ} {n : WithTop ℕ∞} (θ : ℝ) (Λ : M → Fin N → ℂ)
    (x : M) (hΛ : ∀ i, ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y ↦ Λ y i) x)
    (hcut : ∀ i, Λ x i ∉ branchCutRay θ) :
    ContMDiffAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) n (fun y ↦ diagBranchLog θ (Λ y)) x := by
  simp only [diagBranchLog_def]
  exact contMDiffAt_diagonal (fun y i ↦ branchLog θ (Λ y i)) x fun i ↦
    ((contDiffAt_branchLog (hcut i)).restrict_scalars ℝ).contMDiffAt.comp x (hΛ i)

/-- Pointwise commutation of `TauCeti.mextDeriv` with `trForm` at $x$. -/
theorem mextDeriv_trForm_at [IsManifold I 1 M] {N k : ℕ}
    {φ : MatrixForm I M N k} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ))
      (fun y ↦ Bundle.TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) y (φ y)) x) :
    TauCeti.mextDeriv (trForm φ) x = trForm (TauCeti.mextDeriv φ) x := by
  have h := TauCeti.mextDerivWithin_mapCoeff (matTraceCLM N) (uniqueMDiffWithinAt_univ I)
    (by simpa using φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ)
  rw [TauCeti.mextDerivWithin_univ, TauCeti.mextDerivWithin_univ] at h
  ext v; rw [trForm_apply]; exact DFunLike.congr_fun h v

private lemma trace_cyclic3 {N : ℕ} (X Y Z : Mat N) :
    Matrix.trace (X * Y * Z) = Matrix.trace (Y * Z * X) := by
  rw [mul_assoc, Matrix.trace_mul_comm]

private lemma trace_threeForm_algebra {N : ℕ} (D Dinv A₀ A₁ A₂ Z₀ Z₁ Z₂ : Mat N)
    (hDD : D * Dinv = 1) (hZD : ∀ i : Fin 3, Commute (![Z₀, Z₁, Z₂] i) D)
    (hZZ : ∀ i j : Fin 3, Commute (![Z₀, Z₁, Z₂] i) (![Z₀, Z₁, Z₂] j)) :
    (1 / (4 * Real.pi) : ℝ) • Matrix.trace
        (((-(A₀ * A₁ - A₁ * A₀) * D - (A₀ * (D * Z₁) - A₁ * (D * Z₀))) * (A₂ * Dinv) -
          (A₀ * D) * (-(A₁ * A₂ - A₂ * A₁) * Dinv + (A₁ * (Z₂ * Dinv) - A₂ * (Z₁ * Dinv)))) -
         ((-(A₀ * A₂ - A₂ * A₀) * D - (A₀ * (D * Z₂) - A₂ * (D * Z₀))) * (A₁ * Dinv) -
          (A₁ * D) * (-(A₀ * A₂ - A₂ * A₀) * Dinv + (A₀ * (Z₂ * Dinv) - A₂ * (Z₀ * Dinv)))) +
         ((-(A₁ * A₂ - A₂ * A₁) * D - (A₁ * (D * Z₂) - A₂ * (D * Z₁))) * (A₀ * Dinv) -
          (A₂ * D) * (-(A₀ * A₁ - A₁ * A₀) * Dinv + (A₀ * (Z₁ * Dinv) - A₁ * (Z₀ * Dinv))))) +
      (1 / (2 * Real.pi) : ℝ) • Matrix.trace
        (Z₀ * (A₁ * A₂ - A₂ * A₁) - Z₁ * (A₀ * A₂ - A₂ * A₀) + Z₂ * (A₀ * A₁ - A₁ * A₀)) =
      (1 / (12 * Real.pi) : ℝ) • Matrix.trace
        (((Dinv * A₀ * D - A₀ + Z₀) * (Dinv * A₁ * D - A₁ + Z₁) -
            (Dinv * A₁ * D - A₁ + Z₁) * (Dinv * A₀ * D - A₀ + Z₀)) * (Dinv * A₂ * D - A₂ + Z₂) -
         ((Dinv * A₀ * D - A₀ + Z₀) * (Dinv * A₂ * D - A₂ + Z₂) -
            (Dinv * A₂ * D - A₂ + Z₂) * (Dinv * A₀ * D - A₀ + Z₀)) * (Dinv * A₁ * D - A₁ + Z₁) +
         ((Dinv * A₁ * D - A₁ + Z₁) * (Dinv * A₂ * D - A₂ + Z₂) -
            (Dinv * A₂ * D - A₂ + Z₂) * (Dinv * A₁ * D - A₁ + Z₁)) *
           (Dinv * A₀ * D - A₀ + Z₀)) := by
  have cZ0D : Z₀ * D = D * Z₀ := hZD 0
  have cZ1D : Z₁ * D = D * Z₁ := hZD 1
  have cZ2D : Z₂ * D = D * Z₂ := hZD 2
  have cZ01 : Z₀ * Z₁ = Z₁ * Z₀ := hZZ 0 1
  have cZ02 : Z₀ * Z₂ = Z₂ * Z₀ := hZZ 0 2
  have cZ12 : Z₁ * Z₂ = Z₂ * Z₁ := hZZ 1 2
  generalize hX0 : Dinv * A₀ * D - A₀ + Z₀ = X₀
  generalize hX1 : Dinv * A₁ * D - A₁ + Z₁ = X₁
  generalize hX2 : Dinv * A₂ * D - A₂ + Z₂ = X₂
  have hRHS_tr : Matrix.trace (((X₀ * X₁ - X₁ * X₀) * X₂) - ((X₀ * X₂ - X₂ * X₀) * X₁) +
      ((X₁ * X₂ - X₂ * X₁) * X₀)) = 3 * Matrix.trace (X₀ * X₁ * X₂ - X₀ * X₂ * X₁) := by
    simp only [sub_mul, Matrix.trace_add, Matrix.trace_sub]
    rw [trace_cyclic3 X₁ X₀ X₂, trace_cyclic3 X₂ X₀ X₁, ← trace_cyclic3 X₀ X₁ X₂,
      ← trace_cyclic3 X₀ X₂ X₁]; ring
  rw [hRHS_tr, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; push_cast
  suffices hmain :
      Matrix.trace
        (((-(A₀ * A₁ - A₁ * A₀) * D - (A₀ * (D * Z₁) - A₁ * (D * Z₀))) * (A₂ * Dinv) -
          (A₀ * D) * (-(A₁ * A₂ - A₂ * A₁) * Dinv + (A₁ * (Z₂ * Dinv) - A₂ * (Z₁ * Dinv)))) -
         ((-(A₀ * A₂ - A₂ * A₀) * D - (A₀ * (D * Z₂) - A₂ * (D * Z₀))) * (A₁ * Dinv) -
          (A₁ * D) * (-(A₀ * A₂ - A₂ * A₀) * Dinv + (A₀ * (Z₂ * Dinv) - A₂ * (Z₀ * Dinv)))) +
         ((-(A₁ * A₂ - A₂ * A₁) * D - (A₁ * (D * Z₂) - A₂ * (D * Z₁))) * (A₀ * Dinv) -
          (A₂ * D) * (-(A₀ * A₁ - A₁ * A₀) * Dinv + (A₀ * (Z₁ * Dinv) - A₁ * (Z₀ * Dinv))))) +
      2 * Matrix.trace
        (Z₀ * (A₁ * A₂ - A₂ * A₁) - Z₁ * (A₀ * A₂ - A₂ * A₀) + Z₂ * (A₀ * A₁ - A₁ * A₀)) =
      Matrix.trace (X₀ * X₁ * X₂ - X₀ * X₂ * X₁) by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← hmain]; field_simp [hpi]; ring
  rw [← hX0, ← hX1, ← hX2]
  generalize hY0 : Dinv * A₀ * D = Y₀
  generalize hY1 : Dinv * A₁ * D = Y₁
  generalize hY2 : Dinv * A₂ * D = Y₂
  have hY3 : Matrix.trace (Y₀ * Y₁ * Y₂ - Y₀ * Y₂ * Y₁) =
      Matrix.trace (A₀ * A₁ * A₂ - A₀ * A₂ * A₁) := by
    have p1 : Y₀ * Y₁ * Y₂ = Dinv * (A₀ * A₁ * A₂) * D := by
      rw [← hY0, ← hY1, ← hY2]; simp only [mul_assoc]
      rw [← mul_assoc D Dinv, hDD, one_mul, ← mul_assoc D Dinv, hDD, one_mul]
    have p2 : Y₀ * Y₂ * Y₁ = Dinv * (A₀ * A₂ * A₁) * D := by
      rw [← hY0, ← hY1, ← hY2]; simp only [mul_assoc]
      rw [← mul_assoc D Dinv, hDD, one_mul, ← mul_assoc D Dinv, hDD, one_mul]
    rw [p1, p2, Matrix.trace_sub, Matrix.trace_sub, trace_cyclic3 Dinv, trace_cyclic3 Dinv,
      mul_assoc (A₀ * A₁ * A₂) D Dinv, hDD, mul_one, mul_assoc (A₀ * A₂ * A₁) D Dinv, hDD, mul_one]
  have tr_Z_Y_Y (Z : Mat N) (hZD' : Z * D = D * Z) (P Q : Mat N) :
      Matrix.trace (Z * (Dinv * P * D) * (Dinv * Q * D)) = Matrix.trace (Z * P * Q) := by
    have h1 : Z * (Dinv * P * D) * (Dinv * Q * D) = (Z * Dinv * P * Q) * D := by
      simp only [mul_assoc]; rw [← mul_assoc D Dinv, hDD, one_mul]
    have h2 : D * (Z * Dinv * P * Q) = (D * Z) * Dinv * P * Q := by simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2, ← hZD', mul_assoc Z D Dinv, hDD, mul_one]
  have tr_A_A_DYD (P Q R : Mat N) :
      Matrix.trace (P * (Q * (D * (R * Dinv)))) =
        Matrix.trace (R * (Dinv * P * D) * (Dinv * Q * D)) := by
    have h1 : P * (Q * (D * (R * Dinv))) = (P * Q * D * R) * Dinv := by simp only [mul_assoc]
    have h2 : Dinv * (P * Q * D * R) = (Dinv * P * Q * D) * R := by simp only [mul_assoc]
    have h3 : R * (Dinv * P * Q * D) = R * (Dinv * P * D) * (Dinv * Q * D) := by
      simp only [mul_assoc]; rw [← mul_assoc D Dinv, hDD, one_mul]
    rw [h1, Matrix.trace_mul_comm, h2, Matrix.trace_mul_comm, h3]
  have tr_A_DYD_A (P Q R : Mat N) :
      Matrix.trace (P * (D * (Q * (R * Dinv)))) = Matrix.trace ((Dinv * P * D) * Q * R) := by
    have h1 : P * (D * (Q * (R * Dinv))) = (P * D * Q * R) * Dinv := by simp only [mul_assoc]
    have h2 : Dinv * (P * D * Q * R) = (Dinv * P * D) * Q * R := by simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  have hX_expand : Matrix.trace ((Y₀ - A₀ + Z₀) * (Y₁ - A₁ + Z₁) * (Y₂ - A₂ + Z₂) -
        (Y₀ - A₀ + Z₀) * (Y₂ - A₂ + Z₂) * (Y₁ - A₁ + Z₁)) =
      Matrix.trace (Y₀ * Y₁ * Y₂ - Y₀ * Y₂ * Y₁) + Matrix.trace (-(A₀ * A₁ * A₂ - A₀ * A₂ * A₁)) +
      (-Matrix.trace (A₂ * Y₀ * Y₁) - Matrix.trace (A₁ * Y₂ * Y₀) - Matrix.trace (A₀ * Y₁ * Y₂) +
       Matrix.trace (A₁ * Y₀ * Y₂) + Matrix.trace (A₂ * Y₁ * Y₀) + Matrix.trace (A₀ * Y₂ * Y₁)) +
      (Matrix.trace (Y₀ * A₁ * A₂) + Matrix.trace (Y₁ * A₂ * A₀) + Matrix.trace (Y₂ * A₀ * A₁) -
       Matrix.trace (Y₀ * A₂ * A₁) - Matrix.trace (Y₂ * A₁ * A₀) - Matrix.trace (Y₁ * A₀ * A₂)) +
      (Matrix.trace (Z₀ * Y₁ * Y₂) - Matrix.trace (Z₀ * Y₂ * Y₁) +
       Matrix.trace (Z₁ * Y₂ * Y₀) - Matrix.trace (Z₁ * Y₀ * Y₂) +
       Matrix.trace (Z₂ * Y₀ * Y₁) - Matrix.trace (Z₂ * Y₁ * Y₀)) +
      (Matrix.trace (Z₀ * A₁ * A₂) - Matrix.trace (Z₀ * A₂ * A₁) +
       Matrix.trace (Z₁ * A₂ * A₀) - Matrix.trace (Z₁ * A₀ * A₂) +
       Matrix.trace (Z₂ * A₀ * A₁) - Matrix.trace (Z₂ * A₁ * A₀)) +
      (-Matrix.trace (Z₀ * Y₁ * A₂) - Matrix.trace (Z₀ * A₁ * Y₂) +
       Matrix.trace (Z₀ * Y₂ * A₁) + Matrix.trace (Z₀ * A₂ * Y₁) -
       Matrix.trace (Z₁ * Y₂ * A₀) - Matrix.trace (Z₁ * A₂ * Y₀) +
       Matrix.trace (Z₁ * Y₀ * A₂) + Matrix.trace (Z₁ * A₀ * Y₂) -
       Matrix.trace (Z₂ * Y₀ * A₁) - Matrix.trace (Z₂ * A₀ * Y₁) +
       Matrix.trace (Z₂ * Y₁ * A₀) + Matrix.trace (Z₂ * A₁ * Y₀)) := by
    simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      Matrix.trace_add, Matrix.trace_neg]
    have z2_3 : ∀ P Q, Matrix.trace (P * Q * Z₂) = Matrix.trace (Z₂ * P * Q) := fun P Q ↦
      (trace_cyclic3 Z₂ P Q).symm
    have zz12 : ∀ P, Matrix.trace (Z₂ * P * Z₁) = Matrix.trace (Z₂ * Z₁ * P) := fun P ↦ by
      rw [← trace_cyclic3 Z₁ Z₂ P, cZ12]
    have z1_3 : ∀ P Q, Matrix.trace (P * Q * Z₁) = Matrix.trace (Z₁ * P * Q) := fun P Q ↦
      (trace_cyclic3 Z₁ P Q).symm
    have z1_2 : ∀ P Q, Matrix.trace (P * Z₁ * Q) = Matrix.trace (Z₁ * Q * P) := fun P Q ↦
      trace_cyclic3 P Z₁ Q
    have z120 : ∀ P, Matrix.trace (Z₁ * P * Z₀) = Matrix.trace (Z₁ * Z₀ * P) := fun P ↦ by
      rw [← trace_cyclic3 Z₀ Z₁ P, cZ01]
    have z2_2 : ∀ P Q, Matrix.trace (P * Z₂ * Q) = Matrix.trace (Z₂ * Q * P) := fun P Q ↦
      trace_cyclic3 P Z₂ Q
    have z210 : ∀ P, Matrix.trace (Z₂ * P * Z₀) = Matrix.trace (Z₂ * Z₀ * P) := fun P ↦ by
      rw [← trace_cyclic3 Z₀ Z₂ P, cZ02]
    simp only [z2_3, z2_2]
    simp only [zz12]
    simp only [z1_3, z1_2]
    simp only [z120]
    rw [z210 Y₁, z210 A₁,
      trace_cyclic3 Y₀ A₁ Y₂, (trace_cyclic3 Y₂ A₀ A₁).symm,
      (trace_cyclic3 A₂ Y₀ Y₁).symm, trace_cyclic3 A₀ Y₁ A₂,
      trace_cyclic3 Y₀ A₂ Y₁, (trace_cyclic3 Y₁ A₀ A₂).symm,
      (trace_cyclic3 A₁ Y₀ Y₂).symm, trace_cyclic3 A₀ Y₂ A₁]
    ring
  rw [hX_expand, hY3, Matrix.trace_neg, add_neg_cancel, zero_add, ← hY0, ← hY1, ← hY2]
  simp only [tr_Z_Y_Y Z₀ cZ0D, tr_Z_Y_Y Z₁ cZ1D, tr_Z_Y_Y Z₂ cZ2D]
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
    Matrix.trace_add, Matrix.trace_neg, mul_assoc]
  have zcross1 (P Q Z : Mat N) :
      Matrix.trace (P * (D * (Z * (Q * Dinv)))) = Matrix.trace (Z * Q * (Dinv * P * D)) := by
    have h1 : P * (D * (Z * (Q * Dinv))) = (P * D * Z * Q) * Dinv := by simp only [mul_assoc]
    have h2 : Dinv * (P * D * Z * Q) = (Dinv * P * D) * (Z * Q) := by simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2, Matrix.trace_mul_comm]
  have zcross2 (P Q Z : Mat N) :
      Matrix.trace (P * (D * (Q * (Z * Dinv)))) = Matrix.trace (Z * (Dinv * P * D) * Q) := by
    have h1 : P * (D * (Q * (Z * Dinv))) = (P * D * Q) * (Z * Dinv) := by simp only [mul_assoc]
    have h2 : (Z * Dinv) * (P * D * Q) = Z * (Dinv * P * D) * Q := by simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  rw [tr_A_A_DYD A₀ A₁ A₂, tr_A_A_DYD A₁ A₀ A₂, tr_A_A_DYD A₀ A₂ A₁, tr_A_A_DYD A₂ A₀ A₁,
    tr_A_A_DYD A₁ A₂ A₀, tr_A_A_DYD A₂ A₁ A₀,
    tr_A_DYD_A A₀ A₁ A₂, tr_A_DYD_A A₀ A₂ A₁, tr_A_DYD_A A₁ A₀ A₂, tr_A_DYD_A A₁ A₂ A₀,
    tr_A_DYD_A A₂ A₀ A₁, tr_A_DYD_A A₂ A₁ A₀,
    zcross1 A₀ A₂ Z₁, zcross1 A₁ A₂ Z₀, zcross1 A₀ A₁ Z₂,
    zcross1 A₂ A₁ Z₀, zcross1 A₁ A₀ Z₂, zcross1 A₂ A₀ Z₁,
    zcross2 A₀ A₁ Z₂, zcross2 A₀ A₂ Z₁, zcross2 A₁ A₀ Z₂, zcross2 A₁ A₂ Z₀,
    zcross2 A₂ A₀ Z₁, zcross2 A₂ A₁ Z₀]
  simp only [mul_assoc]; simp only [← mul_assoc D Dinv, hDD, one_mul]; ring

private lemma maurerCartanForm_conj_diag_unitary {N : ℕ}
    {g : M → Mat N} {γ : M → UGrp N} {Λ : M → Fin N → ℂ} {U : Set M} {x : M}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hg_eq : ∀ y ∈ U, g y = (γ y : Mat N) * Matrix.diagonal (Λ y) * star (γ y : Mat N))
    (hγ_md : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (γ y : Mat N)) x)
    (hD_md : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ Matrix.diagonal (Λ y)) x)
    (hΛ_ne : ∀ n, Λ x n ≠ 0) (v : TangentSpace I x) :
    maurerCartanForm I g x ![v] =
      (γ x : Mat N) *
        (Matrix.diagonal (fun n ↦ (Λ x n)⁻¹) *
            maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
            Matrix.diagonal (Λ x) -
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] +
          Matrix.diagonal (fun n ↦ (Λ x n)⁻¹) *
            mvfderiv I (fun y ↦ Matrix.diagonal (Λ y)) x v) *
        star (γ x : Mat N) := by
  let γM : M → Mat N := fun y ↦ (γ y : Mat N)
  let D : M → Mat N := fun y ↦ Matrix.diagonal (Λ y)
  let Dinv : M → Mat N := fun y ↦ Matrix.diagonal (fun n ↦ (Λ y n)⁻¹)
  have hDD : D x * Dinv x = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (hΛ_ne i)
    · rfl
  have hDinvD : Dinv x * D x = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (hΛ_ne i)
    · rfl
  have hstar_md : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun z ↦ star (γM z)) x := by
    let starCLM : Mat N →L[ℝ] Mat N :=
      { toLinearMap :=
          { toFun := star, map_add' := fun X Y ↦ star_add X Y
            map_smul' := fun r X ↦ by ext i j; simp [Matrix.star_apply] }
        cont := continuous_matrix fun i j ↦
          continuous_star.comp ((continuous_apply_apply j i).comp continuous_id) }
    exact starCLM.differentiableAt.mdifferentiableAt.comp x hγ_md
  have hstar_deriv : mvfderiv I (fun z ↦ star (γM z)) x v =
      -star (γM x) * mvfderiv I γM x v * star (γM x) := by
    have heq_inv : (fun z ↦ star (γM z)) = fun z ↦ (γM z)⁻¹ :=
      funext fun z ↦ unitary_star_eq_inv (γ z)
    rw [heq_inv, mvfderiv_matrix_inv hγ_md (unitary_isUnit (γ x)) v, ← unitary_star_eq_inv (γ x)]
  have heq_g : g =ᶠ[nhds x] fun z ↦ (γM z * D z) * star (γM z) := by
    filter_upwards [hU.mem_nhds hxU] with z hz; exact hg_eq z hz
  rw [maurerCartanForm_apply_single, heq_g.mvfderiv_eq,
    mvfderiv_mat_mul (f := fun z ↦ γM z * D z) (hγ_md.mul hD_md) hstar_md v,
    mvfderiv_mat_mul hγ_md hD_md v, hstar_deriv, hg_eq x hxU]
  have hg_inv : (γM x * D x * star (γM x))⁻¹ = γM x * Dinv x * star (γM x) := by
    apply Matrix.inv_eq_right_inv
    have h1 : star (γM x) * γM x = 1 := Matrix.UnitaryGroup.star_mul_self (γ x)
    have h2 : γM x * star (γM x) = 1 := Matrix.mem_unitaryGroup_iff.mp (γ x).2
    calc (γM x * D x * star (γM x)) * (γM x * Dinv x * star (γM x))
        = γM x * D x * (star (γM x) * γM x) * Dinv x * star (γM x) := by simp only [mul_assoc]
      _ = γM x * (D x * Dinv x) * star (γM x) := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hDD, mul_one, h2]
  rw [hg_inv]
  have h1 : star (γM x) * γM x = 1 := Matrix.UnitaryGroup.star_mul_self (γ x)
  have hA_x : maurerCartanForm I γM x ![v] = star (γM x) * mvfderiv I γM x v := by
    rw [maurerCartanForm_apply_single, ← unitary_star_eq_inv (γ x)]
  calc (γM x * Dinv x * star (γM x)) *
        ((mvfderiv I γM x v * D x + γM x * mvfderiv I D x v) * star (γM x) +
          (γM x * D x) * (-star (γM x) * mvfderiv I γM x v * star (γM x)))
      = γM x * Dinv x * (star (γM x) * mvfderiv I γM x v) * D x * star (γM x) +
        γM x * (Dinv x * (star (γM x) * γM x) * mvfderiv I D x v) * star (γM x) -
        γM x * (Dinv x * (star (γM x) * γM x) * D x) * (star (γM x) * mvfderiv I γM x v) *
          star (γM x) := by simp only [mul_add, add_mul, mul_neg, neg_mul, mul_assoc]; abel
    _ = γM x * (Dinv x * maurerCartanForm I γM x ![v] * D x -
          maurerCartanForm I γM x ![v] + Dinv x * mvfderiv I D x v) * star (γM x) := by
        rw [h1, mul_one, hDinvD, mul_one, ← hA_x]
        simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]; abel

private lemma trace_threeForm_conj_unitary {N : ℕ} (γ : UGrp N) (X₀ X₁ X₂ : Mat N) :
    Matrix.trace
        ((((γ : Mat N) * X₀ * star (γ : Mat N)) * ((γ : Mat N) * X₁ * star (γ : Mat N)) -
            ((γ : Mat N) * X₁ * star (γ : Mat N)) * ((γ : Mat N) * X₀ * star (γ : Mat N))) *
          ((γ : Mat N) * X₂ * star (γ : Mat N)) -
         (((γ : Mat N) * X₀ * star (γ : Mat N)) * ((γ : Mat N) * X₂ * star (γ : Mat N)) -
            ((γ : Mat N) * X₂ * star (γ : Mat N)) * ((γ : Mat N) * X₀ * star (γ : Mat N))) *
          ((γ : Mat N) * X₁ * star (γ : Mat N)) +
         (((γ : Mat N) * X₁ * star (γ : Mat N)) * ((γ : Mat N) * X₂ * star (γ : Mat N)) -
            ((γ : Mat N) * X₂ * star (γ : Mat N)) * ((γ : Mat N) * X₁ * star (γ : Mat N))) *
          ((γ : Mat N) * X₀ * star (γ : Mat N))) =
      Matrix.trace (((X₀ * X₁ - X₁ * X₀) * X₂) - ((X₀ * X₂ - X₂ * X₀) * X₁) +
        ((X₁ * X₂ - X₂ * X₁) * X₀)) := by
  let γM : Mat N := (γ : Mat N)
  have hγ_unit : star γM * γM = 1 := Matrix.UnitaryGroup.star_mul_self γ
  have hconj2 : ∀ P Q : Mat N,
      (γM * P * star γM) * (γM * Q * star γM) = γM * (P * Q) * star γM :=
    fun P Q ↦ by
      calc (γM * P * star γM) * (γM * Q * star γM)
          = γM * P * (star γM * γM) * Q * star γM := by simp only [mul_assoc]
        _ = γM * (P * Q) * star γM := by rw [hγ_unit, mul_one]; simp only [mul_assoc]
  have hconj_sub : ∀ P Q : Mat N, γM * P * star γM - γM * Q * star γM = γM * (P - Q) * star γM :=
    fun P Q ↦ by noncomm_ring
  have hconj_add : ∀ P Q : Mat N, γM * P * star γM + γM * Q * star γM = γM * (P + Q) * star γM :=
    fun P Q ↦ by noncomm_ring
  have htr_conj : ∀ M₀ : Mat N, Matrix.trace (γM * M₀ * star γM) = Matrix.trace M₀ :=
    fun M₀ ↦ by rw [Matrix.trace_mul_comm, ← mul_assoc (star γM), hγ_unit, one_mul]
  change Matrix.trace
      (((γM * X₀ * star γM) * (γM * X₁ * star γM) -
          (γM * X₁ * star γM) * (γM * X₀ * star γM)) *
        (γM * X₂ * star γM) -
       ((γM * X₀ * star γM) * (γM * X₂ * star γM) -
          (γM * X₂ * star γM) * (γM * X₀ * star γM)) *
        (γM * X₁ * star γM) +
       ((γM * X₁ * star γM) * (γM * X₂ * star γM) -
          (γM * X₂ * star γM) * (γM * X₁ * star γM)) *
        (γM * X₀ * star γM)) = _
  simp only [hconj2, hconj_sub, hconj_add, htr_conj]

/-- **Local Exactness of $B_\theta$ (Eq. (5))**: On any open patch $U \subset M$ where
$g(x) = \gamma(x) \Lambda(x) \gamma(x)^\dagger$ exhibits a $\theta$-gap (and $\Lambda_n(x) \in
U(1)$), the exterior derivative of $B_\theta = Q + R_\theta$ equals the winding 3-form $H$:
$\mathrm{d}B_\theta = H$. -/
theorem mextDeriv_twoFormB_eq_windingThreeForm [IsManifold I 2 M] {N : ℕ} (θ : ℝ)
    {g : M → Matrix (Fin N) (Fin N) ℂ} {γ : M → Matrix.unitaryGroup (Fin N) ℂ}
    {Λ : M → Fin N → ℂ} {U : Set M} (hU : IsOpen U)
    (hg_eq : ∀ x ∈ U, g x = (γ x : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (Λ x) *
      star (γ x : Matrix (Fin N) (Fin N) ℂ))
    (hγ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) 2
      fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
    (hΛ : ∀ n, ContMDiff I 𝓘(ℝ, ℂ) 2 fun x ↦ Λ x n)
    (hΛ_norm : ∀ x ∈ U, ∀ n, ‖Λ x n‖ = 1)
    (hgap : ∀ x ∈ U, HasThetaGap (g x) θ) :
    ∀ x ∈ U, TauCeti.mextDeriv (twoFormB I θ γ Λ) x = windingThreeForm I g x := by
  intro x hxU
  let γM : M → Mat N := fun y ↦ (γ y : Mat N)
  let D : M → Mat N := fun y ↦ Matrix.diagonal (Λ y)
  let Dinv : M → Mat N := fun y ↦ Matrix.diagonal (fun n ↦ (Λ y n)⁻¹)
  let L : M → Mat N := fun y ↦ diagBranchLog θ (Λ y)
  let A := maurerCartanForm I γM
  let dD := TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I D)
  let dDinv := TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I Dinv)
  let dL := TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I L)
  have hΛ_ne : ∀ y ∈ U, ∀ n, Λ y n ≠ 0 := fun y hy n ↦
    norm_ne_zero_iff.mp (by rw [hΛ_norm y hy n]; exact one_ne_zero)
  have hcut : ∀ y ∈ U, ∀ n, Λ y n ∉ branchCutRay θ := fun y hy n ↦
    not_mem_branchCutRay_of_norm_eq_one (hΛ_norm y hy n) <|
      (hasThetaGap_conj_unitary_iff (γ y) (Λ y) θ).mp (by rw [← hg_eq y hy]; exact hgap y hy) n
  have hA_smooth : TauCeti.IsSmoothForm I 1 A :=
    isSmoothForm_maurerCartanForm hγ (fun y ↦ unitary_isUnit (γ y))
  have hA_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] Mat N))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] Mat N) y (A y)) x :=
    (hA_smooth.contMDiff x).mdifferentiableAt one_ne_zero
  have hdA : TauCeti.mextDeriv A = -matWedge A A :=
    mextDeriv_maurerCartanForm hγ (fun y ↦ unitary_isUnit (γ y))
  have hD_c2 : ContMDiff I 𝓘(ℝ, Mat N) 2 D := fun y ↦ contMDiffAt_diagonal Λ y fun n ↦ hΛ n y
  have hD_md : MDifferentiableAt I 𝓘(ℝ, Mat N) D x := (hD_c2 x).mdifferentiableAt (by norm_num)
  have hD0_md := TauCeti.mdifferentiableAt_ofFunction hD_md
  have hDinv_c2 : ContMDiffAt I 𝓘(ℝ, Mat N) 2 Dinv x :=
    contMDiffAt_diagonal (fun y n ↦ (Λ y n)⁻¹) x fun n ↦
      ((contDiffAt_inv ℝ (hΛ_ne x hxU n)).restrict_scalars ℝ).contMDiffAt.comp x (hΛ n x)
  have hDinv_md : MDifferentiableAt I 𝓘(ℝ, Mat N) Dinv x := hDinv_c2.mdifferentiableAt (by norm_num)
  have hDinv0_md := TauCeti.mdifferentiableAt_ofFunction hDinv_md
  have hL_c2 : ContMDiffAt I 𝓘(ℝ, Mat N) 2 L x :=
    contMDiffAt_diagBranchLog θ Λ x (fun n ↦ hΛ n x) (hcut x hxU)
  have hL_md : MDifferentiableAt I 𝓘(ℝ, Mat N) L x := hL_c2.mdifferentiableAt (by norm_num)
  have hL0_md := TauCeti.mdifferentiableAt_ofFunction hL_md
  have hDDinv_prod : ∀ y ∈ U, D y * Dinv y = 1 := fun y hy ↦ by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (hΛ_ne y hy i)
    · rfl
  have hDinvD_prod : ∀ y ∈ U, Dinv y * D y = 1 := fun y hy ↦ by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (hΛ_ne y hy i)
    · rfl
  have hdDinv_eq : ∀ v : TangentSpace I x, dDinv x ![v] = -Dinv x * dD x ![v] * Dinv x := by
    intro v
    have heq : Dinv =ᶠ[nhds x] fun y ↦ (D y)⁻¹ := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact (Matrix.inv_eq_right_inv (hDDinv_prod y hy)).symm
    have hD_unit : IsUnit (D x) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      exact fun n _ ↦ hΛ_ne x hxU n
    have hinv_eq := mvfderiv_matrix_inv hD_md hD_unit v
    rw [← heq.mvfderiv_eq] at hinv_eq
    have hinvx : (D x)⁻¹ = Dinv x := Matrix.inv_eq_right_inv (hDDinv_prod x hxU)
    simp only [dDinv, dD, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    rw [hinv_eq, hinvx]
  have hdL_eq : ∀ v : TangentSpace I x, dL x ![v] = Dinv x * dD x ![v] := fun v ↦ by
    simp only [dL, dD, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact mvfderiv_diagBranchLog θ Λ x (fun n ↦ (hΛ n x).mdifferentiableAt (by norm_num))
      (hcut x hxU) v
  have hAg_x : ∀ v : TangentSpace I x,
      maurerCartanForm I g x ![v] =
        γM x * (Dinv x * A x ![v] * D x - A x ![v] + Dinv x * dD x ![v]) * star (γM x) := by
    intro v
    have hdD_x : dD x ![v] = mvfderiv I D x v := by
      simp only [dD, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    rw [hdD_x]
    exact maurerCartanForm_conj_diag_unitary hU hxU hg_eq
      ((hγ x).mdifferentiableAt (by norm_num)) hD_md (hΛ_ne x hxU) v
  have hsmul_md : ∀ (c : ℝ) (φ : TauCeti.RoughForm I M ℂ 2),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℂ))
        (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℂ) y (φ y)) x →
      DifferentiableWithinAt ℝ ((c • φ).inChartAt x) (Set.range I) (extChartAt I x x) := by
    intro c φ hφ; rw [TauCeti.RoughForm.inChartAt_smul]
    exact (φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ).const_smul c
  have hAD_md := mdifferentiableAt_matWedge hA_md hD0_md
  have hADinv_md := mdifferentiableAt_matWedge hA_md hDinv0_md
  have hAA_md := mdifferentiableAt_matWedge hA_md hA_md
  have hd_add : TauCeti.mextDeriv (twoFormB I θ γ Λ) x =
      TauCeti.mextDeriv (twoFormQ I γ Λ) x + TauCeti.mextDeriv (twoFormR I θ γ Λ) x :=
    TauCeti.mextDeriv_add
      (hsmul_md (1 / (4 * Real.pi)) _
        (mdifferentiableAt_trForm (mdifferentiableAt_matWedge hAD_md hADinv_md)))
      (hsmul_md (1 / (2 * Real.pi)) _
        (mdifferentiableAt_trForm (mdifferentiableAt_matWedge hL0_md hAA_md)))
  have hdAA_x : TauCeti.mextDeriv (matWedge A A) x = 0 := by
    ext v; rw [mextDeriv_matWedge_at hA_md hA_md v, hdA, matWedge_neg_left, matWedge_neg_right]
    have ha := matWedge_assoc A A A x v
    have h1 : (-matWedge (matWedge A A) A) x
        (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) =
        -matWedge (matWedge A A) A x v := rfl
    have h2 : (-1 : ℝ) ^ 1 • (-matWedge A (matWedge A A)) x
        (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) =
        matWedge (matWedge A A) A x v := by
      simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, smul_neg]; norm_num
      exact ha.symm
    rw [h1, h2, neg_add_cancel]; rfl
  have hdAD_x : ∀ a b : TangentSpace I x,
      TauCeti.mextDeriv (matWedge A (TauCeti.RoughForm.ofFunction I D)) x ![a, b] =
        -(A x ![a] * A x ![b] - A x ![b] * A x ![a]) * D x -
          (A x ![a] * dD x ![b] - A x ![b] * dD x ![a]) := by
    intro a b
    rw [mextDeriv_matWedge_at hA_md hD0_md ![a, b], hdA]
    simp only [matWedge_apply_zero_right, TauCeti.RoughForm.ofFunction_apply,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply, pow_one, neg_smul, one_smul,
      Function.comp_def, Fin.cast_eq_self, matWedge_apply_one_one]
    noncomm_ring
  have hdADinv_x : ∀ a b : TangentSpace I x,
      TauCeti.mextDeriv (matWedge A (TauCeti.RoughForm.ofFunction I Dinv)) x ![a, b] =
        -(A x ![a] * A x ![b] - A x ![b] * A x ![a]) * Dinv x -
          (A x ![a] * dDinv x ![b] - A x ![b] * dDinv x ![a]) := by
    intro a b
    rw [mextDeriv_matWedge_at hA_md hDinv0_md ![a, b], hdA]
    simp only [matWedge_apply_zero_right, TauCeti.RoughForm.ofFunction_apply,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply, pow_one, neg_smul, one_smul,
      Function.comp_def, Fin.cast_eq_self, matWedge_apply_one_one]
    noncomm_ring
  apply ContinuousAlternatingMap.ext; intro u
  have hu : u = ![u 0, u 1, u 2] := funext fun i ↦ by fin_cases i <;> rfl
  have heta3 : (fun x_1 ↦ ![u 0, u 1, u 2] x_1) = ![u 0, u 1, u 2] := rfl
  rw [hu, hd_add, ContinuousAlternatingMap.add_apply, twoFormQ_def, twoFormR_def,
    TauCeti.mextDeriv_smul, TauCeti.mextDeriv_smul, Pi.smul_apply, Pi.smul_apply,
    mextDeriv_trForm_at (mdifferentiableAt_matWedge hAD_md hADinv_md),
    mextDeriv_trForm_at (mdifferentiableAt_matWedge hL0_md hAA_md),
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    trForm_apply, trForm_apply, windingThreeForm_apply,
    mextDeriv_matWedge_at hAD_md hADinv_md ![u 0, u 1, u 2],
    mextDeriv_matWedge_at hL0_md hAA_md ![u 0, u 1, u 2],
    matWedge_apply_zero_left, hdAA_x]
  simp only [Nat.add_zero, Function.comp_def, Fin.cast_eq_self,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, heta3, mul_zero, smul_zero, add_zero]
  have h1 := matWedge_apply_two_one
    (TauCeti.mextDeriv (matWedge A (TauCeti.RoughForm.ofFunction I D)))
    (matWedge A (TauCeti.RoughForm.ofFunction I Dinv)) x (u 0) (u 1) (u 2)
  have h2 := matWedge_apply_one_two
    (matWedge A (TauCeti.RoughForm.ofFunction I D))
    (TauCeti.mextDeriv (matWedge A (TauCeti.RoughForm.ofFunction I Dinv))) x (u 0) (u 1) (u 2)
  have h3 := matWedge_apply_one_two
    (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I L)) (matWedge A A) x (u 0) (u 1) (u 2)
  simp only [h1, h2, h3]
  have hdL_eq' : ∀ v : TangentSpace I x,
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I L) x) ![v] = Dinv x * (dD x) ![v] := hdL_eq
  simp only [matWedge_apply_zero_right, TauCeti.RoughForm.ofFunction_apply,
    matWedge_apply_one_one, hdAD_x, hdADinv_x, hdDinv_eq, hdL_eq', pow_one, neg_smul, one_smul]
  rw [matWedge_apply_two_one, matWedge_apply_one_one, matWedge_apply_one_one,
    matWedge_apply_one_one, hAg_x (u 0), hAg_x (u 1), hAg_x (u 2)]
  set X₀ := Dinv x * A x ![u 0] * D x - A x ![u 0] + Dinv x * dD x ![u 0]
  set X₁ := Dinv x * A x ![u 1] * D x - A x ![u 1] + Dinv x * dD x ![u 1]
  set X₂ := Dinv x * A x ![u 2] * D x - A x ![u 2] + Dinv x * dD x ![u 2]
  rw [trace_threeForm_conj_unitary (γ x) X₀ X₁ X₂]
  have hdiag_dD : ∀ v : TangentSpace I x,
      dD x ![v] = Matrix.diagonal (fun n ↦ mvfderiv I (fun y ↦ Λ y n) x v) := fun v ↦ by
    simp only [dD, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact mvfderiv_diagonal Λ x (fun n ↦ (hΛ n x).mdifferentiableAt (by norm_num)) v
  have hZ_diag : ∀ v : TangentSpace I x, ∃ z : Fin N → ℂ, Dinv x * dD x ![v] = Matrix.diagonal z :=
    fun v ↦ ⟨fun n ↦ (Λ x n)⁻¹ * mvfderiv I (fun y ↦ Λ y n) x v, by
      rw [hdiag_dD v]; exact Matrix.diagonal_mul_diagonal _ _⟩
  have hdiag_comm : ∀ (a b : Fin N → ℂ), Commute (Matrix.diagonal a) (Matrix.diagonal b) :=
    fun a b ↦ by
      rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext n; exact mul_comm _ _
  obtain ⟨z₀, hz₀⟩ := hZ_diag (u 0)
  obtain ⟨z₁, hz₁⟩ := hZ_diag (u 1)
  obtain ⟨z₂, hz₂⟩ := hZ_diag (u 2)
  have hdD_Z : ∀ v : TangentSpace I x, dD x ![v] = D x * (Dinv x * dD x ![v]) := fun v ↦ by
    rw [← mul_assoc, hDDinv_prod x hxU, one_mul]
  have hdDinv_Z : ∀ v : TangentSpace I x,
      -Dinv x * dD x ![v] * Dinv x = -((Dinv x * dD x ![v]) * Dinv x) := fun v ↦ by
    simp only [neg_mul, mul_assoc]
  have halg := trace_threeForm_algebra (D x) (Dinv x) (A x ![u 0]) (A x ![u 1]) (A x ![u 2])
    (Dinv x * dD x ![u 0]) (Dinv x * dD x ![u 1]) (Dinv x * dD x ![u 2]) (hDDinv_prod x hxU)
    (fun i ↦ by fin_cases i <;> simp only [hz₀, hz₁, hz₂] <;> exact hdiag_comm _ _)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [hz₀, hz₁, hz₂] <;> exact hdiag_comm _ _)
  rw [hdDinv_Z (u 0), hdDinv_Z (u 1), hdDinv_Z (u 2), hdD_Z (u 0), hdD_Z (u 1), hdD_Z (u 2)]
  simp only [← mul_assoc (Dinv x) (D x), hDinvD_prod x hxU, one_mul]
  convert halg using 4; noncomm_ring


end FormsOnManifolds

end Papers.arxiv_2403_05291

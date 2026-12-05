module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05446.MainTheorem
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Examples: ReLU Networks and Permutation-Invariant Matrix Representations

This module formalizes the ReLU neural network remark and Example 1 of Section 1.3 in Balan,
Tsoukanis, and Wellershoff, *Stability of sorting based embeddings* (`arXiv:2410.05446`), in Lean
with standard axioms:

1. **ReLU neural network counterexample**: uses `NeuralNetwork.ANN` and `NeuralNetwork.relu`
   (via `annEuclidEval`), defines the piecewise affine maps `reluCounterexample : ℝ → ℝ²` and
   `reluCounterexampleExt : ℝᵈ → ℝᵈ⁺¹`, shows both are injective yet fail the lower Lipschitz
   condition, explicitly realizes both as depth-2 ReLU networks `reluCounterexampleANN`
   (`[1, 3, 2]`) and `reluCounterexampleExtANN d hd` (`[d, 2 * d + 1, d + 1]`), and deduces
   `exists_injective_reluANN_not_lower_lipschitz`.
2. **Permutation-invariant matrix embeddings**: equips `Matrix (Fin m) (Fin n) ℝ` directly with
   the Frobenius inner product and the scoped isometric row-permutation action `MatrixRowPerm` of
   `S_m` (`MatrixRowPerm.matrixRowPerm_smul_def`, `MatrixRowPerm.matrixRowPerm_smul_apply`),
   defines `permInvariantEmbedding A B X = diag(Bᵀ sort(XA))`, realizes it directly via
   `sortEmbedding` on `Matrix (Fin m) (Fin n) ℝ` for positive `m`, deduces the upper Lipschitz
   bound from `norm_sortEmbedding_sub_le` (`permInvariantEmbedding_upper_lipschitz_of_prop`) and
   the explicit Frobenius upper bound (`norm_permInvariantEmbedding_sub_le`), proves orbit
   separation is equivalent to `SatisfiesBiLipschitz` and the Frobenius orbital bi-Lipschitz
   condition, and gives an explicit non-degenerate witness (`example1_nondegenerate_witness`).

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* Section 1.3 (ReLU Remark): `annEuclidEval`, `reluCounterexample`, `reluCounterexampleExt`,
  `reluCounterexample_injective`, `reluCounterexampleExt_injective`,
  `reluCounterexample_not_lower_lipschitz`, `reluCounterexampleExt_not_lower_lipschitz`,
  `reluCounterexampleANN`, `reluCounterexampleANN_realize`, `reluCounterexampleExtANN`,
  `reluCounterexampleExtANN_realize`, `exists_injective_reluANN_not_lower_lipschitz`,
  `exists_injective_reluANN_not_biLipschitz`.
* Section 1.3 (Example 1, permutation-invariant representations): `MatrixRowPerm`,
  `MatrixRowPerm.matrixRowPerm_smul_def`, `MatrixRowPerm.matrixRowPerm_smul_apply`,
  `colDecSort`, `permInvariantEmbedding`, `permFinEquiv`,
  `permInvariantEmbedding_eq_sortEmbedding`, `permInvariantEmbedding_upper_lipschitz_of_prop`,
  `norm_permInvariantEmbedding_sub_le`,
  `permInvariantEmbedding_separatesOrbits_iff_satisfiesBiLipschitz`,
  `permInvariantEmbedding_separatesOrbits_iff_biLipschitz`, `example1_nondegenerate_witness`.

## Formalization notes

None for the statements formalized in this module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open Finset Function PaperLib

namespace Papers.arxiv_2410_05446

/-! ### 1. ReLU Neural Networks Remark -/

section ReLUNetworks

/-- Evaluates a `NeuralNetwork.ANN` with ReLU activation `NeuralNetwork.relu` on
`EuclideanSpace ℝ (Fin d₀)`. -/
noncomputable def annEuclidEval (Φ : NeuralNetwork.ANN) {d₀ d₁ : ℕ}
    (hin : Φ.inDim = d₀) (hout : Φ.outDim = d₁)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp)

theorem annEuclidEval_def (Φ : NeuralNetwork.ANN) {d₀ d₁ : ℕ}
    (hin : Φ.inDim = d₀) (hout : Φ.outDim = d₁)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    annEuclidEval Φ hin hout x =
      WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp) := rfl

@[simp, grind =]
theorem annEuclidEval_apply (Φ : NeuralNetwork.ANN) {d₀ d₁ : ℕ}
    (hin : Φ.inDim = d₀) (hout : Φ.outDim = d₁)
    (x : EuclideanSpace ℝ (Fin d₀)) (i : Fin d₁) :
    annEuclidEval Φ hin hout x i = Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp i := rfl

/-- The piecewise affine counterexample $f : \mathbb{R} \to \mathbb{R}^2$ sending $x < -1$ to
$(-1, -(x+1))$, $-1 \le x \le 1$ to $(x, 0)$, and $1 < x$ to $(1, x - 1)$. -/
noncomputable def reluCounterexample (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => if x < -1 then -1 else if x ≤ 1 then x else 1
    | 1 => if x < -1 then -(x + 1) else if x ≤ 1 then 0 else x - 1

theorem reluCounterexample_def (x : ℝ) :
    reluCounterexample x = WithLp.toLp 2 fun i ↦ match i with
      | 0 => if x < -1 then -1 else if x ≤ 1 then x else 1
      | 1 => if x < -1 then -(x + 1) else if x ≤ 1 then 0 else x - 1 := rfl

@[simp, grind =]
theorem reluCounterexample_apply_zero (x : ℝ) :
    reluCounterexample x 0 = if x < -1 then -1 else if x ≤ 1 then x else 1 := rfl

@[simp, grind =]
theorem reluCounterexample_apply_one (x : ℝ) :
    reluCounterexample x 1 = if x < -1 then -(x + 1) else if x ≤ 1 then 0 else x - 1 := rfl

/-- The higher-dimensional extension $f_d : \mathbb{R}^d \to \mathbb{R}^{d+1}$ for $d \ge 1$,
applying `reluCounterexample` to the first coordinate and preserving the remaining $d - 1$
coordinates. -/
noncomputable def reluCounterexampleExt (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then reluCounterexample (x ⟨0, hd⟩) 0
    else if i.val = 1 then reluCounterexample (x ⟨0, hd⟩) 1
    else x ⟨i.val - 1, by omega⟩

theorem reluCounterexampleExt_def (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    reluCounterexampleExt d hd x = WithLp.toLp 2 fun i ↦
      if i.val = 0 then reluCounterexample (x ⟨0, hd⟩) 0
      else if i.val = 1 then reluCounterexample (x ⟨0, hd⟩) 1
      else x ⟨i.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem reluCounterexampleExt_apply (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    reluCounterexampleExt d hd x i =
      if i.val = 0 then reluCounterexample (x ⟨0, hd⟩) 0
      else if i.val = 1 then reluCounterexample (x ⟨0, hd⟩) 1
      else x ⟨i.val - 1, by omega⟩ := rfl

/-- `reluCounterexample` is injective on `ℝ`. -/
theorem reluCounterexample_injective : Function.Injective reluCounterexample := by
  intro x y hxy
  have h0 : reluCounterexample x 0 = reluCounterexample y 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have h1 : reluCounterexample x 1 = reluCounterexample y 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  simp only [reluCounterexample_apply_zero] at h0
  simp only [reluCounterexample_apply_one] at h1
  split_ifs at h0 h1 <;> linarith

/-- `reluCounterexampleExt d hd` is injective on `ℝ^d` for every `d ≥ 1`. -/
theorem reluCounterexampleExt_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (reluCounterexampleExt d hd) := by
  intro x y hxy
  have hf0 : reluCounterexample (x ⟨0, hd⟩) = reluCounterexample (y ⟨0, hd⟩) := by
    ext i
    fin_cases i
    · simpa [reluCounterexampleExt_def] using
        congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨0, by omega⟩) hxy
    · simpa [reluCounterexampleExt_def] using
        congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨1, by omega⟩) hxy
  have hx0 : x ⟨0, hd⟩ = y ⟨0, hd⟩ := reluCounterexample_injective hf0
  ext i
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · exact (congrArg x (Fin.ext hi0)).trans (hx0.trans (congrArg y (Fin.ext hi0.symm)))
  · have hstep :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨i.val + 1, by omega⟩) hxy
    simpa [reluCounterexampleExt_def, hi0, Nat.add_eq_zero_iff] using hstep

/-- `reluCounterexample` fails to be lower Lipschitz continuous. -/
theorem reluCounterexample_not_lower_lipschitz :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℝ, c * dist x y ≤ dist (reluCounterexample x) (reluCounterexample y) := by
  rintro ⟨c, hc, hbound⟩
  let x : ℝ := max 2 (2 / c)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hnx : -x < -1 := by linarith
  have hle_dist : dist (reluCounterexample x) (reluCounterexample (-x)) ≤ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h0 : (reluCounterexample x - reluCounterexample (-x)) 0 = 2 := by
      simp only [PiLp.sub_apply, reluCounterexample_apply_zero,
        show ¬ x < -1 by linarith, ↓reduceIte, hx1.not_ge, hnx]
      norm_num
    have h1 : (reluCounterexample x - reluCounterexample (-x)) 1 = 0 := by
      simp only [PiLp.sub_apply, reluCounterexample_apply_one,
        show ¬ x < -1 by linarith, ↓reduceIte, hx1.not_ge, hnx]
      ring
    rw [h0, h1]; norm_num
  have hdist_x : dist x (-x) = 2 * x := by
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  have hmul := hbound x (-x)
  rw [hdist_x] at hmul
  have h2c : 2 ≤ c * x := (div_le_iff₀ hc).mp (le_max_right 2 (2 / c)) |>.trans_eq (mul_comm _ _)
  linarith

/-- `reluCounterexampleExt d hd` fails to be lower Lipschitz continuous for every `d ≥ 1`. -/
theorem reluCounterexampleExt_not_lower_lipschitz {d : ℕ} (hd : 0 < d) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        c * dist x y ≤ dist (reluCounterexampleExt d hd x) (reluCounterexampleExt d hd y) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rintro ⟨c, hc, hbound⟩
  apply reluCounterexample_not_lower_lipschitz
  refine ⟨c, hc, fun x y ↦ ?_⟩
  let vx : EuclideanSpace ℝ (Fin (d' + 1)) := EuclideanSpace.single 0 x
  let vy : EuclideanSpace ℝ (Fin (d' + 1)) := EuclideanSpace.single 0 y
  have hdom : dist vx vy = dist x y := by simp [vx, vy]
  have hcod : dist (reluCounterexampleExt (d' + 1) hd vx)
      (reluCounterexampleExt (d' + 1) hd vy) =
      dist (reluCounterexample x) (reluCounterexample y) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_two]
    have hzero : ∀ i : Fin d',
        ‖(reluCounterexampleExt (d' + 1) hd vx -
          reluCounterexampleExt (d' + 1) hd vy) i.succ.succ‖ ^ 2 = 0 := fun i ↦ by
      simp [reluCounterexampleExt_def, vx, vy, PiLp.single_apply]
    have h0 : ‖(reluCounterexampleExt (d' + 1) hd vx -
        reluCounterexampleExt (d' + 1) hd vy) 0‖ ^ 2 =
        ‖(reluCounterexample x - reluCounterexample y) 0‖ ^ 2 := by
      simp [reluCounterexampleExt_def, vx, vy]
    have h1 : ‖(reluCounterexampleExt (d' + 1) hd vx -
        reluCounterexampleExt (d' + 1) hd vy) (0 : Fin (d' + 1)).succ‖ ^ 2 =
        ‖(reluCounterexample x - reluCounterexample y) 1‖ ^ 2 := by
      simp [reluCounterexampleExt_def, vx, vy]
    rw [Finset.sum_eq_zero (fun i _ ↦ hzero i), add_zero, h0, h1]
  simpa only [hdom, hcod] using hbound vx vy

/-- Explicit depth-2 ReLU `NeuralNetwork.ANN` with architecture `[1, 3, 2]` implementing
`reluCounterexample`. -/
def reluCounterexampleANN : NeuralNetwork.ANN :=
  let L₁ : NeuralNetwork.AffineLayer 1 3 :=
    { weight := Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => 1 | 2 => -1
      bias := fun i ↦ match i with | 0 => 1 | 1 => -1 | 2 => -1 }
  let L₂ : NeuralNetwork.AffineLayer 3 2 :=
    { weight := Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 1
      bias := fun i ↦ match i with | 0 => -1 | 1 => 0 }
  ⟨1, 2, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

@[simp, grind =] theorem inDim_reluCounterexampleANN : reluCounterexampleANN.inDim = 1 := rfl
@[simp, grind =] theorem outDim_reluCounterexampleANN : reluCounterexampleANN.outDim = 2 := rfl
@[simp, grind =] theorem length_reluCounterexampleANN : reluCounterexampleANN.length = 2 := rfl
@[simp, grind =]
theorem dims_reluCounterexampleANN : reluCounterexampleANN.dims = [1, 3, 2] := rfl

theorem hasPosDims_reluCounterexampleANN : reluCounterexampleANN.HasPosDims := by
  simp [NeuralNetwork.ANN.hasPosDims_def]

/-- `reluCounterexampleANN` agrees pointwise with `reluCounterexample`. -/
theorem reluCounterexampleANN_realize (x : ℝ) :
    annEuclidEval reluCounterexampleANN rfl rfl (WithLp.toLp 2 ![x]) = reluCounterexample x := by
  ext i
  fin_cases i
  · change annEuclidEval reluCounterexampleANN rfl rfl (WithLp.toLp 2 ![x]) (0 : Fin 2) =
      reluCounterexample x (0 : Fin 2)
    simp only [annEuclidEval_apply, NeuralNetwork.ANN.realizeAt_rfl, reluCounterexampleANN,
      NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_fin_one,
      reluCounterexample_apply_zero, max_def]
    split_ifs <;> linarith
  · change annEuclidEval reluCounterexampleANN rfl rfl (WithLp.toLp 2 ![x]) (1 : Fin 2) =
      reluCounterexample x (1 : Fin 2)
    simp only [annEuclidEval_apply, NeuralNetwork.ANN.realizeAt_rfl, reluCounterexampleANN,
      NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_fin_one,
      reluCounterexample_apply_one, max_def]
    split_ifs <;> linarith

/-- Explicit depth-2 ReLU `NeuralNetwork.ANN` with architecture `[d, 2 * d + 1, d + 1]`
realizing `reluCounterexampleExt d hd` for `d ≥ 1`. -/
def reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) : NeuralNetwork.ANN :=
  let j₀ : Fin d := ⟨0, hd⟩
  let L₁ : NeuralNetwork.AffineLayer d (2 * d + 1) :=
    { weight := Matrix.of fun h j ↦
        if h.val = 0 then (if j = j₀ then 1 else 0)
        else if h.val = 1 then (if j = j₀ then 1 else 0)
        else if h.val = 2 then (if j = j₀ then -1 else 0)
        else if (h.val - 3) % 2 = 0 then (if j.val = (h.val - 3) / 2 + 1 then 1 else 0)
        else (if j.val = (h.val - 3) / 2 + 1 then -1 else 0)
      bias := fun h ↦
        if h.val = 0 then 1 else if h.val = 1 then -1 else if h.val = 2 then -1 else 0 }
  let L₂ : NeuralNetwork.AffineLayer (2 * d + 1) (d + 1) :=
    { weight := Matrix.of fun i h ↦
        if i.val = 0 then (if h.val = 0 then 1 else if h.val = 1 then -1 else 0)
        else if i.val = 1 then (if h.val = 1 then 1 else if h.val = 2 then 1 else 0)
        else (if h.val = 2 * i.val - 1 then 1 else if h.val = 2 * i.val then -1 else 0)
      bias := fun i ↦ if i.val = 0 then -1 else 0 }
  ⟨d, d + 1, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

@[simp, grind =]
theorem inDim_reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) :
    (reluCounterexampleExtANN d hd).inDim = d := rfl
@[simp, grind =]
theorem outDim_reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) :
    (reluCounterexampleExtANN d hd).outDim = d + 1 := rfl
@[simp, grind =]
theorem length_reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) :
    (reluCounterexampleExtANN d hd).length = 2 := rfl
@[simp, grind =]
theorem dims_reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) :
    (reluCounterexampleExtANN d hd).dims = [d, 2 * d + 1, d + 1] := rfl

theorem hasPosDims_reluCounterexampleExtANN (d : ℕ) (hd : 0 < d) :
    (reluCounterexampleExtANN d hd).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_reluCounterexampleExtANN]
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega

private noncomputable def extPreAct (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (h : Fin (2 * d + 1)) : ℝ :=
  (∑ j : Fin d,
    (if h.val = 0 then (if j = ⟨0, hd⟩ then 1 else 0)
     else if h.val = 1 then (if j = ⟨0, hd⟩ then 1 else 0)
     else if h.val = 2 then (if j = ⟨0, hd⟩ then -1 else 0)
     else if (h.val - 3) % 2 = 0 then (if j.val = (h.val - 3) / 2 + 1 then 1 else 0)
     else (if j.val = (h.val - 3) / 2 + 1 then -1 else 0)) * x j) +
  (if h.val = 0 then 1 else if h.val = 1 then -1 else if h.val = 2 then -1 else 0)

private lemma sum_fin_val_mul {d : ℕ} (k : ℕ) (hk : k < d) (c : ℝ) (x : Fin d → ℝ) :
    (∑ j : Fin d, (if j.val = k then c else 0) * x j) = c * x ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)
    (fun j _ hj ↦ by
      have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
      simp only [hne, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (⟨k, hk⟩ : Fin d)) h)]
  simp only [↓reduceIte]

private lemma extPreAct_zero (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    extPreAct d hd x ⟨0, by omega⟩ = x ⟨0, hd⟩ + 1 := by
  unfold extPreAct
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)
    (fun _ _ hj ↦ by simp only [hj, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) h)]
  simp only [↓reduceIte, one_mul]

private lemma extPreAct_one (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    extPreAct d hd x ⟨1, by omega⟩ = x ⟨0, hd⟩ - 1 := by
  unfold extPreAct
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)
    (fun _ _ hj ↦ by simp only [hj, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) h)]
  simp only [↓reduceIte, one_mul, sub_eq_add_neg]

private lemma extPreAct_two (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    extPreAct d hd x ⟨2, by omega⟩ = -x ⟨0, hd⟩ - 1 := by
  unfold extPreAct
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)
    (fun _ _ hj ↦ by simp only [hj, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) h)]
  simp only [↓reduceIte, neg_one_mul, sub_eq_add_neg]

private lemma extPreAct_odd (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 2 ≤ k) (hkd : k < d + 1) :
    extPreAct d hd x ⟨2 * k - 1, by omega⟩ = x ⟨k - 1, by omega⟩ := by
  unfold extPreAct
  simp only [show ¬ (2 * k - 1 = 0) by omega, show ¬ (2 * k - 1 = 1) by omega,
    show ¬ (2 * k - 1 = 2) by omega, show (2 * k - 1 - 3) % 2 = 0 by omega,
    show (2 * k - 1 - 3) / 2 + 1 = k - 1 by omega, ↓reduceIte, add_zero]
  exact (sum_fin_val_mul (k - 1) (by omega) 1 x).trans (one_mul _)

private lemma extPreAct_even (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 2 ≤ k) (hkd : k < d + 1) :
    extPreAct d hd x ⟨2 * k, by omega⟩ = -x ⟨k - 1, by omega⟩ := by
  unfold extPreAct
  simp only [show ¬ (2 * k = 0) by omega, show ¬ (2 * k = 1) by omega,
    show ¬ (2 * k = 2) by omega, show ¬ ((2 * k - 3) % 2 = 0) by omega,
    show (2 * k - 3) / 2 + 1 = k - 1 by omega, ↓reduceIte, add_zero]
  exact (sum_fin_val_mul (k - 1) (by omega) (-1) x).trans (neg_one_mul _)

private lemma sum_fin_two_eq {N : ℕ} (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (ca cb : ℝ) (f : Fin N → ℝ) :
    (∑ h : Fin N, (if h.val = a then ca else if h.val = b then cb else 0) * f h) =
      ca * f ⟨a, ha⟩ + cb * f ⟨b, hb⟩ := by
  have hne : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h ↦ hab (Fin.mk.inj h)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨a, ha⟩ : Fin N)),
    Finset.sum_eq_single ⟨b, hb⟩
      (fun x hx hxb ↦ by
        have hxa : x.val ≠ a := fun hv ↦ (Finset.ne_of_mem_erase hx) (Fin.ext hv)
        have hxb' : x.val ≠ b := fun hv ↦ hxb (Fin.ext hv)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxa),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxb'), zero_mul])
      (fun hb' ↦ absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hb')]
  simp only [hab.symm, ↓reduceIte]

/-- `reluCounterexampleExtANN d hd` agrees pointwise with `reluCounterexampleExt d hd`. -/
theorem reluCounterexampleExtANN_realize (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    annEuclidEval (reluCounterexampleExtANN d hd) rfl rfl x =
      reluCounterexampleExt d hd x := by
  refine PiLp.ext fun (i : Fin (d + 1)) ↦ ?_
  simp only [annEuclidEval_def, WithLp.ofLp_toLp, NeuralNetwork.ANN.realizeAt_rfl,
    reluCounterexampleExtANN, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change (∑ h : Fin (2 * d + 1),
    (if i.val = 0 then (if h.val = 0 then 1 else if h.val = 1 then -1 else 0)
     else if i.val = 1 then (if h.val = 1 then 1 else if h.val = 2 then 1 else 0)
     else (if h.val = 2 * i.val - 1 then 1 else if h.val = 2 * i.val then -1 else 0)) *
      NeuralNetwork.relu (extPreAct d hd x h)) + (if i.val = 0 then -1 else 0) =
    reluCounterexampleExt d hd x i
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · simp only [hi0, ↓reduceIte]
    rw [sum_fin_two_eq 0 1 (by omega) (by omega) (by omega) 1 (-1),
      extPreAct_zero, extPreAct_one]
    simp only [reluCounterexampleExt_apply, hi0, ↓reduceIte, reluCounterexample_apply_zero,
      NeuralNetwork.relu_def, max_def]
    split_ifs <;> linarith
  · rcases eq_or_ne i.val 1 with hi1 | hi1
    · simp only [hi1, Nat.one_ne_zero, ↓reduceIte]
      rw [sum_fin_two_eq 1 2 (by omega) (by omega) (by omega) 1 1,
        extPreAct_one, extPreAct_two]
      simp only [reluCounterexampleExt_apply, hi1, Nat.one_ne_zero, ↓reduceIte,
        reluCounterexample_apply_one, NeuralNetwork.relu_def, max_def]
      split_ifs <;> linarith
    · have hi2 : 2 ≤ i.val := by omega
      simp only [hi0, hi1, ↓reduceIte]
      rw [sum_fin_two_eq (2 * i.val - 1) (2 * i.val) (by omega) (by omega) (by omega) 1 (-1),
        extPreAct_odd d hd x hi2 i.isLt, extPreAct_even d hd x hi2 i.isLt]
      simp only [one_mul, neg_mul, ← sub_eq_add_neg, NeuralNetwork.relu_sub_relu_neg, add_zero,
        reluCounterexampleExt_apply, hi0, hi1, ↓reduceIte]

/-- There exists an injective depth-2 ReLU `NeuralNetwork.ANN` (both in dimension `ℝ¹ → ℝ²`
and in every dimension `ℝ^d → ℝ^{d+1}` for `d ≥ 1`) with strictly positive layer dimensions that
fails to be lower Lipschitz continuous (and hence fails to be bi-Lipschitz). -/
theorem exists_injective_reluANN_not_lower_lipschitz :
    (∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 2),
      Φ.length = 2 ∧ Φ.dims = [1, 3, 2] ∧ Φ.HasPosDims ∧
      Function.Injective (annEuclidEval Φ hin hout) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ x y : EuclideanSpace ℝ (Fin 1),
        c * dist x y ≤ dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y)) ∧
    (∀ {d : ℕ}, 0 < d →
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d + 1),
        Φ.length = 2 ∧ Φ.dims = [d, 2 * d + 1, d + 1] ∧ Φ.HasPosDims ∧
        Function.Injective (annEuclidEval Φ hin hout) ∧
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
          c * dist x y ≤ dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y)) := by
  refine ⟨⟨reluCounterexampleANN, rfl, rfl, length_reluCounterexampleANN,
    dims_reluCounterexampleANN, hasPosDims_reluCounterexampleANN, ?_, ?_⟩, fun {d} hd ↦ ?_⟩
  · intro x y hxy
    have hx : x = WithLp.toLp 2 ![x 0] := by ext i; fin_cases i; rfl
    have hy : y = WithLp.toLp 2 ![y 0] := by ext i; fin_cases i; rfl
    have hxy' : annEuclidEval reluCounterexampleANN rfl rfl (WithLp.toLp 2 ![x 0]) =
        annEuclidEval reluCounterexampleANN rfl rfl (WithLp.toLp 2 ![y 0]) :=
      (congrArg (annEuclidEval reluCounterexampleANN rfl rfl) hx.symm).trans
        (hxy.trans (congrArg (annEuclidEval reluCounterexampleANN rfl rfl) hy))
    have hrel : reluCounterexample (x 0) = reluCounterexample (y 0) :=
      (reluCounterexampleANN_realize (x 0)).symm.trans
        (hxy'.trans (reluCounterexampleANN_realize (y 0)))
    rw [hx, hy, reluCounterexample_injective hrel]
  · rintro ⟨c, hc, hbound⟩
    apply reluCounterexample_not_lower_lipschitz
    refine ⟨c, hc, fun x y ↦ ?_⟩
    have hdist : dist (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![y]) = dist x y := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq dist_nonneg]
    have h1 := hbound (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![y])
    rw [hdist] at h1
    refine h1.trans_eq ?_
    congr 1
    · exact reluCounterexampleANN_realize x
    · exact reluCounterexampleANN_realize y
  · refine ⟨reluCounterexampleExtANN d hd, rfl, rfl, length_reluCounterexampleExtANN d hd,
      dims_reluCounterexampleExtANN d hd, hasPosDims_reluCounterexampleExtANN d hd, ?_, ?_⟩
    · intro x y hxy
      exact reluCounterexampleExt_injective hd
        ((reluCounterexampleExtANN_realize d hd x).symm.trans
          (hxy.trans (reluCounterexampleExtANN_realize d hd y)))
    · intro h
      apply reluCounterexampleExt_not_lower_lipschitz hd
      rcases h with ⟨c, hc, hbound⟩
      refine ⟨c, hc, fun x y ↦ (hbound x y).trans_eq ?_⟩
      congr 1
      · exact reluCounterexampleExtANN_realize d hd x
      · exact reluCounterexampleExtANN_realize d hd y

/-- Corollary of `exists_injective_reluANN_not_lower_lipschitz`: there exists an injective
depth-2 ReLU `NeuralNetwork.ANN` (in `ℝ¹ → ℝ²` and in `ℝ^d → ℝ^{d+1}` for all `d ≥ 1`) with
strictly positive layer dimensions that fails to be bi-Lipschitz. -/
theorem exists_injective_reluANN_not_biLipschitz :
    (∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 2),
      Φ.length = 2 ∧ Φ.dims = [1, 3, 2] ∧ Φ.HasPosDims ∧
      Function.Injective (annEuclidEval Φ hin hout) ∧
      ¬ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x y : EuclideanSpace ℝ (Fin 1),
        c * dist x y ≤ dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y) ∧
        dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y) ≤ C * dist x y) ∧
    (∀ {d : ℕ}, 0 < d →
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d + 1),
        Φ.length = 2 ∧ Φ.dims = [d, 2 * d + 1, d + 1] ∧ Φ.HasPosDims ∧
        Function.Injective (annEuclidEval Φ hin hout) ∧
        ¬ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
          c * dist x y ≤ dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y) ∧
          dist (annEuclidEval Φ hin hout x) (annEuclidEval Φ hin hout y) ≤ C * dist x y) := by
  obtain ⟨⟨Φ₁, hin₁, hout₁, hlen₁, hdims₁, hpos₁, hinj₁, hnot₁⟩, h₂⟩ :=
    exists_injective_reluANN_not_lower_lipschitz
  refine ⟨⟨Φ₁, hin₁, hout₁, hlen₁, hdims₁, hpos₁, hinj₁, ?_⟩, fun {d} hd ↦ ?_⟩
  · rintro ⟨c, _, hc, _, hbound⟩
    exact hnot₁ ⟨c, hc, fun x y ↦ (hbound x y).1⟩
  · obtain ⟨Φd, hind, houtd, hlend, hdimsd, hposd, hinjd, hnotd⟩ := h₂ hd
    refine ⟨Φd, hind, houtd, hlend, hdimsd, hposd, hinjd, ?_⟩
    rintro ⟨c, _, hc, _, hbound⟩
    exact hnotd ⟨c, hc, fun x y ↦ (hbound x y).1⟩

end ReLUNetworks

/-! ### 2. Example 1: Permutation-Invariant Matrix Representations -/

section Example1PermutationMatrices

namespace MatrixRowPerm

open scoped Matrix.Norms.Frobenius

/-- Scoped row-permutation `SMul` of `Equiv.Perm (Fin m)` on `Matrix (Fin m) (Fin n) ℝ`
acting by left multiplication `P • X = Matrix.permMatrixHom (R := ℝ) P * X`. -/
scoped instance matrixRowPermSMul {m n : ℕ} :
    SMul (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ) where
  smul P X := Matrix.permMatrixHom (R := ℝ) P * X

theorem matrixRowPerm_smul_def {m n : ℕ} (P : Equiv.Perm (Fin m))
    (X : Matrix (Fin m) (Fin n) ℝ) :
    P • X = Matrix.permMatrixHom (R := ℝ) P * X := rfl

@[simp, grind =]
theorem matrixRowPerm_smul_apply {m n : ℕ} (P : Equiv.Perm (Fin m))
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (P • X) i j = X (P⁻¹ i) j := by
  have h := congr_fun (Matrix.permMatrix_mulVec (σ := P⁻¹) (R := ℝ) (v := fun r ↦ X r j)) i
  simpa only [matrixRowPerm_smul_def, Matrix.permMatrixHom_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Function.comp_apply] using h

/-- Scoped row-permutation `DistribMulAction` of `Equiv.Perm (Fin m)` on
`Matrix (Fin m) (Fin n) ℝ`. -/
scoped instance matrixRowPermDistribMulAction {m n : ℕ} :
    DistribMulAction (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ) where
  one_smul X := by ext i j; rw [matrixRowPerm_smul_apply]; rfl
  mul_smul P Q X := by
    ext i j; simp only [matrixRowPerm_smul_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  smul_zero P := by ext i j; rw [matrixRowPerm_smul_apply]; simp
  smul_add P X Y := by ext i j; simp only [matrixRowPerm_smul_apply, Matrix.add_apply]

/-- Scoped scalar commutativity for row permutation on `Matrix (Fin m) (Fin n) ℝ`. -/
scoped instance matrixRowPermSMulCommClass {m n : ℕ} :
    SMulCommClass ℝ (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ) where
  smul_comm r P X := by
    ext i j; simp only [matrixRowPerm_smul_apply, Matrix.smul_apply, smul_eq_mul]

private lemma frobenius_smul_eq {m n : ℕ} (r : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobeniusInnerProductSpace.toModule.toSMul.smul r X = r • X := by
  apply ext_inner_right ℝ
  intro B
  exact (real_inner_smul_left X B r).trans
    (by simpa [starRingEnd_apply, star_trivial] using (Matrix.frobenius_inner_smul_left r X B).symm)

/-- Scoped Frobenius `NormedSpace` instance on `Matrix (Fin m) (Fin n) ℝ` aligned with
`Matrix.frobeniusInnerProductSpace`. -/
noncomputable scoped instance matrixRowPermNormedSpace {m n : ℕ} :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  Matrix.frobeniusInnerProductSpace.toNormedSpace

/-- Scoped scalar commutativity for row permutation on `Matrix (Fin m) (Fin n) ℝ` under the
`Matrix.frobeniusInnerProductSpace` scalar action. -/
noncomputable scoped instance matrixRowPermFrobeniusSMulCommClass {m n : ℕ} :
    @SMulCommClass ℝ (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusInnerProductSpace.toModule.toSMul matrixRowPermSMul :=
  @SMulCommClass.mk ℝ (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ)
    Matrix.frobeniusInnerProductSpace.toModule.toSMul matrixRowPermSMul fun r P X ↦ by
      change Matrix.frobeniusInnerProductSpace.toModule.toSMul.smul r (P • X) =
        P • Matrix.frobeniusInnerProductSpace.toModule.toSMul.smul r X
      rw [frobenius_smul_eq, frobenius_smul_eq]
      exact smul_comm r P X

/-- Scoped `FiniteDimensional` instance on `Matrix (Fin m) (Fin n) ℝ` aligned with
`Matrix.frobeniusInnerProductSpace`. -/
noncomputable scoped instance matrixRowPermFiniteDimensional {m n : ℕ} :
    @Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toModule := by
  let _ : Module ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace.toModule
  refine Module.Finite.of_surjective
    ({ toFun := fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦ Matrix.of fun i j ↦ x (i, j)
       map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
       map_smul' := fun r x ↦ ?_ } :
      EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    fun A ↦ ⟨WithLp.toLp 2 fun p ↦ A p.1 p.2, Matrix.ext fun _ _ ↦ rfl⟩
  rw [RingHom.id_apply]
  change Matrix.of (fun i j ↦ (r • x) (i, j)) =
    Matrix.frobeniusInnerProductSpace.toModule.toSMul.smul r (Matrix.of fun i j ↦ x (i, j))
  rw [frobenius_smul_eq]
  ext i j
  rfl

/-- Scoped isometric row-permutation action of `Equiv.Perm (Fin m)` on
`Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius norm. -/
scoped instance matrixRowPermIsIsometricSMul {m n : ℕ} :
    IsIsometricSMul (Equiv.Perm (Fin m)) (Matrix (Fin m) (Fin n) ℝ) where
  isometry_smul P := Isometry.of_dist_eq fun X Y ↦ by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    rw [← @real_inner_self_eq_norm_sq (Matrix (Fin m) (Fin n) ℝ) _ _ (P • (X - Y)),
      ← @real_inner_self_eq_norm_sq (Matrix (Fin m) (Fin n) ℝ) _ _ (X - Y)]
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [matrixRowPerm_smul_apply]
    exact Equiv.sum_comp P⁻¹ fun i ↦ ∑ j : Fin n, (X - Y) i j * (X - Y) i j

end MatrixRowPerm

open scoped MatrixRowPerm

/-- Column-wise decreasing rearrangement of a matrix `M : Matrix (Fin m) (Fin D) ℝ`. -/
noncomputable def colDecSort {m D : ℕ} (M : Matrix (Fin m) (Fin D) ℝ) :
    Matrix (Fin m) (Fin D) ℝ :=
  Matrix.of fun i j ↦ TauCeti.decSort (fun r ↦ M r j) i

theorem colDecSort_def {m D : ℕ} (M : Matrix (Fin m) (Fin D) ℝ) :
    colDecSort M = Matrix.of fun i j ↦ TauCeti.decSort (fun r ↦ M r j) i := rfl

@[simp, grind =]
theorem colDecSort_apply {m D : ℕ} (M : Matrix (Fin m) (Fin D) ℝ) (i : Fin m) (j : Fin D) :
    colDecSort M i j = TauCeti.decSort (fun r ↦ M r j) i := rfl

/-- The permutation-invariant embedding
$\gamma_{A, B}(X) = \mathrm{diag}(B^\top \mathrm{sort}(X A))$ on $m \times n$ real matrices. -/
noncomputable def permInvariantEmbedding {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ (Bᵀ * colDecSort (X * A)) j j

theorem permInvariantEmbedding_def {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    permInvariantEmbedding A B X =
      WithLp.toLp 2 fun j ↦ (Bᵀ * colDecSort (X * A)) j j := rfl

@[simp, grind =]
theorem permInvariantEmbedding_apply {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin D) :
    permInvariantEmbedding A B X j =
      ∑ i : Fin m, B i j * TauCeti.decSort (fun r ↦ (X * A) r j) i := by
  simp [permInvariantEmbedding_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Canonical recursive enumeration `Fin (m!) ≃ Equiv.Perm (Fin m)` via
`Equiv.Perm.decomposeFin`. -/
noncomputable def permFinEquiv : (m : ℕ) → Fin (Nat.factorial m) ≃ Equiv.Perm (Fin m)
  | 0 =>
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ ⟨0, by decide⟩
      left_inv := fun i ↦ by
        have h : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt Nat.factorial_zero
        exact Fin.ext (by dsimp; omega)
      right_inv := fun σ ↦ Subsingleton.elim _ _ }
  | m + 1 =>
    (finCongr (Nat.factorial_succ m)).trans
      ((finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin (m + 1))) (permFinEquiv m))).trans
        Equiv.Perm.decomposeFin.symm)

private lemma permFinEquiv_succ_apply_zero (m : ℕ) (i : Fin (m + 1)) (q : Fin (Nat.factorial m)) :
    permFinEquiv (m + 1)
      (Fin.cast (Nat.factorial_succ m).symm (finProdFinEquiv (i, q))) 0 = i := by
  have hcast : finCongr (Nat.factorial_succ m)
      (Fin.cast (Nat.factorial_succ m).symm (finProdFinEquiv (i, q))) =
      finProdFinEquiv (i, q) := Fin.ext rfl
  simp [permFinEquiv, hcast]

private lemma decSort_permFinEquiv_comp_zero (m : ℕ) (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    TauCeti.decSort (fun p : Fin (Nat.factorial (m + 1)) ↦ y (permFinEquiv (m + 1) p 0))
      (Fin.cast (Nat.factorial_succ m).symm
        (finProdFinEquiv (i, ⟨0, Nat.factorial_pos m⟩))) =
      TauCeti.decSort y i := by
  let ψ : Fin (Nat.factorial (m + 1)) ≃ Fin (m + 1) × Fin (Nat.factorial m) :=
    (finCongr (Nat.factorial_succ m)).trans finProdFinEquiv.symm
  have hψ_fst_mono : ∀ ⦃a b : Fin (Nat.factorial (m + 1))⦄, a ≤ b → (ψ a).1 ≤ (ψ b).1 := by
    intro a b hab
    simp only [ψ, Equiv.trans_apply, finProdFinEquiv_symm_apply, finCongr_apply]
    exact Nat.div_le_div_right hab
  have hy_perm : ∀ p : Fin (Nat.factorial (m + 1)),
      y (permFinEquiv (m + 1) p 0) = y (ψ p).1 := fun p ↦ by
    have hcast_eq : p = Fin.cast (Nat.factorial_succ m).symm (finProdFinEquiv (ψ p)) := by
      apply Fin.ext
      simp only [ψ, Fin.val_cast, Equiv.trans_apply, finProdFinEquiv_symm_apply, finCongr_apply]
      change p.val = p.val % Nat.factorial m + Nat.factorial m * (p.val / Nat.factorial m)
      exact (Nat.mod_add_div p.val (Nat.factorial m)).symm
    conv_lhs => rw [hcast_eq, permFinEquiv_succ_apply_zero]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort y
  let w : Fin (Nat.factorial (m + 1)) → ℝ := fun p ↦ TauCeti.decSort y (ψ p).1
  let τ : Equiv.Perm (Fin (Nat.factorial (m + 1))) :=
    ψ.trans ((Equiv.prodCongr σ (Equiv.refl (Fin (Nat.factorial m)))).trans ψ.symm)
  have hw_anti : Antitone w := fun a b hab ↦ TauCeti.decSort_antitone y (hψ_fst_mono hab)
  have hw_eq : w = (fun p ↦ y (permFinEquiv (m + 1) p 0)) ∘ τ := by
    ext p; simp [w, hy_perm, τ, hσ]
  have hdec : TauCeti.decSort (fun p ↦ y (permFinEquiv (m + 1) p 0)) = w := by
    rw [← TauCeti.decSort_comp_perm _ τ, ← hw_eq, TauCeti.decSort_eq_self_of_antitone hw_anti]
  have harg : ψ (Fin.cast (Nat.factorial_succ m).symm
      (finProdFinEquiv (i, ⟨0, Nat.factorial_pos m⟩))) = (i, ⟨0, Nat.factorial_pos m⟩) := by
    have h1 : finCongr (Nat.factorial_succ m) (Fin.cast (Nat.factorial_succ m).symm
        (finProdFinEquiv (i, ⟨0, Nat.factorial_pos m⟩))) =
        finProdFinEquiv (i, ⟨0, Nat.factorial_pos m⟩) := Fin.ext rfl
    simp [ψ, h1]
  rw [hdec]; dsimp only [w]; rw [harg]

/-- For every `m ≥ 1`, `permInvariantEmbedding A B` is realized directly as `sortEmbedding` on
`V = Matrix (Fin m) (Fin n) ℝ` under the Frobenius inner product and the isometric
row-permutation action of `S_m`. -/
theorem permInvariantEmbedding_eq_sortEmbedding {m n D : ℕ} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    ∃ (α : Matrix (Fin (Nat.factorial m)) (Fin D) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
      (Φ : Fin D → Matrix (Fin m) (Fin n) ℝ),
      ∀ X : Matrix (Fin m) (Fin n) ℝ,
        permInvariantEmbedding A B X = sortEmbedding (permFinEquiv m) α Φ X := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let q₀ : Fin (Nat.factorial m₀) := ⟨0, Nat.factorial_pos m₀⟩
  let α : Matrix (Fin (Nat.factorial (m₀ + 1))) (Fin D) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    { toFun := fun C ↦ WithLp.toLp 2 fun j ↦
        ∑ i : Fin (m₀ + 1),
          B i j * C (Fin.cast (Nat.factorial_succ m₀).symm (finProdFinEquiv (i, q₀))) j
      map_add' := fun C₁ C₂ ↦ by
        ext j
        simp only [PiLp.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r C ↦ by
        ext j
        simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  let Φ : Fin D → Matrix (Fin (m₀ + 1)) (Fin n) ℝ := fun j ↦
    Matrix.of fun r k ↦ if r = 0 then A k j else 0
  refine ⟨α, Φ, fun X ↦ ?_⟩
  ext j
  simp only [permInvariantEmbedding_apply, sortEmbedding_def, LinearMap.coe_mk, AddHom.coe_mk,
    α, sortedCoorbits_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (B i j * ·) ?_
  have hcoorb : (coorbit (permFinEquiv (m₀ + 1)) (Φ j) X).ofLp =
      fun p ↦ (X * A) (permFinEquiv (m₀ + 1) p 0) j := by
    ext p
    rw [coorbit_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [MatrixRowPerm.matrixRowPerm_smul_apply, Φ, Matrix.of_apply]
    have hsum : ∀ k : Fin n,
        ∑ r : Fin (m₀ + 1),
          X r k * (if (permFinEquiv (m₀ + 1) p)⁻¹ r = 0 then A k j else 0) =
          X (permFinEquiv (m₀ + 1) p 0) k * A k j := fun k ↦ by
      rw [Finset.sum_eq_single (permFinEquiv (m₀ + 1) p 0)]
      · simp
      · intro r _ hr
        have h0 : ((permFinEquiv (m₀ + 1) p)⁻¹ r = 0) = False :=
          eq_false fun h ↦ hr ((Equiv.symm_apply_eq _).mp h)
        simp only [h0, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_comm]
    simpa [Matrix.mul_apply] using Finset.sum_congr rfl fun k _ ↦ hsum k
  rw [hcoorb]
  exact (decSort_permFinEquiv_comp_zero m₀ (fun r ↦ (X * A) r j) i).symm

/-- **Example 1 (upper Lipschitz bound via Proposition 4)**: for every `m ≥ 1`, realizing
`permInvariantEmbedding A B` as `sortEmbedding (permFinEquiv m) α Φ` yields the orbital upper
Lipschitz constant `frobeniusOpNorm α * ‖collectionCoorbits (permFinEquiv m) Φ‖`. -/
theorem permInvariantEmbedding_upper_lipschitz_of_prop {m n D : ℕ} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    ∃ (α : Matrix (Fin (Nat.factorial m)) (Fin D) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
      (Φ : Fin D → Matrix (Fin m) (Fin n) ℝ),
      permInvariantEmbedding A B = sortEmbedding (permFinEquiv m) α Φ ∧
      ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
        ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ≤
          frobeniusOpNorm α * ‖collectionCoorbits (permFinEquiv m) Φ‖ *
            MulAction.orbitDist (Equiv.Perm (Fin m))
              (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin m)) _) X)
              (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin m)) _) Y) := by
  obtain ⟨α, Φ, hcompat⟩ := permInvariantEmbedding_eq_sortEmbedding hm A B
  refine ⟨α, Φ, funext hcompat, fun X Y ↦ ?_⟩
  rw [hcompat X, hcompat Y]
  exact norm_sortEmbedding_sub_le (permFinEquiv m) α Φ X Y

private lemma permInvariantEmbedding_smul {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (P : Equiv.Perm (Fin m)) (Y : Matrix (Fin m) (Fin n) ℝ) :
    permInvariantEmbedding A B (P • Y) = permInvariantEmbedding A B Y := by
  ext j
  simp only [permInvariantEmbedding_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (B i j * ·) ?_
  have hcol : (fun r ↦ ((P • Y) * A) r j) = (fun r ↦ (Y * A) r j) ∘ (P⁻¹ : Equiv.Perm (Fin m)) := by
    ext r
    simp only [Function.comp_apply, Matrix.mul_apply, MatrixRowPerm.matrixRowPerm_smul_apply]
  rw [hcol, TauCeti.decSort_comp_perm]

private lemma norm_permInvariantEmbedding_sub_le_norm_sub {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (X Z : Matrix (Fin m) (Fin n) ℝ) :
    ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Z‖ ≤
      ‖B‖ * ‖A‖ * ‖X - Z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg A)) (norm_nonneg (X - Z)))
    two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow]
  have hBsq : ‖B‖ ^ 2 = ∑ j : Fin D, ∑ i : Fin m, B i j ^ 2 := by
    have hB0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin D, B i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ‖B‖ ^ 2 = ‖frobEquiv m D B‖ ^ 2 := by rw [norm_frobEquiv]
      _ = (√(∑ i : Fin m, ∑ j : Fin D, B i j ^ 2)) ^ 2 := by rw [norm_frobEquiv_eq_sqrt]
      _ = ∑ i : Fin m, ∑ j : Fin D, B i j ^ 2 := Real.sq_sqrt hB0
      _ = ∑ j : Fin D, ∑ i : Fin m, B i j ^ 2 := Finset.sum_comm
  have hMsq : ‖(X - Z) * A‖ ^ 2 =
      ∑ j : Fin D, ∑ i : Fin m, ((X * A) i j - (Z * A) i j) ^ 2 := by
    have hM0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin D, ((X - Z) * A) i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ‖(X - Z) * A‖ ^ 2 = ‖frobEquiv m D ((X - Z) * A)‖ ^ 2 := by rw [norm_frobEquiv]
      _ = (√(∑ i : Fin m, ∑ j : Fin D, ((X - Z) * A) i j ^ 2)) ^ 2 := by
          rw [norm_frobEquiv_eq_sqrt]
      _ = ∑ i : Fin m, ∑ j : Fin D, ((X - Z) * A) i j ^ 2 := Real.sq_sqrt hM0
      _ = ∑ j : Fin D, ∑ i : Fin m, ((X - Z) * A) i j ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin D, ∑ i : Fin m, ((X * A) i j - (Z * A) i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.sub_mul, Matrix.sub_apply]
  calc
    ∑ j : Fin D, ‖(permInvariantEmbedding A B X - permInvariantEmbedding A B Z) j‖ ^ 2
      = ∑ j : Fin D,
          (∑ i : Fin m, B i j *
            (TauCeti.decSort (fun r ↦ (X * A) r j) i -
              TauCeti.decSort (fun r ↦ (Z * A) r j) i)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PiLp.sub_apply, permInvariantEmbedding_apply, permInvariantEmbedding_apply,
          ← Finset.sum_sub_distrib, Real.norm_eq_abs, sq_abs]
        refine congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
        ring
    _ ≤ ∑ j : Fin D,
          (∑ i : Fin m, B i j ^ 2) *
            ∑ i : Fin m,
              (TauCeti.decSort (fun r ↦ (X * A) r j) i -
                TauCeti.decSort (fun r ↦ (Z * A) r j) i) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ ∑ j : Fin D,
          ‖B‖ ^ 2 * ∑ i : Fin m, ((X * A) i j - (Z * A) i j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (Convex.sum_sub_sq_decSort_le _ _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg ‖B‖)
        rw [hBsq]
        exact Finset.single_le_sum (f := fun j' : Fin D ↦ ∑ i : Fin m, B i j' ^ 2)
          (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    _ = ‖B‖ ^ 2 * ‖(X - Z) * A‖ ^ 2 := by
        rw [← Finset.mul_sum, hMsq]
    _ ≤ ‖B‖ ^ 2 * (‖X - Z‖ * ‖A‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul (X - Z) A) 2)
          (sq_nonneg ‖B‖)
    _ = ‖B‖ ^ 2 * ‖A‖ ^ 2 * ‖X - Z‖ ^ 2 := by ring

/-- **Example 1 (explicit Frobenius upper Lipschitz bound)**: for all
$A \in \mathbb{R}^{n \times D}$ and $B \in \mathbb{R}^{m \times D}$, $\gamma_{A, B}$ has
orbital Lipschitz constant at most $\|B\|_{\mathrm{F}} \|A\|_{\mathrm{F}}$. -/
theorem norm_permInvariantEmbedding_sub_le {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ≤
      ‖B‖ * ‖A‖ *
        MulAction.orbitDist (Equiv.Perm (Fin m))
          (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin m)) _) X)
          (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin m)) _) Y) := by
  obtain ⟨P, hP⟩ := exists_norm_sub_smul_eq_orbitDist (G := Equiv.Perm (Fin m)) X Y
  rw [← hP, ← permInvariantEmbedding_smul A B P Y]
  exact norm_permInvariantEmbedding_sub_le_norm_sub A B X (P • Y)

/-- **Example 1 (abstract orbit-separation / bi-Lipschitz equivalence)**: on
`Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius norm and the isometric row-permutation
action of `Equiv.Perm (Fin m)`, `permInvariantEmbedding A B` separates orbits if and only if it
satisfies `SatisfiesBiLipschitz`. -/
theorem permInvariantEmbedding_separatesOrbits_iff_satisfiesBiLipschitz {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    SeparatesOrbits (Equiv.Perm (Fin m)) (permInvariantEmbedding A B) ↔
      SatisfiesBiLipschitz (Equiv.Perm (Fin m)) (permInvariantEmbedding A B) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ ↦ ⟨1, 1, zero_lt_one, le_rfl, fun X Y ↦ ?_⟩,
      fun _ X Y _ ↦ MulAction.orbitRel_apply.mpr ⟨1, Subsingleton.elim _ _⟩⟩
    obtain rfl : X = Y := Subsingleton.elim X Y
    have horb0 : MulAction.orbitDist (Equiv.Perm (Fin 0))
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 0)) _) X)
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 0)) _) X) = 0 :=
      orbitDist_eq_zero_iff.mpr ((MulAction.orbitRel (Equiv.Perm (Fin 0)) _).refl X)
    rw [horb0, sub_self, norm_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨α, Φ, hcompat⟩ := permInvariantEmbedding_eq_sortEmbedding hm A B
    rw [funext hcompat]
    exact separatesOrbits_iff_satisfiesBiLipschitz (permFinEquiv m) α Φ

/-- **Example 1**: `permInvariantEmbedding A B` separates $S_m$-orbits under row permutation if
and only if it satisfies the Frobenius orbital bi-Lipschitz condition
$c \min_{P \in S_m} \|X - P Y\|_{\mathrm{F}} \le \|\gamma_{A,B}(X) - \gamma_{A,B}(Y)\|_2
\le C \min_{P \in S_m} \|X - P Y\|_{\mathrm{F}}$. -/
theorem permInvariantEmbedding_separatesOrbits_iff_biLipschitz {m n D : ℕ}
    (A : Matrix (Fin n) (Fin D) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    (∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      permInvariantEmbedding A B X = permInvariantEmbedding A B Y →
      ∃ P : Equiv.Perm (Fin m), X = Matrix.permMatrixHom (R := ℝ) P * Y) ↔
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
        c * (⨅ P : Equiv.Perm (Fin m), ‖X - Matrix.permMatrixHom (R := ℝ) P * Y‖) ≤
          ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ∧
        ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ≤
          C * (⨅ P : Equiv.Perm (Fin m), ‖X - Matrix.permMatrixHom (R := ℝ) P * Y‖) := by
  have h := permInvariantEmbedding_separatesOrbits_iff_satisfiesBiLipschitz A B
  rw [separatesOrbits_def, satisfiesBiLipschitz_def] at h
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, orbitDist_eq_iInf,
    MatrixRowPerm.matrixRowPerm_smul_def] at h
  exact (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦ eq_comm).trans h

/-- **Non-degenerate Example 1 witness**: on `Matrix (Fin 2) (Fin 1) ℝ`, choosing $A = (1, 1)$
and $B = I_2$ yields an orbit-separating, bi-Lipschitz `permInvariantEmbedding`. -/
theorem example1_nondegenerate_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ X Y : Matrix (Fin 2) (Fin 1) ℝ,
      permInvariantEmbedding A B X = permInvariantEmbedding A B Y →
      ∃ P : Equiv.Perm (Fin 2), X = Matrix.permMatrixHom (R := ℝ) P * Y) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ X Y : Matrix (Fin 2) (Fin 1) ℝ,
      c * (⨅ P : Equiv.Perm (Fin 2), ‖X - Matrix.permMatrixHom (R := ℝ) P * Y‖) ≤
        ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ∧
      ‖permInvariantEmbedding A B X - permInvariantEmbedding A B Y‖ ≤
        C * (⨅ P : Equiv.Perm (Fin 2), ‖X - Matrix.permMatrixHom (R := ℝ) P * Y‖) := by
  intro A B
  have hsep : ∀ X Y : Matrix (Fin 2) (Fin 1) ℝ,
      permInvariantEmbedding A B X = permInvariantEmbedding A B Y →
      ∃ P : Equiv.Perm (Fin 2), X = Matrix.permMatrixHom (R := ℝ) P * Y := by
    intro X Y hXY
    have heq : TauCeti.decSort (fun r ↦ X r 0) = TauCeti.decSort (fun r ↦ Y r 0) := by
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hXY
      have hXA : ∀ r (j : Fin 2), (X * A) r j = X r 0 := fun r j ↦ by simp [Matrix.mul_apply, A]
      have hYA : ∀ r (j : Fin 2), (Y * A) r j = Y r 0 := fun r j ↦ by simp [Matrix.mul_apply, A]
      fin_cases i
      · simpa [permInvariantEmbedding_apply, B, Matrix.one_apply, hXA, hYA] using hi
      · simpa [permInvariantEmbedding_apply, B, Matrix.one_apply, hXA, hYA] using hi
    obtain ⟨σ, hσ⟩ := sortingPerms_nonempty (fun r ↦ X r 0)
    obtain ⟨τ, hτ⟩ := sortingPerms_nonempty (fun r ↦ Y r 0)
    have hperm : permAct σ (fun r ↦ X r 0) = permAct τ (fun r ↦ Y r 0) :=
      (mem_sortingPerms_iff.mp hσ).trans (heq.trans (mem_sortingPerms_iff.mp hτ).symm)
    refine ⟨σ⁻¹ * τ, Matrix.ext fun r k ↦ ?_⟩
    obtain rfl : k = 0 := Fin.eq_zero k
    have h' := congr_fun (congrArg (permAct σ⁻¹) hperm) r
    rw [permAct_inv_cancel, ← permAct_mul] at h'
    simp only [permAct_apply] at h'
    rw [← MatrixRowPerm.matrixRowPerm_smul_def, MatrixRowPerm.matrixRowPerm_smul_apply]
    exact h'
  exact ⟨hsep, (permInvariantEmbedding_separatesOrbits_iff_biLipschitz A B).mp hsep⟩

end Example1PermutationMatrices

end Papers.arxiv_2410_05446

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03827.RnnAndRegularization
public import Papers.arxiv_2403_03827.GroupLassoSplitting

/-!
# RNN Group-Lasso Regularization and Bridge to Generic Group-Lasso Penalty

This module formalizes the recurrent neural network (RNN) extensions of state-order reduction and
input-channel selection group-Lasso penalties in Section 2.1.4 of Alberto Bemporad, "An L-BFGS-B
approach for linear and nonlinear system identification under $\ell_1$ and group-Lasso
regularization" (`arXiv:2403.03827v3`), together with the exact identification of the linear
state-space group-Lasso penalties as instances of the generic coordinate-group penalty
`groupLassoPenalty`. All proofs rely only on standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `rnnStateGroupNormSq`, `rnnStateGroupNorm`, `rnnStateOrderGroupLasso`,
  `rnnStateGroupNorm_eq_zero_iff`, `stateTrajectory_apply_eq_zero_of_rnnStateGroupNorm_eq_zero`,
  `rnn_stepState_congr_of_rnnStateGroupNorm_eq_zero`,
  `rnn_readout_congr_of_rnnStateGroupNorm_eq_zero`.
- `rnnInputGroupNormSq`, `rnnInputGroupNorm`, `rnnInputChannelGroupLasso`,
  `rnnInputGroupNorm_eq_zero_iff`, `rnn_stateTrajectory_congr_of_rnnInputGroupNorm_eq_zero`,
  `rnn_outputTrajectory_congr_of_rnnInputGroupNorm_eq_zero`.
- `LinearParamIdx`, `packLinearParams`, `stateOrderGroup`, `inputChannelGroup`,
  `stateGroupNorm_eq_coordGroupL2Norm`, `stateOrderGroupLasso_eq_groupLassoPenalty`,
  `inputGroupNorm_eq_coordGroupL2Norm`, `inputChannelGroupLasso_eq_groupLassoPenalty`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`, Section 2.1.4):
- `\label{eq:group-Lasso-x}` (lines 229–235): `rnnStateGroupNormSq`, `rnnStateGroupNorm`,
  `rnnStateOrderGroupLasso`, `stateOrderGroupLasso_eq_groupLassoPenalty`.
- `\label{eq:group-Lasso-u}` (lines 238–247): `rnnInputGroupNormSq`, `rnnInputGroupNorm`,
  `rnnInputChannelGroupLasso`, `inputChannelGroupLasso_eq_groupLassoPenalty`.
-/

public section

namespace Papers.arxiv_2403_03827

open Matrix
open scoped BigOperators

/-! ### Group-Lasso regularization for recurrent neural networks -/

section RnnGroupLasso

variable {nx nu ny : ℕ}

private lemma sum_sq_eq_zero_iff {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ j ∈ s, f j ^ 2) = 0 ↔ ∀ j ∈ s, f j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (f j))]
  simp

private lemma mulVec_eq_of_col_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {i : Fin n}
    (hcol : ∀ j : Fin m, M j i = 0) {v₁ v₂ : Fin n → ℝ} (hv : ∀ l ≠ i, v₁ l = v₂ l) :
    M *ᵥ v₁ = M *ᵥ v₂ := by
  ext j
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli; simp [hcol j]
  · rw [hv l hli]

private lemma annChain_realize_apply_eq_zero_of_layerAt
    {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin n)
    (j : ℕ) (hj : j + 1 = c.length)
    (hrow : ∀ k, (c.layerAt j).weight
      (i.cast (by rw [hj, c.dimAt_length] : c.dimAt (j + 1) = n).symm) k = 0)
    (hbias : (c.layerAt j).bias
      (i.cast (by rw [hj, c.dimAt_length] : c.dimAt (j + 1) = n).symm) = 0) :
    c.realize a x i = 0 := by
  induction c generalizing j with
  | single L =>
    obtain rfl : j = 0 := by simp at hj; omega
    simp only [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      mulVec, dotProduct]
    have hsum : (∑ k, L.weight i k * x k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simpa using congrArg (· * x k) (hrow k)
    simpa [hsum] using hbias
  | cons head tail ih =>
    cases j with
    | zero =>
      have := tail.one_le_length
      simp only [NeuralNetwork.ANNChain.length_cons] at hj
      omega
    | succ j' =>
      exact ih (NeuralNetwork.multidimAct a (head.eval x)) i j' (by simp at hj; omega) hrow hbias

private lemma annChain_realize_congr_of_firstCol_zero
    {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    {x₁ x₂ : Fin m → ℝ} {idx : Fin m}
    (hcol : ∀ r, (c.layerAt 0).weight r (idx.cast c.dimAt_zero.symm) = 0)
    (hx : ∀ j ≠ idx, x₁ j = x₂ j) :
    c.realize a x₁ = c.realize a x₂ := by
  cases c with
  | single L =>
    have hcol' : ∀ r, L.weight r idx = 0 := fun r ↦ by simpa using hcol r
    simp only [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def]
    rw [mulVec_eq_of_col_zero hcol' hx]
  | cons head tail =>
    have hcol' : ∀ r, head.weight r idx = 0 := fun r ↦ by simpa using hcol r
    simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.AffineLayer.eval_def]
    rw [mulVec_eq_of_col_zero hcol' hx]

private lemma append_eq_of_state_congr {x₁ x₂ : Fin nx → ℝ} {i : Fin nx}
    (hx : ∀ j ≠ i, x₁ j = x₂ j) (u : Fin nu → ℝ) :
    ∀ l ≠ Fin.castAdd nu i, Fin.append x₁ u l = Fin.append x₂ u l := by
  intro l
  refine Fin.addCases (fun a hl ↦ ?_) (fun b _ ↦ ?_) l
  · have hai : a ≠ i := fun h ↦ hl (by rw [h])
    simp [Fin.append_left, hx a hai]
  · simp [Fin.append_right]

private lemma append_eq_of_input_congr (x : Fin nx → ℝ) {u₁ u₂ : Fin nu → ℝ} {i : Fin nu}
    (hu : ∀ j ≠ i, u₁ j = u₂ j) :
    ∀ l ≠ Fin.natAdd nx i, Fin.append x u₁ l = Fin.append x u₂ l := by
  intro l
  refine Fin.addCases (fun a _ ↦ ?_) (fun b hl ↦ ?_) l
  · simp [Fin.append_left]
  · have hbi : b ≠ i := fun h ↦ hl (by rw [h])
    simp [Fin.append_right, hu b hbi]

namespace ResidualRnnModel

/-- Column index corresponding to state coordinate `i` in the first layer of `R.fxNet`. -/
def fxFirstStateIdx (R : ResidualRnnModel nx nu ny) (i : Fin nx) : Fin (R.fxNet.dimAt 0) :=
  (Fin.castAdd nu i).cast (R.fxNet.dimAt_zero.trans R.hInX).symm

/-- Column index corresponding to state coordinate `i` in the first layer of `R.fyNet`. -/
def fyFirstStateIdx (R : ResidualRnnModel nx nu ny) (i : Fin nx) : Fin (R.fyNet.dimAt 0) :=
  (Fin.castAdd nu i).cast (R.fyNet.dimAt_zero.trans R.hInY).symm

/-- Column index corresponding to input channel `i` in the first layer of `R.fxNet`. -/
def fxFirstInputIdx (R : ResidualRnnModel nx nu ny) (i : Fin nu) : Fin (R.fxNet.dimAt 0) :=
  (Fin.natAdd nx i).cast (R.fxNet.dimAt_zero.trans R.hInX).symm

/-- Column index corresponding to input channel `i` in the first layer of `R.fyNet`. -/
def fyFirstInputIdx (R : ResidualRnnModel nx nu ny) (i : Fin nu) : Fin (R.fyNet.dimAt 0) :=
  (Fin.natAdd nx i).cast (R.fyNet.dimAt_zero.trans R.hInY).symm

/-- Row index corresponding to state coordinate `i` in the final layer of `R.fxNet`. -/
def fxLastOutIdx (R : ResidualRnnModel nx nu ny) (i : Fin nx) :
    Fin (R.fxNet.dimAt (R.fxNet.length - 1 + 1)) :=
  i.cast (by rw [Nat.sub_add_cancel R.fxNet.one_le_length, R.fxNet.dimAt_length, R.hOutX] :
    R.fxNet.dimAt (R.fxNet.length - 1 + 1) = nx).symm

end ResidualRnnModel

/-- Squared Euclidean norm $\|I_i z\|_2^2$ of the $i$-th state parameter group of a
`ResidualRnnModel`, extending `stateGroupNormSq` with column `i` of the first-layer weight
matrices of `fxNet` and `fyNet`, row `i` of the last-layer weight matrix of `fxNet` (without
double-counting the diagonal entry when `fxNet` has a single layer), and entry `i` of the
last-layer bias of `fxNet`. -/
def rnnStateGroupNormSq (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) : ℝ :=
  stateGroupNormSq R.linearPart x₀ i +
    (∑ r : Fin (R.fxNet.dimAt 1), (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) ^ 2) +
    (∑ r : Fin (R.fyNet.dimAt 1), (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) ^ 2) +
    (if hlen : R.fxNet.length = 1 then
      ∑ c ∈ Finset.univ.erase
          ((Fin.castAdd nu i).cast
            (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
              nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2
    else
      ∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) +
    (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) ^ 2

/-- Definitional expansion of `rnnStateGroupNormSq`. -/
theorem rnnStateGroupNormSq_def (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    rnnStateGroupNormSq R x₀ i =
      stateGroupNormSq R.linearPart x₀ i +
        (∑ r : Fin (R.fxNet.dimAt 1), (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) ^ 2) +
        (∑ r : Fin (R.fyNet.dimAt 1), (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) ^ 2) +
        (if hlen : R.fxNet.length = 1 then
          ∑ c ∈ Finset.univ.erase
              ((Fin.castAdd nu i).cast
                (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
                  nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))),
            (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2
        else
          ∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
            (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) +
        (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) ^ 2 := by rfl

/-- For any multi-layer state network (`1 < R.fxNet.length`), the first and last layers of `fxNet`
are distinct and `rnnStateGroupNormSq` includes the full last-layer row sum. -/
theorem rnnStateGroupNormSq_of_one_lt_length {R : ResidualRnnModel nx nu ny}
    (hlen : 1 < R.fxNet.length) (x₀ : Fin nx → ℝ) (i : Fin nx) :
    rnnStateGroupNormSq R x₀ i =
      stateGroupNormSq R.linearPart x₀ i +
        (∑ r : Fin (R.fxNet.dimAt 1), (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) ^ 2) +
        (∑ r : Fin (R.fyNet.dimAt 1), (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) ^ 2) +
        (∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
          (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) +
        (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) ^ 2 := by
  rw [rnnStateGroupNormSq_def, dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hlen)]

/-- `rnnStateGroupNormSq` is always nonnegative. -/
theorem rnnStateGroupNormSq_nonneg (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    0 ≤ rnnStateGroupNormSq R x₀ i := by
  rw [rnnStateGroupNormSq_def]
  have h1 := stateGroupNormSq_nonneg R.linearPart x₀ i
  have h2 : 0 ≤ ∑ r : Fin (R.fxNet.dimAt 1),
      (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ r : Fin (R.fyNet.dimAt 1),
      (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ (if hlen : R.fxNet.length = 1 then
      ∑ c ∈ Finset.univ.erase
          ((Fin.castAdd nu i).cast
            (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
              nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2
    else
      ∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) := by
    split_ifs <;> exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) ^ 2 := sq_nonneg _
  positivity

/-- Euclidean norm $\|I_i z\|_2$ of the $i$-th state parameter group of a `ResidualRnnModel`. -/
noncomputable def rnnStateGroupNorm (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) : ℝ :=
  √(rnnStateGroupNormSq R x₀ i)

/-- Definitional expansion of `rnnStateGroupNorm`. -/
theorem rnnStateGroupNorm_def (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    rnnStateGroupNorm R x₀ i = √(rnnStateGroupNormSq R x₀ i) := by rfl

/-- `rnnStateGroupNorm` is always nonnegative. -/
theorem rnnStateGroupNorm_nonneg (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    0 ≤ rnnStateGroupNorm R x₀ i :=
  Real.sqrt_nonneg _

/-- RNN state-order reduction group-Lasso penalty
$r_g(z) = \tau_g \sum_{i=1}^{n_x} \|I_i z\|_2$. -/
noncomputable def rnnStateOrderGroupLasso (τg : ℝ) (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) : ℝ :=
  τg * ∑ i : Fin nx, rnnStateGroupNorm R x₀ i

/-- Definitional expansion of `rnnStateOrderGroupLasso`. -/
theorem rnnStateOrderGroupLasso_def (τg : ℝ) (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) :
    rnnStateOrderGroupLasso τg R x₀ = τg * ∑ i : Fin nx, rnnStateGroupNorm R x₀ i := by rfl

/-- When $\tau_g \ge 0$, `rnnStateOrderGroupLasso` is nonnegative. -/
theorem rnnStateOrderGroupLasso_nonneg {τg : ℝ} (hτg : 0 ≤ τg)
    (R : ResidualRnnModel nx nu ny) (x₀ : Fin nx → ℝ) :
    0 ≤ rnnStateOrderGroupLasso τg R x₀ :=
  mul_nonneg hτg (Finset.sum_nonneg fun i _ ↦ rnnStateGroupNorm_nonneg R x₀ i)

private lemma fxLastWeight_diag_eq_zero_of_length_eq_one
    (R : ResidualRnnModel nx nu ny) (i : Fin nx) (hlen : R.fxNet.length = 1)
    (hcol : ∀ r : Fin (R.fxNet.dimAt 1),
      (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) = 0) :
    (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i)
      ((Fin.castAdd nu i).cast
        (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
          nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))) = 0 := by
  rcases R with ⟨A, B, C, D, ⟨inD, outD, chain⟩, fyNet, actX, actY, outActY,
    hInX, hOutX, hInY, hOutY⟩
  cases chain with
  | single L =>
    simpa [ResidualRnnModel.fxFirstStateIdx, ResidualRnnModel.fxLastOutIdx] using
      hcol (i.cast hOutX.symm)
  | cons _ tail =>
    have := tail.one_le_length
    simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons] at hlen
    omega

/-- The $i$-th RNN state group norm `rnnStateGroupNorm R x₀ i` vanishes if and only if the linear
state group norm vanishes together with column `i` of the first-layer weight matrices of `fxNet`
and `fyNet`, row `i` of the last-layer weight matrix of `fxNet`, and entry `i` of the last-layer
bias of `fxNet`. -/
theorem rnnStateGroupNorm_eq_zero_iff (R : ResidualRnnModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    rnnStateGroupNorm R x₀ i = 0 ↔
      stateGroupNorm R.linearPart x₀ i = 0 ∧
        (∀ r : Fin (R.fxNet.dimAt 1),
          (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) = 0) ∧
        (∀ r : Fin (R.fyNet.dimAt 1),
          (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) = 0) ∧
        (∀ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
          (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c = 0) ∧
        (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) = 0 := by
  rw [rnnStateGroupNorm_def, Real.sqrt_eq_zero (rnnStateGroupNormSq_nonneg R x₀ i),
    rnnStateGroupNormSq_def, stateGroupNorm_def,
    Real.sqrt_eq_zero (stateGroupNormSq_nonneg R.linearPart x₀ i)]
  have h1 := stateGroupNormSq_nonneg R.linearPart x₀ i
  have h2 : 0 ≤ ∑ r : Fin (R.fxNet.dimAt 1),
      (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ r : Fin (R.fyNet.dimAt 1),
      (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ (if hlen : R.fxNet.length = 1 then
      ∑ c ∈ Finset.univ.erase
          ((Fin.castAdd nu i).cast
            (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
              nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2
    else
      ∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
        (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) := by
    split_ifs <;> exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hlin : stateGroupNormSq R.linearPart x₀ i = 0 := by linarith
    have hfxCol : ∀ r, (R.fxNet.layerAt 0).weight r (R.fxFirstStateIdx i) = 0 := fun r ↦
      (sum_sq_eq_zero_iff Finset.univ _).mp (by linarith) r (Finset.mem_univ r)
    have hfyCol : ∀ r, (R.fyNet.layerAt 0).weight r (R.fyFirstStateIdx i) = 0 := fun r ↦
      (sum_sq_eq_zero_iff Finset.univ _).mp (by linarith) r (Finset.mem_univ r)
    have hlastSum : (if hlen : R.fxNet.length = 1 then
        ∑ c ∈ Finset.univ.erase
            ((Fin.castAdd nu i).cast
              (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
                nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))),
          (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2
      else
        ∑ c : Fin (R.fxNet.dimAt (R.fxNet.length - 1)),
          (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c ^ 2) = 0 := by
      linarith
    have hfxRow : ∀ c, (R.fxNet.layerAt (R.fxNet.length - 1)).weight (R.fxLastOutIdx i) c = 0 := by
      by_cases hlen : R.fxNet.length = 1
      · simp only [hlen, ↓reduceDIte] at hlastSum
        have hoff := (sum_sq_eq_zero_iff _ _).mp hlastSum
        intro c
        by_cases hc : c = (Fin.castAdd nu i).cast
            (by rw [hlen, Nat.sub_self, R.fxNet.dimAt_zero, R.hInX] :
              nx + nu = R.fxNet.dimAt (R.fxNet.length - 1))
        · rw [hc]; exact fxLastWeight_diag_eq_zero_of_length_eq_one R i hlen hfxCol
        · exact hoff c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
      · simp only [hlen, ↓reduceDIte] at hlastSum
        exact fun c ↦ (sum_sq_eq_zero_iff Finset.univ _).mp hlastSum c (Finset.mem_univ c)
    have hbias : (R.fxNet.layerAt (R.fxNet.length - 1)).bias (R.fxLastOutIdx i) = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    exact ⟨hlin, hfxCol, hfyCol, hfxRow, hbias⟩
  · rintro ⟨hlin, hfxCol, hfyCol, hfxRow, hbias⟩
    split_ifs <;> simp [hlin, hfxCol, hfyCol, hfxRow, hbias]

/-- **RNN state-order reduction theorem**: if `rnnStateGroupNorm R x₀ i = 0`, then the $i$-th
state component of `R.toResidualModel.stateTrajectory x₀ u` is identically zero for every control
sequence `u` and every time step `k : ℕ`. -/
theorem stateTrajectory_apply_eq_zero_of_rnnStateGroupNorm_eq_zero
    {R : ResidualRnnModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : rnnStateGroupNorm R x₀ i = 0) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    R.toResidualModel.stateTrajectory x₀ u k i = 0 := by
  rcases (rnnStateGroupNorm_eq_zero_iff R x₀ i).mp h with ⟨hlin, _, _, hfxRow, hbias⟩
  rcases (stateGroupNorm_eq_zero_iff R.linearPart x₀ i).mp hlin with ⟨hx₀, hArow, _, hBrow, _⟩
  simp only [ResidualRnnModel.linearPart_A, ResidualRnnModel.linearPart_B] at hArow hBrow
  induction k with
  | zero => rw [ResidualStateSpaceModel.stateTrajectory_zero]; exact hx₀
  | succ k _ =>
    rw [ResidualStateSpaceModel.stateTrajectory_succ, ResidualStateSpaceModel.stepState_apply]
    simp only [ResidualRnnModel.toResidualModel_A, ResidualRnnModel.toResidualModel_B,
      ResidualRnnModel.toResidualModel_fx, ResidualRnnModel.evalFx_apply,
      NeuralNetwork.ANN.realizeAt_apply, mulVec, dotProduct]
    have hA0 : (∑ j : Fin nx, R.A i j * R.toResidualModel.stateTrajectory x₀ u k j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hArow j]
    have hB0 : (∑ j : Fin nu, R.B i j * u k j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hBrow j]
    have hfxEq : R.fxNet.realize R.actX
        (NeuralNetwork.castVec R.hInX
          (Fin.append (R.toResidualModel.stateTrajectory x₀ u k) (u k)))
        (i.cast R.hOutX.symm) =
        R.fxNet.chain.realize R.actX
          (NeuralNetwork.castVec R.hInX
            (Fin.append (R.toResidualModel.stateTrajectory x₀ u k) (u k)))
          (i.cast R.hOutX.symm) :=
      congrFun (NeuralNetwork.ANN.realize_mk R.fxNet.inDim R.fxNet.outDim R.fxNet.chain
        R.actX (NeuralNetwork.castVec R.hInX
          (Fin.append (R.toResidualModel.stateTrajectory x₀ u k) (u k)))) (i.cast R.hOutX.symm)
    have hfx0 : R.fxNet.chain.realize R.actX
        (NeuralNetwork.castVec R.hInX (Fin.append (R.toResidualModel.stateTrajectory x₀ u k) (u k)))
        (i.cast R.hOutX.symm) = 0 := by
      refine annChain_realize_apply_eq_zero_of_layerAt R.fxNet.chain R.actX _ (i.cast R.hOutX.symm)
        (R.fxNet.length - 1) (Nat.sub_add_cancel R.fxNet.one_le_length) ?_ ?_
      · intro c; exact hfxRow c
      · exact hbias
    rw [hA0, hB0, hfxEq, hfx0]; ring

/-- When `rnnStateGroupNorm R x₀ i = 0`, the one-step RNN state update `stepState` is invariant
under perturbing the $i$-th state coordinate. -/
theorem rnn_stepState_congr_of_rnnStateGroupNorm_eq_zero
    {R : ResidualRnnModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : rnnStateGroupNorm R x₀ i = 0) {x₁ x₂ : Fin nx → ℝ} (hx : ∀ j ≠ i, x₁ j = x₂ j)
    (u : Fin nu → ℝ) :
    R.toResidualModel.stepState x₁ u = R.toResidualModel.stepState x₂ u := by
  rcases (rnnStateGroupNorm_eq_zero_iff R x₀ i).mp h with ⟨hlin, hfxCol, _, _, _⟩
  rcases (stateGroupNorm_eq_zero_iff R.linearPart x₀ i).mp hlin with ⟨_, _, hAcol, _, _⟩
  simp only [ResidualRnnModel.linearPart_A] at hAcol
  have hfxEq : R.evalFx x₁ u = R.evalFx x₂ u := by
    rw [ResidualRnnModel.evalFx_def, ResidualRnnModel.evalFx_def,
      NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def]
    congr 1
    refine annChain_realize_congr_of_firstCol_zero R.fxNet.chain R.actX
      (idx := (Fin.castAdd nu i).cast R.hInX.symm) hfxCol fun j hj ↦ ?_
    simp only [NeuralNetwork.castVec_apply]
    refine append_eq_of_state_congr hx u (j.cast R.hInX) fun hEq ↦ hj ?_
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  ext r
  simp only [ResidualStateSpaceModel.stepState_apply, ResidualRnnModel.toResidualModel_A,
    ResidualRnnModel.toResidualModel_B, ResidualRnnModel.toResidualModel_fx,
    mulVec_eq_of_col_zero hAcol hx, hfxEq]

/-- When `rnnStateGroupNorm R x₀ i = 0`, the RNN output readout `readout` is invariant under
perturbing the $i$-th state coordinate. -/
theorem rnn_readout_congr_of_rnnStateGroupNorm_eq_zero
    {R : ResidualRnnModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : rnnStateGroupNorm R x₀ i = 0) {x₁ x₂ : Fin nx → ℝ} (hx : ∀ j ≠ i, x₁ j = x₂ j)
    (u : Fin nu → ℝ) :
    R.toResidualModel.readout x₁ u = R.toResidualModel.readout x₂ u := by
  rcases (rnnStateGroupNorm_eq_zero_iff R x₀ i).mp h with ⟨hlin, _, hfyCol, _, _⟩
  rcases (stateGroupNorm_eq_zero_iff R.linearPart x₀ i).mp hlin with ⟨_, _, _, _, hCcol⟩
  simp only [ResidualRnnModel.linearPart_C] at hCcol
  have hfyEq : R.evalFy x₁ u = R.evalFy x₂ u := by
    rw [ResidualRnnModel.evalFy_def, ResidualRnnModel.evalFy_def,
      NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def]
    congr 2
    refine annChain_realize_congr_of_firstCol_zero R.fyNet.chain R.actY
      (idx := (Fin.castAdd nu i).cast R.hInY.symm) hfyCol fun j hj ↦ ?_
    simp only [NeuralNetwork.castVec_apply]
    refine append_eq_of_state_congr hx u (j.cast R.hInY) fun hEq ↦ hj ?_
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  ext r
  simp only [ResidualStateSpaceModel.readout_apply, ResidualRnnModel.toResidualModel_C,
    ResidualRnnModel.toResidualModel_D, ResidualRnnModel.toResidualModel_fy,
    mulVec_eq_of_col_zero hCcol hx, hfyEq]

/-- Squared Euclidean norm $\|I_i z\|_2^2$ of the $i$-th input-channel parameter group of a
`ResidualRnnModel`, extending `inputGroupNormSq` with column `nx + i` of the first-layer weight
matrices of `fxNet` and `fyNet`. -/
def rnnInputGroupNormSq (R : ResidualRnnModel nx nu ny) (i : Fin nu) : ℝ :=
  inputGroupNormSq R.linearPart i +
    (∑ r : Fin (R.fxNet.dimAt 1), (R.fxNet.layerAt 0).weight r (R.fxFirstInputIdx i) ^ 2) +
    (∑ r : Fin (R.fyNet.dimAt 1), (R.fyNet.layerAt 0).weight r (R.fyFirstInputIdx i) ^ 2)

/-- Definitional expansion of `rnnInputGroupNormSq`. -/
theorem rnnInputGroupNormSq_def (R : ResidualRnnModel nx nu ny) (i : Fin nu) :
    rnnInputGroupNormSq R i =
      inputGroupNormSq R.linearPart i +
        (∑ r : Fin (R.fxNet.dimAt 1), (R.fxNet.layerAt 0).weight r (R.fxFirstInputIdx i) ^ 2) +
        (∑ r : Fin (R.fyNet.dimAt 1), (R.fyNet.layerAt 0).weight r (R.fyFirstInputIdx i) ^ 2) := by
  rfl

/-- `rnnInputGroupNormSq` is always nonnegative. -/
theorem rnnInputGroupNormSq_nonneg (R : ResidualRnnModel nx nu ny) (i : Fin nu) :
    0 ≤ rnnInputGroupNormSq R i := by
  rw [rnnInputGroupNormSq_def]
  have h1 := inputGroupNormSq_nonneg R.linearPart i
  have h2 : 0 ≤ ∑ r : Fin (R.fxNet.dimAt 1),
      (R.fxNet.layerAt 0).weight r (R.fxFirstInputIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ r : Fin (R.fyNet.dimAt 1),
      (R.fyNet.layerAt 0).weight r (R.fyFirstInputIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Euclidean norm $\|I_i z\|_2$ of the $i$-th input-channel parameter group of a
`ResidualRnnModel`. -/
noncomputable def rnnInputGroupNorm (R : ResidualRnnModel nx nu ny) (i : Fin nu) : ℝ :=
  √(rnnInputGroupNormSq R i)

/-- Definitional expansion of `rnnInputGroupNorm`. -/
theorem rnnInputGroupNorm_def (R : ResidualRnnModel nx nu ny) (i : Fin nu) :
    rnnInputGroupNorm R i = √(rnnInputGroupNormSq R i) := by rfl

/-- `rnnInputGroupNorm` is always nonnegative. -/
theorem rnnInputGroupNorm_nonneg (R : ResidualRnnModel nx nu ny) (i : Fin nu) :
    0 ≤ rnnInputGroupNorm R i :=
  Real.sqrt_nonneg _

/-- RNN input-channel selection group-Lasso penalty
$r_g(z) = \tau_g \sum_{i=1}^{n_u} \|I_i z\|_2$. -/
noncomputable def rnnInputChannelGroupLasso (τg : ℝ) (R : ResidualRnnModel nx nu ny) : ℝ :=
  τg * ∑ i : Fin nu, rnnInputGroupNorm R i

/-- Definitional expansion of `rnnInputChannelGroupLasso`. -/
theorem rnnInputChannelGroupLasso_def (τg : ℝ) (R : ResidualRnnModel nx nu ny) :
    rnnInputChannelGroupLasso τg R = τg * ∑ i : Fin nu, rnnInputGroupNorm R i := by rfl

/-- When $\tau_g \ge 0$, `rnnInputChannelGroupLasso` is nonnegative. -/
theorem rnnInputChannelGroupLasso_nonneg {τg : ℝ} (hτg : 0 ≤ τg)
    (R : ResidualRnnModel nx nu ny) :
    0 ≤ rnnInputChannelGroupLasso τg R :=
  mul_nonneg hτg (Finset.sum_nonneg fun i _ ↦ rnnInputGroupNorm_nonneg R i)

/-- The $i$-th RNN input-channel group norm vanishes if and only if the $i$-th columns of $B$
and $D$ and the $(n_x + i)$-th columns of the first-layer weight matrices of `fxNet` and `fyNet`
all vanish. -/
theorem rnnInputGroupNorm_eq_zero_iff (R : ResidualRnnModel nx nu ny) (i : Fin nu) :
    rnnInputGroupNorm R i = 0 ↔
      inputGroupNorm R.linearPart i = 0 ∧
        (∀ r : Fin (R.fxNet.dimAt 1),
          (R.fxNet.layerAt 0).weight r (R.fxFirstInputIdx i) = 0) ∧
        (∀ r : Fin (R.fyNet.dimAt 1),
          (R.fyNet.layerAt 0).weight r (R.fyFirstInputIdx i) = 0) := by
  rw [rnnInputGroupNorm_def, Real.sqrt_eq_zero (rnnInputGroupNormSq_nonneg R i),
    rnnInputGroupNormSq_def, inputGroupNorm_def,
    Real.sqrt_eq_zero (inputGroupNormSq_nonneg R.linearPart i)]
  have h1 := inputGroupNormSq_nonneg R.linearPart i
  have h2 : 0 ≤ ∑ r : Fin (R.fxNet.dimAt 1),
      (R.fxNet.layerAt 0).weight r (R.fxFirstInputIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ r : Fin (R.fyNet.dimAt 1),
      (R.fyNet.layerAt 0).weight r (R.fyFirstInputIdx i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h
    exact ⟨by linarith,
      fun r ↦ (sum_sq_eq_zero_iff Finset.univ _).mp (by linarith) r (Finset.mem_univ r),
      fun r ↦ (sum_sq_eq_zero_iff Finset.univ _).mp (by linarith) r (Finset.mem_univ r)⟩
  · rintro ⟨hlin, hfxCol, hfyCol⟩
    simp [hlin, hfxCol, hfyCol]

/-- **RNN input-channel state invariance theorem**: if `rnnInputGroupNorm R i = 0`, then any two
input sequences agreeing on all channels `j ≠ i` generate identical state trajectories of
`R.toResidualModel`. -/
theorem rnn_stateTrajectory_congr_of_rnnInputGroupNorm_eq_zero
    {R : ResidualRnnModel nx nu ny} {i : Fin nu} (h : rnnInputGroupNorm R i = 0)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ}
    (hu : ∀ k, ∀ j ≠ i, u₁ k j = u₂ k j) :
    R.toResidualModel.stateTrajectory x₀ u₁ = R.toResidualModel.stateTrajectory x₀ u₂ := by
  rcases (rnnInputGroupNorm_eq_zero_iff R i).mp h with ⟨hlin, hfxCol, _⟩
  rcases (inputGroupNorm_eq_zero_iff R.linearPart i).mp hlin with ⟨hB, _⟩
  simp only [ResidualRnnModel.linearPart_B] at hB
  funext k
  induction k with
  | zero => simp [ResidualStateSpaceModel.stateTrajectory_zero]
  | succ k ih =>
    have hfxEq : R.evalFx (R.toResidualModel.stateTrajectory x₀ u₂ k) (u₁ k) =
        R.evalFx (R.toResidualModel.stateTrajectory x₀ u₂ k) (u₂ k) := by
      rw [ResidualRnnModel.evalFx_def, ResidualRnnModel.evalFx_def,
        NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def]
      congr 1
      refine annChain_realize_congr_of_firstCol_zero R.fxNet.chain R.actX
        (idx := (Fin.natAdd nx i).cast R.hInX.symm) hfxCol fun j hj ↦ ?_
      simp only [NeuralNetwork.castVec_apply]
      refine append_eq_of_input_congr _ (hu k) (j.cast R.hInX) fun hEq ↦ hj ?_
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    ext r
    simp only [ResidualStateSpaceModel.stateTrajectory_succ,
      ResidualStateSpaceModel.stepState_apply, ResidualRnnModel.toResidualModel_A,
      ResidualRnnModel.toResidualModel_B, ResidualRnnModel.toResidualModel_fx, ih,
      mulVec_eq_of_col_zero hB (hu k), hfxEq]

/-- **RNN input-channel output invariance theorem**: if `rnnInputGroupNorm R i = 0`, then any two
input sequences agreeing on all channels `j ≠ i` generate identical output trajectories of
`R.toResidualModel`. -/
theorem rnn_outputTrajectory_congr_of_rnnInputGroupNorm_eq_zero
    {R : ResidualRnnModel nx nu ny} {i : Fin nu} (h : rnnInputGroupNorm R i = 0)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ}
    (hu : ∀ k, ∀ j ≠ i, u₁ k j = u₂ k j) :
    R.toResidualModel.outputTrajectory x₀ u₁ = R.toResidualModel.outputTrajectory x₀ u₂ := by
  rcases (rnnInputGroupNorm_eq_zero_iff R i).mp h with ⟨hlin, _, hfyCol⟩
  rcases (inputGroupNorm_eq_zero_iff R.linearPart i).mp hlin with ⟨_, hD⟩
  simp only [ResidualRnnModel.linearPart_D] at hD
  have hst := rnn_stateTrajectory_congr_of_rnnInputGroupNorm_eq_zero h x₀ hu
  funext k
  have hfyEq : R.evalFy (R.toResidualModel.stateTrajectory x₀ u₂ k) (u₁ k) =
      R.evalFy (R.toResidualModel.stateTrajectory x₀ u₂ k) (u₂ k) := by
    rw [ResidualRnnModel.evalFy_def, ResidualRnnModel.evalFy_def,
      NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def]
    congr 2
    refine annChain_realize_congr_of_firstCol_zero R.fyNet.chain R.actY
      (idx := (Fin.natAdd nx i).cast R.hInY.symm) hfyCol fun j hj ↦ ?_
    simp only [NeuralNetwork.castVec_apply]
    refine append_eq_of_input_congr _ (hu k) (j.cast R.hInY) fun hEq ↦ hj ?_
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  ext r
  simp only [ResidualStateSpaceModel.outputTrajectory_apply,
    ResidualStateSpaceModel.readout_apply, ResidualRnnModel.toResidualModel_C,
    ResidualRnnModel.toResidualModel_D, ResidualRnnModel.toResidualModel_fy,
    congrFun hst k, mulVec_eq_of_col_zero hD (hu k), hfyEq]

end RnnGroupLasso

/-! ### Bridge to `groupLassoPenalty` via `Fintype.equivFin` -/

section GroupLassoBridge

variable {nx nu ny : ℕ}

/-- Disjoint sum index type for the scalar parameters `(x₀, A, B, C, D)` of a linear state-space
model. -/
abbrev LinearParamIdx (nx nu ny : ℕ) :=
  Fin nx ⊕ (Fin nx × Fin nx) ⊕ (Fin nx × Fin nu) ⊕ (Fin ny × Fin nx) ⊕ (Fin ny × Fin nu)

private def evalLinearParam (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) :
    LinearParamIdx nx nu ny → ℝ
  | Sum.inl i => x₀ i
  | Sum.inr (Sum.inl (r, c)) => L.A r c
  | Sum.inr (Sum.inr (Sum.inl (r, c))) => L.B r c
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, c)))) => L.C r c
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, c)))) => L.D r c

/-- Flattened parameter vector collecting `(x₀, A, B, C, D)` via `Fintype.equivFin`. -/
noncomputable def packLinearParams (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) :
    Fin (Fintype.card (LinearParamIdx nx nu ny)) → ℝ :=
  fun k ↦ evalLinearParam L x₀ ((Fintype.equivFin (LinearParamIdx nx nu ny)).symm k)

/-- Coordinate subset $I_i$ of flattened linear parameters belonging to state `i`. -/
noncomputable def stateOrderGroup (nx nu ny : ℕ) (i : Fin nx) :
    Finset (Fin (Fintype.card (LinearParamIdx nx nu ny))) := by
  classical
  let e := Fintype.equivFin (LinearParamIdx nx nu ny)
  exact Finset.univ.filter fun k ↦
    match e.symm k with
    | Sum.inl r => r = i
    | Sum.inr (Sum.inl (r, c)) => r = i ∨ c = i
    | Sum.inr (Sum.inr (Sum.inl (r, _))) => r = i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, c)))) => c = i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => False

/-- Coordinate subset $I_i$ of flattened linear parameters belonging to input channel `i`. -/
noncomputable def inputChannelGroup (nx nu ny : ℕ) (i : Fin nu) :
    Finset (Fin (Fintype.card (LinearParamIdx nx nu ny))) := by
  classical
  let e := Fintype.equivFin (LinearParamIdx nx nu ny)
  exact Finset.univ.filter fun k ↦
    match e.symm k with
    | Sum.inr (Sum.inr (Sum.inl (_, c))) => c = i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, c)))) => c = i
    | _ => False

/-- `stateGroupNorm L x₀ i` coincides with `coordGroupL2Norm (stateOrderGroup nx nu ny i)` on
`packLinearParams L x₀`. -/
theorem stateGroupNorm_eq_coordGroupL2Norm (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    stateGroupNorm L x₀ i =
      coordGroupL2Norm (stateOrderGroup nx nu ny i) (packLinearParams L x₀) := by
  classical
  rw [stateGroupNorm_def, coordGroupL2Norm_def, stateGroupNormSq_def]
  congr 1
  let e := Fintype.equivFin (LinearParamIdx nx nu ny)
  have hsum : (∑ k ∈ stateOrderGroup nx nu ny i, packLinearParams L x₀ k ^ 2) =
      ∑ p : LinearParamIdx nx nu ny,
        if (match p with
          | Sum.inl r => r = i
          | Sum.inr (Sum.inl (r, c)) => r = i ∨ c = i
          | Sum.inr (Sum.inr (Sum.inl (r, _))) => r = i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, c)))) => c = i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => False)
        then evalLinearParam L x₀ p ^ 2 else 0 := by
    rw [stateOrderGroup, Finset.sum_filter]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp [packLinearParams, e]
  rw [hsum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, evalLinearParam]
  have hA : (∑ r : Fin nx, ∑ c : Fin nx, if r = i ∨ c = i then L.A r c ^ 2 else 0) =
      (∑ c : Fin nx, L.A i c ^ 2) + ∑ r ∈ Finset.univ.erase i, L.A r i ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hri : r ≠ i := (Finset.mem_erase.mp hr).1
      simp [hri]
  simp [hA]; ring

/-- `stateOrderGroupLasso` is an exact instance of `groupLassoPenalty` on `packLinearParams`. -/
theorem stateOrderGroupLasso_eq_groupLassoPenalty (τg : ℝ)
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) :
    stateOrderGroupLasso τg L x₀ =
      groupLassoPenalty τg (stateOrderGroup nx nu ny) (packLinearParams L x₀) := by
  rw [stateOrderGroupLasso_def, groupLassoPenalty_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ stateGroupNorm_eq_coordGroupL2Norm L x₀ i

/-- `inputGroupNorm L i` coincides with `coordGroupL2Norm (inputChannelGroup nx nu ny i)` on
`packLinearParams L x₀`. -/
theorem inputGroupNorm_eq_coordGroupL2Norm (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nu) :
    inputGroupNorm L i =
      coordGroupL2Norm (inputChannelGroup nx nu ny i) (packLinearParams L x₀) := by
  classical
  rw [inputGroupNorm_def, coordGroupL2Norm_def, inputGroupNormSq_def]
  congr 1
  let e := Fintype.equivFin (LinearParamIdx nx nu ny)
  have hsum : (∑ k ∈ inputChannelGroup nx nu ny i, packLinearParams L x₀ k ^ 2) =
      ∑ p : LinearParamIdx nx nu ny,
        if (match p with
          | Sum.inr (Sum.inr (Sum.inl (_, c))) => c = i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, c)))) => c = i
          | _ => False)
        then evalLinearParam L x₀ p ^ 2 else 0 := by
    rw [inputChannelGroup, Finset.sum_filter]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp [packLinearParams, e]
  rw [hsum]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, evalLinearParam]

/-- `inputChannelGroupLasso` is an exact instance of `groupLassoPenalty` on
`packLinearParams`. -/
theorem inputChannelGroupLasso_eq_groupLassoPenalty (τg : ℝ)
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) :
    inputChannelGroupLasso τg L =
      groupLassoPenalty τg (inputChannelGroup nx nu ny) (packLinearParams L x₀) := by
  rw [inputChannelGroupLasso_def, groupLassoPenalty_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ inputGroupNorm_eq_coordGroupL2Norm L x₀ i

end GroupLassoBridge

end Papers.arxiv_2403_03827

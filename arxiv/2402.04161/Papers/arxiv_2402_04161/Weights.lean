module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v2), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Transformer Weight Parameter Spaces and Euclidean Helpers

This module equips the single-layer transformer parameter spaces `BackboneWeights`,
`TiedWeights`, and `UntiedWeights` with canonical Euclidean/Frobenius `InnerProductSpace ℝ`
structures via flat `EuclideanSpace ℝ` identifications, inner-product decompositions,
componentwise norm bounds, and continuous linear coordinate projections, together with `onesVec`
and `onesMat`.

## Main declarations

* `Papers.arxiv_2402_04161.BackboneWeights`: Backbone weights $\boldsymbol{\beta} =
  (\{\mathbf{p}_n\}_{n=1}^N, \mathbf{W}_O, \mathbf{W}_K, \mathbf{W}_Q, \mathbf{W}_V,
  \mathbf{W}_2, \mathbf{W}_1)$ with Euclidean/Frobenius `InnerProductSpace ℝ` structure.
* `Papers.arxiv_2402_04161.TiedWeights`: Weight-tied parameters $\boldsymbol{\theta} \in
  \mathbb{R}^{D-d}$ with $\mathbf{e} = \mathbf{a}$ and embedding `TiedWeights.toUntiedCLM`.
* `Papers.arxiv_2402_04161.UntiedWeights`: General untied parameters $\bar{\boldsymbol{\theta}}
  \in \mathbb{R}^D$ with coordinate continuous linear maps (`eCLM`, `aCLM`, `bCLM`, `pAtCLM`,
  `W_OEntryCLM`, `W_KEntryCLM`, `W_QEntryCLM`, `W_VEntryCLM`, `W_2EntryCLM`, `W_1EntryCLM`).
* `Papers.arxiv_2402_04161.onesVec`, `Papers.arxiv_2402_04161.onesMat`: Canonical all-ones
  vector $\mathbf{1} \in \mathbb{R}^d$ and matrix $\mathbf{1}\mathbf{1}^\top \in
  \mathbb{R}^{r \times d}$.

## Source correspondence

* Section 3 (`framework.tex:18-41`): Uni-embedding parameterizations $\boldsymbol{\theta} \in
  \mathbb{R}^{D-d}$ and $\bar{\boldsymbol{\theta}} \in \mathbb{R}^D$.
* Appendix A (`appendix.tex:17-44`): Weight matrices and positional embeddings.
* Appendix B (`proofs.tex:214-275`): Block decomposition $\boldsymbol{\theta} =
  (\boldsymbol{\alpha}, \boldsymbol{\beta})$ with $\boldsymbol{\alpha} = (b, \mathbf{a})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InnerProductSpace
open scoped Matrix

/-! ### 1. Matrix Helpers, `onesVec`, and `onesMat` -/

/-- Coordinate evaluation of `Matrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin m₂)`. -/
@[simp]
theorem toEuclideanLin_apply {m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin m₂) ℝ)
    (v : EuclideanSpace ℝ (Fin m₂)) (i : Fin m₁) :
    (M.toEuclideanLin v) i = ∑ j : Fin m₂, M i j * v j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanLin_sq_le_sum {m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin m₂) ℝ)
    (v : EuclideanSpace ℝ (Fin m₂)) :
    ‖M.toEuclideanLin v‖ ^ 2 ≤ (∑ i : Fin m₁, ∑ j : Fin m₂, (M i j) ^ 2) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : Fin m₁, (M.toEuclideanLin v i) ^ 2
      = ∑ i : Fin m₁, (∑ j : Fin m₂, M i j * v j) ^ 2 := by simp
    _ ≤ ∑ i : Fin m₁, (∑ j : Fin m₂, (M i j) ^ 2) * (∑ j : Fin m₂, (v j) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)
    _ = (∑ i : Fin m₁, ∑ j : Fin m₂, (M i j) ^ 2) * (∑ j : Fin m₂, (v j) ^ 2) := by
      rw [← Finset.sum_mul]

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Unfolding lemma for `onesVec`. -/
theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 (fun _ ↦ 1) := by rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp] theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- The all-ones matrix $\mathbf{1}\mathbf{1}^\top \in \mathbb{R}^{r \times d}$. -/
def onesMat (r d : ℕ) : Matrix (Fin r) (Fin d) ℝ := Matrix.of (fun _ _ ↦ 1)

/-- Unfolding lemma for `onesMat`. -/
theorem onesMat_def (r d : ℕ) : onesMat r d = Matrix.of (fun _ _ ↦ 1) := by rfl

/-- Entry evaluation of `onesMat`. -/
@[simp] theorem onesMat_apply (r d : ℕ) (i : Fin r) (j : Fin d) : onesMat r d i j = 1 := by rfl

/-- Transpose identity for `onesMat`. -/
@[simp] theorem transpose_onesMat (r d : ℕ) : (onesMat r d).transpose = onesMat d r := by rfl

/-- Squared Euclidean norm of `onesVec d`. -/
@[simp] theorem norm_onesVec_sq (d : ℕ) : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp [onesVec]

/-- Self inner product of `onesVec d`. -/
theorem inner_onesVec_self (d : ℕ) : ⟪onesVec d, onesVec d⟫_ℝ = (d : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_onesVec_sq]

/-- Inner product of `onesVec d` with `c • onesVec d`. -/
@[simp] theorem inner_onesVec_smul_onesVec (d : ℕ) (c : ℝ) :
    ⟪onesVec d, c • onesVec d⟫_ℝ = c * (d : ℝ) := by
  rw [inner_smul_right, inner_onesVec_self]

/-- Action of `onesMat r d` on `onesVec d`. -/
@[simp] theorem toEuclideanLin_onesMat_onesVec (r d : ℕ) :
    (onesMat r d).toEuclideanLin (onesVec d) = (d : ℝ) • onesVec r := by
  ext i
  simp [toEuclideanLin_apply]

/-- Action of `onesMat r d` on `c • onesVec d`. -/
theorem toEuclideanLin_onesMat_smul_onesVec (r d : ℕ) (c : ℝ) :
    (onesMat r d).toEuclideanLin (c • onesVec d) = (c * (d : ℝ)) • onesVec r := by
  rw [map_smul, toEuclideanLin_onesMat_onesVec, smul_smul]

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Frobenius operator-norm bound $\lVert M v \rVert \le \lVert M \rVert_F \lVert v \rVert$ for
`Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_le {m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin m₂) ℝ)
    (v : EuclideanSpace ℝ (Fin m₂)) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin m₁, ∑ j : Fin m₂, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnorm_sq : ‖M‖ ^ 2 = ∑ i : Fin m₁, ∑ j : Fin m₂, (M i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, hnorm_sq]
    exact norm_toEuclideanLin_sq_le_sum M v
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end Frobenius

/-! ### 2. `BackboneWeights` -/

/-- Backbone weights $\boldsymbol{\beta} = (\{\mathbf{p}_n\}_{n=1}^N, \mathbf{W}_O,
\mathbf{W}_K, \mathbf{W}_Q, \mathbf{W}_V, \mathbf{W}_2, \mathbf{W}_1)$ of a single-layer
transformer, excluding the token embedding and linear readout head. -/
@[ext]
structure BackboneWeights (N d m r : ℕ) where
  /-- Positional embeddings $\mathbf{p}_n \in \mathbb{R}^d$ for $n \in [N]$. -/
  p : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Attention output projection $\mathbf{W}_O \in \mathbb{R}^{d \times m}$. -/
  W_O : Matrix (Fin d) (Fin m) ℝ
  /-- Attention key matrix $\mathbf{W}_K \in \mathbb{R}^{m \times d}$. -/
  W_K : Matrix (Fin m) (Fin d) ℝ
  /-- Attention query matrix $\mathbf{W}_Q \in \mathbb{R}^{m \times d}$. -/
  W_Q : Matrix (Fin m) (Fin d) ℝ
  /-- Attention value matrix $\mathbf{W}_V \in \mathbb{R}^{m \times d}$. -/
  W_V : Matrix (Fin m) (Fin d) ℝ
  /-- Feed-forward second layer matrix $\mathbf{W}_2 \in \mathbb{R}^{d \times r}$. -/
  W_2 : Matrix (Fin d) (Fin r) ℝ
  /-- Feed-forward first layer matrix $\mathbf{W}_1 \in \mathbb{R}^{r \times d}$. -/
  W_1 : Matrix (Fin r) (Fin d) ℝ

namespace BackboneWeights

/-- Flat finite coordinate index type for `BackboneWeights N d m r`. -/
abbrev Idx (N d m r : ℕ) :=
  (Fin N × Fin d) ⊕ (Fin d × Fin m) ⊕ (Fin m × Fin d) ⊕ (Fin m × Fin d) ⊕
    (Fin m × Fin d) ⊕ (Fin d × Fin r) ⊕ (Fin r × Fin d)

/-- Flat equivalence identifying `BackboneWeights N d m r` with `EuclideanSpace ℝ (Idx N d m r)`.
-/
noncomputable def equivL2 (N d m r : ℕ) :
    BackboneWeights N d m r ≃ EuclideanSpace ℝ (Idx N d m r) where
  toFun x := WithLp.toLp 2 <|
    Sum.elim (fun k ↦ x.p k.1 k.2) <|
    Sum.elim (fun k ↦ x.W_O k.1 k.2) <|
    Sum.elim (fun k ↦ x.W_K k.1 k.2) <|
    Sum.elim (fun k ↦ x.W_Q k.1 k.2) <|
    Sum.elim (fun k ↦ x.W_V k.1 k.2) <|
    Sum.elim (fun k ↦ x.W_2 k.1 k.2) (fun k ↦ x.W_1 k.1 k.2)
  invFun z :=
    { p := fun n ↦ WithLp.toLp 2 fun j ↦ z (.inl (n, j))
      W_O := Matrix.of fun i j ↦ z (.inr (.inl (i, j)))
      W_K := Matrix.of fun i j ↦ z (.inr (.inr (.inl (i, j))))
      W_Q := Matrix.of fun i j ↦ z (.inr (.inr (.inr (.inl (i, j)))))
      W_V := Matrix.of fun i j ↦ z (.inr (.inr (.inr (.inr (.inl (i, j))))))
      W_2 := Matrix.of fun i j ↦ z (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))
      W_1 := Matrix.of fun i j ↦ z (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))) }
  left_inv x := by ext <;> rfl
  right_inv z := by
    ext k
    rcases k with ⟨n, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

noncomputable instance instNormedAddCommGroup {N d m r : ℕ} :
    NormedAddCommGroup (BackboneWeights N d m r) :=
  (equivL2 N d m r).normedAddCommGroup

section EquivOps
variable {N d m r : ℕ}

theorem equivL2_zero : equivL2 N d m r 0 = 0 := (equivL2 N d m r).apply_symm_apply 0
theorem equivL2_add (x y : BackboneWeights N d m r) :
    equivL2 N d m r (x + y) = equivL2 N d m r x + equivL2 N d m r y :=
  (equivL2 N d m r).apply_symm_apply _
theorem equivL2_sub (x y : BackboneWeights N d m r) :
    equivL2 N d m r (x - y) = equivL2 N d m r x - equivL2 N d m r y := by
  rw [sub_eq_add_neg, equivL2_add]
  have hneg : equivL2 N d m r (-y) = -equivL2 N d m r y := (equivL2 N d m r).apply_symm_apply _
  rw [hneg, sub_eq_add_neg]
theorem equivL2_neg (x : BackboneWeights N d m r) :
    equivL2 N d m r (-x) = -equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _
theorem norm_eq_equivL2 (x : BackboneWeights N d m r) : ‖x‖ = ‖equivL2 N d m r x‖ := rfl

end EquivOps

noncomputable instance instInnerProductSpace {N d m r : ℕ} :
    InnerProductSpace ℝ (BackboneWeights N d m r) where
  smul c x := (equivL2 N d m r).symm (c • equivL2 N d m r x)
  one_smul x := by
    change (equivL2 N d m r).symm ((1 : ℝ) • equivL2 N d m r x) = x
    apply (equivL2 N d m r).injective; rw [(equivL2 N d m r).apply_symm_apply, one_smul]
  mul_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ * c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm
        (c₁ • equivL2 N d m r ((equivL2 N d m r).symm (c₂ • equivL2 N d m r x)))
    rw [(equivL2 N d m r).apply_symm_apply, mul_smul]
  smul_zero c := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r 0) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, smul_zero]
  smul_add c x y := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r (x + y)) =
      (equivL2 N d m r).symm (c • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c • equivL2 N d m r y)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, equivL2_add, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply, smul_add]
  add_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ + c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm (c₁ • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c₂ • equivL2 N d m r x)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, add_smul]
  zero_smul x := by
    change (equivL2 N d m r).symm ((0 : ℝ) • equivL2 N d m r x) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, zero_smul]
  norm_smul_le c x := by
    change ‖(equivL2 N d m r).symm (c • equivL2 N d m r x)‖ ≤ ‖c‖ * ‖x‖
    rw [norm_eq_equivL2, norm_eq_equivL2, (equivL2 N d m r).apply_symm_apply]
    exact norm_smul_le c (equivL2 N d m r x)
  inner x y := ⟪equivL2 N d m r x, equivL2 N d m r y⟫_ℝ
  norm_sq_eq_re_inner x := by
    rw [norm_eq_equivL2]
    exact norm_sq_eq_re_inner (equivL2 N d m r x)
  conj_inner_symm x y := inner_conj_symm (equivL2 N d m r x) (equivL2 N d m r y)
  add_left x y z := by
    change ⟪equivL2 N d m r (x + y), equivL2 N d m r z⟫_ℝ = _
    rw [equivL2_add]
    exact inner_add_left (equivL2 N d m r x) (equivL2 N d m r y) (equivL2 N d m r z)
  smul_left x y c := by
    change ⟪equivL2 N d m r ((equivL2 N d m r).symm (c • equivL2 N d m r x)),
        equivL2 N d m r y⟫_ℝ = _
    rw [(equivL2 N d m r).apply_symm_apply]
    exact inner_smul_left (equivL2 N d m r x) (equivL2 N d m r y) c

theorem equivL2_smul {N d m r : ℕ} (c : ℝ) (x : BackboneWeights N d m r) :
    equivL2 N d m r (c • x) = c • equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _

/-- Linear isomorphism identifying `BackboneWeights N d m r` with
`EuclideanSpace ℝ (BackboneWeights.Idx N d m r)`. -/
noncomputable def linearEquivL2 (N d m r : ℕ) :
    BackboneWeights N d m r ≃ₗ[ℝ] EuclideanSpace ℝ (Idx N d m r) where
  __ := equivL2 N d m r
  map_add' := equivL2_add
  map_smul' c x := by simp [equivL2_smul]

instance instFiniteDimensional {N d m r : ℕ} : FiniteDimensional ℝ (BackboneWeights N d m r) :=
  (linearEquivL2 N d m r).symm.finiteDimensional

variable {N d m r : ℕ} (β β₁ β₂ : BackboneWeights N d m r)

@[simp] theorem zero_p : (0 : BackboneWeights N d m r).p = 0 := by
  ext n j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl (n, j))) equivL2_zero
@[simp] theorem zero_W_O : (0 : BackboneWeights N d m r).W_O = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl (i, j)))) equivL2_zero
@[simp] theorem zero_W_K : (0 : BackboneWeights N d m r).W_K = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl (i, j)))))
    equivL2_zero
@[simp] theorem zero_W_Q : (0 : BackboneWeights N d m r).W_Q = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr (.inl (i, j))))))
    equivL2_zero
@[simp] theorem zero_W_V : (0 : BackboneWeights N d m r).W_V = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inl (i, j))))))) equivL2_zero
@[simp] theorem zero_W_2 : (0 : BackboneWeights N d m r).W_2 = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))) equivL2_zero
@[simp] theorem zero_W_1 : (0 : BackboneWeights N d m r).W_1 = 0 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))) equivL2_zero

@[simp] theorem add_p : (β₁ + β₂).p = β₁.p + β₂.p := by
  ext n j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl (n, j))) (equivL2_add β₁ β₂)
@[simp] theorem add_W_O : (β₁ + β₂).W_O = β₁.W_O + β₂.W_O := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl (i, j))))
    (equivL2_add β₁ β₂)
@[simp] theorem add_W_K : (β₁ + β₂).W_K = β₁.W_K + β₂.W_K := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl (i, j)))))
    (equivL2_add β₁ β₂)
@[simp] theorem add_W_Q : (β₁ + β₂).W_Q = β₁.W_Q + β₂.W_Q := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr (.inl (i, j))))))
    (equivL2_add β₁ β₂)
@[simp] theorem add_W_V : (β₁ + β₂).W_V = β₁.W_V + β₂.W_V := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inl (i, j))))))) (equivL2_add β₁ β₂)
@[simp] theorem add_W_2 : (β₁ + β₂).W_2 = β₁.W_2 + β₂.W_2 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))) (equivL2_add β₁ β₂)
@[simp] theorem add_W_1 : (β₁ + β₂).W_1 = β₁.W_1 + β₂.W_1 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))) (equivL2_add β₁ β₂)

@[simp] theorem sub_p : (β₁ - β₂).p = β₁.p - β₂.p := by
  ext n j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl (n, j))) (equivL2_sub β₁ β₂)
@[simp] theorem sub_W_O : (β₁ - β₂).W_O = β₁.W_O - β₂.W_O := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl (i, j))))
    (equivL2_sub β₁ β₂)
@[simp] theorem sub_W_2 : (β₁ - β₂).W_2 = β₁.W_2 - β₂.W_2 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))) (equivL2_sub β₁ β₂)
@[simp] theorem sub_W_1 : (β₁ - β₂).W_1 = β₁.W_1 - β₂.W_1 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))) (equivL2_sub β₁ β₂)
@[simp] theorem neg_p : (-β).p = -β.p := by
  ext n j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl (n, j))) (equivL2_neg β)

@[simp] theorem smul_p (c : ℝ) : (c • β).p = c • β.p := by
  ext n j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl (n, j))) (equivL2_smul c β)
@[simp] theorem smul_W_O (c : ℝ) : (c • β).W_O = c • β.W_O := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl (i, j))))
    (equivL2_smul c β)
@[simp] theorem smul_W_K (c : ℝ) : (c • β).W_K = c • β.W_K := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl (i, j)))))
    (equivL2_smul c β)
@[simp] theorem smul_W_Q (c : ℝ) : (c • β).W_Q = c • β.W_Q := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr (.inl (i, j))))))
    (equivL2_smul c β)
@[simp] theorem smul_W_V (c : ℝ) : (c • β).W_V = c • β.W_V := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inl (i, j))))))) (equivL2_smul c β)
@[simp] theorem smul_W_2 (c : ℝ) : (c • β).W_2 = c • β.W_2 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))) (equivL2_smul c β)
@[simp] theorem smul_W_1 (c : ℝ) : (c • β).W_1 = c • β.W_1 := by
  ext i j
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦
    z (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))) (equivL2_smul c β)

/-- Squared Euclidean/Frobenius norm decomposition of `BackboneWeights` in coordinates. -/
theorem norm_sq_eq_sum :
    ‖β‖ ^ 2 = (∑ n : Fin N, ‖β.p n‖ ^ 2) +
      (∑ i : Fin d, ∑ j : Fin m, (β.W_O i j) ^ 2) +
      (∑ i : Fin m, ∑ j : Fin d, (β.W_K i j) ^ 2) +
      (∑ i : Fin m, ∑ j : Fin d, (β.W_Q i j) ^ 2) +
      (∑ i : Fin m, ∑ j : Fin d, (β.W_V i j) ^ 2) +
      (∑ i : Fin d, ∑ j : Fin r, (β.W_2 i j) ^ 2) +
      (∑ i : Fin r, ∑ j : Fin d, (β.W_1 i j) ^ 2) := by
  rw [norm_eq_equivL2, EuclideanSpace.real_norm_sq_eq]
  simp only [equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, EuclideanSpace.real_norm_sq_eq]
  ring

private lemma sum_sum_mul_comm {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) :
    (∑ i : Fin a, ∑ j : Fin b, B i j * A i j) =
      ∑ i : Fin a, ∑ j : Fin b, A i j * B i j :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Inner product decomposition of `BackboneWeights`. -/
theorem inner_eq :
    ⟪β₁, β₂⟫_ℝ = (∑ n : Fin N, ⟪β₁.p n, β₂.p n⟫_ℝ) +
      (∑ i : Fin d, ∑ j : Fin m, β₁.W_O i j * β₂.W_O i j) +
      (∑ i : Fin m, ∑ j : Fin d, β₁.W_K i j * β₂.W_K i j) +
      (∑ i : Fin m, ∑ j : Fin d, β₁.W_Q i j * β₂.W_Q i j) +
      (∑ i : Fin m, ∑ j : Fin d, β₁.W_V i j * β₂.W_V i j) +
      (∑ i : Fin d, ∑ j : Fin r, β₁.W_2 i j * β₂.W_2 i j) +
      (∑ i : Fin r, ∑ j : Fin d, β₁.W_1 i j * β₂.W_1 i j) := by
  change ⟪equivL2 N d m r β₁, equivL2 N d m r β₂⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [sum_sum_mul_comm β₁.W_O β₂.W_O, sum_sum_mul_comm β₁.W_K β₂.W_K,
    sum_sum_mul_comm β₁.W_Q β₂.W_Q, sum_sum_mul_comm β₁.W_V β₂.W_V,
    sum_sum_mul_comm β₁.W_2 β₂.W_2, sum_sum_mul_comm β₁.W_1 β₂.W_1]
  ring

private lemma mat_sum_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    0 ≤ ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem norm_p_apply_le (n : Fin N) : ‖β.p n‖ ≤ ‖β‖ := by
  have hsq : ‖β.p n‖ ^ 2 ≤ ‖β‖ ^ 2 := by
    rw [β.norm_sq_eq_sum]
    have h1 : ‖β.p n‖ ^ 2 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin N ↦ ‖β.p k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_V, mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma entry_le_of_sq_sum_le {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hsum : ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2 ≤ R ^ 2)
    (i : Fin a) (j : Fin b) : |M i j| ≤ R := by
  have h1 : (M i j) ^ 2 ≤ ∑ j' : Fin b, (M i j') ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin b, (M i j') ^ 2 ≤ ∑ i' : Fin a, ∑ j' : Fin b, (M i' j') ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : |M i j| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; linarith
  exact (abs_le_of_sq_le_sq' hsq hR).2

theorem abs_W_O_apply_le (i : Fin d) (j : Fin m) : |β.W_O i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q, mat_sum_nonneg β.W_V,
      mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]) i j

theorem abs_W_K_apply_le (i : Fin m) (j : Fin d) : |β.W_K i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_Q, mat_sum_nonneg β.W_V,
      mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]) i j

theorem abs_W_Q_apply_le (i : Fin m) (j : Fin d) : |β.W_Q i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_V,
      mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]) i j

theorem abs_W_V_apply_le (i : Fin m) (j : Fin d) : |β.W_V i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]) i j

theorem abs_W_2_apply_le (i : Fin d) (j : Fin r) : |β.W_2 i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_V, mat_sum_nonneg β.W_1]) i j

theorem abs_W_1_apply_le (i : Fin r) (j : Fin d) : |β.W_1 i j| ≤ ‖β‖ :=
  entry_le_of_sq_sum_le (norm_nonneg β) (by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_V, mat_sum_nonneg β.W_2]) i j

theorem norm_W_O_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin m)) :
    ‖β.W_O.toEuclideanLin v‖ ≤ ‖β‖ * ‖v‖ := by
  have hsum : ∑ i, ∑ j, (β.W_O i j) ^ 2 ≤ ‖β‖ ^ 2 := by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q, mat_sum_nonneg β.W_V,
      mat_sum_nonneg β.W_2, mat_sum_nonneg β.W_1]
  have hsq : ‖β.W_O.toEuclideanLin v‖ ^ 2 ≤ (‖β‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_toEuclideanLin_sq_le_sum β.W_O v).trans
      (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

theorem norm_W_2_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin r)) :
    ‖β.W_2.toEuclideanLin v‖ ≤ ‖β‖ * ‖v‖ := by
  have hsum : ∑ i, ∑ j, (β.W_2 i j) ^ 2 ≤ ‖β‖ ^ 2 := by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_V, mat_sum_nonneg β.W_1]
  have hsq : ‖β.W_2.toEuclideanLin v‖ ^ 2 ≤ (‖β‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_toEuclideanLin_sq_le_sum β.W_2 v).trans
      (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

theorem norm_W_1_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖β.W_1.toEuclideanLin v‖ ≤ ‖β‖ * ‖v‖ := by
  have hsum : ∑ i, ∑ j, (β.W_1 i j) ^ 2 ≤ ‖β‖ ^ 2 := by
    rw [β.norm_sq_eq_sum]
    have hp : 0 ≤ ∑ k : Fin N, ‖β.p k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [mat_sum_nonneg β.W_O, mat_sum_nonneg β.W_K, mat_sum_nonneg β.W_Q,
      mat_sum_nonneg β.W_V, mat_sum_nonneg β.W_2]
  have hsq : ‖β.W_1.toEuclideanLin v‖ ^ 2 ≤ (‖β‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_toEuclideanLin_sq_le_sum β.W_1 v).trans
      (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end BackboneWeights

/-! ### 3. `TiedWeights` and `UntiedWeights` -/

/-- Weight-tied single-layer transformer parameters
$\boldsymbol{\theta} = (\mathbf{e} = \mathbf{a}, \{\mathbf{p}_n\}_{n=1}^N, \mathbf{W}_O,
\mathbf{W}_K, \mathbf{W}_Q, \mathbf{W}_V, \mathbf{W}_2, \mathbf{W}_1, b) \in \mathbb{R}^{D-d}$
in which token embedding $\mathbf{e}$ and linear head weight $\mathbf{a}$ are tied. -/
@[ext]
structure TiedWeights (N d m r : ℕ) where
  /-- Tied token embedding and linear readout weight $\mathbf{e} = \mathbf{a} \in \mathbb{R}^d$.
  -/
  a : EuclideanSpace ℝ (Fin d)
  /-- Positional embeddings $\mathbf{p}_n \in \mathbb{R}^d$. -/
  p : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Attention output projection $\mathbf{W}_O \in \mathbb{R}^{d \times m}$. -/
  W_O : Matrix (Fin d) (Fin m) ℝ
  /-- Attention key matrix $\mathbf{W}_K \in \mathbb{R}^{m \times d}$. -/
  W_K : Matrix (Fin m) (Fin d) ℝ
  /-- Attention query matrix $\mathbf{W}_Q \in \mathbb{R}^{m \times d}$. -/
  W_Q : Matrix (Fin m) (Fin d) ℝ
  /-- Attention value matrix $\mathbf{W}_V \in \mathbb{R}^{m \times d}$. -/
  W_V : Matrix (Fin m) (Fin d) ℝ
  /-- Feed-forward second layer matrix $\mathbf{W}_2 \in \mathbb{R}^{d \times r}$. -/
  W_2 : Matrix (Fin d) (Fin r) ℝ
  /-- Feed-forward first layer matrix $\mathbf{W}_1 \in \mathbb{R}^{r \times d}$. -/
  W_1 : Matrix (Fin r) (Fin d) ℝ
  /-- Linear readout bias $b \in \mathbb{R}$. -/
  b : ℝ

namespace TiedWeights

variable {N d m r : ℕ} (θ θ₁ θ₂ : TiedWeights N d m r)

/-- In the weight-tied regime, token embedding $\mathbf{e}$ coincides with $\mathbf{a}$. -/
def e : EuclideanSpace ℝ (Fin d) := θ.a

@[simp] theorem e_eq_a : θ.e = θ.a := by rfl

/-- Projection of weight-tied parameters onto `BackboneWeights`. -/
def backbone : BackboneWeights N d m r := ⟨θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1⟩

/-- Reconstructing `TiedWeights` from $\boldsymbol{\alpha} = (b, \mathbf{a})$ and backbone
$\boldsymbol{\beta}$. -/
def ofAlphaBeta (b : ℝ) (a : EuclideanSpace ℝ (Fin d)) (β : BackboneWeights N d m r) :
    TiedWeights N d m r :=
  ⟨a, β.p, β.W_O, β.W_K, β.W_Q, β.W_V, β.W_2, β.W_1, b⟩

@[simp] theorem ofAlphaBeta_a (b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a β).a = a := by rfl
@[simp] theorem ofAlphaBeta_b (b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a β).b = b := by rfl
@[simp] theorem ofAlphaBeta_backbone (b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a β).backbone = β := by rfl
@[simp] theorem ofAlphaBeta_self : ofAlphaBeta θ.b θ.a θ.backbone = θ := by rfl

/-- Flat finite coordinate index type for `TiedWeights N d m r`. -/
abbrev Idx (N d m r : ℕ) := Unit ⊕ Fin d ⊕ BackboneWeights.Idx N d m r

/-- Flat equivalence identifying `TiedWeights N d m r` with `EuclideanSpace ℝ (Idx N d m r)`. -/
noncomputable def equivL2 (N d m r : ℕ) :
    TiedWeights N d m r ≃ EuclideanSpace ℝ (Idx N d m r) where
  toFun x := WithLp.toLp 2 <|
    Sum.elim (fun _ ↦ x.b) <|
      Sum.elim (fun j ↦ x.a j) (fun k ↦ BackboneWeights.equivL2 N d m r x.backbone k)
  invFun z := ofAlphaBeta (z (.inl ())) (WithLp.toLp 2 fun j ↦ z (.inr (.inl j)))
    ((BackboneWeights.equivL2 N d m r).symm (WithLp.toLp 2 fun k ↦ z (.inr (.inr k))))
  left_inv x := by
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : (WithLp.toLp 2 fun k ↦ (BackboneWeights.equivL2 N d m r x.backbone).ofLp k) =
        BackboneWeights.equivL2 N d m r x.backbone := by ext k; rfl
    rw [h1, (BackboneWeights.equivL2 N d m r).symm_apply_apply]
    ext <;> rfl
  right_inv z := by
    ext k
    rcases k with ⟨⟩ | j | k
    · rfl
    · rfl
    · change BackboneWeights.equivL2 N d m r
        ((BackboneWeights.equivL2 N d m r).symm (WithLp.toLp 2 fun k' ↦ z (.inr (.inr k')))) k = _
      rw [(BackboneWeights.equivL2 N d m r).apply_symm_apply]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (TiedWeights N d m r) :=
  (equivL2 N d m r).normedAddCommGroup

theorem equivL2_zero : equivL2 N d m r (0 : TiedWeights N d m r) = 0 :=
  (equivL2 N d m r).apply_symm_apply 0
theorem equivL2_add (x y : TiedWeights N d m r) :
    equivL2 N d m r (x + y) = equivL2 N d m r x + equivL2 N d m r y :=
  (equivL2 N d m r).apply_symm_apply _
theorem equivL2_sub (x y : TiedWeights N d m r) :
    equivL2 N d m r (x - y) = equivL2 N d m r x - equivL2 N d m r y := by
  rw [sub_eq_add_neg, equivL2_add]
  have hneg : equivL2 N d m r (-y) = -equivL2 N d m r y := (equivL2 N d m r).apply_symm_apply _
  rw [hneg, sub_eq_add_neg]
theorem equivL2_neg (x : TiedWeights N d m r) :
    equivL2 N d m r (-x) = -equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _
theorem norm_eq_equivL2 (x : TiedWeights N d m r) : ‖x‖ = ‖equivL2 N d m r x‖ := rfl

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (TiedWeights N d m r) where
  smul c x := (equivL2 N d m r).symm (c • equivL2 N d m r x)
  one_smul x := by
    change (equivL2 N d m r).symm ((1 : ℝ) • equivL2 N d m r x) = x
    apply (equivL2 N d m r).injective; rw [(equivL2 N d m r).apply_symm_apply, one_smul]
  mul_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ * c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm
        (c₁ • equivL2 N d m r ((equivL2 N d m r).symm (c₂ • equivL2 N d m r x)))
    rw [(equivL2 N d m r).apply_symm_apply, mul_smul]
  smul_zero c := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r 0) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, smul_zero]
  smul_add c x y := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r (x + y)) =
      (equivL2 N d m r).symm (c • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c • equivL2 N d m r y)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, equivL2_add, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply, smul_add]
  add_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ + c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm (c₁ • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c₂ • equivL2 N d m r x)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, add_smul]
  zero_smul x := by
    change (equivL2 N d m r).symm ((0 : ℝ) • equivL2 N d m r x) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, zero_smul]
  norm_smul_le c x := by
    change ‖(equivL2 N d m r).symm (c • equivL2 N d m r x)‖ ≤ ‖c‖ * ‖x‖
    rw [norm_eq_equivL2, norm_eq_equivL2, (equivL2 N d m r).apply_symm_apply]
    exact norm_smul_le c (equivL2 N d m r x)
  inner x y := ⟪equivL2 N d m r x, equivL2 N d m r y⟫_ℝ
  norm_sq_eq_re_inner x := by
    rw [norm_eq_equivL2]
    exact norm_sq_eq_re_inner (equivL2 N d m r x)
  conj_inner_symm x y := inner_conj_symm (equivL2 N d m r x) (equivL2 N d m r y)
  add_left x y z := by
    change ⟪equivL2 N d m r (x + y), equivL2 N d m r z⟫_ℝ = _
    rw [equivL2_add]
    exact inner_add_left (equivL2 N d m r x) (equivL2 N d m r y) (equivL2 N d m r z)
  smul_left x y c := by
    change ⟪equivL2 N d m r ((equivL2 N d m r).symm (c • equivL2 N d m r x)),
        equivL2 N d m r y⟫_ℝ = _
    rw [(equivL2 N d m r).apply_symm_apply]
    exact inner_smul_left (equivL2 N d m r x) (equivL2 N d m r y) c

theorem equivL2_smul (c : ℝ) (x : TiedWeights N d m r) :
    equivL2 N d m r (c • x) = c • equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _

/-- Linear isomorphism identifying `TiedWeights N d m r` with
`EuclideanSpace ℝ (TiedWeights.Idx N d m r)`. -/
noncomputable def linearEquivL2 (N d m r : ℕ) :
    TiedWeights N d m r ≃ₗ[ℝ] EuclideanSpace ℝ (Idx N d m r) where
  __ := equivL2 N d m r
  map_add' := equivL2_add
  map_smul' c x := by simp [equivL2_smul]

instance instFiniteDimensional : FiniteDimensional ℝ (TiedWeights N d m r) :=
  (linearEquivL2 N d m r).symm.finiteDimensional

@[simp] theorem zero_b : (0 : TiedWeights N d m r).b = 0 :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ()))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_a : (0 : TiedWeights N d m r).a = 0 := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_backbone : (0 : TiedWeights N d m r).backbone = 0 := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_zero]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr k)))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_p : (0 : TiedWeights N d m r).p = 0 := by
  change (0 : TiedWeights N d m r).backbone.p = 0; rw [zero_backbone, BackboneWeights.zero_p]
@[simp] theorem zero_W_O : (0 : TiedWeights N d m r).W_O = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_O = 0; rw [zero_backbone, BackboneWeights.zero_W_O]
@[simp] theorem zero_W_K : (0 : TiedWeights N d m r).W_K = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_K = 0; rw [zero_backbone, BackboneWeights.zero_W_K]
@[simp] theorem zero_W_Q : (0 : TiedWeights N d m r).W_Q = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_Q = 0; rw [zero_backbone, BackboneWeights.zero_W_Q]
@[simp] theorem zero_W_V : (0 : TiedWeights N d m r).W_V = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_V = 0; rw [zero_backbone, BackboneWeights.zero_W_V]
@[simp] theorem zero_W_2 : (0 : TiedWeights N d m r).W_2 = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_2 = 0; rw [zero_backbone, BackboneWeights.zero_W_2]
@[simp] theorem zero_W_1 : (0 : TiedWeights N d m r).W_1 = 0 := by
  change (0 : TiedWeights N d m r).backbone.W_1 = 0; rw [zero_backbone, BackboneWeights.zero_W_1]

@[simp] theorem add_b : (θ₁ + θ₂).b = θ₁.b + θ₂.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_add θ₁ θ₂)
@[simp] theorem add_a : (θ₁ + θ₂).a = θ₁.a + θ₂.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_add θ₁ θ₂)
@[simp] theorem add_backbone : (θ₁ + θ₂).backbone = θ₁.backbone + θ₂.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_add]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr k))) (equivL2_add θ₁ θ₂)
@[simp] theorem add_p : (θ₁ + θ₂).p = θ₁.p + θ₂.p := by
  change (θ₁ + θ₂).backbone.p = θ₁.backbone.p + θ₂.backbone.p
  rw [add_backbone, BackboneWeights.add_p]
@[simp] theorem add_W_O : (θ₁ + θ₂).W_O = θ₁.W_O + θ₂.W_O := by
  change (θ₁ + θ₂).backbone.W_O = θ₁.backbone.W_O + θ₂.backbone.W_O
  rw [add_backbone, BackboneWeights.add_W_O]
@[simp] theorem add_W_K : (θ₁ + θ₂).W_K = θ₁.W_K + θ₂.W_K := by
  change (θ₁ + θ₂).backbone.W_K = θ₁.backbone.W_K + θ₂.backbone.W_K
  rw [add_backbone, BackboneWeights.add_W_K]
@[simp] theorem add_W_Q : (θ₁ + θ₂).W_Q = θ₁.W_Q + θ₂.W_Q := by
  change (θ₁ + θ₂).backbone.W_Q = θ₁.backbone.W_Q + θ₂.backbone.W_Q
  rw [add_backbone, BackboneWeights.add_W_Q]
@[simp] theorem add_W_V : (θ₁ + θ₂).W_V = θ₁.W_V + θ₂.W_V := by
  change (θ₁ + θ₂).backbone.W_V = θ₁.backbone.W_V + θ₂.backbone.W_V
  rw [add_backbone, BackboneWeights.add_W_V]
@[simp] theorem add_W_2 : (θ₁ + θ₂).W_2 = θ₁.W_2 + θ₂.W_2 := by
  change (θ₁ + θ₂).backbone.W_2 = θ₁.backbone.W_2 + θ₂.backbone.W_2
  rw [add_backbone, BackboneWeights.add_W_2]
@[simp] theorem add_W_1 : (θ₁ + θ₂).W_1 = θ₁.W_1 + θ₂.W_1 := by
  change (θ₁ + θ₂).backbone.W_1 = θ₁.backbone.W_1 + θ₂.backbone.W_1
  rw [add_backbone, BackboneWeights.add_W_1]

@[simp] theorem sub_b : (θ₁ - θ₂).b = θ₁.b - θ₂.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_sub θ₁ θ₂)
@[simp] theorem sub_a : (θ₁ - θ₂).a = θ₁.a - θ₂.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_sub θ₁ θ₂)
@[simp] theorem sub_backbone : (θ₁ - θ₂).backbone = θ₁.backbone - θ₂.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_sub]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr k))) (equivL2_sub θ₁ θ₂)

@[simp] theorem smul_b (c : ℝ) : (c • θ).b = c • θ.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_smul c θ)
@[simp] theorem smul_a (c : ℝ) : (c • θ).a = c • θ.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_smul c θ)
@[simp] theorem smul_backbone (c : ℝ) : (c • θ).backbone = c • θ.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_smul]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr k))) (equivL2_smul c θ)
@[simp] theorem smul_p (c : ℝ) : (c • θ).p = c • θ.p := by
  change (c • θ).backbone.p = c • θ.backbone.p; rw [smul_backbone, BackboneWeights.smul_p]
@[simp] theorem smul_W_O (c : ℝ) : (c • θ).W_O = c • θ.W_O := by
  change (c • θ).backbone.W_O = c • θ.backbone.W_O; rw [smul_backbone, BackboneWeights.smul_W_O]
@[simp] theorem smul_W_2 (c : ℝ) : (c • θ).W_2 = c • θ.W_2 := by
  change (c • θ).backbone.W_2 = c • θ.backbone.W_2; rw [smul_backbone, BackboneWeights.smul_W_2]
@[simp] theorem smul_W_1 (c : ℝ) : (c • θ).W_1 = c • θ.W_1 := by
  change (c • θ).backbone.W_1 = c • θ.backbone.W_1; rw [smul_backbone, BackboneWeights.smul_W_1]

/-- Squared Euclidean/Frobenius norm of `TiedWeights`. -/
theorem norm_sq_eq : ‖θ‖ ^ 2 = θ.b ^ 2 + ‖θ.a‖ ^ 2 + ‖θ.backbone‖ ^ 2 := by
  rw [norm_eq_equivL2, EuclideanSpace.real_norm_sq_eq, BackboneWeights.norm_eq_equivL2,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Inner product formula for `TiedWeights`. -/
theorem inner_eq :
    ⟪θ₁, θ₂⟫_ℝ = θ₁.b * θ₂.b + ⟪θ₁.a, θ₂.a⟫_ℝ + ⟪θ₁.backbone, θ₂.backbone⟫_ℝ := by
  change ⟪equivL2 N d m r θ₁, equivL2 N d m r θ₂⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = θ₁.b * θ₂.b + ⟪θ₁.a, θ₂.a⟫_ℝ +
    ⟪BackboneWeights.equivL2 N d m r θ₁.backbone, BackboneWeights.equivL2 N d m r θ₂.backbone⟫_ℝ
  simp only [star_trivial, dotProduct, equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp,
    Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    EuclideanSpace.inner_eq_star_dotProduct]
  ring

theorem abs_b_le : |θ.b| ≤ ‖θ‖ := by
  have hsq : |θ.b| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq, sq_abs]; linarith [sq_nonneg ‖θ.a‖, sq_nonneg ‖θ.backbone‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_a_le : ‖θ.a‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.a‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq]; linarith [sq_nonneg θ.b, sq_nonneg ‖θ.backbone‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_backbone_le : ‖θ.backbone‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.backbone‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq]; linarith [sq_nonneg θ.b, sq_nonneg ‖θ.a‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_p_apply_le (n : Fin N) : ‖θ.p n‖ ≤ ‖θ‖ :=
  (θ.backbone.norm_p_apply_le n).trans θ.norm_backbone_le

theorem norm_W_O_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin m)) :
    ‖θ.W_O.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_O_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

theorem norm_W_2_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin r)) :
    ‖θ.W_2.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_2_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

theorem norm_W_1_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖θ.W_1.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_1_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

/-- Continuous linear projection `θ ↦ θ.a` on `TiedWeights`. -/
noncomputable def aCLM : TiedWeights N d m r →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous ⟨⟨a, add_a⟩, fun c x ↦ smul_a x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact norm_a_le θ)

/-- Continuous linear projection `θ ↦ θ.b` on `TiedWeights`. -/
noncomputable def bCLM : TiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨b, add_b⟩, fun c x ↦ smul_b x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_b_le θ)

@[simp] theorem aCLM_apply : aCLM θ = θ.a := by rfl
@[simp] theorem bCLM_apply : bCLM θ = θ.b := by rfl

end TiedWeights

/-- Non-weight-tied (general) single-layer transformer parameters
$\bar{\boldsymbol{\theta}} = (\mathbf{e}, \{\mathbf{p}_n\}_{n=1}^N, \mathbf{W}_O, \mathbf{W}_K,
\mathbf{W}_Q, \mathbf{W}_V, \mathbf{W}_2, \mathbf{W}_1, b, \mathbf{a}) \in \mathbb{R}^D$
in which token embedding $\mathbf{e}$ and linear readout $\mathbf{a}$ are independent. -/
@[ext]
structure UntiedWeights (N d m r : ℕ) where
  /-- Token embedding difference vector $\mathbf{e} = \mathbf{e}_1 - \mathbf{e}_0 \in
  \mathbb{R}^d$. -/
  e : EuclideanSpace ℝ (Fin d)
  /-- Positional embeddings $\mathbf{p}_n \in \mathbb{R}^d$. -/
  p : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Attention output projection $\mathbf{W}_O \in \mathbb{R}^{d \times m}$. -/
  W_O : Matrix (Fin d) (Fin m) ℝ
  /-- Attention key matrix $\mathbf{W}_K \in \mathbb{R}^{m \times d}$. -/
  W_K : Matrix (Fin m) (Fin d) ℝ
  /-- Attention query matrix $\mathbf{W}_Q \in \mathbb{R}^{m \times d}$. -/
  W_Q : Matrix (Fin m) (Fin d) ℝ
  /-- Attention value matrix $\mathbf{W}_V \in \mathbb{R}^{m \times d}$. -/
  W_V : Matrix (Fin m) (Fin d) ℝ
  /-- Feed-forward second layer matrix $\mathbf{W}_2 \in \mathbb{R}^{d \times r}$. -/
  W_2 : Matrix (Fin d) (Fin r) ℝ
  /-- Feed-forward first layer matrix $\mathbf{W}_1 \in \mathbb{R}^{r \times d}$. -/
  W_1 : Matrix (Fin r) (Fin d) ℝ
  /-- Linear readout bias $b \in \mathbb{R}$. -/
  b : ℝ
  /-- Linear readout weight $\mathbf{a} \in \mathbb{R}^d$. -/
  a : EuclideanSpace ℝ (Fin d)

/-- Canonical embedding of weight-tied parameters $\boldsymbol{\theta} \in \mathbb{R}^{D-d}$ into
the non-weight-tied parameter space $\mathbb{R}^D$ setting $\mathbf{e} = \mathbf{a}$. -/
def TiedWeights.toUntied {N d m r : ℕ} (θ : TiedWeights N d m r) :
    UntiedWeights N d m r :=
  ⟨θ.a, θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1, θ.b, θ.a⟩

namespace UntiedWeights

variable {N d m r : ℕ} (θ θ₁ θ₂ : UntiedWeights N d m r)

/-- Projection of untied parameters onto `BackboneWeights`. -/
def backbone : BackboneWeights N d m r := ⟨θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1⟩

/-- Reconstructing `UntiedWeights` from $(b, \mathbf{a}, \mathbf{e})$ and backbone
$\boldsymbol{\beta}$. -/
def ofAlphaBeta (b : ℝ) (a e : EuclideanSpace ℝ (Fin d)) (β : BackboneWeights N d m r) :
    UntiedWeights N d m r :=
  ⟨e, β.p, β.W_O, β.W_K, β.W_Q, β.W_V, β.W_2, β.W_1, b, a⟩

@[simp] theorem ofAlphaBeta_e (b : ℝ) (a e : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a e β).e = e := by rfl
@[simp] theorem ofAlphaBeta_b (b : ℝ) (a e : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a e β).b = b := by rfl
@[simp] theorem ofAlphaBeta_a (b : ℝ) (a e : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a e β).a = a := by rfl
@[simp] theorem ofAlphaBeta_backbone (b : ℝ) (a e : EuclideanSpace ℝ (Fin d))
    (β : BackboneWeights N d m r) : (ofAlphaBeta b a e β).backbone = β := by rfl
@[simp] theorem ofAlphaBeta_self : ofAlphaBeta θ.b θ.a θ.e θ.backbone = θ := by rfl

/-- Flat finite coordinate index type for `UntiedWeights N d m r`. -/
abbrev Idx (N d m r : ℕ) := Unit ⊕ Fin d ⊕ Fin d ⊕ BackboneWeights.Idx N d m r

/-- Flat equivalence identifying `UntiedWeights N d m r` with `EuclideanSpace ℝ (Idx N d m r)`. -/
noncomputable def equivL2 (N d m r : ℕ) :
    UntiedWeights N d m r ≃ EuclideanSpace ℝ (Idx N d m r) where
  toFun x := WithLp.toLp 2 <|
    Sum.elim (fun _ ↦ x.b) <| Sum.elim (fun j ↦ x.a j) <|
    Sum.elim (fun j ↦ x.e j) (fun k ↦ BackboneWeights.equivL2 N d m r x.backbone k)
  invFun z := ofAlphaBeta (z (.inl ())) (WithLp.toLp 2 fun j ↦ z (.inr (.inl j)))
    (WithLp.toLp 2 fun j ↦ z (.inr (.inr (.inl j))))
    ((BackboneWeights.equivL2 N d m r).symm (WithLp.toLp 2 fun k ↦ z (.inr (.inr (.inr k)))))
  left_inv x := by
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : (WithLp.toLp 2 fun k ↦ (BackboneWeights.equivL2 N d m r x.backbone).ofLp k) =
        BackboneWeights.equivL2 N d m r x.backbone := by ext k; rfl
    rw [h1, (BackboneWeights.equivL2 N d m r).symm_apply_apply]
    ext <;> rfl
  right_inv z := by
    ext k
    rcases k with ⟨⟩ | j | j | k
    · rfl
    · rfl
    · rfl
    · change BackboneWeights.equivL2 N d m r
        ((BackboneWeights.equivL2 N d m r).symm
          (WithLp.toLp 2 fun k' ↦ z (.inr (.inr (.inr k'))))) k = _
      rw [(BackboneWeights.equivL2 N d m r).apply_symm_apply]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (UntiedWeights N d m r) :=
  (equivL2 N d m r).normedAddCommGroup

theorem equivL2_zero : equivL2 N d m r (0 : UntiedWeights N d m r) = 0 :=
  (equivL2 N d m r).apply_symm_apply 0
theorem equivL2_add (x y : UntiedWeights N d m r) :
    equivL2 N d m r (x + y) = equivL2 N d m r x + equivL2 N d m r y :=
  (equivL2 N d m r).apply_symm_apply _
theorem equivL2_sub (x y : UntiedWeights N d m r) :
    equivL2 N d m r (x - y) = equivL2 N d m r x - equivL2 N d m r y := by
  rw [sub_eq_add_neg, equivL2_add]
  have hneg : equivL2 N d m r (-y) = -equivL2 N d m r y := (equivL2 N d m r).apply_symm_apply _
  rw [hneg, sub_eq_add_neg]
theorem equivL2_neg (x : UntiedWeights N d m r) :
    equivL2 N d m r (-x) = -equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _
theorem norm_eq_equivL2 (x : UntiedWeights N d m r) : ‖x‖ = ‖equivL2 N d m r x‖ := rfl

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (UntiedWeights N d m r) where
  smul c x := (equivL2 N d m r).symm (c • equivL2 N d m r x)
  one_smul x := by
    change (equivL2 N d m r).symm ((1 : ℝ) • equivL2 N d m r x) = x
    apply (equivL2 N d m r).injective; rw [(equivL2 N d m r).apply_symm_apply, one_smul]
  mul_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ * c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm
        (c₁ • equivL2 N d m r ((equivL2 N d m r).symm (c₂ • equivL2 N d m r x)))
    rw [(equivL2 N d m r).apply_symm_apply, mul_smul]
  smul_zero c := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r 0) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, smul_zero]
  smul_add c x y := by
    change (equivL2 N d m r).symm (c • equivL2 N d m r (x + y)) =
      (equivL2 N d m r).symm (c • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c • equivL2 N d m r y)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, equivL2_add, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply, smul_add]
  add_smul c₁ c₂ x := by
    change (equivL2 N d m r).symm ((c₁ + c₂) • equivL2 N d m r x) =
      (equivL2 N d m r).symm (c₁ • equivL2 N d m r x) +
        (equivL2 N d m r).symm (c₂ • equivL2 N d m r x)
    apply (equivL2 N d m r).injective
    rw [equivL2_add, (equivL2 N d m r).apply_symm_apply, (equivL2 N d m r).apply_symm_apply,
      (equivL2 N d m r).apply_symm_apply, add_smul]
  zero_smul x := by
    change (equivL2 N d m r).symm ((0 : ℝ) • equivL2 N d m r x) = 0
    apply (equivL2 N d m r).injective
    rw [(equivL2 N d m r).apply_symm_apply, equivL2_zero, zero_smul]
  norm_smul_le c x := by
    change ‖(equivL2 N d m r).symm (c • equivL2 N d m r x)‖ ≤ ‖c‖ * ‖x‖
    rw [norm_eq_equivL2, norm_eq_equivL2, (equivL2 N d m r).apply_symm_apply]
    exact norm_smul_le c (equivL2 N d m r x)
  inner x y := ⟪equivL2 N d m r x, equivL2 N d m r y⟫_ℝ
  norm_sq_eq_re_inner x := by
    rw [norm_eq_equivL2]
    exact norm_sq_eq_re_inner (equivL2 N d m r x)
  conj_inner_symm x y := inner_conj_symm (equivL2 N d m r x) (equivL2 N d m r y)
  add_left x y z := by
    change ⟪equivL2 N d m r (x + y), equivL2 N d m r z⟫_ℝ = _
    rw [equivL2_add]
    exact inner_add_left (equivL2 N d m r x) (equivL2 N d m r y) (equivL2 N d m r z)
  smul_left x y c := by
    change ⟪equivL2 N d m r ((equivL2 N d m r).symm (c • equivL2 N d m r x)),
        equivL2 N d m r y⟫_ℝ = _
    rw [(equivL2 N d m r).apply_symm_apply]
    exact inner_smul_left (equivL2 N d m r x) (equivL2 N d m r y) c

theorem equivL2_smul (c : ℝ) (x : UntiedWeights N d m r) :
    equivL2 N d m r (c • x) = c • equivL2 N d m r x :=
  (equivL2 N d m r).apply_symm_apply _

/-- Linear isomorphism identifying `UntiedWeights N d m r` with
`EuclideanSpace ℝ (UntiedWeights.Idx N d m r)`. -/
noncomputable def linearEquivL2 (N d m r : ℕ) :
    UntiedWeights N d m r ≃ₗ[ℝ] EuclideanSpace ℝ (Idx N d m r) where
  __ := equivL2 N d m r
  map_add' := equivL2_add
  map_smul' c x := by simp [equivL2_smul]

instance instFiniteDimensional : FiniteDimensional ℝ (UntiedWeights N d m r) :=
  (linearEquivL2 N d m r).symm.finiteDimensional

@[simp] theorem zero_b : (0 : UntiedWeights N d m r).b = 0 :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ()))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_a : (0 : UntiedWeights N d m r).a = 0 := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_e : (0 : UntiedWeights N d m r).e = 0 := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl j))))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_backbone : (0 : UntiedWeights N d m r).backbone = 0 := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_zero]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr k))))
    (equivL2_zero (N := N) (d := d))
@[simp] theorem zero_p : (0 : UntiedWeights N d m r).p = 0 := by
  change (0 : UntiedWeights N d m r).backbone.p = 0; rw [zero_backbone, BackboneWeights.zero_p]
@[simp] theorem zero_W_O : (0 : UntiedWeights N d m r).W_O = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_O = 0
  rw [zero_backbone, BackboneWeights.zero_W_O]
@[simp] theorem zero_W_K : (0 : UntiedWeights N d m r).W_K = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_K = 0
  rw [zero_backbone, BackboneWeights.zero_W_K]
@[simp] theorem zero_W_Q : (0 : UntiedWeights N d m r).W_Q = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_Q = 0
  rw [zero_backbone, BackboneWeights.zero_W_Q]
@[simp] theorem zero_W_V : (0 : UntiedWeights N d m r).W_V = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_V = 0
  rw [zero_backbone, BackboneWeights.zero_W_V]
@[simp] theorem zero_W_2 : (0 : UntiedWeights N d m r).W_2 = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_2 = 0
  rw [zero_backbone, BackboneWeights.zero_W_2]
@[simp] theorem zero_W_1 : (0 : UntiedWeights N d m r).W_1 = 0 := by
  change (0 : UntiedWeights N d m r).backbone.W_1 = 0
  rw [zero_backbone, BackboneWeights.zero_W_1]

@[simp] theorem add_b : (θ₁ + θ₂).b = θ₁.b + θ₂.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_add θ₁ θ₂)
@[simp] theorem add_a : (θ₁ + θ₂).a = θ₁.a + θ₂.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_add θ₁ θ₂)
@[simp] theorem add_e : (θ₁ + θ₂).e = θ₁.e + θ₂.e := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl j))))
    (equivL2_add θ₁ θ₂)
@[simp] theorem add_backbone : (θ₁ + θ₂).backbone = θ₁.backbone + θ₂.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_add]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr k))))
    (equivL2_add θ₁ θ₂)
@[simp] theorem add_p : (θ₁ + θ₂).p = θ₁.p + θ₂.p := by
  change (θ₁ + θ₂).backbone.p = θ₁.backbone.p + θ₂.backbone.p
  rw [add_backbone, BackboneWeights.add_p]
@[simp] theorem add_W_O : (θ₁ + θ₂).W_O = θ₁.W_O + θ₂.W_O := by
  change (θ₁ + θ₂).backbone.W_O = θ₁.backbone.W_O + θ₂.backbone.W_O
  rw [add_backbone, BackboneWeights.add_W_O]
@[simp] theorem add_W_K : (θ₁ + θ₂).W_K = θ₁.W_K + θ₂.W_K := by
  change (θ₁ + θ₂).backbone.W_K = θ₁.backbone.W_K + θ₂.backbone.W_K
  rw [add_backbone, BackboneWeights.add_W_K]
@[simp] theorem add_W_Q : (θ₁ + θ₂).W_Q = θ₁.W_Q + θ₂.W_Q := by
  change (θ₁ + θ₂).backbone.W_Q = θ₁.backbone.W_Q + θ₂.backbone.W_Q
  rw [add_backbone, BackboneWeights.add_W_Q]
@[simp] theorem add_W_V : (θ₁ + θ₂).W_V = θ₁.W_V + θ₂.W_V := by
  change (θ₁ + θ₂).backbone.W_V = θ₁.backbone.W_V + θ₂.backbone.W_V
  rw [add_backbone, BackboneWeights.add_W_V]
@[simp] theorem add_W_2 : (θ₁ + θ₂).W_2 = θ₁.W_2 + θ₂.W_2 := by
  change (θ₁ + θ₂).backbone.W_2 = θ₁.backbone.W_2 + θ₂.backbone.W_2
  rw [add_backbone, BackboneWeights.add_W_2]
@[simp] theorem add_W_1 : (θ₁ + θ₂).W_1 = θ₁.W_1 + θ₂.W_1 := by
  change (θ₁ + θ₂).backbone.W_1 = θ₁.backbone.W_1 + θ₂.backbone.W_1
  rw [add_backbone, BackboneWeights.add_W_1]

@[simp] theorem sub_b : (θ₁ - θ₂).b = θ₁.b - θ₂.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_sub θ₁ θ₂)
@[simp] theorem sub_a : (θ₁ - θ₂).a = θ₁.a - θ₂.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_sub θ₁ θ₂)
@[simp] theorem sub_e : (θ₁ - θ₂).e = θ₁.e - θ₂.e := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl j))))
    (equivL2_sub θ₁ θ₂)
@[simp] theorem sub_backbone : (θ₁ - θ₂).backbone = θ₁.backbone - θ₂.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_sub]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr k))))
    (equivL2_sub θ₁ θ₂)

@[simp] theorem smul_b (c : ℝ) : (c • θ).b = c • θ.b :=
  congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inl ())) (equivL2_smul c θ)
@[simp] theorem smul_a (c : ℝ) : (c • θ).a = c • θ.a := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inl j)))
    (equivL2_smul c θ)
@[simp] theorem smul_e (c : ℝ) : (c • θ).e = c • θ.e := by
  ext j; exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inl j))))
    (equivL2_smul c θ)
@[simp] theorem smul_backbone (c : ℝ) : (c • θ).backbone = c • θ.backbone := by
  apply (BackboneWeights.equivL2 N d m r).injective
  ext k; rw [BackboneWeights.equivL2_smul]
  exact congr_arg (fun z : EuclideanSpace ℝ (Idx N d m r) ↦ z (.inr (.inr (.inr k))))
    (equivL2_smul c θ)
@[simp] theorem smul_p (c : ℝ) : (c • θ).p = c • θ.p := by
  change (c • θ).backbone.p = c • θ.backbone.p; rw [smul_backbone, BackboneWeights.smul_p]
@[simp] theorem smul_W_O (c : ℝ) : (c • θ).W_O = c • θ.W_O := by
  change (c • θ).backbone.W_O = c • θ.backbone.W_O; rw [smul_backbone, BackboneWeights.smul_W_O]
@[simp] theorem smul_W_K (c : ℝ) : (c • θ).W_K = c • θ.W_K := by
  change (c • θ).backbone.W_K = c • θ.backbone.W_K; rw [smul_backbone, BackboneWeights.smul_W_K]
@[simp] theorem smul_W_Q (c : ℝ) : (c • θ).W_Q = c • θ.W_Q := by
  change (c • θ).backbone.W_Q = c • θ.backbone.W_Q; rw [smul_backbone, BackboneWeights.smul_W_Q]
@[simp] theorem smul_W_V (c : ℝ) : (c • θ).W_V = c • θ.W_V := by
  change (c • θ).backbone.W_V = c • θ.backbone.W_V; rw [smul_backbone, BackboneWeights.smul_W_V]
@[simp] theorem smul_W_2 (c : ℝ) : (c • θ).W_2 = c • θ.W_2 := by
  change (c • θ).backbone.W_2 = c • θ.backbone.W_2; rw [smul_backbone, BackboneWeights.smul_W_2]
@[simp] theorem smul_W_1 (c : ℝ) : (c • θ).W_1 = c • θ.W_1 := by
  change (c • θ).backbone.W_1 = c • θ.backbone.W_1; rw [smul_backbone, BackboneWeights.smul_W_1]

/-- Squared Euclidean/Frobenius norm of `UntiedWeights`. -/
theorem norm_sq_eq : ‖θ‖ ^ 2 = θ.b ^ 2 + ‖θ.a‖ ^ 2 + ‖θ.e‖ ^ 2 + ‖θ.backbone‖ ^ 2 := by
  rw [norm_eq_equivL2, EuclideanSpace.real_norm_sq_eq, BackboneWeights.norm_eq_equivL2,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Inner product formula for `UntiedWeights`. -/
theorem inner_eq :
    ⟪θ₁, θ₂⟫_ℝ =
      θ₁.b * θ₂.b + ⟪θ₁.a, θ₂.a⟫_ℝ + ⟪θ₁.e, θ₂.e⟫_ℝ + ⟪θ₁.backbone, θ₂.backbone⟫_ℝ := by
  change ⟪equivL2 N d m r θ₁, equivL2 N d m r θ₂⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = θ₁.b * θ₂.b + ⟪θ₁.a, θ₂.a⟫_ℝ + ⟪θ₁.e, θ₂.e⟫_ℝ +
    ⟪BackboneWeights.equivL2 N d m r θ₁.backbone, BackboneWeights.equivL2 N d m r θ₂.backbone⟫_ℝ
  simp only [star_trivial, dotProduct, equivL2, Equiv.coe_fn_mk, WithLp.ofLp_toLp,
    Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    EuclideanSpace.inner_eq_star_dotProduct]
  ring

theorem abs_b_le : |θ.b| ≤ ‖θ‖ := by
  have hsq : |θ.b| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq, sq_abs]; linarith [sq_nonneg ‖θ.a‖, sq_nonneg ‖θ.e‖, sq_nonneg ‖θ.backbone‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_a_le : ‖θ.a‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.a‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq]; linarith [sq_nonneg θ.b, sq_nonneg ‖θ.e‖, sq_nonneg ‖θ.backbone‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_e_le : ‖θ.e‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.e‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq]; linarith [sq_nonneg θ.b, sq_nonneg ‖θ.a‖, sq_nonneg ‖θ.backbone‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_backbone_le : ‖θ.backbone‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.backbone‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [θ.norm_sq_eq]; linarith [sq_nonneg θ.b, sq_nonneg ‖θ.a‖, sq_nonneg ‖θ.e‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_p_apply_le (n : Fin N) : ‖θ.p n‖ ≤ ‖θ‖ :=
  (θ.backbone.norm_p_apply_le n).trans θ.norm_backbone_le
theorem abs_W_O_apply_le (i : Fin d) (j : Fin m) : |θ.W_O i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_O_apply_le i j).trans θ.norm_backbone_le
theorem abs_W_K_apply_le (i : Fin m) (j : Fin d) : |θ.W_K i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_K_apply_le i j).trans θ.norm_backbone_le
theorem abs_W_Q_apply_le (i : Fin m) (j : Fin d) : |θ.W_Q i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_Q_apply_le i j).trans θ.norm_backbone_le
theorem abs_W_V_apply_le (i : Fin m) (j : Fin d) : |θ.W_V i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_V_apply_le i j).trans θ.norm_backbone_le
theorem abs_W_2_apply_le (i : Fin d) (j : Fin r) : |θ.W_2 i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_2_apply_le i j).trans θ.norm_backbone_le
theorem abs_W_1_apply_le (i : Fin r) (j : Fin d) : |θ.W_1 i j| ≤ ‖θ‖ :=
  (θ.backbone.abs_W_1_apply_le i j).trans θ.norm_backbone_le

theorem norm_W_O_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin m)) :
    ‖θ.W_O.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_O_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

theorem norm_W_2_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin r)) :
    ‖θ.W_2.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_2_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

theorem norm_W_1_toEuclideanLin_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖θ.W_1.toEuclideanLin v‖ ≤ ‖θ‖ * ‖v‖ :=
  (θ.backbone.norm_W_1_toEuclideanLin_le v).trans
    (mul_le_mul_of_nonneg_right θ.norm_backbone_le (norm_nonneg v))

/-- Continuous linear projection `θ ↦ θ.e` on `UntiedWeights`. -/
noncomputable def eCLM : UntiedWeights N d m r →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous ⟨⟨e, add_e⟩, fun c x ↦ smul_e x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact norm_e_le θ)

/-- Continuous linear projection `θ ↦ θ.a` on `UntiedWeights`. -/
noncomputable def aCLM : UntiedWeights N d m r →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous ⟨⟨a, add_a⟩, fun c x ↦ smul_a x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact norm_a_le θ)

/-- Continuous linear projection `θ ↦ θ.b` on `UntiedWeights`. -/
noncomputable def bCLM : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨b, add_b⟩, fun c x ↦ smul_b x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_b_le θ)

/-- Continuous linear projection `θ ↦ θ.backbone` on `UntiedWeights`. -/
noncomputable def backboneCLM : UntiedWeights N d m r →L[ℝ] BackboneWeights N d m r :=
  LinearMap.mkContinuous ⟨⟨backbone, add_backbone⟩, fun c x ↦ smul_backbone x c⟩ 1
    (fun θ ↦ by rw [one_mul]; exact norm_backbone_le θ)

/-- Continuous linear projection `θ ↦ θ.p n` on `UntiedWeights`. -/
noncomputable def pAtCLM (n : Fin N) : UntiedWeights N d m r →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.p n, fun x y ↦ congr_fun (add_p x y) n⟩,
     fun c x ↦ congr_fun (smul_p x c) n⟩ 1
    (fun θ ↦ by rw [one_mul]; exact norm_p_apply_le θ n)

/-- Continuous linear projection `θ ↦ θ.W_O i j` on `UntiedWeights`. -/
noncomputable def W_OEntryCLM (i : Fin d) (j : Fin m) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_O i j, fun x y ↦ congr_fun (congr_fun (add_W_O x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_O x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_O_apply_le θ i j)

/-- Continuous linear projection `θ ↦ θ.W_K i j` on `UntiedWeights`. -/
noncomputable def W_KEntryCLM (i : Fin m) (j : Fin d) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_K i j, fun x y ↦ congr_fun (congr_fun (add_W_K x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_K x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_K_apply_le θ i j)

/-- Continuous linear projection `θ ↦ θ.W_Q i j` on `UntiedWeights`. -/
noncomputable def W_QEntryCLM (i : Fin m) (j : Fin d) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_Q i j, fun x y ↦ congr_fun (congr_fun (add_W_Q x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_Q x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_Q_apply_le θ i j)

/-- Continuous linear projection `θ ↦ θ.W_V i j` on `UntiedWeights`. -/
noncomputable def W_VEntryCLM (i : Fin m) (j : Fin d) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_V i j, fun x y ↦ congr_fun (congr_fun (add_W_V x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_V x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_V_apply_le θ i j)

/-- Continuous linear projection `θ ↦ θ.W_2 i j` on `UntiedWeights`. -/
noncomputable def W_2EntryCLM (i : Fin d) (j : Fin r) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_2 i j, fun x y ↦ congr_fun (congr_fun (add_W_2 x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_2 x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_2_apply_le θ i j)

/-- Continuous linear projection `θ ↦ θ.W_1 i j` on `UntiedWeights`. -/
noncomputable def W_1EntryCLM (i : Fin r) (j : Fin d) : UntiedWeights N d m r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun θ ↦ θ.W_1 i j, fun x y ↦ congr_fun (congr_fun (add_W_1 x y) i) j⟩,
     fun c x ↦ congr_fun (congr_fun (smul_W_1 x c) i) j⟩ 1
    (fun θ ↦ by rw [one_mul]; exact abs_W_1_apply_le θ i j)

@[simp] theorem eCLM_apply : eCLM θ = θ.e := by rfl
@[simp] theorem aCLM_apply : aCLM θ = θ.a := by rfl
@[simp] theorem bCLM_apply : bCLM θ = θ.b := by rfl
@[simp] theorem backboneCLM_apply : backboneCLM θ = θ.backbone := by rfl
@[simp] theorem pAtCLM_apply (n : Fin N) : pAtCLM n θ = θ.p n := by rfl
@[simp] theorem W_OEntryCLM_apply (i : Fin d) (j : Fin m) :
    W_OEntryCLM i j θ = θ.W_O i j := by rfl
@[simp] theorem W_KEntryCLM_apply (i : Fin m) (j : Fin d) :
    W_KEntryCLM i j θ = θ.W_K i j := by rfl
@[simp] theorem W_QEntryCLM_apply (i : Fin m) (j : Fin d) :
    W_QEntryCLM i j θ = θ.W_Q i j := by rfl
@[simp] theorem W_VEntryCLM_apply (i : Fin m) (j : Fin d) :
    W_VEntryCLM i j θ = θ.W_V i j := by rfl
@[simp] theorem W_2EntryCLM_apply (i : Fin d) (j : Fin r) :
    W_2EntryCLM i j θ = θ.W_2 i j := by rfl
@[simp] theorem W_1EntryCLM_apply (i : Fin r) (j : Fin d) :
    W_1EntryCLM i j θ = θ.W_1 i j := by rfl

end UntiedWeights

namespace TiedWeights

variable {N d m r : ℕ} (θ θ₁ θ₂ : TiedWeights N d m r)

@[simp] theorem toUntied_e : θ.toUntied.e = θ.a := by rfl
@[simp] theorem toUntied_p : θ.toUntied.p = θ.p := by rfl
@[simp] theorem toUntied_W_O : θ.toUntied.W_O = θ.W_O := by rfl
@[simp] theorem toUntied_W_K : θ.toUntied.W_K = θ.W_K := by rfl
@[simp] theorem toUntied_W_Q : θ.toUntied.W_Q = θ.W_Q := by rfl
@[simp] theorem toUntied_W_V : θ.toUntied.W_V = θ.W_V := by rfl
@[simp] theorem toUntied_W_2 : θ.toUntied.W_2 = θ.W_2 := by rfl
@[simp] theorem toUntied_W_1 : θ.toUntied.W_1 = θ.W_1 := by rfl
@[simp] theorem toUntied_b : θ.toUntied.b = θ.b := by rfl
@[simp] theorem toUntied_a : θ.toUntied.a = θ.a := by rfl
@[simp] theorem toUntied_backbone : θ.toUntied.backbone = θ.backbone := by rfl
@[simp] theorem toUntied_zero : (0 : TiedWeights N d m r).toUntied = 0 := by
  ext <;> simp [toUntied]
@[simp] theorem toUntied_add : (θ₁ + θ₂).toUntied = θ₁.toUntied + θ₂.toUntied := by
  ext <;> simp [toUntied]
@[simp] theorem toUntied_sub : (θ₁ - θ₂).toUntied = θ₁.toUntied - θ₂.toUntied := by
  rw [← UntiedWeights.ofAlphaBeta_self (θ₁ - θ₂).toUntied,
    ← UntiedWeights.ofAlphaBeta_self (θ₁.toUntied - θ₂.toUntied)]
  simp only [toUntied_b, toUntied_a, toUntied_e, toUntied_backbone, sub_b, sub_a, sub_backbone,
    UntiedWeights.sub_b, UntiedWeights.sub_a, UntiedWeights.sub_e, UntiedWeights.sub_backbone]
@[simp] theorem toUntied_neg : (-θ).toUntied = -θ.toUntied := by
  rw [neg_eq_zero_sub, toUntied_sub, toUntied_zero, zero_sub]
@[simp] theorem toUntied_smul (c : ℝ) : (c • θ).toUntied = c • θ.toUntied := by
  rw [← UntiedWeights.ofAlphaBeta_self (c • θ).toUntied,
    ← UntiedWeights.ofAlphaBeta_self (c • θ.toUntied)]
  simp only [toUntied_b, toUntied_a, toUntied_e, toUntied_backbone, smul_b, smul_a, smul_backbone,
    UntiedWeights.smul_b, UntiedWeights.smul_a, UntiedWeights.smul_e, UntiedWeights.smul_backbone]

/-- Norm identity for the tied-to-untied embedding:
$\lVert \mathrm{toUntied}(\boldsymbol{\theta}) \rVert^2 = \lVert \boldsymbol{\theta} \rVert^2 +
\lVert \boldsymbol{\theta}.\mathbf{a} \rVert^2$. -/
theorem norm_toUntied_sq : ‖θ.toUntied‖ ^ 2 = ‖θ‖ ^ 2 + ‖θ.a‖ ^ 2 := by
  rw [UntiedWeights.norm_sq_eq, TiedWeights.norm_sq_eq]
  simp only [toUntied_b, toUntied_a, toUntied_e, toUntied_backbone]
  ring

/-- Upper norm bound for the tied-to-untied embedding. -/
theorem norm_toUntied_le : ‖θ.toUntied‖ ≤ Real.sqrt 2 * ‖θ‖ := by
  have hsq : ‖θ.toUntied‖ ^ 2 ≤ (Real.sqrt 2 * ‖θ‖) ^ 2 := by
    rw [norm_toUntied_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    have ha : ‖θ.a‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
      have h := θ.norm_a_le
      nlinarith [norm_nonneg θ.a, norm_nonneg θ]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Continuous linear embedding `TiedWeights.toUntiedCLM`. -/
noncomputable def toUntiedCLM : TiedWeights N d m r →L[ℝ] UntiedWeights N d m r :=
  LinearMap.mkContinuous ⟨⟨toUntied, toUntied_add⟩, fun c x ↦ toUntied_smul x c⟩
    (Real.sqrt 2) (fun θ ↦ norm_toUntied_le θ)

@[simp] theorem toUntiedCLM_apply : toUntiedCLM θ = θ.toUntied := by rfl

end TiedWeights

end Papers.arxiv_2402_04161

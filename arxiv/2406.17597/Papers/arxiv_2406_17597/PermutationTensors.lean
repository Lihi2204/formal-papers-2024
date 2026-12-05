module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_17597.Defs
public import TauCeti.Order.Partition.FormPerm
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Data.Fin.Basic

/-!
# Eigenvector and Permutation-Invariant Structured Tensor Classes (`arXiv:2406.17597v1`)

This module formalizes Subsection 2.3 together with Applications 7.1 (Examples 7.3 and 7.4) of
Kim Batselier, *Constructing structured tensor priors for Bayesian inverse problems*,
`arXiv:2406.17597v1` (`ex_article.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_17597.partitionCyclePerm`,
  `Papers.arxiv_2406_17597.isPermInvariant_permMatrix_iff_sameCycle`: canonical orbit-cycle
  permutations via `Finpartition.formPerm` and cycle-constancy characterization of
  $\boldsymbol{P}$-invariance.
* `Papers.arxiv_2406_17597.cyclicShiftMatrix`,
  `Papers.arxiv_2406_17597.IsCyclicSymmetricTensor`,
  `Papers.arxiv_2406_17597.symmetricOrbitMatrix`: cyclic index-shift permutation matrix
  $\boldsymbol{C}$, cyclic symmetric tensors, and full $S_D$-orbit permutation matrix
  $\boldsymbol{S}$ characterizing `Hypermatrix.IsSymmetric`.
* `Papers.arxiv_2406_17597.IsCentrosymmetricTensor`,
  `Papers.arxiv_2406_17597.reversalMatrix`,
  `Papers.arxiv_2406_17597.IsHankelTensor`,
  `Papers.arxiv_2406_17597.hankelOrbitMatrix`: centrosymmetric and Hankel $D$-way tensors,
  reversal matrix $\boldsymbol{J}$, and Hankel cycle-count formula $D(J - 1) + 1$.
* `Papers.arxiv_2406_17597.IsToeplitzTensor`,
  `Papers.arxiv_2406_17597.toeplitzDiagMatrix`,
  `Papers.arxiv_2406_17597.IsCirculantTensor`,
  `Papers.arxiv_2406_17597.circulantShiftMatrix`: Toeplitz and circulant $D$-way tensors and
  reduction to `Matrix.toeplitz` and `Matrix.circulant` for $D = 2$.

## Source correspondence

* Subsection 2.3 (`\label{def:Pinvar}`, `ex_article.tex:287-353`) &
  Examples 7.3–7.4 (`ex_article.tex:868-900`): `smul_one_sub_mulVec_eq_zero_iff`,
  `isConstrainedTensor_eigenvector_iff`, `partitionCyclePerm`,
  `cyclicShiftMatrix_mulVec_rightShiftIdx`, `cyclicShiftMatrix_stride_row`,
  `isCyclicSymmetricTensor_two_iff`, `exists_isCyclicSymmetricTensor_not_isSymmetric_three`,
  `isPermInvariantTensor_symmetricOrbitMatrix_iff`, `orbitCount_symmetricOrbitPerm_two_two`,
  `permOrder_symmetricOrbitMatrix`, `permOrder_symmetricOrbitMatrix_two_two`,
  `permOrder_symmetricOrbitMatrix_three_three`, `not_exists_single_modePerm_symmetric_three`,
  `isCyclicSymmetricTensor_three_two_iff`, `not_exists_single_modePerm_symmetric_four_two`,
  `isPermInvariantTensor_reversalMatrix_iff`, `isPermInvariantTensor_hankelOrbitMatrix_iff`,
  `orbitCount_hankelOrbitPerm`, `rank_hankelOrbitMatrix`,
  `isPermInvariantTensor_toeplitzDiagMatrix_iff`, `isToeplitzTensor_two_iff_exists_toeplitz`,
  `IsCirculantTensor.isToeplitzTensor`, `isCirculantTensor_two_iff_exists_circulant`,
  `upperUnitTwoTensor_isToeplitz_not_isCirculant`, `wraparoundShiftMatrix_eq_circulantShiftMatrix`.

## Formalization Notes

* Definition 2.8 (`ex_article.tex:331-333`): no single mode permutation $\pi \in S_D$
  characterizes full symmetry once $D = 3, J \ge 3$ or $D = 4, J \ge 2$
  (`not_exists_single_modePerm_symmetric_three`, `not_exists_single_modePerm_symmetric_four_two`;
  for $D = 3, J = 2$ a 3-cycle suffices via `isCyclicSymmetricTensor_three_two_iff`); cycling
  each $S_D$-orbit (`symmetricOrbitMatrix`, matching Example 7.3) characterizes
  `Hypermatrix.IsSymmetric`.
* Definition 2.10 remark (`ex_article.tex:345`): `hankelOrbitMatrix D J` has $D(J - 1) + 1$
  permutation cycles (`orbitCount_hankelOrbitPerm`) and full matrix rank $J^D$
  (`rank_hankelOrbitMatrix`), whereas $D(J - 1) + 1$ is the rank of the associated covariance
  matrix.
* Definition 2.11 (`ex_article.tex:346-348`): literal coordinatewise wraparound $J_d + 1 \mapsto 1$
  produces `circulantShiftMatrix` (`wraparoundShiftMatrix_eq_circulantShiftMatrix`) rather than
  non-wrapping Toeplitz diagonals (`toeplitzDiagMatrix`, separated on $2 \times 2$ matrices by
  `upperUnitTwoTensor_isToeplitz_not_isCirculant`).
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix
open scoped BigOperators

private lemma prod_const_fin (D J : ℕ) : (∏ _ : Fin D, J) = J ^ D := by simp

private def uniformIndexEquiv (D J : ℕ) : (Fin D → Fin J) ≃ Fin (J ^ D) :=
  (multiIndexEquiv (fun _ : Fin D ↦ J)).trans (finCongr (prod_const_fin D J))

private lemma val_uniformIndexEquiv (D J : ℕ) (j : Fin D → Fin J) :
    (uniformIndexEquiv D J j : ℕ) = ∑ d : Fin D, (j d : ℕ) * J ^ d.1 := by
  rw [uniformIndexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, val_multiIndexEquiv]
  simp

/-! ### 1. Eigenvector constraints and orbit-cycle permutation structures -/

/-- Eigenvector linear constraint `(μ • I - P) *ᵥ w = 0 ↔ P *ᵥ w = μ • w`. -/
theorem smul_one_sub_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ) (P : Matrix ι ι ℝ) (w : ι → ℝ) :
    (μ • (1 : Matrix ι ι ℝ) - P) *ᵥ w = 0 ↔ P *ᵥ w = μ • w := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- Tensor-level eigenvector constraint equivalence. -/
theorem isConstrainedTensor_eigenvector_iff {D : ℕ} (J : Fin D → ℕ) (μ : ℝ)
    (P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ) (W : TensorArray J) :
    IsConstrainedTensor J (μ • 1 - P) 0 W ↔ P *ᵥ tensorVec J W = μ • tensorVec J W := by
  rw [isConstrainedTensor_iff, smul_one_sub_mulVec_eq_zero_iff]

/-- Every real permutation matrix on `ι` has full rank `Fintype.card ι`. -/
theorem rank_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (σ.permMatrix ℝ).rank = Fintype.card ι := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr fun v ↦
    ⟨v ∘ σ.symm, by rw [Matrix.mulVecLin_apply, Matrix.permMatrix_mulVec]; ext; simp⟩,
    finrank_top, Module.finrank_pi]

/-- `w` is `(σ.permMatrix ℝ)`-invariant iff `w` is constant along every `SameCycle` orbit. -/
theorem isPermInvariant_permMatrix_iff_sameCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (w : ι → ℝ) :
    IsPermInvariant (σ.permMatrix ℝ) w ↔ ∀ x y : ι, σ.SameCycle x y → w x = w y := by
  rw [isPermInvariant_iff, Matrix.permMatrix_mulVec, funext_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ (h x (σ x) ⟨1, by simp⟩).symm⟩
  have hnat (n : ℕ) : ∀ x : ι, w ((σ ^ n) x) = w x := by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, ← Function.comp_apply (f := w),
        h, ih]
  rintro x y ⟨k, rfl⟩; rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hnat]
  · rw [_root_.zpow_neg, zpow_natCast, Equiv.Perm.inv_def, ← hnat n ((σ ^ n).symm x),
      (σ ^ n).apply_symm_apply]

private lemma isPermInvariantTensor_permCongr_iff {D : ℕ} (J : Fin D → ℕ)
    (e : Equiv.Perm ((d : Fin D) → Fin (J d))) (W : TensorArray J) :
    IsPermInvariantTensor J (((multiIndexEquiv J).permCongr e).permMatrix ℝ) W ↔
      ∀ j : (d : Fin D) → Fin (J d), W (e j) = W j := by
  rw [isPermInvariantTensor_iff, Matrix.permMatrix_mulVec]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hj := congr_fun h (multiIndexEquiv J j)
    rwa [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      tensorVec_multiIndexEquiv, tensorVec_multiIndexEquiv] at hj
  · ext p; obtain ⟨j, rfl⟩ := (multiIndexEquiv J).surjective p
    rw [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      tensorVec_multiIndexEquiv, tensorVec_multiIndexEquiv, h j]

/-- Canonical permutation on a finite linear order cycling each `r`-equivalence class. -/
noncomputable def partitionCyclePerm {α : Type*} [Fintype α] [LinearOrder α] (r : Setoid α) :
    Equiv.Perm α := by classical exact (Finpartition.ofSetoid r).formPerm

theorem partitionCyclePerm_def {α : Type*} [Fintype α] [LinearOrder α] (r : Setoid α) :
    partitionCyclePerm r = (by classical exact (Finpartition.ofSetoid r).formPerm) := by rfl

/-- Two elements lie in the same cycle of `partitionCyclePerm r` iff `r x y`. -/
@[simp, grind =]
theorem sameCycle_partitionCyclePerm_iff {α : Type*} [Fintype α]
    [LinearOrder α] (r : Setoid α) (x y : α) :
    (partitionCyclePerm r).SameCycle x y ↔ r x y := by
  classical
  rw [partitionCyclePerm_def]
  exact ((Finpartition.ofSetoid r).sameCycle_formPerm_iff (Finset.mem_univ x)).trans
    Finpartition.mem_part_ofSetoid_iff_rel

private lemma isPermInvariantTensor_partitionCyclePerm_iff {D : ℕ} (J : Fin D → ℕ)
    (r : Setoid (Fin (∏ d, J d))) (W : TensorArray J) :
    IsPermInvariantTensor J ((partitionCyclePerm r).permMatrix ℝ) W ↔
      ∀ i j : (d : Fin D) → Fin (J d),
        r (multiIndexEquiv J i) (multiIndexEquiv J j) → W i = W j := by
  rw [isPermInvariantTensor_def, ← isPermInvariant_iff,
    isPermInvariant_permMatrix_iff_sameCycle]
  refine ⟨fun h i j hij ↦ ?_, fun h p q hpq ↦ ?_⟩
  · have hv := h _ _ ((sameCycle_partitionCyclePerm_iff r _ _).mpr hij)
    rwa [tensorVec_multiIndexEquiv, tensorVec_multiIndexEquiv] at hv
  · obtain ⟨i, rfl⟩ := (multiIndexEquiv J).surjective p
    obtain ⟨j, rfl⟩ := (multiIndexEquiv J).surjective q
    rw [tensorVec_multiIndexEquiv, tensorVec_multiIndexEquiv]
    exact h i j ((sameCycle_partitionCyclePerm_iff r _ _).mp hpq)

/-- Cycle count of `partitionCyclePerm r` equals `Nat.card (Quotient r)`. -/
theorem orbitCount_partitionCyclePerm {α : Type*} [Fintype α] [LinearOrder α] (r : Setoid α) :
    TauCeti.orbitCount (partitionCyclePerm r) = Nat.card (Quotient r) := by
  rw [TauCeti.orbitCount_def]
  exact Nat.card_congr ⟨Quotient.map' id fun a b ↦ (sameCycle_partitionCyclePerm_iff r a b).mp,
    Quotient.map' id fun a b ↦ (sameCycle_partitionCyclePerm_iff r a b).mpr,
    fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl, fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl⟩

/-! ### 2. Cyclic symmetric tensors -/

/-- Coordinate-tuple permutation sending `j : Fin D → Fin J` to `j ∘ finRotate D`. -/
def modeRotatePerm (D J : ℕ) : Equiv.Perm (Fin D → Fin J) :=
  ⟨fun j ↦ j ∘ finRotate D, fun j ↦ j ∘ (finRotate D).symm,
    fun j ↦ funext fun d ↦ congr_arg j ((finRotate D).apply_symm_apply d),
    fun j ↦ funext fun d ↦ congr_arg j ((finRotate D).symm_apply_apply d)⟩

/-- Cyclic index-shift permutation on flat multi-indices `Fin (∏ _ : Fin D, J)`. -/
def cyclicShiftPerm (D J : ℕ) : Equiv.Perm (Fin (∏ _ : Fin D, J)) :=
  (multiIndexEquiv (fun _ : Fin D ↦ J)).permCongr (modeRotatePerm D J)

theorem cyclicShiftPerm_def (D J : ℕ) : cyclicShiftPerm D J =
    (multiIndexEquiv (fun _ : Fin D ↦ J)).permCongr (modeRotatePerm D J) := by rfl

theorem cyclicShiftPerm_multiIndexEquiv (D J : ℕ) (j : Fin D → Fin J) :
    cyclicShiftPerm D J (multiIndexEquiv (fun _ : Fin D ↦ J) j) =
      multiIndexEquiv (fun _ : Fin D ↦ J) (j ∘ finRotate D) := by
  simp only [cyclicShiftPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- Cyclic index-shift permutation matrix `C` of a cubical $D$-way tensor. -/
def cyclicShiftMatrix (D J : ℕ) : Matrix (Fin (∏ _ : Fin D, J)) (Fin (∏ _ : Fin D, J)) ℝ :=
  (cyclicShiftPerm D J).permMatrix ℝ

theorem cyclicShiftMatrix_def (D J : ℕ) :
    cyclicShiftMatrix D J = (cyclicShiftPerm D J).permMatrix ℝ := by rfl

/-- `cyclicShiftMatrix D J` is a permutation matrix. -/
theorem isPermutationMatrix_cyclicShiftMatrix (D J : ℕ) :
    (cyclicShiftMatrix D J).IsPermutationMatrix := ⟨cyclicShiftPerm D J, rfl⟩

/-- Right cyclic shift `(j_D, j_1, …, j_{D-1})` of a `(d + 1)`-mode index tuple `j`. -/
def rightShiftIdx {d J : ℕ} (j : Fin (d + 1) → Fin J) : Fin (d + 1) → Fin J :=
  Fin.cons (j (Fin.last d)) (fun k : Fin d ↦ j k.castSucc)

@[simp, grind =]
theorem rightShiftIdx_comp_finRotate {d J : ℕ} (j : Fin (d + 1) → Fin J) :
    rightShiftIdx j ∘ finRotate (d + 1) = j := by
  funext k; cases k using Fin.lastCases with
  | last => rw [Function.comp_apply, finRotate_last]; rfl
  | cast m => rw [Function.comp_apply, Fin.finRotate_castSucc]; rfl

/-- `(cyclicShiftMatrix (d + 1) J *ᵥ tensorVec _ W)` at `rightShiftIdx j` equals `W j`. -/
theorem cyclicShiftMatrix_mulVec_rightShiftIdx {d J : ℕ} (W : UniformTensor (d + 1) J)
    (j : Fin (d + 1) → Fin J) :
    (cyclicShiftMatrix (d + 1) J *ᵥ tensorVec (fun _ : Fin (d + 1) ↦ J) W)
        (multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) (rightShiftIdx j)) = W j := by
  rw [cyclicShiftMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply,
    cyclicShiftPerm_multiIndexEquiv, rightShiftIdx_comp_finRotate, tensorVec_multiIndexEquiv]

/-- Stride-`J^d` block-row formula: row `t + J * q` of `cyclicShiftMatrix (d + 1) J` equals
row `q + J ^ d * t` of the identity matrix. -/
theorem cyclicShiftMatrix_stride_row {d J : ℕ} (q : Fin (J ^ d)) (t : Fin J) :
    cyclicShiftMatrix (d + 1) J
        ⟨t.1 + J * q.1, by rw [prod_const_fin, pow_succ']; nlinarith [q.2, t.2]⟩ =
      (1 : Matrix (Fin (∏ _ : Fin (d + 1), J)) (Fin (∏ _ : Fin (d + 1), J)) ℝ)
        ⟨q.1 + J ^ d * t.1, by rw [prod_const_fin, pow_succ]; nlinarith [q.2, t.2]⟩ := by
  let u : Fin d → Fin J := (uniformIndexEquiv d J).symm q
  have hu : (uniformIndexEquiv d J u : ℕ) = q.1 := by simp [u]
  let j : Fin (d + 1) → Fin J := Fin.snoc u t
  have hr : multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) (rightShiftIdx j) =
      ⟨t.1 + J * q.1, by rw [prod_const_fin, pow_succ']; nlinarith [q.2, t.2]⟩ := by
    apply Fin.ext
    have hcons : rightShiftIdx j = Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin J) t u := by
      funext k; cases k using Fin.cases <;> simp [rightShiftIdx, j, Fin.snoc_castSucc]
    have hp0 : (∏ _ : Fin (0 : Fin (d + 1)), J) = 1 := by
      rw [Finset.prod_const, Finset.card_fin, Fin.val_zero, pow_zero]
    have hps (k : Fin d) : (∏ _ : Fin k.succ, J) = J * J ^ k.1 := by simp [pow_succ']
    rw [hcons, val_multiIndexEquiv, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hp0, hps, mul_one, ← hu,
      val_uniformIndexEquiv, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) j =
      ⟨q.1 + J ^ d * t.1, by rw [prod_const_fin, pow_succ]; nlinarith [q.2, t.2]⟩ := by
    apply Fin.ext; rw [val_multiIndexEquiv_succ]
    have hinit : (fun k : Fin d ↦ j k.castSucc) = u := by funext k; simp [j]
    have hu0 : (multiIndexEquiv (fun _ : Fin d ↦ J) u : ℕ) = q.1 := hu
    rw [hinit, hu0, prod_const_fin]; simp [j]
  rw [← hr, ← hc]; ext col; classical
  have hmv := congr_fun
    (Matrix.permMatrix_mulVec (v := Pi.single col (1 : ℝ)) (cyclicShiftPerm (d + 1) J))
    (multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) (rightShiftIdx j))
  rw [Function.comp_apply, cyclicShiftPerm_multiIndexEquiv, rightShiftIdx_comp_finRotate] at hmv
  rw [show cyclicShiftMatrix (d + 1) J
      (multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) (rightShiftIdx j)) col =
      (Pi.single col (1 : ℝ) : Fin (∏ _ : Fin (d + 1), J) → ℝ)
        (multiIndexEquiv (fun _ : Fin (d + 1) ↦ J) j) by
    simpa [cyclicShiftMatrix_def, Matrix.mulVec_single, mul_one] using hmv,
    Matrix.one_apply, Pi.single_apply, eq_comm]

/-- A cubical $D$-way tensor `W` is cyclic symmetric if it is `cyclicShiftMatrix`-invariant. -/
def IsCyclicSymmetricTensor {D J : ℕ} (W : UniformTensor D J) : Prop :=
  IsPermInvariantTensor (fun _ : Fin D ↦ J) (cyclicShiftMatrix D J) W

theorem isCyclicSymmetricTensor_def {D J : ℕ} (W : UniformTensor D J) :
    IsCyclicSymmetricTensor W ↔
      IsPermInvariantTensor (fun _ : Fin D ↦ J) (cyclicShiftMatrix D J) W := by rfl

@[simp, grind =]
theorem isCyclicSymmetricTensor_iff {D J : ℕ} {W : UniformTensor D J} :
    IsCyclicSymmetricTensor W ↔ ∀ j : Fin D → Fin J, W (j ∘ finRotate D) = W j := by
  rw [isCyclicSymmetricTensor_def, cyclicShiftMatrix_def, cyclicShiftPerm_def]
  exact isPermInvariantTensor_permCongr_iff (fun _ : Fin D ↦ J) (modeRotatePerm D J) W

/-- Every symmetric tensor (`Hypermatrix.IsSymmetric`) is cyclic symmetric. -/
theorem isCyclicSymmetricTensor_of_isSymmetric {D J : ℕ} {W : UniformTensor D J}
    (hW : Hypermatrix.IsSymmetric W) : IsCyclicSymmetricTensor W :=
  isCyclicSymmetricTensor_iff.mpr fun j ↦ hW (finRotate D) j

/-- For `D = 2`, cyclic symmetry is equivalent to `Hypermatrix.IsSymmetric`. -/
theorem isCyclicSymmetricTensor_two_iff {J : ℕ} (W : UniformTensor 2 J) :
    IsCyclicSymmetricTensor W ↔ Hypermatrix.IsSymmetric W := by
  refine ⟨fun h σ j ↦ ?_, isCyclicSymmetricTensor_of_isSymmetric⟩
  have hcases : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = finRotate 2 := by decide
  rcases hcases σ with rfl | rfl; · rfl
  exact isCyclicSymmetricTensor_iff.mp h j

/-- For `D = 3, 3 ≤ J`, cyclic symmetry is strictly weaker than `Hypermatrix.IsSymmetric`. -/
theorem exists_isCyclicSymmetricTensor_not_isSymmetric_three {J : ℕ} (hJ : 3 ≤ J) :
    ∃ W : UniformTensor 3 J, IsCyclicSymmetricTensor W ∧ ¬ Hypermatrix.IsSymmetric W := by
  classical
  let inCyc : (Fin 3 → Fin J) → Prop := fun j ↦
    ((j 0).1 = 0 ∧ (j 1).1 = 1 ∧ (j 2).1 = 2) ∨
      ((j 0).1 = 1 ∧ (j 1).1 = 2 ∧ (j 2).1 = 0) ∨ ((j 0).1 = 2 ∧ (j 1).1 = 0 ∧ (j 2).1 = 1)
  let W : UniformTensor 3 J := fun j ↦ if inCyc j then 1 else 0
  refine ⟨W, isCyclicSymmetricTensor_iff.mpr fun j ↦ ?_, fun hsymm ↦ ?_⟩
  · have hr0 : finRotate 3 0 = 1 := rfl
    have hr1 : finRotate 3 1 = 2 := rfl
    have hr2 : finRotate 3 2 = 0 := rfl
    simp only [W, show inCyc (j ∘ finRotate 3) ↔ inCyc j by
      simp only [inCyc, Function.comp_apply, hr0, hr1, hr2]; tauto]
  · let j₀ : Fin 3 → Fin J := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    have heq := hsymm (Equiv.swap 1 2) j₀
    have hw1 : W j₀ = 1 := by simp [W, show inCyc j₀ from Or.inl ⟨rfl, rfl, rfl⟩]
    have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    have hw0 : W (j₀ ∘ Equiv.swap 1 2) = 0 := by simp [W, inCyc, j₀, hs0, hs1, hs2]
    linarith

/-! ### 3. Symmetric tensors and orbit cycles -/

/-- Setoid on `Fin (∏ _ : Fin D, J)` identifying entries in the same `Perm (Fin D)`-orbit. -/
def symmetricOrbitSetoid (D J : ℕ) : Setoid (Fin (∏ _ : Fin D, J)) where
  r p q := ∃ σ : Equiv.Perm (Fin D),
    (multiIndexEquiv (fun _ : Fin D ↦ J)).symm p ∘ σ =
      (multiIndexEquiv (fun _ : Fin D ↦ J)).symm q
  iseqv :=
    { refl := fun _ ↦ ⟨1, rfl⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by rw [← hσ]; funext d; simp⟩
      trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ * σ₂, by rw [← h₂, ← h₁]; rfl⟩ }

/-- Canonical permutation cycling each `Equiv.Perm (Fin D)`-orbit on `Fin (∏ _ : Fin D, J)`. -/
noncomputable def symmetricOrbitPerm (D J : ℕ) : Equiv.Perm (Fin (∏ _ : Fin D, J)) :=
  partitionCyclePerm (symmetricOrbitSetoid D J)

theorem symmetricOrbitPerm_def (D J : ℕ) :
    symmetricOrbitPerm D J = partitionCyclePerm (symmetricOrbitSetoid D J) := by rfl

/-- Orbit permutation matrix `S` characterizing symmetric $D$-way tensors. -/
noncomputable def symmetricOrbitMatrix (D J : ℕ) :
    Matrix (Fin (∏ _ : Fin D, J)) (Fin (∏ _ : Fin D, J)) ℝ :=
  (symmetricOrbitPerm D J).permMatrix ℝ

theorem symmetricOrbitMatrix_def (D J : ℕ) :
    symmetricOrbitMatrix D J = (symmetricOrbitPerm D J).permMatrix ℝ := by rfl

/-- `symmetricOrbitMatrix D J` is a permutation matrix. -/
theorem isPermutationMatrix_symmetricOrbitMatrix (D J : ℕ) :
    (symmetricOrbitMatrix D J).IsPermutationMatrix := ⟨symmetricOrbitPerm D J, rfl⟩

/-- `W` is invariant under `symmetricOrbitMatrix D J` iff `Hypermatrix.IsSymmetric W`. -/
theorem isPermInvariantTensor_symmetricOrbitMatrix_iff (D J : ℕ) (W : UniformTensor D J) :
    IsPermInvariantTensor (fun _ : Fin D ↦ J) (symmetricOrbitMatrix D J) W ↔
      Hypermatrix.IsSymmetric W := by
  rw [symmetricOrbitMatrix_def, symmetricOrbitPerm_def,
    isPermInvariantTensor_partitionCyclePerm_iff, Hypermatrix.isSymmetric_iff]
  refine ⟨fun h σ j ↦ (h j (j ∘ σ) ⟨σ, by simp only [Equiv.symm_apply_apply]⟩).symm,
    fun h i j ⟨σ, hσ⟩ ↦ ?_⟩
  simp only [Equiv.symm_apply_apply] at hσ; rw [← hσ]; exact (h σ i).symm

/-- For `D = 2, J = 2`, `symmetricOrbitPerm 2 2` decomposes into `3` permutation cycles. -/
theorem orbitCount_symmetricOrbitPerm_two_two :
    TauCeti.orbitCount (symmetricOrbitPerm 2 2) = 3 := by
  let f : Fin (∏ _ : Fin 2, 2) → Fin 3 := fun p ↦
    let j := (multiIndexEquiv (fun _ : Fin 2 ↦ 2)).symm p
    ⟨(j 0).1 + (j 1).1, by have h0 := (j 0).2; have h1 := (j 1).2; omega⟩
  have hrel0 : ∀ ip iq : Fin 2 → Fin 2, (∃ σ : Equiv.Perm (Fin 2), ip ∘ σ = iq) ↔
      (ip 0).1 + (ip 1).1 = (iq 0).1 + (iq 1).1 := by decide
  have hker : symmetricOrbitSetoid 2 2 = Setoid.ker f := Setoid.ext fun p q ↦
    (hrel0 _ _).trans (Fin.ext_iff (a := f p) (b := f q)).symm
  have hsurj : Function.Surjective f := fun k ↦ by
    fin_cases k
    · exact ⟨multiIndexEquiv _ ![0, 0], by simp [f]⟩
    · exact ⟨multiIndexEquiv _ ![0, 1], by simp [f]⟩
    · exact ⟨multiIndexEquiv _ ![1, 1], by simp [f]⟩
  rw [symmetricOrbitPerm_def, orbitCount_partitionCyclePerm, hker,
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hsurj), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Left action of `Equiv.Perm (Fin D)` on `Fin D → Fin J` via inverse precomposition. -/
local instance instModePermMulAction (D J : ℕ) :
    MulAction (Equiv.Perm (Fin D)) (Fin D → Fin J) where
  smul σ m := m ∘ σ.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma modePerm_smul_def {D J : ℕ} (σ : Equiv.Perm (Fin D)) (m : Fin D → Fin J) :
    σ • m = m ∘ σ.symm := rfl

/-- Whenever `D ≤ J`, `permOrder (symmetricOrbitMatrix D J)` equals `D.factorial`. -/
theorem permOrder_symmetricOrbitMatrix {D J : ℕ} (hDJ : D ≤ J) :
    permOrder (symmetricOrbitMatrix D J) = D.factorial := by
  classical
  rw [symmetricOrbitMatrix_def, permOrder_permMatrix, symmetricOrbitPerm_def,
    partitionCyclePerm_def]
  let eJ := multiIndexEquiv (fun _ : Fin D ↦ J)
  let P := Finpartition.ofSetoid (symmetricOrbitSetoid D J)
  have horb_card (x : Fin (∏ _ : Fin D, J)) : (P.part x).card *
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin D)) (eJ.symm x)) = D.factorial := by
    let j := eJ.symm x
    let e_orb : MulAction.orbit (Equiv.Perm (Fin D)) j ≃ P.part x :=
      ⟨fun m ↦ ⟨eJ m.1, by
          obtain ⟨σ, hσ⟩ := m.2; dsimp only at hσ; rw [modePerm_smul_def] at hσ
          exact Finpartition.mem_part_ofSetoid_iff_rel.mpr
            ⟨σ.symm, hσ.trans (eJ.symm_apply_apply m.1).symm⟩⟩,
       fun y ↦ ⟨eJ.symm y.1, by
          obtain ⟨σ, hσ⟩ := Finpartition.mem_part_ofSetoid_iff_rel.mp y.2
          exact ⟨σ.symm, by dsimp only; rw [modePerm_smul_def, Equiv.symm_symm]; exact hσ⟩⟩,
       fun m ↦ Subtype.ext (eJ.symm_apply_apply m.1),
       fun y ↦ Subtype.ext (eJ.apply_symm_apply y.1)⟩
    have hc := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin D)) j
    rwa [Fintype.card_congr e_orb, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hc
  change orderOf P.formPerm = D.factorial
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]; ext x
    rw [Equiv.Perm.one_apply, Finpartition.formPerm_pow_apply, ← horb_card x,
      ← Finset.length_sort (r := (· ≤ ·)), pow_mul,
      List.formPerm_pow_length_eq_one_of_nodup _ (Finset.sort_nodup (P.part x) (· ≤ ·)),
      one_pow, Equiv.Perm.one_apply]
  · rcases le_or_gt D 1 with hD1 | hD1; · interval_cases D <;> simp
    let j₀ : Fin D → Fin J := fun d ↦ ⟨d.1, by omega⟩
    have hj₀_inj : Function.Injective j₀ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    let x₀ := eJ j₀
    have hst1 : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin D)) (eJ.symm x₀)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨1, fun ⟨g, hg⟩ ↦ Subtype.ext <| Equiv.ext fun d ↦ by
        change g • eJ.symm x₀ = eJ.symm x₀ at hg
        rw [eJ.symm_apply_apply, modePerm_smul_def] at hg
        have hd := congr_fun hg (g d)
        rw [Function.comp_apply, g.symm_apply_apply] at hd
        exact (hj₀_inj hd).symm⟩
    have hcard : (P.part x₀).card = D.factorial := by
      have hc := horb_card x₀; rwa [hst1, mul_one] at hc
    let l := (P.part x₀).sort
    have hnodup : l.Nodup := Finset.sort_nodup (P.part x₀) (· ≤ ·)
    have hlen : l.length = D.factorial := (Finset.length_sort _).trans hcard
    have hpos : 0 < l.length := hlen ▸ Nat.factorial_pos D
    have hpart0 : P.part l[0] = P.part x₀ := P.part_eq_of_mem
      (P.part_mem.mpr (Finset.mem_univ x₀)) ((Finset.mem_sort _).mp (List.getElem_mem hpos))
    have hfix : (l.formPerm ^ orderOf P.formPerm) l[0] = l[0] := by
      have hpow := Finpartition.formPerm_pow_apply P (orderOf P.formPerm) l[0]
      rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, hpart0] at hpow; exact hpow.symm
    rw [List.formPerm_pow_apply_getElem l hnodup (orderOf P.formPerm) 0 hpos, Nat.zero_add,
      hnodup.getElem_inj_iff] at hfix
    rw [← hlen]; exact Nat.dvd_of_mod_eq_zero hfix

/-- For `D = 2, J = 2`, `symmetricOrbitMatrix 2 2` has order `2`. -/
theorem permOrder_symmetricOrbitMatrix_two_two : permOrder (symmetricOrbitMatrix 2 2) = 2 :=
  permOrder_symmetricOrbitMatrix le_rfl

/-- For `D = 3, J = 3`, `symmetricOrbitMatrix 3 3` has order `6`. -/
theorem permOrder_symmetricOrbitMatrix_three_three :
    permOrder (symmetricOrbitMatrix 3 3) = 6 := permOrder_symmetricOrbitMatrix le_rfl

private lemma single_modePerm_orbit_subset {D J : ℕ} {π : Equiv.Perm (Fin D)}
    (hπ : ∀ W : UniformTensor D J, (∀ j, W (j ∘ π) = W j) ↔ Hypermatrix.IsSymmetric W)
    (j₀ : Fin D → Fin J) (σ : Equiv.Perm (Fin D)) :
    ∃ r : Fin (orderOf π), j₀ ∘ σ = j₀ ∘ ⇑(π ^ r.1) := by
  classical
  let K := orderOf π
  let W : UniformTensor D J := fun j ↦ if ∃ k : ℕ, j = j₀ ∘ ⇑(π ^ k) then 1 else 0
  have hinv (j : Fin D → Fin J) : W (j ∘ π) = W j := by
    have hiff : (∃ k : ℕ, j ∘ π = j₀ ∘ ⇑(π ^ k)) ↔ (∃ k : ℕ, j = j₀ ∘ ⇑(π ^ k)) :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨k + (K - 1), funext fun d ↦ by
        have hd : j (π ((π ^ (K - 1)) d)) = j₀ ((π ^ k) ((π ^ (K - 1)) d)) :=
          congr_fun hk ((π ^ (K - 1)) d)
        have hpos := orderOf_pos π
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show K - 1 + 1 = K by omega,
          pow_orderOf_eq_one, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_add] at hd
        exact hd⟩,
       fun ⟨k, hk⟩ ↦ ⟨k + 1, funext fun d ↦ by rw [Function.comp_apply, hk, pow_succ]; rfl⟩⟩
    simp only [W, hiff]
  have hw : W (j₀ ∘ σ) = 1 :=
    ((hπ W).mp hinv σ j₀).trans (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨0, by simp⟩))
  have hex : ∃ k : ℕ, j₀ ∘ σ = j₀ ∘ ⇑(π ^ k) := by by_contra hnot; simp [W, hnot] at hw
  obtain ⟨k, hk⟩ := hex
  exact ⟨⟨k % K, Nat.mod_lt k (orderOf_pos π)⟩, by rw [hk, pow_mod_orderOf]⟩

/-- For `D = 3` and `3 ≤ J`, no single fixed mode permutation `π : Equiv.Perm (Fin 3)`
characterizes `Hypermatrix.IsSymmetric`. -/
theorem not_exists_single_modePerm_symmetric_three {J : ℕ} (hJ : 3 ≤ J) :
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ W : UniformTensor 3 J,
        (∀ j, W (j ∘ π) = W j) ↔ Hypermatrix.IsSymmetric W := by
  have hpows3 : ∀ τ : Equiv.Perm (Fin 3), τ ^ 2 = 1 ∨ τ ^ 3 = 1 := by decide
  rintro ⟨π, hπ⟩
  have hle3 : orderOf π ≤ 3 := (hpows3 π).elim
    (fun h2 ↦ (Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr h2)).trans (by decide))
    (fun h3 ↦ Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr h3))
  let j₀ : Fin 3 → Fin J := fun d ↦ ⟨d.1, by omega⟩
  have hj₀_inj : Function.Injective j₀ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hsurj (σ : Equiv.Perm (Fin 3)) : ∃ r : Fin (orderOf π), σ = π ^ r.1 := by
    obtain ⟨r, hr⟩ := single_modePerm_orbit_subset hπ j₀ σ
    exact ⟨r, Equiv.ext fun d ↦ hj₀_inj (congr_fun hr d)⟩
  choose f hf using hsurj
  have hcard := Fintype.card_le_of_injective f fun σ₁ σ₂ h ↦ by rw [hf σ₁, hf σ₂, h]
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at hcard
  have h6 : (3 : ℕ).factorial = 6 := by decide
  omega

/-- On `D = 3, J = 2`, `finRotate 3` characterizes all symmetric binary 3-way tensors. -/
theorem isCyclicSymmetricTensor_three_two_iff (W : UniformTensor 3 2) :
    IsCyclicSymmetricTensor W ↔ Hypermatrix.IsSymmetric W := by
  have hrel : ∀ (τ : Equiv.Perm (Fin 3)) (m : Fin 3 → Fin 2),
      m ∘ τ = m ∨ m ∘ τ = m ∘ finRotate 3 ∨ m ∘ τ = m ∘ finRotate 3 ∘ finRotate 3 := by decide
  refine ⟨fun h σ j ↦ ?_, isCyclicSymmetricTensor_of_isSymmetric⟩
  have hrot := isCyclicSymmetricTensor_iff.mp h
  rcases hrel σ j with heq | heq | heq
  · rw [heq]
  · rw [heq, hrot j]
  · rw [heq, ← Function.comp_assoc, hrot (j ∘ finRotate 3), hrot j]

/-- For `D = 4, J = 2`, no single fixed mode permutation `π : Equiv.Perm (Fin 4)` characterizes
`Hypermatrix.IsSymmetric`. -/
theorem not_exists_single_modePerm_symmetric_four_two :
    ¬ ∃ π : Equiv.Perm (Fin 4), ∀ W : UniformTensor 4 2,
        (∀ j, W (j ∘ π) = W j) ↔ Hypermatrix.IsSymmetric W := by
  have hpows4 : ∀ τ : Equiv.Perm (Fin 4), τ ^ 3 = 1 ∨ τ ^ 4 = 1 := by decide
  let j₀ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let orb6 : Finset (Fin 4 → Fin 2) :=
    {![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]}
  have hcard6 : orb6.card = 6 := by decide
  have horb_perm : ∀ m ∈ orb6, ∃ σ : Equiv.Perm (Fin 4), j₀ ∘ σ = m := by decide
  classical
  rintro ⟨π, hπ⟩
  have hle4 : orderOf π ≤ 4 := (hpows4 π).elim
    (fun h3 ↦ (Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr h3)).trans (by decide))
    (fun h4 ↦ Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr h4))
  have hsub : orb6 ⊆ Finset.univ.image (fun r : Fin (orderOf π) ↦ j₀ ∘ ⇑(π ^ r.1)) := by
    intro m hm; obtain ⟨σ, rfl⟩ := horb_perm m hm
    obtain ⟨r, hr⟩ := single_modePerm_orbit_subset hπ j₀ σ
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hcard6, Finset.card_univ, Fintype.card_fin] at hle; omega

/-! ### 4. Centrosymmetric tensors -/

/-- A $D$-way tensor `W` is centrosymmetric if `W (fun d ↦ Fin.rev (j d)) = W j` for all `j`. -/
def IsCentrosymmetricTensor {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) : Prop :=
  ∀ j : (d : Fin D) → Fin (J d), W (fun d ↦ Fin.rev (j d)) = W j

@[simp, grind =]
theorem isCentrosymmetricTensor_iff {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J} :
    IsCentrosymmetricTensor W ↔
      ∀ j : (d : Fin D) → Fin (J d), W (fun d ↦ Fin.rev (j d)) = W j := by rfl

/-- The `n × n` column-reversed identity matrix `Fin.revPerm.permMatrix ℝ`. -/
def reversalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Fin.revPerm.permMatrix ℝ

theorem reversalMatrix_def (n : ℕ) : reversalMatrix n = Fin.revPerm.permMatrix ℝ := by rfl

/-- `reversalMatrix n` is a permutation matrix. -/
theorem isPermutationMatrix_reversalMatrix (n : ℕ) :
    (reversalMatrix n).IsPermutationMatrix := ⟨Fin.revPerm, rfl⟩

/-- `reversalMatrix n` is involutive: `reversalMatrix n ^ 2 = 1`. -/
@[simp, grind =]
theorem reversalMatrix_sq (n : ℕ) : reversalMatrix n ^ 2 = 1 := by
  rw [reversalMatrix_def, permMatrix_pow,
    show (Fin.revPerm : Equiv.Perm (Fin n)) ^ 2 = 1 by ext; simp [sq], Matrix.permMatrix_one]

/-- Column-major flattening commutes with coordinatewise index reversal `Fin.rev`. -/
theorem multiIndexEquiv_rev {D : ℕ} (J : Fin D → ℕ) (j : (d : Fin D) → Fin (J d)) :
    multiIndexEquiv J (fun d ↦ Fin.rev (j d)) = Fin.rev (multiIndexEquiv J j) := by
  apply Fin.ext
  have hsum : (multiIndexEquiv J (fun d ↦ Fin.rev (j d)) : ℕ) +
      (multiIndexEquiv J j : ℕ) + 1 = ∏ d, J d := by
    induction D with
    | zero => simp
    | succ d ih =>
      rw [val_multiIndexEquiv_succ, val_multiIndexEquiv_succ, Fin.prod_univ_castSucc]
      have ih' := ih (fun k : Fin d ↦ J k.castSucc) (fun k : Fin d ↦ j k.castSucc)
      have hlt := (j (Fin.last d)).2
      have hrev : (Fin.rev (j (Fin.last d)) : ℕ) + (j (Fin.last d) : ℕ) + 1 = J (Fin.last d) :=
        by rw [Fin.val_rev]; omega
      nlinarith
  rw [Fin.val_rev]; omega

/-- `W` is invariant under `reversalMatrix (∏ d, J d)` iff `W` is centrosymmetric. -/
theorem isPermInvariantTensor_reversalMatrix_iff {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J) :
    IsPermInvariantTensor J (reversalMatrix (∏ d, J d)) W ↔ IsCentrosymmetricTensor W := by
  have heq : (Fin.revPerm : Equiv.Perm (Fin (∏ d, J d))) =
      (multiIndexEquiv J).permCongr (Equiv.piCongrRight fun _ ↦ Fin.revPerm) :=
    Equiv.ext fun p ↦ by
      obtain ⟨j, rfl⟩ := (multiIndexEquiv J).surjective p
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact (multiIndexEquiv_rev J j).symm
  rw [reversalMatrix_def, heq, isPermInvariantTensor_permCongr_iff, isCentrosymmetricTensor_iff]
  rfl

/-! ### 5. Hankel tensors -/

/-- A cubical $D$-way tensor `W` is Hankel if `W` is constant on constant-index-sum fibers. -/
def IsHankelTensor {D J : ℕ} (W : UniformTensor D J) : Prop :=
  ∀ i j : Fin D → Fin J, (∑ d : Fin D, (i d : ℕ)) = (∑ d : Fin D, (j d : ℕ)) → W i = W j

@[simp, grind =]
theorem isHankelTensor_iff {D J : ℕ} {W : UniformTensor D J} :
    IsHankelTensor W ↔ ∀ i j : Fin D → Fin J,
      (∑ d : Fin D, (i d : ℕ)) = (∑ d : Fin D, (j d : ℕ)) → W i = W j := by rfl

/-- Canonical permutation cycling each constant-index-sum fiber on `Fin (∏ _ : Fin D, J)`. -/
noncomputable def hankelOrbitPerm (D J : ℕ) : Equiv.Perm (Fin (∏ _ : Fin D, J)) :=
  partitionCyclePerm (Setoid.ker fun p : Fin (∏ _ : Fin D, J) ↦
    ∑ d : Fin D, ((multiIndexEquiv (fun _ : Fin D ↦ J)).symm p d : ℕ))

theorem hankelOrbitPerm_def (D J : ℕ) :
    hankelOrbitPerm D J = partitionCyclePerm (Setoid.ker fun p : Fin (∏ _ : Fin D, J) ↦
      ∑ d : Fin D, ((multiIndexEquiv (fun _ : Fin D ↦ J)).symm p d : ℕ)) := by rfl

/-- Permutation matrix `H` characterizing Hankel $D$-way tensors. -/
noncomputable def hankelOrbitMatrix (D J : ℕ) :
    Matrix (Fin (∏ _ : Fin D, J)) (Fin (∏ _ : Fin D, J)) ℝ :=
  (hankelOrbitPerm D J).permMatrix ℝ

theorem hankelOrbitMatrix_def (D J : ℕ) :
    hankelOrbitMatrix D J = (hankelOrbitPerm D J).permMatrix ℝ := by rfl

/-- `hankelOrbitMatrix D J` is a permutation matrix. -/
theorem isPermutationMatrix_hankelOrbitMatrix (D J : ℕ) :
    (hankelOrbitMatrix D J).IsPermutationMatrix := ⟨hankelOrbitPerm D J, rfl⟩

/-- `W` is invariant under `hankelOrbitMatrix D J` iff `W` is a Hankel tensor. -/
theorem isPermInvariantTensor_hankelOrbitMatrix_iff (D J : ℕ) (W : UniformTensor D J) :
    IsPermInvariantTensor (fun _ : Fin D ↦ J) (hankelOrbitMatrix D J) W ↔ IsHankelTensor W := by
  rw [hankelOrbitMatrix_def, hankelOrbitPerm_def,
    isPermInvariantTensor_partitionCyclePerm_iff, isHankelTensor_iff]
  refine forall₂_congr fun i j ↦ ?_; simp only [Setoid.ker_def, Equiv.symm_apply_apply]

private lemma exists_index_sum_eq :
    ∀ {D J s : ℕ}, 1 ≤ D → 1 ≤ J → s ≤ D * (J - 1) →
      ∃ j : Fin D → Fin J, (∑ d : Fin D, (j d : ℕ)) = s
  | 0, _, _, hD, _, _ => by omega
  | 1, _, s, _, _, hs => ⟨fun _ ↦ ⟨s, by omega⟩, by simp⟩
  | d + 2, J, s, _, hJ, hs => by
      let a := min s (J - 1)
      have hmul : (d + 2) * (J - 1) = (d + 1) * (J - 1) + (J - 1) := by ring
      obtain ⟨u, hu⟩ := exists_index_sum_eq (D := d + 1) (by omega) hJ (by omega : s - a ≤ _)
      refine ⟨Fin.snoc u ⟨a, by omega⟩, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hu]; omega

/-- For `1 ≤ D` and `1 ≤ J`, `hankelOrbitPerm D J` has `D * (J - 1) + 1` permutation cycles. -/
theorem orbitCount_hankelOrbitPerm {D J : ℕ} (hD : 1 ≤ D) (hJ : 1 ≤ J) :
    TauCeti.orbitCount (hankelOrbitPerm D J) = D * (J - 1) + 1 := by
  let f : Fin (∏ _ : Fin D, J) → ℕ := fun p ↦
    ∑ d : Fin D, ((multiIndexEquiv (fun _ : Fin D ↦ J)).symm p d : ℕ)
  rw [hankelOrbitPerm_def, orbitCount_partitionCyclePerm,
    Nat.card_congr (Setoid.quotientKerEquivRange f)]
  have hrange : Set.range f = ↑(Finset.Icc 0 (D * (J - 1))) := by
    ext s; simp only [Set.mem_range, Finset.coe_Icc, Set.mem_Icc, Nat.zero_le, true_and]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨p, rfl⟩
      exact (Finset.sum_le_sum (g := fun _ ↦ J - 1) fun d _ ↦ by
        have hd := ((multiIndexEquiv (fun _ : Fin D ↦ J)).symm p d).2; omega).trans (by simp)
    · obtain ⟨j, rfl⟩ := exists_index_sum_eq hD hJ hs
      exact ⟨multiIndexEquiv (fun _ : Fin D ↦ J) j, by simp only [f, Equiv.symm_apply_apply]⟩
  rw [hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Icc, Nat.sub_zero]

/-- As an invertible permutation matrix, `hankelOrbitMatrix D J` has full rank `J ^ D`. -/
theorem rank_hankelOrbitMatrix (D J : ℕ) : (hankelOrbitMatrix D J).rank = J ^ D := by
  rw [hankelOrbitMatrix_def, rank_permMatrix, Fintype.card_fin, prod_const_fin]

/-! ### 6. Toeplitz and circulant tensors -/

/-- A $D$-way tensor `W` is Toeplitz if in-bounds unit diagonal shifts preserve `W`. -/
def IsToeplitzTensor {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) : Prop :=
  ∀ j k : (d : Fin D) → Fin (J d), (∀ d : Fin D, (j d : ℕ) + 1 = (k d : ℕ)) → W j = W k

@[simp, grind =]
theorem isToeplitzTensor_iff {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J} :
    IsToeplitzTensor W ↔ ∀ j k : (d : Fin D) → Fin (J d),
      (∀ d : Fin D, (j d : ℕ) + 1 = (k d : ℕ)) → W j = W k := by rfl

private lemma isToeplitzTensor_nat_shift {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J}
    (hW : IsToeplitzTensor W) : ∀ (m : ℕ) (j k : (d : Fin D) → Fin (J d)),
      (∀ d : Fin D, (j d : ℕ) + m = (k d : ℕ)) → W j = W k
  | 0, j, k, h => by congr 1; funext d; exact Fin.ext (by simpa using h d)
  | m + 1, j, k, h => by
      let mid : (d : Fin D) → Fin (J d) :=
        fun d ↦ ⟨(j d : ℕ) + m, by have hd := h d; have hk := (k d).2; omega⟩
      exact (isToeplitzTensor_nat_shift hW m j mid fun _ ↦ rfl).trans
        (hW mid k fun d ↦ by simp [mid, ← h d, Nat.add_assoc])

/-- `W` is Toeplitz iff `W` is constant along every non-wrapping diagonal `k_d = j_d + z`. -/
theorem isToeplitzTensor_iff_shift_diag {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) :
    IsToeplitzTensor W ↔ ∀ j k : (d : Fin D) → Fin (J d),
      (∃ z : ℤ, ∀ d : Fin D, (k d : ℤ) = (j d : ℤ) + z) → W j = W k :=
  ⟨fun hW j k ⟨z, hz⟩ ↦ by
    rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
    · exact isToeplitzTensor_nat_shift hW m j k fun d ↦ by have hd := hz d; omega
    · exact (isToeplitzTensor_nat_shift hW m k j fun d ↦ by have hd := hz d; omega).symm,
   fun h j k hjk ↦ h j k ⟨1, fun d ↦ by have hd := hjk d; omega⟩⟩

/-- Setoid on `Fin (∏ d, J d)` identifying multi-indices with mode-independent difference. -/
def toeplitzDiagSetoid {D : ℕ} (J : Fin D → ℕ) : Setoid (Fin (∏ d, J d)) where
  r p q := ∀ d₁ d₂ : Fin D,
    (((multiIndexEquiv J).symm q d₁ : ℕ) : ℤ) - (((multiIndexEquiv J).symm p d₁ : ℕ) : ℤ) =
      (((multiIndexEquiv J).symm q d₂ : ℕ) : ℤ) - (((multiIndexEquiv J).symm p d₂ : ℕ) : ℤ)
  iseqv :=
    { refl := fun _ _ _ ↦ by omega
      symm := fun h d₁ d₂ ↦ by have hd := h d₁ d₂; omega
      trans := fun h₁ h₂ d₁ d₂ ↦ by have a := h₁ d₁ d₂; have b := h₂ d₁ d₂; omega }

/-- Canonical permutation cycling each non-wrapping Toeplitz diagonal on `Fin (∏ d, J d)`. -/
noncomputable def toeplitzDiagPerm {D : ℕ} (J : Fin D → ℕ) : Equiv.Perm (Fin (∏ d, J d)) :=
  partitionCyclePerm (toeplitzDiagSetoid J)

theorem toeplitzDiagPerm_def {D : ℕ} (J : Fin D → ℕ) :
    toeplitzDiagPerm J = partitionCyclePerm (toeplitzDiagSetoid J) := by rfl

/-- Permutation matrix characterizing Toeplitz $D$-way tensors. -/
noncomputable def toeplitzDiagMatrix {D : ℕ} (J : Fin D → ℕ) :
    Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ := (toeplitzDiagPerm J).permMatrix ℝ

theorem toeplitzDiagMatrix_def {D : ℕ} (J : Fin D → ℕ) :
    toeplitzDiagMatrix J = (toeplitzDiagPerm J).permMatrix ℝ := by rfl

/-- `toeplitzDiagMatrix J` is a permutation matrix. -/
theorem isPermutationMatrix_toeplitzDiagMatrix {D : ℕ} (J : Fin D → ℕ) :
    (toeplitzDiagMatrix J).IsPermutationMatrix := ⟨toeplitzDiagPerm J, rfl⟩

/-- `W` is invariant under `toeplitzDiagMatrix J` iff `W` is a Toeplitz tensor. -/
theorem isPermInvariantTensor_toeplitzDiagMatrix_iff {D : ℕ} (J : Fin D → ℕ)
    (W : TensorArray J) :
    IsPermInvariantTensor J (toeplitzDiagMatrix J) W ↔ IsToeplitzTensor W := by
  rw [toeplitzDiagMatrix_def, toeplitzDiagPerm_def,
    isPermInvariantTensor_partitionCyclePerm_iff, isToeplitzTensor_iff_shift_diag]
  refine ⟨fun h j k ⟨z, hz⟩ ↦ h j k fun d₁ d₂ ↦ ?_, fun h i j hij ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply]; have a := hz d₁; have b := hz d₂; omega
  · rcases eq_or_ne D 0 with rfl | hD; · congr 1; exact Subsingleton.elim _ _
    let d₀ : Fin D := ⟨0, Nat.pos_of_ne_zero hD⟩
    refine h i j ⟨(j d₀ : ℤ) - (i d₀ : ℤ), fun d ↦ ?_⟩
    have hd : (((j d : ℕ) : ℤ) - ((i d : ℕ) : ℤ)) = ((j d₀ : ℕ) : ℤ) - ((i d₀ : ℕ) : ℤ) := by
      simpa only [Equiv.symm_apply_apply] using hij d d₀
    omega

/-- For `D = 2`, `IsToeplitzTensor W` holds iff `Matrix.of (fun i j ↦ W ![i, j])` is a
`Matrix.toeplitz n c`. -/
theorem isToeplitzTensor_two_iff_exists_toeplitz {n : ℕ} (W : UniformTensor 2 n) :
    IsToeplitzTensor W ↔
      ∃ c : ℤ → ℝ, Matrix.of (fun i j ↦ W ![i, j]) = Matrix.toeplitz n c := by
  rw [← Matrix.isToeplitz_iff_exists_toeplitz, Matrix.isToeplitz_def,
    isToeplitzTensor_iff_shift_diag]
  refine ⟨fun h i₁ j₁ i₂ j₂ hdiff ↦ h ![i₁, j₁] ![i₂, j₂] ⟨(i₂ : ℤ) - (i₁ : ℤ), fun d ↦ ?_⟩,
    fun h j k ⟨z, hz⟩ ↦ ?_⟩
  · fin_cases d; · simp
    simp; omega
  · have h0 := hz 0; have h1 := hz 1
    rw [show j = ![j 0, j 1] by funext d; fin_cases d <;> rfl,
      show k = ![k 0, k 1] by funext d; fin_cases d <;> rfl]
    exact h (j 0) (j 1) (k 0) (k 1) (by omega)

/-- Coordinatewise modular shift `j_d ↦ finRotate (J d) (j_d)` on `Fin (∏ d, J d)`. -/
def circulantShiftPerm {D : ℕ} (J : Fin D → ℕ) : Equiv.Perm (Fin (∏ d, J d)) :=
  (multiIndexEquiv J).permCongr (Equiv.piCongrRight fun d : Fin D ↦ finRotate (J d))

theorem circulantShiftPerm_def {D : ℕ} (J : Fin D → ℕ) :
    circulantShiftPerm J = (multiIndexEquiv J).permCongr
      (Equiv.piCongrRight fun d : Fin D ↦ finRotate (J d)) := by rfl

/-- Modular coordinate-shift permutation matrix characterizing circulant $D$-way tensors. -/
def circulantShiftMatrix {D : ℕ} (J : Fin D → ℕ) :
    Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ := (circulantShiftPerm J).permMatrix ℝ

theorem circulantShiftMatrix_def {D : ℕ} (J : Fin D → ℕ) :
    circulantShiftMatrix J = (circulantShiftPerm J).permMatrix ℝ := by rfl

/-- `circulantShiftMatrix J` is a permutation matrix. -/
theorem isPermutationMatrix_circulantShiftMatrix {D : ℕ} (J : Fin D → ℕ) :
    (circulantShiftMatrix J).IsPermutationMatrix := ⟨circulantShiftPerm J, rfl⟩

/-- A $D$-way tensor `W` is circulant if it is invariant under `circulantShiftMatrix J`. -/
def IsCirculantTensor {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J) : Prop :=
  IsPermInvariantTensor J (circulantShiftMatrix J) W

theorem isCirculantTensor_def {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J) :
    IsCirculantTensor J W ↔ IsPermInvariantTensor J (circulantShiftMatrix J) W := by rfl

@[simp, grind =]
theorem isCirculantTensor_iff {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J} :
    IsCirculantTensor J W ↔
      ∀ j : (d : Fin D) → Fin (J d), W (fun d ↦ finRotate (J d) (j d)) = W j := by
  rw [isCirculantTensor_def, circulantShiftMatrix_def, circulantShiftPerm_def,
    isPermInvariantTensor_permCongr_iff]; rfl

private lemma val_finRotate_mod {n : ℕ} (x : Fin n) :
    (finRotate n x : ℕ) = (x.1 + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero x.pos.ne'
  cases x using Fin.lastCases with
  | last => rw [finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]
  | cast k => rw [Fin.finRotate_castSucc, Fin.val_succ, Fin.val_castSucc,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ k.2)]

/-- Every circulant tensor is a Toeplitz tensor. -/
theorem IsCirculantTensor.isToeplitzTensor {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J}
    (hW : IsCirculantTensor J W) : IsToeplitzTensor W := by
  rw [isCirculantTensor_iff] at hW; intro j k hjk
  rw [show k = fun d ↦ finRotate (J d) (j d) from funext fun d ↦
    Fin.ext (by rw [val_finRotate_mod, hjk d, Nat.mod_eq_of_lt (k d).2]), hW j]

/-- For `D = 2` and `0 < n`, `IsCirculantTensor` holds iff `Matrix.of (fun i j ↦ W ![i, j])`
equals `Matrix.circulant v` for some `v : Fin n → ℝ`. -/
theorem isCirculantTensor_two_iff_exists_circulant {n : ℕ} (hn : 0 < n)
    (W : UniformTensor 2 n) :
    IsCirculantTensor (fun _ : Fin 2 ↦ n) W ↔
      ∃ v : Fin n → ℝ, Matrix.of (fun i j ↦ W ![i, j]) = Matrix.circulant v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hrot (x : Fin (m + 1)) : finRotate (m + 1) x = x + 1 := by simp
  rw [isCirculantTensor_iff]
  refine ⟨fun hW ↦ ?_, fun ⟨v, hv⟩ j ↦ ?_⟩
  · have hstep (i j : Fin (m + 1)) : W ![i + 1, j + 1] = W ![i, j] := by
      have hf : (fun d : Fin 2 ↦ finRotate (m + 1) (![i, j] d)) = ![i + 1, j + 1] := by
        funext d; fin_cases d <;> simp [hrot]
      have h := hW ![i, j]; rwa [hf] at h
    have hofNat_succ (k : ℕ) : Fin.ofNat (m + 1) (k + 1) = Fin.ofNat (m + 1) k + 1 :=
      Fin.ext (by simp [Fin.ofNat, Fin.add_def, Nat.add_mod])
    have hnat (k : ℕ) : ∀ i j : Fin (m + 1),
        W ![i + Fin.ofNat (m + 1) k, j + Fin.ofNat (m + 1) k] = W ![i, j] := by
      induction k with
      | zero => intro i j; simp [Fin.ofNat]
      | succ k ih => intro i j; rw [hofNat_succ, ← add_assoc, ← add_assoc, hstep, ih]
    refine ⟨fun x ↦ W ![x, 0], ?_⟩
    ext i j; simp only [Matrix.of_apply, Matrix.circulant_apply]
    have hj_ofNat : Fin.ofNat (m + 1) j.1 = j :=
      Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt j.2])
    simpa [hj_ofNat, sub_add_cancel, zero_add] using hnat j.1 (i - j) 0
  · have hentry (a b : Fin (m + 1)) : W ![a, b] = v (a - b) := by
      simpa [Matrix.circulant_apply] using congr_fun (congr_fun hv a) b
    rw [show (fun d : Fin 2 ↦ finRotate (m + 1) (j d)) = ![j 0 + 1, j 1 + 1] by
      funext d; fin_cases d <;> simp [hrot], hentry]
    conv_rhs => rw [show j = ![j 0, j 1] by funext d; fin_cases d <;> rfl, hentry]
    congr 1; abel

/-- Strictly upper-diagonal $2 \times 2$ unit tensor `Matrix.of ![![0, 1], ![0, 0]]`. -/
def upperUnitTwoTensor : UniformTensor 2 2 := fun j ↦ if j 0 = 0 ∧ j 1 = 1 then 1 else 0

/-- `upperUnitTwoTensor` (`![![0, 1], ![0, 0]]`) is Toeplitz, yet is NOT circulant. -/
theorem upperUnitTwoTensor_isToeplitz_not_isCirculant :
    IsToeplitzTensor upperUnitTwoTensor ∧
      ¬ IsCirculantTensor (fun _ : Fin 2 ↦ 2) upperUnitTwoTensor := by
  refine ⟨isToeplitzTensor_iff.mpr fun j k hjk ↦ ?_, fun h ↦ ?_⟩
  · have h0 := hjk 0; have h1 := hjk 1
    have hj0 := (j 0).2; have hk0 := (k 0).2; have hj1 := (j 1).2; have hk1 := (k 1).2
    rw [show j = ![0, 0] by funext d; fin_cases d <;> (apply Fin.ext; simp; omega),
      show k = ![1, 1] by funext d; fin_cases d <;> (apply Fin.ext; simp; omega)]
    norm_num [upperUnitTwoTensor]
  · have h01 := isCirculantTensor_iff.mp h ![0, 1]
    rw [show (fun d : Fin 2 ↦ finRotate 2 (![0, 1] d)) = ![1, 0] by
      funext d; fin_cases d <;> rfl] at h01
    norm_num [upperUnitTwoTensor] at h01

/-- Literal coordinatewise wraparound (`j_d ↦ j_d + 1` with `J_d - 1 ↦ 0`). -/
def wraparoundCoord {n : ℕ} (x : Fin n) : Fin n :=
  if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩ else ⟨0, x.pos⟩

@[simp, grind =]
theorem wraparoundCoord_eq_finRotate {n : ℕ} (x : Fin n) :
    wraparoundCoord x = finRotate n x := by
  apply Fin.ext; rw [val_finRotate_mod]; simp only [wraparoundCoord]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hx := x.2; rw [show x.1 + 1 = n by omega, Nat.mod_self]

/-- The permutation matrix induced by `wraparoundCoord` equals `circulantShiftMatrix J`. -/
theorem wraparoundShiftMatrix_eq_circulantShiftMatrix {D : ℕ} (J : Fin D → ℕ) :
    ((multiIndexEquiv J).permCongr
      { toFun := fun j d ↦ wraparoundCoord (j d)
        invFun := fun j d ↦ (finRotate (J d)).symm (j d)
        left_inv := fun j ↦ funext fun d ↦ by
          dsimp only; rw [wraparoundCoord_eq_finRotate]
          exact (finRotate (J d)).symm_apply_apply _
        right_inv := fun j ↦ funext fun d ↦ by
          dsimp only; rw [wraparoundCoord_eq_finRotate]
          exact (finRotate (J d)).apply_symm_apply _ }).permMatrix ℝ =
      circulantShiftMatrix J := by
  rw [circulantShiftMatrix_def, circulantShiftPerm_def]; congr 2; ext j d
  exact congr_arg Fin.val (wraparoundCoord_eq_finRotate (j d))

end Papers.arxiv_2406_17597

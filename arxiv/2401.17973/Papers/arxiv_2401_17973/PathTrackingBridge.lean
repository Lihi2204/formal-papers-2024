module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.MaximalZeroCurve
public import Papers.arxiv_2401_17973.Refinement
public import Papers.arxiv_2401_17973.TaylorModelCore

import Mathlib.Data.Fintype.BigOperators

/-!
# Parametric Interval Certification and Exact Interval Bridge

Formalizes the parametric interval extensions $\square F_T$ and $\square \mathrm{d}F_T$
(`Section 5.2`, `path-continuation.tex:932-944`), Lemma 5.0 (`lem_moore_param`), exact
interval evaluation (`exactEvalBox`, `exactAlgoMBox`), monotonicity
`vecBoxNorm (exactAlgoMBox ...) ≤ vecBoxNorm (algoMBox ...)`, and `O(vecBoxDist + u)` convergence
of `ArithCircuit.evalBox` to `exactEvalBox`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ParametricMoore

/-- Embedding a singleton real interval into `ComplexRectInterval` yields a complex singleton. -/
@[simp] theorem ofRealInterval_singleton (t : ℝ) :
    ComplexRectInterval.ofRealInterval (RealInterval.singleton t) =
      ComplexRectInterval.singleton (t : ℂ) := by
  ext <;> simp

/-- Parametric interval evaluation `□F_T(X)` of `F_circ : ArithCircuit (n + 1) n` over `T`
(`Section 5.2`, `path-continuation.tex:932-936`). -/
@[expose] def paramEvalBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  F_circ.evalBox mInt u hu0 hu1 (Fin.cons (ComplexRectInterval.ofRealInterval T) X)

/-- Definitional expansion of `paramEvalBox`. -/
theorem paramEvalBox_def {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) :
    paramEvalBox F_circ mInt u hu0 hu1 T X =
      F_circ.evalBox mInt u hu0 hu1 (Fin.cons (ComplexRectInterval.ofRealInterval T) X) := rfl

/-- Parametric interval Jacobian `□dF_T(X)` of `F_circ : ArithCircuit (n + 1) n` over `T`
(`Section 5.2`, `path-continuation.tex:932-936`). -/
@[expose] def paramEvalJacBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) : Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ (F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1
    (Fin.cons (ComplexRectInterval.ofRealInterval T) X) i

/-- Entrywise expansion of `paramEvalJacBox`. -/
@[simp] theorem paramEvalJacBox_apply {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) (i j : Fin n) :
    paramEvalJacBox F_circ mInt u hu0 hu1 T X i j =
      (F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1
        (Fin.cons (ComplexRectInterval.ofRealInterval T) X) i := rfl

/-- Circuit evaluation of `F_circ` at `Fin.cons (t : ℂ) z` equals `polyMap F_circ.toMvPolynomial`.
-/
@[simp] theorem polyMap_circuit_eq {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (t : ℝ)
    (z : Fin n → ℂ) :
    polyMap F_circ.toMvPolynomial t z = F_circ.eval (Fin.cons (t : ℂ) z) := by
  ext i; exact F_circ.eval_toMvPolynomial (Fin.cons (t : ℂ) z) i

/-- Circuit Jacobian submatrix at `Fin.cons (t : ℂ) z` equals `polyJac F_circ.toMvPolynomial`. -/
@[simp] theorem polyJac_circuit_eq {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (t : ℝ)
    (z : Fin n → ℂ) :
    polyJac F_circ.toMvPolynomial t z =
      (TauCeti.jacobiMatrixAt F_circ.toMvPolynomial (Fin.cons (t : ℂ) z)).submatrix id
        Fin.succ := rfl

/-- Circuit parameter derivative `partialCircuit 0` equals `polyDot F_circ.toMvPolynomial`. -/
@[simp] theorem polyDot_circuit_eq {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (t : ℝ)
    (z : Fin n → ℂ) :
    polyDot F_circ.toMvPolynomial t z = (F_circ.partialCircuit 0).eval (Fin.cons (t : ℂ) z) := by
  ext i; simp [polyDot_apply]

/-- Soundness of `paramEvalBox` against `polyMap F_circ.toMvPolynomial t z` for any `t ∈ T`. -/
theorem memVecBox_paramEvalBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {T : RealInterval}
    {t : ℝ} (ht : T.mem t) {X : Fin n → ComplexRectInterval} {z : Fin n → ℂ}
    (hz : memVecBox X z) :
    memVecBox (paramEvalBox F_circ mInt u hu0 hu1 T X) (polyMap F_circ.toMvPolynomial t z) := by
  rw [polyMap_circuit_eq, paramEvalBox_def]
  exact F_circ.memVecBox_evalBox mInt hu0 hu1
    (Fin.cases (ComplexRectInterval.mem_ofRealInterval ht) hz)

/-- Soundness of `paramEvalJacBox` against `polyJac F_circ.toMvPolynomial t z` for any `t ∈ T`. -/
theorem memMatBox_paramEvalJacBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {T : RealInterval}
    {t : ℝ} (ht : T.mem t) {X : Fin n → ComplexRectInterval} {z : Fin n → ℂ}
    (hz : memVecBox X z) :
    memMatBox (paramEvalJacBox F_circ mInt u hu0 hu1 T X)
      (polyJac F_circ.toMvPolynomial t z) := by
  intro i j; simp only [paramEvalJacBox_apply, polyJac_apply, ← F_circ.eval_partialCircuit]
  exact (F_circ.partialCircuit (Fin.succ j)).memVecBox_evalBox mInt hu0 hu1
    (Fin.cases (ComplexRectInterval.mem_ofRealInterval ht) hz) i

/-- Representability preservation of `paramEvalBox`. -/
theorem rep_paramEvalBox {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hF : F_circ.HasRepConsts F) {T : RealInterval} (hT : IsRepReal F T)
    {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X) :
    IsRepComplexVec F (paramEvalBox F_circ mInt u hu0 hu1 T X) :=
  F_circ.rep_evalBox mInt hu0 hu1 hF
    (Fin.cases (⟨hT, mInt.zero_mem, mInt.zero_mem⟩ : IsRepComplex F _) hX)

/-- Representability preservation of `paramEvalJacBox`. -/
theorem rep_paramEvalJacBox {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hF : F_circ.HasRepConsts F) {T : RealInterval} (hT : IsRepReal F T)
    {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X) :
    IsRepComplexMat F (paramEvalJacBox F_circ mInt u hu0 hu1 T X) := fun i j ↦
  (F_circ.partialCircuit (Fin.succ j)).rep_evalBox mInt hu0 hu1
    (ArithCircuit.hasRepConsts_partialCircuit hF mInt.zero_mem mInt.one_mem (Fin.succ j))
    (Fin.cases (⟨hT, mInt.zero_mem, mInt.zero_mem⟩ : IsRepComplex F _) hX) i

/-- At a singleton real interval `[t, t]`, `paramEvalBox` equals `specializeParam (t : ℂ)` box
evaluation. -/
theorem paramEvalBox_singleton {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (X : Fin n → ComplexRectInterval) :
    paramEvalBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) X =
      (F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1 X := by
  funext i; rw [paramEvalBox_def, ofRealInterval_singleton]
  exact congrFun ((F_circ.evalBox_specializeParam mInt u hu0 hu1 (t : ℂ) X).symm) i

/-- At a singleton real interval `[t, t]`, `paramEvalJacBox` equals `specializeParam (t : ℂ)`
Jacobian box evaluation. -/
theorem paramEvalJacBox_singleton {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (X : Fin n → ComplexRectInterval) :
    paramEvalJacBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) X =
      (F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1 X := by
  funext i j; rw [paramEvalJacBox_apply, ofRealInterval_singleton]
  have h1 := congrFun (congrFun
    (F_circ.evalJacBox_specializeParam mInt u hu0 hu1 (t : ℂ) X).symm i) j
  rw [← ArithCircuit.evalParamJacBox_apply, h1]

/-- Parametric Moore-box certification (`Section 5.2`, `path-continuation.tex:940-944`): if
`algoM mInt u hu0 hu1 (paramEvalBox ... T) (paramEvalJacBox ... T) x r A ρ = true`, then
`(x, r, A)` is a `ρ`-Moore box for `F_t` for every `t ∈ T`. -/
theorem lem_moore_param {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {T : RealInterval}
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (halgo : algoM mInt u hu0 hu1 (paramEvalBox F_circ mInt u hu0 hu1 T)
      (paramEvalJacBox F_circ mInt u hu0 hu1 T) x r A ρ = true) :
    ∀ t : ℝ, T.mem t →
      IsMooreBox (polyMap F_circ.toMvPolynomial t) (polyJac F_circ.toMvPolynomial t) ρ x r A :=
  fun _ ht ↦ lem_moore_interval mInt hu0 hu1
    (fun hz ↦ memVecBox_paramEvalBox F_circ mInt hu0 hu1 ht hz)
    (fun hz ↦ memMatBox_paramEvalJacBox F_circ mInt hu0 hu1 ht hz)
    hρ0 hρ1 hr halgo

end ParametricMoore

section ExactIntervalArithmetic

/-- Interval containment `I ⊆ J` on `RealInterval`. -/
@[expose] def boxRealLe (I J : RealInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Reflexivity of `boxRealLe`. -/
theorem boxRealLe_refl (I : RealInterval) : boxRealLe I I := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `boxRealLe`. -/
theorem boxRealLe_trans {I J K : RealInterval} (h₁ : boxRealLe I J) (h₂ : boxRealLe J K) :
    boxRealLe I K := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- Rectangular box containment `Z ⊆ W` on `ComplexRectInterval`. -/
@[expose] def boxComplexLe (Z W : ComplexRectInterval) : Prop :=
  boxRealLe Z.re W.re ∧ boxRealLe Z.im W.im

/-- Vector box containment `X ⊆ Y`. -/
@[expose] def boxVecLe {n : ℕ} (X Y : Fin n → ComplexRectInterval) : Prop :=
  ∀ i : Fin n, boxComplexLe (X i) (Y i)

/-- Matrix box containment `M₁ ⊆ M₂`. -/
@[expose] def boxMatLe {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) : Prop :=
  ∀ i j : Fin n, boxComplexLe (M₁ i j) (M₂ i j)

private lemma boxRealLe_add_mono {I₁ I₂ J₁ J₂ : RealInterval}
    (hI : boxRealLe I₁ I₂) (hJ : boxRealLe J₁ J₂) : boxRealLe (I₁.add J₁) (I₂.add J₂) :=
  ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

private lemma boxRealLe_neg_mono {I₁ I₂ : RealInterval} (hI : boxRealLe I₁ I₂) :
    boxRealLe I₁.neg I₂.neg := ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

private lemma boxRealLe_mul_mono {I₁ I₂ J₁ J₂ : RealInterval}
    (hI : boxRealLe I₁ I₂) (hJ : boxRealLe J₁ J₂) : boxRealLe (I₁.mul J₁) (I₂.mul J₂) := by
  have hmem : ∀ x y, I₁.mem x → J₁.mem y → (I₂.mul J₂).mem (x * y) := fun x y hx hy ↦
    RealInterval.mem_mul (RealInterval.mem_of_le hI.1 hI.2 hx)
      (RealInterval.mem_of_le hJ.1 hJ.2 hy)
  have h1 := hmem _ _ I₁.mem_lo J₁.mem_lo; have h2 := hmem _ _ I₁.mem_lo J₁.mem_hi
  have h3 := hmem _ _ I₁.mem_hi J₁.mem_lo; have h4 := hmem _ _ I₁.mem_hi J₁.mem_hi
  rw [RealInterval.mem_def] at h1 h2 h3 h4
  exact ⟨by rw [RealInterval.mul_lo]; exact le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    by rw [RealInterval.mul_hi]; exact max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

private lemma boxComplexLe_neg_mono {Z₁ Z₂ : ComplexRectInterval} (hZ : boxComplexLe Z₁ Z₂) :
    boxComplexLe Z₁.neg Z₂.neg := ⟨boxRealLe_neg_mono hZ.1, boxRealLe_neg_mono hZ.2⟩

private lemma boxComplexLe_boxCAdd {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ : boxComplexLe Z₁ Z₂) (hW : boxComplexLe W₁ W₂) :
    boxComplexLe (Z₁.add W₁) (mInt.boxCAdd u hu0 hu1 Z₂ W₂) := by
  have hre := mInt.exactAdd_subset_boxAdd hu0 hu1 Z₂.re W₂.re
  have him := mInt.exactAdd_subset_boxAdd hu0 hu1 Z₂.im W₂.im
  exact ⟨boxRealLe_trans (boxRealLe_add_mono hZ.1 hW.1) hre,
    boxRealLe_trans (boxRealLe_add_mono hZ.2 hW.2) him⟩

private lemma boxComplexLe_boxCSub {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ : boxComplexLe Z₁ Z₂) (hW : boxComplexLe W₁ W₂) :
    boxComplexLe (Z₁.sub W₁) (mInt.boxCSub u hu0 hu1 Z₂ W₂) := by
  have hsub : ∀ A B : RealInterval, A.sub B = A.add B.neg := fun A B ↦ by
    ext <;> simp [sub_eq_add_neg]
  have hre : boxRealLe (Z₂.re.sub W₂.re) (mInt.boxSub u hu0 hu1 Z₂.re W₂.re) := by
    rw [hsub, mInt.boxSub_def]; exact mInt.exactAdd_subset_boxAdd hu0 hu1 Z₂.re W₂.re.neg
  have him : boxRealLe (Z₂.im.sub W₂.im) (mInt.boxSub u hu0 hu1 Z₂.im W₂.im) := by
    rw [hsub, mInt.boxSub_def]; exact mInt.exactAdd_subset_boxAdd hu0 hu1 Z₂.im W₂.im.neg
  exact ⟨boxRealLe_trans (by
      rw [ComplexRectInterval.sub_re, hsub, hsub]
      exact boxRealLe_add_mono hZ.1 (boxRealLe_neg_mono hW.1)) hre,
    boxRealLe_trans (by
      rw [ComplexRectInterval.sub_im, hsub, hsub]
      exact boxRealLe_add_mono hZ.2 (boxRealLe_neg_mono hW.2)) him⟩

private lemma boxComplexLe_boxSmulRealInterval {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {I₁ I₂ : RealInterval} {Z₁ Z₂ : ComplexRectInterval}
    (hI : boxRealLe I₁ I₂) (hZ : boxComplexLe Z₁ Z₂) :
    boxComplexLe (ComplexRectInterval.smulReal I₁ Z₁)
      (mInt.boxSmulRealInterval u hu0 hu1 I₂ Z₂) :=
  ⟨boxRealLe_trans (boxRealLe_mul_mono hI hZ.1) (mInt.exactMul_subset_boxMul hu0 hu1 _ _),
    boxRealLe_trans (boxRealLe_mul_mono hI hZ.2) (mInt.exactMul_subset_boxMul hu0 hu1 _ _)⟩

private lemma boxComplexLe_boxCMul {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ : boxComplexLe Z₁ Z₂) (hW : boxComplexLe W₁ W₂) :
    boxComplexLe (Z₁.mul W₁) (mInt.boxCMul u hu0 hu1 Z₂ W₂) := by
  have hmrr : boxRealLe (Z₁.re.mul W₁.re) (mInt.boxMul u hu0 hu1 Z₂.re W₂.re) :=
    boxRealLe_trans (boxRealLe_mul_mono hZ.1 hW.1) (mInt.exactMul_subset_boxMul hu0 hu1 _ _)
  have hmii : boxRealLe (Z₁.im.mul W₁.im) (mInt.boxMul u hu0 hu1 Z₂.im W₂.im) :=
    boxRealLe_trans (boxRealLe_mul_mono hZ.2 hW.2) (mInt.exactMul_subset_boxMul hu0 hu1 _ _)
  have hmri : boxRealLe (Z₁.re.mul W₁.im) (mInt.boxMul u hu0 hu1 Z₂.re W₂.im) :=
    boxRealLe_trans (boxRealLe_mul_mono hZ.1 hW.2) (mInt.exactMul_subset_boxMul hu0 hu1 _ _)
  have hmir : boxRealLe (Z₁.im.mul W₁.re) (mInt.boxMul u hu0 hu1 Z₂.im W₂.re) :=
    boxRealLe_trans (boxRealLe_mul_mono hZ.2 hW.1) (mInt.exactMul_subset_boxMul hu0 hu1 _ _)
  have hsub_add : ∀ A B : RealInterval, A.sub B = A.add B.neg := fun A B ↦ by
    ext <;> simp [sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [ComplexRectInterval.mul_re, mInt.boxCMul_re, mInt.boxSub_def, hsub_add]
    exact boxRealLe_trans (boxRealLe_add_mono hmrr (boxRealLe_neg_mono hmii))
      (mInt.exactAdd_subset_boxAdd hu0 hu1 _ _)
  · rw [ComplexRectInterval.mul_im, mInt.boxCMul_im]
    exact boxRealLe_trans (boxRealLe_add_mono hmri hmir)
      (mInt.exactAdd_subset_boxAdd hu0 hu1 _ _)

/-- Box containment `X ⊆ Y` implies `vecBoxNorm X ≤ vecBoxNorm Y`. -/
theorem vecBoxNorm_le_of_boxVecLe {n : ℕ} {X Y : Fin n → ComplexRectInterval}
    (hXY : boxVecLe X Y) : vecBoxNorm X ≤ vecBoxNorm Y := by
  rw [vecBoxNorm_le_iff (vecBoxNorm_nonneg Y)]
  have hY := (vecBoxNorm_le_iff (vecBoxNorm_nonneg Y)).mp le_rfl
  intro i
  have hre : (X i).re.abs.hi ≤ (Y i).re.abs.hi := by
    rw [RealInterval.abs_hi_eq_max_abs (X i).re]
    exact max_le (RealInterval.abs_le_of_mem (RealInterval.mem_of_le (hXY i).1.1 (hXY i).1.2
      (X i).re.mem_lo))
      (RealInterval.abs_le_of_mem (RealInterval.mem_of_le (hXY i).1.1 (hXY i).1.2
        (X i).re.mem_hi))
  have him : (X i).im.abs.hi ≤ (Y i).im.abs.hi := by
    rw [RealInterval.abs_hi_eq_max_abs (X i).im]
    exact max_le (RealInterval.abs_le_of_mem (RealInterval.mem_of_le (hXY i).2.1 (hXY i).2.2
      (X i).im.mem_lo))
      (RealInterval.abs_le_of_mem (RealInterval.mem_of_le (hXY i).2.1 (hXY i).2.2
        (X i).im.mem_hi))
  exact ⟨hre.trans (hY i).1, him.trans (hY i).2⟩

/-- Exact complex fold sum matching `AdaptiveIntervalModel.boxCSum` without roundoff. -/
@[expose] def exactBoxCSum (n : ℕ) (f : Fin n → ComplexRectInterval) : ComplexRectInterval :=
  Fin.foldl n (fun acc j ↦ acc.add (f j)) (ComplexRectInterval.singleton 0)

/-- Exact complex interval matrix-vector product. -/
@[expose] def exactBoxMatMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval)
    (X : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  fun i ↦ exactBoxCSum n (fun j ↦ (M i j).mul (X j))

/-- Exact complex interval matrix-matrix product. -/
@[expose] def exactBoxMatMul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ exactBoxCSum n (fun k ↦ (M₁ i k).mul (M₂ k j))

/-- Exact centered unit box `x + r B` without roundoff. -/
@[expose] def exactCenteredUnitVecBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    Fin n → ComplexRectInterval :=
  fun i ↦ (ComplexRectInterval.singleton (x i)).add
    (ComplexRectInterval.smulReal (RealInterval.singleton r) unitComplexBox)

private def exactEvalBoxNodeAux {n : ℕ} (X : Fin n → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    ComplexRectInterval :=
  match nodes ⟨k, hk⟩ with
  | .input v => X v
  | .const c => ComplexRectInterval.singleton c
  | .add a b =>
      (exactEvalBoxNodeAux X nodes a.1 (Nat.lt_trans a.isLt hk)).add
        (exactEvalBoxNodeAux X nodes b.1 (Nat.lt_trans b.isLt hk))
  | .mul a b =>
      (exactEvalBoxNodeAux X nodes a.1 (Nat.lt_trans a.isLt hk)).mul
        (exactEvalBoxNodeAux X nodes b.1 (Nat.lt_trans b.isLt hk))
termination_by k
decreasing_by all_goals exact Fin.isLt _

private lemma exactEvalBoxNodeAux_eq {n : ℕ} (X : Fin n → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    exactEvalBoxNodeAux X nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => X v
      | .const c => ComplexRectInterval.singleton c
      | .add a b =>
          (exactEvalBoxNodeAux X nodes a.1 (Nat.lt_trans a.isLt hk)).add
            (exactEvalBoxNodeAux X nodes b.1 (Nat.lt_trans b.isLt hk))
      | .mul a b =>
          (exactEvalBoxNodeAux X nodes a.1 (Nat.lt_trans a.isLt hk)).mul
            (exactEvalBoxNodeAux X nodes b.1 (Nat.lt_trans b.isLt hk)) := by
  conv_lhs => unfold exactEvalBoxNodeAux

/-- Exact (zero-roundoff) interval evaluation of an arithmetic circuit `C`. -/
def exactEvalBox {n m : ℕ} (C : ArithCircuit n m) (X : Fin n → ComplexRectInterval) :
    Fin m → ComplexRectInterval :=
  fun i ↦ exactEvalBoxNodeAux X C.nodes (C.outputs i).1 (C.outputs i).2

/-- Exact parametric interval evaluation `□F_T(X)`. -/
@[expose] def exactParamEvalBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  exactEvalBox F_circ (Fin.cons (ComplexRectInterval.ofRealInterval T) X)

/-- Exact parametric interval Jacobian `□dF_T(X)`. -/
@[expose] def exactParamEvalJacBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (T : RealInterval)
    (X : Fin n → ComplexRectInterval) : Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ exactEvalBox (F_circ.partialCircuit (Fin.succ j))
    (Fin.cons (ComplexRectInterval.ofRealInterval T) X) i

/-- Exact (zero-roundoff) Moore box `K` for parametric circuit `F_circ` over `T`. -/
def exactAlgoMBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (T : RealInterval) (x : Fin n → ℂ)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ComplexRectInterval :=
  let e : Fin n → ComplexRectInterval := fun i ↦
    ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
      (exactBoxMatMulVec (singletonMatBox A) (exactParamEvalBox F_circ T (singletonVecBox x)) i)
  let delta : Matrix (Fin n) (Fin n) ComplexRectInterval := fun i j ↦
    (idMatBox n i j).sub
      (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x r)) i j)
  fun i ↦ (e i).neg.add (exactBoxMatMulVec delta (unitVecBox n) i)

/-- Definitional expansion of `exactAlgoMBox`. -/
theorem exactAlgoMBox_def {n : ℕ} (F_circ : ArithCircuit (n + 1) n) (T : RealInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    exactAlgoMBox F_circ T x r A =
      fun i ↦
        (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
          (exactBoxMatMulVec (singletonMatBox A)
            (exactParamEvalBox F_circ T (singletonVecBox x)) i)).neg.add
          (exactBoxMatMulVec (fun i j ↦ (idMatBox n i j).sub
            (exactBoxMatMul (singletonMatBox A)
              (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x r)) i j))
            (unitVecBox n) i) := by
  unfold exactAlgoMBox; rfl

private lemma boxComplexLe_boxCSum {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {f g : Fin m → ComplexRectInterval}, (∀ j, boxComplexLe (f j) (g j)) →
      boxComplexLe (exactBoxCSum m f) (mInt.boxCSum u hu0 hu1 m g)
  | 0, _, _, _ => ⟨boxRealLe_refl _, boxRealLe_refl _⟩
  | m + 1, f, g, hfg => by
      have h1 : exactBoxCSum (m + 1) f =
          (exactBoxCSum m (fun j ↦ f j.castSucc)).add (f (Fin.last m)) :=
        Fin.foldl_succ_last _ _
      have h2 : mInt.boxCSum u hu0 hu1 (m + 1) g =
          mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 m (fun j ↦ g j.castSucc))
            (g (Fin.last m)) := Fin.foldl_succ_last _ _
      rw [h1, h2]
      exact boxComplexLe_boxCAdd mInt hu0 hu1
        (boxComplexLe_boxCSum mInt hu0 hu1 m (fun j ↦ hfg j.castSucc)) (hfg (Fin.last m))

private lemma boxVecLe_evalBox {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X Y : Fin n → ComplexRectInterval} (hXY : boxVecLe X Y) :
    boxVecLe (exactEvalBox C X) (C.evalBox mInt u hu0 hu1 Y) := by
  have hnode : ∀ (k : ℕ) (hk : k < C.size),
      boxComplexLe (exactEvalBoxNodeAux X C.nodes k hk)
        (C.evalBoxNode mInt u hu0 hu1 Y ⟨k, hk⟩) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [exactEvalBoxNodeAux_eq, C.evalBoxNode_eq]
      cases C.nodes ⟨k, hk⟩ with
      | input v => exact hXY v
      | const _ => exact ⟨boxRealLe_refl _, boxRealLe_refl _⟩
      | add a b =>
        exact boxComplexLe_boxCAdd mInt hu0 hu1
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        exact boxComplexLe_boxCMul mInt hu0 hu1
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
  intro i; rw [C.evalBox_apply]; exact hnode (C.outputs i).1 (C.outputs i).2

/-- Exact Moore box `exactAlgoMBox` is componentwise contained in `algoMBox mInt u` for any
adaptive model `mInt` and unit roundoff `u ∈ (0, 1)`. -/
theorem exactAlgoMBox_le_algoMBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (x : Fin n → ℂ) {r : ℝ} (hr : 0 < r) (A : Matrix (Fin n) (Fin n) ℂ) :
    boxVecLe (exactAlgoMBox F_circ T x r A)
      (algoMBox mInt u hu0 hu1 (paramEvalBox F_circ mInt u hu0 hu1 T)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T) x r A) := by
  have hcons : ∀ {X Y : Fin n → ComplexRectInterval}, boxVecLe X Y →
      boxVecLe (Fin.cons (ComplexRectInterval.ofRealInterval T) X)
        (Fin.cons (ComplexRectInterval.ofRealInterval T) Y) := fun hXY v ↦
    Fin.cases ⟨boxRealLe_refl _, boxRealLe_refl _⟩ hXY v
  have hf : boxVecLe (exactParamEvalBox F_circ T (singletonVecBox x))
      (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x)) :=
    boxVecLe_evalBox F_circ mInt hu0 hu1 (hcons fun _ ↦ ⟨boxRealLe_refl _, boxRealLe_refl _⟩)
  have hAf : boxVecLe (exactBoxMatMulVec (singletonMatBox A)
      (exactParamEvalBox F_circ T (singletonVecBox x)))
      (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x))) := fun i ↦
    boxComplexLe_boxCSum mInt hu0 hu1 n fun j ↦
      boxComplexLe_boxCMul mInt hu0 hu1 ⟨boxRealLe_refl _, boxRealLe_refl _⟩ (hf j)
  have hinv : boxRealLe (RealInterval.singleton r⁻¹) (mInt.boxInvPos u hu0 hu1 r) := by
    have hm := mInt.mem_boxInvPos hu0 hu1 hr
    rw [RealInterval.mem_def] at hm; exact ⟨hm.1, hm.2⟩
  have he : boxVecLe (fun i ↦ ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
      (exactBoxMatMulVec (singletonMatBox A) (exactParamEvalBox F_circ T (singletonVecBox x)) i))
      (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x)))) := fun i ↦
    boxComplexLe_boxSmulRealInterval mInt hu0 hu1 hinv (hAf i)
  have hxB : boxVecLe (exactCenteredUnitVecBox x r) (centeredUnitVecBox mInt u hu0 hu1 x r) :=
    fun i ↦ boxComplexLe_boxCAdd mInt hu0 hu1 ⟨boxRealLe_refl _, boxRealLe_refl _⟩
      (boxComplexLe_boxSmulRealInterval mInt hu0 hu1 ⟨le_rfl, le_rfl⟩
        ⟨boxRealLe_refl _, boxRealLe_refl _⟩)
  have hdf : boxMatLe (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x r))
      (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r)) :=
    fun i j ↦ boxVecLe_evalBox (F_circ.partialCircuit (Fin.succ j)) mInt hu0 hu1 (hcons hxB) i
  have hAdf : boxMatLe (exactBoxMatMul (singletonMatBox A)
      (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x r)))
      (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r))) :=
    fun i j ↦ boxComplexLe_boxCSum mInt hu0 hu1 n fun k ↦
      boxComplexLe_boxCMul mInt hu0 hu1 ⟨boxRealLe_refl _, boxRealLe_refl _⟩ (hdf k j)
  have hdel : boxMatLe (fun i j ↦ (idMatBox n i j).sub
      (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x r)) i j))
      (boxMatSub mInt u hu0 hu1 (idMatBox n)
        (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
          (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r)))) :=
    fun i j ↦ boxComplexLe_boxCSub mInt hu0 hu1 ⟨boxRealLe_refl _, boxRealLe_refl _⟩ (hAdf i j)
  have hdelB : boxVecLe (exactBoxMatMulVec _ (unitVecBox n))
      (mInt.boxMatMulVec u hu0 hu1 _ (unitVecBox n)) := fun i ↦
    boxComplexLe_boxCSum mInt hu0 hu1 n fun j ↦
      boxComplexLe_boxCMul mInt hu0 hu1 (hdel i j) ⟨boxRealLe_refl _, boxRealLe_refl _⟩
  intro i; rw [exactAlgoMBox_def, algoMBox_def]
  exact boxComplexLe_boxCAdd mInt hu0 hu1 (boxComplexLe_neg_mono (he i)) (hdelB i)

/-- Cross-precision norm monotonicity: `vecBoxNorm (exactAlgoMBox ...)` is bounded by
`vecBoxNorm (algoMBox mInt u ...)` for every `u ∈ (0, 1)`. -/
theorem vecBoxNorm_exactAlgoMBox_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (T : RealInterval)
    (x : Fin n → ℂ) {r : ℝ} (hr : 0 < r) (A : Matrix (Fin n) (Fin n) ℂ) :
    vecBoxNorm (exactAlgoMBox F_circ T x r A) ≤
      vecBoxNorm (algoMBox mInt u hu0 hu1 (paramEvalBox F_circ mInt u hu0 hu1 T)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T) x r A) :=
  vecBoxNorm_le_of_boxVecLe (exactAlgoMBox_le_algoMBox F_circ mInt hu0 hu1 T x hr A)

end ExactIntervalArithmetic

section ExactLipschitzAndConvergence

private lemma realIntervalDist_exactMul_symm_le {M₁ M₂ : ℝ} {I₁ I₂ J₁ J₂ : RealInterval}
    (hI₂ : ∀ x, I₂.mem x → |x| ≤ M₁) (hJ₁ : ∀ y, J₁.mem y → |y| ≤ M₂) :
    realIntervalDist (I₁.mul J₁) (I₂.mul J₂) ≤
      M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂ := by
  have hcomm : ∀ A B : RealInterval, A.mul B = B.mul A := fun A B ↦ by
    ext <;> [rw [RealInterval.mul_lo, RealInterval.mul_lo];
      rw [RealInterval.mul_hi, RealInterval.mul_hi]] <;>
    simp only [mul_comm] <;> [rw [min_comm (min _ _), min_comm (A.lo * B.hi)];
      rw [max_comm (max _ _), max_comm (A.lo * B.hi)]] <;>
    simp [min_left_comm, max_left_comm, min_assoc, max_assoc]
  rw [hcomm I₁ J₁, hcomm I₂ J₂]
  exact (AdaptiveIntervalModel.realIntervalDist_exactMul_le hJ₁ hI₂).trans_eq (add_comm _ _)

private lemma complexBoxNorm_exactAdd_le {M : ℝ} {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxNorm (Z.add W) ≤ 2 * M := by
  have hre : (Z.re.add W.re).abs.hi ≤ 2 * M := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hZl := (RealInterval.abs_le_of_mem Z.re.mem_lo).trans ((le_max_left _ _).trans hZ)
    have hZh := (RealInterval.abs_le_of_mem Z.re.mem_hi).trans ((le_max_left _ _).trans hZ)
    have hWl := (RealInterval.abs_le_of_mem W.re.mem_lo).trans ((le_max_left _ _).trans hW)
    have hWh := (RealInterval.abs_le_of_mem W.re.mem_hi).trans ((le_max_left _ _).trans hW)
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  have him : (Z.im.add W.im).abs.hi ≤ 2 * M := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hZl := (RealInterval.abs_le_of_mem Z.im.mem_lo).trans ((le_max_right _ _).trans hZ)
    have hZh := (RealInterval.abs_le_of_mem Z.im.mem_hi).trans ((le_max_right _ _).trans hZ)
    have hWl := (RealInterval.abs_le_of_mem W.im.mem_lo).trans ((le_max_right _ _).trans hW)
    have hWh := (RealInterval.abs_le_of_mem W.im.mem_hi).trans ((le_max_right _ _).trans hW)
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  rw [complexBoxNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
  exact max_le hre him

private lemma complexBoxNorm_exactMul_le {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (Z.mul W) ≤ 2 * M₁ * M₂ := by
  have hm {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
      (I.mul J).abs.hi ≤ M₁ * M₂ := by
    have h1 := (RealInterval.abs_le_of_mem I.mem_lo).trans hI
    have h2 := (RealInterval.abs_le_of_mem I.mem_hi).trans hI
    have h3 := (RealInterval.abs_le_of_mem J.mem_lo).trans hJ
    have h4 := (RealInterval.abs_le_of_mem J.mem_hi).trans hJ
    have hp : ∀ a b, |a| ≤ M₁ → |b| ≤ M₂ → |a * b| ≤ M₁ * M₂ := fun a b ha hb ↦ by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM₁
    have p1 := hp _ _ h1 h3; have p2 := hp _ _ h1 h4
    have p3 := hp _ _ h2 h3; have p4 := hp _ _ h2 h4
    rw [abs_le] at p1 p2 p3 p4
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.mul_lo, RealInterval.mul_hi]
    have hlo_le : Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi))
        (Min.min (I.hi * J.lo) (I.hi * J.hi)) ≤ M₁ * M₂ :=
      (min_le_left _ _).trans ((min_le_left _ _).trans p1.2)
    have hhi_ge : -(M₁ * M₂) ≤ Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
        (Max.max (I.hi * J.lo) (I.hi * J.hi)) :=
      p1.1.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact max_le (abs_le.mpr ⟨le_min (le_min p1.1 p2.1) (le_min p3.1 p4.1), hlo_le⟩)
      (abs_le.mpr ⟨hhi_ge, max_le (max_le p1.2 p2.2) (max_le p3.2 p4.2)⟩)
  have hsub {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.sub B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.sub_lo, RealInterval.sub_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith))
  have hadd {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.add B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  rw [complexBoxNorm_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im]
  exact max_le
    (hsub (hm ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW))
      (hm ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW)))
    (hadd (hm ((le_max_left _ _).trans hZ) ((le_max_right _ _).trans hW))
      (hm ((le_max_right _ _).trans hZ) ((le_max_left _ _).trans hW)))

/-- Distance bound between `mInt.boxCAdd u Z₁ W₁` and exact `Z₂.add W₂`. -/
theorem complexBoxDist_boxCAdd_exact_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ₁ : complexBoxNorm Z₁ ≤ M) (hW₁ : complexBoxNorm W₁ ≤ M) :
    complexBoxDist (mInt.boxCAdd u hu0 hu1 Z₁ W₁) (Z₂.add W₂) ≤
      complexBoxDist Z₁ Z₂ + complexBoxDist W₁ W₂ + M * u := by
  have h1 {A₁ A₂ B₁ B₂ : RealInterval} (hA : A₁.abs.hi ≤ M) (hB : B₁.abs.hi ≤ M) :
      realIntervalDist (mInt.boxAdd u hu0 hu1 A₁ B₁) (A₂.add B₂) ≤
        realIntervalDist A₁ A₂ + realIntervalDist B₁ B₂ + M * u := by
    have hd1 := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hM
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hA)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hB)
    have hd2 := AdaptiveIntervalModel.realIntervalDist_exactAdd_le A₁ A₂ B₁ B₂
    exact (realIntervalDist_triangle _ (A₁.add B₁) _).trans (by linarith)
  rw [complexBoxDist_def, mInt.boxCAdd_re, mInt.boxCAdd_im, ComplexRectInterval.add_re,
    ComplexRectInterval.add_im]
  have hZr : realIntervalDist Z₁.re Z₂.re ≤ complexBoxDist Z₁ Z₂ := by
    rw [complexBoxDist_def]; exact le_max_left _ _
  have hZi : realIntervalDist Z₁.im Z₂.im ≤ complexBoxDist Z₁ Z₂ := by
    rw [complexBoxDist_def]; exact le_max_right _ _
  have hWr : realIntervalDist W₁.re W₂.re ≤ complexBoxDist W₁ W₂ := by
    rw [complexBoxDist_def]; exact le_max_left _ _
  have hWi : realIntervalDist W₁.im W₂.im ≤ complexBoxDist W₁ W₂ := by
    rw [complexBoxDist_def]; exact le_max_right _ _
  exact max_le
    ((h1 ((le_max_left _ _).trans hZ₁) ((le_max_left _ _).trans hW₁)).trans (by linarith))
    ((h1 ((le_max_right _ _).trans hZ₁) ((le_max_right _ _).trans hW₁)).trans (by linarith))

/-- Distance bound between `mInt.boxCMul u Z₁ W₁` and exact `Z₂.mul W₂`. -/
theorem complexBoxDist_boxCMul_exact_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ₁ : complexBoxNorm Z₁ ≤ M₁) (hW₁ : complexBoxNorm W₁ ≤ M₂)
    (hZ₂ : complexBoxNorm Z₂ ≤ M₁) (hW₂ : complexBoxNorm W₂ ≤ M₂) :
    complexBoxDist (mInt.boxCMul u hu0 hu1 Z₁ W₁) (Z₂.mul W₂) ≤
      2 * M₁ * complexBoxDist W₁ W₂ + 2 * M₂ * complexBoxDist Z₁ Z₂ +
        (4 * max 1 (M₁ * M₂) + 2 * (M₁ * M₂ + max 1 (M₁ * M₂))) * u := by
  set P := max 1 (M₁ * M₂); set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := le_trans (le_max_left _ _) (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hPu : P * u ≤ P := mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
  have hZr1 := (le_max_left _ _).trans hZ₁; have hZi1 := (le_max_right _ _).trans hZ₁
  have hWr1 := (le_max_left _ _).trans hW₁; have hWi1 := (le_max_right _ _).trans hW₁
  have hZr2 := (le_max_left _ _).trans hZ₂; have hZi2 := (le_max_right _ _).trans hZ₂
  have hWr2 := (le_max_left _ _).trans hW₂; have hWi2 := (le_max_right _ _).trans hW₂
  have hmul_b {A₁ A₂ B₁ B₂ : RealInterval} (hA₁ : A₁.abs.hi ≤ M₁) (hB₁ : B₁.abs.hi ≤ M₂)
      (hA₂ : A₂.abs.hi ≤ M₁) (hB₂ : B₂.abs.hi ≤ M₂) :
      realIntervalDist (mInt.boxMul u hu0 hu1 A₁ B₁) (A₂.mul B₂) ≤
        M₁ * realIntervalDist B₁ B₂ + M₂ * realIntervalDist A₁ A₂ + P * u ∧
      (mInt.boxMul u hu0 hu1 A₁ B₁).abs.hi ≤ Q := by
    have hd1 := mInt.realIntervalDist_boxMul_exact hu0 hu1 hM₁ hM₂
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hA₁)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hB₁)
    have hd2 := realIntervalDist_exactMul_symm_le (I₁ := A₁) (J₂ := B₂)
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hA₂)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hB₁)
    have hn := abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hA₁ hB₁
    exact ⟨(realIntervalDist_triangle _ (A₁.mul B₁) _).trans (by linarith), hn.trans (by linarith)⟩
  have hrr := hmul_b hZr1 hWr1 hZr2 hWr2; have hii := hmul_b hZi1 hWi1 hZi2 hWi2
  have hri := hmul_b hZr1 hWi1 hZr2 hWi2; have hir := hmul_b hZi1 hWr1 hZi2 hWr2
  have hneg_dist : ∀ A B : RealInterval, realIntervalDist A.neg B.neg = realIntervalDist A B :=
    fun A B ↦ by rw [realIntervalDist_def, realIntervalDist_def, RealInterval.neg_lo,
      RealInterval.neg_hi, RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg, neg_sub_neg,
      abs_sub_comm, abs_sub_comm B.lo, max_comm]
  have hneg_abs : (mInt.boxMul u hu0 hu1 Z₁.im W₁.im).neg.abs.hi ≤ Q := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]; exact hii.2
  have hre : realIntervalDist (mInt.boxCMul u hu0 hu1 Z₁ W₁).re (Z₂.mul W₂).re ≤
      realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.re W₁.re) (Z₂.re.mul W₂.re) +
        realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.im W₁.im) (Z₂.im.mul W₂.im) + Q * u := by
    have hsub_add : ∀ A B : RealInterval, A.sub B = A.add B.neg := fun A B ↦ by
      ext <;> simp [sub_eq_add_neg]
    rw [mInt.boxCMul_re, mInt.boxSub_def, ComplexRectInterval.mul_re, hsub_add]
    have hd1 := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hQ1
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hrr.2)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hneg_abs)
    have hd2 := AdaptiveIntervalModel.realIntervalDist_exactAdd_le
      (mInt.boxMul u hu0 hu1 Z₁.re W₁.re) (Z₂.re.mul W₂.re)
      (mInt.boxMul u hu0 hu1 Z₁.im W₁.im).neg (Z₂.im.mul W₂.im).neg
    rw [hneg_dist] at hd2
    exact (realIntervalDist_triangle _ _ _).trans (by linarith)
  have him : realIntervalDist (mInt.boxCMul u hu0 hu1 Z₁ W₁).im (Z₂.mul W₂).im ≤
      realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.re W₁.im) (Z₂.re.mul W₂.im) +
        realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.im W₁.re) (Z₂.im.mul W₂.re) + Q * u := by
    rw [mInt.boxCMul_im, ComplexRectInterval.mul_im]
    have hd1 := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hQ1
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hri.2)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hir.2)
    have hd2 := AdaptiveIntervalModel.realIntervalDist_exactAdd_le
      (mInt.boxMul u hu0 hu1 Z₁.re W₁.im) (Z₂.re.mul W₂.im)
      (mInt.boxMul u hu0 hu1 Z₁.im W₁.re) (Z₂.im.mul W₂.re)
    exact (realIntervalDist_triangle _ _ _).trans (by linarith)
  have hZd_r := le_max_left (realIntervalDist Z₁.re Z₂.re) (realIntervalDist Z₁.im Z₂.im)
  have hZd_i := le_max_right (realIntervalDist Z₁.re Z₂.re) (realIntervalDist Z₁.im Z₂.im)
  have hWd_r := le_max_left (realIntervalDist W₁.re W₂.re) (realIntervalDist W₁.im W₂.im)
  have hWd_i := le_max_right (realIntervalDist W₁.re W₂.re) (realIntervalDist W₁.im W₂.im)
  rw [← complexBoxDist_def] at hZd_r hZd_i hWd_r hWd_i
  have hm1 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have hm2 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  have hm3 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have hm4 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  have hPu0 : 0 ≤ P * u := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hu0.le
  have hQu0 : 0 ≤ Q * u := mul_nonneg (zero_le_one.trans hQ1) hu0.le
  have hexp : (4 * max 1 (M₁ * M₂) + 2 * (M₁ * M₂ + max 1 (M₁ * M₂))) * u =
      4 * (P * u) + 2 * (Q * u) := by dsimp only [P, Q]; ring
  rw [complexBoxDist_def, hexp]
  refine max_le ?_ ?_ <;> [linarith [hre, hrr.1, hii.1]; linarith [him, hri.1, hir.1]]

private lemma evalBox_exactEvalBox_node_bound {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∀ (k : ℕ) (hk : k < C.size), ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
        vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
          complexBoxNorm (C.evalBoxNode mInt u hu0 hu1 X ⟨k, hk⟩) ≤ M ∧
          complexBoxNorm (exactEvalBoxNodeAux Y C.nodes k hk) ≤ M ∧
          complexBoxDist (C.evalBoxNode mInt u hu0 hu1 X ⟨k, hk⟩)
            (exactEvalBoxNodeAux Y C.nodes k hk) ≤ L * (vecBoxDist X Y + u) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases hnode : C.nodes ⟨k, hk⟩ with
    | input v =>
      refine ⟨R₀, 1, hR₀, zero_le_one, fun {u} hu0 _ {X Y} hX hY ↦ ?_⟩
      rw [C.evalBoxNode_eq, exactEvalBoxNodeAux_eq, hnode]; dsimp only
      have hnX := (vecBoxNorm_le_iff hR₀).mp hX v
      have hnY := (vecBoxNorm_le_iff hR₀).mp hY v
      have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl v
      refine ⟨by rw [complexBoxNorm_def]; exact max_le hnX.1 hnX.2,
        by rw [complexBoxNorm_def]; exact max_le hnY.1 hnY.2, ?_⟩
      rw [complexBoxDist_def, one_mul]
      exact (max_le hd.1 hd.2).trans (le_add_of_nonneg_right hu0.le)
    | const c =>
      refine ⟨max |c.re| |c.im|, 0, by positivity, le_rfl, fun {_} _ _ {_ _} _ _ ↦ ?_⟩
      rw [C.evalBoxNode_eq, exactEvalBoxNodeAux_eq, hnode]; dsimp only
      have hc : complexBoxNorm (ComplexRectInterval.singleton c) ≤ max |c.re| |c.im| := by
        rw [complexBoxNorm_singleton]
      have hd0 : complexBoxDist (ComplexRectInterval.singleton c)
          (ComplexRectInterval.singleton c) = 0 := by
        rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
      exact ⟨hc, hc, by rw [zero_mul, hd0]⟩
    | add a b =>
      obtain ⟨Ma, La, hMa, hLa, hpa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Mb, Lb, hMb, hLb, hpb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      set B := max 1 (max Ma Mb); set L_add := La + Lb + B
      have hB1 : 1 ≤ B := le_max_left _ _
      refine ⟨3 * B, L_add, by positivity, by positivity, fun {u} hu0 hu1 {X Y} hX hY ↦ ?_⟩
      obtain ⟨ha1, ha2, had⟩ := hpa hu0 hu1 hX hY
      obtain ⟨hb1, hb2, hbd⟩ := hpb hu0 hu1 hX hY
      have haB := ha1.trans ((le_max_left Ma Mb).trans (le_max_right 1 _))
      have hbB := hb1.trans ((le_max_right Ma Mb).trans (le_max_right 1 _))
      have haB2 := ha2.trans ((le_max_left Ma Mb).trans (le_max_right 1 _))
      have hbB2 := hb2.trans ((le_max_right Ma Mb).trans (le_max_right 1 _))
      rw [C.evalBoxNode_eq, exactEvalBoxNodeAux_eq, hnode]; dsimp only
      refine ⟨complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hB1 haB hbB,
        (complexBoxNorm_exactAdd_le haB2 hbB2).trans (by linarith), ?_⟩
      have hd := complexBoxDist_boxCAdd_exact_le mInt hu0 hu1 hB1
        (Z₂ := exactEvalBoxNodeAux Y C.nodes a.1 (Nat.lt_trans a.isLt hk))
        (W₂ := exactEvalBoxNodeAux Y C.nodes b.1 (Nat.lt_trans b.isLt hk)) haB hbB
      have h0 : 0 ≤ B * vecBoxDist X Y := mul_nonneg (by linarith) (vecBoxDist_nonneg X Y)
      dsimp only [L_add]; linarith
    | mul a b =>
      obtain ⟨Ma, La, hMa, hLa, hpa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Mb, Lb, hMb, hLb, hpb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      set P := max 1 (Ma * Mb)
      set L_mul := 2 * Ma * Lb + 2 * Mb * La + (4 * P + 2 * (Ma * Mb + P))
      refine ⟨3 * (Ma * Mb + P), L_mul, by positivity, by positivity, ?_⟩
      intro u hu0 hu1 X Y hX hY
      obtain ⟨ha1, ha2, had⟩ := hpa hu0 hu1 hX hY
      obtain ⟨hb1, hb2, hbd⟩ := hpb hu0 hu1 hX hY
      rw [C.evalBoxNode_eq, exactEvalBoxNodeAux_eq, hnode]; dsimp only
      have hexn : complexBoxNorm ((exactEvalBoxNodeAux Y C.nodes a.1 (Nat.lt_trans a.isLt hk)).mul
          (exactEvalBoxNodeAux Y C.nodes b.1 (Nat.lt_trans b.isLt hk))) ≤
          3 * (Ma * Mb + P) := by
        have hP : 0 ≤ P := by positivity
        exact (complexBoxNorm_exactMul_le hMa ha2 hb2).trans (by linarith [mul_nonneg hMa hMb])
      refine ⟨complexBoxNorm_boxCMul_bound mInt hu0 hu1 hMa hMb ha1 hb1, hexn, ?_⟩
      have hd := complexBoxDist_boxCMul_exact_le mInt hu0 hu1 hMa hMb ha1 hb1 ha2 hb2
      rw [show max 1 (Ma * Mb) = P from rfl] at hd
      have h2Ma : 0 ≤ 2 * Ma := by positivity
      have h2Mb : 0 ≤ 2 * Mb := by positivity
      have h0 : 0 ≤ (4 * P + 2 * (Ma * Mb + P)) * vecBoxDist X Y :=
        mul_nonneg (by positivity) (vecBoxDist_nonneg X Y)
      have h1 := mul_le_mul_of_nonneg_left hbd h2Ma
      have h2 := mul_le_mul_of_nonneg_left had h2Mb
      dsimp only [L_mul]; linarith

/-- Uniform `O(vecBoxDist X Y + u)` distance between `C.evalBox mInt u X` and `exactEvalBox C Y`
on bounded boxes `vecBoxNorm X ≤ R₀`, `vecBoxNorm Y ≤ R₀`. -/
theorem vecBoxDist_evalBox_exactEvalBox_le {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
      vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
        vecBoxDist (C.evalBox mInt u hu0 hu1 X) (exactEvalBox C Y) ≤
          L * (vecBoxDist X Y + u) := by
  have hex : ∀ i : Fin m, ∃ L_i ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
      {X Y : Fin n → ComplexRectInterval}, vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
        complexBoxDist (C.evalBox mInt u hu0 hu1 X i) (exactEvalBox C Y i) ≤
          L_i * (vecBoxDist X Y + u) := fun i ↦ by
    obtain ⟨_, L_i, _, hL, hp⟩ := evalBox_exactEvalBox_node_bound C mInt hR₀
      (C.outputs i).1 (C.outputs i).2
    exact ⟨L_i, hL, fun {u} hu0 hu1 {X Y} hX hY ↦ by
      rw [C.evalBox_apply]; exact (hp hu0 hu1 hX hY).2.2⟩
  choose Ls hLs_nn hLs using hex
  refine ⟨∑ i : Fin m, Ls i, Finset.sum_nonneg fun i _ ↦ hLs_nn i,
    fun {u} hu0 hu1 {X Y} hX hY ↦ ?_⟩
  rw [vecBoxDist_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hLs_nn i)
    (by linarith [vecBoxDist_nonneg X Y]))]
  intro i
  have hi := (hLs i hu0 hu1 hX hY).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := Ls) (fun j _ ↦ hLs_nn j) (Finset.mem_univ i))
    (by linarith [vecBoxDist_nonneg X Y]))
  rw [complexBoxDist_def] at hi; exact ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩

end ExactLipschitzAndConvergence

end

end Papers.arxiv_2401_17973

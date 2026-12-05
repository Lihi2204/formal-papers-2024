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

public import Papers.arxiv_2401_17973.TaylorModelCircuits

import Mathlib.Data.Fintype.BigOperators

/-!
# Predictor Moore-Box Operator (`predictorKTM`) and Convergence

Formalizes the Taylor-model predictor Moore-box operator `predictorKTM` (`Section 6.3`,
`path-continuation.tex:1194-1216`), its Moore-box certification theorem
`isMooreBox_of_predictorKTM`, and uniform `O(h + u)` Hausdorff distance and norm convergence
estimates (`vecBoxDist_evalVecBoxTM_predictorKTM_le`, `vecBoxNorm_evalVecBoxTM_predictorKTM_le`).

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 5: Predictor Moore-box operator (`predictorKTM`) and `O(h + u)` convergence -/

section PredictorMooreBox

/-- Nonnegative interval `[0, h]` for `0 ≤ h`. -/
@[expose] def zeroToInterval (h : ℝ) (hh : 0 ≤ h) : RealInterval := ⟨0, h, hh⟩

/-- Lower endpoint of `zeroToInterval`. -/
@[simp] theorem zeroToInterval_lo (h : ℝ) (hh : 0 ≤ h) : (zeroToInterval h hh).lo = 0 := rfl

/-- Upper endpoint of `zeroToInterval`. -/
@[simp] theorem zeroToInterval_hi (h : ℝ) (hh : 0 ≤ h) : (zeroToInterval h hh).hi = h := rfl

/-- Representability of `zeroToInterval h hh` when `h ∈ F`. -/
theorem rep_zeroToInterval {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {h : ℝ} (hh : 0 ≤ h)
    (hhF : h ∈ F) : IsRepReal F (zeroToInterval h hh) := ⟨mInt.zero_mem, hhF⟩

/-- Predictor Moore-box operator `K` in order-`ν` Taylor model arithmetic on `I`
(`Section 6.3`, `path-continuation.tex:1206`):
`K = -r⁻¹ A · □F_{t+η}(X) + [I_n - A · □dF_{t+η}(X + r B)] · B`. -/
@[expose] def predictorKTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (t r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → TaylorModel ν) :
    Fin n → TaylorModel ν :=
  let tTM := varEtaTM (ν := ν) t
  let fTM := F_circ.evalTM mInt u hu0 hu1 I (Fin.cons tTM X)
  let eTM := vecSmulRealTM mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
    (matMulVecTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A)) fTM)
  let xBallTM := vecAddTM mInt u hu0 hu1 X
    (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n)))
  let dfTM := F_circ.evalParamJacTM mInt u hu0 hu1 I (Fin.cons tTM xBallTM)
  let deltaTM := matSubTM mInt u hu0 hu1 (constMatTM (idMatBox n))
    (matMulTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A)) dfTM)
  vecAddTM mInt u hu0 hu1 (vecNegTM eTM)
    (matMulVecTM mInt u hu0 hu1 I deltaTM (constVecTM (unitVecBox n)))

/-- Representability preservation of `predictorKTM`. -/
theorem rep_predictorKTM {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    (hI : IsRepReal F I) (hF : F_circ.HasRepConsts F) {ν : ℕ} {t r : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → TaylorModel ν}
    (ht : t ∈ F) (hr0 : 0 < r) (hr : r ∈ F) (hA : IsRepComplexMatPt F A) (hX : IsRepVecTM F X) :
    IsRepVecTM F (predictorKTM F_circ mInt u hu0 hu1 I t r A X) := by
  have hcons_rep : ∀ (Y : Fin n → TaylorModel ν), IsRepVecTM F Y →
      IsRepVecTM F (Fin.cons (varEtaTM (ν := ν) t) Y) := fun Y hY ↦
    Fin.cases (motive := fun w : Fin (n + 1) ↦
        IsRepTM F (Fin.cons (α := fun _ ↦ TaylorModel ν) (varEtaTM t) Y w))
      (rep_varEtaTM mInt ht) (fun j ↦ hY j)
  have hfTM := F_circ.rep_evalTM mInt hu0 hu1 hI hF (hcons_rep X hX)
  have hATM : IsRepMatTM F (constMatTM (ν := ν) (singletonMatBox A)) :=
    fun i j ↦ rep_constTM mInt (rep_singletonMatBox hA i j)
  have heTM : IsRepVecTM F (vecSmulRealTM mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
      (matMulVecTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A))
        (F_circ.evalTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t) X)))) :=
    fun i ↦ rep_smulRealTM mInt hu0 hu1 (mInt.rep_boxInvPos hu0 hu1 hr0 hr)
      (rep_sumTM mInt hu0 hu1 n fun j ↦ rep_mulTM mInt hu0 hu1 hI (hATM i j) (hfTM j))
  have hunitBox : IsRepComplexVec F (unitVecBox n) := fun _ ↦
    ⟨⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩, ⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩⟩
  have hunitTM : IsRepVecTM F (constVecTM (ν := ν) (unitVecBox n)) :=
    fun i ↦ rep_constTM mInt (hunitBox i)
  have hxBall : IsRepVecTM F (vecAddTM mInt u hu0 hu1 X
      (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n)))) :=
    fun i ↦ rep_addTM mInt hu0 hu1 (hX i)
      (rep_constTM mInt (rep_boxVecSmulReal mInt hu0 hu1 ⟨hr, hr⟩ hunitBox i))
  have hdfTM := F_circ.rep_evalParamJacTM mInt hu0 hu1 hI hF (hcons_rep _ hxBall)
  have hdelta : IsRepMatTM F (matSubTM mInt u hu0 hu1 (constMatTM (idMatBox n))
      (matMulTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A)) _)) :=
    fun i j ↦ rep_subTM mInt hu0 hu1 (rep_constTM mInt (rep_idMatBox mInt n i j))
      (rep_sumTM mInt hu0 hu1 n fun k ↦ rep_mulTM mInt hu0 hu1 hI (hATM i k) (hdfTM k j))
  exact fun i ↦ rep_addTM mInt hu0 hu1 (rep_negTM mInt (heTM i))
    (rep_sumTM mInt hu0 hu1 n fun j ↦ rep_mulTM mInt hu0 hu1 hI (hdelta i j) (hunitTM j))

/-- Enclosure soundness of `predictorKTM` along any function `x_pred` enclosed by `X` on `I` and
unit-ball directions `u₀, v₀` with `realInfNorm u₀ ≤ 1`, `realInfNorm v₀ ≤ 1`. -/
theorem enclosesVec_predictorKTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    {ν : ℕ} {t r : ℝ} (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → TaylorModel ν}
    {x_pred : ℝ → Fin n → ℂ} (hX : EnclosesVec X I x_pred) {u₀ v₀ : Fin n → ℂ}
    (hu₀ : realInfNorm u₀ ≤ 1) (hv₀ : realInfNorm v₀ ≤ 1) :
    EnclosesVec (predictorKTM F_circ mInt u hu0 hu1 I t r A X) I (fun η ↦
      -((r⁻¹ : ℂ) • (A *ᵥ (F_circ.specializeParam ((t + η : ℝ) : ℂ)).eval (x_pred η))) +
        (1 - A * TauCeti.jacobiMatrixAt
          (F_circ.specializeParam ((t + η : ℝ) : ℂ)).toMvPolynomial
          (x_pred η + (r : ℂ) • u₀)) *ᵥ v₀) := by
  have hcons_x : EnclosesVec (Fin.cons (varEtaTM (ν := ν) t) X) I
      (fun η ↦ Fin.cons ((t + η : ℝ) : ℂ) (x_pred η)) :=
    Fin.cases (encloses_varEtaTM t I) hX
  have hf := F_circ.enclosesVec_evalTM mInt hu0 hu1 hcons_x
  have hA : EnclosesMat (constMatTM (ν := ν) (singletonMatBox A)) I (fun _ ↦ A) :=
    fun i j ↦ encloses_constTM I ((memMatBox_singletonMatBox_iff A A).mpr rfl i j)
  have hAf : EnclosesVec (matMulVecTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A))
      (F_circ.evalTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t) X))) I
      (fun η ↦ A *ᵥ F_circ.eval (Fin.cons ((t + η : ℝ) : ℂ) (x_pred η))) :=
    fun i ↦ encloses_sumTM mInt hu0 hu1 n (fun j ↦ encloses_mulTM mInt hu0 hu1 (hA i j) (hf j))
  have he : EnclosesVec (vecSmulRealTM mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
      (matMulVecTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A))
        (F_circ.evalTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t) X)))) I
      (fun η ↦ (r⁻¹ : ℂ) • (A *ᵥ F_circ.eval (Fin.cons ((t + η : ℝ) : ℂ) (x_pred η)))) := by
    intro i; rw [vecSmulRealTM_apply]
    simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv] using
      encloses_smulRealTM mInt hu0 hu1 (mInt.mem_boxInvPos hu0 hu1 hr) (hAf i)
  have hru : EnclosesVec (constVecTM (ν := ν)
      (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n))) I
      (fun _ ↦ (r : ℂ) • u₀) :=
    fun i ↦ encloses_constTM I (memVecBox_boxVecSmulReal mInt hu0 hu1
      ((RealInterval.mem_singleton r r).mpr rfl) ((memVecBox_unitVecBox_iff u₀).mpr hu₀) i)
  have hxBall : EnclosesVec (vecAddTM mInt u hu0 hu1 X
      (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n)))) I
      (fun η ↦ x_pred η + (r : ℂ) • u₀) :=
    fun i ↦ encloses_addTM mInt hu0 hu1 (hX i) (hru i)
  have hcons_ball : EnclosesVec (Fin.cons (varEtaTM (ν := ν) t)
      (vecAddTM mInt u hu0 hu1 X
        (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n))))) I
      (fun η ↦ Fin.cons ((t + η : ℝ) : ℂ) (x_pred η + (r : ℂ) • u₀)) :=
    Fin.cases (encloses_varEtaTM t I) hxBall
  have hdf := F_circ.enclosesMat_evalParamJacTM mInt hu0 hu1 hcons_ball
  have hdelta : EnclosesMat (matSubTM mInt u hu0 hu1 (constMatTM (idMatBox n))
      (matMulTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A)) _)) I
      (fun η ↦ 1 - A * (TauCeti.jacobiMatrixAt F_circ.toMvPolynomial
        (Fin.cons ((t + η : ℝ) : ℂ) (x_pred η + (r : ℂ) • u₀))).submatrix id Fin.succ) :=
    fun i j ↦ encloses_subTM mInt hu0 hu1 (encloses_constTM I (memMatBox_idMatBox n i j))
      (encloses_sumTM mInt hu0 hu1 n (fun k ↦ encloses_mulTM mInt hu0 hu1 (hA i k) (hdf k j)))
  have hv : EnclosesVec (constVecTM (ν := ν) (unitVecBox n)) I (fun _ ↦ v₀) :=
    fun i ↦ encloses_constTM I ((memVecBox_unitVecBox_iff v₀).mpr hv₀ i)
  intro i
  have hcomb := encloses_addTM mInt hu0 hu1 (encloses_negTM (he i))
    (encloses_sumTM mInt hu0 hu1 n (fun j ↦ encloses_mulTM mInt hu0 hu1 (hdelta i j) (hv j)))
  have hfun : (fun η ↦ -((r⁻¹ : ℂ) • (A *ᵥ F_circ.eval (Fin.cons ((t + η : ℝ) : ℂ)
      (x_pred η)))) i + ∑ j, (1 - A * (TauCeti.jacobiMatrixAt F_circ.toMvPolynomial
      (Fin.cons ((t + η : ℝ) : ℂ) (x_pred η + (r : ℂ) • u₀))).submatrix id Fin.succ) i j * v₀ j) =
      fun η ↦ (-((r⁻¹ : ℂ) • (A *ᵥ (F_circ.specializeParam ((t + η : ℝ) : ℂ)).eval
        (x_pred η))) + ((1 - A * TauCeti.jacobiMatrixAt
        (F_circ.specializeParam ((t + η : ℝ) : ℂ)).toMvPolynomial
        (x_pred η + (r : ℂ) • u₀)) *ᵥ v₀ : Fin n → ℂ)) i := by
    ext η; simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec_apply, Matrix.row_apply,
      dotProduct, ArithCircuit.eval_specializeParam, ArithCircuit.jacobiMatrixAt_specializeParam]
  dsimp only [predictorKTM]; rw [vecAddTM_apply, vecNegTM_apply, matMulVecTM_apply, ← hfun]
  exact hcomb

/-- **Predictor Moore-box certification (`Section 6.3`, `path-continuation.tex:1208-1210`):**
if `X` encloses `x_pred` on `[0, h]`, `r > 0`, `ρ ∈ (0, 1)`, `0 ≤ j ≤ h`, and
`vecBoxNorm (evalVecBoxTM mInt u hu0 hu1 (predictorKTM ...) [0, j]) ≤ ρ`, then for every
`e ∈ [0, j]`, `(x_pred e, r, A)` is a `ρ`-Moore box for `F_{t + e}`. -/
theorem isMooreBox_of_predictorKTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ν : ℕ}
    {t r h j ρ : ℝ} (hh : 0 ≤ h) (hj0 : 0 ≤ j) (hjh : j ≤ h) (hr : 0 < r)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {A : Matrix (Fin n) (Fin n) ℂ}
    {X : Fin n → TaylorModel ν} {x_pred : ℝ → Fin n → ℂ}
    (hX : EnclosesVec X (zeroToInterval h hh) x_pred)
    (hnorm : vecBoxNorm (evalVecBoxTM mInt u hu0 hu1
      (predictorKTM F_circ mInt u hu0 hu1 (zeroToInterval h hh) t r A X)
      (zeroToInterval j hj0)) ≤ ρ) :
    ∀ e : ℝ, (zeroToInterval j hj0).mem e →
      IsMooreBox (F_circ.specializeParam ((t + e : ℝ) : ℂ)).eval
        (fun z ↦ TauCeti.jacobiMatrixAt
          (F_circ.specializeParam ((t + e : ℝ) : ℂ)).toMvPolynomial z)
        ρ (x_pred e) r A := by
  intro e he; rw [IsMooreBox_def]
  refine ⟨hρ0, hρ1, hr, fun u₀ v₀ hu₀ hv₀ ↦ ?_⟩
  have henc := enclosesVec_predictorKTM (t := t) (A := A) F_circ mInt hu0 hu1 hr hX hu₀ hv₀
  have hsub : ∀ s, (zeroToInterval j hj0).mem s → (zeroToInterval h hh).mem s :=
    fun _ hs ↦ RealInterval.mem_of_le (I := zeroToInterval j hj0) (J := zeroToInterval h hh)
      (by simp) (by simpa using hjh) hs
  exact (realInfNorm_le_vecBoxNorm
    (memVecBox_evalVecBoxTM mInt hu0 hu1 henc hsub he)).trans hnorm

/-- Constant-term (`k = 0`) slice of `predictorKTM` equals `algoMBox` for `F_t` when `X` has
constant term `singletonVecBox x`. -/
theorem predictorKTM_zero_eq_algoMBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (t r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ)
    (X : Fin n → TaylorModel ν) (hX0 : ∀ i, X i 0 = ComplexRectInterval.singleton (x i)) :
    (fun i ↦ predictorKTM F_circ mInt u hu0 hu1 I t r A X i 0) =
      algoMBox mInt u hu0 hu1 ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
        ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A := by
  have hcons0 : (fun v ↦ Fin.cons (α := fun _ ↦ TaylorModel ν) (varEtaTM (ν := ν) t) X v 0) =
      Fin.cons (ComplexRectInterval.singleton (t : ℂ)) (singletonVecBox x) := by
    funext v; refine Fin.cases rfl (fun j ↦ ?_) v
    simp only [Fin.cons_succ, singletonVecBox_apply, hX0]
  have hxBall0 : (fun i ↦ vecAddTM mInt u hu0 hu1 X
      (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n))) i 0) =
      centeredUnitVecBox mInt u hu0 hu1 x r := by
    funext i; rw [vecAddTM_apply, addTM_apply, constVecTM_apply, constTM_zero, hX0]; rfl
  have hconsB0 : (fun v ↦ Fin.cons (α := fun _ ↦ TaylorModel ν) (varEtaTM (ν := ν) t)
      (vecAddTM mInt u hu0 hu1 X (constVecTM (boxVecSmulReal mInt u hu0 hu1
        (RealInterval.singleton r) (unitVecBox n)))) v 0) =
      Fin.cons (ComplexRectInterval.singleton (t : ℂ))
        (centeredUnitVecBox mInt u hu0 hu1 x r) := by
    funext v; refine Fin.cases rfl (fun j ↦ ?_) v; simp only [Fin.cons_succ, ← hxBall0]
  funext i; rw [algoMBox_def]
  dsimp only [predictorKTM]
  simp only [vecAddTM_apply, vecNegTM_apply, vecSmulRealTM_apply, matMulVecTM_apply, matMulTM_apply,
    matSubTM_apply, constVecTM_apply, constMatTM_apply]
  rw [addTM_apply, AdaptiveIntervalModel.boxVecAdd_apply, AdaptiveIntervalModel.boxVecNeg_apply,
    negTM_apply, smulRealTM_apply, boxVecSmulReal_apply, AdaptiveIntervalModel.boxMatMulVec_apply,
    AdaptiveIntervalModel.boxMatMulVec_apply, sumTM_zero, sumTM_zero]
  congr 1
  · congr 2; refine congrArg (mInt.boxCSum u hu0 hu1 n) (funext fun j ↦ ?_)
    rw [mulTM_zero, constTM_zero, ArithCircuit.evalTM_zero, hcons0,
      ← ArithCircuit.evalBox_specializeParam]
  · refine congrArg (mInt.boxCSum u hu0 hu1 n) (funext fun j ↦ ?_)
    rw [mulTM_zero, constTM_zero, subTM_apply, constTM_zero, boxMatSub_apply,
      AdaptiveIntervalModel.boxMatMul_apply, sumTM_zero]
    congr 2; refine congrArg (mInt.boxCSum u hu0 hu1 n) (funext fun k ↦ ?_)
    rw [mulTM_zero, constTM_zero, ArithCircuit.evalParamJacTM_apply, ArithCircuit.evalTM_zero,
      hconsB0, ← ArithCircuit.evalParamJacBox_apply, ← ArithCircuit.evalJacBox_specializeParam]


/-- Quantitative `O(h + u)` Hausdorff distance convergence of `evalVecBoxTM (predictorKTM ...) J`
to `algoMBox` for `F_t`, uniform over bounded `(t, x, coeffs, r, r⁻¹, A)` and `J.abs.hi ≤ H₀`. -/
theorem vecBoxDist_evalVecBoxTM_predictorKTM_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (ν : ℕ) (T₀ R_X R_r R_inv R_A H₀ : ℝ)
    (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval} {t r : ℝ}
      {A : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} {X : Fin n → TaylorModel ν},
      I.abs.hi ≤ H₀ → J.abs.hi ≤ H₀ → |t| ≤ T₀ → 0 < r → r ≤ R_r → r⁻¹ ≤ R_inv →
      (∀ i j, |(A i j).re| ≤ R_A ∧ |(A i j).im| ≤ R_A) →
      (∀ i, X i 0 = ComplexRectInterval.singleton (x i)) →
      (∀ i k, complexBoxNorm (X i k) ≤ R_X) →
        vecBoxDist (evalVecBoxTM mInt u hu0 hu1
            (predictorKTM F_circ mInt u hu0 hu1 I t r A X) J)
          (algoMBox mInt u hu0 hu1 ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
            ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A) ≤
          L * (J.abs.hi + u) := by
  set M_in := max 1 (max T₀ (3 * max (max 1 R_X) (R_r + max 1 R_r)))
  have hMin1 : 1 ≤ M_in := le_max_left _ _
  obtain ⟨Bf, hBf1, hBf⟩ := F_circ.evalTM_coeff_bound mInt ν hMin1 hH₀
  have hBjac_ex : ∀ j : Fin n, ∃ Bj ≥ 1, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
      {I : RealInterval} {Y : Fin (n + 1) → TaylorModel ν}, I.abs.hi ≤ H₀ →
      (∀ v k, complexBoxNorm (Y v k) ≤ M_in) →
      ∀ i k, complexBoxNorm (F_circ.evalParamJacTM mInt u hu0 hu1 I Y i j k) ≤ Bj := fun j ↦
    (F_circ.partialCircuit (Fin.succ j)).evalTM_coeff_bound mInt ν hMin1 hH₀
  choose Bjs hBjs1 hBjs using hBjac_ex
  set Bdf := max 1 (∑ j : Fin n, Bjs j); have hBdf1 : 1 ≤ Bdf := le_max_left _ _
  set MA := max 1 R_A; have hMA1 : 1 ≤ MA := le_max_left _ _
  obtain ⟨Bafm, hBafm1, hBafm⟩ := tm_norm_mulTM mInt hH₀ ν hMA1 hBf1
  obtain ⟨Baf, hBaf1, hBaf⟩ := tm_norm_sumTM mInt (ν := ν) n hBafm1
  set Be := max 1 (2 * R_inv * Baf + max 1 (2 * R_inv * Baf))
  have hBe1 : 1 ≤ Be := le_max_left _ _
  obtain ⟨Badm, hBadm1, hBadm⟩ := tm_norm_mulTM mInt hH₀ ν hMA1 hBdf1
  obtain ⟨Bad, hBad1, hBad⟩ := tm_norm_sumTM mInt (ν := ν) n hBadm1
  set Bdel := 3 * Bad; have hBdel1 : 1 ≤ Bdel := by linarith
  obtain ⟨Bdbm, hBdbm1, hBdbm⟩ := tm_norm_mulTM mInt hH₀ ν hBdel1 le_rfl
  obtain ⟨Bdb, hBdb1, hBdb⟩ := tm_norm_sumTM mInt (ν := ν) n hBdbm1
  set BK := 3 * max Be Bdb
  have hBK1 : 1 ≤ BK := by have : 1 ≤ max Be Bdb := hBe1.trans (le_max_left _ _); linarith
  obtain ⟨L, hL0, hL⟩ := complexBoxDist_evalBoxTM_zero_le mInt (ν := ν) hBK1 hH₀
  refine ⟨L, hL0, fun {u} hu0 hu1 {I J t r A x X} hI hJ ht hr0 hrR hrinv hA hX0 hX ↦ ?_⟩
  have hJ0 : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
  have htTM : ∀ k : Fin (ν + 2), complexBoxNorm (varEtaTM (ν := ν) t k) ≤ M_in := fun k ↦ by
    rw [varEtaTM_apply]; split_ifs
    · rw [complexBoxNorm_singleton, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
        max_eq_left (abs_nonneg t)]
      exact ht.trans ((le_max_left T₀ _).trans (le_max_right 1 _))
    · rw [complexBoxNorm_singleton]; simpa using hMin1
    · rw [complexBoxNorm_singleton, Complex.zero_re, Complex.zero_im, abs_zero, max_self]
      linarith
  have hXM : ∀ i k, complexBoxNorm (X i k) ≤ M_in := fun i k ↦ by
    have h2 : max 1 R_X ≤ max (max 1 R_X) (R_r + max 1 R_r) := le_max_left _ _
    have h3 : max (max 1 R_X) (R_r + max 1 R_r) ≤ 3 * max (max 1 R_X) (R_r + max 1 R_r) := by
      have : 1 ≤ max (max 1 R_X) (R_r + max 1 R_r) := (le_max_left _ _).trans h2; linarith
    exact (hX i k).trans ((le_max_right 1 R_X).trans (h2.trans (h3.trans
      ((le_max_right T₀ _).trans (le_max_right 1 _)))))
  have hunitN : ∀ i, complexBoxNorm (unitVecBox n i) ≤ 1 := fun i ↦ by
    rw [show unitVecBox n i = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ from rfl,
      complexBoxNorm_def]
    simp
  have hruN : ∀ i, complexBoxNorm
      (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n) i) ≤
      R_r + max 1 R_r := fun i ↦ by
    have hr_abs : (RealInterval.singleton r).abs.hi ≤ R_r := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_pos hr0]; exact hrR
    have hs := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1 (hr0.le.trans hrR) zero_le_one hr_abs
      (hunitN i)
    have hu_le : max 1 (R_r * 1) * u ≤ max 1 R_r := by
      rw [mul_one]; exact mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
    rw [boxVecSmulReal_apply]; linarith
  have hxBallM : ∀ i k, complexBoxNorm (vecAddTM mInt u hu0 hu1 X (constVecTM
      (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n))) i k) ≤
      M_in := fun i k ↦ by
    set Q := max (max 1 R_X) (R_r + max 1 R_r)
    have hQ1 : 1 ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
    have hconst := complexBoxNorm_constTM_le (ν := ν) (by linarith)
      ((hruN i).trans (le_max_right _ _)) k
    exact (complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hQ1
      ((hX i k).trans ((le_max_right 1 R_X).trans (le_max_left _ _))) hconst).trans
      ((le_max_right T₀ _).trans (le_max_right 1 _))
  have hAM : ∀ i j k, complexBoxNorm (constMatTM (ν := ν) (singletonMatBox A) i j k) ≤ MA :=
    fun i j k ↦ complexBoxNorm_constTM_le (by linarith) (by
      rw [singletonMatBox_apply, complexBoxNorm_singleton]
      exact (max_le (hA i j).1 (hA i j).2).trans (le_max_right _ _)) k
  have hinv_abs : (mInt.boxInvPos u hu0 hu1 r).abs.hi ≤ 2 * R_inv := by
    have hpt : ∀ z, (mInt.boxInvPos u hu0 hu1 r).mem z → |z| ≤ 2 * R_inv := fun z hz ↦ by
      have h1 := abs_sub_abs_le_abs_sub z r⁻¹
      have h2 := mInt.boxInvPos_bound hu0 hu1 hr0 z hz
      rw [abs_of_pos (inv_pos.mpr hr0)] at h1
      have h3 : r⁻¹ * u ≤ r⁻¹ := mul_le_of_le_one_right (inv_pos.mpr hr0).le hu1.le; linarith
    rw [RealInterval.abs_hi_eq_max_abs]
    exact max_le (hpt _ (mInt.boxInvPos u hu0 hu1 r).mem_lo)
      (hpt _ (mInt.boxInvPos u hu0 hu1 r).mem_hi)
  have hK_bound : ∀ i k,
      complexBoxNorm (predictorKTM F_circ mInt u hu0 hu1 I t r A X i k) ≤ BK := by
    intro i k
    have hcons_norm : ∀ (Y : Fin n → TaylorModel ν), (∀ j m, complexBoxNorm (Y j m) ≤ M_in) →
        ∀ v m, complexBoxNorm
          (Fin.cons (α := fun _ ↦ TaylorModel ν) (varEtaTM (ν := ν) t) Y v m) ≤ M_in :=
      fun Y hY v m ↦ Fin.cases (motive := fun w ↦
          complexBoxNorm (Fin.cons (α := fun _ ↦ TaylorModel ν) (varEtaTM t) Y w m) ≤ M_in)
        (htTM m) (fun j ↦ hY j m) v
    have hf_b := hBf hu0 hu1 hI (hcons_norm X hXM)
    have hAf_b : ∀ j m, complexBoxNorm (matMulVecTM mInt u hu0 hu1 I
        (constMatTM (singletonMatBox A))
        (F_circ.evalTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t) X)) j m) ≤ Baf := fun j m ↦
      hBaf hu0 hu1 (fun l ↦ hBafm hu0 hu1 hI (hAM j l) (hf_b l)) m
    have he_b : complexBoxNorm (vecNegTM (vecSmulRealTM mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (matMulVecTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A))
          (F_circ.evalTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t) X)))) i k) ≤ Be := by
      rw [vecNegTM_apply, negTM_apply, vecSmulRealTM_apply, smulRealTM_apply]
      rw [show ∀ Z : ComplexRectInterval, complexBoxNorm Z.neg = complexBoxNorm Z from fun Z ↦ by
        simp only [complexBoxNorm_def, ComplexRectInterval.neg_re, ComplexRectInterval.neg_im,
          RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
          max_comm]]
      have hs := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1
        (mul_nonneg zero_le_two ((inv_pos.mpr hr0).le.trans hrinv)) (by linarith) hinv_abs
        (hAf_b i k)
      have hpu : max 1 (2 * R_inv * Baf) * u ≤ max 1 (2 * R_inv * Baf) :=
        mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
      exact hs.trans ((by linarith : 2 * R_inv * Baf + max 1 (2 * R_inv * Baf) * u ≤ _).trans
        (le_max_right _ _))
    have hdf_b : ∀ l j m, complexBoxNorm (F_circ.evalParamJacTM mInt u hu0 hu1 I
        (Fin.cons (varEtaTM t) (vecAddTM mInt u hu0 hu1 X
          (constVecTM (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r)
            (unitVecBox n))))) l j m) ≤ Bdf := fun l j m ↦
      (hBjs j hu0 hu1 hI (hcons_norm _ hxBallM) l m).trans
        ((Finset.single_le_sum (f := Bjs) (fun _ _ ↦ le_trans zero_le_one (hBjs1 _))
          (Finset.mem_univ j)).trans (le_max_right _ _))
    have hdel_b : ∀ l j m, complexBoxNorm (matSubTM mInt u hu0 hu1 (constMatTM (idMatBox n))
        (matMulTM mInt u hu0 hu1 I (constMatTM (singletonMatBox A))
          (F_circ.evalParamJacTM mInt u hu0 hu1 I (Fin.cons (varEtaTM t)
            (vecAddTM mInt u hu0 hu1 X (constVecTM (boxVecSmulReal mInt u hu0 hu1
              (RealInterval.singleton r) (unitVecBox n))))))) l j m) ≤ Bdel := fun l j m ↦
      complexBoxNorm_boxCSub_bound mInt hu0 hu1 hBad1
        (complexBoxNorm_constTM_le (by linarith) (by
          rw [idMatBox_apply, complexBoxNorm_singleton]
          by_cases hlj : l = j
          · subst hlj; simp; linarith
          · rw [Matrix.one_apply_ne hlj]; simp; linarith) m)
        (hBad hu0 hu1 (fun p ↦ hBadm hu0 hu1 hI (hAM l p) (fun q ↦ hdf_b p j q)) m)
    have hdb_b : complexBoxNorm (matMulVecTM mInt u hu0 hu1 I _ (constVecTM (unitVecBox n)) i k) ≤
        Bdb := hBdb hu0 hu1 (fun j ↦ hBdbm hu0 hu1 hI (hdel_b i j)
          (fun m ↦ complexBoxNorm_constTM_le zero_le_one (hunitN j) m)) k
    exact complexBoxNorm_boxCAdd_bound mInt hu0 hu1 (hBe1.trans (le_max_left _ _))
      (he_b.trans (le_max_left _ _)) (hdb_b.trans (le_max_right _ _))
  rw [vecBoxDist_le_iff (mul_nonneg hL0 (by linarith))]; intro i
  have hi := hL hu0 hu1 (hK_bound i) hJ
  rw [congrFun (predictorKTM_zero_eq_algoMBox F_circ mInt u hu0 hu1 I t r A x X hX0) i] at hi
  exact ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩

/-- Triangle-inequality norm corollary of `vecBoxDist_evalVecBoxTM_predictorKTM_le` ready for
`thm_track_fast` in `Predictors.lean`. -/
theorem vecBoxNorm_evalVecBoxTM_predictorKTM_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (ν : ℕ) (T₀ R_X R_r R_inv R_A H₀ : ℝ)
    (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval} {t r : ℝ}
      {A : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} {X : Fin n → TaylorModel ν},
      I.abs.hi ≤ H₀ → J.abs.hi ≤ H₀ → |t| ≤ T₀ → 0 < r → r ≤ R_r → r⁻¹ ≤ R_inv →
      (∀ i j, |(A i j).re| ≤ R_A ∧ |(A i j).im| ≤ R_A) →
      (∀ i, X i 0 = ComplexRectInterval.singleton (x i)) →
      (∀ i k, complexBoxNorm (X i k) ≤ R_X) →
        vecBoxNorm (evalVecBoxTM mInt u hu0 hu1
            (predictorKTM F_circ mInt u hu0 hu1 I t r A X) J) ≤
          vecBoxNorm (algoMBox mInt u hu0 hu1
            ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
            ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A) +
          L * (J.abs.hi + u) := by
  obtain ⟨L, hL0, hL⟩ :=
    vecBoxDist_evalVecBoxTM_predictorKTM_le F_circ mInt ν T₀ R_X R_r R_inv R_A H₀ hH₀
  refine ⟨L, hL0, fun {u} hu0 hu1 {I J t r A x X} hI hJ ht hr0 hrR hrinv hA hX0 hX ↦ ?_⟩
  have hdist := hL hu0 hu1 hI hJ ht hr0 hrR hrinv hA hX0 hX
  set B₂ := algoMBox mInt u hu0 hu1 ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
    ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A
  have hJ0 : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
  have hle : ∀ (P Q : RealInterval), P.abs.hi ≤ Q.abs.hi + realIntervalDist P Q := fun P Q ↦ by
    have hlo : |P.lo - Q.lo| ≤ realIntervalDist P Q := le_max_left _ _
    have hhi : |P.hi - Q.hi| ≤ realIntervalDist P Q := le_max_right _ _
    have hqlo : |Q.lo| ≤ Q.abs.hi := RealInterval.abs_le_of_mem Q.mem_lo
    have hqhi : |Q.hi| ≤ Q.abs.hi := RealInterval.abs_le_of_mem Q.mem_hi
    rw [RealInterval.abs_hi_eq_max_abs]
    exact max_le (by linarith [abs_sub_abs_le_abs_sub P.lo Q.lo])
      (by linarith [abs_sub_abs_le_abs_sub P.hi Q.hi])
  rw [vecBoxNorm_le_iff (add_nonneg (vecBoxNorm_nonneg B₂) (mul_nonneg hL0 (by linarith)))]
  intro i
  have hd_i := (vecBoxDist_le_iff (mul_nonneg hL0 (by linarith))).mp hdist i
  have hn_i := (vecBoxNorm_le_iff (vecBoxNorm_nonneg B₂)).mp le_rfl i
  exact ⟨(hle _ _).trans (add_le_add hn_i.1 hd_i.1), (hle _ _).trans (add_le_add hn_i.2 hd_i.2)⟩

end PredictorMooreBox

end

end Papers.arxiv_2401_17973

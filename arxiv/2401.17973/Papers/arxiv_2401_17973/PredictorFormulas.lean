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

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2401_17973.ErratumTrackClamping
public import Papers.arxiv_2401_17973.PathTrackingBridge
public import Papers.arxiv_2401_17973.TaylorModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Predictor Velocity, Hermite Interpolation, and Step-Length Necessity

Formalizes Sections 6.1 and 6.3 (`path-continuation.tex:1101-1288`) of *Validated numerics for
algebraic path tracking* (`arXiv:2401.17973v1`):

1. **Tangent velocity vector (`tangentVel`)**: interval-computed predictor speed vector
   $v = \mathrm{mid}(-A \cdot \square \dot{F}_t(x))$, representability (`rep_tangentVel`), and
   precision-independent uniform norm bound (`tangentVel_norm_bound`).
2. **Stationary parametric shift (`hasDerivAt_paramShift`, `stationaryShift_deriv_zero`)**:
   first-order derivative identity for $F_{t+\eta}(x + \eta v)$ and counterexample
   `erratum_sec61_line1123` to the sign in `G_η(x) = F_{t+η}(x - η v)`
   (`path-continuation.tex:1123`).
3. **Hermite cubic predictor (`hermitePredictorPoly`, `hermitePredictorCoeffs`)**: corrected cubic
   Hermite interpolant, Taylor-model coefficient representation, interpolation and uniqueness
   (`hermitePredictor_unique`), and counterexample `erratum_sec63_line1274` to the `2 w - 3 Δx`
   quadratic coefficient (`path-continuation.tex:1274`).
4. **Theoretical step-length necessity (`mooreBox_step_necessity`,
   `predictorKTM_step_necessity`)**: necessity of `realInfMatNorm (1 - A * dF_{t'}(x')) ≤ ρ`
   (`path-continuation.tex:1282-1286`).

## Main declarations

- `Papers.arxiv_2401_17973.tangentVel`, `Papers.arxiv_2401_17973.rep_tangentVel`,
  `Papers.arxiv_2401_17973.tangentVel_norm_bound`
- `Papers.arxiv_2401_17973.hasDerivAt_paramShift`,
  `Papers.arxiv_2401_17973.stationaryShift_deriv_zero`,
  `Papers.arxiv_2401_17973.hasDerivAt_paramShift_neg`,
  `Papers.arxiv_2401_17973.erratum_sec61_line1123`
- `Papers.arxiv_2401_17973.hermitePredictorPoly`,
  `Papers.arxiv_2401_17973.hermitePredictorCoeffs`,
  `Papers.arxiv_2401_17973.evalPolyPredictor_hermite`,
  `Papers.arxiv_2401_17973.hermitePredictor_unique`,
  `Papers.arxiv_2401_17973.erratum_sec63_line1274`
- `Papers.arxiv_2401_17973.mooreBox_step_necessity`,
  `Papers.arxiv_2401_17973.predictorKTM_step_necessity`

## Source correspondence

- Section 6.1 (`path-continuation.tex:1115, 1120-1124`): `tangentVel`,
  `hasDerivAt_paramShift`, `stationaryShift_deriv_zero`, `erratum_sec61_line1123`.
- Algorithm 4 (`\label{algo:track:fast}`, `path-continuation.tex:1231`): `tangentVel`.
- Section 6.3 (`path-continuation.tex:1270-1286`): `hermitePredictorPoly`,
  `hermitePredictor_unique`, `erratum_sec63_line1274`, `mooreBox_step_necessity`,
  `predictorKTM_step_necessity`.

## Formalization Notes

- **Section 6.1, line 1123 (`arXiv:2401.17973v1`)**: `G_η(x) = F_{t+η}(x - η v)` has derivative
  `2 Ḟ_t(x) ≠ 0` when `v = -dF_t(x)⁻¹ Ḟ_t(x) ≠ 0`; the stationary shift is `F_{t+η}(x + η v)`
  (`erratum_sec61_line1123`).
- **Section 6.3, line 1274 (`arXiv:2401.17973v1`)**: the quadratic coefficient
  `(2 w - 3 Δx) / h_prev` (with `w = v + v_prev`) evaluates to `2 v + 2 v_prev - 3 Δx` instead
  of `2 v + v_prev - 3 Δx` (`erratum_sec63_line1274`).
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 1: Tangent velocity `tangentVel`, representability, and uniform bound -/

section TangentVelocity

/-- Interval-computed tangent velocity vector `v = mid(-A · □Ḟ_t(x))` (`Section 6.1`,
`path-continuation.tex:1115`, and `Algorithm 4`, `path-continuation.tex:1231`). -/
def tangentVel {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (x : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  mInt.boxVecMid u hu0 hu1 (AdaptiveIntervalModel.boxVecNeg
    (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
      ((F_circ.partialCircuit 0).evalBox mInt u hu0 hu1
        (singletonVecBox (Fin.cons (t : ℂ) x)))))

/-- Definitional expansion of `tangentVel`. -/
theorem tangentVel_def {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (x : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    tangentVel F_circ mInt u hu0 hu1 t x A =
      mInt.boxVecMid u hu0 hu1 (AdaptiveIntervalModel.boxVecNeg
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          ((F_circ.partialCircuit 0).evalBox mInt u hu0 hu1
            (singletonVecBox (Fin.cons (t : ℂ) x))))) := by
  rfl

/-- Representability preservation for `tangentVel`. -/
theorem rep_tangentVel {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hF : F_circ.HasRepConsts F) {t : ℝ} {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ht : t ∈ F) (hx : IsRepComplexVecPt F x) (hA : IsRepComplexMatPt F A) :
    IsRepComplexVecPt F (tangentVel F_circ mInt u hu0 hu1 t x A) := by
  have hcons : IsRepComplexVecPt F (Fin.cons (t : ℂ) x) :=
    Fin.cases ⟨by simpa using ht, by simpa using mInt.zero_mem⟩ hx
  have hdot := (F_circ.partialCircuit 0).rep_evalBox mInt hu0 hu1
    (ArithCircuit.hasRepConsts_partialCircuit hF mInt.zero_mem mInt.one_mem 0)
    (rep_singletonVecBox hcons)
  have hmul := mInt.rep_boxMatMulVec hu0 hu1 (rep_singletonMatBox hA) hdot
  exact mInt.rep_boxVecMid hu0 hu1 (mInt.rep_boxVecNeg hmul)

/-- Uniform norm bound on `tangentVel F_circ mInt u hu0 hu1 t x A` over bounded `(t, x, A)`,
independent of the working roundoff `u ∈ (0, 1)`. -/
theorem tangentVel_norm_bound {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (T₀ R_x R_A : ℝ) (hT₀ : 0 ≤ T₀) (hRx : 0 ≤ R_x)
    (hRA : 0 ≤ R_A) :
    ∃ M_v ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {t : ℝ} {x : Fin n → ℂ}
      {A : Matrix (Fin n) (Fin n) ℂ},
      |t| ≤ T₀ → realInfNorm x ≤ R_x → realInfMatNorm A ≤ R_A →
        realInfNorm (tangentVel F_circ mInt u hu0 hu1 t x A) ≤ M_v := by
  set M₀ := 1 + (T₀ + R_x)
  have hM₀ : 1 ≤ M₀ := by linarith
  obtain ⟨B, hB1, hB⟩ :=
    (F_circ.partialCircuit 0).evalTM_coeff_bound mInt 0 hM₀ le_rfl
  obtain ⟨M_mv, _, hMmv, _, hmv⟩ :=
    boxMatMulVec_singleton_bounds mInt (n := n) hRA (by linarith : 0 ≤ B)
  refine ⟨M_mv, hMmv, fun {u} hu0 hu1 {t x A} ht hx hA ↦ ?_⟩
  let X_box : Fin (n + 1) → ComplexRectInterval := singletonVecBox (Fin.cons (t : ℂ) x)
  let X_tm : Fin (n + 1) → TaylorModel 0 := fun v ↦ constTM (X_box v)
  have hX_norm : ∀ v k, complexBoxNorm (X_tm v k) ≤ M₀ := fun v k ↦ by
    refine complexBoxNorm_constTM_le (by linarith) ?_ k
    refine Fin.cases ?_ (fun i ↦ ?_) v
    · simp only [X_box, Fin.cons_zero, singletonVecBox_apply, complexBoxNorm_singleton,
        Complex.ofReal_re, Complex.ofReal_im, abs_zero, max_eq_left (abs_nonneg t)]
      linarith
    · simp only [X_box, Fin.cons_succ, singletonVecBox_apply, complexBoxNorm_singleton]
      exact (max_le (abs_re_le_realInfNorm x i) (abs_im_le_realInfNorm x i)).trans
        (by linarith)
  have hI0 : (RealInterval.singleton 0).abs.hi ≤ 0 := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi]
    simp
  have hdot_le : vecBoxNorm ((F_circ.partialCircuit 0).evalBox mInt u hu0 hu1 X_box) ≤ B := by
    rw [vecBoxNorm_le_iff (by linarith)]
    intro i
    have hi := hB hu0 hu1 hI0 hX_norm i 0
    rw [ArithCircuit.evalTM_zero] at hi
    have hX0 : (fun v ↦ X_tm v 0) = X_box := funext fun v ↦ constTM_zero (X_box v)
    rw [hX0, complexBoxNorm_def] at hi
    exact ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩
  have hmul_le := (hmv hu0 hu1 hA hdot_le).1
  rw [← vecBoxNorm_boxVecNeg] at hmul_le
  rw [tangentVel_def]
  exact (realInfNorm_le_vecBoxNorm (mInt.memVecBox_boxVecMid hu0 hu1 _)).trans hmul_le

end TangentVelocity

/-! ### Part 2: First-order stationary shift and Section 6.1 sign erratum -/

section StationaryShift

/-- First-order directional derivative of `η ↦ polyMap p (t + η) (x + η • v)` at `η = 0`
(`Section 6.1`, `path-continuation.tex:1120-1124`). -/
theorem hasDerivAt_paramShift {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (t : ℝ) (x v : Fin n → ℂ) :
    HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x + (η : ℂ) • v))
      (polyDot p t x + polyJac p t x *ᵥ v) 0 := by
  have hfun : (fun η : ℝ ↦ polyMap p (t + η) (x + (η : ℂ) • v)) =
      (fun u : ℝ × (Fin n → ℂ) ↦ polyMap p u.1 u.2) ∘
        (fun η : ℝ ↦ (t + η, x + η • v)) := by
    ext η; simp
  rw [hfun]
  have h1 : HasDerivAt (fun η : ℝ ↦ t + η) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have h2 : HasDerivAt (fun η : ℝ ↦ x + η • v) v 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v).const_add x
  have h12 : HasDerivAt (fun η : ℝ ↦ (t + η, x + η • v)) (1, v) 0 :=
    HasDerivAt.prodMk h1 h2
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasStrictFDerivAt_polyMap p t x).hasFDerivAt h12 (by simp)
  simpa [polyMapDeriv_apply] using hcomp

/-- When `polyJac p t x` is invertible and `v = -(polyJac p t x)⁻¹ *ᵥ polyDot p t x`, the
shifted system `η ↦ polyMap p (t + η) (x + η • v)` is stationary at `η = 0`. -/
theorem stationaryShift_deriv_zero {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    {t : ℝ} {x v : Fin n → ℂ} (hdet : IsUnit (polyJac p t x).det)
    (hv : v = -(polyJac p t x)⁻¹ *ᵥ polyDot p t x) :
    HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x + (η : ℂ) • v)) 0 0 := by
  have h := hasDerivAt_paramShift p t x v
  have hzero : polyDot p t x + polyJac p t x *ᵥ v = 0 := by
    rw [hv, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_neg_cancel]
  rwa [hzero] at h

/-- First-order derivative of the negatively shifted system
`η ↦ polyMap p (t + η) (x - η • v)` at `η = 0`. -/
theorem hasDerivAt_paramShift_neg {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (t : ℝ) (x v : Fin n → ℂ) :
    HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x - (η : ℂ) • v))
      (polyDot p t x - polyJac p t x *ᵥ v) 0 := by
  have hfun : (fun η : ℝ ↦ polyMap p (t + η) (x - (η : ℂ) • v)) =
      (fun η : ℝ ↦ polyMap p (t + η) (x + (η : ℂ) • (-v))) := by
    ext η i; simp [sub_eq_add_neg]
  rw [hfun]
  simpa [Matrix.mulVec_neg, sub_eq_add_neg] using hasDerivAt_paramShift p t x (-v)

private lemma mem_tmEval_at_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {J : RealInterval} (hJ0 : J.mem 0)
    {P : Fin 4 → ComplexRectInterval} {z : ℂ} (hz : (P 0).mem z) :
    (tmEval mInt u hu0 hu1 J P).mem z := by
  have hsmul0 : ∀ Z : ComplexRectInterval,
      (mInt.boxSmulRealInterval u hu0 hu1 J Z).mem 0 := fun Z ↦ by
    obtain ⟨w, hw⟩ := Z.nonempty
    simpa only [Complex.ofReal_zero, zero_mul] using
      mInt.mem_boxSmulRealInterval hu0 hu1 hJ0 hw
  have heq : tmEval mInt u hu0 hu1 J P = mInt.boxCAdd u hu0 hu1 (P 0)
      (mInt.boxSmulRealInterval u hu0 hu1 J (mInt.boxCAdd u hu0 hu1 (P 1)
        (mInt.boxSmulRealInterval u hu0 hu1 J (mInt.boxCAdd u hu0 hu1 (P 2)
          (mInt.boxSmulRealInterval u hu0 hu1 J (P 3)))))) := rfl
  rw [heq]
  simpa only [add_zero] using mInt.mem_boxCAdd hu0 hu1 hz (hsmul0 _)

private lemma mem_tmSum_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {f : Fin m → Fin 4 → ComplexRectInterval} {z : Fin m → ℂ},
      (∀ j, (f j 0).mem (z j)) →
      (tmSum mInt u hu0 hu1 m f 0).mem (∑ j : Fin m, z j)
  | 0, _, _, _ => by
      dsimp only [tmSum]
      rw [Fin.foldl_zero]
      exact (ComplexRectInterval.mem_singleton 0 0).mpr rfl
  | m + 1, f, z, hz => by
      dsimp only [tmSum]
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      exact mInt.mem_boxCAdd hu0 hu1
        (mem_tmSum_zero mInt hu0 hu1 m (fun j ↦ hz j.castSucc)) (hz (Fin.last m))

private lemma mem_erratumOrder2KBox_at_zero {n : ℕ} (F : ArithCircuit (n + 1) n) {S : Set ℝ}
    (mInt : AdaptiveIntervalModel S) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (t : ℝ) (x v : Fin n → ℂ) {r : ℝ} (hr : 0 < r) (A : Matrix (Fin n) (Fin n) ℂ)
    {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) {u₀ v₀ : Fin n → ℂ}
    (hu₀ : realInfNorm u₀ ≤ 1) (hv₀ : realInfNorm v₀ ≤ 1) :
    memVecBox (erratumOrder2KBox F mInt u hu0 hu1 t x v r A h hh b hb)
      (-((r⁻¹ : ℂ) • (A *ᵥ polyMap F.toMvPolynomial t x)) +
        (1 - A * polyJac F.toMvPolynomial t (x + (r : ℂ) • u₀)) *ᵥ v₀) := by
  set I : RealInterval := ⟨0, h, hh⟩
  set J : RealInterval := ⟨0, b, hb⟩
  set tTM := tmAffine (ComplexRectInterval.singleton (t : ℂ)) (ComplexRectInterval.singleton 1)
  set xTM : Fin n → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (ComplexRectInterval.singleton (x i)) (ComplexRectInterval.singleton (v i))
  set xbBox := centeredUnitVecBox mInt u hu0 hu1 x r
  set xbTM : Fin n → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (xbBox i) (ComplexRectInterval.singleton (v i))
  have hvalNode : ∀ {Y : Fin (n + 1) → Fin 4 → ComplexRectInterval} {w : Fin (n + 1) → ℂ},
      (∀ s, (Y s 0).mem (w s)) → ∀ (k : ℕ) (hk : k < F.size),
        (erratumEvalTMNodeAux mInt u hu0 hu1 I Y F.nodes k hk 0).mem
          (F.evalNodeRing (RingHom.id ℂ) w ⟨k, hk⟩) := by
    intro Y w hw k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [erratumEvalTMNodeAux_eq, F.evalNodeRing_eq]
      cases F.nodes ⟨k, hk⟩ with
      | input s => exact hw s
      | const c => exact (ComplexRectInterval.mem_singleton c c).mpr rfl
      | add a b =>
        exact mInt.mem_boxCAdd hu0 hu1
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        exact mInt.mem_boxCMul hu0 hu1
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
  have hjacNode : ∀ (j : Fin (n + 1)) {Y : Fin (n + 1) → Fin 4 → ComplexRectInterval}
      {w : Fin (n + 1) → ℂ}, (∀ s, (Y s 0).mem (w s)) → ∀ (k : ℕ) (hk : k < F.size),
        (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j Y F.nodes k hk 0).mem
          (MvPolynomial.eval w (MvPolynomial.pderiv j
            (F.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨k, hk⟩))) := by
    intro j Y w hw k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [erratumEvalJacTMNodeAux_eq, F.evalNodeRing_eq]
      cases hnd : F.nodes ⟨k, hk⟩ with
      | input s =>
        rw [MvPolynomial.pderiv_X]
        by_cases hs : s = j
        · simp only [hs, ↓reduceIte, Pi.single_eq_same, map_one]
          exact (ComplexRectInterval.mem_singleton 1 1).mpr rfl
        · simp only [hs, ↓reduceIte, Pi.single_eq_of_ne hs, map_zero]
          exact (ComplexRectInterval.mem_singleton 0 0).mpr rfl
      | const c =>
        rw [MvPolynomial.pderiv_C, map_zero]
        exact (ComplexRectInterval.mem_singleton 0 0).mpr rfl
      | add a b =>
        rw [map_add, map_add]
        exact mInt.mem_boxCAdd hu0 hu1
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        have hnode_val : ∀ (q : ℕ) (hq : q < F.size),
            F.evalNodeRing (RingHom.id ℂ) w ⟨q, hq⟩ =
              MvPolynomial.eval w (F.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨q, hq⟩) := by
          intro q; induction q using Nat.strong_induction_on with
          | ind q ihq =>
            intro hq
            rw [F.evalNodeRing_eq, F.evalNodeRing_eq]
            cases F.nodes ⟨q, hq⟩ with
            | input _ => simp
            | const _ => simp
            | add c d =>
              rw [map_add]
              exact congrArg₂ (· + ·) (ihq c.1 c.isLt (Nat.lt_trans c.isLt hq))
                (ihq d.1 d.isLt (Nat.lt_trans d.isLt hq))
            | mul c d =>
              rw [map_mul]
              exact congrArg₂ (· * ·) (ihq c.1 c.isLt (Nat.lt_trans c.isLt hq))
                (ihq d.1 d.isLt (Nat.lt_trans d.isLt hq))
        have hmul1 : (tmMul mInt u hu0 hu1 I
            (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j Y F.nodes a.1
              (Nat.lt_trans a.isLt hk))
            (erratumEvalTMNodeAux mInt u hu0 hu1 I Y F.nodes b.1
              (Nat.lt_trans b.isLt hk)) 0).mem
            (MvPolynomial.eval w (MvPolynomial.pderiv j
              (F.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨a.1, Nat.lt_trans a.isLt hk⟩)) *
              MvPolynomial.eval w
                (F.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨b.1, Nat.lt_trans b.isLt hk⟩)) :=
          mInt.mem_boxCMul hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
            (by rw [← hnode_val b.1 (Nat.lt_trans b.isLt hk)]
                exact hvalNode hw b.1 (Nat.lt_trans b.isLt hk))
        have hmul2 : (tmMul mInt u hu0 hu1 I
            (erratumEvalTMNodeAux mInt u hu0 hu1 I Y F.nodes a.1
              (Nat.lt_trans a.isLt hk))
            (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j Y F.nodes b.1
              (Nat.lt_trans b.isLt hk)) 0).mem
            (MvPolynomial.eval w
                (F.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨a.1, Nat.lt_trans a.isLt hk⟩) *
              MvPolynomial.eval w (MvPolynomial.pderiv j
                (F.evalNodeRing MvPolynomial.C MvPolynomial.X
                  ⟨b.1, Nat.lt_trans b.isLt hk⟩))) :=
          mInt.mem_boxCMul hu0 hu1
            (by rw [← hnode_val a.1 (Nat.lt_trans a.isLt hk)]
                exact hvalNode hw a.1 (Nat.lt_trans a.isLt hk))
            (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
        refine (congrArg (ComplexRectInterval.mem _) ?_).mpr
          (mInt.mem_boxCAdd hu0 hu1 hmul1 hmul2)
        ring
  have hcons_x : ∀ s,
      (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xTM s 0).mem
        (Fin.cons (α := fun _ ↦ ℂ) (t : ℂ) x s) :=
    Fin.cases ((ComplexRectInterval.mem_singleton (t : ℂ) (t : ℂ)).mpr rfl)
      (fun i ↦ (ComplexRectInterval.mem_singleton (x i) (x i)).mpr rfl)
  have hcons_b : ∀ s,
      (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xbTM s 0).mem
        (Fin.cons (α := fun _ ↦ ℂ) (t : ℂ) (x + (r : ℂ) • u₀) s) :=
    Fin.cases ((ComplexRectInterval.mem_singleton (t : ℂ) (t : ℂ)).mpr rfl)
      (fun i ↦ memVecBox_centeredUnitVecBox mInt hu0 hu1 hu₀ i)
  intro i
  rw [erratumOrder2KBox_def]
  dsimp only
  refine mem_tmEval_at_zero mInt hu0 hu1 ⟨le_rfl, hb⟩ ?_
  have hval_i : ∀ j, (erratumEvalCircuitTM F mInt u hu0 hu1 I
      (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xTM) j 0).mem
      (polyMap F.toMvPolynomial t x j) := fun j ↦ by
    rw [erratumEvalCircuitTM_apply, polyMap_apply, F.eval_toMvPolynomial, F.eval_apply]
    exact hvalNode hcons_x (F.outputs j).1 (F.outputs j).2
  let aVal_i := tmSum mInt u hu0 hu1 n (fun j ↦ tmMul mInt u hu0 hu1 I
    (tmConst (ComplexRectInterval.singleton (A i j)))
    (erratumEvalCircuitTM F mInt u hu0 hu1 I
      (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xTM) j))
  have haVal : (aVal_i 0).mem ((A *ᵥ polyMap F.toMvPolynomial t x) i) := by
    rw [Matrix.mulVec, dotProduct]
    exact mem_tmSum_zero mInt hu0 hu1 n fun j ↦
      mInt.mem_boxCMul hu0 hu1 ((ComplexRectInterval.mem_singleton (A i j) (A i j)).mpr rfl)
        (hval_i j)
  have hterm1 : (tmNeg (tmSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r) aVal_i) 0).mem
      (-((r⁻¹ : ℂ) • (A *ᵥ polyMap F.toMvPolynomial t x)) i) := by
    have hres : (mInt.boxSmulRealInterval u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (aVal_i 0)).neg.mem (-((r⁻¹ : ℂ) • (A *ᵥ polyMap F.toMvPolynomial t x)) i) := by
      simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv] using
        ComplexRectInterval.mem_neg
          (mInt.mem_boxSmulRealInterval hu0 hu1 (mInt.mem_boxInvPos hu0 hu1 hr) haVal)
    exact hres
  have hjac_kj : ∀ k j, (erratumEvalJacTMNodeAux mInt u hu0 hu1 I (Fin.succ j)
      (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xbTM)
      F.nodes (F.outputs k).1 (F.outputs k).2 0).mem
      (polyJac F.toMvPolynomial t (x + (r : ℂ) • u₀) k j) := fun k j ↦ by
    rw [polyJac_apply, F.toMvPolynomial_apply k]
    exact hjacNode (Fin.succ j) hcons_b (F.outputs k).1 (F.outputs k).2
  let idSubAJac_ij := fun j ↦ tmSub mInt u hu0 hu1 (tmConst (idMatBox n i j))
    (tmSum mInt u hu0 hu1 n (fun k ↦ tmMul mInt u hu0 hu1 I
      (tmConst (ComplexRectInterval.singleton (A i k)))
      (erratumEvalJacTMNodeAux mInt u hu0 hu1 I (Fin.succ j)
        (Fin.cons (α := fun _ ↦ Fin 4 → ComplexRectInterval) tTM xbTM)
        F.nodes (F.outputs k).1 (F.outputs k).2)))
  have hterm2 : (tmSum mInt u hu0 hu1 n (fun j ↦ tmMul mInt u hu0 hu1 I
      (idSubAJac_ij j) (tmConst unitComplexBox)) 0).mem
      (((1 - A * polyJac F.toMvPolynomial t (x + (r : ℂ) • u₀)) *ᵥ v₀) i) := by
    rw [Matrix.mulVec, dotProduct]
    refine mem_tmSum_zero mInt hu0 hu1 n fun j ↦ ?_
    have hij : (idSubAJac_ij j 0).mem
        ((1 - A * polyJac F.toMvPolynomial t (x + (r : ℂ) • u₀)) i j) := by
      rw [Matrix.sub_apply, Matrix.mul_apply]
      have hid : (tmConst (idMatBox n i j) 0).mem ((1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
        memMatBox_idMatBox n i j
      exact mInt.mem_boxCSub hu0 hu1 hid
        (mem_tmSum_zero mInt hu0 hu1 n fun k ↦
          mInt.mem_boxCMul hu0 hu1 ((ComplexRectInterval.mem_singleton (A i k) (A i k)).mpr rfl)
            (hjac_kj k j))
    have hj_mem : (tmConst unitComplexBox 0).mem (v₀ j) :=
      (memVecBox_unitVecBox_iff v₀).mpr hv₀ j
    exact mInt.mem_boxCMul hu0 hu1 hij hj_mem
  exact mInt.mem_boxCAdd hu0 hu1 hterm1 hterm2

private lemma erratum3_at_zero :
    polyMap erratum3Circuit.toMvPolynomial 0 0 = 0 ∧
      polyJac erratum3Circuit.toMvPolynomial 0 0 = 1 ∧
      polyDot erratum3Circuit.toMvPolynomial 0 0 = (fun _ ↦ -8) := by
  have ht := erratum_algo_track_fast_lines1242_1243 (1 / 2) (by norm_num) (by norm_num)
  dsimp only at ht
  rcases ht with ⟨_, _, hv₀, hK₁, -⟩
  have hK₀ : ∀ (u₀ v₀ : Fin 1 → ℂ), realInfNorm u₀ ≤ 1 → realInfNorm v₀ ≤ 1 →
      -((8 : ℂ) • ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        polyMap erratum3Circuit.toMvPolynomial 0 0)) +
      (1 - 1 * polyJac erratum3Circuit.toMvPolynomial 0 (0 + ((1 / 8 : ℝ) : ℂ) • u₀)) *ᵥ v₀ =
        0 := fun u₀ v₀ hu₀ hv₀' ↦ by
    have hmem := mem_erratumOrder2KBox_at_zero erratum3Circuit rationalExactModel
      (u := 1 / 2) (by norm_num) (by norm_num) 0 0 (fun _ ↦ 8) (by norm_num : (0 : ℝ) < 1 / 8) 1
      (by norm_num : (0 : ℝ) ≤ 5 / 4 * (1 / 2)) (by norm_num : (0 : ℝ) ≤ 5 / 4 * (1 / 2))
      hu₀ hv₀'
    have hzero : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
    simp only [hzero] at hv₀ hK₁
    rw [← hv₀] at hmem
    have hnorm := realInfNorm_le_vecBoxNorm hmem
    rw [hK₁] at hnorm
    have h0 := le_antisymm hnorm (realInfNorm_nonneg _)
    rw [realInfNorm_eq_zero] at h0
    have hinv8 : (((1 / 8 : ℝ) : ℂ)⁻¹) = (8 : ℂ) := by norm_num
    rwa [hinv8] at h0
  have hmap0 : polyMap erratum3Circuit.toMvPolynomial 0 0 = 0 := by
    have h := hK₀ 0 0 (by simp) (by simp)
    simp only [Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, neg_eq_zero] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hi
    exact hi
  have hjac0 : polyJac erratum3Circuit.toMvPolynomial 0 0 = 1 := by
    have h := hK₀ 0 (fun _ ↦ 1) (by simp) (by rw [realInfNorm_fin1]; simp)
    rw [hmap0] at h
    simp only [Matrix.mulVec_zero, smul_zero, neg_zero, zero_add, Matrix.one_mul,
      add_zero] at h
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hi := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.one_apply_eq, mul_one, Pi.zero_apply, sub_eq_zero] at hi
    exact hi.symm
  have hdot0 : polyDot erratum3Circuit.toMvPolynomial 0 0 = (fun _ ↦ -8) := by
    set C := erratum3Circuit.partialCircuit 0
    set X₀ : Fin 2 → ComplexRectInterval := singletonVecBox (Fin.cons (0 : ℂ) 0)
    obtain ⟨L, hL0, hlip⟩ := C.evalBox_lipschitz_on_bounded rationalExactModel (R₀ := 0) le_rfl
    set M_X := realInfNorm (C.eval (Fin.cons (0 : ℂ) 0)) + L
    have hMX : 0 ≤ M_X := add_nonneg (realInfNorm_nonneg _) hL0
    obtain ⟨_, C_mv, _, hCmv, hmv⟩ := boxMatMulVec_singleton_bounds rationalExactModel (n := 1)
      zero_le_one hMX
    set K := C_mv * (L + 1)
    have hK_nn : 0 ≤ K := by positivity
    have hbound : ∀ {u : ℝ}, 0 < u → u < 1 →
        realInfNorm ((fun _ : Fin 1 ↦ (8 : ℂ)) + polyDot erratum3Circuit.toMvPolynomial 0 0) ≤
          K * u := fun {u} hu0 hu1 ↦ by
      have hv := (erratum_algo_track_fast_lines1242_1243 u hu0 hu1).2.2.1
      have hX₀_n : vecBoxNorm X₀ ≤ 0 := by
        have hcons0 : Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) (0 : Fin 1 → ℂ) = 0 := by
          ext s; refine Fin.cases rfl (fun _ ↦ rfl) s
        rw [vecBoxNorm_singletonVecBox, hcons0, realInfNorm_zero]
      have hCw : vecBoxWidth (C.evalBox rationalExactModel u hu0 hu1 X₀) ≤ L * u := by
        have h := (hlip hu0 hu1 hX₀_n hX₀_n).1
        rwa [vecBoxWidth_singletonVecBox, zero_add] at h
      have hCn : vecBoxNorm (C.evalBox rationalExactModel u hu0 hu1 X₀) ≤ M_X := by
        have hX0_mem : memVecBox X₀ (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) 0) :=
          (memVecBox_singletonVecBox_iff _ _).mpr rfl
        have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth
          (C.memVecBox_evalBox rationalExactModel hu0 hu1 hX0_mem)
        exact h.trans (add_le_add le_rfl (hCw.trans (mul_le_of_le_one_right hL0 hu1.le)))
      have hA1 : realInfMatNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ 1 := by
        rw [realInfMatNorm_def, complexMatCLM_one]
        exact ContinuousLinearMap.norm_id_le
      have hmv_w := (hmv hu0 hu1 hA1 hCn).2
      set B_u := rationalExactModel.boxMatMulVec u hu0 hu1 (singletonMatBox 1)
        (C.evalBox rationalExactModel u hu0 hu1 X₀)
      have hBw : vecBoxWidth (AdaptiveIntervalModel.boxVecNeg B_u) ≤ K * u := by
        have heq_w : vecBoxWidth (AdaptiveIntervalModel.boxVecNeg B_u) = vecBoxWidth B_u := by
          have hw : ∀ X Y : Fin 1 → ComplexRectInterval,
              (∀ i, (X i).re.wid = (Y i).re.wid ∧ (X i).im.wid = (Y i).im.wid) →
              vecBoxWidth X ≤ vecBoxWidth Y := fun X Y h ↦
            (vecBoxWidth_le_iff (vecBoxWidth_nonneg Y)).mpr fun i ↦ by
              rw [(h i).1, (h i).2]
              exact (vecBoxWidth_le_iff (vecBoxWidth_nonneg Y)).mp le_rfl i
          have hc : ∀ i, (AdaptiveIntervalModel.boxVecNeg B_u i).re.wid = (B_u i).re.wid ∧
              (AdaptiveIntervalModel.boxVecNeg B_u i).im.wid = (B_u i).im.wid := fun i ↦ by
            simp only [AdaptiveIntervalModel.boxVecNeg_apply, ComplexRectInterval.neg_re,
              ComplexRectInterval.neg_im, RealInterval.wid_def, RealInterval.neg_lo,
              RealInterval.neg_hi]
            exact ⟨by ring, by ring⟩
          exact le_antisymm (hw _ _ hc) (hw _ _ fun i ↦ ⟨(hc i).1.symm, (hc i).2.symm⟩)
        rw [heq_w]
        exact (hmv_w.trans (mul_le_mul_of_nonneg_left (add_le_add hCw le_rfl) hCmv)).trans_eq
          (by dsimp [K]; ring)
      have hmem1 : memVecBox (AdaptiveIntervalModel.boxVecNeg B_u) (fun _ ↦ 8) := by
        rw [← hv, erratumTangentVel_def]
        exact rationalExactModel.memVecBox_boxVecMid hu0 hu1 _
      have hmem2 : memVecBox (AdaptiveIntervalModel.boxVecNeg B_u)
          (-(polyDot erratum3Circuit.toMvPolynomial 0 0)) := by
        have hdot_eq : polyDot erratum3Circuit.toMvPolynomial 0 0 =
            C.eval (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) 0) :=
          polyDot_circuit_eq erratum3Circuit 0 0
        have hX0_mem : memVecBox X₀ (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) 0) :=
          (memVecBox_singletonVecBox_iff _ _).mpr rfl
        have hmul := rationalExactModel.memVecBox_boxMatMulVec hu0 hu1
          ((memMatBox_singletonMatBox_iff (1 : Matrix (Fin 1) (Fin 1) ℂ) 1).mpr rfl)
          (C.memVecBox_evalBox rationalExactModel hu0 hu1 hX0_mem)
        rw [Matrix.one_mulVec, ← hdot_eq] at hmul
        exact AdaptiveIntervalModel.memVecBox_boxVecNeg hmul
      simpa [sub_neg_eq_add] using (realInfNorm_sub_le_vecBoxWidth hmem1 hmem2).trans hBw
    set d := realInfNorm ((fun _ : Fin 1 ↦ (8 : ℂ)) + polyDot erratum3Circuit.toMvPolynomial 0 0)
    have hd0 : d = 0 := by
      by_contra hd_ne
      have hd_pos : 0 < d := lt_of_le_of_ne (realInfNorm_nonneg _) (Ne.symm hd_ne)
      set u := min (1 / 2 : ℝ) (d / (2 * (K + 1)))
      have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
      have hu1 : u < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have h1 := hbound hu0 hu1
      have h2 : K * u ≤ K * (d / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
      have h3 : K * (d / (2 * (K + 1))) ≤ d / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    rw [realInfNorm_eq_zero] at hd0
    ext i
    have hi := congrFun hd0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    exact eq_neg_of_add_eq_zero_right hi
  exact ⟨hmap0, hjac0, hdot0⟩

/-- **Erratum 4 (`Section 6.1`, `path-continuation.tex:1123`):**
The compiled paper defines the auxiliary stationary shift as `G_η(x) = F_{t+η}(x - η v)`. On
`erratum3Circuit` ($F_t(z) = z - 8 t$) at `(t, x, r, A) = (0, 0, 1/8, 1)`, `(0, 1/8, 1)` is a
`(1/8)`-Moore box for $F_0$ and `v = -(dF_0(0))⁻¹ Ḟ_0(0) = 8`, yet the compiled shift
`F_{t+η}(x - η v)` has derivative `-16 ≠ 0` at `η = 0`, whereas `F_{t+η}(x + η v)` has
derivative `0`. -/
theorem erratum_sec61_line1123 :
    let p := erratum3Circuit.toMvPolynomial
    let t : ℝ := 0
    let x : Fin 1 → ℂ := 0
    let r : ℝ := 1 / 8
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let v : Fin 1 → ℂ := -(polyJac p t x)⁻¹ *ᵥ polyDot p t x
    IsMooreBox (polyMap p t) (polyJac p t) (1 / 8) x r A ∧
      IsUnit (polyJac p t x).det ∧
      v = (fun _ ↦ 8) ∧
      HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x - (η : ℂ) • v)) (fun _ ↦ -16) 0 ∧
      (fun _ : Fin 1 ↦ (-16 : ℂ)) ≠ 0 ∧
      HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x + (η : ℂ) • v)) 0 0 := by
  intro p t x r A v
  obtain ⟨hmap, hjac, hdot⟩ := erratum3_at_zero
  have hmoore : IsMooreBox (polyMap p t) (polyJac p t) (1 / 8) x r A := by
    have halgo := (erratum_algo_track_fast_lines1242_1243 (1 / 2) (by norm_num) (by norm_num)).2.1
    refine lem_moore_interval rationalExactModel (by norm_num) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) halgo
    · intro X z hz
      rw [polyMap_circuit_eq]
      exact erratum3Circuit.memVecBox_evalBox rationalExactModel (by norm_num) (by norm_num)
        (Fin.cases (ComplexRectInterval.mem_singleton _ _ |>.mpr rfl) hz)
    · intro X z hz i j
      rw [Matrix.of_apply, polyJac_apply, ← erratum3Circuit.eval_partialCircuit]
      exact (erratum3Circuit.partialCircuit (Fin.succ j)).memVecBox_evalBox rationalExactModel
        (by norm_num) (by norm_num)
        (Fin.cases (ComplexRectInterval.mem_singleton _ _ |>.mpr rfl) hz) i
  have hdet : IsUnit (polyJac p t x).det := by
    change IsUnit (polyJac p 0 0).det
    rw [hjac, Matrix.det_one]
    exact isUnit_one
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hv : v = (fun _ ↦ 8) := by
    change -(polyJac p 0 0)⁻¹ *ᵥ polyDot p 0 0 = _
    rw [hjac, hinv1, Matrix.neg_mulVec, Matrix.one_mulVec, hdot]
    ext i; norm_num
  have hneg : HasDerivAt (fun η : ℝ ↦ polyMap p (t + η) (x - (η : ℂ) • v)) (fun _ ↦ -16) 0 := by
    have h := hasDerivAt_paramShift_neg p t x v
    have hval : polyDot p t x - polyJac p t x *ᵥ v = (fun _ ↦ -16) := by
      change polyDot p 0 0 - polyJac p 0 0 *ᵥ v = _
      rw [hdot, hjac, Matrix.one_mulVec, hv]
      ext i; norm_num
    rwa [hval] at h
  have hne : (fun _ : Fin 1 ↦ (-16 : ℂ)) ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    norm_num at h0'
  exact ⟨hmoore, hdet, hv, hneg, hne, stationaryShift_deriv_zero p hdet rfl⟩

end StationaryShift

/-! ### Part 3: Hermite cubic predictor, uniqueness, and Section 6.3 erratum -/

section HermitePredictor

/-- Repaired Hermite cubic predictor polynomial vector (`Section 6.3`,
`path-continuation.tex:1272-1277`):
`x + v η + (2 v + v_prev - 3 Δx) η² / h_prev + (v + v_prev - 2 Δx) η³ / h_prev²`,
where `Δx = (x - x_prev) / h_prev`. -/
def hermitePredictorPoly {n : ℕ} (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ) :
    Fin n → Polynomial ℂ := fun i ↦
  let dx := (x i - x_prev i) / h_prev
  let c2 := (2 * v i + v_prev i - 3 * dx) / h_prev
  let c3 := (v i + v_prev i - 2 * dx) / (h_prev ^ 2)
  Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X +
    Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3

/-- Coordinatewise evaluation of `hermitePredictorPoly`. -/
theorem hermitePredictorPoly_apply {n : ℕ} (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ)
    (i : Fin n) :
    hermitePredictorPoly h_prev x_prev v_prev x v i =
      let dx := (x i - x_prev i) / h_prev
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X +
        Polynomial.C ((2 * v i + v_prev i - 3 * dx) / h_prev) * Polynomial.X ^ 2 +
        Polynomial.C ((v i + v_prev i - 2 * dx) / (h_prev ^ 2)) * Polynomial.X ^ 3 := by
  rfl

/-- Taylor-model coefficient array for the repaired Hermite cubic predictor (`Section 6.3`). -/
def hermitePredictorCoeffs {n : ℕ} (ν : ℕ) (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ) :
    Fin n → Fin (ν + 2) → ℂ := fun i k ↦
  let dx := (x i - x_prev i) / h_prev
  if k.1 = 0 then x i
  else if k.1 = 1 then v i
  else if k.1 = 2 then (2 * v i + v_prev i - 3 * dx) / h_prev
  else if k.1 = 3 then (v i + v_prev i - 2 * dx) / (h_prev ^ 2)
  else 0

/-- Coefficient evaluation of `hermitePredictorCoeffs`. -/
@[simp] theorem hermitePredictorCoeffs_apply {n : ℕ} (ν : ℕ) (h_prev : ℂ)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) (k : Fin (ν + 2)) :
    hermitePredictorCoeffs ν h_prev x_prev v_prev x v i k =
      let dx := (x i - x_prev i) / h_prev
      if k.1 = 0 then x i
      else if k.1 = 1 then v i
      else if k.1 = 2 then (2 * v i + v_prev i - 3 * dx) / h_prev
      else if k.1 = 3 then (v i + v_prev i - 2 * dx) / (h_prev ^ 2)
      else 0 := by
  rfl

/-- Constant term (`k = 0`) of `hermitePredictorCoeffs`. -/
theorem hermitePredictorCoeffs_zero {n : ℕ} (ν : ℕ) (h_prev : ℂ)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) :
    hermitePredictorCoeffs ν h_prev x_prev v_prev x v i 0 = x i := by
  rfl

/-- Evaluating `hermitePredictorCoeffs ν ...` via `evalPolyPredictor` matches
`hermitePredictorPoly` for every Taylor-model order `ν ≥ 2`. -/
theorem evalPolyPredictor_hermite {n ν : ℕ} (hν : 2 ≤ ν) (h_prev : ℂ)
    (x_prev v_prev x v : Fin n → ℂ) (η : ℝ) (i : Fin n) :
    evalPolyPredictor (hermitePredictorCoeffs ν h_prev x_prev v_prev x v) η i =
      (hermitePredictorPoly h_prev x_prev v_prev x v i).eval (η : ℂ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hν
  subst hm
  have heval : evalPolyPredictor (hermitePredictorCoeffs (m + 2) h_prev x_prev v_prev x v) η i =
      ∑ k : Fin (m + 4), hermitePredictorCoeffs (m + 2) h_prev x_prev v_prev x v i k *
        (η : ℂ) ^ k.1 := rfl
  rw [heval, hermitePredictorPoly_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : (∑ j : Fin m,
      hermitePredictorCoeffs (m + 2) h_prev x_prev v_prev x v i j.succ.succ.succ.succ *
        (η : ℂ) ^ (j.succ.succ.succ.succ : Fin (m + 4)).1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [hermitePredictorCoeffs_apply, Fin.val_succ]
  rw [htail, add_zero]
  simp only [hermitePredictorCoeffs_apply, Fin.val_zero, Fin.val_succ, ↓reduceIte,
    Nat.reduceEqDiff, pow_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  ring

/-- Degree bound `(hermitePredictorPoly ... i).natDegree ≤ 3`. -/
theorem hermitePredictor_natDegree_le {n : ℕ} (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ)
    (i : Fin n) : (hermitePredictorPoly h_prev x_prev v_prev x v i).natDegree ≤ 3 := by
  rw [hermitePredictorPoly_apply]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_le.trans (by norm_num))
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by norm_num)
  · exact Polynomial.natDegree_C_mul_X_pow_le _ 3

/-- Representability of `hermitePredictorCoeffs` over any set `F ⊆ ℝ` closed under field
operations and containing `0, 1`. -/
theorem rep_hermitePredictorCoeffs {n : ℕ} (ν : ℕ) {F : Set ℝ}
    (hF0 : (0 : ℝ) ∈ F) (hF1 : (1 : ℝ) ∈ F)
    (hF_add : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a + b ∈ F)
    (hF_neg : ∀ {a : ℝ}, a ∈ F → -a ∈ F)
    (hF_mul : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a * b ∈ F)
    (hF_inv : ∀ {a : ℝ}, a ∈ F → a⁻¹ ∈ F)
    {h_prev : ℂ} {x_prev v_prev x v : Fin n → ℂ}
    (hh : IsRepComplexPt F h_prev) (hxp : IsRepComplexVecPt F x_prev)
    (hvp : IsRepComplexVecPt F v_prev) (hx : IsRepComplexVecPt F x)
    (hv : IsRepComplexVecPt F v) :
    ∀ i k, IsRepComplexPt F (hermitePredictorCoeffs ν h_prev x_prev v_prev x v i k) := by
  have hc0 : IsRepComplexPt F 0 := ⟨by simpa using hF0, by simpa using hF0⟩
  have hc1 : IsRepComplexPt F 1 := ⟨by simpa using hF1, by simpa using hF0⟩
  have hc_add : ∀ {z w : ℂ}, IsRepComplexPt F z → IsRepComplexPt F w →
      IsRepComplexPt F (z + w) := fun hz hw ↦ ⟨hF_add hz.1 hw.1, hF_add hz.2 hw.2⟩
  have hc_neg : ∀ {z : ℂ}, IsRepComplexPt F z → IsRepComplexPt F (-z) := fun hz ↦
    ⟨hF_neg hz.1, hF_neg hz.2⟩
  have hc_sub : ∀ {z w : ℂ}, IsRepComplexPt F z → IsRepComplexPt F w →
      IsRepComplexPt F (z - w) := fun hz hw ↦ by
    rw [sub_eq_add_neg]; exact hc_add hz (hc_neg hw)
  have hc_mul : ∀ {z w : ℂ}, IsRepComplexPt F z → IsRepComplexPt F w →
      IsRepComplexPt F (z * w) := fun hz hw ↦
    ⟨by rw [Complex.mul_re, sub_eq_add_neg]
        exact hF_add (hF_mul hz.1 hw.1) (hF_neg (hF_mul hz.2 hw.2)),
     by rw [Complex.mul_im]; exact hF_add (hF_mul hz.1 hw.2) (hF_mul hz.2 hw.1)⟩
  have hc_div : ∀ {z w : ℂ}, IsRepComplexPt F z → IsRepComplexPt F w →
      IsRepComplexPt F (z / w) := fun hz hw ↦ by
    rw [div_eq_mul_inv]
    refine hc_mul hz ⟨?_, ?_⟩
    · rw [Complex.inv_re, Complex.normSq_apply, div_eq_mul_inv]
      exact hF_mul hw.1 (hF_inv (hF_add (hF_mul hw.1 hw.1) (hF_mul hw.2 hw.2)))
    · rw [Complex.inv_im, Complex.normSq_apply, neg_div, div_eq_mul_inv]
      exact hF_neg (hF_mul hw.2 (hF_inv (hF_add (hF_mul hw.1 hw.1) (hF_mul hw.2 hw.2))))
  have hc2 : IsRepComplexPt F 2 := by simpa only [one_add_one_eq_two] using hc_add hc1 hc1
  have hc3 : IsRepComplexPt F 3 := by
    simpa only [show (2 : ℂ) + 1 = 3 by norm_num] using hc_add hc2 hc1
  intro i k
  rw [hermitePredictorCoeffs_apply]
  split_ifs
  · exact hx i
  · exact hv i
  · exact hc_div (hc_sub (hc_add (hc_mul hc2 (hv i)) (hvp i))
      (hc_mul hc3 (hc_div (hc_sub (hx i) (hxp i)) hh))) hh
  · exact hc_div (hc_sub (hc_add (hv i) (hvp i))
      (hc_mul hc2 (hc_div (hc_sub (hx i) (hxp i)) hh))) (by simpa [sq] using hc_mul hh hh)
  · exact hc0

/-- Value at `0` of `hermitePredictorPoly`: `P(0) = x`. -/
@[simp] theorem hermitePredictor_eval_zero {n : ℕ} (h_prev : ℂ)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) :
    (hermitePredictorPoly h_prev x_prev v_prev x v i).eval 0 = x i := by
  rw [hermitePredictorPoly_apply]; simp

/-- Derivative at `0` of `hermitePredictorPoly`: `P'(0) = v`. -/
@[simp] theorem hermitePredictor_deriv_zero {n : ℕ} (h_prev : ℂ)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) :
    (hermitePredictorPoly h_prev x_prev v_prev x v i).derivative.eval 0 = v i := by
  rw [hermitePredictorPoly_apply]; simp

/-- Value at `-h_prev` of `hermitePredictorPoly`: `P(-h_prev) = x_prev` (`h_prev ≠ 0`). -/
theorem hermitePredictor_eval_neg_h {n : ℕ} {h_prev : ℂ} (hh : h_prev ≠ 0)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) :
    (hermitePredictorPoly h_prev x_prev v_prev x v i).eval (-h_prev) = x_prev i := by
  rw [hermitePredictorPoly_apply]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  field_simp [hh]
  ring

/-- Derivative at `-h_prev` of `hermitePredictorPoly`: `P'(-h_prev) = v_prev` (`h_prev ≠ 0`). -/
theorem hermitePredictor_deriv_neg_h {n : ℕ} {h_prev : ℂ} (hh : h_prev ≠ 0)
    (x_prev v_prev x v : Fin n → ℂ) (i : Fin n) :
    (hermitePredictorPoly h_prev x_prev v_prev x v i).derivative.eval (-h_prev) = v_prev i := by
  rw [hermitePredictorPoly_apply]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C_mul_X_pow, Nat.cast_ofNat]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  field_simp [hh]
  ring

/-- Uniqueness of the cubic Hermite interpolant (`Section 6.3`, `path-continuation.tex:1277`):
any polynomial vector of degree `≤ 3` matching the values and derivatives at `0` and `-h_prev`
(`h_prev ≠ 0`) equals `hermitePredictorPoly h_prev x_prev v_prev x v`. -/
theorem hermitePredictor_unique {n : ℕ} {h_prev : ℂ} (hh : h_prev ≠ 0)
    (x_prev v_prev x v : Fin n → ℂ) (q : Fin n → Polynomial ℂ)
    (hdeg : ∀ i, (q i).natDegree ≤ 3)
    (hq0 : ∀ i, (q i).eval 0 = x i)
    (hqd0 : ∀ i, (q i).derivative.eval 0 = v i)
    (hqh : ∀ i, (q i).eval (-h_prev) = x_prev i)
    (hqdh : ∀ i, (q i).derivative.eval (-h_prev) = v_prev i) :
    q = hermitePredictorPoly h_prev x_prev v_prev x v := by
  funext i
  set p := hermitePredictorPoly h_prev x_prev v_prev x v i
  set d := q i - p
  have hd_deg : d.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le (q i) p).trans
      (max_le (hdeg i) (hermitePredictor_natDegree_le h_prev x_prev v_prev x v i))
  have hd_eq : d = Polynomial.C (d.coeff 0) + Polynomial.C (d.coeff 1) * Polynomial.X +
      Polynomial.C (d.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (d.coeff 3) * Polynomial.X ^ 3 := by
    ext k
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · have hk' : d.natDegree < k := lt_of_le_of_lt hd_deg hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hd0 : d.eval 0 = 0 := by simp [d, p, Polynomial.eval_sub, hq0 i]
  have hdd0 : d.derivative.eval 0 = 0 := by
    simp [d, p, Polynomial.derivative_sub, Polynomial.eval_sub, hqd0 i]
  have hdh : d.eval (-h_prev) = 0 := by
    simp [d, p, Polynomial.eval_sub, hqh i, hermitePredictor_eval_neg_h hh]
  have hddh : d.derivative.eval (-h_prev) = 0 := by
    simp [d, p, Polynomial.derivative_sub, Polynomial.eval_sub, hqdh i,
      hermitePredictor_deriv_neg_h hh]
  have hc0 : d.coeff 0 = 0 := by have h := hd0; rw [hd_eq] at h; simpa using h
  have hc1 : d.coeff 1 = 0 := by have h := hdd0; rw [hd_eq] at h; simpa using h
  have hrel1 : d.coeff 2 - d.coeff 3 * h_prev = 0 := by
    have h := hdh
    rw [hd_eq, hc0, hc1] at h
    simp only [map_zero, zero_mul, add_zero, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
    have hfac : h_prev ^ 2 * (d.coeff 2 - d.coeff 3 * h_prev) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hh)
  have hrel2 : -2 * d.coeff 2 + 3 * d.coeff 3 * h_prev = 0 := by
    have h := hddh
    rw [hd_eq, hc0, hc1] at h
    simp only [map_zero, zero_mul, add_zero, zero_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Nat.cast_ofNat, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at h
    have hfac : h_prev * (-2 * d.coeff 2 + 3 * d.coeff 3 * h_prev) = 0 := by
      norm_num at h; linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left hh
  have hc3 : d.coeff 3 = 0 := by
    have h3h : d.coeff 3 * h_prev = 0 := by linear_combination 2 * hrel1 + hrel2
    exact (mul_eq_zero.mp h3h).resolve_right hh
  have hc2 : d.coeff 2 = 0 := by linear_combination hrel1 + hc3 * h_prev
  have hd_zero : d = 0 := by rw [hd_eq, hc0, hc1, hc2, hc3]; simp
  exact sub_eq_zero.mp hd_zero

/-- Compiled paper formula for the Hermite cubic predictor (`Section 6.3`,
`path-continuation.tex:1274`) using `(2 * w - 3 * Δx) / h_prev` with `w = v + v_prev`. -/
def hermitePredictorPaperPoly {n : ℕ} (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ) :
    Fin n → Polynomial ℂ := fun i ↦
  let w := v i + v_prev i
  let dx := (x i - x_prev i) / h_prev
  let c2 := (2 * w - 3 * dx) / h_prev
  let c3 := (w - 2 * dx) / (h_prev ^ 2)
  Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X +
    Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3

/-- Coordinatewise evaluation of `hermitePredictorPaperPoly`. -/
theorem hermitePredictorPaperPoly_apply {n : ℕ} (h_prev : ℂ) (x_prev v_prev x v : Fin n → ℂ)
    (i : Fin n) :
    hermitePredictorPaperPoly h_prev x_prev v_prev x v i =
      let w := v i + v_prev i
      let dx := (x i - x_prev i) / h_prev
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X +
        Polynomial.C ((2 * w - 3 * dx) / h_prev) * Polynomial.X ^ 2 +
        Polynomial.C ((w - 2 * dx) / (h_prev ^ 2)) * Polynomial.X ^ 3 := by
  rfl

/-- **Erratum 5 (`Section 6.3`, `path-continuation.tex:1274`):**
At `n = 1, h_prev = 1, x_prev = 0, v_prev = 1, x = 1, v = 1`, the compiled paper formula
`hermitePredictorPaperPoly` (`2 w - 3 Δx` quadratic term) fails both interpolation conditions at
`-h_prev = -1` (giving `1 ≠ 0` and `-1 ≠ 1`), whereas `hermitePredictorPoly` satisfies all four
Hermite interpolation conditions. -/
theorem erratum_sec63_line1274 :
    let h_prev : ℂ := 1
    let x_prev : Fin 1 → ℂ := 0
    let v_prev : Fin 1 → ℂ := fun _ ↦ 1
    let x : Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 1 → ℂ := fun _ ↦ 1
    (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).eval (-h_prev) = 1 ∧
      (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).eval (-h_prev) ≠ x_prev 0 ∧
      (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).derivative.eval (-h_prev) = -1 ∧
      (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).derivative.eval (-h_prev) ≠
        v_prev 0 ∧
      (hermitePredictorPoly h_prev x_prev v_prev x v 0).eval 0 = x 0 ∧
      (hermitePredictorPoly h_prev x_prev v_prev x v 0).derivative.eval 0 = v 0 ∧
      (hermitePredictorPoly h_prev x_prev v_prev x v 0).eval (-h_prev) = x_prev 0 ∧
      (hermitePredictorPoly h_prev x_prev v_prev x v 0).derivative.eval (-h_prev) = v_prev 0 := by
  intro h_prev x_prev v_prev x v
  have hp_val : (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).eval (-h_prev) = 1 := by
    rw [hermitePredictorPaperPoly_apply]
    simp [h_prev, x_prev, v_prev, x, v]; norm_num
  have hp_deriv :
      (hermitePredictorPaperPoly h_prev x_prev v_prev x v 0).derivative.eval (-h_prev) = -1 := by
    rw [hermitePredictorPaperPoly_apply]
    simp [h_prev, x_prev, v_prev, x, v]; norm_num
  refine ⟨hp_val, ?_, hp_deriv, ?_, hermitePredictor_eval_zero _ _ _ _ _ _,
    hermitePredictor_deriv_zero _ _ _ _ _ _,
    hermitePredictor_eval_neg_h one_ne_zero _ _ _ _ _,
    hermitePredictor_deriv_neg_h one_ne_zero _ _ _ _ _⟩
  · rw [hp_val]; simp [x_prev]
  · rw [hp_deriv]; dsimp [v_prev]; norm_num

end HermitePredictor

/-! ### Part 4: Theoretical step-length necessity (`path-continuation.tex:1282-1286`) -/

section StepLengthNecessity

/-- **Theoretical step-length necessity (`Section 6.3`, `path-continuation.tex:1282-1286`):**
If `(x', r, A)` is a `ρ`-Moore box for `(f, df)`, then `(I_n - A · df(x')) · B ⊆ ρ B` in
`realInfNorm`, i.e., `realInfMatNorm (1 - A * df x') ≤ ρ`. -/
theorem mooreBox_step_necessity {n : ℕ} {f : (Fin n → ℂ) → Fin n → ℂ}
    {df : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ} {x' : Fin n → ℂ} {r : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hm : IsMooreBox f df ρ x' r A) :
    (∀ v : Fin n → ℂ, realInfNorm v ≤ 1 → realInfNorm ((1 - A * df x') *ᵥ v) ≤ ρ) ∧
      realInfMatNorm (1 - A * df x') ≤ ρ := by
  rcases hm with ⟨hρ0, _, _, hbox⟩
  set M := 1 - A * df x'
  have hvec : ∀ v : Fin n → ℂ, realInfNorm v ≤ 1 → realInfNorm (M *ᵥ v) ≤ ρ := fun v hv ↦ by
    have h0 : realInfNorm (0 : Fin n → ℂ) ≤ 1 := by simp
    have hnv : realInfNorm (-v) ≤ 1 := by rwa [realInfNorm_neg]
    have h1 := hbox 0 v h0 hv
    have h2 := hbox 0 (-v) h0 hnv
    simp only [smul_zero, add_zero] at h1 h2
    have hsub : (2 : ℝ) • (M *ᵥ v) =
        (-((r⁻¹ : ℂ) • (A *ᵥ f x')) + M *ᵥ v) -
          (-((r⁻¹ : ℂ) • (A *ᵥ f x')) + M *ᵥ (-v)) := by
      rw [Matrix.mulVec_neg, two_smul]; abel
    have hnorm2 : 2 * realInfNorm (M *ᵥ v) ≤ 2 * ρ := by
      calc 2 * realInfNorm (M *ᵥ v)
          = |(2 : ℝ)| * realInfNorm (M *ᵥ v) := by rw [abs_of_pos (by norm_num)]
        _ = realInfNorm ((2 : ℝ) • (M *ᵥ v)) := (realInfNorm_smul 2 _).symm
        _ ≤ realInfNorm (-((r⁻¹ : ℂ) • (A *ᵥ f x')) + M *ᵥ v) +
              realInfNorm (-((r⁻¹ : ℂ) • (A *ᵥ f x')) + M *ᵥ (-v)) := by
            rw [hsub]; exact realInfNorm_sub_le _ _
        _ ≤ ρ + ρ := add_le_add h1 h2
        _ = 2 * ρ := by ring
    linarith
  refine ⟨hvec, ?_⟩
  rw [realInfMatNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ0.le fun vR ↦ ?_
  set π := TauCeti.complexToRealPi (Fin n)
  let v := π.symm vR
  have hvR : π v = vR := π.apply_symm_apply vR
  rw [← hvR, complexMatCLM_apply, ← realInfNorm_def, ← realInfNorm_def]
  by_cases h0 : realInfNorm v = 0
  · have hv0 : v = 0 := realInfNorm_eq_zero.mp h0
    rw [hv0, Matrix.mulVec_zero, realInfNorm_zero, mul_zero]
  · have hv_pos : 0 < realInfNorm v := lt_of_le_of_ne (realInfNorm_nonneg v) (Ne.symm h0)
    let v' : Fin n → ℂ := (realInfNorm v)⁻¹ • v
    have hv' : realInfNorm v' ≤ 1 := by
      rw [realInfNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hM' := hvec v' hv'
    have hsmul : M *ᵥ v' = (realInfNorm v)⁻¹ • (M *ᵥ v) := by
      ext i
      simp [v', Matrix.mulVec_smul, Complex.real_smul]
    rw [hsmul, realInfNorm_smul, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_le_iff₀ hv_pos] at hM'
    rwa [mul_comm]

/-- Step-length necessity corollary for `predictorKTM` (`Section 6.3`,
`path-continuation.tex:1282-1286`): certifying `predictorKTM` on `[0, j] ⊆ [0, h]` at threshold
`7 / 8` implies
`realInfMatNorm (1 - A * polyJac F_circ.toMvPolynomial (t + e) (x_pred e)) ≤ 7 / 8`
for every `e ∈ [0, j]`. -/
theorem predictorKTM_step_necessity {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ν : ℕ}
    {t r h j : ℝ} (hh : 0 ≤ h) (hj0 : 0 ≤ j) (hjh : j ≤ h) (hr : 0 < r)
    {A : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → TaylorModel ν}
    {x_pred : ℝ → Fin n → ℂ} (hX : EnclosesVec X (zeroToInterval h hh) x_pred)
    (hnorm : vecBoxNorm (evalVecBoxTM mInt u hu0 hu1
      (predictorKTM F_circ mInt u hu0 hu1 (zeroToInterval h hh) t r A X)
      (zeroToInterval j hj0)) ≤ 7 / 8) :
    ∀ e : ℝ, (zeroToInterval j hj0).mem e →
      realInfMatNorm (1 - A * polyJac F_circ.toMvPolynomial (t + e) (x_pred e)) ≤ 7 / 8 := by
  intro e he
  have hmoore := isMooreBox_of_predictorKTM F_circ mInt hu0 hu1 hh hj0 hjh hr
    (by norm_num) (by norm_num) hX hnorm e he
  have hnec := (mooreBox_step_necessity hmoore).2
  simpa only [ArithCircuit.jacobiMatrixAt_specializeParam, ← polyJac_circuit_eq] using hnec

end StepLengthNecessity

end

end Papers.arxiv_2401_17973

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

public import Papers.arxiv_2401_17973.TaylorModelCore

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Taylor Model Polynomial Arithmetic and Coefficient Bounds

Formalizes Taylor model arithmetic operations (`constTM`, `varEtaTM`, `polyPredictorTM`, `addTM`,
`mulTM`, `sumTM`, vector/matrix lifted operations) together with enclosure, representability, and
uniform coefficient bounds (`Section 6.2` of `arXiv:2401.17973v1`).

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 3: Taylor model arithmetic (`constTM`, `varEtaTM`, `addTM`, `mulTM`) -/

section TaylorModelArithmetic

/-- Constant Taylor model `[Z, 0, …, 0]` of order `ν`. -/
@[expose] def constTM {ν : ℕ} (Z : ComplexRectInterval) : TaylorModel ν :=
  fun k ↦ if k.1 = 0 then Z else ComplexRectInterval.singleton 0

/-- Constant term (`k = 0`) of `constTM Z`. -/
@[simp] theorem constTM_zero {ν : ℕ} (Z : ComplexRectInterval) : constTM (ν := ν) Z 0 = Z := rfl

/-- Enclosure of any map `f` taking values inside `Z` by `constTM Z`. -/
theorem encloses_constTM_of_mem {ν : ℕ} {Z : ComplexRectInterval} {I : RealInterval}
    {f : ℝ → ℂ} (hf : ∀ t, I.mem t → Z.mem (f t)) : Encloses (constTM (ν := ν) Z) I f := by
  intro t ht
  refine ⟨fun k ↦ if k.1 = 0 then f t else 0, fun k ↦ ?_, by rw [Fin.sum_univ_succ]; simp⟩
  dsimp only [constTM]; split_ifs
  · exact hf t ht
  · exact (ComplexRectInterval.mem_singleton 0 0).mpr rfl

/-- Constant-function enclosure for `constTM Z`. -/
theorem encloses_constTM {ν : ℕ} {Z : ComplexRectInterval} (I : RealInterval) {z : ℂ}
    (hz : Z.mem z) : Encloses (constTM (ν := ν) Z) I (fun _ ↦ z) :=
  encloses_constTM_of_mem (fun _ _ ↦ hz)

/-- Representability of `constTM Z`. -/
theorem rep_constTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {ν : ℕ}
    {Z : ComplexRectInterval} (hZ : IsRepComplex F Z) : IsRepTM F (constTM (ν := ν) Z) := by
  intro k; dsimp only [constTM]; split_ifs
  · exact hZ
  · exact complexRectInterval_singleton_rep ⟨by simpa using mInt.zero_mem,
      by simpa using mInt.zero_mem⟩

/-- Order-`ν` Taylor model `[singleton t₀, singleton 1, 0, …, 0]` enclosing `η ↦ t₀ + η`. -/
@[expose] def varEtaTM {ν : ℕ} (t₀ : ℝ) : TaylorModel ν :=
  fun k ↦ if k.1 = 0 then ComplexRectInterval.singleton (t₀ : ℂ)
    else if k.1 = 1 then ComplexRectInterval.singleton 1 else ComplexRectInterval.singleton 0

/-- Coefficient evaluation of `varEtaTM`. -/
theorem varEtaTM_apply {ν : ℕ} (t₀ : ℝ) (k : Fin (ν + 2)) :
    varEtaTM (ν := ν) t₀ k = if k.1 = 0 then ComplexRectInterval.singleton (t₀ : ℂ)
      else if k.1 = 1 then ComplexRectInterval.singleton 1
      else ComplexRectInterval.singleton 0 := rfl

/-- Constant term (`k = 0`) of `varEtaTM t₀`. -/
@[simp] theorem varEtaTM_zero {ν : ℕ} (t₀ : ℝ) :
    varEtaTM (ν := ν) t₀ 0 = ComplexRectInterval.singleton (t₀ : ℂ) := rfl

private lemma sum_affine_zero_tail {ν : ℕ} (z₀ z₁ t : ℂ) :
    (∑ k : Fin (ν + 2), (if k.1 = 0 then z₀ else if k.1 = 1 then z₁ else 0) * t ^ k.1) =
      z₀ + z₁ * t := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : (∑ i : Fin ν,
      (if (i.succ.succ : Fin (ν + 2)).1 = 0 then z₀
       else if (i.succ.succ : Fin (ν + 2)).1 = 1 then z₁ else 0) *
        t ^ (i.succ.succ : Fin (ν + 2)).1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Fin.val_succ]
  rw [htail]; simp

/-- `varEtaTM t₀` encloses `η ↦ ((t₀ + η : ℝ) : ℂ)` on any interval `I`. -/
theorem encloses_varEtaTM {ν : ℕ} (t₀ : ℝ) (I : RealInterval) :
    Encloses (varEtaTM (ν := ν) t₀) I (fun η ↦ ((t₀ + η : ℝ) : ℂ)) := by
  intro η _
  refine ⟨fun k ↦ if k.1 = 0 then (t₀ : ℂ) else if k.1 = 1 then 1 else 0, fun k ↦ ?_, ?_⟩
  · dsimp only [varEtaTM]; split_ifs <;> simp
  · dsimp only; rw [sum_affine_zero_tail, one_mul, Complex.ofReal_add]

/-- Representability of `varEtaTM t₀` when `t₀ ∈ F`. -/
theorem rep_varEtaTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {ν : ℕ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ F) : IsRepTM F (varEtaTM (ν := ν) t₀) := by
  intro k; dsimp only [varEtaTM]; split_ifs
  · exact complexRectInterval_singleton_rep ⟨by simpa using ht₀, by simpa using mInt.zero_mem⟩
  · exact complexRectInterval_singleton_rep ⟨by simpa using mInt.one_mem,
      by simpa using mInt.zero_mem⟩
  · exact complexRectInterval_singleton_rep ⟨by simpa using mInt.zero_mem,
      by simpa using mInt.zero_mem⟩

/-- Embed predictor polynomial coefficients as singleton order-`ν` Taylor models
(`Section 6.3`). -/
@[expose] def polyPredictorTM {n ν : ℕ} (coeffs : Fin n → Fin (ν + 2) → ℂ) :
    Fin n → TaylorModel ν := fun i k ↦ ComplexRectInterval.singleton (coeffs i k)

/-- Evaluate predictor polynomial coefficients `coeffs : Fin n → Fin (ν + 2) → ℂ` at `η : ℝ`. -/
@[expose] def evalPolyPredictor {n ν : ℕ} (coeffs : Fin n → Fin (ν + 2) → ℂ) (η : ℝ) :
    Fin n → ℂ := fun i ↦ ∑ k : Fin (ν + 2), coeffs i k * (η : ℂ) ^ k.1

/-- Evaluation of `evalPolyPredictor` at `η = 0` returns the constant-term vector. -/
@[simp] theorem evalPolyPredictor_zero {n ν : ℕ} (coeffs : Fin n → Fin (ν + 2) → ℂ) :
    evalPolyPredictor coeffs 0 = fun i ↦ coeffs i 0 := by
  ext i; dsimp only [evalPolyPredictor]; rw [Fin.sum_univ_succ]; simp [Fin.val_succ]

/-- Constant-term (`k = 0`) slice of `polyPredictorTM`. -/
@[simp] theorem polyPredictorTM_zero {n ν : ℕ} (coeffs : Fin n → Fin (ν + 2) → ℂ) (i : Fin n) :
    polyPredictorTM coeffs i 0 = ComplexRectInterval.singleton (coeffs i 0) := rfl

/-- `polyPredictorTM coeffs` encloses `evalPolyPredictor coeffs` on every interval `I`. -/
theorem enclosesVec_polyPredictorTM {n ν : ℕ} (coeffs : Fin n → Fin (ν + 2) → ℂ)
    (I : RealInterval) : EnclosesVec (polyPredictorTM coeffs) I (evalPolyPredictor coeffs) :=
  fun i _ _ ↦ ⟨coeffs i, fun _ ↦ (ComplexRectInterval.mem_singleton _ _).mpr rfl, rfl⟩

/-- Representability of `polyPredictorTM coeffs`. -/
theorem rep_polyPredictorTM {F : Set ℝ} {n ν : ℕ} {coeffs : Fin n → Fin (ν + 2) → ℂ}
    (hc : ∀ i k, IsRepComplexPt F (coeffs i k)) : IsRepVecTM F (polyPredictorTM coeffs) :=
  fun i k ↦ complexRectInterval_singleton_rep (hc i k)

/-- Coefficient array for a first-order predictor `x + η • v` (`path-continuation.tex:1232`). -/
@[expose] def linearPredictorCoeffs {n : ℕ} (ν : ℕ) (x v : Fin n → ℂ) :
    Fin n → Fin (ν + 2) → ℂ := fun i k ↦ if k.1 = 0 then x i else if k.1 = 1 then v i else 0

/-- Constant-term coefficient of `linearPredictorCoeffs`. -/
@[simp] theorem linearPredictorCoeffs_zero {n : ℕ} (ν : ℕ) (x v : Fin n → ℂ) (i : Fin n) :
    linearPredictorCoeffs ν x v i 0 = x i := rfl

/-- Evaluating `linearPredictorCoeffs ν x v` at `η` gives `x + (η : ℂ) • v`. -/
@[simp] theorem evalPolyPredictor_linearPredictorCoeffs {n : ℕ} (ν : ℕ) (x v : Fin n → ℂ)
    (η : ℝ) : evalPolyPredictor (linearPredictorCoeffs ν x v) η = x + (η : ℂ) • v := by
  ext i; dsimp only [evalPolyPredictor, linearPredictorCoeffs, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_affine_zero_tail, mul_comm (v i)]

/-- Componentwise addition of order-`ν` Taylor models (`path-continuation.tex:1180-1181`). -/
@[expose] def addTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) : TaylorModel ν :=
  fun k ↦ mInt.boxCAdd u hu0 hu1 (P k) (Q k)

/-- Coefficient evaluation of `addTM`. -/
@[simp] theorem addTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) (k : Fin (ν + 2)) :
    addTM mInt u hu0 hu1 P Q k = mInt.boxCAdd u hu0 hu1 (P k) (Q k) := rfl

/-- Soundness of `addTM`. -/
theorem encloses_addTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} {I : RealInterval} {f g : ℝ → ℂ}
    (hf : Encloses P I f) (hg : Encloses Q I g) :
    Encloses (addTM mInt u hu0 hu1 P Q) I (fun t ↦ f t + g t) := by
  intro t ht; obtain ⟨a, ha, hft⟩ := hf t ht; obtain ⟨b, hb, hgt⟩ := hg t ht
  refine ⟨fun k ↦ a k + b k, fun k ↦ mInt.mem_boxCAdd hu0 hu1 (ha k) (hb k), ?_⟩
  dsimp only; rw [hft, hgt, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (add_mul (a k) (b k) _).symm

/-- Representability preservation for `addTM`. -/
theorem rep_addTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} (hP : IsRepTM F P) (hQ : IsRepTM F Q) :
    IsRepTM F (addTM mInt u hu0 hu1 P Q) := fun k ↦ mInt.rep_boxCAdd hu0 hu1 (hP k) (hQ k)

/-- Componentwise negation of an order-`ν` Taylor model. -/
@[expose] def negTM {ν : ℕ} (P : TaylorModel ν) : TaylorModel ν := fun k ↦ (P k).neg

/-- Coefficient evaluation of `negTM`. -/
@[simp] theorem negTM_apply {ν : ℕ} (P : TaylorModel ν) (k : Fin (ν + 2)) :
    negTM P k = (P k).neg := rfl

/-- Soundness of `negTM`. -/
theorem encloses_negTM {ν : ℕ} {P : TaylorModel ν} {I : RealInterval} {f : ℝ → ℂ}
    (hf : Encloses P I f) : Encloses (negTM P) I (fun t ↦ -f t) := by
  intro t ht; obtain ⟨a, ha, hft⟩ := hf t ht
  refine ⟨fun k ↦ -a k, fun k ↦ ComplexRectInterval.mem_neg (ha k), ?_⟩
  dsimp only; rw [hft, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (neg_mul (a k) _).symm

/-- Representability preservation for `negTM`. -/
theorem rep_negTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {ν : ℕ} {P : TaylorModel ν}
    (hP : IsRepTM F P) : IsRepTM F (negTM P) :=
  fun k ↦ ⟨⟨mInt.neg_mem (hP k).1.2, mInt.neg_mem (hP k).1.1⟩,
    ⟨mInt.neg_mem (hP k).2.2, mInt.neg_mem (hP k).2.1⟩⟩

/-- Componentwise subtraction of order-`ν` Taylor models. -/
@[expose] def subTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) : TaylorModel ν :=
  fun k ↦ mInt.boxCSub u hu0 hu1 (P k) (Q k)

/-- Coefficient evaluation of `subTM`. -/
@[simp] theorem subTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) (k : Fin (ν + 2)) :
    subTM mInt u hu0 hu1 P Q k = mInt.boxCSub u hu0 hu1 (P k) (Q k) := rfl

/-- Soundness of `subTM`. -/
theorem encloses_subTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} {I : RealInterval} {f g : ℝ → ℂ}
    (hf : Encloses P I f) (hg : Encloses Q I g) :
    Encloses (subTM mInt u hu0 hu1 P Q) I (fun t ↦ f t - g t) := by
  intro t ht; obtain ⟨a, ha, hft⟩ := hf t ht; obtain ⟨b, hb, hgt⟩ := hg t ht
  refine ⟨fun k ↦ a k - b k, fun k ↦ mInt.mem_boxCSub hu0 hu1 (ha k) (hb k), ?_⟩
  dsimp only; rw [hft, hgt, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (sub_mul (a k) (b k) _).symm

/-- Representability preservation for `subTM`. -/
theorem rep_subTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} (hP : IsRepTM F P) (hQ : IsRepTM F Q) :
    IsRepTM F (subTM mInt u hu0 hu1 P Q) := fun k ↦ mInt.rep_boxCSub hu0 hu1 (hP k) (hQ k)

/-- Real-interval scalar multiplication on an order-`ν` Taylor model. -/
@[expose] def smulRealTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (J : RealInterval) {ν : ℕ} (P : TaylorModel ν) : TaylorModel ν :=
  fun k ↦ mInt.boxSmulRealInterval u hu0 hu1 J (P k)

/-- Coefficient evaluation of `smulRealTM`. -/
@[simp] theorem smulRealTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (J : RealInterval) {ν : ℕ} (P : TaylorModel ν) (k : Fin (ν + 2)) :
    smulRealTM mInt u hu0 hu1 J P k = mInt.boxSmulRealInterval u hu0 hu1 J (P k) := rfl

/-- Soundness of `smulRealTM`. -/
theorem encloses_smulRealTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {J : RealInterval} {c : ℝ} (hc : J.mem c) {ν : ℕ} {P : TaylorModel ν}
    {I : RealInterval} {f : ℝ → ℂ} (hf : Encloses P I f) :
    Encloses (smulRealTM mInt u hu0 hu1 J P) I (fun t ↦ (c : ℂ) * f t) := by
  intro t ht; obtain ⟨a, ha, hft⟩ := hf t ht
  refine ⟨fun k ↦ (c : ℂ) * a k, fun k ↦ mInt.mem_boxSmulRealInterval hu0 hu1 hc (ha k), ?_⟩
  dsimp only; rw [hft, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc (c : ℂ) (a k) _).symm

/-- Representability preservation for `smulRealTM`. -/
theorem rep_smulRealTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {J : RealInterval} {ν : ℕ} {P : TaylorModel ν}
    (hJ : IsRepReal F J) (hP : IsRepTM F P) : IsRepTM F (smulRealTM mInt u hu0 hu1 J P) :=
  fun k ↦ mInt.rep_boxSmulRealInterval hu0 hu1 hJ (hP k)

private def boxCSumNonempty {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (m : ℕ) → (Fin (m + 1) → ComplexRectInterval) → ComplexRectInterval
  | 0, f => f 0
  | m + 1, f => mInt.boxCAdd u hu0 hu1
      (boxCSumNonempty mInt u hu0 hu1 m (fun s ↦ f s.castSucc)) (f (Fin.last (m + 1)))

private lemma mem_boxCSumNonempty {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {f : Fin (m + 1) → ComplexRectInterval} {v : Fin (m + 1) → ℂ},
      (∀ s : Fin (m + 1), (f s).mem (v s)) →
      (boxCSumNonempty mInt u hu0 hu1 m f).mem (∑ s : Fin (m + 1), v s)
  | 0, _, _, hv => by rw [Fin.sum_univ_one]; exact hv 0
  | m + 1, _, _, hv => by
      rw [Fin.sum_univ_castSucc]
      exact mInt.mem_boxCAdd hu0 hu1 (mem_boxCSumNonempty mInt hu0 hu1 m (fun s ↦ hv s.castSucc))
        (hv (Fin.last (m + 1)))

private lemma rep_boxCSumNonempty {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {f : Fin (m + 1) → ComplexRectInterval},
      (∀ s : Fin (m + 1), IsRepComplex F (f s)) →
      IsRepComplex F (boxCSumNonempty mInt u hu0 hu1 m f)
  | 0, _, hf => hf 0
  | m + 1, _, hf => mInt.rep_boxCAdd hu0 hu1
      (rep_boxCSumNonempty mInt hu0 hu1 m (fun s ↦ hf s.castSucc)) (hf (Fin.last (m + 1)))

private abbrev cauchyLo (ν k : ℕ) : ℕ := k - (ν + 1)
private abbrev cauchyLen (ν k : ℕ) : ℕ := min k (ν + 1) - cauchyLo ν k

/-- Cauchy polynomial convolution of two order-`ν` Taylor models
(`path-continuation.tex:1182`). -/
def cauchyConvTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) : TaylorModel (2 * ν + 1) :=
  fun k ↦ boxCSumNonempty mInt u hu0 hu1 (cauchyLen ν k.1) (fun s ↦
    have hk := k.isLt; have hs := s.isLt
    mInt.boxCMul u hu0 hu1
      (P ⟨cauchyLo ν k.1 + s.1, by dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega⟩)
      (Q ⟨k.1 - (cauchyLo ν k.1 + s.1), by dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega⟩))

/-- Constant term (`k = 0`) of `cauchyConvTM` is `mInt.boxCMul u hu0 hu1 (P 0) (Q 0)`. -/
@[simp] theorem cauchyConvTM_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) {ν : ℕ} (P Q : TaylorModel ν) :
    cauchyConvTM mInt u hu0 hu1 P Q 0 = mInt.boxCMul u hu0 hu1 (P 0) (Q 0) := by
  have hlen : cauchyLen ν (0 : Fin ((2 * ν + 1) + 2)).1 = 0 := by simp [cauchyLen, cauchyLo]
  have h0 : ∀ (m : ℕ) (hm : m = 0) (f : Fin (m + 1) → ComplexRectInterval),
      boxCSumNonempty mInt u hu0 hu1 m f = f ⟨0, by omega⟩ := by rintro _ rfl _; rfl
  dsimp only [cauchyConvTM]; rw [h0 _ hlen]
  exact congrArg₂ (mInt.boxCMul u hu0 hu1)
    (congrArg P (Fin.ext (by simp [cauchyLo]))) (congrArg Q (Fin.ext (by simp [cauchyLo])))

private def cauchyEquiv (ν : ℕ) :
    (Σ k : Fin ((2 * ν + 1) + 2), Fin (cauchyLen ν k.1 + 1)) ≃
      Fin (ν + 2) × Fin (ν + 2) where
  toFun p :=
    (⟨cauchyLo ν p.1.1 + p.2.1, by
        have hk := p.1.isLt; have hs := p.2.isLt; dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega⟩,
     ⟨p.1.1 - (cauchyLo ν p.1.1 + p.2.1), by
        have hk := p.1.isLt; have hs := p.2.isLt; dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega⟩)
  invFun ij :=
    ⟨⟨ij.1.1 + ij.2.1, by have := ij.1.isLt; have := ij.2.isLt; omega⟩,
     ⟨ij.1.1 - cauchyLo ν (ij.1.1 + ij.2.1), by
        have := ij.1.isLt; have := ij.2.isLt; dsimp only [cauchyLo, cauchyLen]; omega⟩⟩
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
    have hsum : (cauchyLo ν k + s) + (k - (cauchyLo ν k + s)) = k := by
      dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega
    refine Sigma.ext (Fin.ext hsum) ((Fin.heq_ext_iff
      (congrArg (fun x ↦ cauchyLen ν x + 1) hsum)).mpr (by dsimp only [cauchyLo]; rw [hsum]; omega))
  right_inv ij := by rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; ext <;> (dsimp only [cauchyLo]; omega)

/-- Enclosure soundness of `cauchyConvTM`. -/
theorem encloses_cauchyConvTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} {I : RealInterval} {f g : ℝ → ℂ}
    (hf : Encloses P I f) (hg : Encloses Q I g) :
    Encloses (cauchyConvTM mInt u hu0 hu1 P Q) I (fun t ↦ f t * g t) := by
  intro t ht; obtain ⟨a, ha, hft⟩ := hf t ht; obtain ⟨b, hb, hgt⟩ := hg t ht
  let Φ := cauchyEquiv ν
  refine ⟨fun k ↦ ∑ s : Fin (cauchyLen ν k.1 + 1), a (Φ ⟨k, s⟩).1 * b (Φ ⟨k, s⟩).2,
    fun k ↦ mem_boxCSumNonempty mInt hu0 hu1 (cauchyLen ν k.1)
      (fun _ ↦ mInt.mem_boxCMul hu0 hu1 (ha _) (hb _)), ?_⟩
  dsimp only; rw [hft, hgt, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  have heq := Fintype.sum_equiv Φ
    (fun p ↦ (a (Φ p).1 * (t : ℂ) ^ (Φ p).1.1) * (b (Φ p).2 * (t : ℂ) ^ (Φ p).2.1))
    (fun ij ↦ (a ij.1 * (t : ℂ) ^ ij.1.1) * (b ij.2 * (t : ℂ) ^ ij.2.1)) (fun _ ↦ rfl)
  rw [← heq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hadd : (Φ ⟨k, s⟩).1.1 + (Φ ⟨k, s⟩).2.1 = k.1 := by
    have hk := k.isLt; have hs := s.isLt
    change (cauchyLo ν k.1 + s.1) + (k.1 - (cauchyLo ν k.1 + s.1)) = k.1
    dsimp only [cauchyLo, cauchyLen] at hs ⊢; omega
  rw [← hadd, pow_add]; ring

/-- Representability preservation for `cauchyConvTM`. -/
theorem rep_cauchyConvTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P Q : TaylorModel ν} (hP : IsRepTM F P) (hQ : IsRepTM F Q) :
    IsRepTM F (cauchyConvTM mInt u hu0 hu1 P Q) :=
  fun k ↦ rep_boxCSumNonempty mInt hu0 hu1 (cauchyLen ν k.1)
    (fun _ ↦ mInt.rep_boxCMul hu0 hu1 (hP _) (hQ _))

/-- Multiplication of order-`ν` Taylor models on `I` (`path-continuation.tex:1182-1183`). -/
def mulTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) {ν : ℕ} (P Q : TaylorModel ν) : TaylorModel ν :=
  squeezeIterTM mInt u hu0 hu1 I (ν + 1)
    (fun k ↦ cauchyConvTM mInt u hu0 hu1 P Q ⟨k.1, by omega⟩)

/-- Constant term (`k = 0`) of `mulTM` equals `mInt.boxCMul u hu0 hu1 (P 0) (Q 0)`. -/
@[simp] theorem mulTM_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (P Q : TaylorModel ν) :
    mulTM mInt u hu0 hu1 I P Q 0 = mInt.boxCMul u hu0 hu1 (P 0) (Q 0) := by
  dsimp only [mulTM]; rw [squeezeIterTM_zero]; exact cauchyConvTM_zero mInt u hu0 hu1 P Q

/-- Enclosure soundness of `mulTM` (`path-continuation.tex:1184`). -/
theorem encloses_mulTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} {ν : ℕ} {P Q : TaylorModel ν} {f g : ℝ → ℂ}
    (hf : Encloses P I f) (hg : Encloses Q I g) :
    Encloses (mulTM mInt u hu0 hu1 I P Q) I (fun t ↦ f t * g t) := by
  refine encloses_squeezeIterTM mInt hu0 hu1 ?_
  have hlen : (ν + (ν + 1)) + 2 = (2 * ν + 1) + 2 := by omega
  have hconv := encloses_cauchyConvTM mInt hu0 hu1 hf hg
  intro t ht; obtain ⟨a, ha, hfg⟩ := hconv t ht
  refine ⟨fun k ↦ a (finCongr hlen k), fun k ↦ ha (finCongr hlen k), ?_⟩
  rw [hfg]; exact (Fintype.sum_equiv (finCongr hlen)
    (fun k ↦ a (finCongr hlen k) * (t : ℂ) ^ k.1) (fun j ↦ a j * (t : ℂ) ^ j.1)
    (fun _ ↦ rfl)).symm

/-- Representability preservation for `mulTM`. -/
theorem rep_mulTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} (hI : IsRepReal F I) {ν : ℕ} {P Q : TaylorModel ν}
    (hP : IsRepTM F P) (hQ : IsRepTM F Q) : IsRepTM F (mulTM mInt u hu0 hu1 I P Q) :=
  rep_squeezeIterTM mInt hu0 hu1 hI fun k ↦ rep_cauchyConvTM mInt hu0 hu1 hP hQ ⟨k.1, by omega⟩

/-- Embed a complex box vector `X` as a vector of constant order-`ν` Taylor models. -/
@[expose] def constVecTM {n ν : ℕ} (X : Fin n → ComplexRectInterval) : Fin n → TaylorModel ν :=
  fun i ↦ constTM (X i)

/-- Coordinate evaluation of `constVecTM`. -/
theorem constVecTM_apply {n ν : ℕ} (X : Fin n → ComplexRectInterval) (i : Fin n) :
    constVecTM (ν := ν) X i = constTM (X i) := rfl

/-- Embed a complex box matrix `M` as a matrix of constant order-`ν` Taylor models. -/
@[expose] def constMatTM {n ν : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    Matrix (Fin n) (Fin n) (TaylorModel ν) := fun i j ↦ constTM (M i j)

/-- Entrywise evaluation of `constMatTM`. -/
theorem constMatTM_apply {n ν : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval)
    (i j : Fin n) : constMatTM (ν := ν) M i j = constTM (M i j) := rfl

/-- Componentwise addition of vectors of Taylor models. -/
@[expose] def vecAddTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} (X Y : Fin n → TaylorModel ν) : Fin n → TaylorModel ν :=
  fun i ↦ addTM mInt u hu0 hu1 (X i) (Y i)

/-- Coordinate evaluation of `vecAddTM`. -/
theorem vecAddTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} (X Y : Fin n → TaylorModel ν) (i : Fin n) :
    vecAddTM mInt u hu0 hu1 X Y i = addTM mInt u hu0 hu1 (X i) (Y i) := rfl

/-- Componentwise negation of a vector of Taylor models. -/
@[expose] def vecNegTM {n ν : ℕ} (X : Fin n → TaylorModel ν) : Fin n → TaylorModel ν :=
  fun i ↦ negTM (X i)

/-- Coordinate evaluation of `vecNegTM`. -/
theorem vecNegTM_apply {n ν : ℕ} (X : Fin n → TaylorModel ν) (i : Fin n) :
    vecNegTM X i = negTM (X i) := rfl

/-- Real-interval scalar multiplication on a vector of Taylor models. -/
@[expose] def vecSmulRealTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (J : RealInterval) {n ν : ℕ} (X : Fin n → TaylorModel ν) :
    Fin n → TaylorModel ν := fun i ↦ smulRealTM mInt u hu0 hu1 J (X i)

/-- Coordinate evaluation of `vecSmulRealTM`. -/
theorem vecSmulRealTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (J : RealInterval) {n ν : ℕ} (X : Fin n → TaylorModel ν) (i : Fin n) :
    vecSmulRealTM mInt u hu0 hu1 J X i = smulRealTM mInt u hu0 hu1 J (X i) := rfl

/-- Deterministic fold sum of `m` Taylor models, matching `AdaptiveIntervalModel.boxCSum`
at `0`. -/
def sumTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (m : ℕ) {ν : ℕ} (f : Fin m → TaylorModel ν) : TaylorModel ν :=
  Fin.foldl m (fun acc j ↦ addTM mInt u hu0 hu1 acc (f j))
    (constTM (ComplexRectInterval.singleton 0))

/-- Constant-term (`k = 0`) slice of `sumTM` matches `boxCSum`. -/
theorem sumTM_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} :
    ∀ (m : ℕ) (f : Fin m → TaylorModel ν),
      sumTM mInt u hu0 hu1 m f 0 = mInt.boxCSum u hu0 hu1 m (fun j ↦ f j 0)
  | 0, _ => rfl
  | m + 1, f => by
      have hstep : mInt.boxCSum u hu0 hu1 (m + 1) (fun j ↦ f j 0) =
          mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 m (fun j ↦ f j.castSucc 0))
            (f (Fin.last m) 0) := Fin.foldl_succ_last _ _
      dsimp only [sumTM]; rw [Fin.foldl_succ_last, hstep, addTM_apply]
      exact congrArg (fun Z ↦ mInt.boxCAdd u hu0 hu1 Z (f (Fin.last m) 0))
        (sumTM_zero mInt u hu0 hu1 m (fun j ↦ f j.castSucc))

/-- Enclosure soundness of `sumTM`. -/
theorem encloses_sumTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} {ν : ℕ} :
    ∀ (m : ℕ) {f : Fin m → TaylorModel ν} {g : Fin m → ℝ → ℂ},
      (∀ j, Encloses (f j) I (g j)) →
      Encloses (sumTM mInt u hu0 hu1 m f) I (fun t ↦ ∑ j : Fin m, g j t)
  | 0, _, _, _ => by
      dsimp only [sumTM]; rw [Fin.foldl_zero]
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        encloses_constTM (ν := ν) I ((ComplexRectInterval.mem_singleton 0 0).mpr rfl)
  | m + 1, f, g, hg => by
      have hih := encloses_sumTM mInt hu0 hu1 m (f := fun j ↦ f j.castSucc)
        (g := fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)
      have hadd := encloses_addTM mInt hu0 hu1 hih (hg (Fin.last m))
      have heq : (fun t ↦ (∑ j : Fin m, g j.castSucc t) + g (Fin.last m) t) =
          fun t ↦ ∑ j : Fin (m + 1), g j t := by
        ext t; exact (Fin.sum_univ_castSucc fun j ↦ g j t).symm
      rw [heq] at hadd; dsimp only [sumTM] at hih ⊢; rwa [Fin.foldl_succ_last]

/-- Representability preservation for `sumTM`. -/
theorem rep_sumTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} :
    ∀ (m : ℕ) {f : Fin m → TaylorModel ν},
      (∀ j, IsRepTM F (f j)) → IsRepTM F (sumTM mInt u hu0 hu1 m f)
  | 0, _, _ => rep_constTM mInt
      (complexRectInterval_singleton_rep ⟨by simpa using mInt.zero_mem,
        by simpa using mInt.zero_mem⟩)
  | m + 1, _, hf => by
      dsimp only [sumTM]; rw [Fin.foldl_succ_last]
      exact rep_addTM mInt hu0 hu1
        (rep_sumTM mInt hu0 hu1 m (fun j ↦ hf j.castSucc)) (hf (Fin.last m))

/-- Entrywise subtraction of Taylor-model matrices. -/
@[expose] def matSubTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (TaylorModel ν)) :
    Matrix (Fin n) (Fin n) (TaylorModel ν) := fun i j ↦ subTM mInt u hu0 hu1 (M₁ i j) (M₂ i j)

/-- Entrywise evaluation of `matSubTM`. -/
theorem matSubTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (TaylorModel ν)) (i j : Fin n) :
    matSubTM mInt u hu0 hu1 M₁ M₂ i j = subTM mInt u hu0 hu1 (M₁ i j) (M₂ i j) := rfl

/-- Matrix-vector product in order-`ν` Taylor model arithmetic on `I`. -/
@[expose] def matMulVecTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {n ν : ℕ} (M : Matrix (Fin n) (Fin n) (TaylorModel ν))
    (X : Fin n → TaylorModel ν) : Fin n → TaylorModel ν :=
  fun i ↦ sumTM mInt u hu0 hu1 n (fun j ↦ mulTM mInt u hu0 hu1 I (M i j) (X j))

/-- Coordinate evaluation of `matMulVecTM`. -/
theorem matMulVecTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {n ν : ℕ} (M : Matrix (Fin n) (Fin n) (TaylorModel ν))
    (X : Fin n → TaylorModel ν) (i : Fin n) :
    matMulVecTM mInt u hu0 hu1 I M X i =
      sumTM mInt u hu0 hu1 n (fun j ↦ mulTM mInt u hu0 hu1 I (M i j) (X j)) := rfl

/-- Matrix-matrix product in order-`ν` Taylor model arithmetic on `I`. -/
@[expose] def matMulTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {n ν : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (TaylorModel ν)) :
    Matrix (Fin n) (Fin n) (TaylorModel ν) :=
  fun i j ↦ sumTM mInt u hu0 hu1 n (fun k ↦ mulTM mInt u hu0 hu1 I (M₁ i k) (M₂ k j))

/-- Entrywise evaluation of `matMulTM`. -/
theorem matMulTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {n ν : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (TaylorModel ν))
    (i j : Fin n) :
    matMulTM mInt u hu0 hu1 I M₁ M₂ i j =
      sumTM mInt u hu0 hu1 n (fun k ↦ mulTM mInt u hu0 hu1 I (M₁ i k) (M₂ k j)) := rfl

end TaylorModelArithmetic

/-- Uniform coefficient norm bound for `constTM`. -/
theorem complexBoxNorm_constTM_le {ν : ℕ} {Z : ComplexRectInterval} {M : ℝ}
    (hM : 0 ≤ M) (hZ : complexBoxNorm Z ≤ M) (k : Fin (ν + 2)) :
    complexBoxNorm (constTM (ν := ν) Z k) ≤ M := by
  dsimp only [constTM]; split_ifs
  · exact hZ
  · simpa [complexBoxNorm_singleton] using hM


private lemma tm_norm_squeeze {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {H₀ M : ℝ} (hH₀ : 0 ≤ H₀) (hM : 1 ≤ M) {I : RealInterval} (hI : I.abs.hi ≤ H₀)
    {ν : ℕ} {P : TaylorModel (ν + 1)} (hP : ∀ k, complexBoxNorm (P k) ≤ M) :
    ∀ k : Fin (ν + 2), complexBoxNorm (squeezeTM mInt u hu0 hu1 I P k) ≤
      3 * max M (H₀ * M + max 1 (H₀ * M)) := by
  set B := max M (H₀ * M + max 1 (H₀ * M))
  have hB1 : 1 ≤ B := hM.trans (le_max_left _ _)
  intro k; rw [squeezeTM_apply]; split_ifs
  · exact (hP ⟨k.1, by omega⟩).trans ((le_max_left _ _).trans (by linarith))
  · have hsmul := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1 hH₀ (by linarith) hI
      (hP ⟨ν + 2, by omega⟩)
    have hpu : max 1 (H₀ * M) * u ≤ max 1 (H₀ * M) :=
      mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
    exact complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hB1
      ((hP ⟨ν + 1, by omega⟩).trans (le_max_left _ _))
      (hsmul.trans ((by linarith : H₀ * M + max 1 (H₀ * M) * u ≤ _).trans (le_max_right _ _)))

private lemma tm_norm_squeezeIter {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {H₀ : ℝ}
    (hH₀ : 0 ≤ H₀) :
    ∀ {ν : ℕ} (d : ℕ) {M : ℝ}, 1 ≤ M → ∃ B ≥ 1,
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval} {P : TaylorModel (ν + d)},
        I.abs.hi ≤ H₀ → (∀ k, complexBoxNorm (P k) ≤ M) →
        ∀ k : Fin (ν + 2), complexBoxNorm (squeezeIterTM mInt u hu0 hu1 I d P k) ≤ B
  | _, 0, M, hM => ⟨M, hM, fun {_} _ _ {_ _} _ hP k ↦ hP k⟩
  | ν, d + 1, M, hM => by
      set M₁ := 3 * max M (H₀ * M + max 1 (H₀ * M))
      have hM₁ : 1 ≤ M₁ := by
        have : 1 ≤ max M (H₀ * M + max 1 (H₀ * M)) := hM.trans (le_max_left _ _); linarith
      obtain ⟨B, hB1, hB⟩ := tm_norm_squeezeIter mInt hH₀ (ν := ν) d hM₁
      exact ⟨B, hB1, fun {_} hu0 hu1 {_ _} hI hP k ↦
        hB hu0 hu1 hI (tm_norm_squeeze mInt hu0 hu1 hH₀ hM hI hP) k⟩

private lemma boxCSumNonempty_norm_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F) :
    ∀ (m : ℕ) {M : ℝ}, 1 ≤ M → ∃ B ≥ 1,
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {f : Fin (m + 1) → ComplexRectInterval},
        (∀ s, complexBoxNorm (f s) ≤ M) → complexBoxNorm (boxCSumNonempty mInt u hu0 hu1 m f) ≤ B
  | 0, M, hM => ⟨M, hM, fun {_} _ _ {_} hf ↦ hf 0⟩
  | m + 1, M, hM => by
      obtain ⟨B, hB1, hB⟩ := boxCSumNonempty_norm_bound mInt m hM
      set C := max B M; have hC1 : 1 ≤ C := hB1.trans (le_max_left _ _)
      exact ⟨3 * C, by linarith, fun {_} hu0 hu1 {_} hf ↦
        complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hC1
          ((hB hu0 hu1 fun s ↦ hf s.castSucc).trans (le_max_left _ _))
          ((hf (Fin.last (m + 1))).trans (le_max_right _ _))⟩

/-- Uniform coefficient norm bound for `mulTM`. -/
theorem tm_norm_mulTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (ν : ℕ) {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    ∃ B ≥ 1, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval} {P Q : TaylorModel ν},
      I.abs.hi ≤ H₀ → (∀ k, complexBoxNorm (P k) ≤ M₁) → (∀ k, complexBoxNorm (Q k) ≤ M₂) →
      ∀ k : Fin (ν + 2), complexBoxNorm (mulTM mInt u hu0 hu1 I P Q k) ≤ B := by
  set Mprod := 3 * (M₁ * M₂ + max 1 (M₁ * M₂))
  have hMp1 : 1 ≤ Mprod := by
    have : 1 ≤ max 1 (M₁ * M₂) := le_max_left _ _
    have : 0 ≤ M₁ * M₂ := mul_nonneg (by linarith) (by linarith); linarith
  have hex : ∀ k : Fin ((2 * ν + 1) + 2), ∃ Bk ≥ 1, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
      {P Q : TaylorModel ν}, (∀ j, complexBoxNorm (P j) ≤ M₁) →
      (∀ j, complexBoxNorm (Q j) ≤ M₂) → complexBoxNorm (cauchyConvTM mInt u hu0 hu1 P Q k) ≤ Bk :=
    fun k ↦ let ⟨Bk, hBk1, hBk⟩ := boxCSumNonempty_norm_bound mInt (cauchyLen ν k.1) hMp1
      ⟨Bk, hBk1, fun {_} hu0 hu1 {_ _} hP hQ ↦ hBk hu0 hu1 fun _ ↦
        complexBoxNorm_boxCMul_bound mInt hu0 hu1 (by linarith) (by linarith) (hP _) (hQ _)⟩
  choose Bs hBs1 hBs using hex
  obtain ⟨B, hB1, hB⟩ := tm_norm_squeezeIter mInt hH₀ (ν := ν) (ν + 1) (le_max_left 1 _)
  refine ⟨B, hB1, fun {_} hu0 hu1 {_ _ _} hI hP hQ k ↦ hB hu0 hu1 hI (fun j ↦ ?_) k⟩
  exact (hBs ⟨j.1, by omega⟩ hu0 hu1 hP hQ).trans ((Finset.single_le_sum (f := Bs)
    (fun _ _ ↦ le_trans zero_le_one (hBs1 _)) (Finset.mem_univ _)).trans (le_max_right _ _))

/-- Uniform coefficient norm bound for `sumTM`. -/
theorem tm_norm_sumTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {ν : ℕ} :
    ∀ (m : ℕ) {M : ℝ}, 1 ≤ M → ∃ B ≥ 1,
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {f : Fin m → TaylorModel ν},
        (∀ j k, complexBoxNorm (f j k) ≤ M) → ∀ k, complexBoxNorm (sumTM mInt u hu0 hu1 m f k) ≤ B
  | 0, M, _ => ⟨max 1 M, le_max_left _ _, fun {_} _ _ {_} _ k ↦ by
      dsimp only [sumTM]; rw [Fin.foldl_zero]
      exact complexBoxNorm_constTM_le (le_trans zero_le_one (le_max_left _ _))
        (by rw [complexBoxNorm_singleton]; simp) k⟩
  | m + 1, M, hM => by
      obtain ⟨B, hB1, hB⟩ := tm_norm_sumTM mInt m hM
      set C := max B M; have hC1 : 1 ≤ C := hB1.trans (le_max_left _ _)
      exact ⟨3 * C, by linarith, fun {_} hu0 hu1 {_} hf k ↦ by
        dsimp only [sumTM]; rw [Fin.foldl_succ_last, addTM_apply]
        exact complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hC1
          ((hB hu0 hu1 (fun j ↦ hf j.castSucc) k).trans (le_max_left _ _))
          ((hf (Fin.last m) k).trans (le_max_right _ _))⟩


end

end Papers.arxiv_2401_17973

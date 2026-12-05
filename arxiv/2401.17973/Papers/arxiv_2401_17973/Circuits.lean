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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2401_17973.AdaptiveIntervals
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Arithmetic Circuits, Forward AD, and Lipschitz Continuity

Formalizes Sections 3.1 and 3.3 of *Validated numerics for
algebraic path tracking* (`arXiv:2401.17973v1`):

1. **Arithmetic circuits (`ArithCircuit`)**: DAGs with input, constant, addition, and
   multiplication nodes, ring evaluation to $\mathbb{C}$ and `MvPolynomial`, smoothness,
   Jacobian representation, and forward-mode automatic differentiation (`partialCircuit`).
2. **Natural interval extension & Lipschitz continuity**: `evalBox`, `evalJacBox`, representability
   and soundness invariants, and `prop_lipschitz_continuity`
   giving a roundoff-independent constant $L \ge 0$ on compact sets.

## Source correspondence

- Section 3.1 (`path-continuation.tex:384-402`): `CircuitNode`, `ArithCircuit`, `toMvPolynomial`,
  `partialCircuit`, `evalJacBox`.
- `\label{prop:lipschitz-continuity}` (`path-continuation.tex:481-496`):
  `evalBox_lipschitz_on_bounded`, `prop_lipschitz_continuity`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section IntervalOpsHelpers

variable {F : Set ℝ} (mInt : AdaptiveIntervalModel F)

/-- Componentwise complex matrix subtraction in `mInt`. -/
@[expose]
def boxMatSub {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ mInt.boxCSub u hu0 hu1 (M₁ i j) (M₂ i j)

/-- Entrywise evaluation of `boxMatSub`. -/
@[simp]
theorem boxMatSub_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) (i j : Fin n) :
    boxMatSub mInt u hu0 hu1 M₁ M₂ i j = mInt.boxCSub u hu0 hu1 (M₁ i j) (M₂ i j) := rfl

/-- Soundness of `boxMatSub` against `A - B`. -/
theorem memMatBox_boxMatSub {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : memMatBox M₁ A) (hB : memMatBox M₂ B) :
    memMatBox (boxMatSub mInt u hu0 hu1 M₁ M₂) (A - B) :=
  fun i j ↦ mInt.mem_boxCSub hu0 hu1 (hA i j) (hB i j)

/-- Representability preservation for `boxMatSub`. -/
theorem rep_boxMatSub {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval}
    (h₁ : IsRepComplexMat F M₁) (h₂ : IsRepComplexMat F M₂) :
    IsRepComplexMat F (boxMatSub mInt u hu0 hu1 M₁ M₂) :=
  fun i j ↦ mInt.rep_boxCSub hu0 hu1 (h₁ i j) (h₂ i j)

/-- Real-interval scalar multiplication on complex box vectors. -/
@[expose]
def boxVecSmulReal {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (X : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  fun i ↦ mInt.boxSmulRealInterval u hu0 hu1 I (X i)

/-- Coordinate evaluation of `boxVecSmulReal`. -/
@[simp]
theorem boxVecSmulReal_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (X : Fin n → ComplexRectInterval) (i : Fin n) :
    boxVecSmulReal mInt u hu0 hu1 I X i = mInt.boxSmulRealInterval u hu0 hu1 I (X i) := rfl

/-- Soundness of `boxVecSmulReal` against `(c : ℂ) • z`. -/
theorem memVecBox_boxVecSmulReal {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {I : RealInterval} {X : Fin n → ComplexRectInterval} {c : ℝ} {z : Fin n → ℂ}
    (hc : I.mem c) (hz : memVecBox X z) :
    memVecBox (boxVecSmulReal mInt u hu0 hu1 I X) ((c : ℂ) • z) :=
  fun i ↦ mInt.mem_boxSmulRealInterval hu0 hu1 hc (hz i)

/-- Representability preservation for `boxVecSmulReal`. -/
theorem rep_boxVecSmulReal {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {I : RealInterval} {X : Fin n → ComplexRectInterval}
    (hI : IsRepReal F I) (hX : IsRepComplexVec F X) :
    IsRepComplexVec F (boxVecSmulReal mInt u hu0 hu1 I X) :=
  fun i ↦ mInt.rep_boxSmulRealInterval hu0 hu1 hI (hX i)

/-- Point box vector around `x : Fin n → ℂ`. -/
@[expose]
def singletonVecBox {n : ℕ} (x : Fin n → ℂ) : Fin n → ComplexRectInterval :=
  fun i ↦ ComplexRectInterval.singleton (x i)

/-- Coordinate evaluation of `singletonVecBox`. -/
@[simp]
theorem singletonVecBox_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    singletonVecBox x i = ComplexRectInterval.singleton (x i) := rfl

/-- Soundness of `singletonVecBox`. -/
@[simp]
theorem memVecBox_singletonVecBox_iff {n : ℕ} (x z : Fin n → ℂ) :
    memVecBox (singletonVecBox x) z ↔ z = x := by
  constructor
  · intro h
    ext i
    exact (ComplexRectInterval.mem_singleton _ _).mp (h i)
  · rintro rfl i
    exact (ComplexRectInterval.mem_singleton _ _).mpr rfl

/-- Representability of `singletonVecBox x`. -/
theorem rep_singletonVecBox {n : ℕ} {x : Fin n → ℂ} (hx : IsRepComplexVecPt F x) :
    IsRepComplexVec F (singletonVecBox x) :=
  fun i ↦ complexRectInterval_singleton_rep (hx i)

/-- Point matrix box around `A : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose]
def singletonMatBox {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ ComplexRectInterval.singleton (A i j)

/-- Entrywise evaluation of `singletonMatBox`. -/
@[simp]
theorem singletonMatBox_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    singletonMatBox A i j = ComplexRectInterval.singleton (A i j) := rfl

/-- Soundness of `singletonMatBox`. -/
@[simp]
theorem memMatBox_singletonMatBox_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    memMatBox (singletonMatBox A) B ↔ B = A := by
  constructor
  · intro h
    ext i j
    exact (ComplexRectInterval.mem_singleton _ _).mp (h i j)
  · rintro rfl i j
    exact (ComplexRectInterval.mem_singleton _ _).mpr rfl

/-- Representability of `singletonMatBox A`. -/
theorem rep_singletonMatBox {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsRepComplexMatPt F A) : IsRepComplexMat F (singletonMatBox A) :=
  fun i j ↦ complexRectInterval_singleton_rep (hA i j)

/-- Interval identity matrix `I_n`. -/
@[expose]
def idMatBox (n : ℕ) : Matrix (Fin n) (Fin n) ComplexRectInterval :=
  singletonMatBox (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Entrywise evaluation of `idMatBox`. -/
@[simp]
theorem idMatBox_apply (n : ℕ) (i j : Fin n) :
    idMatBox n i j = ComplexRectInterval.singleton ((1 : Matrix (Fin n) (Fin n) ℂ) i j) := rfl

/-- Soundness of `idMatBox`. -/
theorem memMatBox_idMatBox (n : ℕ) : memMatBox (idMatBox n) (1 : Matrix (Fin n) (Fin n) ℂ) :=
  (memMatBox_singletonMatBox_iff 1 1).mpr rfl

/-- Representability of `idMatBox`. -/
theorem rep_idMatBox (mInt : AdaptiveIntervalModel F) (n : ℕ) :
    IsRepComplexMat F (idMatBox n) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [idMatBox_apply, ComplexRectInterval.singleton_re,
        ComplexRectInterval.singleton_im, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Matrix.one_apply_eq, Complex.one_re, Complex.one_im]
    · exact mInt.one_mem
    · exact mInt.one_mem
    · exact mInt.zero_mem
    · exact mInt.zero_mem
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [idMatBox_apply, ComplexRectInterval.singleton_re,
        ComplexRectInterval.singleton_im, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Matrix.one_apply_ne hij, Complex.zero_re, Complex.zero_im]
    · exact mInt.zero_mem
    · exact mInt.zero_mem
    · exact mInt.zero_mem
    · exact mInt.zero_mem

/-- Centered interval box `x + r * B` computed in `mInt`. -/
@[expose]
def centeredUnitVecBox {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (x : Fin n → ℂ) (r : ℝ) : Fin n → ComplexRectInterval :=
  mInt.boxVecAdd u hu0 hu1 (singletonVecBox x)
    (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton r) (unitVecBox n))

/-- Any point `x + r • v` with `realInfNorm v ≤ 1` belongs to `centeredUnitVecBox`. -/
theorem memVecBox_centeredUnitVecBox {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {x v : Fin n → ℂ} {r : ℝ} (hv : realInfNorm v ≤ 1) :
    memVecBox (centeredUnitVecBox mInt u hu0 hu1 x r) (x + (r : ℂ) • v) := by
  refine mInt.memVecBox_boxVecAdd hu0 hu1 ((memVecBox_singletonVecBox_iff x x).mpr rfl) ?_
  exact memVecBox_boxVecSmulReal mInt hu0 hu1 (RealInterval.mem_singleton _ _ |>.mpr rfl)
    ((memVecBox_unitVecBox_iff v).mpr hv)

/-- Representability of `centeredUnitVecBox`. -/
theorem rep_centeredUnitVecBox {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {x : Fin n → ℂ} {r : ℝ} (hx : IsRepComplexVecPt F x) (hr : r ∈ F) :
    IsRepComplexVec F (centeredUnitVecBox mInt u hu0 hu1 x r) := by
  refine fun i ↦ mInt.rep_boxCAdd hu0 hu1 (rep_singletonVecBox hx i) ?_
  have hunit : IsRepComplex F unitComplexBox :=
    ⟨⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩,
      ⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩⟩
  exact (rep_boxVecSmulReal mInt hu0 hu1 ⟨hr, hr⟩ fun _ ↦ hunit) i

end IntervalOpsHelpers

section WidthNormDistBounds

private lemma realInterval_abs_hi_le {I : RealInterval} {M : ℝ} (_hM : 0 ≤ M)
    (hI : I.abs.hi ≤ M) : ∀ x, I.mem x → |x| ≤ M :=
  fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hI

private lemma realInterval_wid_le_add_two_dist (I J : RealInterval) :
    I.wid ≤ J.wid + 2 * realIntervalDist I J := by
  rw [RealInterval.wid_def, RealInterval.wid_def]
  have hlo : |I.lo - J.lo| ≤ realIntervalDist I J := le_max_left _ _
  have hhi : |I.hi - J.hi| ≤ realIntervalDist I J := le_max_right _ _
  rw [abs_le] at hlo hhi
  linarith

private lemma realInterval_wid_exactMul_le {M₁ M₂ : ℝ} (I J : RealInterval)
    (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (I.mul J).wid ≤ M₁ * J.wid + M₂ * I.wid := by
  have h0 : (I.mul J).rad ≤ M₁ * J.rad + M₂ * I.rad := by
    have hr := RealInterval.rad_mul_le_abs I J
    have hJ0 : 0 ≤ J.rad := J.rad_nonneg
    have hI0 : 0 ≤ I.rad := I.rad_nonneg
    calc
      (I.mul J).rad ≤ I.abs.hi * J.rad + I.rad * J.abs.hi := hr
      _ ≤ M₁ * J.rad + I.rad * M₂ :=
          add_le_add (mul_le_mul_of_nonneg_right hI hJ0) (mul_le_mul_of_nonneg_left hJ hI0)
      _ = M₁ * J.rad + M₂ * I.rad := by ring
  rw [RealInterval.wid_eq_two_mul_rad, RealInterval.wid_eq_two_mul_rad,
    RealInterval.wid_eq_two_mul_rad]
  linarith

private lemma realInterval_wid_boxAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {I J : RealInterval}
    (hI : I.abs.hi ≤ M) (hJ : J.abs.hi ≤ M) :
    (mInt.boxAdd u hu0 hu1 I J).wid ≤ I.wid + J.wid + 2 * M * u := by
  have hd := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hM
    (realInterval_abs_hi_le (by linarith) hI) (realInterval_abs_hi_le (by linarith) hJ)
  have hw := realInterval_wid_le_add_two_dist (mInt.boxAdd u hu0 hu1 I J) (I.add J)
  have hadd : (I.add J).wid = I.wid + J.wid := by
    simp only [RealInterval.wid_def, RealInterval.add_lo, RealInterval.add_hi]; ring
  linarith

private lemma realInterval_abs_hi_boxAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ M : ℝ} (hM : 1 ≤ M)
    (h1 : M₁ ≤ M) (h2 : M₂ ≤ M) {I J : RealInterval}
    (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxAdd u hu0 hu1 I J).abs.hi ≤ M₁ + M₂ + M * u := by
  have hb := mInt.boxAdd_bound hu0 hu1 hM
    (realInterval_abs_hi_le (by linarith) (hI.trans h1))
    (realInterval_abs_hi_le (by linarith) (hJ.trans h2))
  have hI_lo : |I.lo| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_lo |>.trans hI
  have hI_hi : |I.hi| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_hi |>.trans hI
  have hJ_lo : |J.lo| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_lo |>.trans hJ
  have hJ_hi : |J.hi| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_hi |>.trans hJ
  rw [abs_le] at hI_lo hI_hi hJ_lo hJ_hi
  rw [RealInterval.abs_hi_eq_max_abs]
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [hb.1]
  · have hle : (mInt.boxAdd u hu0 hu1 I J).lo ≤ (mInt.boxAdd u hu0 hu1 I J).hi :=
      (mInt.boxAdd u hu0 hu1 I J).le
    linarith [hb.2]
  · have hle : (mInt.boxAdd u hu0 hu1 I J).lo ≤ (mInt.boxAdd u hu0 hu1 I J).hi :=
      (mInt.boxAdd u hu0 hu1 I J).le
    linarith [hb.1]
  · linarith [hb.2]

private lemma realInterval_abs_hi_boxMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxMul u hu0 hu1 I J).abs.hi ≤ M₁ * M₂ + max 1 (M₁ * M₂) * u := by
  have hb := mInt.boxMul_bound hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le hM₁ hI) (realInterval_abs_hi_le hM₂ hJ)
  have hexact : ∀ x, (I.mul J).mem x → |x| ≤ M₁ * M₂ := by
    intro x hx
    rw [RealInterval.mem_Icc_iff] at hx
    have h1 : - (M₁ * M₂) ≤ (I.mul J).lo := by
      rw [RealInterval.mul_lo]
      have ha₁ : |I.lo| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_lo |>.trans hI
      have ha₂ : |I.hi| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_hi |>.trans hI
      have hb₁ : |J.lo| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_lo |>.trans hJ
      have hb₂ : |J.hi| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_hi |>.trans hJ
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · exact neg_le.mp (le_trans (neg_le_abs _)
          (by simpa [abs_mul] using mul_le_mul ha₁ hb₁ (abs_nonneg _) hM₁))
      · exact neg_le.mp (le_trans (neg_le_abs _)
          (by simpa [abs_mul] using mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁))
      · exact neg_le.mp (le_trans (neg_le_abs _)
          (by simpa [abs_mul] using mul_le_mul ha₂ hb₁ (abs_nonneg _) hM₁))
      · exact neg_le.mp (le_trans (neg_le_abs _)
          (by simpa [abs_mul] using mul_le_mul ha₂ hb₂ (abs_nonneg _) hM₁))
    have h2 : (I.mul J).hi ≤ M₁ * M₂ := by
      rw [RealInterval.mul_hi]
      have ha₁ : |I.lo| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_lo |>.trans hI
      have ha₂ : |I.hi| ≤ M₁ := RealInterval.abs_le_of_mem I.mem_hi |>.trans hI
      have hb₁ : |J.lo| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_lo |>.trans hJ
      have hb₂ : |J.hi| ≤ M₂ := RealInterval.abs_le_of_mem J.mem_hi |>.trans hJ
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact (le_abs_self _).trans (by simpa [abs_mul] using mul_le_mul ha₁ hb₁ (abs_nonneg _) hM₁)
      · exact (le_abs_self _).trans (by simpa [abs_mul] using mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁)
      · exact (le_abs_self _).trans (by simpa [abs_mul] using mul_le_mul ha₂ hb₁ (abs_nonneg _) hM₁)
      · exact (le_abs_self _).trans (by simpa [abs_mul] using mul_le_mul ha₂ hb₂ (abs_nonneg _) hM₁)
    exact abs_le.mpr ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩
  have hlo : |(I.mul J).lo| ≤ M₁ * M₂ := hexact _ (I.mul J).mem_lo
  have hhi : |(I.mul J).hi| ≤ M₁ * M₂ := hexact _ (I.mul J).mem_hi
  rw [abs_le] at hlo hhi
  rw [RealInterval.abs_hi_eq_max_abs]
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [hb.1]
  · have hle := (mInt.boxMul u hu0 hu1 I J).le
    linarith [hb.2]
  · have hle := (mInt.boxMul u hu0 hu1 I J).le
    linarith [hb.1]
  · linarith [hb.2]

private lemma realInterval_wid_boxMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxMul u hu0 hu1 I J).wid ≤
      M₁ * J.wid + M₂ * I.wid + 2 * max 1 (M₁ * M₂) * u := by
  have hd := mInt.realIntervalDist_boxMul_exact hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le hM₁ hI) (realInterval_abs_hi_le hM₂ hJ)
  have hw := realInterval_wid_le_add_two_dist (mInt.boxMul u hu0 hu1 I J) (I.mul J)
  have hex := realInterval_wid_exactMul_le I J hI hJ
  linarith

private lemma realInterval_dist_boxAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {I₁ I₂ J₁ J₂ : RealInterval}
    (hI₁ : I₁.abs.hi ≤ M) (hJ₁ : J₁.abs.hi ≤ M)
    (hI₂ : I₂.abs.hi ≤ M) (hJ₂ : J₂.abs.hi ≤ M) :
    realIntervalDist (mInt.boxAdd u hu0 hu1 I₁ J₁) (mInt.boxAdd u hu0 hu1 I₂ J₂) ≤
      realIntervalDist I₁ I₂ + realIntervalDist J₁ J₂ + 2 * M * u := by
  have h1 := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hM
    (realInterval_abs_hi_le (by linarith) hI₁) (realInterval_abs_hi_le (by linarith) hJ₁)
  have h2 := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hM
    (realInterval_abs_hi_le (by linarith) hI₂) (realInterval_abs_hi_le (by linarith) hJ₂)
  rw [realIntervalDist_comm] at h2
  have h3 := AdaptiveIntervalModel.realIntervalDist_exactAdd_le I₁ I₂ J₁ J₂
  have ht1 := realIntervalDist_triangle (mInt.boxAdd u hu0 hu1 I₁ J₁) (I₁.add J₁)
    (mInt.boxAdd u hu0 hu1 I₂ J₂)
  have ht2 := realIntervalDist_triangle (I₁.add J₁) (I₂.add J₂) (mInt.boxAdd u hu0 hu1 I₂ J₂)
  linarith

private lemma realInterval_dist_boxMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I₁ I₂ J₁ J₂ : RealInterval} (hI₁ : I₁.abs.hi ≤ M₁) (hJ₁ : J₁.abs.hi ≤ M₂)
    (hI₂ : I₂.abs.hi ≤ M₁) (hJ₂ : J₂.abs.hi ≤ M₂) :
    realIntervalDist (mInt.boxMul u hu0 hu1 I₁ J₁) (mInt.boxMul u hu0 hu1 I₂ J₂) ≤
      M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂ + 2 * max 1 (M₁ * M₂) * u := by
  have h1 := mInt.realIntervalDist_boxMul_exact hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le hM₁ hI₁) (realInterval_abs_hi_le hM₂ hJ₁)
  have h2 := mInt.realIntervalDist_boxMul_exact hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le hM₁ hI₂) (realInterval_abs_hi_le hM₂ hJ₂)
  rw [realIntervalDist_comm] at h2
  have h3 := AdaptiveIntervalModel.realIntervalDist_exactMul_le (I₂ := I₂) (J₁ := J₁)
    (realInterval_abs_hi_le hM₁ hI₁) (realInterval_abs_hi_le hM₂ hJ₂)
  have ht1 := realIntervalDist_triangle (mInt.boxMul u hu0 hu1 I₁ J₁) (I₁.mul J₁)
    (mInt.boxMul u hu0 hu1 I₂ J₂)
  have ht2 := realIntervalDist_triangle (I₁.mul J₁) (I₂.mul J₂) (mInt.boxMul u hu0 hu1 I₂ J₂)
  linarith

end WidthNormDistBounds

section Circuits

/-- Node of an arithmetic circuit (straight-line program) with `n` inputs and strictly earlier
arguments `< k`. -/
inductive CircuitNode (n k : ℕ) : Type
  | input (v : Fin n) : CircuitNode n k
  | const (c : ℂ) : CircuitNode n k
  | add (a b : Fin k) : CircuitNode n k
  | mul (a b : Fin k) : CircuitNode n k

/-- Directed acyclic arithmetic circuit computing a polynomial map `ℂ^n → ℂ^m` (`Section 3.1`). -/
structure ArithCircuit (n m : ℕ) : Type where
  /-- Number of nodes in the DAG. -/
  size : ℕ
  /-- Topological node sequence: node `i` only references indices `< i`. -/
  nodes : (i : Fin size) → CircuitNode n i.1
  /-- Indices of the `m` output nodes. -/
  outputs : Fin m → Fin size

namespace ArithCircuit

/-- Predicate stating that every constant node of `C` has representable real and imaginary parts
in `F ⊆ ℝ`. -/
@[expose]
def HasRepConsts {n m : ℕ} (C : ArithCircuit n m) (F : Set ℝ) : Prop :=
  ∀ i : Fin C.size, match C.nodes i with
    | .const c => IsRepComplexPt F c
    | _ => True

private def evalNodeRingAux {n : ℕ} {R : Type*} [CommRing R] (cMap : ℂ →+* R)
    (x : Fin n → R) {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1)
    (k : ℕ) (hk : k < size) : R :=
  match nodes ⟨k, hk⟩ with
  | .input v => x v
  | .const c => cMap c
  | .add a b =>
      evalNodeRingAux cMap x nodes a.1 (Nat.lt_trans a.isLt hk) +
        evalNodeRingAux cMap x nodes b.1 (Nat.lt_trans b.isLt hk)
  | .mul a b =>
      evalNodeRingAux cMap x nodes a.1 (Nat.lt_trans a.isLt hk) *
        evalNodeRingAux cMap x nodes b.1 (Nat.lt_trans b.isLt hk)
termination_by k
decreasing_by
  all_goals exact Fin.isLt _

/-- Evaluate node `k` of `C` in any commutative ring `R` equipped with `cMap : ℂ →+* R`. -/
def evalNodeRing {n m : ℕ} {R : Type*} [CommRing R] (C : ArithCircuit n m) (cMap : ℂ →+* R)
    (x : Fin n → R) (k : Fin C.size) : R :=
  evalNodeRingAux cMap x C.nodes k.1 k.2

private lemma evalNodeRingAux_eq {n : ℕ} {R : Type*} [CommRing R] (cMap : ℂ →+* R)
    (x : Fin n → R) {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1)
    (k : ℕ) (hk : k < size) :
    evalNodeRingAux cMap x nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => x v
      | .const c => cMap c
      | .add a b =>
          evalNodeRingAux cMap x nodes a.1 (Nat.lt_trans a.isLt hk) +
            evalNodeRingAux cMap x nodes b.1 (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          evalNodeRingAux cMap x nodes a.1 (Nat.lt_trans a.isLt hk) *
            evalNodeRingAux cMap x nodes b.1 (Nat.lt_trans b.isLt hk) := by
  conv_lhs => unfold evalNodeRingAux

/-- Evaluation of `C` over `ℂ^n → ℂ^m`. -/
def eval {n m : ℕ} (C : ArithCircuit n m) (z : Fin n → ℂ) : Fin m → ℂ :=
  fun i ↦ C.evalNodeRing (RingHom.id ℂ) z (C.outputs i)

/-- Tuple of multivariate polynomials computed by `C`. -/
def toMvPolynomial {n m : ℕ} (C : ArithCircuit n m) : Fin m → MvPolynomial (Fin n) ℂ :=
  fun i ↦ C.evalNodeRing MvPolynomial.C MvPolynomial.X (C.outputs i)

private lemma eval_evalNodeRingAux {n : ℕ} {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (z : Fin n → ℂ) :
    ∀ k (hk : k < size),
      MvPolynomial.eval z (evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes k hk) =
        evalNodeRingAux (RingHom.id ℂ) z nodes k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [evalNodeRingAux_eq, evalNodeRingAux_eq]
    cases hnode : nodes ⟨k, hk⟩ with
    | input v => simp
    | const c => simp
    | add a b =>
      simp only [map_add]
      rw [ih a.1 a.isLt (Nat.lt_trans a.isLt hk), ih b.1 b.isLt (Nat.lt_trans b.isLt hk)]
    | mul a b =>
      simp only [map_mul]
      rw [ih a.1 a.isLt (Nat.lt_trans a.isLt hk), ih b.1 b.isLt (Nat.lt_trans b.isLt hk)]

/-- Pointwise evaluation of `C.toMvPolynomial` coincides with `C.eval`. -/
@[simp]
theorem eval_toMvPolynomial {n m : ℕ} (C : ArithCircuit n m) (z : Fin n → ℂ) (i : Fin m) :
    MvPolynomial.eval z (C.toMvPolynomial i) = C.eval z i :=
  eval_evalNodeRingAux C.nodes z (C.outputs i).1 (C.outputs i).2

/-- Smoothness (`ContDiff ℂ ⊤`) of `C.eval`. -/
theorem contDiff_eval {n m : ℕ} (C : ArithCircuit n m) : ContDiff ℂ ⊤ C.eval := by
  have hfun : C.eval = fun z i ↦ MvPolynomial.eval z (C.toMvPolynomial i) := by
    ext z i; exact (C.eval_toMvPolynomial z i).symm
  rw [hfun]
  exact (TauCeti.analyticOnNhd_eval_family C.toMvPolynomial).contDiff

/-- Real `C^1` smoothness of `C.eval` on `ℂ^n` viewed over `ℝ`. -/
theorem contDiff_real_eval {n m : ℕ} (C : ArithCircuit n m) : ContDiff ℝ 1 C.eval :=
  ((C.contDiff_eval).restrict_scalars ℝ).of_le le_top

/-- Complex Fréchet derivative of `C.eval` matches the Jacobian matrix `jacobiMatrixAt`. -/
theorem hasFDerivAt_eval {n m : ℕ} (C : ArithCircuit n m) (z : Fin n → ℂ) :
    HasFDerivAt C.eval
      ((TauCeti.jacobiMatrixAt C.toMvPolynomial z).mulVecLin.toContinuousLinearMap) z := by
  have hfun : C.eval = fun y i ↦ MvPolynomial.eval y (C.toMvPolynomial i) := by
    ext y i; exact (C.eval_toMvPolynomial y i).symm
  rw [hfun]
  have h0 := TauCeti.hasFDerivAt_eval_family C.toMvPolynomial z
  convert h0 using 1
  ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, TauCeti.jacobiMatrixAt_apply, ContinuousLinearMap.pi_apply,
    FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Real Fréchet derivative action of `C.eval` matches `jacobiMatrixAt C.toMvPolynomial z`. -/
theorem fderiv_real_eval_apply {n m : ℕ} (C : ArithCircuit n m) (z v : Fin n → ℂ) :
    fderiv ℝ C.eval z v = (TauCeti.jacobiMatrixAt C.toMvPolynomial z) *ᵥ v := by
  have hc := C.hasFDerivAt_eval z
  have hr : fderiv ℝ C.eval z = (fderiv ℂ C.eval z).restrictScalars ℝ :=
    hc.differentiableAt.fderiv_restrictScalars ℝ
  rw [hr, hc.fderiv]
  rfl

private def partialNodeAux {n size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n)
    (q r m : ℕ) (hq : q < size) (hm : 4 * q + r = m) : CircuitNode n m :=
  if _ : r = 0 then
    match nodes ⟨q, hq⟩ with
    | .input v => .input v
    | .const c => .const c
    | .add a b => .add ⟨4 * a.1, by have := a.isLt; simp only at this; omega⟩
        ⟨4 * b.1, by have := b.isLt; simp only at this; omega⟩
    | .mul a b => .mul ⟨4 * a.1, by have := a.isLt; simp only at this; omega⟩
        ⟨4 * b.1, by have := b.isLt; simp only at this; omega⟩
  else if _ : r = 1 then
    match nodes ⟨q, hq⟩ with
    | .mul a b =>
      .mul ⟨4 * a.1 + 3, by have := a.isLt; simp only at this; omega⟩
        ⟨4 * b.1, by have := b.isLt; simp only at this; omega⟩
    | _ => .const 0
  else if _ : r = 2 then
    match nodes ⟨q, hq⟩ with
    | .mul a b =>
      .mul ⟨4 * a.1, by have := a.isLt; simp only at this; omega⟩
        ⟨4 * b.1 + 3, by have := b.isLt; simp only at this; omega⟩
    | _ => .const 0
  else
    match nodes ⟨q, hq⟩ with
    | .input v => .const (if v = j then 1 else 0)
    | .const _ => .const 0
    | .add a b =>
      .add ⟨4 * a.1 + 3, by have := a.isLt; simp only at this; omega⟩
        ⟨4 * b.1 + 3, by have := b.isLt; simp only at this; omega⟩
    | .mul _ _ =>
      if hr3 : r = 3 then
        .add ⟨4 * q + 1, by omega⟩ ⟨4 * q + 2, by omega⟩
      else .const 0

private def partialNode {n size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n)
    (i : Fin (4 * size)) : CircuitNode n i.1 :=
  partialNodeAux nodes j (i.1 / 4) (i.1 % 4) i.1 (by have := i.isLt; omega) (by omega)

/-- Forward-mode automatic differentiation circuit computing partial derivatives with respect to
input variable `j` (`Section 3.1`, lines 400-402). -/
def partialCircuit {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) : ArithCircuit n m where
  size := 4 * C.size
  nodes := partialNode C.nodes j
  outputs := fun o ↦ ⟨4 * (C.outputs o).1 + 3, by have := (C.outputs o).isLt; omega⟩

/-- Forward-mode AD preserves representability of constants. -/
theorem hasRepConsts_partialCircuit {n m : ℕ} {C : ArithCircuit n m} {F : Set ℝ}
    (hC : C.HasRepConsts F) (h0 : (0 : ℝ) ∈ F) (h1 : (1 : ℝ) ∈ F) (j : Fin n) :
    (C.partialCircuit j).HasRepConsts F := by
  intro i
  have hi_lt : i.1 < 4 * C.size := i.isLt
  have hk : i.1 / 4 < C.size := by omega
  have hi := hC ⟨i.1 / 4, hk⟩
  have hz : IsRepComplexPt F 0 := ⟨by simpa using h0, by simpa using h0⟩
  have ho : IsRepComplexPt F 1 := ⟨by simpa using h1, by simpa using h0⟩
  dsimp only [HasRepConsts, partialCircuit, partialNode, partialNodeAux]
  split_ifs
  · cases hnode : C.nodes ⟨i.1 / 4, hk⟩ with
    | input _ => exact True.intro
    | const c => simpa [hnode] using hi
    | add _ _ => exact True.intro
    | mul _ _ => exact True.intro
  · cases C.nodes ⟨i.1 / 4, hk⟩ <;> first | exact True.intro | exact hz
  · cases C.nodes ⟨i.1 / 4, hk⟩ <;> first | exact True.intro | exact hz
  · cases C.nodes ⟨i.1 / 4, hk⟩ with
    | input v =>
      by_cases hv : v = j
      · simp only [hv, ↓reduceIte]; exact ho
      · simp only [hv, ↓reduceIte]; exact hz
    | const _ => exact hz
    | add _ _ => exact True.intro
    | mul _ _ => exact True.intro
  · cases C.nodes ⟨i.1 / 4, hk⟩ with
    | input v =>
      by_cases hv : v = j
      · simp only [hv, ↓reduceIte]; exact ho
      · simp only [hv, ↓reduceIte]; exact hz
    | const _ => exact hz
    | add _ _ => exact True.intro
    | mul _ _ => exact hz

private lemma partialNode_eq_zero {n size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n) (k : ℕ) (hk : k < size) :
    partialNode nodes j ⟨4 * k, by omega⟩ =
      partialNodeAux nodes j k 0 (4 * k) hk (by omega) := by
  have hdiv : (4 * k) / 4 = k := by omega
  have hmod : (4 * k) % 4 = 0 := by omega
  dsimp only [partialNode]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hdiv, hmod]
  intro _ _
  rfl

private lemma partialNode_eq_one {n size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n) (k : ℕ) (hk : k < size) :
    partialNode nodes j ⟨4 * k + 1, by omega⟩ =
      partialNodeAux nodes j k 1 (4 * k + 1) hk (by omega) := by
  have hdiv : (4 * k + 1) / 4 = k := by omega
  have hmod : (4 * k + 1) % 4 = 1 := by omega
  dsimp only [partialNode]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hdiv, hmod]
  intro _ _
  rfl

private lemma partialNode_eq_two {n size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n) (k : ℕ) (hk : k < size) :
    partialNode nodes j ⟨4 * k + 2, by omega⟩ =
      partialNodeAux nodes j k 2 (4 * k + 2) hk (by omega) := by
  have hdiv : (4 * k + 2) / 4 = k := by omega
  have hmod : (4 * k + 2) % 4 = 2 := by omega
  dsimp only [partialNode]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hdiv, hmod]
  intro _ _
  rfl

private lemma partialNode_eq_three {n size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n) (k : ℕ) (hk : k < size) :
    partialNode nodes j ⟨4 * k + 3, by omega⟩ =
      partialNodeAux nodes j k 3 (4 * k + 3) hk (by omega) := by
  have hdiv : (4 * k + 3) / 4 = k := by omega
  have hmod : (4 * k + 3) % 4 = 3 := by omega
  dsimp only [partialNode]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hdiv, hmod]
  intro _ _
  rfl

private lemma partialNode_toMvPolynomial {n size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (j : Fin n) :
    ∀ k (hk : k < size),
      evalNodeRingAux MvPolynomial.C MvPolynomial.X (partialNode nodes j) (4 * k)
          (by omega) =
        evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes k hk ∧
      evalNodeRingAux MvPolynomial.C MvPolynomial.X (partialNode nodes j) (4 * k + 3)
          (by omega) =
        MvPolynomial.pderiv j (evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hval : evalNodeRingAux MvPolynomial.C MvPolynomial.X (partialNode nodes j) (4 * k)
        (by omega) = evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes k hk := by
      rw [evalNodeRingAux_eq, evalNodeRingAux_eq, partialNode_eq_zero nodes j k hk]
      dsimp only [partialNodeAux]
      cases hnode : nodes ⟨k, hk⟩ with
      | input v => rfl
      | const c => rfl
      | add a b =>
        exact congrArg₂ (· + ·) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)).1
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)).1
      | mul a b =>
        exact congrArg₂ (· * ·) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)).1
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)).1
    refine ⟨hval, ?_⟩
    rw [evalNodeRingAux_eq]
    conv_rhs => rw [evalNodeRingAux_eq]
    rw [partialNode_eq_three nodes j k hk]
    dsimp only [partialNodeAux]
    cases hnode : nodes ⟨k, hk⟩ with
    | input v =>
      rw [MvPolynomial.pderiv_X]
      by_cases hv : v = j
      · subst hv; simp
      · simp [hv]
    | const c =>
      simp
    | add a b =>
      rw [map_add]
      exact congrArg₂ (· + ·) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)).2
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)).2
    | mul a b =>
      have ha1 := (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)).1
      have ha2 := (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)).2
      have hb1 := (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)).1
      have hb2 := (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)).2
      have h1 : evalNodeRingAux MvPolynomial.C MvPolynomial.X (partialNode nodes j) (4 * k + 1)
          (by omega) = MvPolynomial.pderiv j
            (evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes a.1 (Nat.lt_trans a.isLt hk)) *
            evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes b.1 (Nat.lt_trans b.isLt hk) := by
        rw [evalNodeRingAux_eq, partialNode_eq_one nodes j k hk]
        dsimp only [partialNodeAux]
        rw [hnode]
        exact congrArg₂ (· * ·) ha2 hb1
      have h2 : evalNodeRingAux MvPolynomial.C MvPolynomial.X (partialNode nodes j) (4 * k + 2)
          (by omega) =
            evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes a.1 (Nat.lt_trans a.isLt hk) *
            MvPolynomial.pderiv j
              (evalNodeRingAux MvPolynomial.C MvPolynomial.X nodes b.1
                (Nat.lt_trans b.isLt hk)) := by
        rw [evalNodeRingAux_eq, partialNode_eq_two nodes j k hk]
        dsimp only [partialNodeAux]
        rw [hnode]
        exact congrArg₂ (· * ·) ha1 hb2
      simp only [Nat.reduceEqDiff, ↓reduceDIte]
      rw [h1, h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (MvPolynomial.pderiv j _),
        add_comm]

/-- `partialCircuit C j` represents the exact partial derivative `MvPolynomial.pderiv j` of
`C.toMvPolynomial`. -/
@[simp]
theorem toMvPolynomial_partialCircuit {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) (i : Fin m) :
    (C.partialCircuit j).toMvPolynomial i = MvPolynomial.pderiv j (C.toMvPolynomial i) :=
  (partialNode_toMvPolynomial C.nodes j (C.outputs i).1 (C.outputs i).2).2

/-- Evaluating `partialCircuit C j` yields the `j`-th partial derivative of `C.eval`. -/
@[simp]
theorem eval_partialCircuit {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) (z : Fin n → ℂ)
    (i : Fin m) :
    (C.partialCircuit j).eval z i =
      MvPolynomial.eval z (MvPolynomial.pderiv j (C.toMvPolynomial i)) := by
  rw [← eval_toMvPolynomial, toMvPolynomial_partialCircuit]

private def evalBoxNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (X : Fin n → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    ComplexRectInterval :=
  match nodes ⟨k, hk⟩ with
  | .input v => X v
  | .const c => ComplexRectInterval.singleton c
  | .add a b => mInt.boxCAdd u hu0 hu1
      (evalBoxNodeAux mInt u hu0 hu1 X nodes a.1 (Nat.lt_trans a.isLt hk))
      (evalBoxNodeAux mInt u hu0 hu1 X nodes b.1 (Nat.lt_trans b.isLt hk))
  | .mul a b => mInt.boxCMul u hu0 hu1
      (evalBoxNodeAux mInt u hu0 hu1 X nodes a.1 (Nat.lt_trans a.isLt hk))
      (evalBoxNodeAux mInt u hu0 hu1 X nodes b.1 (Nat.lt_trans b.isLt hk))
termination_by k
decreasing_by
  all_goals exact Fin.isLt _

private lemma evalBoxNodeAux_eq {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (X : Fin n → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    evalBoxNodeAux mInt u hu0 hu1 X nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => X v
      | .const c => ComplexRectInterval.singleton c
      | .add a b => mInt.boxCAdd u hu0 hu1
          (evalBoxNodeAux mInt u hu0 hu1 X nodes a.1 (Nat.lt_trans a.isLt hk))
          (evalBoxNodeAux mInt u hu0 hu1 X nodes b.1 (Nat.lt_trans b.isLt hk))
      | .mul a b => mInt.boxCMul u hu0 hu1
          (evalBoxNodeAux mInt u hu0 hu1 X nodes a.1 (Nat.lt_trans a.isLt hk))
          (evalBoxNodeAux mInt u hu0 hu1 X nodes b.1 (Nat.lt_trans b.isLt hk)) := by
  conv_lhs => unfold evalBoxNodeAux

/-- Natural interval extension of an arithmetic circuit `C` in `mInt` (`Section 3.3`). -/
def evalBox {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (X : Fin n → ComplexRectInterval) :
    Fin m → ComplexRectInterval :=
  fun i ↦ evalBoxNodeAux mInt u hu0 hu1 X C.nodes (C.outputs i).1 (C.outputs i).2

private lemma mem_evalBoxNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) {X : Fin n → ComplexRectInterval} {z : Fin n → ℂ}
    (hz : memVecBox X z) {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) :
    ∀ k (hk : k < size),
      (evalBoxNodeAux mInt u hu0 hu1 X nodes k hk).mem
        (evalNodeRingAux (RingHom.id ℂ) z nodes k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [evalBoxNodeAux_eq, evalNodeRingAux_eq]
    cases hnode : nodes ⟨k, hk⟩ with
    | input v => exact hz v
    | const c => simp
    | add a b =>
      exact mInt.mem_boxCAdd hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
    | mul a b =>
      exact mInt.mem_boxCMul hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))

/-- Soundness of the natural interval extension `C.evalBox`. -/
theorem memVecBox_evalBox {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X : Fin n → ComplexRectInterval} {z : Fin n → ℂ} (hz : memVecBox X z) :
    memVecBox (C.evalBox mInt u hu0 hu1 X) (C.eval z) :=
  fun i ↦ mem_evalBoxNodeAux mInt u hu0 hu1 hz C.nodes (C.outputs i).1 (C.outputs i).2

private lemma rep_evalBoxNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X)
    {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1)
    (hnodes : ∀ (i : Fin size) (c : ℂ), nodes i = .const c → IsRepComplexPt F c) :
    ∀ k (hk : k < size), IsRepComplex F (evalBoxNodeAux mInt u hu0 hu1 X nodes k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [evalBoxNodeAux_eq]
    cases hnode : nodes ⟨k, hk⟩ with
    | input v => exact hX v
    | const c => exact complexRectInterval_singleton_rep (hnodes ⟨k, hk⟩ c hnode)
    | add a b =>
      exact mInt.rep_boxCAdd hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
    | mul a b =>
      exact mInt.rep_boxCMul hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))

/-- Representability preservation of `C.evalBox` when `C` has representable constants. -/
theorem rep_evalBox {n m : ℕ} {C : ArithCircuit n m} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hC : C.HasRepConsts F) {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X) :
    IsRepComplexVec F (C.evalBox mInt u hu0 hu1 X) := by
  have hnodes : ∀ (i : Fin C.size) (c : ℂ), C.nodes i = .const c → IsRepComplexPt F c := by
    intro i c hnode
    have hi := hC i
    rw [hnode] at hi
    exact hi
  exact fun i ↦ rep_evalBoxNodeAux mInt u hu0 hu1 hX C.nodes hnodes (C.outputs i).1 (C.outputs i).2

/-- Interval Jacobian extension `□df(X)` obtained by forward-mode automatic differentiation. -/
def evalJacBox {n : ℕ} (C : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (X : Fin n → ComplexRectInterval) :
    Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ (C.partialCircuit j).evalBox mInt u hu0 hu1 X i

/-- Soundness of `C.evalJacBox` against `TauCeti.jacobiMatrixAt C.toMvPolynomial z`. -/
theorem memMatBox_evalJacBox {n : ℕ} (C : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X : Fin n → ComplexRectInterval} {z : Fin n → ℂ} (hz : memVecBox X z) :
    memMatBox (C.evalJacBox mInt u hu0 hu1 X) (TauCeti.jacobiMatrixAt C.toMvPolynomial z) := by
  intro i j
  dsimp only [evalJacBox]
  rw [TauCeti.jacobiMatrixAt_apply, ← eval_partialCircuit]
  exact (C.partialCircuit j).memVecBox_evalBox mInt hu0 hu1 hz i

/-- Representability preservation of `C.evalJacBox`. -/
theorem rep_evalJacBox {n : ℕ} {C : ArithCircuit n n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hC : C.HasRepConsts F) {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X) :
    IsRepComplexMat F (C.evalJacBox mInt u hu0 hu1 X) :=
  fun i j ↦ rep_evalBox (C := C.partialCircuit j) mInt hu0 hu1
    (hasRepConsts_partialCircuit hC mInt.zero_mem mInt.one_mem j) hX i

private lemma complexBoxNorm_boxCAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ M : ℝ} (hM : 1 ≤ M) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCAdd u hu0 hu1 Z W) ≤ M₁ + M₂ + M := by
  have hZ_re : Z.re.abs.hi ≤ M₁ := (le_max_left _ _).trans hZ
  have hZ_im : Z.im.abs.hi ≤ M₁ := (le_max_right _ _).trans hZ
  have hW_re : W.re.abs.hi ≤ M₂ := (le_max_left _ _).trans hW
  have hW_im : W.im.abs.hi ≤ M₂ := (le_max_right _ _).trans hW
  have hre := realInterval_abs_hi_boxAdd_le mInt hu0 hu1 hM h1 h2 hZ_re hW_re
  have him := realInterval_abs_hi_boxAdd_le mInt hu0 hu1 hM h1 h2 hZ_im hW_im
  have hMu : M * u ≤ M := mul_le_of_le_one_right (by linarith) hu1.le
  rw [complexBoxNorm_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
  exact max_le (hre.trans (by linarith)) (him.trans (by linarith))

private lemma complexBoxWidth_boxCAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxWidth (mInt.boxCAdd u hu0 hu1 Z W) ≤
      complexBoxWidth Z + complexBoxWidth W + 2 * M * u := by
  have hre := realInterval_wid_boxAdd_le mInt hu0 hu1 hM
    ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW)
  have him := realInterval_wid_boxAdd_le mInt hu0 hu1 hM
    ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW)
  have hZre : Z.re.wid ≤ complexBoxWidth Z := le_max_left _ _
  have hZim : Z.im.wid ≤ complexBoxWidth Z := le_max_right _ _
  have hWre : W.re.wid ≤ complexBoxWidth W := le_max_left _ _
  have hWim : W.im.wid ≤ complexBoxWidth W := le_max_right _ _
  rw [complexBoxWidth_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
  exact max_le (by linarith) (by linarith)

private lemma complexBoxDist_boxCAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M)
    {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ₁ : complexBoxNorm Z₁ ≤ M) (hW₁ : complexBoxNorm W₁ ≤ M)
    (hZ₂ : complexBoxNorm Z₂ ≤ M) (hW₂ : complexBoxNorm W₂ ≤ M) :
    complexBoxDist (mInt.boxCAdd u hu0 hu1 Z₁ W₁) (mInt.boxCAdd u hu0 hu1 Z₂ W₂) ≤
      complexBoxDist Z₁ Z₂ + complexBoxDist W₁ W₂ + 2 * M * u := by
  have hre := realInterval_dist_boxAdd_le mInt hu0 hu1 hM
    ((le_max_left _ _).trans hZ₁) ((le_max_left _ _).trans hW₁)
    ((le_max_left _ _).trans hZ₂) ((le_max_left _ _).trans hW₂)
  have him := realInterval_dist_boxAdd_le mInt hu0 hu1 hM
    ((le_max_right _ _).trans hZ₁) ((le_max_right _ _).trans hW₁)
    ((le_max_right _ _).trans hZ₂) ((le_max_right _ _).trans hW₂)
  have hZr : realIntervalDist Z₁.re Z₂.re ≤ complexBoxDist Z₁ Z₂ := le_max_left _ _
  have hZi : realIntervalDist Z₁.im Z₂.im ≤ complexBoxDist Z₁ Z₂ := le_max_right _ _
  have hWr : realIntervalDist W₁.re W₂.re ≤ complexBoxDist W₁ W₂ := le_max_left _ _
  have hWi : realIntervalDist W₁.im W₂.im ≤ complexBoxDist W₁ W₂ := le_max_right _ _
  rw [complexBoxDist_def, mInt.boxCAdd_re, mInt.boxCAdd_re, mInt.boxCAdd_im, mInt.boxCAdd_im]
  exact max_le (by linarith) (by linarith)

private lemma complexBoxNorm_boxCMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCMul u hu0 hu1 Z W) ≤
      3 * (M₁ * M₂ + max 1 (M₁ * M₂)) + 1 := by
  set P := max 1 (M₁ * M₂)
  set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := le_trans (le_max_left 1 (M₁ * M₂))
    (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hrr := realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂
    ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW)
  have hii := realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂
    ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW)
  have hri := realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂
    ((le_max_left _ _).trans hZ) ((le_max_right _ _).trans hW)
  have hir := realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂
    ((le_max_right _ _).trans hZ) ((le_max_left _ _).trans hW)
  have hPu : P * u ≤ P := mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
  have hrr' : (mInt.boxMul u hu0 hu1 Z.re W.re).abs.hi ≤ Q := hrr.trans (by linarith)
  have hii' : (mInt.boxMul u hu0 hu1 Z.im W.im).abs.hi ≤ Q := hii.trans (by linarith)
  have hii_neg : (mInt.boxMul u hu0 hu1 Z.im W.im).neg.abs.hi ≤ Q := by
    rwa [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]
  have hri' : (mInt.boxMul u hu0 hu1 Z.re W.im).abs.hi ≤ Q := hri.trans (by linarith)
  have hir' : (mInt.boxMul u hu0 hu1 Z.im W.re).abs.hi ≤ Q := hir.trans (by linarith)
  have hre := realInterval_abs_hi_boxAdd_le mInt hu0 hu1 hQ1 le_rfl le_rfl hrr' hii_neg
  have him := realInterval_abs_hi_boxAdd_le mInt hu0 hu1 hQ1 le_rfl le_rfl hri' hir'
  have hQu : Q * u ≤ Q := mul_le_of_le_one_right (by linarith) hu1.le
  rw [complexBoxNorm_def, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxCMul_im]
  exact max_le (hre.trans (by linarith)) (him.trans (by linarith))

private lemma complexBoxWidth_boxCMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxWidth (mInt.boxCMul u hu0 hu1 Z W) ≤
      2 * M₁ * complexBoxWidth W + 2 * M₂ * complexBoxWidth Z +
        (4 * max 1 (M₁ * M₂) + 2 * (M₁ * M₂ + max 1 (M₁ * M₂))) * u := by
  set P := max 1 (M₁ * M₂)
  set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := le_trans (le_max_left 1 (M₁ * M₂))
    (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hPu : P * u ≤ P := mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
  have hZre : Z.re.abs.hi ≤ M₁ := (le_max_left _ _).trans hZ
  have hZim : Z.im.abs.hi ≤ M₁ := (le_max_right _ _).trans hZ
  have hWre : W.re.abs.hi ≤ M₂ := (le_max_left _ _).trans hW
  have hWim : W.im.abs.hi ≤ M₂ := (le_max_right _ _).trans hW
  have hrr := realInterval_wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZre hWre
  have hii := realInterval_wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZim hWim
  have hri := realInterval_wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZre hWim
  have hir := realInterval_wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZim hWre
  have hrrQ : (mInt.boxMul u hu0 hu1 Z.re W.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZre hWre).trans (by linarith)
  have hiiQ : (mInt.boxMul u hu0 hu1 Z.im W.im).neg.abs.hi ≤ Q := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]
    exact (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZim hWim).trans (by linarith)
  have hriQ : (mInt.boxMul u hu0 hu1 Z.re W.im).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZre hWim).trans (by linarith)
  have hirQ : (mInt.boxMul u hu0 hu1 Z.im W.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZim hWre).trans (by linarith)
  have hre := realInterval_wid_boxAdd_le mInt hu0 hu1 hQ1 hrrQ hiiQ
  have him := realInterval_wid_boxAdd_le mInt hu0 hu1 hQ1 hriQ hirQ
  have hii_neg_wid : (mInt.boxMul u hu0 hu1 Z.im W.im).neg.wid =
      (mInt.boxMul u hu0 hu1 Z.im W.im).wid := by
    simp only [RealInterval.wid_def, RealInterval.neg_lo, RealInterval.neg_hi]; ring
  rw [hii_neg_wid] at hre
  have hZrw : Z.re.wid ≤ complexBoxWidth Z := le_max_left _ _
  have hZiw : Z.im.wid ≤ complexBoxWidth Z := le_max_right _ _
  have hWrw : W.re.wid ≤ complexBoxWidth W := le_max_left _ _
  have hWiw : W.im.wid ≤ complexBoxWidth W := le_max_right _ _
  have hm1 := add_le_add (mul_le_mul_of_nonneg_left hWrw hM₁) (mul_le_mul_of_nonneg_left hZrw hM₂)
  have hm2 := add_le_add (mul_le_mul_of_nonneg_left hWiw hM₁) (mul_le_mul_of_nonneg_left hZiw hM₂)
  have hm3 := add_le_add (mul_le_mul_of_nonneg_left hWiw hM₁) (mul_le_mul_of_nonneg_left hZrw hM₂)
  have hm4 := add_le_add (mul_le_mul_of_nonneg_left hWrw hM₁) (mul_le_mul_of_nonneg_left hZiw hM₂)
  rw [complexBoxWidth_def, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxCMul_im]
  have hp_eq : max 1 (M₁ * M₂) = P := rfl
  rw [hp_eq] at hrr hii hri hir
  exact max_le (by dsimp only [Q] at hre ⊢; linarith) (by dsimp only [Q] at him ⊢; linarith)

private lemma complexBoxDist_boxCMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z₁ Z₂ W₁ W₂ : ComplexRectInterval}
    (hZ₁ : complexBoxNorm Z₁ ≤ M₁) (hW₁ : complexBoxNorm W₁ ≤ M₂)
    (hZ₂ : complexBoxNorm Z₂ ≤ M₁) (hW₂ : complexBoxNorm W₂ ≤ M₂) :
    complexBoxDist (mInt.boxCMul u hu0 hu1 Z₁ W₁) (mInt.boxCMul u hu0 hu1 Z₂ W₂) ≤
      2 * M₁ * complexBoxDist W₁ W₂ + 2 * M₂ * complexBoxDist Z₁ Z₂ +
        (4 * max 1 (M₁ * M₂) + 2 * (M₁ * M₂ + max 1 (M₁ * M₂))) * u := by
  set P := max 1 (M₁ * M₂)
  set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := le_trans (le_max_left 1 (M₁ * M₂))
    (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hPu : P * u ≤ P := mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
  have hZ₁r : Z₁.re.abs.hi ≤ M₁ := (le_max_left _ _).trans hZ₁
  have hZ₁i : Z₁.im.abs.hi ≤ M₁ := (le_max_right _ _).trans hZ₁
  have hZ₂r : Z₂.re.abs.hi ≤ M₁ := (le_max_left _ _).trans hZ₂
  have hZ₂i : Z₂.im.abs.hi ≤ M₁ := (le_max_right _ _).trans hZ₂
  have hW₁r : W₁.re.abs.hi ≤ M₂ := (le_max_left _ _).trans hW₁
  have hW₁i : W₁.im.abs.hi ≤ M₂ := (le_max_right _ _).trans hW₁
  have hW₂r : W₂.re.abs.hi ≤ M₂ := (le_max_left _ _).trans hW₂
  have hW₂i : W₂.im.abs.hi ≤ M₂ := (le_max_right _ _).trans hW₂
  have hrr := realInterval_dist_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁r hW₁r hZ₂r hW₂r
  have hii := realInterval_dist_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁i hW₁i hZ₂i hW₂i
  have hri := realInterval_dist_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁r hW₁i hZ₂r hW₂i
  have hir := realInterval_dist_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁i hW₁r hZ₂i hW₂r
  have hQrr1 : (mInt.boxMul u hu0 hu1 Z₁.re W₁.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁r hW₁r).trans (by linarith)
  have hQrr2 : (mInt.boxMul u hu0 hu1 Z₂.re W₂.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₂r hW₂r).trans (by linarith)
  have hQii1 : (mInt.boxMul u hu0 hu1 Z₁.im W₁.im).neg.abs.hi ≤ Q := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]
    exact (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁i hW₁i).trans (by linarith)
  have hQii2 : (mInt.boxMul u hu0 hu1 Z₂.im W₂.im).neg.abs.hi ≤ Q := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]
    exact (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₂i hW₂i).trans (by linarith)
  have hQri1 : (mInt.boxMul u hu0 hu1 Z₁.re W₁.im).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁r hW₁i).trans (by linarith)
  have hQri2 : (mInt.boxMul u hu0 hu1 Z₂.re W₂.im).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₂r hW₂i).trans (by linarith)
  have hQir1 : (mInt.boxMul u hu0 hu1 Z₁.im W₁.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₁i hW₁r).trans (by linarith)
  have hQir2 : (mInt.boxMul u hu0 hu1 Z₂.im W₂.re).abs.hi ≤ Q :=
    (realInterval_abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZ₂i hW₂r).trans (by linarith)
  have hre := realInterval_dist_boxAdd_le mInt hu0 hu1 hQ1 hQrr1 hQii1 hQrr2 hQii2
  have him := realInterval_dist_boxAdd_le mInt hu0 hu1 hQ1 hQri1 hQir1 hQri2 hQir2
  have hneg_dist : realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.im W₁.im).neg
      (mInt.boxMul u hu0 hu1 Z₂.im W₂.im).neg =
      realIntervalDist (mInt.boxMul u hu0 hu1 Z₁.im W₁.im)
        (mInt.boxMul u hu0 hu1 Z₂.im W₂.im) := by
    rw [realIntervalDist_def, realIntervalDist_def, RealInterval.neg_lo, RealInterval.neg_hi,
      RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg, neg_sub_neg, abs_sub_comm,
      abs_sub_comm (mInt.boxMul u hu0 hu1 Z₂.im W₂.im).lo, max_comm]
  rw [hneg_dist] at hre
  have hZd_r : realIntervalDist Z₁.re Z₂.re ≤ complexBoxDist Z₁ Z₂ := le_max_left _ _
  have hZd_i : realIntervalDist Z₁.im Z₂.im ≤ complexBoxDist Z₁ Z₂ := le_max_right _ _
  have hWd_r : realIntervalDist W₁.re W₂.re ≤ complexBoxDist W₁ W₂ := le_max_left _ _
  have hWd_i : realIntervalDist W₁.im W₂.im ≤ complexBoxDist W₁ W₂ := le_max_right _ _
  have hm1 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have hm2 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  have hm3 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have hm4 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  rw [complexBoxDist_def, mInt.boxCMul_re, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxSub_def,
    mInt.boxCMul_im, mInt.boxCMul_im]
  have hp_eq : max 1 (M₁ * M₂) = P := rfl
  rw [hp_eq] at hrr hii hri hir
  exact max_le (by dsimp only [Q] at hre ⊢; linarith) (by dsimp only [Q] at him ⊢; linarith)

private lemma evalBoxNodeAux_lipschitz_node {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∀ k (hk : k < size), ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
        vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
          complexBoxNorm (evalBoxNodeAux mInt u hu0 hu1 X nodes k hk) ≤ M ∧
          complexBoxWidth (evalBoxNodeAux mInt u hu0 hu1 X nodes k hk) ≤
            L * (vecBoxWidth X + u) ∧
          complexBoxDist (evalBoxNodeAux mInt u hu0 hu1 X nodes k hk)
            (evalBoxNodeAux mInt u hu0 hu1 Y nodes k hk) ≤
            L * (vecBoxDist X Y + u) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases hnode : nodes ⟨k, hk⟩ with
    | input v =>
      refine ⟨R₀, 1, hR₀, zero_le_one, fun {u} hu0 _ {X Y} hX _ ↦ ?_⟩
      rw [evalBoxNodeAux_eq, evalBoxNodeAux_eq, hnode]
      simp only [one_mul]
      have hv_n : complexBoxNorm (X v) ≤ vecBoxNorm X := by
        rw [vecBoxNorm_def]
        simpa [Real.norm_of_nonneg (complexBoxNorm_nonneg (X v))] using
          norm_le_pi_norm (fun i ↦ complexBoxNorm (X i)) v
      have hv_w : complexBoxWidth (X v) ≤ vecBoxWidth X := by
        rw [vecBoxWidth_def]
        simpa [Real.norm_of_nonneg (complexBoxWidth_nonneg (X v))] using
          norm_le_pi_norm (fun i ↦ complexBoxWidth (X i)) v
      have hv_d : complexBoxDist (X v) (Y v) ≤ vecBoxDist X Y := by
        rw [vecBoxDist_def]
        simpa [Real.norm_of_nonneg (complexBoxDist_nonneg (X v) (Y v))] using
          norm_le_pi_norm (fun i ↦ complexBoxDist (X i) (Y i)) v
      exact ⟨hv_n.trans hX, hv_w.trans (le_add_of_nonneg_right hu0.le),
        hv_d.trans (le_add_of_nonneg_right hu0.le)⟩
    | const c =>
      refine ⟨max |c.re| |c.im|, 0, le_max_of_le_left (abs_nonneg _), le_rfl, ?_⟩
      intro u _ _ X Y _ _
      rw [evalBoxNodeAux_eq, evalBoxNodeAux_eq, hnode]
      simp only [zero_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [complexBoxNorm_def, ComplexRectInterval.singleton_re,
          ComplexRectInterval.singleton_im, RealInterval.abs_hi_eq_max_abs,
          RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
          RealInterval.singleton_lo, RealInterval.singleton_hi, max_self, max_self]
      · rw [complexBoxWidth_def, ComplexRectInterval.singleton_re,
          ComplexRectInterval.singleton_im, RealInterval.wid_singleton, RealInterval.wid_singleton,
          max_self]
      · simp [complexBoxDist_def, realIntervalDist_def]
    | add a b =>
      obtain ⟨Ma, La, hMa, hLa, hpa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Mb, Lb, hMb, hLb, hpb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      set M : ℝ := max 1 (max Ma Mb)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMaM : Ma ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hMbM : Mb ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨Ma + Mb + M, La + Lb + 2 * M, by positivity, by positivity, ?_⟩
      intro u hu0 hu1 X Y hX hY
      obtain ⟨han, haw, had⟩ := hpa hu0 hu1 hX hY
      obtain ⟨hbn, hbw, hbd⟩ := hpb hu0 hu1 hX hY
      obtain ⟨hanY, _, _⟩ := hpa hu0 hu1 hY hX
      obtain ⟨hbnY, _, _⟩ := hpb hu0 hu1 hY hX
      rw [evalBoxNodeAux_eq, evalBoxNodeAux_eq, hnode]
      dsimp only
      refine ⟨complexBoxNorm_boxCAdd_le mInt hu0 hu1 hM1 hMaM hMbM han hbn, ?_, ?_⟩
      · have hw := complexBoxWidth_boxCAdd_le mInt hu0 hu1 hM1 (han.trans hMaM) (hbn.trans hMbM)
        have hsum := add_le_add (add_le_add haw hbw) (le_refl (2 * M * u))
        have hlin : La * (vecBoxWidth X + u) + Lb * (vecBoxWidth X + u) + 2 * M * u ≤
            (La + Lb + 2 * M) * (vecBoxWidth X + u) := by
          have h0 : 0 ≤ 2 * M * vecBoxWidth X :=
            mul_nonneg (by positivity) (vecBoxWidth_nonneg X)
          linarith
        exact hw.trans (hsum.trans hlin)
      · have hd := complexBoxDist_boxCAdd_le mInt hu0 hu1 hM1
          (han.trans hMaM) (hbn.trans hMbM) (hanY.trans hMaM) (hbnY.trans hMbM)
        have hsum := add_le_add (add_le_add had hbd) (le_refl (2 * M * u))
        have hlin : La * (vecBoxDist X Y + u) + Lb * (vecBoxDist X Y + u) + 2 * M * u ≤
            (La + Lb + 2 * M) * (vecBoxDist X Y + u) := by
          have h0 : 0 ≤ 2 * M * vecBoxDist X Y :=
            mul_nonneg (by positivity) (vecBoxDist_nonneg X Y)
          linarith
        exact hd.trans (hsum.trans hlin)
    | mul a b =>
      obtain ⟨Ma, La, hMa, hLa, hpa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Mb, Lb, hMb, hLb, hpb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      set P : ℝ := max 1 (Ma * Mb)
      set L_mul : ℝ := 2 * Ma * Lb + 2 * Mb * La + (4 * P + 2 * (Ma * Mb + P))
      have h2Ma : 0 ≤ 2 * Ma := by positivity
      have h2Mb : 0 ≤ 2 * Mb := by positivity
      refine ⟨3 * (Ma * Mb + P) + 1, L_mul, by positivity, by positivity, ?_⟩
      intro u hu0 hu1 X Y hX hY
      obtain ⟨han, haw, had⟩ := hpa hu0 hu1 hX hY
      obtain ⟨hbn, hbw, hbd⟩ := hpb hu0 hu1 hX hY
      obtain ⟨hanY, _, _⟩ := hpa hu0 hu1 hY hX
      obtain ⟨hbnY, _, _⟩ := hpb hu0 hu1 hY hX
      rw [evalBoxNodeAux_eq, evalBoxNodeAux_eq, hnode]
      dsimp only
      refine ⟨complexBoxNorm_boxCMul_le mInt hu0 hu1 hMa hMb han hbn, ?_, ?_⟩
      · have hw := complexBoxWidth_boxCMul_le mInt hu0 hu1 hMa hMb han hbn
        have hw_comb := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hbw h2Ma)
            (mul_le_mul_of_nonneg_left haw h2Mb))
          (le_refl ((4 * P + 2 * (Ma * Mb + P)) * u))
        have hlin : 2 * Ma * (Lb * (vecBoxWidth X + u)) + 2 * Mb * (La * (vecBoxWidth X + u)) +
            (4 * P + 2 * (Ma * Mb + P)) * u ≤ L_mul * (vecBoxWidth X + u) := by
          have h0 : 0 ≤ (4 * P + 2 * (Ma * Mb + P)) * vecBoxWidth X :=
            mul_nonneg (by positivity) (vecBoxWidth_nonneg X)
          dsimp only [L_mul]
          linarith
        exact hw.trans (hw_comb.trans hlin)
      · have hd := complexBoxDist_boxCMul_le mInt hu0 hu1 hMa hMb han hbn hanY hbnY
        have hd_comb := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hbd h2Ma)
            (mul_le_mul_of_nonneg_left had h2Mb))
          (le_refl ((4 * P + 2 * (Ma * Mb + P)) * u))
        have hlin : 2 * Ma * (Lb * (vecBoxDist X Y + u)) + 2 * Mb * (La * (vecBoxDist X Y + u)) +
            (4 * P + 2 * (Ma * Mb + P)) * u ≤ L_mul * (vecBoxDist X Y + u) := by
          have h0 : 0 ≤ (4 * P + 2 * (Ma * Mb + P)) * vecBoxDist X Y :=
            mul_nonneg (by positivity) (vecBoxDist_nonneg X Y)
          dsimp only [L_mul]
          linarith
        exact hd.trans (hd_comb.trans hlin)

/-- Quantitative Lipschitz continuity on bounded box sets (with constant `L` independent of `u`).
Used to prove `\label{prop:lipschitz-continuity}`, without representability assumptions. -/
theorem evalBox_lipschitz_on_bounded {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
      vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
        vecBoxWidth (C.evalBox mInt u hu0 hu1 X) ≤ L * (vecBoxWidth X + u) ∧
        vecBoxDist (C.evalBox mInt u hu0 hu1 X) (C.evalBox mInt u hu0 hu1 Y) ≤
          L * (vecBoxDist X Y + u) := by
  have hex : ∀ i : Fin m, ∃ L_i ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
      {X Y : Fin n → ComplexRectInterval}, vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
        complexBoxWidth ((C.evalBox mInt u hu0 hu1 X) i) ≤ L_i * (vecBoxWidth X + u) ∧
        complexBoxDist ((C.evalBox mInt u hu0 hu1 X) i) ((C.evalBox mInt u hu0 hu1 Y) i) ≤
          L_i * (vecBoxDist X Y + u) := by
    intro i
    obtain ⟨_, L_i, _, hL, hp⟩ := evalBoxNodeAux_lipschitz_node mInt C.nodes hR₀
      (C.outputs i).1 (C.outputs i).2
    exact ⟨L_i, hL, fun {u} hu0 hu1 {X Y} hX hY ↦
      ⟨(hp hu0 hu1 hX hY).2.1, (hp hu0 hu1 hX hY).2.2⟩⟩
  choose Ls hLs_nn hLs using hex
  refine ⟨∑ i : Fin m, Ls i, Finset.sum_nonneg fun i _ ↦ hLs_nn i, ?_⟩
  intro u hu0 hu1 X Y hX hY
  have hsum : ∀ i : Fin m, Ls i ≤ ∑ j : Fin m, Ls j := fun i ↦
    Finset.single_le_sum (f := Ls) (fun j _ ↦ hLs_nn j) (Finset.mem_univ i)
  constructor
  · rw [vecBoxWidth_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hLs_nn i)
      (by linarith [vecBoxWidth_nonneg X]))]
    intro i
    have h1 := (hLs i hu0 hu1 hX hY).1
    have h2 : Ls i * (vecBoxWidth X + u) ≤ (∑ j : Fin m, Ls j) * (vecBoxWidth X + u) :=
      mul_le_mul_of_nonneg_right (hsum i) (by linarith [vecBoxWidth_nonneg X])
    exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩
  · rw [vecBoxDist_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hLs_nn i)
      (by linarith [vecBoxDist_nonneg X Y]))]
    intro i
    have h1 := (hLs i hu0 hu1 hX hY).2
    have h2 : Ls i * (vecBoxDist X Y + u) ≤ (∑ j : Fin m, Ls j) * (vecBoxDist X Y + u) :=
      mul_le_mul_of_nonneg_right (hsum i) (by linarith [vecBoxDist_nonneg X Y])
    exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩

/-- **Proposition 3.1:** Let `C : ArithCircuit n m` have
representable constants and let `K ⊆ ℂ^n` be compact. Then there is `L ≥ 0`, independent of
`u ∈ (0, 1)`, such that for any `X, Y : Fin n → ComplexRectInterval` contained in `K`:
(i) `vecBoxWidth (C.evalBox mInt u X) ≤ L * (vecBoxWidth X + u)`;
(ii) `vecBoxDist (C.evalBox mInt u X) (C.evalBox mInt u Y) ≤ L * (vecBoxDist X Y + u)`. -/
theorem prop_lipschitz_continuity {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (_hC : C.HasRepConsts F) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
      (∀ z, memVecBox X z → z ∈ K) → (∀ z, memVecBox Y z → z ∈ K) →
        vecBoxWidth (C.evalBox mInt u hu0 hu1 X) ≤ L * (vecBoxWidth X + u) ∧
        vecBoxDist (C.evalBox mInt u hu0 hu1 X) (C.evalBox mInt u hu0 hu1 Y) ≤
          L * (vecBoxDist X Y + u) := by
  obtain ⟨R₀, hR₀_ball⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)).mp
    hK.isBounded
  set R : ℝ := max 0 R₀
  have hR_nn : 0 ≤ R := le_max_left 0 R₀
  obtain ⟨L, hL_nn, hL⟩ := C.evalBox_lipschitz_on_bounded mInt hR_nn
  refine ⟨L, hL_nn, fun {u} hu0 hu1 {X Y} hXK hYK ↦ ?_⟩
  have norm_le_R : ∀ (Z : Fin n → ComplexRectInterval),
      (∀ z, memVecBox Z z → z ∈ K) → vecBoxNorm Z ≤ R := by
    intro Z hZK
    obtain ⟨z, hz_mem, hz_eq⟩ := exists_memVecBox_realInfNorm_eq Z
    rw [← hz_eq]
    have hzK : z ∈ K := hZK z hz_mem
    have hz_ball : ‖z‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀_ball hzK
    have hz_inf : realInfNorm z ≤ ‖z‖ := by
      rw [realInfNorm_le_iff (norm_nonneg z)]
      intro i
      exact ⟨(Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i),
        (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)⟩
    exact hz_inf.trans (hz_ball.trans (le_max_right 0 R₀))
  exact hL hu0 hu1 (norm_le_R X hXK) (norm_le_R Y hYK)

/-- Coordinate evaluation of `C.eval` via `C.evalNodeRing`. -/
theorem eval_apply {n m : ℕ} (C : ArithCircuit n m) (z : Fin n → ℂ) (i : Fin m) :
    C.eval z i = C.evalNodeRing (RingHom.id ℂ) z (C.outputs i) := by rfl

/-- Coordinate evaluation of `C.toMvPolynomial` via `C.evalNodeRing`. -/
theorem toMvPolynomial_apply {n m : ℕ} (C : ArithCircuit n m) (i : Fin m) :
    C.toMvPolynomial i = C.evalNodeRing MvPolynomial.C MvPolynomial.X (C.outputs i) := by rfl

/-- Node-step unfolding equation for `C.evalNodeRing`. -/
theorem evalNodeRing_eq {n m : ℕ} {R : Type*} [CommRing R] (C : ArithCircuit n m)
    (cMap : ℂ →+* R) (x : Fin n → R) (k : Fin C.size) :
    C.evalNodeRing cMap x k =
      match C.nodes k with
      | .input v => x v
      | .const c => cMap c
      | .add a b =>
          C.evalNodeRing cMap x ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩ +
            C.evalNodeRing cMap x ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩
      | .mul a b =>
          C.evalNodeRing cMap x ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩ *
            C.evalNodeRing cMap x ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩ := by
  rcases k with ⟨k, hk⟩
  dsimp only [evalNodeRing]
  conv_lhs => unfold evalNodeRingAux
  cases C.nodes ⟨k, hk⟩ <;> rfl

/-- Evaluate node `k` of `C` in interval arithmetic `mInt`. -/
def evalBoxNode {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (X : Fin n → ComplexRectInterval)
    (k : Fin C.size) : ComplexRectInterval :=
  evalBoxNodeAux mInt u hu0 hu1 X C.nodes k.1 k.2

/-- Coordinate evaluation of `C.evalBox` via `C.evalBoxNode`. -/
theorem evalBox_apply {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) (i : Fin m) :
    C.evalBox mInt u hu0 hu1 X i = C.evalBoxNode mInt u hu0 hu1 X (C.outputs i) := by rfl

/-- Node-step unfolding equation for `C.evalBoxNode`. -/
theorem evalBoxNode_eq {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) (k : Fin C.size) :
    C.evalBoxNode mInt u hu0 hu1 X k =
      match C.nodes k with
      | .input v => X v
      | .const c => ComplexRectInterval.singleton c
      | .add a b => mInt.boxCAdd u hu0 hu1
          (C.evalBoxNode mInt u hu0 hu1 X ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩)
          (C.evalBoxNode mInt u hu0 hu1 X ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩)
      | .mul a b => mInt.boxCMul u hu0 hu1
          (C.evalBoxNode mInt u hu0 hu1 X ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩)
          (C.evalBoxNode mInt u hu0 hu1 X ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩) := by
  rcases k with ⟨k, hk⟩
  dsimp only [evalBoxNode]
  conv_lhs => unfold evalBoxNodeAux
  cases C.nodes ⟨k, hk⟩ <;> rfl

/-- Entrywise evaluation of `C.evalJacBox` via `(C.partialCircuit j).evalBox`. -/
@[simp]
theorem evalJacBox_apply {n : ℕ} (C : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) (i j : Fin n) :
    C.evalJacBox mInt u hu0 hu1 X i j = (C.partialCircuit j).evalBox mInt u hu0 hu1 X i := by rfl

/-- Size of `C.partialCircuit j`. -/
@[simp]
theorem partialCircuit_size {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) :
    (C.partialCircuit j).size = 4 * C.size := by rfl

/-- Derivative-node index `4 * k + 3` inside `C.partialCircuit j`. -/
def partialDerivIdx {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) (k : Fin C.size) :
    Fin (C.partialCircuit j).size :=
  ⟨4 * k.1 + 3, by rw [partialCircuit_size]; have := k.isLt; omega⟩

/-- Output index of `C.partialCircuit j` is `partialDerivIdx` of `C.outputs o`. -/
@[simp]
theorem partialCircuit_outputs {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) (o : Fin m) :
    (C.partialCircuit j).outputs o = C.partialDerivIdx j (C.outputs o) := by
  ext
  rfl

/-- Derivative node `partialDerivIdx C j k` of `C.partialCircuit j` satisfies the forward-mode AD
recurrence in interval arithmetic `mInt`. -/
theorem evalBoxNode_partialDerivIdx {n m : ℕ} (C : ArithCircuit n m) (j : Fin n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) (k : Fin C.size) :
    (C.partialCircuit j).evalBoxNode mInt u hu0 hu1 X (C.partialDerivIdx j k) =
      match C.nodes k with
      | .input v => ComplexRectInterval.singleton (if v = j then 1 else 0)
      | .const _ => ComplexRectInterval.singleton 0
      | .add a b => mInt.boxCAdd u hu0 hu1
          ((C.partialCircuit j).evalBoxNode mInt u hu0 hu1 X
            (C.partialDerivIdx j ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩))
          ((C.partialCircuit j).evalBoxNode mInt u hu0 hu1 X
            (C.partialDerivIdx j ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩))
      | .mul a b => mInt.boxCAdd u hu0 hu1
          (mInt.boxCMul u hu0 hu1
            ((C.partialCircuit j).evalBoxNode mInt u hu0 hu1 X
              (C.partialDerivIdx j ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩))
            (C.evalBoxNode mInt u hu0 hu1 X ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩))
          (mInt.boxCMul u hu0 hu1
            (C.evalBoxNode mInt u hu0 hu1 X ⟨a.1, Nat.lt_trans a.isLt k.isLt⟩)
            ((C.partialCircuit j).evalBoxNode mInt u hu0 hu1 X
              (C.partialDerivIdx j ⟨b.1, Nat.lt_trans b.isLt k.isLt⟩))) := by
  have hzero : ∀ (q : ℕ) (hq : q < C.size),
      evalBoxNodeAux mInt u hu0 hu1 X (partialNode C.nodes j) (4 * q) (by omega) =
        evalBoxNodeAux mInt u hu0 hu1 X C.nodes q hq := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      rw [evalBoxNodeAux_eq, evalBoxNodeAux_eq, partialNode_eq_zero C.nodes j q hq]
      dsimp only [partialNodeAux]
      cases C.nodes ⟨q, hq⟩ with
      | input _ => rfl
      | const _ => rfl
      | add a b =>
        exact congrArg₂ (mInt.boxCAdd u hu0 hu1) (ih a.1 a.isLt (Nat.lt_trans a.isLt hq))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hq))
      | mul a b =>
        exact congrArg₂ (mInt.boxCMul u hu0 hu1) (ih a.1 a.isLt (Nat.lt_trans a.isLt hq))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hq))
  rcases k with ⟨k, hk⟩
  dsimp only [evalBoxNode, partialCircuit, partialDerivIdx]
  rw [evalBoxNodeAux_eq, partialNode_eq_three C.nodes j k hk]
  dsimp only [partialNodeAux]
  cases hnode : C.nodes ⟨k, hk⟩ with
  | input _ => rfl
  | const _ => rfl
  | add _ _ => rfl
  | mul a b =>
    simp only [Nat.reduceEqDiff, ↓reduceDIte]
    have h1 : evalBoxNodeAux mInt u hu0 hu1 X (partialNode C.nodes j) (4 * k + 1) (by omega) =
        mInt.boxCMul u hu0 hu1
          (evalBoxNodeAux mInt u hu0 hu1 X (partialNode C.nodes j) (4 * a.1 + 3)
            (by have := a.isLt; omega))
          (evalBoxNodeAux mInt u hu0 hu1 X C.nodes b.1 (Nat.lt_trans b.isLt hk)) := by
      rw [evalBoxNodeAux_eq, partialNode_eq_one C.nodes j k hk]
      dsimp only [partialNodeAux]
      rw [hnode]
      exact congrArg (mInt.boxCMul u hu0 hu1 _) (hzero b.1 (Nat.lt_trans b.isLt hk))
    have h2 : evalBoxNodeAux mInt u hu0 hu1 X (partialNode C.nodes j) (4 * k + 2) (by omega) =
        mInt.boxCMul u hu0 hu1
          (evalBoxNodeAux mInt u hu0 hu1 X C.nodes a.1 (Nat.lt_trans a.isLt hk))
          (evalBoxNodeAux mInt u hu0 hu1 X (partialNode C.nodes j) (4 * b.1 + 3)
            (by have := b.isLt; omega)) := by
      rw [evalBoxNodeAux_eq, partialNode_eq_two C.nodes j k hk]
      dsimp only [partialNodeAux]
      rw [hnode]
      exact congrArg₂ (mInt.boxCMul u hu0 hu1) (hzero a.1 (Nat.lt_trans a.isLt hk)) rfl
    rw [h1, h2]

end ArithCircuit

end Circuits

end

end Papers.arxiv_2401_17973

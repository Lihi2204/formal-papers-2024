module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2409_07332.BlockEncoding
public import Papers.arxiv_2409_07332.QSP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise QSVT Circuit, State Preparation, Amplitude Amplification, Priors, and Resource Costs

Formalization of Sections 2.2 (`section:circuit`, Fig. 5, Eq. 2), 2.3 (`section:state_prep`,
Eqs. 3–4), 2.4 (`section:resource`, Eqs. 5–6), and 4.2 (Priors) of O'Brien and Sünderhauf,
"Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.QSVTBasis`:
  computational basis `Bool × BEBasis lMax n` for the Fig. 5 circuit registers
  `(flag1, f, flags, x)`.
* `Papers.arxiv_2409_07332.piecewiseQSVT`:
  the bundled unitary operator of the Fig. 5 piecewise indefinite-parity QSVT circuit.
* `Papers.arxiv_2409_07332.qsvtToffoliCost`, `statePrepToffoliCost`, `totalQubitCount`:
  exact Toffoli and qubit counts from Section 2.4 (lines 550–560).

## Main results

* `Papers.arxiv_2409_07332.exists_piecewiseQSVT_blockEncoding`:
  **Equation (2)** (`eq:qsvt_blockencoding`, line 179) — for any `F : PiecewisePoly n`, there
  exist real phase angles `Φ` such that `piecewiseQSVT` block-encodes the diagonal matrix with
  entries `p_{s_x}(1 - 2 * (x mod L_{s_x}) / L_{s_x})`.
* `Papers.arxiv_2409_07332.piecewiseQSVT_apply_uniform`:
  **Equation (3)** (line 536) — applying the piecewise QSVT circuit to `|0⟩^{⊗ l_max+2} ⊗ |+⟩^{⊗ n}`
  produces `|desiredState F⟩ |0⟩^{⊗ l_max+2} + |junk⟩` with orthogonal junk.
* `Papers.arxiv_2409_07332.amplitudeAmplification_iterate` and
  `Papers.arxiv_2409_07332.amplitudeAmplification_steps_bound`:
  exact 2D amplitude amplification dynamics and the **Equation (4)** (line 540) step bound
  `O(√(N / ∑_x p(x)²))` together with the `p̃_max √N` rescaling bound (lines 542–544).
* `Papers.arxiv_2409_07332.piecewiseQSVT_apply_prior`:
  Section 4.2 (line 742) prior-distribution state preparation identity.
* `Papers.arxiv_2409_07332.statePrepToffoliCost_bound`,
  `Papers.arxiv_2409_07332.statePrepToffoliCost_linear_segments`, and
  `Papers.arxiv_2409_07332.totalQubitCount_eq`:
  **Equations (5)–(6)** and the exact `2n + 2l_max + (2d + 1) b + 5` qubit count (lines 550–560).
-/

public section

namespace Papers.arxiv_2409_07332

open Cslib.Quantum
open scoped Matrix

/-! ### Fig. 5: Piecewise Indefinite-Parity QSVT Circuit Operators -/

/-- Computational basis `Bool × BEBasis lMax n` for the Fig. 5 circuit registers
`(flag1, f, flags, x)`, where the outer `Bool` is the QSVT ancilla `flag1`. -/
public abbrev QSVTBasis (lMax n : ℕ) : Type :=
  Bool × BEBasis lMax n

/-- All-zero flag tuple `(flag1 = 0, f = 0, flags = 0^{lMax})` for computational state `x`. -/
public def qsvtZeroFlag {lMax n : ℕ} (x : Fin n → Bool) : QSVTBasis lMax n :=
  (false, false, fun _ ↦ false, x)

/-- Multiplexed single-qubit rotation `∑_x R_X(θ_{s_x}) ⊗ I_{f,flags} ⊗ |x⟩⟨x|` acting on `flag1`
conditioned on the segment `s_x` of `x` (Fig. 5, lines 487, 496, 505, 514, 523). -/
public noncomputable def multiplexedRxMatrix {n : ℕ} (P : DyadicPartition n)
    (θ : Fin P.numSegments → ℝ) :
    Matrix (QSVTBasis P.maxLogLen n) (QSVTBasis P.maxLogLen n) ℂ :=
  fun (q', b') (q, b) ↦
    if b' = b then rxMatrix (θ (P.segOf (bitsToNatEquiv n b.2.2))) q' q else 0

/-- Unitarity of `multiplexedRxMatrix`. -/
public theorem multiplexedRxMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n)
    (θ : Fin P.numSegments → ℝ) :
    multiplexedRxMatrix P θ ∈ Matrix.unitaryGroup (QSVTBasis P.maxLogLen n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hrow : ∀ r : Bool,
      (∑ c : BEBasis P.maxLogLen n,
        multiplexedRxMatrix P θ (q', b') (r, c) *
          (star (multiplexedRxMatrix P θ)) (r, c) (q, b)) =
      if b' = b then
        rxMatrix (θ (P.segOf (bitsToNatEquiv n b.2.2))) q' r *
          (star (rxMatrix (θ (P.segOf (bitsToNatEquiv n b.2.2))))) r q
      else 0 := by
    intro r
    by_cases hbb : b' = b
    · subst hbb
      simp only [ite_true]
      rw [Finset.sum_eq_single b']
      · simp [multiplexedRxMatrix]
      · intro c _ hcb
        simp [multiplexedRxMatrix, hcb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hbb, ite_false]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hcb : c = b
      · subst hcb; simp [multiplexedRxMatrix, hbb]
      · simp [multiplexedRxMatrix, Ne.symm hcb]
  simp_rw [hrow]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true, Prod.mk.injEq, and_true]
    have hu := Matrix.mem_unitaryGroup_iff.mp
      (rxMatrix_mem_unitaryGroup (θ (P.segOf (bitsToNatEquiv n b'.2.2))))
    have hent := congrFun (congrFun hu q') q
    simpa [Matrix.mul_apply, Matrix.one_apply] using hent
  · simp [hbb]

/-- Negative-controlled multi-qubit phase gate `P_0` of Fig. 5 (lines 490, 507): applies `-1` to
`|flag1 = 0, f = 0, flags = 0^{lMax}⟩` and `+1` to all other basis states. -/
public def reflectZeroMatrix (lMax n : ℕ) :
    Matrix (QSVTBasis lMax n) (QSVTBasis lMax n) ℂ :=
  Matrix.diagonal fun (q, b) ↦
    if q = false ∧ b.1 = false ∧ b.2.1 = fun _ ↦ false then (-1 : ℂ) else 1

/-- Unitarity of `reflectZeroMatrix`. -/
public theorem reflectZeroMatrix_mem_unitaryGroup (lMax n : ℕ) :
    reflectZeroMatrix lMax n ∈ Matrix.unitaryGroup (QSVTBasis lMax n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold reflectZeroMatrix
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases h : p = q
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> simp [*]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Positive-controlled multi-qubit phase gate `P_1` of Fig. 5 (lines 503, 520): applies `-1` to
`|flag1 = 1, f = 0, flags = 0^{lMax}⟩` and `+1` to all other basis states. -/
public def reflectOneMatrix (lMax n : ℕ) :
    Matrix (QSVTBasis lMax n) (QSVTBasis lMax n) ℂ :=
  Matrix.diagonal fun (q, b) ↦
    if q = true ∧ b.1 = false ∧ b.2.1 = fun _ ↦ false then (-1 : ℂ) else 1

/-- Unitarity of `reflectOneMatrix`. -/
public theorem reflectOneMatrix_mem_unitaryGroup (lMax n : ℕ) :
    reflectOneMatrix lMax n ∈ Matrix.unitaryGroup (QSVTBasis lMax n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold reflectOneMatrix
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases h : p = q
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> simp [*]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Negative-controlled linear block encoding `C_0(U)` of Fig. 5 (lines 492, 510): applies
`linearBlockEncoding P` when `flag1 = 0` and identity when `flag1 = 1`. -/
public noncomputable def ctrlZeroUMatrix {n : ℕ} (P : DyadicPartition n) :
    Matrix (QSVTBasis P.maxLogLen n) (QSVTBasis P.maxLogLen n) ℂ :=
  fun (q', b') (q, b) ↦
    if q' = q then
      if q then (if b' = b then 1 else 0) else (linearBlockEncoding P).val b' b
    else 0

/-- Unitarity of `ctrlZeroUMatrix`. -/
public theorem ctrlZeroUMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n) :
    ctrlZeroUMatrix P ∈ Matrix.unitaryGroup (QSVTBasis P.maxLogLen n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hq : q' = q
  · subst hq
    rw [Finset.sum_eq_single q']
    · cases q'
      · simp only [ctrlZeroUMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and]
        have hu := Matrix.mem_unitaryGroup_iff.mp (linearBlockEncoding P).property
        have hent := congrFun (congrFun hu b') b
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply] using hent
      · simp only [ctrlZeroUMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          ite_true, Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single b]
        · by_cases hbb : b' = b <;> simp [hbb]
        · intro c _ hcb; simp [hcb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hrq
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [ctrlZeroUMatrix, hrq.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Prod.mk.injEq, hq, false_and, ite_false]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hrq' : q' = r
    · subst hrq'
      simp [ctrlZeroUMatrix, Ne.symm hq]
    · simp [ctrlZeroUMatrix, hrq']

/-- Positive-controlled linear block encoding `C_1(U)` of Fig. 5 (lines 500, 518): applies
`linearBlockEncoding P` when `flag1 = 1` and identity when `flag1 = 0`. -/
public noncomputable def ctrlOneUMatrix {n : ℕ} (P : DyadicPartition n) :
    Matrix (QSVTBasis P.maxLogLen n) (QSVTBasis P.maxLogLen n) ℂ :=
  fun (q', b') (q, b) ↦
    if q' = q then
      if q then (linearBlockEncoding P).val b' b else (if b' = b then 1 else 0)
    else 0

/-- Unitarity of `ctrlOneUMatrix`. -/
public theorem ctrlOneUMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n) :
    ctrlOneUMatrix P ∈ Matrix.unitaryGroup (QSVTBasis P.maxLogLen n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hq : q' = q
  · subst hq
    rw [Finset.sum_eq_single q']
    · cases q'
      · simp only [ctrlOneUMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single b]
        · by_cases hbb : b' = b <;> simp [hbb]
        · intro c _ hcb; simp [hcb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [ctrlOneUMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          ite_true, Prod.mk.injEq, true_and]
        have hu := Matrix.mem_unitaryGroup_iff.mp (linearBlockEncoding P).property
        have hent := congrFun (congrFun hu b') b
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply] using hent
    · intro r _ hrq
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [ctrlOneUMatrix, hrq.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Prod.mk.injEq, hq, false_and, ite_false]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hrq' : q' = r
    · subst hrq'
      simp [ctrlOneUMatrix, Ne.symm hq]
    · simp [ctrlOneUMatrix, hrq']

/-- Matrix of the full Fig. 5 piecewise indefinite-parity QSVT circuit (`2d` queries to `U` and
`2d + 1` multiplexed rotations `Φ : Fin S → Fin (2d + 1) → ℝ`). -/
public noncomputable def piecewiseQSVTMatrix {n : ℕ} (P : DyadicPartition n) :
    (d : ℕ) → (Fin P.numSegments → Fin (2 * d + 1) → ℝ) →
      Matrix (QSVTBasis P.maxLogLen n) (QSVTBasis P.maxLogLen n) ℂ
  | 0, Φ => multiplexedRxMatrix P (fun s ↦ Φ s 0)
  | d + 1, Φ =>
    multiplexedRxMatrix P (fun s ↦ Φ s ⟨2 * d + 2, by omega⟩) *
      reflectOneMatrix P.maxLogLen n *
      ctrlOneUMatrix P *
      multiplexedRxMatrix P (fun s ↦ Φ s ⟨2 * d + 1, by omega⟩) *
      ctrlZeroUMatrix P *
      reflectZeroMatrix P.maxLogLen n *
      piecewiseQSVTMatrix P d (fun s i ↦ Φ s ⟨i.val, by omega⟩)

/-- Unitarity of `piecewiseQSVTMatrix`. -/
public theorem piecewiseQSVTMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n) :
    ∀ (d : ℕ) (Φ : Fin P.numSegments → Fin (2 * d + 1) → ℝ),
      piecewiseQSVTMatrix P d Φ ∈ Matrix.unitaryGroup (QSVTBasis P.maxLogLen n) ℂ
  | 0, Φ => multiplexedRxMatrix_mem_unitaryGroup P _
  | d + 1, Φ => by
    unfold piecewiseQSVTMatrix
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
        (multiplexedRxMatrix_mem_unitaryGroup P _)
        (reflectOneMatrix_mem_unitaryGroup P.maxLogLen n))
        (ctrlOneUMatrix_mem_unitaryGroup P))
        (multiplexedRxMatrix_mem_unitaryGroup P _))
        (ctrlZeroUMatrix_mem_unitaryGroup P))
        (reflectZeroMatrix_mem_unitaryGroup P.maxLogLen n))
        (piecewiseQSVTMatrix_mem_unitaryGroup P d _)

/-- Bundled unitary operator of the Fig. 5 piecewise indefinite-parity QSVT circuit. -/
public noncomputable def piecewiseQSVT {n : ℕ} (P : DyadicPartition n) (d : ℕ)
    (Φ : Fin P.numSegments → Fin (2 * d + 1) → ℝ) :
    Matrix.unitaryGroup (QSVTBasis P.maxLogLen n) ℂ :=
  ⟨piecewiseQSVTMatrix P d Φ, piecewiseQSVTMatrix_mem_unitaryGroup P d Φ⟩

/-! ### 2D Invariant-Subspace Reduction and Equation (2) -/

/-- Tensor product of a 1-qubit spinor `c : Bool → ℂ` with a block-encoding state `v`. -/
private def tensorVec {lMax n : ℕ} (c : Bool → ℂ) (v : BEBasis lMax n → ℂ) :
    QSVTBasis lMax n → ℂ :=
  fun (q, b) ↦ c q * v b

/-- Reflection sign on the block-encoding flag register (`-1` on `(false, 0^{lMax})`, `+1` else). -/
private def beReflSign {lMax n : ℕ} (b : BEBasis lMax n) : ℂ :=
  if b.1 = false ∧ b.2.1 = fun _ ↦ false then -1 else 1

/-- Flag reflection matrix `R_BE` on `BEBasis lMax n`. -/
private def beReflMatrix (lMax n : ℕ) : Matrix (BEBasis lMax n) (BEBasis lMax n) ℂ :=
  Matrix.diagonal beReflSign

private theorem multiplexedRx_mulVec_tensorVec {n : ℕ} (P : DyadicPartition n)
    (θ : Fin P.numSegments → ℝ) (x : Fin n → Bool) (c : Bool → ℂ)
    (v : BEBasis P.maxLogLen n → ℂ)
    (hv : ∀ a k y, y ≠ x → v (a, k, y) = 0) :
    multiplexedRxMatrix P θ *ᵥ tensorVec c v =
      tensorVec (rxMatrix (θ (P.segOf (bitsToNatEquiv n x))) *ᵥ c) v := by
  funext ⟨q', b'⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ q : Bool,
      (∑ b : BEBasis P.maxLogLen n,
        multiplexedRxMatrix P θ (q', b') (q, b) * tensorVec c v (q, b)) =
      rxMatrix (θ (P.segOf (bitsToNatEquiv n b'.2.2))) q' q * (c q * v b') := by
    intro q
    rw [Finset.sum_eq_single b']
    · simp [multiplexedRxMatrix, tensorVec]
    · intro b _ hbb; simp [multiplexedRxMatrix, hbb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  by_cases hbx : b'.2.2 = x
  · simp only [tensorVec, Matrix.mulVec, dotProduct, hbx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  · rcases b' with ⟨a', k', y'⟩
    have hv0 : v (a', k', y') = 0 := hv a' k' y' hbx
    simp [tensorVec, hv0]

private theorem ctrlZeroU_reflectZero_mulVec_tensorVec {n : ℕ} (P : DyadicPartition n)
    (c : Bool → ℂ) (v : BEBasis P.maxLogLen n → ℂ) (z : ℂ)
    (heig : ((linearBlockEncoding P).val * beReflMatrix P.maxLogLen n) *ᵥ v = z • v) :
    (ctrlZeroUMatrix P * reflectZeroMatrix P.maxLogLen n) *ᵥ tensorVec c v =
      tensorVec (diagZ0 z *ᵥ c) v := by
  funext ⟨q', b'⟩
  rw [← Matrix.mulVec_mulVec]
  have hrefl : reflectZeroMatrix P.maxLogLen n *ᵥ tensorVec c v =
      fun (q, b) ↦ (if q then c true * v b else c false * (beReflSign b * v b)) := by
    funext ⟨q, b⟩
    simp only [reflectZeroMatrix, Matrix.mulVec_diagonal, tensorVec, beReflSign]
    cases q <;> simp [mul_left_comm]
  rw [hrefl, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q']
  · cases q'
    · simp only [ctrlZeroUMatrix, ite_true, Bool.false_eq_true, ite_false]
      have hsum :
          (∑ b : BEBasis P.maxLogLen n,
            (linearBlockEncoding P).val b' b * (c false * (beReflSign b * v b))) =
          c false * (((linearBlockEncoding P).val * beReflMatrix P.maxLogLen n) *ᵥ v) b' := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [beReflMatrix, Matrix.mulVec_diagonal]
        ring
      rw [hsum, heig, Pi.smul_apply, smul_eq_mul]
      simp only [tensorVec, Matrix.mulVec, dotProduct, Fintype.sum_bool, diagZ0_apply,
        Bool.false_eq_true, ite_true, ite_false, zero_mul, zero_add]
      ring
    · simp only [ctrlZeroUMatrix, ite_true]
      rw [Finset.sum_eq_single b']
      · simp [tensorVec, Matrix.mulVec, dotProduct, diagZ0_apply]
      · intro b _ hbb; simp [hbb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ctrlZeroUMatrix, hr.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem reflectOne_ctrlOneU_mulVec_tensorVec {n : ℕ} (P : DyadicPartition n)
    (c : Bool → ℂ) (v : BEBasis P.maxLogLen n → ℂ) (z : ℂ)
    (heig : (beReflMatrix P.maxLogLen n * (linearBlockEncoding P).val) *ᵥ v = z⁻¹ • v) :
    (reflectOneMatrix P.maxLogLen n * ctrlOneUMatrix P) *ᵥ tensorVec c v =
      tensorVec (diagZ1 z *ᵥ c) v := by
  funext ⟨q', b'⟩
  rw [← Matrix.mulVec_mulVec, reflectOneMatrix, Matrix.mulVec_diagonal]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q']
  · cases q'
    · simp only [ctrlOneUMatrix, ite_true, Bool.false_eq_true, ite_false, false_and, one_mul]
      rw [Finset.sum_eq_single b']
      · simp [tensorVec, Matrix.mulVec, dotProduct, diagZ1_apply]
      · intro b _ hbb; simp [hbb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ctrlOneUMatrix, ite_true, true_and]
      have hsum :
          (if b'.1 = false ∧ b'.2.1 = fun _ ↦ false then (-1 : ℂ) else 1) *
            (∑ b : BEBasis P.maxLogLen n,
              (linearBlockEncoding P).val b' b * tensorVec c v (true, b))
          = c true * ((beReflMatrix P.maxLogLen n * (linearBlockEncoding P).val) *ᵥ v) b' := by
        rw [← Matrix.mulVec_mulVec, beReflMatrix, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [beReflSign, tensorVec]
        ring
      rw [hsum, heig, Pi.smul_apply, smul_eq_mul]
      simp only [tensorVec, Matrix.mulVec, dotProduct, Fintype.sum_bool, diagZ1_apply,
        Bool.true_eq_false, ite_true, ite_false, zero_mul, add_zero]
      ring
  · intro r _ hr
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ctrlOneUMatrix, hr.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact inductive action of `piecewiseQSVTMatrix` on any simultaneous eigenvector `v` of
`U * R_BE` (eigenvalue `z`) and `R_BE * U` (eigenvalue `z⁻¹`) supported on fiber `x`. -/
private theorem piecewiseQSVTMatrix_mulVec_tensorVec {n : ℕ} (P : DyadicPartition n)
    (x : Fin n → Bool) (v : BEBasis P.maxLogLen n → ℂ) (z : ℂ)
    (hv : ∀ a k y, y ≠ x → v (a, k, y) = 0)
    (heig0 : ((linearBlockEncoding P).val * beReflMatrix P.maxLogLen n) *ᵥ v = z • v)
    (heig1 : (beReflMatrix P.maxLogLen n * (linearBlockEncoding P).val) *ᵥ v = z⁻¹ • v) :
    ∀ (d : ℕ) (Φ : Fin P.numSegments → Fin (2 * d + 1) → ℝ) (c : Bool → ℂ),
      piecewiseQSVTMatrix P d Φ *ᵥ tensorVec c v =
        tensorVec (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) z *ᵥ c) v
  | 0, Φ, c => by
    rw [piecewiseQSVTMatrix, qspProduct_zero]
    exact multiplexedRx_mulVec_tensorVec P (fun s ↦ Φ s 0) x c v hv
  | d + 1, Φ, c => by
    have ih := piecewiseQSVTMatrix_mulVec_tensorVec P x v z hv heig0 heig1 d
      (fun s i ↦ Φ s ⟨i.val, by omega⟩) c
    have hassoc :
        piecewiseQSVTMatrix P (d + 1) Φ *ᵥ tensorVec c v =
          multiplexedRxMatrix P (fun s ↦ Φ s ⟨2 * d + 2, by omega⟩) *ᵥ
            ((reflectOneMatrix P.maxLogLen n * ctrlOneUMatrix P) *ᵥ
              (multiplexedRxMatrix P (fun s ↦ Φ s ⟨2 * d + 1, by omega⟩) *ᵥ
                ((ctrlZeroUMatrix P * reflectZeroMatrix P.maxLogLen n) *ᵥ
                  (piecewiseQSVTMatrix P d (fun s i ↦ Φ s ⟨i.val, by omega⟩) *ᵥ
                    tensorVec c v)))) := by
      simp only [piecewiseQSVTMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hassoc, ih,
      ctrlZeroU_reflectZero_mulVec_tensorVec P _ v z heig0,
      multiplexedRx_mulVec_tensorVec P _ x _ v hv,
      reflectOne_ctrlOneU_mulVec_tensorVec P _ v z heig1,
      multiplexedRx_mulVec_tensorVec P _ x _ v hv]
    congr 1
    rw [qspProduct_succ]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

/-- Standard basis vector `|0, 0^{lMax}, x⟩` in `BEBasis lMax n → ℂ`. -/
private def beZeroKet {lMax n : ℕ} (x : Fin n → Bool) : BEBasis lMax n → ℂ :=
  fun b ↦ if b = (false, fun _ ↦ false, x) then 1 else 0

private theorem beZeroKet_support {lMax n : ℕ} (x : Fin n → Bool) :
    ∀ a k y, y ≠ x → beZeroKet (lMax := lMax) x (a, k, y) = 0 := by
  intro a k y hyx
  simp only [beZeroKet, Prod.mk.injEq]
  exact ite_eq_right_iff.mpr fun h ↦ (hyx h.2.2).elim

private theorem linearBlockEncoding_mulVec_beZeroKet_norm_sq {n : ℕ} (P : DyadicPartition n)
    (x : Fin n → Bool) :
    ∑ b : BEBasis P.maxLogLen n,
        ‖((linearBlockEncoding P).val *ᵥ beZeroKet x) b‖ ^ 2 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (linearBlockEncoding P).property
  have hdiag : ((star (linearBlockEncoding P).val) * (linearBlockEncoding P).val)
      (false, fun _ ↦ false, x) (false, fun _ ↦ false, x) = 1 := by
    rw [hu, Matrix.one_apply_eq]
  have hcol : ∀ b : BEBasis P.maxLogLen n,
      ((linearBlockEncoding P).val *ᵥ beZeroKet x) b =
        (linearBlockEncoding P).val b (false, fun _ ↦ false, x) := by
    intro b
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (false, fun _ ↦ false, x)]
    · simp [beZeroKet]
    · intro c _ hc; simp [beZeroKet, hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  have hsum_c :
      (∑ b : BEBasis P.maxLogLen n,
        ((‖(linearBlockEncoding P).val b (false, fun _ ↦ false, x)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← hdiag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_mul']
    norm_cast
  exact_mod_cast hsum_c

/-- Exact top-left entry formula for `piecewiseQSVTMatrix`: diagonal in `|x⟩` with entry equal to
the average of `qspProduct d (Φ s_x) (λ_+(t_x)) false false` and
`qspProduct d (Φ s_x) (λ_-(t_x)) false false`. -/
public theorem piecewiseQSVT_topLeft_entry {n : ℕ} (P : DyadicPartition n) (d : ℕ)
    (Φ : Fin P.numSegments → Fin (2 * d + 1) → ℝ) (y x : Fin n → Bool) :
    (piecewiseQSVT P d Φ).val (qsvtZeroFlag y) (qsvtZeroFlag x) =
      if y = x then
        (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x)))
            (qspEigenPlus (P.samplePoint (bitsToNatEquiv n x))) false false +
         qspProduct d (Φ (P.segOf (bitsToNatEquiv n x)))
            (qspEigenMinus (P.samplePoint (bitsToNatEquiv n x))) false false) / 2
      else 0 := by
  let U := (linearBlockEncoding P).val
  let e0 : BEBasis P.maxLogLen n → ℂ := beZeroKet x
  let t : ℝ := P.samplePoint (bitsToNatEquiv n x)
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := P.samplePoint_mem_Icc (bitsToNatEquiv n x)
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hU0_entry : (U *ᵥ e0) (false, fun _ ↦ false, x) = (t : ℂ) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (false, fun _ ↦ false, x)]
    · simp [e0, beZeroKet, U, linearBlockEncoding_topLeft_entry, t]
    · intro b _ hb; simp [e0, beZeroKet, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU0_supp : ∀ a k z, z ≠ x → (U *ᵥ e0) (a, k, z) = 0 := by
    intro a k z hzx
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (false, fun _ ↦ false, x)]
    · simp [e0, beZeroKet, U, linearBlockEncoding_blockDiagonal P a false k _ hzx]
    · intro b _ hb; simp [e0, beZeroKet, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUU : U * U = 1 := by
    have := congrArg Subtype.val (linearBlockEncoding_mul_self P)
    simpa [U] using this
  have hcol_eq : ∀ q : QSVTBasis P.maxLogLen n,
      (piecewiseQSVT P d Φ).val q (qsvtZeroFlag x) =
        (piecewiseQSVTMatrix P d Φ *ᵥ
          tensorVec (fun a ↦ if a = false then 1 else 0) e0) q := by
    intro q
    change (piecewiseQSVTMatrix P d Φ) q (qsvtZeroFlag x) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (qsvtZeroFlag x)]
    · simp [qsvtZeroFlag, tensorVec, e0, beZeroKet]
    · intro r _ hr
      have h0 : tensorVec (fun a ↦ if a = false then 1 else 0) e0 r = 0 := by
        rcases r with ⟨qa, ba⟩
        by_cases hq0 : qa = false
        · subst hq0
          have hbne : ba ≠ (false, fun _ ↦ false, x) := fun h ↦ hr (by simp [qsvtZeroFlag, h])
          simp [tensorVec, e0, beZeroKet, hbne]
        · simp [tensorVec, hq0]
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcol_eq (qsvtZeroFlag y)]
  by_cases hs0 : 1 - t ^ 2 = 0
  · -- Degenerate boundary `|t| = 1`: `U *ᵥ e0 = t • e0`
    have hU0_eq : U *ᵥ e0 = (t : ℂ) • e0 := by
      have hnorm := linearBlockEncoding_mulVec_beZeroKet_norm_sq P x
      have hsum_other :
          ∑ b ∈ Finset.univ.erase (false, fun _ ↦ false, x), ‖(U *ᵥ e0) b‖ ^ 2 = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun b ↦ ‖(U *ᵥ e0) b‖ ^ 2)
          (Finset.mem_univ (false, fun _ ↦ false, x))
        rw [hU0_entry, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hadd
        have : t ^ 2 = 1 := by linarith
        linarith
      funext b
      by_cases hb : b = (false, fun _ ↦ false, x)
      · subst hb; simp [e0, beZeroKet, hU0_entry]
      · have h0 : ‖(U *ᵥ e0) b‖ ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hsum_other b
            (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
        have hnorm0 : ‖(U *ᵥ e0) b‖ = 0 := by nlinarith [norm_nonneg ((U *ᵥ e0) b)]
        simp [e0, beZeroKet, hb, norm_eq_zero.mp hnorm0]
    have hRefl_e0 : beReflMatrix P.maxLogLen n *ᵥ e0 = (-1 : ℂ) • e0 := by
      funext b
      rw [beReflMatrix, Matrix.mulVec_diagonal]
      by_cases hb : b = (false, fun _ ↦ false, x)
      · subst hb; simp [beReflSign, e0, beZeroKet]
      · simp [e0, beZeroKet, hb]
    have heig_eq : qspEigenPlus t = (-t : ℂ) ∧ qspEigenMinus t = (-t : ℂ) := by
      simp [qspEigenPlus_eq, qspEigenMinus_eq, hs0]
    have hinv : (qspEigenPlus t)⁻¹ = (-t : ℂ) := by
      rw [inv_eq_of_mul_eq_one_right (qspEigenPlus_mul_qspEigenMinus ht), heig_eq.2]
    have heig0 : (U * beReflMatrix P.maxLogLen n) *ᵥ e0 = qspEigenPlus t • e0 := by
      rw [← Matrix.mulVec_mulVec, hRefl_e0, Matrix.mulVec_smul, hU0_eq, smul_smul, heig_eq.1]
      congr 1; ring
    have heig1 : (beReflMatrix P.maxLogLen n * U) *ᵥ e0 = (qspEigenPlus t)⁻¹ • e0 := by
      rw [← Matrix.mulVec_mulVec, hU0_eq, Matrix.mulVec_smul, hRefl_e0, smul_smul, hinv]
      congr 1; ring
    rw [piecewiseQSVTMatrix_mulVec_tensorVec P x e0 (qspEigenPlus t) (beZeroKet_support x)
      heig0 heig1 d Φ _]
    have hqsp_false :
        (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) (qspEigenPlus t) *ᵥ
          fun a ↦ if a = false then 1 else 0) false =
        qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) (qspEigenPlus t) false false := by
      simp [Matrix.mulVec, dotProduct]
    change (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) (qspEigenPlus t) *ᵥ
        fun a ↦ if a = false then 1 else 0) false * e0 (false, fun _ ↦ false, y) =
      if y = x then
        (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) (qspEigenPlus t) false false +
         qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) (qspEigenMinus t) false false) / 2
      else 0
    rw [hqsp_false, heig_eq.1, heig_eq.2]
    by_cases hyx : y = x
    · subst hyx; simp [e0, beZeroKet]
    · have hne : (false, fun _ : Fin P.maxLogLen ↦ false, y) ≠
          (false, fun _ : Fin P.maxLogLen ↦ false, x) := by
        intro h; exact hyx (congrArg (fun p ↦ p.2.2) h)
      simp [hyx, e0, beZeroKet, hne]
  · -- Non-degenerate case `|t| < 1`: build 2D orthonormal pair `{e0, e1}`
    have hs_pos : 0 < Real.sqrt (1 - t ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne h1mt2 (Ne.symm hs0))
    let s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs_sq : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt h1mt2
    let e1 : BEBasis P.maxLogLen n → ℂ := (s : ℂ)⁻¹ • (U *ᵥ e0 - (t : ℂ) • e0)
    have he1_zero : e1 (false, fun _ ↦ false, x) = 0 := by
      simp [e1, hU0_entry, e0, beZeroKet]
    have he1_supp : ∀ a k z, z ≠ x → e1 (a, k, z) = 0 := by
      intro a k z hzx
      simp [e1, hU0_supp a k z hzx, e0, beZeroKet_support x a k z hzx]
    have hUe0 : U *ᵥ e0 = (t : ℂ) • e0 + (s : ℂ) • e1 := by
      funext b
      simp only [e1, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hs_ne]; ring
    have hUe1 : U *ᵥ e1 = (s : ℂ) • e0 - (t : ℂ) • e1 := by
      have h1 : U *ᵥ e1 = (s : ℂ)⁻¹ • (e0 - (t : ℂ) • (U *ᵥ e0)) := by
        simp only [e1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      rw [h1, hUe0]
      funext b
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hs_ne]
      linear_combination -(e0 b) * hs_sq
    have hRe0 : beReflMatrix P.maxLogLen n *ᵥ e0 = (-1 : ℂ) • e0 := by
      funext b
      rw [beReflMatrix, Matrix.mulVec_diagonal]
      by_cases hb : b = (false, fun _ ↦ false, x)
      · subst hb; simp [beReflSign, e0, beZeroKet]
      · simp [e0, beZeroKet, hb]
    have hRe1 : beReflMatrix P.maxLogLen n *ᵥ e1 = e1 := by
      funext b
      rw [beReflMatrix, Matrix.mulVec_diagonal]
      rcases b with ⟨a, k, z⟩
      by_cases hzx : z = x
      · subst hzx
        by_cases hfl : a = false ∧ k = fun _ ↦ false
        · rcases hfl with ⟨rfl, rfl⟩
          simp [he1_zero]
        · simp [beReflSign, hfl]
      · simp [he1_supp a k z hzx]
    let vPlus : BEBasis P.maxLogLen n → ℂ := e0 + Complex.I • e1
    let vMinus : BEBasis P.maxLogLen n → ℂ := e0 - Complex.I • e1
    have hvPlus_supp : ∀ a k z, z ≠ x → vPlus (a, k, z) = 0 := fun a k z hzx ↦ by
      simp [vPlus, e0, beZeroKet_support x a k z hzx, he1_supp a k z hzx]
    have hvMinus_supp : ∀ a k z, z ≠ x → vMinus (a, k, z) = 0 := fun a k z hzx ↦ by
      simp [vMinus, e0, beZeroKet_support x a k z hzx, he1_supp a k z hzx]
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hinvPlus : (qspEigenPlus t)⁻¹ = qspEigenMinus t :=
      inv_eq_of_mul_eq_one_right (qspEigenPlus_mul_qspEigenMinus ht)
    have hinvMinus : (qspEigenMinus t)⁻¹ = qspEigenPlus t :=
      inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact qspEigenPlus_mul_qspEigenMinus ht)
    have heig0Plus : (U * beReflMatrix P.maxLogLen n) *ᵥ vPlus = qspEigenPlus t • vPlus := by
      rw [← Matrix.mulVec_mulVec]
      simp only [vPlus, Matrix.mulVec_add, Matrix.mulVec_smul, hRe0, hRe1, hUe0, hUe1]
      funext b
      simp only [qspEigenPlus_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
      linear_combination -((Real.sqrt (1 - t ^ 2) : ℂ) * e1 b) * hi
    have heig1Plus : (beReflMatrix P.maxLogLen n * U) *ᵥ vPlus = (qspEigenPlus t)⁻¹ • vPlus := by
      rw [← Matrix.mulVec_mulVec, hinvPlus]
      simp only [vPlus, Matrix.mulVec_add, Matrix.mulVec_smul, hUe0, hUe1, Matrix.mulVec_sub,
        hRe0, hRe1]
      funext b
      simp only [qspEigenMinus_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
      linear_combination ((Real.sqrt (1 - t ^ 2) : ℂ) * e1 b) * hi
    have heig0Minus : (U * beReflMatrix P.maxLogLen n) *ᵥ vMinus = qspEigenMinus t • vMinus := by
      rw [← Matrix.mulVec_mulVec]
      simp only [vMinus, Matrix.mulVec_sub, Matrix.mulVec_smul, hRe0, hRe1, hUe0, hUe1]
      funext b
      simp only [qspEigenMinus_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
      linear_combination -((Real.sqrt (1 - t ^ 2) : ℂ) * e1 b) * hi
    have heig1Minus : (beReflMatrix P.maxLogLen n * U) *ᵥ vMinus =
        (qspEigenMinus t)⁻¹ • vMinus := by
      rw [← Matrix.mulVec_mulVec, hinvMinus]
      simp only [vMinus, Matrix.mulVec_sub, Matrix.mulVec_smul, hUe0, hUe1, Matrix.mulVec_add,
        hRe0, hRe1]
      funext b
      simp only [qspEigenPlus_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
      linear_combination ((Real.sqrt (1 - t ^ 2) : ℂ) * e1 b) * hi
    let c0 : Bool → ℂ := fun a ↦ if a = false then 1 else 0
    have hdecomp : tensorVec c0 e0 =
        (1 / 2 : ℂ) • (tensorVec c0 vPlus + tensorVec c0 vMinus) := by
      funext ⟨q, b⟩
      simp only [tensorVec, vPlus, vMinus, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hdecomp, Matrix.mulVec_smul, Matrix.mulVec_add,
      piecewiseQSVTMatrix_mulVec_tensorVec P x vPlus (qspEigenPlus t) hvPlus_supp
        heig0Plus heig1Plus d Φ c0,
      piecewiseQSVTMatrix_mulVec_tensorVec P x vMinus (qspEigenMinus t) hvMinus_supp
        heig0Minus heig1Minus d Φ c0]
    have hqsp_c0 : ∀ z : ℂ,
        (qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) z *ᵥ c0) false =
          qspProduct d (Φ (P.segOf (bitsToNatEquiv n x))) z false false := fun z ↦ by
      simp [c0, Matrix.mulVec, dotProduct]
    simp only [qsvtZeroFlag, Pi.smul_apply, Pi.add_apply, tensorVec, hqsp_c0, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx
      have hvP : vPlus (false, fun _ ↦ false, y) = 1 := by simp [vPlus, e0, beZeroKet, he1_zero]
      have hvM : vMinus (false, fun _ ↦ false, y) = 1 := by simp [vMinus, e0, beZeroKet, he1_zero]
      rw [hvP, hvM]
      simp only [ite_true, mul_one]
      ring
    · simp only [hyx, ite_false, hvPlus_supp false _ y hyx, hvMinus_supp false _ y hyx,
        mul_zero, add_zero]

/-- **Equation (2)** (`eq:qsvt_blockencoding`, line 179): for every piecewise polynomial
specification `F : PiecewisePoly n` satisfying Conditions (1)–(3), there exist real phase angles
`Φ : Fin F.partition.numSegments → Fin (2 * F.deg + 1) → ℝ` such that the Fig. 5 piecewise QSVT
unitary `piecewiseQSVT F.partition F.deg Φ` block-encodes the diagonal matrix with entries
`p_{s_x}(1 - 2 * (x mod L_{s_x}) / L_{s_x})`. -/
public theorem exists_piecewiseQSVT_blockEncoding {n : ℕ} (F : PiecewisePoly n) :
    ∃ Φ : Fin F.partition.numSegments → Fin (2 * F.deg + 1) → ℝ,
      ∀ y x : Fin n → Bool,
        (piecewiseQSVT F.partition F.deg Φ).val (qsvtZeroFlag y) (qsvtZeroFlag x) =
          if y = x then (F.evalAt (bitsToNatEquiv n x) : ℂ) else 0 := by
  have hex : ∀ s : Fin F.partition.numSegments,
      ∃ φ : Fin (2 * F.deg + 1) → ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        qspProduct F.deg φ (qspEigenPlus t) false false = (((F.poly s).eval t : ℝ) : ℂ) ∧
        qspProduct F.deg φ (qspEigenMinus t) false false = (((F.poly s).eval t : ℝ) : ℂ) :=
    fun s ↦ qsp_exists_phases (F.natDegree_le s) (F.abs_eval_le_one s)
  choose Φ hΦ using hex
  refine ⟨Φ, fun y x ↦ ?_⟩
  rw [piecewiseQSVT_topLeft_entry]
  by_cases hyx : y = x
  · subst hyx
    have hpair := hΦ (F.partition.segOf (bitsToNatEquiv n y))
      (F.partition.samplePoint (bitsToNatEquiv n y))
      (F.partition.samplePoint_mem_Icc (bitsToNatEquiv n y))
    simp only [ite_true, hpair.1, hpair.2, PiecewisePoly.evalAt_eq]
    ring
  · simp [hyx]

/-! ### Section 2.3 (Eqs. 3–4) and Section 4.2 (Priors): State Preparation & Amplification -/

/-- Lift an `n`-qubit state `ψ : Qubits n` to `QSVTBasis lMax n → ℂ` with all `lMax + 2` flag
qubits initialized in `|0⟩^{⊗ lMax + 2}`. -/
public def embedZeroFlags {lMax n : ℕ} (ψ : Qubits n) : QSVTBasis lMax n → ℂ :=
  fun (q, a, k, x) ↦
    if q = false ∧ a = false ∧ k = fun _ ↦ false then ψ.ofLp x else 0

/-- **Section 4.2 (Priors, line 742)**: applying a piecewise QSVT block encoding of `F` to an
arbitrary prior state `ψ = ∑_x c_x |x⟩` (tensored with `|0⟩^{⊗ lMax + 2}`) yields amplitude
`p_{s_x}(t_x) * c_x` on the all-zero flag state `|0⟩^{⊗ lMax + 2} |x⟩`. -/
public theorem piecewiseQSVT_apply_prior {n : ℕ} (F : PiecewisePoly n)
    (Φ : Fin F.partition.numSegments → Fin (2 * F.deg + 1) → ℝ)
    (hΦ : ∀ y x : Fin n → Bool,
      (piecewiseQSVT F.partition F.deg Φ).val (qsvtZeroFlag y) (qsvtZeroFlag x) =
        if y = x then (F.evalAt (bitsToNatEquiv n x) : ℂ) else 0)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((piecewiseQSVT F.partition F.deg Φ).val *ᵥ
      embedZeroFlags (lMax := F.partition.maxLogLen) ψ) (qsvtZeroFlag y) =
      (F.evalAt (bitsToNatEquiv n y) : ℂ) * ψ.ofLp y := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (qsvtZeroFlag y)]
  · rw [hΦ y y]
    simp [embedZeroFlags, qsvtZeroFlag]
  · intro r _ hry
    rcases r with ⟨q, a, k, x⟩
    by_cases hfl : q = false ∧ a = false ∧ k = fun _ ↦ false
    · rcases hfl with ⟨rfl, rfl, rfl⟩
      have hxy : y ≠ x := fun h ↦ hry (by simp [qsvtZeroFlag, h])
      change (piecewiseQSVT F.partition F.deg Φ).val (qsvtZeroFlag y) (qsvtZeroFlag x) * _ = 0
      rw [hΦ y x, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim), zero_mul]
    · simp [embedZeroFlags, hfl]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Equation (3)** (Section 2.3, line 536): applying the piecewise QSVT block encoding of `F`
to `|0⟩^{⊗ lMax + 2} ⊗ |+⟩^{⊗ n}` produces `(desiredState F)` on the all-zero flag subspace
`|0⟩^{⊗ lMax + 2}` (plus orthogonal junk supported on non-all-zero flag states). -/
public theorem piecewiseQSVT_apply_uniform {n : ℕ} (F : PiecewisePoly n)
    (Φ : Fin F.partition.numSegments → Fin (2 * F.deg + 1) → ℝ)
    (hΦ : ∀ y x : Fin n → Bool,
      (piecewiseQSVT F.partition F.deg Φ).val (qsvtZeroFlag y) (qsvtZeroFlag x) =
        if y = x then (F.evalAt (bitsToNatEquiv n x) : ℂ) else 0)
    (y : Fin n → Bool) :
    ((piecewiseQSVT F.partition F.deg Φ).val *ᵥ
      embedZeroFlags (lMax := F.partition.maxLogLen) (uniformSuperposition n)) (qsvtZeroFlag y) =
      (desiredState F).ofLp y := by
  rw [piecewiseQSVT_apply_prior F Φ hΦ (uniformSuperposition n) y,
    uniformSuperposition_apply, desiredState_apply]
  push_cast
  ring

/-- The 2D Grover / amplitude-amplification rotation matrix on `span{|good⟩, |bad⟩}`:
`Q(θ) = [[cos(2θ), sin(2θ)], [-sin(2θ), cos(2θ)]]` (representing `-S_ψ S_good`). -/
public noncomputable def ampAmpMatrix (θ : ℝ) : Matrix Bool Bool ℝ :=
  fun a b ↦
    match a, b with
    | false, false => Real.cos (2 * θ)
    | false, true  => Real.sin (2 * θ)
    | true,  false => -Real.sin (2 * θ)
    | true,  true  => Real.cos (2 * θ)

/-- Initial state `(sin θ, cos θ)` in the 2D good/bad subspace. -/
public noncomputable def ampAmpState (α : ℝ) : Bool → ℝ :=
  fun a ↦ if a then Real.cos α else Real.sin α

/-- Exact action of `k` rounds of amplitude amplification (Brassard–Høyer–Mosca–Tapp):
`Q(θ)^k (sin θ, cos θ) = (sin((2k + 1) θ), cos((2k + 1) θ))`. -/
public theorem amplitudeAmplification_iterate (θ : ℝ) :
    ∀ k : ℕ, (ampAmpMatrix θ ^ k) *ᵥ ampAmpState θ = ampAmpState ((2 * k + 1 : ℕ) * θ)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, amplitudeAmplification_iterate θ k]
    funext a
    rw [Matrix.mulVec, dotProduct, Fintype.sum_bool]
    have hangle : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ := by
      push_cast; ring
    cases a
    · simp only [ampAmpMatrix, ampAmpState, ite_true, Bool.false_eq_true, ite_false, hangle,
        Real.sin_add]
      ring
    · simp only [ampAmpMatrix, ampAmpState, ite_true, Bool.false_eq_true, ite_false, hangle,
        Real.cos_add]
      ring

/-- Optimal integer number of amplitude amplification rounds `⌊π / (4 θ)⌋` for initial amplitude
`sin θ = ‖desiredState F‖ > 0`. -/
public noncomputable def amplitudeAmplificationSteps (a : ℝ) : ℕ :=
  Nat.floor (Real.pi / (4 * Real.arcsin a))

/-- **Equation (4)** (Section 2.3, lines 539–541): for `F : PiecewisePoly n` with nonzero target
state (`0 < ‖desiredState F‖`), let `a = ‖desiredState F‖ = √(N⁻¹ ∑_x p(x)²)` and
`θ = arcsin a ∈ (0, π/2]`. Then `k = ⌊π / (4θ)⌋` rounds of amplitude amplification satisfy:
1. `k ≤ (π / 4) * √(2^n / ∑_x p(x)²)`, i.e., `O(√(N / ∑_x p(x)²))` queries; and
2. `sin((2k + 1) θ)^2 ≥ 1 - a^2` (and in particular `≥ 1/2` whenever `a ≤ √2 / 2`, or `≥ 3/4`
   whenever `a ≤ 1/2`). -/
public theorem amplitudeAmplification_steps_bound {n : ℕ} (F : PiecewisePoly n)
    (hpos : 0 < ‖desiredState F‖) :
    let a := ‖desiredState F‖
    let k := amplitudeAmplificationSteps a
    let θ := Real.arcsin a
    (k : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2) ∧
      1 - a ^ 2 ≤ (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
  intro a k θ
  have ha_le : a ≤ 1 := norm_desiredState_le_one F
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hpos
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two a
  have hsin_θ : Real.sin θ = a := Real.sin_arcsin (by linarith) ha_le
  have ha_le_θ : a ≤ θ := by
    rw [← hsin_θ]
    exact Real.sin_le hθ_pos.le
  have hinv_a : a⁻¹ = Real.sqrt ((2 ^ n : ℝ) / ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2) := by
    have hnsq := norm_sq_desiredState F
    have hsum_pos : 0 < ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos hpos
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ)⁻¹ := by positivity
      nlinarith
    have hsq : a⁻¹ ^ 2 = (2 ^ n : ℝ) / ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2 := by
      rw [inv_pow, hnsq, mul_inv, inv_inv, div_eq_mul_inv]
    rw [← hsq, Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
  constructor
  · have hfl : (k : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
    calc (k : ℝ) ≤ Real.pi / (4 * θ) := hfl
      _ ≤ Real.pi / (4 * a) := by
          gcongr
      _ = (Real.pi / 4) * a⁻¹ := by ring
      _ = (Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2) := by
          rw [hinv_a]
  · -- Show `|((2k + 1) θ) - π/2| ≤ θ`, hence `sin((2k + 1) θ)^2 = cos((2k+1)θ - π/2)^2 ≥ cos(θ)^2`
    have hfl_le : (k : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
    have hfl_lt : Real.pi / (4 * θ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4θ_pos : 0 < 4 * θ := by positivity
    have hle1 : (k : ℝ) * (4 * θ) ≤ Real.pi := (le_div_iff₀ h4θ_pos).mp hfl_le
    have hlt2 : Real.pi < ((k : ℝ) + 1) * (4 * θ) := (div_lt_iff₀ h4θ_pos).mp hfl_lt
    set δ : ℝ := ((2 * k + 1 : ℕ) : ℝ) * θ - Real.pi / 2
    have hδ_abs : |δ| ≤ θ := by
      rw [abs_le]
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      constructor <;> simp only [δ, hcast] <;> linarith
    have hsin_eq : Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) = Real.cos δ := by
      have harg : ((2 * k + 1 : ℕ) : ℝ) * θ = δ + Real.pi / 2 := by simp [δ]
      rw [harg, Real.sin_add_pi_div_two]
    have hcos_ge : Real.cos θ ≤ Real.cos δ := by
      rw [← Real.cos_abs δ]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg δ, le_trans hδ_abs (le_trans hθ_le (by linarith [Real.pi_pos]))⟩
        ⟨hθ_pos.le, le_trans hθ_le (by linarith [Real.pi_pos])⟩ hδ_abs
    have hcos_θ_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hθ_le⟩
    rw [hsin_eq]
    have hcos_sq : (Real.cos θ) ^ 2 = 1 - a ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin_θ] at this
      linarith
    rw [← hcos_sq]
    nlinarith

/-- **Section 2.3 rescaling identity** (line 542): when unnormalized piecewise approximations `p̃`
satisfy `∑_x p̃(x)^2 = c` (with `c ≈ 1` for normalized target amplitudes) and we implement
`p_i = p̃_i / p̃_max`, the Equation (4) amplification factor equals `p̃_max * √(N / c)`. -/
public theorem amplitudeAmplification_rescaled_factor {N : ℕ} {pTilde : Fin N → ℝ}
    {pMax : ℝ} (hpMax : 0 < pMax) :
    Real.sqrt ((N : ℝ) / ∑ x : Fin N, (pTilde x / pMax) ^ 2) =
      pMax * Real.sqrt ((N : ℝ) / ∑ x : Fin N, (pTilde x) ^ 2) := by
  have hfactor : ∑ x : Fin N, (pTilde x / pMax) ^ 2 =
      (∑ x : Fin N, (pTilde x) ^ 2) / pMax ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  rw [hfactor, div_div_eq_mul_div, mul_comm (N : ℝ) (pMax ^ 2), mul_div_assoc,
    Real.sqrt_mul (sq_nonneg pMax), Real.sqrt_sq hpMax.le]

/-! ### Section 2.4: Resource Costs (Eqs. 5–6 and Qubit Count, lines 548–560) -/

/-- Exact Toffoli cost of one piecewise QSVT circuit implementing `S` indefinite-parity polynomials
of degree `d` with maximum segment log-length `lMax` and phase-gradient precision `b = ⌈log(1/ε)⌉`
(Section 2.4, line 550):
`(2d + 1)(b - 1) + 2(S - 2) + 2d(lMax + 1) + 2d(lMax + 2S - 1)`. -/
public def qsvtToffoliCost (d S lMax b : ℕ) : ℕ :=
  (2 * d + 1) * (b - 1) + 2 * (S - 2) + 2 * d * (lMax + 1) +
    2 * d * linearBlockEncodingToffoliCost lMax S

/-- Total Toffoli cost of state preparation using `A` rounds of amplitude amplification
(Section 2.4, line 552): `2A` calls to the QSVT circuit plus `A` reflections of size
`lMax + 2` and `A` reflections of size `n + lMax + 2`. -/
public def statePrepToffoliCost (A n d S lMax b : ℕ) : ℕ :=
  2 * A * qsvtToffoliCost d S lMax b + A * (lMax + 1) + A * (n + lMax + 1)

/-- Explicit upper bound for `qsvtToffoliCost` in terms of `max(n, d * lMax, d * b, d * S)`
(Section 2.4, line 550–552): for `d ≥ 1`, `S ≥ 1`, `b ≥ 1`,
`qsvtToffoliCost d S lMax b ≤ 15 * max (max n (d * lMax)) (max (d * b) (d * S))`. -/
public theorem qsvtToffoliCost_bound {n d S lMax b : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S) :
    qsvtToffoliCost d S lMax b ≤
      15 * max (max n (d * lMax)) (max (d * b) (d * S)) := by
  set M := max (max n (d * lMax)) (max (d * b) (d * S))
  have hdl : d * lMax ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdb : d * b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdS : d * S ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdM : d ≤ M := le_trans (by nlinarith) hdS
  have hSM : S ≤ M := le_trans (by nlinarith) hdS
  have hbM : b ≤ M := le_trans (by nlinarith) hdb
  unfold qsvtToffoliCost
  rw [linearBlockEncodingToffoliCost_eq lMax S hS]
  have h1 : (2 * d + 1) * (b - 1) ≤ 3 * M := by
    calc (2 * d + 1) * (b - 1) ≤ (2 * d + 1) * b := Nat.mul_le_mul_left _ (Nat.sub_le b 1)
      _ = 2 * (d * b) + b := by ring
      _ ≤ 2 * M + M := by omega
      _ = 3 * M := by ring
  have h2 : 2 * (S - 2) ≤ 2 * M := by omega
  have h3 : 2 * d * (lMax + 1) ≤ 4 * M := by
    calc 2 * d * (lMax + 1) = 2 * (d * lMax) + 2 * d := by ring
      _ ≤ 2 * M + 2 * M := by omega
      _ = 4 * M := by ring
  have h4 : 2 * d * (lMax + 2 * S - 1) ≤ 6 * M := by
    calc 2 * d * (lMax + 2 * S - 1) ≤ 2 * d * (lMax + 2 * S) := by
          gcongr; exact Nat.sub_le _ 1
      _ = 2 * (d * lMax) + 4 * (d * S) := by ring
      _ ≤ 2 * M + 4 * M := by omega
      _ = 6 * M := by ring
  omega

/-- **Equation (5)** (Section 2.4, lines 552–555): the total state-preparation Toffoli cost with
`A` amplitude-amplification steps satisfies
`statePrepToffoliCost A n d S lMax b ≤ 35 * A * max(n, d * lMax, d * b, d * S)`
for all `d ≥ 1`, `S ≥ 1`, `lMax ≤ n`. In particular, when `A = O(1)` this is
`O(max(n, d * lMax, d * b, d * S))` Toffolis. -/
public theorem statePrepToffoliCost_bound {A n d S lMax b : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (hlMax : lMax ≤ n) :
    statePrepToffoliCost A n d S lMax b ≤
      35 * A * max (max n (d * lMax)) (max (d * b) (d * S)) := by
  set M := max (max n (d * lMax)) (max (d * b) (d * S))
  have hnM : n ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdl : d * lMax ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdS : d * S ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1M : 1 ≤ M := le_trans (by nlinarith) hdS
  have hq := qsvtToffoliCost_bound (n := n) (lMax := lMax) (b := b) hd hS
  unfold statePrepToffoliCost
  calc 2 * A * qsvtToffoliCost d S lMax b + A * (lMax + 1) + A * (n + lMax + 1)
      ≤ 2 * A * (15 * M) + A * (n + 1) + A * (n + n + 1) := by
        gcongr
    _ = 30 * A * M + A * (3 * n + 2) := by ring
    _ ≤ 30 * A * M + A * (3 * M + 2 * M) := by
        gcongr; omega
    _ = 35 * A * M := by ring

/-- **Equation (6)** (Section 2.4, lines 556–559): when `S ≤ c * n` (for `S = O(n)` as in
Section 3.1) and `lMax ≤ n`, `1 ≤ c`, `1 ≤ d`, `1 ≤ S`, the state-preparation Toffoli cost
simplifies to `O(A * d * max(n, b))`, explicitly
`statePrepToffoliCost A n d S lMax b ≤ 35 * c * A * d * max n b`. -/
public theorem statePrepToffoliCost_linear_segments {A n d S lMax b c : ℕ}
    (hd : 1 ≤ d) (hS : 1 ≤ S) (hc : 1 ≤ c) (hlMax : lMax ≤ n) (hSn : S ≤ c * n) :
    statePrepToffoliCost A n d S lMax b ≤ 35 * c * A * (d * max n b) := by
  have hbase := statePrepToffoliCost_bound (A := A) (b := b) hd hS hlMax
  have hmax_le : max (max n (d * lMax)) (max (d * b) (d * S)) ≤ c * (d * max n b) := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · have h1 : n ≤ d * max n b := le_trans (le_max_left n b) (Nat.le_mul_of_pos_left _ hd)
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hc)
    · have h1 : d * lMax ≤ d * max n b := Nat.mul_le_mul_left d (le_trans hlMax (le_max_left n b))
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hc)
    · have h1 : d * b ≤ d * max n b := Nat.mul_le_mul_left d (le_max_right n b)
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hc)
    · calc d * S ≤ d * (c * n) := Nat.mul_le_mul_left d hSn
        _ = c * (d * n) := by ring
        _ ≤ c * (d * max n b) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left d (le_max_left n b))
  calc statePrepToffoliCost A n d S lMax b
      ≤ 35 * A * max (max n (d * lMax)) (max (d * b) (d * S)) := hbase
    _ ≤ 35 * A * (c * (d * max n b)) := Nat.mul_le_mul_left _ hmax_le
    _ = 35 * c * A * (d * max n b) := by ring

/-- Permanent qubits required by the piecewise QSVT state preparation algorithm (Section 2.4,
line 560): `n` (target state) + `(lMax + 1)` (block-encoding flags) + `(2d + 1) b` (phase-gradient
rotation ancillas) + `1` (QSVT flag) + `1` (amplitude amplification ancilla). -/
public def permanentQubits (n d lMax b : ℕ) : ℕ :=
  n + (lMax + 1) + (2 * d + 1) * b + 1 + 1

/-- Reusable temporary ancilla qubits (Section 2.4, line 560): maximum over `n + lMax` (compute
carry), `n` (variable unary iteration), and `n + lMax + 2` (`(n + lMax + 2)`-controlled Z gate).
-/
public def temporaryAncillaQubits (n lMax : ℕ) : ℕ :=
  max (n + lMax) (max n (n + lMax + 2))

/-- Total qubit count after accounting for temporary ancilla reuse (Section 2.4, line 560). -/
public def totalQubitCount (n d lMax b : ℕ) : ℕ :=
  permanentQubits n d lMax b + temporaryAncillaQubits n lMax

/-- Exact qubit count identity (Section 2.4, line 560):
`totalQubitCount n d lMax b = 2 * n + 2 * lMax + (2 * d + 1) * b + 5`. -/
public theorem totalQubitCount_eq (n d lMax b : ℕ) :
    totalQubitCount n d lMax b = 2 * n + 2 * lMax + (2 * d + 1) * b + 5 := by
  unfold totalQubitCount permanentQubits temporaryAncillaQubits
  omega

end Papers.arxiv_2409_07332

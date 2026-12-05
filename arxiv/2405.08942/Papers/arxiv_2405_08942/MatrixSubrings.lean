module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import Mathlib.Algebra.Ring.Center
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2405_08942.IdealsProductsCorners

/-!
# The Matrix Subrings $H_{(s,t)}(R)$ and $L_{(s,t)}(R)$

This module formalizes Section 3 (`main.tex:611-655`) of Tugce Pekacar Calci and Serhat Emirhan
Soycan, *"Reversibility of rings with respect to the Zhou Radical"* (`arXiv:2405.08942v1`),
covering the $3 \times 3$ matrix subrings $H_{(s,t)}(R)$ and $L_{(s,t)}(R)$:

1. **The subring $H_{(s,t)}(R)$ (`main.tex:611-634`)**:
   - Definition `ringH` and ring isomorphism `ringHEquivProd : ringH R s t hs ht ≃+* R × R × R`
     for central units $s, t \in C(R) \cap U(R)$.
   - **Lemma 3.8 (`\label{Hst}`, `main.tex:618-621`)**:
     `mem_zhouRadical_ringH_iff`, characterizing $\delta(H_{(s,t)}(R))$ via diagonal entries.
   - **Theorem 3.9 (`\label{Hdelta}`, `main.tex:625-634`)**:
     `isDeltaReversible_iff_ringH`, proving $R$ is $\delta$-reversible if and only if
     $H_{(s,t)}(R)$ is $\delta$-reversible.
2. **The subring $L_{(s,t)}(R)$ (`main.tex:636-654`)**:
   - Definition `ringL` and simplification `mem_ringL_iff_of_isUnit` for central units $s, t$.
   - **Exact radical characterization (sharp repair of Lemma 3.10)**:
     `mem_zhouRadical_ringL_iff`, showing $M \in \delta(L_{(s,t)}(R))$ if and only if
     $M_{0,0}, M_{2,2} \in \delta(R)$ and $M_{1,1} \in J(R)$.
   - **Disproof of literal Lemma 3.10**: `not_lemma_3_10_zmod_two`, exhibiting
     $E_{1,1} \in L_{(1,1)}(\mathbb{Z}/2\mathbb{Z})$ whose diagonal entries all lie in
     $\delta(\mathbb{Z}/2\mathbb{Z})$ yet
     $E_{1,1} \notin \delta(L_{(1,1)}(\mathbb{Z}/2\mathbb{Z}))$.
   - **Exact $\delta$-reversibility characterization (sharp repair of Theorem 3.11)**:
     `isDeltaReversible_ringL_iff`, proving $L_{(s,t)}(R)$ is $\delta$-reversible if and only if
     $R$ is $J$-reversible, together with the sound direction `isDeltaReversible_of_ringL`.
   - **Disproof of literal Theorem 3.11**: `not_thm_3_11_matrix_fin_two_zmod_two`, showing that
     $M_2(\mathbb{Z}/2\mathbb{Z})$ is $\delta$-reversible while
     $L_{(1,1)}(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

variable {R : Type*} [Ring R]

/-! ### Helper matrix identities for the common four-zero support -/

private theorem mul_00_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA01 : A 0 1 = 0) (hA02 : A 0 2 = 0) :
    (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02]

private theorem mul_01_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA01 : A 0 1 = 0) (hA02 : A 0 2 = 0) (hB01 : B 0 1 = 0) :
    (A * B) 0 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02, hB01]

private theorem mul_02_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA01 : A 0 1 = 0) (hA02 : A 0 2 = 0) (hB02 : B 0 2 = 0) :
    (A * B) 0 2 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02, hB02]

private theorem mul_10_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hB20 : B 2 0 = 0) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hB20]

private theorem mul_11_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hB01 : B 0 1 = 0) (hB21 : B 2 1 = 0) :
    (A * B) 1 1 = A 1 1 * B 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hB01, hB21]

private theorem mul_12_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hB02 : B 0 2 = 0) :
    (A * B) 1 2 = A 1 1 * B 1 2 + A 1 2 * B 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hB02]

private theorem mul_20_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA20 : A 2 0 = 0) (hA21 : A 2 1 = 0) (hB20 : B 2 0 = 0) :
    (A * B) 2 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA20, hA21, hB20]

private theorem mul_21_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA20 : A 2 0 = 0) (hA21 : A 2 1 = 0) (hB21 : B 2 1 = 0) :
    (A * B) 2 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA20, hA21, hB21]

private theorem mul_22_of_zero {A B : Matrix (Fin 3) (Fin 3) R}
    (hA20 : A 2 0 = 0) (hA21 : A 2 1 = 0) :
    (A * B) 2 2 = A 2 2 * B 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, hA20, hA21]

/-! ### 1. The subring $H_{(s,t)}(R)$ (Lemma 3.8 and Theorem 3.9) -/

variable (R) in
/-- The $3 \times 3$ matrix subring $H_{(s,t)}(R)$ (`main.tex:611-616`) for central elements
$s, t \in C(R)$, consisting of matrices with zero entries at $(0,1), (0,2), (2,0), (2,1)$ and
satisfying $M_{0,0} - M_{1,1} = s M_{1,0}$ and $M_{1,1} - M_{2,2} = t M_{1,2}$. -/
def ringH (s t : R) (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) :
    Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M : Matrix (Fin 3) (Fin 3) R |
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
    M 0 0 - M 1 1 = s * M 1 0 ∧ M 1 1 - M 2 2 = t * M 1 2}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA01, hA02, hA20, hA21, hA10, hA12⟩ ⟨hB01, hB02, hB20, hB21, hB10, hB12⟩
    refine ⟨by simp [hA01, hB01], by simp [hA02, hB02], by simp [hA20, hB20],
      by simp [hA21, hB21], ?_, ?_⟩
    · simp only [Matrix.add_apply]
      calc A 0 0 + B 0 0 - (A 1 1 + B 1 1)
          = (A 0 0 - A 1 1) + (B 0 0 - B 1 1) := by abel
        _ = s * A 1 0 + s * B 1 0 := by rw [hA10, hB10]
        _ = s * (A 1 0 + B 1 0) := (mul_add s _ _).symm
    · simp only [Matrix.add_apply]
      calc A 1 1 + B 1 1 - (A 2 2 + B 2 2)
          = (A 1 1 - A 2 2) + (B 1 1 - B 2 2) := by abel
        _ = t * A 1 2 + t * B 1 2 := by rw [hA12, hB12]
        _ = t * (A 1 2 + B 1 2) := (mul_add t _ _).symm
  neg_mem' := by
    rintro A ⟨hA01, hA02, hA20, hA21, hA10, hA12⟩
    refine ⟨by simp [hA01], by simp [hA02], by simp [hA20], by simp [hA21], ?_, ?_⟩
    · simp only [Matrix.neg_apply]
      calc -A 0 0 - -A 1 1 = -(A 0 0 - A 1 1) := by abel
        _ = -(s * A 1 0) := by rw [hA10]
        _ = s * -A 1 0 := (mul_neg s _).symm
    · simp only [Matrix.neg_apply]
      calc -A 1 1 - -A 2 2 = -(A 1 1 - A 2 2) := by abel
        _ = -(t * A 1 2) := by rw [hA12]
        _ = t * -A 1 2 := (mul_neg t _).symm
  mul_mem' := by
    rintro A B ⟨hA01, hA02, hA20, hA21, hA10, hA12⟩ ⟨hB01, hB02, hB20, hB21, hB10, hB12⟩
    refine ⟨mul_01_of_zero hA01 hA02 hB01, mul_02_of_zero hA01 hA02 hB02,
      mul_20_of_zero hA20 hA21 hB20, mul_21_of_zero hA20 hA21 hB21, ?_, ?_⟩
    · rw [mul_00_of_zero hA01 hA02, mul_11_of_zero hB01 hB21, mul_10_of_zero hB20]
      have hs_comm : s * A 1 1 = A 1 1 * s := (Subring.mem_center_iff.mp hs (A 1 1)).symm
      calc A 0 0 * B 0 0 - A 1 1 * B 1 1
          = (A 0 0 - A 1 1) * B 0 0 + A 1 1 * (B 0 0 - B 1 1) := by noncomm_ring
        _ = (s * A 1 0) * B 0 0 + A 1 1 * (s * B 1 0) := by rw [hA10, hB10]
        _ = s * (A 1 0 * B 0 0) + (A 1 1 * s) * B 1 0 := by rw [mul_assoc, mul_assoc]
        _ = s * (A 1 0 * B 0 0) + (s * A 1 1) * B 1 0 := by rw [hs_comm]
        _ = s * (A 1 0 * B 0 0 + A 1 1 * B 1 0) := by rw [mul_assoc, mul_add]
    · rw [mul_11_of_zero hB01 hB21, mul_22_of_zero hA20 hA21, mul_12_of_zero hB02]
      have ht_comm : t * A 1 1 = A 1 1 * t := (Subring.mem_center_iff.mp ht (A 1 1)).symm
      calc A 1 1 * B 1 1 - A 2 2 * B 2 2
          = A 1 1 * (B 1 1 - B 2 2) + (A 1 1 - A 2 2) * B 2 2 := by noncomm_ring
        _ = A 1 1 * (t * B 1 2) + (t * A 1 2) * B 2 2 := by rw [hA12, hB12]
        _ = (A 1 1 * t) * B 1 2 + t * (A 1 2 * B 2 2) := by rw [mul_assoc, mul_assoc]
        _ = (t * A 1 1) * B 1 2 + t * (A 1 2 * B 2 2) := by rw [ht_comm]
        _ = t * (A 1 1 * B 1 2 + A 1 2 * B 2 2) := by rw [mul_assoc, mul_add]

variable (R) in
/-- Definitional carrier equality for `ringH`. -/
theorem ringH_def (s t : R) (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) :
    (ringH R s t hs ht : Set (Matrix (Fin 3) (Fin 3) R)) =
      {M : Matrix (Fin 3) (Fin 3) R |
        M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
        M 0 0 - M 1 1 = s * M 1 0 ∧ M 1 1 - M 2 2 = t * M 1 2} := by
  rfl

/-- Membership characterization for `ringH`. -/
@[simp]
theorem mem_ringH_iff {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ ringH R s t hs ht ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 0 0 - M 1 1 = s * M 1 0 ∧ M 1 1 - M 2 2 = t * M 1 2 := by
  rfl

/-- Explicit ring isomorphism $H_{(s,t)}(R) \cong R \times R \times R$ sending a matrix to its
diagonal triple $(M_{0,0}, M_{1,1}, M_{2,2})$ when $s, t \in C(R) \cap U(R)$. -/
noncomputable def ringHEquivProd {s t : R} (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R)
    (hsu : IsUnit s) (htu : IsUnit t) :
    ringH R s t hs ht ≃+* R × R × R where
  toFun M := (M.1 0 0, M.1 1 1, M.1 2 2)
  invFun p :=
    ⟨Matrix.of ![![p.1, 0, 0],
       ![↑hsu.unit⁻¹ * (p.1 - p.2.1), p.2.1, ↑htu.unit⁻¹ * (p.2.1 - p.2.2)],
       ![0, 0, p.2.2]], by
      rw [mem_ringH_iff]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · change p.1 - p.2.1 = s * (↑hsu.unit⁻¹ * (p.1 - p.2.1))
        rw [← mul_assoc, hsu.mul_val_inv, one_mul]
      · change p.2.1 - p.2.2 = t * (↑htu.unit⁻¹ * (p.2.1 - p.2.2))
        rw [← mul_assoc, htu.mul_val_inv, one_mul]⟩
  left_inv M := by
    rcases M with ⟨M, hM⟩
    rw [mem_ringH_iff] at hM
    rcases hM with ⟨h01, h02, h20, h21, h10, h12⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01.symm
    · exact h02.symm
    · change ↑hsu.unit⁻¹ * (M 0 0 - M 1 1) = M 1 0
      rw [h10, ← mul_assoc, hsu.val_inv_mul, one_mul]
    · rfl
    · change ↑htu.unit⁻¹ * (M 1 1 - M 2 2) = M 1 2
      rw [h12, ← mul_assoc, htu.val_inv_mul, one_mul]
    · exact h20.symm
    · exact h21.symm
    · rfl
  right_inv p := by rcases p with ⟨a, d, f⟩; rfl
  map_mul' A B := by
    rcases (mem_ringH_iff).mp A.2 with ⟨hA01, hA02, hA20, hA21, _, _⟩
    rcases (mem_ringH_iff).mp B.2 with ⟨hB01, _, _, hB21, _, _⟩
    refine Prod.ext (mul_00_of_zero hA01 hA02)
      (Prod.ext (mul_11_of_zero hB01 hB21) (mul_22_of_zero hA20 hA21))
  map_add' _ _ := rfl

/-- Evaluation of `ringHEquivProd` on an element of `ringH`. -/
@[simp]
theorem ringHEquivProd_apply {s t : R} (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R)
    (hsu : IsUnit s) (htu : IsUnit t) (M : ringH R s t hs ht) :
    ringHEquivProd hs ht hsu htu M = (M.1 0 0, M.1 1 1, M.1 2 2) := by
  rfl

/-- Lemma 3.8 (`\label{Hst}`, `main.tex:618-621`): for $s, t \in C(R) \cap U(R)$, a matrix
$M \in H_{(s,t)}(R)$ belongs to $\delta(H_{(s,t)}(R))$ if and only if its three diagonal entries
$M_{0,0}, M_{1,1}, M_{2,2}$ lie in $\delta(R)$. -/
theorem mem_zhouRadical_ringH_iff {s t : R} (hs : s ∈ Subring.center R)
    (ht : t ∈ Subring.center R) (hsu : IsUnit s) (htu : IsUnit t)
    {M : ringH R s t hs ht} :
    M ∈ zhouRadical (ringH R s t hs ht) ↔
      M.1 0 0 ∈ zhouRadical R ∧ M.1 1 1 ∈ zhouRadical R ∧ M.1 2 2 ∈ zhouRadical R := by
  rw [← mem_zhouRadical_equiv_iff (ringHEquivProd hs ht hsu htu),
    ringHEquivProd_apply, mem_zhouRadical_prod_iff, mem_zhouRadical_prod_iff]

/-- Theorem 3.9 (`\label{Hdelta}`, `main.tex:625-634`): for $s, t \in C(R) \cap U(R)$, $R$ is
$\delta$-reversible if and only if $H_{(s,t)}(R)$ is $\delta$-reversible. -/
theorem isDeltaReversible_iff_ringH {s t : R} (hs : s ∈ Subring.center R)
    (ht : t ∈ Subring.center R) (hsu : IsUnit s) (htu : IsUnit t) :
    IsDeltaReversible R ↔ IsDeltaReversible (ringH R s t hs ht) := by
  rw [isDeltaReversible_equiv_iff (ringHEquivProd hs ht hsu htu),
    isDeltaReversible_prod_iff, isDeltaReversible_prod_iff]
  exact ⟨fun h ↦ ⟨h, h, h⟩, fun h ↦ h.1⟩

/-! ### 2. The subring $L_{(s,t)}(R)$ (Lemma 3.10, Theorem 3.11, Disproofs and Repairs) -/

variable (R) in
/-- The $3 \times 3$ matrix subring $L_{(s,t)}(R)$ (`main.tex:636-641`) for central elements
$s, t \in C(R)$, consisting of matrices with zero entries at $(0,1), (0,2), (2,0), (2,1)$ whose
$(1,0)$-entry is a multiple of $s$ and whose $(1,2)$-entry is a multiple of $t$. -/
def ringL (s t : R) (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) :
    Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M : Matrix (Fin 3) (Fin 3) R |
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
    (∃ c : R, M 1 0 = s * c) ∧ (∃ e : R, M 1 2 = t * e)}
  one_mem' := by
    refine ⟨by simp, by simp, by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  zero_mem' := by
    refine ⟨rfl, rfl, rfl, rfl, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro A B ⟨hA01, hA02, hA20, hA21, ⟨cA, hcA⟩, ⟨eA, heA⟩⟩
      ⟨hB01, hB02, hB20, hB21, ⟨cB, hcB⟩, ⟨eB, heB⟩⟩
    refine ⟨by simp [hA01, hB01], by simp [hA02, hB02], by simp [hA20, hB20],
      by simp [hA21, hB21], ⟨cA + cB, ?_⟩, ⟨eA + eB, ?_⟩⟩
    · simp only [Matrix.add_apply, hcA, hcB, mul_add]
    · simp only [Matrix.add_apply, heA, heB, mul_add]
  neg_mem' := by
    rintro A ⟨hA01, hA02, hA20, hA21, ⟨cA, hcA⟩, ⟨eA, heA⟩⟩
    refine ⟨by simp [hA01], by simp [hA02], by simp [hA20], by simp [hA21],
      ⟨-cA, by simp [hcA, mul_neg]⟩, ⟨-eA, by simp [heA, mul_neg]⟩⟩
  mul_mem' := by
    rintro A B ⟨hA01, hA02, hA20, hA21, ⟨cA, hcA⟩, ⟨eA, heA⟩⟩
      ⟨hB01, hB02, hB20, hB21, ⟨cB, hcB⟩, ⟨eB, heB⟩⟩
    refine ⟨mul_01_of_zero hA01 hA02 hB01, mul_02_of_zero hA01 hA02 hB02,
      mul_20_of_zero hA20 hA21 hB20, mul_21_of_zero hA20 hA21 hB21, ?_, ?_⟩
    · refine ⟨cA * B 0 0 + A 1 1 * cB, ?_⟩
      rw [mul_10_of_zero hB20, hcA, hcB]
      have hs_comm : s * A 1 1 = A 1 1 * s := (Subring.mem_center_iff.mp hs (A 1 1)).symm
      calc s * cA * B 0 0 + A 1 1 * (s * cB)
          = s * (cA * B 0 0) + (A 1 1 * s) * cB := by rw [mul_assoc, mul_assoc]
        _ = s * (cA * B 0 0) + (s * A 1 1) * cB := by rw [hs_comm]
        _ = s * (cA * B 0 0 + A 1 1 * cB) := by rw [mul_assoc, mul_add]
    · refine ⟨A 1 1 * eB + eA * B 2 2, ?_⟩
      rw [mul_12_of_zero hB02, heA, heB]
      have ht_comm : t * A 1 1 = A 1 1 * t := (Subring.mem_center_iff.mp ht (A 1 1)).symm
      calc A 1 1 * (t * eB) + t * eA * B 2 2
          = (A 1 1 * t) * eB + t * (eA * B 2 2) := by rw [mul_assoc, mul_assoc]
        _ = (t * A 1 1) * eB + t * (eA * B 2 2) := by rw [ht_comm]
        _ = t * (A 1 1 * eB + eA * B 2 2) := by rw [mul_assoc, mul_add]

variable (R) in
/-- Definitional carrier equality for `ringL`. -/
theorem ringL_def (s t : R) (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) :
    (ringL R s t hs ht : Set (Matrix (Fin 3) (Fin 3) R)) =
      {M : Matrix (Fin 3) (Fin 3) R |
        M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
        (∃ c : R, M 1 0 = s * c) ∧ (∃ e : R, M 1 2 = t * e)} := by
  rfl

/-- Membership characterization for `ringL`. -/
@[simp]
theorem mem_ringL_iff {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ ringL R s t hs ht ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      (∃ c : R, M 1 0 = s * c) ∧ (∃ e : R, M 1 2 = t * e) := by
  rfl

/-- Simplified membership characterization for `ringL` when $s, t$ are units: the divisibility
conditions on the $(1,0)$- and $(1,2)$-entries hold automatically. -/
theorem mem_ringL_iff_of_isUnit {s t : R} {hs : s ∈ Subring.center R}
    {ht : t ∈ Subring.center R} (hsu : IsUnit s) (htu : IsUnit t)
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ ringL R s t hs ht ↔ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
  rw [mem_ringL_iff]
  refine ⟨fun ⟨h01, h02, h20, h21, _, _⟩ ↦ ⟨h01, h02, h20, h21⟩,
    fun ⟨h01, h02, h20, h21⟩ ↦ ⟨h01, h02, h20, h21, ?_, ?_⟩⟩
  · refine ⟨↑hsu.unit⁻¹ * M 1 0, ?_⟩
    rw [← mul_assoc, hsu.mul_val_inv, one_mul]
  · refine ⟨↑htu.unit⁻¹ * M 1 2, ?_⟩
    rw [← mul_assoc, htu.mul_val_inv, one_mul]

section RingLHelpers

variable {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}

private def ringLProj0 : ringL R s t hs ht →+* R where
  toFun M := M.1 0 0
  map_one' := rfl
  map_mul' A B := by
    rcases (mem_ringL_iff).mp A.2 with ⟨hA01, hA02, _, _, _, _⟩
    exact mul_00_of_zero hA01 hA02
  map_zero' := rfl
  map_add' _ _ := rfl

private def ringLProj2 : ringL R s t hs ht →+* R where
  toFun M := M.1 2 2
  map_one' := rfl
  map_mul' A B := by
    rcases (mem_ringL_iff).mp A.2 with ⟨_, _, hA20, hA21, _, _⟩
    exact mul_22_of_zero hA20 hA21
  map_zero' := rfl
  map_add' _ _ := rfl

private def ringLDiag0 (r : R) : ringL R s t hs ht :=
  ⟨Matrix.single 0 0 r, by
    rw [mem_ringL_iff]
    refine ⟨by simp, by simp, by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

private def ringLDiag1 (r : R) : ringL R s t hs ht :=
  ⟨Matrix.single 1 1 r, by
    rw [mem_ringL_iff]
    refine ⟨by simp, by simp, by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

private def ringLDiag2 (r : R) : ringL R s t hs ht :=
  ⟨Matrix.single 2 2 r, by
    rw [mem_ringL_iff]
    refine ⟨by simp, by simp, by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

private def ringLSub10 (hsu : IsUnit s) (htu : IsUnit t) (r : R) : ringL R s t hs ht :=
  ⟨Matrix.single 1 0 r, by
    rw [mem_ringL_iff_of_isUnit hsu htu]
    exact ⟨by simp, by simp, by simp, by simp⟩⟩

private def ringLSub12 (hsu : IsUnit s) (htu : IsUnit t) (r : R) : ringL R s t hs ht :=
  ⟨Matrix.single 1 2 r, by
    rw [mem_ringL_iff_of_isUnit hsu htu]
    exact ⟨by simp, by simp, by simp, by simp⟩⟩

private theorem ringLProj0_surjective :
    Function.Surjective (ringLProj0 (hs := hs) (ht := ht)) :=
  fun r ↦ ⟨ringLDiag0 r, by change (ringLDiag0 r : ringL R s t hs ht).1 0 0 = r; simp [ringLDiag0]⟩

private theorem ringLProj2_surjective :
    Function.Surjective (ringLProj2 (hs := hs) (ht := ht)) :=
  fun r ↦ ⟨ringLDiag2 r, by change (ringLDiag2 r : ringL R s t hs ht).1 2 2 = r; simp [ringLDiag2]⟩

private theorem ringLDiag0_mul (a b : R) :
    (ringLDiag0 a : ringL R s t hs ht) * ringLDiag0 b = ringLDiag0 (a * b) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringLDiag0]

private theorem ringLDiag1_mul (a b : R) :
    (ringLDiag1 a : ringL R s t hs ht) * ringLDiag1 b = ringLDiag1 (a * b) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringLDiag1]

private theorem ringLDiag2_mul (a b : R) :
    (ringLDiag2 a : ringL R s t hs ht) * ringLDiag2 b = ringLDiag2 (a * b) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringLDiag2]

private theorem ringLDiag0_add (a b : R) :
    (ringLDiag0 (a + b) : ringL R s t hs ht) = ringLDiag0 a + ringLDiag0 b := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringLDiag0]

private theorem ringLDiag2_add (a b : R) :
    (ringLDiag2 (a + b) : ringL R s t hs ht) = ringLDiag2 a + ringLDiag2 b := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringLDiag2]

private theorem ringLDiag0_zero : (ringLDiag0 (0 : R) : ringL R s t hs ht) = 0 := by
  apply Subtype.ext
  ext i j
  simp [ringLDiag0]

private theorem ringLDiag2_zero : (ringLDiag2 (0 : R) : ringL R s t hs ht) = 0 := by
  apply Subtype.ext
  ext i j
  simp [ringLDiag2]

private theorem ringLDiag0_mul_right (r : R) (Y : ringL R s t hs ht) :
    ringLDiag0 r * Y = ringLDiag0 (r * Y.1 0 0) := by
  rcases (mem_ringL_iff).mp Y.2 with ⟨hY01, hY02, _, _, _, _⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ringLDiag0, Matrix.mul_apply, Fin.sum_univ_three, hY01, hY02]

private theorem ringLDiag2_mul_right (r : R) (Y : ringL R s t hs ht) :
    ringLDiag2 r * Y = ringLDiag2 (r * Y.1 2 2) := by
  rcases (mem_ringL_iff).mp Y.2 with ⟨_, _, hY20, hY21, _, _⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ringLDiag2, Matrix.mul_apply, Fin.sum_univ_three, hY20, hY21]

private theorem mul_ringLDiag0_one (hsu : IsUnit s) (htu : IsUnit t)
    (k : ringL R s t hs ht) :
    k * ringLDiag0 1 = ringLDiag0 (k.1 0 0) + ringLSub10 hsu htu (k.1 1 0) := by
  rcases (mem_ringL_iff).mp k.2 with ⟨_, _, hk20, _, _, _⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ringLDiag0, ringLSub10, Matrix.mul_apply, Fin.sum_univ_three, hk20]

private theorem mul_ringLDiag2_one (hsu : IsUnit s) (htu : IsUnit t)
    (k : ringL R s t hs ht) :
    k * ringLDiag2 1 = ringLDiag2 (k.1 2 2) + ringLSub12 hsu htu (k.1 1 2) := by
  rcases (mem_ringL_iff).mp k.2 with ⟨_, hk02, _, _, _, _⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ringLDiag2, ringLSub12, Matrix.mul_apply, Fin.sum_univ_three, hk02]

private theorem isUnit_of_isUnit_diag_ringL (hsu : IsUnit s) (htu : IsUnit t)
    {X : ringL R s t hs ht}
    (h0 : IsUnit (X.1 0 0)) (h1 : IsUnit (X.1 1 1)) (h2 : IsUnit (X.1 2 2)) :
    IsUnit X := by
  rcases (mem_ringL_iff).mp X.2 with ⟨h01, h02, h20, h21, _, _⟩
  let u0 := h0.unit
  let u1 := h1.unit
  let u2 := h2.unit
  have hu0 : (u0 : R) = X.1 0 0 := h0.unit_spec
  have hu1 : (u1 : R) = X.1 1 1 := h1.unit_spec
  have hu2 : (u2 : R) = X.1 2 2 := h2.unit_spec
  let Y : ringL R s t hs ht :=
    ⟨Matrix.of ![![↑u0⁻¹, 0, 0],
       ![-(↑u1⁻¹ * X.1 1 0 * ↑u0⁻¹), ↑u1⁻¹, -(↑u1⁻¹ * X.1 1 2 * ↑u2⁻¹)],
       ![0, 0, ↑u2⁻¹]], by
      rw [mem_ringL_iff_of_isUnit hsu htu]
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
  have hY01 : Y.1 0 1 = 0 := rfl
  have hY02 : Y.1 0 2 = 0 := rfl
  have hY20 : Y.1 2 0 = 0 := rfl
  have hY21 : Y.1 2 1 = 0 := rfl
  refine ⟨⟨X, Y, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change (X.1 * Y.1) 0 0 = 1
      rw [mul_00_of_zero h01 h02]
      change X.1 0 0 * ↑u0⁻¹ = 1
      rw [← hu0, Units.mul_inv]
    · change (X.1 * Y.1) 0 1 = 0
      exact mul_01_of_zero h01 h02 hY01
    · change (X.1 * Y.1) 0 2 = 0
      exact mul_02_of_zero h01 h02 hY02
    · change (X.1 * Y.1) 1 0 = 0
      rw [mul_10_of_zero hY20]
      change X.1 1 0 * ↑u0⁻¹ + X.1 1 1 * -(↑u1⁻¹ * X.1 1 0 * ↑u0⁻¹) = 0
      rw [← hu1, mul_neg, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
    · change (X.1 * Y.1) 1 1 = 1
      rw [mul_11_of_zero hY01 hY21]
      change X.1 1 1 * ↑u1⁻¹ = 1
      rw [← hu1, Units.mul_inv]
    · change (X.1 * Y.1) 1 2 = 0
      rw [mul_12_of_zero hY02]
      change X.1 1 1 * -(↑u1⁻¹ * X.1 1 2 * ↑u2⁻¹) + X.1 1 2 * ↑u2⁻¹ = 0
      rw [← hu1, mul_neg, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
    · change (X.1 * Y.1) 2 0 = 0
      exact mul_20_of_zero h20 h21 hY20
    · change (X.1 * Y.1) 2 1 = 0
      exact mul_21_of_zero h20 h21 hY21
    · change (X.1 * Y.1) 2 2 = 1
      rw [mul_22_of_zero h20 h21]
      change X.1 2 2 * ↑u2⁻¹ = 1
      rw [← hu2, Units.mul_inv]
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change (Y.1 * X.1) 0 0 = 1
      rw [mul_00_of_zero hY01 hY02]
      change ↑u0⁻¹ * X.1 0 0 = 1
      rw [← hu0, Units.inv_mul]
    · change (Y.1 * X.1) 0 1 = 0
      exact mul_01_of_zero hY01 hY02 h01
    · change (Y.1 * X.1) 0 2 = 0
      exact mul_02_of_zero hY01 hY02 h02
    · change (Y.1 * X.1) 1 0 = 0
      rw [mul_10_of_zero h20]
      change -(↑u1⁻¹ * X.1 1 0 * ↑u0⁻¹) * X.1 0 0 + ↑u1⁻¹ * X.1 1 0 = 0
      rw [← hu0, neg_mul, mul_assoc (↑u1⁻¹ * X.1 1 0), Units.inv_mul, mul_one, neg_add_cancel]
    · change (Y.1 * X.1) 1 1 = 1
      rw [mul_11_of_zero h01 h21]
      change ↑u1⁻¹ * X.1 1 1 = 1
      rw [← hu1, Units.inv_mul]
    · change (Y.1 * X.1) 1 2 = 0
      rw [mul_12_of_zero h02]
      change ↑u1⁻¹ * X.1 1 2 + -(↑u1⁻¹ * X.1 1 2 * ↑u2⁻¹) * X.1 2 2 = 0
      rw [← hu2, neg_mul, mul_assoc (↑u1⁻¹ * X.1 1 2), Units.inv_mul, mul_one, add_neg_cancel]
    · change (Y.1 * X.1) 2 0 = 0
      exact mul_20_of_zero hY20 hY21 h20
    · change (Y.1 * X.1) 2 1 = 0
      exact mul_21_of_zero hY20 hY21 h21
    · change (Y.1 * X.1) 2 2 = 1
      rw [mul_22_of_zero hY20 hY21]
      change ↑u2⁻¹ * X.1 2 2 = 1
      rw [← hu2, Units.inv_mul]

private theorem mem_jacobson_ringL_of_diag (hsu : IsUnit s) (htu : IsUnit t)
    {X : ringL R s t hs ht}
    (h0 : X.1 0 0 ∈ Ring.jacobson R) (h1 : X.1 1 1 ∈ Ring.jacobson R)
    (h2 : X.1 2 2 ∈ Ring.jacobson R) :
    X ∈ Ring.jacobson (ringL R s t hs ht) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro Y
  rcases (mem_ringL_iff).mp X.2 with ⟨hX01, hX02, hX20, hX21, _, _⟩
  rcases (mem_ringL_iff).mp Y.2 with ⟨hY01, _, _, hY21, _, _⟩
  apply isUnit_of_isUnit_diag_ringL hsu htu
  · change (1 : R) + (X.1 * Y.1) 0 0 |> IsUnit
    rw [mul_00_of_zero hX01 hX02]
    exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h0 (Y.1 0 0)
  · change (1 : R) + (X.1 * Y.1) 1 1 |> IsUnit
    rw [mul_11_of_zero hY01 hY21]
    exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h1 (Y.1 1 1)
  · change (1 : R) + (X.1 * Y.1) 2 2 |> IsUnit
    rw [mul_22_of_zero hX20 hX21]
    exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h2 (Y.1 2 2)

private theorem ringLDiag_mem_zhouRadical_aux
    (diag : R → ringL R s t hs ht) (proj : ringL R s t hs ht →+* R)
    (h_add : ∀ a b, diag (a + b) = diag a + diag b)
    (h_zero : diag 0 = 0)
    (h_mul : ∀ a b, diag a * diag b = diag (a * b))
    (h_proj : ∀ r, proj (diag r) = r)
    (h_mul_right : ∀ r Y, diag r * Y = diag (r * proj Y))
    (h_sub : ∀ k, k * diag 1 - diag (proj k) ∈ Ring.jacobson (ringL R s t hs ht))
    {a : R} (ha : a ∈ zhouRadical R) :
    diag a ∈ zhouRadical (ringL R s t hs ht) := by
  let L := ringL R s t hs ht
  rw [mem_zhouRadical_iff_forall_isCoatom_isEssential]
  intro K hK hE
  let I : Submodule Rᵐᵒᵖ R :=
    { carrier := {r : R | diag r ∈ K}
      add_mem' := fun {x y} hx hy ↦ by
        change diag (x + y) ∈ K
        rw [h_add]
        exact K.add_mem hx hy
      zero_mem' := by
        change diag 0 ∈ K
        rw [h_zero]
        exact K.zero_mem
      smul_mem' := fun c x hx ↦ by
        change diag (x * unop c) ∈ K
        rw [← h_mul]
        exact K.smul_mem (op (diag (unop c))) hx }
  by_cases h1I : (1 : R) ∈ I
  · have h1K : diag 1 ∈ K := h1I
    have ha_eq : diag a = op (diag a) • diag 1 := by
      change diag a = diag 1 * diag a
      rw [h_mul, one_mul]
    rw [ha_eq]
    exact K.smul_mem (op (diag a)) h1K
  · have hI_coatom : IsCoatom I := by
      refine ⟨fun htop ↦ h1I (by rw [htop]; trivial), fun J hIJ ↦ ?_⟩
      rw [Submodule.eq_top_iff']
      have hnot : ¬ J ≤ I := not_le_of_gt hIJ
      rw [IsConcreteLE.not_le_iff_exists] at hnot
      rcases hnot with ⟨r, hrJ, hrI⟩
      have hrK : diag r ∉ K := hrI
      have hsup : Submodule.span Lᵐᵒᵖ ({diag r} : Set L) ⊔ K = ⊤ := by
        refine hK.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hrK ?_)
        rw [← Submodule.span_singleton_le_iff_mem]
        exact h ▸ le_sup_left
      have h1_mem : (1 : L) ∈ Submodule.span Lᵐᵒᵖ ({diag r} : Set L) ⊔ K := by
        rw [hsup]; trivial
      rw [Submodule.mem_sup] at h1_mem
      rcases h1_mem with ⟨x, hx, k, hk, hxk⟩
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨⟨Y⟩, rfl⟩
      change diag r * Y + k = 1 at hxk
      have hsub_K : k * diag 1 - diag (proj k) ∈ K :=
        Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal.mp (h_sub k) K hK
      have hproj_I : proj k ∈ I := by
        change diag (proj k) ∈ K
        have heq : diag (proj k) = k * diag 1 - (k * diag 1 - diag (proj k)) := by abel
        rw [heq]
        exact K.sub_mem (K.smul_mem (op (diag 1)) hk) hsub_K
      have h1_eq : r * proj Y + proj k = 1 := by
        have hp := congrArg proj hxk
        rw [map_add, map_one, h_mul_right, h_proj] at hp
        exact hp
      have h1J : (1 : R) ∈ J := by
        rw [← h1_eq]
        exact J.add_mem (J.smul_mem (op (proj Y)) hrJ) (hIJ.le hproj_I)
      intro x
      simpa using J.smul_mem (op x) h1J
    have hI_ess : TauCeti.IsEssential I := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro r hr
      have hr0 : diag r ≠ 0 := fun h0 ↦ hr (by
        have hp := congrArg proj h0
        rw [h_proj, map_zero] at hp
        exact hp)
      obtain ⟨Y, hYK, hY0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hE) (diag r) hr0
      change diag r * unop Y ∈ K at hYK
      change diag r * unop Y ≠ 0 at hY0
      rw [h_mul_right] at hYK hY0
      refine ⟨op (proj (unop Y)), hYK, fun h0 ↦ hY0 ?_⟩
      have h0' : r * proj (unop Y) = 0 := h0
      rw [h0', h_zero]
    exact mem_zhouRadical_iff_forall_isCoatom_isEssential.mp ha I hI_coatom hI_ess

private theorem ringLDiag0_mem_zhouRadical (hsu : IsUnit s) (htu : IsUnit t)
    {a : R} (ha : a ∈ zhouRadical R) :
    (ringLDiag0 a : ringL R s t hs ht) ∈ zhouRadical (ringL R s t hs ht) :=
  ringLDiag_mem_zhouRadical_aux ringLDiag0 ringLProj0 ringLDiag0_add ringLDiag0_zero
    ringLDiag0_mul
    (fun r ↦ by change (ringLDiag0 r : ringL R s t hs ht).1 0 0 = r; simp [ringLDiag0])
    ringLDiag0_mul_right (fun k ↦ by
      change k * ringLDiag0 1 - ringLDiag0 (k.1 0 0) ∈ Ring.jacobson (ringL R s t hs ht)
      rw [mul_ringLDiag0_one hsu htu k, add_sub_cancel_left]
      apply mem_jacobson_ringL_of_diag hsu htu <;> simp [ringLSub10]) ha

private theorem ringLDiag2_mem_zhouRadical (hsu : IsUnit s) (htu : IsUnit t)
    {f : R} (hf : f ∈ zhouRadical R) :
    (ringLDiag2 f : ringL R s t hs ht) ∈ zhouRadical (ringL R s t hs ht) :=
  ringLDiag_mem_zhouRadical_aux ringLDiag2 ringLProj2 ringLDiag2_add ringLDiag2_zero
    ringLDiag2_mul
    (fun r ↦ by change (ringLDiag2 r : ringL R s t hs ht).1 2 2 = r; simp [ringLDiag2])
    ringLDiag2_mul_right (fun k ↦ by
      change k * ringLDiag2 1 - ringLDiag2 (k.1 2 2) ∈ Ring.jacobson (ringL R s t hs ht)
      rw [mul_ringLDiag2_one hsu htu k, add_sub_cancel_left]
      apply mem_jacobson_ringL_of_diag hsu htu <;> simp [ringLSub12]) hf

end RingLHelpers

/-- Exact characterization of $\delta(L_{(s,t)}(R))$ (sharp repair of Lemma 3.10,
`main.tex:642-646`): for $s, t \in C(R) \cap U(R)$ and $M \in L_{(s,t)}(R)$,
$M \in \delta(L_{(s,t)}(R))$ if and only if $M_{0,0} \in \delta(R)$, $M_{1,1} \in J(R)$, and
$M_{2,2} \in \delta(R)$. -/
theorem mem_zhouRadical_ringL_iff {s t : R} (hs : s ∈ Subring.center R)
    (ht : t ∈ Subring.center R) (hsu : IsUnit s) (htu : IsUnit t)
    {M : ringL R s t hs ht} :
    M ∈ zhouRadical (ringL R s t hs ht) ↔
      M.1 0 0 ∈ zhouRadical R ∧ M.1 1 1 ∈ Ring.jacobson R ∧ M.1 2 2 ∈ zhouRadical R := by
  let L := ringL R s t hs ht
  constructor
  · intro hM
    refine ⟨mem_zhouRadical_of_surjective ringLProj0 ringLProj0_surjective hM, ?_,
      mem_zhouRadical_of_surjective ringLProj2 ringLProj2_surjective hM⟩
    rw [Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal]
    intro N hN
    let K : Submodule Lᵐᵒᵖ L :=
      { carrier := {X : L | X.1 1 1 ∈ N}
        add_mem' := fun hx hy ↦ N.add_mem hx hy
        zero_mem' := N.zero_mem
        smul_mem' := fun r X hX ↦ by
          change (X * unop r).1 1 1 ∈ N
          rcases (mem_ringL_iff).mp (unop r).2 with ⟨hr01, _, _, hr21, _, _⟩
          rw [Subring.coe_mul, mul_11_of_zero hr01 hr21]
          exact N.smul_mem (op ((unop r).1 1 1)) hX }
    have hK_coatom : IsCoatom K := by
      refine ⟨fun htop ↦ hN.1 ?_, fun J hKJ ↦ ?_⟩
      · have h1K : (1 : L) ∈ K := by rw [htop]; trivial
        have h1N : (1 : R) ∈ N := h1K
        rw [Submodule.eq_top_iff']
        intro r
        simpa using N.smul_mem (op r) h1N
      · rw [Submodule.eq_top_iff']
        have hnot : ¬ J ≤ K := not_le_of_gt hKJ
        rw [IsConcreteLE.not_le_iff_exists] at hnot
        rcases hnot with ⟨X, hXJ, hXK⟩
        have hX11 : X.1 1 1 ∉ N := hXK
        have hsup : Submodule.span Rᵐᵒᵖ ({X.1 1 1} : Set R) ⊔ N = ⊤ := by
          refine hN.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hX11 ?_)
          rw [← Submodule.span_singleton_le_iff_mem]
          exact h ▸ le_sup_left
        have h1_mem : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({X.1 1 1} : Set R) ⊔ N := by
          rw [hsup]; trivial
        rw [Submodule.mem_sup] at h1_mem
        rcases h1_mem with ⟨a, ha, n, hn, han⟩
        rw [Submodule.mem_span_singleton] at ha
        rcases ha with ⟨⟨r⟩, rfl⟩
        change X.1 1 1 * r + n = 1 at han
        let Z : L := 1 - X * ringLDiag1 r
        have hZ_K : Z ∈ K := by
          change (1 - X * ringLDiag1 r).1 1 1 ∈ N
          have hZ11 : (1 - X * ringLDiag1 r : L).1 1 1 = n := by
            have hmul : (X * ringLDiag1 r : L).1 1 1 = X.1 1 1 * r := by
              rw [Subring.coe_mul, mul_11_of_zero (by simp [ringLDiag1]) (by simp [ringLDiag1])]
              simp [ringLDiag1]
            change 1 - (X * ringLDiag1 r : L).1 1 1 = n
            rw [hmul, ← han, add_sub_cancel_left]
          rwa [hZ11]
        have h1J : (1 : L) ∈ J := by
          have h1_eq : X * ringLDiag1 r + Z = 1 := add_sub_cancel _ _
          rw [← h1_eq]
          exact J.add_mem (J.smul_mem (op (ringLDiag1 r)) hXJ) (hKJ.le hZ_K)
        intro Y
        simpa using J.smul_mem (op Y) h1J
    have hK_ess : TauCeti.IsEssential K := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro X hX
      by_cases hX11 : X.1 1 1 = 0
      · refine ⟨op (1 : L), ?_, ?_⟩
        · change (X * 1).1 1 1 ∈ N
          rw [mul_one, hX11]
          exact N.zero_mem
        · change X * 1 ≠ 0
          rwa [mul_one]
      · refine ⟨op (ringLSub10 hsu htu (1 : R)), ?_, ?_⟩
        · change (X * ringLSub10 hsu htu 1).1 1 1 ∈ N
          rw [Subring.coe_mul, mul_11_of_zero (by simp [ringLSub10]) (by simp [ringLSub10])]
          simp [ringLSub10, N.zero_mem]
        · intro h0
          have h10 := congrArg (fun Z : L ↦ Z.1 1 0) h0
          change (X * ringLSub10 hsu htu 1).1 1 0 = 0 at h10
          rw [Subring.coe_mul, mul_10_of_zero (by simp [ringLSub10])] at h10
          have h10' : X.1 1 1 = 0 := by
            simpa [ringLSub10] using h10
          exact hX11 h10'
    exact mem_zhouRadical_iff_forall_isCoatom_isEssential.mp hM K hK_coatom hK_ess
  · rintro ⟨h0, h1, h2⟩
    let M0 : L := ringLDiag0 (M.1 0 0)
    let M1 : L := ringLSub10 hsu htu (M.1 1 0) + ringLDiag1 (M.1 1 1) +
      ringLSub12 hsu htu (M.1 1 2)
    let M2 : L := ringLDiag2 (M.1 2 2)
    have hsplit : M = M0 + M1 + M2 := by
      rcases (mem_ringL_iff).mp M.2 with ⟨hM01, hM02, hM20, hM21, _, _⟩
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M0, M1, M2, ringLDiag0, ringLDiag1, ringLDiag2, ringLSub10, ringLSub12,
          hM01, hM02, hM20, hM21]
    have hM0 : M0 ∈ zhouRadical L := ringLDiag0_mem_zhouRadical hsu htu h0
    have hM1 : M1 ∈ zhouRadical L := by
      apply mem_zhouRadical_of_mem_jacobson
      apply mem_jacobson_ringL_of_diag hsu htu
      · simp [M1, ringLSub10, ringLDiag1, ringLSub12]
      · simpa [M1, ringLSub10, ringLDiag1, ringLSub12] using h1
      · simp [M1, ringLSub10, ringLDiag1, ringLSub12]
    have hM2 : M2 ∈ zhouRadical L := ringLDiag2_mem_zhouRadical hsu htu h2
    rw [hsplit]
    exact (zhouRadical L).add_mem ((zhouRadical L).add_mem hM0 hM1) hM2

private theorem zhouRadical_zmod_two_eq_top : zhouRadical (ZMod 2) = ⊤ := by
  have : IsSimpleModule (ZMod 2)ᵐᵒᵖ (ZMod 2) := by
    rw [isSimpleModule_iff]
    refine ⟨fun K ↦ ?_⟩
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · refine Or.inr ?_
      rw [Submodule.eq_top_iff']
      rw [← ne_eq, Submodule.ne_bot_iff] at hK
      rcases hK with ⟨x, hxK, hx0⟩
      have hx1 : x = 1 := by fin_cases x <;> tauto
      rw [hx1] at hxK
      intro y
      simpa using K.smul_mem (op y) hxK
  have hTopSimple : IsSimpleModule (ZMod 2)ᵐᵒᵖ (⊤ : Submodule (ZMod 2)ᵐᵒᵖ (ZMod 2)) :=
    IsSimpleModule.congr (Submodule.topEquiv (R := (ZMod 2)ᵐᵒᵖ) (M := ZMod 2))
  have h1_soc : (1 : ZMod 2) ∈ rightSocleIdeal (ZMod 2) := by
    rw [mem_rightSocleIdeal_iff]
    exact TauCeti.le_socle hTopSimple Submodule.mem_top
  exact Ideal.eq_top_of_isUnit_mem _ (rightSocleIdeal_le_zhouRadical h1_soc) isUnit_one

/-- Disproof of literal Lemma 3.10 (`\label{Lst}`, `main.tex:642-646`): over
$\mathbb{Z}/2\mathbb{Z}$ with $s = t = 1$, the matrix
$E_{1,1} \in L_{(1,1)}(\mathbb{Z}/2\mathbb{Z})$ has all three diagonal entries in
$\delta(\mathbb{Z}/2\mathbb{Z}) = \mathbb{Z}/2\mathbb{Z}$, yet
$E_{1,1} \notin \delta(L_{(1,1)}(\mathbb{Z}/2\mathbb{Z}))$. -/
theorem not_lemma_3_10_zmod_two :
    ∃ M : ringL (ZMod 2) 1 1 (Subring.one_mem _) (Subring.one_mem _),
      (M.1 0 0 ∈ zhouRadical (ZMod 2) ∧ M.1 1 1 ∈ zhouRadical (ZMod 2) ∧
        M.1 2 2 ∈ zhouRadical (ZMod 2)) ∧
      M ∉ zhouRadical (ringL (ZMod 2) 1 1 (Subring.one_mem _) (Subring.one_mem _)) := by
  refine ⟨ringLDiag1 (1 : ZMod 2), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [zhouRadical_zmod_two_eq_top]; trivial
  · rw [zhouRadical_zmod_two_eq_top]; trivial
  · rw [zhouRadical_zmod_two_eq_top]; trivial
  · rw [mem_zhouRadical_ringL_iff (Subring.one_mem _) (Subring.one_mem _) isUnit_one isUnit_one]
    rintro ⟨_, h1, _⟩
    have h1' : (1 : ZMod 2) ∈ Ring.jacobson (ZMod 2) := by
      simpa [ringLDiag1] using h1
    have hu : IsUnit ((1 : ZMod 2) + 1 * (-1)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h1' (-1)
    have h0 : (1 : ZMod 2) + 1 * (-1) = 0 := by decide
    rw [h0] at hu
    exact not_isUnit_zero hu

/-- Exact characterization of $\delta$-reversibility of $L_{(s,t)}(R)$ (sharp repair of
Theorem 3.11, `main.tex:648-654`): for $s, t \in C(R) \cap U(R)$, $L_{(s,t)}(R)$ is
$\delta$-reversible if and only if $R$ is $J$-reversible. -/
theorem isDeltaReversible_ringL_iff {s t : R} (hs : s ∈ Subring.center R)
    (ht : t ∈ Subring.center R) (hsu : IsUnit s) (htu : IsUnit t) :
    IsDeltaReversible (ringL R s t hs ht) ↔ IsJReversible R := by
  constructor
  · intro hL
    rw [isJReversible_iff]
    intro a b hab
    have hAB : (ringLDiag1 a : ringL R s t hs ht) * ringLDiag1 b = 0 := by
      rw [ringLDiag1_mul, hab]
      apply Subtype.ext
      ext i j
      simp [ringLDiag1]
    have hBA := isDeltaReversible_iff.mp hL hAB
    rw [mem_zhouRadical_ringL_iff hs ht hsu htu] at hBA
    have h11 : ((ringLDiag1 b : ringL R s t hs ht) * ringLDiag1 a).1 1 1 = b * a := by
      rw [ringLDiag1_mul]
      simp [ringLDiag1]
    have hba11 := hBA.2.1
    rwa [h11] at hba11
  · intro hJ
    have hD : IsDeltaReversible R := isDeltaReversible_of_isJReversible hJ
    rw [isDeltaReversible_iff]
    intro A B hAB
    rcases (mem_ringL_iff).mp A.2 with ⟨hA01, hA02, hA20, hA21, _, _⟩
    rcases (mem_ringL_iff).mp B.2 with ⟨hB01, hB02, hB20, hB21, _, _⟩
    have h00 : A.1 0 0 * B.1 0 0 = 0 := by
      have h := congrArg (fun M : ringL R s t hs ht ↦ M.1 0 0) hAB
      rw [Subring.coe_mul, mul_00_of_zero hA01 hA02] at h
      exact h
    have h11 : A.1 1 1 * B.1 1 1 = 0 := by
      have h := congrArg (fun M : ringL R s t hs ht ↦ M.1 1 1) hAB
      rw [Subring.coe_mul, mul_11_of_zero hB01 hB21] at h
      exact h
    have h22 : A.1 2 2 * B.1 2 2 = 0 := by
      have h := congrArg (fun M : ringL R s t hs ht ↦ M.1 2 2) hAB
      rw [Subring.coe_mul, mul_22_of_zero hA20 hA21] at h
      exact h
    rw [mem_zhouRadical_ringL_iff hs ht hsu htu]
    refine ⟨?_, ?_, ?_⟩
    · rw [Subring.coe_mul, mul_00_of_zero hB01 hB02]
      exact isDeltaReversible_iff.mp hD h00
    · rw [Subring.coe_mul, mul_11_of_zero hA01 hA21]
      exact isJReversible_iff.mp hJ h11
    · rw [Subring.coe_mul, mul_22_of_zero hB20 hB21]
      exact isDeltaReversible_iff.mp hD h22

/-- Sound direction of Theorem 3.11 (`main.tex:648-654`): if $L_{(s,t)}(R)$ is $\delta$-reversible,
then $R$ is $\delta$-reversible. -/
theorem isDeltaReversible_of_ringL {s t : R} {hs : s ∈ Subring.center R}
    {ht : t ∈ Subring.center R} (h : IsDeltaReversible (ringL R s t hs ht)) :
    IsDeltaReversible R :=
  isDeltaReversible_of_retract ringLProj0 ringLProj0_surjective ringLDiag0
    ringLDiag0_zero (fun a b ↦ (ringLDiag0_mul a b).symm)
    (fun a ↦ by change (ringLDiag0 a : ringL R s t hs ht).1 0 0 = a; simp [ringLDiag0]) h

/-- Disproof of literal Theorem 3.11 (`main.tex:648-654`): $M_2(\mathbb{Z}/2\mathbb{Z})$ is
$\delta$-reversible, yet $L_{(1,1)}(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not $\delta$-reversible. -/
theorem not_thm_3_11_matrix_fin_two_zmod_two :
    IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsDeltaReversible
        (ringL (Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 (Subring.one_mem _) (Subring.one_mem _)) := by
  refine ⟨not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two.1 0, fun hL ↦ ?_⟩
  have hJ : IsJReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    (isDeltaReversible_ringL_iff (Subring.one_mem _) (Subring.one_mem _)
      isUnit_one isUnit_one).mp hL
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (1 : Fin 2) 1 (1 : ZMod 2)
  let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (0 : Fin 2) 1 (1 : ZMod 2)
  have hAB : A * B = 0 := by decide
  have hBA : B * A = B := by decide
  have hBJ : B ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    rw [← hBA]
    exact isJReversible_iff.mp hJ hAB
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (1 : Fin 2) 0 (1 : ZMod 2)
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hBJ Y
  let E : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (0 : Fin 2) 0 (1 : ZMod 2)
  have hmul0 : (1 + B * Y) * E = 0 := by decide
  have hE0 : E = 0 := by
    calc E = ↑u⁻¹ * (↑u * E) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((1 + B * Y) * E) := by rw [hu]
      _ = 0 := by rw [hmul0, mul_zero]
  exact (by decide : E ≠ 0) hE0

end Papers.arxiv_2405_08942

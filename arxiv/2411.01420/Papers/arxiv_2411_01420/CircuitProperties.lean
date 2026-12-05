module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.SampleComplexity

import Mathlib.Data.Nat.Log

/-!
# Circuit Implementations, Memory/Gate Tradeoffs, Noise Robustness, and Theorem 1.1

Formalizes Section 3.8 (`sec_other_props`, `main.tex:602-633`) and Theorem 1.1 (`main_thm`,
`main.tex:193-202`) of Pulkit Sinha, *Dimension Independent and Computationally Efficient Shadow
Tomography* (`arXiv:2411.01420`):

- **Projector compute-rotate-uncompute (`main.tex:610-616`)**: exact unitary identity reducing
  `exp(-i (θ/2) (M ⊗ X))` to compute-$M$, controlled-$R_X(\theta)$, uncompute-$M$, and exact
  factorization of `algoUnitary M n k` into $n \cdot k$ commuting two-register gates.
- **Read-once wire reordering (`main.tex:618-625`)**: exact commutation between operations on
  distinct copies $r_1 \ne r_2$ of $\rho$, proving that the round-major Algorithm 1 unitary equals
  the copy-major read-once unitary touching each copy of $\rho$ once with $mk + 1$ ancilla qubits.
- **$O(1)$-ancilla sequential qubit reuse (`main.tex:626`)**: exact equality between measuring and
  resetting $1$ ancilla qubit $k$ times sequentially and running the parallel $k$-qubit instrument
  `roundInstrument M n k`.
- **$O(\log n)$-ancilla binary-adder controlled rotations (`main.tex:628-630`)**: exact binary
  expansion factorization $\prod_{b=0}^{L-1} R_X(c_b 2^b \alpha) = R_X(c \alpha)$ for
  $L = \lfloor \log_2 n \rfloor + 1$.
- **Qubit measurement-noise robustness (`main.tex:608`)**: linear Lipschitz sensitivity of
  `algorithm1Estimate` with respect to Hamming bit-flip errors.
- **Theorem 1.1 (`main_thm`, `main.tex:193-202`)**: unified statement of the main guarantees.

## Main results

- `ctrlRotX_eq_exp`, `compute_rotate_uncompute_eq`: projector compute-rotate-uncompute identities.
- `commute_copyRoundUnitary_of_ne_copy`, `roundMajor_eq_copyMajor_unitary`: read-once equivalence.
- `seqSingleAncillaInstrument_eq_roundInstrument`: $O(1)$-ancilla sequential reuse equivalence.
- `prod_rotX_binary_digits`: $O(\log n)$-ancilla binary-weighted controlled-rotation identity.
- `algorithm1Estimate_robust_noise`: measurement bit-flip robustness.
- `main_thm`: Theorem 1.1 (`main.tex:193-202`).
-/

public section

noncomputable section

open Cslib.Quantum Matrix
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker

namespace Papers.arxiv_2411_01420

/-! ### Ordered Products and Commutation Helper -/

section OrderedProd

/-- Left-to-right ordered composition of gates: `orderedProd [U₀, U₁, ...] = ... * U₁ * U₀`,
applying `l[0]` first and `l[n-1]` last. -/
def orderedProd {α : Type*} [Monoid α] (l : List α) : α :=
  l.foldl (fun acc g ↦ g * acc) 1

theorem orderedProd_nil {α : Type*} [Monoid α] : orderedProd ([] : List α) = 1 := by
  rw [orderedProd]; rfl

theorem orderedProd_cons {α : Type*} [Monoid α] (g : α) (l : List α) :
    orderedProd (g :: l) = orderedProd l * g := by
  have hfold : ∀ (l : List α) (a : α), l.foldl (fun acc x ↦ x * acc) a =
      l.foldl (fun acc x ↦ x * acc) 1 * a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, mul_one]
      rw [ih (x * a), ih x, mul_assoc]
  rw [orderedProd, List.foldl_cons, mul_one, hfold, orderedProd]

theorem orderedProd_append {α : Type*} [Monoid α] (l₁ l₂ : List α) :
    orderedProd (l₁ ++ l₂) = orderedProd l₂ * orderedProd l₁ := by
  induction l₁ with
  | nil => simp [orderedProd_nil]
  | cons g gs ih => rw [List.cons_append, orderedProd_cons, orderedProd_cons, ih, mul_assoc]

theorem commute_orderedProd_left {α : Type*} [Monoid α] {l : List α} {x : α}
    (h : ∀ g ∈ l, Commute g x) : Commute (orderedProd l) x := by
  induction l with
  | nil => rw [orderedProd_nil]; exact Commute.one_left x
  | cons g gs ih =>
    rw [orderedProd_cons]
    exact (ih fun y hy ↦ h y (List.mem_cons_of_mem g hy)).mul_left (h g List.mem_cons_self)

theorem commute_orderedProd_right {α : Type*} [Monoid α] {l : List α} {x : α}
    (h : ∀ g ∈ l, Commute x g) : Commute x (orderedProd l) :=
  (commute_orderedProd_left fun g hg ↦ (h g hg).symm).symm

/-- Reordering theorem for a 2D grid of gates whose columns pairwise commute:
row-major composition equals column-major composition (`main.tex:621`). -/
theorem orderedProd_rowMajor_eq_colMajor {α : Type*} [Monoid α] {m n : ℕ}
    (G : Fin m → Fin n → α)
    (hcomm : ∀ (i₁ i₂ : Fin m) (r₁ r₂ : Fin n), r₁ ≠ r₂ → Commute (G i₁ r₁) (G i₂ r₂)) :
    orderedProd ((List.finRange m).map fun i ↦
        orderedProd ((List.finRange n).map fun r ↦ G i r)) =
      orderedProd ((List.finRange n).map fun r ↦
        orderedProd ((List.finRange m).map fun i ↦ G i r)) := by
  have hgen : ∀ (L : List (Fin m)) (R : List (Fin n)), R.Nodup →
      orderedProd (L.map fun i ↦ orderedProd (R.map fun r ↦ G i r)) =
        orderedProd (R.map fun r ↦ orderedProd (L.map fun i ↦ G i r)) := by
    intro L
    induction L with
    | nil =>
      intro R hR
      simp only [List.map_nil, orderedProd_nil]
      induction R with
      | nil => simp [orderedProd_nil]
      | cons r rs ihr =>
        rw [List.nodup_cons] at hR
        rw [List.map_cons, orderedProd_cons, mul_one]
        exact ihr hR.2
    | cons i is ih =>
      intro R hR
      simp only [List.map_cons, orderedProd_cons, ih R hR]
      clear ih
      induction R with
      | nil => simp [orderedProd_nil]
      | cons r rs ihr =>
        rw [List.nodup_cons] at hR
        simp only [List.map_cons, orderedProd_cons]
        have hcomm_r : Commute (orderedProd (is.map fun j ↦ G j r))
            (orderedProd (rs.map fun r' ↦ G i r')) := by
          refine commute_orderedProd_left fun x hx ↦ ?_
          rw [List.mem_map] at hx
          obtain ⟨j, _, rfl⟩ := hx
          refine commute_orderedProd_right fun y hy ↦ ?_
          rw [List.mem_map] at hy
          obtain ⟨r', hr', rfl⟩ := hy
          exact hcomm j i r r' (fun heq ↦ hR.1 (heq ▸ hr'))
        calc
          orderedProd (rs.map fun r' ↦ orderedProd (is.map fun j ↦ G j r')) *
              orderedProd (is.map fun j ↦ G j r) *
              (orderedProd (rs.map fun r' ↦ G i r') * G i r)
            = orderedProd (rs.map fun r' ↦ orderedProd (is.map fun j ↦ G j r')) *
                (orderedProd (is.map fun j ↦ G j r) * orderedProd (rs.map fun r' ↦ G i r')) *
                G i r := by simp only [mul_assoc]
          _ = orderedProd (rs.map fun r' ↦ orderedProd (is.map fun j ↦ G j r')) *
                (orderedProd (rs.map fun r' ↦ G i r') * orderedProd (is.map fun j ↦ G j r)) *
                G i r := by rw [hcomm_r.eq]
          _ = (orderedProd (rs.map fun r' ↦ orderedProd (is.map fun j ↦ G j r')) *
                orderedProd (rs.map fun r' ↦ G i r')) *
                (orderedProd (is.map fun j ↦ G j r) * G i r) := by simp only [mul_assoc]
          _ = orderedProd (rs.map fun r' ↦ orderedProd (is.map fun j ↦ G j r') * G i r') *
                (orderedProd (is.map fun j ↦ G j r) * G i r) := by rw [ihr hR.2]
  exact hgen (List.finRange m) (List.finRange n) (List.nodup_finRange n)

end OrderedProd

/-! ### Projector Compute-Rotate-Uncompute Identities (`main.tex:610-616`) -/

section ProjectorGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-copy projector compute/uncompute gate `(1 - M) ⊗ I + M ⊗ X` on `ι × Bool`
(`main.tex:614`). -/
def projCompute (M : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (1 - M) ⊗ₖ (1 : Matrix Bool Bool ℂ) + M ⊗ₖ pauliX

/-- Controlled $X$-rotation gate `(1 - M) ⊗ I + M ⊗ R_X(θ)` on `ι × Bool` (`main.tex:614`). -/
def ctrlRotX (M : Matrix ι ι ℂ) (θ : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (1 - M) ⊗ₖ (1 : Matrix Bool Bool ℂ) + M ⊗ₖ rotX θ

/-- Controlled rotation on scratch qubit and target ancilla, identity on data register `ι`. -/
def ctrlScratchRotX (θ : ℝ) : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ :=
  Matrix.of fun p q ↦
    (if p.1.1 = q.1.1 then (1 : ℂ) else 0) *
      ctrlRotX (Cslib.Quantum.pureState (Cslib.Quantum.ket true)) θ (p.1.2, p.2) (q.1.2, q.2)

theorem projCompute_mul_self {M : Matrix ι ι ℂ} (hM : IsProjector M) :
    projCompute M * projCompute M = 1 := by
  have h1M : (1 - M) * (1 - M) = 1 - M := by simp [sub_mul, mul_sub, hM.mul_self]
  have hM1 : M * (1 - M) = 0 := by simp [mul_sub, hM.mul_self]
  have h1M_M : (1 - M) * M = 0 := by simp [sub_mul, hM.mul_self]
  rw [projCompute, add_mul, mul_add, mul_add]
  simp only [← Matrix.mul_kronecker_mul, h1M, hM1, h1M_M, hM.mul_self, mul_one, one_mul,
    pauliX_mul_self, Matrix.zero_kronecker, add_zero, zero_add, ← Matrix.add_kronecker,
    sub_add_cancel, Matrix.one_kronecker_one]

theorem projCompute_isHermitian {M : Matrix ι ι ℂ} (hM : IsProjector M) :
    (projCompute M).IsHermitian := by
  rw [Matrix.IsHermitian, projCompute, conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, conjTranspose_one,
    hM.isHermitian.eq, isHermitian_pauliX.eq]

/-- Exact exponential identity for controlled $R_X(\theta)$ on a projector `M`:
`ctrlRotX M θ = exp(-i (θ / 2) (M ⊗ X))` (`main.tex:612-615`). -/
theorem ctrlRotX_eq_exp {M : Matrix ι ι ℂ} (hM : IsProjector M) (θ : ℝ) :
    ctrlRotX M θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • (M ⊗ₖ pauliX)) := by
  set c : ℂ := -Complex.I * ((θ / 2 : ℝ) : ℂ)
  have hpow : ∀ k : ℕ, (c • (M ⊗ₖ pauliX)) ^ (k + 1) = M ⊗ₖ ((c • pauliX) ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simp [Matrix.kronecker_smul]
    | succ k ih =>
      rw [pow_succ, ih, ← Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, hM.mul_self,
        ← pow_succ]
  have hC1 : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (Y : Matrix (ι × Bool) (ι × Bool) ℂ) (k : ℕ),
      ‖Y ^ k‖ ≤ C1 * ‖Y‖ ^ k := by
    refine ⟨max 1 ‖(1 : Matrix (ι × Bool) (ι × Bool) ℂ)‖, le_max_left _ _, fun Y k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      calc
        ‖Y ^ (k + 1)‖ ≤ ‖Y‖ ^ (k + 1) := norm_pow_le' Y (Nat.succ_pos k)
        _ = 1 * ‖Y‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ max 1 ‖(1 : Matrix (ι × Bool) (ι × Bool) ℂ)‖ * ‖Y‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hC2 : ∃ C2 : ℝ, 1 ≤ C2 ∧ ∀ (Y : Matrix Bool Bool ℂ) (k : ℕ),
      ‖Y ^ k‖ ≤ C2 * ‖Y‖ ^ k := by
    refine ⟨max 1 ‖(1 : Matrix Bool Bool ℂ)‖, le_max_left _ _, fun Y k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      calc
        ‖Y ^ (k + 1)‖ ≤ ‖Y‖ ^ (k + 1) := norm_pow_le' Y (Nat.succ_pos k)
        _ = 1 * ‖Y‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ max 1 ‖(1 : Matrix Bool Bool ℂ)‖ * ‖Y‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsumm1 : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (c • (M ⊗ₖ pauliX)) ^ k := by
    obtain ⟨C1, _, hC1_le⟩ := hC1
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial ‖c • (M ⊗ₖ pauliX)‖).mul_left C1))
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (k.factorial : ℝ)⁻¹ * ‖(c • (M ⊗ₖ pauliX)) ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * (C1 * ‖c • (M ⊗ₖ pauliX)‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hC1_le _ k) (by positivity)
      _ = C1 * (‖c • (M ⊗ₖ pauliX)‖ ^ k / (k.factorial : ℝ)) := by ring
  have hsumm2 : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (c • pauliX) ^ k := by
    obtain ⟨C2, _, hC2_le⟩ := hC2
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial ‖c • pauliX‖).mul_left C2))
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (k.factorial : ℝ)⁻¹ * ‖(c • pauliX) ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * (C2 * ‖c • pauliX‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hC2_le _ k) (by positivity)
      _ = C2 * (‖c • pauliX‖ ^ k / (k.factorial : ℝ)) := by ring
  have hexp1 : NormedSpace.exp (c • (M ⊗ₖ pauliX)) =
      1 + ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • (M ⊗ₖ ((c • pauliX) ^ (k + 1))) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [hsumm1.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, hpow]
  have hexp2 : rotX θ =
      1 + ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • ((c • pauliX) ^ (k + 1)) := by
    rw [rotX_eq_exp, show (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = c from rfl,
      NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [hsumm2.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  have htsum_kron : (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • (M ⊗ₖ ((c • pauliX) ^ (k + 1)))) =
      M ⊗ₖ (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • ((c • pauliX) ^ (k + 1))) := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    have hev1 : ∀ f : ℕ → Matrix (ι × Bool) (ι × Bool) ℂ, Summable f →
        (∑' k, f k) (i₁, b₁) (i₂, b₂) = ∑' k, f k (i₁, b₁) (i₂, b₂) := fun f hf ↦ by
      let evL : Matrix (ι × Bool) (ι × Bool) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun A ↦ A (i₁, b₁) (i₂, b₂)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact evL.toContinuousLinearMap.map_tsum hf
    have hev2 : ∀ f : ℕ → Matrix Bool Bool ℂ, Summable f →
        (∑' k, f k) b₁ b₂ = ∑' k, f k b₁ b₂ := fun f hf ↦ by
      let evL : Matrix Bool Bool ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun A ↦ A b₁ b₂
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact evL.toContinuousLinearMap.map_tsum hf
    have hs1 : Summable fun k : ℕ ↦
        (((k + 1).factorial : ℂ)⁻¹) • (M ⊗ₖ ((c • pauliX) ^ (k + 1))) := by
      have h := hsumm1.comp_injective Nat.succ_injective
      exact h.congr fun k ↦ by simp [hpow]
    have hs2 : Summable fun k : ℕ ↦
        (((k + 1).factorial : ℂ)⁻¹) • ((c • pauliX) ^ (k + 1)) :=
      hsumm2.comp_injective Nat.succ_injective
    rw [hev1 _ hs1, Matrix.kroneckerMap_apply, hev2 _ hs2, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  rw [hexp1, htsum_kron, ctrlRotX, hexp2, Matrix.kronecker_add, ← add_assoc,
    ← Matrix.add_kronecker, sub_add_cancel, Matrix.one_kronecker_one]

/-- Compute-rotate-uncompute exact circuit identity (`main.tex:614`):
initializing scratch qubit `P` in `|0⟩`, computing `M` into `P`, applying controlled-$R_X(\theta)$
from `P` to target ancilla `b`, and uncomputing `M` from `P` implements `ctrlRotX M θ` exactly on
the `|0⟩` scratch subspace. -/
theorem compute_rotate_uncompute_eq {M : Matrix ι ι ℂ} (hM : IsProjector M) (θ : ℝ) :
    (((projCompute M ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        ctrlScratchRotX θ *
        (projCompute M ⊗ₖ (1 : Matrix Bool Bool ℂ))).submatrix
      (fun p : ι × Bool ↦ ((p.1, false), p.2))
      (fun p : ι × Bool ↦ ((p.1, false), p.2))) = ctrlRotX M θ := by
  have h1M : (1 - M) * (1 - M) = 1 - M := by simp [sub_mul, mul_sub, hM.mul_self]
  have hpc_ff : ∀ a c : ι, projCompute M (a, false) (c, false) = (1 - M) a c := fun a c ↦ by
    simp [projCompute, pauliX_apply]
  have hpc_ft : ∀ a c : ι, projCompute M (a, false) (c, true) = M a c := fun a c ↦ by
    simp [projCompute, pauliX_apply]
  have hpc_tf : ∀ a c : ι, projCompute M (a, true) (c, false) = M a c := fun a c ↦ by
    simp [projCompute, pauliX_apply]
  have hcs_diag : ∀ (a c : ι) (p₁ p₂ b₁ b₂ : Bool),
      ctrlScratchRotX θ ((a, p₁), b₁) ((c, p₂), b₂) =
        if a = c ∧ p₁ = p₂ then
          (if p₁ then rotX θ b₁ b₂ else (1 : Matrix Bool Bool ℂ) b₁ b₂)
        else 0 := fun a c p₁ p₂ b₁ b₂ ↦ by
    simp only [ctrlScratchRotX, Matrix.of_apply, ctrlRotX, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hac : a = c
    · subst hac
      cases p₁ <;> cases p₂ <;> simp [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
    · simp [hac]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₂]
  · simp only [↓reduceIte, mul_one]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ι, ∀ p₂ : Bool,
        (∑ q : (ι × Bool) × Bool,
          projCompute M (a₁, false) q.1 * (if b₁ = q.2 then 1 else 0) *
            ctrlScratchRotX θ q ((x, p₂), b₂)) =
        projCompute M (a₁, false) (x, p₂) *
          (if p₂ then rotX θ b₁ b₂ else (1 : Matrix Bool Bool ℂ) b₁ b₂) := fun x p₂ ↦ by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x, p₂)]
      · rw [Finset.sum_eq_single b₁]
        · simp [hcs_diag]
        · intro y _ hyb; simp [Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hrx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : ¬ (r.1 = x ∧ r.2 = p₂) := fun ⟨h1, h2⟩ ↦ hrx (Prod.ext h1 h2)
        simp [hcs_diag, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Fintype.sum_bool, hpc_ff, hpc_ft, hpc_tf]
    simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]
    have hsum1 : (∑ x : ι, M a₁ x * rotX θ b₁ b₂ * M x a₂) = M a₁ a₂ * rotX θ b₁ b₂ := by
      have : (∑ x : ι, M a₁ x * rotX θ b₁ b₂ * M x a₂) = (M * M) a₁ a₂ * rotX θ b₁ b₂ := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [this, hM.mul_self]
    have hsum0 : (∑ x : ι, (1 - M) a₁ x * (1 : Matrix Bool Bool ℂ) b₁ b₂ * (1 - M) x a₂) =
        (1 - M) a₁ a₂ * (1 : Matrix Bool Bool ℂ) b₁ b₂ := by
      have : (∑ x : ι, (1 - M) a₁ x * (1 : Matrix Bool Bool ℂ) b₁ b₂ * (1 - M) x a₂) =
          ((1 - M) * (1 - M)) a₁ a₂ * (1 : Matrix Bool Bool ℂ) b₁ b₂ := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [this, h1M]
    rw [hsum1, hsum0, add_comm]
    simp [ctrlRotX]
  · intro y _ hyb
    refine Finset.sum_eq_zero fun _ _ ↦ by simp [hyb]
  · intro h; exact (h (Finset.mem_univ _)).elim

end ProjectorGates

/-! ### Read-Once Wire Reordering Commutation Theorem (`main.tex:618-625`) -/

section ReadOnceCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-factor operators acting on distinct tensor coordinates commute, even when the
underlying operators `A` and `B` do not commute (`main.tex:621`). -/
theorem commute_singleFactor_ne {n : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (A B : Matrix ι ι ℂ) :
    Commute (singleFactor n r₁ A) (singleFactor n r₂ B) := by
  rw [Commute, SemiconjBy]
  ext f g
  have hprod : ∀ (u v : Fin n) (X Y : Matrix ι ι ℂ), u ≠ v →
      (singleFactor n u X * singleFactor n v Y) f g =
        X (f u) (g u) * Y (f v) (g v) *
          ∏ s ∈ (Finset.univ.erase u).erase v, if f s = g s then (1 : ℂ) else 0 := by
    intro u v X Y huv
    simp only [Matrix.mul_apply, singleFactor_apply]
    let k0 : Fin n → ι := Function.update f u (g u)
    rw [Finset.sum_eq_single k0]
    · have hk0_u : k0 u = g u := Function.update_self u (g u) f
      have hk0_v : k0 v = f v := Function.update_of_ne huv.symm (g u) f
      have hpu : (∏ s ∈ Finset.univ.erase u, if f s = k0 s then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by
          have hsu : s ≠ u := (Finset.mem_erase.mp hs).1
          simp [k0, Function.update_of_ne hsu]
      have hpv : (∏ s ∈ Finset.univ.erase v, if k0 s = g s then (1 : ℂ) else 0) =
          ∏ s ∈ (Finset.univ.erase u).erase v, if f s = g s then (1 : ℂ) else 0 := by
        have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, hk0_u]
        simp only [↓reduceIte, one_mul]
        rw [Finset.erase_right_comm]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hsu : s ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [k0, Function.update_of_ne hsu]
      rw [hk0_u, hk0_v, hpu, hpv]
      ring
    · intro k _ hk
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hk
      by_cases hsu : s = u
      · subst hsu
        have hkv : k s ≠ g s := by simpa [k0, Function.update_self] using hs
        have hzero : (∏ t ∈ Finset.univ.erase v, if k t = g t then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ s⟩) (by simp [hkv])
        simp [hzero]
      · have hfs : f s ≠ k s := by
          intro heq; exact hs (by simp [k0, Function.update_of_ne hsu, heq])
        have hzero : (∏ t ∈ Finset.univ.erase u, if f t = k t then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsu, Finset.mem_univ s⟩) (by simp [hfs])
        simp [hzero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprod r₁ r₂ A B hne, hprod r₂ r₁ B A hne.symm, Finset.erase_right_comm]
  ring

/-- Joint unitary acting ONLY on copy `r` of register $A$ and ancilla block `i` of register $B$
(`main.tex:618-624`). -/
def copyRoundUnitary (M : Matrix ι ι ℂ) (n m k : ℕ) (r : Fin n) (i : Fin m) :
    Matrix ((Fin n → ι) × (Fin m → Fin k → Bool))
      ((Fin n → ι) × (Fin m → Fin k → Bool)) ℂ :=
  NormedSpace.exp
    ((-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ)) •
      (singleFactor n r M ⊗ₖ singleFactor m i (sumSingleFactor k pauliX)))

/-- Gates acting on distinct copies `r₁ ≠ r₂` of $\rho$ always commute, even when `M₁` and `M₂`
do not commute (`main.tex:621`). -/
theorem commute_copyRoundUnitary_of_ne_copy {n m k : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (i₁ i₂ : Fin m) (M₁ M₂ : Matrix ι ι ℂ) :
    Commute (copyRoundUnitary M₁ n m k r₁ i₁) (copyRoundUnitary M₂ n m k r₂ i₂) := by
  let _ : NormedAlgebra ℚ (Matrix ((Fin n → ι) × (Fin m → Fin k → Bool))
      ((Fin n → ι) × (Fin m → Fin k → Bool)) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hB : Commute (singleFactor m i₁ (sumSingleFactor k pauliX))
      (singleFactor m i₂ (sumSingleFactor k pauliX)) := by
    by_cases hi : i₁ = i₂
    · subst hi; exact Commute.refl _
    · exact commute_singleFactor_ne hi _ _
  have hA : Commute (singleFactor n r₁ M₁) (singleFactor n r₂ M₂) :=
    commute_singleFactor_ne hne M₁ M₂
  have hgen : Commute (singleFactor n r₁ M₁ ⊗ₖ singleFactor m i₁ (sumSingleFactor k pauliX))
      (singleFactor n r₂ M₂ ⊗ₖ singleFactor m i₂ (sumSingleFactor k pauliX)) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA.eq, hB.eq]
  have hsmul : Commute
      ((-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ)) •
        (singleFactor n r₁ M₁ ⊗ₖ singleFactor m i₁ (sumSingleFactor k pauliX)))
      ((-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ)) •
        (singleFactor n r₂ M₂ ⊗ₖ singleFactor m i₂ (sumSingleFactor k pauliX))) :=
    (hgen.smul_left _).smul_right _
  exact hsmul.exp

/-- **Read-once wire-reordering equivalence (`main.tex:618-625`)**: the round-major sequential
unitary of Algorithm 1 (iterating over rounds `i = 0, ..., m - 1` and copies `r = 0, ..., n - 1`)
is identically equal as a unitary operator to the copy-major read-once circuit (processing one copy
`r` of $\rho$ through all $m$ measurements `i = 0, ..., m - 1` before discarding copy `r`). -/
theorem roundMajor_eq_copyMajor_unitary {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n k : ℕ) :
    orderedProd ((List.finRange m).map fun i ↦
        orderedProd ((List.finRange n).map fun r ↦ copyRoundUnitary (M i) n m k r i)) =
      orderedProd ((List.finRange n).map fun r ↦
        orderedProd ((List.finRange m).map fun i ↦ copyRoundUnitary (M i) n m k r i)) :=
  orderedProd_rowMajor_eq_colMajor (fun i r ↦ copyRoundUnitary (M i) n m k r i)
    (fun i₁ i₂ _ _ hne ↦ commute_copyRoundUnitary_of_ne_copy hne i₁ i₂ (M i₁) (M i₂))

end ReadOnceCircuit

/-! ### $O(1)$-Ancilla Sequential Qubit-Reuse Equivalence (`main.tex:626`) -/

section ConstMemoryReuse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sequential 1-ancilla-qubit-at-a-time instrument (`main.tex:626`): prepares 1 ancilla qubit in
$|\psi_0\rangle$, interacts with register $A$ via `algoUnitary M n 1`, measures it (obtaining bit
`b s`), resets/reuses the same ancilla qubit, and repeats $k$ times. -/
def seqSingleAncillaInstrument (M : Matrix ι ι ℂ) (n : ℕ) :
    ∀ {k : ℕ}, (Fin k → Bool) → Matrix (Fin n → ι) (Fin n → ι) ℂ →
      Matrix (Fin n → ι) (Fin n → ι) ℂ
  | 0, _, σ => σ
  | k + 1, b, σ =>
    roundInstrument M n 1 (fun _ ↦ b (Fin.last k))
      (seqSingleAncillaInstrument M n (fun j : Fin k ↦ b j.castSucc) σ)

/-- Exact entrywise formula for `roundInstrument M n k b σ` in the eigenbasis of `M`. -/
private lemma eigenbasis_roundInstrument_apply {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (n k : ℕ) (b : Fin k → Bool) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (a a' : Fin n → ι) :
    let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
    (U_Aᴴ * roundInstrument M n k b σ * U_A) a a' =
      (U_Aᴴ * σ * U_A) a a' *
        ∏ s : Fin k,
          ((rotX (Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r)) *ᵥ
              psiZero.ofLp) (b s)) *
          (starRingEnd ℂ)
            ((rotX (Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a' r)) *ᵥ
              psiZero.ofLp) (b s)) := by
  intro U_A
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  let W : Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ :=
    (U_Aᴴ ⊗ₖ 1) * algoUnitary M n k * (U_A ⊗ₖ 1)
  let D : Matrix (Fin n → ι) (Fin n → ι) ℂ := U_Aᴴ * σ * U_A
  have hconj : U_Aᴴ * roundInstrument M n k b σ * U_A =
      (W * (D ⊗ₖ psiZeroPow k) * Wᴴ).submatrix (fun c ↦ (c, b)) (fun c ↦ (c, b)) := by
    have h1 : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
        (U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hUA_mul, one_mul, Matrix.one_kronecker_one]
    have hWh : Wᴴ = (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ * (U_A ⊗ₖ 1) := by
      simp [W, conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
    have hmid : D ⊗ₖ psiZeroPow k = (U_Aᴴ ⊗ₖ 1) * (σ ⊗ₖ psiZeroPow k) * (U_A ⊗ₖ 1) := by
      simp [D, ← Matrix.mul_kronecker_mul]
    have hbig : W * (D ⊗ₖ psiZeroPow k) * Wᴴ =
        (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ) *
          (U_A ⊗ₖ 1) := by
      rw [hWh, hmid]
      have hL : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
          ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) * (σ ⊗ₖ psiZeroPow k)) =
          σ ⊗ₖ psiZeroPow k := by rw [← Matrix.mul_assoc, h1, one_mul]
      have hR : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
          ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) * (algoUnitary M n k)ᴴ) =
          (algoUnitary M n k)ᴴ := by rw [← Matrix.mul_assoc, h1, one_mul]
      calc
        W * ((U_Aᴴ ⊗ₖ 1) * (σ ⊗ₖ psiZeroPow k) * (U_A ⊗ₖ 1)) *
            ((U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ * (U_A ⊗ₖ 1))
          = (U_Aᴴ ⊗ₖ 1) * algoUnitary M n k *
              ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (σ ⊗ₖ psiZeroPow k))) *
              ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ)) * (U_A ⊗ₖ 1) := by
            simp only [W, Matrix.mul_assoc]
        _ = (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ) *
              (U_A ⊗ₖ 1) := by rw [hL, hR]; simp only [Matrix.mul_assoc]
    rw [hbig]
    ext a₁ a₂
    simp only [roundInstrument_eq_submatrix, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
      · simp
      · intro y _ hyb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hzb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hzb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hW_apply : ∀ c c' b₁ b₂,
      W (c, b₁) (c', b₂) =
        if c = c' then
          tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (c r))) b₁ b₂
        else 0 :=
    fun c c' b₁ b₂ ↦ algoUnitary_eigen_block hM n k c c' b₁ b₂
  have hWh_apply : ∀ c c' b₁ b₂,
      Wᴴ (c, b₁) (c', b₂) =
        if c = c' then
          (tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (c r))))ᴴ
            b₁ b₂
        else 0 := fun c c' b₁ b₂ ↦ by
    rw [Matrix.conjTranspose_apply, hW_apply]
    by_cases hc : c = c'
    · subst hc; simp [Matrix.conjTranspose_apply]
    · simp [hc, Ne.symm hc]
  rw [hconj]
  set α : ℝ := Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r)
  set α' : ℝ := Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a' r)
  let R_a := tensorPow k (rotX α)
  let R_a' := tensorPow k (rotX α')
  have hcell : ((W * (D ⊗ₖ psiZeroPow k) * Wᴴ).submatrix
      (fun c ↦ (c, b)) (fun c ↦ (c, b))) a a' =
      D a a' * (R_a * psiZeroPow k * R_a'ᴴ) b b := by
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [hW_apply, hWh_apply, ↓reduceIte]
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only [R_a, R_a', α, α']
        ring
      · intro c _ hca
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [hW_apply, ite_eq_right_iff.mpr (fun h ↦ (hca h.symm).elim)]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hca'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hWh_apply, ite_eq_right_iff.mpr (fun h ↦ (hca' h).elim)]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcell]
  congr 1
  have hfac : R_a * psiZeroPow k * R_a'ᴴ =
      tensorPow k (rotX α * Cslib.Quantum.pureState psiZero * (rotX α')ᴴ) := by
    simp only [R_a, R_a', psiZeroPow_eq_tensorPow, tensorPow_conjTranspose, tensorPow_mul]
  rw [hfac, tensorPow_apply]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_bool, map_add, map_mul, Complex.star_def]
  ring

/-- **$O(1)$-ancilla sequential qubit-reuse equivalence (`main.tex:626`)**: executing one round of
Algorithm 1 using a single ancilla qubit measured and reset $k$ times sequentially yields the
EXACT SAME unnormalized post-measurement state (and hence the exact same reduced channel and
joint measurement PMF) as using $k$ ancilla qubits in parallel. -/
theorem seqSingleAncillaInstrument_eq_roundInstrument {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (n k : ℕ) (b : Fin k → Bool) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    seqSingleAncillaInstrument M n b σ = roundInstrument M n k b σ := by
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  have hUAh_mul : U_Aᴴ * U_A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUA
  suffices hconj : U_Aᴴ * seqSingleAncillaInstrument M n b σ * U_A =
      U_Aᴴ * roundInstrument M n k b σ * U_A by
    have hunconj : ∀ X : Matrix (Fin n → ι) (Fin n → ι) ℂ,
        U_A * (U_Aᴴ * X * U_A) * U_Aᴴ = X := fun X ↦ by
      calc
        U_A * (U_Aᴴ * X * U_A) * U_Aᴴ
          = (U_A * U_Aᴴ) * X * (U_A * U_Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hUA_mul, one_mul, mul_one]
    rw [← hunconj (seqSingleAncillaInstrument M n b σ), hconj,
      hunconj (roundInstrument M n k b σ)]
  induction k with
  | zero =>
    ext a a'
    rw [seqSingleAncillaInstrument, eigenbasis_roundInstrument_apply hM n 0 b σ a a']
    simp [U_A]
  | succ k ih =>
    ext a a'
    rw [seqSingleAncillaInstrument, eigenbasis_roundInstrument_apply hM n 1,
      ih (fun j ↦ b j.castSucc), eigenbasis_roundInstrument_apply hM n k,
      eigenbasis_roundInstrument_apply hM n (k + 1)]
    rw [Fin.prod_univ_one]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    ring

end ConstMemoryReuse

/-! ### $O(\log n)$-Ancilla Binary-Weighted Rotations and Robustness (`main.tex:608,628-630`) -/

section BinaryRotationsAndNoise

/-- Binary-weighted controlled-rotation factorization (`main.tex:628-630`): given an integer count
$c < 2^L$ stored in an $L$-qubit binary register ($L = \lfloor \log_2 n \rfloor + 1$), applying
$L$ controlled rotations $R_X(2^b \alpha)$ controlled by the $b$-th bit of $c$ implements
$R_X(c \cdot \alpha)$ identically. -/
theorem prod_rotX_binary_digits (α : ℝ) :
    ∀ (L c : ℕ), c < 2 ^ L →
      orderedProd ((List.finRange L).map fun b ↦
          rotX (if Nat.testBit c b.1 then ((2 ^ b.1 : ℕ) : ℝ) * α else 0)) =
        rotX ((c : ℝ) * α) := by
  intro L
  induction L generalizing α with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    rw [List.finRange_zero, List.map_nil, orderedProd_nil, Nat.cast_zero, zero_mul,
      rotX_eq_cos_sub_I_sin]
    simp
  | succ L ih =>
    intro c hc
    have hdiv : c / 2 < 2 ^ L := by omega
    have hfin : List.finRange (L + 1) =
        (0 : Fin (L + 1)) :: (List.finRange L).map Fin.succ := List.finRange_succ
    rw [hfin, List.map_cons, orderedProd_cons, List.map_map]
    have htail : orderedProd ((List.finRange L).map fun b : Fin L ↦
          rotX (if Nat.testBit c (b.1 + 1) then ((2 ^ (b.1 + 1) : ℕ) : ℝ) * α else 0)) =
        rotX (((c / 2 : ℕ) : ℝ) * (2 * α)) := by
      have hcongr : ((List.finRange L).map fun b : Fin L ↦
            rotX (if Nat.testBit c (b.1 + 1) then ((2 ^ (b.1 + 1) : ℕ) : ℝ) * α else 0)) =
          ((List.finRange L).map fun b : Fin L ↦
            rotX (if Nat.testBit (c / 2) b.1 then ((2 ^ b.1 : ℕ) : ℝ) * (2 * α) else 0)) := by
        refine List.map_congr_left fun b _ ↦ ?_
        have htb : Nat.testBit (c / 2) b.1 = Nat.testBit c (b.1 + 1) := by
          rw [show c / 2 = c >>> 1 from by rw [Nat.shiftRight_eq_div_pow, pow_one],
            Nat.testBit_shiftRight, add_comm]
        rw [htb]
        by_cases ht : Nat.testBit c (b.1 + 1)
        · simp only [ht, ↓reduceIte, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
          congr 1; ring
        · simp [ht]
      rw [hcongr]
      exact ih (2 * α) (c / 2) hdiv
    have hcomp : ((List.finRange L).map ((fun b : Fin (L + 1) ↦
          rotX (if Nat.testBit c b.1 then ((2 ^ b.1 : ℕ) : ℝ) * α else 0)) ∘ Fin.succ)) =
        ((List.finRange L).map fun b : Fin L ↦
          rotX (if Nat.testBit c (b.1 + 1) then ((2 ^ (b.1 + 1) : ℕ) : ℝ) * α else 0)) := rfl
    rw [hcomp, htail, ← rotX_add]
    congr 1
    have hbit0 : Nat.testBit c 0 = decide (c % 2 = 1) := Nat.testBit_zero c
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : c = 2 * (c / 2))
      simp [hbit0, h0, hc_eq]
      ring
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : c = 2 * (c / 2) + 1)
      simp [hbit0, h1, hc_eq]
      ring

/-- Bit-width `⌊log₂ n⌋ + 1` of a binary counter storing sums in `0, ..., n` (`main.tex:628`). -/
def binaryCounterBits (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem lt_two_pow_binaryCounterBits (n : ℕ) : n < 2 ^ binaryCounterBits n :=
  Nat.lt_pow_succ_log_self one_lt_two n

/-- Hamming distance (number of bit flips) between two $k$-bit measurement strings
(`main.tex:608`). -/
def hammingDist {k : ℕ} (b b' : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun s : Fin k ↦ b s ≠ b' s)).card

theorem abs_fracOnes_sub_le_hammingDist {k : ℕ} (b b' : Fin k → Bool) :
    |fracOnes b' - fracOnes b| ≤ (hammingDist b b' : ℝ) / (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [fracOnes_eq_sum_div]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [fracOnes_eq_sum_div, fracOnes_eq_sum_div, ← sub_div, abs_div, abs_of_pos hk_pos]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s : Fin k, ((if b' s then (1 : ℝ) else 0) - if b s then (1 : ℝ) else 0)|
        ≤ ∑ s : Fin k, |(if b' s then (1 : ℝ) else 0) - if b s then (1 : ℝ) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin k, if b s ≠ b' s then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          cases h1 : b s <;> cases h2 : b' s <;> simp
      _ = (hammingDist b b' : ℝ) := by
          rw [hammingDist, Finset.sum_boole]

/-- **Qubit measurement-noise robustness (`main.tex:608`)**: flipping `hammingDist b b'` classical
measurement bits perturbs the Algorithm 1 shadow estimator by at most
`3 * (hammingDist b b' : ℝ) / k` (linearly proportional to the fraction of bit flips). -/
theorem algorithm1Estimate_robust_noise {k : ℕ} {b b' : Fin k → Bool}
    (hb : fracOnes b ∈ Set.Icc (1 / 8 : ℝ) (7 / 8))
    (hb' : fracOnes b' ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) :
    |algorithm1Estimate b' - algorithm1Estimate b| ≤ 3 * ((hammingDist b b' : ℝ) / (k : ℝ)) := by
  rw [algorithm1Estimate_eq_arcsin, algorithm1Estimate_eq_arcsin]
  exact (abs_shadowEstimator_sub_le hb' hb).trans
    (mul_le_mul_of_nonneg_left (abs_fracOnes_sub_le_hammingDist b b') (by norm_num))

end BinaryRotationsAndNoise

/-! ### Exact Gate & Ancilla Complexity Formulas and Theorem 1.1 (`main.tex:193-202,616-631`) -/

section MainTheorem1_1

/-- Gate complexity of Algorithm 1 for projectors of circuit sizes `S_i` (`main.tex:616`):
$m k n + 2 n \sum_{i=1}^m S_i$ (compute + uncompute each $P_{i,j}$ plus $nk$ controlled rotations
per round). -/
def standardGateCount {m : ℕ} (n k : ℕ) (S : Fin m → ℕ) : ℕ :=
  m * k * n + 2 * n * ∑ i : Fin m, S i

/-- Ancilla qubit count for the read-once circuit (`main.tex:624`): $m k$ ancilla qubits plus $1$
reusable scratch qubit. -/
def readOnceAncillaCount (m k : ℕ) : ℕ := m * k + 1

/-- Ancilla qubit count for the $O(1)$-memory sequential implementation (`main.tex:626`):
$1$ reusable rotation ancilla plus $1$ reusable scratch qubit. -/
def constMemAncillaCount : ℕ := 2

/-- Gate complexity of the $O(1)$-memory sequential implementation (`main.tex:626`):
each $P_{i,j}$ is computed and uncomputed $k$ times. -/
def constMemGateCount {m : ℕ} (n k : ℕ) (S : Fin m → ℕ) : ℕ :=
  m * k * n + 2 * n * k * ∑ i : Fin m, S i

/-- Ancilla qubit count for the $O(\log n)$-memory binary-adder implementation (`main.tex:628-630`):
$\lfloor \log_2 n \rfloor + 1$ counter qubits plus $2$ reusable single-qubit ancillas. -/
def logMemAncillaCount (n : ℕ) : ℕ := binaryCounterBits n + 2

/-- Gate overhead of the $O(\log n)$-memory binary-adder implementation (`main.tex:630`):
$\Theta(m (n + k) \log n)$ addition and binary-controlled rotation gates. -/
def logMemGateOverhead (m n k : ℕ) : ℕ := m * (n + k) * binaryCounterBits n

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1.1 (`main_thm`, `main.tex:193-202`)**: Algorithm 1 solves dimension-independent
shadow tomography on $m$ POVM elements `M_0, ..., M_{m-1}` using
$n = O(\frac{\sqrt{m}}{\epsilon^2} \log \frac{m}{\delta})$ copies of $\rho$ (simultaneous
guarantee via `cor_main`), with:
1. Simultaneous additive accuracy $\le \epsilon$ with probability $\ge 1 - \delta$;
2. Exact read-once wire-reordering equivalence using `readOnceAncillaCount m k = m * k + 1`
   ancilla qubits (`main.tex:618-625`);
3. Exact $O(1)$-ancilla sequential qubit-reuse equivalence using `constMemAncillaCount = 2`
   ancilla qubits (`main.tex:626`);
4. Exact $O(\log n)$-ancilla binary-weighted controlled-rotation equivalence using
   `logMemAncillaCount n = ⌊log₂ n⌋ + 3` ancilla qubits (`main.tex:628-630`);
5. Linear robustness to classical measurement bit-flip noise (`main.tex:608`). -/
theorem main_thm {m : ℕ} (hm : 0 < m) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {n : ℕ} (hn : 4000 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤ (n : ℝ)) :
    let k := Nat.ceil (360 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
    (((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
        {b | ∃ i : Fin m, ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal ≤ δ) ∧
    (orderedProd ((List.finRange m).map fun i ↦
        orderedProd ((List.finRange n).map fun r ↦ copyRoundUnitary (M i) n m k r i)) =
      orderedProd ((List.finRange n).map fun r ↦
        orderedProd ((List.finRange m).map fun i ↦ copyRoundUnitary (M i) n m k r i))) ∧
    (∀ (i : Fin m) (b : Fin k → Bool) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ),
      seqSingleAncillaInstrument (M i) n b σ = roundInstrument (M i) n k b σ) ∧
    (∀ (c : ℕ), c ≤ n →
      orderedProd ((List.finRange (binaryCounterBits n)).map fun b ↦
          rotX (if Nat.testBit c b.1 then ((2 ^ b.1 : ℕ) : ℝ) * (Real.pi / (3 * (n : ℝ))) else 0)) =
        rotX ((c : ℝ) * (Real.pi / (3 * (n : ℝ))))) ∧
    (∀ (b b' : Fin k → Bool),
      fracOnes b ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      fracOnes b' ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      |algorithm1Estimate b' - algorithm1Estimate b| ≤ 3 * ((hammingDist b b' : ℝ) / (k : ℝ))) := by
  intro k
  refine ⟨cor_main hm ρ hρ M hM hε0 hε1 hδ0 hδ1 hn,
    roundMajor_eq_copyMajor_unitary M n k,
    fun i b σ ↦ seqSingleAncillaInstrument_eq_roundInstrument (hM i).isHermitian n k b σ,
    fun c hc ↦ prod_rotX_binary_digits (Real.pi / (3 * (n : ℝ))) (binaryCounterBits n) c
      (lt_of_le_of_lt hc (lt_two_pow_binaryCounterBits n)),
    fun b b' hb hb' ↦ algorithm1Estimate_robust_noise hb hb'⟩

end MainTheorem1_1

end Papers.arxiv_2411_01420

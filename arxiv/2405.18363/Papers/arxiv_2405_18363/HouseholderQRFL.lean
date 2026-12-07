module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.HouseholderVecFL
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Floating-Point Householder QR Factorization (Higham Theorem 19.4 & Lemma 19.3)

Concrete IEEE-style floating-point implementation and backward/forward error analysis of
Householder QR factorization and orthogonal transformations (`flHouseholderQR`,
`flHouseholderApplyQT`, `flHouseholderApplyQ`), following Higham (*Accuracy and Stability of
Numerical Algorithms*, 2nd ed., Chapter 19, Theorem 19.4 and Lemma 19.3).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

section HouseholderQR

private def liftUnitary {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftUnitary_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    liftUnitary U 0 0 = 1 := rfl
@[simp] private lemma liftUnitary_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    liftUnitary U 0 j.succ = 0 := rfl
@[simp] private lemma liftUnitary_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    liftUnitary U i.succ 0 = 0 := rfl
@[simp] private lemma liftUnitary_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    liftUnitary U i.succ j.succ = U i j := rfl

private lemma liftUnitary_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftUnitary U)ᵀ = liftUnitary Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftUnitary_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftUnitary U * liftUnitary V = liftUnitary (U * V) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private lemma liftUnitary_one {m : ℕ} : liftUnitary (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp
    | succ j' => simp [(Fin.succ_ne_zero j').symm]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero i']
    | succ j' => simp [Matrix.one_apply]

private lemma liftUnitary_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    liftUnitary U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    liftUnitary_transpose, liftUnitary_mul]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    liftUnitary_one] using congrArg liftUnitary hU

private lemma liftUnitary_mulVec_cons {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (a : ℝ)
    (v : Fin m → ℝ) :
    liftUnitary U *ᵥ Fin.cons a v = Fin.cons a (U *ᵥ v) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ i' => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma norm_unitary_mulVec {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hQc : Q.IsUnitaryCols := Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ
  have h := hQc.norm_mul_toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) (WithLp.toLp 2 v)
  simpa [Matrix.toEuclideanLin] using h

private lemma norm_unitary_transpose_mulVec {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (Qᵀ *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hQt : Qᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff] at hQ
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  exact norm_unitary_mulVec hQt v

private lemma norm_toLp_cons_zero {m : ℕ} (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (Fin.cons 0 v) : EuclideanSpace ℝ (Fin (m + 1)))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hsq : ‖(WithLp.toLp 2 (Fin.cons 0 v) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    rw [norm_toLp_sq_fin, norm_toLp_sq_fin, Fin.sum_univ_succ]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons 0 v) : EuclideanSpace ℝ (Fin (m + 1))),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)), hsq]

private lemma norm_toLp_tail_le {m : ℕ} (v : Fin (m + 1) → ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin m ↦ v i.succ) : EuclideanSpace ℝ (Fin m))‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun i : Fin m ↦ v i.succ) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
    rw [norm_toLp_sq_fin, norm_toLp_sq_fin, Fin.sum_univ_succ]
    linarith [sq_nonneg (v 0)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ v i.succ) : EuclideanSpace ℝ (Fin m)),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1))), hsq]

/-- Rounding-error schedule for `flHouseholderQR` on an `m × n` matrix. -/
inductive HouseholderQRRound : ℕ → ℕ → Type
  | zeroCols {m : ℕ} : HouseholderQRRound m 0
  | zeroRows {n : ℕ} : HouseholderQRRound 0 (n + 1)
  | succ {m n : ℕ} (vec : HouseholderVecRound m)
      (applyCols : Fin n → HouseholderApplyRound (m + 1))
      (rest : HouseholderQRRound m n) : HouseholderQRRound (m + 1) (n + 1)

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `HouseholderQRRound`. -/
@[expose] def HouseholderQRRound.BoundedBy : {m n : ℕ} → HouseholderQRRound m n → ℝ → Prop
  | _, 0, .zeroCols, _ => True
  | 0, _ + 1, .zeroRows, _ => True
  | _ + 1, _ + 1, .succ vec applyCols rest, u =>
      vec.BoundedBy u ∧ (∀ j, (applyCols j).BoundedBy u) ∧ rest.BoundedBy u

/-- Rounding-error schedule for applying `n` Householder reflections on `Fin m` via
`flHouseholderApplyQT` or `flHouseholderApplyQ`. -/
inductive HouseholderApplyQRound : ℕ → ℕ → Type
  | zeroCols {m : ℕ} : HouseholderApplyQRound m 0
  | zeroRows {n : ℕ} : HouseholderApplyQRound 0 (n + 1)
  | succ {m n : ℕ} (step : HouseholderApplyRound (m + 1))
      (rest : HouseholderApplyQRound m n) : HouseholderApplyQRound (m + 1) (n + 1)

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `HouseholderApplyQRound`. -/
@[expose] def HouseholderApplyQRound.BoundedBy : {m n : ℕ} → HouseholderApplyQRound m n → ℝ → Prop
  | _, 0, .zeroCols, _ => True
  | 0, _ + 1, .zeroRows, _ => True
  | _ + 1, _ + 1, .succ step rest, u => step.BoundedBy u ∧ rest.BoundedBy u

/-- Sequence of computed Householder vectors and scalars `(v_hat, β_hat)` returned by
`flHouseholderQR`. -/
inductive HouseholderFactors : ℕ → ℕ → Type
  | zeroCols {m : ℕ} : HouseholderFactors m 0
  | zeroRows {n : ℕ} : HouseholderFactors 0 (n + 1)
  | succ {m n : ℕ} (v_hat : Fin (m + 1) → ℝ) (β_hat : ℝ)
      (rest : HouseholderFactors m n) : HouseholderFactors (m + 1) (n + 1)

/-- Exact orthogonal matrix `Q = U₀ * liftUnitary U₁ * ... ∈ O(m)` associated to the computed
Householder vectors in `HouseholderFactors m n`. -/
noncomputable def HouseholderFactors.toOrthogonalMatrix :
    {m n : ℕ} → HouseholderFactors m n → Matrix (Fin m) (Fin m) ℝ
  | _, 0, .zeroCols => 1
  | 0, _ + 1, .zeroRows => 1
  | _ + 1, _ + 1, .succ v_hat _ rest =>
      Matrix.householder (WithLp.toLp 2 v_hat) * liftUnitary rest.toOrthogonalMatrix

lemma HouseholderFactors.toOrthogonalMatrix_mem_unitaryGroup :
    {m n : ℕ} → (F : HouseholderFactors m n) →
      F.toOrthogonalMatrix ∈ Matrix.unitaryGroup (Fin m) ℝ
  | _, 0, .zeroCols => Submonoid.one_mem _
  | 0, _ + 1, .zeroRows => Submonoid.one_mem _
  | _ + 1, _ + 1, .succ _v_hat _ rest =>
      Submonoid.mul_mem _ (Matrix.householder_mem_unitaryGroup _)
        (liftUnitary_mem_unitaryGroup rest.toOrthogonalMatrix_mem_unitaryGroup)

/-- Validity invariant on `HouseholderFactors` ensured by `flHouseholderQR` under unit roundoff
`u`: each `β_hat` satisfies `v_hat = 0 → β_hat = 0` and
`|β_hat - 2 / ‖v_hat‖²| ≤ 2 γ_{m+2}(u) (2 / ‖v_hat‖²)`. -/
def HouseholderFactors.Valid (u : ℝ) : {m n : ℕ} → HouseholderFactors m n → Prop
  | _, 0, .zeroCols => True
  | 0, _ + 1, .zeroRows => True
  | m + 1, _ + 1, .succ v_hat β_hat rest =>
      (v_hat = 0 → β_hat = 0) ∧
      (v_hat ≠ 0 →
        |β_hat - 2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2| ≤
          2 * FloatingPoint.triGammaConst (m + 2) u *
            (2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) ∧
      rest.Valid u

/-- Concrete floating-point Householder QR factorization of `A : Matrix (Fin m) (Fin n) ℝ`,
returning `(factors, R_hat)`. -/
@[expose] noncomputable def flHouseholderQR :
    {m n : ℕ} → Matrix (Fin m) (Fin n) ℝ → HouseholderQRRound m n →
      HouseholderFactors m n × Matrix (Fin m) (Fin n) ℝ
  | _, 0, A, .zeroCols => (.zeroCols, A)
  | 0, _ + 1, A, .zeroRows => (.zeroRows, A)
  | m + 1, n + 1, A, .succ vec applyCols rest =>
      let res := flHouseholderVec (fun i ↦ A i 0) vec
      let v_hat := res.1
      let β_hat := res.2.1
      let τ := res.2.2
      let M_tail : Matrix (Fin (m + 1)) (Fin n) ℝ :=
        Matrix.of fun i j ↦
          flHouseholderApplyVec v_hat β_hat (fun k ↦ A k j.succ) (applyCols j) i
      let B₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ M_tail i.succ j
      let qr₁ := flHouseholderQR B₁ rest
      let R_hat : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j ↦
          Fin.cases (Fin.cases τ (fun j' ↦ M_tail 0 j') j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ qr₁.2 i' j') j) i
      (.succ v_hat β_hat qr₁.1, R_hat)

/-- Concrete floating-point application of `Qᵀ` to `b : Fin m → ℝ` using computed Householder
factors in forward order `0, ..., n - 1`. -/
@[expose] noncomputable def flHouseholderApplyQT :
    {m n : ℕ} → HouseholderFactors m n → (Fin m → ℝ) → HouseholderApplyQRound m n → Fin m → ℝ
  | _, 0, .zeroCols, b, .zeroCols => b
  | 0, _ + 1, .zeroRows, b, .zeroRows => b
  | _ + 1, _ + 1, .succ v_hat β_hat rest, b, .succ step applyRest =>
      let b₁ := flHouseholderApplyVec v_hat β_hat b step
      Fin.cons (b₁ 0) (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest)

/-- Concrete floating-point application of `Q` to `y : Fin m → ℝ` using computed Householder
factors in reverse order `n - 1, ..., 0`. -/
@[expose] noncomputable def flHouseholderApplyQ :
    {m n : ℕ} → HouseholderFactors m n → (Fin m → ℝ) → HouseholderApplyQRound m n → Fin m → ℝ
  | _, 0, .zeroCols, y, .zeroCols => y
  | 0, _ + 1, .zeroRows, y, .zeroRows => y
  | _ + 1, _ + 1, .succ v_hat β_hat rest, y, .succ step applyRest =>
      let y_mid := Fin.cons (y 0) (flHouseholderApplyQ rest (fun i ↦ y i.succ) applyRest)
      flHouseholderApplyVec v_hat β_hat y_mid step

private lemma flHouseholderQR_core :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : HouseholderQRRound m n) {u : ℝ},
      0 ≤ u → ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 → ρ.BoundedBy u →
      let res := flHouseholderQR A ρ
      res.1.Valid u ∧ res.2.IsUpperTrapezoidal ∧
        ∀ j : Fin n,
          ‖(WithLp.toLp 2 (fun i ↦ (res.1.toOrthogonalMatrix * res.2 - A) i j) :
            EuclideanSpace ℝ (Fin m))‖ ≤
            ((1 + 150 * (m : ℝ) * u) ^ n - 1) *
              ‖(WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin m))‖
  | _, 0, A, .zeroCols, _, _, _, _ => by
      refine ⟨trivial, ?_, fun j ↦ Fin.elim0 j⟩
      rw [Matrix.isUpperTrapezoidal_iff]
      intro _ j; exact Fin.elim0 j
  | 0, _ + 1, A, .zeroRows, _, _, _, _ => by
      refine ⟨trivial, ?_, fun j ↦ ?_⟩
      · rw [Matrix.isUpperTrapezoidal_iff]
        intro i; exact Fin.elim0 i
      · have h0 : ∀ v : Fin 0 → ℝ,
            ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 0))‖ = 0 := fun v ↦ by
          rw [show (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 0)) = 0 from Subsingleton.elim _ _,
            norm_zero]
        rw [h0, h0, mul_zero]
  | m + 1, n + 1, A, .succ vec applyCols rest, u, hu, hlt, hρ => by
      rcases hρ with ⟨hvec, happly, hrest⟩
      have hlt_sub : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 := by
        have : ((m + 4 : ℕ) : ℝ) ≤ ((m + 1 + 4 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      set vecRes := flHouseholderVec (fun i ↦ A i 0) vec
      set v_hat := vecRes.1
      set β_hat := vecRes.2.1
      set τ := vecRes.2.2
      set U₀ := Matrix.householder (WithLp.toLp 2 v_hat)
      have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ :=
        Matrix.householder_mem_unitaryGroup _
      have hU₀_symm : U₀ᵀ = U₀ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.conjTranspose_householder (WithLp.toLp 2 v_hat)
      have hU₀_sq : U₀ * U₀ = 1 := Matrix.householder_mul_self _
      obtain ⟨hv0, hβ, hcol0⟩ := flHouseholderVec_props (fun i ↦ A i 0) vec hu hlt_sub hvec
      set M_tail : Matrix (Fin (m + 1)) (Fin n) ℝ :=
        Matrix.of fun i j ↦
          flHouseholderApplyVec v_hat β_hat (fun k ↦ A k j.succ) (applyCols j) i
      set B₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ M_tail i.succ j
      obtain ⟨hval1, htrap1, hrec⟩ := flHouseholderQR_core B₁ rest hu hlt_sub hrest
      set qr₁ := flHouseholderQR B₁ rest
      set Q₁ := qr₁.1.toOrthogonalMatrix
      set R₁_hat := qr₁.2
      set R_hat : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j ↦
          Fin.cases (Fin.cases τ (fun j' ↦ M_tail 0 j') j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ R₁_hat i' j') j) i
      have hvalid : (HouseholderFactors.succ v_hat β_hat qr₁.1).Valid u :=
        ⟨hv0, hβ, hval1⟩
      have htrap : R_hat.IsUpperTrapezoidal := by
        rw [Matrix.isUpperTrapezoidal_iff]
        intro i j hij
        cases i using Fin.cases with
        | zero => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [R_hat]
          | succ j' =>
            simp only [R_hat, Matrix.of_apply, Fin.cases_succ]
            exact (Matrix.isUpperTrapezoidal_iff.mp htrap1) i' j' (Nat.succ_lt_succ_iff.mp hij)
      refine ⟨hvalid, htrap, fun j ↦ ?_⟩
      set ε_step : ℝ := 150 * ((m + 1 : ℕ) : ℝ) * u
      have hε_nn : 0 ≤ ε_step := by positivity
      set M_hat : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j ↦
          Fin.cases (τ • (Pi.single 0 1 : Fin (m + 1) → ℝ)) (fun j' ↦ fun k ↦ M_tail k j') j i
      have hF0_col0 : ‖(WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i 0) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
          ε_step * ‖(WithLp.toLp 2 (fun i ↦ A i 0) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        have hvec_eq : (fun i ↦ (M_hat - U₀ * A) i 0) =
            -(U₀ *ᵥ (fun i ↦ A i 0) - τ • Pi.single 0 1) := by
          ext i
          simp only [Matrix.sub_apply, M_hat, Matrix.of_apply, Fin.cases_zero, Pi.neg_apply,
            Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
          ring
        rw [show (WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i 0) :
            EuclideanSpace ℝ (Fin (m + 1))) =
            -(WithLp.toLp 2 (U₀ *ᵥ (fun i ↦ A i 0) - τ • Pi.single 0 1)) from
            WithLp.ofLp_injective 2 hvec_eq, norm_neg]
        exact hcol0
      have hF0_succ : ∀ j' : Fin n,
          ‖(WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i j'.succ) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            ε_step * ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        intro j'
        have hvec_eq : (fun i ↦ (M_hat - U₀ * A) i j'.succ) =
            flHouseholderApplyVec v_hat β_hat (fun k ↦ A k j'.succ) (applyCols j') -
              U₀ *ᵥ (fun k ↦ A k j'.succ) := by
          ext i
          simp only [Matrix.sub_apply, M_hat, Matrix.of_apply, Fin.cases_succ, M_tail,
            Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [show (WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i j'.succ) :
            EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (flHouseholderApplyVec v_hat β_hat (fun k ↦ A k j'.succ) (applyCols j') -
              U₀ *ᵥ (fun k ↦ A k j'.succ)) from WithLp.ofLp_injective 2 hvec_eq]
        exact norm_flHouseholderApplyVec_sub_householder_le v_hat β_hat
          (fun k ↦ A k j'.succ) (applyCols j') hu hlt_sub (happly j') hv0 hβ
      set Q := (HouseholderFactors.succ v_hat β_hat qr₁.1).toOrthogonalMatrix
      have hQ_eq : Q = U₀ * liftUnitary Q₁ := rfl
      have hQR_split : ∀ k : Fin (n + 1),
          (fun i ↦ (Q * R_hat - A) i k) =
            U₀ *ᵥ ((fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i k) +
              (fun i ↦ (M_hat - U₀ * A) i k)) := by
        intro k
        ext i
        have h1 : Q * R_hat - A = U₀ * (liftUnitary Q₁ * R_hat - M_hat + (M_hat - U₀ * A)) := by
          calc Q * R_hat - A
              = U₀ * liftUnitary Q₁ * R_hat - (U₀ * U₀) * A := by
                rw [← hQ_eq, hU₀_sq, Matrix.one_mul]
            _ = U₀ * (liftUnitary Q₁ * R_hat - M_hat + (M_hat - U₀ * A)) := by
                simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]; abel
        rw [h1]
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply,
          Matrix.sub_apply]
      have hcol_bound : ∀ k : Fin (n + 1),
          ‖(WithLp.toLp 2 (fun i ↦ (Q * R_hat - A) i k) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            ‖(WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i k) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ +
            ‖(WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i k) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        intro k
        rw [show (WithLp.toLp 2 (fun i ↦ (Q * R_hat - A) i k) : EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (U₀ *ᵥ ((fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i k) +
              (fun i ↦ (M_hat - U₀ * A) i k))) from WithLp.ofLp_injective 2 (hQR_split k),
          norm_unitary_mulVec hU₀_mem]
        exact norm_add_le
          (WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i k))
          (WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i k))
      cases j using Fin.cases with
      | zero =>
        have hzero : (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i 0) = 0 := by
          ext i
          have hR0 : (fun r ↦ R_hat r 0) = τ • Pi.single 0 1 := by
            ext r; cases r using Fin.cases <;> simp [R_hat]
          have hl : (liftUnitary Q₁ * R_hat) i 0 =
              (liftUnitary Q₁ *ᵥ (τ • Pi.single 0 1)) i := by
            simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [congrFun hR0 r]
          have hcons : (τ • (Pi.single 0 1 : Fin (m + 1) → ℝ)) = Fin.cons τ 0 := by
            ext r; cases r using Fin.cases <;> simp
          rw [Matrix.sub_apply, hl, hcons, liftUnitary_mulVec_cons]
          simp [M_hat, hcons]
        have hn0 : ‖(WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i 0) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ = 0 := by
          rw [show (WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i 0) :
              EuclideanSpace ℝ (Fin (m + 1))) = 0 from WithLp.ofLp_injective 2 hzero, norm_zero]
        have hstep_le : ε_step ≤ (1 + ε_step) ^ (n + 1) - 1 := by
          have h1 : 1 + ((n + 1 : ℕ) : ℝ) * ε_step ≤ (1 + ε_step) ^ (n + 1) :=
            one_add_mul_le_pow (by linarith) (n + 1)
          have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        exact (hcol_bound 0).trans (by
          rw [hn0, zero_add]
          exact hF0_col0.trans (mul_le_mul_of_nonneg_right hstep_le (norm_nonneg _)))
      | succ j' =>
        have hcol_R_split : (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i j'.succ) =
            Fin.cons 0 (fun i' ↦ (Q₁ * R₁_hat - B₁) i' j') := by
          ext i
          have hRcol :
              (fun r ↦ R_hat r j'.succ) = Fin.cons (M_tail 0 j') (fun r' ↦ R₁_hat r' j') := by
            ext r; cases r using Fin.cases <;> simp [R_hat]
          have hl : (liftUnitary Q₁ * R_hat) i j'.succ =
              (liftUnitary Q₁ *ᵥ Fin.cons (M_tail 0 j') (fun r' ↦ R₁_hat r' j')) i := by
            simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [congrFun hRcol r]
          rw [Matrix.sub_apply, hl, liftUnitary_mulVec_cons]
          cases i using Fin.cases with
          | zero => simp [M_hat]
          | succ i' =>
            simp only [Fin.cons_succ, M_hat, Matrix.of_apply, Fin.cases_succ, Matrix.sub_apply,
              Matrix.mulVec, dotProduct, Matrix.mul_apply, B₁]
        have hnorm_lift :
            ‖(WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i j'.succ) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
              ((1 + ε_step) ^ n - 1) *
                ‖(WithLp.toLp 2 (fun i' ↦ B₁ i' j') : EuclideanSpace ℝ (Fin m))‖ := by
          rw [show (WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i j'.succ) :
              EuclideanSpace ℝ (Fin (m + 1))) =
              WithLp.toLp 2 (Fin.cons 0 (fun i' ↦ (Q₁ * R₁_hat - B₁) i' j')) from
              WithLp.ofLp_injective 2 hcol_R_split, norm_toLp_cons_zero]
          refine (hrec j').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hε_le : 150 * (m : ℝ) * u ≤ ε_step := by
            dsimp only [ε_step]; gcongr
          gcongr
        have hB₁_le_M : ‖(WithLp.toLp 2 (fun i' ↦ B₁ i' j') : EuclideanSpace ℝ (Fin m))‖ ≤
            ‖(WithLp.toLp 2 (fun i ↦ M_hat i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
          have htail : (fun i' : Fin m ↦ B₁ i' j') = fun i' : Fin m ↦ M_hat i'.succ j'.succ := rfl
          rw [htail]
          exact norm_toLp_tail_le (fun i ↦ M_hat i j'.succ)
        have hM_le_A : ‖(WithLp.toLp 2 (fun i ↦ M_hat i j'.succ) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            (1 + ε_step) *
              ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
          have hsplit :
              (WithLp.toLp 2 (fun i ↦ M_hat i j'.succ) : EuclideanSpace ℝ (Fin (m + 1))) =
                WithLp.toLp 2 (fun i ↦ (U₀ * A) i j'.succ) +
                  WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i j'.succ) := by
            ext i; simp
          have hU_norm : ‖(WithLp.toLp 2 (fun i ↦ (U₀ * A) i j'.succ) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ =
              ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
            have hmv : (fun i ↦ (U₀ * A) i j'.succ) = U₀ *ᵥ (fun i ↦ A i j'.succ) := by
              ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
            rw [show (WithLp.toLp 2 (fun i ↦ (U₀ * A) i j'.succ) :
                EuclideanSpace ℝ (Fin (m + 1))) =
                WithLp.toLp 2 (U₀ *ᵥ (fun i ↦ A i j'.succ)) from WithLp.ofLp_injective 2 hmv]
            exact norm_unitary_mulVec hU₀_mem _
          calc ‖(WithLp.toLp 2 (fun i ↦ M_hat i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖
              ≤ ‖(WithLp.toLp 2 (fun i ↦ (U₀ * A) i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                  ‖(WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i j'.succ) :
                    EuclideanSpace ℝ (Fin (m + 1)))‖ := hsplit ▸ norm_add_le _ _
            _ ≤ ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                  ε_step * ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) :
                    EuclideanSpace ℝ (Fin (m + 1)))‖ := by
                rw [hU_norm]; exact add_le_add le_rfl (hF0_succ j')
            _ = (1 + ε_step) * ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) :
                  EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
        have hpow_nn : 0 ≤ (1 + ε_step) ^ n - 1 := by
          have : 1 ≤ (1 + ε_step) ^ n := one_le_pow₀ (by linarith)
          linarith
        have hcomb : ((1 + ε_step) ^ n - 1) * (1 + ε_step) + ε_step =
            (1 + ε_step) ^ (n + 1) - 1 := by ring
        calc ‖(WithLp.toLp 2 (fun i ↦ (Q * R_hat - A) i j'.succ) :
              EuclideanSpace ℝ (Fin (m + 1)))‖
            ≤ ‖(WithLp.toLp 2 (fun i ↦ (liftUnitary Q₁ * R_hat - M_hat) i j'.succ) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ +
              ‖(WithLp.toLp 2 (fun i ↦ (M_hat - U₀ * A) i j'.succ) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ := hcol_bound j'.succ
          _ ≤ ((1 + ε_step) ^ n - 1) *
                ((1 + ε_step) *
                  ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖) +
              ε_step * ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
              add_le_add (hnorm_lift.trans (mul_le_mul_of_nonneg_left (hB₁_le_M.trans hM_le_A)
                hpow_nn)) (hF0_succ j')
          _ = ((1 + ε_step) ^ (n + 1) - 1) *
                ‖(WithLp.toLp 2 (fun i ↦ A i j'.succ) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [← mul_assoc, ← add_mul, hcomb]

/-- **Higham Theorem 19.4 (Householder QR backward stability)**: running `flHouseholderQR` on
`A : Matrix (Fin m) (Fin n) ℝ` yields `factors` and upper-trapezoidal `R_hat` such that for
`Q := factors.toOrthogonalMatrix ∈ O(m)` and `E := Q * R_hat - A`, we have `A + E = Q * R_hat`
and `‖E‖_F ≤ gammaTilde 150 (m * n) u * ‖A‖_F` (as well as columnwise bounds). -/
theorem flHouseholderQR_backward_error {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : HouseholderQRRound m n) {u : ℝ} (hu : 0 ≤ u)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hmn : 150 * ((m * n : ℕ) : ℝ) * u < 1)
    (hρ : ρ.BoundedBy u) :
    let res := flHouseholderQR A ρ
    let Q := res.1.toOrthogonalMatrix
    let E := Q * res.2 - A
    res.1.Valid u ∧ res.2.IsUpperTrapezoidal ∧ Q ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
      A + E = Q * res.2 ∧
      (∀ j : Fin n,
        ‖(WithLp.toLp 2 (fun i ↦ E i j) : EuclideanSpace ℝ (Fin m))‖ ≤
          FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin m))‖) ∧
      Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  intro res Q E
  obtain ⟨hval, htrap, hcol⟩ := flHouseholderQR_core A ρ hu hm4 hρ
  have hpow : (1 + 150 * (m : ℝ) * u) ^ n - 1 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    one_add_pow_sub_one_le_gammaTilde (by norm_num) hu hmn
  have hcol' : ∀ j : Fin n,
      ‖(WithLp.toLp 2 (fun i ↦ E i j) : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          ‖(WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin m))‖ :=
    fun j ↦ (hcol j).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hmn
  refine ⟨hval, htrap, res.1.toOrthogonalMatrix_mem_unitaryGroup, ?_, hcol',
    frobenius_le_of_col_le E A hγ_nn hcol'⟩
  simp [E]

/-- **Thin Householder QR backward stability**: when `n ≤ m`, extracting the first `n` columns of
`Q` and top `n × n` block of `R_hat` from `flHouseholderQR` produces `Q₁.IsUnitaryCols`,
upper-triangular `R₁`, and `A + E = Q₁ * R₁` with `‖E‖_F ≤ gammaTilde 150 (m * n) u * ‖A‖_F`. -/
theorem flHouseholderQR_thin_backward_error {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : HouseholderQRRound m n) {u : ℝ} (hu : 0 ≤ u)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hmn : 150 * ((m * n : ℕ) : ℝ) * u < 1)
    (hρ : ρ.BoundedBy u) :
    let res := flHouseholderQR A ρ
    let Q₁ : Matrix (Fin m) (Fin n) ℝ := res.1.toOrthogonalMatrix.submatrix id (Fin.castLE hnm)
    let R₁ : Matrix (Fin n) (Fin n) ℝ := res.2.submatrix (Fin.castLE hnm) id
    let E := Q₁ * R₁ - A
    res.1.Valid u ∧ Q₁.IsUnitaryCols ∧ R₁.IsUpperTriangular ∧ A + E = Q₁ * R₁ ∧
      Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  intro res Q₁ R₁ E
  obtain ⟨hval, htrap, hQ_mem, hAE_full, _, hE_frob⟩ :=
    flHouseholderQR_backward_error A ρ hu hm4 hmn hρ
  set Q := res.1.toOrthogonalMatrix
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    have hQQ : (Qᴴ * Q) (Fin.castLE hnm i) (Fin.castLE hnm j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hnm i) (Fin.castLE hnm j) := by
      have hmem := Matrix.mem_unitaryGroup_iff'.mp hQ_mem
      rw [Matrix.star_eq_conjTranspose] at hmem
      rw [hmem]
    simpa [Q₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hR₁ : R₁.IsUpperTriangular := fun _ _ hji ↦
    (Matrix.isUpperTrapezoidal_iff.mp htrap) _ _ (by simpa using hji)
  have hQR_eq : Q₁ * R₁ = Q * res.2 := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hnm) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hnm hab]; rfl
    · intro k _ hk
      have hkn : n ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [(Matrix.isUpperTrapezoidal_iff.mp htrap) k j (lt_of_lt_of_le j.isLt hkn), mul_zero]
  have hE_eq : E = Q * res.2 - A := by simp only [E, hQR_eq]
  refine ⟨hval, hQ₁, hR₁, ?_, ?_⟩
  · simp [E]
  · simpa only [hE_eq] using hE_frob

private lemma flHouseholderApplyQT_core :
    ∀ {m n : ℕ} (F : HouseholderFactors m n) (b : Fin m → ℝ) (ρ : HouseholderApplyQRound m n)
      {u : ℝ}, 0 ≤ u → ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 → F.Valid u → ρ.BoundedBy u →
      ‖(WithLp.toLp 2 (flHouseholderApplyQT F b ρ - F.toOrthogonalMatrixᵀ *ᵥ b) :
        EuclideanSpace ℝ (Fin m))‖ ≤
        ((1 + 150 * (m : ℝ) * u) ^ n - 1) *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖
  | _, 0, .zeroCols, b, .zeroCols, _, _, _, _, _ => by
      simp [flHouseholderApplyQT, HouseholderFactors.toOrthogonalMatrix]
  | 0, _ + 1, .zeroRows, b, .zeroRows, _, _, _, _, _ => by
      simp [flHouseholderApplyQT, HouseholderFactors.toOrthogonalMatrix]
  | m + 1, n + 1, .succ v_hat β_hat rest, b, .succ step applyRest, u, hu, hm4, hF, hρ => by
      rcases hF with ⟨hv0, hβ, hrest_val⟩
      rcases hρ with ⟨hstep, hrest_ρ⟩
      have hm4_sub : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 := by
        have : ((m + 4 : ℕ) : ℝ) ≤ ((m + 1 + 4 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      set U₀ := Matrix.householder (WithLp.toLp 2 v_hat)
      have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ :=
        Matrix.householder_mem_unitaryGroup _
      have hU₀_symm : U₀ᵀ = U₀ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.conjTranspose_householder (WithLp.toLp 2 v_hat)
      set b₁ := flHouseholderApplyVec v_hat β_hat b step
      set f₀ := b₁ - U₀ *ᵥ b
      have hf₀ : ‖(WithLp.toLp 2 f₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
          150 * ((m + 1 : ℕ) : ℝ) * u *
            ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
        norm_flHouseholderApplyVec_sub_householder_le v_hat β_hat b step hu hm4_sub hstep hv0 hβ
      set Q₁ := rest.toOrthogonalMatrix
      have hQ₁_mem := rest.toOrthogonalMatrix_mem_unitaryGroup
      have hrec := flHouseholderApplyQT_core rest (fun i ↦ b₁ i.succ) applyRest hu hm4_sub
        hrest_val hrest_ρ
      set out := flHouseholderApplyQT (.succ v_hat β_hat rest) b (.succ step applyRest)
      set Q := (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix
      have hQ_t : Qᵀ = liftUnitary Q₁ᵀ * U₀ := by
        simp only [Q, HouseholderFactors.toOrthogonalMatrix, Matrix.transpose_mul,
          liftUnitary_transpose]
        rw [hU₀_symm]
      have hsub_eq : out - Qᵀ *ᵥ b =
          liftUnitary Q₁ᵀ *ᵥ f₀ +
            Fin.cons 0 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
              Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ)) := by
        have hb₁_split : b₁ = Fin.cons (b₁ 0) (fun i ↦ b₁ i.succ) := by
          ext i; cases i using Fin.cases <;> simp
        have h1 : Qᵀ *ᵥ b = liftUnitary Q₁ᵀ *ᵥ (U₀ *ᵥ b) := by
          rw [hQ_t, Matrix.mulVec_mulVec]
        have h2 : liftUnitary Q₁ᵀ *ᵥ b₁ =
            Fin.cons (b₁ 0) (Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ)) := by
          conv_lhs => rw [hb₁_split]
          exact liftUnitary_mulVec_cons Q₁ᵀ (b₁ 0) (fun i ↦ b₁ i.succ)
        have h3 : liftUnitary Q₁ᵀ *ᵥ f₀ =
            liftUnitary Q₁ᵀ *ᵥ b₁ - liftUnitary Q₁ᵀ *ᵥ (U₀ *ᵥ b) := by
          simp [f₀, Matrix.mulVec_sub]
        rw [h3, ← h1, h2]
        ext i; cases i using Fin.cases <;> simp [out, flHouseholderApplyQT, b₁]
      have hnorm1 : ‖(WithLp.toLp 2 (liftUnitary Q₁ᵀ *ᵥ f₀) : EuclideanSpace ℝ (Fin (m + 1)))‖ =
          ‖(WithLp.toLp 2 f₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        rw [← liftUnitary_transpose]
        exact norm_unitary_transpose_mulVec (liftUnitary_mem_unitaryGroup hQ₁_mem) f₀
      have hnorm2 :
          ‖(WithLp.toLp 2 (Fin.cons 0 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
              Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ))) : EuclideanSpace ℝ (Fin (m + 1)))‖ =
            ‖(WithLp.toLp 2 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
              Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ)) : EuclideanSpace ℝ (Fin m))‖ :=
        norm_toLp_cons_zero _
      have hb₁_tail_le :
          ‖(WithLp.toLp 2 (fun i ↦ b₁ i.succ) : EuclideanSpace ℝ (Fin m))‖ ≤
            ‖(WithLp.toLp 2 b₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
        norm_toLp_tail_le b₁
      have hb₁_le : ‖(WithLp.toLp 2 b₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
          (1 + 150 * ((m + 1 : ℕ) : ℝ) * u) *
            ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        have hsp : (WithLp.toLp 2 b₁ : EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (U₀ *ᵥ b) + WithLp.toLp 2 f₀ := by
          ext i; simp [f₀]
        calc ‖(WithLp.toLp 2 b₁ : EuclideanSpace ℝ (Fin (m + 1)))‖
            ≤ ‖(WithLp.toLp 2 (U₀ *ᵥ b) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                ‖(WithLp.toLp 2 f₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ := hsp ▸ norm_add_le _ _
          _ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                150 * ((m + 1 : ℕ) : ℝ) * u *
                  ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [norm_unitary_mulVec hU₀_mem]; exact add_le_add le_rfl hf₀
          _ = (1 + 150 * ((m + 1 : ℕ) : ℝ) * u) *
                ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
      set ε := 150 * ((m + 1 : ℕ) : ℝ) * u
      have hε_nn : 0 ≤ ε := by positivity
      have hpow_nn : 0 ≤ (1 + ε) ^ n - 1 := by
        have : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
        linarith
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hε_le : 150 * (m : ℝ) * u ≤ ε := by
        dsimp only [ε]; gcongr
      have hrec' :
          ‖(WithLp.toLp 2 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
              Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ)) : EuclideanSpace ℝ (Fin m))‖ ≤
            ((1 + ε) ^ n - 1) * (1 + ε) *
              ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        calc _ ≤ ((1 + 150 * (m : ℝ) * u) ^ n - 1) *
                  ‖(WithLp.toLp 2 (fun i ↦ b₁ i.succ) : EuclideanSpace ℝ (Fin m))‖ := hrec
          _ ≤ ((1 + ε) ^ n - 1) *
                  ‖(WithLp.toLp 2 (fun i ↦ b₁ i.succ) : EuclideanSpace ℝ (Fin m))‖ := by
              gcongr
          _ ≤ ((1 + ε) ^ n - 1) *
                  ((1 + ε) * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖) :=
              mul_le_mul_of_nonneg_left (hb₁_tail_le.trans hb₁_le) hpow_nn
          _ = ((1 + ε) ^ n - 1) * (1 + ε) *
                ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
      have htri :
          ‖(WithLp.toLp 2 (out - Qᵀ *ᵥ b) : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            ‖(WithLp.toLp 2 (liftUnitary Q₁ᵀ *ᵥ f₀) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
              ‖(WithLp.toLp 2 (Fin.cons 0 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
                Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ))) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        rw [show (WithLp.toLp 2 (out - Qᵀ *ᵥ b) : EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (liftUnitary Q₁ᵀ *ᵥ f₀) +
              WithLp.toLp 2 (Fin.cons 0 (flHouseholderApplyQT rest (fun i ↦ b₁ i.succ) applyRest -
                Q₁ᵀ *ᵥ (fun i ↦ b₁ i.succ))) from WithLp.ofLp_injective 2 hsub_eq]
        exact norm_add_le _ _
      have hcomb : ε + ((1 + ε) ^ n - 1) * (1 + ε) = (1 + ε) ^ (n + 1) - 1 := by ring
      calc ‖(WithLp.toLp 2 (out - Qᵀ *ᵥ b) : EuclideanSpace ℝ (Fin (m + 1)))‖
          ≤ ε * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ +
              ((1 + ε) ^ n - 1) * (1 + ε) *
                ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [hnorm1, hnorm2] at htri
              exact htri.trans (add_le_add hf₀ hrec')
        _ = ((1 + ε) ^ (n + 1) - 1) *
              ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [← add_mul, hcomb]

/-- **Higham Lemma 19.3 for `Qᵀ b`**: applying `flHouseholderApplyQT` produces
`Qᵀ *ᵥ (b + Δb)` with `‖Δb‖₂ ≤ gammaTilde 150 (m * n) u * ‖b‖₂`. -/
theorem flHouseholderApplyQT_backward_error {m n : ℕ} (F : HouseholderFactors m n)
    (b : Fin m → ℝ) (ρ : HouseholderApplyQRound m n) {u : ℝ} (hu : 0 ≤ u)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hmn : 150 * ((m * n : ℕ) : ℝ) * u < 1)
    (hF : F.Valid u) (hρ : ρ.BoundedBy u) :
    let Q := F.toOrthogonalMatrix
    let c_hat := flHouseholderApplyQT F b ρ
    let Δb := Q *ᵥ c_hat - b
    c_hat = Qᵀ *ᵥ (b + Δb) ∧
      ‖(WithLp.toLp 2 (c_hat - Qᵀ *ᵥ b) : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ ∧
      ‖(WithLp.toLp 2 Δb : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ := by
  intro Q c_hat Δb
  have hcore := flHouseholderApplyQT_core F b ρ hu hm4 hF hρ
  have hpow : (1 + 150 * (m : ℝ) * u) ^ n - 1 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    one_add_pow_sub_one_le_gammaTilde (by norm_num) hu hmn
  have hfwd : ‖(WithLp.toLp 2 (c_hat - Qᵀ *ᵥ b) : EuclideanSpace ℝ (Fin m))‖ ≤
      FloatingPoint.gammaTilde 150 (m * n) u *
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ :=
    hcore.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  have hQ_mem := F.toOrthogonalMatrix_mem_unitaryGroup
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQQt : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hQ_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hcb : c_hat = Qᵀ *ᵥ (b + Δb) := by
    simp only [Δb, add_sub_cancel, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hΔb_eq : Δb = Q *ᵥ (c_hat - Qᵀ *ᵥ b) := by
    simp only [Δb, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hΔb_norm : ‖(WithLp.toLp 2 Δb : EuclideanSpace ℝ (Fin m))‖ ≤
      FloatingPoint.gammaTilde 150 (m * n) u *
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ := by
    rw [show (WithLp.toLp 2 Δb : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 (Q *ᵥ (c_hat - Qᵀ *ᵥ b)) from WithLp.ofLp_injective 2 hΔb_eq,
      norm_unitary_mulVec hQ_mem]
    exact hfwd
  exact ⟨hcb, hfwd, hΔb_norm⟩

private lemma flHouseholderApplyQ_core :
    ∀ {m n : ℕ} (F : HouseholderFactors m n) (y : Fin m → ℝ) (ρ : HouseholderApplyQRound m n)
      {u : ℝ}, 0 ≤ u → ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 → F.Valid u → ρ.BoundedBy u →
      ‖(WithLp.toLp 2 (flHouseholderApplyQ F y ρ - F.toOrthogonalMatrix *ᵥ y) :
        EuclideanSpace ℝ (Fin m))‖ ≤
        ((1 + 150 * (m : ℝ) * u) ^ n - 1) *
          ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖
  | _, 0, .zeroCols, y, .zeroCols, _, _, _, _, _ => by
      simp [flHouseholderApplyQ, HouseholderFactors.toOrthogonalMatrix]
  | 0, _ + 1, .zeroRows, y, .zeroRows, _, _, _, _, _ => by
      simp [flHouseholderApplyQ, HouseholderFactors.toOrthogonalMatrix]
  | m + 1, n + 1, .succ v_hat β_hat rest, y, .succ step applyRest, u, hu, hm4, hF, hρ => by
      rcases hF with ⟨hv0, hβ, hrest_val⟩
      rcases hρ with ⟨hstep, hrest_ρ⟩
      have hm4_sub : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 := by
        have : ((m + 4 : ℕ) : ℝ) ≤ ((m + 1 + 4 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      set U₀ := Matrix.householder (WithLp.toLp 2 v_hat)
      have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ :=
        Matrix.householder_mem_unitaryGroup _
      set Q₁ := rest.toOrthogonalMatrix
      set y_tail : Fin m → ℝ := flHouseholderApplyQ rest (fun i ↦ y i.succ) applyRest
      set y_mid : Fin (m + 1) → ℝ := Fin.cons (y 0) y_tail
      set out := flHouseholderApplyVec v_hat β_hat y_mid step
      have hrec := flHouseholderApplyQ_core rest (fun i ↦ y i.succ) applyRest hu hm4_sub
        hrest_val hrest_ρ
      have hstep_err := norm_flHouseholderApplyVec_sub_householder_le v_hat β_hat y_mid step
        hu hm4_sub hstep hv0 hβ
      set g₁ : Fin (m + 1) → ℝ := Fin.cons 0 (y_tail - Q₁ *ᵥ (fun i ↦ y i.succ))
      have hy_mid_eq : y_mid = liftUnitary Q₁ *ᵥ y + g₁ := by
        have hy_split : y = Fin.cons (y 0) (fun i ↦ y i.succ) := by
          ext i; cases i using Fin.cases <;> simp
        conv_rhs => rw [hy_split, liftUnitary_mulVec_cons]
        ext i; cases i using Fin.cases <;> simp [y_mid, g₁]
      have hQ_eq : (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix *ᵥ y =
          U₀ *ᵥ (liftUnitary Q₁ *ᵥ y) := by
        simp [HouseholderFactors.toOrthogonalMatrix, Matrix.mulVec_mulVec, U₀, Q₁]
      have hout_sub : out - (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix *ᵥ y =
          (out - U₀ *ᵥ y_mid) + U₀ *ᵥ g₁ := by
        rw [hQ_eq, hy_mid_eq, Matrix.mulVec_add]
        abel
      have hg₁_norm : ‖(WithLp.toLp 2 g₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ =
          ‖(WithLp.toLp 2 (y_tail - Q₁ *ᵥ (fun i ↦ y i.succ)) : EuclideanSpace ℝ (Fin m))‖ :=
        norm_toLp_cons_zero _
      have hy_tail_le :
          ‖(WithLp.toLp 2 (fun i ↦ y i.succ) : EuclideanSpace ℝ (Fin m))‖ ≤
            ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
        norm_toLp_tail_le y
      set ε := 150 * ((m + 1 : ℕ) : ℝ) * u
      have hε_nn : 0 ≤ ε := by positivity
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hε_le : 150 * (m : ℝ) * u ≤ ε := by
        dsimp only [ε]; gcongr
      have hg₁_le : ‖(WithLp.toLp 2 g₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
          ((1 + ε) ^ n - 1) * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        rw [hg₁_norm]
        refine hrec.trans ?_
        have hpow_nn : 0 ≤ (1 + 150 * (m : ℝ) * u) ^ n - 1 := by
          have hm0 : 0 ≤ 150 * (m : ℝ) * u := by positivity
          have : 1 ≤ (1 + 150 * (m : ℝ) * u) ^ n := one_le_pow₀ (by linarith)
          linarith
        exact (mul_le_mul_of_nonneg_left hy_tail_le hpow_nn).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))
      have hy_mid_le : ‖(WithLp.toLp 2 y_mid : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
          (1 + ε) ^ n * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        have hy_m : (WithLp.toLp 2 y_mid : EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (liftUnitary Q₁ *ᵥ y) + WithLp.toLp 2 g₁ :=
          WithLp.ofLp_injective 2 hy_mid_eq
        have hQ₁_mem := rest.toOrthogonalMatrix_mem_unitaryGroup
        have hly : ‖(WithLp.toLp 2 (liftUnitary Q₁ *ᵥ y) : EuclideanSpace ℝ (Fin (m + 1)))‖ =
            ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
          norm_unitary_mulVec (liftUnitary_mem_unitaryGroup hQ₁_mem) y
        calc ‖(WithLp.toLp 2 y_mid : EuclideanSpace ℝ (Fin (m + 1)))‖
            ≤ ‖(WithLp.toLp 2 (liftUnitary Q₁ *ᵥ y) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                ‖(WithLp.toLp 2 g₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ := hy_m ▸ norm_add_le _ _
          _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ +
                ((1 + ε) ^ n - 1) * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [hly]; exact add_le_add le_rfl hg₁_le
          _ = (1 + ε) ^ n * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
      have htri :
          ‖(WithLp.toLp 2 (out -
              (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix *ᵥ y) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            ‖(WithLp.toLp 2 (out - U₀ *ᵥ y_mid) : EuclideanSpace ℝ (Fin (m + 1)))‖ +
              ‖(WithLp.toLp 2 (U₀ *ᵥ g₁) : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        rw [show (WithLp.toLp 2 (out -
              (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix *ᵥ y) :
              EuclideanSpace ℝ (Fin (m + 1))) =
            WithLp.toLp 2 (out - U₀ *ᵥ y_mid) + WithLp.toLp 2 (U₀ *ᵥ g₁) from
            WithLp.ofLp_injective 2 hout_sub]
        exact norm_add_le _ _
      rw [norm_unitary_mulVec hU₀_mem] at htri
      have hcomb : ε * (1 + ε) ^ n + ((1 + ε) ^ n - 1) = (1 + ε) ^ (n + 1) - 1 := by ring
      calc ‖(WithLp.toLp 2 (out -
              (HouseholderFactors.succ v_hat β_hat rest).toOrthogonalMatrix *ᵥ y) :
              EuclideanSpace ℝ (Fin (m + 1)))‖
          ≤ ε * ((1 + ε) ^ n * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖) +
              ((1 + ε) ^ n - 1) * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
              htri.trans (add_le_add (hstep_err.trans (mul_le_mul_of_nonneg_left hy_mid_le hε_nn))
                hg₁_le)
        _ = ((1 + ε) ^ (n + 1) - 1) *
              ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
              rw [← mul_assoc, ← add_mul, hcomb]

/-- **Higham Lemma 19.3 for `Q y`**: applying `flHouseholderApplyQ` satisfies
`‖flHouseholderApplyQ F y ρ - Q *ᵥ y‖₂ ≤ gammaTilde 150 (m * n) u * ‖y‖₂`. -/
theorem flHouseholderApplyQ_forward_error {m n : ℕ} (F : HouseholderFactors m n)
    (y : Fin m → ℝ) (ρ : HouseholderApplyQRound m n) {u : ℝ} (hu : 0 ≤ u)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hmn : 150 * ((m * n : ℕ) : ℝ) * u < 1)
    (hF : F.Valid u) (hρ : ρ.BoundedBy u) :
    ‖(WithLp.toLp 2 (flHouseholderApplyQ F y ρ - F.toOrthogonalMatrix *ᵥ y) :
      EuclideanSpace ℝ (Fin m))‖ ≤
      FloatingPoint.gammaTilde 150 (m * n) u *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ := by
  have hcore := flHouseholderApplyQ_core F y ρ hu hm4 hF hρ
  have hpow : (1 + 150 * (m : ℝ) * u) ^ n - 1 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    one_add_pow_sub_one_le_gammaTilde (by norm_num) hu hmn
  exact hcore.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

end HouseholderQR

end Papers.arxiv_2405_18363

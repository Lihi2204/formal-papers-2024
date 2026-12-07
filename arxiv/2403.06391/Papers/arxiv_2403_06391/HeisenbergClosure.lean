module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.KrylovComplexity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Double-Commutator Closure and Exact Heisenberg Operator Solution

Formalizes Section 4 of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v2`): algebraic closure of iterated Liouville commutators under the
double-commutator relation (`\eqref{twocom}`, `\eqref{ABCini}`, `\eqref{Lmcom}`), closed-form
polynomial formulas (`\eqref{amf}`--`\eqref{cmf}`), spectral functional calculus, the exact
Heisenberg operator solution (`\eqref{quantsol}`), and the diagonal expectation identity
(`\eqref{netn}`).

## Main declarations

- `commPolyTriple`, `commPolyA`, `commPolyB`, `commPolyC`: closure polynomials
  `\mathcal{A}_m, \mathcal{B}_m, \mathcal{C}_m`.
- `liouvillePow_eq_commPoly`: iterated Liouville commutator closure (`\eqref{Lmcom}`).
- `geomSum`, `eval_commPoly_eq_geomSum`, `eval_commPoly_eq_div`, `eval_commPolyA_eq_all`,
  `eval_commPolyA_add_mul_commPolyB`: division-free and rational closure evaluations.
- `spectralOp`, `aeval_spectralOp`, `spectralOp_exp`: spectral functional calculus in eigenbasis
  `U`.
- `heisenberg_exp_solution`, `diag_eta_eq_neg_Rneg1_div_R0`: exact Heisenberg solution
  (`\eqref{quantsol}`) and diagonal expectation (`\eqref{netn}`).

## Source correspondence

- `main.tex` `\label{sec:Heisen}` (`main.tex:554-708`), equations `\eqref{twocom}`--`\eqref{netn}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section DoubleCommutatorClosure

/-- Recurrence triple `(A_m, B_m, C_m)` for `ℒ^m η` (`\eqref{ABCini}`). -/
def commPolyTriple (R0 R1 Rm1 : ℝ[X]) : ℕ → ℝ[X] × ℝ[X] × ℝ[X]
  | 0 => (1, 0, 0)
  | m + 1 =>
      let prev := commPolyTriple R0 R1 Rm1 m
      (R0 * prev.2.1, prev.1 + R1 * prev.2.1, Rm1 * prev.2.1)

/-- Polynomial `\mathcal{A}_m` in `ℒ^m η = η \mathcal{A}_m(H) + ℒη \mathcal{B}_m(H) +
\mathcal{C}_m(H)` (`\eqref{ABCini}`, `\eqref{Lmcom}`). -/
def commPolyA (R0 R1 Rm1 : ℝ[X]) (m : ℕ) : ℝ[X] := (commPolyTriple R0 R1 Rm1 m).1

/-- Polynomial `\mathcal{B}_m` in `ℒ^m η` (`\eqref{ABCini}`, `\eqref{Lmcom}`). -/
def commPolyB (R0 R1 Rm1 : ℝ[X]) (m : ℕ) : ℝ[X] := (commPolyTriple R0 R1 Rm1 m).2.1

/-- Polynomial `\mathcal{C}_m` in `ℒ^m η` (`\eqref{ABCini}`, `\eqref{Lmcom}`). -/
def commPolyC (R0 R1 Rm1 : ℝ[X]) (m : ℕ) : ℝ[X] := (commPolyTriple R0 R1 Rm1 m).2.2

@[simp]
lemma commPolyA_zero (R0 R1 Rm1 : ℝ[X]) : commPolyA R0 R1 Rm1 0 = 1 := by rfl

@[simp]
lemma commPolyB_zero (R0 R1 Rm1 : ℝ[X]) : commPolyB R0 R1 Rm1 0 = 0 := by rfl

@[simp]
lemma commPolyC_zero (R0 R1 Rm1 : ℝ[X]) : commPolyC R0 R1 Rm1 0 = 0 := by rfl

@[simp]
lemma commPolyA_succ (R0 R1 Rm1 : ℝ[X]) (m : ℕ) :
    commPolyA R0 R1 Rm1 (m + 1) = R0 * commPolyB R0 R1 Rm1 m := by rfl

@[simp]
lemma commPolyB_succ (R0 R1 Rm1 : ℝ[X]) (m : ℕ) :
    commPolyB R0 R1 Rm1 (m + 1) = commPolyA R0 R1 Rm1 m + R1 * commPolyB R0 R1 Rm1 m := by rfl

@[simp]
lemma commPolyC_succ (R0 R1 Rm1 : ℝ[X]) (m : ℕ) :
    commPolyC R0 R1 Rm1 (m + 1) = Rm1 * commPolyB R0 R1 Rm1 m := by rfl

lemma commPolyA_one (R0 R1 Rm1 : ℝ[X]) : commPolyA R0 R1 Rm1 1 = 0 := by simp

lemma commPolyB_one (R0 R1 Rm1 : ℝ[X]) : commPolyB R0 R1 Rm1 1 = 1 := by simp

lemma commPolyC_one (R0 R1 Rm1 : ℝ[X]) : commPolyC R0 R1 Rm1 1 = 0 := by simp

lemma commPolyA_two (R0 R1 Rm1 : ℝ[X]) : commPolyA R0 R1 Rm1 2 = R0 := by simp

lemma commPolyB_two (R0 R1 Rm1 : ℝ[X]) : commPolyB R0 R1 Rm1 2 = R1 := by simp

lemma commPolyC_two (R0 R1 Rm1 : ℝ[X]) : commPolyC R0 R1 Rm1 2 = Rm1 := by simp

lemma commPolyC_mul_eq (R0 R1 Rm1 : ℝ[X]) (m : ℕ) :
    R0 * commPolyC R0 R1 Rm1 (m + 1) = Rm1 * commPolyA R0 R1 Rm1 (m + 1) := by
  simp only [commPolyC_succ, commPolyA_succ]
  ring

private lemma liouville_mul_aeval {N : ℕ} (H V : OpMat N) (P : ℝ[X]) :
    liouville H (V * Polynomial.aeval H P) = liouville H V * Polynomial.aeval H P := by
  have hcomm : H * Polynomial.aeval H P = Polynomial.aeval H P * H := by
    have h1 : Polynomial.aeval H (X * P) = H * Polynomial.aeval H P := by
      simp [map_mul]
    have h2 : Polynomial.aeval H (P * X) = Polynomial.aeval H P * H := by
      simp [map_mul]
    rw [← h1, mul_comm X P, h2]
  rw [liouville_def, liouville_def, Matrix.sub_mul]
  calc H * (V * Polynomial.aeval H P) - (V * Polynomial.aeval H P) * H
      = (H * V) * Polynomial.aeval H P - V * (Polynomial.aeval H P * H) := by
          simp only [Matrix.mul_assoc]
    _ = (H * V) * Polynomial.aeval H P - V * (H * Polynomial.aeval H P) := by rw [← hcomm]
    _ = (H * V) * Polynomial.aeval H P - (V * H) * Polynomial.aeval H P := by
          simp only [Matrix.mul_assoc]

private lemma liouville_aeval_eq_zero {N : ℕ} (H : OpMat N) (P : ℝ[X]) :
    liouville H (Polynomial.aeval H P) = 0 := by
  have h1 := liouville_mul_aeval H 1 P
  simp only [Matrix.one_mul, liouville_def, Matrix.mul_one, sub_self, Matrix.zero_mul] at h1
  rw [liouville_def]
  exact h1

/-- Iterated Liouville commutator closure (`\eqref{Lmcom}`): if
`ℒ^2 η = η R_0(H) + ℒη R_1(H) + R_{-1}(H)` (`\eqref{twocom}`), then
`ℒ^m η = η \mathcal{A}_m(H) + ℒη \mathcal{B}_m(H) + \mathcal{C}_m(H)` for all `m : ℕ`. -/
theorem liouvillePow_eq_commPoly {N : ℕ} {H η : OpMat N} {R0 R1 Rm1 : ℝ[X]}
    (htwocom : liouvillePow H 2 η =
      η * Polynomial.aeval H R0 + liouville H η * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1) :
    ∀ m : ℕ, liouvillePow H m η =
      η * Polynomial.aeval H (commPolyA R0 R1 Rm1 m) +
        liouville H η * Polynomial.aeval H (commPolyB R0 R1 Rm1 m) +
        Polynomial.aeval H (commPolyC R0 R1 Rm1 m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, ih, ← liouvilleLM_apply, map_add, map_add, liouvilleLM_apply,
        liouvilleLM_apply, liouvilleLM_apply, liouville_mul_aeval, liouville_mul_aeval,
        liouville_aeval_eq_zero, add_zero]
      have hL2 : liouville H (liouville H η) = liouvillePow H 2 η := by
        rw [liouvillePow_succ, liouvillePow_succ, liouvillePow_zero]
      rw [hL2, htwocom, commPolyA_succ, commPolyB_succ, commPolyC_succ, map_mul, map_add, map_mul,
        map_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      abel

/-- Homogeneous geometric sum `∑_{j=0}^{k-1} a^j b^{k-1-j}` representing `(a^k - b^k)/(a - b)`
without division (`\eqref{amf}`--`\eqref{cmf}`). -/
def geomSum (a b : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, a ^ j * b ^ (k - 1 - j)

lemma geomSum_def (a b : ℝ) (k : ℕ) :
    geomSum a b k = ∑ j ∈ range k, a ^ j * b ^ (k - 1 - j) := by
  rfl

@[simp]
lemma geomSum_zero (a b : ℝ) : geomSum a b 0 = 0 := by simp [geomSum]

@[simp]
lemma geomSum_one (a b : ℝ) : geomSum a b 1 = 1 := by simp [geomSum]

lemma geomSum_succ (a b : ℝ) (k : ℕ) :
    geomSum a b (k + 1) = b ^ k + a * geomSum a b k := by
  rw [geomSum, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
  rw [add_comm, geomSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  rw [pow_succ', mul_assoc]
  congr 1
  rw [show k - (j + 1) = k - 1 - j by omega]

lemma geomSum_comm (a b : ℝ) (k : ℕ) : geomSum a b k = geomSum b a k := by
  rw [geomSum, geomSum, ← Finset.sum_range_reflect (fun j ↦ a ^ j * b ^ (k - 1 - j)) k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have h1 : k - 1 - (k - 1 - j) = j := by omega
  rw [h1, mul_comm]

lemma sub_mul_geomSum (a b : ℝ) (k : ℕ) : (a - b) * geomSum a b k = a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [geomSum_succ, mul_add, ← mul_assoc, mul_comm (a - b) a, mul_assoc, ih]
      ring

lemma geomSum_eq_div {a b : ℝ} (hab : a ≠ b) (k : ℕ) :
    geomSum a b k = (a ^ k - b ^ k) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab), mul_comm, sub_mul_geomSum]

/-- Division-free recurrence evaluation of `commPolyA`, `commPolyB`, `commPolyC` at an energy
`e` where `α₊ + α₋ = R₁(e)` and `α₊ α₋ = -R₀(e)` (`\eqref{aleq}`--`\eqref{al+x}`). -/
theorem eval_commPoly_eq_geomSum {R0 R1 Rm1 : ℝ[X]} {e ap am : ℝ}
    (hsum : ap + am = R1.eval e) (hprod : ap * am = -R0.eval e) :
    ∀ m : ℕ,
      (commPolyB R0 R1 Rm1 m).eval e = geomSum ap am m ∧
      (1 ≤ m → (commPolyA R0 R1 Rm1 m).eval e = R0.eval e * geomSum ap am (m - 1)) ∧
      (1 ≤ m → (commPolyC R0 R1 Rm1 m).eval e = Rm1.eval e * geomSum ap am (m - 1)) := by
  have hpair : ∀ k : ℕ,
      (commPolyB R0 R1 Rm1 k).eval e = geomSum ap am k ∧
      (commPolyB R0 R1 Rm1 (k + 1)).eval e = geomSum ap am (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [commPolyB_succ, eval_add, commPolyA_succ, eval_mul, eval_mul, ih.1, ih.2]
        have hr0 : R0.eval e = -(ap * am) := by linarith
        have hr1 : R1.eval e = ap + am := hsum.symm
        rw [hr0, hr1]
        have hsym : geomSum ap am (k + 1) = ap ^ k + am * geomSum ap am k := by
          rw [geomSum_comm, geomSum_succ, geomSum_comm]
        calc -(ap * am) * geomSum ap am k + (ap + am) * geomSum ap am (k + 1)
            = -(ap * am) * geomSum ap am k + ap * geomSum ap am (k + 1) +
                am * geomSum ap am (k + 1) := by ring
          _ = -(ap * am) * geomSum ap am k + ap * (ap ^ k + am * geomSum ap am k) +
                am * geomSum ap am (k + 1) := by nth_rw 1 [hsym]
          _ = ap ^ (k + 1) + am * geomSum ap am (k + 1) := by ring
          _ = geomSum ap am (k + 2) := by
                conv_rhs => rw [geomSum_comm, geomSum_succ, geomSum_comm]
  intro m
  refine ⟨(hpair m).1, ?_, ?_⟩
  · intro hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp [commPolyA_succ, eval_mul, (hpair k).1]
  · intro hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp [commPolyC_succ, eval_mul, (hpair k).1]

/-- Closed-form quotient expression for `commPolyA`, `commPolyB`, `commPolyC` (`\eqref{amf}`,
`\eqref{bmf}`, `\eqref{cmf}`). -/
theorem eval_commPoly_eq_div {R0 R1 Rm1 : ℝ[X]} {e ap am : ℝ}
    (hsum : ap + am = R1.eval e) (hprod : ap * am = -R0.eval e) (hne : ap ≠ am) :
    ∀ m : ℕ,
      (commPolyB R0 R1 Rm1 m).eval e = (ap ^ m - am ^ m) / (ap - am) ∧
      (1 ≤ m → (commPolyA R0 R1 Rm1 m).eval e =
        R0.eval e * ((ap ^ (m - 1) - am ^ (m - 1)) / (ap - am))) ∧
      (1 ≤ m → (commPolyC R0 R1 Rm1 m).eval e =
        Rm1.eval e * ((ap ^ (m - 1) - am ^ (m - 1)) / (ap - am))) := by
  intro m
  obtain ⟨hB, hA, hC⟩ := eval_commPoly_eq_geomSum (Rm1 := Rm1) hsum hprod m
  refine ⟨hB.trans (geomSum_eq_div hne m), ?_, ?_⟩
  · intro hm; rw [hA hm, geomSum_eq_div hne (m - 1)]
  · intro hm; rw [hC hm, geomSum_eq_div hne (m - 1)]

/-- All-`m` rational representation of `commPolyA`:
`\mathcal{A}_m(e) = (-α_- α_+^m + α_+ α_-^m) / (α_+ - α_-)`, valid even for `m = 0`. -/
theorem eval_commPolyA_eq_all {R0 R1 Rm1 : ℝ[X]} {e ap am : ℝ}
    (hsum : ap + am = R1.eval e) (hprod : ap * am = -R0.eval e) (hne : ap ≠ am) (m : ℕ) :
    (commPolyA R0 R1 Rm1 m).eval e = (-am * ap ^ m + ap * am ^ m) / (ap - am) := by
  have hsub : ap - am ≠ 0 := sub_ne_zero.mpr hne
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [commPolyA_zero, eval_one, pow_zero, mul_one]
    field_simp [hsub]
    ring
  · obtain ⟨_, hA, _⟩ := eval_commPoly_eq_div (Rm1 := Rm1) hsum hprod hne m
    rw [hA hm]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hr0 : R0.eval e = -(ap * am) := by linarith
    rw [hr0, Nat.add_sub_cancel]
    field_simp [hsub]
    ring

/-- Division-free identities `\mathcal{A}_m(e) + \alpha_\pm \mathcal{B}_m(e) = \alpha_\pm^m`
for all `m ≥ 1` (`\eqref{plussum}`, `\eqref{minsum}`). -/
theorem eval_commPolyA_add_mul_commPolyB {R0 R1 Rm1 : ℝ[X]} {e ap am : ℝ}
    (hsum : ap + am = R1.eval e) (hprod : ap * am = -R0.eval e) {m : ℕ} (hm : 1 ≤ m) :
    (commPolyA R0 R1 Rm1 m).eval e + ap * (commPolyB R0 R1 Rm1 m).eval e = ap ^ m ∧
      (commPolyA R0 R1 Rm1 m).eval e + am * (commPolyB R0 R1 Rm1 m).eval e = am ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hB, hA, _⟩ := eval_commPoly_eq_geomSum (Rm1 := Rm1) hsum hprod (k + 1)
  rw [hA hm, hB, Nat.add_sub_cancel]
  have hr0 : R0.eval e = -(ap * am) := by linarith
  rw [hr0]
  have h1 : geomSum ap am (k + 1) = ap ^ k + am * geomSum ap am k := by
    rw [geomSum_comm, geomSum_succ, geomSum_comm]
  have h2 : geomSum ap am (k + 1) = am ^ k + ap * geomSum ap am k := geomSum_succ ap am k
  refine ⟨?_, ?_⟩
  · calc -(ap * am) * geomSum ap am k + ap * geomSum ap am (k + 1)
        = -(ap * am) * geomSum ap am k + ap * (ap ^ k + am * geomSum ap am k) := by rw [h1]
      _ = ap ^ (k + 1) := by ring
  · calc -(ap * am) * geomSum ap am k + am * geomSum ap am (k + 1)
        = -(ap * am) * geomSum ap am k + am * (am ^ k + ap * geomSum ap am k) := by rw [h2]
      _ = am ^ (k + 1) := by ring

end DoubleCommutatorClosure

section HeisenbergSolution

/-- Spectral functional calculus `U * diag(f) * Uᴴ` in the eigenbasis `U` (`\eqref{ndef1}`). -/
def spectralOp {N : ℕ} (U : OpMat N) (f : Fin (N + 1) → ℂ) : OpMat N :=
  U * Matrix.diagonal f * Uᴴ

lemma spectralOp_def {N : ℕ} (U : OpMat N) (f : Fin (N + 1) → ℂ) :
    spectralOp U f = U * Matrix.diagonal f * Uᴴ := by
  rfl

lemma spectralOp_add {N : ℕ} (U : OpMat N) (f g : Fin (N + 1) → ℂ) :
    spectralOp U (fun n ↦ f n + g n) = spectralOp U f + spectralOp U g := by
  simp only [spectralOp_def]
  have hdiag : Matrix.diagonal (fun n ↦ f n + g n) = Matrix.diagonal f + Matrix.diagonal g := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

lemma spectralOp_sub {N : ℕ} (U : OpMat N) (f g : Fin (N + 1) → ℂ) :
    spectralOp U (fun n ↦ f n - g n) = spectralOp U f - spectralOp U g := by
  simp only [spectralOp_def]
  have hdiag : Matrix.diagonal (fun n ↦ f n - g n) = Matrix.diagonal f - Matrix.diagonal g := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]

lemma spectralOp_smul {N : ℕ} (U : OpMat N) (c : ℂ) (f : Fin (N + 1) → ℂ) :
    spectralOp U (fun n ↦ c * f n) = c • spectralOp U f := by
  simp only [spectralOp_def]
  have hdiag : Matrix.diagonal (fun n ↦ c * f n) = c • Matrix.diagonal f := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

lemma spectralOp_mul {N : ℕ} {U : OpMat N} (hU : Uᴴ * U = 1) (f g : Fin (N + 1) → ℂ) :
    spectralOp U (fun n ↦ f n * g n) = spectralOp U f * spectralOp U g := by
  simp only [spectralOp_def]
  calc U * Matrix.diagonal (fun n ↦ f n * g n) * Uᴴ
      = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
    _ = (U * Matrix.diagonal f) * 1 * (Matrix.diagonal g * Uᴴ) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (U * Matrix.diagonal f) * (Uᴴ * U) * (Matrix.diagonal g * Uᴴ) := by rw [hU]
    _ = (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) := by
          simp only [Matrix.mul_assoc]

lemma spectralOp_one {N : ℕ} {U : OpMat N} (hU : U * Uᴴ = 1) :
    spectralOp U (fun _ ↦ (1 : ℂ)) = 1 := by
  simp only [spectralOp_def]
  have hdiag : Matrix.diagonal (fun _ : Fin (N + 1) ↦ (1 : ℂ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one, hU]

/-- Basis matrix elements `(Uᴴ * spectralOp U f * U) m n = δ_{m n} f n`. -/
lemma basis_inner_spectralOp {N : ℕ} {U : OpMat N} (hU : Uᴴ * U = 1) (f : Fin (N + 1) → ℂ)
    (m n : Fin (N + 1)) :
    (Uᴴ * spectralOp U f * U) m n = if m = n then f n else 0 := by
  have hmul : Uᴴ * spectralOp U f * U = Matrix.diagonal f := by
    calc Uᴴ * (U * Matrix.diagonal f * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal f * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * Matrix.diagonal f * 1 := by rw [hU]
      _ = Matrix.diagonal f := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [hmul, Matrix.diagonal_apply]
  by_cases hmn : m = n <;> simp [hmn]

/-- Polynomial functional calculus in the eigenbasis `U`:
`aeval (spectralOp U (E)) P = spectralOp U (P.eval ∘ E)`. -/
theorem aeval_spectralOp {N : ℕ} {U : OpMat N} (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (E : Fin (N + 1) → ℝ) (P : ℝ[X]) :
    Polynomial.aeval (spectralOp U fun n ↦ (E n : ℂ)) P =
      spectralOp U fun n ↦ ((P.eval (E n) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add, eval_add, Complex.ofReal_add]
      rw [ihp, ihq, spectralOp_add]
  | monomial k a =>
      rw [Polynomial.aeval_monomial]
      simp_rw [Polynomial.eval_monomial]
      have hpow : (spectralOp U fun n ↦ (E n : ℂ)) ^ k =
          spectralOp U fun n ↦ ((E n : ℂ) ^ k) := by
        induction k with
        | zero => simp [spectralOp_one hU_right]
        | succ k ihk =>
            rw [pow_succ, ihk, ← spectralOp_mul hU_left]
            rfl
      rw [hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        ← IsScalarTower.algebraMap_smul ℂ a, Complex.coe_algebraMap, ← spectralOp_smul]
      congr 1; ext n; push_cast; ring

/-- Exponential functional calculus in the eigenbasis `U`:
`exp (spectralOp U f) = spectralOp U (Complex.exp ∘ f)`. -/
theorem spectralOp_exp {N : ℕ} {U : OpMat N} (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (f : Fin (N + 1) → ℂ) :
    NormedSpace.exp (spectralOp U f) = spectralOp U fun n ↦ Complex.exp (f n) := by
  let u : (OpMat N)ˣ := ⟨U, Uᴴ, hU_right, hU_left⟩
  let uInv : OpMat N := ((u⁻¹ : (OpMat N)ˣ) : OpMat N)
  have heq : spectralOp U f = (u : OpMat N) * Matrix.diagonal f * uInv := rfl
  have hconj : NormedSpace.exp ((u : OpMat N) * Matrix.diagonal f * uInv) =
      (u : OpMat N) * NormedSpace.exp (Matrix.diagonal f) * uInv :=
    Matrix.exp_units_conj u (Matrix.diagonal f)
  rw [heq, hconj, Matrix.exp_diagonal]
  simp only [spectralOp_def, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl

private lemma hasSum_spectralOp {N : ℕ} (U : OpMat N) (g : ℕ → Fin (N + 1) → ℂ)
    (L : Fin (N + 1) → ℂ) (hg : ∀ n : Fin (N + 1), HasSum (fun m ↦ g m n) (L n)) :
    HasSum (fun m ↦ spectralOp U (g m)) (spectralOp U L) := by
  let P : Fin (N + 1) → OpMat N := fun n ↦ U * Matrix.diagonal (Pi.single n (1 : ℂ)) * Uᴴ
  have hdecomp : ∀ h : Fin (N + 1) → ℂ, spectralOp U h = ∑ n : Fin (N + 1), h n • P n := by
    intro h
    simp only [spectralOp_def, P]
    have hdiag : Matrix.diagonal h =
        ∑ n : Fin (N + 1), h n • Matrix.diagonal (Pi.single n (1 : ℂ)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hij]
    rw [hdiag, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hdecomp L]
  have hfun : (fun m ↦ spectralOp U (g m)) = fun m ↦ ∑ n : Fin (N + 1), g m n • P n := by
    funext m; exact hdecomp (g m)
  rw [hfun]
  exact hasSum_sum fun n _ ↦ (hg n).smul_const (P n)

/-- Exact Heisenberg operator solution (`\eqref{quantsol}`):
`e^{itH} η e^{-itH} = ℒη (e^{iα₊(H)t} - e^{iα₋(H)t}) / (α₊(H) - α₋(H)) - R₋₁(H)/R₀(H)
  + (η + R₋₁(H)/R₀(H)) (-α₋(H) e^{iα₊(H)t} + α₊(H) e^{iα₋(H)t}) / (α₊(H) - α₋(H))`. -/
theorem heisenberg_exp_solution {N : ℕ} {H η U : OpMat N} {E ap am : Fin (N + 1) → ℝ}
    {R0 R1 Rm1 : ℝ[X]}
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (hHU : H = spectralOp U fun n ↦ (E n : ℂ))
    (htwocom : liouvillePow H 2 η =
      η * Polynomial.aeval H R0 + liouville H η * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1)
    (hsum : ∀ n : Fin (N + 1), ap n + am n = R1.eval (E n))
    (hprod : ∀ n : Fin (N + 1), ap n * am n = -R0.eval (E n))
    (hr0 : ∀ n : Fin (N + 1), R0.eval (E n) ≠ 0)
    (hne : ∀ n : Fin (N + 1), ap n ≠ am n)
    (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * η *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
      liouville H η * spectralOp U (fun n ↦
          (Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) -
            Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
          ((ap n : ℂ) - (am n : ℂ))) -
      spectralOp U (fun n ↦ ((Rm1.eval (E n) / R0.eval (E n) : ℝ) : ℂ)) +
      (η + spectralOp U (fun n ↦ ((Rm1.eval (E n) / R0.eval (E n) : ℝ) : ℂ))) *
        spectralOp U (fun n ↦
          (-(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
            (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
          ((ap n : ℂ) - (am n : ℂ))) := by
  let z : ℂ := Complex.I * (t : ℂ)
  have hLHS := heisenberg_conj_hasSum_liouvillePow H η t
  have hHasExp : ∀ w : ℂ,
      HasSum (fun m : ℕ ↦ (z ^ m / (Nat.factorial m : ℂ)) * w ^ m) (Complex.exp (z * w)) := by
    intro w
    have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * w)
    rw [← Complex.exp_eq_exp_ℂ] at h0
    convert h0 using 1
    funext m
    rw [smul_eq_mul, mul_pow]
    ring
  let gA : ℕ → Fin (N + 1) → ℂ := fun m n ↦
    (z ^ m / (Nat.factorial m : ℂ)) * (((commPolyA R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ)
  let LA : Fin (N + 1) → ℂ := fun n ↦
    (-(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
      (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
    ((ap n : ℂ) - (am n : ℂ))
  have hsumA : HasSum (fun m ↦ spectralOp U (gA m)) (spectralOp U LA) := by
    refine hasSum_spectralOp U gA LA fun n ↦ ?_
    have hap := (hHasExp (ap n : ℂ)).mul_left (-(am n : ℂ) / ((ap n : ℂ) - (am n : ℂ)))
    have ham := (hHasExp (am n : ℂ)).mul_left ((ap n : ℂ) / ((ap n : ℂ) - (am n : ℂ)))
    have hadd := hap.add ham
    convert hadd using 1
    · funext m
      simp only [gA, eval_commPolyA_eq_all (Rm1 := Rm1) (hsum n) (hprod n) (hne n) m]
      push_cast
      ring
    · simp only [LA, z]
      rw [show (Complex.I * (t : ℂ)) * (ap n : ℂ) = Complex.I * (ap n : ℂ) * (t : ℂ) by ring,
        show (Complex.I * (t : ℂ)) * (am n : ℂ) = Complex.I * (am n : ℂ) * (t : ℂ) by ring]
      ring
  let gB : ℕ → Fin (N + 1) → ℂ := fun m n ↦
    (z ^ m / (Nat.factorial m : ℂ)) * (((commPolyB R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ)
  let LB : Fin (N + 1) → ℂ := fun n ↦
    (Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) -
      Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
    ((ap n : ℂ) - (am n : ℂ))
  have hsumB : HasSum (fun m ↦ spectralOp U (gB m)) (spectralOp U LB) := by
    refine hasSum_spectralOp U gB LB fun n ↦ ?_
    have hap := (hHasExp (ap n : ℂ)).mul_left (((ap n : ℂ) - (am n : ℂ))⁻¹)
    have ham := (hHasExp (am n : ℂ)).mul_left (-((ap n : ℂ) - (am n : ℂ))⁻¹)
    have hadd := hap.add ham
    convert hadd using 1
    · funext m
      obtain ⟨hBm, _, _⟩ := eval_commPoly_eq_div (Rm1 := Rm1) (hsum n) (hprod n) (hne n) m
      simp only [gB, hBm]
      push_cast
      ring
    · simp only [LB, z]
      rw [show (Complex.I * (t : ℂ)) * (ap n : ℂ) = Complex.I * (ap n : ℂ) * (t : ℂ) by ring,
        show (Complex.I * (t : ℂ)) * (am n : ℂ) = Complex.I * (am n : ℂ) * (t : ℂ) by ring]
      ring
  let ratio : Fin (N + 1) → ℂ := fun n ↦ ((Rm1.eval (E n) / R0.eval (E n) : ℝ) : ℂ)
  let gC : ℕ → Fin (N + 1) → ℂ := fun m n ↦
    (z ^ m / (Nat.factorial m : ℂ)) * (((commPolyC R0 R1 Rm1 m).eval (E n) : ℝ) : ℂ)
  let LC : Fin (N + 1) → ℂ := fun n ↦ ratio n * LA n - ratio n
  have hsumC : HasSum (fun m ↦ spectralOp U (gC m)) (spectralOp U LC) := by
    refine hasSum_spectralOp U gC LC fun n ↦ ?_
    have hap := (hHasExp (ap n : ℂ)).mul_left (ratio n * (-(am n : ℂ) / ((ap n : ℂ) - (am n : ℂ))))
    have ham := (hHasExp (am n : ℂ)).mul_left (ratio n * ((ap n : ℂ) / ((ap n : ℂ) - (am n : ℂ))))
    have h0 : HasSum (fun m : ℕ ↦ if m = 0 then -ratio n else 0) (-ratio n) :=
      hasSum_ite_eq 0 (-ratio n)
    have hadd := (hap.add ham).add h0
    convert hadd using 1
    · funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [gC, commPolyC_zero, eval_zero, Complex.ofReal_zero, mul_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
        have hneC : (ap n : ℂ) - (am n : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr (hne n)
        field_simp [hneC]
        ring
      · simp only [gC, show m ≠ 0 by omega, ↓reduceIte, add_zero]
        obtain ⟨_, _, hCm⟩ := eval_commPoly_eq_div (Rm1 := Rm1) (hsum n) (hprod n) (hne n) m
        rw [hCm hm]
        have hAp : R0.eval (E n) * ((ap n ^ (m - 1) - am n ^ (m - 1)) / (ap n - am n)) =
            (-am n * ap n ^ m + ap n * am n ^ m) / (ap n - am n) := by
          rw [← (eval_commPoly_eq_div (Rm1 := Rm1) (hsum n) (hprod n) (hne n) m).2.1 hm]
          exact eval_commPolyA_eq_all (Rm1 := Rm1) (hsum n) (hprod n) (hne n) m
        have hneR : ((R0.eval (E n) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr0 n)
        have hneC : (ap n : ℂ) - (am n : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr (hne n)
        have hApC : ((R0.eval (E n) : ℝ) : ℂ) *
            (((ap n : ℂ) ^ (m - 1) - (am n : ℂ) ^ (m - 1)) / ((ap n : ℂ) - (am n : ℂ))) =
            (-(am n : ℂ) * (ap n : ℂ) ^ m + (ap n : ℂ) * (am n : ℂ) ^ m) /
              ((ap n : ℂ) - (am n : ℂ)) := by
          exact_mod_cast hAp
        have hRm : ((Rm1.eval (E n) : ℝ) : ℂ) *
            (((ap n : ℂ) ^ (m - 1) - (am n : ℂ) ^ (m - 1)) / ((ap n : ℂ) - (am n : ℂ))) =
            (((Rm1.eval (E n) : ℝ) : ℂ) / ((R0.eval (E n) : ℝ) : ℂ)) *
              ((-(am n : ℂ) * (ap n : ℂ) ^ m + (ap n : ℂ) * (am n : ℂ) ^ m) /
                ((ap n : ℂ) - (am n : ℂ))) := by
          rw [← hApC]
          field_simp [hneR, hneC]
        simp only [ratio, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_pow]
        rw [hRm]
        field_simp [hneR, hneC]
    · simp only [LC, LA, z]
      rw [show (Complex.I * (t : ℂ)) * (ap n : ℂ) = Complex.I * (ap n : ℂ) * (t : ℂ) by ring,
        show (Complex.I * (t : ℂ)) * (am n : ℂ) = Complex.I * (am n : ℂ) * (t : ℂ) by ring]
      ring
  have hRHS := ((hsumA.mul_left η).add (hsumB.mul_left (liouville H η))).add hsumC
  have hterm :
      (fun m : ℕ ↦ ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ)) • liouvillePow H m η) =
      fun m : ℕ ↦ η * spectralOp U (gA m) + liouville H η * spectralOp U (gB m) +
        spectralOp U (gC m) := by
    funext m
    rw [liouvillePow_eq_commPoly htwocom m, smul_add, smul_add, hHU,
      aeval_spectralOp hU_left hU_right E, aeval_spectralOp hU_left hU_right E,
      aeval_spectralOp hU_left hU_right E]
    simp only [← Matrix.mul_smul, ← spectralOp_smul, gA, gB, gC, z]
  rw [hterm] at hLHS
  have heq := hLHS.unique hRHS
  rw [heq, spectralOp_sub, spectralOp_mul hU_left]
  simp only [Matrix.add_mul, LA, LB, ratio]
  abel

private lemma hasDerivAt_cexp_i_mul (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (c : ℂ) * (s : ℂ)) (Complex.I * (c : ℂ)) t := by
    simpa [mul_assoc] using ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (c : ℂ)))
  simpa [mul_comm] using h1.cexp

/-- Diagonal expectation identity (`\eqref{netn}`):
`⟨n| η |n⟩ = - R_{-1}(\mathcal{E}(n)) / R_0(\mathcal{E}(n))`. -/
theorem diag_eta_eq_neg_Rneg1_div_R0 {N : ℕ} {H η U : OpMat N} {E ap am : Fin (N + 1) → ℝ}
    {R0 R1 Rm1 : ℝ[X]}
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (hHU : H = spectralOp U fun n ↦ (E n : ℂ))
    (htwocom : liouvillePow H 2 η =
      η * Polynomial.aeval H R0 + liouville H η * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1)
    (hsum : ∀ n : Fin (N + 1), ap n + am n = R1.eval (E n))
    (hprod : ∀ n : Fin (N + 1), ap n * am n = -R0.eval (E n))
    (hr0 : ∀ n : Fin (N + 1), R0.eval (E n) ≠ 0)
    (hne : ∀ n : Fin (N + 1), ap n ≠ am n)
    (n : Fin (N + 1)) :
    (Uᴴ * η * U) n n = -((Rm1.eval (E n) / R0.eval (E n) : ℝ) : ℂ) := by
  have hsand : ∀ t : ℝ,
      (Uᴴ * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * η *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) * U) n n = (Uᴴ * η * U) n n := by
    intro t
    let d1 : Fin (N + 1) → ℂ := fun k ↦ Complex.exp (Complex.I * (t : ℂ) * (E k : ℂ))
    let d2 : Fin (N + 1) → ℂ := fun k ↦ Complex.exp (-Complex.I * (t : ℂ) * (E k : ℂ))
    have hexp1 : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = spectralOp U d1 := by
      rw [hHU, ← spectralOp_smul]
      exact spectralOp_exp hU_left hU_right _
    have hexp2 : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = spectralOp U d2 := by
      rw [hHU, ← spectralOp_smul]
      exact spectralOp_exp hU_left hU_right _
    have hconj : Uᴴ * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * η *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) * U =
        Matrix.diagonal d1 * (Uᴴ * η * U) * Matrix.diagonal d2 := by
      rw [hexp1, hexp2, spectralOp_def, spectralOp_def]
      calc Uᴴ * ((U * Matrix.diagonal d1 * Uᴴ) * η * (U * Matrix.diagonal d2 * Uᴴ)) * U
          = (Uᴴ * U) * Matrix.diagonal d1 * (Uᴴ * η * U) * Matrix.diagonal d2 * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d1 * (Uᴴ * η * U) * Matrix.diagonal d2 := by
              rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [d1, d2]
    rw [mul_right_comm, ← Complex.exp_add]
    have h0 : Complex.I * (t : ℂ) * (E n : ℂ) + -Complex.I * (t : ℂ) * (E n : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  have hL_diag : (Uᴴ * liouville H η * U) n n = 0 := by
    let dE : Fin (N + 1) → ℂ := fun k ↦ (E k : ℂ)
    have hHU' : Uᴴ * H * U = Matrix.diagonal dE := by
      rw [hHU, spectralOp_def]
      calc Uᴴ * (U * Matrix.diagonal dE * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal dE * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal dE := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    have hconj : Uᴴ * (H * η - η * H) * U =
        Matrix.diagonal dE * (Uᴴ * η * U) - (Uᴴ * η * U) * Matrix.diagonal dE := by
      calc Uᴴ * (H * η - η * H) * U
          = (Uᴴ * H * U) * (Uᴴ * η * U) - (Uᴴ * η * U) * (Uᴴ * H * U) := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
              congr 1
              · calc Uᴴ * (H * η) * U = Uᴴ * H * (U * Uᴴ) * η * U := by
                      rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = (Uᴴ * H * U) * (Uᴴ * η * U) := by simp only [Matrix.mul_assoc]
              · calc Uᴴ * (η * H) * U = Uᴴ * η * (U * Uᴴ) * H * U := by
                      rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = (Uᴴ * η * U) * (Uᴴ * H * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal dE * (Uᴴ * η * U) - (Uᴴ * η * U) * Matrix.diagonal dE := by
              rw [hHU']
    rw [liouville_def, hconj, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hmid : ∀ (M : OpMat N) (f : Fin (N + 1) → ℂ),
      (Uᴴ * (M * spectralOp U f) * U) n n = (Uᴴ * M * U) n n * f n := by
    intro M f
    have heq : Uᴴ * (M * spectralOp U f) * U = (Uᴴ * M * U) * Matrix.diagonal f := by
      rw [spectralOp_def]
      calc Uᴴ * (M * (U * Matrix.diagonal f * Uᴴ)) * U
          = (Uᴴ * M * U) * Matrix.diagonal f * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * M * U) * Matrix.diagonal f := by rw [hU_left, Matrix.mul_one]
    rw [heq, Matrix.mul_diagonal]
  have hsol_t : ∀ t : ℝ,
      ((Uᴴ * η * U) n n + ((Rm1.eval (E n) / R0.eval (E n) : ℝ) : ℂ)) *
        (1 - (-(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
          (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
          ((ap n : ℂ) - (am n : ℂ))) = 0 := by
    intro t
    have h1 := congr_arg (fun M : OpMat N ↦ (Uᴴ * M * U) n n)
      (heisenberg_exp_solution hU_left hU_right hHU htwocom hsum hprod hr0 hne t)
    rw [hsand t] at h1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply,
      Matrix.sub_apply] at h1
    simp only [hmid, hL_diag, zero_mul, zero_sub, basis_inner_spectralOp hU_left, ↓reduceIte] at h1
    linear_combination h1
  have hex_t : ∃ t : ℝ,
      1 - (-(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
        (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))) /
        ((ap n : ℂ) - (am n : ℂ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hconst : ∀ t : ℝ,
        -(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
          (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ)) =
          (ap n : ℂ) - (am n : ℂ) := by
      intro t
      have ht := hall t
      rw [sub_eq_zero] at ht
      have hneC : (ap n : ℂ) - (am n : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (hne n)
      have hdiv := (div_eq_iff hneC).mp ht.symm
      rw [one_mul] at hdiv
      exact hdiv
    let φ : ℝ → ℂ := fun t ↦
      -(am n : ℂ) * Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ)) +
        (ap n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ))
    have hφ : φ = fun _ ↦ (ap n : ℂ) - (am n : ℂ) := funext hconst
    have hderiv0 : ∀ t : ℝ, HasDerivAt φ 0 t := by
      intro t
      rw [hφ]
      exact hasDerivAt_const t _
    have hderiv1 : ∀ t : ℝ, HasDerivAt φ
        (-(am n : ℂ) * (Complex.I * (ap n : ℂ) *
            Complex.exp (Complex.I * (ap n : ℂ) * (t : ℂ))) +
          (ap n : ℂ) * (Complex.I * (am n : ℂ) *
            Complex.exp (Complex.I * (am n : ℂ) * (t : ℂ)))) t :=
      fun t ↦ ((hasDerivAt_cexp_i_mul (ap n) t).const_mul (-(am n : ℂ))).add
        ((hasDerivAt_cexp_i_mul (am n) t).const_mul (ap n : ℂ))
    let t₀ : ℝ := Real.pi / (ap n - am n)
    have hzero := (hderiv1 t₀).unique (hderiv0 t₀)
    have hapm : ap n * am n ≠ 0 := by
      rw [hprod n]
      exact neg_ne_zero.mpr (hr0 n)
    have hapamC : (Complex.I * (ap n : ℂ) * (am n : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hapm)
      · exact Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hapm)
    have hfac : -(am n : ℂ) * (Complex.I * (ap n : ℂ) *
          Complex.exp (Complex.I * (ap n : ℂ) * (t₀ : ℂ))) +
          (ap n : ℂ) * (Complex.I * (am n : ℂ) * Complex.exp (Complex.I * (am n : ℂ) * (t₀ : ℂ))) =
        (Complex.I * (ap n : ℂ) * (am n : ℂ)) *
          (Complex.exp (Complex.I * (am n : ℂ) * (t₀ : ℂ)) -
            Complex.exp (Complex.I * (ap n : ℂ) * (t₀ : ℂ))) := by ring
    rw [hfac, mul_eq_zero] at hzero
    rcases hzero with h0 | hdiff_exp
    · exact hapamC h0
    · have hexp_pi : Complex.exp (Complex.I * (ap n : ℂ) * (t₀ : ℂ)) =
          -Complex.exp (Complex.I * (am n : ℂ) * (t₀ : ℂ)) := by
        have harg : Complex.I * (ap n : ℂ) * (t₀ : ℂ) =
            Complex.I * (am n : ℂ) * (t₀ : ℂ) + Real.pi * Complex.I := by
          have hsubR : ap n - am n ≠ 0 := sub_ne_zero.mpr (hne n)
          simp only [t₀, Complex.ofReal_div, Complex.ofReal_sub]
          field_simp [show (ap n : ℂ) - (am n : ℂ) ≠ 0 from by exact_mod_cast hsubR]
          ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [hexp_pi, sub_neg_eq_add, ← two_mul, mul_eq_zero] at hdiff_exp
      rcases hdiff_exp with h2 | hexp0
      · norm_num at h2
      · exact Complex.exp_ne_zero _ hexp0
  rcases hex_t with ⟨t, ht⟩
  have hz := (mul_eq_zero.mp (hsol_t t)).resolve_right ht
  exact eq_neg_of_add_eq_zero_left hz

end HeisenbergSolution

end

end Papers.arxiv_2403_06391

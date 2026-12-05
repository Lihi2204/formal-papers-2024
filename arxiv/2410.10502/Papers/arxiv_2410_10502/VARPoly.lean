module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Determinantal Stability, Impulse Response, and Power Series Identities for VAR(p)

Formalizes the polynomial lag operator, determinantal stability criterion, recursive impulse
response function, exponential decay, and `Φ(1) = A(1)⁻¹` identity for `VAR(p)` models from
`arXiv:2410.10502v1` (`Sections/02-preliminaries.tex` and `appendices/B-svar-properties.tex` §B.1):

1. **Determinantal stability (`eq:determinantal`)**: `lagSum`, `lagOne`, `evalLagMatrix`,
   `lagPolyMat`, `detPoly`, `VectorAR.IsStable`, and invertibility of `A(1) = I - ∑ A_k`.
2. **Impulse response function (`eq:recursive_calcultation_phi`) and power series bridge**:
   `VectorAR.irf`, left-multiplication recurrence (`irf_eq_sum_left`), formal series inverses
   (`irfSeries_mul_lagSeries`), and `irfSeries V i j * V.detPoly = V.lagPolyMat.adjugate i j`.
3. **Exponential decay and `Φ(1) = A(1)⁻¹` (`eq:phi1a1`)**: root splitting of `V.detPoly`,
   geometric entry and operator-norm decay `|(V.irf l) i j| ≤ C * ρ ^ l` (`ρ < 1`),
   summability, and `∑' l, V.irf l = V.lagOne⁻¹`.

## Main declarations

- `Papers.arxiv_2410_10502.VectorAR.lagSum`, `Papers.arxiv_2410_10502.VectorAR.lagOne`
- `Papers.arxiv_2410_10502.VectorAR.evalLagMatrix`, `Papers.arxiv_2410_10502.VectorAR.detPoly`
- `Papers.arxiv_2410_10502.VectorAR.IsStable`,
  `Papers.arxiv_2410_10502.VectorAR.IsStable.isUnit_det_lagOne`
- `Papers.arxiv_2410_10502.VectorAR.irf`, `Papers.arxiv_2410_10502.VectorAR.irfSeries`
- `Papers.arxiv_2410_10502.VectorAR.IsStable.exists_irf_norm_bound`,
  `Papers.arxiv_2410_10502.VectorAR.IsStable.tsum_irf_eq_lagOne_inv`

## Source correspondence

- `appendices/B-svar-properties.tex`: Section B.1.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2410_10502

private lemma hasSum_ite_sub {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : ℕ → E} {s : E} (k : ℕ) (hf : HasSum f s) :
    HasSum (fun l : ℕ ↦ if k + 1 ≤ l + 1 then f (l + 1 - (k + 1)) else 0) s := by
  let g : ℕ → E := fun l ↦ if k ≤ l then f (l - k) else 0
  have h0 : ∑ i ∈ Finset.range k, g i = 0 := Finset.sum_eq_zero fun i hi ↦
    ite_eq_right_iff.mpr fun hik ↦ absurd hik (not_le.mpr (Finset.mem_range.mp hi))
  have hg : HasSum g s := by
    rw [← hasSum_nat_add_iff' k, h0, sub_zero]
    exact hf.congr_fun fun n ↦ by simp [g]
  refine hg.congr_fun fun l ↦ ?_
  by_cases hkl : k ≤ l
  · simp [g, hkl, Nat.succ_le_succ hkl, (show l + 1 - (k + 1) = l - k by omega)]
  · simp [g, hkl, (show ¬ k + 1 ≤ l + 1 by omega)]

/-! ### 1. Determinantal Stability and `A(1)` Invertibility -/

section Determinantal
variable {ι : Type*}

/-- Sum of autoregressive lag matrices `A_1 + ... + A_p` of a `VAR(p)` model. -/
def VectorAR.lagSum {p : ℕ} (V : VectorAR ι p) : Matrix ι ι ℝ := ∑ k : Fin p, V.lag k

lemma VectorAR.lagSum_def {p : ℕ} (V : VectorAR ι p) : V.lagSum = ∑ k : Fin p, V.lag k := rfl

@[simp] lemma VectorAR.lagSum_apply {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.lagSum i j = ∑ k : Fin p, V.lag k i j := by simp [VectorAR.lagSum, Matrix.sum_apply]

/-- Evaluated lag operator matrix `A(1) = I - (A_1 + ... + A_p)`. -/
def VectorAR.lagOne [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) : Matrix ι ι ℝ := 1 - V.lagSum

lemma VectorAR.lagOne_def [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.lagOne = 1 - V.lagSum := rfl

@[simp] lemma VectorAR.lagOne_apply [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.lagOne i j = (if i = j then 1 else 0) - V.lagSum i j := by
  simp [VectorAR.lagOne, Matrix.one_apply]

/-- Complex characteristic lag matrix `A(z) = I - ∑_{k=1}^p z^k A_k` (`eq:determinantal`). -/
def VectorAR.evalLagMatrix [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) (z : ℂ) : Matrix ι ι ℂ :=
  1 - ∑ k : Fin p, z ^ ((k : ℕ) + 1) • (V.lag k).map Complex.ofReal

lemma VectorAR.evalLagMatrix_def [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) (z : ℂ) :
    V.evalLagMatrix z = 1 - ∑ k : Fin p, z ^ ((k : ℕ) + 1) • (V.lag k).map Complex.ofReal :=
  rfl

@[simp] lemma VectorAR.evalLagMatrix_apply [DecidableEq ι] {p : ℕ} (V : VectorAR ι p)
    (z : ℂ) (i j : ι) : V.evalLagMatrix z i j = (if i = j then (1 : ℂ) else 0) -
      ∑ k : Fin p, z ^ ((k : ℕ) + 1) * (V.lag k i j : ℂ) := by
  simp [VectorAR.evalLagMatrix, Matrix.one_apply, Matrix.sum_apply]

@[simp] lemma VectorAR.evalLagMatrix_zero [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.evalLagMatrix 0 = 1 := by ext i j; simp [Matrix.one_apply]

lemma VectorAR.evalLagMatrix_one [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.evalLagMatrix 1 = V.lagOne.map Complex.ofReal := by
  ext i j
  simp only [VectorAR.evalLagMatrix_apply, one_pow, one_mul, Matrix.map_apply,
    VectorAR.lagOne_apply, VectorAR.lagSum_apply, Complex.ofReal_sub, Complex.ofReal_sum]
  split_ifs <;> simp

/-- Polynomial lag matrix `I - ∑_{k=1}^p X^k A_k` over `ℂ[X]`. -/
def VectorAR.lagPolyMat [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    Matrix ι ι (Polynomial ℂ) :=
  1 - ∑ k : Fin p, (Polynomial.X : Polynomial ℂ) ^ ((k : ℕ) + 1) •
    (V.lag k).map fun r : ℝ ↦ Polynomial.C (r : ℂ)

lemma VectorAR.lagPolyMat_def [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.lagPolyMat = 1 - ∑ k : Fin p, (Polynomial.X : Polynomial ℂ) ^ ((k : ℕ) + 1) •
      (V.lag k).map fun r : ℝ ↦ Polynomial.C (r : ℂ) := rfl

@[simp] lemma VectorAR.lagPolyMat_apply [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.lagPolyMat i j = (if i = j then (1 : Polynomial ℂ) else 0) -
      ∑ k : Fin p, Polynomial.X ^ ((k : ℕ) + 1) * Polynomial.C (V.lag k i j : ℂ) := by
  simp [VectorAR.lagPolyMat, Matrix.one_apply, Matrix.sum_apply]

lemma VectorAR.lagPolyMat_map_evalRingHom [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) (z : ℂ) :
    V.lagPolyMat.map (Polynomial.evalRingHom z) = V.evalLagMatrix z := by
  ext i j
  simp only [Matrix.map_apply, VectorAR.lagPolyMat_apply, VectorAR.evalLagMatrix_apply, map_sub,
    map_sum, map_mul, map_pow]
  split_ifs <;> simp

/-- Determinantal polynomial `det (I - ∑_{k=1}^p X^k A_k)` of a `VAR(p)` model. -/
def VectorAR.detPoly [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) : Polynomial ℂ :=
  V.lagPolyMat.det

lemma VectorAR.detPoly_def [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.detPoly = V.lagPolyMat.det := rfl

/-- Evaluating `V.detPoly` at `z` equals `det (V.evalLagMatrix z)`. -/
@[simp] theorem VectorAR.eval_detPoly [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) (z : ℂ) : V.detPoly.eval z = (V.evalLagMatrix z).det := by
  rw [VectorAR.detPoly_def, ← V.lagPolyMat_map_evalRingHom z]
  change (Polynomial.evalRingHom z) V.lagPolyMat.det = _; rw [RingHom.map_det]; rfl

/-- Constant evaluation `V.detPoly.eval 0 = 1`. -/
theorem VectorAR.detPoly_eval_zero [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) : V.detPoly.eval 0 = 1 := by simp

/-- The determinantal polynomial of any `VAR(p)` model is nonzero. -/
theorem VectorAR.detPoly_ne_zero [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) : V.detPoly ≠ 0 := fun h0 ↦ by
  have h1 := V.detPoly_eval_zero; simp [h0] at h1

/-- Stability condition (`eq:determinantal`): `det(I - A_1 z - ... - A_p z^p) ≠ 0` for all
`z ∈ ℂ` with `‖z‖ ≤ 1`. -/
def VectorAR.IsStable [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → (V.evalLagMatrix z).det ≠ 0

lemma VectorAR.isStable_def [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.IsStable = ∀ z : ℂ, ‖z‖ ≤ 1 → (V.evalLagMatrix z).det ≠ 0 := rfl

lemma VectorAR.isStable_iff [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.IsStable ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → (V.evalLagMatrix z).det ≠ 0 := Iff.rfl

/-- Stability in terms of nonvanishing of `V.detPoly` on the closed unit disk. -/
theorem VectorAR.isStable_iff_detPoly [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p) :
    V.IsStable ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → V.detPoly.eval z ≠ 0 := by simp [VectorAR.isStable_iff]

/-- Every stable `VAR(p)` model has invertible `A(1) = I - ∑ A_k`. -/
theorem VectorAR.IsStable.isUnit_det_lagOne [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : VectorAR ι p} (hV : V.IsStable) : IsUnit V.lagOne.det := by
  have h1 : (V.evalLagMatrix 1).det ≠ 0 := hV 1 (by simp)
  have hc : Complex.ofRealHom V.lagOne.det = (V.evalLagMatrix 1).det := by
    rw [RingHom.map_det, V.evalLagMatrix_one]; rfl
  rw [← hc] at h1; exact Ne.isUnit fun hd ↦ h1 (by simp [hd])

end Determinantal

/-! ### 2. Impulse Response Function and Power Series Bridge -/

section ImpulseResponse
variable {ι : Type*} [DecidableEq ι]

/-- Formal matrix polynomial `A(X) = I - ∑_{k=1}^p A_k X^k` embedded in `Matrix ι ι ℂ⟦X⟧`. -/
def VectorAR.lagSeries {p : ℕ} (V : VectorAR ι p) : Matrix ι ι (PowerSeries ℂ) :=
  V.lagPolyMat.map Polynomial.coeToPowerSeries.ringHom

lemma VectorAR.lagSeries_apply {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.lagSeries i j = (if i = j then (1 : PowerSeries ℂ) else 0) -
      ∑ k : Fin p, PowerSeries.X ^ ((k : ℕ) + 1) * PowerSeries.C (V.lag k i j : ℂ) := by
  simp only [VectorAR.lagSeries, Matrix.map_apply, VectorAR.lagPolyMat_apply, map_sub, map_sum,
    map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
    Polynomial.coe_C]
  split_ifs <;> simp

private lemma coeff_mul_lagSeries_entry {p : ℕ} (V : VectorAR ι p) (f : PowerSeries ℂ)
    (m j : ι) (l : ℕ) : PowerSeries.coeff l (f * V.lagSeries m j) =
      (if m = j then PowerSeries.coeff l f else 0) - ∑ k : Fin p, if (k : ℕ) + 1 ≤ l then
        PowerSeries.coeff (l - ((k : ℕ) + 1)) f * (V.lag k m j : ℂ) else 0 := by
  rw [V.lagSeries_apply, mul_sub, map_sub]; congr 1
  · split_ifs <;> simp
  · rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow']; split_ifs <;> simp

private lemma coeff_lagSeries_mul_entry {p : ℕ} (V : VectorAR ι p) (f : PowerSeries ℂ)
    (i m : ι) (l : ℕ) : PowerSeries.coeff l (V.lagSeries i m * f) =
      (if i = m then PowerSeries.coeff l f else 0) - ∑ k : Fin p, if (k : ℕ) + 1 ≤ l then
        (V.lag k i m : ℂ) * PowerSeries.coeff (l - ((k : ℕ) + 1)) f else 0 := by
  rw [V.lagSeries_apply, sub_mul, map_sub]; congr 1
  · split_ifs <;> simp
  · rw [Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp

variable [Fintype ι]

/-- Impulse response matrices `Φ_l` (`eq:recursive_calcultation_phi`):
`Φ_0 = I` and `Φ_l = ∑_{k=1}^p 1_{k ≤ l} Φ_{l-k} A_k`. -/
def VectorAR.irf {p : ℕ} (V : VectorAR ι p) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | l + 1 => ∑ k : Fin p,
      if (k : ℕ) + 1 ≤ l + 1 then V.irf (l + 1 - ((k : ℕ) + 1)) * V.lag k else 0

@[simp] theorem VectorAR.irf_zero {p : ℕ} (V : VectorAR ι p) : V.irf 0 = 1 := by rw [VectorAR.irf]

/-- Recursive formula for the `(l + 1)`-step impulse response matrix `Φ_{l+1}`. -/
theorem VectorAR.irf_succ {p : ℕ} (V : VectorAR ι p) (l : ℕ) : V.irf (l + 1) = ∑ k : Fin p,
    if (k : ℕ) + 1 ≤ l + 1 then V.irf (l + 1 - ((k : ℕ) + 1)) * V.lag k else 0 := by
  rw [VectorAR.irf]

/-- Formal matrix power series `Φ(X) = ∑_{l=0}^∞ Φ_l X^l` over `ℂ`. -/
def VectorAR.irfSeries {p : ℕ} (V : VectorAR ι p) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun l ↦ (V.irf l i j : ℂ)

@[simp] lemma VectorAR.irfSeries_coeff {p : ℕ} (V : VectorAR ι p) (i j : ι) (l : ℕ) :
    PowerSeries.coeff l (V.irfSeries i j) = (V.irf l i j : ℂ) := by simp [VectorAR.irfSeries]

/-- Right matrix inverse identity `Φ(X) * A(X) = I` in `Matrix ι ι ℂ⟦X⟧`. -/
theorem VectorAR.irfSeries_mul_lagSeries {p : ℕ} (V : VectorAR ι p) :
    V.irfSeries * V.lagSeries = 1 := by
  ext i j l
  simp only [Matrix.mul_apply, map_sum, coeff_mul_lagSeries_entry, VectorAR.irfSeries_coeff,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  have hone : PowerSeries.coeff l ((1 : Matrix ι ι (PowerSeries ℂ)) i j) =
      if l = 0 then (if i = j then (1 : ℂ) else 0) else 0 := by
    by_cases hij : i = j
    · subst hij; simp [PowerSeries.coeff_one]
    · simp [hij]
  rw [hone]; cases l with
  | zero =>
    have hz : (∑ x : Fin p, ∑ m : ι, if (x : ℕ) + 1 ≤ 0 then
        (V.irf (0 - ((x : ℕ) + 1)) i m : ℂ) * (V.lag x m j : ℂ) else 0) = 0 := by simp
    simp only [↓reduceIte, hz, sub_zero, VectorAR.irf_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_eq_zero, V.irf_succ n, Matrix.sum_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp [Matrix.mul_apply]

/-- Left matrix inverse identity `A(X) * Φ(X) = I` in `Matrix ι ι ℂ⟦X⟧`. -/
theorem VectorAR.lagSeries_mul_irfSeries {p : ℕ} (V : VectorAR ι p) :
    V.lagSeries * V.irfSeries = 1 := mul_eq_one_comm.mp V.irfSeries_mul_lagSeries

/-- Left-multiplication recurrence (`A(L) * Φ(L) = I`):
`Φ_l = ∑_{k=1}^p 1_{k ≤ l} A_k Φ_{l-k}` for all `l ≥ 1`. -/
theorem VectorAR.irf_eq_sum_left {p : ℕ} (V : VectorAR ι p) {l : ℕ} (hl : 1 ≤ l) : V.irf l =
    ∑ k : Fin p, if (k : ℕ) + 1 ≤ l then V.lag k * V.irf (l - ((k : ℕ) + 1)) else 0 := by
  ext i j; apply Complex.ofReal_injective
  have hmat := congrArg (fun M : Matrix ι ι (PowerSeries ℂ) ↦ PowerSeries.coeff l (M i j))
    V.lagSeries_mul_irfSeries
  have h1 : PowerSeries.coeff l ((1 : Matrix ι ι (PowerSeries ℂ)) i j) = 0 := by
    have hl0 : l ≠ 0 := by omega
    by_cases hij : i = j
    · subst hij; simp [PowerSeries.coeff_one, hl0]
    · simp [hij]
  rw [h1] at hmat
  simp only [Matrix.mul_apply, map_sum, coeff_lagSeries_mul_entry, VectorAR.irfSeries_coeff,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmat
  rw [Finset.sum_comm] at hmat; rw [eq_of_sub_eq_zero hmat]
  simp only [Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp [Matrix.mul_apply]

/-- Entrywise polynomial-adjugate power series identity:
`Φ_{i,j}(X) * det A(X) = adj(A(X))_{i,j}` in `ℂ⟦X⟧`. -/
theorem VectorAR.irfSeries_mul_detPoly {p : ℕ} (V : VectorAR ι p) (i j : ι) :
    V.irfSeries i j * (V.detPoly : PowerSeries ℂ) =
      ((V.lagPolyMat.adjugate i j : Polynomial ℂ) : PowerSeries ℂ) := by
  have hdet : V.lagSeries.det = (V.detPoly : PowerSeries ℂ) := by
    change (Polynomial.coeToPowerSeries.ringHom.mapMatrix V.lagPolyMat).det =
      Polynomial.coeToPowerSeries.ringHom V.lagPolyMat.det
    rw [RingHom.map_det]
  have hmul : V.irfSeries * ((V.detPoly : PowerSeries ℂ) • (1 : Matrix ι ι (PowerSeries ℂ))) =
      V.lagSeries.adjugate := by
    rw [← hdet, ← Matrix.mul_adjugate, ← Matrix.mul_assoc, V.irfSeries_mul_lagSeries,
      Matrix.one_mul]
  rw [Matrix.mul_smul, Matrix.mul_one] at hmul
  have hentry := congrArg (fun M : Matrix ι ι (PowerSeries ℂ) ↦ M i j) hmul
  simp only [Matrix.smul_apply, smul_eq_mul, mul_comm (V.detPoly : PowerSeries ℂ)] at hentry
  rw [hentry]
  change (Polynomial.coeToPowerSeries.ringHom.mapMatrix V.lagPolyMat).adjugate i j =
    (Polynomial.coeToPowerSeries.ringHom.mapMatrix V.lagPolyMat.adjugate) i j
  rw [RingHom.map_adjugate]

end ImpulseResponse

/-! ### 3. Exponential Decay of `Φ_l` and `Φ(1) = A(1)⁻¹` -/

section ExponentialDecay

private lemma polynomial_eq_prod_one_sub_inv_X_of_eval_zero
    {P : Polynomial ℂ} (heval0 : P.eval 0 = 1) (hroots : ∀ r ∈ P.roots, r ≠ 0) :
    (P : PowerSeries ℂ) =
      (P.roots.map fun r ↦ (1 : PowerSeries ℂ) - PowerSeries.C r⁻¹ * PowerSeries.X).prod := by
  have hprod := (IsAlgClosed.splits P).eq_prod_roots
  have hmap : (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r) =
      P.roots.map fun r ↦ Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X) :=
    Multiset.map_congr rfl fun r hr ↦ by
      simp only [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul,
        mul_inv_cancel₀ (hroots r hr), Polynomial.C_neg, Polynomial.C_1]; ring
  have hC : (P.roots.map fun r ↦ Polynomial.C (-r)) =
      (P.roots.map fun r ↦ -r).map Polynomial.C := by simp
  rw [hmap, Multiset.prod_map_mul, hC, ← map_multiset_prod Polynomial.C] at hprod
  have hconst : P.leadingCoeff * (P.roots.map fun r ↦ -r).prod = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hprod
    rw [heval0, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_multiset_prod] at h0
    simpa [Multiset.map_map] using h0.symm
  have hP : P =
      (P.roots.map fun r ↦ (1 : Polynomial ℂ) - Polynomial.C r⁻¹ * Polynomial.X).prod := by
    nth_rw 1 [hprod]; rw [← mul_assoc, ← Polynomial.C_mul, hconst, Polynomial.C_1, one_mul]
  conv_lhs => rw [hP]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)

private lemma inv_one_sub_mul_one_sub (a : ℂ) :
    (PowerSeries.mk fun n : ℕ ↦ a ^ n) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]; cases n with
  | zero => simp [← mul_assoc]
  | succ m =>
    rw [← mul_assoc, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow']
    simp [PowerSeries.coeff_mul_C, pow_succ]

private lemma coeff_norm_bound_poly (Q : Polynomial ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n (Q : PowerSeries ℂ)‖ ≤ C * ρ ^ n := by
  let S : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpow0 : 0 < ρ ^ Q.natDegree := pow_pos hρ0 _
  refine ⟨S / ρ ^ Q.natDegree, div_nonneg hS0 hpow0.le, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]; by_cases hn : n ≤ Q.natDegree
  · calc ‖Q.coeff n‖
        ≤ S := Finset.single_le_sum (fun j _ ↦ norm_nonneg (Q.coeff j))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      _ = (S / ρ ^ Q.natDegree) * ρ ^ Q.natDegree := by field_simp [hpow0.ne']
      _ ≤ (S / ρ ^ Q.natDegree) * ρ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 hn) (div_nonneg hS0 hpow0.le)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hn), norm_zero]; positivity

private lemma coeff_norm_bound_mul_geom {h : PowerSeries ℂ} {C m ρ : ℝ}
    (hC : 0 ≤ C) (hm0 : 0 ≤ m) (hmρ : m < ρ) (hρ0 : 0 < ρ)
    (hh : ∀ n : ℕ, ‖PowerSeries.coeff n h‖ ≤ C * ρ ^ n) {a : ℂ} (ha : ‖a‖ ≤ m) :
    ∀ n : ℕ, ‖PowerSeries.coeff n (h * PowerSeries.mk fun k : ℕ ↦ a ^ k)‖ ≤
      (C * (1 - m / ρ)⁻¹) * ρ ^ n := by
  intro n; rw [PowerSeries.coeff_mul]
  have hratio_lt : m / ρ < 1 := (div_lt_one hρ0).mpr hmρ
  calc ‖∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (PowerSeries.mk fun k : ℕ ↦ a ^ k)‖
      ≤ ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 h‖ * ‖a‖ ^ p.2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by simp)
    _ ≤ ∑ p ∈ Finset.antidiagonal n, (C * ρ ^ p.1) * m ^ p.2 :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul (hh p.1)
          (pow_le_pow_left₀ (norm_nonneg a) ha p.2) (by positivity) (by positivity)
    _ = C * ρ ^ n * ∑ p ∈ Finset.antidiagonal n, (m / ρ) ^ p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hm_eq : m ^ p.2 = ρ ^ p.2 * (m / ρ) ^ p.2 := by
          rw [← mul_pow, mul_div_cancel₀ _ hρ0.ne']
        rw [hm_eq, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring
    _ ≤ C * ρ ^ n * (1 - m / ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ y ↦ (m / ρ) ^ y)]
        have hrev : (∑ k ∈ Finset.range (n + 1), (m / ρ) ^ (n - k)) =
            ∑ j ∈ Finset.range (n + 1), (m / ρ) ^ j := by
          simpa using Finset.sum_range_reflect (fun j ↦ (m / ρ) ^ j) (n + 1)
        rw [hrev, geom_sum_eq hratio_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg (div_nonneg hm0 hρ0.le) (n + 1)]) (sub_pos.mpr hratio_lt).le
    _ = (C * (1 - m / ρ)⁻¹) * ρ ^ n := by ring

private lemma coeff_norm_bound_prod_geom {Q : Polynomial ℂ} (R : Multiset ℂ)
    {m ρ : ℝ} (hm0 : 0 ≤ m) (hmρ : m < ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hR : ∀ r ∈ R, ‖r⁻¹‖ ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n
      ((Q : PowerSeries ℂ) * (R.map fun r ↦ PowerSeries.mk fun k : ℕ ↦ r⁻¹ ^ k).prod)‖ ≤
        C * ρ ^ n := by
  induction R using Multiset.induction_on with
  | empty => simpa using coeff_norm_bound_poly Q hρ0 hρ1
  | cons a s ih =>
    obtain ⟨C₀, hC₀, hbd₀⟩ := ih fun r hr ↦ hR r (Multiset.mem_cons_of_mem hr)
    have hinv : 0 ≤ (1 - m / ρ)⁻¹ := (inv_pos.mpr (sub_pos.mpr ((div_lt_one hρ0).mpr hmρ))).le
    refine ⟨C₀ * (1 - m / ρ)⁻¹, mul_nonneg hC₀ hinv, fun n ↦ ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_comm (PowerSeries.mk fun k : ℕ ↦ a⁻¹ ^ k), ← mul_assoc]
    exact coeff_norm_bound_mul_geom hC₀ hm0 hmρ hρ0 hbd₀ (hR a (Multiset.mem_cons_self a s)) n

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential decay of the impulse response matrices (`|Φ_l[i, j]| ≤ C * ρ ^ l` with
`0 ≤ ρ < 1`) for any stable `VAR(p)` model. -/
theorem VectorAR.IsStable.exists_irf_norm_bound {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable) :
    ∃ (C : ℝ) (ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ l i j, |(V.irf l) i j| ≤ C * ρ ^ l := by
  have hroot_gt : ∀ r ∈ V.detPoly.roots, 1 < ‖r‖ := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact (V.isStable_iff_detPoly.mp hV r hle) (Polynomial.isRoot_of_mem_roots hr)
  have hroot_ne : ∀ r ∈ V.detPoly.roots, r ≠ 0 := fun r hr h0 ↦ by
    have := hroot_gt r hr; rw [h0, norm_zero] at this; linarith
  let mNN : ℝ≥0 := V.detPoly.roots.toFinset.sup fun r : ℂ ↦ ‖r‖₊⁻¹
  have hmNN_lt : mNN < 1 := (Finset.sup_lt_iff zero_lt_one).mpr fun r hr ↦
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hroot_gt r (Multiset.mem_toFinset.mp hr))
  let m : ℝ := (mNN : ℝ)
  let ρ : ℝ := (m + 1) / 2
  have hmρ : m < ρ := by dsimp [ρ]; linarith [show m < 1 from hmNN_lt]
  have hρ0 : 0 < ρ := lt_of_le_of_lt mNN.coe_nonneg hmρ
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [show m < 1 from hmNN_lt]
  have hR : ∀ r ∈ V.detPoly.roots, ‖r⁻¹‖ ≤ m := fun r hr ↦ by
    rw [norm_inv]; exact_mod_cast Finset.le_sup (f := fun x : ℂ ↦ ‖x‖₊⁻¹)
      (Multiset.mem_toFinset.mpr hr)
  have hinv_prod : (V.detPoly.roots.map fun r ↦ PowerSeries.mk fun k : ℕ ↦ r⁻¹ ^ k).prod *
      (V.detPoly : PowerSeries ℂ) = 1 := by
    rw [polynomial_eq_prod_one_sub_inv_X_of_eval_zero V.detPoly_eval_zero hroot_ne,
      ← Multiset.prod_map_mul]
    exact Multiset.prod_eq_one fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩; exact inv_one_sub_mul_one_sub r⁻¹
  have hentry (i j : ι) : ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ l : ℕ, |(V.irf l) i j| ≤ Cij * ρ ^ l := by
    obtain ⟨Cij, hCij, hbd⟩ := coeff_norm_bound_prod_geom (Q := V.lagPolyMat.adjugate i j)
      V.detPoly.roots mNN.coe_nonneg hmρ hρ0 hρ1.le hR
    refine ⟨Cij, hCij, fun l ↦ ?_⟩
    have hirf : V.irfSeries i j = ((V.lagPolyMat.adjugate i j : Polynomial ℂ) : PowerSeries ℂ) *
        (V.detPoly.roots.map fun r ↦ PowerSeries.mk fun k : ℕ ↦ r⁻¹ ^ k).prod := by
      calc V.irfSeries i j = (V.irfSeries i j * (V.detPoly : PowerSeries ℂ)) *
            (V.detPoly.roots.map fun r ↦ PowerSeries.mk fun k : ℕ ↦ r⁻¹ ^ k).prod := by
              rw [mul_assoc, mul_comm (V.detPoly : PowerSeries ℂ), hinv_prod, mul_one]
        _ = _ := by rw [V.irfSeries_mul_detPoly]
    have h := hbd l
    rwa [← hirf, VectorAR.irfSeries_coeff, Complex.norm_real, Real.norm_eq_abs] at h
  choose Cij hCij0 hCij using hentry
  refine ⟨∑ i : ι, ∑ j : ι, Cij i j, ρ,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCij0 i j, hρ0.le, hρ1,
    fun l i j ↦ (hCij i j l).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le l))⟩
  exact (Finset.single_le_sum (fun j' _ ↦ hCij0 i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCij0 i' j')
      (Finset.mem_univ i))

private lemma toEuclideanLin_opNorm_le_of_entry_bound (A : Matrix ι ι ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j : ι, |A i j| ≤ B) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ (Fintype.card ι : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq]
  have hrow (i : ι) : ‖(A.toEuclideanLin x) i‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * B ^ 2 * ∑ j : ι, ‖x j‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]; simp only [Matrix.mulVec, dotProduct]
    have hsumA : (∑ j : ι, A i j ^ 2) ≤ (Fintype.card ι : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp (hA i j)).1 (abs_le.mp (hA i j)).2).trans_eq
        (by simp)
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j ↦ A i j) (fun j ↦ x j)).trans
      (mul_le_mul hsumA (Finset.sum_le_sum fun j _ ↦ by simp) (by positivity) (by positivity))
  calc (∑ i : ι, ‖(A.toEuclideanLin x) i‖ ^ 2)
      ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * B ^ 2 * ∑ j : ι, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((Fintype.card ι : ℝ) * B * ‖x‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, EuclideanSpace.norm_sq_eq]
        ring

/-- Exponential decay of the operator norms `‖(V.irf l).toEuclideanLin.toContinuousLinearMap‖`
for any stable `VAR(p)` model. -/
theorem VectorAR.IsStable.exists_irf_toEuclideanLin_opNorm_bound {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) :
    ∃ (C : ℝ) (ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ l : ℕ, ‖(V.irf l).toEuclideanLin.toContinuousLinearMap‖ ≤ C * ρ ^ l := by
  obtain ⟨C, ρ, _, hρ0, hρ1, hbd⟩ := hV.exists_irf_norm_bound
  exact ⟨(Fintype.card ι : ℝ) * C, ρ, by positivity, hρ0, hρ1, fun l ↦
    (toEuclideanLin_opNorm_le_of_entry_bound (V.irf l) (by positivity) (hbd l)).trans_eq (by ring)⟩

/-- Entrywise summability of impulse response matrices `Φ_l` for a stable `VAR(p)`. -/
theorem VectorAR.IsStable.summable_irf_entry {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (i j : ι) : Summable fun l : ℕ ↦ V.irf l i j := by
  obtain ⟨C, ρ, _, hρ0, hρ1, hbd⟩ := hV.exists_irf_norm_bound
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C) fun l ↦ by
    simpa [Real.norm_eq_abs] using hbd l i j

/-- Operator-norm summability of `Φ_l` for a stable `VAR(p)`. -/
theorem VectorAR.IsStable.summable_irf_toEuclideanLin_opNorm {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) : Summable fun l : ℕ ↦ ‖(V.irf l).toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨C, ρ, _, hρ0, hρ1, hbd⟩ := hV.exists_irf_toEuclideanLin_opNorm_bound
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)

/-- Matrix-valued summability of `Φ_l` for a stable `VAR(p)`. -/
theorem VectorAR.IsStable.summable_irf_matrix {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable) :
    Summable fun l : ℕ ↦ V.irf l :=
  Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hV.summable_irf_entry i j

/-- Vector-valued summability of `Φ_l v` for any `v : EuclideanSpace ℝ ι`. -/
theorem VectorAR.IsStable.summable_irf_toEuclideanLin_apply {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) (v : EuclideanSpace ℝ ι) : Summable fun l : ℕ ↦ (V.irf l).toEuclideanLin v :=
  Summable.of_norm_bounded (hV.summable_irf_toEuclideanLin_opNorm.mul_right ‖v‖) fun l ↦
    (V.irf l).toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- Equation `(18)` (`eq:phi1a1`): `∑_{l=0}^∞ Φ_l = A(1)⁻¹ = (I - ∑_{k=1}^p A_k)⁻¹`. -/
theorem VectorAR.IsStable.tsum_irf_eq_lagOne_inv {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable) :
    (∑' l : ℕ, V.irf l) = V.lagOne⁻¹ := by
  let S : Matrix ι ι ℝ := ∑' l : ℕ, V.irf l
  have hs : Summable fun l : ℕ ↦ V.irf l := hV.summable_irf_matrix
  have hmul_cont (A : Matrix ι ι ℝ) : Continuous fun M : Matrix ι ι ℝ ↦ M * A :=
    (LinearMap.mk₂ ℝ (· * ·) (fun _ _ _ ↦ Matrix.add_mul _ _ _)
      (fun _ _ _ ↦ Matrix.smul_mul _ _ _) (fun _ _ _ ↦ Matrix.mul_add _ _ _)
      (fun _ _ _ ↦ Matrix.mul_smul _ _ _) |>.flip A).continuous_of_finiteDimensional
  have hshift (k : Fin p) : HasSum (fun l : ℕ ↦ if (k : ℕ) + 1 ≤ l + 1 then
      V.irf (l + 1 - ((k : ℕ) + 1)) * V.lag k else 0) (S * V.lag k) :=
    (hasSum_ite_sub (k : ℕ) (hs.hasSum.map (AddMonoidHom.mulRight (V.lag k))
      (hmul_cont (V.lag k)))).congr_fun fun l ↦ by split_ifs <;> rfl
  have hsum_succ : HasSum (fun l : ℕ ↦ V.irf (l + 1)) (∑ k : Fin p, S * V.lag k) :=
    (hasSum_sum fun k _ ↦ hshift k).congr_fun fun l ↦ V.irf_succ l
  have hS : S = 1 + ∑ k : Fin p, S * V.lag k := by
    change ∑' l : ℕ, V.irf l = _; rw [hs.tsum_eq_zero_add, V.irf_zero, hsum_succ.tsum_eq]
  have hleft : S * V.lagOne = 1 := by
    rw [VectorAR.lagOne_def, Matrix.mul_sub, Matrix.mul_one, VectorAR.lagSum_def, Matrix.mul_sum]
    nth_rw 1 [hS]; abel
  exact (Matrix.inv_eq_left_inv hleft).symm

/-- Applying the infinite sum of impulse response matrices to any `v : EuclideanSpace ℝ ι`
equals `A(1)⁻¹ v`. -/
theorem VectorAR.IsStable.tsum_irf_toEuclideanLin_apply {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) (v : EuclideanSpace ℝ ι) :
    (∑' l : ℕ, (V.irf l).toEuclideanLin v) = V.lagOne⁻¹.toEuclideanLin v := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by ext i; simp [Matrix.toLpLin_apply]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.toLpLin_apply] }
  have hhas : HasSum (fun l : ℕ ↦ (V.irf l).toEuclideanLin v)
      ((∑' l : ℕ, V.irf l).toEuclideanLin v) :=
    hV.summable_irf_matrix.hasSum.map L.toAddMonoidHom L.continuous_of_finiteDimensional
  rw [hhas.tsum_eq, hV.tsum_irf_eq_lagOne_inv]

end ExponentialDecay

end Papers.arxiv_2410_10502

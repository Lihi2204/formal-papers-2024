module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Diaz, Esmeralda Mainar, "Cauchy-type
   identities through collocation matrices", arXiv:2412.19889, https://arxiv.org/abs/2412.19889.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2412_19889.MainTheorem
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Algebraic Examples of Collocation Cauchy-Type Identities (Examples 1–5)

This module formalizes Examples 1–5 of Diaz–Mainar (`arXiv:2412.19889`), Section 2:
* Example 1 (`n = 1` Maclaurin series recovery from `\eqref{Cor}`).
* Example 2 (`g(x) = (1 - x)⁻¹`, classical Cauchy identity `\eqref{Cid}`, and the repaired
  Cauchy determinant identity).
* Example 3 (polynomial `g(x) = ∑ k ≤ m, b k * x ^ k`, sharp `m + 1 < n` vanishing, sharp
  `b_0 = 1` truncated Cauchy identity, and the `n`-monomial identity `\eqref{onepart}` via both
  Theorem 1 and direct determinant factorization).
* Example 4 (`g(x) = (1 - x^2)⁻¹`, `\eqref{Van2}`, and the even Cauchy identity `\eqref{minusx2}`).
* Example 5 (`g(x) = (1 + x^2)⁻¹`, repaired `G_λ` sign, and `\eqref{plusx2}` derived both from
  Theorem 1 and from `\eqref{minusx2}` via `a ↦ I • a`).

## Source correspondence

* Example 1: `main.tex`, lines 179–185.
* Example 2 (`\label{Cid}`): `main.tex`, lines 186–200 (with
  sign repair at line 198).
* Example 3 (`\label{onepart}`): `main.tex`, lines 203–240 (with
  sharp `m + 1 < n` repair at line 223 and `b 0 = 1` repair at line 225).
* Example 4 (`\label{minusx2}`, `\label{Van2}`): lines 247–267.
* Example 5 (`\label{plusx2}`): lines 270–286 (with `G_λ` sign repair at line 279).
-/

public section

namespace Papers.arxiv_2412_19889

open scoped BigOperators Nat Matrix

section SharedHelpers

private theorem hasSum_mul_pow_even {𝕜 : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {g : ℕ → 𝕜} {s : 𝕜} (h : HasSum g s) :
    HasSum (fun m : ℕ ↦ if Even m then g (m / 2) else 0) s := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h' ↦ by dsimp only at h'; omega
  refine (hinj.hasSum_iff ?_).mp (h.congr_fun fun k ↦ by simp)
  intro m hm
  simp only [ite_eq_right_iff]
  rintro ⟨k, rfl⟩
  exact False.elim (hm ⟨k, two_mul k⟩)

private theorem two_mul_sum_staircase' (n : ℕ) :
    2 * ∑ j : Fin n, (n - 1 - (j : ℕ)) = n * (n - 1) := by
  have hfin : ∑ j : Fin n, (n - 1 - (j : ℕ)) = ∑ i ∈ Finset.range n, i := by
    have hcongr : ∑ j : Fin n, (n - 1 - (j : ℕ)) =
        ∑ j : Fin n, ((Fin.revPerm j : Fin n) : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm]
    rw [hcongr, Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ (j : ℕ)),
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n]
  rw [hfin, mul_comm, Finset.sum_range_id_mul_two]

private theorem sum_card_Ioi_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
  have h : (∑ i : Fin n, (Finset.Ioi i).card) = ∑ i : Fin n, (n - 1 - (i : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ Fin.card_Ioi i
  have htri := two_mul_sum_staircase' n
  omega

private theorem prod_Ioi_const_mul {K : Type*} [CommMonoid K] {n : ℕ} (c : K)
    (f : Fin n → Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, c * f i j) =
      c ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

private theorem betaNumber_le_top {n : ℕ} (hn : 0 < n) (μ : YoungDiagram) (l : Fin n) :
    μ.betaNumber n l ≤ μ.rowLen 0 + (n - 1) := by
  let j0 : Fin n := ⟨0, hn⟩
  have h0 : μ.betaNumber n l ≤ μ.betaNumber n j0 :=
    (μ.strictAnti_betaNumber n).antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  have hj0 : μ.betaNumber n j0 = μ.rowLen 0 + (n - 1) := by
    rw [YoungDiagram.betaNumber_def]
    have hval : (j0 : ℕ) = 0 := rfl
    rw [hval, Nat.sub_zero]
  exact le_trans h0 (le_of_eq hj0)

end SharedHelpers

section Example1

/-- The single-row Young diagram of length `m` (empty when `m = 0`). -/
def oneRowDiagram (m : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ m) (fun _ _ _ ↦ le_rfl)

theorem oneRowDiagram_def (m : ℕ) :
    oneRowDiagram m = YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ m) (fun _ _ _ ↦ le_rfl) := by
  unfold oneRowDiagram
  rfl

@[simp]
theorem oneRowDiagram_rowLen_zero (m : ℕ) : (oneRowDiagram m).rowLen 0 = m := by
  rw [oneRowDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin 1 ↦ m) (fun _ _ _ ↦ le_rfl) 0

theorem oneRowDiagram_colLen_le (m : ℕ) : (oneRowDiagram m).colLen 0 ≤ 1 := by
  rw [oneRowDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

@[simp]
theorem oneRowDiagram_card (m : ℕ) : (oneRowDiagram m).card = m := by
  rw [oneRowDiagram_def]
  exact (YoungDiagram.card_ofRowLensFin _ _).trans (by simp)

@[simp]
theorem oneRowDiagram_betaNumber_zero (m : ℕ) : (oneRowDiagram m).betaNumber 1 0 = m := by
  rw [YoungDiagram.betaNumber_def, oneRowDiagram_rowLen_zero]
  simp

/-- Equivalence between Young diagrams with at most one row and `ℕ` via row length `0`. -/
def oneRowDiagramEquiv : {μ : YoungDiagram // μ.colLen 0 ≤ 1} ≃ ℕ where
  toFun μ := μ.1.rowLen 0
  invFun m := ⟨oneRowDiagram m, oneRowDiagram_colLen_le m⟩
  left_inv μ := by
    refine Subtype.ext ?_
    dsimp only
    rw [oneRowDiagram_def]
    have hfn : (fun _ : Fin 1 ↦ μ.1.rowLen 0) = (fun i : Fin 1 ↦ μ.1.rowLen i) :=
      funext fun i ↦ by simp [Fin.eq_zero i]
    calc YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ μ.1.rowLen 0) (fun _ _ _ ↦ le_rfl)
        = YoungDiagram.ofRowLensFin (fun i : Fin 1 ↦ μ.1.rowLen i)
            (fun _ _ h ↦ μ.1.rowLen_anti _ _ h) := by congr 1
      _ = μ.1 := YoungDiagram.ofRowLensFin_rowLen μ.1 μ.2
  right_inv m := oneRowDiagram_rowLen_zero m

@[simp]
theorem oneRowDiagramEquiv_apply (μ : {μ : YoungDiagram // μ.colLen 0 ≤ 1}) :
    oneRowDiagramEquiv μ = μ.1.rowLen 0 := by
  unfold oneRowDiagramEquiv
  rfl

@[simp]
theorem oneRowDiagramEquiv_symm_apply (m : ℕ) :
    (oneRowDiagramEquiv.symm m).1 = oneRowDiagram m := by
  unfold oneRowDiagramEquiv
  rfl

/-- Example 1 (line 182): for `n = 1` and `m = |λ|`, `C_λ = m!`. -/
@[simp]
theorem example1_hookFactorial (m : ℕ) : hookFactorial 1 (oneRowDiagram m) = m ! := by
  rw [hookFactorial_def, Fin.prod_univ_one]
  simp

/-- Example 1 (line 182): for `n = 1` and `m = |λ|`, `G_λ = g^{(m)}(0)`. -/
@[simp]
theorem example1_collocationCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) (m : ℕ) :
    collocationCoeff 1 g (oneRowDiagram m) = iteratedDeriv m g 0 := by
  rw [collocationCoeff_def, Fin.prod_univ_one]
  simp

/-- For `n = 1`, the descending Vandermonde determinant is `1`. -/
@[simp]
theorem example1_vandermondeDet {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeDet x = 1 := by
  rw [vandermondeDet_eq_prod_sub]
  simp

/-- For `n = 1`, the Schur polynomial of `oneRowDiagram m` evaluates at `x₁` to `x₁ ^ m`. -/
@[simp]
theorem example1_schurPoly_eval {R : Type*} [CommRing R] (x₁ : R) (m : ℕ) :
    MvPolynomial.eval (fun _ : Fin 1 ↦ x₁)
      (TauCeti.diagramSchurPoly 1 R (oneRowDiagram m)) = x₁ ^ m := by
  have h := diagramSchurPoly_eval_mul_vandermondeDet (R := R) (n := 1)
    (oneRowDiagram_colLen_le m) (fun _ : Fin 1 ↦ x₁)
  rw [example1_vandermondeDet, mul_one, alternant_eval_eq_det] at h
  simpa using h

/-- Example 1 (line 182): for `n = 1` and `a₁ = 1`, `det M_G(X) = g(x₁)`. -/
theorem example1_det_collocationMatrix {𝕜 : Type*} [CommRing 𝕜] (g : 𝕜 → 𝕜) (x₁ : 𝕜) :
    (collocationMatrix g (fun _ : Fin 1 ↦ (1 : 𝕜)) (fun _ : Fin 1 ↦ x₁)).det = g x₁ := by
  simp

/-- Example 1 (lines 179–185): specializing Theorem 1 to `n = 1` and `a₁ = 1` recovers the
Maclaurin series expansion `∑ m, (g^{(m)}(0) / m!) * x₁ ^ m = g(x₁)`. -/
theorem example1_maclaurin {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    {x₁ : 𝕜} (hx₁ : x₁ ∈ Metric.eball (0 : 𝕜) R) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv m g 0 / (m ! : 𝕜)) * x₁ ^ m) (g x₁) := by
  have ha : Function.Injective (fun _ : Fin 1 ↦ (1 : 𝕜)) := fun i j _ ↦ Subsingleton.elim i j
  have hx : Function.Injective (fun _ : Fin 1 ↦ x₁) := fun i j _ ↦ Subsingleton.elim i j
  have hax : ∀ i j : Fin 1, (1 : 𝕜) * x₁ ∈ Metric.eball (0 : 𝕜) R := fun _ _ ↦ by
    simpa [one_mul] using hx₁
  have hthm := cauchyTypeIdentity_restricted_of_hasFPowerSeriesOnBall hg ha hx hax
  have hback := (oneRowDiagramEquiv.symm.hasSum_iff).mpr hthm
  have hrhs : (collocationMatrix g (fun _ : Fin 1 ↦ (1 : 𝕜)) (fun _ : Fin 1 ↦ x₁)).det /
      (vandermondeDet (fun _ : Fin 1 ↦ x₁) * vandermondeDet (fun _ : Fin 1 ↦ (1 : 𝕜))) =
      g x₁ := by simp
  rw [← hrhs]
  refine hback.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, oneRowDiagramEquiv_symm_apply, example1_collocationCoeff,
    example1_hookFactorial, example1_schurPoly_eval, one_pow, mul_one]

end Example1

section Example2

/-- Power series expansion `(1 - x)⁻¹ = ∑ x ^ k` on `Metric.eball 0 1` in `ofScalars` form. -/
theorem hasFPowerSeriesOnBall_inv_one_sub' {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    HasFPowerSeriesOnBall (fun x : 𝕜 ↦ (1 - x)⁻¹)
      (FormalMultilinearSeries.ofScalars 𝕜 (fun _ ↦ (1 : 𝕜))) 0 1 := by
  simpa [formalMultilinearSeries_geometric_eq_ofScalars] using
    (hasFPowerSeriesOnBall_inv_one_sub 𝕜 𝕜)

/-- Example 2 (line 188): for `g(x) = (1 - x)⁻¹`, `G_λ = C_λ` for every Young diagram `λ`. -/
theorem collocationCoeff_inv_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (n : ℕ) (μ : YoungDiagram) :
    collocationCoeff n (fun x : 𝕜 ↦ (1 - x)⁻¹) μ = (hookFactorial n μ : 𝕜) := by
  rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have h := iteratedDeriv_zero_of_hasFPowerSeriesOnBall (𝕜 := 𝕜)
    hasFPowerSeriesOnBall_inv_one_sub' (μ.betaNumber n l)
  simpa using h

/-- First equality of `\eqref{Cid}` (Example 2, line 194) directly from Theorem 1. -/
theorem example2_cauchyIdentity_det {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : YoungDiagram ↦
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ))
      ((collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x).det /
        (vandermondeDet x * vandermondeDet a)) := by
  have hball : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) 1 := fun i j ↦ by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (hax i j)
  have hthm := cauchyTypeIdentity_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_inv_one_sub' (𝕜 := 𝕜)) ha hx hball
  refine hthm.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_inv_one_sub, div_self (hookFactorial_ne_zero n μ), one_mul]

/-- Repaired Cauchy determinant identity (line 198, including the missing sign
`(-1) ^ (n * (n - 1) / 2)` relative to the descending Vandermonde convention). -/
theorem det_cauchySubMatrix_eq_vandermonde {K : Type*} [Field K] {n : ℕ} {x y : Fin n → K}
    (hxy : ∀ i j : Fin n, x i - y j ≠ 0) :
    (Matrix.cauchySubMatrix x y).det =
      (-1 : K) ^ (n * (n - 1) / 2) * (vandermondeDet x * vandermondeDet y) /
        (∏ i : Fin n, ∏ j : Fin n, (x i - y j)) := by
  rw [Matrix.det_cauchySubMatrix hxy, vandermondeDet_eq_prod_sub, vandermondeDet_eq_prod_sub]
  congr 1
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : K) * (x i - x j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y i - y j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hsplit, prod_Ioi_const_mul, mul_assoc]

private theorem prod_Ioi_mul_eq_prod_pow_pred {K : Type*} [CommMonoid K] {n : ℕ}
    (hn : 1 ≤ n) (f : Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i * f j) = ∏ k : Fin n, f k ^ (n - 1) := by
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i * f j) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, f i) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
  have hleft : (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, f i) =
      ∏ k : Fin n, f k ^ (n - 1 - (k : ℕ)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [Finset.prod_const, Fin.card_Ioi]
  have hright : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j) = ∏ k : Fin n, f k ^ (k : ℕ) := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := Finset.Iio) fun i j ↦ by simp [and_comm]]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_const, Fin.card_Iio]
  rw [hsplit, hleft, hright, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_add]
  congr 1
  have hk : (k : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt k.isLt
  omega

private theorem det_collocationMatrix_inv_one_sub_of_ne_zero {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (a x : Fin n → 𝕜) (ha0 : ∀ j : Fin n, a j ≠ 0)
    (hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0) :
    (collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x).det *
        (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)) =
      vandermondeDet x * vandermondeDet a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vandermondeDet_eq_prod_sub]
  have hxy : ∀ i j : Fin n, x i - (a j)⁻¹ ≠ 0 := by
    intro i j h
    have hmul := congrArg (a j * ·) h
    rw [mul_sub, mul_inv_cancel₀ (ha0 j), mul_zero] at hmul
    exact hax i j (by linear_combination -hmul)
  have hmat : collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x =
      Matrix.of fun i j : Fin n ↦ (-(a j)⁻¹) * Matrix.cauchySubMatrix x (fun k ↦ (a k)⁻¹) i j := by
    ext i j
    rw [collocationMatrix_apply, Matrix.of_apply, Matrix.cauchySubMatrix_apply]
    have hden : (-(a j)) * (x i - (a j)⁻¹) = 1 - a j * x i := by
      rw [neg_mul, mul_sub, mul_inv_cancel₀ (ha0 j)]; ring
    rw [← hden, mul_inv, neg_inv]
  rw [hmat, Matrix.det_mul_row, Matrix.det_cauchySubMatrix hxy]
  have hden_eq : (∏ i : Fin n, ∏ j : Fin n, (x i - (a j)⁻¹)) =
      (∏ j : Fin n, -(a j)⁻¹) ^ n * (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)) := by
    have hterm : ∀ i j : Fin n, x i - (a j)⁻¹ = (-(a j)⁻¹) * (1 - a j * x i) := fun i j ↦ by
      rw [neg_mul, mul_sub, inv_mul_cancel_left₀ (ha0 j)]; ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_fin]
  have hnum_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * ((a i)⁻¹ - (a j)⁻¹)) =
      (vandermondeDet x * vandermondeDet a) * (∏ k : Fin n, (a k)⁻¹ ^ (n - 1)) := by
    have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * ((a i)⁻¹ - (a j)⁻¹)) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) * (a i - a j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i)⁻¹ * (a j)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hai : a i ≠ 0 := ha0 i
      have haj : a j ≠ 0 := ha0 j
      field_simp; ring
    rw [hsplit, prod_Ioi_mul_eq_prod_pow_pred hn, vandermondeDet_eq_prod_sub,
      vandermondeDet_eq_prod_sub]
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
  have hneg_pow : (∏ j : Fin n, -(a j)⁻¹) = (-1 : 𝕜) ^ n * ∏ j : Fin n, (a j)⁻¹ := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hprod_inv_ne : (∏ j : Fin n, (a j)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (ha0 j)
  have heven : (-1 : 𝕜) ^ n * ((-1 : 𝕜) ^ n) ^ n = 1 := by
    rw [← pow_mul, ← pow_add, show n + n * n = n * (n + 1) by ring]
    exact (Nat.even_mul_succ_self n).neg_one_pow
  have hpow_split : (∏ j : Fin n, (a j)⁻¹) ^ n =
      (∏ j : Fin n, (a j)⁻¹) * (∏ j : Fin n, (a j)⁻¹) ^ (n - 1) := by
    have hpow : (∏ j : Fin n, (a j)⁻¹) ^ n = (∏ j : Fin n, (a j)⁻¹) ^ (n - 1 + 1) :=
      congrArg ((∏ j : Fin n, (a j)⁻¹) ^ ·) (by omega)
    rw [hpow, pow_succ']
  have hpow_prod : (∏ k : Fin n, (a k)⁻¹ ^ (n - 1)) = (∏ j : Fin n, (a j)⁻¹) ^ (n - 1) := by
    rw [Finset.prod_pow]
  have h1prod : (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hax i j
  have h2 : (∏ j : Fin n, (a j)⁻¹) ^ (n - 1) ≠ 0 := pow_ne_zero _ hprod_inv_ne
  have hs : ((-1 : 𝕜) ^ n) ^ n * ((-1 : 𝕜) ^ n) ^ n = 1 := by
    rw [← pow_add, ← two_mul, ← pow_mul, mul_left_comm]
    exact (even_two_mul _).neg_one_pow
  have hsn_inv : (((-1 : 𝕜) ^ n) ^ n)⁻¹ = ((-1 : 𝕜) ^ n) ^ n :=
    inv_eq_of_mul_eq_one_left hs
  rw [hnum_eq, hpow_prod, hden_eq, hneg_pow, mul_pow, hpow_split]
  set V : 𝕜 := vandermondeDet x * vandermondeDet a
  set p : 𝕜 := ∏ j : Fin n, (a j)⁻¹
  set D : 𝕜 := ∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)
  set s : 𝕜 := (-1 : 𝕜) ^ n
  calc (s * p) * (V * p ^ (n - 1) / (s ^ n * (p * p ^ (n - 1)) * D)) * D
      = (s * s ^ n) * V * (p * p⁻¹) * (p ^ (n - 1) * (p ^ (n - 1))⁻¹) * (D⁻¹ * D) := by
        simp only [div_eq_mul_inv, mul_inv, hsn_inv]; ring
    _ = V := by
        rw [heven, mul_inv_cancel₀ hprod_inv_ne, mul_inv_cancel₀ h2, inv_mul_cancel₀ h1prod]
        ring

private theorem ringHom_cauchy_poly_eval {𝕜 K : Type*} [CommRing 𝕜] [Field K] {n : ℕ}
    (f : Polynomial 𝕜 →+* K) (Ap Xp : Fin n → Polynomial 𝕜)
    (hax' : ∀ i j : Fin n, 1 - f (Ap j) * f (Xp i) ≠ 0) :
    f (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase (σ i), (1 - Ap i * Xp j)) =
      (collocationMatrix (fun t : K ↦ (1 - t)⁻¹) (fun j ↦ f (Ap j)) (fun i ↦ f (Xp i))).det *
        (∏ i : Fin n, ∏ j : Fin n, (1 - f (Ap j) * f (Xp i))) ∧
      f (vandermondeDet Xp * vandermondeDet Ap) =
        vandermondeDet (fun i ↦ f (Xp i)) * vandermondeDet (fun j ↦ f (Ap j)) := by
  constructor
  · rw [Matrix.det_apply, Finset.prod_comm (f := fun i j ↦ 1 - f (Ap j) * f (Xp i)),
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
    congr 1
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcol : collocationMatrix (fun t : K ↦ (1 - t)⁻¹)
        (fun j ↦ f (Ap j)) (fun i ↦ f (Xp i)) (σ i) i =
        (1 - f (Ap i) * f (Xp (σ i)))⁻¹ := by simp
    rw [hcol, ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - f (Ap i) * f (Xp j))
      (Finset.mem_univ (σ i)), inv_mul_cancel_left₀ (hax' (σ i) i), map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [map_sub, map_one, map_mul]
  · simp only [map_mul, vandermondeDet_eq_prod_sub, map_prod]
    congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
      by simp [map_sub]

/-- Cleared-denominator Cauchy determinant identity for `(1 - a j * x i)⁻¹` over any field,
without requiring `a j ≠ 0` or `a`, `x` injective. -/
theorem det_collocationMatrix_inv_one_sub_mul_prod {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0) :
    (collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x).det *
        (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)) =
      vandermondeDet x * vandermondeDet a := by
  let Ap : Fin n → Polynomial 𝕜 := fun j ↦ Polynomial.C (a j) + Polynomial.X
  let Xp : Fin n → Polynomial 𝕜 := fun i ↦ Polynomial.C (x i)
  let P_lhs : Polynomial 𝕜 :=
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase (σ i), (1 - Ap i * Xp j)
  let P_rhs : Polynomial 𝕜 := vandermondeDet Xp * vandermondeDet Ap
  let alg : Polynomial 𝕜 →+* RatFunc 𝕜 := algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
  have hA0 : ∀ j : Fin n, alg (Ap j) ≠ 0 := fun j ↦ RatFunc.algebraMap_ne_zero fun hzero ↦ by
    have hc := congrArg (fun p : Polynomial 𝕜 ↦ p.coeff 1) hzero
    simp [Ap] at hc
  have hAX : ∀ i j : Fin n, 1 - alg (Ap j) * alg (Xp i) ≠ 0 := by
    intro i j
    have hdp : 1 - Ap j * Xp i ≠ 0 := fun hzero ↦ by
      have hev : 1 - a j * x i = 0 := by
        simpa [Ap, Xp] using congrArg (Polynomial.eval (0 : 𝕜)) hzero
      exact hax i j hev
    simpa [alg, map_sub, map_one, map_mul] using RatFunc.algebraMap_ne_zero hdp
  have hrat := det_collocationMatrix_inv_one_sub_of_ne_zero
    (fun j ↦ alg (Ap j)) (fun i ↦ alg (Xp i)) hA0 hAX
  obtain ⟨h_lhs, h_rhs⟩ := ringHom_cauchy_poly_eval alg Ap Xp hAX
  have hpoly : P_lhs = P_rhs :=
    RatFunc.algebraMap_injective 𝕜 (by change alg P_lhs = alg P_rhs; rw [h_lhs, h_rhs, hrat])
  let ev : Polynomial 𝕜 →+* 𝕜 := Polynomial.evalRingHom (0 : 𝕜)
  have hevA' : ∀ j : Fin n, ev (Ap j) = a j := fun j ↦ by simp [ev, Ap]
  have hevX' : ∀ i : Fin n, ev (Xp i) = x i := fun i ↦ by simp [ev, Xp]
  have hevA : (fun j ↦ ev (Ap j)) = a := funext hevA'
  have hevX : (fun i ↦ ev (Xp i)) = x := funext hevX'
  have hax' : ∀ i j : Fin n, 1 - ev (Ap j) * ev (Xp i) ≠ 0 := fun i j ↦ by
    simpa [ev, Ap, Xp] using hax i j
  obtain ⟨hev_lhs, hev_rhs⟩ := ringHom_cauchy_poly_eval ev Ap Xp hax'
  have hev := congrArg ev hpoly
  rw [hev_lhs, hev_rhs, hevA, hevX] at hev
  simpa only [hevA', hevX'] using hev

/-- Cauchy determinant identity in `1 - a j * x i` form over any field. -/
theorem det_collocationMatrix_inv_one_sub {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0) :
    (collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x).det =
      (vandermondeDet x * vandermondeDet a) / (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)) :=
  eq_div_of_mul_eq
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hax i j)
    (det_collocationMatrix_inv_one_sub_mul_prod a x hax)

/-- Divided Cauchy determinant identity from `\eqref{Cid}` (Example 2, line 194). -/
theorem det_collocationMatrix_inv_one_sub_div {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0) :
    (collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) a x).det /
        (vandermondeDet x * vandermondeDet a) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)⁻¹ := by
  have hvax : vandermondeDet x * vandermondeDet a ≠ 0 :=
    mul_ne_zero ((vandermondeDet_ne_zero_iff x).mpr hx) ((vandermondeDet_ne_zero_iff a).mpr ha)
  rw [det_collocationMatrix_inv_one_sub a x hax, div_div, mul_comm (∏ i, ∏ j, (1 - a j * x i)),
    ← div_div, div_self hvax, one_div]
  simp [Finset.prod_inv_distrib]

/-- Example 2 (`\eqref{Cid}`, lines 186–200): the classical Cauchy identity
`∑_λ s_λ(a) s_λ(x) = ∏_{i,j} (1 - a_j x_i)⁻¹`. -/
theorem example2_cauchyIdentity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : YoungDiagram ↦
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ))
      (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)⁻¹) := by
  have hne : ∀ i j : Fin n, 1 - a j * x i ≠ 0 := fun i j hzero ↦ by
    have hnorm := hax i j
    rw [← sub_eq_zero.mp hzero, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  rw [← det_collocationMatrix_inv_one_sub_div ha hx hne]
  exact example2_cauchyIdentity_det ha hx hax

end Example2

section Example3

/-- Power series expansion of a polynomial `g(x) = ∑ k ≤ m, b k * x ^ k` with infinite radius. -/
theorem hasFPowerSeriesOnBall_poly {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ)
    (b : ℕ → 𝕜) :
    HasFPowerSeriesOnBall (fun x : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * x ^ k)
      (FormalMultilinearSeries.ofScalars 𝕜 (fun k ↦ if k ≤ m then b k else 0)) 0 ⊤ := by
  refine hasFPowerSeriesOnBall_ofScalars WithTop.top_pos ?_ ?_
  · intro y _
    have heq : (∑ k ∈ Finset.range (m + 1), (if k ≤ m then b k else 0) * y ^ k) =
        ∑ k ∈ Finset.range (m + 1), b k * y ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [← heq]
    exact hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ by
      simp [Nat.not_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))]
  · intro r' _
    exact summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ by
      simp [Nat.not_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))]

/-- Maclaurin derivatives of a polynomial `g(x) = ∑ k ≤ m, b k * x ^ k`. -/
theorem iteratedDeriv_zero_poly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (m : ℕ) (b : ℕ → 𝕜) (k : ℕ) :
    iteratedDeriv k (fun x : 𝕜 ↦ ∑ j ∈ Finset.range (m + 1), b j * x ^ j) 0 =
      if k ≤ m then (k ! : 𝕜) * b k else 0 := by
  rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_poly m b) k]
  split_ifs <;> simp

/-- Example 3 (line 216, upper branch): when `λ_1 + n - 1 ≤ m`, `G_λ = C_λ B_λ`. -/
theorem example3_collocationCoeff_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (n m : ℕ) (b : ℕ → 𝕜) {μ : YoungDiagram} (hμ : μ.rowLen 0 + n - 1 ≤ m) :
    collocationCoeff n (fun x : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * x ^ k) μ =
      (hookFactorial n μ : 𝕜) * ∏ l : Fin n, b (μ.betaNumber n l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [collocationCoeff_def, hookFactorial_def]
  rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hl : μ.betaNumber n l ≤ m := le_trans (betaNumber_le_top hn μ l) (by omega)
  rw [iteratedDeriv_zero_poly]
  simp [hl]

/-- Example 3 (line 216, lower branch): for `1 ≤ n` and `m < λ_1 + n - 1`, `G_λ = 0`. -/
theorem example3_collocationCoeff_gt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n m : ℕ} (hn : 1 ≤ n) (b : ℕ → 𝕜) {μ : YoungDiagram} (hμ : m < μ.rowLen 0 + n - 1) :
    collocationCoeff n (fun x : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * x ^ k) μ = 0 := by
  rw [collocationCoeff_def]
  let j0 : Fin n := ⟨0, hn⟩
  have h0 : ¬ μ.betaNumber n j0 ≤ m := by
    rw [YoungDiagram.betaNumber_def]
    have hj0 : (j0 : ℕ) = 0 := rfl
    rw [hj0, Nat.sub_zero]
    omega
  refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
  rw [iteratedDeriv_zero_poly, ite_eq_right_iff.mpr fun h ↦ absurd h h0]

/-- The set of Young diagrams with at most `n` rows and `μ.rowLen 0 + n - 1 ≤ m` is finite. -/
theorem finite_boundedDiagrams (n m : ℕ) :
    {μ : YoungDiagram | μ.colLen 0 ≤ n ∧ μ.rowLen 0 + n - 1 ≤ m}.Finite := by
  have hinj : Function.Injective (fun μ : YoungDiagram ↦ μ.cells) :=
    fun _ _ h ↦ YoungDiagram.ext h
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine ((Finset.range n ×ˢ Finset.range (m + 1)).powerset.finite_toSet).subset ?_
  rintro s ⟨μ, ⟨hcol, hrow⟩, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, Finset.mem_product,
    Finset.mem_range]
  intro ⟨i, j⟩ hij
  rw [YoungDiagram.mem_cells] at hij
  have hi : i < n := lt_of_lt_of_le
    (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hij)) hcol
  have hj : j < m + 1 := by
    have hj0 : j < μ.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hij)
    omega
  exact ⟨hi, hj⟩

/-- Finite set of Young diagrams contributing to Example 3 (`colLen 0 ≤ n` and
`rowLen 0 + n - 1 ≤ m`). -/
noncomputable def boundedDiagrams (n m : ℕ) : Finset YoungDiagram :=
  (finite_boundedDiagrams n m).toFinset

@[simp]
theorem mem_boundedDiagrams_iff {n m : ℕ} {μ : YoungDiagram} :
    μ ∈ boundedDiagrams n m ↔ μ.colLen 0 ≤ n ∧ μ.rowLen 0 + n - 1 ≤ m := by
  rw [boundedDiagrams, Set.Finite.mem_toFinset]
  rfl

/-- Example 3 (line 221): bounded Cauchy-type sum for a polynomial `g(x) = ∑ k ≤ m, b k * x ^ k`. -/
theorem example3_polynomial_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] (n m : ℕ) (b : ℕ → 𝕜) {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) :
    (∑ μ ∈ boundedDiagrams n m,
        (∏ l : Fin n, b (μ.betaNumber n l)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)) =
      (collocationMatrix (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) a x).det /
        (vandermondeDet x * vandermondeDet a) := by
  let g : 𝕜 → 𝕜 := fun t ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k
  have hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) ⊤ := fun _ _ ↦ by simp
  have hthm := cauchyTypeIdentity_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_poly m b) ha hx hax
  let F : YoungDiagram → 𝕜 := fun μ ↦
    (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)
  have hsupp : ∀ μ : YoungDiagram, μ ∉ boundedDiagrams n m → F μ = 0 := by
    intro μ hμ
    rw [mem_boundedDiagrams_iff, not_and_or] at hμ
    rcases hμ with hcol | hrow
    · simp [F, diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hnot : μ.colLen 0 > 0 := by
          by_contra hle
          have h0 : μ.colLen 0 = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
          have hr0 : μ.rowLen 0 = 0 := by
            by_contra hne
            have hc := YoungDiagram.mem_iff_lt_colLen.mp
              (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
            omega
          omega
        simp [F, diagramSchurPoly_eq_zero_of_colLen_gt hnot]
      · dsimp only [F, g]
        rw [example3_collocationCoeff_gt hn b (Nat.lt_of_not_le hrow), zero_div, zero_mul, zero_mul]
  rw [← (hasSum_sum_of_ne_finset_zero hsupp).unique hthm]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [mem_boundedDiagrams_iff] at hμ
  simp only [F]
  rw [example3_collocationCoeff_le n m b hμ.2, mul_div_cancel_left₀ _ (hookFactorial_ne_zero n μ)]

/-- Over any commutative ring, if `m + 1 < n`, then the collocation matrix of a degree-`≤ m`
polynomial has determinant `0`. -/
theorem example3_collocationMatrix_det_eq_zero_of_deg_add_one_lt {R : Type*} [CommRing R]
    {n m : ℕ} (hm : m + 1 < n) (b : ℕ → R) (a x : Fin n → R) :
    (collocationMatrix (fun t : R ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) a x).det = 0 := by
  let A : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if (j : ℕ) ≤ m then x i ^ (j : ℕ) else 0
  let B : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun j k ↦ if (j : ℕ) ≤ m then b (j : ℕ) * a k ^ (j : ℕ) else 0
  have hmul : collocationMatrix (fun t : R ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) a x =
      A * B := by
    ext i k
    rw [collocationMatrix_apply, Matrix.mul_apply]
    let f : ℕ → R := fun t ↦ if t ≤ m then b t * (a k * x i) ^ t else 0
    have h1 : (∑ j : Fin n, A i j * B j k) = ∑ j : Fin n, f (j : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : (j : ℕ) ≤ m
        · simp [A, B, f, hj, mul_pow]; ring
        · simp [A, B, f, hj]
    rw [h1, Fin.sum_univ_eq_sum_range f n,
      ← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hm))
        (fun t _ htm ↦ by simp [f, show ¬ t ≤ m by simp only [Finset.mem_range] at htm; omega])]
    exact Finset.sum_congr rfl fun t ht ↦ by
      simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)]
  have hAdet : A.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero ⟨m + 1, hm⟩ fun i ↦ by simp [A]
  rw [hmul, Matrix.det_mul, hAdet, zero_mul]

/-- Example 3 (sharp repair of line 223): when `m + 1 < n` (not merely `m < n`), every
`collocationCoeff n g μ` vanishes and `det M_G(X) = 0`. -/
theorem example3_deg_add_one_lt_vanish {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n m : ℕ} (hm : m + 1 < n) (b : ℕ → 𝕜) (a x : Fin n → 𝕜) :
    (∀ μ : YoungDiagram,
        collocationCoeff n (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) μ = 0) ∧
      (collocationMatrix (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) a x).det = 0 :=
  ⟨fun _ ↦ example3_collocationCoeff_gt (by omega) b (by omega),
    example3_collocationMatrix_det_eq_zero_of_deg_add_one_lt hm b a x⟩

/-- Example 3 (sharp repair of line 225, requiring `b k = 1` for all `k ≤ m` including `b 0 = 1`):
finite truncation of the Cauchy identity `\eqref{Cid}`. -/
theorem example3_truncated_cauchy {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n m : ℕ} {b : ℕ → 𝕜} (hb : ∀ k ≤ m, b k = 1) {a x : Fin n → 𝕜}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    (∑ μ ∈ boundedDiagrams n m,
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)) =
      (collocationMatrix (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (m + 1), b k * t ^ k) a x).det /
        (vandermondeDet x * vandermondeDet a) := by
  rw [← example3_polynomial_identity n m b ha hx]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [mem_boundedDiagrams_iff] at hμ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hB : (∏ l : Fin n, b (μ.betaNumber n l)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ hb _ (le_trans (betaNumber_le_top hn μ l) (by omega))
  rw [hB, one_mul]

private def topExp {n : ℕ} (η : Fin n → ℕ) : ℕ :=
  if h : 0 < n then η ⟨0, h⟩ else 0

private theorem le_topExp {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) (l : Fin n) :
    η l ≤ topExp η := by
  rw [topExp]
  split_ifs with hn
  · exact hη.antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  · exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt) hn

private theorem poly_eq_sum_indicator {R : Type*} [CommRing R] {n : ℕ} {η : Fin n → ℕ}
    (hη : StrictAnti η) (x : R) :
    (∑ l : Fin n, x ^ η l) =
      ∑ k ∈ Finset.range (topExp η + 1),
        (if k ∈ Set.range η then (1 : R) else 0) * x ^ k := by
  have hsub : Finset.univ.image η ⊆ Finset.range (topExp η + 1) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨l, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_topExp hη l))
  have hsplit : (∑ k ∈ Finset.range (topExp η + 1),
        (if k ∈ Set.range η then (1 : R) else 0) * x ^ k) =
      ∑ k ∈ Finset.univ.image η, x ^ k := by
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : (∑ k ∈ Finset.range (topExp η + 1) \ Finset.univ.image η,
        (if k ∈ Set.range η then (1 : R) else 0) * x ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_sdiff, Finset.mem_image] at hk
        have hnot : k ∉ Set.range η := by rintro ⟨l, rfl⟩; exact hk.2 ⟨l, Finset.mem_univ l, rfl⟩
        simp [hnot]
    rw [hsdiff, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨l, _, rfl⟩
    simp
  rw [hsplit, Finset.sum_image (fun l₁ _ l₂ _ h ↦ hη.injective h)]

/-- Power series expansion of `g(x) = ∑ l, x ^ η l` for strictly decreasing exponents `η`. -/
theorem example3_onepart_hasFPowerSeriesOnBall {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    {η : Fin n → ℕ} (hη : StrictAnti η) :
    HasFPowerSeriesOnBall (fun x : 𝕜 ↦ ∑ l : Fin n, x ^ η l)
      (FormalMultilinearSeries.ofScalars 𝕜 (fun k ↦ if k ∈ Set.range η then (1 : 𝕜) else 0))
      0 ⊤ := by
  have heq : (fun x : 𝕜 ↦ ∑ l : Fin n, x ^ η l) =
      fun x : 𝕜 ↦ ∑ k ∈ Finset.range (topExp η + 1),
        (if k ∈ Set.range η then (1 : 𝕜) else 0) * x ^ k :=
    funext (poly_eq_sum_indicator hη)
  have hc : (fun k : ℕ ↦ if k ≤ topExp η then
      (if k ∈ Set.range η then (1 : 𝕜) else 0) else 0) =
      (fun k : ℕ ↦ if k ∈ Set.range η then (1 : 𝕜) else 0) := by
    ext k
    by_cases hk : k ∈ Set.range η
    · rcases hk with ⟨l, rfl⟩; simp [le_topExp hη l]
    · simp [hk]
  rw [heq, ← hc]
  exact hasFPowerSeriesOnBall_poly (topExp η) (fun k ↦ if k ∈ Set.range η then (1 : 𝕜) else 0)

private theorem eq_of_strictAnti_image_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  ext i
  have hcnt : ∀ (h : Fin n → ℕ) (hh : StrictAnti h) (i : Fin n),
      ((Finset.univ.image h).filter (h i < ·)).card = (i : ℕ) := by
    intro h hh i
    have hfilt : (Finset.univ.image h).filter (h i < ·) = (Finset.Iio i).image h := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, hh.lt_iff_gt.mp hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hh hj⟩
    rw [hfilt, Finset.card_image_of_injective _ hh.injective, Fin.card_Iio]
  have hmem : f i ∈ Finset.univ.image g := by
    rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hij : (i : ℕ) = (j : ℕ) := by
    calc (i : ℕ) = ((Finset.univ.image f).filter (f i < ·)).card := (hcnt f hf i).symm
      _ = ((Finset.univ.image g).filter (g j < ·)).card := by rw [himg, hj]
      _ = (j : ℕ) := hcnt g hg j
  rw [← hj, Fin.ext hij]

/-- Example 3 (line 233): for `g(x) = ∑ l, x ^ η l` and `μ.colLen 0 ≤ n`, `G_λ = C_λ` iff
`λ = TauCeti.betaDiagram hη`, and `0` otherwise. -/
theorem example3_onepart_collocationCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) [Decidable (μ = TauCeti.betaDiagram hη)] :
    collocationCoeff n (fun x : 𝕜 ↦ ∑ l : Fin n, x ^ η l) μ =
      if μ = TauCeti.betaDiagram hη then (hookFactorial n μ : 𝕜) else 0 := by
  have hfun : (fun x : 𝕜 ↦ ∑ l : Fin n, x ^ η l) =
      fun x : 𝕜 ↦ ∑ k ∈ Finset.range (topExp η + 1),
        (if k ∈ Set.range η then (1 : 𝕜) else 0) * x ^ k :=
    funext (poly_eq_sum_indicator hη)
  rw [hfun, collocationCoeff_def]
  have hderiv : ∀ k : ℕ, iteratedDeriv k (fun x : 𝕜 ↦ ∑ j ∈ Finset.range (topExp η + 1),
      (if j ∈ Set.range η then (1 : 𝕜) else 0) * x ^ j) 0 =
      if k ∈ Set.range η then (k ! : 𝕜) else 0 := fun k ↦ by
    rw [iteratedDeriv_zero_poly]
    by_cases hk : k ∈ Set.range η
    · rcases hk with ⟨l, rfl⟩; simp [le_topExp hη l]
    · simp [hk]
  split_ifs with heq
  · subst heq
    rw [hookFactorial_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hderiv, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨l, (TauCeti.betaDiagram_betaNumber hη l).symm⟩ h]
  · have hnot : ∃ l : Fin n, μ.betaNumber n l ∉ Set.range η := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image (fun l : Fin n ↦ μ.betaNumber n l) ⊆ Finset.univ.image η := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨l, _, rfl⟩
        rcases hall l with ⟨j, hj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hcard : (Finset.univ.image η).card ≤
          (Finset.univ.image (fun l : Fin n ↦ μ.betaNumber n l)).card := by
        rw [Finset.card_image_of_injective _ hη.injective,
          Finset.card_image_of_injective _ (μ.strictAnti_betaNumber n).injective]
      have hβ := eq_of_strictAnti_image_eq (μ.strictAnti_betaNumber n) hη
        (Finset.eq_of_subset_of_card_le hsub hcard)
      apply heq
      refine YoungDiagram.eq_of_betaNumber_eq hμ (TauCeti.betaDiagram_colLen_le hη) fun i hi ↦ ?_
      exact (congrFun hβ ⟨i, hi⟩).trans (TauCeti.betaDiagram_betaNumber hη ⟨i, hi⟩).symm
    rcases hnot with ⟨l, hl⟩
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [hderiv, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Example 3 (`\eqref{onepart}`, line 237) deduced from Theorem 1. -/
theorem example3_onepart_of_mainTheorem {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) {a x : Fin n → 𝕜}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) =
      (collocationMatrix (fun t : 𝕜 ↦ ∑ l : Fin n, t ^ η l) a x).det /
        (vandermondeDet x * vandermondeDet a) := by
  classical
  let g : 𝕜 → 𝕜 := fun t ↦ ∑ l : Fin n, t ^ η l
  have hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) ⊤ := fun _ _ ↦ by simp
  have hthm := cauchyTypeIdentity_restricted_of_hasFPowerSeriesOnBall
    (example3_onepart_hasFPowerSeriesOnBall (𝕜 := 𝕜) hη) ha hx hax
  let μ0 : {μ : YoungDiagram // μ.colLen 0 ≤ n} :=
    ⟨TauCeti.betaDiagram hη, TauCeti.betaDiagram_colLen_le hη⟩
  let val : 𝕜 :=
    MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη))
  have hite : (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦
      (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1)) =
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦ if μ = μ0 then val else 0) := by
    ext μ
    by_cases h : μ = μ0
    · subst h
      simp [μ0, g, val, example3_onepart_collocationCoeff hη (TauCeti.betaDiagram_colLen_le hη),
        div_self (hookFactorial_ne_zero (𝕜 := 𝕜) n _)]
    · have hne1 : μ.1 ≠ TauCeti.betaDiagram hη := fun h' ↦ h (Subtype.ext h')
      simp [g, h, example3_onepart_collocationCoeff hη μ.2, hne1]
  have hsum_ite : HasSum (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦
      if μ = μ0 then val else 0) val := hasSum_ite_eq μ0 val
  rw [← hite] at hsum_ite
  exact hsum_ite.unique hthm

/-- Example 3 (`\eqref{onepart}`, lines 237–239) proved directly via Jacobi's bialternant
formula, `Matrix.det_mul`, and `Matrix.det_transpose`. -/
theorem example3_onepart_direct {𝕜 : Type*} [Field 𝕜] {n : ℕ} {η : Fin n → ℕ}
    (hη : StrictAnti η) {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) :
    MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) =
      (collocationMatrix (fun t : 𝕜 ↦ ∑ l : Fin n, t ^ η l) a x).det /
        (vandermondeDet x * vandermondeDet a) := by
  let Xmat : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i l ↦ x i ^ η l
  let Amat : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun j l ↦ a j ^ η l
  have hmat : collocationMatrix (fun t : 𝕜 ↦ ∑ l : Fin n, t ^ η l) a x = Xmat * Amatᵀ := by
    ext i j
    rw [collocationMatrix_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Xmat, Amat, mul_pow, mul_comm]
  have hX : Xmat = Matrix.of fun (i l : Fin n) ↦ x i ^ (TauCeti.betaDiagram hη).betaNumber n l := by
    ext i l; simp [Xmat, TauCeti.betaDiagram_betaNumber]
  have hA : Amat = Matrix.of fun (j l : Fin n) ↦ a j ^ (TauCeti.betaDiagram hη).betaNumber n l := by
    ext j l; simp [Amat, TauCeti.betaDiagram_betaNumber]
  have hxdet : Xmat.det =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
        vandermondeDet x := by
    rw [hX, ← alternant_eval_eq_det,
      ← diagramSchurPoly_eval_mul_vandermondeDet (TauCeti.betaDiagram_colLen_le hη)]
  have hadet : Amat.det =
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
        vandermondeDet a := by
    rw [hA, ← alternant_eval_eq_det,
      ← diagramSchurPoly_eval_mul_vandermondeDet (TauCeti.betaDiagram_colLen_le hη)]
  have hdet : (collocationMatrix (fun t : 𝕜 ↦ ∑ l : Fin n, t ^ η l) a x).det =
      (MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη)) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 (TauCeti.betaDiagram hη))) *
        (vandermondeDet x * vandermondeDet a) := by
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, hxdet, hadet]; ring
  exact eq_div_of_mul_eq
    (mul_ne_zero ((vandermondeDet_ne_zero_iff x).mpr hx) ((vandermondeDet_ne_zero_iff a).mpr ha))
    hdet.symm

end Example3

section Example4

/-- Power series expansion `(1 - x ^ 2)⁻¹ = ∑ k, x ^ (2 * k)` on `Metric.eball 0 1`. -/
theorem hasFPowerSeriesOnBall_inv_one_sub_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    HasFPowerSeriesOnBall (fun x : 𝕜 ↦ (1 - x ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars 𝕜 (fun k ↦ if Even k then (1 : 𝕜) else 0)) 0 1 := by
  refine hasFPowerSeriesOnBall_ofScalars one_pos ?_ ?_
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    have hy2 : ‖y ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy two_ne_zero
    have hgeom := hasSum_geometric_of_norm_lt_one hy2
    refine (hasSum_mul_pow_even hgeom).congr_fun fun m ↦ ?_
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, one_mul, ← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)]
    · simp [hm]
  · intro r' hr'
    rw [ENNReal.coe_lt_one_iff] at hr'
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one r'.coe_nonneg hr')
    by_cases hk : Even k <;> simp [hk]

/-- The function `x ↦ (1 - x ^ 2)⁻¹` is even. -/
theorem even_inv_one_sub_sq {𝕜 : Type*} [Ring 𝕜] [Inv 𝕜] :
    Function.Even (fun x : 𝕜 ↦ (1 - x ^ 2)⁻¹) := fun x ↦ by simp

/-- Example 4 (line 258): for `g(x) = (1 - x ^ 2)⁻¹`, `G_λ = C_λ` for `λ ∈ P_{n,even}` and
`0` otherwise. -/
theorem collocationCoeff_inv_one_sub_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] (n : ℕ) (μ : YoungDiagram) [Decidable (μ ∈ evenPartitions n)] :
    collocationCoeff n (fun x : 𝕜 ↦ (1 - x ^ 2)⁻¹) μ =
      if μ ∈ evenPartitions n then (hookFactorial n μ : 𝕜) else 0 := by
  split_ifs with hμ
  · rw [mem_evenPartitions_iff] at hμ
    rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have h := iteratedDeriv_zero_of_hasFPowerSeriesOnBall (𝕜 := 𝕜)
      hasFPowerSeriesOnBall_inv_one_sub_sq (μ.betaNumber n l)
    simpa [hμ l] using h
  · exact collocationCoeff_eq_zero_of_even even_inv_one_sub_sq hμ

/-- Example 4 (`\eqref{Van2}`, line 265): `|V_{x^2}| = |V_x| * ∏_{i < j} (x_i + x_j)`. -/
theorem vandermondeDet_sq {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeDet (fun i ↦ x i ^ 2) =
      vandermondeDet x * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i + x j) := by
  rw [vandermondeDet_eq_prod_sub, vandermondeDet_eq_prod_sub, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

private theorem cauchy_sq_rhs_cancel {𝕜 : Type*} [Field 𝕜] {n : ℕ} {a x : Fin n → 𝕜}
    (ha : Function.Injective a) (hx : Function.Injective x) (s : 𝕜) (hs : s * s = 1) (D : 𝕜) :
    s * ((vandermondeDet x * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i + x j)) *
      (s * (vandermondeDet a * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j))) / D /
      (vandermondeDet x * vandermondeDet a)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) * D⁻¹ := by
  have hvax : vandermondeDet x * vandermondeDet a ≠ 0 :=
    mul_ne_zero ((vandermondeDet_ne_zero_iff x).mpr hx) ((vandermondeDet_ne_zero_iff a).mpr ha)
  have hprod_sum :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i + x j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j) := by
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm
  calc s * ((vandermondeDet x * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i + x j)) *
          (s * (vandermondeDet a * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j))) / D /
          (vandermondeDet x * vandermondeDet a))
      = (s * s) * (((vandermondeDet x * vandermondeDet a) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j))) /
          ((vandermondeDet x * vandermondeDet a) * D)) := by
        rw [← hprod_sum]; ring
    _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) * D⁻¹ := by
        rw [hs, one_mul, mul_div_mul_left _ _ hvax, div_eq_mul_inv]

/-- Example 4 (`\eqref{minusx2}`, lines 247–267): even-partition Cauchy identity for
`g(x) = (1 - x ^ 2)⁻¹`. -/
theorem example4_even_cauchyIdentity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : evenPartitions n ↦
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1))
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 - a i ^ 2 * x j ^ 2)⁻¹) := by
  classical
  have hball : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) 1 := fun i j ↦ by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr (hax i j)
  have hthm := cauchyTypeIdentity_of_even (hasFPowerSeriesOnBall_inv_one_sub_sq (𝕜 := 𝕜))
    even_inv_one_sub_sq ha hx hball
  have hne : ∀ i j : Fin n, 1 - a j ^ 2 * x i ^ 2 ≠ 0 := fun i j hzero ↦ by
    have h1 : (a j * x i) ^ 2 = 1 := by rw [mul_pow]; linear_combination -hzero
    have hnorm : ‖(a j * x i) ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hax i j) two_ne_zero
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hmat : collocationMatrix (fun t : 𝕜 ↦ (1 - t ^ 2)⁻¹) a x =
      collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) (fun j ↦ a j ^ 2) (fun i ↦ x i ^ 2) := by
    ext i j; simp [mul_pow]
  have hrhs : (collocationMatrix (fun t : 𝕜 ↦ (1 - t ^ 2)⁻¹) a x).det /
        (vandermondeDet x * vandermondeDet a) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 - a i ^ 2 * x j ^ 2)⁻¹ := by
    rw [hmat, det_collocationMatrix_inv_one_sub _ _ hne, vandermondeDet_sq, vandermondeDet_sq]
    have hcancel := cauchy_sq_rhs_cancel ha hx (1 : 𝕜) (one_mul 1)
      (∏ i : Fin n, ∏ j : Fin n, (1 - a j ^ 2 * x i ^ 2))
    simp only [one_mul] at hcancel
    rw [hcancel, Finset.prod_comm]
    simp [Finset.prod_inv_distrib]
  rw [← hrhs]
  refine hthm.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_inv_one_sub_sq, ite_eq_left_iff.mpr (fun h ↦ absurd μ.2 h),
    div_self (hookFactorial_ne_zero n μ.1), one_mul]

end Example4

section Example5

/-- Power series expansion `(1 + x ^ 2)⁻¹ = ∑ k, (-1) ^ k * x ^ (2 * k)` on `Metric.eball 0 1`. -/
theorem hasFPowerSeriesOnBall_inv_one_add_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    HasFPowerSeriesOnBall (fun x : 𝕜 ↦ (1 + x ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars 𝕜
        (fun k ↦ if Even k then (-1 : 𝕜) ^ (k / 2) else 0)) 0 1 := by
  refine hasFPowerSeriesOnBall_ofScalars one_pos ?_ ?_
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    have hy2 : ‖-(y ^ 2)‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy two_ne_zero
    have hgeom := hasSum_geometric_of_norm_lt_one hy2
    rw [sub_neg_eq_add] at hgeom
    refine (hasSum_mul_pow_even hgeom).congr_fun fun m ↦ ?_
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte]
      conv_rhs => rw [← neg_one_mul (y ^ 2), mul_pow, ← pow_mul,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)]
    · simp [hm]
  · intro r' hr'
    rw [ENNReal.coe_lt_one_iff] at hr'
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one r'.coe_nonneg hr')
    by_cases hk : Even k <;> simp [hk]

/-- The function `x ↦ (1 + x ^ 2)⁻¹` is even. -/
theorem even_inv_one_add_sq {𝕜 : Type*} [Ring 𝕜] [Inv 𝕜] :
    Function.Even (fun x : 𝕜 ↦ (1 + x ^ 2)⁻¹) := fun x ↦ by simp

/-- Example 5 (repaired line 279): for `g(x) = (1 + x ^ 2)⁻¹` and `μ.colLen 0 ≤ n`,
`G_λ = (-1) ^ ((2 * |λ| + n * (n - 1)) / 4) * C_λ` for `λ ∈ P_{n,even}` and `0` otherwise. -/
theorem example5_collocationCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    [Decidable (μ ∈ evenPartitions n)] :
    collocationCoeff n (fun x : 𝕜 ↦ (1 + x ^ 2)⁻¹) μ =
      if μ ∈ evenPartitions n then
        (-1 : 𝕜) ^ ((2 * μ.card + n * (n - 1)) / 4) * (hookFactorial n μ : 𝕜)
      else 0 := by
  split_ifs with hev
  · have hev' := (mem_evenPartitions_iff).mp hev
    rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod]
    have hprod : (∏ l : Fin n, iteratedDeriv (μ.betaNumber n l)
          (fun x : 𝕜 ↦ (1 + x ^ 2)⁻¹) 0) =
        ∏ l : Fin n, (-1 : 𝕜) ^ (μ.betaNumber n l / 2) * ((μ.betaNumber n l)! : 𝕜) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have h := iteratedDeriv_zero_of_hasFPowerSeriesOnBall (𝕜 := 𝕜)
        hasFPowerSeriesOnBall_inv_one_add_sq (μ.betaNumber n l)
      rw [h, ite_eq_left_iff.mpr (fun hnot ↦ absurd (hev' l) hnot), mul_comm]
    rw [hprod, Finset.prod_mul_distrib, neg_one_pow_evenPartitions hμ hev]
  · exact collocationCoeff_eq_zero_of_even even_inv_one_add_sq hev

private theorem two_mul_sub_le_betaNumber_of_even {n : ℕ} {μ : YoungDiagram}
    (hev : μ ∈ evenPartitions n) :
    ∀ k : ℕ, ∀ l : Fin n, n - 1 - (l : ℕ) = k → 2 * k ≤ μ.betaNumber n l := by
  intro k
  induction k with
  | zero => intro l _; simp
  | succ k ih =>
    intro l hl
    let l' : Fin n := ⟨(l : ℕ) + 1, by omega⟩
    have hprev : 2 * k ≤ μ.betaNumber n l' := ih l' (by change n - 1 - ((l : ℕ) + 1) = k; omega)
    have hlt : μ.betaNumber n l' < μ.betaNumber n l :=
      μ.strictAnti_betaNumber n (Fin.lt_def.mpr (Nat.lt_succ_self _))
    obtain ⟨m, hm⟩ := (mem_evenPartitions_iff.mp hev) l
    omega

/-- For `μ ∈ evenPartitions n` with `μ.colLen 0 ≤ n`, `n * (n - 1) ≤ 2 * μ.card`. -/
theorem two_mul_card_ge_of_mem_evenPartitions {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hev : μ ∈ evenPartitions n) :
    n * (n - 1) ≤ 2 * μ.card := by
  have hsum := μ.sum_betaNumber hμ
  have hge : ∑ l : Fin n, 2 * (n - 1 - (l : ℕ)) ≤ ∑ l : Fin n, μ.betaNumber n l :=
    Finset.sum_le_sum fun l _ ↦ two_mul_sub_le_betaNumber_of_even hev (n - 1 - (l : ℕ)) l rfl
  have htri := two_mul_sum_staircase' n
  rw [← Finset.mul_sum, htri] at hge
  omega

/-- Arithmetic decomposition `|μ| = n * (n - 1) / 2 + 2 * ((2 * |μ| - n * (n - 1)) / 4)` for
`μ ∈ evenPartitions n` with `μ.colLen 0 ≤ n`. -/
theorem card_eq_half_sub_add_of_mem_evenPartitions {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hev : μ ∈ evenPartitions n) :
    μ.card = n * (n - 1) / 2 + 2 * ((2 * μ.card - n * (n - 1)) / 4) := by
  have h4 : 4 ∣ 2 * μ.card + n * (n - 1) := dvd_two_mul_card_add_mul_of_mem_evenPartitions hμ hev
  have hge : n * (n - 1) ≤ 2 * μ.card := two_mul_card_ge_of_mem_evenPartitions hμ hev
  have h2n : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  omega

/-- Example 5 (`\eqref{plusx2}`, lines 270–284) proved from Theorem 1 and the Cauchy determinant
identity. -/
theorem example5_cauchyIdentity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {a x : Fin n → 𝕜} (ha : Function.Injective a)
    (hx : Function.Injective x) (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : evenPartitions n ↦
        (-1 : 𝕜) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1))
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)⁻¹) := by
  classical
  have hball : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) 1 := fun i j ↦ by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr (hax i j)
  have hmul := (cauchyTypeIdentity_of_even (hasFPowerSeriesOnBall_inv_one_add_sq (𝕜 := 𝕜))
    even_inv_one_add_sq ha hx hball).mul_left ((-1 : 𝕜) ^ (n * (n - 1) / 2))
  have hne : ∀ i j : Fin n, 1 - (-(a j ^ 2)) * x i ^ 2 ≠ 0 := fun i j hzero ↦ by
    have h1 : (a j * x i) ^ 2 = -1 := by rw [mul_pow]; linear_combination hzero
    have hnorm : ‖(a j * x i) ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hax i j) two_ne_zero
    rw [h1, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hmat : collocationMatrix (fun t : 𝕜 ↦ (1 + t ^ 2)⁻¹) a x =
      collocationMatrix (fun t : 𝕜 ↦ (1 - t)⁻¹) (fun j ↦ -(a j ^ 2)) (fun i ↦ x i ^ 2) := by
    ext i j; simp [mul_pow, sub_neg_eq_add]
  have hvan_neg : vandermondeDet (fun j : Fin n ↦ -(a j ^ 2)) =
      (-1 : 𝕜) ^ (n * (n - 1) / 2) * vandermondeDet (fun j ↦ a j ^ 2) := by
    rw [vandermondeDet_eq_prod_sub, vandermondeDet_eq_prod_sub]
    have hterm : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-(a i ^ 2) - -(a j ^ 2))) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : 𝕜) * (a i ^ 2 - a j ^ 2) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hterm, prod_Ioi_const_mul]
  have hsq1 : (-1 : 𝕜) ^ (n * (n - 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hrhs : (-1 : 𝕜) ^ (n * (n - 1) / 2) *
        ((collocationMatrix (fun t : 𝕜 ↦ (1 + t ^ 2)⁻¹) a x).det /
          (vandermondeDet x * vandermondeDet a)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)⁻¹ := by
    rw [hmat, det_collocationMatrix_inv_one_sub _ _ hne, hvan_neg, vandermondeDet_sq,
      vandermondeDet_sq]
    rw [cauchy_sq_rhs_cancel ha hx ((-1 : 𝕜) ^ (n * (n - 1) / 2)) hsq1
      (∏ i : Fin n, ∏ j : Fin n, (1 - -(a j ^ 2) * x i ^ 2))]
    rw [Finset.prod_comm]
    simp [Finset.prod_inv_distrib, sub_neg_eq_add]
  rw [← hrhs]
  refine hmul.congr_fun fun μ ↦ ?_
  by_cases hcol : μ.1.colLen 0 ≤ n
  · rw [example5_collocationCoeff hcol, ite_eq_left_iff.mpr (fun h ↦ absurd μ.2 h),
      mul_div_cancel_right₀ _ (hookFactorial_ne_zero n μ.1)]
    have hcard := card_eq_half_sub_add_of_mem_evenPartitions hcol μ.2
    have h2n : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
    have hexp : (2 * μ.1.card + n * (n - 1)) / 4 =
        n * (n - 1) / 2 + (2 * μ.1.card - n * (n - 1)) / 4 := by omega
    rw [hexp, pow_add]
    calc (-1 : 𝕜) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1)
        = ((-1 : 𝕜) ^ (n * (n - 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2)) *
            ((-1 : 𝕜) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
              MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
              MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1)) := by rw [hsq1, one_mul]
      _ = _ := by ring
  · simp [diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]

/-- Example 5 (`\eqref{plusx2}`, line 285): direct derivation over `ℂ` from Example 4
(`\eqref{minusx2}`) via the substitution `a ↦ Complex.I • a` and Schur homogeneity. -/
theorem example5_cauchyIdentity_complex_of_example4 {n : ℕ} {a x : Fin n → ℂ}
    (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : evenPartitions n ↦
        (-1 : ℂ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℂ μ.1))
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)⁻¹) := by
  have haI : Function.Injective (Complex.I • a) := fun i j hij ↦
    ha (mul_left_cancel₀ Complex.I_ne_zero hij)
  have haxI : ∀ i j : Fin n, ‖(Complex.I • a) j * x i‖ < 1 := fun i j ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul] using hax i j
  have hmul := (example4_even_cauchyIdentity (𝕜 := ℂ) haI hx haxI).mul_left
    ((-Complex.I) ^ (n * (n - 1) / 2))
  have hcancel : (-Complex.I) ^ (n * (n - 1) / 2) * Complex.I ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  have hrhs : (-Complex.I) ^ (n * (n - 1) / 2) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((Complex.I • a) i + (Complex.I • a) j) * (x i + x j)) *
          ∏ i : Fin n, ∏ j : Fin n, (1 - (Complex.I • a) i ^ 2 * x j ^ 2)⁻¹) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)⁻¹ := by
    have hprod_I : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((Complex.I • a) i + (Complex.I • a) j) * (x i + x j)) =
        Complex.I ^ (n * (n - 1) / 2) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i + a j) * (x i + x j) := by
      have hterm : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((Complex.I • a) i + (Complex.I • a) j) * (x i + x j)) =
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, Complex.I * ((a i + a j) * (x i + x j)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hterm, prod_Ioi_const_mul]
    have hden_I : (∏ i : Fin n, ∏ j : Fin n, (1 - (Complex.I • a) i ^ 2 * x j ^ 2)⁻¹) =
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Complex.I_sq]; ring_nf
    rw [hprod_I, hden_I, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  rw [← hrhs]
  refine hmul.congr_fun fun μ ↦ ?_
  by_cases hcol : μ.1.colLen 0 ≤ n
  · have hhom :
        MvPolynomial.eval (Complex.I • a) (TauCeti.diagramSchurPoly n ℂ μ.1) =
          Complex.I ^ μ.1.card * MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ.1) := by
      have hvanI : vandermondeDet (Complex.I • a) =
          Complex.I ^ (n * (n - 1) / 2) * vandermondeDet a := by
        rw [vandermondeDet_eq_prod_sub, vandermondeDet_eq_prod_sub]
        have hterm : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((Complex.I • a) i - (Complex.I • a) j)) =
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, Complex.I * (a i - a j) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hterm, prod_Ioi_const_mul]
      have hdetI :
          MvPolynomial.eval (Complex.I • a) (TauCeti.diagramSchurPoly n ℂ μ.1) *
            vandermondeDet (Complex.I • a) =
          (Complex.I ^ μ.1.card * MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ.1)) *
            vandermondeDet (Complex.I • a) := by
        rw [diagramSchurPoly_eval_mul_vandermondeDet hcol, alternant_eval_eq_det]
        have hmat :
            (Matrix.of fun i j : Fin n ↦ (Complex.I • a) i ^ μ.1.betaNumber n j) =
              Matrix.of fun i j : Fin n ↦
                Complex.I ^ μ.1.betaNumber n j *
                  (Matrix.of fun i' j' : Fin n ↦ a i' ^ μ.1.betaNumber n j') i j := by
          ext i j
          simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [hmat, Matrix.det_mul_row, ← alternant_eval_eq_det,
          ← diagramSchurPoly_eval_mul_vandermondeDet hcol, Finset.prod_pow_eq_pow_sum,
          μ.1.sum_betaNumber hcol, pow_add, hvanI]
        have hstair : (∑ j : Fin n, (n - 1 - (j : ℕ))) = n * (n - 1) / 2 := by
          have := two_mul_sum_staircase' n
          omega
        rw [hstair]
        ring
      have hvaI : vandermondeDet (Complex.I • a) ≠ 0 :=
        (vandermondeDet_ne_zero_iff (Complex.I • a)).mpr haI
      exact mul_right_cancel₀ hvaI hdetI
    rw [hhom]
    have hpow : Complex.I ^ μ.1.card =
        Complex.I ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) := by
      conv_lhs =>
        rw [card_eq_half_sub_add_of_mem_evenPartitions hcol μ.2, pow_add, pow_mul, Complex.I_sq]
    rw [hpow]
    calc (-1 : ℂ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℂ μ.1)
        = ((-Complex.I) ^ (n * (n - 1) / 2) * Complex.I ^ (n * (n - 1) / 2)) *
            ((-1 : ℂ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
              MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ.1) *
              MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℂ μ.1)) := by rw [hcancel, one_mul]
      _ = _ := by ring
  · simp [diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]

end Example5

end Papers.arxiv_2412_19889

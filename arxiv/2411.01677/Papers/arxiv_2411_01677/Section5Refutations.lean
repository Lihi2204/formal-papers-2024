module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01677.HomogeneousExpansion
public import Papers.arxiv_2411_01677.OperatorBohrBackground

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Refined Multidimensional Operator Bohr Quantities and Refutations

This module formalizes Section 5 of Allu, Biswas, and Mandal, *Operator valued analogues of
multidimensional refined Bohr's inequalities* (`arXiv:2411.01677v1`), under standard Lean axioms
only:

1. **Refined multidimensional Bohr quantities `(5.1)`–`(5.4)`**:
   `calT`, `calTIndexed`, `calR`, and `calRIndexed`, matching formulas `(5.1)`–`(5.4)`
   verbatim (`r / (1 - r)` in `(5.1)` versus `1 / (1 - r)` in `(5.2)`–`(5.4)`).
2. **Standing-hypothesis non-vacuity (`section5_standing_hypotheses_nonempty`)**:
   explicit non-scalar operator witnesses jointly inhabiting all Section 5 hypotheses on both
   `unitPolydisk 2` and `diagonalHalfStrip`.
3. **Positive partial bounds for `calT`**:
   - `calT_le_of_le_one_third`: `calT f z (1 / 3) ≤ 79 / 144 ≤ 1` on `(1 / 3) • Ω`.
   - `calT_unitPolydisk_one_le_one_of_nine_twentieths`: on `unitPolydisk 1`, `calT f z (9 / 20) ≤ 1`
     and (for `z ≠ 0`) `calT f z ‖z‖ ≤ 1` throughout `(9 / 20) • unitPolydisk 1`.
4. **Formal refutations of `Theorems 5.1–5.6`**:
   standard-Lean-axioms disproofs of all six Section 5 theorems (`Theorems 5.1–5.6`) under
   both `r = ‖z‖` and `r = c` (with `z ≠ 0` and `0 < r < 1` guards), together with
   `exists_theorem5_2_radius` and `exists_theorem5_6_radius`.

## Main declarations

* `Papers.arxiv_2411_01677.calT`, `calT_def`,
  `Papers.arxiv_2411_01677.calTIndexed`, `calTIndexed_def`,
  `Papers.arxiv_2411_01677.calR`, `calR_def`,
  `Papers.arxiv_2411_01677.calRIndexed`, `calRIndexed_def`.
* `Papers.arxiv_2411_01677.section5_standing_hypotheses_nonempty`.
* `Papers.arxiv_2411_01677.calT_le_of_le_one_third`,
  `Papers.arxiv_2411_01677.calT_unitPolydisk_one_le_one_of_nine_twentieths`.
* `Papers.arxiv_2411_01677.theorem5_1_ineq_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_1_sharpness_false_const`,
  `Papers.arxiv_2411_01677.theorem5_1_sharpness_false_norm`,
  `Papers.arxiv_2411_01677.exists_theorem5_2_radius`,
  `Papers.arxiv_2411_01677.theorem5_2_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_2_false_const`,
  `Papers.arxiv_2411_01677.theorem5_3_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_3_false_const`,
  `Papers.arxiv_2411_01677.theorem5_4_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_4_false_const`,
  `Papers.arxiv_2411_01677.theorem5_5_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_5_false_const`,
  `Papers.arxiv_2411_01677.exists_theorem5_6_radius`,
  `Papers.arxiv_2411_01677.theorem5_6_false_norm`,
  `Papers.arxiv_2411_01677.theorem5_6_false_const`.

## Source correspondence

In `Allu-Biswas-Mandal.tex`:

* Section 5, `(5.1)`–`(5.4)` (lines 390–394): `calT`, `calTIndexed`, `calR`,
  `calRIndexed`.
* Section 5, `Theorem 5.1` (lines 396–399): `calT_le_of_le_one_third`,
  `calT_unitPolydisk_one_le_one_of_nine_twentieths`, `theorem5_1_ineq_false_norm`,
  `theorem5_1_sharpness_false_const`, `theorem5_1_sharpness_false_norm`.
* Section 5, `Theorems 5.2–5.6` (lines 400–414):
  `exists_theorem5_2_radius`, `theorem5_2_false_norm`, `theorem5_2_false_const`,
  `theorem5_3_false_norm`, `theorem5_3_false_const`, `theorem5_4_false_norm`,
  `theorem5_4_false_const`, `theorem5_5_false_norm`, `theorem5_5_false_const`,
  `exists_theorem5_6_radius`, `theorem5_6_false_norm`, `theorem5_6_false_const`.
-/

public section

namespace Papers.arxiv_2411_01677

open Metric Set
open scoped BigOperators Pointwise Topology

/-! ### 1. Section 5 Refined Bohr Quantities (5.1)–(5.4) -/

section Definitions

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Equation `(5.1)`: the refined multidimensional Bohr functional
$\mathcal{T}_f(r)$ at $z \in V$ and $r \in \mathbb{R}$. -/
noncomputable def calT (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) : ℝ :=
  (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
    (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + r / (1 - r)) *
      ∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2

/-- Definitional unfolding of `calT`. -/
theorem calT_def (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) :
    calT f z r =
      (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
        (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + r / (1 - r)) *
          ∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2 := by
  rw [calT]

/-- Equation `(5.2)`: the norm-powered refined multidimensional Bohr functional
$\mathcal{T}_{j,f}(r)$ at $z \in V$ and $r \in \mathbb{R}$. -/
noncomputable def calTIndexed (j : ℕ) (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) : ℝ :=
  ‖f z‖ ^ j + (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
    (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + 1 / (1 - r)) *
      ∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2

/-- Definitional unfolding of `calTIndexed`. -/
theorem calTIndexed_def (j : ℕ) (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) :
    calTIndexed j f z r =
      ‖f z‖ ^ j + (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
        (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + 1 / (1 - r)) *
          ∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2 := by
  rw [calTIndexed]

/-- Equation `(5.3)`: the full-quadratic refined multidimensional Bohr functional
$\mathcal{R}_f(r)$ at $z \in V$ and $r \in \mathbb{R}$. -/
noncomputable def calR (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) : ℝ :=
  (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
    (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + 1 / (1 - r)) *
      ∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖ ^ 2

/-- Definitional unfolding of `calR`. -/
theorem calR_def (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) :
    calR f z r =
      (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) +
        (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + 1 / (1 - r)) *
          ∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖ ^ 2 := by
  rw [calR]

/-- Equation `(5.4)`: the norm-powered full-quadratic refined Bohr functional
$\mathcal{R}_{j,f}(r)$ at $z \in V$ and $r \in \mathbb{R}$. -/
noncomputable def calRIndexed (j : ℕ) (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) : ℝ :=
  ‖f z‖ ^ j + calR f z r

/-- Definitional unfolding of `calRIndexed`. -/
theorem calRIndexed_def (j : ℕ) (f : V → (H →L[ℂ] H)) (z : V) (r : ℝ) :
    calRIndexed j f z r = ‖f z‖ ^ j + calR f z r := by
  rw [calRIndexed]

end Definitions

/-! ### 2. Diagonal Operator Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section DiagonalOperators

private noncomputable def diagOp2 (a b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
    (max ‖a‖ ‖b‖)
    (fun v ↦ by
      have hsq : ‖WithLp.toLp 2 ![a * v 0, b * v 1]‖ ^ 2 ≤ (max ‖a‖ ‖b‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
          mul_pow]
        have ha : ‖a‖ ^ 2 ≤ (max ‖a‖ ‖b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
        have hb : ‖b‖ ^ 2 ≤ (max ‖a‖ ‖b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
        nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

private lemma diagOp2_apply (a b : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    diagOp2 a b v = WithLp.toLp 2 ![a * v 0, b * v 1] := rfl

private noncomputable def e11Op :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagOp2 1 0

private noncomputable def e22Op :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagOp2 0 1

private lemma diagOp2_eq_smul_add (a b : ℂ) : diagOp2 a b = a • e11Op + b • e22Op := by
  ext v i; fin_cases i <;> simp [diagOp2_apply, e11Op, e22Op]

private lemma norm_diagOp2 (a b : ℂ) : ‖diagOp2 a b‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by positivity) _) ?_
  let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu₀ : ‖u₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₀, Fin.sum_univ_two])
  have hu₁ : ‖u₁‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two])
  have ha : ‖a‖ ≤ ‖diagOp2 a b‖ := by
    have hval : ‖diagOp2 a b u₀‖ = ‖a‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [diagOp2_apply, EuclideanSpace.norm_sq_eq]; simp [u₀, Fin.sum_univ_two])
    calc ‖a‖ = ‖diagOp2 a b u₀‖ := hval.symm
      _ ≤ ‖diagOp2 a b‖ * ‖u₀‖ := (diagOp2 a b).le_opNorm u₀
      _ = ‖diagOp2 a b‖ := by rw [hu₀, mul_one]
  have hb : ‖b‖ ≤ ‖diagOp2 a b‖ := by
    have hval : ‖diagOp2 a b u₁‖ = ‖b‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [diagOp2_apply, EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two])
    calc ‖b‖ = ‖diagOp2 a b u₁‖ := hval.symm
      _ ≤ ‖diagOp2 a b‖ * ‖u₁‖ := (diagOp2 a b).le_opNorm u₁
      _ = ‖diagOp2 a b‖ := by rw [hu₁, mul_one]
  exact max_le ha hb

private lemma norm_e11Op : ‖e11Op‖ = 1 := by simpa [e11Op] using norm_diagOp2 1 0

private lemma norm_e22Op : ‖e22Op‖ = 1 := by simpa [e22Op] using norm_diagOp2 0 1

private noncomputable def twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (L₁ z) • e11Op + ((L₂ z) ^ 2) • e22Op

private lemma twoTermOp_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) : twoTermOp L₁ L₂ 0 = 0 := by
  rw [twoTermOp, map_zero, map_zero, zero_pow (by norm_num), zero_smul, zero_smul, add_zero]

private lemma norm_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    ‖twoTermOp L₁ L₂ z‖ = max ‖L₁ z‖ (‖L₂ z‖ ^ 2) := by
  rw [twoTermOp, ← diagOp2_eq_smul_add, norm_diagOp2, norm_pow]

private lemma differentiable_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) : Differentiable ℂ (twoTermOp L₁ L₂) :=
  (L₁.differentiable.smul_const e11Op).add ((L₂.differentiable.pow 2).smul_const e22Op)

private lemma homogPolyTerm_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (k : ℕ) (z : V) :
    homogPolyTerm (twoTermOp L₁ L₂) k z =
      if k = 1 then (L₁ z) • e11Op else if k = 2 then ((L₂ z) ^ 2) • e22Op else 0 := by
  let A : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun m ↦ if m = 1 then (L₁ z) • e11Op else if m = 2 then ((L₂ z) ^ 2) • e22Op else 0
  have hsum : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ t ^ m • A m) (twoTermOp L₁ L₂ (t • z)) := fun t _ ↦ by
    have hs1 : HasSum (fun m : ℕ ↦ t ^ m • (if m = 1 then (L₁ z) • e11Op else 0))
        ((t * L₁ z) • e11Op) := by
      simpa [smul_smul] using hasSum_single (1 : ℕ)
        (f := fun m : ℕ ↦ t ^ m • (if m = 1 then (L₁ z) • e11Op else 0))
        fun b hb ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, smul_zero]
    have hs2 : HasSum (fun m : ℕ ↦ t ^ m • (if m = 2 then ((L₂ z) ^ 2) • e22Op else 0))
        ((t ^ 2 * (L₂ z) ^ 2) • e22Op) := by
      simpa [smul_smul] using hasSum_single (2 : ℕ)
        (f := fun m : ℕ ↦ t ^ m • (if m = 2 then ((L₂ z) ^ 2) • e22Op else 0))
        fun b hb ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, smul_zero]
    have heq : (fun m : ℕ ↦ t ^ m • A m) = fun m : ℕ ↦
        t ^ m • (if m = 1 then (L₁ z) • e11Op else 0) +
        t ^ m • (if m = 2 then ((L₂ z) ^ 2) • e22Op else 0) := funext fun m ↦ by
      dsimp [A]
      rcases eq_or_ne m 1 with rfl | h1
      · simp [smul_zero]
      · rcases eq_or_ne m 2 with rfl | h2
        · simp [h1, smul_zero]
        · simp [h1, h2, smul_zero]
    rw [heq]
    simpa [twoTermOp, map_smul, smul_eq_mul, mul_pow] using hs1.add hs2
  have htc := taylorCoeffZeroOp_eq_of_hasSum_on_ball hsum k
  simpa [homogPolyTerm_def, taylorCoeffZeroOp_def] using htc

private lemma homogPolyTerm_twoTermOp_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (L₁ L₂ : V →L[ℂ] ℂ) {k : ℕ} (hk : 3 ≤ k) (z : V) :
    homogPolyTerm (twoTermOp L₁ L₂) k z = 0 := by
  rw [homogPolyTerm_twoTermOp, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma norm_homogPolyTerm_twoTermOp_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    ‖homogPolyTerm (twoTermOp L₁ L₂) 1 z‖ = ‖L₁ z‖ := by
  rw [homogPolyTerm_twoTermOp]; simp [norm_smul, norm_e11Op]

private lemma norm_homogPolyTerm_twoTermOp_two {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    ‖homogPolyTerm (twoTermOp L₁ L₂) 2 z‖ = ‖L₂ z‖ ^ 2 := by
  rw [homogPolyTerm_twoTermOp]; simp [norm_smul, norm_e22Op, norm_pow]

private lemma tsum_eq_add_of_ge_two {g : ℕ → ℝ} (hg : ∀ k, 2 ≤ k → g k = 0) :
    (∑' k : ℕ, g k) = g 0 + g 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦
    hg k (by simp only [Finset.mem_range, not_lt] at hk; exact hk)]
  simp [Finset.sum_range_succ]

private lemma twoTermOp_sum_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    (∑' k : ℕ, ‖homogPolyTerm (twoTermOp L₁ L₂) (k + 1) z‖) = ‖L₁ z‖ + ‖L₂ z‖ ^ 2 := by
  rw [tsum_eq_add_of_ge_two fun k hk ↦ by
    rw [homogPolyTerm_twoTermOp_eq_zero _ _ (by omega), norm_zero]]
  rw [zero_add, norm_homogPolyTerm_twoTermOp_one, norm_homogPolyTerm_twoTermOp_two]

private lemma twoTermOp_sum_quad_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    (∑' k : ℕ, ‖homogPolyTerm (twoTermOp L₁ L₂) (k + 2) z‖ ^ 2) = ‖L₂ z‖ ^ 4 := by
  rw [tsum_eq_single 0 fun k hk ↦ by
    rw [homogPolyTerm_twoTermOp_eq_zero _ _ (by omega), norm_zero, zero_pow (by omega)]]
  rw [zero_add, norm_homogPolyTerm_twoTermOp_two]; ring

private lemma twoTermOp_sum_quad_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) :
    (∑' k : ℕ, ‖homogPolyTerm (twoTermOp L₁ L₂) (k + 1) z‖ ^ 2) =
      ‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 4 := by
  rw [tsum_eq_add_of_ge_two fun k hk ↦ by
    rw [homogPolyTerm_twoTermOp_eq_zero _ _ (by omega), norm_zero, zero_pow (by omega)]]
  rw [zero_add, norm_homogPolyTerm_twoTermOp_one, norm_homogPolyTerm_twoTermOp_two]; ring

private lemma calT_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) (r : ℝ) :
    calT (twoTermOp L₁ L₂) z r = (‖L₁ z‖ + ‖L₂ z‖ ^ 2) +
      (r⁻¹ / (1 + ‖L₁ z‖) + r / (1 - r)) * ‖L₂ z‖ ^ 4 := by
  rw [calT_def, norm_homogPolyTerm_twoTermOp_one, twoTermOp_sum_linear, twoTermOp_sum_quad_two]

private lemma calTIndexed_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : ℕ) (L₁ L₂ : V →L[ℂ] ℂ) (z : V) (r : ℝ) :
    calTIndexed j (twoTermOp L₁ L₂) z r =
      (max ‖L₁ z‖ (‖L₂ z‖ ^ 2)) ^ j + (‖L₁ z‖ + ‖L₂ z‖ ^ 2) +
        (r⁻¹ / (1 + ‖L₁ z‖) + 1 / (1 - r)) * ‖L₂ z‖ ^ 4 := by
  rw [calTIndexed_def, norm_twoTermOp, norm_homogPolyTerm_twoTermOp_one,
    twoTermOp_sum_linear, twoTermOp_sum_quad_two]

private lemma calR_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L₁ L₂ : V →L[ℂ] ℂ) (z : V) (r : ℝ) :
    calR (twoTermOp L₁ L₂) z r = (‖L₁ z‖ + ‖L₂ z‖ ^ 2) +
      (r⁻¹ / (1 + ‖L₁ z‖) + 1 / (1 - r)) * (‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 4) := by
  rw [calR_def, norm_homogPolyTerm_twoTermOp_one, twoTermOp_sum_linear, twoTermOp_sum_quad_one]

private lemma calRIndexed_twoTermOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : ℕ) (L₁ L₂ : V →L[ℂ] ℂ) (z : V) (r : ℝ) :
    calRIndexed j (twoTermOp L₁ L₂) z r =
      (max ‖L₁ z‖ (‖L₂ z‖ ^ 2)) ^ j + calR (twoTermOp L₁ L₂) z r := by
  rw [calRIndexed_def, norm_twoTermOp]

end DiagonalOperators

/-! ### 3. Standing-Hypothesis Non-Vacuity -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity for Section 5**: joint inhabitation of all Section 5
hypotheses (including convexity, properness, global `HasSum`/`Summable` of homogeneous terms,
and non-scalar operator values with $P_1(z) \ne 0$) on both `unitPolydisk 2` and
`diagonalHalfStrip`. -/
theorem section5_standing_hypotheses_nonempty :
    let H := EuclideanSpace ℂ (Fin 2)
    Nontrivial H ∧
      (∃ (f : (Fin 2 → ℂ) → (H →L[ℂ] H)) (z : Fin 2 → ℂ),
        IsCompleteCircularDomain (unitPolydisk 2) ∧
        Convex ℝ (unitPolydisk 2) ∧
        unitPolydisk 2 ≠ Set.univ ∧
        DifferentiableOn ℂ f (unitPolydisk 2) ∧
        f 0 = 0 ∧
        (∀ w ∈ unitPolydisk 2, ‖f w‖ < 1) ∧
        (∀ w ∈ unitPolydisk 2, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) ∧
        (∀ w ∈ unitPolydisk 2, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) ∧
        z ∈ (1 / 3 : ℝ) • unitPolydisk 2 ∧ z ≠ 0 ∧ homogPolyTerm f 1 z ≠ 0) ∧
      (∃ (f : (Fin 2 → ℂ) → (H →L[ℂ] H)) (z : Fin 2 → ℂ),
        IsCompleteCircularDomain diagonalHalfStrip ∧
        Convex ℝ diagonalHalfStrip ∧
        diagonalHalfStrip ≠ Set.univ ∧
        DifferentiableOn ℂ f diagonalHalfStrip ∧
        f 0 = 0 ∧
        (∀ w ∈ diagonalHalfStrip, ‖f w‖ < 1) ∧
        (∀ w ∈ diagonalHalfStrip, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) ∧
        (∀ w ∈ diagonalHalfStrip, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) ∧
        z ∈ (1 / 3 : ℝ) • diagonalHalfStrip ∧ z ≠ 0 ∧ homogPolyTerm f 1 z ≠ 0) := by
  let L₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
  let L₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  let fPoly := twoTermOp L₀ L₁
  let zPoly : Fin 2 → ℂ := ![(1 / 4 : ℂ), (1 / 4 : ℂ)]
  let fStrip := twoTermOp (L₀ + L₁) (L₀ + L₁)
  let zStrip : Fin 2 → ℂ := ![(1 / 4 : ℂ), 0]
  refine ⟨inferInstance, ?_, ?_⟩
  · have hΩ := isCompleteCircularDomain_unitPolydisk 2
    have hf : DifferentiableOn ℂ fPoly (unitPolydisk 2) :=
      (differentiable_twoTermOp L₀ L₁).differentiableOn
    have hz_mem : zPoly ∈ (1 / 3 : ℝ) • unitPolydisk 2 := by
      refine ⟨![(3 / 4 : ℂ), (3 / 4 : ℂ)], ?_, ?_⟩
      · rw [mem_unitPolydisk_iff]; intro j; fin_cases j <;> norm_num
      · ext j; fin_cases j <;> simp [zPoly, Complex.real_smul] <;> norm_num
    have hz_ne : zPoly ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp [zPoly] at h0
    have hP1_ne : homogPolyTerm fPoly 1 zPoly ≠ 0 := fun h ↦ by
      have hnorm := congrArg norm h
      rw [norm_homogPolyTerm_twoTermOp_one, norm_zero] at hnorm
      simp [L₀, zPoly] at hnorm
    refine ⟨fPoly, zPoly, hΩ, convex_unitPolydisk 2, unitPolydisk_ne_univ (by omega),
      hf, twoTermOp_zero L₀ L₁, fun w hw ↦ ?_,
      fun _ hw ↦ hasSum_homogPolyTerm hΩ hf hw,
      fun _ hw ↦ summable_norm_homogPolyTerm hΩ hf hw, hz_mem, hz_ne, hP1_ne⟩
    rw [norm_twoTermOp, max_lt_iff]
    have hw0 : ‖L₀ w‖ < 1 := by simpa [L₀] using mem_unitPolydisk_iff.mp hw 0
    have hw1 : ‖L₁ w‖ < 1 := by simpa [L₁] using mem_unitPolydisk_iff.mp hw 1
    exact ⟨hw0, by nlinarith [norm_nonneg (L₁ w), hw1]⟩
  · have hΩ := isCompleteCircularDomain_diagonalHalfStrip
    have hf : DifferentiableOn ℂ fStrip diagonalHalfStrip :=
      (differentiable_twoTermOp (L₀ + L₁) (L₀ + L₁)).differentiableOn
    have hz_mem : zStrip ∈ (1 / 3 : ℝ) • diagonalHalfStrip := by
      refine ⟨![(3 / 4 : ℂ), 0], ?_, ?_⟩
      · rw [mem_diagonalHalfStrip_iff]; norm_num
      · ext j; fin_cases j <;> simp [zStrip, Complex.real_smul]; norm_num
    have hz_ne : zStrip ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp [zStrip] at h0
    have hP1_ne : homogPolyTerm fStrip 1 zStrip ≠ 0 := fun h ↦ by
      have hnorm := congrArg norm h
      rw [norm_homogPolyTerm_twoTermOp_one, norm_zero] at hnorm
      simp [L₀, L₁, zStrip] at hnorm
    refine ⟨fStrip, zStrip, hΩ, convex_diagonalHalfStrip, diagonalHalfStrip_ne_univ,
      hf, twoTermOp_zero (L₀ + L₁) (L₀ + L₁), fun w hw ↦ ?_,
      fun _ hw ↦ hasSum_homogPolyTerm hΩ hf hw,
      fun _ hw ↦ summable_norm_homogPolyTerm hΩ hf hw, hz_mem, hz_ne, hP1_ne⟩
    rw [norm_twoTermOp, max_lt_iff]
    have hL : ‖(L₀ + L₁) w‖ < 1 := by simpa [L₀, L₁] using mem_diagonalHalfStrip_iff.mp hw
    exact ⟨hL, by nlinarith [norm_nonneg ((L₀ + L₁) w), hL]⟩

end NonVacuity

/-! ### 4. Positive Partial Bounds for `calT` -/

section PositiveBounds

private lemma calT_le_of_coeff_bound {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (f : V → (H →L[ℂ] H)) (z : V)
    {s r : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → ‖homogPolyTerm f k z‖ ≤ s ^ k) :
    calT f z r ≤ s / (1 - s) + (r⁻¹ + r / (1 - r)) * (s ^ 4 / (1 - s ^ 2)) := by
  have hs_lin : Summable fun k : ℕ ↦ s ^ (k + 1) :=
    ((summable_geometric_of_lt_one hs0 hs1).mul_left s).congr fun k ↦ by rw [pow_succ']
  have hs_lin_sum : (∑' k : ℕ, s ^ (k + 1)) = s / (1 - s) := by
    have hg := ((hasSum_geometric_of_lt_one hs0 hs1).mul_left s).tsum_eq
    simp [pow_succ', div_eq_mul_inv, hg]
  have h1 : (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖) ≤ s / (1 - s) := by
    calc (∑' k : ℕ, ‖homogPolyTerm f (k + 1) z‖)
        ≤ ∑' k : ℕ, s ^ (k + 1) :=
          Summable.tsum_le_tsum (fun k ↦ hcoeff (k + 1) (by omega))
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun k ↦ hcoeff (k + 1) (by omega)) hs_lin) hs_lin
      _ = s / (1 - s) := hs_lin_sum
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hs_quad : Summable fun k : ℕ ↦ s ^ 4 * (s ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg s) hs2_lt).mul_left (s ^ 4)
  have hpow_sq : ∀ k : ℕ, (s ^ (k + 2)) ^ 2 = s ^ 4 * (s ^ 2) ^ k := fun k ↦ by
    rw [← pow_mul, ← pow_mul, show (k + 2) * 2 = 4 + 2 * k by omega, pow_add]
  have h2_bd : ∀ k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2 ≤ s ^ 4 * (s ^ 2) ^ k := fun k ↦ by
    rw [← hpow_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoeff (k + 2) (by omega)) 2
  have h2_summ : Summable fun k : ℕ ↦ ‖homogPolyTerm f (k + 2) z‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h2_bd hs_quad
  have h2 : (∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2) ≤ s ^ 4 / (1 - s ^ 2) := by
    have hg := ((hasSum_geometric_of_lt_one (sq_nonneg s) hs2_lt).mul_left (s ^ 4)).tsum_eq
    rw [div_eq_mul_inv, ← hg]
    exact h2_summ.tsum_le_tsum h2_bd hs_quad
  have hcoeff_mul : r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + r / (1 - r) ≤ r⁻¹ + r / (1 - r) := by
    have hdiv : r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) ≤ r⁻¹ :=
      div_le_self (inv_nonneg.mpr hr0.le) (by linarith [norm_nonneg (homogPolyTerm f 1 z)])
    linarith
  have hmul : (r⁻¹ / (1 + ‖homogPolyTerm f 1 z‖) + r / (1 - r)) *
      (∑' k : ℕ, ‖homogPolyTerm f (k + 2) z‖ ^ 2) ≤
      (r⁻¹ + r / (1 - r)) * (s ^ 4 / (1 - s ^ 2)) :=
    mul_le_mul hcoeff_mul h2 (tsum_nonneg fun _ ↦ sq_nonneg _)
      (add_nonneg (inv_nonneg.mpr hr0.le) (div_nonneg hr0.le (sub_nonneg.mpr hr1.le)))
  rw [calT_def]
  linarith

/-- For every complete circular domain $\Omega \subseteq V$, complete complex Hilbert space $H$,
bounded holomorphic map $f : \Omega \to \mathcal{B}(H)$ with $f(0) = 0$ and $\|f\| < 1$, and
$z \in (1 / 3) \cdot \Omega$, we have $\mathcal{T}_f(z, 1 / 3) \le 79 / 144 \le 1$. -/
theorem calT_le_of_le_one_third {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set V}
    (hΩ : IsCompleteCircularDomain Ω) {f : V → (H →L[ℂ] H)} (hf : DifferentiableOn ℂ f Ω)
    (hf0 : f 0 = 0) (hbd : ∀ w ∈ Ω, ‖f w‖ < 1) {z : V} (hz : z ∈ (1 / 3 : ℝ) • Ω) :
    calT f z (1 / 3) ≤ 79 / 144 := by
  obtain ⟨w, hw, rfl⟩ := hz
  let g : ℂ → (H →L[ℂ] H) := fun t ↦ f (t • w)
  have hg_schur : IsOpDiskSchur g :=
    isOpDiskSchur_iff.mpr ⟨differentiableOn_slice_ball hΩ hf hw, fun t ht ↦
      (hbd _ (hΩ.balanced.smul_mem (mem_ball_zero_iff.mp ht).le hw)).le⟩
  have hg0 : g 0 = (0 : ℂ) • (1 : H →L[ℂ] H) := by simp [g, hf0]
  have hcoeff : ∀ k : ℕ, 1 ≤ k → ‖homogPolyTerm f k ((1 / 3 : ℝ) • w)‖ ≤ (1 / 3 : ℝ) ^ k := by
    intro k hk
    rw [show (1 / 3 : ℝ) • w = ((1 / 3 : ℝ) : ℂ) • w from Complex.coe_smul (1 / 3 : ℝ) w,
      norm_homogPolyTerm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hpop := popescu_coeff_bound hg_schur hg0 (by norm_num) hk
    have hnorm : ‖homogPolyTerm f k w‖ ≤ 1 := by
      simpa [homogPolyTerm_def, taylorCoeffZeroOp_def] using hpop
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) k) hnorm
  have hbd_calT := calT_le_of_coeff_bound f ((1 / 3 : ℝ) • w) (s := 1 / 3) (r := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcoeff
  norm_num at hbd_calT
  exact hbd_calT

/-- On the open unit disk $\mathbb{D} = \mathrm{unitPolydisk}\ 1$ (a proper convex complete
circular domain), the inequality $\mathcal{T}_f(z, r) \le 1$ already holds throughout
$(9 / 20) \cdot \mathbb{D}$ (strictly exceeding $1 / 3$) under both $r = 9 / 20$ and $r = \|z\|$
(for $z \ne 0$). -/
theorem calT_unitPolydisk_one_le_one_of_nine_twentieths {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : (Fin 1 → ℂ) → (H →L[ℂ] H)}
    (hf : DifferentiableOn ℂ f (unitPolydisk 1)) (hf0 : f 0 = 0)
    (hbd : ∀ w ∈ unitPolydisk 1, ‖f w‖ < 1) {z : Fin 1 → ℂ}
    (hz : z ∈ (9 / 20 : ℝ) • unitPolydisk 1) :
    calT f z (9 / 20) ≤ 1 ∧ (z ≠ 0 → calT f z ‖z‖ ≤ 1) := by
  let e₀ : Fin 1 → ℂ := fun _ ↦ 1
  let g : ℂ → (H →L[ℂ] H) := fun t ↦ f (t • e₀)
  have he_mem : ∀ t ∈ Metric.ball (0 : ℂ) 1, t • e₀ ∈ unitPolydisk 1 := fun t ht ↦ by
    rw [mem_unitPolydisk_iff]; intro _; simpa [e₀] using mem_ball_zero_iff.mp ht
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hf.comp (differentiable_id.smul_const e₀).differentiableOn he_mem
  have hg_schur : IsOpDiskSchur g :=
    isOpDiskSchur_iff.mpr ⟨hg_diff, fun t ht ↦ (hbd _ (he_mem t ht)).le⟩
  have hg0 : g 0 = (0 : ℂ) • (1 : H →L[ℂ] H) := by simp [g, hf0]
  obtain ⟨w, hw, hz_eq_smul⟩ := hz
  dsimp only at hz_eq_smul
  subst hz_eq_smul
  have hz_eq : (9 / 20 : ℝ) • w = (((9 / 20 : ℝ) • w) 0) • e₀ := by
    ext i; fin_cases i; simp [e₀]
  have hnorm_z : ‖(9 / 20 : ℝ) • w‖ = ‖((9 / 20 : ℝ) • w) 0‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      fin_cases i; exact le_rfl) (norm_le_pi_norm _ 0)
  have hw0 : ‖w 0‖ < 1 := mem_unitPolydisk_iff.mp hw 0
  have hsmul_norm : ‖(9 / 20 : ℝ) • w‖ < 9 / 20 := by
    rw [hnorm_z, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)]
    nlinarith [hw0]
  have hcoeff : ∀ k : ℕ, 1 ≤ k →
      ‖homogPolyTerm f k ((9 / 20 : ℝ) • w)‖ ≤ ‖(9 / 20 : ℝ) • w‖ ^ k := by
    intro k hk
    nth_rw 1 [hz_eq]
    rw [norm_homogPolyTerm_smul, ← hnorm_z]
    have hpop := popescu_coeff_bound hg_schur hg0 (by norm_num) hk
    have hnorm : ‖homogPolyTerm f k e₀‖ ≤ 1 := by
      simpa [homogPolyTerm_def, taylorCoeffZeroOp_def] using hpop
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) k) hnorm
  have hcoeff_c : ∀ k : ℕ, 1 ≤ k →
      ‖homogPolyTerm f k ((9 / 20 : ℝ) • w)‖ ≤ (9 / 20 : ℝ) ^ k := fun k hk ↦
    (hcoeff k hk).trans (pow_le_pow_left₀ (norm_nonneg _) hsmul_norm.le k)
  refine ⟨?_, fun hnz ↦ ?_⟩
  · have hbd_c := calT_le_of_coeff_bound f ((9 / 20 : ℝ) • w) (s := 9 / 20) (r := 9 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcoeff_c
    norm_num at hbd_c
    linarith
  · set s : ℝ := ‖(9 / 20 : ℝ) • w‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hnz
    have hs_lt : s < 9 / 20 := hsmul_norm
    have hs1 : s < 1 := by linarith
    have hbd_s := calT_le_of_coeff_bound f ((9 / 20 : ℝ) • w) hs_pos.le hs1 hs_pos hs1 hcoeff
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have hs_lin : s / (1 - s) ≤ 9 / 11 := by rw [div_le_div_iff₀ h1s (by norm_num)]; linarith
    have hs_pow3 : s⁻¹ * (s ^ 4 / (1 - s ^ 2)) ≤ 729 / 6380 := by
      have hid : s⁻¹ * (s ^ 4 / (1 - s ^ 2)) = s ^ 3 / (1 - s ^ 2) := by
        field_simp [hs_pos.ne']
      rw [hid, div_le_div_iff₀ h1s2 (by norm_num)]
      have hs2 : s ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith
      have hs3 : s ^ 3 ≤ (9 / 20 : ℝ) ^ 3 := by nlinarith
      linarith
    have hs_pow4 : s ^ 4 / (1 - s ^ 2) ≤ 6561 / 127600 := by
      rw [div_le_div_iff₀ h1s2 (by norm_num)]
      have hs2 : s ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith
      have hs4 : s ^ 4 ≤ (9 / 20 : ℝ) ^ 4 := by nlinarith
      linarith
    have hprod : (s / (1 - s)) * (s ^ 4 / (1 - s ^ 2)) ≤ (9 / 11) * (6561 / 127600) :=
      mul_le_mul hs_lin hs_pow4 (div_nonneg (by positivity) h1s2.le) (by norm_num)
    have hsplit : (s⁻¹ + s / (1 - s)) * (s ^ 4 / (1 - s ^ 2)) =
        s⁻¹ * (s ^ 4 / (1 - s ^ 2)) + (s / (1 - s)) * (s ^ 4 / (1 - s ^ 2)) := by ring
    rw [hsplit] at hbd_s
    linarith

end PositiveBounds

/-! ### 5. Formal Disproofs of Section 5 Theorems 5.1–5.6 -/

section Refutations

/-- **Formal disproof of `Theorem 5.1` under `r = ‖z‖`**: on $\Omega = B(0, 4)$,
$f(z) = (z_0 / 4) E_{11} + (z_0 / 4)^2 E_{22}$ satisfies all hypotheses and
$z = 999 / 1000 \in (1 / 3) \cdot \Omega$ has $0 < \|z\| < 1$, yet $\mathcal{T}_f(z, \|z\|) > 1$. -/
theorem theorem5_1_ineq_false_norm :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ (1 / 3 : ℝ) • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → calT f z ‖z‖ ≤ 1) := by
  intro h
  let Ω : Set (Fin 1 → ℂ) := Metric.ball 0 4
  have hΩ_cc : IsCompleteCircularDomain Ω := by
    refine isCompleteCircularDomain_iff.mpr ⟨isOpen_ball, mem_ball_self (by norm_num), ?_⟩
    rw [balanced_iff_smul_mem]
    intro c hc w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hw
  have hΩ_ne : Ω ≠ Set.univ := fun huniv ↦ by
    have h4 : (fun _ : Fin 1 ↦ (4 : ℂ)) ∈ Ω := huniv ▸ mem_univ _
    rw [mem_ball_zero_iff] at h4
    have hge : (4 : ℝ) ≤ ‖fun _ : Fin 1 ↦ (4 : ℂ)‖ := by simp
    linarith
  let L : (Fin 1 → ℂ) →L[ℂ] ℂ :=
    ((1 / 4 : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)
  let f := twoTermOp L L
  have hf_diff : DifferentiableOn ℂ f Ω := (differentiable_twoTermOp L L).differentiableOn
  have hf_bd : ∀ w ∈ Ω, ‖f w‖ < 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have hw0 : ‖w 0‖ < 4 := (norm_le_pi_norm w 0).trans_lt hw
    have hL : ‖L w‖ < 1 := by
      simp only [L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, norm_mul]
      have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h4]; linarith
    rw [norm_twoTermOp, max_lt_iff]
    exact ⟨hL, by nlinarith [norm_nonneg (L w), hL]⟩
  let z : Fin 1 → ℂ := fun _ ↦ (999 / 1000 : ℂ)
  have hz_norm : ‖z‖ = 999 / 1000 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by simp [z])
      (by simp [z])
  have hz_mem : z ∈ (1 / 3 : ℝ) • Ω := by
    refine ⟨fun _ ↦ (2997 / 1000 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hle : ‖fun _ : Fin 1 ↦ (2997 / 1000 : ℂ)‖ ≤ 2997 / 1000 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num
      linarith
    · ext i; simp [z, Complex.real_smul]; norm_num
  have hz_ne : z ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [z] at h00
  have hle := h 1 le_rfl (EuclideanSpace ℂ (Fin 2)) Ω hΩ_cc (convex_ball _ _) hΩ_ne f hf_diff
    (twoTermOp_zero L L) hf_bd
    (fun _ hw ↦ hasSum_homogPolyTerm hΩ_cc hf_diff hw)
    (fun _ hw ↦ summable_norm_homogPolyTerm hΩ_cc hf_diff hw)
    z hz_mem hz_ne (by rw [hz_norm]; norm_num) (by rw [hz_norm]; norm_num)
  have hLz : ‖L z‖ = 999 / 4000 := by simp [L, z]; norm_num
  rw [calT_twoTermOp, hLz, hz_norm] at hle
  norm_num at hle

/-- **Formal disproof of sharpness in `Theorem 5.1` under constant `r = c`**:
the assertion that `1 / 3` is best possible on every proper convex complete circular domain fails
on `unitPolydisk 1` at `c = 9 / 20 > 1 / 3` by `calT_unitPolydisk_one_le_one_of_nine_twentieths`. -/
theorem theorem5_1_sharpness_false_const :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ c : ℝ, 1 / 3 < c → c < 1 →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (_ : Nontrivial H)
        (f : (Fin n → ℂ) → (H →L[ℂ] H)) (z : Fin n → ℂ),
        DifferentiableOn ℂ f Ω ∧ f 0 = 0 ∧ (∀ w ∈ Ω, ‖f w‖ < 1) ∧
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) ∧
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) ∧
        z ∈ c • Ω ∧ z ≠ 0 ∧ 1 < calT f z c) := by
  intro h
  obtain ⟨H, _, _, _, _, f, z, hf, hf0, hbd, _, _, hz, _, hgt⟩ :=
    h 1 le_rfl (unitPolydisk 1) (isCompleteCircularDomain_unitPolydisk 1) (convex_unitPolydisk 1)
      (unitPolydisk_ne_univ le_rfl) (9 / 20) (by norm_num) (by norm_num)
  linarith [(calT_unitPolydisk_one_le_one_of_nine_twentieths hf hf0 hbd hz).1]

/-- **Formal disproof of sharpness in `Theorem 5.1` under `r = ‖z‖`**: the
assertion that `1 / 3` is best possible on every proper convex complete circular domain fails on
`unitPolydisk 1` at `c = 9 / 20 > 1 / 3` by
`calT_unitPolydisk_one_le_one_of_nine_twentieths`. -/
theorem theorem5_1_sharpness_false_norm :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ c : ℝ, 1 / 3 < c → c < 1 →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (_ : Nontrivial H)
        (f : (Fin n → ℂ) → (H →L[ℂ] H)) (z : Fin n → ℂ),
        DifferentiableOn ℂ f Ω ∧ f 0 = 0 ∧ (∀ w ∈ Ω, ‖f w‖ < 1) ∧
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) ∧
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) ∧
        z ∈ c • Ω ∧ z ≠ 0 ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ 1 < calT f z ‖z‖) := by
  intro h
  obtain ⟨H, _, _, _, _, f, z, hf, hf0, hbd, _, _, hz, hnz, _, _, hgt⟩ :=
    h 1 le_rfl (unitPolydisk 1) (isCompleteCircularDomain_unitPolydisk 1) (convex_unitPolydisk 1)
      (unitPolydisk_ne_univ le_rfl) (9 / 20) (by norm_num) (by norm_num)
  linarith [(calT_unitPolydisk_one_le_one_of_nine_twentieths hf hf0 hbd hz).2 hnz]

private lemma unitPolydisk_twoTerm_eval {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsc : s < c)
    (P : ((Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) →
      (Fin 1 → ℂ) → Prop)
    (h : ∀ (Ω : Set (Fin 1 → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ c • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → P f z) :
    P (twoTermOp (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))) (fun _ ↦ (s : ℂ)) := by
  let L : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)
  let f := twoTermOp L L
  let z : Fin 1 → ℂ := fun _ ↦ (s : ℂ)
  have hΩ := isCompleteCircularDomain_unitPolydisk 1
  have hf_diff : DifferentiableOn ℂ f (unitPolydisk 1) :=
    (differentiable_twoTermOp L L).differentiableOn
  have hf_bd : ∀ w ∈ unitPolydisk 1, ‖f w‖ < 1 := fun w hw ↦ by
    have hLw : ‖L w‖ < 1 := by simpa [L] using mem_unitPolydisk_iff.mp hw 0
    rw [norm_twoTermOp, max_lt_iff]
    exact ⟨hLw, by nlinarith [norm_nonneg (L w), hLw]⟩
  have hz_ne : z ≠ 0 := fun h0 ↦
    hs0.ne' (Complex.ofReal_eq_zero.mp (by simpa [z] using congrFun h0 0))
  have hz_norm : ‖z‖ = s :=
    le_antisymm ((pi_norm_le_iff_of_nonneg hs0.le).mpr fun _ ↦ by
        simp [z, Complex.norm_real, Real.norm_of_nonneg hs0.le])
      (by simp [z, Complex.norm_real, Real.norm_of_nonneg hs0.le])
  have hc_pos : 0 < c := hs0.trans hsc
  have hz_mem : z ∈ c • unitPolydisk 1 := by
    refine ⟨fun _ ↦ ((s / c : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_unitPolydisk_iff]; intro _
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs0.le hc_pos.le)]
      exact (div_lt_one hc_pos).mpr hsc
    · ext _; simp [z, Complex.real_smul]; field_simp [hc_pos.ne']
  exact h (unitPolydisk 1) hΩ (convex_unitPolydisk 1) (unitPolydisk_ne_univ le_rfl) f hf_diff
    (twoTermOp_zero L L) hf_bd (fun _ hw ↦ hasSum_homogPolyTerm hΩ hf_diff hw)
    (fun _ hw ↦ summable_norm_homogPolyTerm hΩ hf_diff hw) z hz_mem hz_ne
    (hz_norm ▸ hs0) (hz_norm ▸ hs1)

private lemma unitPolydisk_twoTerm_apply_norm {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsc : s < c)
    (Q : ((Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) →
      (Fin 1 → ℂ) → ℝ → ℝ)
    (h : ∀ (Ω : Set (Fin 1 → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ c • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → Q f z ‖z‖ ≤ 1) :
    Q (twoTermOp (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))) (fun _ ↦ (s : ℂ)) s ≤ 1 := by
  let z : Fin 1 → ℂ := fun _ ↦ (s : ℂ)
  have hz_norm : ‖z‖ = s :=
    le_antisymm ((pi_norm_le_iff_of_nonneg hs0.le).mpr fun _ ↦ by
        simp [z, Complex.norm_real, Real.norm_of_nonneg hs0.le])
      (by simp [z, Complex.norm_real, Real.norm_of_nonneg hs0.le])
  have hres := unitPolydisk_twoTerm_eval hs0 hs1 hsc (fun f w ↦ Q f w ‖w‖ ≤ 1) h
  dsimp only [z] at hz_norm
  rwa [hz_norm] at hres

private lemma unitPolydisk_twoTerm_apply_const {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsc : s < c)
    (Q : ((Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) →
      (Fin 1 → ℂ) → ℝ → ℝ)
    (h : ∀ (Ω : Set (Fin 1 → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin 1 → ℂ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ c • Ω, z ≠ 0 → Q f z c ≤ 1) :
    Q (twoTermOp (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))) (fun _ ↦ (s : ℂ)) c ≤ 1 :=
  unitPolydisk_twoTerm_eval hs0 hs1 hsc (fun f z ↦ Q f z c ≤ 1)
    fun Ω hΩ hconv hne f hf hf0 hbd hsum hsm z hz hnz _ _ ↦
      h Ω hΩ hconv hne f hf hf0 hbd hsum hsm z hz hnz

/-- Existence of a root $r_1 \in (0, 1)$ of $44 r^4 - 68 r^3 - 121 r^2 + 22 r + 23 = 0$
(Theorem 5.2), certifying non-vacuity of the radius specification. -/
theorem exists_theorem5_2_radius :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1,
      44 * r₁ ^ 4 - 68 * r₁ ^ 3 - 121 * r₁ ^ 2 + 22 * r₁ + 23 = 0 := by
  let P : ℝ → ℝ := fun r ↦ 44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23
  have hcont : ContinuousOn P (Set.Icc (12 / 25 : ℝ) (1 / 2)) := by fun_prop
  have hP0 : (0 : ℝ) ∈ Set.Icc (P (1 / 2)) (P (12 / 25)) := by
    dsimp [P]; constructor <;> norm_num
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (12 / 25 : ℝ) ≤ 1 / 2) hcont hP0
  exact ⟨r₁, ⟨by linarith [hr₁_mem.1], by linarith [hr₁_mem.2]⟩, hr₁_eq⟩

private lemma twelve_twenty_fifths_lt_r1 {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : 44 * r₁ ^ 4 - 68 * r₁ ^ 3 - 121 * r₁ ^ 2 + 22 * r₁ + 23 = 0) :
    (12 / 25 : ℝ) < r₁ := by
  by_contra! hle
  let P : ℝ → ℝ := fun r ↦ 44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23
  have hdiff : (12 / 25 : ℝ) * P r₁ - ((12 / 25 : ℝ) - r₁) * P 0 - r₁ * P (12 / 25) =
      r₁ * (12 / 25 : ℝ) * ((12 / 25 : ℝ) - r₁) *
        (121 + 68 * (r₁ + 12 / 25) - 44 * (r₁ ^ 2 + r₁ * (12 / 25) + (12 / 25) ^ 2)) := by
    dsimp [P]; ring
  have hPr1 : P r₁ = 0 := hroot
  have hP0 : P 0 = 23 := by dsimp [P]; norm_num
  have hP12 : 0 < P (12 / 25) := by dsimp [P]; norm_num
  have hlin : (12 / 25 : ℝ) * P r₁ - ((12 / 25 : ℝ) - r₁) * P 0 - r₁ * P (12 / 25) < 0 := by
    rw [hPr1, hP0, mul_zero, zero_sub]
    nlinarith [hr₁.1, hle, hP12]
  have hpos_fac : 0 < 121 + 68 * (r₁ + 12 / 25) -
      44 * (r₁ ^ 2 + r₁ * (12 / 25) + (12 / 25) ^ 2) := by
    have hr1_lt : r₁ < 1 / 2 := by linarith
    nlinarith [hr₁.1, hr1_lt]
  have hrhs : 0 ≤ r₁ * (12 / 25 : ℝ) * ((12 / 25 : ℝ) - r₁) *
      (121 + 68 * (r₁ + 12 / 25) - 44 * (r₁ ^ 2 + r₁ * (12 / 25) + (12 / 25) ^ 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr₁.1.le (by norm_num)) (sub_nonneg.mpr hle)) hpos_fac.le
  linarith

/-- **Formal disproof of `Theorem 5.2` under `r = ‖z‖`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 12 / 25 \in r_1 \cdot \mathbb{D}$,
$\mathcal{T}_{1,f}(z, \|z\|) > 1$. -/
theorem theorem5_2_false_norm :
    ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1,
      44 * r₁ ^ 4 - 68 * r₁ ^ 3 - 121 * r₁ ^ 2 + 22 * r₁ + 23 = 0 →
      ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
        IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
        ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
          DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
          (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
          (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
          ∀ z ∈ r₁ • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → calTIndexed 1 f z ‖z‖ ≤ 1) := by
  intro r₁ hr₁ hroot h
  have hle := unitPolydisk_twoTerm_apply_norm (s := 12 / 25) (c := r₁) (by norm_num)
    (by norm_num) (twelve_twenty_fifths_lt_r1 hr₁ hroot) (calTIndexed 1)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calTIndexed_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 25)] at hle
  norm_num at hle

/-- **Formal disproof of `Theorem 5.2` under `r = r₁`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 12 / 25 \in r_1 \cdot \mathbb{D}$,
$\mathcal{T}_{1,f}(z, r_1) > 1$. -/
theorem theorem5_2_false_const :
    ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1,
      44 * r₁ ^ 4 - 68 * r₁ ^ 3 - 121 * r₁ ^ 2 + 22 * r₁ + 23 = 0 →
      ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
        IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
        ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
          DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
          (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
          (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
          ∀ z ∈ r₁ • Ω, z ≠ 0 → calTIndexed 1 f z r₁ ≤ 1) := by
  intro r₁ hr₁ hroot h
  have hle := unitPolydisk_twoTerm_apply_const (s := 12 / 25) (c := r₁) (by norm_num)
    (by norm_num) (twelve_twenty_fifths_lt_r1 hr₁ hroot) (calTIndexed 1)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calTIndexed_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 25)] at hle
  have hrem_nn : 0 ≤ (r₁⁻¹ / (1 + (12 / 25 : ℝ)) + 1 / (1 - r₁)) * (12 / 25 : ℝ) ^ 4 := by
    have h0r : 0 < r₁ := hr₁.1
    have h1r : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
    positivity
  norm_num at hle hrem_nn
  linarith

private lemma three_fifths_lt_golden : (3 / 5 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
  have hsq : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  linarith

/-- **Formal disproof of `Theorem 5.3` under `r = ‖z‖`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 3 / 5 \in \frac{\sqrt{5} - 1}{2} \cdot \mathbb{D}$,
$\mathcal{T}_{2,f}(z, \|z\|) > 1$. -/
theorem theorem5_3_false_norm :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ ((Real.sqrt 5 - 1) / 2 : ℝ) • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 →
          calTIndexed 2 f z ‖z‖ ≤ 1) := by
  intro h
  have hle := unitPolydisk_twoTerm_apply_norm (s := 3 / 5) (c := (Real.sqrt 5 - 1) / 2)
    (by norm_num) (by norm_num) three_fifths_lt_golden (calTIndexed 2)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calTIndexed_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)] at hle
  norm_num at hle

/-- **Formal disproof of `Theorem 5.3` under `r = (√5 - 1) / 2`**: on $\mathbb{D}$
with $f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 3 / 5 \in \frac{\sqrt{5} - 1}{2} \cdot \mathbb{D}$,
$\mathcal{T}_{2,f}(z, (\sqrt{5} - 1) / 2) > 1$. -/
theorem theorem5_3_false_const :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ ((Real.sqrt 5 - 1) / 2 : ℝ) • Ω, z ≠ 0 →
          calTIndexed 2 f z ((Real.sqrt 5 - 1) / 2) ≤ 1) := by
  intro h
  set r : ℝ := (Real.sqrt 5 - 1) / 2
  have hle := unitPolydisk_twoTerm_apply_const (s := 3 / 5) (c := r)
    (by norm_num) (by norm_num) three_fifths_lt_golden (calTIndexed 2)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calTIndexed_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)] at hle
  have hr_gt : 3 / 5 < r := three_fifths_lt_golden
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    have hsq : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
    dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrem_nn : 0 ≤ (r⁻¹ / (1 + (3 / 5 : ℝ)) + 1 / (1 - r)) * (3 / 5 : ℝ) ^ 4 := by positivity
  norm_num at hle hrem_nn
  linarith

private lemma two_fifths_lt_five_sub_sqrt17 : (2 / 5 : ℝ) < (5 - Real.sqrt 17) / 2 := by
  have hsq : Real.sqrt 17 < 21 / 5 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  linarith

private lemma five_sub_sqrt17_lt_half : (5 - Real.sqrt 17) / 2 < 1 / 2 := by
  have hsq : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  linarith

/-- **Formal disproof of `Theorem 5.4` under `r = ‖z‖`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 2 / 5 \in \frac{5 - \sqrt{17}}{2} \cdot \mathbb{D}$,
$\mathcal{R}_f(z, \|z\|) > 1$. -/
theorem theorem5_4_false_norm :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ ((5 - Real.sqrt 17) / 2 : ℝ) • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 →
          calR f z ‖z‖ ≤ 1) := by
  intro h
  have hle := unitPolydisk_twoTerm_apply_norm (s := 2 / 5) (c := (5 - Real.sqrt 17) / 2)
    (by norm_num) (by norm_num) two_fifths_lt_five_sub_sqrt17 calR
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hle
  norm_num at hle

/-- **Formal disproof of `Theorem 5.4` under `r = (5 - √17) / 2`**: on $\mathbb{D}$
with $f(z) = z_0 E_{11} + z_0^2 E_{22}$ and
$z = 2 / 5 \in \frac{5 - \sqrt{17}}{2} \cdot \mathbb{D}$,
$\mathcal{R}_f(z, (5 - \sqrt{17}) / 2) > 1$. -/
theorem theorem5_4_false_const :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ ((5 - Real.sqrt 17) / 2 : ℝ) • Ω, z ≠ 0 →
          calR f z ((5 - Real.sqrt 17) / 2) ≤ 1) := by
  intro h
  set r : ℝ := (5 - Real.sqrt 17) / 2
  have hle := unitPolydisk_twoTerm_apply_const (s := 2 / 5) (c := r)
    (by norm_num) (by norm_num) two_fifths_lt_five_sub_sqrt17 calR
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hle
  have hr_gt : 2 / 5 < r := two_fifths_lt_five_sub_sqrt17
  have hr_lt : r < 1 / 2 := five_sub_sqrt17_lt_half
  have hr_pos : 0 < r := by linarith
  have hinv : 2 < r⁻¹ := by rw [← one_div, lt_div_iff₀ hr_pos]; linarith
  have h1r : 5 / 3 < 1 / (1 - r) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hdiv : 2 / (1 + (2 / 5 : ℝ)) < r⁻¹ / (1 + (2 / 5 : ℝ)) :=
    div_lt_div_of_pos_right hinv (by norm_num)
  have hmul_lb : 65 / 21 < r⁻¹ / (1 + (2 / 5 : ℝ)) + 1 / (1 - r) := by linarith
  have hge : 14 / 25 + (65 / 21 : ℝ) * (116 / 625) <
      ((2 / 5 : ℝ) + (2 / 5 : ℝ) ^ 2) +
        (r⁻¹ / (1 + (2 / 5 : ℝ)) + 1 / (1 - r)) * ((2 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 4) := by
    have hq_pos : (0 : ℝ) < (2 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 4 := by norm_num
    nlinarith
  norm_num at hle hge
  linarith

/-- **Formal disproof of `Theorem 5.5` under `r = ‖z‖`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 8 / 25 \in (1 / 3) \cdot \mathbb{D}$,
$\mathcal{R}_{1,f}(z, \|z\|) > 1$. -/
theorem theorem5_5_false_norm :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ (1 / 3 : ℝ) • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → calRIndexed 1 f z ‖z‖ ≤ 1) := by
  intro h
  have hle := unitPolydisk_twoTerm_apply_norm (s := 8 / 25) (c := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (calRIndexed 1)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calRIndexed_twoTermOp, calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 25)] at hle
  norm_num at hle

/-- **Formal disproof of `Theorem 5.5` under `r = 1 / 3`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 8 / 25 \in (1 / 3) \cdot \mathbb{D}$,
$\mathcal{R}_{1,f}(z, 1 / 3) > 1$. -/
theorem theorem5_5_false_const :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
      IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
      ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
        DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
        (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
        (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
        ∀ z ∈ (1 / 3 : ℝ) • Ω, z ≠ 0 → calRIndexed 1 f z (1 / 3) ≤ 1) := by
  intro h
  have hle := unitPolydisk_twoTerm_apply_const (s := 8 / 25) (c := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (calRIndexed 1)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calRIndexed_twoTermOp, calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 25)] at hle
  norm_num at hle

/-- Existence of a root $r_2 \in (0, 1)$ of $2 r^3 - r^2 - 5 r + 2 = 0$ (Theorem 5.6),
certifying non-vacuity of the radius specification. -/
theorem exists_theorem5_6_radius :
    ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1, 2 * r₂ ^ 3 - r₂ ^ 2 - 5 * r₂ + 2 = 0 := by
  let P : ℝ → ℝ := fun r ↦ 2 * r ^ 3 - r ^ 2 - 5 * r + 2
  have hcont : ContinuousOn P (Set.Icc (19 / 50 : ℝ) (2 / 5)) := by fun_prop
  have hP0 : (0 : ℝ) ∈ Set.Icc (P (2 / 5)) (P (19 / 50)) := by
    dsimp [P]; constructor <;> norm_num
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (19 / 50 : ℝ) ≤ 2 / 5) hcont hP0
  exact ⟨r₂, ⟨by linarith [hr₂_mem.1], by linarith [hr₂_mem.2]⟩, hr₂_eq⟩

private lemma r2_bounds {r₂ : ℝ} (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : 2 * r₂ ^ 3 - r₂ ^ 2 - 5 * r₂ + 2 = 0) :
    (19 / 50 : ℝ) < r₂ ∧ r₂ < 2 / 5 := by
  let P : ℝ → ℝ := fun r ↦ 2 * r ^ 3 - r ^ 2 - 5 * r + 2
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → P y ≤ P x := by
    intro x y hx0 hxy hy1
    have hdiff : P x - P y =
        (y - x) * (1 + (1 - x ^ 2) + (1 - y ^ 2) + x * (1 - x) + y * (1 - y) +
          2 * (1 - x * y)) := by
      dsimp [P]; ring
    have hx1 : x ≤ 1 := hxy.trans hy1
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hfac : 0 ≤ 1 + (1 - x ^ 2) + (1 - y ^ 2) + x * (1 - x) + y * (1 - y) +
        2 * (1 - x * y) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1), mul_nonneg hy0 (sub_nonneg.mpr hy1)]
    nlinarith [sub_nonneg.mpr hxy]
  refine ⟨by
    by_contra! hle
    have hge := hmono r₂ (19 / 50) hr₂.1.le hle (by norm_num)
    have hP19 : 0 < P (19 / 50) := by dsimp [P]; norm_num
    have hPr2 : P r₂ = 0 := hroot
    linarith, by
    by_contra! hge
    have hle := hmono (2 / 5) r₂ (by norm_num) hge hr₂.2.le
    have hP25 : P (2 / 5) < 0 := by dsimp [P]; norm_num
    have hPr2 : P r₂ = 0 := hroot
    linarith⟩

/-- **Formal disproof of `Theorem 5.6` under `r = ‖z‖`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 19 / 50 \in r_2 \cdot \mathbb{D}$,
$\mathcal{R}_{2,f}(z, \|z\|) > 1$. -/
theorem theorem5_6_false_norm :
    ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, 2 * r₂ ^ 3 - r₂ ^ 2 - 5 * r₂ + 2 = 0 →
      ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
        IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
        ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
          DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
          (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
          (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
          ∀ z ∈ r₂ • Ω, z ≠ 0 → 0 < ‖z‖ → ‖z‖ < 1 → calRIndexed 2 f z ‖z‖ ≤ 1) := by
  intro r₂ hr₂ hroot h
  have hle := unitPolydisk_twoTerm_apply_norm (s := 19 / 50) (c := r₂) (by norm_num)
    (by norm_num) (r2_bounds hr₂ hroot).1 (calRIndexed 2)
    (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calRIndexed_twoTermOp, calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 50)] at hle
  norm_num at hle

/-- **Formal disproof of `Theorem 5.6` under `r = r₂`**: on $\mathbb{D}$ with
$f(z) = z_0 E_{11} + z_0^2 E_{22}$ and $z = 19 / 50 \in r_2 \cdot \mathbb{D}$,
$\mathcal{R}_{2,f}(z, r_2) > 1$. -/
theorem theorem5_6_false_const :
    ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, 2 * r₂ ^ 3 - r₂ ^ 2 - 5 * r₂ + 2 = 0 →
      ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (Ω : Set (Fin n → ℂ)),
        IsCompleteCircularDomain Ω → Convex ℝ Ω → Ω ≠ Set.univ →
        ∀ (f : (Fin n → ℂ) → (H →L[ℂ] H)),
          DifferentiableOn ℂ f Ω → f 0 = 0 → (∀ w ∈ Ω, ‖f w‖ < 1) →
          (∀ w ∈ Ω, HasSum (fun k ↦ homogPolyTerm f k w) (f w)) →
          (∀ w ∈ Ω, Summable (fun k ↦ ‖homogPolyTerm f k w‖)) →
          ∀ z ∈ r₂ • Ω, z ≠ 0 → calRIndexed 2 f z r₂ ≤ 1) := by
  intro r₂ hr₂ hroot h
  obtain ⟨hr₂_gt, hr₂_lt⟩ := r2_bounds hr₂ hroot
  have hle := unitPolydisk_twoTerm_apply_const (s := 19 / 50) (c := r₂) (by norm_num)
    (by norm_num) hr₂_gt (calRIndexed 2) (h 1 le_rfl (EuclideanSpace ℂ (Fin 2)))
  rw [calRIndexed_twoTermOp, calR_twoTermOp] at hle
  simp only [ContinuousLinearMap.proj_apply, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 50)] at hle
  have hinv : 5 / 2 < r₂⁻¹ := by rw [← one_div, lt_div_iff₀ hr₂.1]; linarith
  have h1r : 50 / 31 < 1 / (1 - r₂) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hdiv : (5 / 2 : ℝ) / (1 + (19 / 50 : ℝ)) < r₂⁻¹ / (1 + (19 / 50 : ℝ)) :=
    div_lt_div_of_pos_right hinv (by norm_num)
  have hmul_lb : 7325 / 2139 < r₂⁻¹ / (1 + (19 / 50 : ℝ)) + 1 / (1 - r₂) := by linarith
  have hge : (max (19 / 50 : ℝ) ((19 / 50 : ℝ) ^ 2)) ^ 2 + ((19 / 50 : ℝ) + (19 / 50 : ℝ) ^ 2) +
      (7325 / 2139 : ℝ) * ((19 / 50 : ℝ) ^ 2 + (19 / 50 : ℝ) ^ 4) <
      (max (19 / 50 : ℝ) ((19 / 50 : ℝ) ^ 2)) ^ 2 + ((19 / 50 : ℝ) + (19 / 50 : ℝ) ^ 2) +
        (r₂⁻¹ / (1 + (19 / 50 : ℝ)) + 1 / (1 - r₂)) * ((19 / 50 : ℝ) ^ 2 + (19 / 50 : ℝ) ^ 4) := by
    have hq_pos : (0 : ℝ) < (19 / 50 : ℝ) ^ 2 + (19 / 50 : ℝ) ^ 4 := by norm_num
    nlinarith
  rw [max_eq_left (by norm_num : (19 / 50 : ℝ) ^ 2 ≤ 19 / 50)] at hle hge
  norm_num at hle hge
  linarith

end Refutations

end Papers.arxiv_2411_01677

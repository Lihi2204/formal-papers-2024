module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Vavitsas, Konstantinos Zarvalis,
   "Non‐cyclicity and polynomials in Dirichlet‐type spaces of the unit ball", arXiv:2405.03020v1,
   https://arxiv.org/abs/2405.03020v1, DOI: https://doi.org/10.1112/blms.13176. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.DirichletSpace
public import Papers.arxiv_2405_03020.BoundaryZeroes
public import Papers.arxiv_2405_03020.RieszInvariance

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Cyclicity of Polynomials in Dirichlet-Type Spaces of the Unit Ball

Formalization of Section 1.3 (model polynomials $\pi_m$, the open Conjecture, and Theorem 3) and
Section 3.3 (proof of Theorem 3) of Dimitrios Vavitsas and Konstantinos Zarvalis,
*"Non-cyclicity and polynomials in Dirichlet-type spaces of the unit ball"*
(`arXiv:2405.03020v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03020.not_isCyclic_of_not_isZeroFreeOnBall`: vanishing at an interior point
  of $\mathbb{B}_n$ implies non-cyclicity in $D_\alpha(\mathbb{B}_n)$ for every
  $\alpha \in \mathbb{R}$.
- `Papers.arxiv_2405_03020.modelPoly`, `Papers.arxiv_2405_03020.isZeroFreeOnBall_modelPoly`,
  `Papers.arxiv_2405_03020.mem_boundaryZeroSet_modelPoly_iff`: the model polynomials
  $\pi_m(z) = 1 - m^{m/2} z_1 \cdots z_m$ ($1 \le m \le n$) are zero-free on $\mathbb{B}_n$ and
  have boundary zero set $\mathcal{Z}(\pi_m) \cap \mathbb{S}_n =
  \{z \in \mathbb{S}_n : |z_j| = m^{-1/2}\ (j < m),\ z_i = 0\ (i \ge m),\ \prod_{j<m} z_j =
  m^{-m/2}\}$.
- `Papers.arxiv_2405_03020.cayley`, `Papers.arxiv_2405_03020.modelCellComplex`,
  `Papers.arxiv_2405_03020.modelCellMap`, `Papers.arxiv_2405_03020.modelCellSet`,
  `Papers.arxiv_2405_03020.isNashSubmanifold_modelCellSet`,
  `Papers.arxiv_2405_03020.isNashDiffeomorphismOn_modelCellMap`,
  `Papers.arxiv_2405_03020.isComplexTangentialOn_modelCellComplex`,
  `Papers.arxiv_2405_03020.rieszSphereCap_modelCell_pos`: Cayley-transform Nash cell of dimension
  $m - 1$ inside $\mathcal{Z}(\pi_m) \cap \mathbb{S}_n$ ($2 \le m \le n$) and positivity of its
  Riesz $\alpha$-capacity for $\frac{2n - (m - 1)}{2} < \alpha \le n$.
- `Papers.arxiv_2405_03020.HasMaxBoundarySubmanifoldDim`,
  `Papers.arxiv_2405_03020.VavitsasZarvalisConjecture`,
  `Papers.arxiv_2405_03020.theorem_non_cyclicity` (Theorem 3), and
  `Papers.arxiv_2405_03020.theorem_non_cyclicity_modelPoly_fin_two`: non-cyclicity for
  $\alpha > \frac{2n - (m - 1)}{2}$ and concrete instantiation on $\pi_2(z_1, z_2) = 1 - 2 z_1 z_2$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_03020

/-! ### 1. Interior-Zero Non-Cyclicity -/

section InteriorZero

/-- If `p : MvPolynomial (Fin n) ℂ` is not zero-free on the open unit ball $\mathbb{B}_n$
(`1 ≤ n`), then `p` is not cyclic in $D_\alpha(\mathbb{B}_n)$ for any `α : ℝ`. -/
theorem not_isCyclic_of_not_isZeroFreeOnBall {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {p : MvPolynomial (Fin n) ℂ} (hp : ¬ IsZeroFreeOnBall p) :
    ¬ Complex.BallDirichletSpace.IsCyclic (Complex.BallDirichletSpace.ofMvPolynomial n α p) := by
  rw [isZeroFreeOnBall_iff] at hp; push Not at hp
  obtain ⟨z₀, hz₀, hpz₀⟩ := hp
  exact Complex.BallDirichletSpace.not_isCyclic_of_eval_eq_zero_ball hn α hz₀ hpz₀

end InteriorZero

/-! ### 2. Model Polynomials $\pi_m$ and Their Boundary Zero Sets -/

section ModelPolynomials

/-- The $m$-th model polynomial $\pi_m(z_1, \dots, z_n) = 1 - m^{m/2} z_1 \cdots z_m$ in
`MvPolynomial (Fin n) ℂ` (`m ≤ n`). -/
noncomputable def modelPoly (n m : ℕ) (hm : m ≤ n) : MvPolynomial (Fin n) ℂ :=
  1 - MvPolynomial.C ((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) *
    ∏ j : Fin m, MvPolynomial.X ⟨j.val, j.isLt.trans_le hm⟩

/-- Definitional unfolding of `modelPoly`. -/
theorem modelPoly_def (n m : ℕ) (hm : m ≤ n) :
    modelPoly n m hm =
      1 - MvPolynomial.C ((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) *
        ∏ j : Fin m, MvPolynomial.X ⟨j.val, j.isLt.trans_le hm⟩ :=
  rfl

/-- Evaluation of `modelPoly n m hm` at `z : Fin n → ℂ`. -/
@[simp]
theorem eval_modelPoly {n m : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    MvPolynomial.eval z (modelPoly n m hm) =
      1 - ((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) * ∏ j : Fin m, z ⟨j.val, j.isLt.trans_le hm⟩ := by
  simp [modelPoly]

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_ofNat_cpow_half (m : ℕ) :
    ‖((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ))‖ = (m : ℝ) ^ ((m : ℝ) / 2) := by
  have hcast : ((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) = (((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cpow (Nat.cast_nonneg m) ((m : ℝ) / 2)).symm
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]

private lemma norm_prod_le_inv_rpow_half {n m : ℕ} (hm₁ : 1 ≤ m) (hmn : m ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∏ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ≤
      ((∑ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm₁
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  let a : Fin m → ℝ := fun j ↦ ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2
  have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w a
    (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ sq_nonneg _)
  have hsum_eq : ∑ j ∈ Finset.univ, w j * a j =
      (∑ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2) / (m : ℝ) := by
    simp only [w, a, one_div, inv_mul_eq_div, ← Finset.sum_div]
  rw [hsum_eq] at hamgm
  have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
    hamgm (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
  rw [prod_rpow_of_nonneg _ fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _] at hpow
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) hpow
  have hx : 0 ≤ ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ := norm_nonneg _
  dsimp only [a, w]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) / 2) = 1 by push_cast; field_simp [hm_pos.ne'],
    Real.rpow_one]

private lemma sum_fin_eq_sum_prefix_add_suffix {n m : ℕ} (hmn : m ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = (∑ j : Fin m, f ⟨j.val, j.isLt.trans_le hmn⟩) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < m) f]
  congr 1
  · let emb : Fin m ↪ Fin n :=
      ⟨fun j ↦ ⟨j.val, j.isLt.trans_le hmn⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < m) = Finset.univ.map emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]; rfl
  · exact Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl

/-- Every model polynomial `modelPoly n m hmn` (`1 ≤ m ≤ n`) is zero-free on the open unit ball
$\mathbb{B}_n$. -/
theorem isZeroFreeOnBall_modelPoly {n m : ℕ} (hm₁ : 1 ≤ m) (hmn : m ≤ n) :
    IsZeroFreeOnBall (modelPoly n m hmn) := by
  intro z hz
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm₁
  have hz_lt : ‖z‖ < 1 := by simpa using hz
  have hsum_eq_sq : ∑ i : Fin n, ‖z.ofLp i‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum_n : ∑ i : Fin n, ‖z.ofLp i‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hsum_m : ∑ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2 < 1 := by
    rw [sum_fin_eq_sum_prefix_add_suffix hmn] at hsum_n
    linarith [show 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), ‖z.ofLp i‖ ^ 2 from
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  have hprod_lt : ∏ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ <
      (1 / (m : ℝ)) ^ ((m : ℝ) / 2) :=
    lt_of_le_of_lt (norm_prod_le_inv_rpow_half hm₁ hmn z)
      (Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_right hsum_m hm_pos) (by positivity))
  have hterm_lt : ‖((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) *
      ∏ j : Fin m, z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ < 1 := by
    rw [norm_mul, norm_ofNat_cpow_half, norm_prod]
    have hmul := mul_lt_mul_of_pos_left hprod_lt (Real.rpow_pos_of_pos hm_pos ((m : ℝ) / 2))
    have hid : (m : ℝ) ^ ((m : ℝ) / 2) * (1 / (m : ℝ)) ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow hm_pos.le (by positivity), mul_one_div_cancel hm_pos.ne', Real.one_rpow]
    linarith
  rw [eval_modelPoly]; intro heq
  have h1 : ((m : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) *
      ∏ j : Fin m, z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩ = 1 := (sub_eq_zero.mp heq).symm
  rw [h1, norm_one] at hterm_lt; exact lt_irrefl 1 hterm_lt

/-- Explicit characterization of the boundary zero set $\mathcal{Z}(\pi_m) \cap \mathbb{S}_n$ of
the model polynomial `modelPoly n m hmn` (`1 ≤ m ≤ n`). -/
theorem mem_boundaryZeroSet_modelPoly_iff {n m : ℕ} (hm₁ : 1 ≤ m) (hmn : m ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ boundaryZeroSet (modelPoly n m hmn) ↔
      (∀ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ = 1 / Real.sqrt m) ∧
      (∀ i : Fin n, m ≤ i.val → z.ofLp i = 0) ∧
      ∏ j : Fin m, z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩ =
        ((m : ℂ) ^ ((-((m : ℝ) / 2) : ℝ) : ℂ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm₁
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_rpow : ((1 / (m : ℝ)) ^ ((m : ℝ) / 2)) = (m : ℝ) ^ (-((m : ℝ) / 2)) := by
    rw [one_div, Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]
  constructor
  · rintro ⟨heval, hsphere⟩
    rw [mem_zeroSet_iff, eval_modelPoly, sub_eq_zero] at heval
    have hprod_eq : ∏ j : Fin m, z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩ =
        ((m : ℂ) ^ ((-((m : ℝ) / 2) : ℝ) : ℂ)) := by
      rw [eq_inv_of_mul_eq_one_right heval.symm, ← Complex.cpow_neg]; congr 1; push_cast; ring
    have hnorm_prod : ∏ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ =
        (m : ℝ) ^ (-((m : ℝ) / 2)) := by
      rw [← norm_prod, hprod_eq,
        show (((-((m : ℝ) / 2) : ℝ) : ℂ)) = -(((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_neg, norm_inv, norm_ofNat_cpow_half, Real.rpow_neg hm_pos.le]
    have hsum_n : ∑ i : Fin n, ‖z.ofLp i‖ ^ 2 = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hsphere
      have h1 := congr_arg (· ^ 2) hsphere
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [sum_fin_eq_sum_prefix_add_suffix hmn] at hsum_n
    let S_m : ℝ := ∑ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2
    have hsuff_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), ‖z.ofLp i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSm_le : S_m ≤ 1 := by dsimp [S_m]; linarith
    have hpow_le1 : (m : ℝ) ^ (-((m : ℝ) / 2)) ≤ (S_m / (m : ℝ)) ^ ((m : ℝ) / 2) :=
      hnorm_prod ▸ norm_prod_le_inv_rpow_half hm₁ hmn z
    have hpow_le2 : (S_m / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ (m : ℝ) ^ (-((m : ℝ) / 2)) := by
      rw [← hinv_rpow]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hSm_le hm_pos.le)
        (by positivity)
    have hpow_eq : (S_m / (m : ℝ)) ^ ((m : ℝ) / 2) = (1 / (m : ℝ)) ^ ((m : ℝ) / 2) := by
      linarith [hpow_le1, hpow_le2, hinv_rpow]
    have hSm_eq : S_m = 1 :=
      (div_left_inj₀ hm_pos.ne').mp
        ((Real.rpow_left_inj (by positivity) (by positivity) (by positivity)).mp hpow_eq)
    have htail_zero : ∀ i : Fin n, m ≤ i.val → z.ofLp i = 0 := fun i hi ↦ by
      have hdiff_zero :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m ≤ x.val), ‖z.ofLp x‖ ^ 2 = 0 := by
        change S_m + ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m ≤ x.val), ‖z.ofLp x‖ ^ 2 = 1
          at hsum_n
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdiff_zero i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)))
    let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
    let a : Fin m → ℝ := fun j ↦ ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2
    have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hamgm_eq : ∏ j ∈ Finset.univ, a j ^ w j = ∑ j ∈ Finset.univ, w j * a j := by
      have hsum_w : ∑ j ∈ Finset.univ, w j * a j = 1 / (m : ℝ) := by
        simp only [w, a, one_div, inv_mul_eq_div, ← Finset.sum_div]
        change S_m / (m : ℝ) = (m : ℝ)⁻¹; rw [hSm_eq, one_div]
      have hprod_w : (∏ j ∈ Finset.univ, a j ^ w j) ^ ((m : ℝ) / 2) =
          (1 / (m : ℝ)) ^ ((m : ℝ) / 2) := by
        rw [prod_rpow_of_nonneg _ fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _]
        have heq_lhs : ∏ j ∈ Finset.univ, (a j ^ w j) ^ ((m : ℝ) / 2) =
            ∏ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hx : 0 ≤ ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ := norm_nonneg _
          dsimp only [a, w]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
            show ((2 : ℕ) : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) / 2) = 1 by
              push_cast; field_simp [hm_pos.ne'],
            Real.rpow_one]
        rw [heq_lhs, hnorm_prod, hinv_rpow]
      rw [hsum_w]
      exact (Real.rpow_left_inj (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        (by positivity) (by positivity)).mp hprod_w
    have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ w a
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ sq_nonneg _)).mp hamgm_eq
    have hcoord_norm : ∀ j : Fin m, ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ = 1 / Real.sqrt m := by
      intro j
      have h1 : S_m = (m : ℝ) * a j := by
        have hsum_a : ∑ i : Fin m, a i = ∑ _i : Fin m, a j :=
          Finset.sum_congr rfl fun i _ ↦
            (hall_eq i (Finset.mem_univ i) (by positivity)).trans
              (hall_eq j (Finset.mem_univ j) (by positivity)).symm
        simpa [S_m, a, Finset.sum_const, nsmul_eq_mul] using hsum_a
      rw [hSm_eq] at h1
      have haj : ‖z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩‖ ^ 2 = (1 / Real.sqrt m) ^ 2 := by
        dsimp only [a] at h1; rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
        exact eq_one_div_of_mul_eq_one_right h1.symm
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp haj
    exact ⟨hcoord_norm, htail_zero, hprod_eq⟩
  · rintro ⟨hnorm, htail, hprod⟩
    refine ⟨?_, ?_⟩
    · rw [mem_zeroSet_iff, eval_modelPoly, hprod, ← Complex.cpow_add _ _ hm_c_ne,
        show (((m : ℝ) / 2 : ℝ) : ℂ) + (((-((m : ℝ) / 2) : ℝ) : ℂ)) = 0 by push_cast; ring,
        Complex.cpow_zero, sub_self]
    · rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.norm_sq_eq, sum_fin_eq_sum_prefix_add_suffix hmn]
      have htail_sum :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m ≤ x.val), ‖z.ofLp x‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [htail i (Finset.mem_filter.mp hi).2, norm_zero, zero_pow two_ne_zero]
      rw [htail_sum, add_zero]
      simp_rw [hnorm, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']

end ModelPolynomials

/-! ### 3. Cayley-Transform Complex-Tangential Nash Parameterization -/

section ModelCell

/-- The Cayley transform $t \mapsto \frac{1 + it}{1 - it}$ mapping $\mathbb{R}$ onto the punctured
unit circle $\mathbb{S}^1 \setminus \{-1\}$. -/
noncomputable def cayley (t : ℝ) : ℂ :=
  ((1 : ℂ) + (t : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I)

/-- Definitional unfolding of `cayley`. -/
theorem cayley_def (t : ℝ) :
    cayley t = ((1 : ℂ) + (t : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I) :=
  rfl

private lemma one_sub_ofReal_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 :=
  fun h ↦ by have hre := congr_arg Complex.re h; simp at hre

private lemma one_add_ofReal_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 :=
  fun h ↦ by have hre := congr_arg Complex.re h; simp at hre

private lemma norm_cayley (t : ℝ) : ‖cayley t‖ = 1 := by
  rw [cayley_def, norm_div]
  have h1 : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm),
    div_self (norm_ne_zero_iff.mpr (one_sub_ofReal_mul_I_ne_zero t))]

private lemma cayley_re (t : ℝ) : (cayley t).re = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [cayley_def, Complex.div_re,
    show Complex.normSq ((1 : ℂ) - (t : ℂ) * Complex.I) = 1 + t ^ 2 by
      rw [Complex.normSq_apply]; simp; ring]
  simp; ring

private lemma cayley_im (t : ℝ) : (cayley t).im = (2 * t) / (1 + t ^ 2) := by
  rw [cayley_def, Complex.div_im,
    show Complex.normSq ((1 : ℂ) - (t : ℂ) * Complex.I) = 1 + t ^ 2 by
      rw [Complex.normSq_apply]; simp; ring]
  simp; ring

private lemma cayley_sub_cayley (t s : ℝ) :
    cayley t - cayley s = (2 * ((t - s : ℝ) : ℂ) * Complex.I) /
      (((1 : ℂ) - (t : ℂ) * Complex.I) * ((1 : ℂ) - (s : ℂ) * Complex.I)) := by
  rw [cayley_def, cayley_def, div_sub_div _ _ (one_sub_ofReal_mul_I_ne_zero t)
    (one_sub_ofReal_mul_I_ne_zero s)]
  congr 1; push_cast; ring_nf

private lemma norm_cayley_sub_ge_of_mem_Icc {t s : ℝ}
    (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (8 / 5 : ℝ) * |t - s| ≤ ‖cayley t - cayley s‖ := by
  rw [cayley_sub_cayley, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hden_t : ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 ≤ 5 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith [ht.1, ht.2]
  have hden_s : ‖(1 : ℂ) - (s : ℂ) * Complex.I‖ ^ 2 ≤ 5 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith [hs.1, hs.2]
  have hprod_den : ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 : ℂ) - (s : ℂ) * Complex.I‖ ≤ 5 / 4 := by
    have hsq : (‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 : ℂ) - (s : ℂ) * Complex.I‖) ^ 2 ≤
        (5 / 4 : ℝ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖(1 : ℂ) - (t : ℂ) * Complex.I‖,
        sq_nonneg ‖(1 : ℂ) - (s : ℂ) * Complex.I‖]
    nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ) * Complex.I),
      norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.I)]
  rw [le_div_iff₀ (mul_pos (norm_pos_iff.mpr (one_sub_ofReal_mul_I_ne_zero t))
    (norm_pos_iff.mpr (one_sub_ofReal_mul_I_ne_zero s)))]
  calc
    (8 / 5 : ℝ) * |t - s| *
        (‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 : ℂ) - (s : ℂ) * Complex.I‖)
        ≤ (8 / 5 : ℝ) * |t - s| * (5 / 4) := mul_le_mul_of_nonneg_left hprod_den (by positivity)
    _ = 2 * |t - s| := by ring

private noncomputable def cayleyDeriv (t : ℝ) : ℂ :=
  (2 * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I) ^ 2

private lemma hasDerivAt_cayley (t : ℝ) : HasDerivAt cayley (cayleyDeriv t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const
      Complex.I
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
    simpa using hlin.const_add (1 : ℂ)
  have hden : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * Complex.I) (-Complex.I) t := by
    simpa [sub_eq_add_neg] using hlin.neg.const_add (1 : ℂ)
  convert hnum.div hden (one_sub_ofReal_mul_I_ne_zero t) using 1
  · funext s; exact cayley_def s
  · unfold cayleyDeriv; ring

private lemma star_cayley_mul_cayleyDeriv (t : ℝ) :
    star (cayley t) * cayleyDeriv t = (2 * Complex.I) / (((1 + t ^ 2 : ℝ) : ℂ)) := by
  have hstar : star (cayley t) =
      ((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [cayley_def, star_div₀]; simp [sub_eq_add_neg]
  rw [hstar, cayleyDeriv, ← show ((1 : ℂ) + (t : ℂ) * Complex.I) *
      ((1 : ℂ) - (t : ℂ) * Complex.I) = (((1 + t ^ 2 : ℝ) : ℂ)) by
    push_cast; ring_nf; rw [Complex.I_sq]; ring]
  have h1 := one_add_ofReal_mul_I_ne_zero t
  have h2 := one_sub_ofReal_mul_I_ne_zero t
  field_simp [h1, h2]

/-- Complex Cayley parameterization `modelCellComplex n m hm : (Fin (m - 1) → ℝ) →
EuclideanSpace ℂ (Fin n)` of the $(m - 1)$-dimensional cell in $\mathcal{Z}(\pi_m) \cap
\mathbb{S}_n$, sending `θ` to `m⁻¹ᐟ² (cayley (θ 0), ..., cayley (θ (m - 2)),
star (∏ j, cayley (θ j)), 0, ..., 0)`. -/
noncomputable def modelCellComplex (n m : ℕ) (_hm : m ≤ n) (θ : Fin (m - 1) → ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if h1 : i.val < m - 1 then ((1 / Real.sqrt m : ℝ) : ℂ) * cayley (θ ⟨i.val, h1⟩)
    else if i.val = m - 1 then
      ((1 / Real.sqrt m : ℝ) : ℂ) * star (∏ j : Fin (m - 1), cayley (θ j))
    else 0

/-- Real-coordinate parameterization `modelCellMap n m hm : (Fin (m - 1) → ℝ) → Fin (2 * n) → ℝ`
corresponding to `modelCellComplex n m hm`. -/
noncomputable def modelCellMap (n m : ℕ) (hm : m ≤ n) (θ : Fin (m - 1) → ℝ) : Fin (2 * n) → ℝ :=
  Complex.euclideanComplexToReal n (modelCellComplex n m hm θ)

/-- The $(m - 1)$-dimensional Cayley Nash cell `modelCellSet n m hm ⊆ Fin (2 * n) → ℝ` inside
`(Complex.euclideanComplexToReal n) '' boundaryZeroSet (modelPoly n m hm)`. -/
noncomputable def modelCellSet (n m : ℕ) (hm : m ≤ n) : Set (Fin (2 * n) → ℝ) :=
  modelCellMap n m hm '' RealAlgebraic.openCube (m - 1)

private lemma modelCellComplex_apply_of_lt {n m : ℕ} (hm : m ≤ n) (θ : Fin (m - 1) → ℝ)
    (j : Fin (m - 1)) :
    (modelCellComplex n m hm θ).ofLp ⟨j.val, by omega⟩ =
      ((1 / Real.sqrt m : ℝ) : ℂ) * cayley (θ j) := by
  simp [modelCellComplex, j.isLt]

private lemma modelCellComplex_apply_last {n m : ℕ} (hm₂ : 2 ≤ m) (hm : m ≤ n)
    (θ : Fin (m - 1) → ℝ) :
    (modelCellComplex n m hm θ).ofLp ⟨m - 1, by omega⟩ =
      ((1 / Real.sqrt m : ℝ) : ℂ) * star (∏ j : Fin (m - 1), cayley (θ j)) := by
  simp [modelCellComplex]

private lemma modelCellComplex_apply_of_ge {n m : ℕ} (hm₂ : 2 ≤ m) (hm : m ≤ n)
    (θ : Fin (m - 1) → ℝ) {i : Fin n} (hi : m ≤ i.val) :
    (modelCellComplex n m hm θ).ofLp i = 0 := by
  simp [modelCellComplex, show ¬ i.val < m - 1 by omega, show i.val ≠ m - 1 by omega]

/-- `modelCellComplex n m hmn` maps every `θ : Fin (m - 1) → ℝ` into `boundaryZeroSet
(modelPoly n m hmn)` (`2 ≤ m ≤ n`). -/
theorem modelCellComplex_mem_boundaryZeroSet {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n)
    (θ : Fin (m - 1) → ℝ) :
    modelCellComplex n m hmn θ ∈ boundaryZeroSet (modelPoly n m hmn) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_boundaryZeroSet_modelPoly_iff (by omega) hmn]
  refine ⟨fun j ↦ ?_, fun i hi ↦ modelCellComplex_apply_of_ge hm₂ hmn θ hi, ?_⟩
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hlt | heq
    · have hidx : (⟨j.val, j.isLt.trans_le hmn⟩ : Fin n) =
          ⟨(⟨j.val, hlt⟩ : Fin (m - 1)).val, by omega⟩ := rfl
      rw [hidx, modelCellComplex_apply_of_lt, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_cayley, mul_one]
    · have hidx : (⟨j.val, j.isLt.trans_le hmn⟩ : Fin n) = ⟨m - 1, by omega⟩ := Fin.ext heq
      rw [hidx, modelCellComplex_apply_last hm₂ hmn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_star, norm_prod]
      simp [norm_cayley]
  · obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    subst hd
    let θ' : Fin d → ℝ := θ
    change ∏ j : Fin (d + 1), (modelCellComplex n (d + 1) hmn θ').ofLp
        ⟨j.val, j.isLt.trans_le hmn⟩ =
      (((d + 1 : ℕ) : ℂ) ^ ((-(((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
    rw [Fin.prod_univ_castSucc]
    have hfront : ∏ i : Fin d, (modelCellComplex n (d + 1) hmn θ').ofLp
        ⟨(i.castSucc).val, (i.castSucc).isLt.trans_le hmn⟩ =
        ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) ^ d * ∏ i : Fin d, cayley (θ' i) := by
      calc
        ∏ i : Fin d, (modelCellComplex n (d + 1) hmn θ').ofLp
            ⟨(i.castSucc).val, (i.castSucc).isLt.trans_le hmn⟩
            = ∏ i : Fin d, (((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) * cayley (θ' i)) :=
          Finset.prod_congr rfl fun i _ ↦ modelCellComplex_apply_of_lt hmn θ' i
        _ = (∏ _i : Fin d, ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ)) *
              ∏ i : Fin d, cayley (θ' i) := Finset.prod_mul_distrib
        _ = ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) ^ d * ∏ i : Fin d, cayley (θ' i) := by
          simp [Finset.prod_const]
    have hlast : (modelCellComplex n (d + 1) hmn θ').ofLp
        ⟨(Fin.last d).val, (Fin.last d).isLt.trans_le hmn⟩ =
        ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) * star (∏ i : Fin d, cayley (θ' i)) :=
      modelCellComplex_apply_last hm₂ hmn θ'
    rw [hfront, hlast]
    set P : ℂ := ∏ i : Fin d, cayley (θ' i)
    have hP_norm : ‖P‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ norm_cayley (θ' i)
    have hP_mul : P * star P = 1 := by
      rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hP_norm]
      norm_num
    have hpow_eq : ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) ^ (d + 1) =
        (((d + 1 : ℕ) : ℂ) ^ ((-(((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := by
      have hreal : (1 / Real.sqrt (d + 1 : ℕ)) ^ (d + 1) =
          ((d + 1 : ℕ) : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast _ (d + 1),
          ← Real.rpow_mul hm_pos.le]
        congr 1; push_cast; ring
      have hcast : ((((d + 1 : ℕ) : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) =
          (((d + 1 : ℕ) : ℂ) ^ ((-(((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := by
        exact_mod_cast Complex.ofReal_cpow (Nat.cast_nonneg (d + 1)) (-(((d + 1 : ℕ) : ℝ) / 2))
      rw [← hcast, ← hreal]; push_cast; rfl
    calc
      (((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) ^ d * P) *
          (((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) * star P)
          = ((1 / Real.sqrt (d + 1 : ℕ) : ℝ) : ℂ) ^ (d + 1) * (P * star P) := by
            rw [pow_succ]; ring
      _ = (((d + 1 : ℕ) : ℂ) ^ ((-(((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) * 1 := by
            rw [hpow_eq, hP_mul]
      _ = (((d + 1 : ℕ) : ℂ) ^ ((-(((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := mul_one _

private lemma isNashAt_star_cayley_prod {d : ℕ} (s : Finset (Fin d)) (θ : Fin d → ℝ) :
    TauCeti.IsNashAt (fun x : Fin d → ℝ ↦ (∏ j ∈ s, star (cayley (x j))).re) θ ∧
    TauCeti.IsNashAt (fun x : Fin d → ℝ ↦ (∏ j ∈ s, star (cayley (x j))).im) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨TauCeti.isNashAt_const 1, TauCeti.isNashAt_const 0⟩
  | @insert a s ha ih =>
    have hre_a : TauCeti.IsNashAt (fun x : Fin d → ℝ ↦ (star (cayley (x a))).re) θ := by
      rw [show (fun x : Fin d → ℝ ↦ (star (cayley (x a))).re) =
          fun x ↦ (1 - (x a) ^ 2) / (1 + (x a) ^ 2) by ext x; simp [cayley_re]]
      exact ((TauCeti.isNashAt_const 1).sub ((TauCeti.isNashAt_apply a).pow 2)).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply a).pow 2)) (by positivity)
    have him_a : TauCeti.IsNashAt (fun x : Fin d → ℝ ↦ (star (cayley (x a))).im) θ := by
      rw [show (fun x : Fin d → ℝ ↦ (star (cayley (x a))).im) =
          fun x ↦ -(2 * x a) / (1 + (x a) ^ 2) by ext x; simp [cayley_im, neg_div]]
      exact (((TauCeti.isNashAt_const 2).mul (TauCeti.isNashAt_apply a)).neg).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply a).pow 2)) (by positivity)
    rw [show (fun x : Fin d → ℝ ↦ (∏ j ∈ insert a s, star (cayley (x j))).re) =
        fun x ↦ (star (cayley (x a))).re * (∏ j ∈ s, star (cayley (x j))).re -
          (star (cayley (x a))).im * (∏ j ∈ s, star (cayley (x j))).im by
        ext x; simp [Finset.prod_insert ha, Complex.mul_re],
      show (fun x : Fin d → ℝ ↦ (∏ j ∈ insert a s, star (cayley (x j))).im) =
        fun x ↦ (star (cayley (x a))).re * (∏ j ∈ s, star (cayley (x j))).im +
          (star (cayley (x a))).im * (∏ j ∈ s, star (cayley (x j))).re by
        ext x; simp [Finset.prod_insert ha, Complex.mul_im]]
    exact ⟨(hre_a.mul ih.1).sub (him_a.mul ih.2), (hre_a.mul ih.2).add (him_a.mul ih.1)⟩

/-- `modelCellSet n m hmn` is an `(m - 1)`-dimensional Nash submanifold of `Fin (2 * n) → ℝ` and
`modelCellMap n m hmn` is a Nash diffeomorphism from `RealAlgebraic.openCube (m - 1)` onto
`modelCellSet n m hmn` (`2 ≤ m ≤ n`). -/
theorem isNashSubmanifold_and_isNashDiffeomorphismOn_modelCell {n m : ℕ} (hm₂ : 2 ≤ m)
    (hmn : m ≤ n) :
    RealAlgebraic.IsNashSubmanifold (m - 1) (modelCellSet n m hmn) ∧
    RealAlgebraic.IsNashDiffeomorphismOn (m - 1) (m - 1) (modelCellMap n m hmn)
      (RealAlgebraic.openCube (m - 1)) (modelCellSet n m hmn) := by
  let U : Set (Fin (m - 1) → ℝ) := RealAlgebraic.openCube (m - 1)
  have hU_open : IsOpen U := RealAlgebraic.isOpen_openCube (m - 1)
  have hU_ne : U.Nonempty := RealAlgebraic.openCube_nonempty (m - 1)
  let c : ℝ := 1 / Real.sqrt m
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hφ_nash : TauCeti.NashOnSubmanifold (m - 1) (modelCellMap n m hmn) U := by
    rw [hU_open.nashOnSubmanifold_iff]
    refine ⟨RealAlgebraic.isSemialgebraic_openCube (m - 1), fun θ _ k ↦ ?_⟩
    let i : Fin n := ⟨k.val / 2, by omega⟩
    have hk_eq : k = ⟨2 * i.val + k.val % 2, by dsimp [i]; omega⟩ := by ext; dsimp [i]; omega
    rw [hk_eq]
    rcases Nat.mod_two_eq_zero_or_one k.val with hmod | hmod
    · simp only [hmod, add_zero]
      rw [show (fun x : Fin (m - 1) → ℝ ↦
          modelCellMap n m hmn x ⟨2 * i.val, by dsimp [i]; omega⟩) =
          fun x ↦ ((modelCellComplex n m hmn x).ofLp i).re by
        ext x; exact Complex.euclideanComplexToReal_apply_two_mul n _ i]
      by_cases h1 : i.val < m - 1
      · let j : Fin (m - 1) := ⟨i.val, h1⟩
        rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).re) =
            fun x ↦ c * ((1 - (x j) ^ 2) / (1 + (x j) ^ 2)) by
          ext x; change ((modelCellComplex n m hmn x).ofLp ⟨j.val, by omega⟩).re = _
          rw [modelCellComplex_apply_of_lt]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            cayley_re, c]]
        exact (TauCeti.isNashAt_const c).mul
          (((TauCeti.isNashAt_const 1).sub ((TauCeti.isNashAt_apply j).pow 2)).div
            ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply j).pow 2)) (by positivity))
      · by_cases h2 : i.val = m - 1
        · rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).re) =
              fun x ↦ c * (∏ j : Fin (m - 1), star (cayley (x j))).re by
            ext x; have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext h2
            rw [hi_eq, modelCellComplex_apply_last hm₂ hmn]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              star_prod, c]]
          exact (TauCeti.isNashAt_const c).mul (isNashAt_star_cayley_prod Finset.univ θ).1
        · rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).re) =
              fun _ ↦ 0 by
            ext x; rw [modelCellComplex_apply_of_ge hm₂ hmn x (by omega), Complex.zero_re]]
          exact TauCeti.isNashAt_const 0
    · simp only [hmod]
      rw [show (fun x : Fin (m - 1) → ℝ ↦
          modelCellMap n m hmn x ⟨2 * i.val + 1, by dsimp [i]; omega⟩) =
          fun x ↦ ((modelCellComplex n m hmn x).ofLp i).im by
        ext x; exact Complex.euclideanComplexToReal_apply_two_mul_add_one n _ i]
      by_cases h1 : i.val < m - 1
      · let j : Fin (m - 1) := ⟨i.val, h1⟩
        rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).im) =
            fun x ↦ c * ((2 * x j) / (1 + (x j) ^ 2)) by
          ext x; change ((modelCellComplex n m hmn x).ofLp ⟨j.val, by omega⟩).im = _
          rw [modelCellComplex_apply_of_lt]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            cayley_im, c]]
        exact (TauCeti.isNashAt_const c).mul
          (((TauCeti.isNashAt_const 2).mul (TauCeti.isNashAt_apply j)).div
            ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply j).pow 2)) (by positivity))
      · by_cases h2 : i.val = m - 1
        · rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).im) =
              fun x ↦ c * (∏ j : Fin (m - 1), star (cayley (x j))).im by
            ext x; have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext h2
            rw [hi_eq, modelCellComplex_apply_last hm₂ hmn]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              star_prod, c]]
          exact (TauCeti.isNashAt_const c).mul (isNashAt_star_cayley_prod Finset.univ θ).2
        · rw [show (fun x : Fin (m - 1) → ℝ ↦ ((modelCellComplex n m hmn x).ofLp i).im) =
              fun _ ↦ 0 by
            ext x; rw [modelCellComplex_apply_of_ge hm₂ hmn x (by omega), Complex.zero_im]]
          exact TauCeti.isNashAt_const 0
  let W : Set (Fin (2 * n) → ℝ) :=
    {y : Fin (2 * n) → ℝ | ∀ j : Fin (m - 1), 0 < y ⟨2 * j.val, by omega⟩}
  have hW_open : IsOpen W := by
    rw [show W = ⋂ j : Fin (m - 1), {y : Fin (2 * n) → ℝ | 0 < y ⟨2 * j.val, by omega⟩} by
      ext y; simp [W]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply _)
  let g : (Fin (2 * n) → ℝ) → Fin (m - 1) → ℝ :=
    fun y j ↦ y ⟨2 * j.val + 1, by omega⟩ / (c + y ⟨2 * j.val, by omega⟩)
  have hg_an : TauCeti.AnalyticOnSubmanifold (2 * n) g W := by
    rw [hW_open.analyticOnSubmanifold_iff]
    refine fun y hy ↦ AnalyticAt.pi fun j ↦ ?_
    have hden_ne : c + y ⟨2 * j.val, by omega⟩ ≠ 0 := by have := hy j; linarith
    exact ((ContinuousLinearMap.proj (R := ℝ) (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n))).analyticAt
      y).div (analyticAt_const.add
        ((ContinuousLinearMap.proj (R := ℝ) (⟨2 * j.val, by omega⟩ : Fin (2 * n))).analyticAt y))
      hden_ne
  have hφ_maps : MapsTo (modelCellMap n m hmn) U W := by
    intro θ hθ j
    obtain ⟨hlo, hhi⟩ := RealAlgebraic.mem_openCube_iff.mp hθ j
    have hsq : (θ j) ^ 2 < 1 := by nlinarith
    change 0 < Complex.euclideanComplexToReal n (modelCellComplex n m hmn θ)
      ⟨2 * (⟨j.val, by omega⟩ : Fin n).val, by omega⟩
    rw [Complex.euclideanComplexToReal_apply_two_mul, modelCellComplex_apply_of_lt]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cayley_re]
    exact mul_pos hc_pos (div_pos (by linarith) (by positivity))
  have hleft : LeftInvOn g (modelCellMap n m hmn) U := by
    intro θ _; ext j; dsimp only [g, modelCellMap]
    have hre : Complex.euclideanComplexToReal n (modelCellComplex n m hmn θ)
        ⟨2 * (⟨j.val, by omega⟩ : Fin n).val, by omega⟩ =
        c * ((1 - (θ j) ^ 2) / (1 + (θ j) ^ 2)) := by
      rw [Complex.euclideanComplexToReal_apply_two_mul, modelCellComplex_apply_of_lt]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        cayley_re, c]
    have him : Complex.euclideanComplexToReal n (modelCellComplex n m hmn θ)
        ⟨2 * (⟨j.val, by omega⟩ : Fin n).val + 1, by omega⟩ =
        c * ((2 * θ j) / (1 + (θ j) ^ 2)) := by
      rw [Complex.euclideanComplexToReal_apply_two_mul_add_one, modelCellComplex_apply_of_lt]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        cayley_im, c]
    rw [hre, him, ← mul_one_add, mul_div_mul_left _ _ hc_pos.ne']
    have hden_ne : 1 + (θ j) ^ 2 ≠ 0 := by positivity
    field_simp [hden_ne]; ring
  exact RealAlgebraic.isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
    hU_open hU_ne hφ_nash hg_an hφ_maps hleft

/-- `modelCellSet n m hmn` is an `(m - 1)`-dimensional Nash submanifold of `Fin (2 * n) → ℝ`. -/
theorem isNashSubmanifold_modelCellSet {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    RealAlgebraic.IsNashSubmanifold (m - 1) (modelCellSet n m hmn) :=
  (isNashSubmanifold_and_isNashDiffeomorphismOn_modelCell hm₂ hmn).1

/-- `modelCellMap n m hmn` is a Nash diffeomorphism from `RealAlgebraic.openCube (m - 1)` onto
`modelCellSet n m hmn`. -/
theorem isNashDiffeomorphismOn_modelCellMap {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    RealAlgebraic.IsNashDiffeomorphismOn (m - 1) (m - 1) (modelCellMap n m hmn)
      (RealAlgebraic.openCube (m - 1)) (modelCellSet n m hmn) :=
  (isNashSubmanifold_and_isNashDiffeomorphismOn_modelCell hm₂ hmn).2

/-- `modelCellComplex n m hmn` is complex-tangential on `RealAlgebraic.openCube (m - 1)`
(`2 ≤ m ≤ n`). -/
theorem isComplexTangentialOn_modelCellComplex {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    Complex.IsComplexTangentialOn (modelCellComplex n m hmn) (RealAlgebraic.openCube (m - 1)) := by
  rw [Complex.isComplexTangentialOn_iff_basis]
  intro θ hθ k
  let c : ℂ := ((1 / Real.sqrt m : ℝ) : ℂ)
  let P_erase : ℂ := ∏ j ∈ Finset.univ.erase k, cayley (θ j)
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
    if i.val = k.val then c * cayleyDeriv (θ k)
    else if i.val = m - 1 then c * (star P_erase * star (cayleyDeriv (θ k)))
    else 0
  have hw_ofLp : ∀ i : Fin n, w.ofLp i =
      if i.val = k.val then c * cayleyDeriv (θ k)
      else if i.val = m - 1 then c * (star P_erase * star (cayleyDeriv (θ k)))
      else 0 := fun _ ↦ rfl
  have hi : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ (modelCellComplex n m hmn (Function.update θ k t)).ofLp i)
        (w.ofLp i) (θ k) := by
    intro i; rw [hw_ofLp]
    by_cases h1 : i.val < m - 1
    · let j : Fin (m - 1) := ⟨i.val, h1⟩
      rw [show (fun t : ℝ ↦ (modelCellComplex n m hmn (Function.update θ k t)).ofLp i) =
          fun t ↦ c * cayley (Function.update θ k t j) by
        ext t; change (modelCellComplex n m hmn _).ofLp ⟨j.val, by omega⟩ = _
        rw [modelCellComplex_apply_of_lt]]
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]
        split_ifs
        · exact (hasDerivAt_cayley (θ j)).const_mul c
        · exact absurd rfl ‹_›
        · exact absurd rfl ‹_›
      · have hne_val : i.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        have hne_last : i.val ≠ m - 1 := by omega
        simp only [Function.update_of_ne hjk]
        split_ifs with h_eq1
        · exact absurd h_eq1 hne_val
        · exact hasDerivAt_const (θ k) (c * cayley (θ j))
    · by_cases h2 : i.val = m - 1
      · rw [show (fun t : ℝ ↦ (modelCellComplex n m hmn (Function.update θ k t)).ofLp i) =
            fun t ↦ c * (star P_erase * star (cayley t)) by
          ext t; have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext h2
          rw [hi_eq, modelCellComplex_apply_last hm₂ hmn,
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ cayley (Function.update θ k t j))
              (Finset.mem_univ k), Function.update_self,
            show ∏ j ∈ Finset.univ.erase k, cayley (Function.update θ k t j) = P_erase from
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.mp hj).1],
            mul_comm (cayley t), star_mul, mul_comm (star (cayley t))]]
        have hne_k : i.val ≠ k.val := by omega
        split_ifs with h_eq1
        · exact absurd h_eq1 hne_k
        · have hstar_d : HasDerivAt (fun t : ℝ ↦ star (cayley t))
              (star (cayleyDeriv (θ k))) (θ k) :=
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (θ k)
              (hasDerivAt_cayley (θ k))
          exact (hstar_d.const_mul (star P_erase)).const_mul c
      · rw [show (fun t : ℝ ↦ (modelCellComplex n m hmn (Function.update θ k t)).ofLp i) =
            fun _ ↦ 0 by ext t; exact modelCellComplex_apply_of_ge hm₂ hmn _ (by omega)]
        have hne_k : i.val ≠ k.val := by omega
        simp only [hne_k, h2, ↓reduceIte]
        exact hasDerivAt_const (θ k) 0
  have hcurve : HasDerivAt (fun t : ℝ ↦ modelCellComplex n m hmn (Function.update θ k t))
      w (θ k) := by
    have hpi : HasDerivAt (fun t : ℝ ↦ fun i : Fin n ↦
        (modelCellComplex n m hmn (Function.update θ k t)).ofLp i) (fun i ↦ w.ofLp i) (θ k) := by
      simpa using (hasFDerivAt_pi.mpr fun i ↦ (hi i).hasFDerivAt).hasDerivAt
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm.hasFDerivAt).comp_hasDerivAt
      (θ k) hpi
  have hline : HasDerivAt (fun t : ℝ ↦ θ + (t - θ k) • Pi.single k (1 : ℝ))
      (Pi.single k (1 : ℝ)) (θ k) := by
    simpa using
      (((hasDerivAt_id (θ k)).sub_const (θ k)).smul_const (Pi.single k (1 : ℝ))).const_add θ
  have hcomp_eq : (fun t : ℝ ↦ modelCellComplex n m hmn (Function.update θ k t)) =
      (modelCellComplex n m hmn) ∘ (fun t : ℝ ↦ θ + (t - θ k) • Pi.single k (1 : ℝ)) := by
    funext t; congr 1; ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hf_diff : DifferentiableAt ℝ (modelCellComplex n m hmn) θ := by
    have h1 := ((isNashDiffeomorphismOn_modelCellMap hm₂ hmn).analyticOnNhd_of_isOpen
      (RealAlgebraic.isOpen_openCube (m - 1)) θ hθ).differentiableAt
    have h2 : DifferentiableAt ℝ
        ((Complex.euclideanComplexToReal n).symm ∘ modelCellMap n m hmn) θ :=
      (Complex.euclideanComplexToReal n).symm.differentiableAt.comp θ h1
    rwa [show ((Complex.euclideanComplexToReal n).symm ∘ modelCellMap n m hmn) =
        modelCellComplex n m hmn from
      funext fun x ↦
        (Complex.euclideanComplexToReal n).symm_apply_apply (modelCellComplex n m hmn x)] at h2
  have hfderiv_eq : fderiv ℝ (modelCellComplex n m hmn) θ (Pi.single k (1 : ℝ)) = w := by
    have hpt : θ + (θ k - θ k) • Pi.single k (1 : ℝ) = θ := by simp
    have hf_at : HasFDerivAt (modelCellComplex n m hmn) (fderiv ℝ (modelCellComplex n m hmn) θ)
        (θ + (θ k - θ k) • Pi.single k (1 : ℝ)) := hpt.symm ▸ hf_diff.hasFDerivAt
    have hcomp := hf_at.comp_hasDerivAt (θ k) hline
    rw [← hcomp_eq] at hcomp; exact hcomp.unique hcurve
  rw [hfderiv_eq, PiLp.inner_apply]
  let idx_k : Fin n := ⟨k.val, by omega⟩
  let idx_last : Fin n := ⟨m - 1, by omega⟩
  have hne_idx : idx_k ≠ idx_last := fun h ↦ by
    have hklt := k.isLt; have hval := congr_arg Fin.val h; dsimp [idx_k, idx_last] at hval; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx_k),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ idx_last⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase idx_k).erase idx_last,
      inner ℂ ((modelCellComplex n m hmn θ).ofLp i) (w.ofLp i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ idx_last := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ idx_k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [w, show i.val ≠ k.val from fun h ↦ hi2 (Fin.ext h),
      show i.val ≠ m - 1 from fun h ↦ hi1 (Fin.ext h)]
  rw [hrest, add_zero]
  have hterm_k : inner ℂ ((modelCellComplex n m hmn θ).ofLp idx_k) (w.ofLp idx_k) =
      (star c * c) * (star (cayley (θ k)) * cayleyDeriv (θ k)) := by
    have h1 : (modelCellComplex n m hmn θ).ofLp idx_k = c * cayley (θ k) :=
      modelCellComplex_apply_of_lt hmn θ k
    have h2 : w.ofLp idx_k = c * cayleyDeriv (θ k) := by simp [w, idx_k]
    rw [h1, h2, RCLike.inner_apply]; simp only [Complex.star_def, map_mul]; ring
  have hterm_last : inner ℂ ((modelCellComplex n m hmn θ).ofLp idx_last) (w.ofLp idx_last) =
      (star c * c) * star (star (cayley (θ k)) * cayleyDeriv (θ k)) := by
    have h1 : (modelCellComplex n m hmn θ).ofLp idx_last =
        c * (star P_erase * star (cayley (θ k))) := by
      rw [modelCellComplex_apply_last hm₂ hmn,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ cayley (θ j)) (Finset.mem_univ k),
        mul_comm (cayley (θ k)), star_mul, mul_comm (star (cayley (θ k)))]
    have h2 : w.ofLp idx_last = c * (star P_erase * star (cayleyDeriv (θ k))) := by
      have hne_lk : idx_last.val ≠ k.val := by dsimp [idx_last]; omega
      simp [w, idx_last, hne_lk]
    have hP_norm : ‖P_erase‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ norm_cayley (θ j)
    have hP_mul : P_erase * star P_erase = 1 := by
      rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hP_norm]
      norm_num
    rw [h1, h2, RCLike.inner_apply]
    simp only [Complex.star_def, map_mul, starRingEnd_self_apply] at hP_mul ⊢
    calc
      (c * (starRingEnd ℂ P_erase * starRingEnd ℂ (cayleyDeriv (θ k)))) *
          (starRingEnd ℂ c * (P_erase * cayley (θ k)))
          = (starRingEnd ℂ c * c) *
              ((P_erase * starRingEnd ℂ P_erase) *
                (cayley (θ k) * starRingEnd ℂ (cayleyDeriv (θ k)))) := by ring
      _ = (starRingEnd ℂ c * c) *
            (cayley (θ k) * starRingEnd ℂ (cayleyDeriv (θ k))) := by rw [hP_mul, one_mul]
  rw [hterm_k, hterm_last, ← mul_add, star_cayley_mul_cayleyDeriv]
  simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofNat, Complex.conj_I,
    Complex.conj_ofReal, ← add_div]
  ring

end ModelCell

/-! ### 4. Positive Riesz $\alpha$-Capacity of the Model Cell -/

section ModelCellCapacity

private lemma intervalIntegral_abs_sub_rpow_half_le {p : ℝ} (hp : -1 < p)
    {s : ℝ} (hs : s ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    ∫⁻ t : ℝ in Ioc (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (|t - s| ^ p) ≤
      2 * ENNReal.ofReal (∫ x : ℝ in (0 : ℝ)..1, x ^ p) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 (s - (-1 / 2 : ℝ)) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 ((1 / 2 : ℝ) - s) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h01 : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hsplit : Ioc (-1 / 2 : ℝ) (1 / 2) =ᵐ[volume] Ioc (-1 / 2 : ℝ) s ∪ Ioc s (1 / 2) := by
    rw [Ioc_union_Ioc_eq_Ioc hs.1.le hs.2]
  rw [setLIntegral_congr hsplit,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), two_mul]
  refine add_le_add ?_ ?_
  · have hleft : IntegrableOn (fun t : ℝ ↦ (s - t) ^ p) (Ioc (-1 / 2 : ℝ) s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mp
        (by simpa using h1.comp_sub_left s |>.symm)
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [show t - s = -(s - t) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)],
      ← ofReal_integral_eq_lintegral_ofReal hleft (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
      ← intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ p) s, sub_self]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval le_rfl
      (sub_nonneg.mpr hs.1.le) (by linarith [hs.2])
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Real.rpow_nonneg hx.1.le _) h01)
  · have hright : IntegrableOn (fun t : ℝ ↦ (t - s) ^ p) (Ioc s (1 / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp (by simpa using h2.comp_sub_right s)
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_pos (sub_pos.mpr ht.1)],
      ← ofReal_integral_eq_lintegral_ofReal hright (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _),
      ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ p) s, sub_self]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval le_rfl
      (sub_nonneg.mpr hs.2) (by linarith [hs.1])
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Real.rpow_nonneg hx.1.le _) h01)

private lemma lintegral_abs_sub_rpow_prod_half_lt_top {p : ℝ} (hp : -1 < p) :
    let ν₀ : Measure ℝ := volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.1 - q.2| ^ p) ∂(ν₀.prod ν₀) < ⊤ := by
  intro ν₀
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, Real.volume_Ioc]; norm_num⟩
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (∫ x : ℝ in (0 : ℝ)..1, x ^ p)
  have hmeas : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 - q.2| ^ p) :=
    ENNReal.measurable_ofReal.comp ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
  rw [lintegral_prod _ hmeas.aemeasurable]; dsimp only
  have hae_s : ∀ᵐ s : ℝ ∂ν₀, (∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ p) ∂ν₀) ≤ 2 * C₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [abs_sub_comm]]
    exact intervalIntegral_abs_sub_rpow_half_le hp hs
  have hint_ub : (∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ p) ∂ν₀ ∂ν₀) ≤ 2 * C₀ :=
    (lintegral_mono_ae hae_s).trans_eq (by simp [lintegral_const, measure_univ])
  exact lt_of_le_of_lt hint_ub (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

private lemma lintegral_prod_abs_sub_rpow_pi_lt_top (d : ℕ) {p : ℝ} (hp : -1 < p) :
    let ν₀ : Measure ℝ := volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))
    let ν : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ν₀)
    ∫⁻ q : (Fin d → ℝ) × (Fin d → ℝ),
      ENNReal.ofReal (∏ j : Fin d, |q.1 j - q.2 j| ^ p) ∂(ν.prod ν) < ⊤ := by
  intro ν₀
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, Real.volume_Ioc]; norm_num⟩
  induction d with
  | zero => intro ν; have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _; simp
  | succ d ih =>
    intro ν
    let ν_d : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ν₀)
    have : IsProbabilityMeasure ν_d := Measure.pi.instIsProbabilityMeasure _
    have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e ν (ν₀.prod ν_d) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ν₀) 0
    let e2 : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ≃ᵐ
        (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) := e.prodCongr e
    have hmp2 : MeasurePreserving e2 (ν.prod ν) ((ν₀.prod ν_d).prod (ν₀.prod ν_d)) :=
      hmp.prod hmp
    let f1 : ℝ × ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (|u.1 - u.2| ^ p)
    let f2 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
      fun v ↦ ENNReal.ofReal (∏ j : Fin d, |v.1 j - v.2 j| ^ p)
    have hf1_meas : Measurable f1 :=
      ENNReal.measurable_ofReal.comp
        ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
    have hf2_meas : Measurable f2 :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun j _ ↦
        (((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply j).comp continuous_snd)).abs.measurable.pow_const _)
    have hcomp_eq : (fun q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦
        ENNReal.ofReal (∏ j : Fin (d + 1), |q.1 j - q.2 j| ^ p)) =
        fun q ↦ (fun z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) ↦
          f1 (z.1.1, z.2.1) * f2 (z.1.2, z.2.2)) (e2 q) := by
      ext ⟨x, y⟩; dsimp only [e2, e, f1, f2]
      rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]; rfl
    have hmeas_prod : Measurable fun z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) ↦
        f1 (z.1.1, z.2.1) * f2 (z.1.2, z.2.2) :=
      (hf1_meas.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).measurable).mul
        (hf2_meas.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)).measurable)
    have hmeas_f2_slice : ∀ x₁ : Fin d → ℝ, Measurable fun x₂ : Fin d → ℝ ↦ f2 (x₁, x₂) :=
      fun _ ↦ hf2_meas.comp (measurable_const.prodMk measurable_id)
    have hmeas_g2 : Measurable fun x₁ : Fin d → ℝ ↦ ∫⁻ x₂ : Fin d → ℝ, f2 (x₁, x₂) ∂ν_d :=
      hf2_meas.lintegral_prod_right'
    have hpull : (∫⁻ q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ),
        (fun z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) ↦
          f1 (z.1.1, z.2.1) * f2 (z.1.2, z.2.2)) (e2 q) ∂(ν.prod ν)) =
        ∫⁻ z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)),
          f1 (z.1.1, z.2.1) * f2 (z.1.2, z.2.2) ∂((ν₀.prod ν_d).prod (ν₀.prod ν_d)) :=
      hmp2.lintegral_comp_emb e2.measurableEmbedding
        (fun z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) ↦ f1 (z.1.1, z.2.1) * f2 (z.1.2, z.2.2))
    rw [hcomp_eq, hpull, lintegral_prod _ hmeas_prod.aemeasurable]
    have hinner : ∀ p₁ : ℝ × (Fin d → ℝ),
        (∫⁻ p₂ : ℝ × (Fin d → ℝ), f1 (p₁.1, p₂.1) * f2 (p₁.2, p₂.2) ∂(ν₀.prod ν_d)) =
          (∫⁻ t₂ : ℝ, f1 (p₁.1, t₂) ∂ν₀) * (∫⁻ x₂ : Fin d → ℝ, f2 (p₁.2, x₂) ∂ν_d) := by
      intro p₁
      have hm1 : Measurable fun p₂ : ℝ × (Fin d → ℝ) ↦ f1 (p₁.1, p₂.1) * f2 (p₁.2, p₂.2) :=
        (hf1_meas.comp (measurable_const.prodMk measurable_fst)).mul
          (hf2_meas.comp (measurable_const.prodMk measurable_snd))
      rw [lintegral_prod _ hm1.aemeasurable]
      calc
        (∫⁻ x : ℝ, ∫⁻ y : Fin d → ℝ, f1 (p₁.1, x) * f2 (p₁.2, y) ∂ν_d ∂ν₀)
            = ∫⁻ x : ℝ, f1 (p₁.1, x) * ∫⁻ y : Fin d → ℝ, f2 (p₁.2, y) ∂ν_d ∂ν₀ :=
              lintegral_congr fun x ↦ lintegral_const_mul _ (hmeas_f2_slice p₁.2)
        _ = (∫⁻ t₂ : ℝ, f1 (p₁.1, t₂) ∂ν₀) * ∫⁻ x₂ : Fin d → ℝ, f2 (p₁.2, x₂) ∂ν_d :=
              lintegral_mul_const _ (hf1_meas.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_congr hinner]
    have hm2 : Measurable fun p₁ : ℝ × (Fin d → ℝ) ↦
        (∫⁻ t₂ : ℝ, f1 (p₁.1, t₂) ∂ν₀) * (∫⁻ x₂ : Fin d → ℝ, f2 (p₁.2, x₂) ∂ν_d) :=
      (hf1_meas.lintegral_prod_right'.comp measurable_fst).mul (hmeas_g2.comp measurable_snd)
    rw [lintegral_prod _ hm2.aemeasurable]
    simp_rw [lintegral_const_mul _ hmeas_g2, lintegral_mul_const _ hf1_meas.lintegral_prod_right',
      ← lintegral_prod _ hf1_meas.aemeasurable, ← lintegral_prod _ hf2_meas.aemeasurable]
    exact ENNReal.mul_lt_top (lintegral_abs_sub_rpow_prod_half_lt_top hp) ih

/-- **Positive Riesz $\alpha$-capacity of the model cell** (Section 3.3): for `2 ≤ m ≤ n` and
`(2 * n - (m - 1)) / 2 < α ≤ n`, the $(m - 1)$-dimensional Cayley cell inside
$\mathcal{Z}(\pi_m) \cap \mathbb{S}_n$ has strictly positive Riesz $\alpha$-capacity. -/
theorem rieszSphereCap_modelCell_pos {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n)
    {α : ℝ} (hα_lo : (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 < α) (hα_hi : α ≤ (n : ℝ)) :
    0 < Complex.rieszSphereCap n α
      ((Complex.euclideanComplexToReal n).symm '' modelCellSet n m hmn) := by
  let d : ℕ := m - 1
  have hd_pos : 1 ≤ d := by omega
  have hd_cast : (d : ℝ) = (m : ℝ) - 1 := by simpa [d] using Nat.cast_sub (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let Φ : (Fin d → ℝ) → EuclideanSpace ℂ (Fin n) := modelCellComplex n m hmn
  have hcay_cont : ∀ j : Fin (m - 1), Continuous fun θ : Fin d → ℝ ↦ cayley (θ j) := fun j ↦
    Continuous.div
      (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply j)).mul
        continuous_const))
      (continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_apply j)).mul
        continuous_const))
      (fun θ ↦ one_sub_ofReal_mul_I_ne_zero (θ j))
  have hΦ_cont : Continuous Φ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)
    by_cases h1 : i.val < m - 1
    · let j : Fin (m - 1) := ⟨i.val, h1⟩
      change Continuous (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i)
      rw [show (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i) =
          fun θ ↦ ((1 / Real.sqrt m : ℝ) : ℂ) * cayley (θ j) by
        ext θ; change (Φ θ).ofLp ⟨j.val, by omega⟩ = _; exact modelCellComplex_apply_of_lt hmn θ j]
      exact continuous_const.mul (hcay_cont j)
    · by_cases h2 : i.val = m - 1
      · change Continuous (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i)
        rw [show (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i) =
            fun θ ↦ ((1 / Real.sqrt m : ℝ) : ℂ) * star (∏ j : Fin (m - 1), cayley (θ j)) by
          ext θ; have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext h2
          rw [hi_eq]; exact modelCellComplex_apply_last hm₂ hmn θ]
        have hprod_cont : ∀ s : Finset (Fin (m - 1)),
            Continuous fun θ : Fin d → ℝ ↦ ∏ j ∈ s, cayley (θ j) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            convert (hcay_cont a).mul ih using 1; ext θ; exact Finset.prod_insert ha
        exact continuous_const.mul (continuous_star.comp (hprod_cont Finset.univ))
      · change Continuous (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i)
        rw [show (fun θ : Fin d → ℝ ↦ (Φ θ).ofLp i) = fun _ ↦ 0 by
          ext θ; exact modelCellComplex_apply_of_ge hm₂ hmn θ (by omega)]
        exact continuous_const
  let Q_cc : Set (Fin d → ℝ) := closedCube d (1 / 2)
  have hQ_cc_comp : IsCompact Q_cc := isCompact_closedCube d (1 / 2)
  have hQ_cc_open : Q_cc ⊆ RealAlgebraic.openCube d := closedCube_subset_openCube (by norm_num)
  let K : Set (EuclideanSpace ℂ (Fin n)) := Φ '' Q_cc
  have hK_comp : IsCompact K := hQ_cc_comp.image hΦ_cont
  have hK_sub : K ⊆ (Complex.euclideanComplexToReal n).symm '' modelCellSet n m hmn := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨modelCellMap n m hmn θ, mem_image_of_mem _ (hQ_cc_open hθ),
      (Complex.euclideanComplexToReal n).symm_apply_apply _⟩
  let ν₀ : Measure ℝ := volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))
  have : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, Real.volume_Ioc]; norm_num⟩
  let ν : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ν₀)
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have hν_Q : ν Q_cc = 1 := by
    have hpi_ioc : ν (Set.pi univ fun _ : Fin d ↦ Ioc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
      rw [Measure.pi_pi]; simp [ν₀, Real.volume_Ioc]; norm_num
    refine le_antisymm prob_le_one (hpi_ioc ▸ measure_mono fun θ hθ j ↦ ?_)
    have hj := hθ j (mem_univ j); rw [abs_le]; exact ⟨by linarith [hj.1], hj.2⟩
  let μ : Measure (EuclideanSpace ℂ (Fin n)) := ν.map Φ
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, preimage_univ]
    exact measure_univ⟩
  have hμK : μ K = 1 := by
    rw [Measure.map_apply hΦ_cont.measurable hK_comp.isClosed.measurableSet]
    exact le_antisymm prob_le_one (hν_Q ▸ measure_mono (subset_preimage_image Φ Q_cc))
  let c₀ : ℝ := (32 / (25 * (m : ℝ))) * (d : ℝ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have haniso_low : ∀ θ ∈ Q_cc, ∀ θ' ∈ Q_cc,
      c₀ * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ)) ≤
        ‖(1 : ℂ) - inner ℂ (Φ θ) (Φ θ')‖ := by
    intro θ hθ θ' hθ'
    have hθ_sp : ‖Φ θ‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using
        (modelCellComplex_mem_boundaryZeroSet hm₂ hmn θ).2
    have hθ'_sp : ‖Φ θ'‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using
        (modelCellComplex_mem_boundaryZeroSet hm₂ hmn θ').2
    have h2inner := Complex.norm_sub_sq_le_two_mul_anisotropicDist_sq hθ_sp hθ'_sp
    let emb : Fin d ↪ Fin n :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsum_ge : (1 / (m : ℝ)) * ((64 / 25 : ℝ) * ∑ j : Fin d, (θ j - θ' j) ^ 2) ≤
        ‖Φ θ - Φ θ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub_le : ∑ j : Fin d, ‖(Φ θ - Φ θ').ofLp (emb j)‖ ^ 2 ≤
          ∑ i : Fin n, ‖(Φ θ - Φ θ').ofLp i‖ ^ 2 := by
        rw [← Finset.sum_map Finset.univ emb (fun i : Fin n ↦ ‖(Φ θ - Φ θ').ofLp i‖ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      refine le_trans ?_ hsub_le
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hjθ : θ j ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [(abs_le.mp (hθ j)).1], (abs_le.mp (hθ j)).2⟩
      have hjθ' : θ' j ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [(abs_le.mp (hθ' j)).1], (abs_le.mp (hθ' j)).2⟩
      have hcoord_diff : (Φ θ - Φ θ').ofLp (emb j) =
          ((1 / Real.sqrt m : ℝ) : ℂ) * (cayley (θ j) - cayley (θ' j)) := by
        have hemb_eq : emb j = ⟨j.val, by omega⟩ := rfl
        rw [PiLp.sub_apply, hemb_eq]; dsimp only [Φ]
        rw [modelCellComplex_apply_of_lt, modelCellComplex_apply_of_lt]; ring
      rw [hcoord_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      have hcay_sq : (64 / 25 : ℝ) * (θ j - θ' j) ^ 2 ≤ ‖cayley (θ j) - cayley (θ' j)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) (norm_cayley_sub_ge_of_mem_Icc hjθ hjθ') 2
        rw [mul_pow, sq_abs] at h1; linarith
      exact mul_le_mul_of_nonneg_left hcay_sq (by positivity)
    let w : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
    let a : Fin d → ℝ := fun j ↦ (θ j - θ' j) ^ 2
    have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_real_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w a
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ sq_nonneg _)
    rw [show ∏ j ∈ Finset.univ, a j ^ w j = ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ)) by
        refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [a, w]
        rw [← sq_abs (θ j - θ' j), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring,
      show ∑ j ∈ Finset.univ, w j * a j = (∑ j : Fin d, (θ j - θ' j) ^ 2) / (d : ℝ) by
        simp only [w, a, one_div, inv_mul_eq_div, ← Finset.sum_div]] at hamgm
    have hd_prod_le : (d : ℝ) * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ)) ≤
        ∑ j : Fin d, (θ j - θ' j) ^ 2 := (le_div_iff₀' hd_real_pos).mp hamgm
    have hchain : (64 / (25 * (m : ℝ))) *
        ((d : ℝ) * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ))) ≤
        2 * ‖(1 : ℂ) - inner ℂ (Φ θ) (Φ θ')‖ := by
      calc
        (64 / (25 * (m : ℝ))) * ((d : ℝ) * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ)))
            ≤ (64 / (25 * (m : ℝ))) * ∑ j : Fin d, (θ j - θ' j) ^ 2 :=
          mul_le_mul_of_nonneg_left hd_prod_le (by positivity)
        _ = (1 / (m : ℝ)) * ((64 / 25 : ℝ) * ∑ j : Fin d, (θ j - θ' j) ^ 2) := by ring
        _ ≤ ‖Φ θ - Φ θ'‖ ^ 2 := hsum_ge
        _ ≤ 2 * ‖(1 : ℂ) - inner ℂ (Φ θ) (Φ θ')‖ := h2inner
    have hring : (64 / (25 * (m : ℝ))) *
        ((d : ℝ) * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ))) =
        2 * (c₀ * ∏ j : Fin d, |θ j - θ' j| ^ ((2 : ℝ) / (d : ℝ))) := by dsimp only [c₀]; ring
    linarith
  have henergy_subcrit : ∀ {β : ℝ}, (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 < β → β < (n : ℝ) →
      Complex.rieszSphereEnergy n β μ < ⊤ := by
    intro β hβ_lo hβ_hi
    rw [Complex.rieszSphereEnergy_map n β hΦ_cont.measurable]
    let p : ℝ := 2 * (β - (n : ℝ)) / (d : ℝ)
    have hp_gt : -1 < p := by dsimp only [p]; rw [lt_div_iff₀ hd_real_pos]; linarith [hd_cast]
    have hQ_prod : ∀ᵐ q : (Fin d → ℝ) × (Fin d → ℝ) ∂(ν.prod ν), q.1 ∈ Q_cc ∧ q.2 ∈ Q_cc := by
      have h1 : ∀ᵐ θ : Fin d → ℝ ∂ν, θ ∈ Q_cc :=
        ae_iff.mpr ((prob_compl_eq_zero_iff hQ_cc_comp.isClosed.measurableSet).mpr hν_Q)
      exact (Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae h1)
    have hne_coord : ∀ᵐ q : (Fin d → ℝ) × (Fin d → ℝ) ∂(ν.prod ν),
        ∀ j : Fin d, q.1 j ≠ q.2 j := by
      rw [ae_all_iff]; intro j; rw [ae_iff]
      rw [show {q : (Fin d → ℝ) × (Fin d → ℝ) | ¬ q.1 j ≠ q.2 j} =
          {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 j = q.2 j} by ext q; simp]
      have hmeas_eq : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 j = q.2 j} :=
        (isClosed_eq ((continuous_apply j).comp continuous_fst)
          ((continuous_apply j).comp continuous_snd)).measurableSet
      rw [Measure.prod_apply hmeas_eq]
      have hslice : ∀ θ : Fin d → ℝ, ν {a : Fin d → ℝ | θ j = a j} = 0 := by
        intro θ
        have hsub : {a : Fin d → ℝ | θ j = a j} ⊆
            Set.pi univ (fun i : Fin d ↦ if i = j then {θ j} else univ) := by
          intro θ' hθ' i _; simp only [mem_ofPred_eq] at hθ'
          by_cases hij : i = j
          · subst hij; simp [hθ']
          · simp [hij]
        refine measure_mono_null hsub ?_
        rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ν₀])
      simp [hslice]
    have hae_le : ∀ᵐ q : (Fin d → ℝ) × (Fin d → ℝ) ∂(ν.prod ν),
        Complex.rieszSphereKernel n β ‖(1 : ℂ) - inner ℂ (Φ q.1) (Φ q.2)‖ ≤
          ENNReal.ofReal (c₀ ^ (β - (n : ℝ))) *
            ENNReal.ofReal (∏ j : Fin d, |q.1 j - q.2 j| ^ p) := by
      filter_upwards [hQ_prod, hne_coord] with q ⟨hq1, hq2⟩ hq_ne
      have hprod_pos : 0 < ∏ j : Fin d, |q.1 j - q.2 j| ^ ((2 : ℝ) / (d : ℝ)) :=
        Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hq_ne j))) _
      have hlow_pos : 0 < c₀ * ∏ j : Fin d, |q.1 j - q.2 j| ^ ((2 : ℝ) / (d : ℝ)) :=
        mul_pos hc₀_pos hprod_pos
      have hdom := haniso_low q.1 hq1 q.2 hq2
      calc
        Complex.rieszSphereKernel n β ‖(1 : ℂ) - inner ℂ (Φ q.1) (Φ q.2)‖
            ≤ Complex.rieszSphereKernel n β
                (c₀ * ∏ j : Fin d, |q.1 j - q.2 j| ^ ((2 : ℝ) / (d : ℝ))) :=
              Complex.rieszSphereKernel_antitone_on_Ioi hβ_hi.le hlow_pos
                (lt_of_lt_of_le hlow_pos hdom) hdom
        _ = ENNReal.ofReal
              ((c₀ * ∏ j : Fin d, |q.1 j - q.2 j| ^ ((2 : ℝ) / (d : ℝ))) ^ (β - (n : ℝ))) :=
            Complex.rieszSphereKernel_of_lt hlow_pos hβ_hi
        _ = ENNReal.ofReal (c₀ ^ (β - (n : ℝ))) *
              ENNReal.ofReal (∏ j : Fin d, |q.1 j - q.2 j| ^ p) := by
            rw [Real.mul_rpow hc₀_pos.le hprod_pos.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hc₀_pos.le _),
              prod_rpow_of_nonneg _ fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
            congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp only [p]; ring
    exact lt_of_le_of_lt ((lintegral_mono_ae hae_le).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_prod_abs_sub_rpow_pi_lt_top d hp_gt))
  by_cases hα_lt : α < (n : ℝ)
  · exact Complex.rieszSphereCap_pos_of_mem_compact hK_comp hK_sub hμK (henergy_subcrit hα_lo hα_lt)
  · have hα_eq : α = (n : ℝ) := le_antisymm hα_hi (not_lt.mp hα_lt)
    subst hα_eq
    let β : ℝ := (n : ℝ) - 1 / 4
    have hβ_lo : (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 < β := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
      dsimp only [β]; linarith [hd_cast]
    have hβ_hi : β < (n : ℝ) := by dsimp only [β]; linarith
    let C_log : ℝ := 4 * (Real.exp 1) ^ (1 / 4 : ℝ)
    have hC_log_pos : 0 < C_log := by dsimp [C_log]; positivity
    have hker_le : ∀ t : ℝ,
        Complex.rieszSphereKernel n (n : ℝ) t ≤
          ENNReal.ofReal C_log * Complex.rieszSphereKernel n β t := by
      intro t
      by_cases ht : t ≤ 0
      · rw [Complex.rieszSphereKernel_of_nonpos ht, Complex.rieszSphereKernel_of_nonpos ht,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_log_pos).ne']
      · push Not at ht
        rw [Complex.rieszSphereKernel_of_eq ht, Complex.rieszSphereKernel_of_lt ht hβ_hi,
          ← ENNReal.ofReal_mul hC_log_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hu_pos : 0 < Real.exp 1 / t := div_pos (Real.exp_pos 1) ht
        have hlog_ub : Real.log ((Real.exp 1 / t) ^ (1 / 4 : ℝ)) ≤
            (Real.exp 1 / t) ^ (1 / 4 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))]
        have hrpow_id : (Real.exp 1 / t) ^ (1 / 4 : ℝ) =
            (Real.exp 1) ^ (1 / 4 : ℝ) * t ^ (β - (n : ℝ)) := by
          rw [Real.div_rpow (Real.exp_pos 1).le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
          congr 2; dsimp only [β]; ring
        calc
          Real.log (Real.exp 1 / t) = 4 * Real.log ((Real.exp 1 / t) ^ (1 / 4 : ℝ)) := by
            rw [Real.log_rpow hu_pos]; ring
          _ ≤ 4 * ((Real.exp 1 / t) ^ (1 / 4 : ℝ)) := by linarith
          _ = C_log * t ^ (β - (n : ℝ)) := by rw [hrpow_id]; dsimp [C_log]; ring
    have hEn_le : Complex.rieszSphereEnergy n (n : ℝ) μ ≤
        ENNReal.ofReal C_log * Complex.rieszSphereEnergy n β μ := by
      rw [Complex.rieszSphereEnergy_def, Complex.rieszSphereEnergy_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun p ↦ hker_le _
    exact Complex.rieszSphereCap_pos_of_mem_compact hK_comp hK_sub hμK
      (lt_of_le_of_lt hEn_le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (henergy_subcrit hβ_lo hβ_hi)))

end ModelCellCapacity

/-! ### 5. Conjecture and Theorem 3 -/

section MainTheorem

/-- Maximum real Nash submanifold dimension predicate for the boundary zero set
$\mathcal{Z}(p) \cap \mathbb{S}_n$: `(Complex.euclideanComplexToReal n) '' boundaryZeroSet p`
contains a `d`-dimensional Nash submanifold and no Nash submanifold of any strictly larger
dimension `d' > d`. -/
def HasMaxBoundarySubmanifoldDim {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (d : ℕ) : Prop :=
  (∃ M : Set (Fin (2 * n) → ℝ),
    M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p ∧
    RealAlgebraic.IsNashSubmanifold d M) ∧
  ∀ d' : ℕ, d < d' → ∀ M : Set (Fin (2 * n) → ℝ),
    M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p →
    ¬ RealAlgebraic.IsNashSubmanifold d' M

/-- Definitional unfolding of `HasMaxBoundarySubmanifoldDim`. -/
theorem hasMaxBoundarySubmanifoldDim_def {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (d : ℕ) :
    HasMaxBoundarySubmanifoldDim p d =
      ((∃ M : Set (Fin (2 * n) → ℝ),
        M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p ∧
        RealAlgebraic.IsNashSubmanifold d M) ∧
      ∀ d' : ℕ, d < d' → ∀ M : Set (Fin (2 * n) → ℝ),
        M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p →
        ¬ RealAlgebraic.IsNashSubmanifold d' M) :=
  rfl

/-- Characterization of `HasMaxBoundarySubmanifoldDim`. -/
@[simp]
theorem hasMaxBoundarySubmanifoldDim_iff {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {d : ℕ} :
    HasMaxBoundarySubmanifoldDim p d ↔
      (∃ M : Set (Fin (2 * n) → ℝ),
        M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p ∧
        RealAlgebraic.IsNashSubmanifold d M) ∧
      ∀ d' : ℕ, d < d' → ∀ M : Set (Fin (2 * n) → ℝ),
        M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p →
        ¬ RealAlgebraic.IsNashSubmanifold d' M :=
  Iff.rfl

/-- **Vavitsas–Zarvalis Conjecture.**
Let $p \in \mathbb{C}[z_1, \dots, z_n]$ be zero-free on the open unit ball $\mathbb{B}_n$, and
suppose $\mathcal{Z}(p) \cap \mathbb{S}_n$ contains a real Nash submanifold of $\mathbb{R}^{2n}$
of dimension $m - 1$ ($2 \le m \le n$) and no Nash submanifold of any strictly higher dimension.
Then $p$ is cyclic in $D_\alpha(\mathbb{B}_n)$ if and only if
$\alpha \le \frac{2n - (m - 1)}{2}$. -/
def VavitsasZarvalisConjecture : Prop :=
  ∀ (n m : ℕ), 2 ≤ m → m ≤ n →
    ∀ (p : MvPolynomial (Fin n) ℂ),
      IsZeroFreeOnBall p → HasMaxBoundarySubmanifoldDim p (m - 1) →
      ∀ (α : ℝ),
        Complex.BallDirichletSpace.IsCyclic (Complex.BallDirichletSpace.ofMvPolynomial n α p) ↔
          α ≤ (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2

/-- Definitional unfolding of `VavitsasZarvalisConjecture`. -/
theorem vavitsasZarvalisConjecture_def :
    VavitsasZarvalisConjecture =
      ∀ (n m : ℕ), 2 ≤ m → m ≤ n →
        ∀ (p : MvPolynomial (Fin n) ℂ),
          IsZeroFreeOnBall p → HasMaxBoundarySubmanifoldDim p (m - 1) →
          ∀ (α : ℝ),
            Complex.BallDirichletSpace.IsCyclic (Complex.BallDirichletSpace.ofMvPolynomial n α p) ↔
              α ≤ (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 :=
  rfl

/-- Characterization of `VavitsasZarvalisConjecture`. -/
@[simp]
theorem vavitsasZarvalisConjecture_iff :
    VavitsasZarvalisConjecture ↔
      ∀ (n m : ℕ), 2 ≤ m → m ≤ n →
        ∀ (p : MvPolynomial (Fin n) ℂ),
          IsZeroFreeOnBall p → HasMaxBoundarySubmanifoldDim p (m - 1) →
          ∀ (α : ℝ),
            Complex.BallDirichletSpace.IsCyclic (Complex.BallDirichletSpace.ofMvPolynomial n α p) ↔
              α ≤ (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 :=
  Iff.rfl

private lemma isNashDiffeomorphismOn_cast_dim {d₁ d₂ m : ℕ} (h : d₁ = d₂)
    {Ψ : (Fin d₁ → ℝ) → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hΨ : RealAlgebraic.IsNashDiffeomorphismOn d₁ d₁ Ψ (RealAlgebraic.openCube d₁) S) :
    RealAlgebraic.IsNashDiffeomorphismOn d₂ d₂
      (fun θ ↦ Ψ (h.symm ▸ θ)) (RealAlgebraic.openCube d₂) S := by
  subst h; exact hΨ

private lemma exists_nash_openCube_cell_of_hasMaxBoundarySubmanifoldDim {n m : ℕ} (hm₂ : 2 ≤ m)
    {p : MvPolynomial (Fin n) ℂ} (hdim : HasMaxBoundarySubmanifoldDim p (m - 1)) :
    ∃ (N' : Set (Fin (2 * n) → ℝ)) (Ψ : (Fin (m - 1) → ℝ) → Fin (2 * n) → ℝ),
      N' ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p ∧
      RealAlgebraic.IsNashSubmanifold (m - 1) N' ∧
      RealAlgebraic.IsNashDiffeomorphismOn (m - 1) (m - 1) Ψ
        (RealAlgebraic.openCube (m - 1)) N' := by
  obtain ⟨⟨M₀, hM₀_sub, hM₀_nash⟩, hmax⟩ := hdim
  obtain ⟨k, d, C, Ψ, hunion, _, _, hC_nash, hC_dim, hΨ⟩ :=
    hM₀_nash.isSemialgebraic.exists_nash_openCube_partition
  have hdim_union : ((m - 1 : ℕ) : WithBot ℕ∞) = ⨆ i : Fin k, ((d i : ℕ) : WithBot ℕ∞) := by
    rw [← hM₀_nash.semialgebraicDim_eq, hunion,
      TauCeti.semialgebraicDim_iUnion_of_isLocallyClosed fun i ↦
        (hC_nash i).isAnalyticSubmanifold.isLocallyClosed]
    exact iSup_congr fun i ↦ hC_dim i
  have hex_ge : ∃ i₀ : Fin k, m - 1 ≤ d i₀ := by
    by_contra hall; push Not at hall
    have hle : ((m - 1 : ℕ) : WithBot ℕ∞) ≤ ((m - 2 : ℕ) : WithBot ℕ∞) := by
      rw [hdim_union]
      refine iSup_le fun i ↦ ?_
      have hi : d i ≤ m - 2 := by have := hall i; omega
      exact_mod_cast hi
    have hnat : m - 1 ≤ m - 2 := by exact_mod_cast hle
    omega
  obtain ⟨i₀, hi₀_ge⟩ := hex_ge
  have hCi₀_sub : C i₀ ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p :=
    (hunion ▸ Set.subset_iUnion C i₀).trans hM₀_sub
  have hd_eq : d i₀ = m - 1 := le_antisymm
    (not_lt.mp fun hgt ↦ hmax (d i₀) hgt (C i₀) hCi₀_sub (hC_nash i₀)) hi₀_ge
  exact ⟨C i₀, fun θ ↦ Ψ i₀ (hd_eq.symm ▸ θ), hCi₀_sub, hd_eq ▸ hC_nash i₀,
    isNashDiffeomorphismOn_cast_dim hd_eq (hΨ i₀)⟩

/-- **Vavitsas–Zarvalis Theorem 3.**
Let $p \in \mathbb{C}[z_1, \dots, z_n]$ be zero-free on the open unit ball $\mathbb{B}_n$, and
suppose $\mathcal{Z}(p) \cap \mathbb{S}_n$ contains a real Nash submanifold of $\mathbb{R}^{2n}$
of dimension $m - 1$ ($2 \le m \le n$) and no Nash submanifold of any strictly higher dimension.
Then $p$ is not cyclic in $D_\alpha(\mathbb{B}_n)$ whenever
$\alpha > \frac{2n - (m - 1)}{2}$. -/
theorem theorem_non_cyclicity {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n)
    {p : MvPolynomial (Fin n) ℂ} (hp : IsZeroFreeOnBall p)
    (hdim : HasMaxBoundarySubmanifoldDim p (m - 1))
    {α : ℝ} (hα : (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 < α) :
    ¬ Complex.BallDirichletSpace.IsCyclic (Complex.BallDirichletSpace.ofMvPolynomial n α p) := by
  have hn₁ : 1 ≤ n := by omega
  have hm₁ : 1 ≤ m - 1 := by omega
  have hmn_sub : m - 1 ≤ n - 1 := by omega
  obtain ⟨N', Ψ, hN'_sub, hN'_nash, hΨ⟩ :=
    exists_nash_openCube_cell_of_hasMaxBoundarySubmanifoldDim hm₂ hdim
  have hΨ_sub : Ψ '' RealAlgebraic.openCube (m - 1) ⊆
      (Complex.euclideanComplexToReal n) '' boundaryZeroSet p := hΨ.bijOn.image_eq ▸ hN'_sub
  have hΦ_sub : (modelCellMap n m hmn) '' RealAlgebraic.openCube (m - 1) ⊆
      (Complex.euclideanComplexToReal n) '' boundaryZeroSet (modelPoly n m hmn) := by
    rintro _ ⟨θ, _, rfl⟩; exact mem_image_of_mem _ (modelCellComplex_mem_boundaryZeroSet hm₂ hmn θ)
  have hΦ_ct : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal n).symm ∘ modelCellMap n m hmn)
      (RealAlgebraic.openCube (m - 1)) := by
    have heq_fn : ((Complex.euclideanComplexToReal n).symm ∘ modelCellMap n m hmn) =
        modelCellComplex n m hmn :=
      funext fun θ ↦
        (Complex.euclideanComplexToReal n).symm_apply_apply (modelCellComplex n m hmn θ)
    rw [heq_fn]; exact isComplexTangentialOn_modelCellComplex hm₂ hmn
  let α' : ℝ := min α (n : ℝ)
  have hα'_lo : (2 * (n : ℝ) - ((m : ℝ) - 1)) / 2 < α' :=
    lt_min hα (by have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm₂; linarith)
  have hα'_pos : 0 < α' := by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
  have hα'_hi : α' ≤ (n : ℝ) := min_le_right _ _
  have hcap_N' : 0 < Complex.rieszSphereCap n α' ((Complex.euclideanComplexToReal n).symm '' N') :=
    (proposition_riesz_invariance hm₁ hmn_sub hα'_pos hα'_hi
      (isNashSubmanifold_modelCellSet hm₂ hmn) hN'_nash
      (isNashDiffeomorphismOn_modelCellMap hm₂ hmn) hΨ
      (mapsTo_lift_sphere_of_subset_image_boundaryZeroSet hΦ_sub)
      (mapsTo_lift_sphere_of_subset_image_boundaryZeroSet hΨ_sub)
      hΦ_ct (boundaryZeroSet_nash_cell_properties hp hΨ hN'_sub).2.1).mp
      (rieszSphereCap_modelCell_pos hm₂ hmn hα'_lo hα'_hi)
  obtain ⟨K, hKN', hK_comp, μ, _, hμK, hE⟩ := Complex.rieszSphereCap_pos_iff.mp hcap_N'
  have hK_bz : K ⊆ boundaryZeroSet p := fun ζ hζK ↦ by
    obtain ⟨y, hyN', hyζ⟩ := hKN' hζK
    obtain ⟨z, hz_bz, hzy⟩ := hN'_sub hyN'
    rwa [show ζ = z by rw [← hyζ, ← hzy, ContinuousLinearEquiv.symm_apply_apply]]
  exact fun hcyc ↦
    Complex.BallDirichletSpace.not_isCyclic_of_exists_measure_finite_energy hn₁ hα'_pos hα'_hi
      hK_comp (fun ζ hζK ↦ (hK_bz hζK).2) hμK hE (fun ζ hζK ↦ (hK_bz hζK).1)
      (hcyc.of_le_alpha hn₁ (min_le_left α (n : ℝ)))

end MainTheorem

/-! ### 6. Joint Non-Vacuity Witness on `modelPoly` -/

section NonVacuityWitness

/-- Every model polynomial `modelPoly n m hmn` (`2 ≤ m ≤ n`) has maximum boundary-submanifold
dimension `m - 1`. -/
theorem hasMaxBoundarySubmanifoldDim_modelPoly {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    HasMaxBoundarySubmanifoldDim (modelPoly n m hmn) (m - 1) := by
  refine ⟨⟨modelCellSet n m hmn, ?_, isNashSubmanifold_modelCellSet hm₂ hmn⟩, ?_⟩
  · rintro _ ⟨θ, _, rfl⟩; exact mem_image_of_mem _ (modelCellComplex_mem_boundaryZeroSet hm₂ hmn θ)
  · intro d' hd' M hM_sub hM_nash
    let proj : (Fin (2 * n) → ℝ) → (Fin (2 * m) → ℝ) := fun y k ↦ y ⟨k.val, by omega⟩
    let lift : (Fin (2 * m) → ℝ) → (Fin (2 * n) → ℝ) :=
      fun u k ↦ if hk : k.val < 2 * m then u ⟨k.val, hk⟩ else 0
    have hlift_cont : Continuous lift := continuous_pi fun k ↦ by
      by_cases hk : k.val < 2 * m
      · rw [show (fun u : Fin (2 * m) → ℝ ↦ lift u k) = fun u ↦ u ⟨k.val, hk⟩ by
          ext u; simp [lift, hk]]
        exact continuous_apply _
      · rw [show (fun u : Fin (2 * m) → ℝ ↦ lift u k) = fun _ ↦ 0 by ext u; simp [lift, hk]]
        exact continuous_const
    have htail_zero : ∀ y ∈ (Complex.euclideanComplexToReal n) ''
        boundaryZeroSet (modelPoly n m hmn), ∀ k : Fin (2 * n), 2 * m ≤ k.val → y k = 0 := by
      rintro _ ⟨z, hz, rfl⟩ k hk
      let i : Fin n := ⟨k.val / 2, by omega⟩
      have hcoord : z.ofLp i = 0 :=
        ((mem_boundaryZeroSet_modelPoly_iff (by omega) hmn).mp hz).2.1 i (by dsimp [i]; omega)
      rw [show k = ⟨2 * i.val + k.val % 2, by dsimp [i]; omega⟩ by ext; dsimp [i]; omega]
      rcases Nat.mod_two_eq_zero_or_one k.val with hmod | hmod
      · simp only [hmod, add_zero]
        rw [Complex.euclideanComplexToReal_apply_two_mul, hcoord, Complex.zero_re]
      · simp only [hmod]
        rw [Complex.euclideanComplexToReal_apply_two_mul_add_one, hcoord, Complex.zero_im]
    have hleft_M : ∀ x : M, lift (proj x.1) = x.1 := fun x ↦ by
      ext k; by_cases hk : k.val < 2 * m
      · simp [lift, proj, hk]
      · simp [lift, hk, htail_zero x.1 (hM_sub x.2) k (by omega)]
    have hemb : IsEmbedding (fun x : M ↦ proj x.1) := by
      refine ⟨IsInducing.of_comp
          ((continuous_pi fun _ ↦ continuous_apply _).comp continuous_subtype_val) hlift_cont ?_,
        fun x y hxy ↦ Subtype.ext (by rw [← hleft_M x, ← hleft_M y, hxy])⟩
      rw [show (lift ∘ fun x : M ↦ proj x.1) = Subtype.val from funext hleft_M]
      exact IsInducing.subtypeVal
    have hmaps_m : range (fun x : M ↦ proj x.1) ⊆
        (Complex.euclideanComplexToReal m) '' boundaryZeroSet (modelPoly m m le_rfl) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hM_sub x.2
      have hprops := (mem_boundaryZeroSet_modelPoly_iff (by omega) hmn).mp hz
      refine ⟨WithLp.toLp 2 fun j : Fin m ↦ z.ofLp ⟨j.val, j.isLt.trans_le hmn⟩,
        (mem_boundaryZeroSet_modelPoly_iff (by omega) le_rfl).mpr
          ⟨hprops.1, fun i hi ↦ absurd hi (not_le.mpr i.isLt), hprops.2.2⟩, ?_⟩
      ext k
      let j : Fin m := ⟨k.val / 2, by omega⟩
      rw [show k = ⟨2 * j.val + k.val % 2, by dsimp [j]; omega⟩ by ext; dsimp [j]; omega]
      rcases Nat.mod_two_eq_zero_or_one k.val with hmod | hmod
      · simp only [hmod, add_zero, proj, ← hzy]
        rw [Complex.euclideanComplexToReal_apply_two_mul]
        have hidx_eq : (⟨2 * j.val, by dsimp [j]; omega⟩ : Fin (2 * n)) =
            ⟨2 * (⟨j.val, j.isLt.trans_le hmn⟩ : Fin n).val, by omega⟩ := rfl
        rw [hidx_eq, Complex.euclideanComplexToReal_apply_two_mul]
      · simp only [hmod, proj, ← hzy]
        rw [Complex.euclideanComplexToReal_apply_two_mul_add_one]
        have hidx_eq : (⟨2 * j.val + 1, by dsimp [j]; omega⟩ : Fin (2 * n)) =
            ⟨2 * (⟨j.val, j.isLt.trans_le hmn⟩ : Fin n).val + 1, by omega⟩ := rfl
        rw [hidx_eq, Complex.euclideanComplexToReal_apply_two_mul_add_one]
    have hdim_le : ((d' : ℕ) : WithBot ℕ∞) ≤
        TauCeti.semialgebraicDim
          ((Complex.euclideanComplexToReal m) '' boundaryZeroSet (modelPoly m m le_rfl)) := by
      rw [← hM_nash.semialgebraicDim_eq]
      exact TauCeti.semialgebraicDim_le_of_isEmbedding hemb hmaps_m
    obtain ⟨k, d, C, Ψ, hunion, _, _, hC_nash, hC_dim, hΨ⟩ :=
      (isSemialgebraic_boundaryZeroSet (modelPoly m m le_rfl)).exists_nash_openCube_partition
    rw [hunion, TauCeti.semialgebraicDim_iUnion_of_isLocallyClosed fun i ↦
      (hC_nash i).isAnalyticSubmanifold.isLocallyClosed] at hdim_le
    have hdim_bound : (⨆ i : Fin k, TauCeti.semialgebraicDim (C i)) ≤
        ((m - 1 : ℕ) : WithBot ℕ∞) := by
      refine iSup_le fun i ↦ ?_; rw [hC_dim i]
      have hi : d i ≤ m - 1 :=
        (boundaryZeroSet_nash_cell_properties
          (isZeroFreeOnBall_modelPoly (by omega) le_rfl) (hΨ i)
          (hunion ▸ Set.subset_iUnion C i)).2.2.2
      exact_mod_cast hi
    have hd'_le : d' ≤ m - 1 := by exact_mod_cast hdim_le.trans hdim_bound
    omega

/-- Concrete joint non-vacuity witness for `theorem_non_cyclicity` in $\mathbb{C}^2$ (`n = 2`,
`m = 2`, $\alpha = 2 > 3/2$): the model polynomial $\pi_2(z_1, z_2) = 1 - 2 z_1 z_2$ satisfies all
hypotheses of `theorem_non_cyclicity` and is not cyclic in the classical Dirichlet space
$D_2(\mathbb{B}_2)$. -/
theorem theorem_non_cyclicity_modelPoly_fin_two :
    IsZeroFreeOnBall (modelPoly 2 2 le_rfl) ∧
    HasMaxBoundarySubmanifoldDim (modelPoly 2 2 le_rfl) 1 ∧
    ¬ Complex.BallDirichletSpace.IsCyclic
      (Complex.BallDirichletSpace.ofMvPolynomial 2 2 (modelPoly 2 2 le_rfl)) :=
  ⟨isZeroFreeOnBall_modelPoly (by omega) le_rfl,
    hasMaxBoundarySubmanifoldDim_modelPoly (by omega) le_rfl,
    theorem_non_cyclicity (by omega) le_rfl
      (isZeroFreeOnBall_modelPoly (by omega) le_rfl)
      (hasMaxBoundarySubmanifoldDim_modelPoly (by omega) le_rfl) (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2405_03020

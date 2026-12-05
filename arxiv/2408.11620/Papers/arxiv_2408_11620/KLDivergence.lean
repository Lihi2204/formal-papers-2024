module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11620.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Kullback-Leibler Divergence, Data Processing, and Pinsker's Inequality

Elementary and variational properties of the generalized Kullback-Leibler divergence `klVec`
and `klMat` used throughout the analysis of Annealed Sinkhorn: nonnegativity, identity of
indiscernibles, Fenchel-Young duality bounds, three-point Bregman identities, marginal
contraction (data processing inequality), continuity, and Pinsker's inequality.

## Main declarations

* `Papers.arxiv_2408_11620.klVec_nonneg`, `klMat_nonneg`: nonnegativity of KL divergence.
* `Papers.arxiv_2408_11620.klVec_eq_zero_iff`, `klMat_eq_zero_iff`: zero characterization.
* `Papers.arxiv_2408_11620.klMat_refPlan_le_log`: entropy bound `KL(π | π^ref) ≤ log(mn)`.
* `Papers.arxiv_2408_11620.klVec_three_point`, `klMat_three_point`: three-point identities.
* `Papers.arxiv_2408_11620.klVec_rowMarginals_le_klMat`, `klVec_colMarginals_le_klMat`:
  data processing inequality for row and column marginals.
* `Papers.arxiv_2408_11620.l1NormVec_sub_le_sqrt_two_mul_klVec`: Pinsker's inequality.
* `Papers.arxiv_2408_11620.scalar_kl_fenchel_young`: scalar Fenchel-Young inequality for KL.

## Source correspondence

* `main.tex`: Section 1.1 (`KL` definition), Lemma `lem:pinsker`
  (lines 357-359), Section 3.1 (`0 ≤ KL(π | π^ref) ≤ log(mn)`, line 392), Lemma
  `lem:duality-proxy` (lines 501-535), and Appendix C (`lem:relative-smoothness`, line 773).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Scalar KL term and Fenchel-Young inequality -/

private noncomputable def scalarKL (x y : ℝ) : ℝ :=
  x * Real.log (x / y) - x + y

private lemma scalarKL_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ scalarKL x y := by
  unfold scalarKL
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hy.le]
  · have hlog : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hx_pos)
    have hlog' : 1 - y / x ≤ Real.log (x / y) := by
      have hinv : Real.log (y / x) = -Real.log (x / y) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hmul : x * (1 - y / x) ≤ x * Real.log (x / y) :=
      mul_le_mul_of_nonneg_left hlog' hx_pos.le
    have hsimp : x * (1 - y / x) = x - y := by
      field_simp [hx_pos.ne']
    linarith

private lemma scalarKL_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    scalarKL x y = 0 ↔ x = y := by
  constructor
  · intro h0
    rcases hx.eq_or_lt with rfl | hx_pos
    · unfold scalarKL at h0
      simp at h0
      linarith
    · by_contra hne
      have hyx_ne : y / x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx_pos.ne').mp h1).symm
      have hlog_lt : Real.log (y / x) < y / x - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hy hx_pos) hyx_ne
      have hinv : Real.log (y / x) = -Real.log (x / y) := by
        rw [← Real.log_inv, inv_div]
      have hlog_gt : 1 - y / x < Real.log (x / y) := by linarith
      have hmul : x * (1 - y / x) < x * Real.log (x / y) :=
        mul_lt_mul_of_pos_left hlog_gt hx_pos
      have hsimp : x * (1 - y / x) = x - y := by
        field_simp [hx_pos.ne']
      unfold scalarKL at h0
      linarith
  · rintro rfl
    unfold scalarKL
    rw [div_self hy.ne', Real.log_one]
    ring

/-- Scalar Fenchel-Young inequality for the generalized KL divergence:
`x * z - y * (exp z - 1) ≤ x * log (x / y) - x + y` for `x ≥ 0` and `y > 0`. -/
theorem scalar_kl_fenchel_young {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * z - y * (Real.exp z - 1) ≤ x * Real.log (x / y) - x + y := by
  have hy' : 0 < y * Real.exp z := mul_pos hy (Real.exp_pos z)
  have hnonneg : 0 ≤ scalarKL x (y * Real.exp z) := scalarKL_nonneg hx hy'
  unfold scalarKL at hnonneg
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul, zero_sub] at hnonneg ⊢
    linarith [Real.add_one_le_exp z]
  · have hlog : Real.log (x / (y * Real.exp z)) = Real.log (x / y) - z := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hx_pos hy).ne' (Real.exp_pos z).ne',
        Real.log_exp]
    rw [hlog] at hnonneg
    linarith

/-- Equality holds in `scalar_kl_fenchel_young` if and only if `x = y * exp z`. -/
theorem scalar_kl_fenchel_young_eq_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * z - y * (Real.exp z - 1) = x * Real.log (x / y) - x + y ↔ x = y * Real.exp z := by
  have hy' : 0 < y * Real.exp z := mul_pos hy (Real.exp_pos z)
  have hiff := scalarKL_eq_zero_iff hx hy'
  unfold scalarKL at hiff
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul, zero_sub] at hiff ⊢
    constructor
    · intro h
      have hexp : Real.exp z = 1 := by
        have : y * (Real.exp z - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with hy0 | h1
        · exact absurd hy0 hy.ne'
        · linarith
      linarith [Real.exp_pos z]
    · intro h
      exact absurd h.symm hy'.ne'
  · have hlog : Real.log (x / (y * Real.exp z)) = Real.log (x / y) - z := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hx_pos hy).ne' (Real.exp_pos z).ne',
        Real.log_exp]
    rw [hlog] at hiff
    constructor
    · intro heq
      exact hiff.mp (by linarith)
    · intro hxy
      have h0 := hiff.mpr hxy
      linarith

/-! ### Nonnegativity, zero characterization, upper bound, and continuity -/

/-- Nonnegativity of vector KL divergence `0 ≤ KL(a | b)` for `a ≥ 0` and `b > 0`. -/
theorem klVec_nonneg {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    0 ≤ klVec a b := by
  rw [klVec_def]
  exact Finset.sum_nonneg fun i _ ↦ scalarKL_nonneg (ha i) (hb i)

/-- Nonnegativity of matrix KL divergence `0 ≤ KL(π | γ)` for `π ≥ 0` and `γ > 0`. -/
theorem klMat_nonneg {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) :
    0 ≤ klMat π γ := by
  rw [klMat_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    scalarKL_nonneg (hπ i j) (hγ i j)

/-- `KL(a | b) = 0` if and only if `a = b`, for `a ≥ 0` and `b > 0`. -/
theorem klVec_eq_zero_iff {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    klVec a b = 0 ↔ a = b := by
  rw [klVec_def]
  have hsum : ∑ i, (a i * Real.log (a i / b i) - a i + b i) = ∑ i, scalarKL (a i) (b i) :=
    rfl
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ scalarKL_nonneg (ha i) (hb i)]
  simp only [Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ funext fun i ↦ (scalarKL_eq_zero_iff (ha i) (hb i)).mp (h i),
    fun h i ↦ (scalarKL_eq_zero_iff (ha i) (hb i)).mpr (congrFun h i)⟩

/-- `KL(π | γ) = 0` if and only if `π = γ`, for `π ≥ 0` and `γ > 0`. -/
theorem klMat_eq_zero_iff {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) :
    klMat π γ = 0 ↔ π = γ := by
  rw [klMat_def]
  have hsum : ∑ i, ∑ j, (π i j * Real.log (π i j / γ i j) - π i j + γ i j) =
      ∑ i, ∑ j, scalarKL (π i j) (γ i j) := rfl
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ scalarKL_nonneg (hπ i j) (hγ i j)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      scalarKL_nonneg (hπ i j') (hγ i j')).mp (h i) j (Finset.mem_univ j)
    exact (scalarKL_eq_zero_iff (hπ i j) (hγ i j)).mp hij
  · rintro rfl i
    exact Finset.sum_eq_zero fun j _ ↦ (scalarKL_eq_zero_iff (hπ i j) (hγ i j)).mpr rfl

/-- Nonnegativity of `klVec` under support compatibility (`b i = 0 → a i = 0`). -/
theorem klVec_nonneg_of_support {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hsupp : ∀ i, b i = 0 → a i = 0) :
    0 ≤ klVec a b := by
  rw [klVec_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases (hb i).eq_or_lt with hbi0 | hbi_pos
  · simp [← hbi0, hsupp i hbi0.symm]
  · exact scalarKL_nonneg (ha i) hbi_pos

/-- Nonnegativity of `klMat` under support compatibility (`γ i j = 0 → π i j = 0`). -/
theorem klMat_nonneg_of_support {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 ≤ γ i j)
    (hsupp : ∀ i j, γ i j = 0 → π i j = 0) :
    0 ≤ klMat π γ := by
  rw [klMat_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rcases (hγ i j).eq_or_lt with h0 | hpos
  · simp [← h0, hsupp i j h0.symm]
  · exact scalarKL_nonneg (hπ i j) hpos

/-- Zero characterization of `klVec` under support compatibility (`b i = 0 → a i = 0`). -/
theorem klVec_eq_zero_iff_of_support {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hsupp : ∀ i, b i = 0 → a i = 0) :
    klVec a b = 0 ↔ a = b := by
  have hterm : ∀ i, 0 ≤ a i * Real.log (a i / b i) - a i + b i := fun i ↦ by
    rcases (hb i).eq_or_lt with h0 | hpos
    · simp [← h0, hsupp i h0.symm]
    · exact scalarKL_nonneg (ha i) hpos
  rw [klVec_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext i
    rcases (hb i).eq_or_lt with h0 | hpos
    · rw [hsupp i h0.symm, ← h0]
    · exact (scalarKL_eq_zero_iff (ha i) hpos).mp (h i)
  · rintro rfl i
    rcases (hb i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact (scalarKL_eq_zero_iff (ha i) hpos).mpr rfl

/-- Zero characterization of `klMat` under support compatibility (`γ i j = 0 → π i j = 0`). -/
theorem klMat_eq_zero_iff_of_support {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 ≤ γ i j)
    (hsupp : ∀ i j, γ i j = 0 → π i j = 0) :
    klMat π γ = 0 ↔ π = γ := by
  have hterm : ∀ i j, 0 ≤ π i j * Real.log (π i j / γ i j) - π i j + γ i j := fun i j ↦ by
    rcases (hγ i j).eq_or_lt with h0 | hpos
    · simp [← h0, hsupp i j h0.symm]
    · exact scalarKL_nonneg (hπ i j) hpos
  rw [klMat_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm i j]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm i j').mp (h i) j
      (Finset.mem_univ j)
    rcases (hγ i j).eq_or_lt with h0 | hpos
    · rw [hsupp i j h0.symm, ← h0]
    · exact (scalarKL_eq_zero_iff (hπ i j) hpos).mp hij
  · rintro rfl i
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (hγ i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact (scalarKL_eq_zero_iff (hπ i j) hpos).mpr rfl

/-- Relationship between `klMat` and `TauCeti`'s `Matrix.relEntropy`. -/
theorem klMat_eq_relEntropy_add {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : ∀ i j, γ i j = 0 → π i j = 0) :
    klMat π γ = Matrix.relEntropy π γ - (∑ i, ∑ j, π i j) + ∑ i, ∑ j, γ i j := by
  rw [klMat_def, Matrix.relEntropy_def]
  have hcell : ∀ i j,
      π i j * Real.log (π i j / γ i j) - π i j + γ i j =
        (π i j * Real.log (π i j) - π i j * Real.log (γ i j)) - π i j + γ i j := by
    intro i j
    rcases eq_or_ne (π i j) 0 with hπ0 | hπne
    · simp [hπ0]
    · have hγne : γ i j ≠ 0 := fun h0 ↦ hπne (hsupp i j h0)
      rw [Real.log_div hπne hγne]
      ring
  calc ∑ i, ∑ j, (π i j * Real.log (π i j / γ i j) - π i j + γ i j)
      = ∑ i, ∑ j, ((π i j * Real.log (π i j) - π i j * Real.log (γ i j)) - π i j + γ i j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j
    _ = (∑ i, ∑ j, (π i j * Real.log (π i j) - π i j * Real.log (γ i j))) -
          (∑ i, ∑ j, π i j) + ∑ i, ∑ j, γ i j := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- On `Δ_{m × n}`, `klMat π γ` agrees with `TauCeti`'s `Matrix.relEntropy π γ`. -/
theorem klMat_eq_relEntropy {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : InMatSimplex π) (hγ : InMatSimplex γ) (hsupp : ∀ i j, γ i j = 0 → π i j = 0) :
    klMat π γ = Matrix.relEntropy π γ := by
  rw [klMat_eq_relEntropy_add hsupp, ((inMatSimplex_def _).mp hπ).2,
    ((inMatSimplex_def _).mp hγ).2]
  ring

/-- On the matrix simplex `Δ_{m × n}`, `KL(π | π^ref) ≤ log(mn)`. -/
theorem klMat_refPlan_le_log {m n : ℕ} [NeZero m] [NeZero n]
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InMatSimplex π) :
    klMat π (refPlan m n) ≤ Real.log ((m : ℝ) * (n : ℝ)) := by
  obtain ⟨hπ0, hπsum⟩ := (inMatSimplex_def π).mp hπ
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm hn
  have href_pos : ∀ i j, 0 < refPlan m n i j := fun i j ↦ by
    rw [refPlan_apply]
    exact inv_pos.mpr hmn
  have href_sum : ∑ i : Fin m, ∑ j : Fin n, refPlan m n i j = 1 :=
    ((inMatSimplex_def _).mp (refPlan_inMatSimplex m n)).2
  rw [klMat_def]
  have hcell : ∀ i j,
      π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j ≤
        π i j * Real.log ((m : ℝ) * (n : ℝ)) - π i j + refPlan m n i j := by
    intro i j
    rcases (hπ0 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hle1 : π i j ≤ 1 := by
        have hrow : π i j ≤ ∑ j', π i j' :=
          Finset.single_le_sum (fun j' _ ↦ hπ0 i j') (Finset.mem_univ j)
        have htot : ∑ j', π i j' ≤ ∑ i', ∑ j', π i' j' :=
          Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hπ0 i' j')
            (Finset.mem_univ i)
        linarith
      have hdiv : π i j / refPlan m n i j ≤ (m : ℝ) * (n : ℝ) := by
        rw [refPlan_apply, div_inv_eq_mul]
        nlinarith
      have hlog : Real.log (π i j / refPlan m n i j) ≤ Real.log ((m : ℝ) * (n : ℝ)) :=
        Real.log_le_log (div_pos hpos (href_pos i j)) hdiv
      linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  calc ∑ i, ∑ j, (π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j)
      ≤ ∑ i, ∑ j, (π i j * Real.log ((m : ℝ) * (n : ℝ)) - π i j + refPlan m n i j) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
    _ = ∑ i, (∑ j, π i j * Real.log ((m : ℝ) * (n : ℝ)) - ∑ j, π i j +
          ∑ j, refPlan m n i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ i, ∑ j, π i j) * Real.log ((m : ℝ) * (n : ℝ)) -
          (∑ i, ∑ j, π i j) + ∑ i, ∑ j, refPlan m n i j := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = Real.log ((m : ℝ) * (n : ℝ)) := by
        rw [hπsum, href_sum]
        ring

/-- `a ↦ KL(a | b)` is continuous on `ℝ^d` whenever `b > 0`. -/
theorem continuous_klVec_left {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 < b i) :
    Continuous fun a : Fin d → ℝ ↦ klVec a b := by
  simp_rw [klVec_def]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hterm : (fun a : Fin d → ℝ ↦ a i * Real.log (a i / b i) - a i + b i) =
      (fun a : Fin d → ℝ ↦ a i * Real.log (a i) - a i * Real.log (b i) - a i + b i) := by
    ext a
    rcases eq_or_ne (a i) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_div hne (hb i).ne']
      ring
  rw [hterm]
  refine (((Real.continuous_mul_log.comp (continuous_apply i)).sub
    ((continuous_apply i).mul continuous_const)).sub (continuous_apply i)).add continuous_const

/-- `π ↦ KL(π | γ)` is continuous on `ℝ^{m × n}` whenever `γ > 0`. -/
theorem continuous_klMat_left {m n : ℕ} {γ : Matrix (Fin m) (Fin n) ℝ} (hγ : ∀ i j, 0 < γ i j) :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ klMat π γ := by
  simp_rw [klMat_def]
  refine continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_
  have hterm : (fun π : Matrix (Fin m) (Fin n) ℝ ↦
      π i j * Real.log (π i j / γ i j) - π i j + γ i j) =
      (fun π : Matrix (Fin m) (Fin n) ℝ ↦
        π i j * Real.log (π i j) - π i j * Real.log (γ i j) - π i j + γ i j) := by
    ext π
    rcases eq_or_ne (π i j) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_div hne (hγ i j).ne']
      ring
  rw [hterm]
  have happ : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ π i j :=
    (continuous_apply j).comp (continuous_apply i)
  refine (((Real.continuous_mul_log.comp happ).sub (happ.mul continuous_const)).sub happ).add
    continuous_const

/-! ### Three-point Bregman identities -/

/-- Three-point Bregman identity for `klVec` when `y > 0` and `z > 0`:
`KL(x | z) - KL(y | z) - KL(x | y) = ∑ i, (x_i - y_i) * log(y_i / z_i)`. -/
theorem klVec_three_point {d : ℕ} {x y z : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    klVec x z - klVec y z - klVec x y = ∑ i, (x i - y i) * Real.log (y i / z i) := by
  simp only [klVec_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyz : Real.log (y i / z i) = Real.log (y i) - Real.log (z i) :=
    Real.log_div (hy i).ne' (hz i).ne'
  rcases eq_or_ne (x i) 0 with hx0 | hxne
  · simp only [hx0, zero_div, Real.log_zero, mul_zero, zero_sub]
    rw [hyz]
    ring
  · have hxz : Real.log (x i / z i) = Real.log (x i) - Real.log (z i) :=
      Real.log_div hxne (hz i).ne'
    have hxy : Real.log (x i / y i) = Real.log (x i) - Real.log (y i) :=
      Real.log_div hxne (hy i).ne'
    rw [hxz, hyz, hxy]
    ring

/-- Three-point Bregman identity for `klMat` when `γ > 0` and `δ > 0`:
`KL(π | δ) - KL(γ | δ) - KL(π | γ) = ∑ i, ∑ j, (π_{i,j} - γ_{i,j}) * log(γ_{i,j} / δ_{i,j})`. -/
theorem klMat_three_point {m n : ℕ} {π γ δ : Matrix (Fin m) (Fin n) ℝ}
    (hγ : ∀ i j, 0 < γ i j) (hδ : ∀ i j, 0 < δ i j) :
    klMat π δ - klMat γ δ - klMat π γ =
      ∑ i, ∑ j, (π i j - γ i j) * Real.log (γ i j / δ i j) := by
  simp only [klMat_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hgd : Real.log (γ i j / δ i j) = Real.log (γ i j) - Real.log (δ i j) :=
    Real.log_div (hγ i j).ne' (hδ i j).ne'
  rcases eq_or_ne (π i j) 0 with h0 | hne
  · simp only [h0, zero_div, Real.log_zero, mul_zero, zero_sub]
    rw [hgd]
    ring
  · have hpd : Real.log (π i j / δ i j) = Real.log (π i j) - Real.log (δ i j) :=
      Real.log_div hne (hδ i j).ne'
    have hpg : Real.log (π i j / γ i j) = Real.log (π i j) - Real.log (γ i j) :=
      Real.log_div hne (hγ i j).ne'
    rw [hpd, hgd, hpg]
    ring

/-! ### Log-sum inequality and data processing for marginals -/

private lemma log_sum_ineq_finset {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) - (∑ i ∈ s, a i) +
      (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg ha
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · have ha0 : ∀ i ∈ s, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hsum0 : ∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i) = B := by
      calc ∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i)
          = ∑ i ∈ s, b i := Finset.sum_congr rfl fun i hi ↦ by simp [ha0 i hi]
        _ = B := rfl
    rw [← hA0, hsum0]
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add, le_refl]
  · have hnonneg : 0 ≤ ∑ i ∈ s, scalarKL (a i) ((A / B) * b i) :=
      Finset.sum_nonneg fun i hi ↦ scalarKL_nonneg (ha i hi) (mul_pos (div_pos hA_pos hB) (hb i hi))
    have hsplit : ∑ i ∈ s, scalarKL (a i) ((A / B) * b i) =
        (∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i)) -
          (A * Real.log (A / B) - A + B) := by
      have hterm : ∀ i ∈ s, scalarKL (a i) ((A / B) * b i) =
          (a i * Real.log (a i / b i) - a i + b i) -
            a i * Real.log (A / B) + ((A / B) * b i - b i) := by
        intro i hi
        unfold scalarKL
        rcases (ha i hi).eq_or_lt with hai0 | hai_pos
        · rw [← hai0]
          simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero]
          ring
        · have hdiv : a i / ((A / B) * b i) = (a i / b i) / (A / B) := by
            field_simp [(hb i hi).ne', (div_pos hA_pos hB).ne']
          rw [hdiv, Real.log_div (div_pos hai_pos (hb i hi)).ne' (div_pos hA_pos hB).ne']
          ring
      calc ∑ i ∈ s, scalarKL (a i) ((A / B) * b i)
          = ∑ i ∈ s, ((a i * Real.log (a i / b i) - a i + b i) -
              a i * Real.log (A / B) + ((A / B) * b i - b i)) :=
            Finset.sum_congr rfl hterm
        _ = (∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i)) -
              (∑ i ∈ s, a i) * Real.log (A / B) + ((A / B) * (∑ i ∈ s, b i) - ∑ i ∈ s, b i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
              Finset.mul_sum]
        _ = (∑ i ∈ s, (a i * Real.log (a i / b i) - a i + b i)) -
              (A * Real.log (A / B) - A + B) := by
            have hAB : (A / B) * B = A := div_mul_cancel₀ A hB.ne'
            linarith
    linarith

/-- Data processing inequality for row marginals: `KL(π 1 | γ 1) ≤ KL(π | γ)`. -/
theorem klVec_rowMarginals_le_klMat {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) :
    klVec (rowMarginals π) (rowMarginals γ) ≤ klMat π γ := by
  rw [klVec_def, klMat_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rowMarginals_apply]
  · have : NeZero n := ⟨hn.ne'⟩
    have hB : 0 < ∑ j : Fin n, γ i j :=
      Finset.sum_pos (fun j _ ↦ hγ i j) Finset.univ_nonempty
    simpa only [rowMarginals_apply] using
      log_sum_ineq_finset Finset.univ (fun j _ ↦ hπ i j) (fun j _ ↦ hγ i j) hB

/-- Data processing inequality for column marginals: `KL(πᵀ 1 | γᵀ 1) ≤ KL(π | γ)`. -/
theorem klVec_colMarginals_le_klMat {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) :
    klVec (colMarginals π) (colMarginals γ) ≤ klMat π γ := by
  rw [klVec_def, klMat_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [colMarginals_apply]
  · have : NeZero m := ⟨hm.ne'⟩
    have hB : 0 < ∑ i : Fin m, γ i j :=
      Finset.sum_pos (fun i _ ↦ hγ i j) Finset.univ_nonempty
    simpa only [colMarginals_apply] using
      log_sum_ineq_finset Finset.univ (fun i _ ↦ hπ i j) (fun i _ ↦ hγ i j) hB

/-! ### Pinsker's inequality (`lem:pinsker`) -/

private noncomputable def binaryKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

private lemma hasDerivAt_log_div_const {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / c)) (1 / t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / c) (1 / c) t := (hasDerivAt_id' t).div_const c
  have h := (Real.hasDerivAt_log (div_pos ht hc).ne').comp t hd
  refine h.congr_deriv ?_
  field_simp [ht.ne', hc.ne']

private lemma hasDerivAt_log_one_sub_div_const {t c : ℝ} (ht : t < 1) (hc : c < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) / (1 - c))) (-1 / (1 - t)) t := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht
  have hc1 : 0 < 1 - c := sub_pos.mpr hc
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 - c)) (-1 / (1 - c)) t :=
    ((hasDerivAt_id' t).const_sub 1).div_const (1 - c)
  have h := (Real.hasDerivAt_log (div_pos ht1 hc1).ne').comp t hd
  refine h.congr_deriv ?_
  field_simp [ht1.ne', hc1.ne']

private lemma two_mul_sq_le_binaryKL {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (a - b) ^ 2 ≤ binaryKL a b := by
  let g : ℝ → ℝ := fun t ↦ binaryKL t b - 2 * (t - b) ^ 2
  have hb0 : 0 < b := hb.1
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : Continuous fun t : ℝ ↦ t * Real.log (t / b) := by
      have heq : (fun t : ℝ ↦ t * Real.log (t / b)) =
          fun t : ℝ ↦ t * Real.log t - t * Real.log b := by
        ext t
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        · rw [Real.log_div ht hb0.ne']
          ring
      rw [heq]
      exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
    have h2 : Continuous fun t : ℝ ↦ (1 - t) * Real.log ((1 - t) / (1 - b)) := by
      have heq : (fun t : ℝ ↦ (1 - t) * Real.log ((1 - t) / (1 - b))) =
          fun t : ℝ ↦ (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) := by
        ext t
        rcases eq_or_ne (1 - t) 0 with ht | ht
        · simp [ht]
        · rw [Real.log_div ht hb1.ne']
          ring
      rw [heq]
      have hsub : Continuous fun t : ℝ ↦ 1 - t := continuous_const.sub continuous_id
      exact (Real.continuous_mul_log.comp hsub).sub (hsub.mul continuous_const)
    exact ((h1.add h2).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  let g' : ℝ → ℝ := fun t ↦ Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
  have hg_deriv1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s ↦ s * Real.log (s / b)) (Real.log (t / b) + 1) t := by
      have hm := (hasDerivAt_id' t).mul (hasDerivAt_log_div_const ht.1 hb0)
      refine hm.congr_deriv ?_
      simp [ht.1.ne']
    have hd2 : HasDerivAt (fun s ↦ (1 - s) * Real.log ((1 - s) / (1 - b)))
        (-Real.log ((1 - t) / (1 - b)) - 1) t := by
      have hm := ((hasDerivAt_id' t).const_sub 1).mul
        (hasDerivAt_log_one_sub_div_const ht.2 hb.2)
      refine hm.congr_deriv ?_
      have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      field_simp [ht1]
      ring
    have hd3 : HasDerivAt (fun s ↦ 2 * (s - b) ^ 2) (4 * (t - b)) t := by
      have hp := (((hasDerivAt_id' t).sub_const b).pow 2).const_mul 2
      refine hp.congr_deriv ?_
      ring
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    change (Real.log (t / b) + 1) + (-Real.log ((1 - t) / (1 - b)) - 1) - 4 * (t - b) =
      Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
    ring
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (1 / t + 1 / (1 - t) - 4) t := by
    intro t ht
    have hd1 := hasDerivAt_log_div_const ht.1 hb0
    have hd2 := hasDerivAt_log_one_sub_div_const ht.2 hb.2
    have hd3 : HasDerivAt (fun s ↦ 4 * (s - b)) 4 t := by
      refine (((hasDerivAt_id' t).sub_const b).const_mul 4).congr_deriv ?_
      ring
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    ring
  have hg'_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / t + 1 / (1 - t) - 4 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsq : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg _
    have hident : 1 / t + 1 / (1 - t) - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
      field_simp [ht0.ne', ht1.ne']
      ring
    rw [hident]
    exact div_nonneg hsq (mul_pos ht0 ht1).le
  have hg'_cont : ContinuousOn g' (Set.Ioo 0 1) :=
    fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1) hg'_cont
      (fun t ht ↦ by rw [interior_Ioo] at ht; exact (hg'_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ioo] at ht; exact hg'_nonneg t ht)
  have hgb' : g' b = 0 := by
    simp [g', div_self hb0.ne', div_self hb1.ne']
  have hgb : g b = 0 := by
    simp [g, binaryKL, div_self hb0.ne', div_self hb1.ne']
  have hg_ge : 0 ≤ g a := by
    rcases le_total a b with hab | hba
    · rcases hab.eq_or_lt with rfl | hlt
      · exact hgb.symm.le
      · have hle_g' : ∀ t ∈ interior (Set.Icc a b), g' t ≤ 0 := by
          intro t ht
          rw [interior_Icc] at ht
          rw [← hgb']
          exact hg'_mono ⟨lt_of_le_of_lt ha.1 ht.1, lt_trans ht.2 hb.2⟩ hb ht.2.le
        have hanti : AntitoneOn g (Set.Icc a b) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
            (hg_cont.mono (Set.Icc_subset_Icc ha.1 hb.2.le))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (hg_deriv1 t ⟨lt_of_le_of_lt ha.1 ht.1, lt_trans ht.2 hb.2⟩).hasDerivWithinAt)
            hle_g'
        have := hanti ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
        linarith
    · rcases hba.eq_or_lt with rfl | hlt
      · exact hgb.symm.le
      · have hge_g' : ∀ t ∈ interior (Set.Icc b a), 0 ≤ g' t := by
          intro t ht
          rw [interior_Icc] at ht
          rw [← hgb']
          exact hg'_mono hb ⟨lt_trans hb0 ht.1, lt_of_lt_of_le ht.2 ha.2⟩ ht.1.le
        have hmono : MonotoneOn g (Set.Icc b a) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
            (hg_cont.mono (Set.Icc_subset_Icc hb0.le ha.2))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (hg_deriv1 t ⟨lt_trans hb0 ht.1, lt_of_lt_of_le ht.2 ha.2⟩).hasDerivWithinAt)
            hge_g'
        have := hmono ⟨le_refl b, hba⟩ ⟨hba, le_refl a⟩ hba
        linarith
  dsimp [g] at hg_ge
  linarith

/-- Pinsker's inequality (`lem:pinsker`, `main.tex:357-359`) for support-compatible
vectors on the closed simplex `Δ_d`: if `p, p' ∈ Δ_d` and `p' i = 0 → p i = 0` (the finite-KL
domain), then `‖p - p'‖_1 ≤ √(2 KL(p | p'))`. -/
theorem l1NormVec_sub_le_sqrt_two_mul_klVec_of_support {d : ℕ} {p p' : Fin d → ℝ}
    (hp : InSimplex p) (hp' : InSimplex p') (hsupp : ∀ i, p' i = 0 → p i = 0) :
    l1NormVec (fun i ↦ p i - p' i) ≤ Real.sqrt (2 * klVec p p') := by
  classical
  obtain ⟨hp0, hpsum⟩ := (inSimplex_def p).mp hp
  obtain ⟨hp'0, hp'sum⟩ := (inSimplex_def p').mp hp'
  let U : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < p' i
  have hU_zero : ∀ i ∉ U, p' i = 0 ∧ p i = 0 := by
    intro i hi
    have hle : p' i ≤ 0 := not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    have hp'i : p' i = 0 := le_antisymm hle (hp'0 i)
    exact ⟨hp'i, hsupp i hp'i⟩
  have hU_sum : ∀ f : Fin d → ℝ, (∀ i ∉ U, f i = 0) → ∑ i ∈ U, f i = ∑ i, f i :=
    fun f hf ↦ Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hf i hi
  have hp_U : ∑ i ∈ U, p i = 1 :=
    (hU_sum p fun i hi ↦ (hU_zero i hi).2).trans hpsum
  have hp'_U : ∑ i ∈ U, p' i = 1 :=
    (hU_sum p' fun i hi ↦ (hU_zero i hi).1).trans hp'sum
  let S : Finset (Fin d) := U.filter fun i ↦ p' i ≤ p i
  let Sc : Finset (Fin d) := U.filter fun i ↦ ¬ p' i ≤ p i
  have hpart : ∀ f : Fin d → ℝ, ∑ i ∈ S, f i + ∑ i ∈ Sc, f i = ∑ i ∈ U, f i :=
    fun f ↦ Finset.sum_filter_add_sum_filter_not U (fun i ↦ p' i ≤ p i) f
  let a : ℝ := ∑ i ∈ S, p i
  let b : ℝ := ∑ i ∈ S, p' i
  have ha_compl : ∑ i ∈ Sc, p i = 1 - a := by linarith [hpart p, hp_U]
  have hb_compl : ∑ i ∈ Sc, p' i = 1 - b := by linarith [hpart p', hp'_U]
  have hl1_eq : l1NormVec (fun i ↦ p i - p' i) = 2 * (a - b) := by
    rw [l1NormVec_def, ← hU_sum (fun i ↦ |p i - p' i|) fun i hi ↦ by
      simp [(hU_zero i hi).1, (hU_zero i hi).2], ← hpart fun i ↦ |p i - p' i|]
    have hS : ∑ i ∈ S, |p i - p' i| = a - b := by
      calc ∑ i ∈ S, |p i - p' i| = ∑ i ∈ S, (p i - p' i) :=
            Finset.sum_congr rfl fun i hi ↦
              abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
        _ = a - b := by simp [Finset.sum_sub_distrib, a, b]
    have hSc : ∑ i ∈ Sc, |p i - p' i| = (1 - b) - (1 - a) := by
      calc ∑ i ∈ Sc, |p i - p' i| = ∑ i ∈ Sc, (p' i - p i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hlt : p i < p' i := not_le.mp (Finset.mem_filter.mp hi).2
            rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        _ = (∑ i ∈ Sc, p' i) - ∑ i ∈ Sc, p i := Finset.sum_sub_distrib (f := p') (g := p)
        _ = (1 - b) - (1 - a) := by rw [hb_compl, ha_compl]
    linarith
  have ha_nonneg : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hp0 i
  have ha_le_one : a ≤ 1 := by
    have : 0 ≤ ∑ i ∈ Sc, p i := Finset.sum_nonneg fun i _ ↦ hp0 i
    linarith [ha_compl]
  by_cases hS_empty : S = ∅
  · have ha0 : a = 0 := by simp [a, hS_empty]
    have hb0 : b = 0 := by simp [b, hS_empty]
    rw [hl1_eq, ha0, hb0]
    simp only [sub_self, mul_zero]
    exact Real.sqrt_nonneg _
  by_cases hSc_empty : Sc = ∅
  · have ha1 : a = 1 := by
      have : ∑ i ∈ Sc, p i = 0 := by simp [hSc_empty]
      linarith [ha_compl]
    have hb1 : b = 1 := by
      have : ∑ i ∈ Sc, p' i = 0 := by simp [hSc_empty]
      linarith [hb_compl]
    rw [hl1_eq, ha1, hb1]
    simp only [sub_self, mul_zero]
    exact Real.sqrt_nonneg _
  have hS_pos : ∀ i ∈ S, 0 < p' i := fun i hi ↦
    (Finset.mem_filter.mp (Finset.filter_subset _ _ hi)).2
  have hSc_pos : ∀ i ∈ Sc, 0 < p' i := fun i hi ↦
    (Finset.mem_filter.mp (Finset.filter_subset _ _ hi)).2
  have hb_pos : 0 < b :=
    Finset.sum_pos hS_pos (Finset.nonempty_iff_ne_empty.mpr hS_empty)
  have hb_compl_sum_pos : 0 < ∑ i ∈ Sc, p' i :=
    Finset.sum_pos hSc_pos (Finset.nonempty_iff_ne_empty.mpr hSc_empty)
  have hb_compl_pos : 0 < 1 - b := by linarith [hb_compl]
  have hdp1 := log_sum_ineq_finset S (fun i _ ↦ hp0 i) hS_pos hb_pos
  have hdp2 := log_sum_ineq_finset Sc (fun i _ ↦ hp0 i) hSc_pos hb_compl_sum_pos
  rw [ha_compl, hb_compl] at hdp2
  have hkl_ge : binaryKL a b ≤ klVec p p' := by
    have hkl_U : klVec p p' = ∑ i ∈ U, (p i * Real.log (p i / p' i) - p i + p' i) := by
      rw [klVec_def]
      exact (hU_sum _ fun i hi ↦ by simp [(hU_zero i hi).1, (hU_zero i hi).2]).symm
    rw [hkl_U, ← hpart fun i ↦ p i * Real.log (p i / p' i) - p i + p' i]
    dsimp [binaryKL, a, b] at hdp1 hdp2 ⊢
    linarith
  have hpinsk := two_mul_sq_le_binaryKL ⟨ha_nonneg, ha_le_one⟩ ⟨hb_pos, sub_pos.mp hb_compl_pos⟩
  have hsq : (l1NormVec (fun i ↦ p i - p' i)) ^ 2 ≤ 2 * klVec p p' := by
    rw [hl1_eq]
    nlinarith
  have hl1_nonneg : 0 ≤ l1NormVec (fun i ↦ p i - p' i) := by
    rw [l1NormVec_def]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  calc l1NormVec (fun i ↦ p i - p' i)
      ≤ Real.sqrt ((l1NormVec (fun i ↦ p i - p' i)) ^ 2) := (Real.sqrt_sq hl1_nonneg).symm.le
    _ ≤ Real.sqrt (2 * klVec p p') := Real.sqrt_le_sqrt hsq

/-- Pinsker's inequality (`lem:pinsker`, `main.tex:357-359`):
`‖p - p'‖_1 ≤ √(2 KL(p | p'))` for any `p ∈ Δ_d` and `p' ∈ Δ_d^*`. -/
theorem l1NormVec_sub_le_sqrt_two_mul_klVec {d : ℕ} {p p' : Fin d → ℝ}
    (hp : InSimplex p) (hp' : InOpenSimplex p') :
    l1NormVec (fun i ↦ p i - p' i) ≤ Real.sqrt (2 * klVec p p') :=
  l1NormVec_sub_le_sqrt_two_mul_klVec_of_support hp hp'.inSimplex fun i h0 ↦
    absurd h0 (((inOpenSimplex_def p').mp hp').1 i).ne'

end Papers.arxiv_2408_11620

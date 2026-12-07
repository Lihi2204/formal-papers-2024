module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rainbow Approximation to Resurgent Dyson-Schwinger Systems

Formalizes the rainbow approximation of Section 3.1.1 of `arXiv:2408.15883v3` under standard Lean
axioms: the $m$-parameter purely algebraic triangular system (`IsRainbowSolution`), recursive
coefficients and unique zero-constant-term formal power series solution (`rainbowAnomalousDim`,
`rainbowOuterSeries`, `existsUnique_rainbowSolution`), the combined product equation
$\prod_{j=1}^m (1 - a_j \gamma_{\mathrm{rainbow}}(x)) \gamma_{\mathrm{rainbow}}(x) = x$, the
$m = 1, a_1 = 1$ Catalan generating series identity, the real-analytic closed form
$\frac{1 - \sqrt{1 - 4x}}{2}$ on $|x| < \frac{1}{4}$ (`hasSum_rainbowCatalan`), and divergence for
$|x| > \frac{1}{4}$ (`not_summable_rainbowCatalan`).

## Main declarations

- `Papers.arxiv_2408_15883.IsRainbowSolution`,
  `Papers.arxiv_2408_15883.rainbowAnomalousDim`,
  `Papers.arxiv_2408_15883.rainbowOuterSeries`: $m$-parameter rainbow algebraic system and
  unique zero-constant-term solution.
- `Papers.arxiv_2408_15883.existsUnique_rainbowSolution`,
  `Papers.arxiv_2408_15883.rainbowProduct_eq_X`,
  `Papers.arxiv_2408_15883.rainbowAnomalousDim_one_eq_catalan`: uniqueness, factorized product
  equation, and Catalan generating series specialization.
- `Papers.arxiv_2408_15883.hasSum_rainbowCatalan`,
  `Papers.arxiv_2408_15883.not_summable_rainbowCatalan`: real-analytic closed form on
  $|x| < 1/4$ and non-summability for $|x| > 1/4$.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Section 3.1.1 (lines 574–587): `IsRainbowSolution`, `rainbowProduct_eq_X`,
    `rainbowAnomalousDim_one_eq_catalan`, `coeff_succ_rainbowAnomalousDim_one`,
    `hasSum_rainbowCatalan`, `not_summable_rainbowCatalan`.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries Topology
open scoped BigOperators Nat

/-! ### Rainbow Approximation -/

section RainbowApproximation

variable {R : Type*} [CommRing R]

/-- Zero-constant-term formal power series solution `(γ, L)` of the $m$-parameter rainbow algebraic
system $\gamma(x) = x + \sum_{k=1}^m L_k(x)$ and
$L_j(x) = a_j \gamma(x) (x + \sum_{i \le j} L_i(x))$. -/
structure IsRainbowSolution {m : ℕ} (a : Fin m → R) (γ : PowerSeries R)
    (L : Fin m → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0] \gamma = 0$. -/
  constantCoeff_γ : constantCoeff γ = 0
  /-- Perturbative normalization $[x^0] L_j = 0$ for each $j$. -/
  constantCoeff_L : ∀ j : Fin m, constantCoeff (L j) = 0
  /-- Decomposition $\gamma(x) = x + \sum_{k=1}^m L_k(x)$. -/
  γ_eq : γ = X + ∑ k : Fin m, L k
  /-- Algebraic ladder relation $L_j(x) = a_j \gamma(x) (x + \sum_{i \le j} L_i(x))$. -/
  L_eq : ∀ j : Fin m, L j = C (a j) * γ * (X + ∑ i : Fin m with i ≤ j, L i)

/-- Dynamic-programming table up to degree $N$ for the $m$-parameter rainbow algebraic system. -/
@[expose] def rainbowRecUpTo {m : ℕ} (a : Fin m → R) :
    ∀ N : ℕ, Fin (N + 1) → (Fin m → R) × (Fin (m + 1) → R)
  | 0 => fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => fun i ↦ if i.1 = 0 then (fun _ ↦ 0, fun _ ↦ 0) else (fun _ ↦ 0, fun _ ↦ 1)
  | N + 2 =>
      let prev := rainbowRecUpTo a (N + 1)
      fun i ↦
        if h : i.1 < N + 2 then prev ⟨i.1, h⟩
        else
          let L : Fin m → R := fun j ↦
            a j * ∑ k : Fin (N + 1),
              (prev ⟨N + 1 - k.1, by omega⟩).2 (Fin.last m) *
                (prev ⟨k.1 + 1, by omega⟩).2 j.succ
          let G : Fin (m + 1) → R := fun j ↦ ∑ idx : Fin m with idx.succ ≤ j, L idx
          (L, G)

private theorem rainbowRecUpTo_step_lt {m : ℕ} (a : Fin m → R) (N : ℕ) (i : Fin (N + 1)) :
    rainbowRecUpTo a (N + 1) i.castSucc = rainbowRecUpTo a N i := by
  rcases N with _ | N
  · simp [rainbowRecUpTo]
  · simp [rainbowRecUpTo, i.isLt]

private theorem rainbowRecUpTo_le {m : ℕ} (a : Fin m → R) {M N : ℕ} (hMN : M ≤ N)
    (i : Fin (M + 1)) :
    rainbowRecUpTo a N ⟨i.1, by omega⟩ = rainbowRecUpTo a M i := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · exact (rainbowRecUpTo_step_lt a N ⟨i.1, by omega⟩).trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Coefficient $[x^n] L_j^{\mathrm{rainbow}}(x)$ of the $j$-th rainbow outer-label series. -/
@[expose] def rainbowOuterCoeff {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) : R :=
  (rainbowRecUpTo a n (Fin.last n)).1 j

/-- Coefficient $[x^n] \gamma_j^{\mathrm{rainbow}}(x)$ of the $j$-th cumulative rainbow stage
series. -/
@[expose] def rainbowStageCoeff {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) : R :=
  (rainbowRecUpTo a n (Fin.last n)).2 j

/-- Coefficient $[x^n] \gamma_{\mathrm{rainbow}}(x)$ of the rainbow anomalous dimension. -/
@[expose] def rainbowAnomalousDimCoeff {m : ℕ} (a : Fin m → R) (n : ℕ) : R :=
  rainbowStageCoeff a (Fin.last m) n

@[simp]
theorem rainbowOuterCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin m) :
    rainbowOuterCoeff a j 0 = 0 := by rfl

@[simp]
theorem rainbowOuterCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin m) :
    rainbowOuterCoeff a j 1 = 0 := by rfl

@[simp]
theorem rainbowStageCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    rainbowStageCoeff a j 0 = 0 := by rfl

@[simp]
theorem rainbowStageCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    rainbowStageCoeff a j 1 = 1 := by rfl

@[simp]
theorem rainbowAnomalousDimCoeff_zero {m : ℕ} (a : Fin m → R) :
    rainbowAnomalousDimCoeff a 0 = 0 := by rfl

@[simp]
theorem rainbowAnomalousDimCoeff_one {m : ℕ} (a : Fin m → R) :
    rainbowAnomalousDimCoeff a 1 = 1 := by rfl

theorem rainbowOuterCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    rainbowOuterCoeff a j (n + 2) =
      a j * ∑ k ∈ Icc 1 (n + 1),
        rainbowAnomalousDimCoeff a (n + 2 - k) * rainbowStageCoeff a j.succ k := by
  change (rainbowRecUpTo a (n + 2) (Fin.last (n + 2))).1 j = _
  simp only [rainbowRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]
  congr 1
  refine sum_bij (fun (k : Fin (n + 1)) _ ↦ k.1 + 1)
    (fun k _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := mem_Icc.mp hk; omega⟩, mem_univ _,
      by dsimp only; have := mem_Icc.mp hk; omega⟩)
    (fun k _ ↦ ?_)
  have h1 : rainbowRecUpTo a (n + 1) ⟨n + 1 - k.1, by omega⟩ =
      rainbowRecUpTo a (n + 2 - (k.1 + 1)) (Fin.last (n + 2 - (k.1 + 1))) := by
    have heq : (⟨n + 1 - k.1, by omega⟩ : Fin (n + 2)) =
        ⟨(Fin.last (n + 2 - (k.1 + 1))).1, by omega⟩ := Fin.ext (by dsimp [Fin.last]; omega)
    rw [heq]
    exact rainbowRecUpTo_le a (by omega) (Fin.last (n + 2 - (k.1 + 1)))
  have h2 : rainbowRecUpTo a (n + 1) ⟨k.1 + 1, by omega⟩ =
      rainbowRecUpTo a (k.1 + 1) (Fin.last (k.1 + 1)) :=
    rainbowRecUpTo_le a (M := k.1 + 1) (N := n + 1) (by omega) (Fin.last (k.1 + 1))
  rw [h1, h2]; rfl

theorem rainbowStageCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    rainbowStageCoeff a j (n + 2) =
      ∑ i : Fin m with i.succ ≤ j, rainbowOuterCoeff a i (n + 2) := by
  change (rainbowRecUpTo a (n + 2) (Fin.last (n + 2))).2 j =
    ∑ i : Fin m with i.succ ≤ j, (rainbowRecUpTo a (n + 2) (Fin.last (n + 2))).1 i
  simp only [rainbowRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- The $j$-th outer-label formal power series $L_j^{\mathrm{rainbow}}(x)$ of the rainbow
approximation. -/
def rainbowOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) : PowerSeries R :=
  mk (rainbowOuterCoeff a j)

/-- The $j$-th cumulative stage formal power series $\gamma_j^{\mathrm{rainbow}}(x)$ of the rainbow
approximation. -/
def rainbowStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) : PowerSeries R :=
  mk (rainbowStageCoeff a j)

/-- The formal power series anomalous dimension $\gamma_{\mathrm{rainbow}}(x)$ solving the
$m$-parameter rainbow algebraic system. -/
def rainbowAnomalousDim {m : ℕ} (a : Fin m → R) : PowerSeries R :=
  rainbowStageSeries a (Fin.last m)

theorem rainbowOuterSeries_def {m : ℕ} (a : Fin m → R) (j : Fin m) :
    rainbowOuterSeries a j = mk (rainbowOuterCoeff a j) := by rfl

theorem rainbowStageSeries_def {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    rainbowStageSeries a j = mk (rainbowStageCoeff a j) := by rfl

theorem rainbowAnomalousDim_def {m : ℕ} (a : Fin m → R) :
    rainbowAnomalousDim a = rainbowStageSeries a (Fin.last m) := by rfl

@[simp]
theorem coeff_rainbowOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    coeff n (rainbowOuterSeries a j) = rainbowOuterCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_rainbowStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    coeff n (rainbowStageSeries a j) = rainbowStageCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_rainbowAnomalousDim {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (rainbowAnomalousDim a) = rainbowAnomalousDimCoeff a n := by
  rw [rainbowAnomalousDim_def, coeff_rainbowStageSeries, rainbowAnomalousDimCoeff]

@[simp]
theorem constantCoeff_rainbowOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) :
    constantCoeff (rainbowOuterSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rainbowOuterSeries, rainbowOuterCoeff_zero]

@[simp]
theorem constantCoeff_rainbowStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    constantCoeff (rainbowStageSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rainbowStageSeries, rainbowStageCoeff_zero]

@[simp]
theorem constantCoeff_rainbowAnomalousDim {m : ℕ} (a : Fin m → R) :
    constantCoeff (rainbowAnomalousDim a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rainbowAnomalousDim, rainbowAnomalousDimCoeff_zero]

theorem rainbowStageSeries_zero {m : ℕ} (a : Fin m → R) :
    rainbowStageSeries a 0 = X := by
  ext (_ | _ | n) <;> simp [coeff_X, rainbowStageCoeff_add_two, Fin.succ_ne_zero]

theorem rainbowStageSeries_eq_X_add_sum {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    rainbowStageSeries a j = X + ∑ i : Fin m with i.succ ≤ j, rainbowOuterSeries a i := by
  ext (_ | _ | n)
  · simp
  · simp
  · rw [coeff_rainbowStageSeries, map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega,
      zero_add, map_sum, rainbowStageCoeff_add_two]
    exact sum_congr rfl fun i _ ↦ (coeff_rainbowOuterSeries a i (n + 2)).symm

theorem rainbowStageSeries_succ_sub {m : ℕ} (a : Fin m → R) (j : Fin m) :
    rainbowStageSeries a j.succ - rainbowStageSeries a j.castSucc = rainbowOuterSeries a j := by
  rw [rainbowStageSeries_eq_X_add_sum a j.succ, rainbowStageSeries_eq_X_add_sum a j.castSucc]
  have hsplit : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
      insert j ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hjnot : j ∉ ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    simp [Fin.le_def, Fin.val_castSucc]
  rw [hsplit, Finset.sum_insert hjnot]; abel

theorem rainbowOuterSeries_eq {m : ℕ} (a : Fin m → R) (j : Fin m) :
    rainbowOuterSeries a j =
      C (a j) * rainbowAnomalousDim a * rainbowStageSeries a j.succ := by
  ext (_ | _ | n)
  · simp
  · rw [coeff_rainbowOuterSeries, rainbowOuterCoeff_one, mul_assoc, coeff_C_mul, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
      coeff i (rainbowAnomalousDim a) * coeff k (rainbowStageSeries a j.succ),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · rw [coeff_rainbowOuterSeries, rainbowOuterCoeff_add_two, mul_assoc, coeff_C_mul, coeff_mul]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
      coeff i (rainbowAnomalousDim a) * coeff k (rainbowStageSeries a j.succ), ← sum_flip]
    have hflip : ∑ k ∈ Finset.range (n + 3),
          coeff (n + 2 - k) (rainbowAnomalousDim a) *
            coeff (n + 2 - (n + 2 - k)) (rainbowStageSeries a j.succ) =
        ∑ k ∈ Finset.range (n + 3),
          coeff (n + 2 - k) (rainbowAnomalousDim a) *
            coeff k (rainbowStageSeries a j.succ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hflip]
    have hIcc : Finset.range (n + 3) =
        insert 0 (insert (n + 2) (Finset.Icc 1 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp

/-- `(rainbowAnomalousDim a, rainbowOuterSeries a)` solves the $m$-parameter rainbow algebraic
system. -/
theorem isRainbowSolution_rainbowAnomalousDim {m : ℕ} (a : Fin m → R) :
    IsRainbowSolution a (rainbowAnomalousDim a) (rainbowOuterSeries a) where
  constantCoeff_γ := constantCoeff_rainbowAnomalousDim a
  constantCoeff_L := constantCoeff_rainbowOuterSeries a
  γ_eq := by
    rw [rainbowAnomalousDim_def, rainbowStageSeries_eq_X_add_sum]
    congr 1
    have hfilter : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [hfilter]
  L_eq j := by
    rw [rainbowOuterSeries_eq, rainbowStageSeries_eq_X_add_sum]
    have hfilter : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
        ({i : Fin m | i ≤ j} : Finset (Fin m)) := by
      ext i; simp [Fin.succ_le_succ_iff]
    rw [hfilter]

/-- Uniqueness of the zero-constant-term formal power series solution to the $m$-parameter rainbow
algebraic system. -/
theorem eq_rainbowAnomalousDim_of_isRainbowSolution {m : ℕ} {a : Fin m → R} {γ : PowerSeries R}
    {L : Fin m → PowerSeries R} (h : IsRainbowSolution a γ L) :
    γ = rainbowAnomalousDim a ∧ L = rainbowOuterSeries a := by
  have hmain : ∀ n : ℕ,
      coeff n γ = rainbowAnomalousDimCoeff a n ∧
      ∀ j : Fin m, coeff n (L j) = rainbowOuterCoeff a j n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_γ,
            rainbowAnomalousDimCoeff_zero],
          fun j ↦ by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L j, rainbowOuterCoeff_zero]⟩
      · have hL1 : ∀ j : Fin m, coeff 1 (L j) = 0 := fun j ↦ by
          rw [h.L_eq j, mul_assoc, coeff_C_mul, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
              coeff i γ * coeff k (X + ∑ p ∈ univ with p ≤ j, L p),
            Finset.sum_range_succ, Finset.sum_range_one]
          simp [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, h.constantCoeff_L]
        refine ⟨?_, fun j ↦ by rw [hL1 j, rainbowOuterCoeff_one]⟩
        rw [h.γ_eq, map_add, coeff_X, ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1, map_sum,
          sum_eq_zero fun j _ ↦ hL1 j, add_zero, rainbowAnomalousDimCoeff_one]
      · have hLn : ∀ j : Fin m, coeff (n + 2) (L j) = rainbowOuterCoeff a j (n + 2) := fun j ↦ by
          have h1 := congrArg (coeff (n + 2)) (h.L_eq j)
          have h2 := congrArg (coeff (n + 2)) ((isRainbowSolution_rainbowAnomalousDim a).L_eq j)
          rw [coeff_rainbowOuterSeries] at h2
          rw [h1, h2, mul_assoc, coeff_C_mul, coeff_mul, mul_assoc, coeff_C_mul, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
              coeff i γ * coeff k (X + ∑ p ∈ univ with p ≤ j, L p),
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
              coeff i (rainbowAnomalousDim a) *
                coeff k (X + ∑ p ∈ univ with p ≤ j, rainbowOuterSeries a p)]
          congr 1
          refine sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < n + 3 := Finset.mem_range.mp hk
          rcases eq_zero_or_pos k with hk0 | hk0
          · simp [hk0, coeff_zero_eq_constantCoeff, h.constantCoeff_γ]
          · rcases eq_zero_or_pos (n + 2 - k) with hnk | hnk
            · simp [hnk, coeff_zero_eq_constantCoeff, h.constantCoeff_L]
            · congr 1
              · rw [(ih k (by omega)).1, coeff_rainbowAnomalousDim]
              · rw [map_add, map_add, map_sum, map_sum]
                congr 1
                refine sum_congr rfl fun i _ ↦ ?_
                rw [(ih (n + 2 - k) (by omega)).2 i, coeff_rainbowOuterSeries]
        refine ⟨?_, hLn⟩
        have hγ1 := congrArg (coeff (n + 2)) h.γ_eq
        have hγ2 := congrArg (coeff (n + 2)) (isRainbowSolution_rainbowAnomalousDim a).γ_eq
        rw [coeff_rainbowAnomalousDim] at hγ2
        rw [hγ1, hγ2, map_add, map_add, map_sum, map_sum]
        congr 1
        exact sum_congr rfl fun k _ ↦ by rw [hLn k, coeff_rainbowOuterSeries]
  exact ⟨PowerSeries.ext fun n ↦ by rw [(hmain n).1, coeff_rainbowAnomalousDim],
    funext fun j ↦ PowerSeries.ext fun n ↦ by rw [(hmain n).2 j, coeff_rainbowOuterSeries]⟩

/-- Existence and uniqueness of the zero-constant-term formal power series solution to the
$m$-parameter rainbow algebraic system. -/
theorem existsUnique_rainbowSolution {m : ℕ} (a : Fin m → R) :
    ∃! p : PowerSeries R × (Fin m → PowerSeries R), IsRainbowSolution a p.1 p.2 :=
  ⟨(rainbowAnomalousDim a, rainbowOuterSeries a), isRainbowSolution_rainbowAnomalousDim a,
    fun ⟨_, _⟩ h ↦ Prod.ext (eq_rainbowAnomalousDim_of_isRainbowSolution h).1
      (eq_rainbowAnomalousDim_of_isRainbowSolution h).2⟩

/-- Combined algebraic equation for the $m$-parameter rainbow system:
$\prod_{j=1}^m (1 - a_j \gamma_{\mathrm{rainbow}}(x)) \gamma_{\mathrm{rainbow}}(x) = x$. -/
theorem rainbowProduct_eq_X {m : ℕ} (a : Fin m → R) :
    (∏ j : Fin m, (1 - C (a j) * rainbowAnomalousDim a)) * rainbowAnomalousDim a = X := by
  have hstep : ∀ j : Fin m,
      (1 - C (a j) * rainbowAnomalousDim a) * rainbowStageSeries a j.succ =
        rainbowStageSeries a j.castSucc := fun j ↦ by
    have hsub := rainbowStageSeries_succ_sub a j
    rw [rainbowOuterSeries_eq] at hsub
    linear_combination hsub
  suffices hstage : ∀ (k : ℕ) (hk : k ≤ m),
      (∏ j : Fin k, (1 - C (a ⟨j.1, by omega⟩) * rainbowAnomalousDim a)) *
        rainbowStageSeries a ⟨k, by omega⟩ = X by
    have hm := hstage m le_rfl
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, ← rainbowAnomalousDim_def] at hm
    exact hm
  intro k hk
  induction k with
  | zero => simp [rainbowStageSeries_zero]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul :
        ((∏ x : Fin k, (1 - C (a ⟨x.1, by omega⟩) * rainbowAnomalousDim a)) *
          (1 - C (a ⟨k, by omega⟩) * rainbowAnomalousDim a)) *
          rainbowStageSeries a ⟨k + 1, by omega⟩ =
        (∏ x : Fin k, (1 - C (a ⟨x.1, by omega⟩) * rainbowAnomalousDim a)) *
          ((1 - C (a ⟨k, by omega⟩) * rainbowAnomalousDim a) *
            rainbowStageSeries a (⟨k, by omega⟩ : Fin m).succ) := by
      rw [mul_assoc]; rfl
    rw [hmul, hstep ⟨k, by omega⟩]
    exact ih (by omega)

/-- Single-parameter ($m = 1$) nonlinear algebraic equation
$\gamma_{\mathrm{rainbow}}(x) (1 - a_1 \gamma_{\mathrm{rainbow}}(x)) = x$. -/
theorem rainbowAnomalousDim_one_mul_eq_X (a₁ : R) :
    rainbowAnomalousDim (![a₁] : Fin 1 → R) *
      (1 - C a₁ * rainbowAnomalousDim (![a₁] : Fin 1 → R)) = X := by
  have h := rainbowProduct_eq_X (![a₁] : Fin 1 → R)
  rw [Fin.prod_univ_one] at h
  simpa [mul_comm] using h

/-- At $m = 1$ and $a_1 = 1$, $\gamma_{\mathrm{rainbow}}(x) = \sum_{n \ge 1} C_{n-1} x^n =
x C(x)$ where $C(x)$ is the Catalan generating series. -/
theorem rainbowAnomalousDim_one_eq_catalan :
    rainbowAnomalousDim (![(1 : R)] : Fin 1 → R) =
      X * catalanSeries.map (Nat.castRingHom R) := by
  let C_ser : PowerSeries R := catalanSeries.map (Nat.castRingHom R)
  let γ_cat : PowerSeries R := X * C_ser
  let L_cat : Fin 1 → PowerSeries R := fun _ ↦ X ^ 2 * C_ser ^ 2
  have hcat_id : C_ser ^ 2 * X + 1 = C_ser := by
    have h0 := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
    simpa [C_ser, map_add, map_mul, map_pow] using h0
  have hsol : IsRainbowSolution (![(1 : R)] : Fin 1 → R) γ_cat L_cat :=
    { constantCoeff_γ := by simp [γ_cat]
      constantCoeff_L := fun _ ↦ by simp [L_cat, sq]
      γ_eq := by
        rw [Fin.sum_univ_one]
        dsimp only [γ_cat, L_cat]
        linear_combination -(X * hcat_id)
      L_eq := fun j ↦ by
        fin_cases j
        have hsum : (∑ i : Fin 1 with i ≤ (0 : Fin 1), L_cat i) = X ^ 2 * C_ser ^ 2 := by
          simp [L_cat]
        dsimp only [γ_cat, L_cat]
        change X ^ 2 * C_ser ^ 2 = C (![(1 : R)] 0) * (X * C_ser) * (X + ∑ i with i ≤ 0, L_cat i)
        rw [hsum]
        simp only [Matrix.cons_val_zero, map_one, one_mul]
        linear_combination -(X ^ 2 * C_ser * hcat_id) }
  exact (eq_rainbowAnomalousDim_of_isRainbowSolution hsol).1.symm

/-- Explicit Catalan coefficients $[x^{n+1}] \gamma_{\mathrm{rainbow}}(x) = C_n$ for $m = 1,
a_1 = 1$. -/
theorem coeff_succ_rainbowAnomalousDim_one (n : ℕ) :
    coeff (n + 1) (rainbowAnomalousDim (![(1 : R)] : Fin 1 → R)) = (catalan n : R) := by
  rw [rainbowAnomalousDim_one_eq_catalan, coeff_succ_X_mul, coeff_map, catalanSeries_coeff,
    eq_natCast]

private lemma catalan_partialSum_quarter_lt_two (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * (1 / 4 : ℝ) ^ n < 2 := by
  induction N with
  | zero => simp [catalan_zero]
  | succ N ih =>
    set T : ℝ := ∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
    have hT_nonneg : 0 ≤ T :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)
    let a : ℕ → ℝ := fun n ↦ (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
    let S : Finset ((m : ℕ) × ℕ) := (Finset.range (N + 1)).sigma (fun m ↦ Finset.range (m + 1))
    let φ : ((m : ℕ) × ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
    have hsq : ∑ m ∈ Finset.range (N + 1), (catalan (m + 1) : ℝ) * (1 / 4 : ℝ) ^ m ≤ T ^ 2 := by
      have hconv : ∀ m ∈ Finset.range (N + 1),
          (catalan (m + 1) : ℝ) * (1 / 4 : ℝ) ^ m =
            ∑ k ∈ Finset.range (m + 1), a k * a (m - k) := by
        intro m _
        rw [catalan_succ', Nat.cast_sum, Finset.sum_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
            ((catalan i * catalan j : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : (1 / 4 : ℝ) ^ m = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk_le]
        dsimp only [a]
        rw [Nat.cast_mul, hpow]; ring
      have hinj : Set.InjOn φ (S : Set ((m : ℕ) × ℕ)) := by
        rintro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ h₂ hEq
        have hk₁ : k₁ ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₁).2)
        have hk₂ : k₂ ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₂).2)
        simp only [φ, Prod.mk.injEq] at hEq
        obtain ⟨rfl, hdiff⟩ := hEq
        have hm : m₁ = m₂ := by omega
        subst hm; rfl
      have himg_sub : S.image φ ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
        intro q hq
        obtain ⟨⟨m, k⟩, hmk, rfl⟩ := Finset.mem_image.mp hq
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hmk
        obtain ⟨hm, hk⟩ := hmk
        dsimp only [φ]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      calc ∑ m ∈ Finset.range (N + 1), (catalan (m + 1) : ℝ) * (1 / 4 : ℝ) ^ m
          = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), a k * a (m - k) :=
            Finset.sum_congr rfl hconv
        _ = ∑ p ∈ S, a (φ p).1 * a (φ p).2 := by
            simpa only [S, φ] using
              Finset.sum_sigma' (Finset.range (N + 1)) (fun m ↦ Finset.range (m + 1))
                (fun m k ↦ a k * a (m - k))
        _ = ∑ q ∈ S.image φ, a q.1 * a q.2 :=
            (Finset.sum_image (f := fun q : ℕ × ℕ ↦ a q.1 * a q.2)
              fun x hx y hy ↦ hinj hx hy).symm
        _ ≤ ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a q.1 * a q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by dsimp [a]; positivity
        _ = T ^ 2 := by
            rw [Finset.sum_product, sq]; dsimp only [T, a]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hshift :
        ∑ n ∈ Finset.range (N + 2), (catalan n : ℝ) * (1 / 4 : ℝ) ^ n =
          1 + (1 / 4 : ℝ) *
            ∑ m ∈ Finset.range (N + 1), (catalan (m + 1) : ℝ) * (1 / 4 : ℝ) ^ m := by
      rw [Finset.sum_range_succ', catalan_zero, Nat.cast_one, pow_zero, mul_one,
        Finset.mul_sum, add_comm 1]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ']; ring
    rw [hshift]
    nlinarith

/-- Real-analytic closed form on the disk of convergence $|x| < \frac{1}{4}$:
$\sum_{n=0}^\infty C_n x^{n+1} = \frac{1 - \sqrt{1 - 4x}}{2}$. -/
theorem hasSum_rainbowCatalan {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * x ^ (n + 1)) ((1 - Real.sqrt (1 - 4 * x)) / 2) := by
  have h4x : 4 * |x| < 1 := by linarith
  have hcat_le : ∀ n : ℕ, (catalan n : ℝ) ≤ (4 : ℝ) ^ n := fun n ↦ by
    have h1 : catalan n ≤ n.centralBinom := by
      rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _
    exact_mod_cast h1.trans (Nat.centralBinom_le_four_pow n)
  have hnorm_sum : Summable fun n : ℕ ↦ ‖(catalan n : ℝ) * x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) h4x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (catalan n)), abs_pow]
    exact (mul_le_mul_of_nonneg_right (hcat_le n) (pow_nonneg (abs_nonneg x) n)).trans_eq
      (mul_pow 4 |x| n).symm
  have hf_sum : Summable fun n : ℕ ↦ (catalan n : ℝ) * x ^ n := hnorm_sum.of_norm
  set C_val : ℝ := ∑' n : ℕ, (catalan n : ℝ) * x ^ n
  have hquad : x * C_val ^ 2 + 1 = C_val := by
    have hmul : C_val ^ 2 = ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n := by
      rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_sum hnorm_sum]
      congr 1; ext n
      rw [catalan_succ', Nat.cast_sum, Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
          ((catalan i : ℝ) * x ^ i) * ((catalan j : ℝ) * x ^ j),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
          ((catalan i * catalan j : ℕ) : ℝ) * x ^ n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : x ^ n = x ^ k * x ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      rw [Nat.cast_mul, hpow]; ring
    have hshift : x * C_val ^ 2 + 1 =
        (catalan 0 : ℝ) * x ^ 0 + ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ (n + 1) := by
      rw [hmul, ← tsum_mul_left, catalan_zero, Nat.cast_one, pow_zero, mul_one, add_comm]
      have hcongr : (∑' n : ℕ, x * ((catalan (n + 1) : ℝ) * x ^ n)) =
          ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ (n + 1) :=
        tsum_congr fun n ↦ by ring
      rw [hcongr]
    dsimp only [C_val] at hshift ⊢
    rw [hshift, ← hf_sum.tsum_eq_zero_add]
  set S : ℝ := x * C_val
  have hS_hasSum : HasSum (fun n : ℕ ↦ (catalan n : ℝ) * x ^ (n + 1)) S := by
    have h := hf_sum.hasSum.mul_left x
    refine h.congr_fun fun n ↦ ?_
    ring
  have hS_eq : S - S ^ 2 = x := by
    dsimp only [S]
    linear_combination -x * hquad
  have hsq : (1 - 2 * S) ^ 2 = 1 - 4 * x := by linear_combination -4 * hS_eq
  have hS_lt_half : S < 1 / 2 := by
    have hnorm_le_two : (∑' n : ℕ, ‖(catalan n : ℝ) * x ^ n‖) ≤ 2 := by
      refine hnorm_sum.tsum_le_of_sum_le fun s ↦ ?_
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      calc ∑ n ∈ s, ‖(catalan n : ℝ) * x ^ n‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖(catalan n : ℝ) * x ^ n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hN hn))))
              fun _ _ _ ↦ norm_nonneg _
        _ ≤ ∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * (1 / 4 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (catalan n)), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx.le n)
              (Nat.cast_nonneg _)
        _ ≤ 2 := (catalan_partialSum_quarter_lt_two N).le
    have hC_le_two : |C_val| ≤ 2 := (norm_tsum_le_tsum_norm hnorm_sum).trans hnorm_le_two
    have habs_S : |S| < 1 / 2 := by
      rw [show |S| = |x| * |C_val| from abs_mul x C_val]
      calc |x| * |C_val| ≤ |x| * 2 := mul_le_mul_of_nonneg_left hC_le_two (abs_nonneg x)
        _ < (1 / 4) * 2 := mul_lt_mul_of_pos_right hx zero_lt_two
        _ = 1 / 2 := by norm_num
    exact (abs_lt.mp habs_S).2
  have h12S_pos : 0 ≤ 1 - 2 * S := by linarith
  have hsqrt : Real.sqrt (1 - 4 * x) = 1 - 2 * S := by
    rw [← hsq, Real.sqrt_sq h12S_pos]
  have hS_val : S = (1 - Real.sqrt (1 - 4 * x)) / 2 := by linarith
  rwa [hS_val] at hS_hasSum

/-- Divergence outside the closed disk of radius $\frac{1}{4}$: for $|x| > \frac{1}{4}$, the
Catalan rainbow series $\sum_{n=0}^\infty C_n x^{n+1}$ is not summable. -/
theorem not_summable_rainbowCatalan {x : ℝ} (hx : 1 / 4 < |x|) :
    ¬ Summable (fun n : ℕ ↦ (catalan n : ℝ) * x ^ (n + 1)) := by
  intro hsum
  have h0 := hsum.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun n : ℕ ↦ |(catalan n : ℝ) * x ^ (n + 1)|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using h0.norm
  set r : ℝ := 4 * |x|
  have hr1 : 1 < r := by dsimp [r]; linarith
  set q : ℝ := (1 + r) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqr : q < r := by dsimp [q]; linarith
  have hratio_gt : 1 < r / q := (one_lt_div (by positivity)).mpr hqr
  have hpoly : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (r / q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hratio_gt
  have hev_poly : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / (r / q) ^ n < 1 / 8 :=
    hpoly.eventually (gt_mem_nhds (by norm_num))
  have hev_zero : ∀ᶠ n : ℕ in atTop, |(catalan n : ℝ) * x ^ (n + 1)| < |x| :=
    hnorm0.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn1, hnp, hnz⟩ :=
    ((eventually_ge_atTop 1).and (hev_poly.and hev_zero)).exists
  have hn_pos : 0 < n := by omega
  have hcb : 4 ^ n ≤ 2 * n * ((n + 1) * catalan n) := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact Nat.four_pow_le_two_mul_self_mul_centralBinom n hn_pos
  have hcb_real : (4 : ℝ) ^ n ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) * (catalan n : ℝ) := by
    have hcb' : 4 ^ n ≤ 2 * n * (n + 1) * catalan n := by simpa [Nat.mul_assoc] using hcb
    exact_mod_cast hcb'
  have hn2_le : 2 * (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hrq_pos : 0 < (r / q) ^ n := pow_pos (by positivity) n
  have h4n2_lt : 4 * (n : ℝ) ^ 2 < (r / q) ^ n := by
    have hlt := (div_lt_iff₀ hrq_pos).mp hnp
    linarith
  have hqn_pos : 0 < q ^ n := pow_pos (by positivity) n
  have hqn_gt_one : 1 ≤ q ^ n := one_le_pow₀ hq1.le
  have hterm_ge : |x| ≤ |(catalan n : ℝ) * x ^ (n + 1)| := by
    rw [abs_mul, abs_of_nonneg (a := (catalan n : ℝ)) (Nat.cast_nonneg _), pow_succ, abs_mul,
      abs_pow]
    have hx_pos : 0 < |x| := by linarith
    have hcat_pos : (4 : ℝ) ^ n / (4 * (n : ℝ) ^ 2) ≤ (catalan n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hn2_le (Nat.cast_nonneg (catalan n))]
    have hprod : 1 ≤ (catalan n : ℝ) * |x| ^ n := by
      have h1 : q ^ n ≤ ((4 : ℝ) ^ n / (4 * (n : ℝ) ^ 2)) * |x| ^ n := by
        have hr_eq : (4 : ℝ) ^ n * |x| ^ n = r ^ n := by dsimp [r]; rw [mul_pow]
        rw [div_mul_eq_mul_div, hr_eq, le_div_iff₀ (by positivity)]
        have hrq_eq : (r / q) ^ n * q ^ n = r ^ n := by
          rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_right h4n2_lt hqn_pos]
      exact hqn_gt_one.trans (h1.trans (mul_le_mul_of_nonneg_right hcat_pos (by positivity)))
    nlinarith
  linarith

end RainbowApproximation

end Papers.arxiv_2408_15883

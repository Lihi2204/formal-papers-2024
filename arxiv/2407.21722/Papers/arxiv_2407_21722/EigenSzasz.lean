module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.GrowthMapping
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Eigenfunctions of $S_{n,j}$ and Modified Bessel Representation

Definition and analytic properties of the eigenfunction family $g_{j,p}$ (`eigenSzasz`),
summability, continuity, membership in $E_A$ ($A > 0$) and $E$, non-degeneracy for $j \ge 0$ or
$p \ne 0$, Theorem 4 ($S_{n,j} g_{j,p} = e^{p/n} g_{j,p}$), the Case-1 disproof of Remark
L700–706, and the sharp real and complex modified Bessel representations.

## Main declarations

* `Papers.arxiv_2407_21722.eigenSzasz`, `eigenSzasz_def`, `eigenSzasz_apply`,
  `eigenSzasz_eq_tsum`: the eigenfunction family $g_{j,p}(x)$.
* `Papers.arxiv_2407_21722.summable_eigenSzasz`, `continuous_eigenSzasz`,
  `eigenSzasz_mem_expGrowthSubmodule`, `eigenSzasz_mem_expGrowthUnionSubmodule`.
* `Papers.arxiv_2407_21722.eigenSzasz_ne_zero`,
  `Papers.arxiv_2407_21722.eigenSzasz_eq_zero_of_neg_zero`.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_eigenSzasz`: Theorem 4
  (`theorem-eigenfunctions`), $(S_{n,j} g_{j,p})(x) = e^{p/n} g_{j,p}(x)$ for $n > 0$.
* `Papers.arxiv_2407_21722.remark_besselI_counterexample`,
  `Papers.arxiv_2407_21722.eigenSzasz_eq_besselI_pos`,
  `Papers.arxiv_2407_21722.eigenSzasz_eq_complex_besselI`.

## Source correspondence

* `main.tex` Section 4 (`\label{theorem-eigenfunctions}` at
  L617–699, Remark at L700–706).

## Formalization Notes

* Remark (Section 4, L700–706) writes $g_{j,p}(x) = (px)^{j/2} I_j(2\sqrt{px})$; the prefactor
  should be $(x/p)^{j/2} = p^{-j} (px)^{j/2}$ (`remark_besselI_counterexample`,
  `eigenSzasz_eq_besselI_pos`). For $j < 0$ and $p = 0$, $g_{j,0} = 0$ identically
  (`eigenSzasz_eq_zero_of_neg_zero`).
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Eigenfunction Family $g_{j,p}$, Convergence, Growth, and Non-Degeneracy -/

section EigenSzasz

/-- The eigenfunction family $g_{j,p}$ of Theorem 4:
$$g_{j,p}(x) = \sum_{m=\max\{0,-j\}}^{\infty} \frac{p^m x^{m+j}}{m!(m+j)!},$$
reindexed by $k \in \mathbb{N}$ via $m = \max(0, -j) + k$ and $m + j = \max(0, j) + k$. -/
noncomputable def eigenSzasz (j : ℤ) (p x : ℝ) : ℝ :=
  ∑' k : ℕ, p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
    ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ))

/-- Unapplied function unfolding of `eigenSzasz`. -/
theorem eigenSzasz_def (j : ℤ) (p : ℝ) :
    eigenSzasz j p = fun x ↦
      ∑' k : ℕ, p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `eigenSzasz`. -/
@[simp, grind =]
theorem eigenSzasz_apply (j : ℤ) (p x : ℝ) :
    eigenSzasz j p x =
      ∑' k : ℕ, p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ)) := by
  rfl

private lemma fac_ne_zero (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr m.factorial_ne_zero

private lemma hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hk)
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private lemma add_factorial_div_mul_factorial (u v : ℕ) :
    ((u + v).factorial : ℝ) / ((u.factorial : ℝ) * (v.factorial : ℝ)) =
      ((u + v).choose u : ℝ) := by
  have hcast : ((u + v).choose u : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ) =
      ((u + v).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u v) :
      (u + v).choose u * u.factorial * v.factorial = (u + v).factorial)
  rw [← hcast]; field_simp [fac_ne_zero u, fac_ne_zero v]

private lemma norm_eigenTerm_le (j : ℤ) {p x R : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (k : ℕ) :
    ‖p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
      ((((max 0 (-j)).toNat + k).factorial : ℝ) *
        (((max 0 j).toNat + k).factorial : ℝ))‖ ≤
      (|p| ^ (max 0 (-j)).toNat * R ^ (max 0 j).toNat) *
        ((|p| * R) ^ k / (k.factorial : ℝ)) := by
  let m₀ := (max 0 (-j)).toNat; let k₀ := (max 0 j).toNat
  have hden : (k.factorial : ℝ) ≤ ((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ) :=
    le_trans (by exact_mod_cast Nat.factorial_le (Nat.le_add_left k m₀))
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (k₀ + k).factorial_pos))
  have hxpow : |x| ^ (k₀ + k) ≤ R ^ (k₀ + k) := pow_le_pow_left₀ (abs_nonneg x) hx (k₀ + k)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
    abs_of_pos (a := _ * _) (by positivity)]
  calc |p| ^ (m₀ + k) * |x| ^ (k₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))
    _ ≤ |p| ^ (m₀ + k) * R ^ (k₀ + k) / (k.factorial : ℝ) := by gcongr
    _ = (|p| ^ m₀ * R ^ k₀) * ((|p| * R) ^ k / (k.factorial : ℝ)) := by
        rw [pow_add, pow_add, mul_pow]; ring

/-- Equivalence of `eigenSzasz` with the literal $\mathbb{N}$-indexed sum starting at
$m = \max\{0, -j\}$. -/
theorem eigenSzasz_eq_tsum (j : ℤ) (p x : ℝ) :
    eigenSzasz j p x = ∑' m : ℕ, if max 0 (-j) ≤ (m : ℤ) then p ^ m * x ^ ((m : ℤ) + j).toNat /
        ((m.factorial : ℝ) * (((m : ℤ) + j).toNat.factorial : ℝ)) else 0 := by
  let g : ℕ → ℝ := fun m ↦ if max 0 (-j) ≤ (m : ℤ) then p ^ m * x ^ ((m : ℤ) + j).toNat /
    ((m.factorial : ℝ) * (((m : ℤ) + j).toNat.factorial : ℝ)) else 0
  let ι : ℕ → ℕ := fun k ↦ (max 0 (-j)).toNat + k
  have hinj : Function.Injective ι := fun a b hab ↦ by dsimp [ι] at hab; omega
  have hsupp : Function.support g ⊆ Set.range ι := fun m hm ↦ by
    by_contra hmem; apply hm; dsimp [g]; split_ifs with hjm
    · exact absurd ⟨m - (max 0 (-j)).toNat, by dsimp [ι]; omega⟩ hmem
    · rfl
  rw [eigenSzasz_apply, ← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  have h1 : max 0 (-j) ≤ ((ι k : ℕ) : ℤ) := by dsimp [ι]; omega
  have h2 : ((ι k : ℕ) : ℤ) + j = ((max 0 j).toNat + k : ℕ) := by dsimp [ι]; omega
  dsimp [g]; simp only [h1, ↓reduceIte, h2, Int.toNat_natCast]; rfl

/-- Norm summability of the series defining `eigenSzasz j p x` for all `j : ℤ`, `p x : ℝ`. -/
theorem summable_norm_eigenSzasz (j : ℤ) (p x : ℝ) :
    Summable (fun k : ℕ ↦ ‖p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
      ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ))‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_eigenTerm_le j (abs_nonneg x) le_rfl k)
    ((Real.summable_pow_div_factorial (|p| * |x|)).mul_left _)

/-- Summability of the series defining `eigenSzasz j p x` for all `j : ℤ`, `p x : ℝ`. -/
theorem summable_eigenSzasz (j : ℤ) (p x : ℝ) :
    Summable (fun k : ℕ ↦ p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
      ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ))) :=
  (summable_norm_eigenSzasz j p x).of_norm

/-- `HasSum` characterization of `eigenSzasz j p x`. -/
theorem hasSum_eigenSzasz (j : ℤ) (p x : ℝ) :
    HasSum (fun k : ℕ ↦ p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
      ((((max 0 (-j)).toNat + k).factorial : ℝ) *
        (((max 0 j).toNat + k).factorial : ℝ))) (eigenSzasz j p x) := by
  rw [eigenSzasz_apply]; exact (summable_eigenSzasz j p x).hasSum

/-- Evaluation of `eigenSzasz` at $p = 0$. -/
theorem eigenSzasz_zero_left (j : ℤ) (x : ℝ) :
    eigenSzasz j 0 x = if 0 ≤ j then x ^ j.toNat / (j.toNat.factorial : ℝ) else 0 := by
  rw [eigenSzasz_apply]
  by_cases hj : 0 ≤ j
  · simp only [hj, ↓reduceIte, show (max 0 (-j)).toNat = 0 by omega,
      show (max 0 j).toNat = j.toNat by omega]
    rw [tsum_eq_single 0 fun k hk ↦ by rw [zero_add, zero_pow hk, zero_mul, zero_div]]; simp
  · have h0 (k : ℕ) : (0 : ℝ) ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) *
          (((max 0 j).toNat + k).factorial : ℝ)) = 0 := by
      rw [zero_pow (by omega), zero_mul, zero_div]
    simp only [hj, ↓reduceIte, h0, tsum_zero]

/-- For $j < 0$ and $p = 0$, $g_{j,0} = 0$ identically. -/
theorem eigenSzasz_eq_zero_of_neg_zero {j : ℤ} (hj : j < 0) : eigenSzasz j 0 = 0 := by
  ext x; simp [not_le.mpr hj]

/-- Evaluation of `eigenSzasz` at $x = 0$. -/
theorem eigenSzasz_zero_right (j : ℤ) (p : ℝ) :
    eigenSzasz j p 0 =
      if 0 < j then 0 else if j = 0 then 1 else p ^ (-j).toNat / ((-j).toNat.factorial : ℝ) := by
  rw [eigenSzasz_apply]
  by_cases hj : 0 < j
  · have h0 (k : ℕ) : p ^ ((max 0 (-j)).toNat + k) * (0 : ℝ) ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) *
          (((max 0 j).toNat + k).factorial : ℝ)) = 0 := by
      rw [zero_pow (by omega), mul_zero, zero_div]
    simp only [hj, ↓reduceIte, h0, tsum_zero]
  · simp only [hj, ↓reduceIte, show (max 0 j).toNat = 0 by omega]
    rw [tsum_eq_single 0 fun k hk ↦ by rw [zero_add, zero_pow hk, mul_zero, zero_div]]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0, show (max 0 (-j)).toNat = (-j).toNat by omega]

/-- Non-degeneracy of `eigenSzasz j p`: whenever $j \ge 0$ or $p \ne 0$, `eigenSzasz j p ≠ 0`. -/
theorem eigenSzasz_ne_zero {j : ℤ} {p : ℝ} (h : 0 ≤ j ∨ p ≠ 0) : eigenSzasz j p ≠ 0 := by
  by_cases hj : j < 0
  · have hp : p ≠ 0 := h.resolve_left (not_le.mpr hj)
    intro heq; have h0 := congrFun heq 0
    rw [eigenSzasz_zero_right, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hj.ne)] at h0
    exact div_ne_zero (pow_ne_zero _ hp) (fac_ne_zero _) h0
  · have hm0 : (max 0 (-j)).toNat = 0 := by omega
    have hk0 : (max 0 j).toNat = j.toNat := by omega
    let x : ℝ := 1 / (4 * (|p| + 1) * (j.toNat.factorial : ℝ))
    have hx_pos : 0 < x := by positivity
    have hfac : (1 : ℝ) ≤ (j.toNat.factorial : ℝ) := by exact_mod_cast j.toNat.factorial_pos
    have hpx : |p| * x ≤ 1 / 2 := by
      calc |p| * x ≤ (|p| + 1) * (1 / (4 * (|p| + 1) * 1)) := by dsimp [x]; gcongr; linarith
        _ ≤ 1 / 2 := by field_simp [(by positivity : |p| + 1 ≠ 0)]; norm_num
    have htail_lt : 2 * (|p| * x) < 1 / (j.toNat.factorial : ℝ) := by
      have h2 : 2 * ((|p| + 1) * x) = 1 / (2 * (j.toNat.factorial : ℝ)) := by
        dsimp [x]; field_simp [(by positivity : |p| + 1 ≠ 0)]; norm_num
      nlinarith [(one_div_lt_one_div (by positivity) (by positivity)).mpr
        (show (j.toNat.factorial : ℝ) < 2 * (j.toNat.factorial : ℝ) by linarith)]
    let t : ℕ → ℝ := fun k ↦ p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
      ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ))
    have hgeom : Summable (fun k : ℕ ↦ (x ^ j.toNat * (|p| * x)) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm (k : ℕ) : ‖t (k + 1)‖ ≤ (x ^ j.toNat * (|p| * x)) * (1 / 2 : ℝ) ^ k := by
      have hden1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * ((j.toNat + (k + 1)).factorial : ℝ) := by
        exact_mod_cast Nat.mul_pos (k + 1).factorial_pos (j.toNat + (k + 1)).factorial_pos
      rw [Real.norm_eq_abs]; dsimp [t]
      rw [hm0, hk0, zero_add, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hx_pos,
        abs_of_pos (a := _ * _) (by positivity)]
      calc |p| ^ (k + 1) * x ^ (j.toNat + (k + 1)) /
            (((k + 1).factorial : ℝ) * ((j.toNat + (k + 1)).factorial : ℝ))
        _ ≤ |p| ^ (k + 1) * x ^ (j.toNat + (k + 1)) / 1 := by gcongr
        _ = (x ^ j.toNat * (|p| * x)) * (|p| * x) ^ k := by
            rw [div_one, pow_add |p| k 1, pow_one, pow_add x j.toNat (k + 1),
              pow_add x k 1, pow_one, mul_pow]; ring
        _ ≤ _ := by gcongr
    have ht_shift : Summable (fun k : ℕ ↦ ‖t (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
    have htail_bound : |∑' k : ℕ, t (k + 1)| ≤ 2 * (x ^ j.toNat * (|p| * x)) := by
      calc |∑' k : ℕ, t (k + 1)| ≤ ∑' k : ℕ, ‖t (k + 1)‖ := norm_tsum_le_tsum_norm ht_shift
        _ ≤ ∑' k : ℕ, (x ^ j.toNat * (|p| * x)) * (1 / 2 : ℝ) ^ k :=
            ht_shift.tsum_le_tsum hterm hgeom
        _ = 2 * (x ^ j.toNat * (|p| * x)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have ht_split : eigenSzasz j p x = x ^ j.toNat * (1 / (j.toNat.factorial : ℝ)) +
        ∑' k : ℕ, t (k + 1) := by
      rw [eigenSzasz_apply, (summable_eigenSzasz j p x).tsum_eq_zero_add]
      simp [t, hm0, hk0, div_eq_mul_inv]
    have hdiff : 0 < x ^ j.toNat * (1 / (j.toNat.factorial : ℝ) - 2 * (|p| * x)) :=
      mul_pos (pow_pos hx_pos _) (sub_pos.mpr htail_lt)
    intro heq; have h0 := congrFun heq x; rw [Pi.zero_apply] at h0
    linarith [(abs_le.mp htail_bound).1]

/-- Continuity of `eigenSzasz j p` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_eigenSzasz (j : ℤ) (p : ℝ) : Continuous (eigenSzasz j p) := by
  rw [eigenSzasz_def]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let R := |x₀| + 1; let S : Set ℝ := Metric.closedBall 0 R
  have hR : 0 ≤ R := by positivity
  have hS : Continuous fun q : S ↦
      ∑' k : ℕ, p ^ ((max 0 (-j)).toNat + k) * q.1 ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) * (((max 0 j).toNat + k).factorial : ℝ)) :=
    continuous_tsum (fun k ↦ by fun_prop)
      ((Real.summable_pow_div_factorial (|p| * R)).mul_left _) fun k q ↦ norm_eigenTerm_le j hR
        (by simpa only [S, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using q.2) k
  exact (continuousOn_iff_continuous_domRestrict.mpr hS).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simp [R]))

private lemma pow_div_sq_factorial_le (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    r ^ k / (k.factorial : ℝ) ^ 2 ≤ (4 * r) ^ k / ((2 * k).factorial : ℝ) := by
  have h1 := add_factorial_div_mul_factorial k k
  rw [show k + k = 2 * k by omega,
    div_eq_iff (mul_ne_zero (fac_ne_zero k) (fac_ne_zero k))] at h1
  have h2k : ((2 * k).factorial : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) ^ 2 := by
    rw [h1, ← sq, show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_two_pow (2 * k) k)
      (by positivity)
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (2 * k).factorial_pos)]
  calc r ^ k * ((2 * k).factorial : ℝ) ≤ r ^ k * (4 ^ k * (k.factorial : ℝ) ^ 2) := by gcongr
    _ = (4 * r) ^ k * (k.factorial : ℝ) ^ 2 := by rw [mul_pow]; ring

/-- Every eigenfunction $g_{j,p}$ lies in $E_A$ for every $A > 0$. -/
theorem eigenSzasz_mem_expGrowthSubmodule {A : ℝ} (hA : 0 < A) (j : ℤ) (p : ℝ) :
    eigenSzasz j p ∈ MeasureTheory.expGrowthSubmodule A := by
  have hloc : LocallyIntegrableOn (eigenSzasz j p) (Set.Ici (0 : ℝ)) volume :=
    (continuous_eigenSzasz j p).continuousOn.locallyIntegrableOn measurableSet_Ici
  let m₀ := (max 0 (-j)).toNat; let k₀ := (max 0 j).toNat; let A2 := A / 2
  have hA2 : 0 < A2 := by positivity
  let C : ℝ := (|p| ^ m₀ + 1) * ((k₀.factorial : ℝ) / A2 ^ k₀) * Real.exp (|p| / A2)
  refine MeasureTheory.mem_expGrowthSubmodule_iff.mpr
    ((MeasureTheory.hasExpGrowthOnIci_iff A (eigenSzasz j p)).mpr ⟨hloc, C, by positivity,
      fun x hx ↦ ?_⟩)
  let y : ℝ := |p| / A2 + A2 * x; have hy : 0 ≤ y := by positivity
  have h4px : 4 * |p| * x ≤ y ^ 2 := by
    have hid : y ^ 2 - 4 * |p| * x = (|p| / A2 - A2 * x) ^ 2 := by
      dsimp [y]; field_simp [hA2.ne']; ring
    linarith [sq_nonneg (|p| / A2 - A2 * x)]
  have hxk0 : x ^ k₀ ≤ (k₀.factorial : ℝ) / A2 ^ k₀ * Real.exp (A2 * x) := by
    have hle := Real.pow_div_factorial_le_exp (A2 * x) (mul_nonneg hA2.le hx) k₀
    calc x ^ k₀ = ((A2 * x) ^ k₀ / (k₀.factorial : ℝ)) * ((k₀.factorial : ℝ) / A2 ^ k₀) := by
          rw [mul_pow]; field_simp [pow_ne_zero k₀ hA2.ne', fac_ne_zero k₀]
      _ ≤ Real.exp (A2 * x) * ((k₀.factorial : ℝ) / A2 ^ k₀) := by gcongr
      _ = _ := mul_comm _ _
  have hterm_le (k : ℕ) : ‖p ^ (m₀ + k) * x ^ (k₀ + k) /
      (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))‖ ≤
      (|p| ^ m₀ * x ^ k₀) * (y ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have hden : (k.factorial : ℝ) ^ 2 ≤ ((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ) := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_add_left k m₀))
        (by exact_mod_cast Nat.factorial_le (Nat.le_add_left k k₀))
        (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg hx,
      abs_of_pos (a := _ * _) (by positivity)]
    calc |p| ^ (m₀ + k) * x ^ (k₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))
      _ ≤ |p| ^ (m₀ + k) * x ^ (k₀ + k) / (k.factorial : ℝ) ^ 2 := by gcongr
      _ = (|p| ^ m₀ * x ^ k₀) * ((|p| * x) ^ k / (k.factorial : ℝ) ^ 2) := by
          rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ (|p| ^ m₀ * x ^ k₀) * ((4 * (|p| * x)) ^ k / ((2 * k).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (pow_div_sq_factorial_le (|p| * x) (by positivity) k)
            (by positivity)
      _ ≤ (|p| ^ m₀ * x ^ k₀) * (y ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          rw [pow_mul y 2 k]; gcongr; linarith [h4px]
  have heven_sum : Summable (fun k : ℕ ↦ y ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial y).comp_injective (mul_right_injective₀ two_ne_zero)
  have heven_le : (∑' k : ℕ, y ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤ Real.exp y := by
    rw [← (hasSum_pow_div_factorial_exp y).tsum_eq]
    exact heven_sum.tsum_le_tsum_of_inj (fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
      (fun n _ ↦ div_nonneg (pow_nonneg hy n) (Nat.cast_nonneg _))
      (fun _ ↦ le_rfl) (Real.summable_pow_div_factorial y)
  have hexp_split : Real.exp (A2 * x) * Real.exp y = Real.exp (|p| / A2) * Real.exp (A * x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [y, A2]; ring
  calc |eigenSzasz j p x|
    _ ≤ ∑' k : ℕ, ‖p ^ (m₀ + k) * x ^ (k₀ + k) /
          (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))‖ := by
        rw [eigenSzasz_apply]; exact norm_tsum_le_tsum_norm (summable_norm_eigenSzasz j p x)
    _ ≤ ∑' k : ℕ, (|p| ^ m₀ * x ^ k₀) * (y ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (summable_norm_eigenSzasz j p x).tsum_le_tsum hterm_le (heven_sum.mul_left _)
    _ = (|p| ^ m₀ * x ^ k₀) * ∑' k : ℕ, y ^ (2 * k) / ((2 * k).factorial : ℝ) := tsum_mul_left
    _ ≤ (|p| ^ m₀ * ((k₀.factorial : ℝ) / A2 ^ k₀ * Real.exp (A2 * x))) * Real.exp y := by gcongr
    _ = |p| ^ m₀ * ((k₀.factorial : ℝ) / A2 ^ k₀) * Real.exp (|p| / A2) * Real.exp (A * x) := by
        rw [mul_assoc, mul_assoc, hexp_split]; ring
    _ ≤ C * Real.exp (A * x) := by dsimp [C]; gcongr; linarith

/-- Every eigenfunction $g_{j,p}$ belongs to the union growth space
$E = \bigcup_{A \ge 0} E_A$. -/
theorem eigenSzasz_mem_expGrowthUnionSubmodule (j : ℤ) (p : ℝ) :
    eigenSzasz j p ∈ expGrowthUnionSubmodule :=
  expGrowthSubmodule_le_expGrowthUnionSubmodule zero_le_one
    (eigenSzasz_mem_expGrowthSubmodule zero_lt_one j p)

end EigenSzasz

/-! ### 2. Theorem 4: Eigenfunction Property -/

section EigenvalueTheorem

private lemma factorial_max_pos_neg_mul (j : ℤ) (k : ℕ) :
    ((max 0 (-j)).toNat + k).factorial * ((max 0 j).toNat + k).factorial =
      k.factorial * ((max 0 (-j)).toNat + (max 0 j).toNat + k).factorial := by
  by_cases hj : 0 ≤ j
  · rw [show (max 0 (-j)).toNat = 0 by omega, zero_add, zero_add]
  · rw [show (max 0 j).toNat = 0 by omega, zero_add, add_zero, mul_comm]

private lemma tsum_pow_mul_factorial_div (a b : ℕ) (n x : ℝ) :
    (∑' r : ℕ, n ^ r * x ^ r * ((r + a + b).factorial : ℝ) /
      ((r.factorial : ℝ) * ((r + a).factorial : ℝ))) =
      Real.exp (n * x) * ∑ l ∈ Finset.range (b + 1),
        (b.choose l : ℝ) * (((a + b).factorial : ℝ) / ((l + a).factorial : ℝ)) * (n * x) ^ l := by
  let f : ℕ → ℝ := fun l ↦
    (b.choose l : ℝ) * (((a + b).factorial : ℝ) / ((l + a).factorial : ℝ)) * (n * x) ^ l
  let g : ℕ → ℝ := fun s ↦ (n * x) ^ s / (s.factorial : ℝ)
  have hf_zero : ∀ l, l ∉ Finset.range (b + 1) → f l = 0 := fun l hl ↦ by
    simp [f, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hl)]
  have hf_sum : Summable (fun l : ℕ ↦ ‖f l‖) :=
    summable_of_ne_finset_zero (s := Finset.range (b + 1)) fun l hl ↦ by
      rw [hf_zero l hl, norm_zero]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_sum
    (NormedSpace.norm_expSeries_div_summable (n * x))
  rw [tsum_eq_sum hf_zero, (hasSum_pow_div_factorial_exp (n * x)).tsum_eq, mul_comm] at hprod
  rw [hprod]
  refine tsum_congr fun r ↦ ?_
  have hcoeff (l : ℕ) (hl : l ∈ Finset.range (r + 1)) :
      f l * g (r - l) = (((a + b).factorial : ℝ) / ((r + a).factorial : ℝ)) *
        ((b.choose l : ℝ) * ((r + a).choose (r - l) : ℝ)) * (n * x) ^ r := by
    have hlr : l ≤ r := Finset.mem_range_succ_iff.mp hl
    by_cases hlb : l ≤ b
    · have hch : ((r + a).choose (r - l) : ℝ) * ((r - l).factorial : ℝ) *
          ((l + a).factorial : ℝ) = ((r + a).factorial : ℝ) := by
        exact_mod_cast (by
          simpa [show r + a - (r - l) = l + a by omega] using
            Nat.choose_mul_factorial_mul_factorial (show r - l ≤ r + a by omega) :
          (r + a).choose (r - l) * (r - l).factorial * (l + a).factorial = (r + a).factorial)
      have hfrac : (b.choose l : ℝ) * (((a + b).factorial : ℝ) / ((l + a).factorial : ℝ)) /
          ((r - l).factorial : ℝ) = (((a + b).factorial : ℝ) / ((r + a).factorial : ℝ)) *
            ((b.choose l : ℝ) * ((r + a).choose (r - l) : ℝ)) := by
        rw [div_eq_iff (fac_ne_zero (r - l))]
        field_simp [fac_ne_zero (l + a), fac_ne_zero (r + a)]; rw [← hch]; ring
      dsimp [f, g]
      rw [show (b.choose l : ℝ) * (((a + b).factorial : ℝ) / ((l + a).factorial : ℝ)) *
            (n * x) ^ l * ((n * x) ^ (r - l) / ((r - l).factorial : ℝ)) =
          ((b.choose l : ℝ) * (((a + b).factorial : ℝ) / ((l + a).factorial : ℝ)) /
            ((r - l).factorial : ℝ)) * ((n * x) ^ l * (n * x) ^ (r - l)) by ring,
        hfrac, ← pow_add, add_tsub_cancel_of_le hlr]
    · simp [f, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlb)]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_mul, ← Finset.mul_sum]
  have hvand : (∑ l ∈ Finset.range (r + 1), (b.choose l : ℝ) * ((r + a).choose (r - l) : ℝ)) =
      ((b + (r + a)).choose r : ℝ) := by
    exact_mod_cast (by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ b.choose i * (r + a).choose j) r] :
      (∑ l ∈ Finset.range (r + 1), b.choose l * (r + a).choose (r - l)) = (b + (r + a)).choose r)
  have hfac : ((b + (r + a)).choose r : ℝ) * (r.factorial : ℝ) * ((a + b).factorial : ℝ) =
      ((r + a + b).factorial : ℝ) := by
    exact_mod_cast (by
      rw [show b + (r + a) = r + a + b by omega]
      simpa [show r + a + b - r = a + b by omega] using
        Nat.choose_mul_factorial_mul_factorial (show r ≤ r + a + b by omega) :
      (b + (r + a)).choose r * r.factorial * (a + b).factorial = (r + a + b).factorial)
  rw [hvand, mul_pow]; field_simp [fac_ne_zero (r + a), fac_ne_zero r]; rw [← hfac]; ring

/-- Direct proof of the $p = 0$ case of Theorem 4 using polynomial preservation
(`szaszMirakjanDurrmeyer_one` and `szaszMirakjanDurrmeyer_monomial_self`). -/
theorem szaszMirakjanDurrmeyer_eigenSzasz_zero_left {n : ℝ} (hn : 0 < n) (j : ℤ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (eigenSzasz j 0) x = eigenSzasz j 0 x := by
  by_cases hj : 0 ≤ j
  · have heq : eigenSzasz j 0 = (j.toNat.factorial : ℝ)⁻¹ • fun t : ℝ ↦ t ^ j.toNat := by
      ext t; rw [eigenSzasz_zero_left]; simp [hj, inv_mul_eq_div]
    rw [heq, szaszMirakjanDurrmeyer_smul, Pi.smul_apply, smul_eq_mul]
    rcases Int.eq_ofNat_of_zero_le hj with ⟨m, rfl⟩
    rcases m with _ | m
    · simpa using szaszMirakjanDurrmeyer_one hn 0 x
    · rw [szaszMirakjanDurrmeyer_monomial_self hn (by omega) x]
  · rw [eigenSzasz_eq_zero_of_neg_zero (not_le.mp hj)]
    conv_lhs => rw [show (0 : ℝ → ℝ) = (0 : ℝ) • (0 : ℝ → ℝ) by ext; simp,
      szaszMirakjanDurrmeyer_smul]
    simp

/-- **Theorem 4**: for all $j \in \mathbb{Z}$,
$p \in \mathbb{R}$, $n > 0$, and $x \in \mathbb{R}$, the function $g_{j,p}$ is an
eigenfunction of $S_{n,j}$ with eigenvalue $e^{p/n}$:
$$(S_{n,j} g_{j,p})(x) = e^{p/n} g_{j,p}(x).$$ -/
theorem szaszMirakjanDurrmeyer_eigenSzasz {n : ℝ} (hn : 0 < n) (j : ℤ) (p x : ℝ) :
    szaszMirakjanDurrmeyer n j (eigenSzasz j p) x = Real.exp (p / n) * eigenSzasz j p x := by
  by_cases hp : p = 0
  · subst hp; simpa [div_zero] using szaszMirakjanDurrmeyer_eigenSzasz_zero_left hn j x
  let m₀ := (max 0 (-j)).toNat; let k₀ := (max 0 j).toNat; let a := m₀ + k₀
  have ha_mul (k : ℕ) : ((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ) =
      (k.factorial : ℝ) * ((a + k).factorial : ℝ) := by
    exact_mod_cast factorial_max_pos_neg_mul j k
  have ha_comm (r : ℕ) : ((k₀ + r).factorial : ℝ) * ((m₀ + r).factorial : ℝ) =
      (r.factorial : ℝ) * ((r + a).factorial : ℝ) := by rw [mul_comm, ha_mul r, add_comm a r]
  have hzpow (k : ℕ) : n ^ (-(((k₀ + k : ℕ) : ℤ) + 1)) = (n ^ (k₀ + k + 1))⁻¹ := by
    rw [zpow_neg]; norm_cast
  let B : ℕ → ℕ → ℝ := fun r k ↦ Real.exp (-(n * x)) * (p ^ m₀ * x ^ k₀) *
    ((p / n) ^ k / ((k.factorial : ℝ) * ((a + k).factorial : ℝ))) *
    (n ^ r * x ^ r * ((r + a + k).factorial : ℝ) / ((r.factorial : ℝ) * ((r + a).factorial : ℝ)))
  let μ := volume.restrict (Set.Ici (0 : ℝ)); have hn0 : n ≠ 0 := hn.ne'
  have hterm_eq (r k : ℕ) : MeasureTheory.szaszBasis n (k₀ + r) x *
      (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n (m₀ + r) t *
        (p ^ (m₀ + k) * t ^ (k₀ + k) /
          (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ)))) = B r k := by
    have heq : (fun t : ℝ ↦ MeasureTheory.szaszBasis n (m₀ + r) t *
        (p ^ (m₀ + k) * t ^ (k₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ)))) =
        fun t ↦ (p ^ (m₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))) *
          (MeasureTheory.szaszBasis n (m₀ + r) t * t ^ (k₀ + k)) := by ext t; ring
    rw [heq, integral_const_mul, integral_szaszBasis_mul_pow_Ici hn (m₀ + r) (k₀ + k),
      MeasureTheory.szaszBasis_apply, mul_pow, hzpow k, pow_add, pow_add, pow_add, pow_add,
      pow_add n k₀ k, pow_one, ha_mul k,
      show m₀ + r + (k₀ + k) = r + a + k by dsimp [a]; omega]
    dsimp [B]; rw [← ha_comm r, div_pow]
    field_simp [hn0, fac_ne_zero (m₀ + r), fac_ne_zero (k₀ + r), fac_ne_zero k,
      fac_ne_zero (a + k)]
  have hrow_sum (r : ℕ) : MeasureTheory.szaszBasis n (k₀ + r) x *
      (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n (m₀ + r) t * eigenSzasz j p t) =
        ∑' k : ℕ, B r k := by
    let F : ℕ → ℝ → ℝ := fun k t ↦ MeasureTheory.szaszBasis n (m₀ + r) t *
      (p ^ (m₀ + k) * t ^ (k₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ)))
    have hF_int (k : ℕ) : Integrable (F k) μ := by
      have heq : F k = fun t ↦ (p ^ (m₀ + k) / (((m₀ + k).factorial : ℝ) *
          ((k₀ + k).factorial : ℝ))) *
          (MeasureTheory.szaszBasis n (m₀ + r) t * t ^ (k₀ + k)) := by
        ext t; dsimp [F]; ring
      rw [heq]; exact (integrableOn_szaszBasis_mul_pow_Ici hn (m₀ + r) (k₀ + k)).const_mul _
    have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ := by
      let C : ℝ := |p| ^ m₀ * 2 ^ (m₀ + r + k₀) / n ^ (k₀ + 1)
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((Real.summable_pow_div_factorial (2 * |p| / n)).mul_left C)
      have heq_norm : (fun t ↦ ‖F k t‖) =ᵐ[μ] fun t ↦
          (|p| ^ (m₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))) *
            (MeasureTheory.szaszBasis n (m₀ + r) t * t ^ (k₀ + k)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        rw [Real.norm_eq_abs]; dsimp [F]
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg (MeasureTheory.szaszBasis_nonneg hn.le ht _), abs_of_nonneg ht,
          abs_of_pos (a := _ * _) (by positivity)]; ring
      rw [integral_congr_ae heq_norm, integral_const_mul,
        integral_szaszBasis_mul_pow_Ici hn (m₀ + r) (k₀ + k), hzpow k, ← add_assoc]
      have hfacm : (k.factorial : ℝ) ≤ ((m₀ + k).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_left k m₀)
      have hch : (((m₀ + r + k₀ + k).factorial : ℝ) /
          (((m₀ + r).factorial : ℝ) * ((k₀ + k).factorial : ℝ))) ≤ 2 ^ (m₀ + r + k₀ + k) := by
        rw [show m₀ + r + k₀ + k = (m₀ + r) + (k₀ + k) by omega,
          add_factorial_div_mul_factorial (m₀ + r) (k₀ + k)]
        exact_mod_cast choose_le_two_pow ((m₀ + r) + (k₀ + k)) (m₀ + r)
      have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
      calc (|p| ^ (m₀ + k) / (((m₀ + k).factorial : ℝ) * ((k₀ + k).factorial : ℝ))) *
            (((m₀ + r + k₀ + k).factorial : ℝ) / ((m₀ + r).factorial : ℝ) *
              (n ^ (k₀ + k + 1))⁻¹)
        _ = (|p| ^ (m₀ + k) / ((m₀ + k).factorial : ℝ) / n ^ (k₀ + k + 1)) *
              (((m₀ + r + k₀ + k).factorial : ℝ) /
                (((m₀ + r).factorial : ℝ) * ((k₀ + k).factorial : ℝ))) := by ring
        _ ≤ (|p| ^ (m₀ + k) / (k.factorial : ℝ) / n ^ (k₀ + k + 1)) * 2 ^ (m₀ + r + k₀ + k) := by
            gcongr
        _ = C * ((2 * |p| / n) ^ k / (k.factorial : ℝ)) := by
            dsimp [C]; rw [pow_add, pow_add, pow_add, div_pow, mul_pow]; ring
    have hcongr : (fun t ↦ MeasureTheory.szaszBasis n (m₀ + r) t * eigenSzasz j p t) =
        fun t ↦ ∑' k : ℕ, F k t := by ext t; rw [eigenSzasz_apply, ← tsum_mul_left]
    change MeasureTheory.szaszBasis n (k₀ + r) x *
        (n * ∫ t, MeasureTheory.szaszBasis n (m₀ + r) t * eigenSzasz j p t ∂μ) = ∑' k : ℕ, B r k
    rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left,
      ← tsum_mul_left]
    exact tsum_congr fun k ↦ hterm_eq r k
  have hB_norm : Summable (fun rk : ℕ × ℕ ↦ ‖B rk.1 rk.2‖) := by
    let C : ℝ := Real.exp (-(n * x)) * |p| ^ m₀ * |x| ^ k₀ * 2 ^ a
    let fr : ℕ → ℝ := fun r ↦ C * ((2 * n * |x|) ^ r / (r.factorial : ℝ))
    let gk : ℕ → ℝ := fun k ↦ (2 * |p| / n) ^ k / (k.factorial : ℝ)
    have hfr_eq (r : ℕ) : ‖fr r‖ = fr r := abs_of_nonneg (by dsimp [fr]; positivity)
    have hfr_sum : Summable (fun r : ℕ ↦ ‖fr r‖) :=
      ((Real.summable_pow_div_factorial (2 * n * |x|)).mul_left C).congr fun r ↦ (hfr_eq r).symm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, k⟩ ↦ ?_)
      (summable_mul_of_summable_norm hfr_sum
        (NormedSpace.norm_expSeries_div_summable (2 * |p| / n)))
    have hch : (((r + a + k).factorial : ℝ) / (((a + k).factorial : ℝ) * (r.factorial : ℝ))) ≤
        2 ^ (r + a + k) := by
      rw [show r + a + k = (a + k) + r by omega, add_factorial_div_mul_factorial (a + k) r]
      exact_mod_cast choose_le_two_pow (a + k + r) (a + k)
    have hfacr : (r.factorial : ℝ) ≤ ((r + a).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right r a)
    have hfpos (m : ℕ) : |(m.factorial : ℝ)| = (m.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)
    have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [Real.norm_eq_abs]; dsimp [B]
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_pos hn, hfpos]
    calc Real.exp (-(n * x)) * (|p| ^ m₀ * |x| ^ k₀) *
          ((|p| / n) ^ k / ((k.factorial : ℝ) * ((a + k).factorial : ℝ))) *
          (n ^ r * |x| ^ r * ((r + a + k).factorial : ℝ) /
            ((r.factorial : ℝ) * ((r + a).factorial : ℝ)))
      _ = Real.exp (-(n * x)) * |p| ^ m₀ * |x| ^ k₀ * ((|p| / n) ^ k / (k.factorial : ℝ)) *
            ((n * |x|) ^ r / ((r + a).factorial : ℝ)) *
            (((r + a + k).factorial : ℝ) / (((a + k).factorial : ℝ) * (r.factorial : ℝ))) := by
          rw [mul_pow]; ring
      _ ≤ Real.exp (-(n * x)) * |p| ^ m₀ * |x| ^ k₀ * ((|p| / n) ^ k / (k.factorial : ℝ)) *
            ((n * |x|) ^ r / (r.factorial : ℝ)) * 2 ^ (r + a + k) := by gcongr
      _ = fr r * gk k := by dsimp [fr, gk, C]; rw [pow_add, pow_add, mul_pow, mul_pow]; ring
  have hB : Summable (uncurry B) := hB_norm.of_norm
  have hbound_zero : eigenSzasz j p 0 * ∑ k ∈ Finset.range j.toNat,
      MeasureTheory.szaszBasis n k x = 0 := by
    by_cases hj : 0 < j
    · rw [eigenSzasz_zero_right, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), zero_mul]
    · simp [Int.toNat_of_nonpos (not_lt.mp hj)]
  have htsum_row (k : ℕ) : (∑' r : ℕ, B r k) =
      ∑ l ∈ Finset.range (k + 1),
        (p ^ (m₀ + l) * x ^ (k₀ + l) /
          (((m₀ + l).factorial : ℝ) * ((k₀ + l).factorial : ℝ))) *
          ((p / n) ^ (k - l) / ((k - l).factorial : ℝ)) := by
    have hB_eq (r : ℕ) : B r k = (Real.exp (-(n * x)) * (p ^ m₀ * x ^ k₀) *
        ((p / n) ^ k / ((k.factorial : ℝ) * ((a + k).factorial : ℝ)))) *
        (n ^ r * x ^ r * ((r + a + k).factorial : ℝ) /
          ((r.factorial : ℝ) * ((r + a).factorial : ℝ))) := rfl
    simp_rw [hB_eq, tsum_mul_left, tsum_pow_mul_factorial_div a k n x]
    rw [← mul_assoc _ (Real.exp (n * x)),
      mul_right_comm (Real.exp (-(n * x)) * (p ^ m₀ * x ^ k₀)) _ (Real.exp (n * x)),
      mul_right_comm (Real.exp (-(n * x))) _ (Real.exp (n * x)),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Finset.mem_range_succ_iff.mp hl
    have hch : (k.choose l : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
    have hfac_l := ha_mul l; rw [add_comm a l] at hfac_l
    rw [← hch, mul_pow, div_pow, div_pow, show p ^ k = p ^ l * p ^ (k - l) by
        rw [← pow_add, add_tsub_cancel_of_le hlk],
      show n ^ k = n ^ l * n ^ (k - l) by rw [← pow_add, add_tsub_cancel_of_le hlk],
      pow_add, pow_add, hfac_l]
    field_simp [hn0, Nat.cast_ne_zero.mpr (Nat.choose_pos hlk).ne',
      fac_ne_zero l, fac_ne_zero (k - l), fac_ne_zero (l + a), fac_ne_zero (a + k)]
  rw [szaszMirakjanDurrmeyer_apply, hbound_zero, zero_add]
  change (∑' r : ℕ, MeasureTheory.szaszBasis n (k₀ + r) x *
    (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n (m₀ + r) t * eigenSzasz j p t)) =
    Real.exp (p / n) * eigenSzasz j p x
  simp_rw [hrow_sum]; rw [← hB.tsum_comm]; simp_rw [htsum_row]
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_eigenSzasz j p x)
    (NormedSpace.norm_expSeries_div_summable (p / n)),
    ← eigenSzasz_apply, (hasSum_pow_div_factorial_exp (p / n)).tsum_eq, mul_comm]

end EigenvalueTheorem

/-! ### 3. Modified Bessel Representations and Remark L700–706 (Case-1 Erratum) -/

section BesselRepresentation

/-- General complex modified Bessel identity for `eigenSzasz`: for $j \in \mathbb{Z}$, $p \ne 0$,
$x \in \mathbb{R}$ with $j \ge 0$ or $x \ne 0$, and $z \in \mathbb{C}$ satisfying $z^2 = p x$,
$$g_{j,p}(x) = p^{-j} z^j I_j(2 z).$$ -/
theorem eigenSzasz_eq_complex_besselI (j : ℤ) {p x : ℝ} (hp : p ≠ 0) (hx : 0 ≤ j ∨ x ≠ 0)
    {z : ℂ} (hz : z ^ 2 = ((p * x : ℝ) : ℂ)) :
    (eigenSzasz j p x : ℂ) = (p : ℂ) ^ (-j) * z ^ j * Complex.besselI j (2 * z) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hpx_k (k : ℕ) : ((p * x : ℝ) : ℂ) ^ k = (p : ℂ) ^ k * (x : ℂ) ^ k := by
    push_cast; exact mul_pow _ _ _
  have hreal_hasSum : HasSum (fun k : ℕ ↦
      ((p ^ ((max 0 (-j)).toNat + k) * x ^ ((max 0 j).toNat + k) /
        ((((max 0 (-j)).toNat + k).factorial : ℝ) *
          (((max 0 j).toNat + k).factorial : ℝ)) : ℝ) : ℂ))
      (eigenSzasz j p x : ℂ) :=
    (hasSum_eigenSzasz j p x).map Complex.ofRealHom Complex.continuous_ofReal
  by_cases hj : 0 ≤ j
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hb' : HasSum (fun k : ℕ ↦ (p : ℂ) ^ (-(n : ℤ)) * z ^ (n : ℤ) *
          (((2 * z) / 2) ^ (2 * k + n) / ((k.factorial : ℂ) * ((k + n).factorial : ℂ))))
        ((p : ℂ) ^ (-(n : ℤ)) * z ^ (n : ℤ) * Complex.besselI (n : ℤ) (2 * z)) := by
      simpa only [Int.cast_natCast] using
        (Complex.hasSum_besselI_natCast n (2 * z)).mul_left ((p : ℂ) ^ (-(n : ℤ)) * z ^ (n : ℤ))
    refine hreal_hasSum.unique (hb'.congr_fun fun k ↦ ?_)
    rw [show (max 0 (-(n : ℤ))).toNat = 0 by omega, show (max 0 (n : ℤ)).toNat = n by omega,
      zero_add]; push_cast
    rw [mul_div_cancel_left₀ z two_ne_zero, pow_add z (2 * k) n, pow_mul z 2 k, hz,
      zpow_natCast, zpow_neg, zpow_natCast, hpx_k, pow_add (x : ℂ) n k, add_comm n k]
    have hz2n : z ^ n * z ^ n = (p : ℂ) ^ n * (x : ℂ) ^ n := by
      calc z ^ n * z ^ n = (z ^ 2) ^ n := by rw [← pow_add, ← two_mul, pow_mul]
        _ = _ := by rw [hz]; push_cast; exact mul_pow _ _ _
    rw [show (p : ℂ) ^ k * ((x : ℂ) ^ n * (x : ℂ) ^ k) =
        ((p : ℂ) ^ n)⁻¹ * (z ^ n * z ^ n) * ((p : ℂ) ^ k * (x : ℂ) ^ k) by
      rw [hz2n, inv_mul_cancel_left₀ (pow_ne_zero n hpC)]; ring]
    ring
  · have hz0 : z ≠ 0 := fun hzeq ↦ mul_ne_zero hp (hx.resolve_left hj)
      (Complex.ofReal_eq_zero.mp (by rwa [hzeq, zero_pow two_ne_zero, eq_comm] at hz))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩; subst hm
    have hsym : Complex.besselI (-(m : ℤ) : ℤ) (2 * z) = Complex.besselI (m : ℤ) (2 * z) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using Complex.besselI_neg_int (m : ℤ) (2 * z)
    have hb' : HasSum (fun k : ℕ ↦ (p : ℂ) ^ (m : ℤ) * z ^ (-(m : ℤ)) *
          (((2 * z) / 2) ^ (2 * k + m) / ((k.factorial : ℂ) * ((k + m).factorial : ℂ))))
        ((p : ℂ) ^ (-(-(m : ℤ))) * z ^ (-(m : ℤ)) *
          Complex.besselI ((-(m : ℤ) : ℤ) : ℂ) (2 * z)) := by
      rw [hsym, neg_neg]; simpa only [Int.cast_natCast] using
        (Complex.hasSum_besselI_natCast m (2 * z)).mul_left ((p : ℂ) ^ (m : ℤ) * z ^ (-(m : ℤ)))
    refine hreal_hasSum.unique (hb'.congr_fun fun k ↦ ?_)
    rw [show (max 0 (-(-(m : ℤ)))).toNat = m by omega,
      show (max 0 (-(m : ℤ))).toNat = 0 by omega, zero_add]; push_cast
    rw [mul_div_cancel_left₀ z two_ne_zero, pow_add z (2 * k) m, pow_mul z 2 k, hz,
      zpow_neg, zpow_natCast, zpow_natCast, hpx_k, pow_add (p : ℂ) m k, add_comm m k]
    field_simp [pow_ne_zero m hz0]

/-- Sharp real modified Bessel representation (repair of Remark L700–706): for $j \in \mathbb{Z}$,
$p > 0$, and $x > 0$,
$$g_{j,p}(x) = \left(\frac{x}{p}\right)^{j/2} I_j(2\sqrt{px}).$$ -/
theorem eigenSzasz_eq_besselI_pos (j : ℤ) {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    eigenSzasz j p x = (x / p) ^ ((j : ℝ) / 2) * Real.besselI j (2 * Real.sqrt (p * x)) := by
  let z : ℂ := ((Real.sqrt (p * x) : ℝ) : ℂ)
  have hz : z ^ 2 = ((p * x : ℝ) : ℂ) := by
    dsimp [z]; rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hp.le hx.le)]
  have hc := eigenSzasz_eq_complex_besselI j hp.ne' (Or.inr hx.ne') hz
  have hcast : ((eigenSzasz j p x : ℝ) : ℂ) =
      ((p ^ (-j) * (Real.sqrt (p * x)) ^ j *
        Real.besselI j (2 * Real.sqrt (p * x)) : ℝ) : ℂ) := by
    rw [hc]; dsimp [z]; push_cast
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Real.ofReal_besselI_intCast]
  rw [Complex.ofReal_injective hcast]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast ((p * x) ^ ((1 : ℝ) / 2)) j,
    ← Real.rpow_mul (mul_nonneg hp.le hx.le), show (1 : ℝ) / 2 * (j : ℝ) = (j : ℝ) / 2 by ring,
    ← Real.rpow_intCast p (-j), Real.mul_rpow hp.le hx.le, Real.div_rpow hx.le hp.le,
    Int.cast_neg, ← mul_assoc, ← Real.rpow_add hp,
    show -(j : ℝ) + (j : ℝ) / 2 = -((j : ℝ) / 2) by ring, Real.rpow_neg hp.le,
    mul_comm, ← div_eq_mul_inv]

/-- **Case-1 counterexample to Remark (Section 4, L700–706)**: the stated identity
$g_{j,p}(x) = (px)^{j/2} I_j(2\sqrt{px})$ fails at $j = 1$, $p = 2$, $x = 1$ (it differs from
the true value $(x/p)^{j/2} I_j(2\sqrt{px})$ by a factor of $p^j = 2$). -/
theorem remark_besselI_counterexample :
    (2 * 1 : ℝ) ^ ((1 : ℝ) / 2) * Real.besselI (1 : ℤ) (2 * Real.sqrt (2 * 1)) ≠
      eigenSzasz 1 2 1 := by
  rw [eigenSzasz_eq_besselI_pos 1 (by norm_num) (by norm_num)]
  intro heq
  have hpow : (2 * 1 : ℝ) ^ ((1 : ℝ) / 2) = (1 / 2 : ℝ) ^ (((1 : ℤ) : ℝ) / 2) :=
    mul_right_cancel₀ (Real.besselI_pos (by norm_num) (by positivity)).ne' heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hpow
  simp only [Int.cast_one] at hsq
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

end BesselRepresentation

end Papers.arxiv_2407_21722

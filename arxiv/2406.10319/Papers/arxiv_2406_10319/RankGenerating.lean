module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Rank-Generating Polynomial and Chernoff Tail Bounds

Formalizes the rank-generating polynomial over off-diagonal pairs in `Fin ℓ × Fin ℓ`, its
coefficient expansion and nonnegativity, polynomial Chernoff bounds for lower and upper total-rank
tails, and elementary range bounds for total ranks of stable matchings (`arXiv:2406.10319`,
Section 1.1 and Eqs. `(!-)` / `(!!)`):

1. `rankGenPoly`, `eval_rankGenPoly`, `coeff_rankGenPoly_eq_sum_powersetCard`,
   `coeff_rankGenPoly_nonneg`, `natDegree_rankGenPoly_le`.
2. `sum_coeff_rankGenPoly_le_of_le_one`, `sum_coeff_rankGenPoly_ge_le_of_one_le`,
   `sum_coeff_rankGenPoly_Icc_sq_eq_eval_one`, `totalRankLeft_mem_Icc_of_isStable`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Polynomial
open scoped BigOperators

/-- Rank-generating polynomial over off-diagonal in-block pairs `(i, j)` with `i ≠ j` in
`Fin ℓ`, whose `(k - ℓ)`-th coefficient gives the conditional stability probability with left
total rank `k`. -/
noncomputable def rankGenPoly (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) : Polynomial ℝ :=
  ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i,
    (Polynomial.C (1 - p * x i) + Polynomial.C (p * x i * (1 - y j)) * Polynomial.X)

theorem rankGenPoly_def (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    rankGenPoly ℓ p x y =
      ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (1 - p * x i) + Polynomial.C (p * x i * (1 - y j)) * Polynomial.X) := by
  rfl

@[simp, grind =]
theorem rankGenPoly_apply (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    rankGenPoly ℓ p x y =
      ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (1 - p * x i) + Polynomial.C (p * x i * (1 - y j)) * Polynomial.X) := by
  rfl

private theorem coeff_prod_C_add_C_mul_X {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (r : ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff r =
      ∑ t ∈ s.powersetCard r, (∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i) := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    rw [Finset.prod_empty]
    rcases r with _ | r
    · simp
    · rw [Polynomial.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hsub := (Finset.mem_powersetCard.mp ht).1
      have hcard := (Finset.mem_powersetCard.mp ht).2
      rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
      omega
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases r with _ | r
    · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, add_zero, ih 0]
      simp [Finset.powersetCard_zero, Finset.prod_insert hi]
    · rw [Finset.powersetCard_succ_insert hi, Finset.sum_union, Finset.sum_image]
      · have hmul : ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) *
            ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff (r + 1) =
            a i * (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff
              (r + 1) +
            b i * (∏ j ∈ s, (Polynomial.C (a j) +
              Polynomial.C (b j) * Polynomial.X)).coeff r := by
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [hmul, ih (r + 1), ih r, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hit : i ∉ t := fun hmem ↦ hi ((Finset.mem_powersetCard.mp ht).1 hmem)
          rw [Finset.insert_sdiff_of_notMem _ hit,
            Finset.prod_insert (fun hm ↦ hi (Finset.mem_sdiff.mp hm).1)]
          ring
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hit : i ∉ t := fun hmem ↦ hi ((Finset.mem_powersetCard.mp ht).1 hmem)
          have hsd : insert i s \ insert i t = s \ t := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
          rw [Finset.prod_insert hit, hsd]; ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : i ∉ t₁ := fun hm ↦ hi ((Finset.mem_powersetCard.mp ht₁).1 hm)
        have h2 : i ∉ t₂ := fun hm ↦ hi ((Finset.mem_powersetCard.mp ht₂).1 hm)
        exact (Finset.erase_insert h1).symm.trans
          ((congrArg (Finset.erase · i) heq).trans (Finset.erase_insert h2))
      · rw [Finset.disjoint_left]; rintro t ht₁ ht₂
        obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht₂
        exact hi ((Finset.mem_powersetCard.mp ht₁).1 (Finset.mem_insert_self i t'))

/-- Evaluating `rankGenPoly ℓ p x y` at `ξ : ℝ` yields the product
`∏ i, ∏ j ≠ i, (1 - p * x i * (1 - ξ + ξ * y j))`. -/
theorem eval_rankGenPoly (ℓ : ℕ) (p ξ : ℝ) (x y : Fin ℓ → ℝ) :
    Polynomial.eval ξ (rankGenPoly ℓ p x y) =
      ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * (1 - ξ + ξ * y j)) := by
  rw [rankGenPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Expansion of the `r`-th coefficient of `rankGenPoly ℓ p x y` as a sum over `r`-subsets of
off-diagonal pairs `{ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}`. -/
theorem coeff_rankGenPoly_eq_sum_powersetCard (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) (r : ℕ) :
    (rankGenPoly ℓ p x y).coeff r =
      ∑ S ∈ (Finset.univ : Finset {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}).powersetCard r,
        (∏ e ∈ S, p * x e.1.1 * (1 - y e.1.2)) *
          (∏ e ∈ Finset.univ \ S, (1 - p * x e.1.1)) := by
  have hprod : rankGenPoly ℓ p x y =
      ∏ e ∈ (Finset.univ : Finset {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}),
        (Polynomial.C (1 - p * x e.1.1) +
          Polynomial.C (p * x e.1.1 * (1 - y e.1.2)) * Polynomial.X) := by
    rw [rankGenPoly_def]
    trans (∏ q ∈ Finset.univ.sigma (fun i : Fin ℓ ↦ Finset.univ.erase i),
      (Polynomial.C (1 - p * x q.1) +
        Polynomial.C (p * x q.1 * (1 - y q.2)) * Polynomial.X))
    · rw [Finset.prod_sigma]
    · symm
      refine Finset.prod_bij
        (fun (e : {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}) _ ↦ (⟨e.1.1, e.1.2⟩ : Σ _ : Fin ℓ, Fin ℓ))
        (fun e _ ↦ Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨e.2.symm, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)))
        (fun q hq ↦ ⟨⟨(q.1, q.2), (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1.symm⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
  rw [hprod, coeff_prod_C_add_C_mul_X]

/-- Every coefficient of `rankGenPoly ℓ p x y` is nonnegative when `p ∈ [0, 1]` and
`x_i, y_j ∈ [0, 1]`. -/
theorem coeff_rankGenPoly_nonneg {ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {x y : Fin ℓ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) : 0 ≤ (rankGenPoly ℓ p x y).coeff m := by
  rw [coeff_rankGenPoly_eq_sum_powersetCard]
  refine Finset.sum_nonneg fun S _ ↦ mul_nonneg
    (Finset.prod_nonneg fun e _ ↦ mul_nonneg (mul_nonneg hp.1 (hx e.1.1).1)
      (sub_nonneg.mpr (hy e.1.2).2))
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr ?_)
  nlinarith [hp.1, hp.2, (hx e.1.1).1, (hx e.1.1).2]

/-- The degree of `rankGenPoly ℓ p x y` is at most `ℓ * (ℓ - 1)`. -/
theorem natDegree_rankGenPoly_le (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    (rankGenPoly ℓ p x y).natDegree ≤ ℓ * (ℓ - 1) := by
  rw [rankGenPoly_def]
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i : Fin ℓ ↦ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ))
    fun i _ ↦ ?_).trans (by simp)
  refine (Polynomial.natDegree_prod_le (Finset.univ.erase i) _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans
    (Nat.zero_le 1)) ((Polynomial.natDegree_mul_le (p := Polynomial.C (p * x i * (1 - y j)))
      (q := Polynomial.X)).trans (add_le_add (Polynomial.natDegree_C _).le
        Polynomial.natDegree_X_le)))

private theorem prod_eval_rankGenPoly_le_exp {ℓ : ℕ} {p ξ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hξ : 0 ≤ ξ) {x y : Fin ℓ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    Polynomial.eval ξ (rankGenPoly ℓ p x y) ≤
      Real.exp (-∑ j : Fin ℓ, p * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j)) := by
  rw [eval_rankGenPoly]
  have hfactor : ∀ i : Fin ℓ, ∀ j ∈ Finset.univ.erase i,
      0 ≤ 1 - p * x i * (1 - ξ + ξ * y j) ∧
      1 - p * x i * (1 - ξ + ξ * y j) ≤ Real.exp (-(p * x i * (1 - ξ + ξ * y j))) := by
    intro i j _
    have hpx : p * x i ≤ 1 := by nlinarith [hp.1, hp.2, (hx i).1, (hx i).2]
    have hpx_nn : 0 ≤ p * x i := mul_nonneg hp.1 (hx i).1
    have h1y : 0 ≤ 1 - y j := sub_nonneg.mpr (hy j).2
    refine ⟨?_, ?_⟩
    · rw [show 1 - p * x i * (1 - ξ + ξ * y j) = (1 - p * x i) + p * x i * ξ * (1 - y j) by ring]
      exact add_nonneg (sub_nonneg.mpr hpx) (mul_nonneg (mul_nonneg hpx_nn hξ) h1y)
    · linarith [Real.add_one_le_exp (-(p * x i * (1 - ξ + ξ * y j)))]
  calc
    ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * (1 - ξ + ξ * y j))
      ≤ ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, Real.exp (-(p * x i * (1 - ξ + ξ * y j))) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j hj ↦ (hfactor i j hj).1)
          fun i _ ↦ Finset.prod_le_prod₀ (fun j hj ↦ (hfactor i j hj).1)
            fun j hj ↦ (hfactor i j hj).2
    _ = Real.exp (-∑ i : Fin ℓ, ∑ j ∈ Finset.univ.erase i, p * x i * (1 - ξ + ξ * y j)) := by
        simp_rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ = Real.exp (-∑ j : Fin ℓ, p * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j)) := by
        congr 2
        have h1 : ∀ i : Fin ℓ, ∑ j ∈ Finset.univ.erase i, p * x i * (1 - ξ + ξ * y j) =
            ∑ j : Fin ℓ, if j ≠ i then p * x i * (1 - ξ + ξ * y j) else 0 := fun i ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : ∑ i : Fin ℓ, (if j ≠ i then p * x i * (1 - ξ + ξ * y j) else 0) =
            ∑ i ∈ Finset.univ.erase j, (p * (1 - ξ + ξ * y j)) * x i := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext i; simp [ne_comm]) fun _ _ ↦ by ring
        rw [h2, ← Finset.mul_sum,
          ← Finset.sum_erase_add Finset.univ (fun i ↦ x i) (Finset.mem_univ j)]
        ring

private theorem sum_coeff_rankGenPoly_le_zpow_exp {ℓ k : ℕ} {p ξ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hξ0 : 0 < ξ) {x y : Fin ℓ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 1 ≤ ξ ^ ((ℓ : ℤ) - (k : ℤ)) * ξ ^ r) :
    ∑ r ∈ S, (rankGenPoly ℓ p x y).coeff r ≤
      ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-∑ j : Fin ℓ, p * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j)) := by
  set P := rankGenPoly ℓ p x y
  set N := max (S.sup id) P.natDegree
  have hsub : S ⊆ Finset.range (N + 1) := fun r hr ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hr).trans (le_max_left _ _)))
  have hsum : ∑ r ∈ S, P.coeff r ≤
      ξ ^ ((ℓ : ℤ) - (k : ℤ)) * ∑ r ∈ Finset.range (N + 1), P.coeff r * ξ ^ r := by
    rw [Finset.mul_sum]
    calc
      ∑ r ∈ S, P.coeff r
        ≤ ∑ r ∈ S, ξ ^ ((ℓ : ℤ) - (k : ℤ)) * (P.coeff r * ξ ^ r) :=
          Finset.sum_le_sum fun r hr ↦ by
            have := mul_le_mul_of_nonneg_left (hS r hr) (coeff_rankGenPoly_nonneg hp hx hy r)
            linarith
      _ ≤ ∑ r ∈ Finset.range (N + 1), ξ ^ ((ℓ : ℤ) - (k : ℤ)) * (P.coeff r * ξ ^ r) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦
            mul_nonneg (zpow_nonneg hξ0.le _)
              (mul_nonneg (coeff_rankGenPoly_nonneg hp hx hy r) (pow_nonneg hξ0.le _))
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _))] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (prod_eval_rankGenPoly_le_exp hp hξ0.le hx hy) (zpow_nonneg hξ0.le _))

/-- Lower-tail polynomial Chernoff bound (`\eqref{!-}`): for `0 < ξ ≤ 1`,
`∑_{m=ℓ}^k coeff_{m-ℓ}(rankGenPoly) ≤ ξ^{ℓ-k} * exp(-∑_j p (s - x_j) (1 - ξ + ξ y_j))`. -/
theorem sum_coeff_rankGenPoly_le_of_le_one {ℓ : ℕ} {p ξ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) {x y : Fin ℓ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : ℓ ≤ k) :
    ∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ p x y).coeff (m - ℓ) ≤
      ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-∑ j : Fin ℓ, p * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j)) := by
  have hre : ∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ p x y).coeff (m - ℓ) =
      ∑ r ∈ Finset.range (k - ℓ + 1), (rankGenPoly ℓ p x y).coeff r :=
    Finset.sum_bij (fun m _ ↦ m - ℓ)
      (fun m hm ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega))
      (fun m₁ h₁ m₂ h₂ h ↦ by
        have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega)
      (fun r hr ↦ ⟨r + ℓ, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel r ℓ⟩)
      (fun _ _ ↦ rfl)
  rw [hre]
  refine sum_coeff_rankGenPoly_le_zpow_exp hp hξ0 hx hy _ fun r hr ↦ ?_
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← zpow_natCast ξ r, ← zpow_add₀ hξ0.ne', add_comm]
  exact one_le_zpow_of_nonpos₀ hξ0 hξ1 (by omega)

/-- Upper-tail polynomial Chernoff bound (`\eqref{!!}`): for `ξ ≥ 1`,
`∑_{m=k}^{ℓ^2} coeff_{m-ℓ}(rankGenPoly) ≤ ξ^{ℓ-k} * exp(-∑_j p (s - x_j) (1 - ξ + ξ y_j))`. -/
theorem sum_coeff_rankGenPoly_ge_le_of_one_le {ℓ : ℕ} {p ξ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hξ1 : 1 ≤ ξ) {x y : Fin ℓ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : ℓ ≤ k) :
    ∑ m ∈ Finset.Icc k (ℓ ^ 2), (rankGenPoly ℓ p x y).coeff (m - ℓ) ≤
      ξ ^ ((ℓ : ℤ) - (k : ℤ)) *
        Real.exp (-∑ j : Fin ℓ, p * ((∑ i : Fin ℓ, x i) - x j) * (1 - ξ + ξ * y j)) := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ1
  by_cases hkl : k ≤ ℓ ^ 2
  · have hre : ∑ m ∈ Finset.Icc k (ℓ ^ 2), (rankGenPoly ℓ p x y).coeff (m - ℓ) =
        ∑ r ∈ Finset.Icc (k - ℓ) (ℓ ^ 2 - ℓ), (rankGenPoly ℓ p x y).coeff r :=
      Finset.sum_bij (fun m _ ↦ m - ℓ)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.sub_le_sub_right (Finset.mem_Icc.mp hm).1 ℓ,
          Nat.sub_le_sub_right (Finset.mem_Icc.mp hm).2 ℓ⟩)
        (fun m₁ h₁ m₂ h₂ h ↦ by
          have := hk.trans (Finset.mem_Icc.mp h₁).1
          have := hk.trans (Finset.mem_Icc.mp h₂).1; omega)
        (fun r hr ↦ ⟨r + ℓ, Finset.mem_Icc.mpr ⟨by
          have := (Finset.mem_Icc.mp hr).1; omega, by
          have := (Finset.mem_Icc.mp hr).2; omega⟩, Nat.add_sub_cancel r ℓ⟩)
        (fun _ _ ↦ rfl)
    rw [hre]
    refine sum_coeff_rankGenPoly_le_zpow_exp hp hξ0 hx hy _ fun r hr ↦ ?_
    have := (Finset.mem_Icc.mp hr).1
    rw [← zpow_natCast ξ r, ← zpow_add₀ hξ0.ne', add_comm]
    exact one_le_zpow₀ hξ1 (by omega)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (zpow_nonneg hξ0.le _) (Real.exp_pos _).le

/-- The sum of all coefficients of `rankGenPoly ℓ p x y` over `Icc ℓ (ℓ ^ 2)` equals the
evaluation of `rankGenPoly` at `ξ = 1`. -/
theorem sum_coeff_rankGenPoly_Icc_sq_eq_eval_one (ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    ∑ k ∈ Finset.Icc ℓ (ℓ ^ 2), (rankGenPoly ℓ p x y).coeff (k - ℓ) =
      ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j) := by
  have hbij : ∑ k ∈ Finset.Icc ℓ (ℓ ^ 2), (rankGenPoly ℓ p x y).coeff (k - ℓ) =
      ∑ r ∈ Finset.range (ℓ ^ 2 - ℓ + 1), (rankGenPoly ℓ p x y).coeff r := by
    have hle : ℓ ≤ ℓ ^ 2 := by
      rcases eq_or_ne ℓ 0 with rfl | hpos
      · simp
      · nlinarith [Nat.pos_iff_ne_zero.mpr hpos]
    refine Finset.sum_bij (fun k _ ↦ k - ℓ)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
      (fun r hr ↦ ⟨r + ℓ, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel r ℓ⟩)
      (fun _ _ ↦ rfl)
  have hdeg : (rankGenPoly ℓ p x y).natDegree < ℓ ^ 2 - ℓ + 1 := by
    have hd := natDegree_rankGenPoly_le ℓ p x y
    have hsub : ℓ * (ℓ - 1) = ℓ ^ 2 - ℓ := by
      rcases eq_or_ne ℓ 0 with rfl | hpos
      · simp
      · have h1 : 1 ≤ ℓ := Nat.pos_iff_ne_zero.mpr hpos
        have h2 : ℓ ≤ ℓ ^ 2 := by nlinarith
        zify [h1, h2]; ring
    omega
  have heval1 := eval_rankGenPoly ℓ p 1 x y
  simp only [sub_self, zero_add, one_mul] at heval1
  rw [hbij, ← heval1, Polynomial.eval_eq_sum_range' hdeg]
  simp

/-- The left total rank of any stable partial matching `M` lies in `[M.card, M.card ^ 2]`. -/
theorem totalRankLeft_mem_Icc_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    StableMatching.totalRankLeft (rowPref X) (admRel A) M ∈ Finset.Icc M.card (M.card ^ 2) := by
  classical
  rw [Finset.mem_Icc]
  have hmatch := ((StableMatching.isStable_iff _ _ _ _).mp hM).1
  rw [StableMatching.totalRankLeft_eq_matchedRight hM]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rcases eq_or_ne M.card 0 with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have hle : ∀ e ∈ M,
        (Finset.filter (fun v ↦ admRel A e.1 v ∧
          @LT.lt (Fin n) (rowPref X e.1).toLT v e.2)
          (StableMatching.matchedRight M)).card ≤ M.card - 1 := by
      intro e he
      have hmem_mr : e.2 ∈ StableMatching.matchedRight M :=
        (StableMatching.mem_matchedRight_iff M e.2).mpr ⟨e.1, he⟩
      have hsub : Finset.filter (fun v ↦ admRel A e.1 v ∧
          @LT.lt (Fin n) (rowPref X e.1).toLT v e.2)
          (StableMatching.matchedRight M) ⊆ (StableMatching.matchedRight M).erase e.2 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hne : v ≠ e.2 := fun hve ↦ @lt_irrefl _ (rowPref X e.1).toPreorder e.2 (hve ▸ hv.2.2)
        exact Finset.mem_erase.mpr ⟨hne, hv.1⟩
      exact (Finset.card_le_card hsub).trans_eq
        ((Finset.card_erase_of_mem hmem_mr).trans
          (congrArg (· - 1) (StableMatching.matchedRight_card hmatch)))
    refine (Nat.add_le_add_left (Finset.sum_le_sum (g := fun _ ↦ M.card - 1)
      fun e he ↦ ?_) M.card).trans_eq ?_
    · convert hle e he
    · rw [Finset.sum_const, smul_eq_mul]
      have hge1 : 1 ≤ M.card := Nat.pos_iff_ne_zero.mpr hpos
      zify [hge1]; ring

end Papers.arxiv_2406_10319

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.Cvrp
public import Papers.arxiv_2412_15665.Qubo
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch-Price-and-Cut Formulation, LP Duality, Pricing, and Capacity Cuts

This module formalizes the Branch-Price-and-Cut mathematical foundations from Sections 2, 3, and 5
of Friedrich Wagner and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle
Routing* (`arXiv:2412.15665`, `main.tex:341-409, 454-586, 965`).

## Main definitions

* `IsMipFeasible` and `IsLpFeasible`: generic mixed-integer linear program (`eq:mip_generic`) and
  its LP relaxation (`eq:lp_generic`).
* `routeCoverCoeff`: incidence coefficient `α_{ir} ∈ {0, 1}` (`main.tex:466`).
* `IsSetCoverIpFeasible`: set-cover integer program for CVRP (`eq:mip`).
* `IsMpFeasible`, `IsMpNonnegFeasible`, and `mpObjective`: master problem LP relaxation
  (`eq:mp_cvrp`).
* `IsDmpFeasible` and `dmpObjective`: dual master problem (`eq:cvrp_dmp`).
* `modifiedReducedCost`: reduced cost with rounded capacity cut dual variables (`eq:pricing_mod`).
* `integralityGap`: LP integrality gap `g_LP = (c* - c*_LP) / c*` (`main.tex:965`).

## Main results

* `mipFeasible_imp_lpFeasible`: the LP relaxation solution set is a superset of the MIP solution
  set (`main.tex:364`).
* `exists_sparse_nonneg_optimal`: every optimal nonnegative solution of a linear program
  `min {cᵀ x | Ax ≥ b, x ≥ 0}` can be replaced by an optimal solution with at most `m` nonzero
  entries (`main.tex:366-367`).
* `mp_dmp_weak_duality` and `mp_dmp_strong_duality`: weak and strong LP duality between the CVRP
  master problem (`eq:mp_cvrp`) and dual master problem (`eq:cvrp_dmp`), reusing
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` from `CslibFrontier`.
* `exists_basic_optimal_mp`: existence of an optimal MP solution `y* ∈ [0, 1]^R` with support size
  `|{r ∈ R | y*_r > 0}| ≤ n` (`main.tex:366, 753`).
* `rdmp_pricing_optimality`: column generation termination criterion (`eq:pricing`,
  `main.tex:508-516`).
* `fcc_valid` and `rcc_valid`: validity of fractional capacity cuts (`eq:fcc`) for the LP
  relaxation and rounded capacity cuts (`eq:rcc`) for integer CVRP solutions.
* `rcc_augmented_weak_duality` and `rcc_augmented_pricing_optimality`: weak duality and pricing
  optimality for the RCC-augmented master/dual master pair (`eq:pricing_mod`).
* `integralityGap_mem_Icc`: `g_LP ∈ [0, 1]` (`main.tex:965`).
-/

public section

namespace Papers.arxiv_2412_15665

/-! ### Generic MIP, LP relaxation, and basic optimal solution sparsity -/

/-- Feasibility for the generic MIP `Ax ≥ b`, `x ∈ ℤ^p × ℝ^q` (`eq:mip_generic`,
`main.tex:346-353`). -/
def IsMipFeasible {m p q : ℕ} (A : Matrix (Fin m) (Fin (p + q)) ℝ) (b : Fin m → ℝ)
    (x : Fin (p + q) → ℝ) : Prop :=
  (∀ i : Fin m, b i ≤ Matrix.mulVec A x i) ∧
    ∀ j : Fin p, ∃ k : ℤ, x (Fin.castAdd q j) = k

/-- Feasibility for the generic LP relaxation `Ax ≥ b`, `x ∈ ℝ^n` (`eq:lp_generic`,
`main.tex:357-363`). -/
def IsLpFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, b i ≤ Matrix.mulVec A x i

/-- Every feasible point of the MIP (`eq:mip_generic`) is feasible for its LP relaxation
(`eq:lp_generic`), so any LP lower bound is a valid MIP lower bound (`main.tex:364`). -/
theorem mipFeasible_imp_lpFeasible {m p q : ℕ} (A : Matrix (Fin m) (Fin (p + q)) ℝ)
    (b : Fin m → ℝ) {x : Fin (p + q) → ℝ} (hx : IsMipFeasible A b x) :
    IsLpFeasible A b x :=
  hx.1

theorem lp_lower_bound_le_mip {m p q : ℕ} (A : Matrix (Fin m) (Fin (p + q)) ℝ)
    (b : Fin m → ℝ) (c : Fin (p + q) → ℝ) {v : ℝ}
    (hlp : ∀ x, IsLpFeasible A b x → v ≤ dotProduct c x)
    {x : Fin (p + q) → ℝ} (hx : IsMipFeasible A b x) :
    v ≤ dotProduct c x :=
  hlp x (mipFeasible_imp_lpFeasible A b hx)

/-- Column-generation sparsity theorem (`main.tex:366-367`): if `x ≥ 0` minimizes `c ⬝ᵥ x` subject
to `A *ᵥ x ≥ b` and `x ≥ 0`, then there exists an optimal solution `x'` with the same constraint
activity `A *ᵥ x' = A *ᵥ x` and at most `m` nonzero entries. -/
theorem exists_sparse_nonneg_optimal {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (b : Fin m → ℝ) (c : Fin N → ℝ) {x : Fin N → ℝ}
    (hx_nonneg : ∀ j, 0 ≤ x j) (hx_feas : ∀ i, b i ≤ Matrix.mulVec A x i)
    (hx_opt : ∀ y : Fin N → ℝ, (∀ j, 0 ≤ y j) → (∀ i, b i ≤ Matrix.mulVec A y i) →
      dotProduct c x ≤ dotProduct c y) :
    ∃ x' : Fin N → ℝ, (∀ j, 0 ≤ x' j) ∧ Matrix.mulVec A x' = Matrix.mulVec A x ∧
      dotProduct c x' = dotProduct c x ∧
      (Finset.univ.filter fun j : Fin N ↦ x' j ≠ 0).card ≤ m := by
  classical
  suffices h : ∀ k : ℕ, ∀ x : Fin N → ℝ,
      (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card ≤ k →
      (∀ j, 0 ≤ x j) → (∀ i, b i ≤ Matrix.mulVec A x i) →
      (∀ y : Fin N → ℝ, (∀ j, 0 ≤ y j) → (∀ i, b i ≤ Matrix.mulVec A y i) →
        dotProduct c x ≤ dotProduct c y) →
      ∃ x' : Fin N → ℝ, (∀ j, 0 ≤ x' j) ∧ Matrix.mulVec A x' = Matrix.mulVec A x ∧
        dotProduct c x' = dotProduct c x ∧
        (Finset.univ.filter fun j : Fin N ↦ x' j ≠ 0).card ≤ m from
    h _ x le_rfl hx_nonneg hx_feas hx_opt
  intro k
  induction k with
  | zero =>
    intro x hcard hx0 _ _
    exact ⟨x, hx0, rfl, rfl, le_trans hcard (Nat.zero_le m)⟩
  | succ k ih =>
    intro x hcard hx0 hxfeas hxopt
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ x j ≠ 0
    by_cases hle : S.card ≤ m
    · exact ⟨x, hx0, rfl, rfl, hle⟩
    · have hgt : m < S.card := lt_of_not_ge hle
      let L : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun w i ↦ ∑ j : S, A i j.1 * w j
          map_add' := fun w₁ w₂ ↦ by
            ext i
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring }
      have hfin : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (S → ℝ) := by
        simpa [Module.finrank_pi, Fintype.card_coe] using hgt
      have hnotinj : ¬ Function.Injective L := fun hinj ↦
        not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
      have hker : ∃ w : S → ℝ, w ≠ 0 ∧ L w = 0 := by
        by_contra hno
        push Not at hno
        apply hnotinj
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        by_contra hne
        exact hno w hne hw
      obtain ⟨w, hw_ne, hLw⟩ := hker
      let v₀ : Fin N → ℝ := fun j ↦ if hj : j ∈ S then w ⟨j, hj⟩ else 0
      have hv₀_supp : ∀ j, j ∉ S → v₀ j = 0 := fun j hj ↦ by simp [v₀, hj]
      have hv₀_mul : Matrix.mulVec A v₀ = 0 := by
        ext i
        have hi := congr_fun hLw i
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
        change ∑ j : Fin N, A i j * v₀ j = 0
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_coe_sort S (fun j ↦ A i j * v₀ j)]
          simpa [v₀] using hi
        · intro j _ hj
          simp [v₀, hj]
      have hv₀_ne : ∃ j₀ : Fin N, v₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw_ne
        ext ⟨j, hj⟩
        have := hall j
        simpa [v₀, hj] using this
      obtain ⟨j₀, hj₀⟩ := hv₀_ne
      let v : Fin N → ℝ := if v₀ j₀ < 0 then v₀ else -v₀
      have hv_supp : ∀ j, j ∉ S → v j = 0 := by
        intro j hj
        by_cases hneg : v₀ j₀ < 0
        · simp [v, hneg, hv₀_supp j hj]
        · simp [v, hneg, hv₀_supp j hj]
      have hv_mul : Matrix.mulVec A v = 0 := by
        by_cases hneg : v₀ j₀ < 0
        · simp [v, hneg, hv₀_mul]
        · simp [v, hneg, Matrix.mulVec_neg, hv₀_mul]
      have hv_neg_ex : ∃ j₁ ∈ S, v j₁ < 0 := by
        have hj₀S : j₀ ∈ S := by
          by_contra hnot
          exact hj₀ (hv₀_supp j₀ hnot)
        refine ⟨j₀, hj₀S, ?_⟩
        by_cases hneg : v₀ j₀ < 0
        · simp [v, hneg]
        · have hpos : 0 < v₀ j₀ := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hj₀)
          simp [v, hneg, hpos]
      have hv_cost_zero : dotProduct c v = 0 := by
        have hSpos : ∀ j ∈ S, 0 < x j := fun j hj ↦
          lt_of_le_of_ne (hx0 j) (Ne.symm (Finset.mem_filter.mp hj).2)
        let M : ℝ := 1 + ∑ j ∈ S, |v j|
        have hMpos : 0 < M := by
          have : 0 ≤ ∑ j ∈ S, |v j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          linarith
        have hSnonempty : S.Nonempty := by
          rcases hv_neg_ex with ⟨j₁, hj₁, _⟩
          exact ⟨j₁, hj₁⟩
        let xmin : ℝ := (S.image x).min' (hSnonempty.image x)
        have hxmin_pos : 0 < xmin := by
          rcases Finset.mem_image.mp (Finset.min'_mem (S.image x) (hSnonempty.image x)) with
            ⟨j, hj, hxj⟩
          dsimp only [xmin]
          rw [← hxj]
          exact hSpos j hj
        let ε : ℝ := xmin / M
        have hε_pos : 0 < ε := div_pos hxmin_pos hMpos
        have hsmall : ∀ j ∈ S, ε * |v j| ≤ x j := by
          intro j hj
          have hvle : |v j| ≤ M := by
            have hle_sum : |v j| ≤ ∑ u ∈ S, |v u| :=
              Finset.single_le_sum (fun u _ ↦ abs_nonneg (v u)) hj
            linarith
          have hxle : xmin ≤ x j := Finset.min'_le _ _ (Finset.mem_image_of_mem x hj)
          have h1 : ε * |v j| ≤ ε * M := mul_le_mul_of_nonneg_left hvle (le_of_lt hε_pos)
          have h2 : ε * M = xmin := div_mul_cancel₀ xmin (ne_of_gt hMpos)
          linarith
        have hge : 0 ≤ dotProduct c v := by
          let y : Fin N → ℝ := fun j ↦ x j + ε * v j
          have hy0 : ∀ j, 0 ≤ y j := by
            intro j
            by_cases hj : j ∈ S
            · have h1 := hsmall j hj
              have h2 : -|v j| ≤ v j := neg_abs_le (v j)
              have h3 : -(ε * |v j|) ≤ ε * v j := by nlinarith
              change 0 ≤ x j + ε * v j
              linarith
            · change 0 ≤ x j + ε * v j
              rw [hv_supp j hj, mul_zero, add_zero]
              exact hx0 j
          have hyfeas : ∀ i, b i ≤ Matrix.mulVec A y i := by
            intro i
            have hyA : Matrix.mulVec A y = Matrix.mulVec A x := by
              have hydef : y = x + ε • v := by ext j; simp [y]
              rw [hydef, Matrix.mulVec_add, Matrix.mulVec_smul, hv_mul, smul_zero, add_zero]
            rw [hyA]
            exact hxfeas i
          have hopt := hxopt y hy0 hyfeas
          have hdot : dotProduct c y = dotProduct c x + ε * dotProduct c v := by
            have hydef : y = x + ε • v := by ext j; simp [y]
            rw [hydef, dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [hdot] at hopt
          nlinarith
        have hle' : dotProduct c v ≤ 0 := by
          let y : Fin N → ℝ := fun j ↦ x j - ε * v j
          have hy0 : ∀ j, 0 ≤ y j := by
            intro j
            by_cases hj : j ∈ S
            · have h1 := hsmall j hj
              have h2 : v j ≤ |v j| := le_abs_self (v j)
              have h3 : ε * v j ≤ ε * |v j| := by nlinarith
              change 0 ≤ x j - ε * v j
              linarith
            · change 0 ≤ x j - ε * v j
              rw [hv_supp j hj, mul_zero, sub_zero]
              exact hx0 j
          have hyfeas : ∀ i, b i ≤ Matrix.mulVec A y i := by
            intro i
            have hyA : Matrix.mulVec A y = Matrix.mulVec A x := by
              have hydef : y = x + (-ε) • v := by ext j; simp [y, sub_eq_add_neg]
              rw [hydef, Matrix.mulVec_add, Matrix.mulVec_smul, hv_mul, smul_zero, add_zero]
            rw [hyA]
            exact hxfeas i
          have hopt := hxopt y hy0 hyfeas
          have hdot : dotProduct c y = dotProduct c x - ε * dotProduct c v := by
            have hydef : y = x + (-ε) • v := by ext j; simp [y, sub_eq_add_neg]
            rw [hydef, dotProduct_add, dotProduct_smul, smul_eq_mul]
            ring
          rw [hdot] at hopt
          nlinarith
        linarith
      let Nneg : Finset (Fin N) := S.filter fun j ↦ v j < 0
      have hNneg : Nneg.Nonempty := by
        rcases hv_neg_ex with ⟨j₁, hj₁S, hj₁neg⟩
        exact ⟨j₁, Finset.mem_filter.mpr ⟨hj₁S, hj₁neg⟩⟩
      let ratio : Fin N → ℝ := fun j ↦ x j / (-v j)
      let t : ℝ := (Nneg.image ratio).min' (hNneg.image ratio)
      have ht_mem := Finset.min'_mem (Nneg.image ratio) (hNneg.image ratio)
      rcases Finset.mem_image.mp ht_mem with ⟨jstar, hjstar_mem, hjstar_eq⟩
      have hjstarS : jstar ∈ S := (Finset.mem_filter.mp hjstar_mem).1
      have hjstar_neg : v jstar < 0 := (Finset.mem_filter.mp hjstar_mem).2
      have ht_pos : 0 < t := by
        dsimp only [t]
        rw [← hjstar_eq]
        have hxpos : 0 < x jstar :=
          lt_of_le_of_ne (hx0 jstar) (Ne.symm (Finset.mem_filter.mp hjstarS).2)
        exact div_pos hxpos (neg_pos.mpr hjstar_neg)
      let x₁ : Fin N → ℝ := fun j ↦ x j + t * v j
      have hx₁_nonneg : ∀ j, 0 ≤ x₁ j := by
        intro j
        by_cases hjS : j ∈ S
        · by_cases hvn : v j < 0
          · have hjN : j ∈ Nneg := Finset.mem_filter.mpr ⟨hjS, hvn⟩
            have htle : t ≤ x j / (-v j) :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem ratio hjN)
            have hnv : 0 < -v j := neg_pos.mpr hvn
            have hmul : t * (-v j) ≤ x j := (le_div_iff₀ hnv).mp htle
            change 0 ≤ x j + t * v j
            linarith
          · have hvnn : 0 ≤ v j := not_lt.mp hvn
            change 0 ≤ x j + t * v j
            nlinarith [hx0 j]
        · change 0 ≤ x j + t * v j
          rw [hv_supp j hjS, mul_zero, add_zero]
          exact hx0 j
      have hx₁_A : Matrix.mulVec A x₁ = Matrix.mulVec A x := by
        have hx₁_def : x₁ = x + t • v := by ext j; simp [x₁]
        rw [hx₁_def, Matrix.mulVec_add, Matrix.mulVec_smul, hv_mul, smul_zero, add_zero]
      have hx₁_cost : dotProduct c x₁ = dotProduct c x := by
        have hx₁_def : x₁ = x + t • v := by ext j; simp [x₁]
        rw [hx₁_def, dotProduct_add, dotProduct_smul, smul_eq_mul, hv_cost_zero, mul_zero,
          add_zero]
      have hx₁_jstar : x₁ jstar = 0 := by
        change x jstar + t * v jstar = 0
        dsimp only [t]
        rw [← hjstar_eq]
        dsimp only [ratio]
        have hne : -v jstar ≠ 0 := ne_of_gt (neg_pos.mpr hjstar_neg)
        have hmul : (x jstar / (-v jstar)) * (-v jstar) = x jstar := div_mul_cancel₀ _ hne
        linarith
      have hsupp_sub : (Finset.univ.filter fun j : Fin N ↦ x₁ j ≠ 0) ⊆ S.erase jstar := by
        intro j hj
        have hjne : x₁ j ≠ 0 := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_erase]
        refine ⟨fun heq ↦ hjne (heq ▸ hx₁_jstar), ?_⟩
        by_contra hnotS
        have hxj0 : x j = 0 := by
          by_contra hxne
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxne⟩)
        apply hjne
        change x j + t * v j = 0
        rw [hxj0, hv_supp j hnotS, mul_zero, add_zero]
      have hcard₁ : (Finset.univ.filter fun j : Fin N ↦ x₁ j ≠ 0).card ≤ k := by
        have hScard : S.card ≤ k + 1 := hcard
        have hlt : (Finset.univ.filter fun j : Fin N ↦ x₁ j ≠ 0).card ≤ S.card - 1 := by
          have := Finset.card_le_card hsupp_sub
          rwa [Finset.card_erase_of_mem hjstarS] at this
        omega
      have hx₁_feas : ∀ i, b i ≤ Matrix.mulVec A x₁ i := by
        intro i; rw [hx₁_A]; exact hxfeas i
      have hx₁_opt : ∀ y : Fin N → ℝ, (∀ j, 0 ≤ y j) → (∀ i, b i ≤ Matrix.mulVec A y i) →
          dotProduct c x₁ ≤ dotProduct c y := by
        intro y hy0 hyf; rw [hx₁_cost]; exact hxopt y hy0 hyf
      obtain ⟨x', hx'0, hx'A, hx'c, hx'card⟩ := ih x₁ hcard₁ hx₁_nonneg hx₁_feas hx₁_opt
      exact ⟨x', hx'0, hx'A.trans hx₁_A, hx'c.trans hx₁_cost, hx'card⟩

/-! ### CVRP Set-Cover IP, Master Problem LP, and Dual Master Problem -/

/-- Incidence coefficient `α_{ir} = 1` if customer `i` appears in route `r`, and `0` otherwise
(`main.tex:466`). -/
def routeCoverCoeff {n : ℕ} (i : Fin n) (r : Route n) : ℝ :=
  if i ∈ r then 1 else 0

theorem routeCoverCoeff_eq {n : ℕ} (i : Fin n) (r : Route n) :
    routeCoverCoeff i r = if i ∈ r then 1 else 0 := by rfl

theorem routeCoverCoeff_nonneg {n : ℕ} (i : Fin n) (r : Route n) :
    0 ≤ routeCoverCoeff i r := by
  unfold routeCoverCoeff
  split_ifs <;> norm_num

theorem routeCoverCoeff_le_one {n : ℕ} (i : Fin n) (r : Route n) :
    routeCoverCoeff i r ≤ 1 := by
  unfold routeCoverCoeff
  split_ifs <;> norm_num

theorem sum_routeCoverCoeff_mul {n : ℕ} (r : Route n) (π : Fin n → ℝ) :
    ∑ i : Fin n, routeCoverCoeff i r * π i = ∑ v ∈ r.toFinset, π v := by
  classical
  have h1 : ∀ i : Fin n, routeCoverCoeff i r * π i = if i ∈ r.toFinset then π i else 0 := by
    intro i
    simp [routeCoverCoeff]
  simp_rw [h1, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Feasibility for the CVRP set-cover integer program (`eq:mip`, `main.tex:468-474`). -/
def IsSetCoverIpFeasible {n : ℕ} (R : Finset (Route n)) (y : Route n → Bool) : Prop :=
  ∀ i : Fin n, 1 ≤ ∑ r ∈ R, routeCoverCoeff i r * bitVal (y r)

/-- Feasibility for the CVRP master problem LP relaxation (`eq:mp_cvrp`, `main.tex:480-486`)
with `y_r ∈ [0, 1]`. -/
def IsMpFeasible {n : ℕ} (R : Finset (Route n)) (y : Route n → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ y r ∧ y r ≤ 1) ∧ ∀ i : Fin n, 1 ≤ ∑ r ∈ R, routeCoverCoeff i r * y r

theorem isMpFeasible_iff {n : ℕ} (R : Finset (Route n)) (y : Route n → ℝ) :
    IsMpFeasible R y ↔
      (∀ r ∈ R, 0 ≤ y r ∧ y r ≤ 1) ∧ ∀ i : Fin n, 1 ≤ ∑ r ∈ R, routeCoverCoeff i r * y r := by
  rfl

/-- Nonnegative relaxation (`y_r ≥ 0`) of the CVRP master problem (`eq:mp_cvrp`). -/
def IsMpNonnegFeasible {n : ℕ} (R : Finset (Route n)) (y : Route n → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ y r) ∧ ∀ i : Fin n, 1 ≤ ∑ r ∈ R, routeCoverCoeff i r * y r

/-- Objective value `∑_{r ∈ R} c_r y_r` of the master problem (`eq:mp_Objective`). -/
def mpObjective {n : ℕ} (inst : CvrpInstance n) (R : Finset (Route n)) (y : Route n → ℝ) : ℝ :=
  ∑ r ∈ R, inst.routeLength r * y r

/-- Feasibility for the dual master problem (`eq:cvrp_dmp`, `main.tex:495-501`). -/
def IsDmpFeasible {n : ℕ} (inst : CvrpInstance n) (R : Finset (Route n)) (π : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ π i) ∧
    ∀ r ∈ R, ∑ i : Fin n, routeCoverCoeff i r * π i ≤ inst.routeLength r

/-- Objective value `∑_{i ∈ V} π_i` of the dual master problem (`eq:obj_dmp`). -/
def dmpObjective {n : ℕ} (π : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, π i

/-- Equivalence between CVRP feasible route sets (`def:cvrp`) inside `R` and set-cover IP feasible
binary vectors (`eq:mip`, `main.tex:468-474`). -/
theorem isSetCoverIpFeasible_iff_solution {n : ℕ} (inst : CvrpInstance n)
    {R : Finset (Route n)} (hR : ∀ r ∈ R, inst.IsFeasibleRoute r) (y : Route n → Bool) :
    IsSetCoverIpFeasible R y ↔
      inst.IsFeasibleSolution (R.filter fun r ↦ y r = true) := by
  classical
  rw [inst.isFeasibleSolution_iff]
  constructor
  · intro hy
    refine ⟨fun r hr ↦ hR r (Finset.mem_filter.mp hr).1, fun i ↦ ?_⟩
    have hi := hy i
    by_contra hno
    push Not at hno
    have hzero : ∑ r ∈ R, routeCoverCoeff i r * bitVal (y r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      by_cases hyr : y r = true
      · have hnotmem : i ∉ r := hno r (Finset.mem_filter.mpr ⟨hr, hyr⟩)
        simp [routeCoverCoeff, hnotmem]
      · have hfalse : y r = false := Bool.eq_false_iff.mpr hyr
        simp [hfalse]
    linarith
  · rintro ⟨_, hcov⟩ i
    rcases hcov i with ⟨r₀, hr₀, hir₀⟩
    have hr₀R : r₀ ∈ R := (Finset.mem_filter.mp hr₀).1
    have hyr₀ : y r₀ = true := (Finset.mem_filter.mp hr₀).2
    have hterm : routeCoverCoeff i r₀ * bitVal (y r₀) = 1 := by
      simp [routeCoverCoeff, hir₀, hyr₀]
    have hle : routeCoverCoeff i r₀ * bitVal (y r₀) ≤
        ∑ r ∈ R, routeCoverCoeff i r * bitVal (y r) :=
      Finset.single_le_sum (fun r _ ↦ mul_nonneg (routeCoverCoeff_nonneg i r) (bitVal_nonneg _))
        hr₀R
    linarith

theorem mpObjective_of_bool_eq_solutionCost {n : ℕ} (inst : CvrpInstance n)
    (R : Finset (Route n)) (y : Route n → Bool) :
    mpObjective inst R (fun r ↦ bitVal (y r)) =
      inst.solutionCost (R.filter fun r ↦ y r = true) := by
  classical
  unfold mpObjective
  rw [inst.solutionCost_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases h : y r <;> simp [h]

/-- Capping any nonnegative master-problem solution `y ≥ 0` to `min (y r) 1 ∈ [0, 1]` preserves
feasibility, support, and does not increase the objective value. -/
theorem mp_cap_one {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)} {y : Route n → ℝ}
    (hy : IsMpNonnegFeasible R y) :
    let y' : Route n → ℝ := fun r ↦ min (y r) 1
    IsMpFeasible R y' ∧ mpObjective inst R y' ≤ mpObjective inst R y ∧
      ∀ r ∈ R, (0 < y' r ↔ 0 < y r) := by
  intro y'
  refine ⟨⟨fun r hr ↦ ⟨le_min (hy.1 r hr) zero_le_one, min_le_right _ _⟩, fun i ↦ ?_⟩, ?_, ?_⟩
  · by_cases hex : ∃ r ∈ R, i ∈ r ∧ 1 ≤ y r
    · rcases hex with ⟨r₀, hr₀R, hir₀, hyr₀⟩
      have hterm : routeCoverCoeff i r₀ * y' r₀ = 1 := by
        simp [y', routeCoverCoeff, hir₀, min_eq_right hyr₀]
      have hle : routeCoverCoeff i r₀ * y' r₀ ≤ ∑ r ∈ R, routeCoverCoeff i r * y' r :=
        Finset.single_le_sum
          (fun r hr ↦ mul_nonneg (routeCoverCoeff_nonneg i r) (le_min (hy.1 r hr) zero_le_one))
          hr₀R
      linarith
    · push Not at hex
      have heq : ∑ r ∈ R, routeCoverCoeff i r * y' r = ∑ r ∈ R, routeCoverCoeff i r * y r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        by_cases hir : i ∈ r
        · have hlt : y r < 1 := hex r hr hir
          simp [y', min_eq_left (le_of_lt hlt)]
        · simp [routeCoverCoeff, hir]
      rw [heq]
      exact hy.2 i
  · exact Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (min_le_left _ _) (inst.routeLength_nonneg r)
  · intro r _
    simp [y', lt_min_iff]

/-- Weak LP duality between the CVRP master problem (`eq:mp_cvrp`) and dual master problem
(`eq:cvrp_dmp`). -/
theorem mp_dmp_weak_duality {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    {y : Route n → ℝ} {π : Fin n → ℝ}
    (hy : IsMpNonnegFeasible R y) (hπ : IsDmpFeasible inst R π) :
    dmpObjective π ≤ mpObjective inst R y := by
  calc
    dmpObjective π = ∑ i : Fin n, π i * 1 := by simp [dmpObjective]
    _ ≤ ∑ i : Fin n, π i * ∑ r ∈ R, routeCoverCoeff i r * y r :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy.2 i) (hπ.1 i)
    _ = ∑ i : Fin n, ∑ r ∈ R, routeCoverCoeff i r * π i * y r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r ∈ R, (∑ i : Fin n, routeCoverCoeff i r * π i) * y r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∑ r ∈ R, inst.routeLength r * y r :=
      Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hπ.2 r hr) (hy.1 r hr)
    _ = mpObjective inst R y := rfl

/-- Strong LP duality between the CVRP master problem (`eq:mp_cvrp`) and dual master problem
(`eq:cvrp_dmp`), deduced from `CslibFrontier`'s canonical LP strong duality theorem
`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`. -/
theorem mp_dmp_strong_duality {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hcov : ∀ i : Fin n, ∃ r ∈ R, i ∈ r) :
    ∃ v : ℝ,
      IsLeast (mpObjective inst R '' {y | IsMpFeasible R y}) v ∧
      IsGreatest (dmpObjective '' {π | IsDmpFeasible inst R π}) v := by
  classical
  let A : Matrix {r // r ∈ R} (Fin n) ℝ := Matrix.of fun r i ↦ routeCoverCoeff i r.1
  let b : {r // r ∈ R} → ℝ := fun r ↦ inst.routeLength r.1
  let c : Fin n → ℝ := fun _ ↦ 1
  have hP : ∃ π : Fin n → ℝ, 0 ≤ π ∧ Matrix.mulVec A π ≤ b := by
    refine ⟨0, le_rfl, fun r ↦ ?_⟩
    simp [b, inst.routeLength_nonneg r.1]
  have hD : ∃ y : {r // r ∈ R} → ℝ, 0 ≤ y ∧ c ≤ Matrix.vecMul y A := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    rcases hcov i with ⟨r₀, hr₀, hir₀⟩
    have hterm : (1 : ℝ) * A ⟨r₀, hr₀⟩ i = 1 := by simp [A, routeCoverCoeff, hir₀]
    have hle : (1 : ℝ) * A ⟨r₀, hr₀⟩ i ≤ ∑ r : {r // r ∈ R}, (1 : ℝ) * A r i :=
      Finset.single_le_sum
        (fun (r : {r // r ∈ R}) _ ↦ mul_nonneg zero_le_one (routeCoverCoeff_nonneg i r.1))
        (Finset.mem_univ (⟨r₀, hr₀⟩ : {r // r ∈ R}))
    change 1 ≤ ∑ r : {r // r ∈ R}, (1 : ℝ) * A r i
    linarith
  obtain ⟨v, hvDmp, hvMp⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  have hDmp_img : (dotProduct c ·) '' {π | 0 ≤ π ∧ Matrix.mulVec A π ≤ b} =
      dmpObjective '' {π | IsDmpFeasible inst R π} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, ⟨hπ0, hAπ⟩, rfl⟩
      refine ⟨π, ⟨fun i ↦ hπ0 i, fun r hr ↦ ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct] using hAπ ⟨r, hr⟩
      · simp [dmpObjective, dotProduct, c]
    · rintro ⟨π, ⟨hπ0, hπr⟩, rfl⟩
      refine ⟨π, ⟨fun i ↦ hπ0 i, fun r ↦ ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct] using hπr r.1 r.2
      · simp [dmpObjective, dotProduct, c]
  rw [hDmp_img] at hvDmp
  obtain ⟨y₀, ⟨hy₀_nn, hy₀_cov⟩, hy₀_val⟩ := hvMp.1
  let yExt : Route n → ℝ := fun r ↦ if hr : r ∈ R then y₀ ⟨r, hr⟩ else 0
  have hyExt_nn : IsMpNonnegFeasible R yExt := by
    refine ⟨fun r hr ↦ ?_, fun i ↦ ?_⟩
    · simp only [yExt, hr, dite_true]
      exact hy₀_nn ⟨r, hr⟩
    · have hi := hy₀_cov i
      change 1 ≤ ∑ r : {r // r ∈ R}, y₀ r * routeCoverCoeff i r.1 at hi
      have hsum : ∑ r ∈ R, routeCoverCoeff i r * yExt r =
          ∑ r : {r // r ∈ R}, y₀ r * routeCoverCoeff i r.1 := by
        rw [← Finset.sum_coe_sort R (fun r ↦ routeCoverCoeff i r * yExt r)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [yExt, r.2, dite_true, mul_comm]
      linarith
  have hyExt_val : mpObjective inst R yExt = v := by
    rw [← hy₀_val]
    unfold mpObjective
    rw [← Finset.sum_coe_sort R (fun r ↦ inst.routeLength r * yExt r)]
    change ∑ r : {r // r ∈ R}, inst.routeLength r.1 * yExt r.1 =
      ∑ r : {r // r ∈ R}, y₀ r * inst.routeLength r.1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [yExt, r.2, dite_true, mul_comm]
  obtain ⟨hyCap_feas, hyCap_le, _⟩ := mp_cap_one inst hyExt_nn
  obtain ⟨π₀, hπ₀_feas, hπ₀_val⟩ := hvDmp.1
  have hyCap_ge : v ≤ mpObjective inst R (fun r ↦ min (yExt r) 1) := by
    rw [← hπ₀_val]
    exact mp_dmp_weak_duality inst ⟨fun r hr ↦ (hyCap_feas.1 r hr).1, hyCap_feas.2⟩ hπ₀_feas
  have hyCap_eq : mpObjective inst R (fun r ↦ min (yExt r) 1) = v := le_antisymm
    (le_trans hyCap_le (le_of_eq hyExt_val)) hyCap_ge
  refine ⟨v, ⟨⟨fun r ↦ min (yExt r) 1, hyCap_feas, hyCap_eq⟩, ?_⟩, hvDmp⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← hπ₀_val]
  exact mp_dmp_weak_duality inst ⟨fun r hr ↦ (hy.1 r hr).1, hy.2⟩ hπ₀_feas

/-- Existence of a basic optimal solution to the CVRP master problem (`eq:mp_cvrp`) with at most
`n` strictly positive route variables (`main.tex:366, 753`). -/
theorem exists_basic_optimal_mp {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hcov : ∀ i : Fin n, ∃ r ∈ R, i ∈ r) :
    ∃ y : Route n → ℝ, IsMpFeasible R y ∧
      (∀ y', IsMpFeasible R y' → mpObjective inst R y ≤ mpObjective inst R y') ∧
      (R.filter fun r ↦ 0 < y r).card ≤ n := by
  classical
  obtain ⟨v, hvMp, hvDmp⟩ := mp_dmp_strong_duality inst hcov
  obtain ⟨y₀, hy₀_feas, hy₀_val⟩ := hvMp.1
  obtain ⟨π₀, hπ₀_feas, hπ₀_val⟩ := hvDmp.1
  let e : Fin R.card ≃ {r // r ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let A : Matrix (Fin n) (Fin R.card) ℝ := Matrix.of fun i j ↦ routeCoverCoeff i (e j).1
  let b : Fin n → ℝ := fun _ ↦ 1
  let c : Fin R.card → ℝ := fun j ↦ inst.routeLength (e j).1
  let x₀ : Fin R.card → ℝ := fun j ↦ y₀ (e j).1
  have hx₀_nn : ∀ j, 0 ≤ x₀ j := fun j ↦ (hy₀_feas.1 (e j).1 (e j).2).1
  have hx₀_feas : ∀ i, b i ≤ Matrix.mulVec A x₀ i := by
    intro i
    change 1 ≤ ∑ j : Fin R.card, routeCoverCoeff i (e j).1 * y₀ (e j).1
    rw [Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ routeCoverCoeff i r.1 * y₀ r.1)]
    rw [Finset.sum_coe_sort R (fun r ↦ routeCoverCoeff i r * y₀ r)]
    exact hy₀_feas.2 i
  have hx₀_cost : dotProduct c x₀ = v := by
    rw [← hy₀_val]
    change ∑ j : Fin R.card, inst.routeLength (e j).1 * y₀ (e j).1 =
      ∑ r ∈ R, inst.routeLength r * y₀ r
    rw [Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ inst.routeLength r.1 * y₀ r.1)]
    exact Finset.sum_coe_sort R (fun r ↦ inst.routeLength r * y₀ r)
  have hx₀_opt : ∀ z : Fin R.card → ℝ, (∀ j, 0 ≤ z j) → (∀ i, b i ≤ Matrix.mulVec A z i) →
      dotProduct c x₀ ≤ dotProduct c z := by
    intro z hz0 hzf
    let yz : Route n → ℝ := fun r ↦ if hr : r ∈ R then z (e.symm ⟨r, hr⟩) else 0
    have hyz : IsMpNonnegFeasible R yz := by
      refine ⟨fun r hr ↦ ?_, fun i ↦ ?_⟩
      · simp only [yz, hr, dite_true]; exact hz0 _
      · have hsum : ∑ r ∈ R, routeCoverCoeff i r * yz r =
            ∑ j : Fin R.card, routeCoverCoeff i (e j).1 * z j := by
          rw [← Finset.sum_coe_sort R (fun r ↦ routeCoverCoeff i r * yz r)]
          rw [← Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ routeCoverCoeff i r.1 * yz r.1)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [yz, (e j).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hsum]
        exact hzf i
    have hcz : dotProduct c z = mpObjective inst R yz := by
      unfold mpObjective
      rw [← Finset.sum_coe_sort R (fun r ↦ inst.routeLength r * yz r)]
      rw [← Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ inst.routeLength r.1 * yz r.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [yz, (e j).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply, c]
    rw [hx₀_cost, hcz, ← hπ₀_val]
    exact mp_dmp_weak_duality inst hyz hπ₀_feas
  obtain ⟨x₁, hx₁_nn, hx₁_A, hx₁_cost, hx₁_card⟩ :=
    exists_sparse_nonneg_optimal A b c hx₀_nn hx₀_feas hx₀_opt
  let y₁ : Route n → ℝ := fun r ↦ if hr : r ∈ R then x₁ (e.symm ⟨r, hr⟩) else 0
  have hy₁_nn : IsMpNonnegFeasible R y₁ := by
    refine ⟨fun r hr ↦ ?_, fun i ↦ ?_⟩
    · simp only [y₁, hr, dite_true]; exact hx₁_nn _
    · have hsum : ∑ r ∈ R, routeCoverCoeff i r * y₁ r = Matrix.mulVec A x₁ i := by
        rw [← Finset.sum_coe_sort R (fun r ↦ routeCoverCoeff i r * y₁ r)]
        rw [← Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ routeCoverCoeff i r.1 * y₁ r.1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [y₁, (e j).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply, A,
          Matrix.of_apply]
      rw [hsum, hx₁_A]
      exact hx₀_feas i
  have hy₁_val : mpObjective inst R y₁ = v := by
    rw [← hx₀_cost, ← hx₁_cost]
    unfold mpObjective
    rw [← Finset.sum_coe_sort R (fun r ↦ inst.routeLength r * y₁ r)]
    rw [← Equiv.sum_comp e (fun r : {r // r ∈ R} ↦ inst.routeLength r.1 * y₁ r.1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y₁, (e j).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply, c]
  obtain ⟨hyCap_feas, hyCap_le, hyCap_pos⟩ := mp_cap_one inst hy₁_nn
  refine ⟨fun r ↦ min (y₁ r) 1, hyCap_feas, fun y' hy' ↦ ?_, ?_⟩
  · have hvle : v ≤ mpObjective inst R y' := hvMp.2 ⟨y', hy', rfl⟩
    linarith
  · have hcard_eq : (R.filter fun r ↦ 0 < min (y₁ r) 1).card =
        (Finset.univ.filter fun j : Fin R.card ↦ x₁ j ≠ 0).card := by
      refine Finset.card_bij (fun r hr ↦ e.symm ⟨r, (Finset.mem_filter.mp hr).1⟩) ?_ ?_ ?_
      · intro r hr
        have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
        have hpos : 0 < y₁ r := (hyCap_pos r hrR).mp (Finset.mem_filter.mp hr).2
        simp only [y₁, hrR, dite_true] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hpos⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h := e.symm.injective heq
        exact congr_arg Subtype.val h
      · intro j hj
        have hne : x₁ j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hpos : 0 < x₁ j := lt_of_le_of_ne (hx₁_nn j) (Ne.symm hne)
        refine ⟨(e j).1, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨(e j).2, (hyCap_pos (e j).1 (e j).2).mpr ?_⟩
        simpa [y₁, (e j).2] using hpos
    rw [hcard_eq]
    exact hx₁_card

/-! ### Pricing problem and column-generation optimality -/

/-- Dual feasibility is equivalent to nonnegative reduced cost for all routes (`eq:pricing`,
`main.tex:511-515`). -/
theorem isDmpFeasible_iff_routeReducedCost_nonneg {n : ℕ} (inst : CvrpInstance n)
    (R : Finset (Route n)) (π : Fin n → ℝ) :
    IsDmpFeasible inst R π ↔
      (∀ i : Fin n, 0 ≤ π i) ∧ ∀ r ∈ R, 0 ≤ inst.routeReducedCost π r := by
  unfold IsDmpFeasible
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun r hr ↦ ?_⟩
  · have := h2 r hr
    rw [inst.routeReducedCost_eq]
    rw [sum_routeCoverCoeff_mul] at this
    linarith
  · have := h2 r hr
    rw [inst.routeReducedCost_eq] at this
    rw [sum_routeCoverCoeff_mul]
    linarith

/-- Column generation optimality criterion (`eq:pricing`, `main.tex:508-516`): if `π` is optimal
for the restricted dual master problem over `R' ⊆ R` and every route in `R` has nonnegative reduced
cost, then `π` is feasible and optimal for the unrestricted dual master problem over `R`. -/
theorem rdmp_pricing_optimality {n : ℕ} (inst : CvrpInstance n)
    {R' R : Finset (Route n)} (hsub : R' ⊆ R) {π : Fin n → ℝ}
    (hπ_feas : IsDmpFeasible inst R' π)
    (hπ_opt : ∀ π', IsDmpFeasible inst R' π' → dmpObjective π' ≤ dmpObjective π)
    (hpricing : ∀ r ∈ R, 0 ≤ inst.routeReducedCost π r) :
    IsDmpFeasible inst R π ∧
      ∀ π', IsDmpFeasible inst R π' → dmpObjective π' ≤ dmpObjective π := by
  have hfull : IsDmpFeasible inst R π :=
    (isDmpFeasible_iff_routeReducedCost_nonneg inst R π).mpr ⟨hπ_feas.1, hpricing⟩
  refine ⟨hfull, fun π' hπ' ↦ hπ_opt π' ⟨hπ'.1, fun r hr ↦ hπ'.2 r (hsub hr)⟩⟩

/-! ### Fractional and Rounded Capacity Cuts -/

/-- Validity of Fractional Capacity Cuts (`eq:fcc`, `main.tex:553-555`) for every nonnegative
solution of the CVRP master problem relaxation (`eq:mp_cvrp`). -/
theorem fcc_valid {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hR : ∀ r ∈ R, inst.IsFeasibleRoute r) {y : Route n → ℝ}
    (hy : IsMpNonnegFeasible R y) (S : Finset (Fin n)) :
    inst.subsetDemand S / inst.capacity ≤
      ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), y r := by
  classical
  rw [div_le_iff₀ inst.capacity_pos]
  calc
    inst.subsetDemand S = ∑ i ∈ S, inst.demand i * 1 := by
      rw [inst.subsetDemand_eq_sum]; simp
    _ ≤ ∑ i ∈ S, inst.demand i * ∑ r ∈ R, routeCoverCoeff i r * y r :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hy.2 i) (le_of_lt (inst.demand_pos i))
    _ = ∑ i ∈ S, ∑ r ∈ R, (inst.demand i * routeCoverCoeff i r) * y r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r ∈ R, (∑ i ∈ S, inst.demand i * routeCoverCoeff i r) * y r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
    _ = ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r),
          (∑ i ∈ S, inst.demand i * routeCoverCoeff i r) * y r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h
        have hzero : ∑ i ∈ S, inst.demand i * routeCoverCoeff i r = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [routeCoverCoeff, h i hi]
        rw [hzero, zero_mul]
    _ ≤ ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), inst.capacity * y r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
      have hdem : ∑ i ∈ S, inst.demand i * routeCoverCoeff i r ≤ inst.capacity := by
        have hsub : ∑ i ∈ S, inst.demand i * routeCoverCoeff i r ≤
            ∑ i ∈ r.toFinset, inst.demand i := by
          have h1 : ∑ i ∈ S, inst.demand i * routeCoverCoeff i r =
              ∑ i ∈ S.filter (fun i ↦ i ∈ r.toFinset), inst.demand i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [routeCoverCoeff]
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun i _ _ ↦ le_of_lt (inst.demand_pos i)
          intro i hi
          exact (Finset.mem_filter.mp hi).2
        have hdedup : ∑ i ∈ r.toFinset, inst.demand i ≤ inst.routeDemand r := by
          have heq : ∑ i ∈ r.toFinset, inst.demand i = inst.routeDemand r.dedup := by
            rw [inst.routeDemand_eq_sum_toFinset (List.nodup_dedup r)]
            congr 1
            ext i
            simp
          rw [heq]
          exact inst.routeDemand_dedup_le r
        exact le_trans (le_trans hsub hdedup) ((inst.isFeasibleRoute_iff r).mp (hR r hrR))
      exact mul_le_mul_of_nonneg_right hdem (hy.1 r hrR)
    _ = (∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), y r) * inst.capacity := by
      rw [← Finset.mul_sum, mul_comm]

/-- Validity of Rounded Capacity Cuts (`eq:rcc`, `main.tex:541-546`) for every feasible integer
solution of the CVRP set-cover IP (`eq:mip`). -/
theorem rcc_valid {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hR : ∀ r ∈ R, inst.IsFeasibleRoute r) {y : Route n → Bool}
    (hy : IsSetCoverIpFeasible R y) (S : Finset (Fin n)) :
    (⌈inst.subsetDemand S / inst.capacity⌉₊ : ℝ) ≤
      ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), bitVal (y r) := by
  classical
  have hy_nn : IsMpNonnegFeasible R (fun r ↦ bitVal (y r)) :=
    ⟨fun r _ ↦ bitVal_nonneg (y r), hy⟩
  have hfcc := fcc_valid inst hR hy_nn S
  have hcard : ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), bitVal (y r) =
      (((R.filter fun r ↦ ∃ i ∈ S, i ∈ r).filter fun r ↦ y r = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases y r <;> simp
  rw [hcard] at hfcc ⊢
  exact_mod_cast Nat.ceil_le.mpr hfcc

/-- Direct Rounded Capacity Cut validity for any feasible CVRP route set (`def:cvrp`, `eq:rcc`). -/
theorem rcc_valid_for_solution {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hR : inst.IsFeasibleSolution R) (S : Finset (Fin n)) :
    ⌈inst.subsetDemand S / inst.capacity⌉₊ ≤
      (R.filter fun r ↦ ∃ i ∈ S, i ∈ r).card := by
  classical
  have hR' := (inst.isFeasibleSolution_iff R).mp hR
  have hy : IsSetCoverIpFeasible R (fun _ ↦ true) :=
    (isSetCoverIpFeasible_iff_solution inst hR'.1 (fun _ ↦ true)).mpr (by simpa using hR)
  have hrcc := rcc_valid inst hR'.1 hy S
  have hsum : ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), bitVal true =
      ((R.filter fun r ↦ ∃ i ∈ S, i ∈ r).card : ℝ) := by
    simp
  rw [hsum] at hrcc
  exact_mod_cast hrcc

/-! ### RCC-Augmented Master Problem and Modified Pricing (`eq:pricing_mod`) -/

/-- Modified reduced cost of route `r` in the presence of rounded capacity cuts `cuts` with dual
multipliers `β : Finset (Fin n) → ℝ` (`eq:pricing_mod`, `main.tex:568-571`). -/
def modifiedReducedCost {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ)
    (cuts : Finset (Finset (Fin n))) (β : Finset (Fin n) → ℝ) (r : Route n) : ℝ :=
  by
    classical
    exact inst.routeLength r - (∑ v ∈ r.toFinset, π v) -
      ∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S

/-- Feasibility for the RCC-augmented master problem. -/
def IsRccMpFeasible {n : ℕ} (inst : CvrpInstance n) (R : Finset (Route n))
    (cuts : Finset (Finset (Fin n))) (y : Route n → ℝ) : Prop :=
  IsMpNonnegFeasible R y ∧
    ∀ S ∈ cuts, (⌈inst.subsetDemand S / inst.capacity⌉₊ : ℝ) ≤
      ∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), y r

/-- Feasibility for the RCC-augmented dual master problem (`main.tex:564-570`). -/
def IsRccDmpFeasible {n : ℕ} (inst : CvrpInstance n) (R : Finset (Route n))
    (cuts : Finset (Finset (Fin n))) (π : Fin n → ℝ) (β : Finset (Fin n) → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ π i) ∧ (∀ S ∈ cuts, 0 ≤ β S) ∧
    ∀ r ∈ R, 0 ≤ modifiedReducedCost inst π cuts β r

/-- Objective value of the RCC-augmented dual master problem (`main.tex:565`). -/
noncomputable def rccDmpObjective {n : ℕ} (inst : CvrpInstance n) (cuts : Finset (Finset (Fin n)))
    (π : Fin n → ℝ) (β : Finset (Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, π i + ∑ S ∈ cuts, (⌈inst.subsetDemand S / inst.capacity⌉₊ : ℝ) * β S

/-- Weak duality for the RCC-augmented master problem and dual master problem
(`main.tex:563-571`). -/
theorem rcc_augmented_weak_duality {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    {cuts : Finset (Finset (Fin n))} {y : Route n → ℝ} {π : Fin n → ℝ} {β : Finset (Fin n) → ℝ}
    (hy : IsRccMpFeasible inst R cuts y) (hdual : IsRccDmpFeasible inst R cuts π β) :
    rccDmpObjective inst cuts π β ≤ mpObjective inst R y := by
  classical
  have h1 : ∑ i : Fin n, π i ≤
      ∑ r ∈ R, (∑ v ∈ r.toFinset, π v) * y r := by
    calc
      ∑ i : Fin n, π i = ∑ i : Fin n, π i * 1 := by simp
      _ ≤ ∑ i : Fin n, π i * ∑ r ∈ R, routeCoverCoeff i r * y r :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy.1.2 i) (hdual.1 i)
      _ = ∑ r ∈ R, (∑ i : Fin n, routeCoverCoeff i r * π i) * y r := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ r ∈ R, (∑ v ∈ r.toFinset, π v) * y r := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [sum_routeCoverCoeff_mul]
  have h2 : ∑ S ∈ cuts, (⌈inst.subsetDemand S / inst.capacity⌉₊ : ℝ) * β S ≤
      ∑ r ∈ R, (∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S) * y r := by
    calc
      ∑ S ∈ cuts, (⌈inst.subsetDemand S / inst.capacity⌉₊ : ℝ) * β S
        ≤ ∑ S ∈ cuts, (∑ r ∈ R.filter (fun r ↦ ∃ i ∈ S, i ∈ r), y r) * β S :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right (hy.2 S hS) (hdual.2.1 S hS)
      _ = ∑ S ∈ cuts, ∑ r ∈ R, (if ∃ i ∈ S, i ∈ r then β S * y r else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ r ∈ R, ∑ S ∈ cuts, (if ∃ i ∈ S, i ∈ r then β S * y r else 0) := Finset.sum_comm
      _ = ∑ r ∈ R, (∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S) * y r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> ring
  have h3 : ∑ r ∈ R, ((∑ v ∈ r.toFinset, π v) +
        ∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S) * y r ≤
      ∑ r ∈ R, inst.routeLength r * y r := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hred := hdual.2.2 r hr
    unfold modifiedReducedCost at hred
    exact mul_le_mul_of_nonneg_right (by linarith) (hy.1.1 r hr)
  unfold rccDmpObjective mpObjective
  have hcomb :
      ∑ r ∈ R, (∑ v ∈ r.toFinset, π v) * y r +
        ∑ r ∈ R, (∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S) * y r =
      ∑ r ∈ R, ((∑ v ∈ r.toFinset, π v) +
        ∑ S ∈ cuts.filter (fun S ↦ ∃ v ∈ S, v ∈ r), β S) * y r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

/-- Column generation optimality criterion for the RCC-augmented master problem (`eq:pricing_mod`,
`main.tex:568-571`). -/
theorem rcc_augmented_pricing_optimality {n : ℕ} (inst : CvrpInstance n)
    {R' R : Finset (Route n)} (hsub : R' ⊆ R) {cuts : Finset (Finset (Fin n))}
    {π : Fin n → ℝ} {β : Finset (Fin n) → ℝ}
    (hdual : IsRccDmpFeasible inst R' cuts π β)
    (hopt : ∀ π' β', IsRccDmpFeasible inst R' cuts π' β' →
      rccDmpObjective inst cuts π' β' ≤ rccDmpObjective inst cuts π β)
    (hpricing : ∀ r ∈ R, 0 ≤ modifiedReducedCost inst π cuts β r) :
    IsRccDmpFeasible inst R cuts π β ∧
      ∀ π' β', IsRccDmpFeasible inst R cuts π' β' →
        rccDmpObjective inst cuts π' β' ≤ rccDmpObjective inst cuts π β :=
  ⟨⟨hdual.1, hdual.2.1, hpricing⟩,
    fun π' β' h' ↦ hopt π' β' ⟨h'.1, h'.2.1, fun r hr ↦ h'.2.2 r (hsub hr)⟩⟩

/-! ### Integrality gap (`main.tex:965`) -/

/-- LP integrality gap `g_LP = (c* - c*_LP) / c*` (`main.tex:965`). -/
noncomputable def integralityGap (cOpt cLp : ℝ) : ℝ :=
  (cOpt - cLp) / cOpt

/-- Whenever `0 ≤ c*_LP ≤ c*` and `c* > 0`, the integrality gap lies in `[0, 1]`
(`main.tex:965`). -/
theorem integralityGap_mem_Icc {cOpt cLp : ℝ} (hcLp : 0 ≤ cLp) (hle : cLp ≤ cOpt)
    (hpos : 0 < cOpt) :
    0 ≤ integralityGap cOpt cLp ∧ integralityGap cOpt cLp ≤ 1 := by
  unfold integralityGap
  refine ⟨div_nonneg (sub_nonneg.mpr hle) (le_of_lt hpos), (div_le_one hpos).mpr ?_⟩
  linarith

end Papers.arxiv_2412_15665

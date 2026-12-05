module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16314.Defs
public import Papers.arxiv_2403_16314.Swoveland

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Dynamic Programming Formulation (`DP₁`) and Exact Optimality

This module formalizes the `O(T^{2m+3})` dynamic programming tables `f̄`, `f̂`, `φ`, `ψ`, and `Ψ`
from Section 4 (Eqs. (5)–(12)) of Kleitos Papadopoulos,
*"A Novel exact algorithm for economic lot-sizing with piecewise linear production costs"*
(`arXiv:2403.16314`), and proves that `Ψ_0` equals the exact global minimum cost of ELS-PC
(and hence ELS-PL) via Swoveland's Lemma.

## Main definitions

* `Papers.arxiv_2403_16314.fBar`, `fHat`: forward and backward breakpoint-period DP tables
  (Eqs. (6)–(10)).
* `Papers.arxiv_2403_16314.phi`, `psi`, `Psi`: block and global DP functions
  (Eqs. (5), (11), (12)).
* `Papers.arxiv_2403_16314.subCost`, `IsArrOn`: sub-horizon cost and arrangement matching.

## Main results

* `Papers.arxiv_2403_16314.fBar_le_subCost`, `exists_schedule_eq_fBar`: exact semantics of `f̄`.
* `Papers.arxiv_2403_16314.fHat_le_subCost`, `exists_schedule_eq_fHat`: exact semantics of `f̂`.
* `Papers.arxiv_2403_16314.Psi_zero_eq_optimal`: `DP₁` solves ELS-PC optimally.
-/

public section

namespace Papers.arxiv_2403_16314

/-! ### `WithTop ℝ` Infimum Helpers -/

/-- Addition distributes over finite infima in `WithTop ℝ` (including the empty set). -/
theorem withTop_add_inf {α : Type*} (c : WithTop ℝ) (s : Finset α) (f : α → WithTop ℝ) :
    c + s.inf f = s.inf fun a ↦ c + f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.inf_insert, ← ih]
    cases c with
    | top => simp
    | coe r =>
      cases f a with
      | top => simp
      | coe x =>
        cases s.inf f with
        | top => simp
        | coe y =>
          change ((r + min x y : ℝ) : WithTop ℝ) =
            ((min (r + x) (r + y) : ℝ) : WithTop ℝ)
          rw [min_add_add_left]

/-- Right addition distributes over finite infima in `WithTop ℝ`. -/
theorem withTop_inf_add {α : Type*} (s : Finset α) (f : α → WithTop ℝ) (c : WithTop ℝ) :
    s.inf f + c = s.inf fun a ↦ f a + c := by
  rw [add_comm, withTop_add_inf]
  refine Finset.inf_congr rfl fun a _ ↦ add_comm _ _

/-- A finite `WithTop ℝ` infimum is attained on a nonempty `Finset`. -/
theorem exists_mem_eq_finset_inf {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → WithTop ℝ) : ∃ a ∈ s, s.inf f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨b, hb, hbf⟩ := ih hsne
      rw [Finset.inf_insert, hbf]
      rcases le_total (f a) (f b) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a s, inf_eq_left.mpr hle⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, inf_eq_right.mpr hle⟩

/-- If `s.inf f = (c : ℝ)` then `s` is nonempty and some `a ∈ s` achieves `f a = (c : ℝ)`. -/
theorem exists_mem_eq_coe_of_inf_eq_coe {α : Type*} {s : Finset α} {f : α → WithTop ℝ} {c : ℝ}
    (h : s.inf f = (c : WithTop ℝ)) : ∃ a ∈ s, f a = (c : WithTop ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp at h
  · obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finset_inf hsne f
    exact ⟨a, ha, hfa.symm.trans h⟩

/-- If `a + b = (c : ℝ)` in `WithTop ℝ`, then both `a` and `b` are finite reals summing to `c`. -/
theorem withTop_add_eq_coe_iff {a b : WithTop ℝ} {c : ℝ} :
    a + b = (c : WithTop ℝ) ↔ ∃ x y : ℝ, a = (x : WithTop ℝ) ∧ b = (y : WithTop ℝ) ∧ x + y = c := by
  cases a with
  | top => simp
  | coe x =>
    cases b with
    | top => simp
    | coe y =>
      constructor
      · intro h
        refine ⟨x, y, rfl, rfl, ?_⟩
        exact WithTop.coe_injective (by simpa [WithTop.coe_add] using h)
      · rintro ⟨x', y', hx, hy, hxy⟩
        have hx' : x = x' := WithTop.coe_injective hx
        have hy' : y = y' := WithTop.coe_injective hy
        subst hx'; subst hy'
        exact_mod_cast hxy

/-- Coercion `ℝ → WithTop ℝ` distributes over finite sums. -/
theorem withTop_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : WithTop ℝ) = ∑ i ∈ s, (f i : WithTop ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, WithTop.coe_add]

/-! ### Forward and Backward DP Tables `fBar` and `fHat` (Eqs. (6)–(10)) -/

/-- Forward DP helper `fBarLen inst u k n`: minimal cost over periods `[u, u + k)` starting with
zero inventory `I_u = 0` and breakpoint arrangement `n` (Eqs. (6)–(7), `main.tex:273-278`). -/
noncomputable def fBarLen {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    ℕ → ArrVec m → WithTop ℝ
  | 0, n => if n = 0 then (0 : ℝ) else ⊤
  | k + 1, n =>
    if h : u + k < T then
      (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ n τ).inf fun τ ↦
        fBarLen inst u k (n - basisVec τ) +
        inst.prodCostExt ⟨u + k, h⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨u + k, h⟩
          (omega inst.breakpoints n - cumDemand inst.demand u (u + k + 1)) : WithTop ℝ)
    else ⊤

/-- Forward DP function `f̄_{u, i}(n)` over periods `[u, i)` (`0 ≤ u ≤ i ≤ T`, Eqs. (6)–(7)). -/
noncomputable def fBar {T m : ℕ} (inst : ELSPCInstance T m) (u i : ℕ) (n : ArrVec m) :
    WithTop ℝ :=
  if u ≤ i then fBarLen inst u (i - u) n else ⊤

/-- Boundary condition Eq. (7): `f̄_{u, u}(0) = 0` and `f̄_{u, u}(n) = ⊤` for `n ≠ 0`. -/
@[simp]
theorem fBar_self {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) (n : ArrVec m) :
    fBar inst u u n = if n = 0 then (0 : WithTop ℝ) else ⊤ := by
  simp [fBar, fBarLen]

/-- Recurrence Eq. (6): for `u ≤ i < T`, `f̄_{u, i + 1}(n)` minimizes over `τ` with `1 ≤ n τ`. -/
theorem fBar_succ {T m : ℕ} (inst : ELSPCInstance T m) {u i : ℕ} (hui : u ≤ i) (hi : i < T)
    (n : ArrVec m) :
    fBar inst u (i + 1) n =
      (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ n τ).inf fun τ ↦
        fBar inst u i (n - basisVec τ) +
        inst.prodCostExt ⟨i, hi⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨i, hi⟩
          (omega inst.breakpoints n - cumDemand inst.demand u (i + 1)) : WithTop ℝ) := by
  have hsub : i + 1 - u = (i - u) + 1 := by omega
  have hadd : u + (i - u) = i := by omega
  have hlt : u + (i - u) < T := by omega
  simp only [fBar, show u ≤ i + 1 by omega, hui, ↓reduceIte, hsub, fBarLen, hlt, ↓reduceDIte]
  refine Finset.inf_congr rfl fun τ _ ↦ ?_
  simp only [hadd]

/-- `fBarLen` is `⊤` whenever `ν(n) ≠ k`. -/
theorem fBarLen_eq_top_of_nu_ne {T m : ℕ} (inst : ELSPCInstance T m) (u k : ℕ) {n : ArrVec m}
    (h : nu n ≠ k) : fBarLen inst u k n = ⊤ := by
  induction k generalizing n with
  | zero =>
    have hne : n ≠ 0 := fun h0 ↦ h (by simp [h0])
    simp [fBarLen, hne]
  | succ k ih =>
    unfold fBarLen
    split_ifs with hlt
    · rw [Finset.inf_eq_top_iff]
      intro τ hτ
      have h1 : 1 ≤ n τ := (Finset.mem_filter.mp hτ).2
      have hnu : nu (n - basisVec τ) ≠ k := by
        have := nu_sub_basisVec_add_one h1
        omega
      simp [ih hnu]
    · rfl

/-- `fBar inst u i n = ⊤` whenever `u ≤ i` and `ν(n) ≠ i - u`. -/
theorem fBar_eq_top_of_nu_ne {T m : ℕ} (inst : ELSPCInstance T m) {u i : ℕ} (hui : u ≤ i)
    {n : ArrVec m} (h : nu n ≠ i - u) : fBar inst u i n = ⊤ := by
  simp only [fBar, hui, ↓reduceIte]
  exact fBarLen_eq_top_of_nu_ne inst u (i - u) h

/-- Backward DP helper `fHatLen inst v k N`: minimal cost over periods `[v - k, v)` ending with
zero inventory `I_v = 0` and arrangement `N` (Eqs. (8)–(10), `main.tex:286-302`). -/
noncomputable def fHatLen {T m : ℕ} (inst : ELSPCInstance T m) (v : ℕ) :
    ℕ → ArrVec m → WithTop ℝ
  | 0, N => if N = 0 then (0 : ℝ) else ⊤
  | k + 1, N =>
    if h : v - (k + 1) < T ∧ k + 1 ≤ v then
      (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ N τ).inf fun τ ↦
        fHatLen inst v k (N - basisVec τ) +
        inst.prodCostExt ⟨v - (k + 1), h.1⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨v - (k + 1), h.1⟩
          (cumDemand inst.demand (v - (k + 1) + 1) v -
            omega inst.breakpoints (N - basisVec τ)) : WithTop ℝ)
    else ⊤

/-- Backward DP function `f̂_{j, v}(N)` over periods `[j, v)` (`0 ≤ j ≤ v ≤ T`, Eqs. (8)–(10)). -/
noncomputable def fHat {T m : ℕ} (inst : ELSPCInstance T m) (j v : ℕ) (N : ArrVec m) :
    WithTop ℝ :=
  if j ≤ v then fHatLen inst v (v - j) N else ⊤

/-- Boundary condition Eq. (10): `f̂_{v, v}(0) = 0` and `f̂_{v, v}(N) = ⊤` for `N ≠ 0`. -/
@[simp]
theorem fHat_self {T m : ℕ} (inst : ELSPCInstance T m) (v : ℕ) (N : ArrVec m) :
    fHat inst v v N = if N = 0 then (0 : WithTop ℝ) else ⊤ := by
  simp [fHat, fHatLen]

/-- Recurrence Eq. (8): for `j < v ≤ T`, `f̂_{j, v}(N)` minimizes over `τ` with `1 ≤ N τ`. -/
theorem fHat_step {T m : ℕ} (inst : ELSPCInstance T m) {j v : ℕ} (hjv : j < v) (hv : v ≤ T)
    (N : ArrVec m) :
    fHat inst j v N =
      (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ N τ).inf fun τ ↦
        fHat inst (j + 1) v (N - basisVec τ) +
        inst.prodCostExt ⟨j, by omega⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨j, by omega⟩
          (cumDemand inst.demand (j + 1) v -
            omega inst.breakpoints (N - basisVec τ)) : WithTop ℝ) := by
  have hsub : v - j = (v - (j + 1)) + 1 := by omega
  have hj_eq : v - ((v - (j + 1)) + 1) = j := by omega
  have hcond : v - (v - (j + 1) + 1) < T ∧ v - (j + 1) + 1 ≤ v := by omega
  simp only [fHat, show j ≤ v by omega, show j + 1 ≤ v by omega, ↓reduceIte, hsub, fHatLen,
    hcond]
  refine Finset.inf_congr rfl fun τ _ ↦ ?_
  simp only [hj_eq]

/-- `fHatLen` is `⊤` whenever `ν(N) ≠ k`. -/
theorem fHatLen_eq_top_of_nu_ne {T m : ℕ} (inst : ELSPCInstance T m) (v k : ℕ) {N : ArrVec m}
    (h : nu N ≠ k) : fHatLen inst v k N = ⊤ := by
  induction k generalizing N with
  | zero =>
    have hne : N ≠ 0 := fun h0 ↦ h (by simp [h0])
    simp [fHatLen, hne]
  | succ k ih =>
    unfold fHatLen
    split_ifs with hcond
    · rw [Finset.inf_eq_top_iff]
      intro τ hτ
      have h1 : 1 ≤ N τ := (Finset.mem_filter.mp hτ).2
      have hnu : nu (N - basisVec τ) ≠ k := by
        have := nu_sub_basisVec_add_one h1
        omega
      simp [ih hnu]
    · rfl

/-- `fHat inst j v N = ⊤` whenever `j ≤ v` and `ν(N) ≠ v - j`. -/
theorem fHat_eq_top_of_nu_ne {T m : ℕ} (inst : ELSPCInstance T m) {j v : ℕ} (hjv : j ≤ v)
    {N : ArrVec m} (h : nu N ≠ v - j) : fHat inst j v N = ⊤ := by
  simp only [fHat, hjv, ↓reduceIte]
  exact fHatLen_eq_top_of_nu_ne inst v (v - j) h

/-! ### Sub-Horizon Costs, Arrangement Matching, and Characterization of `fBar` and `fHat` -/

/-- Total cost incurred by schedule `X` on the half-open sub-horizon `[u, v)` given starting
inventory `initInv` at index `u`. -/
noncomputable def subCost {T m : ℕ} (inst : ELSPCInstance T m) (u v : ℕ) (X : Fin T → ℝ)
    (initInv : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico u v,
    if h : k < T then
      inst.prodCostReal ⟨k, h⟩ (X ⟨k, h⟩) +
      inst.invCost ⟨k, h⟩
        (initInv + (∑ j ∈ Finset.Ico u (k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) -
          cumDemand inst.demand u (k + 1))
    else 0

/-- `subCost inst u v X initInv` expanded as a period-wise sum over `Finset.Ico u v`. -/
theorem subCost_eq_sum {T m : ℕ} (inst : ELSPCInstance T m) (u v : ℕ) (X : Fin T → ℝ)
    (initInv : ℝ) :
    subCost inst u v X initInv =
      ∑ k ∈ Finset.Ico u v,
        if h : k < T then
          inst.prodCostReal ⟨k, h⟩ (X ⟨k, h⟩) +
          inst.invCost ⟨k, h⟩
            (initInv + (∑ j ∈ Finset.Ico u (k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) -
              cumDemand inst.demand u (k + 1))
        else 0 := by
  rfl

/-- `subCost` on an empty interval `[u, u)` is `0`. -/
@[simp]
theorem subCost_self {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) (X : Fin T → ℝ) (initInv : ℝ) :
    subCost inst u u X initInv = 0 := by
  simp [subCost]

/-- Full-horizon `subCost inst 0 T X 0` equals `totalCost inst X`. -/
theorem subCost_zero_top {T m : ℕ} (inst : ELSPCInstance T m) (X : Fin T → ℝ) :
    subCost inst 0 T X 0 = totalCost inst X := by
  let g : ℕ → ℝ := fun k ↦
    if h : k < T then
      inst.prodCostReal ⟨k, h⟩ (X ⟨k, h⟩) +
      inst.invCost ⟨k, h⟩
        (0 + (∑ j ∈ Finset.Ico 0 (k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) -
          cumDemand inst.demand 0 (k + 1))
    else 0
  rw [subCost, totalCost_eq_sum, Nat.Ico_zero_eq_range]
  change ∑ k ∈ Finset.range T, g k = _
  rw [← Fin.sum_univ_eq_sum_range g T]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g, j.isLt, ↓reduceDIte, zero_add]
  congr 2
  have hsub := inventory_sub inst.demand X (Nat.zero_le (j.val + 1))
  rw [inventory_zero, sub_zero] at hsub
  exact hsub.symm

/-- `subCost` depends only on the values of `X` on `[u, v)`. -/
theorem subCost_congr {T m : ℕ} (inst : ELSPCInstance T m) {u v : ℕ} {X Y : Fin T → ℝ}
    {initInv : ℝ} (hXY : ∀ k : ℕ, u ≤ k → k < v → ∀ hk : k < T, X ⟨k, hk⟩ = Y ⟨k, hk⟩) :
    subCost inst u v X initInv = subCost inst u v Y initInv := by
  unfold subCost
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  split_ifs with hkT
  · rw [hXY k hk'.1 hk'.2 hkT]
    have hsum : (∑ j ∈ Finset.Ico u (k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) =
        ∑ j ∈ Finset.Ico u (k + 1), if hj : j < T then Y ⟨j, hj⟩ else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      split_ifs with hjT
      · exact hXY j hj'.1 (by omega) hjT
      · rfl
    rw [hsum]
  · rfl

/-- Additive splitting of `subCost` at an intermediate index `u ≤ w ≤ v`. -/
theorem subCost_split {T m : ℕ} (inst : ELSPCInstance T m) {u w v : ℕ} (huw : u ≤ w)
    (hwv : w ≤ v) (X : Fin T → ℝ) (initInv : ℝ) :
    subCost inst u v X initInv =
      subCost inst u w X initInv +
      subCost inst w v X
        (initInv + (∑ j ∈ Finset.Ico u w, if hj : j < T then X ⟨j, hj⟩ else 0) -
          cumDemand inst.demand u w) := by
  unfold subCost
  rw [← Finset.sum_Ico_consecutive _ huw hwv]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  split_ifs with hkT
  · congr 2
    rw [← Finset.sum_Ico_consecutive _ huw (show w ≤ k + 1 by omega),
      ← cumDemand_add inst.demand huw (show w ≤ k + 1 by omega)]
    ring
  · rfl

/-- Peeling off the last period `i` from `subCost inst u (i + 1) X initInv`. -/
theorem subCost_succ_right {T m : ℕ} (inst : ELSPCInstance T m) {u i : ℕ} (hui : u ≤ i)
    (hi : i < T) (X : Fin T → ℝ) (initInv : ℝ) :
    subCost inst u (i + 1) X initInv =
      subCost inst u i X initInv +
      inst.prodCostReal ⟨i, hi⟩ (X ⟨i, hi⟩) +
      inst.invCost ⟨i, hi⟩
        (initInv + (∑ j ∈ Finset.Ico u (i + 1), if hj : j < T then X ⟨j, hj⟩ else 0) -
          cumDemand inst.demand u (i + 1)) := by
  unfold subCost
  rw [Finset.sum_Ico_succ_top hui]
  simp only [hi, ↓reduceDIte]
  ring

/-- Peeling off the first period `j` from `subCost inst j v X initInv`. -/
theorem subCost_succ_left {T m : ℕ} (inst : ELSPCInstance T m) {j v : ℕ} (hjv : j < v)
    (hj : j < T) (X : Fin T → ℝ) (initInv : ℝ) :
    subCost inst j v X initInv =
      inst.prodCostReal ⟨j, hj⟩ (X ⟨j, hj⟩) +
      inst.invCost ⟨j, hj⟩ (initInv + X ⟨j, hj⟩ - inst.demand ⟨j, hj⟩) +
      subCost inst (j + 1) v X (initInv + X ⟨j, hj⟩ - inst.demand ⟨j, hj⟩) := by
  rw [subCost_split inst (Nat.le_succ j) hjv X initInv]
  have h1 : subCost inst j (j + 1) X initInv =
      inst.prodCostReal ⟨j, hj⟩ (X ⟨j, hj⟩) +
      inst.invCost ⟨j, hj⟩ (initInv + X ⟨j, hj⟩ - inst.demand ⟨j, hj⟩) := by
    rw [subCost_succ_right inst le_rfl hj X initInv, subCost_self, zero_add]
    have hsum : (∑ k ∈ Finset.Ico j (j + 1), if hk : k < T then X ⟨k, hk⟩ else 0) =
        X ⟨j, hj⟩ := by simp [Nat.Ico_succ_singleton, hj]
    have hdem : cumDemand inst.demand j (j + 1) = inst.demand ⟨j, hj⟩ := by
      rw [cumDemand_succ_right inst.demand le_rfl hj, cumDemand_self, zero_add]
    rw [hsum, hdem]
  have h2 : initInv + (∑ k ∈ Finset.Ico j (j + 1), if hk : k < T then X ⟨k, hk⟩ else 0) -
      cumDemand inst.demand j (j + 1) = initInv + X ⟨j, hj⟩ - inst.demand ⟨j, hj⟩ := by
    have hsum : (∑ k ∈ Finset.Ico j (j + 1), if hk : k < T then X ⟨k, hk⟩ else 0) =
        X ⟨j, hj⟩ := by simp [Nat.Ico_succ_singleton, hj]
    have hdem : cumDemand inst.demand j (j + 1) = inst.demand ⟨j, hj⟩ := by
      rw [cumDemand_succ_right inst.demand le_rfl hj, cumDemand_self, zero_add]
    rw [hsum, hdem]
  rw [h1, h2]

/-- Witness that schedule `X` uses only `B_τ`-periods on `[u, v)` with multiplicity vector `n`. -/
structure IsArrOn {T m : ℕ} (B : Breakpoints m) (u v : ℕ) (X : Fin T → ℝ) (n : ArrVec m) where
  /-- Breakpoint index assigned to each period in `[u, v)`. -/
  assign : ℕ → Fin (m + 1)
  /-- On `[u, v)`, `X` matches the assigned breakpoint values. -/
  eq_val : ∀ k : ℕ, u ≤ k → k < v → ∀ hk : k < T, X ⟨k, hk⟩ = B.val (assign k)
  /-- Multiplicity of each breakpoint `τ` on `[u, v)` equals `n τ`. -/
  hist : ∀ τ : Fin (m + 1), ((Finset.Ico u v).filter fun k ↦ assign k = τ).card = n τ

/-- If `IsArrOn B u v X n` and `v ≤ T`, then total production on `[u, v)` equals `ω(n)`. -/
theorem IsArrOn.sum_eq_omega {T m : ℕ} {B : Breakpoints m} {u v : ℕ} (hv : v ≤ T)
    {X : Fin T → ℝ} {n : ArrVec m} (h : IsArrOn B u v X n) :
    (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) = omega B n := by
  have h1 : (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      ∑ k ∈ Finset.Ico u v, B.val (h.assign k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    have hkT : k < T := by omega
    simp only [hkT, ↓reduceDIte]
    exact h.eq_val k hk'.1 hk'.2 hkT
  rw [h1, omega_eq_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := h.assign) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
    Finset.sum_const, nsmul_eq_mul, h.hist τ]

/-- If `IsArrOn B u v X n`, then `ν(n) = v - u`. -/
theorem IsArrOn.nu_eq {T m : ℕ} {B : Breakpoints m} {u v : ℕ} {X : Fin T → ℝ} {n : ArrVec m}
    (h : IsArrOn B u v X n) : nu n = v - u := by
  rw [nu_eq_sum]
  calc ∑ τ : Fin (m + 1), n τ
      = ∑ τ : Fin (m + 1), ((Finset.Ico u v).filter fun k ↦ h.assign k = τ).card :=
          Finset.sum_congr rfl fun τ _ ↦ (h.hist τ).symm
    _ = (Finset.Ico u v).card :=
          Finset.sum_card_fiberwise_eq_card_filter (Finset.Ico u v) Finset.univ h.assign |>
            fun heq ↦ by simpa using heq
    _ = v - u := Nat.card_Ico u v

/-- Any schedule where every period in `[u, v)` is a `B_τ`-period satisfies `IsArrOn` for some
arrangement vector `n ∈ Π_{v - u}`. -/
theorem exists_isArrOn_of_breakpoints {T m : ℕ} (B : Breakpoints m) {u v : ℕ} (hv : v ≤ T)
    {X : Fin T → ℝ} (hbp : ∀ k : ℕ, u ≤ k → k < v → ∀ hk : k < T, IsBreakpointPeriod B X ⟨k, hk⟩) :
    ∃ n : ArrVec m, n ∈ PiK m (v - u) ∧ Nonempty (IsArrOn B u v X n) := by
  classical
  let assign : ℕ → Fin (m + 1) := fun k ↦
    if h : u ≤ k ∧ k < v then
      (isBreakpointPeriod_iff.mp (hbp k h.1 h.2 (by omega))).choose
    else 0
  let n : ArrVec m := fun τ ↦ ((Finset.Ico u v).filter fun k ↦ assign k = τ).card
  have harr : IsArrOn B u v X n :=
    { assign := assign
      eq_val := fun k hku hkv hkT ↦ by
        simp only [assign, hku, hkv, and_self, ↓reduceDIte]
        exact (isBreakpointPeriod_iff.mp (hbp k hku hkv hkT)).choose_spec
      hist := fun _ ↦ rfl }
  exact ⟨n, mem_PiK.mpr harr.nu_eq, ⟨harr⟩⟩

/-- Peeling off the last period `i` from `IsArrOn B u (i + 1) X n`. -/
private def IsArrOn.drop_right {T m : ℕ} {B : Breakpoints m} {u i : ℕ} (hui : u ≤ i)
    {X : Fin T → ℝ} {n : ArrVec m} (h : IsArrOn B u (i + 1) X n) :
    1 ≤ n (h.assign i) ×' IsArrOn B u i X (n - basisVec (h.assign i)) := by
  have hmem : i ∈ (Finset.Ico u (i + 1)).filter fun k ↦ h.assign k = h.assign i := by
    simp [Finset.mem_Ico, hui]
  have h1 : 1 ≤ n (h.assign i) := by
    rw [← h.hist (h.assign i)]
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  refine ⟨h1, ⟨h.assign, fun k hku hki hkT ↦ h.eq_val k hku (by omega) hkT, fun τ ↦ ?_⟩⟩
  have hico : Finset.Ico u (i + 1) = insert i (Finset.Ico u i) := by
    ext k; simp [Finset.mem_Ico]; omega
  have hnotmem : i ∉ Finset.Ico u i := by simp
  have hcard := h.hist τ
  rw [hico, Finset.filter_insert] at hcard
  by_cases hτ : h.assign i = τ
  · subst hτ
    simp only [↓reduceIte] at hcard
    rw [Finset.card_insert_of_notMem (by simp [hnotmem])] at hcard
    simp only [Pi.sub_apply, basisVec_self]
    omega
  · simp only [hτ, ↓reduceIte] at hcard
    simp only [Pi.sub_apply, basisVec_of_ne (Ne.symm hτ), Nat.sub_zero]
    exact hcard

/-- Peeling off the first period `j` from `IsArrOn B j v X N`. -/
private def IsArrOn.drop_left {T m : ℕ} {B : Breakpoints m} {j v : ℕ} (hjv : j < v)
    {X : Fin T → ℝ} {N : ArrVec m} (h : IsArrOn B j v X N) :
    1 ≤ N (h.assign j) ×' IsArrOn B (j + 1) v X (N - basisVec (h.assign j)) := by
  have hmem : j ∈ (Finset.Ico j v).filter fun k ↦ h.assign k = h.assign j := by
    simp [Finset.mem_Ico, hjv]
  have h1 : 1 ≤ N (h.assign j) := by
    rw [← h.hist (h.assign j)]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  refine ⟨h1, ⟨h.assign, fun k hkj hkv hkT ↦ h.eq_val k (by omega) hkv hkT, fun τ ↦ ?_⟩⟩
  have hico : Finset.Ico j v = insert j (Finset.Ico (j + 1) v) := by
    ext k; simp [Finset.mem_Ico]; omega
  have hnotmem : j ∉ Finset.Ico (j + 1) v := by simp
  have hcard := h.hist τ
  rw [hico, Finset.filter_insert] at hcard
  by_cases hτ : h.assign j = τ
  · subst hτ
    simp only [↓reduceIte] at hcard
    rw [Finset.card_insert_of_notMem (by simp [hnotmem])] at hcard
    simp only [Pi.sub_apply, basisVec_self]
    omega
  · simp only [hτ, ↓reduceIte] at hcard
    simp only [Pi.sub_apply, basisVec_of_ne (Ne.symm hτ), Nat.sub_zero]
    exact hcard

/-- Lower bound for `fBar`: `f̄_{u, i}(n)` is at most the cost of any `B`-period schedule on
`[u, i)` with arrangement `n` starting from zero inventory. -/
theorem fBar_le_subCost {T m : ℕ} (inst : ELSPCInstance T m) {u i : ℕ} (hui : u ≤ i)
    (hi : i ≤ T) {X : Fin T → ℝ} {n : ArrVec m} (h : IsArrOn inst.breakpoints u i X n) :
    fBar inst u i n ≤ (subCost inst u i X 0 : WithTop ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hui
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := nu_eq_zero_iff.mp (by simpa using h.nu_eq)
    simp [hn0]
  | succ k ih =>
    have hi' : u + k < T := by omega
    rw [show u + (k + 1) = (u + k) + 1 by omega] at h ⊢
    obtain ⟨h1, hprev⟩ := h.drop_right (Nat.le_add_right u k)
    rw [fBar_succ inst (Nat.le_add_right u k) hi' n]
    refine (Finset.inf_le (b := h.assign (u + k)) (by simp [h1])).trans ?_
    rw [subCost_succ_right inst (Nat.le_add_right u k) hi' X 0]
    have hsum : (∑ j ∈ Finset.Ico u (u + k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) =
        omega inst.breakpoints n := h.sum_eq_omega (by omega)
    rw [zero_add, hsum, h.eq_val (u + k) (Nat.le_add_right u k) (by omega) hi',
      inst.prodCostExt_of_nonneg _ (inst.breakpoints.val_nonneg _)]
    have hih := ih (n := n - basisVec (h.assign (u + k))) (Nat.le_add_right u k) (by omega) hprev
    rw [WithTop.coe_add, WithTop.coe_add]
    exact add_le_add_left (add_le_add_left hih _) _

/-- Achievability for `fBar`: for every `u ≤ i ≤ T` and `n ∈ Π_{i - u}`, there is a `B`-period
schedule on `[u, i)` realizing `f̄_{u, i}(n)`. -/
theorem exists_schedule_eq_fBar {T m : ℕ} (inst : ELSPCInstance T m) {u i : ℕ} (hui : u ≤ i)
    (hi : i ≤ T) {n : ArrVec m} (hn : n ∈ PiK m (i - u)) :
    ∃ X : Fin T → ℝ, Nonempty (IsArrOn inst.breakpoints u i X n) ∧
      (∀ j : Fin T, 0 ≤ X j) ∧ fBar inst u i n = (subCost inst u i X 0 : WithTop ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hui
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := nu_eq_zero_iff.mp (by have := mem_PiK.mp hn; omega)
    subst hn0
    refine ⟨fun _ ↦ 0, ⟨⟨fun _ ↦ 0, fun k h1 h2 _ ↦ by omega, fun τ ↦ by simp⟩⟩,
      fun _ ↦ le_rfl, by simp⟩
  | succ k ih =>
    have hnu : nu n = k + 1 := by have := mem_PiK.mp hn; omega
    have hi' : u + k < T := by omega
    rw [show u + (k + 1) = (u + k) + 1 by omega]
    rw [fBar_succ inst (Nat.le_add_right u k) hi' n]
    have hne : (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ n τ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz : ∀ τ, n τ = 0 := fun τ ↦ by
        have hnot : τ ∉ Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ n τ := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        omega
      have : nu n = 0 := by rw [nu_eq_sum]; simp [hz]
      omega
    obtain ⟨τ, hτmem, hτeq⟩ := exists_mem_eq_finset_inf hne _
    have h1 : 1 ≤ n τ := (Finset.mem_filter.mp hτmem).2
    have hnprev : n - basisVec τ ∈ PiK m (u + k - u) := by
      rw [mem_PiK]
      have := nu_sub_basisVec_add_one h1
      omega
    obtain ⟨X₀, ⟨harr₀⟩, hnn₀, hcost₀⟩ :=
      ih (n := n - basisVec τ) (Nat.le_add_right u k) (by omega) hnprev
    let jfin : Fin T := ⟨u + k, hi'⟩
    let X : Fin T → ℝ := Function.update X₀ jfin (inst.breakpoints.val τ)
    have hnn : ∀ j : Fin T, 0 ≤ X j := by
      intro j
      by_cases hj : j = jfin
      · subst hj; simp [X, inst.breakpoints.val_nonneg]
      · simp [X, hj, hnn₀]
    have harr : IsArrOn inst.breakpoints u (u + k + 1) X n :=
      { assign := fun j ↦ if j = u + k then τ else harr₀.assign j
        eq_val := fun j hju hjlt hjT ↦ by
          by_cases hj : j = u + k
          · subst hj
            have hfeq : (⟨u + k, hjT⟩ : Fin T) = jfin := rfl
            simp [X, hfeq]
          · have hfne : (⟨j, hjT⟩ : Fin T) ≠ jfin := fun heq ↦ hj (congr_arg Fin.val heq)
            simp [X, hj, hfne, harr₀.eq_val j hju (by omega) hjT]
        hist := fun σ ↦ by
          have hico : Finset.Ico u (u + k + 1) = insert (u + k) (Finset.Ico u (u + k)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : u + k ∉ Finset.Ico u (u + k) := by simp
          rw [hico, Finset.filter_insert]
          have hflt : ((Finset.Ico u (u + k)).filter
              fun j ↦ (if j = u + k then τ else harr₀.assign j) = σ) =
              (Finset.Ico u (u + k)).filter fun j ↦ harr₀.assign j = σ := by
            refine Finset.filter_congr fun j hj ↦ ?_
            have hj' : j ≠ u + k := by have := (Finset.mem_Ico.mp hj).2; omega
            simp [hj']
          rw [hflt]
          have hprev_card := harr₀.hist σ
          by_cases hστ : τ = σ
          · subst hστ
            simp only [↓reduceIte]
            rw [Finset.card_insert_of_notMem (by simp [hnotmem]), hprev_card]
            simp only [Pi.sub_apply, basisVec_self]
            omega
          · simp only [↓reduceIte, hστ]
            rw [hprev_card]
            simp only [Pi.sub_apply, basisVec_of_ne (Ne.symm hστ), Nat.sub_zero] }
    refine ⟨X, ⟨harr⟩, hnn, ?_⟩
    rw [hτeq, hcost₀, subCost_succ_right inst (Nat.le_add_right u k) hi' X 0]
    have hcongr : subCost inst u (u + k) X 0 = subCost inst u (u + k) X₀ 0 := by
      refine subCost_congr inst fun j _ hjlt hjT ↦ ?_
      have hfne : (⟨j, hjT⟩ : Fin T) ≠ jfin := fun heq ↦ by
        have hju : j = u + k := congr_arg Fin.val heq
        omega
      simp [X, hfne]
    have hsum : (∑ j ∈ Finset.Ico u (u + k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) =
        omega inst.breakpoints n := harr.sum_eq_omega (by omega)
    rw [hcongr, zero_add, hsum]
    have hXj : X ⟨u + k, hi'⟩ = inst.breakpoints.val τ := by simp [X, jfin]
    rw [hXj, inst.prodCostExt_of_nonneg _ (inst.breakpoints.val_nonneg τ),
      WithTop.coe_add, WithTop.coe_add]

/-- Lower bound for `fHat`: `f̂_{j, v}(N)` is at most the cost of any `B`-period schedule on
`[j, v)` with arrangement `N` ending at zero inventory (initial inventory `D(j, v) - ω(N)`). -/
theorem fHat_le_subCost {T m : ℕ} (inst : ELSPCInstance T m) {j v : ℕ} (hjv : j ≤ v)
    (hv : v ≤ T) {X : Fin T → ℝ} {N : ArrVec m} (h : IsArrOn inst.breakpoints j v X N) :
    fHat inst j v N ≤
      (subCost inst j v X (cumDemand inst.demand j v - omega inst.breakpoints N) : WithTop ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjv
  induction k generalizing j N with
  | zero =>
    have hj_eq : j = v := by omega
    subst hj_eq
    have hN0 : N = 0 := nu_eq_zero_iff.mp (by simpa using h.nu_eq)
    simp [hN0]
  | succ k ih =>
    have hjlt : j < v := by omega
    have hjT : j < T := by omega
    obtain ⟨h1, hnext⟩ := h.drop_left hjlt
    rw [fHat_step inst hjlt hv N]
    refine (Finset.inf_le (b := h.assign j) (by simp [h1])).trans ?_
    rw [subCost_succ_left inst hjlt hjT X (cumDemand inst.demand j v - omega inst.breakpoints N)]
    have hXj : X ⟨j, hjT⟩ = inst.breakpoints.val (h.assign j) := h.eq_val j le_rfl hjlt hjT
    have hinv_eq : cumDemand inst.demand j v - omega inst.breakpoints N + X ⟨j, hjT⟩ -
        inst.demand ⟨j, hjT⟩ =
        cumDemand inst.demand (j + 1) v - omega inst.breakpoints (N - basisVec (h.assign j)) := by
      rw [hXj, cumDemand_succ_left inst.demand hjlt hjT,
        ← omega_sub_basisVec_add inst.breakpoints h1]
      ring
    rw [hinv_eq, hXj, inst.prodCostExt_of_nonneg _ (inst.breakpoints.val_nonneg _)]
    have hih :=
      ih (j := j + 1) (N := N - basisVec (h.assign j)) (by omega) hnext (by omega)
    rw [WithTop.coe_add, WithTop.coe_add]
    have hrearr :
        (inst.prodCostReal ⟨j, hjT⟩ (inst.breakpoints.val (h.assign j)) : WithTop ℝ) +
        (inst.invCost ⟨j, hjT⟩ (cumDemand inst.demand (j + 1) v -
          omega inst.breakpoints (N - basisVec (h.assign j))) : WithTop ℝ) +
        (subCost inst (j + 1) v X (cumDemand inst.demand (j + 1) v -
          omega inst.breakpoints (N - basisVec (h.assign j))) : WithTop ℝ) =
        (subCost inst (j + 1) v X (cumDemand inst.demand (j + 1) v -
          omega inst.breakpoints (N - basisVec (h.assign j))) : WithTop ℝ) +
        (inst.prodCostReal ⟨j, hjT⟩ (inst.breakpoints.val (h.assign j)) : WithTop ℝ) +
        (inst.invCost ⟨j, hjT⟩ (cumDemand inst.demand (j + 1) v -
          omega inst.breakpoints (N - basisVec (h.assign j))) : WithTop ℝ) := by
      ac_rfl
    rw [hrearr]
    exact add_le_add_left (add_le_add_left hih _) _

/-- Achievability for `fHat`: for every `j ≤ v ≤ T` and `N ∈ Π_{v - j}`, there is a `B`-period
schedule on `[j, v)` realizing `f̂_{j, v}(N)`. -/
theorem exists_schedule_eq_fHat {T m : ℕ} (inst : ELSPCInstance T m) {j v : ℕ} (hjv : j ≤ v)
    (hv : v ≤ T) {N : ArrVec m} (hN : N ∈ PiK m (v - j)) :
    ∃ X : Fin T → ℝ, Nonempty (IsArrOn inst.breakpoints j v X N) ∧
      (∀ i : Fin T, 0 ≤ X i) ∧
      fHat inst j v N =
        (subCost inst j v X
          (cumDemand inst.demand j v - omega inst.breakpoints N) : WithTop ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjv
  induction k generalizing j N with
  | zero =>
    have hj_eq : j = v := by omega
    subst hj_eq
    have hN0 : N = 0 := nu_eq_zero_iff.mp (by have := mem_PiK.mp hN; omega)
    subst hN0
    refine ⟨fun _ ↦ 0, ⟨⟨fun _ ↦ 0, fun k h1 h2 _ ↦ by omega, fun τ ↦ by simp⟩⟩,
      fun _ ↦ le_rfl, by simp⟩
  | succ k ih =>
    have hjlt : j < v := by omega
    have hjT : j < T := by omega
    have hnu : nu N = k + 1 := by
      have := mem_PiK.mp hN; omega
    rw [fHat_step inst hjlt hv N]
    have hne : (Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ N τ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz : ∀ τ, N τ = 0 := fun τ ↦ by
        have hnot : τ ∉ Finset.univ.filter fun τ : Fin (m + 1) ↦ 1 ≤ N τ := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        omega
      have : nu N = 0 := by rw [nu_eq_sum]; simp [hz]
      omega
    obtain ⟨τ, hτmem, hτeq⟩ := exists_mem_eq_finset_inf hne _
    have h1 : 1 ≤ N τ := (Finset.mem_filter.mp hτmem).2
    have hNnext : N - basisVec τ ∈ PiK m (v - (j + 1)) := by
      rw [mem_PiK]
      have := nu_sub_basisVec_add_one h1
      omega
    obtain ⟨X₀, ⟨harr₀⟩, hnn₀, hcost₀⟩ :=
      ih (j := j + 1) (N := N - basisVec τ) (by omega) hNnext (by omega)
    let jfin : Fin T := ⟨j, hjT⟩
    let X : Fin T → ℝ := Function.update X₀ jfin (inst.breakpoints.val τ)
    have hnn : ∀ i : Fin T, 0 ≤ X i := by
      intro i
      by_cases hi : i = jfin
      · subst hi; simp [X, inst.breakpoints.val_nonneg]
      · simp [X, hi, hnn₀]
    have harr : IsArrOn inst.breakpoints j v X N :=
      { assign := fun i ↦ if i = j then τ else harr₀.assign i
        eq_val := fun i hij hiv hiT ↦ by
          by_cases hi : i = j
          · subst i
            have hfeq : (⟨j, hiT⟩ : Fin T) = jfin := rfl
            simp [X, hfeq]
          · have hfne : (⟨i, hiT⟩ : Fin T) ≠ jfin := fun heq ↦ hi (congr_arg Fin.val heq)
            simp [X, hi, hfne, harr₀.eq_val i (by omega) hiv hiT]
        hist := fun σ ↦ by
          have hico : Finset.Ico j v = insert j (Finset.Ico (j + 1) v) := by
            ext i; simp [Finset.mem_Ico]; omega
          have hnotmem : j ∉ Finset.Ico (j + 1) v := by simp
          rw [hico, Finset.filter_insert]
          have hflt : ((Finset.Ico (j + 1) v).filter
              fun i ↦ (if i = j then τ else harr₀.assign i) = σ) =
              (Finset.Ico (j + 1) v).filter fun i ↦ harr₀.assign i = σ := by
            refine Finset.filter_congr fun i hi ↦ ?_
            have hi' : i ≠ j := by have := (Finset.mem_Ico.mp hi).1; omega
            simp [hi']
          rw [hflt]
          have hnext_card := harr₀.hist σ
          by_cases hστ : τ = σ
          · subst hστ
            simp only [↓reduceIte]
            rw [Finset.card_insert_of_notMem (by simp [hnotmem]), hnext_card]
            simp only [Pi.sub_apply, basisVec_self]
            omega
          · simp only [↓reduceIte, hστ]
            rw [hnext_card]
            simp only [Pi.sub_apply, basisVec_of_ne (Ne.symm hστ), Nat.sub_zero] }
    refine ⟨X, ⟨harr⟩, hnn, ?_⟩
    rw [hτeq, hcost₀,
      subCost_succ_left inst hjlt hjT X (cumDemand inst.demand j v - omega inst.breakpoints N)]
    have hXj : X ⟨j, hjT⟩ = inst.breakpoints.val τ := by simp [X, jfin]
    have hinv_eq : cumDemand inst.demand j v - omega inst.breakpoints N + X ⟨j, hjT⟩ -
        inst.demand ⟨j, hjT⟩ =
        cumDemand inst.demand (j + 1) v - omega inst.breakpoints (N - basisVec τ) := by
      rw [hXj, cumDemand_succ_left inst.demand hjlt hjT,
        ← omega_sub_basisVec_add inst.breakpoints h1]
      ring
    have hcongr : subCost inst (j + 1) v X
        (cumDemand inst.demand (j + 1) v - omega inst.breakpoints (N - basisVec τ)) =
        subCost inst (j + 1) v X₀
          (cumDemand inst.demand (j + 1) v - omega inst.breakpoints (N - basisVec τ)) := by
      refine subCost_congr inst fun i hi _ hiT ↦ ?_
      have hfne : (⟨i, hiT⟩ : Fin T) ≠ jfin := fun heq ↦ by
        have hij : i = j := congr_arg Fin.val heq
        omega
      simp [X, hfne]
    rw [hinv_eq, hXj, hcongr, inst.prodCostExt_of_nonneg _ (inst.breakpoints.val_nonneg τ),
      WithTop.coe_add, WithTop.coe_add]
    ac_rfl

/-! ### Block Cost `φ`, `ψ`, and Global DP `Ψ` (Eqs. (5), (11), (12)) -/

/-- Block cost function `φ_{u, t, v}(n; N)` for consecutive regeneration points `u < v`,
designated fractional period `t ∈ [u, v)`, prefix arrangement `n`, and suffix arrangement `N`
(Eq. (11), `main.tex:310-314`). -/
noncomputable def phi {T m : ℕ} (inst : ELSPCInstance T m) (u t v : ℕ)
    (n N : ArrVec m) : WithTop ℝ :=
  if ht : t < T then
    fBar inst u t n +
    inst.prodCostExt ⟨t, ht⟩
      (cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N) +
    (inst.invCost ⟨t, ht⟩
      (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) : WithTop ℝ) +
    fHat inst (t + 1) v N
  else ⊤

/-- Evaluation of `phi inst u t v n N` for `t < T` (Eq. (11)). -/
theorem phi_of_lt {T m : ℕ} (inst : ELSPCInstance T m) {u t v : ℕ} (ht : t < T)
    (n N : ArrVec m) :
    phi inst u t v n N =
      fBar inst u t n +
      inst.prodCostExt ⟨t, ht⟩
        (cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N) +
      (inst.invCost ⟨t, ht⟩
        (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) : WithTop ℝ) +
      fHat inst (t + 1) v N := by
  simp [phi, ht]

/-- Minimal block cost `ψ_{u, v}` over `[u, v)` with at most one fractional period
(Eq. (12), `main.tex:320`). -/
noncomputable def psi {T m : ℕ} (inst : ELSPCInstance T m) (u v : ℕ) : WithTop ℝ :=
  (Finset.Ico u v).inf fun t ↦
    (PiK m (t - u)).inf fun n ↦
      (PiK m (v - (t + 1))).inf fun N ↦ phi inst u t v n N

/-- Equation lemma for `psi inst u v` (Eq. (12)). -/
theorem psi_eq_inf {T m : ℕ} (inst : ELSPCInstance T m) (u v : ℕ) :
    psi inst u v =
      (Finset.Ico u v).inf fun t ↦
        (PiK m (t - u)).inf fun n ↦
          (PiK m (v - (t + 1))).inf fun N ↦ phi inst u t v n N := by
  rfl

/-- `psi inst u v ≤ phi inst u t v n N` for any valid `t ∈ [u, v)`, `n ∈ Π_{t-u}`, `N ∈ Π_{v-t-1}`.
-/
theorem psi_le_phi {T m : ℕ} (inst : ELSPCInstance T m) {u t v : ℕ}
    (ht : t ∈ Finset.Ico u v) {n N : ArrVec m}
    (hn : n ∈ PiK m (t - u)) (hN : N ∈ PiK m (v - (t + 1))) :
    psi inst u v ≤ phi inst u t v n N :=
  (Finset.inf_le ht).trans ((Finset.inf_le hn).trans (Finset.inf_le hN))

/-- Helper defining `Ψ_{T - k}` by recursion on `k = T - u` (Eq. (5), `main.tex:232-234`). -/
noncomputable def PsiRem {T m : ℕ} (inst : ELSPCInstance T m) : ℕ → WithTop ℝ
  | 0 => (0 : ℝ)
  | k + 1 =>
    if k + 1 ≤ T then
      (Finset.Ioc (T - (k + 1)) T).attach.inf fun v ↦
        psi inst (T - (k + 1)) v.val + PsiRem inst (T - v.val)
    else ⊤
termination_by k => k
decreasing_by
  have hv' := (Finset.mem_Ioc.mp v.property).1
  omega

/-- Optimal suffix cost `Ψ_u` over `[u, T)` starting from regeneration point `u` (Eq. (5)). -/
noncomputable def Psi {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ :=
  if u ≤ T then PsiRem inst (T - u) else ⊤

/-- Boundary condition: `Ψ_T = 0`. -/
@[simp]
theorem Psi_top {T m : ℕ} (inst : ELSPCInstance T m) : Psi inst T = (0 : ℝ) := by
  simp [Psi, PsiRem]

/-- Recurrence Eq. (5): for `u < T`, `Ψ_u = min_{u < v ≤ T} (ψ_{u, v} + Ψ_v)`. -/
theorem Psi_step {T m : ℕ} (inst : ELSPCInstance T m) {u : ℕ} (hu : u < T) :
    Psi inst u = (Finset.Ioc u T).inf fun v ↦ psi inst u v + Psi inst v := by
  have hsub : T - u = (T - (u + 1)) + 1 := by omega
  have hu_eq : T - ((T - (u + 1)) + 1) = u := by omega
  have hatt : (Finset.Ioc u T).attach.inf (fun v ↦ psi inst u v.val + Psi inst v.val) =
      (Finset.Ioc u T).inf (fun v ↦ psi inst u v + Psi inst v) :=
    Finset.inf_attach (s := Finset.Ioc u T) (f := fun v ↦ psi inst u v + Psi inst v)
  rw [← hatt]
  conv_lhs =>
    rw [Psi]
    simp only [show u ≤ T by omega, ↓reduceIte]
    rw [hsub, PsiRem]
    simp only [show (T - (u + 1)) + 1 ≤ T by omega, ↓reduceIte]
    rw [hu_eq]
  refine Finset.inf_congr rfl fun v _ ↦ ?_
  have hvT : v.val ≤ T := (Finset.mem_Ioc.mp v.property).2
  simp [Psi, hvT]

/-- Lower bound for `psi`: any schedule on `[u, v)` (`u < v ≤ T`) with `I_u = I_v = 0`, `X ≥ 0`,
and at most one fractional period in `[u, v)` has cost at least `ψ_{u, v}`. -/
theorem psi_le_subCost_of_atMostOne {T m : ℕ} (inst : ELSPCInstance T m) {u v : ℕ} (huv : u < v)
    (hv : v ≤ T) {X : Fin T → ℝ} (hnn : ∀ k : ℕ, u ≤ k → k < v → ∀ hk : k < T, 0 ≤ X ⟨k, hk⟩)
    (hbal : (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      cumDemand inst.demand u v)
    (hat1 : ∀ j₁ j₂ : Fin T, u ≤ j₁.val → j₁.val < v → u ≤ j₂.val → j₂.val < v →
      IsFractionalPeriod inst.breakpoints X j₁ →
      IsFractionalPeriod inst.breakpoints X j₂ → j₁ = j₂) :
    psi inst u v ≤ (subCost inst u v X 0 : WithTop ℝ) := by
  classical
  -- Choose t ∈ [u, v): the unique fractional period if one exists, otherwise u
  have hex_t : ∃ t ∈ Finset.Ico u v,
      ∀ k : ℕ, u ≤ k → k < v → k ≠ t → ∀ hk : k < T,
        IsBreakpointPeriod inst.breakpoints X ⟨k, hk⟩ := by
    by_cases hfrac : ∃ j : Fin T, u ≤ j.val ∧ j.val < v ∧ IsFractionalPeriod inst.breakpoints X j
    · rcases hfrac with ⟨j, hju, hjv, hfj⟩
      refine ⟨j.val, Finset.mem_Ico.mpr ⟨hju, hjv⟩, fun k hku hkv hkne hkT ↦ ?_⟩
      rcases isBreakpointPeriod_or_isFractionalPeriod inst.breakpoints (hnn k hku hkv hkT)
        with hbp | hfk
      · exact hbp
      · exfalso
        exact hkne (congr_arg Fin.val (hat1 ⟨k, hkT⟩ j hku hkv hju hjv hfk hfj))
    · push Not at hfrac
      refine ⟨u, Finset.mem_Ico.mpr ⟨le_rfl, huv⟩, fun k hku hkv _ hkT ↦ ?_⟩
      rcases isBreakpointPeriod_or_isFractionalPeriod inst.breakpoints (hnn k hku hkv hkT)
        with hbp | hfk
      · exact hbp
      · exact absurd hfk (hfrac ⟨k, hkT⟩ hku hkv)
  rcases hex_t with ⟨t, htmem, hbp_other⟩
  have ht_bounds := Finset.mem_Ico.mp htmem
  have htT : t < T := by omega
  obtain ⟨n, hnPi, ⟨harr_n⟩⟩ := exists_isArrOn_of_breakpoints inst.breakpoints (u := u) (v := t)
    (by omega) (fun k hku hkt hkT ↦ hbp_other k hku (by omega) (by omega) hkT)
  obtain ⟨N, hNPi, ⟨harr_N⟩⟩ := exists_isArrOn_of_breakpoints inst.breakpoints (u := t + 1) (v := v)
    hv (fun k hkt hkv hkT ↦ hbp_other k (by omega) hkv (by omega) hkT)
  have hle_phi : psi inst u v ≤ phi inst u t v n N :=
    (Finset.inf_le htmem).trans ((Finset.inf_le hnPi).trans (Finset.inf_le hNPi))
  refine hle_phi.trans ?_
  -- Decompose subCost inst u v X 0 at t and t + 1
  rw [subCost_split inst ht_bounds.1 (by omega : t ≤ v) X 0,
    subCost_succ_left inst ht_bounds.2 htT X]
  have hsum_n : (∑ k ∈ Finset.Ico u t, if hk : k < T then X ⟨k, hk⟩ else 0) =
      omega inst.breakpoints n := harr_n.sum_eq_omega (by omega)
  have hsum_N : (∑ k ∈ Finset.Ico (t + 1) v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      omega inst.breakpoints N := harr_N.sum_eq_omega hv
  have hsum_split : (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      omega inst.breakpoints n + X ⟨t, htT⟩ + omega inst.breakpoints N := by
    rw [← Finset.sum_Ico_consecutive _ ht_bounds.1 (by omega : t ≤ v),
      Finset.sum_eq_sum_Ico_succ_bot ht_bounds.2, hsum_n, hsum_N]
    simp only [htT, ↓reduceDIte]
    ring
  have hXt : X ⟨t, htT⟩ =
      cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N := by
    linarith
  have hIt : 0 + (∑ k ∈ Finset.Ico u t, if hk : k < T then X ⟨k, hk⟩ else 0) -
      cumDemand inst.demand u t + X ⟨t, htT⟩ - inst.demand ⟨t, htT⟩ =
      cumDemand inst.demand (t + 1) v - omega inst.breakpoints N := by
    rw [zero_add, hsum_n, hXt,
      ← cumDemand_add inst.demand ht_bounds.1 (by omega : t ≤ v),
      cumDemand_succ_left inst.demand ht_bounds.2 htT]
    ring
  rw [hIt, phi_of_lt inst htT, ← hXt,
    inst.prodCostExt_of_nonneg _ (hnn t ht_bounds.1 ht_bounds.2 htT)]
  have hbar := fBar_le_subCost inst ht_bounds.1 (by omega) harr_n
  have hhat := fHat_le_subCost inst (by omega) hv harr_N
  rw [WithTop.coe_add, WithTop.coe_add, WithTop.coe_add]
  have hrearr :
      (subCost inst u t X 0 : WithTop ℝ) +
      ((inst.prodCostReal ⟨t, htT⟩ (X ⟨t, htT⟩) : WithTop ℝ) +
        (inst.invCost ⟨t, htT⟩ (cumDemand inst.demand (t + 1) v -
          omega inst.breakpoints N) : WithTop ℝ) +
        (subCost inst (t + 1) v X (cumDemand inst.demand (t + 1) v -
          omega inst.breakpoints N) : WithTop ℝ)) =
      ((subCost inst u t X 0 : WithTop ℝ) +
        (inst.prodCostReal ⟨t, htT⟩ (X ⟨t, htT⟩) : WithTop ℝ) +
        (inst.invCost ⟨t, htT⟩ (cumDemand inst.demand (t + 1) v -
          omega inst.breakpoints N) : WithTop ℝ)) +
      (subCost inst (t + 1) v X (cumDemand inst.demand (t + 1) v -
        omega inst.breakpoints N) : WithTop ℝ) := by ac_rfl
  rw [hrearr]
  exact add_le_add (add_le_add_left (add_le_add_left hbar _) _) hhat

/-- Achievability for `psi`: if `ψ_{u, v} = (c : ℝ)` (`v ≤ T`), there is a nonnegative
schedule on `[u, v)` with total production `D(u, v)` and sub-horizon cost `c`. -/
theorem exists_schedule_eq_psi {T m : ℕ} (inst : ELSPCInstance T m) {u v : ℕ}
    (hv : v ≤ T) {c : ℝ} (hpsi : psi inst u v = (c : WithTop ℝ)) :
    ∃ X : Fin T → ℝ, (∀ j : Fin T, 0 ≤ X j) ∧
      (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) = cumDemand inst.demand u v ∧
      subCost inst u v X 0 = c := by
  obtain ⟨t, htmem, ht_eq⟩ := exists_mem_eq_coe_of_inf_eq_coe hpsi
  obtain ⟨n, hnPi, hn_eq⟩ := exists_mem_eq_coe_of_inf_eq_coe ht_eq
  obtain ⟨N, hNPi, hN_eq⟩ := exists_mem_eq_coe_of_inf_eq_coe hn_eq
  have ht_bounds := Finset.mem_Ico.mp htmem
  have htT : t < T := by omega
  rw [phi_of_lt inst htT] at hN_eq
  obtain ⟨X₁, ⟨harr₁⟩, hnn₁, hbar_eq⟩ :=
    exists_schedule_eq_fBar inst ht_bounds.1 (by omega) hnPi
  obtain ⟨X₂, ⟨harr₂⟩, hnn₂, hhat_eq⟩ :=
    exists_schedule_eq_fHat inst (by omega) hv hNPi
  let xt : ℝ := cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N
  have hxt_nn : 0 ≤ xt := by
    by_contra hneg
    push Not at hneg
    rw [inst.prodCostExt_of_neg _ hneg] at hN_eq
    simp at hN_eq
  let X : Fin T → ℝ := fun j ↦
    if j.val < t then X₁ j else if j.val = t then xt else X₂ j
  have hnn : ∀ j : Fin T, 0 ≤ X j := fun j ↦ by
    simp only [X]; split_ifs
    · exact hnn₁ j
    · exact hxt_nn
    · exact hnn₂ j
  have hsum_n : (∑ k ∈ Finset.Ico u t, if hk : k < T then X ⟨k, hk⟩ else 0) =
      omega inst.breakpoints n := by
    have heq : (∑ k ∈ Finset.Ico u t, if hk : k < T then X ⟨k, hk⟩ else 0) =
        ∑ k ∈ Finset.Ico u t, if hk : k < T then X₁ ⟨k, hk⟩ else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < t := (Finset.mem_Ico.mp hk).2
      split_ifs with hkT
      · simp [X, hklt]
      · rfl
    rw [heq, harr₁.sum_eq_omega (by omega)]
  have hsum_N : (∑ k ∈ Finset.Ico (t + 1) v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      omega inst.breakpoints N := by
    have heq : (∑ k ∈ Finset.Ico (t + 1) v, if hk : k < T then X ⟨k, hk⟩ else 0) =
        ∑ k ∈ Finset.Ico (t + 1) v, if hk : k < T then X₂ ⟨k, hk⟩ else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkgt : t < k := (Finset.mem_Ico.mp hk).1
      split_ifs with hkT
      · simp [X, show ¬ k < t by omega, show k ≠ t by omega]
      · rfl
    rw [heq, harr₂.sum_eq_omega hv]
  have hbal : (∑ k ∈ Finset.Ico u v, if hk : k < T then X ⟨k, hk⟩ else 0) =
      cumDemand inst.demand u v := by
    rw [← Finset.sum_Ico_consecutive _ ht_bounds.1 (by omega : t ≤ v),
      Finset.sum_eq_sum_Ico_succ_bot ht_bounds.2, hsum_n, hsum_N]
    simp only [htT, ↓reduceDIte, X, lt_irrefl, ↓reduceIte, xt]
    ring
  refine ⟨X, hnn, hbal, ?_⟩
  rw [subCost_split inst ht_bounds.1 (by omega : t ≤ v) X 0,
    subCost_succ_left inst ht_bounds.2 htT X]
  have hXt_eq : X ⟨t, htT⟩ = xt := by simp [X]
  have hIt : 0 + (∑ k ∈ Finset.Ico u t, if hk : k < T then X ⟨k, hk⟩ else 0) -
      cumDemand inst.demand u t + X ⟨t, htT⟩ - inst.demand ⟨t, htT⟩ =
      cumDemand inst.demand (t + 1) v - omega inst.breakpoints N := by
    rw [zero_add, hsum_n, hXt_eq]
    simp only [xt]
    rw [← cumDemand_add inst.demand ht_bounds.1 (by omega : t ≤ v),
      cumDemand_succ_left inst.demand ht_bounds.2 htT]
    ring
  have hc1 : subCost inst u t X 0 = subCost inst u t X₁ 0 :=
    subCost_congr inst fun k _ hkt hkT ↦ by simp [X, hkt]
  have hc2 : subCost inst (t + 1) v X
      (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) =
      subCost inst (t + 1) v X₂
        (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) :=
    subCost_congr inst fun k hkt _ hkT ↦ by
      simp [X, show ¬ k < t by omega, show k ≠ t by omega]
  rw [hIt, hXt_eq, hc1, hc2]
  rw [hbar_eq, hhat_eq, inst.prodCostExt_of_nonneg _ hxt_nn] at hN_eq
  have hcast : ((subCost inst u t X₁ 0 + inst.prodCostReal ⟨t, htT⟩ xt +
      inst.invCost ⟨t, htT⟩ (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) +
      subCost inst (t + 1) v X₂
        (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) : ℝ) : WithTop ℝ) =
      (c : WithTop ℝ) := by
    simpa only [WithTop.coe_add] using hN_eq
  have hreal := WithTop.coe_injective hcast
  linarith

/-- Soundness of `DP₁`: for any feasible schedule `X` satisfying Swoveland's property
(`HasAtMostOneFractionalBetweenRegen`), `Ψ_u ≤ subCost u T X 0` at every regeneration point `u`. -/
theorem Psi_le_subCost_of_hasAtMostOne {T m : ℕ} (inst : ELSPCInstance T m) {X : Fin T → ℝ}
    (hfeas : FeasibleSchedule inst.demand X)
    (hat1 : HasAtMostOneFractionalBetweenRegen inst X) :
    ∀ k : ℕ, k ≤ T → inventory inst.demand X (T - k) = 0 →
      Psi inst (T - k) ≤ (subCost inst (T - k) T X 0 : WithTop ℝ) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkT hIu
    by_cases hk0 : k = 0
    · subst hk0; simp
    · let u := T - k
      have huT : u < T := by omega
      -- Pick the first regeneration point v ∈ (u, T]
      have hex : ∃ v, u < v ∧ v ≤ T ∧ inventory inst.demand X v = 0 :=
        ⟨T, huT, le_rfl, hfeas.terminal_zero⟩
      let v := Nat.find hex
      have hv_spec : u < v ∧ v ≤ T ∧ inventory inst.demand X v = 0 := Nat.find_spec hex
      have hcon : ConsecutiveRegen inst.demand X u v :=
        { lt := hv_spec.1
          le_top := hv_spec.2.1
          inv_left := hIu
          inv_right := hv_spec.2.2
          inv_ne_zero := fun w huw hwv hIw ↦
            Nat.find_min hex hwv ⟨huw, by omega, hIw⟩ }
      have hbal : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) =
          cumDemand inst.demand u v := by
        have hsub := inventory_sub inst.demand X (le_of_lt hv_spec.1)
        rw [hIu, hv_spec.2.2] at hsub
        linarith
      have hpsi_le : psi inst u v ≤ (subCost inst u v X 0 : WithTop ℝ) :=
        psi_le_subCost_of_atMostOne inst hv_spec.1 hv_spec.2.1
          (fun j _ _ hjT ↦ hfeas.nonneg ⟨j, hjT⟩) hbal (hat1.unique u v hcon)
      have hv_lt : T - v < k := by omega
      have hv_eq : T - (T - v) = v := by omega
      have hPsi_v : Psi inst v ≤ (subCost inst v T X 0 : WithTop ℝ) := by
        have h1 := ih (T - v) hv_lt (by omega) (by rw [hv_eq]; exact hv_spec.2.2)
        rwa [hv_eq] at h1
      rw [Psi_step inst huT]
      refine (Finset.inf_le (b := v) (Finset.mem_Ioc.mpr ⟨hv_spec.1, hv_spec.2.1⟩)).trans ?_
      rw [subCost_split inst (le_of_lt hv_spec.1) hv_spec.2.1 X 0, zero_add, hbal, sub_self,
        WithTop.coe_add]
      exact add_le_add hpsi_le hPsi_v

/-- Achievability for `DP₁`: if `Ψ_u = (c : ℝ)` (`u ≤ T`), there exists a nonnegative schedule on
`[u, T)` with total production `D(u, T)` and cost `c`. -/
theorem exists_schedule_eq_Psi {T m : ℕ} (inst : ELSPCInstance T m) :
    ∀ k : ℕ, k ≤ T → ∀ c : ℝ, Psi inst (T - k) = (c : WithTop ℝ) →
      ∃ X : Fin T → ℝ, (∀ j : Fin T, 0 ≤ X j) ∧
        (∑ j ∈ Finset.Ico (T - k) T, if hj : j < T then X ⟨j, hj⟩ else 0) =
          cumDemand inst.demand (T - k) T ∧
        subCost inst (T - k) T X 0 = c := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkT c hPsi
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, Psi_top] at hPsi
      have hc0 : c = 0 := (WithTop.coe_injective hPsi).symm
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp, by simp [hc0]⟩
    · let u := T - k
      have huT : u < T := by omega
      rw [Psi_step inst huT] at hPsi
      obtain ⟨v, hvmem, hv_eq⟩ := exists_mem_eq_coe_of_inf_eq_coe hPsi
      have hv_bounds := Finset.mem_Ioc.mp hvmem
      obtain ⟨c₁, c₂, hpsi_eq, hPsi_v_eq, hc_sum⟩ := withTop_add_eq_coe_iff.mp hv_eq
      obtain ⟨X₁, hnn₁, hbal₁, hcost₁⟩ :=
        exists_schedule_eq_psi inst hv_bounds.2 hpsi_eq
      have hv_lt : T - v < k := by omega
      have hv_eq' : T - (T - v) = v := by omega
      obtain ⟨X₂, hnn₂, hbal₂, hcost₂⟩ :=
        ih (T - v) hv_lt (by omega) c₂ (hv_eq'.symm ▸ hPsi_v_eq)
      rw [hv_eq'] at hbal₂ hcost₂
      let X : Fin T → ℝ := fun j ↦ if j.val < v then X₁ j else X₂ j
      have hnn : ∀ j : Fin T, 0 ≤ X j := fun j ↦ by
        simp only [X]; split_ifs
        · exact hnn₁ j
        · exact hnn₂ j
      have hsum1 : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) =
          cumDemand inst.demand u v := by
        rw [← hbal₁]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjv : j < v := (Finset.mem_Ico.mp hj).2
        split_ifs with hjT
        · simp [X, hjv]
        · rfl
      have hsum2 : (∑ j ∈ Finset.Ico v T, if hj : j < T then X ⟨j, hj⟩ else 0) =
          cumDemand inst.demand v T := by
        rw [← hbal₂]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjv : v ≤ j := (Finset.mem_Ico.mp hj).1
        split_ifs with hjT
        · simp [X, show ¬ j < v by omega]
        · rfl
      have hbal : (∑ j ∈ Finset.Ico u T, if hj : j < T then X ⟨j, hj⟩ else 0) =
          cumDemand inst.demand u T := by
        rw [← Finset.sum_Ico_consecutive _ (le_of_lt hv_bounds.1) hv_bounds.2,
          hsum1, hsum2, cumDemand_add inst.demand (le_of_lt hv_bounds.1) hv_bounds.2]
      refine ⟨X, hnn, hbal, ?_⟩
      rw [subCost_split inst (le_of_lt hv_bounds.1) hv_bounds.2 X 0, zero_add, hsum1, sub_self]
      have hc1 : subCost inst u v X 0 = subCost inst u v X₁ 0 :=
        subCost_congr inst fun j _ hjv hjT ↦ by simp [X, hjv]
      have hc2 : subCost inst v T X 0 = subCost inst v T X₂ 0 :=
        subCost_congr inst fun j hjv _ hjT ↦ by simp [X, show ¬ j < v by omega]
      rw [hc1, hc2, hcost₁, hcost₂, hc_sum]

/-- **Optimality of `DP₁` (Section 4 of `arXiv:2403.16314`)**:
For any ELS-PC instance with nonnegative total demand and lower semicontinuous production costs
at every breakpoint, `Ψ_0` equals the exact optimal cost of the mathematical program (1)–(4). -/
theorem Psi_zero_eq_optimal {T m : ℕ} (inst : ELSPCInstance T m)
    (hD : 0 ≤ ∑ j : Fin T, inst.demand j)
    (hlsc : inst.IsLowerSemicontAtBreakpoints) :
    ∀ Xstar : Fin T → ℝ, IsOptimalSchedule inst Xstar →
      Psi inst 0 = (totalCost inst Xstar : WithTop ℝ) := by
  intro Xstar hXstar
  obtain ⟨X, hXopt, hat1⟩ := swoveland_lemma inst hD hlsc
  have hcost_eq : totalCost inst X = totalCost inst Xstar :=
    le_antisymm (hXopt.cost_le Xstar hXstar.feasible) (hXstar.cost_le X hXopt.feasible)
  have hle : Psi inst 0 ≤ (totalCost inst X : WithTop ℝ) := by
    have h0 := Psi_le_subCost_of_hasAtMostOne inst hXopt.feasible hat1 T le_rfl
      (by simp [inventory_zero])
    simpa [subCost_zero_top] using h0
  cases hPsi : Psi inst 0 with
  | top =>
    rw [hPsi] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  | coe c =>
    have hc_le : c ≤ totalCost inst X := WithTop.coe_le_coe.mp (hPsi ▸ hle)
    obtain ⟨Y, hnnY, hbalY, hcostY⟩ := exists_schedule_eq_Psi inst T le_rfl c (by simpa using hPsi)
    have hYfeas : FeasibleSchedule inst.demand Y := by
      rw [feasibleSchedule_iff]
      refine ⟨hnnY, ?_⟩
      have hbal' : (∑ j ∈ Finset.Ico 0 T, if hj : j < T then Y ⟨j, hj⟩ else 0) =
          ∑ j : Fin T, Y j := by
        rw [Nat.Ico_zero_eq_range,
          ← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < T then Y ⟨j, hj⟩ else 0) T]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      rw [Nat.sub_self] at hbalY
      rw [← hbal', ← cumDemand_zero_top]
      exact hbalY
    have hopt_le : totalCost inst X ≤ c := by
      rw [← hcostY, Nat.sub_self, subCost_zero_top]
      exact hXopt.cost_le Y hYfeas
    have heq : c = totalCost inst Xstar := by linarith
    rw [heq]

end Papers.arxiv_2403_16314

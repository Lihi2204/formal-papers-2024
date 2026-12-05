module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.Switching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3.2 and 3.3: ONUM and OOIC Applications

This module formalizes Sections 3.2 and 3.3 (Equations (6)–(7) and Corollaries 9–10) from
Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under standard Lean axioms. Section 5
(`CoveringLP`) is formalized separately in `CoveringLP.lean`.

## Source correspondence

* Section 3.2, Equation (6), Corollary 9 (`arXiv_applications.tex:109–131`):
  `ONUMInstance.edgeCard`, `ONUMInstance.edgeEquiv`, `ONUMInstance.toPackingProblem`,
  `ONUMInstance.isFeasible_toPackingProblem_iff`, `onum_switchingSol_horizon_eq_of_req_prefix_eq`,
  `cor_online_network_utility_maximization`.
* Section 3.3, Equation (7), Corollary 10 (`arXiv_applications.tex:133–154`):
  `satFun`, `concaveOn_satFun`, `monotoneOn_satFun`, `OOICInstance.ooicRawObj`,
  `OOICInstance.ooicObj`, `OOICInstance.toPackingProblem`,
  `OOICInstance.isFeasible_toPackingProblem_iff`, `concave_le_derivWithin_zero_mul`,
  `one_le_derivWithin_zero_mul_div_of_concave`, `OOICInstance.ooicEta`,
  `ooic_switchingSol_horizon_eq_of_prefix_eq`, `cor_online_inventory_optimization`,
  `cor_online_inventory_optimization_raw`.
* Nonlinear concrete witnesses: `benchmarkONUM`, `benchmarkOOIC`, `applications_nonvacuous`.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

/-! ### Concave and Monotone Separable Sum Helpers -/

/-- Any separable sum `sum_j g_j(x_j)` of univariate functions concave on `[0, ∞)` is concave on
`Set.Ici (0 : Fin n → ℝ)`. -/
theorem concaveOn_sum_pi {n : ℕ} (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, ConcaveOn ℝ (Set.Ici (0 : ℝ)) (g j)) :
    ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) (fun x : Fin n → ℝ => ∑ j : Fin n, g j (x j)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (Set.mem_Ici.mp hx j)) (mul_nonneg hb (Set.mem_Ici.mp hy j))
  · intro x hx y hy a b ha hb hab
    dsimp only
    simp_rw [smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    exact (hg j).2 (Set.mem_Ici.mp hx j) (Set.mem_Ici.mp hy j) ha hb hab

/-- Any separable sum `sum_j g_j(x_j)` of univariate functions monotone on `[0, ∞)` is monotone on
`Set.Ici (0 : Fin n → ℝ)`. -/
theorem monotoneOn_sum_pi {n : ℕ} (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, MonotoneOn (g j) (Set.Ici (0 : ℝ))) :
    MonotoneOn (fun x : Fin n → ℝ => ∑ j : Fin n, g j (x j)) (Set.Ici (0 : Fin n → ℝ)) := by
  intro x hx y hy hxy
  refine sum_le_sum fun j _ => ?_
  exact hg j (Set.mem_Ici.mp hx j) (Set.mem_Ici.mp hy j) (hxy j)

/-! ### Section 3.2: Online Network Utility Maximization (ONUM) -/

namespace ONUMInstance

variable {V : Type*} {n : ℕ}

/-- Number of edges of a finite `RoutingGraph V`. -/
noncomputable def edgeCard (G : RoutingGraph V) : ℕ :=
  Nat.card G.Edge

/-- Canonical `Fin` indexing of edges of `G`. -/
noncomputable def edgeEquiv [Finite V] (G : RoutingGraph V) : G.Edge ≃ Fin (edgeCard G) :=
  Finite.equivFin G.Edge

/-- Total network utility objective `sum_{j=1}^n g_j(x_j)` (Equation (6)). -/
def onumObj (I : ONUMInstance V n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, I.g j (x j)

theorem onumObj_def (I : ONUMInstance V n) (x : Fin n → ℝ) :
    I.onumObj x = ∑ j : Fin n, I.g j (x j) := by
  unfold onumObj
  rfl

@[simp, grind =]
theorem onumObj_zero (I : ONUMInstance V n) : I.onumObj 0 = 0 := by
  simp [onumObj, I.g_zero]

theorem concaveOn_onumObj (I : ONUMInstance V n) :
    ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) I.onumObj :=
  concaveOn_sum_pi I.g I.g_concave

theorem monotoneOn_onumObj (I : ONUMInstance V n) :
    MonotoneOn I.onumObj (Set.Ici (0 : Fin n → ℝ)) :=
  monotoneOn_sum_pi I.g I.g_mono

/-- Constraint matrix of the ONUM packing problem with `n + edgeCard I.G` rows (`Sum.inl i` for
`x_i <= b_i` and `Sum.inr eIdx` for unit edge capacity `sum_{j : e in P_j} x_j <= 1`). -/
noncomputable def constraintMatrix [Finite V] (I : ONUMInstance V n) :
    Matrix (Fin (n + edgeCard I.G)) (Fin n) ℝ :=
  have := Classical.propDecidable
  fun row j =>
    match finSumFinEquiv.symm row with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr eIdx => if I.G.memEdge ((edgeEquiv I.G).symm eIdx) (I.path j) then 1 else 0

/-- Capacity vector of the ONUM packing problem: `b_i` on request rows and `1` on edge rows. -/
noncomputable def capacityVec (I : ONUMInstance V n) : Fin (n + edgeCard I.G) → ℝ :=
  fun row =>
    match finSumFinEquiv.symm row with
    | Sum.inl i => I.budget i
    | Sum.inr _ => 1

theorem constraintMatrix_inl [Finite V] (I : ONUMInstance V n)
    (i j : Fin n) :
    I.constraintMatrix (finSumFinEquiv (Sum.inl i)) j = if i = j then 1 else 0 := by
  classical
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> simp_all

theorem constraintMatrix_inr [Finite V] (I : ONUMInstance V n)
    (eIdx : Fin (edgeCard I.G)) (j : Fin n) :
    I.constraintMatrix (finSumFinEquiv (Sum.inr eIdx)) j =
      @ite ℝ (I.G.memEdge ((edgeEquiv I.G).symm eIdx) (I.path j))
        (Classical.propDecidable _) 1 0 := by
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]

theorem capacityVec_inl (I : ONUMInstance V n) (i : Fin n) :
    I.capacityVec (finSumFinEquiv (Sum.inl i)) = I.budget i := by
  dsimp only [capacityVec]
  rw [Equiv.symm_apply_apply]

theorem capacityVec_inr (I : ONUMInstance V n) (eIdx : Fin (edgeCard I.G)) :
    I.capacityVec (finSumFinEquiv (Sum.inr eIdx)) = 1 := by
  dsimp only [capacityVec]
  rw [Equiv.symm_apply_apply]

theorem constraintMatrix_nonneg [Finite V] (I : ONUMInstance V n)
    (row : Fin (n + edgeCard I.G)) (j : Fin n) : 0 ≤ I.constraintMatrix row j := by
  classical
  dsimp [constraintMatrix]
  cases finSumFinEquiv.symm row with
  | inl i => dsimp only; split_ifs <;> norm_num
  | inr eIdx => dsimp only; split_ifs <;> norm_num

theorem capacityVec_pos (I : ONUMInstance V n) (row : Fin (n + edgeCard I.G)) :
    0 < I.capacityVec row := by
  dsimp [capacityVec]
  cases finSumFinEquiv.symm row with
  | inl i => exact I.budget_pos i
  | inr _ => exact zero_lt_one

/-- Canonical embedding of `I : ONUMInstance V n` as a `PackingProblem (n + edgeCard I.G) n`. -/
noncomputable def toPackingProblem [Finite V] (I : ONUMInstance V n) :
    PackingProblem (n + edgeCard I.G) n where
  A := I.constraintMatrix
  b := I.capacityVec
  f := I.onumObj
  A_nonneg := I.constraintMatrix_nonneg
  b_pos := I.capacityVec_pos
  f_concave := I.concaveOn_onumObj
  f_mono := I.monotoneOn_onumObj
  f_zero := I.onumObj_zero

@[simp]
theorem toPackingProblem_A [Finite V] (I : ONUMInstance V n) :
    I.toPackingProblem.A = I.constraintMatrix := by
  unfold toPackingProblem
  rfl

@[simp]
theorem toPackingProblem_b [Finite V] (I : ONUMInstance V n) :
    I.toPackingProblem.b = I.capacityVec := by
  unfold toPackingProblem
  rfl

@[simp]
theorem toPackingProblem_f [Finite V] (I : ONUMInstance V n) :
    I.toPackingProblem.f = I.onumObj := by
  unfold toPackingProblem
  rfl

theorem mulVec_constraintMatrix_inl [Finite V] (I : ONUMInstance V n)
    (x : Fin n → ℝ) (i : Fin n) :
    (I.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inl i)) = x i := by
  classical
  change (∑ j : Fin n, I.constraintMatrix (finSumFinEquiv (Sum.inl i)) j * x j) = x i
  simp only [constraintMatrix_inl, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem mulVec_constraintMatrix_inr [Finite V] (I : ONUMInstance V n)
    (x : Fin n → ℝ) (eIdx : Fin (edgeCard I.G)) :
    (I.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inr eIdx)) =
      ∑ j : Fin n,
        @ite ℝ (I.G.memEdge ((edgeEquiv I.G).symm eIdx) (I.path j))
          (Classical.propDecidable _) (x j) 0 := by
  change (∑ j : Fin n, I.constraintMatrix (finSumFinEquiv (Sum.inr eIdx)) j * x j) = _
  refine sum_congr rfl fun j _ => ?_
  rw [constraintMatrix_inr]
  split_ifs <;> ring

/-- Exact characterization of `V`-feasibility for `I.toPackingProblem` on `I.G`. -/
theorem isVFeasible_toPackingProblem_iff [Finite V] (I : ONUMInstance V n)
    (β : ℝ) (x : Fin n → ℝ) :
    I.toPackingProblem.IsVFeasible β x ↔
      (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ β * I.budget j) ∧
        (∀ e : I.G.Edge,
          (∑ j : Fin n,
            @ite ℝ (I.G.memEdge e (I.path j)) (Classical.propDecidable _) (x j) 0) ≤ β) := by
  rw [PackingProblem.isVFeasible_iff, toPackingProblem_A, toPackingProblem_b]
  constructor
  · rintro ⟨hx0, hAx⟩
    refine ⟨fun j => ⟨hx0 j, ?_⟩, fun e => ?_⟩
    · have hj := hAx (finSumFinEquiv (Sum.inl j))
      rw [I.mulVec_constraintMatrix_inl, I.capacityVec_inl] at hj
      exact hj
    · have he := hAx (finSumFinEquiv (Sum.inr (edgeEquiv I.G e)))
      rw [I.mulVec_constraintMatrix_inr, I.capacityVec_inr, Equiv.symm_apply_apply] at he
      simpa only [mul_one] using he
  · rintro ⟨hbud, hedge⟩
    refine ⟨fun j => (hbud j).1, fun row => ?_⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row
    cases s with
    | inl j =>
      rw [I.mulVec_constraintMatrix_inl, I.capacityVec_inl]
      exact (hbud j).2
    | inr eIdx =>
      rw [I.mulVec_constraintMatrix_inr, I.capacityVec_inr]
      simpa only [mul_one] using hedge ((edgeEquiv I.G).symm eIdx)

/-- Exact characterization of feasibility (`1`-feasibility) for `I.toPackingProblem`, matching
Equation (6): `x_j in [0, b_j]` for all `j` and `sum_{j : e in P_j} x_j <= 1` for all
edges `e : I.G.Edge`. -/
theorem isFeasible_toPackingProblem_iff [Finite V] (I : ONUMInstance V n) (x : Fin n → ℝ) :
    I.toPackingProblem.IsFeasible x ↔
      (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ I.budget j) ∧
        (∀ e : I.G.Edge,
          (∑ j : Fin n,
            @ite ℝ (I.G.memEdge e (I.path j)) (Classical.propDecidable _) (x j) 0) ≤ 1) := by
  rw [PackingProblem.isFeasible_def, I.isVFeasible_toPackingProblem_iff 1 x]
  simp only [one_mul]

theorem hasPositiveColEntry_constraintMatrix [Finite V] (I : ONUMInstance V n) :
    HasPositiveColEntry I.constraintMatrix := by
  rw [hasPositiveColEntry_def]
  intro j
  refine ⟨finSumFinEquiv (Sum.inl j), ?_⟩
  rw [I.constraintMatrix_inl]
  simp

end ONUMInstance

open ONUMInstance

/-- Request-level horizon-agnostic causality of `switchingSol` on `ONUMInstance`: for two ONUM
instances on the same network `G` agreeing on requests, paths, and budgets for `t <= J`, as well
as `xO` at `J` and `x'` on `0, ..., J`, the round-`J` switching decision coincides independently of
future requests `> J` or the horizon `n₁, n₂`. -/
theorem onum_switchingSol_horizon_eq_of_req_prefix_eq {V : Type*} [Finite V] {n₁ n₂ : ℕ}
    {I₁ : ONUMInstance V n₁} {I₂ : ONUMInstance V n₂} (hG : I₁.G = I₂.G)
    {xO₁ : Fin n₁ → ℝ} {xO₂ : Fin n₂ → ℝ} {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ}
    {β : ℝ} (hβ : 0 ≤ β) {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hreq : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
      I₁.requests ⟨t, ht₁⟩ = I₂.requests ⟨t, ht₂⟩)
    (hpath : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → ∀ (e : I₁.G.Edge),
      I₁.G.memEdge e (I₁.path ⟨t, ht₁⟩) ↔ I₂.G.memEdge (hG ▸ e) (I₂.path ⟨t, ht₂⟩))
    (hbud : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
      I₁.budget ⟨t, ht₁⟩ = I₂.budget ⟨t, ht₂⟩)
    (hxO : xO₁ ⟨J, hJ₁⟩ = xO₂ ⟨J, hJ₂⟩) (hx' : VectorPrefixEq x'₁ x'₂ J) :
    I₁.toPackingProblem.switchingSol β xO₁ x'₁ ⟨J, hJ₁⟩ =
      I₂.toPackingProblem.switchingSol β xO₂ x'₂ ⟨J, hJ₂⟩ := by
  classical
  cases I₁ with | mk G₁ req₁ path₁ bud₁ budPos₁ g₁ gc₁ gm₁ gz₁ =>
  cases I₂ with | mk G₂ req₂ path₂ bud₂ budPos₂ g₂ gc₂ gm₂ gz₂ =>
  dsimp only at hG
  subst hG
  dsimp only at hreq hpath hbud
  let J₁ : Fin n₁ := ⟨J, hJ₁⟩
  let J₂ : Fin n₂ := ⟨J, hJ₂⟩
  let I₁ : ONUMInstance V n₁ := ⟨G₁, req₁, path₁, bud₁, budPos₁, g₁, gc₁, gm₁, gz₁⟩
  let I₂ : ONUMInstance V n₂ := ⟨G₁, req₂, path₂, bud₂, budPos₂, g₂, gc₂, gm₂, gz₂⟩
  have hprefix_inl_le : ∀ j₁ : Fin n₁, ∀ j₂ : Fin n₂, j₁.val = j₂.val → j₁.val ≤ J →
      prefixLoad I₁.constraintMatrix x'₁ J₁ (finSumFinEquiv (Sum.inl j₁)) =
        prefixLoad I₂.constraintMatrix x'₂ J₂ (finSumFinEquiv (Sum.inl j₂)) := by
    intro j₁ j₂ hj_eq _
    rw [prefixLoad_apply, prefixLoad_apply]
    refine sum_bij (fun k hk => ⟨k.val, Nat.lt_of_le_of_lt (mem_filter.mp hk).2 hJ₂⟩)
      ?_ ?_ ?_ ?_
    · intro k hk; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      have hkJ : k.val ≤ J := (mem_filter.mp hk).2
      exact ⟨⟨k.val, Nat.lt_of_le_of_lt hkJ hJ₁⟩,
        mem_filter.mpr ⟨mem_univ _, hkJ⟩, Fin.ext rfl⟩
    · intro k hk
      have hkJ : k.val ≤ J := (mem_filter.mp hk).2
      have hlt₂ : k.val < n₂ := Nat.lt_of_le_of_lt hkJ hJ₂
      have hx := hx'.apply k.val k.isLt hlt₂ hkJ
      have hmk1 : (⟨k.val, k.isLt⟩ : Fin n₁) = k := Fin.ext rfl
      rw [hmk1] at hx
      have hjeq : (j₁ = k) ↔ (j₂ = ⟨k.val, hlt₂⟩) := by simp [Fin.ext_iff, hj_eq]
      rw [I₁.constraintMatrix_inl, I₂.constraintMatrix_inl]
      by_cases hjk : j₁ = k
      · have hjk2 : j₂ = ⟨k.val, hlt₂⟩ := hjeq.mp hjk
        simp only [hjk, hjk2, ↓reduceIte, hx]
      · have hjk2 : j₂ ≠ ⟨k.val, hlt₂⟩ := fun h => hjk (hjeq.mpr h)
        simp only [hjk, hjk2, ↓reduceIte, zero_mul]
  have hprefix_inl_gt : ∀ {n : ℕ} (I : ONUMInstance V n) (J₀ : Fin n) (x' : Fin n → ℝ)
      (j : Fin n), J₀.val < j.val →
      prefixLoad I.constraintMatrix x' J₀ (finSumFinEquiv (Sum.inl j)) = 0 := by
    intro n I J₀ x' j hj
    rw [prefixLoad_apply]
    refine sum_eq_zero fun k hk => ?_
    have hkJ : k.val ≤ J₀.val := (mem_filter.mp hk).2
    have hne : j ≠ k := fun h => by subst h; omega
    rw [I.constraintMatrix_inl]
    simp only [hne, ↓reduceIte, zero_mul]
  have hprefix_inr : ∀ eIdx : Fin (edgeCard G₁),
      prefixLoad I₁.constraintMatrix x'₁ J₁ (finSumFinEquiv (Sum.inr eIdx)) =
        prefixLoad I₂.constraintMatrix x'₂ J₂ (finSumFinEquiv (Sum.inr eIdx)) := by
    intro eIdx
    rw [prefixLoad_apply, prefixLoad_apply]
    refine sum_bij (fun k hk => ⟨k.val, Nat.lt_of_le_of_lt (mem_filter.mp hk).2 hJ₂⟩)
      ?_ ?_ ?_ ?_
    · intro k hk; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      have hkJ : k.val ≤ J := (mem_filter.mp hk).2
      exact ⟨⟨k.val, Nat.lt_of_le_of_lt hkJ hJ₁⟩,
        mem_filter.mpr ⟨mem_univ _, hkJ⟩, Fin.ext rfl⟩
    · intro k hk
      have hkJ : k.val ≤ J := (mem_filter.mp hk).2
      have hlt₂ : k.val < n₂ := Nat.lt_of_le_of_lt hkJ hJ₂
      have hx := hx'.apply k.val k.isLt hlt₂ hkJ
      have hmk1 : (⟨k.val, k.isLt⟩ : Fin n₁) = k := Fin.ext rfl
      rw [hmk1] at hx
      have hmem := hpath k.val k.isLt hlt₂ hkJ ((edgeEquiv G₁).symm eIdx)
      rw [hmk1] at hmem
      rw [I₁.constraintMatrix_inr, I₂.constraintMatrix_inr]
      change @ite ℝ (G₁.memEdge ((edgeEquiv G₁).symm eIdx) (path₁ k))
            (Classical.propDecidable _) 1 0 * x'₁ k =
          @ite ℝ (G₁.memEdge ((edgeEquiv G₁).symm eIdx) (path₂ ⟨k.val, hlt₂⟩))
            (Classical.propDecidable _) 1 0 * x'₂ ⟨k.val, hlt₂⟩
      by_cases hp : G₁.memEdge ((edgeEquiv G₁).symm eIdx) (path₁ k)
      · have hp2 : G₁.memEdge ((edgeEquiv G₁).symm eIdx) (path₂ ⟨k.val, hlt₂⟩) := hmem.mp hp
        simp only [hp, hp2, ↓reduceIte, hx]
      · have hp2 : ¬ G₁.memEdge ((edgeEquiv G₁).symm eIdx) (path₂ ⟨k.val, hlt₂⟩) :=
          fun h => hp (hmem.mpr h)
        simp only [hp, hp2, ↓reduceIte, zero_mul]
  have hpref : I₁.toPackingProblem.IsPrefixFeasible β x'₁ J₁ ↔
      I₂.toPackingProblem.IsPrefixFeasible β x'₂ J₂ := by
    simp only [PackingProblem.isPrefixFeasible_iff, ONUMInstance.toPackingProblem_A,
      ONUMInstance.toPackingProblem_b]
    constructor
    · intro h row₂
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₂
      cases s with
      | inl j₂ =>
        rw [I₂.capacityVec_inl]
        by_cases hj₂ : j₂.val ≤ J
        · have hj₁ : j₂.val < n₁ := Nat.lt_of_le_of_lt hj₂ hJ₁
          have h1 := h (finSumFinEquiv (Sum.inl ⟨j₂.val, hj₁⟩))
          rw [hprefix_inl_le ⟨j₂.val, hj₁⟩ j₂ rfl hj₂, I₁.capacityVec_inl] at h1
          have hb_eq := hbud j₂.val hj₁ j₂.isLt hj₂
          have hmk2 : (⟨j₂.val, j₂.isLt⟩ : Fin n₂) = j₂ := Fin.ext rfl
          change _ ≤ β * bud₂ j₂
          dsimp only [I₁] at h1
          rwa [← hmk2, ← hb_eq]
        · rw [hprefix_inl_gt I₂ J₂ x'₂ j₂ (Nat.lt_of_not_ge hj₂)]
          exact mul_nonneg hβ (le_of_lt (I₂.budget_pos j₂))
      | inr eIdx =>
        have h1 := h (finSumFinEquiv (Sum.inr eIdx))
        rw [hprefix_inr eIdx, I₁.capacityVec_inr] at h1
        rw [I₂.capacityVec_inr]
        exact h1
    · intro h row₁
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₁
      cases s with
      | inl j₁ =>
        rw [I₁.capacityVec_inl]
        by_cases hj₁ : j₁.val ≤ J
        · have hj₂ : j₁.val < n₂ := Nat.lt_of_le_of_lt hj₁ hJ₂
          have h2 := h (finSumFinEquiv (Sum.inl ⟨j₁.val, hj₂⟩))
          rw [← hprefix_inl_le j₁ ⟨j₁.val, hj₂⟩ rfl hj₁, I₂.capacityVec_inl] at h2
          have hb_eq := hbud j₁.val j₁.isLt hj₂ hj₁
          have hmk1 : (⟨j₁.val, j₁.isLt⟩ : Fin n₁) = j₁ := Fin.ext rfl
          change _ ≤ β * bud₁ j₁
          dsimp only [I₂] at h2
          rwa [← hmk1, hb_eq]
        · rw [hprefix_inl_gt I₁ J₁ x'₁ j₁ (Nat.lt_of_not_ge hj₁)]
          exact mul_nonneg hβ (le_of_lt (I₁.budget_pos j₁))
      | inr eIdx =>
        have h2 := h (finSumFinEquiv (Sum.inr eIdx))
        rw [← hprefix_inr eIdx, I₂.capacityVec_inr] at h2
        rw [I₁.capacityVec_inr]
        exact h2
  have hx'k : x'₁ J₁ = x'₂ J₂ := hx'.apply J hJ₁ hJ₂ (le_refl J)
  change I₁.toPackingProblem.switchingSol β xO₁ x'₁ J₁ =
    I₂.toPackingProblem.switchingSol β xO₂ x'₂ J₂
  simp only [PackingProblem.switchingSol_apply]
  by_cases h1 : I₁.toPackingProblem.IsPrefixFeasible β x'₁ J₁
  · have h2 : I₂.toPackingProblem.IsPrefixFeasible β x'₂ J₂ := hpref.mp h1
    simp only [h1, h2, ↓reduceIte, hx'k]
    dsimp only [J₁, J₂]
    rw [hxO]
  · have h2 : ¬ I₂.toPackingProblem.IsPrefixFeasible β x'₂ J₂ := fun h => h1 (hpref.mpr h)
    simp only [h1, h2, ↓reduceIte]
    exact hxO

/-- Learning-augmented Corollary 9 (`arXiv_applications.tex:129–131`) for ONUM: given any
`α`-competitive `1`-feasible online solution `xO` for `I.toPackingProblem` and non-negative advice
`x'`, `switchingSol 1 xO x'` is `(2, 1)`-consistent, `2α`-robust, and `(3/2)`-feasible. -/
theorem cor_online_network_utility_maximization {V : Type*} [Finite V] {n : ℕ}
    (I : ONUMInstance V n) {α : ℝ} {xO x' : Fin n → ℝ}
    (hxO : I.toPackingProblem.IsCompetitiveFeasible α 1 xO) (hx' : 0 ≤ x') :
    I.toPackingProblem.IsConsistentRobustFeasible 2 1 (2 * α) (3 / 2) x'
      (I.toPackingProblem.switchingSol 1 xO x') := by
  have h := I.toPackingProblem.switchingSol_isConsistentRobustFeasible hxO hx'
  convert h using 2
  ring

/-! ### Section 3.3: Online Optimization under Inventory Constraints (OOIC) -/

/-- Canonical flat saturation extension `x ↦ g (min x Δ)` extending a concave monotone function
on `[0, Δ]` to `[0, ∞)` without altering values inside `[0, Δ]`. -/
def satFun (Δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (min x Δ)

@[simp]
theorem satFun_eq_of_le {Δ : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ Δ) : satFun Δ g x = g x := by
  unfold satFun
  rw [min_eq_left hx]

theorem satFun_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) {g : ℝ → ℝ} (hg0 : g 0 = 0) : satFun Δ g 0 = 0 := by
  rw [satFun_eq_of_le hΔ, hg0]

theorem monotoneOn_satFun {Δ : ℝ} (hΔ : 0 ≤ Δ) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Icc 0 Δ)) :
    MonotoneOn (satFun Δ g) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx_mem : min x Δ ∈ Set.Icc (0 : ℝ) Δ := ⟨le_min hx hΔ, min_le_right _ _⟩
  have hy_mem : min y Δ ∈ Set.Icc (0 : ℝ) Δ := ⟨le_min hy hΔ, min_le_right _ _⟩
  exact hg_mono hx_mem hy_mem (min_le_min hxy le_rfl)

theorem concaveOn_satFun {Δ : ℝ} (hΔ : 0 ≤ Δ) {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Δ) g) (hg_mono : MonotoneOn g (Set.Icc 0 Δ)) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (satFun Δ g) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : min x Δ ∈ Set.Icc (0 : ℝ) Δ := ⟨le_min hx hΔ, min_le_right _ _⟩
  have hy' : min y Δ ∈ Set.Icc (0 : ℝ) Δ := ⟨le_min hy hΔ, min_le_right _ _⟩
  have hcomb_nonneg : 0 ≤ a * min x Δ + b * min y Δ :=
    add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1)
  have hcomb_le_Δ : a * min x Δ + b * min y Δ ≤ Δ := by
    nlinarith [hx'.2, hy'.2]
  have hcomb_le_xy : a * min x Δ + b * min y Δ ≤ a * x + b * y :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  have hcomb_le_min : a * min x Δ + b * min y Δ ≤ min (a * x + b * y) Δ :=
    le_min hcomb_le_xy hcomb_le_Δ
  have hmin_mem : min (a * x + b * y) Δ ∈ Set.Icc (0 : ℝ) Δ :=
    ⟨le_min (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) hΔ, min_le_right _ _⟩
  have hconc := hg_conc.2 hx' hy' ha hb hab
  have hmono := hg_mono ⟨hcomb_nonneg, hcomb_le_Δ⟩ hmin_mem hcomb_le_min
  simpa only [satFun, smul_eq_mul] using hconc.trans hmono

/-- Concavity secant-to-right-derivative inequality on `[0, Δ]`: if `g` is concave on `[0, Δ]`,
differentiable on `[0, Δ]`, and `g 0 = 0`, then `g x <= derivWithin g (Set.Icc 0 Δ) 0 * x` for
all `x in [0, Δ]`. -/
theorem concave_le_derivWithin_zero_mul {Δ : ℝ} (hΔ : 0 < Δ) {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Δ) g) (hg0 : g 0 = 0)
    (hg_diff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) Δ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Δ) :
    g x ≤ derivWithin g (Set.Icc (0 : ℝ) Δ) 0 * x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [hg0]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Δ := Set.left_mem_Icc.mpr hΔ.le
    have hderiv : HasDerivWithinAt g (derivWithin g (Set.Icc (0 : ℝ) Δ) 0) (Set.Icc (0 : ℝ) Δ) 0 :=
      (hg_diff 0 h0).hasDerivWithinAt
    have hslope := hg_conc.slope_le_of_hasDerivWithinAt h0 hx hx_pos hderiv
    rwa [slope_def_field, hg0, sub_zero, sub_zero, div_le_iff₀ hx_pos] at hslope

/-- Strict positivity on `(0, Δ]` for any concave monotone function on `[0, Δ]` with `g 0 = 0` and
strictly positive right-derivative `derivWithin g (Set.Icc 0 Δ) 0 > 0`. -/
theorem pos_on_Ioc_of_concave_mono {Δ : ℝ} (hΔ : 0 < Δ) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) Δ)) (hg0 : g 0 = 0)
    (hg_diff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) Δ))
    (hderiv_pos : 0 < derivWithin g (Set.Icc (0 : ℝ) Δ) 0)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) Δ) : 0 < g x := by
  by_contra hle
  have hx0 : g x ≤ 0 := not_lt.mp hle
  have hx_mem : x ∈ Set.Icc (0 : ℝ) Δ := ⟨hx.1.le, hx.2⟩
  have hzero_on : ∀ y ∈ Set.Icc (0 : ℝ) x, g y = 0 := by
    intro y hy
    have hy_mem : y ∈ Set.Icc (0 : ℝ) Δ := ⟨hy.1, hy.2.trans hx.2⟩
    have h0y := hg_mono (Set.left_mem_Icc.mpr hΔ.le) hy_mem hy.1
    have hyx := hg_mono hy_mem hx_mem hy.2
    linarith
  have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) Δ := Set.Icc_subset_Icc_right hx.2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Δ := Set.left_mem_Icc.mpr hΔ.le
  have hd1 : HasDerivWithinAt g (derivWithin g (Set.Icc (0 : ℝ) Δ) 0) (Set.Icc (0 : ℝ) x) 0 :=
    (hg_diff 0 h0).hasDerivWithinAt.mono hsub
  have hd2 : HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) x) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) x) (0 : ℝ)).congr hzero_on hg0
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) x) 0 :=
    uniqueDiffOn_Icc hx.1 0 (Set.left_mem_Icc.mpr hx.1.le)
  have hd_eq : derivWithin g (Set.Icc (0 : ℝ) Δ) 0 = 0 :=
    (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)
  linarith

/-- Consequently, for every OOIC slot `t` and every `x in (0, Δ]`, the curvature ratio satisfies
`1 <= g_t'(0) * x / g_t(x)`. -/
theorem one_le_derivWithin_zero_mul_div_of_concave {Δ : ℝ} (hΔ : 0 < Δ) {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Δ) g) (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) Δ))
    (hg0 : g 0 = 0) (hg_diff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) Δ))
    (hderiv_pos : 0 < derivWithin g (Set.Icc (0 : ℝ) Δ) 0)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) Δ) :
    1 ≤ derivWithin g (Set.Icc (0 : ℝ) Δ) 0 * x / g x :=
  (one_le_div (pos_on_Ioc_of_concave_mono hΔ hg_mono hg0 hg_diff hderiv_pos hx)).mpr
    (concave_le_derivWithin_zero_mul hΔ hg_conc hg0 hg_diff ⟨hx.1.le, hx.2⟩)

namespace OOICInstance

variable {T : ℕ}

/-- Exact Equation (7) multi-period revenue objective `sum_{t=1}^T g_t(x_t)`. -/
def ooicRawObj (I : OOICInstance T) (x : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, I.g t (x t)

/-- Saturated objective `sum_{t=1}^T g_t(min x_t Δ)` extending `ooicRawObj` to `[0, ∞)^T`. -/
def ooicObj (I : OOICInstance T) (x : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, satFun I.Δ (I.g t) (x t)

theorem ooicRawObj_def (I : OOICInstance T) (x : Fin T → ℝ) :
    I.ooicRawObj x = ∑ t : Fin T, I.g t (x t) := by
  unfold ooicRawObj
  rfl

theorem ooicObj_def (I : OOICInstance T) (x : Fin T → ℝ) :
    I.ooicObj x = ∑ t : Fin T, satFun I.Δ (I.g t) (x t) := by
  unfold ooicObj
  rfl

theorem ooicObj_eq_ooicRawObj_of_le (I : OOICInstance T) {x : Fin T → ℝ}
    (hx : ∀ t, x t ≤ I.Δ) : I.ooicObj x = I.ooicRawObj x := by
  unfold ooicObj ooicRawObj
  exact sum_congr rfl fun t _ => satFun_eq_of_le (hx t)

@[simp, grind =]
theorem ooicObj_zero (I : OOICInstance T) : I.ooicObj 0 = 0 := by
  simp [ooicObj, satFun_zero I.Δ_pos.le (I.g_zero _)]

theorem concaveOn_ooicObj (I : OOICInstance T) :
    ConcaveOn ℝ (Set.Ici (0 : Fin T → ℝ)) I.ooicObj :=
  concaveOn_sum_pi (fun t => satFun I.Δ (I.g t))
    fun t => concaveOn_satFun I.Δ_pos.le (I.g_concave t) (I.g_mono t)

theorem monotoneOn_ooicObj (I : OOICInstance T) :
    MonotoneOn I.ooicObj (Set.Ici (0 : Fin T → ℝ)) :=
  monotoneOn_sum_pi (fun t => satFun I.Δ (I.g t))
    fun t => monotoneOn_satFun I.Δ_pos.le (I.g_mono t)

/-- Canonical embedding of an OOIC instance `I` as a `PackingProblem 1 T` with inventory
constraint `sum_{t=1}^T x_t <= Δ`. -/
def toPackingProblem (I : OOICInstance T) : PackingProblem 1 T where
  A := fun _ _ => 1
  b := fun _ => I.Δ
  f := I.ooicObj
  A_nonneg := fun _ _ => zero_le_one
  b_pos := fun _ => I.Δ_pos
  f_concave := I.concaveOn_ooicObj
  f_mono := I.monotoneOn_ooicObj
  f_zero := I.ooicObj_zero

@[simp]
theorem toPackingProblem_A (I : OOICInstance T) : I.toPackingProblem.A = fun _ _ => 1 := by
  unfold toPackingProblem
  rfl

@[simp]
theorem toPackingProblem_b (I : OOICInstance T) : I.toPackingProblem.b = fun _ => I.Δ := by
  unfold toPackingProblem
  rfl

@[simp]
theorem toPackingProblem_f (I : OOICInstance T) : I.toPackingProblem.f = I.ooicObj := by
  unfold toPackingProblem
  rfl

/-- Exact characterization of `V`-feasibility for `I.toPackingProblem`. -/
theorem isVFeasible_toPackingProblem_iff (I : OOICInstance T) (β : ℝ) (x : Fin T → ℝ) :
    I.toPackingProblem.IsVFeasible β x ↔ (∀ t : Fin T, 0 ≤ x t) ∧ (∑ t : Fin T, x t) ≤ β * I.Δ := by
  rw [PackingProblem.isVFeasible_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h _ => ?_⟩
  · have h0 := h 0
    change (∑ t : Fin T, (1 : ℝ) * x t) ≤ β * I.Δ at h0
    simpa only [one_mul] using h0
  · change (∑ t : Fin T, (1 : ℝ) * x t) ≤ β * I.Δ
    simpa only [one_mul] using h

/-- Exact characterization of feasibility (`1`-feasibility) for `I.toPackingProblem`, matching
Equation (7): `x_t >= 0` for all `t` and `sum_{t=1}^T x_t <= Δ`. -/
theorem isFeasible_toPackingProblem_iff (I : OOICInstance T) (x : Fin T → ℝ) :
    I.toPackingProblem.IsFeasible x ↔ (∀ t : Fin T, 0 ≤ x t) ∧ (∑ t : Fin T, x t) ≤ I.Δ := by
  rw [PackingProblem.isFeasible_def, I.isVFeasible_toPackingProblem_iff 1 x]
  simp only [one_mul]

/-- Every `1`-feasible vector `x` satisfies `x t <= I.Δ` for all `t`, so `I.ooicObj x` agrees
identically with the literal Equation (7) objective `I.ooicRawObj x`. -/
theorem ooicObj_eq_ooicRawObj_of_isFeasible (I : OOICInstance T) {x : Fin T → ℝ}
    (hx : I.toPackingProblem.IsFeasible x) : I.ooicObj x = I.ooicRawObj x := by
  rw [I.isFeasible_toPackingProblem_iff] at hx
  refine I.ooicObj_eq_ooicRawObj_of_le fun t => ?_
  have hsingle : x t ≤ ∑ s : Fin T, x s := single_le_sum (fun s _ => hx.1 s) (mem_univ t)
  exact hsingle.trans hx.2

/-- Exact equality between `I.toPackingProblem.opt` and the raw Equation (7) offline optimum. -/
theorem opt_eq_rawOpt (I : OOICInstance T) :
    I.toPackingProblem.opt =
      sSup { r : ℝ | ∃ x : Fin T → ℝ,
        (∀ t, 0 ≤ x t) ∧ (∑ t, x t) ≤ I.Δ ∧ I.ooicRawObj x = r } := by
  rw [PackingProblem.opt_def]
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨x, hx, rfl⟩
    rw [PackingProblem.mem_feasibleSet_iff] at hx
    refine ⟨x, ?_, ?_, (I.ooicObj_eq_ooicRawObj_of_isFeasible hx).symm⟩
    · exact (I.isFeasible_toPackingProblem_iff x).mp hx |>.1
    · exact (I.isFeasible_toPackingProblem_iff x).mp hx |>.2
  · rintro ⟨x, hx0, hxsum, rfl⟩
    have hx : I.toPackingProblem.IsFeasible x :=
      (I.isFeasible_toPackingProblem_iff x).mpr ⟨hx0, hxsum⟩
    exact ⟨x, (I.toPackingProblem.mem_feasibleSet_iff x).mpr hx,
      I.ooicObj_eq_ooicRawObj_of_isFeasible hx⟩

/-- Curvature ratio `g'(0) * x / g(x)` for `x in (0, Δ]`. -/
noncomputable def ooicRatio (Δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin g (Set.Icc (0 : ℝ) Δ) 0 * x / g x

theorem ooicRatio_le_at_delta (I : OOICInstance T) (t : Fin T) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) I.Δ) :
    ooicRatio I.Δ (I.g t) x ≤ I.MSlope * I.Δ / I.g t I.Δ := by
  have hderiv_pos : 0 < derivWithin (I.g t) (Set.Icc (0 : ℝ) I.Δ) 0 :=
    I.mSlope_pos.trans_le (I.g_deriv_mem t).1
  have hderiv_le : derivWithin (I.g t) (Set.Icc (0 : ℝ) I.Δ) 0 ≤ I.MSlope :=
    (I.g_deriv_mem t).2
  have hgΔ_pos : 0 < I.g t I.Δ :=
    pos_on_Ioc_of_concave_mono I.Δ_pos (I.g_mono t) (I.g_zero t) (I.g_diff t)
      hderiv_pos ⟨I.Δ_pos, le_rfl⟩
  have hgx_pos : 0 < I.g t x :=
    pos_on_Ioc_of_concave_mono I.Δ_pos (I.g_mono t) (I.g_zero t) (I.g_diff t)
      hderiv_pos hx
  have hθ0 : 0 ≤ x / I.Δ := div_nonneg hx.1.le I.Δ_pos.le
  have hθ1 : 0 ≤ 1 - x / I.Δ := sub_nonneg.mpr ((div_le_one I.Δ_pos).mpr hx.2)
  have hcomb : (1 - x / I.Δ) + x / I.Δ = 1 := sub_add_cancel 1 _
  have hval : (x / I.Δ) * I.Δ = x := div_mul_cancel₀ _ I.Δ_pos.ne'
  have hconc := (I.g_concave t).2 (Set.left_mem_Icc.mpr I.Δ_pos.le)
    (Set.right_mem_Icc.mpr I.Δ_pos.le) hθ1 hθ0 hcomb
  simp only [smul_eq_mul, I.g_zero t, mul_zero, zero_add] at hconc
  rw [hval] at hconc
  have hsec : x / I.g t x ≤ I.Δ / I.g t I.Δ := by
    rw [div_le_div_iff₀ hgx_pos hgΔ_pos]
    have hmul := mul_le_mul_of_nonneg_right hconc I.Δ_pos.le
    rw [mul_right_comm, hval] at hmul
    linarith
  have hnum : derivWithin (I.g t) (Set.Icc (0 : ℝ) I.Δ) 0 * (x / I.g t x) ≤
      I.MSlope * (I.Δ / I.g t I.Δ) :=
    mul_le_mul hderiv_le hsec (div_nonneg hx.1.le hgx_pos.le)
      (I.mSlope_pos.trans_le I.mSlope_le_MSlope).le
  simpa only [ooicRatio, mul_div_assoc'] using hnum

/-- Global curvature parameter `eta = sup_{t, x in (0, Δ]} g_t'(0) * x / g_t(x)` (`>= 1`) from
Section 3.3 (`arXiv_applications.tex:151`). -/
noncomputable def ooicEta (I : OOICInstance T) : ℝ :=
  max 1 (sSup { r : ℝ | ∃ (t : Fin T) (x : ℝ), x ∈ Set.Ioc (0 : ℝ) I.Δ ∧
    r = ooicRatio I.Δ (I.g t) x })

theorem bddAbove_ooicRatioSet (I : OOICInstance T) :
    BddAbove { r : ℝ | ∃ (t : Fin T) (x : ℝ), x ∈ Set.Ioc (0 : ℝ) I.Δ ∧
      r = ooicRatio I.Δ (I.g t) x } := by
  refine ⟨∑ t : Fin T, I.MSlope * I.Δ / I.g t I.Δ, ?_⟩
  rintro r ⟨t, x, hx, rfl⟩
  have hle := I.ooicRatio_le_at_delta t hx
  have hnonneg : ∀ s : Fin T, 0 ≤ I.MSlope * I.Δ / I.g s I.Δ := fun s => by
    have hderiv_pos : 0 < derivWithin (I.g s) (Set.Icc (0 : ℝ) I.Δ) 0 :=
      I.mSlope_pos.trans_le (I.g_deriv_mem s).1
    have hgΔ_pos : 0 < I.g s I.Δ :=
      pos_on_Ioc_of_concave_mono I.Δ_pos (I.g_mono s) (I.g_zero s) (I.g_diff s)
        hderiv_pos ⟨I.Δ_pos, le_rfl⟩
    exact div_nonneg (mul_nonneg (I.mSlope_pos.trans_le I.mSlope_le_MSlope).le I.Δ_pos.le)
      hgΔ_pos.le
  exact hle.trans (single_le_sum (fun s _ => hnonneg s) (mem_univ t))

theorem one_le_ooicEta (I : OOICInstance T) : 1 ≤ I.ooicEta :=
  le_max_left 1 _

theorem ooicRatio_le_ooicEta (I : OOICInstance T) (t : Fin T) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) I.Δ) :
    derivWithin (I.g t) (Set.Icc (0 : ℝ) I.Δ) 0 * x ≤ I.ooicEta * I.g t x := by
  have hderiv_pos : 0 < derivWithin (I.g t) (Set.Icc (0 : ℝ) I.Δ) 0 :=
    I.mSlope_pos.trans_le (I.g_deriv_mem t).1
  have hgx_pos : 0 < I.g t x :=
    pos_on_Ioc_of_concave_mono I.Δ_pos (I.g_mono t) (I.g_zero t) (I.g_diff t) hderiv_pos hx
  have hle : ooicRatio I.Δ (I.g t) x ≤ I.ooicEta :=
    (le_csSup I.bddAbove_ooicRatioSet ⟨t, x, hx, rfl⟩).trans (le_max_right 1 _)
  unfold ooicRatio at hle
  rwa [div_le_iff₀ hgx_pos] at hle

/-- Every round of `I.toPackingProblem.switchingSol 1 xO x'` stays in `[0, I.Δ]` whenever `xO` is
`1`-feasible and `0 <= x'`, so `I.ooicObj` evaluates to the exact literal Equation (7) sum
`I.ooicRawObj` on the switching output even if `x'` overflows later. -/
theorem switchingSol_le_delta (I : OOICInstance T) {xO x' : Fin T → ℝ}
    (hxO : I.toPackingProblem.IsFeasible xO) (hx' : 0 ≤ x') (t : Fin T) :
    I.toPackingProblem.switchingSol 1 xO x' t ≤ I.Δ := by
  classical
  have hxO' := (I.isFeasible_toPackingProblem_iff xO).mp hxO
  have hxO_t : xO t ≤ I.Δ :=
    (single_le_sum (fun s _ => hxO'.1 s) (mem_univ t)).trans hxO'.2
  simp only [PackingProblem.switchingSol_apply]
  split_ifs with hpref
  · rw [PackingProblem.isPrefixFeasible_iff] at hpref
    have ht_pref := hpref 0
    rw [prefixLoad_apply] at ht_pref
    have hxt_le_pref : x' t ≤ ∑ k ∈ univ.filter (· ≤ t), I.toPackingProblem.A 0 k * x' k := by
      have hmem : t ∈ univ.filter (· ≤ t) := mem_filter.mpr ⟨mem_univ t, le_rfl⟩
      have hsingle := single_le_sum (f := fun k => I.toPackingProblem.A 0 k * x' k)
        (fun k _ => mul_nonneg (I.toPackingProblem.A_nonneg 0 k) (hx' k)) hmem
      simpa only [toPackingProblem_A, one_mul] using hsingle
    have hx'_t : x' t ≤ I.Δ := by
      have hbd : ∑ k ∈ univ.filter (· ≤ t), I.toPackingProblem.A 0 k * x' k ≤ 1 * I.Δ := ht_pref
      linarith
    linarith
  · exact hxO_t

end OOICInstance

open OOICInstance

/-- Horizon-agnostic causality of `switchingSol 1` on `OOICInstance`: when two OOIC instances share
capacity `Δ`, agree on `xO` at slot `J`, and agree on `x'` on slots `0, ..., J`, their round-`J`
switching decisions coincide independently of future revenue functions or total horizon `T`. -/
theorem ooic_switchingSol_horizon_eq_of_prefix_eq {T₁ T₂ : ℕ}
    {I₁ : OOICInstance T₁} {I₂ : OOICInstance T₂} (hΔ : I₁.Δ = I₂.Δ)
    {xO₁ : Fin T₁ → ℝ} {xO₂ : Fin T₂ → ℝ} {x'₁ : Fin T₁ → ℝ} {x'₂ : Fin T₂ → ℝ}
    {J : ℕ} (hJ₁ : J < T₁) (hJ₂ : J < T₂)
    (hxO : xO₁ ⟨J, hJ₁⟩ = xO₂ ⟨J, hJ₂⟩) (hx' : VectorPrefixEq x'₁ x'₂ J) :
    I₁.toPackingProblem.switchingSol 1 xO₁ x'₁ ⟨J, hJ₁⟩ =
      I₂.toPackingProblem.switchingSol 1 xO₂ x'₂ ⟨J, hJ₂⟩ := by
  refine PackingProblem.switchingSol_horizon_eq_of_prefix_eq hJ₁ hJ₂ ?_ hxO ?_ hx'
  · ext _; simp [OOICInstance.toPackingProblem_b, hΔ]
  · rw [matrixPrefixEq_iff]
    intro _ _ _ _ _
    simp [OOICInstance.toPackingProblem_A]

/-- Learning-augmented Corollary 10 (`arXiv_applications.tex:152–154`) on `I.toPackingProblem`:
combining any `α`-competitive `1`-feasible online subroutine `xO` with non-negative advice `x'`
yields a `(2, 1)`-consistent, `2α`-robust, and `(3/2)`-feasible solution. -/
theorem cor_online_inventory_optimization {T : ℕ} (I : OOICInstance T) {α : ℝ}
    {xO x' : Fin T → ℝ} (hxO : I.toPackingProblem.IsCompetitiveFeasible α 1 xO) (hx' : 0 ≤ x') :
    I.toPackingProblem.IsConsistentRobustFeasible 2 1 (2 * α) (3 / 2) x'
      (I.toPackingProblem.switchingSol 1 xO x') := by
  have h := I.toPackingProblem.switchingSol_isConsistentRobustFeasible hxO hx'
  convert h using 2
  ring

/-- Raw Equation (7) Corollary 10 stated directly in terms of `I.ooicRawObj` (`sum_t g_t(x_t)`)
and inventory feasibility `sum_t x_t <= (3/2) * Δ`. -/
theorem cor_online_inventory_optimization_raw {T : ℕ} (I : OOICInstance T) {α : ℝ}
    {xO x' : Fin T → ℝ} (hxO : I.toPackingProblem.IsCompetitiveFeasible α 1 xO) (hx' : 0 ≤ x') :
    let xSw := I.toPackingProblem.switchingSol 1 xO x'
    (∀ t, 0 ≤ xSw t) ∧ (∑ t : Fin T, xSw t) ≤ (3 / 2) * I.Δ ∧
      I.toPackingProblem.opt / (2 * α) ≤ I.ooicRawObj xSw ∧
      ((∀ t, 0 ≤ x' t) ∧ (∑ t : Fin T, x' t) ≤ I.Δ →
        I.ooicRawObj x' / 2 ≤ I.ooicRawObj xSw) := by
  dsimp only
  have hcor := cor_online_inventory_optimization I hxO hx'
  rw [PackingProblem.isConsistentRobustFeasible_iff] at hcor
  rcases hcor with ⟨_, _, _, _, hfeas, hrob, hcons⟩
  have hxSw_le : ∀ t, I.toPackingProblem.switchingSol 1 xO x' t ≤ I.Δ :=
    I.switchingSol_le_delta ((I.toPackingProblem.isFeasible_def xO).mpr hxO.isVFeasible) hx'
  have hraw_sw : I.toPackingProblem.f (I.toPackingProblem.switchingSol 1 xO x') =
      I.ooicRawObj (I.toPackingProblem.switchingSol 1 xO x') := by
    rw [OOICInstance.toPackingProblem_f, I.ooicObj_eq_ooicRawObj_of_le hxSw_le]
  have hfeas' := (I.isVFeasible_toPackingProblem_iff (3 / 2) _).mp hfeas
  refine ⟨hfeas'.1, hfeas'.2, ?_, fun hx'1 => ?_⟩
  · rwa [← hraw_sw]
  · have hx'f : I.toPackingProblem.IsFeasible x' :=
      (I.isFeasible_toPackingProblem_iff x').mpr hx'1
    have hx'v : I.toPackingProblem.IsVFeasible 1 x' :=
      (I.toPackingProblem.isFeasible_def x').mp hx'f
    have hraw_adv : I.toPackingProblem.f x' = I.ooicRawObj x' := by
      rw [OOICInstance.toPackingProblem_f, I.ooicObj_eq_ooicRawObj_of_isFeasible hx'f]
    rw [← hraw_sw, ← hraw_adv]
    exact hcons hx'v

/-! ### Nonlinear Application Non-Vacuity Witnesses -/

/-- Truncated strictly concave monotone utility `satFun 2 (t - t^2 / 8)` on `[0, ∞)`. -/
private noncomputable def nonlinearConcaveUtility (x : ℝ) : ℝ :=
  satFun 2 (fun t => t - t ^ 2 / 8) x

private theorem nonlinearConcaveUtility_mono :
    MonotoneOn nonlinearConcaveUtility (Set.Ici (0 : ℝ)) := by
  refine monotoneOn_satFun zero_le_two ?_
  intro x hx y hy hxy
  have hdiff : (y - y ^ 2 / 8) - (x - x ^ 2 / 8) = (y - x) * (1 - (x + y) / 8) := by ring
  have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h2 : 0 ≤ 1 - (x + y) / 8 := by linarith [hx.1, hx.2, hy.1, hy.2]
  linarith [mul_nonneg h1 h2]

private theorem nonlinearConcaveUtility_concave :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) nonlinearConcaveUtility := by
  refine concaveOn_satFun zero_le_two ⟨convex_Icc 0 2, fun x hx y hy a b ha hb hab => ?_⟩ ?_
  · dsimp only
    simp only [smul_eq_mul]
    have hsq : a * (x - x ^ 2 / 8) + b * (y - y ^ 2 / 8) -
        ((a * x + b * y) - (a * x + b * y) ^ 2 / 8) = -(a * b * (x - y) ^ 2 / 8) := by
      have hb1 : b = 1 - a := by linarith
      subst hb1
      ring
    have hpos : 0 ≤ a * b * (x - y) ^ 2 / 8 :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by norm_num)
    linarith
  · intro x hx y hy hxy
    have hdiff : (y - y ^ 2 / 8) - (x - x ^ 2 / 8) = (y - x) * (1 - (x + y) / 8) := by ring
    have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have h2 : 0 ≤ 1 - (x + y) / 8 := by linarith [hx.1, hx.2, hy.1, hy.2]
    linarith [mul_nonneg h1 h2]

private theorem nonlinearConcaveUtility_zero : nonlinearConcaveUtility 0 = 0 := by
  simp [nonlinearConcaveUtility]

/-- Concrete undirected `Fin 3` ONUM instance with nonlinear concave utility
`g(x) = satFun 2 (t - t^2 / 8)` and shared edge `{0, 2}`. -/
noncomputable def benchmarkONUM : ONUMInstance (Fin 3) 2 where
  G := .undirected (⊤ : SimpleGraph (Fin 3))
  requests := fun _ => (0, 2)
  path := fun _ =>
    ⟨SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) .nil, by
      rw [SimpleGraph.Walk.isPath_def]
      decide⟩
  budget := fun _ => 1
  budget_pos := fun _ => zero_lt_one
  g := fun _ => nonlinearConcaveUtility
  g_concave := fun _ => nonlinearConcaveUtility_concave
  g_mono := fun _ => nonlinearConcaveUtility_mono
  g_zero := fun _ => nonlinearConcaveUtility_zero

/-- Concrete nonlinear `2`-period OOIC instance with `Δ = 2`, slope interval `[1, 2]`, and
strictly concave quadratic revenue `g(t, x) = x - x^2 / 8` on `[0, 2]`. -/
noncomputable def benchmarkOOIC : OOICInstance 2 where
  Δ := 2
  Δ_pos := two_pos
  mSlope := 1
  MSlope := 2
  mSlope_pos := zero_lt_one
  mSlope_le_MSlope := one_le_two
  g := fun _ x => x - x ^ 2 / 8
  g_concave := fun _ => ⟨convex_Icc 0 2, fun x _ y _ a b ha hb hab => by
    dsimp only
    simp only [smul_eq_mul]
    have hsq : a * (x - x ^ 2 / 8) + b * (y - y ^ 2 / 8) -
        ((a * x + b * y) - (a * x + b * y) ^ 2 / 8) = -(a * b * (x - y) ^ 2 / 8) := by
      have hb1 : b = 1 - a := by linarith
      subst hb1
      ring
    have hpos : 0 ≤ a * b * (x - y) ^ 2 / 8 :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by norm_num)
    linarith⟩
  g_mono := fun _ x hx y hy hxy => by
    have hdiff : (y - y ^ 2 / 8) - (x - x ^ 2 / 8) = (y - x) * (1 - (x + y) / 8) := by ring
    have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have h2 : 0 ≤ 1 - (x + y) / 8 := by linarith [hx.1, hx.2, hy.1, hy.2]
    linarith [mul_nonneg h1 h2]
  g_zero := fun _ => by norm_num
  g_diff := fun _ =>
    (differentiable_id.sub ((differentiable_pow 2).div_const 8)).differentiableOn
  g_deriv_mem := fun _ => by
    have hderiv : HasDerivWithinAt (fun x : ℝ => x - x ^ 2 / 8) 1 (Set.Icc (0 : ℝ) 2) 0 := by
      have hd : HasDerivAt (fun x : ℝ => x - x ^ 2 / 8) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).div_const 8)
      exact hd.hasDerivWithinAt
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 2) 0 :=
      uniqueDiffOn_Icc two_pos 0 (Set.left_mem_Icc.mpr zero_le_two)
    rw [hderiv.derivWithin hu]
    exact ⟨le_rfl, one_le_two⟩

/-- Joint non-vacuity witness for nonlinear ONUM (`benchmarkONUM`) and nonlinear OOIC
(`benchmarkOOIC`, `ooicEta`, raw Corollary 10). -/
theorem applications_nonvacuous :
    let xONUM : Fin 2 → ℝ := ![1, 0]
    let x'ONUM : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xOOIC : Fin 2 → ℝ := ![2, 0]
    let x'OOIC : Fin 2 → ℝ := ![1, 1]
    benchmarkONUM.toPackingProblem.IsFeasible xONUM ∧
      benchmarkONUM.toPackingProblem.IsFeasible x'ONUM ∧
      benchmarkONUM.toPackingProblem.IsConsistentRobustFeasible 2 1 4 (3 / 2) x'ONUM
        (benchmarkONUM.toPackingProblem.switchingSol 1 xONUM x'ONUM) ∧
      benchmarkOOIC.toPackingProblem.IsFeasible xOOIC ∧
      1 ≤ benchmarkOOIC.ooicEta ∧
      ((∀ t, 0 ≤ benchmarkOOIC.toPackingProblem.switchingSol 1 xOOIC x'OOIC t) ∧
        (∑ t : Fin 2, benchmarkOOIC.toPackingProblem.switchingSol 1 xOOIC x'OOIC t) ≤
          (3 / 2) * benchmarkOOIC.Δ ∧
        benchmarkOOIC.toPackingProblem.opt / (2 * 2) ≤
          benchmarkOOIC.ooicRawObj (benchmarkOOIC.toPackingProblem.switchingSol 1 xOOIC x'OOIC) ∧
        benchmarkOOIC.ooicRawObj x'OOIC / 2 ≤
          benchmarkOOIC.ooicRawObj
            (benchmarkOOIC.toPackingProblem.switchingSol 1 xOOIC x'OOIC)) := by
  dsimp only
  let xONUM : Fin 2 → ℝ := ![1, 0]
  let x'ONUM : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xOOIC : Fin 2 → ℝ := ![2, 0]
  let x'OOIC : Fin 2 → ℝ := ![1, 1]
  have hedge02 : (RoutingGraph.undirected (⊤ : SimpleGraph (Fin 3))).memEdge
      ⟨s(0, 2), by decide⟩
      ⟨SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) .nil, by
        rw [SimpleGraph.Walk.isPath_def]; decide⟩ := by
    exact (RoutingGraph.memEdge_undirected _ _).mpr (by simp)
  have hONUM_feas : benchmarkONUM.toPackingProblem.IsFeasible xONUM := by
    rw [benchmarkONUM.isFeasible_toPackingProblem_iff]
    refine ⟨fun j => by fin_cases j <;> dsimp [benchmarkONUM, xONUM] <;> norm_num, fun e => ?_⟩
    rw [Fin.sum_univ_two]
    dsimp [xONUM]
    split_ifs <;> norm_num
  have hONUM_x'_feas : benchmarkONUM.toPackingProblem.IsFeasible x'ONUM := by
    rw [benchmarkONUM.isFeasible_toPackingProblem_iff]
    refine ⟨fun j => by fin_cases j <;> dsimp [benchmarkONUM, x'ONUM] <;> norm_num, fun e => ?_⟩
    rw [Fin.sum_univ_two]
    dsimp [x'ONUM]
    split_ifs <;> norm_num
  have hONUM_bound : ∀ x : Fin 2 → ℝ,
      benchmarkONUM.toPackingProblem.IsFeasible x → benchmarkONUM.toPackingProblem.f x ≤ 1 := by
    intro x hx
    rw [benchmarkONUM.isFeasible_toPackingProblem_iff] at hx
    have hedge := hx.2 ⟨s(0, 2), by decide⟩
    have h02 : ∀ j : Fin 2, benchmarkONUM.G.memEdge ⟨s(0, 2), by decide⟩ (benchmarkONUM.path j) :=
      fun _ => hedge02
    rw [Fin.sum_univ_two] at hedge
    have hsum1 : x 0 + x 1 ≤ 1 := by
      simpa only [h02 0, h02 1, ↓reduceIte] using hedge
    have hx0_le : x 0 ≤ 2 := by
      have := (hx.1 0).2
      dsimp [benchmarkONUM] at this
      linarith
    have hx1_le : x 1 ≤ 2 := by
      have := (hx.1 1).2
      dsimp [benchmarkONUM] at this
      linarith
    have hf : benchmarkONUM.toPackingProblem.f x =
        nonlinearConcaveUtility (x 0) + nonlinearConcaveUtility (x 1) := by
      simp [ONUMInstance.onumObj_def, Fin.sum_univ_two, benchmarkONUM]
    rw [hf]
    dsimp [nonlinearConcaveUtility]
    rw [satFun_eq_of_le hx0_le, satFun_eq_of_le hx1_le]
    have hsq0 : 0 ≤ x 0 ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
    have hsq1 : 0 ≤ x 1 ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
    linarith
  have hONUM_val : benchmarkONUM.toPackingProblem.f xONUM = 7 / 8 := by
    have hf : benchmarkONUM.toPackingProblem.f xONUM =
        nonlinearConcaveUtility (xONUM 0) + nonlinearConcaveUtility (xONUM 1) := by
      simp [ONUMInstance.onumObj_def, Fin.sum_univ_two, benchmarkONUM]
    rw [hf]
    dsimp [nonlinearConcaveUtility, xONUM]
    rw [satFun_eq_of_le (by norm_num : (1 : ℝ) ≤ 2),
      satFun_eq_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hONUM_comp : benchmarkONUM.toPackingProblem.IsCompetitiveFeasible 2 1 xONUM := by
    refine PackingProblem.IsCompetitiveFeasible.mk' two_pos zero_le_one
      ((benchmarkONUM.toPackingProblem.isFeasible_def xONUM).mp hONUM_feas) ?_ ?_
    · have hopt : benchmarkONUM.toPackingProblem.opt ≤ 1 :=
        benchmarkONUM.toPackingProblem.opt_le hONUM_bound
      linarith
    · intro x hx
      have hbd := hONUM_bound x hx
      linarith
  have hONUM_cor := cor_online_network_utility_maximization benchmarkONUM hONUM_comp
    (fun j => (hONUM_x'_feas.nonneg j))
  have hONUM_cor' : benchmarkONUM.toPackingProblem.IsConsistentRobustFeasible 2 1 4 (3 / 2) x'ONUM
      (benchmarkONUM.toPackingProblem.switchingSol 1 xONUM x'ONUM) := by
    convert hONUM_cor using 2
    norm_num
  have hOOIC_feas : benchmarkOOIC.toPackingProblem.IsFeasible xOOIC := by
    rw [benchmarkOOIC.isFeasible_toPackingProblem_iff]
    refine ⟨fun t => by fin_cases t <;> norm_num [xOOIC], ?_⟩
    rw [Fin.sum_univ_two]
    dsimp [xOOIC, benchmarkOOIC]
    norm_num
  have hOOIC_x'_feas : benchmarkOOIC.toPackingProblem.IsFeasible x'OOIC := by
    rw [benchmarkOOIC.isFeasible_toPackingProblem_iff]
    refine ⟨fun t => by fin_cases t <;> norm_num [x'OOIC], ?_⟩
    rw [Fin.sum_univ_two]
    dsimp [x'OOIC, benchmarkOOIC]
    norm_num
  have hOOIC_bound : ∀ x : Fin 2 → ℝ,
      benchmarkOOIC.toPackingProblem.IsFeasible x → benchmarkOOIC.toPackingProblem.f x ≤ 2 := by
    intro x hx
    rw [OOICInstance.toPackingProblem_f, benchmarkOOIC.ooicObj_eq_ooicRawObj_of_isFeasible hx]
    rw [benchmarkOOIC.isFeasible_toPackingProblem_iff] at hx
    have hf : benchmarkOOIC.ooicRawObj x = (x 0 - x 0 ^ 2 / 8) + (x 1 - x 1 ^ 2 / 8) := by
      rw [OOICInstance.ooicRawObj_def, Fin.sum_univ_two]
      rfl
    rw [hf]
    have hsq0 : 0 ≤ x 0 ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
    have hsq1 : 0 ≤ x 1 ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
    have hxsum := hx.2
    rw [Fin.sum_univ_two] at hxsum
    dsimp [benchmarkOOIC] at hxsum
    linarith
  have hOOIC_val : benchmarkOOIC.toPackingProblem.f xOOIC = 3 / 2 := by
    rw [OOICInstance.toPackingProblem_f,
      benchmarkOOIC.ooicObj_eq_ooicRawObj_of_isFeasible hOOIC_feas]
    simp [OOICInstance.ooicRawObj_def, Fin.sum_univ_two, benchmarkOOIC, xOOIC]
    norm_num
  have hOOIC_comp : benchmarkOOIC.toPackingProblem.IsCompetitiveFeasible 2 1 xOOIC := by
    refine PackingProblem.IsCompetitiveFeasible.mk' two_pos zero_le_one
      ((benchmarkOOIC.toPackingProblem.isFeasible_def xOOIC).mp hOOIC_feas) ?_ ?_
    · have hopt : benchmarkOOIC.toPackingProblem.opt ≤ 2 :=
        benchmarkOOIC.toPackingProblem.opt_le hOOIC_bound
      linarith
    · intro x hx
      have hbd := hOOIC_bound x hx
      linarith
  have hOOIC_cor := cor_online_inventory_optimization_raw benchmarkOOIC hOOIC_comp
    (fun t => (hOOIC_x'_feas.nonneg t))
  have hOOIC_x'1 : (∀ t, 0 ≤ x'OOIC t) ∧ (∑ t : Fin 2, x'OOIC t) ≤ benchmarkOOIC.Δ :=
    (benchmarkOOIC.isFeasible_toPackingProblem_iff x'OOIC).mp hOOIC_x'_feas
  exact ⟨hONUM_feas, hONUM_x'_feas, hONUM_cor', hOOIC_feas, benchmarkOOIC.one_le_ooicEta,
    ⟨hOOIC_cor.1, hOOIC_cor.2.1, hOOIC_cor.2.2.1, hOOIC_cor.2.2.2 hOOIC_x'1⟩⟩

end Papers.arxiv_2406_03574


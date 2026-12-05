module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_06686.ParametricReformulation
public import Papers.arxiv_2403_06686.RelaxationComparison

/-!
# Variance Upper and Lower Bounds for the Non-Convex Relaxation

This module formalizes the variance upper bound `δ_U` and lower bound `δ_L` for the optimal
variance parameter `δ* = ∑_j σ_j^2 x*_j` of the non-convex relaxation of the chance-constrained
binary knapsack problem (CKP) in Section 3.2 of Kim and Lee (arXiv:2403.06686). We prove
compactness and attainment of both bounding problems, establish `0 ≤ δ_L ≤ δ* ≤ δ_U` for every
optimal solution `x*` of the non-convex relaxation, and prove closed-form greedy characterizations
of `δ_U` and `δ_L` via greedy continuous packings along variance-to-weight ratio orderings.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.feasibleGe`: the reverse-capacity region
  `{x ∈ [0, 1]^n | b ≤ g(x)}` of the variance lower-bound problem, with nonemptiness
  (`one_mem_feasibleGe`, `feasibleGe_nonempty`) and compactness (`isCompact_feasibleGe`).
* `Papers.«arxiv-2403.06686».CKPInstance.deltaU`,
  `Papers.«arxiv-2403.06686».CKPInstance.deltaL`: variance upper bound
  `δ_U = sup_{x ∈ P_NC} ∑_j σ_j^2 x_j` and variance lower bound
  `δ_L = inf_{x ∈ feasibleGe} ∑_j σ_j^2 x_j`, together with attainment
  (`exists_isMaxOn_varSum_feasibleNC`, `exists_isMinOn_varSum_feasibleGe`) and sandwich bounds
  `0 ≤ δ_L ≤ varSum x* ≤ δ_U` (`deltaL_nonneg`, `deltaL_le_varSum_and_le_deltaU`,
  `deltaL_le_deltaU`).
* `Papers.«arxiv-2403.06686».CKPInstance.tauMaxKey`,
  `Papers.«arxiv-2403.06686».CKPInstance.tauMax`,
  `Papers.«arxiv-2403.06686».CKPInstance.tauMaxZeroKey`,
  `Papers.«arxiv-2403.06686».CKPInstance.tauMaxZero`,
  `Papers.«arxiv-2403.06686».CKPInstance.isMaxOn_varSum_feasibleNC_greedyPack_tauMax`,
  `Papers.«arxiv-2403.06686».CKPInstance.deltaU_eq_varSum_greedyPack_tauMax`,
  `Papers.«arxiv-2403.06686».CKPInstance.deltaU_eq_max_zero_tauMax`: descending `σ_j^2 / a_j`
  and zero-variance-first greedy permutations and closed-form greedy characterizations of `δ_U`.
* `Papers.«arxiv-2403.06686».CKPInstance.tauMinKey`,
  `Papers.«arxiv-2403.06686».CKPInstance.tauMin`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleSubbound`,
  `Papers.«arxiv-2403.06686».CKPInstance.isMinOn_varSum_subbound_greedyPack_tauMin`,
  `Papers.«arxiv-2403.06686».CKPInstance.isMinOn_varSum_feasibleGe_greedyPack_tauMin`,
  `Papers.«arxiv-2403.06686».CKPInstance.deltaL_eq_varSum_greedyPack_tauMin`: ascending
  `σ_j^2 / a_j` greedy permutation `τ_min`, min-knapsack LP subproblem optimality, and closed-form
  greedy characterization of `δ_L`.
* `Papers.«arxiv-2403.06686».witnessInstance_deltaL_pos`,
  `Papers.«arxiv-2403.06686».witnessInstance_deltaL_le_deltaU`: concrete verification of
  `0 < δ_L ≤ δ_U` on the non-degenerate 3-item `witnessInstance`.

## Source correspondence

Formalizes equations `\label{chap4:prob:boundmax}`–`\label{chap4:prob:subbound}` and
`\label{prop:bound}` in Section 3.2 (lines 920–958) of Junyoung Kim and Kyungsik Lee,
arXiv:2403.06686:

* `\label{chap4:prob:boundmax}` and `\label{chap4:prob:boundmin}`: `CKPInstance.feasibleGe`,
  `CKPInstance.deltaU`, `CKPInstance.deltaL`, `CKPInstance.exists_isMaxOn_varSum_feasibleNC`,
  `CKPInstance.exists_isMinOn_varSum_feasibleGe`, `CKPInstance.deltaL_nonneg`,
  `CKPInstance.deltaL_le_varSum_and_le_deltaU`, `CKPInstance.deltaL_le_deltaU`.
* `\label{prop:bound}` and `\label{chap4:prob:subbound}`: `CKPInstance.tauMaxKey`,
  `CKPInstance.tauMax`, `CKPInstance.tauMaxZeroKey`, `CKPInstance.tauMaxZero`,
  `CKPInstance.isMaxOn_varSum_feasibleNC_greedyPack_tauMax`,
  `CKPInstance.deltaU_eq_varSum_greedyPack_tauMax`, `CKPInstance.deltaU_eq_max_zero_tauMax`,
  `CKPInstance.tauMinKey`, `CKPInstance.tauMin`, `CKPInstance.feasibleSubbound`,
  `CKPInstance.isMinOn_varSum_subbound_greedyPack_tauMin`,
  `CKPInstance.isMinOn_varSum_feasibleGe_greedyPack_tauMin`,
  `CKPInstance.deltaL_eq_varSum_greedyPack_tauMin`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

namespace CKPInstance

section VarianceBounds

variable {n : ℕ} (P : CKPInstance n)

/-! ### Reverse-capacity feasible set, `δ_U`, `δ_L`, and bounds on `δ*` -/

/-- The feasible set `{x ∈ [0, 1]^n | b ≤ g(x)}` of the variance lower-bound optimization
problem. -/
def feasibleGe : Set (Fin n → ℝ) := {x ∈ unitBox n | P.b ≤ P.g x}

/-- Definitional formula for `CKPInstance.feasibleGe`. -/
theorem feasibleGe_def : P.feasibleGe = {x ∈ unitBox n | P.b ≤ P.g x} := rfl

/-- Membership characterization for `CKPInstance.feasibleGe`. -/
@[simp, grind =] theorem mem_feasibleGe_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleGe ↔ x ∈ unitBox n ∧ P.b ≤ P.g x := Iff.rfl

/-- The all-ones vector `1` belongs to `P.feasibleGe` because `P.b < P.g 1`. -/
theorem one_mem_feasibleGe : (1 : Fin n → ℝ) ∈ P.feasibleGe :=
  P.mem_feasibleGe_iff.mpr
    ⟨mem_unitBox_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, P.g_one_gt_b.le⟩

/-- For every item permutation `σ`, `P.greedyPack σ` belongs to `P.feasibleGe` since it saturates
`P.g (P.greedyPack σ) = P.b`. -/
theorem greedyPack_mem_feasibleGe (σ : Fin n ≃ Fin n) : P.greedyPack σ ∈ P.feasibleGe :=
  P.mem_feasibleGe_iff.mpr ⟨P.greedyPack_mem_unitBox σ, (P.g_greedyPack σ).symm.le⟩

/-- For every parameter `δ : ℝ`, `P.paramSol δ` belongs to `P.feasibleGe`. -/
theorem paramSol_mem_feasibleGe (δ : ℝ) : P.paramSol δ ∈ P.feasibleGe := by
  rw [P.paramSol_def]
  exact P.greedyPack_mem_feasibleGe (P.tau δ)

/-- `P.feasibleGe` is nonempty. -/
theorem feasibleGe_nonempty : P.feasibleGe.Nonempty := ⟨1, P.one_mem_feasibleGe⟩

/-- `P.feasibleGe` is compact in `Fin n → ℝ`. -/
theorem isCompact_feasibleGe : IsCompact P.feasibleGe :=
  (isCompact_unitBox n).of_isClosed_subset
    ((isCompact_unitBox n).isClosed.inter (isClosed_Ici.preimage P.continuous_g))
    (fun _ hx ↦ (P.mem_feasibleGe_iff.mp hx).1)

/-- The linear variance sum `P.varSum` is continuous on `Fin n → ℝ`. -/
theorem continuous_varSum : Continuous P.varSum := by
  have h : P.varSum = fun x : Fin n → ℝ ↦ ∑ j, (P.σ j) ^ 2 * x j := funext P.varSum_def
  rw [h]
  fun_prop

/-- The variance upper bound `δ_U = sup {∑_j σ_j^2 x_j | x ∈ P.feasibleNC}` over the non-convex
relaxation feasible region. -/
noncomputable def deltaU : ℝ := sSup (P.varSum '' P.feasibleNC)

/-- Definitional formula for `CKPInstance.deltaU`. -/
theorem deltaU_def : P.deltaU = sSup (P.varSum '' P.feasibleNC) := rfl

/-- The variance lower bound `δ_L = inf {∑_j σ_j^2 x_j | x ∈ P.feasibleGe}` over the
reverse-capacity region `P.feasibleGe`. -/
noncomputable def deltaL : ℝ := sInf (P.varSum '' P.feasibleGe)

/-- Definitional formula for `CKPInstance.deltaL`. -/
theorem deltaL_def : P.deltaL = sInf (P.varSum '' P.feasibleGe) := rfl

private lemma bddAbove_varSum_image {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    BddAbove (P.varSum '' S) :=
  (hS.image P.continuous_varSum).bddAbove

private lemma bddBelow_varSum_image {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    BddBelow (P.varSum '' S) :=
  (hS.image P.continuous_varSum).bddBelow

/-- The variance-maximization problem attains its maximum `P.deltaU` on `P.feasibleNC`. -/
theorem exists_isMaxOn_varSum_feasibleNC :
    ∃ x ∈ P.feasibleNC, IsMaxOn P.varSum P.feasibleNC x :=
  P.isCompact_feasibleNC.exists_isMaxOn P.feasibleNC_nonempty P.continuous_varSum.continuousOn

/-- The variance-minimization problem attains its minimum `P.deltaL` on `P.feasibleGe`. -/
theorem exists_isMinOn_varSum_feasibleGe :
    ∃ x ∈ P.feasibleGe, IsMinOn P.varSum P.feasibleGe x :=
  P.isCompact_feasibleGe.exists_isMinOn P.feasibleGe_nonempty P.continuous_varSum.continuousOn

/-- Every feasible solution `x ∈ P.feasibleNC` satisfies `P.varSum x ≤ P.deltaU`. -/
theorem varSum_le_deltaU {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) :
    P.varSum x ≤ P.deltaU :=
  le_csSup (P.bddAbove_varSum_image P.isCompact_feasibleNC) ⟨x, hx, rfl⟩

/-- If `P.varSum x ≤ M` for all `x ∈ P.feasibleNC`, then `P.deltaU ≤ M`. -/
theorem deltaU_le_of_forall {M : ℝ} (hM : ∀ x ∈ P.feasibleNC, P.varSum x ≤ M) :
    P.deltaU ≤ M :=
  csSup_le (P.feasibleNC_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- A vector `x ∈ P.feasibleNC` maximizes `P.varSum` on `P.feasibleNC` if and only if
`P.varSum x = P.deltaU`. -/
theorem isMaxOn_varSum_feasibleNC_iff_eq_deltaU {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) :
    IsMaxOn P.varSum P.feasibleNC x ↔ P.varSum x = P.deltaU :=
  ⟨fun hmax ↦ le_antisymm (P.varSum_le_deltaU hx) (P.deltaU_le_of_forall fun _ hy ↦ hmax hy),
    fun heq _ hy ↦ (P.varSum_le_deltaU hy).trans_eq heq.symm⟩

/-- Every vector `x ∈ P.feasibleGe` satisfies `P.deltaL ≤ P.varSum x`. -/
theorem deltaL_le_varSum {x : Fin n → ℝ} (hx : x ∈ P.feasibleGe) :
    P.deltaL ≤ P.varSum x :=
  csInf_le (P.bddBelow_varSum_image P.isCompact_feasibleGe) ⟨x, hx, rfl⟩

/-- If `m ≤ P.varSum x` for all `x ∈ P.feasibleGe`, then `m ≤ P.deltaL`. -/
theorem le_deltaL_of_forall {m : ℝ} (hm : ∀ x ∈ P.feasibleGe, m ≤ P.varSum x) :
    m ≤ P.deltaL :=
  le_csInf (P.feasibleGe_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx)

/-- A vector `x ∈ P.feasibleGe` minimizes `P.varSum` on `P.feasibleGe` if and only if
`P.varSum x = P.deltaL`. -/
theorem isMinOn_varSum_feasibleGe_iff_eq_deltaL {x : Fin n → ℝ} (hx : x ∈ P.feasibleGe) :
    IsMinOn P.varSum P.feasibleGe x ↔ P.varSum x = P.deltaL :=
  ⟨fun hmin ↦ le_antisymm (P.le_deltaL_of_forall fun _ hy ↦ hmin hy) (P.deltaL_le_varSum hx),
    fun heq _ hy ↦ heq.trans_le (P.deltaL_le_varSum hy)⟩

/-- The variance lower bound `P.deltaL` is nonnegative. -/
theorem deltaL_nonneg : 0 ≤ P.deltaL :=
  P.le_deltaL_of_forall fun _ hx ↦
    P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp (P.mem_feasibleGe_iff.mp hx).1 j).1

/-- The variance upper bound `P.deltaU` is nonnegative. -/
theorem deltaU_nonneg : 0 ≤ P.deltaU :=
  P.varSum_zero ▸ P.varSum_le_deltaU P.zero_mem_feasibleNC

/-- For every item permutation `σ`, `P.deltaL ≤ P.varSum (P.greedyPack σ)`. -/
theorem deltaL_le_varSum_greedyPack (σ : Fin n ≃ Fin n) :
    P.deltaL ≤ P.varSum (P.greedyPack σ) :=
  P.deltaL_le_varSum (P.greedyPack_mem_feasibleGe σ)

/-- For every item permutation `σ`, `P.varSum (P.greedyPack σ) ≤ P.deltaU`. -/
theorem varSum_greedyPack_le_deltaU (σ : Fin n ≃ Fin n) :
    P.varSum (P.greedyPack σ) ≤ P.deltaU :=
  P.varSum_le_deltaU (P.greedyPack_mem_feasibleNC σ)

/-- Every optimal solution `xStar` of the non-convex relaxation belongs to `P.feasibleGe` because
it binds `P.g xStar = P.b`. -/
theorem mem_feasibleGe_of_isMaxOn_feasibleNC {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hopt : IsMaxOn P.obj P.feasibleNC xStar) :
    xStar ∈ P.feasibleGe :=
  P.mem_feasibleGe_iff.mpr
    ⟨(P.mem_feasibleNC_iff.mp hxStar).1, (P.g_eq_b_of_isMaxOn_feasibleNC hxStar hopt).symm.le⟩

/-- For every optimal solution `xStar` of the non-convex relaxation, its variance sum
`δ* = P.varSum xStar` is sandwiched between `P.deltaL` and `P.deltaU`. -/
theorem deltaL_le_varSum_and_le_deltaU {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hopt : IsMaxOn P.obj P.feasibleNC xStar) :
    P.deltaL ≤ P.varSum xStar ∧ P.varSum xStar ≤ P.deltaU :=
  ⟨P.deltaL_le_varSum (P.mem_feasibleGe_of_isMaxOn_feasibleNC hxStar hopt),
    P.varSum_le_deltaU hxStar⟩

/-- The variance lower bound never exceeds the variance upper bound: `P.deltaL ≤ P.deltaU`. -/
theorem deltaL_le_deltaU : P.deltaL ≤ P.deltaU := by
  obtain ⟨xStar, hxStar, hopt⟩ := P.exists_isMaxOn_feasibleNC
  have h := P.deltaL_le_varSum_and_le_deltaU hxStar hopt
  exact h.1.trans h.2

/-- For every permutation `σ`, the total mean weight of `P.greedyPack σ` equals
`P.b - P.phi * √(P.varSum (P.greedyPack σ))`. -/
theorem sum_a_mul_greedyPack_eq_b_sub (σ : Fin n ≃ Fin n) :
    ∑ j, P.a j * P.greedyPack σ j = P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack σ)) := by
  have hg := P.g_greedyPack σ
  rw [P.g_def] at hg
  linarith

end VarianceBounds

section GreedyDeltaU

variable {n : ℕ} (P : CKPInstance n)

/-! ### Closed-form greedy characterizations of `δ_U` -/

/-- Lexicographic sorting key ordering items by descending variance-to-mean-weight ratio
`(P.σ j)^2 / P.a j` and breaking ties by ascending item index `j : Fin n`. -/
noncomputable def tauMaxKey (j : Fin n) : ℝᵒᵈ ×ₗ Fin n :=
  toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.a j), j)

/-- Definitional formula for `CKPInstance.tauMaxKey`. -/
theorem tauMaxKey_def (j : Fin n) :
    P.tauMaxKey j = toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.a j), j) := rfl

/-- `P.tauMaxKey` is injective since its final tie-breaker is the item index `j : Fin n`. -/
theorem tauMaxKey_injective : Function.Injective P.tauMaxKey :=
  fun _ _ h ↦ (Prod.mk.inj (toLex.injective (by simpa only [tauMaxKey_def] using h))).2

/-- Item permutation sorting items in descending order of `(P.σ j)^2 / P.a j` (with ascending
index tie-breaking). -/
noncomputable def tauMax : Fin n ≃ Fin n := Tuple.sort P.tauMaxKey

/-- Definitional formula for `CKPInstance.tauMax`. -/
theorem tauMax_def : P.tauMax = Tuple.sort P.tauMaxKey := rfl

/-- Along `P.tauMax`, the lexicographic key `P.tauMaxKey` is strictly increasing. -/
theorem tauMax_strictMono_key : StrictMono (P.tauMaxKey ∘ P.tauMax) := by
  rw [tauMax_def]
  exact (Tuple.monotone_sort P.tauMaxKey).strictMono_of_injective
    (P.tauMaxKey_injective.comp (Tuple.sort P.tauMaxKey).injective)

/-- Any permutation `σ` along which `P.tauMaxKey` is strictly increasing equals `P.tauMax`. -/
theorem eq_tauMax_of_strictMono_key (σ : Fin n ≃ Fin n)
    (hσ : StrictMono (P.tauMaxKey ∘ σ)) : σ = P.tauMax := by
  rw [tauMax_def, Tuple.eq_sort_iff]
  exact ⟨hσ.monotone, fun _ _ _ heq ↦ le_of_eq (P.tauMaxKey_injective heq)⟩

/-- Item `k` precedes item `l` in `P.tauMax` if and only if `P.tauMaxKey k < P.tauMaxKey l`. -/
@[simp, grind =] theorem tauMax_symm_lt_iff {k l : Fin n} :
    P.tauMax.symm k < P.tauMax.symm l ↔ P.tauMaxKey k < P.tauMaxKey l := by
  have h := P.tauMax_strictMono_key.lt_iff_lt (a := P.tauMax.symm k) (b := P.tauMax.symm l)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm

/-- Along `P.tauMax`, the variance-to-mean-weight ratio `(P.σ j)^2 / P.a j` is nonincreasing. -/
theorem antitone_varRatio_comp_tauMax :
    Antitone (fun i : Fin n ↦ (P.σ (P.tauMax i)) ^ 2 / P.a (P.tauMax i)) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hkey := P.tauMax_strictMono_key hlt
    rw [Function.comp_apply, Function.comp_apply, tauMaxKey_def, tauMaxKey_def,
      Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
      OrderDual.toDual.injective.eq_iff] at hkey
    exact hkey.elim (·.le) (fun h ↦ h.1.symm.le)

/-- Lexicographic sorting key placing zero-variance items (`P.σ j = 0`) ahead of positive-variance
items (`P.σ j ≠ 0`) and ordering items within each group by descending `(P.σ j)^2 / P.a j` and
ascending index `j : Fin n`. -/
noncomputable def tauMaxZeroKey (j : Fin n) : ℕ ×ₗ ℝᵒᵈ ×ₗ Fin n :=
  toLex (if P.σ j = 0 then 0 else 1,
    toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.a j), j))

/-- Definitional formula for `CKPInstance.tauMaxZeroKey`. -/
theorem tauMaxZeroKey_def (j : Fin n) :
    P.tauMaxZeroKey j =
      toLex (if P.σ j = 0 then 0 else 1,
        toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.a j), j)) := rfl

/-- `P.tauMaxZeroKey` is injective since its final tie-breaker is the item index `j : Fin n`. -/
theorem tauMaxZeroKey_injective : Function.Injective P.tauMaxZeroKey := fun _ _ h ↦ by
  have h1 := (Prod.mk.inj (toLex.injective (by simpa only [tauMaxZeroKey_def] using h))).2
  exact (Prod.mk.inj (toLex.injective h1)).2

/-- Zero-variance-first greedy permutation sorting `P.zeroVarSet` ahead of positive-variance items
and ordering positive-variance items by descending `(P.σ j)^2 / P.a j` with ascending index
tie-breaking. -/
noncomputable def tauMaxZero : Fin n ≃ Fin n := Tuple.sort P.tauMaxZeroKey

/-- Definitional formula for `CKPInstance.tauMaxZero`. -/
theorem tauMaxZero_def : P.tauMaxZero = Tuple.sort P.tauMaxZeroKey := rfl

/-- Along `P.tauMaxZero`, the lexicographic key `P.tauMaxZeroKey` is strictly increasing. -/
theorem tauMaxZero_strictMono_key : StrictMono (P.tauMaxZeroKey ∘ P.tauMaxZero) := by
  rw [tauMaxZero_def]
  exact (Tuple.monotone_sort P.tauMaxZeroKey).strictMono_of_injective
    (P.tauMaxZeroKey_injective.comp (Tuple.sort P.tauMaxZeroKey).injective)

/-- Item `k` precedes item `l` in `P.tauMaxZero` if and only if
`P.tauMaxZeroKey k < P.tauMaxZeroKey l`. -/
@[simp, grind =] theorem tauMaxZero_symm_lt_iff {k l : Fin n} :
    P.tauMaxZero.symm k < P.tauMaxZero.symm l ↔ P.tauMaxZeroKey k < P.tauMaxZeroKey l := by
  have h := P.tauMaxZero_strictMono_key.lt_iff_lt
    (a := P.tauMaxZero.symm k) (b := P.tauMaxZero.symm l)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm

/-- Every zero-variance item (`P.σ k = 0`) precedes every positive-variance item (`P.σ l ≠ 0`) in
`P.tauMaxZero`. -/
theorem tauMaxZero_zeroVar_lt_nonZeroVar {k l : Fin n} (hk : P.σ k = 0) (hl : P.σ l ≠ 0) :
    P.tauMaxZero.symm k < P.tauMaxZero.symm l := by
  rw [P.tauMaxZero_symm_lt_iff, tauMaxZeroKey_def, tauMaxZeroKey_def,
    ite_eq_left hk, ite_eq_right hl, Prod.Lex.toLex_lt_toLex]
  exact Or.inl zero_lt_one

/-- When every item has nonzero standard deviation (`∀ j, P.σ j ≠ 0`), `P.tauMaxZero` coincides
with `P.tauMax`. -/
theorem tauMaxZero_eq_tauMax_of_sigma_ne_zero (hσ : ∀ j, P.σ j ≠ 0) :
    P.tauMaxZero = P.tauMax := by
  refine P.eq_tauMax_of_strictMono_key P.tauMaxZero fun i j hij ↦ ?_
  have hkey := P.tauMaxZero_strictMono_key hij
  rw [Function.comp_apply, Function.comp_apply, tauMaxZeroKey_def, tauMaxZeroKey_def,
    ite_eq_right (hσ _), ite_eq_right (hσ _), Prod.Lex.toLex_lt_toLex] at hkey
  exact (hkey.resolve_left (lt_irrefl 1)).2

/-- Dantzig fractional-knapsack optimality along `P.tauMax`: `P.greedyPack P.tauMax` maximizes
`P.varSum` over all `y ∈ unitBox n` satisfying
`∑ j, a_j y_j ≤ b - Φ⁻¹(ρ) √(P.varSum (P.greedyPack P.tauMax))`. -/
theorem isMaxOn_varSum_subbound_greedyPack_tauMax :
    IsMaxOn P.varSum
      {y ∈ unitBox n |
        ∑ j, P.a j * y j ≤ P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMax))}
      (P.greedyPack P.tauMax) := by
  intro y hy
  rcases hy with ⟨hy_box, hy_cap⟩
  set τ := P.tauMax
  set t := P.critIdx τ
  set xU := P.greedyPack τ
  have hcap : ∑ i, P.a i * y i ≤ ∑ i, P.a i * xU i :=
    hy_cap.trans_eq (P.sum_a_mul_greedyPack_eq_b_sub τ).symm
  let r : ℝ := (P.σ (τ t)) ^ 2 / P.a (τ t)
  have hr_nonneg : 0 ≤ r := div_nonneg (sq_nonneg _) (P.a_pos (τ t)).le
  have hterm : ∀ j : Fin n,
      0 ≤ ((P.σ (τ j)) ^ 2 - r * P.a (τ j)) * (xU (τ j) - y (τ j)) := fun j ↦ by
    have hyj := mem_unitBox_iff.mp hy_box (τ j)
    rcases lt_trichotomy j t with hlt | rfl | hgt
    · have hxU : xU (τ j) = 1 := P.greedyPack_sigma_of_lt hlt
      rw [hxU]
      have hrat : r ≤ (P.σ (τ j)) ^ 2 / P.a (τ j) := P.antitone_varRatio_comp_tauMax hlt.le
      exact mul_nonneg (by linarith [(le_div_iff₀ (P.a_pos (τ j))).mp hrat])
        (sub_nonneg.mpr hyj.2)
    · have hzero : (P.σ (τ t)) ^ 2 - r * P.a (τ t) = 0 := by
        dsimp only [r]
        rw [div_mul_cancel₀ _ (P.a_pos (τ t)).ne', sub_self]
      rw [hzero, zero_mul]
    · have hxU : xU (τ j) = 0 := P.greedyPack_sigma_of_gt hgt
      rw [hxU]
      have hrat : (P.σ (τ j)) ^ 2 / P.a (τ j) ≤ r := P.antitone_varRatio_comp_tauMax hgt.le
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [(div_le_iff₀ (P.a_pos (τ j))).mp hrat]) (by linarith [hyj.1])
  have hsum_nonneg : 0 ≤ ∑ i, ((P.σ i) ^ 2 - r * P.a i) * (xU i - y i) := by
    rw [← Equiv.sum_comp τ (fun i ↦ ((P.σ i) ^ 2 - r * P.a i) * (xU i - y i))]
    exact Finset.sum_nonneg fun j _ ↦ hterm j
  have hident : ∑ i, ((P.σ i) ^ 2 - r * P.a i) * (xU i - y i) =
      (P.varSum xU - P.varSum y) - r * (∑ i, P.a i * xU i - ∑ i, P.a i * y i) := by
    simp only [P.varSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hident] at hsum_nonneg
  have hr_slack : 0 ≤ r * (∑ i, P.a i * xU i - ∑ i, P.a i * y i) :=
    mul_nonneg hr_nonneg (sub_nonneg.mpr hcap)
  change P.varSum y ≤ P.varSum xU
  linarith

/-- The greedy packing `P.greedyPack P.tauMax` along descending `(P.σ j)^2 / P.a j` maximizes
`P.varSum` over `P.feasibleNC`. -/
theorem isMaxOn_varSum_feasibleNC_greedyPack_tauMax :
    IsMaxOn P.varSum P.feasibleNC (P.greedyPack P.tauMax) := by
  intro x hx
  change P.varSum x ≤ P.varSum (P.greedyPack P.tauMax)
  rcases P.mem_feasibleNC_iff.mp hx with ⟨hx_box, hx_g⟩
  by_contra! hgt
  have hsqrt : P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMax)) ≤
      P.phi * Real.sqrt (P.varSum x) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgt.le) P.phi_nonneg
  have hcap : ∑ j, P.a j * x j ≤
      P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMax)) := by
    rw [P.g_def] at hx_g
    linarith
  exact hgt.not_ge (P.isMaxOn_varSum_subbound_greedyPack_tauMax ⟨hx_box, hcap⟩)

/-- Closed-form greedy characterization of the variance upper bound:
`P.deltaU = P.varSum (P.greedyPack P.tauMax)`. -/
@[grind =] theorem deltaU_eq_varSum_greedyPack_tauMax :
    P.deltaU = P.varSum (P.greedyPack P.tauMax) :=
  ((P.isMaxOn_varSum_feasibleNC_iff_eq_deltaU (P.greedyPack_mem_feasibleNC P.tauMax)).mp
    P.isMaxOn_varSum_feasibleNC_greedyPack_tauMax).symm

/-- Two-candidate greedy characterization of the variance upper bound comparing the
zero-variance-first greedy packing `P.greedyPack P.tauMaxZero` and `P.greedyPack P.tauMax`. -/
theorem deltaU_eq_max_zero_tauMax :
    P.deltaU = max (P.varSum (P.greedyPack P.tauMaxZero)) (P.varSum (P.greedyPack P.tauMax)) := by
  rw [P.deltaU_eq_varSum_greedyPack_tauMax]
  exact (max_eq_right (P.isMaxOn_varSum_feasibleNC_greedyPack_tauMax
    (P.greedyPack_mem_feasibleNC P.tauMaxZero))).symm

end GreedyDeltaU

section GreedyDeltaL

variable {n : ℕ} (P : CKPInstance n)

/-! ### Closed-form greedy characterization of `δ_L` -/

/-- Lexicographic sorting key ordering items by ascending variance-to-mean-weight ratio
`(P.σ j)^2 / P.a j` and breaking ties by ascending item index `j : Fin n`. -/
noncomputable def tauMinKey (j : Fin n) : ℝ ×ₗ Fin n :=
  toLex ((P.σ j) ^ 2 / P.a j, j)

/-- Definitional formula for `CKPInstance.tauMinKey`. -/
theorem tauMinKey_def (j : Fin n) :
    P.tauMinKey j = toLex ((P.σ j) ^ 2 / P.a j, j) := rfl

/-- `P.tauMinKey` is injective since its final tie-breaker is the item index `j : Fin n`. -/
theorem tauMinKey_injective : Function.Injective P.tauMinKey :=
  fun _ _ h ↦ (Prod.mk.inj (toLex.injective (by simpa only [tauMinKey_def] using h))).2

/-- Item permutation `τ_min` sorting items in ascending order of `(P.σ j)^2 / P.a j` (with
ascending index tie-breaking). -/
noncomputable def tauMin : Fin n ≃ Fin n := Tuple.sort P.tauMinKey

/-- Definitional formula for `CKPInstance.tauMin`. -/
theorem tauMin_def : P.tauMin = Tuple.sort P.tauMinKey := rfl

/-- Along `P.tauMin`, the lexicographic key `P.tauMinKey` is strictly increasing. -/
theorem tauMin_strictMono_key : StrictMono (P.tauMinKey ∘ P.tauMin) := by
  rw [tauMin_def]
  exact (Tuple.monotone_sort P.tauMinKey).strictMono_of_injective
    (P.tauMinKey_injective.comp (Tuple.sort P.tauMinKey).injective)

/-- Any permutation `σ` along which `P.tauMinKey` is strictly increasing equals `P.tauMin`. -/
theorem eq_tauMin_of_strictMono_key (σ : Fin n ≃ Fin n)
    (hσ : StrictMono (P.tauMinKey ∘ σ)) : σ = P.tauMin := by
  rw [tauMin_def, Tuple.eq_sort_iff]
  exact ⟨hσ.monotone, fun _ _ _ heq ↦ le_of_eq (P.tauMinKey_injective heq)⟩

/-- Item `k` precedes item `l` in `P.tauMin` if and only if `P.tauMinKey k < P.tauMinKey l`. -/
@[simp, grind =] theorem tauMin_symm_lt_iff {k l : Fin n} :
    P.tauMin.symm k < P.tauMin.symm l ↔ P.tauMinKey k < P.tauMinKey l := by
  have h := P.tauMin_strictMono_key.lt_iff_lt (a := P.tauMin.symm k) (b := P.tauMin.symm l)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm

/-- Along `P.tauMin`, the variance-to-mean-weight ratio `(P.σ j)^2 / P.a j` is nondecreasing. -/
theorem monotone_varRatio_comp_tauMin :
    Monotone (fun i : Fin n ↦ (P.σ (P.tauMin i)) ^ 2 / P.a (P.tauMin i)) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hkey := P.tauMin_strictMono_key hlt
    rw [Function.comp_apply, Function.comp_apply, tauMinKey_def, tauMinKey_def,
      Prod.Lex.toLex_lt_toLex] at hkey
    exact hkey.elim (·.le) (·.1.le)

/-- The feasible set `{x ∈ [0, 1]^n | b - Φ⁻¹(ρ) √(varSum (greedyPack τ_min)) ≤ ∑_j a_j x_j}` of
the auxiliary min-knapsack LP relaxation associated with `P.tauMin`. -/
noncomputable def feasibleSubbound : Set (Fin n → ℝ) :=
  {x ∈ unitBox n |
    P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMin)) ≤ ∑ j, P.a j * x j}

/-- Definitional formula for `CKPInstance.feasibleSubbound`. -/
theorem feasibleSubbound_def :
    P.feasibleSubbound =
      {x ∈ unitBox n |
        P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMin)) ≤ ∑ j, P.a j * x j} := rfl

/-- Membership characterization for `CKPInstance.feasibleSubbound`. -/
@[simp, grind =] theorem mem_feasibleSubbound_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleSubbound ↔
      x ∈ unitBox n ∧
        P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMin)) ≤ ∑ j, P.a j * x j := Iff.rfl

/-- `P.greedyPack P.tauMin` belongs to `P.feasibleSubbound` with tight mean-weight constraint. -/
theorem greedyPack_tauMin_mem_feasibleSubbound :
    P.greedyPack P.tauMin ∈ P.feasibleSubbound :=
  P.mem_feasibleSubbound_iff.mpr
    ⟨P.greedyPack_mem_unitBox P.tauMin, (P.sum_a_mul_greedyPack_eq_b_sub P.tauMin).symm.le⟩

/-- Min-fractional-knapsack LP optimality: `P.greedyPack P.tauMin` minimizes `P.varSum` over
`P.feasibleSubbound`. -/
theorem isMinOn_varSum_subbound_greedyPack_tauMin :
    IsMinOn P.varSum P.feasibleSubbound (P.greedyPack P.tauMin) := by
  intro y hy
  rcases P.mem_feasibleSubbound_iff.mp hy with ⟨hy_box, hy_cap⟩
  set τ := P.tauMin
  set t := P.critIdx τ
  set xL := P.greedyPack τ
  have hcap : ∑ i, P.a i * xL i ≤ ∑ i, P.a i * y i :=
    (P.sum_a_mul_greedyPack_eq_b_sub τ).trans_le hy_cap
  let r : ℝ := (P.σ (τ t)) ^ 2 / P.a (τ t)
  have hr_nonneg : 0 ≤ r := div_nonneg (sq_nonneg _) (P.a_pos (τ t)).le
  have hterm : ∀ j : Fin n,
      0 ≤ ((P.σ (τ j)) ^ 2 - r * P.a (τ j)) * (y (τ j) - xL (τ j)) := fun j ↦ by
    have hyj := mem_unitBox_iff.mp hy_box (τ j)
    rcases lt_trichotomy j t with hlt | rfl | hgt
    · have hxL : xL (τ j) = 1 := P.greedyPack_sigma_of_lt hlt
      rw [hxL]
      have hrat : (P.σ (τ j)) ^ 2 / P.a (τ j) ≤ r := P.monotone_varRatio_comp_tauMin hlt.le
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [(div_le_iff₀ (P.a_pos (τ j))).mp hrat]) (by linarith [hyj.2])
    · have hzero : (P.σ (τ t)) ^ 2 - r * P.a (τ t) = 0 := by
        dsimp only [r]
        rw [div_mul_cancel₀ _ (P.a_pos (τ t)).ne', sub_self]
      rw [hzero, zero_mul]
    · have hxL : xL (τ j) = 0 := P.greedyPack_sigma_of_gt hgt
      rw [hxL]
      have hrat : r ≤ (P.σ (τ j)) ^ 2 / P.a (τ j) := P.monotone_varRatio_comp_tauMin hgt.le
      exact mul_nonneg (by linarith [(le_div_iff₀ (P.a_pos (τ j))).mp hrat])
        (by linarith [hyj.1])
  have hsum_nonneg : 0 ≤ ∑ i, ((P.σ i) ^ 2 - r * P.a i) * (y i - xL i) := by
    rw [← Equiv.sum_comp τ (fun i ↦ ((P.σ i) ^ 2 - r * P.a i) * (y i - xL i))]
    exact Finset.sum_nonneg fun j _ ↦ hterm j
  have hident : ∑ i, ((P.σ i) ^ 2 - r * P.a i) * (y i - xL i) =
      (P.varSum y - P.varSum xL) - r * (∑ i, P.a i * y i - ∑ i, P.a i * xL i) := by
    simp only [P.varSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hident] at hsum_nonneg
  have hr_slack : 0 ≤ r * (∑ i, P.a i * y i - ∑ i, P.a i * xL i) :=
    mul_nonneg hr_nonneg (sub_nonneg.mpr hcap)
  change P.varSum xL ≤ P.varSum y
  linarith

/-- The greedy packing `P.greedyPack P.tauMin` along ascending `(P.σ j)^2 / P.a j` minimizes
`P.varSum` over `P.feasibleGe`. -/
theorem isMinOn_varSum_feasibleGe_greedyPack_tauMin :
    IsMinOn P.varSum P.feasibleGe (P.greedyPack P.tauMin) := by
  intro x hx
  change P.varSum (P.greedyPack P.tauMin) ≤ P.varSum x
  rcases P.mem_feasibleGe_iff.mp hx with ⟨hx_box, hx_g⟩
  by_contra! hlt
  have hsqrt : P.phi * Real.sqrt (P.varSum x) ≤
      P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMin)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlt.le) P.phi_nonneg
  have hcap : P.b - P.phi * Real.sqrt (P.varSum (P.greedyPack P.tauMin)) ≤
      ∑ j, P.a j * x j := by
    rw [P.g_def] at hx_g
    linarith
  exact hlt.not_ge (P.isMinOn_varSum_subbound_greedyPack_tauMin
    (P.mem_feasibleSubbound_iff.mpr ⟨hx_box, hcap⟩))

/-- Closed-form greedy characterization of the variance lower bound:
`P.deltaL = P.varSum (P.greedyPack P.tauMin)`. -/
@[grind =] theorem deltaL_eq_varSum_greedyPack_tauMin :
    P.deltaL = P.varSum (P.greedyPack P.tauMin) :=
  ((P.isMinOn_varSum_feasibleGe_iff_eq_deltaL (P.greedyPack_mem_feasibleGe P.tauMin)).mp
    P.isMinOn_varSum_feasibleGe_greedyPack_tauMin).symm

/-- When every item has strictly positive weight standard deviation (`∀ j, 0 < P.σ j`), the
variance lower bound `P.deltaL` is strictly positive. -/
theorem deltaL_pos_of_sigma_pos (hσ : ∀ j, 0 < P.σ j) : 0 < P.deltaL := by
  rw [P.deltaL_eq_varSum_greedyPack_tauMin, P.varSum_def]
  let i₀ : Fin n := P.tauMin (P.critIdx P.tauMin)
  have hpos : 0 < (P.σ i₀) ^ 2 * P.greedyPack P.tauMin i₀ := by
    dsimp only [i₀]
    rw [P.greedyPack_sigma_critIdx]
    exact mul_pos (sq_pos_of_pos (hσ _)) (P.critTheta_mem_Ioc P.tauMin).1
  exact hpos.trans_le (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (sq_nonneg _)
      (mem_unitBox_iff.mp (P.greedyPack_mem_unitBox P.tauMin) i).1)
    (Finset.mem_univ i₀))

end GreedyDeltaL

end CKPInstance

/-! ### Intended-domain verification on `witnessInstance` -/

/-- On the non-degenerate 3-item `witnessInstance`, the variance lower bound `deltaL` is strictly
positive. -/
theorem witnessInstance_deltaL_pos : 0 < witnessInstance.deltaL :=
  witnessInstance.deltaL_pos_of_sigma_pos fun j ↦ by fin_cases j <;> exact zero_lt_one

/-- On the non-degenerate 3-item `witnessInstance`, `deltaL ≤ deltaU`. -/
theorem witnessInstance_deltaL_le_deltaU : witnessInstance.deltaL ≤ witnessInstance.deltaU :=
  witnessInstance.deltaL_le_deltaU

end Papers.arxiv_2403_06686
